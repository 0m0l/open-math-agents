import OMAStatements.S_wp_kusner_conjecture
import Mathlib

/-
Adapted from Logan R. Chalmers and Aran S. Ziegler,
"Kusner’s conjecture is false for p = 1: Equilateral sets beyond every linear bound"
https://arxiv.org/abs/2612.20038, Theorem 1.1.
Lean source https://doi.org/10.5281/zenodo.25127648 (kusner-p1-lean.zip)
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Combined the modules, adjusted imports and options for the pinned environment,
and specialized the construction to the finite set formulation below.
-/

-- Binary
section
namespace Growth
open Finset
noncomputable section

abbrev F := ZMod 2
class Cube (G : Type) [AddCommGroup G] where
  bit : G → G → F
  symm : ∀ u v, bit u v = bit v u
  add : ∀ u v w, bit u (v+w)=bit u v+bit u w
  sep : ∀ u, u≠0 → ∃ v,bit u v=1
  two : ∀ u : G,u+u=0
export Cube (bit)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma dich : ∀ x : F,x=0 ∨ x=1 := by decide +kernel
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma one : (1:F) ≠ 0 := by decide
instance : Cube F where
  bit := (· * ·)
  symm := mul_comm
  add := mul_add
  sep := by decide +kernel
  two := by decide +kernel

variable {G H : Type} [AddCommGroup G] [Cube G] [AddCommGroup H] [Cube H]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma b0 (x : G) : bit x 0=0 := by
  have p := Cube.add x 0 0
  simp at p
  exact p
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma zero_b (x : G) : bit 0 x=0 := by rw [Cube.symm,b0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma badd (x y z : G) : bit (x+y) z=bit x z+bit y z := by
  rw [Cube.symm,Cube.add,Cube.symm z,Cube.symm z]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma self_move (x y : G) : x+y+y=x := by rw [add_assoc,Cube.two,add_zero]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma neg_self (x : G) : -x=x := neg_eq_of_add_eq_zero_right (Cube.two x)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma different {x y : G} (h : x ≠ y) : x+y ≠ 0 := by
  intro e
  exact h ((eq_neg_of_add_eq_zero_left e).trans (neg_self y))
instance prodCube : Cube (G × H) where
  bit x y := bit x.1 y.1 + bit x.2 y.2
  symm := by intro u v;rw [Cube.symm u.1,Cube.symm u.2]
  add := by intro u v w;simp only [Prod.fst_add,Prod.snd_add,Cube.add];ring
  two := by intro u;exact Prod.ext (Cube.two _) (Cube.two _)
  sep := by
    intro u h
    by_cases e : u.1=0
    · obtain ⟨j,p⟩ := Cube.sep u.2 (fun h' => h (Prod.ext e h'))
      exact ⟨(0,j),by simp [b0,p]⟩
    obtain ⟨j,p⟩ := Cube.sep u.1 e
    exact ⟨(j,0),by simp [b0,p]⟩

instance funCube {I : Type} [Fintype I] : Cube (I → G) where
  bit x y := ∑ i,bit (x i) (y i)
  symm := by intro x y;exact sum_congr rfl fun i _ => Cube.symm _ _
  add := by intro x y z;simp only [Pi.add_apply,Cube.add,sum_add_distrib]
  two := by intro x;exact funext fun i => Cube.two (x i)
  sep := by
    classical
    intro u h
    have a : ∃ i,u i ≠ 0 := by
      by_contra q
      exact h (funext fun i => by simpa using (not_not.mp (show ¬u i ≠ 0 from fun w => q ⟨i,w⟩)))
    obtain ⟨i,t⟩ := a
    obtain ⟨j,p⟩ := Cube.sep _ t
    refine ⟨fun k => if k=i then j else 0,?_⟩
    rw [sum_eq_single_of_mem i (mem_univ i) (fun k _ ne => by simp [ne,b0])]
    simpa using p

def sign (x : F) : ℝ := if x=0 then 1 else -1
def χ (u x : G) : ℝ := sign (bit u x)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma sign_add (x y : F) : sign (x+y)=sign x*sign y := by
  rcases dich x with rfl|rfl <;> rcases dich y with rfl|rfl <;> simp [sign,Cube.two]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma χ_add (u x y : G) : χ u (x+y)=χ u x * χ u y := by unfold χ;rw [Cube.add,sign_add]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma χ_symm (u x : G) : χ u x=χ x u := by unfold χ;rw [Cube.symm]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma χ_zero (u : G) : χ u 0=1 := by simp [χ,sign,b0]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma zero_χ (u : G) : χ 0 u=1 := by rw [χ_symm,χ_zero]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma χ_options (u x : G) : χ u x = 1 ∨ χ u x = -1 := by unfold χ sign;split <;> simp
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma χ_sq (u x : G) : χ u x * χ u x=1 := by
  rcases χ_options u x with t|t <;>rw [t] <;>norm_num

variable [Fintype G]
def size (G : Type) [Fintype G] : ℝ := Fintype.card G
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] in
lemma size_pos (G : Type) [Fintype G] [Nonempty G] : 0 < size G := by
  unfold size; exact_mod_cast Fintype.card_pos
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma orth {x : G} (u : x ≠ 0) : ∑ i,χ x i = 0 := by
  obtain ⟨j,h⟩ := Cube.sep _ u
  have t : χ x j = -1 := by simp [χ,h,sign]
  have a := Equiv.sum_comp (Equiv.addLeft j) (χ x)
  simp only [show ∀ s t : G, Equiv.addLeft s t=s+t from fun _ _ => rfl,χ_add,t,← mul_sum] at a
  linarith only [a]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
open Classical in
lemma kernel (x y : G) : ∑ i,χ i x*χ i y = if x=y then size G else 0 := by
  by_cases h : x=y
  · subst y;simp [χ_sq,size]
  rw [if_neg h]
  simp only [← χ_add,χ_symm _ (x+y)]
  exact orth (different h)
def coeff (f : G → ℝ) (u : G) := ∑ i,χ u i*f i
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma invert (f : G → ℝ) (x : G) : ∑ i,coeff f i*χ i x=size G*f x := by
  classical
  unfold coeff
  simp only [sum_mul,mul_right_comm (χ _ _) (f _)]
  rw [sum_comm]
  simp only [← sum_mul,kernel,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma represent (f : G → ℝ) (zero : f 0=1)
    (add : ∀ x y,f (x+y)=f x*f y) : ∃ u,∀ x,f x=χ u x := by
  have e : ∃ u,coeff f u≠0 := by
    by_contra h
    have y (i) : coeff f i=0 := Classical.byContradiction fun z => h ⟨i,z⟩
    have q := invert f 0
    simp only [y,zero_mul,sum_const_zero,zero,mul_one] at q
    exact (size_pos G).ne q
  obtain ⟨u,h⟩ := e
  refine ⟨u,fun x => ?_⟩
  have a := Equiv.sum_comp (Equiv.addLeft x) (fun i => χ u i*f i)
  have r (i) : χ u (x+i) * f (x+i) = χ u x * f x * (χ u i*f i) := by
    rw [χ_add,add];ring
  simp only [show ∀ s t : G, Equiv.addLeft s t=s+t from fun _ _ => rfl,r,← mul_sum] at a
  have v : χ u x*f x=1 := mul_right_cancel₀ h (by rw [one_mul];exact a)
  linarith only [congrArg (χ u x * ·) v,congrArg (· * f x) (χ_sq u x)]

end
end Growth
end

-- PrimeCube
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

abbrev GF (n : ℕ) := GaloisField 2 n
instance {n : ℕ} : Fintype (GaloisField 2 n) := Fintype.ofFinite _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma card_GF {n : ℕ} (hn : n ≠ 0) : Fintype.card (GF n) = 2^n := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 n hn

variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma bit_card (G : Type) [AddCommGroup G] [Module F G] [Fintype G] :
    Fintype.card G = 2^Module.finrank F G := by
  rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]

def equivCard [Module F G] [Module F H] [Fintype G] [Fintype H]
    (h : Fintype.card G = Fintype.card H) : G ≃+ H := by
  rw [bit_card G,bit_card H] at h
  exact (LinearEquiv.ofFinrankEq (R:=F) G H (Nat.pow_right_injective (le_refl 2) h)).toAddEquiv

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma has_bit {G : Type} [AddCommGroup G] [Module F G] [Fintype G] [Nontrivial G] :
    ∃ f : G →+ F, ∃ x,f x=1 := by
  let e := (Module.finBasis F G).equivFun.toAddEquiv
  obtain ⟨i,hi⟩ : ∃ i,e (0:G) i ≠ e (Classical.choose (exists_ne (0:G))) i := by
    by_contra! h
    exact (Classical.choose_spec (exists_ne (0:G))) (e.injective (funext h).symm)
  exact ⟨⟨⟨fun x => e x i,by simp⟩,by simp⟩, e.symm (fun _ => 1), by simp⟩

def lam {n : ℕ} : GF n →+ F := (has_bit (G:=GF n)).choose

instance {n : ℕ} : Cube (GaloisField 2 n) where
  bit x y := lam (x*y)
  symm x y := congrArg lam (mul_comm _ _)
  add x y z := by rw [mul_add,map_add]
  two := CharTwo.add_self_eq_zero
  sep := by
    intro x hx
    obtain ⟨y,h⟩ := (has_bit (G:=GF n)).choose_spec
    exact ⟨y/x,by rw [mul_div_cancel₀ y hx];exact h⟩

class Balanced (K : Type) [Field K] [Cube K] : Prop where
  mul : ∀ x y z : K, bit x (y*z) = bit (x*y) z

instance {n : ℕ} : Balanced (GaloisField 2 n) where
  mul x y z := congrArg lam (mul_assoc x y z).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma project [Module F G] [Module F H] [Fintype G] [Fintype H]
    (h : Fintype.card H ≤ Fintype.card G) :
    ∃ p : G →+ H, Function.Surjective p := by
  obtain h' : Module.finrank F H ≤ Module.finrank F G := by
    rw [bit_card G,bit_card H] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  let R := Fin (Module.finrank F G - Module.finrank F H) → F
  have c : Fintype.card G = Fintype.card (H × R) := by
    rw [Fintype.card_prod,bit_card G,bit_card H]
    simp only [R,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,← pow_add,Nat.add_sub_of_le h']
  let e := equivCard c
  refine ⟨(AddMonoidHom.fst H R).comp e.toAddMonoidHom,fun y => ⟨e.symm (y,0),?_⟩⟩
  simp

variable [Cube G] [Cube H]

variable [Fintype G]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma pull (e : G →+ H) (x : H) : ∃ t, ∀ i, χ i t = χ (e i) x := by
  have q (i j) : χ (e (i+j)) x=χ (e i) x * χ (e j) x := by
    rw [map_add,χ_symm _ x,χ_add,χ_symm x,χ_symm x]
  obtain ⟨t,h⟩ := represent (fun i => χ (e i) x) (by rw [map_zero,zero_χ]) q
  exact ⟨t,fun i => (χ_symm _ _).trans (h i).symm⟩

def adj (e : G →+ H) (x : H) : G := (pull e x).choose
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma adj_eq (e : G →+ H) (x : H) (i : G) : χ i (adj e x) = χ (e i) x :=
  (pull e x).choose_spec i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma adj_ne {e : G →+ H} (s : Function.Surjective e) {x : H} (h : x ≠ 0) :
    adj e x ≠ 0 := by
  obtain ⟨j,hj⟩ := Cube.sep _ h
  obtain ⟨i,rfl⟩ := s j
  intro z
  have t := adj_eq e x i
  rw [z,χ_zero,χ_symm] at t
  norm_num [χ,sign,hj] at t

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma χ_left (i j x : G) : χ (i+j) x = χ i x * χ j x := by
  rw [χ_symm,χ_add,χ_symm x,χ_symm x]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma χ_prod (a x : G) (b y : H) : χ (a,b) (x,y) = χ a x * χ b y := by
  exact sign_add _ _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma bin (x : G) (a : G) : χ x a ^ 2 = 1 := by rw [sq,χ_sq]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma χ_uni (x : G) (p : ∀ i, χ x i=1) : x = 0 := by
  by_contra h
  obtain ⟨i,e⟩ := Cube.sep _ h
  have a := p i
  norm_num [χ,sign,e] at a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma χ_ext (x y : G) (p : ∀ i, χ x i=χ y i) : x = y := by
  by_contra h
  exact different h (χ_uni _ fun i => by rw [χ_left,p,χ_sq])

def dχ (a x y : G) := χ a x - χ a y
def Energy (e : G → ℝ) (x y : G) := ∑ i,e i*(dχ i x y)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma flat {x y : G} (hne : x ≠ y) : ∑ i,(dχ i x y)^2 = 2*size G := by
  have h (i) : dχ i x y ^ 2 = 2-2*(χ i x*χ i y) := by
    rw [dχ,sub_sq,bin,bin]; ring
  simp only [h,sum_sub_distrib,← mul_sum,kernel,if_neg hne,mul_zero,sub_zero,
    sum_const,card_univ,nsmul_eq_mul,size]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma sign_dist (a x y : G) {t : ℝ} (ht : 0≤t) :
    |2*t*χ a x - 2*t*χ a y| = t*(dχ a x y)^2 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0≤2*t),dχ]
  rcases χ_options a x with p|p <;> rcases χ_options a y with q|q <;>
    rw [p,q] <;> norm_num <;> ring

end
end KStage
end

-- Builds
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

def Builds {G : Type} (d : ℕ) (D : G → G → ℝ) : Prop :=
  ∃ J : Type, ∃ _ : Fintype J, Fintype.card J ≤ d ∧
    ∃ X : G → J → ℝ, ∀ x y, ∑ i,|X x i-X y i|=D x y

namespace Builds
variable {G H I : Type} {d d' : ℕ} {D E : G → G → ℝ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem zero : Builds 0 (fun _ _ : G => 0) := by
  exact ⟨Empty,inferInstance,by simp,fun _ _ => 0,by simp⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem one (f : G → ℝ) : Builds 1 (fun x y => |f x-f y|) := by
  exact ⟨Unit,inferInstance,by simp,fun x _ => f x, by simp⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem congr (a : Builds d D) (q : ∀ x y,D x y=E x y) : Builds d E := by
  rw [← funext fun x => funext (q x)]
  exact a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem widen (a : Builds d D) (h : d ≤ d') : Builds d' D := by
  obtain ⟨J,f,p,b⟩ := a
  exact ⟨J,f,p.trans h,b⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem add (a : Builds d D) (b : Builds d' E) :
    Builds (d+d') (fun x y => D x y+E x y) := by
  obtain ⟨J,f,p,X,h⟩ := a
  obtain ⟨K,g,q,Y,l⟩ := b
  refine ⟨J ⊕ K,inferInstance,by rw [Fintype.card_sum];omega,
    fun x => Sum.elim (X x) (Y x),fun x y => ?_⟩
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (h x y) (l x y)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem pullback (a : Builds d D) (f : H → G) :
    Builds d (fun x y => D (f x) (f y)) := by
  obtain ⟨J,g,p,X,h⟩ := a
  exact ⟨J,g,p,fun x => X (f x),fun x y => h _ _⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem sum {s : Finset I} {D : I → G → G → ℝ}
    (a : ∀ i∈s, Builds d (D i)) :
    Builds (s.card*d) (fun x y => ∑ i ∈ s, D i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (G:=G))
  | @insert i s hi ih =>
    have m := (a i (mem_insert_self _ _)).add (ih (fun j hj => a _ (mem_insert_of_mem hj)))
    rw [card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact m.congr fun x y => by rw [sum_insert hi]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem collection [Fintype I] {D : I → G → G → ℝ}
    (a : ∀ i, Builds d (D i)) :
    Builds (Fintype.card I*d) (fun x y => ∑ i, D i x y) := by
  simpa only [card_univ] using sum (s:=univ) (fun i _ => a i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem variable_sum {s : Finset I} {D : I → G → G → ℝ} {m : I → ℕ}
    (a : ∀ i ∈ s, Builds (m i) (D i)) :
    Builds (∑ i ∈ s, m i) (fun x y => ∑ i ∈ s, D i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (G:=G))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ((a i (mem_insert_self _ _)).add (ih fun j hj => a j
      (mem_insert_of_mem hj))).congr fun x y => by rw [sum_insert hi]

variable [AddCommGroup G] [Cube G]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem binary (i : G) {t : ℝ} (ht : 0≤t) : Builds 1 (fun x y => t*(dχ i x y)^2) :=
  (one (fun x => 2*t*χ i x)).congr fun x y => sign_dist i x y ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [AddCommGroup G] [Cube G] in
theorem sign (f : G → ℝ) (pf : ∀ x, f x=1 ∨ f x= -1) {t : ℝ} (ht : 0≤t) :
    Builds 1 (fun x y => t*(f x-f y)^2) := by
  apply (one (fun x => 2*t*f x)).congr
  intro x y
  rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0≤2*t)]
  rcases pf x with p|p <;> rcases pf y with q|q <;> rw [p,q] <;> norm_num <;> ring

end Builds

def Equi (n d : ℕ) := ∃ X : Fin n → Fin d → ℝ, ∃ δ : ℝ, 0<δ ∧
    ∀ x y, x ≠ y → ∑ j, |X x j-X y j|=δ

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem exact_size {G : Type} [Fintype G] {d : ℕ} {D : G → G → ℝ}
    (a : Builds d D) {δ : ℝ} (pos : 0<δ) (h : ∀ x y,x ≠ y → D x y=δ) :
    ∃ m≤d, Equi (Fintype.card G) m := by
  obtain ⟨J,f,p,X,e⟩ := a
  let u := (Fintype.equivFin G).symm
  let v := (Fintype.equivFin J).symm
  refine ⟨_,p,fun x i => X (u x) (v i),δ,pos,fun x y ne => ?_⟩
  refine (Equiv.sum_comp v (fun j => |X (u x) j-X (u y) j|)).trans ?_
  exact (e _ _).trans (h _ _ (u.injective.ne ne))

end
end KStage
end

-- Masks
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Pack

variable {K E : Type} [Field K] [Field E] [Cube K] [Cube E] [Fintype K]

abbrev Masks (K E : Type) [Fintype K] [AddCommGroup E] :=
  { m : K → E // ∑ v, m v=0 }

abbrev U (K E : Type) := K × (K → E)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube E] [Field K] in
lemma missing {M M' : Masks K E} (w : K) (p : ∀ v,v≠w → M.val v=M'.val v) :
    M=M' := by
  have h : ∑ v ∈ univ.erase w,M.val v=∑ v ∈ univ.erase w,M'.val v :=
    sum_congr rfl fun v hv => p v (mem_erase.mp hv).1
  have z := M.property.trans M'.property.symm
  rw [← add_sum_erase _ _ (mem_univ w),← add_sum_erase _ M'.val (mem_univ w),h] at z
  ext v
  rcases eq_or_ne v w with rfl|l
  · exact add_right_cancel z
  · exact p v l

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube E] [Field K] in
lemma supply (w : K) (f : K → E) : ∃ M : Masks K E, ∀ v,v≠w → M.val v=f v := by
  let m := Function.update f w (-∑ v ∈ univ \ {w},f v)
  have t : ∑ v,m v=0 := by
    rw [show ∑ v,m v = _ from sum_update_of_mem (mem_univ w) f _]
    exact neg_add_cancel _
  exact ⟨⟨m,t⟩,fun v hv => Function.update_of_ne hv _ _⟩

variable [Fintype E]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube E] in
lemma mask_count : Fintype.card E * Fintype.card (Masks K E) =
    Fintype.card (K → E) := by
  let f := fun p : E × Masks K E => Function.update p.2.val (0:K) p.1
  have b : Function.Bijective f := by
    constructor
    · intro p q h
      exact Prod.ext (by simpa [f] using congrFun h (0:K))
        (missing 0 (fun v hv => by simpa [f,hv] using congrFun h v))
    · intro y
      obtain ⟨m,hm⟩ := supply 0 y
      refine ⟨(y 0,m),funext fun v => ?_⟩
      by_cases z : v=0
      · simp [f,z]
      · simp [f,z,hm v z]
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective _ b)

def offset (v w : K) (t : E) : E :=
  if bit (if h : v=0 then 0 else (Cube.sep v h).choose) w=0 then 0 else t

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] [Fintype E] [Cube E] in
lemma offset_diag {v : K} (h : v≠0) (t : E) : offset v v t=t := by
  simp only [offset,dif_neg h]
  rw [Cube.symm,(Cube.sep v h).choose_spec]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] [Fintype E] in
lemma offset_add (v w x : K) (t : E) :
    offset v (w+x) t=offset v w t+offset v x t := by
  let b := if h : v=0 then 0 else (Cube.sep v h).choose
  unfold offset
  rw [Cube.add]
  rcases dich (bit b w) with e|e <;> rcases dich (bit b x) with q|q <;>
    simp only [b] at e q <;> simp [e,q,Cube.two]

variable (ι : K →+ E)
def label (w : K) (M : Masks K E) (t : K → E) (v : K) : E :=
  ι (w^2+v*w)*M.val v+offset v w (t v)

def feed (M : Masks K E) (t : K → E) : K →+ U K E :=
  AddMonoidHom.mk' (fun w => (w,label ι w M t)) (by
    intro w x
    refine Prod.ext rfl (funext fun v => ?_)
    change label ι (w+x) M t v=label ι w M t v+label ι x M t v
    have h : (w+x)^2+v*(w+x)=(w^2+v*w)+(x^2+v*x) := by
      calc
        _ = (w^2+v*w)+(x^2+v*x)+(w*x+w*x) := by ring
        _ = _ := by rw [Cube.two,add_zero]
    simp only [label,h,map_add,add_mul,offset_add]
    ring)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype E] [Cube E] in
lemma own {w : K} (hw : w ≠ 0) (M : Masks K E) (t : K → E) :
    label ι w M t w=t w := by
  rw [label,sq,Cube.two,map_zero,zero_mul,zero_add,offset_diag hw]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype E] [Fintype K] [Cube E] in
lemma off (inj : Function.Injective ι) {w v : K} (hw : w ≠ 0) (h : v≠w) :
    ι (w^2+v*w) ≠ 0 := by
  rw [sq,← add_mul,← map_zero ι]
  exact inj.ne (mul_ne_zero (different h.symm) hw)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma transport (inj : Function.Injective ι) {w : K} (hw : w ≠ 0) (t : K → E)
    (f : U K E → ℝ) :
    (∑ M : Masks K E, f (feed ι M t w)) =
      ∑ z : K → E, if z w = t w then f (w,z) else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun M _ => label ι w M t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M _
    exact mem_filter.mpr ⟨mem_univ _, own ι hw M t⟩
  · intro m _ m' _ e
    apply missing w
    intro v hv
    have b := congrFun e v
    unfold label at b
    exact mul_left_cancel₀ (off ι inj hw hv) (add_right_cancel b)
  · intro z hz
    obtain ⟨m,hm⟩ := supply w fun v =>
      (z v-offset v w (t v))/ι (w^2+v*w)
    refine ⟨m,mem_univ _,funext fun v => ?_⟩
    rcases eq_or_ne v w with rfl|l
    · exact (own ι hw m t).trans (mem_filter.mp hz).2.symm
    rw [label,hm v l,mul_div_cancel₀ _ (off ι inj hw l),sub_add_cancel]

variable [Module F K] [Module F E]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma exists_injection (h : Fintype.card K ≤ Fintype.card E) :
    ∃ f : K →+ E, Function.Injective f := by
  obtain ⟨p,hp⟩ := project (G:=E) (H:=K) h
  have add (x y : K) : adj p (x+y)=adj p x+adj p y := by
    apply χ_ext
    intro i
    rw [χ_symm,adj_eq,χ_add,← adj_eq,← adj_eq,← χ_add,χ_symm]
  refine ⟨AddMonoidHom.mk' (adj p) add, fun x y q => ?_⟩
  by_contra ne
  apply adj_ne hp (different ne)
  rw [add]
  exact (congrArg (· + adj p y) (show adj p x=adj p y from q)).trans (Cube.two _)

end Pack
end
end KStage
end

-- Packing
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Pack

variable {C P : ℕ} {G K E : Type} [Field K] [Field E] [Cube K] [Cube E] [Fintype K]
  [Fintype E] [AddCommGroup G] [Cube G] [Fintype G]

abbrev Slots (P : ℕ) (e : G → ℕ) := Fin P × (Σ b, Fin (e b))

def Rows (C : ℕ) (e : G → ℕ) : Prop := ∀ b, e b=0 ∨ e b ∣ C

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma exists_quota {a : ℕ} (h : a ∣ C) :
    ∃ q : Fin C → Fin a, ∀ f : Fin a → ℝ, (∑ i, (a:ℝ)*f (q i)) = C*∑ i,f i := by
  obtain ⟨r,hr⟩ := h
  let z : Fin C ≃ Fin a × Fin r := Fintype.equivOfCardEq (by simp [hr])
  refine ⟨fun i => (z i).1, fun f => ?_⟩
  rw [Equiv.sum_comp z (fun p => (a:ℝ)*f p.1),Fintype.sum_prod_type]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_sum,hr,Nat.cast_mul]
  ring

variable {e : G → ℕ} (row : Rows C e) (ink : Slots P e ↪ E)

def token (p : Fin P) (b : G) (c : Fin C) : E :=
  if h : e b=0 then 0 else ink (p,⟨b,(exists_quota ((row b).resolve_left h)).choose c⟩)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube E] [Fintype E] [Fintype K] [AddCommGroup G] [Cube G] [Fintype G] in
lemma token_sum (p : Fin P) (b : G) (f : E → ℝ) :
    (∑ c, (e b:ℝ)*f (token row ink p b c)) =
    C * ∑ i : Fin (e b),f (ink (p,⟨b,i⟩)) := by
  by_cases z : e b=0
  · have nil : IsEmpty (Fin (e b)) := by rw [z]; infer_instance
    simp only [Fintype.sum_empty (ι:=Fin (e b)),mul_zero]
    simp [z]
  simp only [token,dif_neg z]
  exact (exists_quota ((row b).resolve_left z)).choose_spec (fun i => f (ink (p,⟨b,i⟩)))

variable (ι : K →+ E) (φ : G ≃+ K)

def tags (a : K) (p : Fin P) (c : Fin C) (v : K) : E :=
  token row ink p (φ.symm (v/a)) c

def attach (a : K) (p : Fin P) (c : Fin C) (m : Masks K E) : G →+ U K E :=
  (feed ι m (tags row ink φ a p c)).comp
    (AddMonoidHom.mk' (fun b => a * φ b) (fun x y => by simp [mul_add]))

def segment (w : K) (t : E) (f : U K E → ℝ) : ℝ :=
  if w=0 then 0 else ∑ z : K → E, if z w = t then f (w,z) else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [Fintype G] in
lemma aggregate (inj : Function.Injective ι) (f : U K E → ℝ) (f0 : f 0=0)
    (p : Fin P) (b : G) (c : Fin C) (a : K) :
    (∑ m, f (attach row ink ι φ a p c m b)) =
      segment (a*φ b) (token row ink p b c) f := by
  change (∑ m, f (feed ι m (tags row ink φ a p c) (a*φ b)))=_
  unfold segment
  by_cases hw : a*φ b=0
  · simp [hw,f0]
  rw [if_neg hw,transport ι inj hw]
  have h : a≠0 := left_ne_zero_of_mul hw
  simp only [tags,mul_div_cancel_left₀ _ h,φ.symm_apply_apply]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [Fintype G] in
lemma dispatch (inj : Function.Injective ι) (f : U K E → ℝ) (f0 : f 0=0)
    (h0 : e 0=0) (p : Fin P) (b : G) :
    (∑ a, ∑ c, ∑ m, (e b:ℝ) * f (attach row ink ι φ a p c m b)) =
      C * ∑ i : Fin (e b),∑ w,segment w (ink (p,⟨b,i⟩)) f := by
  by_cases z : b=0
  · subst b
    have nil : IsEmpty (Fin (e 0)) := by rw [h0]; infer_instance
    simp only [Fintype.sum_empty (ι:=Fin (e 0)),mul_zero]
    simp [h0]
  have ne : φ b≠0 := by simpa using φ.injective.ne z
  simp only [← mul_sum,aggregate row ink ι φ inj f f0]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a c => segment (a*φ b) (token row ink p b c) f)]
  have b1 (c : Fin C) :
      (∑ a, segment (a*φ b) (token row ink p b c) f)=
      ∑ w, segment w (token row ink p b c) f :=
    Equiv.sum_comp (Equiv.mulRight₀ _ ne) (fun w => segment w _ f)
  simp only [b1]
  rw [mul_sum]
  exact token_sum row ink p b (fun t => ∑ w,segment w t f)

abbrev Jobs (P C : ℕ) (K E : Type) [Fintype K] [AddCommGroup E] :=
  Fin P × K × Fin C × Masks K E

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] in
lemma dispatch_all (inj : Function.Injective ι) (f : U K E → ℝ) (f0 : f 0=0)
    (h0 : e 0=0) :
    (∑ j : Jobs P C K E, ∑ b, (e b:ℝ) *
      f (attach row ink ι φ j.2.1 j.1 j.2.2.1 j.2.2.2 b)) =
      C * ∑ t,∑ w,segment w (ink t) f := by
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma,dispatch row ink ι φ inj f f0 h0]
  simp only [← mul_sum]
  rw [sum_comm (s:=univ (α:=G))]

def covered {T : Type} (ink : T ↪ E) (q : U K E) :=
  q.1 ≠ 0 ∧ q.2 q.1 ∈ Set.range ink

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Field E] [Cube G] [Cube K] [Cube E] [AddCommGroup G] in
lemma routed (f : U K E → ℝ) :
    (∑ t,∑ w, segment w (ink t) f) =
      ∑ q ∈ univ.filter (covered ink), f q := by
  rw [sum_comm,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  by_cases z : w=0
  · simp [segment,covered,z]
  simp only [segment,ite_false,covered,z,ne_eq,not_false_eq_true,true_and]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases t : x w ∈ Set.range ink
  · obtain ⟨i,e⟩ := t
    rw [← e]
    simp [ink.injective.eq_iff]
  · rw [if_neg t]
    exact sum_eq_zero fun i _ => by rw [if_neg (show x w ≠ ink i from
      fun q => t ⟨i,q.symm⟩)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] in
lemma volume (inj : Function.Injective ι) :
    (univ.filter (covered (K:=K) ink)).card =
      (P * ∑ b,e b) * ((Fintype.card K-1)*Fintype.card (Masks K E)) := by
  have s (t : E) (w : K) : segment w t (fun _ => 1) =
      if w=0 then 0 else (Fintype.card (Masks K E):ℝ) := by
    by_cases z : w=0
    · simp [segment,z]
    simpa [segment,z] using (transport ι inj z (fun _ => t) (fun _ => 1)).symm
  have r := (routed ink (K:=K) (fun _ => 1)).symm
  have b : ∑ w : K, (if w=0 then 0 else (Fintype.card (Masks K E):ℝ)) =
      ((Fintype.card K-1:ℕ):ℝ)*Fintype.card (Masks K E) := by
    rw [← add_sum_erase _ _ (mem_univ (0:K)),if_pos rfl,zero_add]
    rw [sum_congr (s₂:=univ.erase 0) rfl (g:=fun _ => (Fintype.card (Masks K E):ℝ))
      (fun w hw => by rw [if_neg (mem_erase.mp hw).1])]
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
  simp only [s,b,sum_const,nsmul_eq_mul,mul_one,card_univ,Slots,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma] at r
  exact_mod_cast r

end Pack
end
end KStage
end

-- Amplify
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Pack

variable {C P d : ℕ} {G K E : Type} [Field K] [Field E] [Cube K] [Cube E] [Fintype K]
  [Fintype E] [AddCommGroup G] [Cube G] [Fintype G] {e : G → ℕ}
  (row : Rows C e) (ink : Slots P e ↪ E) (ι : K →+ E) (φ : G ≃+ K)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] [Fintype E] [Field K] [Field E] [Cube K] [Cube E] in
lemma move_block {J : Type} [AddCommGroup J] [Cube J] [Fintype J]
    (f : G →+ J) (design : Builds d (Energy (fun b => (e b:ℝ)))) :
    Builds d (fun x y => ∑ b, (e b:ℝ) * (dχ (f b) x y)^2) := by
  apply (design.pullback (adj f)).congr
  intro x y
  simp only [Energy,dχ,adj_eq]

include row φ
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma covered_build (inj : Function.Injective ι) (h0 : e 0=0)
    (design : Builds d (Energy (fun b => (e b:ℝ)))) :
    Builds (Fintype.card (Jobs P C K E)*d)
      (fun x y : U K E => C * ∑ a ∈ univ.filter (covered ink), (dχ a x y)^2) := by
  apply (Builds.collection (fun j : Jobs P C K E =>
    move_block (attach row ink ι φ j.2.1 j.1 j.2.2.1 j.2.2.2) design)).congr
  intro x y
  exact (dispatch_all row ink ι φ inj (fun a => dχ a x y ^2)
    (by simp [dχ,zero_χ]) h0).trans (congrArg ((C:ℝ)*·)
      (routed ink (fun a => dχ a x y ^2)))

include ink in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma fill (inj : Function.Injective ι) (h0 : e 0=0)
    (design : Builds d (Energy (fun b => (e b:ℝ)))) :
    Builds (Fintype.card (Jobs P C K E)*d+
      (Fintype.card (U K E)-(P * ∑ b,e b)*((Fintype.card K-1)*Fintype.card (Masks K E))))
      (fun x y : U K E => C * ∑ a, (dχ a x y)^2) := by
  let s := univ.filter (covered (K:=K) ink)
  have c : s.card = _ := volume ink ι inj
  have h := Builds.sum (s:=(univ \ s)) (fun i _ =>
    Builds.binary i (show 0≤(C:ℝ) by positivity))
  rw [card_sdiff_of_subset (subset_univ s),card_univ,c,mul_one] at h
  apply ((covered_build row ink ι φ inj h0 design).add h).congr
  intro x y
  rw [← mul_sum,← mul_add]
  exact congrArg ((C:ℝ)*·) (sum_add_sum_compl s (fun a => dχ a x y ^2))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit row φ in
lemma integers {N S M R P C d r : ℕ}
    (n0 : 0<N) (s0 : 0<S) (m0 : 0<M) (r0 : 0<R)
    (np : 4*r≤N) (rp : 4*r*S ≤ R) (dp : 4*r*C*d ≤ S) (div : P=R/S) :
    r*(P*(N*(C*M))*d + (N*(R*M) - P*S*((N-1)*M))) < N*(R*M) := by
  have hi : P*S≤R := div ▸ Nat.div_mul_le_self R S
  have lo : R≤P*S+S := by
    rw [div]
    have a := Nat.lt_mul_div_succ R s0
    rw [mul_add,mul_one,mul_comm S _] at a
    exact a.le
  have a : 4*(r*(P*(N*(C*M))*d)) ≤ N*(R*M) := by
    calc
      _ = (4*r*C*d)*P*N*M := by ring
      _ ≤ S*P*N*M := by gcongr
      _ = N*(P*S*M) := by ring
      _ ≤ N*(R*M) := by gcongr
  have b : N*(R*M)-P*S*((N-1)*M) ≤ N*(S*M)+R*M := by
    apply Nat.sub_le_iff_le_add.mpr
    calc
      _ ≤ N*((P*S+S)*M) := by gcongr
      _ = N*(S*M)+P*S*M+P*S*((N-1)*M) := by
        rw [show N=N-1+1 by omega,Nat.add_sub_cancel];ring
      _ ≤ _ := by gcongr
  have t : 4*(r*(N*(R*M)-P*S*((N-1)*M))) ≤ N*(R*M)+N*(R*M) := by
    calc
      _ ≤ 4*(r*(N*(S*M)+R*M)) := by gcongr
      _ = N*((4*r*S)*M)+(4*r)*(R*M) := by ring
      _ ≤ _ := by gcongr
  have p : 0<N*(R*M) := Nat.mul_pos n0 (Nat.mul_pos r0 m0)
  rw [mul_add]
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit φ in
theorem amplify [Module F G] (h0 : e 0=0) (hc : 0<C)
    (design : Builds d (Energy (fun b => (e b:ℝ))))
    (s0 : 0 < ∑ b,e b) {r : ℕ}
    (gn : 4*r ≤ Fintype.card G) (bd : 4*r*C*d ≤ ∑ b,e b) :
    ∃ n m : ℕ, 2≤n ∧ r*m<n ∧ Equi n m := by
  let S := ∑ b, e b
  let t := Module.finrank F G
  have nz : t ≠ 0 := by
    intro z
    have g : Fintype.card G=1 := by rw [bit_card G,show Module.finrank F G=0 from z,pow_zero]
    have eq : ∀ x : G,x=0 := by
      obtain ⟨a,ha⟩ := Fintype.card_eq_one_iff.mp g
      exact fun x => (ha x).trans (ha _).symm
    have h : ∀ x, e x=0 := fun x => by rw [eq x,h0]
    simp only [h,sum_const_zero,lt_self_iff_false] at s0
  let W := GF t
  have cw : Fintype.card G = Fintype.card W := (bit_card G).trans (card_GF nz).symm
  let R := 4*r*S + Fintype.card W
  let T := GF R
  have n : 0<Fintype.card W := Fintype.card_pos
  have b : R≠0 := Nat.ne_of_gt (Nat.add_pos_right _ n)
  have a : R ≤ Fintype.card T := (card_GF b).symm ▸ Nat.lt_two_pow_self.le
  have c : 4*r*S ≤ Fintype.card T := le_trans (Nat.le_add_right _ _) a
  have q : Fintype.card W ≤ Fintype.card T := le_trans (Nat.le_add_left _ _) a
  let A := equivCard cw
  obtain ⟨m,hm⟩ := exists_injection q
  let P := Fintype.card T/S
  have enough : Fintype.card (Slots P e) ≤ Fintype.card T := by
    simp only [Slots,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
    exact Nat.div_mul_le_self _ _
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le enough
  have x0 : 0 < Fintype.card (Masks W T) := by
    have p := mask_count (K:=W) (E:=T)
    by_contra! z
    have u : 0<Fintype.card (W → T) := Fintype.card_pos
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at p
    exact u.ne p
  have D := fill row j m A hm h0 design
  have pos : 0 < (C:ℝ)*(2*size (U W T)) :=
    mul_pos (by exact_mod_cast hc) (mul_pos (by norm_num) (size_pos _))
  obtain ⟨l,hl,hl'⟩ := exact_size D pos (fun x y ne => by rw [flat ne])
  have two : 2 ≤ Fintype.card (U W T) := by
    have c₂ : 2 ≤ Fintype.card W := by
      rw [card_GF nz]
      exact Nat.le_self_pow nz 2
    rw [Fintype.card_prod]
    exact c₂.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  refine ⟨_,l,two,lt_of_le_of_lt (Nat.mul_le_mul_left r hl) ?_,hl'⟩
  simp only [Jobs,U,Fintype.card_prod,Fintype.card_fin,← mask_count]
  exact integers n s0 x0 Fintype.card_pos (cw ▸ gn) c bd rfl

end Pack
end
end KStage
end

-- Thresholds
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

variable {G W I : Type} [AddCommGroup G] [Cube G] [AddCommGroup W] [Cube W]
  [Fintype W] [Fintype I]

def synthesis (c : W → ℝ) (t : W) := ∑ b,c b * χ b t

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype I] in
theorem parseval (c : W → ℝ) :
    (∑ t, synthesis c t ^2)=size W * ∑ b,c b ^2 := by
  simp only [synthesis,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have eq (j : W) : (∑ t,c j*χ j t*(c i*χ i t)) =
      if i=j then size W*(c i*c j) else 0 := by
    have h := kernel i j
    rw [show ∑ t,c j*χ j t*(c i*χ i t)=(∑ t,χ t i*χ t j)*(c i*c j) by
      rw [sum_mul];exact sum_congr rfl fun t _ => by rw [χ_symm t i,χ_symm t j];ring]
    rw [h,ite_mul,zero_mul]
  simp only [eq,sum_ite_eq,mem_univ,ite_true]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype I] in
theorem total_synth (c : W → ℝ) :
    (∑ t, synthesis c t) = size W*c 0 := by
  unfold synthesis
  rw [sum_comm,sum_eq_single_of_mem 0 (mem_univ _) (fun i _ h => by
    rw [← mul_sum,orth h,mul_zero])]
  simp [size,zero_χ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype I] in
theorem diff_parseval (c e : W → ℝ) (h : c 0=e 0) :
    (∑ t,(synthesis c t-synthesis e t)^2) =
      size W * ∑ b ∈ univ.erase 0,(c b-e b)^2 := by
  have z := parseval (fun b => c b-e b)
  have q (t) : synthesis (fun b => c b-e b) t=synthesis c t-synthesis e t := by
    simp [synthesis,sub_mul,sum_sub_distrib]
  simp only [q] at z
  rw [z,← add_sum_erase univ _ (mem_univ (0:W)),h,sub_self,zero_pow (by decide : 2≠0),zero_add]

def nested (F : I → G → W → ℝ) := ∀ x y t,
    (∀ i,F i x t ≤ F i y t) ∨ (∀ i,F i y t ≤ F i x t)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype W] [Fintype I] [Cube W] [AddCommGroup W] in
lemma nested_of {F : I → G → W → ℝ} {r : I → ℝ}
    (h : ∀ i x t,F i x t=0 ∨ F i x t=r i)
    (p : ∀ i,0<r i) [LinearOrder I]
    (u : ∀ i j,i<j → ∀ x t,F i x t≠0 → F j x t≠0) : nested F := by
  intro x y t
  by_contra! w
  obtain ⟨⟨i,li⟩,⟨j,lj⟩⟩ := w
  have g (i) (x y) (z : F i x t < F i y t) : F i x t=0 ∧ F i y t≠0 := by
    rcases h i x t with a|a <;> rcases h i y t with b|b <;>
      constructor <;> linarith [p i]
  obtain ⟨a,b⟩ := g i y x li
  obtain ⟨c,d⟩ := g j x y lj
  rcases lt_trichotomy i j with e|e|e
  · exact u i j e _ _ b c
  · subst j;exact b c
  · exact u j i e _ _ d a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype W] [Cube W] [AddCommGroup W] in
lemma same_sign (a b : I → ℝ)
    (h : (∀ i,a i ≤ b i) ∨ (∀ i,b i ≤ a i)) :
    |(∑ i,a i)-(∑ i,b i)| = ∑ i,|a i-b i| := by
  rw [← sum_sub_distrib]
  rcases h with z|z
  · have n (i) := sub_nonpos.mpr (z i)
    rw [abs_of_nonpos (sum_nonpos (fun i _ => n i))]
    simp only [abs_of_nonpos (n _),sum_neg_distrib]
  · have n (i) := sub_nonneg.mpr (z i)
    rw [abs_of_nonneg (sum_nonneg (fun i _ => n i))]
    simp only [abs_of_nonneg (n _)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] in
lemma stage (c : I → G → W → ℝ) {r : I → ℝ}
    (h : ∀ i x t,synthesis (c i x) t=0 ∨ synthesis (c i x) t=r i)
    (p : ∀ i,0<r i) (u : nested (fun i x t => synthesis (c i x) t))
    (z : ∀ i x y,c i x 0=c i y 0) :
    Builds (Fintype.card W) (fun x y => ∑ i,∑ b ∈ univ.erase 0,(c i x b-c i y b)^2) := by
  let X := fun i x t => r i*synthesis (c i x) t / size W
  refine ⟨W,inferInstance,le_rfl,fun x t => ∑ i, X i x t,fun x y => ?_⟩
  have s (t) : |(∑ i,X i x t)-(∑ i,X i y t)|=∑ i,|X i x t-X i y t| := by
    apply same_sign
    have m (x y) (i : I) (a : synthesis (c i x) t≤ synthesis (c i y) t) :
        X i x t≤X i y t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a (p i).le) (size_pos W).le
    rcases u x y t with q|q
    · exact Or.inl (fun i => m _ _ i (q i))
    · exact Or.inr (fun i => m _ _ i (q i))
  simp only [s]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have d (t) : |X i x t-X i y t|=
      (synthesis (c i x) t-synthesis (c i y) t)^2 / size W := by
    simp only [X,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (size_pos W),abs_of_pos (p i)]
    rcases h i x t with a|a <;> rcases h i y t with b|b <;>
      rw [a,b] <;> simp [abs_of_pos (p i),sq]
  simp only [d,div_eq_mul_inv,← sum_mul]
  rw [diff_parseval _ _ (z i x y)]
  field_simp [(size_pos W).ne']

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube G] [AddCommGroup G] [Fintype I] in
lemma stage_norm (c : G → W → ℝ) {r : ℝ}
    (h : ∀ x t,synthesis (c x) t=0 ∨ synthesis (c x) t=r)
    (z : ∀ x y,c x 0=c y 0) (x y : G) :
    (∑ b ∈ univ.erase 0,(c x b)^2)=(∑ b ∈ univ.erase 0,(c y b)^2) := by
  have g (a : G) : (∑ b,(c a b)^2) = r*c a 0 := by
    apply mul_left_cancel₀ (size_pos W).ne'
    rw [← parseval]
    calc
      _ = ∑ t,r*synthesis (c a) t := by
        refine sum_congr rfl (fun t _ => ?_)
        rcases h a t with e|e <;> rw [e] <;> ring
      _ = _ := by rw [← mul_sum,total_synth];ring
  have d := (g x).trans ((congrArg (r*·) (z x y)).trans (g y).symm)
  rw [← add_sum_erase _ _ (mem_univ (0:W)),← add_sum_erase _ (fun b => (c y b)^2)
    (mem_univ (0:W)),z x y] at d
  exact add_left_cancel d

end
end KStage
end

-- Cancellation
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

variable {G : Type} [AddCommGroup G] [Cube G]

def tax (p : G × G) (r : ℝ) (x y : G) :=
  |r|/2*((dχ p.1 x y)^2+(dχ p.2 x y)^2)-r*dχ p.1 x y*dχ p.2 x y

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma tax_zero (p : G × G) (x y : G) : tax p 0 x y = 0 := by simp [tax]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma tax_pair {a b c d : G} (h : a+b=c+d) {s : ℝ} (hs : 0≤ s) :
    Builds 2 (fun x y => tax (a,b) s x y+tax (c,d) (-s) x y) := by
  let f := fun x => (χ a x-χ b x+ (χ c x+χ d x))/2
  let g := fun x => (χ a x-χ b x- (χ c x+χ d x))/2
  have p (x : G) : (f x=1 ∨ f x= -1) ∧ (g x=1 ∨ g x= -1) := by
    have m : χ a x * χ b x = χ c x * χ d x := by rw [← χ_left,h,χ_left]
    simp only [f,g]
    rcases χ_options a x with y|y <;> rcases χ_options b x with z|z <;>
      rcases χ_options c x with u|u <;> rcases χ_options d x with v|v <;>
      norm_num [y,z,u,v] <;> norm_num [y,z,u,v] at m
  refine ((Builds.sign f (fun x => (p x).1) hs).add
    (Builds.sign g (fun x => (p x).2) hs)).congr fun x y => ?_
  simp only [f,g,tax,dχ,abs_neg,abs_of_nonneg hs]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma tax_step (p q : G × G) (h : p.1+p.2=q.1+q.2) (w : ℝ) :
    Builds 2 (fun x y => tax p w x y + tax q (-w) x y) := by
  rcases le_total 0 w with l|l
  · exact tax_pair h l
  · exact (tax_pair h.symm (neg_nonneg.mpr l)).congr fun x y => by rw [neg_neg,add_comm]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma tax_split (p : G × G) {s t : ℝ} (h : s*t≤0) (l : |s|≤|t|) (x y : G) :
    tax p t x y=tax p (-s) x y + tax p (t+s) x y := by
  have e : |t+s|=|t|-|s| := by
    rcases mul_nonpos_iff.mp h with ⟨a,b⟩|⟨a,b⟩
    · rw [abs_of_nonneg a,abs_of_nonpos b] at l ⊢
      rw [abs_of_nonpos (by linarith : t+s≤0)];ring
    · rw [abs_of_nonpos a,abs_of_nonneg b] at l ⊢
      rw [abs_of_nonneg (by linarith : 0≤t+s)];ring
  unfold tax
  rw [e,abs_neg];ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem balance (s : Finset (G × G)) (w : G × G → ℝ) (z : ∑ p∈s, w p=0)
    {u : G} (h : ∀ p ∈ s, p.1+p.2=u) :
    Builds (2*s.card) (fun x y => ∑ p∈s, tax p (w p) x y) := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simpa using (Builds.zero (G:=G))
    obtain ⟨p,hp,low⟩ := s.exists_min_image (fun i => |w i|) ne
    have g := ih (s.erase p) (erase_ssubset hp)
    have v (r) (hr : r ∈ s.erase p) := h r (mem_of_mem_erase hr)
    have card : s.card = (s.erase p).card +1 := by rw [card_erase_add_one hp]
    rw [← add_sum_erase _ _ hp] at z
    by_cases zero : w p=0
    · rw [zero,zero_add] at z
      apply ((g _ z v).widen (show _ ≤ 2*s.card by omega)).congr
      intro x y
      rw [← add_sum_erase s _ hp,zero,tax_zero,zero_add]
    obtain ⟨q,hq,l⟩ : ∃ q ∈ s.erase p, w p * w q ≤ 0 := by
      by_contra! hn
      have e := sum_nonneg (fun q hq => (hn q hq).le)
      rw [← mul_sum] at e
      have eq : ∑ q ∈ s.erase p,w q= -w p := by linarith only [z]
      rw [eq,mul_neg] at e
      linarith only [e,mul_self_pos.mpr zero]
    let m := fun r => if r=q then w q+w p else w r
    have a : ∑ r ∈ s.erase p,m r=0 := by
      rw [← add_sum_erase _ _ hq] at z ⊢
      have b : ∑ r ∈ (s.erase p).erase q,m r = ∑ r ∈ (s.erase p).erase q,w r := by
        exact sum_congr rfl fun r hr => by simp [m,(mem_erase.mp hr).1]
      rw [b,show m q=w q+w p by simp [m]]
      linarith only [z]
    have eq := tax_step p q ((h p hp).trans (v q hq).symm) (w p)
    apply ((eq.add (g _ a v)).widen (show _ ≤ 2*s.card by omega)).congr
    intro x y
    rw [← add_sum_erase s _ hp,← add_sum_erase (s.erase p) _ hq,
      ← add_sum_erase (s.erase p) _ hq]
    have b : ∑ r ∈ (s.erase p).erase q,tax r (m r) x y =
        ∑ r ∈ (s.erase p).erase q,tax r (w r) x y := by
      exact sum_congr rfl fun r hr => by simp [m,(mem_erase.mp hr).1]
    rw [b,show m q=w q+w p by simp [m],tax_split q l (low q (mem_of_mem_erase hq))]
    ring

variable [Fintype G]

def form (A : G → G → ℝ) (v : G → ℝ) := ∑ i,∑ j,A i j * v i * v j
def load (A : G → G → ℝ) (i : G) := ∑ j, |A i j|
def live (A : G → G → ℝ) : Finset (G × G) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ A p.1 p.2 ≠ 0)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma offdiag (A : G → G → ℝ) (z : ∀ x y, form A (fun i => χ i x)=form A (fun i => χ i y))
    (w : G) :
    (∑ p ∈ live A with p.1+p.2=w, A p.1 p.2) = 0 := by
  by_cases m : w=0
  · apply sum_eq_zero
    intro p h
    obtain ⟨hp,eq⟩ := mem_filter.mp h
    exact ((different (mem_filter.mp hp).2.1) (eq.trans m)).elim
  have n : (∑ x,form A (fun i => χ i x) * χ w x) = 0 := by
    simp only [z _ (0:G),← mul_sum,orth m,mul_zero]
  have b : (∑ x,form A (fun i => χ i x) * χ w x) =
      (∑ p ∈ live A with p.1+p.2=w,A p.1 p.2) * size G := by
    unfold live
    simp only [sum_filter,form,sum_mul]
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [mul_assoc,← mul_sum,← χ_left]
    by_cases h : i+j=w
    · have neq : i≠j := fun e => m (h.symm.trans (by rw [e,Cube.two]))
      by_cases ha : A i j=0
      · simp [ha]
      · simp [h,neq,ha,size,Cube.two,zero_χ]
    · have h' := orth (different h)
      simp [h,h']
  exact (mul_eq_zero.mp (b.symm.trans n)).resolve_right (size_pos G).ne'

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma taxes (A : G → G → ℝ) (sym : ∀ i j,A i j=A j i)
    (diag : ∀ i, 0≤A i i) (x y : G) :
    (∑ p ∈ live A,tax p (A p.1 p.2) x y) =
      Energy (load A) x y - form A (fun i => dχ i x y) := by
  have e : (∑ p ∈ live A,tax p (A p.1 p.2) x y) =
      ∑ p : G × G,tax p (A p.1 p.2) x y := by
    refine sum_subset (subset_univ _) fun ⟨i,j⟩ _ h => ?_
    simp only [live,mem_filter,mem_univ,true_and] at h
    by_cases ne : i=j
    · subst j
      simp only [tax,abs_of_nonneg (diag i)]
      ring
    · have v : A i j=0 := by_contra fun q => h ⟨ne,q⟩
      rw [v,tax_zero]
  have eq : (∑ i,∑ j,|A i j| * dχ j x y ^2)=
      ∑ i,∑ j,|A i j| * dχ i x y ^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym]
  rw [e,Fintype.sum_prod_type]
  have q (i j : G) : tax (i,j) (A i j) x y =
      ((|A i j| * dχ i x y ^2+|A i j| * dχ j x y ^2)/2)-
        A i j*dχ i x y*dχ j x y := by unfold tax;ring
  have e2 (f : G → ℝ) : (∑ i,f i / 2) = (∑ i,f i)/2 := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [q,sum_sub_distrib,sum_add_distrib,e2,eq,Energy,load,sum_mul,form]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem compensate (A : G → G → ℝ) (sym : ∀ i j,A i j=A j i)
    (diag : ∀ i, 0≤A i i) (z : ∀ x y,form A (fun i => χ i x)=form A (fun i => χ i y)) :
    Builds (2*(live A).card) (fun x y => Energy (load A) x y -
      form A (fun i => dχ i x y)) := by
  let s := fun w => (live A).filter (fun p => p.1+p.2=w)
  have d := Builds.variable_sum (s:=univ) (fun w _ =>
    balance (s w) (fun p => A p.1 p.2) (offdiag A z w) (u:=w)
      fun p hp => (mem_filter.mp hp).2)
  have k : ∑ w,2*(s w).card = 2*(live A).card := by
    rw [← mul_sum]
    exact congrArg (2 * ·) (card_eq_sum_card_fiberwise (f:=fun p : G × G => p.1+p.2)
      (s:=live A) (t:=univ) (fun _ _ => mem_univ _)).symm
  rw [k] at d
  apply d.congr
  intro x y
  rw [← taxes A sym diag]
  exact sum_fiberwise (live A) (fun p => p.1+p.2) (fun p => tax p (A p.1 p.2) x y)

end
end KStage
end

-- Selector
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Select

variable {G W I : Type} [Fintype I]
  (J : Finset W) (p : I → W → G) (u : I → I → W → ℝ)

def sites : Finset G := (J ×ˢ (univ : Finset I)).image (fun q => p q.2 q.1)

def links : Finset (G × G) := (J ×ˢ ((univ : Finset I) ×ˢ (univ : Finset I))).image
    (fun q => (p q.2.1 q.1,p q.2.2 q.1))

def val (l : I) (b : W) (a : G) :=
  ∑ i, if p i b=a then u l i b else 0

def A (a c : G) := ∑ b ∈ J, ∑ l,val p u l b a * val p u l b c

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma sym (a c : G) : A J p u a c=A J p u c a :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma diag (a : G) : 0≤ A J p u a a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma carrier : (sites J p).card ≤ J.card*Fintype.card I := by
  unfold sites
  exact card_image_le.trans (by simp)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma member {a : G} {b : W} {l : I} (w : val p u l b a≠0) :
    ∃ i,p i b=a := by
  by_contra z
  apply w
  exact sum_eq_zero fun i _ => by simp [show p i b≠a from fun q => z ⟨i,q⟩]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma hasSite {a c : G} (q : A J p u a c≠0) :
    ∃ b ∈ J,∃ i j,p i b=a ∧ p j b=c := by
  obtain ⟨b,hb,w⟩ := exists_ne_zero_of_sum_ne_zero q
  obtain ⟨l,_,e⟩ := exists_ne_zero_of_sum_ne_zero w
  obtain ⟨i,hi⟩ := member p u (left_ne_zero_of_mul e)
  obtain ⟨j,hj⟩ := member p u (right_ne_zero_of_mul e)
  exact ⟨b,hb,i,j,hi,hj⟩

variable [Fintype G]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma noSite {a : G} (q : a∉sites J p) : load (A J p u) a=0 := by
  apply sum_eq_zero
  intro c _
  apply abs_eq_zero.mpr
  by_contra h
  obtain ⟨b,hb,i,_,e,_⟩ := hasSite J p u h
  exact q (mem_image.mpr ⟨(b,i),by simp [hb],e⟩)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma count : (live (A J p u)).card ≤ J.card*(Fintype.card I*Fintype.card I) := by
  have m : live (A J p u) ⊆ links J p := by
    intro q h
    obtain ⟨b,hb,i,j,e,y⟩ := hasSite J p u (mem_filter.mp h).2.2
    exact mem_image.mpr ⟨(b,i,j),by simp [hb],Prod.ext e y⟩
  exact (card_le_card m).trans (card_image_le.trans (by simp))

def dot (l : I) (b : W) (v : G → ℝ) := ∑ i,u l i b*v (p i b)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma val_sum (l : I) (b : W) (v : G → ℝ) :
    (∑ a,val p u l b a * v a)=dot p u l b v := by
  unfold val dot
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma identity (v : G → ℝ) :
    form (A J p u) v=∑ l,∑ b∈J,(dot p u l b v)^2 := by
  unfold form A
  simp only [sum_mul]
  conv_lhs =>
    arg 2;ext i
    rw [sum_comm]
    arg 2;ext b
    rw [sum_comm]
  rw [sum_comm,sum_comm (s:=univ (α:=I)) (t:=J)]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sq,← val_sum p u l b v,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma val_load (l : I) (b : W) :
    (∑ a, |val p u l b a|)≤∑ i,|u l i b| := by
  apply le_trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp [apply_ite abs]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma slice_load (a : G) (l : I) (b : W) :
    |val p u l b a|≤∑ i, if p i b=a then |u l i b| else 0 := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [apply_ite abs,abs_zero,le_refl]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype G] in
lemma rate (a : G) {B : ℝ} (hp : 0≤B)
    (room : (∑ b∈J,∑ i, if p i b=a then (1:ℝ) else 0)≤2)
    (col : ∀ b∈J,∀ i, (∑ l, |u l i b|) ≤ B) :
    (∑ b∈J,∑ l, |val p u l b a|) ≤ 2*B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right room hp)
  rw [sum_mul]
  apply sum_le_sum
  intro b hb
  refine le_trans (sum_le_sum (fun l _ => slice_load p u a l b)) ?_
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases q : p i b=a
  · simpa [q] using col b hb i
  · simp [q]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma bounded (a : G) {B : ℝ} (hp : 0≤B)
    (room : (∑ b∈J,∑ i, if p i b=a then (1:ℝ) else 0)≤2)
    (col : ∀ b∈J,∀ i,(∑ l, |u l i b|) ≤ B)
    (row : ∀ b∈J,∀ l,(∑ i, |u l i b|) ≤ B) :
    load (A J p u) a ≤ (2*B)*B := by
  have localB (c : G) : |A J p u a c| ≤
      ∑ b∈J,∑ l, |val p u l b a| * |val p u l b c| := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    apply sum_le_sum
    intro b _
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun l => val p u l b a * val p u l b c) univ
  refine (sum_le_sum (fun c _ => localB c)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate J p u a hp room col) hp)
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro b hb
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro l _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((val_load p u l b).trans (row b hb l)) (abs_nonneg _)

variable [AddCommGroup G] [Cube G]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem topUp {C : ℕ} (m : ∀ a, load (A J p u) a≤(C:ℝ)) :
    Builds (sites J p).card (fun x y =>
      Energy (fun b => if b∈sites J p then (C:ℝ) else 0) x y-Energy (load (A J p u)) x y) := by
  have h := Builds.sum (s:=sites J p) (fun a _ => Builds.binary a (sub_nonneg.mpr (m a)))
  rw [mul_one] at h
  refine h.congr fun x y => ?_
  unfold Energy
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a ∈ sites J p,
        ((if a∈sites J p then (C:ℝ) else 0)*dχ a x y ^2 -
          load (A J p u) a*dχ a x y ^2) := by
      exact sum_congr rfl fun i hi => by rw [if_pos hi,sub_mul]
    _ = _ := sum_subset (subset_univ _) (fun i _ hi => by simp [hi,noSite J p u hi])

def overhead (I : Type) [Fintype I] (J : Finset W) := 2*(J.card*(Fintype.card I*Fintype.card I)) + J.card*Fintype.card I

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem pay {C : ℕ} (m : ∀ a, load (A J p u) a≤(C:ℝ))
    (z : ∀ x y,form (A J p u) (fun i => χ i x)=form (A J p u) (fun i => χ i y)) :
    Builds (overhead I J) (fun x y =>
      Energy (fun b => if b∈sites J p then (C:ℝ) else 0) x y-
        form (A J p u) (fun i => dχ i x y)) := by
  have b := compensate (A J p u) (sym J p u) (diag J p u) z
  have h := b.add (topUp J p u m)
  apply (h.widen (add_le_add (Nat.mul_le_mul_left 2 (count J p u)) (carrier J p))).congr
  intro x y
  ring

end Select
end
end KStage
end

-- Scheme
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

structure Scheme (G W I : Type) [AddCommGroup G] [Cube G] [AddCommGroup W] [Cube W]
    [Fintype I] [Fintype W] [Fintype G] (C : ℕ) where
  J : Finset W
  M : Finset W
  split : ∀ f : W → ℝ,
    (∑ b ∈ univ.erase 0, f b) = (∑ b∈M,f b) + ∑ b∈J,f b
  p : I → W → G
  pzero : ∀ i,p i 0=0
  nz : ∀ i b,b∈J → p i b≠0
  nm : ∀ i b,b∈M → p i b≠0
  outer : ∀ i b,b∈M → p i b∉Select.sites J p
  inj : ∀ i j b c,b∈M → c∈M → p i b=p j c → i=j ∧ b=c
  u : I → I → W → ℝ
  single : ∀ l i b,b∈M → i ≠ l → u l i b=0
  n : I → W → ℕ
  sq : ∀ i b,b∈M → u i i b ^2=n i b
  div : ∀ i b,b∈M → n i b=0 ∨ n i b ∣ C
  budget : ∀ a, load (Select.A J p u) a ≤ (C:ℝ)
  r : I → ℝ
  pos : ∀ i,0<r i
  levels : ∀ i x t,
    synthesis (fun b => Select.dot p u i b (fun a => χ a x)) t=0 ∨
    synthesis (fun b => Select.dot p u i b (fun a => χ a x)) t=r i
  nest : nested (fun i x t => synthesis (fun b => Select.dot p u i b
    (fun a => χ a x)) t)

namespace Scheme
variable {G W I : Type} [AddCommGroup G] [Cube G] [AddCommGroup W] [Cube W]
    [Fintype I] [Fintype W] [Fintype G] {C : ℕ} (s : Scheme G W I C)

def push (a : G) := ∑ i,∑ b∈s.M, if s.p i b=a then s.n i b else 0
def bonus (a : G) := if a∈Select.sites s.J s.p then C else 0
def weight (a : G) := s.push a + s.bonus a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma empty_slot {a : G} (h : ∀ i b,b∈s.M → s.p i b≠a) :
    s.push a=0 :=
  sum_eq_zero fun i _ => sum_eq_zero fun b hb => if_neg (h i b hb)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma zero : s.weight 0=0 := by
  have m : 0∉Select.sites s.J s.p := by
    intro r
    obtain ⟨⟨b,i⟩,h,e⟩ := mem_image.mp r
    exact s.nz i b (mem_product.mp h).1 e
  rw [weight,bonus,if_neg m,s.empty_slot s.nm,zero_add]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma selected (i : I) (b : W) (hb : b∈s.M) : s.push (s.p i b)=s.n i b := by
  unfold push
  rw [sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem b hb,if_pos rfl]
  · intro c hc ne
    exact if_neg (fun e => ne (s.inj _ _ _ _ hc hb e).2)
  · intro j _ ne
    exact sum_eq_zero fun c hc => if_neg (fun e => ne (s.inj _ _ _ _ hc hb e).1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma rows : Pack.Rows C s.weight := by
  intro a
  by_cases h : ∃ i,∃ b∈s.M,s.p i b=a
  · obtain ⟨i,b,hb,rfl⟩ := h
    rw [weight,bonus,if_neg (s.outer i b hb),add_zero,s.selected i b hb]
    exact s.div _ _ hb
  push Not at h
  rw [weight,s.empty_slot h,zero_add,bonus]
  split <;> simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma total : (∑ i,∑ b∈s.M,s.n i b) ≤ ∑ a,s.weight a := by
  apply le_trans _ (sum_le_sum (s:=univ) (fun a _ => Nat.le_add_right (s.push a) (s.bonus a)))
  unfold push
  rw [sum_comm (s:=univ (α:=G))]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=univ (α:=G))]
  simp

def spectrum (v : G → ℝ) := ∑ l,∑ b ∈ univ.erase 0, (Select.dot s.p s.u l b v)^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma decompose (v : G → ℝ) :
    s.spectrum v=(∑ a,(s.push a : ℝ)*v a^2)+form (Select.A s.J s.p s.u) v := by
  rw [Select.identity]
  unfold spectrum
  simp only [s.split,sum_add_distrib]
  congr 1
  simp only [push,Nat.cast_sum,sum_mul,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul]
  rw [sum_comm (s:=univ (α:=G))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=univ (α:=G))]
  apply sum_congr rfl
  intro b hb
  have h : Select.dot s.p s.u i b v=s.u i i b*v (s.p i b) :=
    sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by rw [s.single i j b hb ne,zero_mul]
  rw [h,mul_pow,s.sq i b hb,sum_ite_eq,if_pos (mem_univ _)]

def profile (l : I) (x : G) (b : W) := Select.dot s.p s.u l b (fun a => χ a x)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma invariant (l : I) (x y : G) : s.profile l x 0 = s.profile l y 0 := by
  simp only [profile,Select.dot,s.pzero,zero_χ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma constant (x y : G) :
    form (Select.A s.J s.p s.u) (fun i => χ i x) =
    form (Select.A s.J s.p s.u) (fun i => χ i y) := by
  have p : s.spectrum (fun i => χ i x)=s.spectrum (fun i => χ i y) :=
    sum_congr rfl fun l _ =>
      stage_norm (s.profile l) (s.levels l) (s.invariant l) x y
  simp only [s.decompose,bin,add_right_inj] at p
  exact p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma raw : Builds (Fintype.card W) (fun x y => s.spectrum (fun i => dχ i x y)) := by
  apply (stage s.profile s.levels s.pos s.nest s.invariant).congr
  intro x y
  simp only [spectrum,profile,Select.dot,dχ,mul_sub,sum_sub_distrib]

def cost := Fintype.card W+Select.overhead I s.J

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem build : Builds s.cost (Energy (fun i => (s.weight i:ℝ))) := by
  apply (s.raw.add (Select.pay s.J s.p s.u s.budget s.constant)).congr
  intro x y
  rw [s.decompose]
  simp only [weight,bonus,Energy,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,sum_add_distrib]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem obtain_equi [Module F G] (hc : 0<C)
    {r : ℕ} (n : 4*r≤Fintype.card G) (mass : 0 < ∑ i,∑ b∈s.M,s.n i b)
    (cost : 4*r*C*s.cost≤∑ i,∑ b∈s.M,s.n i b) :
    ∃ n m, 2≤n ∧ r*m<n ∧ Equi n m :=
  Pack.amplify s.rows s.zero hc s.build (lt_of_lt_of_le mass s.total) n
    (cost.trans s.total)

end Scheme
end
end KStage
end

-- Marks
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

def MaxSq : ℕ := 2^20
def Capacity : ℕ := 2^24

def Dyadic (v : ℝ) : Prop := ∃ n : ℕ, v^2=(n:ℝ) ∧ n≤MaxSq ∧ (n=0 ∨ n ∣ Capacity)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma Dyadic.zero : Dyadic 0 := ⟨0,by simp,by omega,Or.inl rfl⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma Dyadic.neg {v : ℝ} (h : Dyadic v) : Dyadic (-v) := by
  simpa [Dyadic] using h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma Dyadic.bound {v : ℝ} (h : Dyadic v) : |v| ≤ 1024 := by
  obtain ⟨n,p,q,_⟩ := h
  have a : (n:ℝ) ≤ 1024^2 := by
    norm_num [MaxSq] at q ⊢
    exact_mod_cast q
  rw [abs_le]
  constructor <;> nlinarith

variable {H Z : Type} [AddCommGroup H] [Cube H] [AddCommGroup Z] [Cube Z]

def raw (D : Finset H) (b : H) := ∑ x∈D,χ b x

structure Mark (H Z : Type) [AddCommGroup H] [Cube H] [AddCommGroup Z] [Cube Z]
    (d : ℕ) where
  sets : Finset (H × Z)
  count : sets.card=d^2
  ok : Set.InjOn (Prod.fst : H × Z → H) (sets : Set (H × Z))
  pos : 0<d
  good : ∀ b,b≠0 → Dyadic (raw sets b/(d:ℝ))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma raw_shift (D : Finset H) (b t : H) :
    raw (D.image (fun x => x+t)) b = raw D b*χ b t := by
  rw [raw,raw,sum_image,sum_mul]
  · exact sum_congr rfl fun x _ => χ_add _ _ _
  exact fun _ _ _ _ h => add_right_cancel h

variable [Fintype H] [Fintype Z]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype Z] [AddCommGroup Z] [Cube Z] in
lemma raw_total (D : Finset H) : ∑ b,raw D b^2=size H * D.card := by
  have p := parseval (fun x : H => if x∈D then 1 else 0)
  have f (b) : synthesis (fun x => if x∈D then 1 else 0) b = raw D b := by
    simp only [synthesis,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      univ_inter,raw,χ_symm b]
  have v : (∑ x,((if x∈D then 1 else 0):ℝ)^2)=D.card := by
    simp [ite_pow]
  simp only [f,v] at p
  exact p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype Z] [AddCommGroup Z] [Cube Z] in
lemma raw_recover (D : Finset H) (x : H) :
    synthesis (raw D) x = if x∈D then size H else 0 := by
  have m : raw D = coeff (fun y => if y∈D then 1 else 0) := by
    funext i
    simp only [coeff,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,raw]
  rw [m,synthesis,invert,mul_ite,mul_one,mul_zero]

def slot (H Z : Type) [AddCommGroup Z] [Fintype H] [Fintype Z] :=
    (univ : Finset (H × Z)).filter (fun b => b.2 ≠ 0)
def hub (H Z : Type) [AddCommGroup H] [AddCommGroup Z] [Fintype H] [Fintype Z] :=
    (univ.erase (0:H)).image (fun a => (a,(0:Z)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube H] [Cube Z] in
lemma split_slots (f : H × Z → ℝ) :
    (∑ b∈univ.erase 0, f b)= (∑ b∈slot H Z,f b)+∑ b∈hub H Z, f b := by
  have eq : hub H Z=(univ.erase 0).filter (fun b : H × Z => b.2=0) := by
    ext ⟨x,y⟩;simp [hub,Prod.mk_eq_zero];tauto
  have h : slot H Z=(univ.erase 0).filter (fun b : H × Z => b.2≠0) := by
    ext ⟨x,y⟩;simp [slot,Prod.mk_eq_zero];tauto
  rw [eq,h,add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

namespace Mark
variable {d : ℕ} (m : Mark H Z d)

def base := m.sets.image Prod.fst
def scale (b : H × Z) := raw m.sets b / (d:ℝ)
def amount (b : H × Z) : ℕ := if h : b=0 then 0 else (m.good b h).choose

def shift (t : H) : Mark H Z d where
  sets := m.sets.image (fun x => x+(t,0))
  count := (card_image_of_injOn (fun _ _ _ _ h => add_right_cancel h)).trans m.count
  ok := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg (· + (t,(0:Z))) (m.ok hi hj (add_right_cancel h))
  pos := m.pos
  good := by
    intro b hb
    have h : raw (m.sets.image (fun x => x+(t,0))) b=raw m.sets b*χ b (t,0) := by
      rw [raw,raw,sum_image (fun _ _ _ _ e => add_right_cancel e),sum_mul]
      exact sum_congr rfl fun x _ => χ_add _ _ _
    rw [h]
    rcases χ_options b (t,0) with h|h
    · rw [h,mul_one];exact m.good _ hb
    rw [h,mul_neg_one,neg_div];exact (m.good _ hb).neg

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype H] [Fintype Z] in
lemma count_base : m.base.card=d^2 := (card_image_of_injOn m.ok).trans m.count

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype H] [Fintype Z] in
lemma raw_base (a : H) : raw m.sets (a,0) = raw m.base a := by
  rw [base,raw,raw,sum_image m.ok]
  exact sum_congr rfl fun ⟨x,y⟩ _ => by rw [χ_prod,zero_χ,mul_one]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype H] [Fintype Z] in
lemma credit {b : H × Z} (h : b≠0) :
    m.scale b ^ 2=m.amount b ∧ (m.amount b=0 ∨ m.amount b ∣ Capacity) := by
  rw [amount,dif_neg h]
  exact ⟨(m.good b h).choose_spec.1,(m.good b h).choose_spec.2.2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma energy : (∑ b∈slot H Z,m.amount b)*d^2 =
    Fintype.card H*(Fintype.card Z-1)*d^2 := by
  have total := raw_total m.sets
  rw [m.count] at total
  have sub : (∑ b : H × Z,raw m.sets b ^2) =
      (∑ b∈slot H Z,raw m.sets b ^2) + size H * ((d^2:ℕ):ℝ) := by
    rw [← m.count_base,← raw_total]
    have q : univ.filter (fun b : H × Z => b.2=0) =
        (univ : Finset H).image (fun a => (a,(0:Z))) := by ext ⟨x,y⟩; simp [eq_comm]
    rw [← sum_filter_add_sum_filter_not univ (fun b : H × Z => b.2=0),q,
      sum_image (by exact fun x _ y _ e => congrArg Prod.fst e),add_comm]
    simp only [m.raw_base,slot,ne_eq]
  have key (b) (h : b ∈ slot H Z) : raw m.sets b ^2 = (m.amount b:ℝ) * d^2 := by
    have hb : b≠0 := fun e => (mem_filter.mp h).2 (congrArg Prod.snd e)
    rw [← (m.credit hb).1,scale,← mul_pow,div_mul_cancel₀ _ (by exact_mod_cast m.pos.ne')]
  rw [sum_congr rfl key,← sum_mul,total] at sub
  simp only [size,Fintype.card_prod,Nat.cast_mul,Nat.cast_pow,← Nat.cast_sum] at sub
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub
    (show 1≤Fintype.card Z from Fintype.card_pos),Nat.cast_one]
  linarith only [sub]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma mass : ∑ b∈slot H Z,m.amount b = Fintype.card H*(Fintype.card Z-1) :=
  Nat.eq_of_mul_eq_mul_right (Nat.pow_pos m.pos) m.energy

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma atom (y : H × Z) :
    synthesis m.scale y = if y∈m.sets then size (H × Z)/d else 0 := by
  have h : synthesis m.scale y = synthesis (raw m.sets) y / d := by
    unfold synthesis scale
    rw [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun b _ => by rw [div_eq_mul_inv,mul_right_comm]
  rw [h,raw_recover,ite_div,zero_div]
  split <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma floor (y : H × Z) :
    (∑ b : H × Z, (if b.2=0 then size Z*m.scale b else 0)*χ b y) =
      if y.1∈m.base then size (H × Z)/d else 0 := by
  obtain ⟨x,z⟩ := y
  rw [Fintype.sum_prod_type]
  simp only [ite_mul,zero_mul,Fintype.sum_ite_eq',χ_prod,zero_χ,mul_one,scale,
    m.raw_base]
  have e : (∑ a, size Z*(raw m.base a/d)*χ a x)=size Z/d*synthesis (raw m.base) x := by
    rw [synthesis,mul_sum]
    exact sum_congr rfl fun b _ => by ring
  rw [e,raw_recover,mul_ite,mul_zero]
  simp only [size,Fintype.card_prod,Nat.cast_mul]
  ring_nf

end Mark
end
end KStage
end

-- Planes
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Planes

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma hub_mem {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    {b : A × B} (h : b∈hub A B) : ∃ a : A,a≠0 ∧ (a, (0:B))=b := by
  obtain ⟨a,q,rfl⟩ := mem_image.mp h
  exact ⟨a,(mem_erase.mp q).1,rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma sites_mem {A B T : Type} [Fintype T] {J : Finset B} {f : T → B → A} {a : A}
    (h : a∈Select.sites J f) : ∃ b∈J,∃ t,f t b=a := by
  obtain ⟨⟨b,t⟩,q,eq⟩ := mem_image.mp h
  exact ⟨b,(mem_product.mp q).1,t,eq⟩

abbrev H (K : Type) := K × K
abbrev W (K Z : Type) := H K × Z
abbrev V (K Z I : Type) := H K × K × (I → Z)
variable {K Z I : Type} [Field K] [Cube K] [Balanced K] [Fintype K]
  [AddCommGroup Z] [Cube Z] [Fintype Z] [Fintype I] (c : I ↪ K)

def slope (x : K) (d : H K) := d.1*x+d.2*x^2

def p (i : I) (b : W K Z) : V K Z I :=
  (b.1,slope (c i) b.1,fun j => if i=j then b.2 else 0)

def view (i : I) (x : V K Z I) : W K Z :=
  ((x.1.1 + c i*x.2.1,x.1.2+(c i)^2*x.2.1),x.2.2 i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] [Fintype Z] in
lemma feature (b : W K Z) (i : I) (x : V K Z I) :
    χ (p c i b) x=χ b (view c i x) := by
  rcases b with ⟨⟨a,b⟩,z⟩
  rcases x with ⟨⟨r,s⟩,t,v⟩
  have h : bit (fun j => if i=j then z else (0:Z)) v=bit z (v i) := by
    change (∑ j,bit (if i=j then z else (0:Z)) (v j))=_
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [Ne.symm hj,zero_b])]
    simp
  simp only [p,view,slope,χ_prod,χ_left,χ_add]
  simp only [χ,Balanced.mul,h]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube Z] [Balanced K] [Fintype K] [Fintype Z] [Fintype I] in
lemma pzero (i : I) : p c i (0:W K Z)=0 := by
  simp [p,slope,Prod.mk_eq_zero,funext_iff]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube Z] [Balanced K] [Fintype I] in
lemma nz (i : I) (b : W K Z) (h : b∈hub (H K) Z) : p c i b ≠0 := by
  obtain ⟨a,ha,rfl⟩ := hub_mem h
  exact fun e => ha (congrArg (Prod.fst : V K Z I → _) e)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube Z] [Balanced K] [Fintype I] in
lemma nm (i : I) (b : W K Z) (h : b∈slot (H K) Z) : p c i b ≠0 := by
  intro e
  have v : (p c i b).2.2 i=0 := by rw [e];rfl
  exact (mem_filter.mp h).2 (by simpa [p] using v)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube Z] [Balanced K] in
lemma outer (i : I) (b : W K Z) (h : b∈slot (H K) Z) :
    p c i b∉Select.sites (hub (H K) Z) (p c) := by
  intro e
  obtain ⟨a,ha,j,eq⟩ := sites_mem e
  obtain ⟨d,_,rfl⟩ := hub_mem ha
  have v : (p c j (d,(0:Z))).2.2 i=(p c i b).2.2 i :=
    congrArg (fun x : V K Z I => x.2.2 i) eq
  exact (mem_filter.mp h).2 (by simpa [p] using v.symm)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Cube Z] [Balanced K] [Fintype I] in
lemma inj (i j : I) (b a : W K Z) (h : b∈slot (H K) Z)
    (_ : a∈slot (H K) Z) (e : p c i b=p c j a) : i=j ∧ b=a := by
  have y : (p c i b).2.2 i=(p c j a).2.2 i := by rw [e]
  by_cases q : j=i
  · subst j; exact ⟨rfl,Prod.ext (congrArg (Prod.fst : V K Z I → _) e) (by simpa [p] using y)⟩
  exact ((mem_filter.mp h).2 (by simpa [p,q] using y)).elim

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Balanced K] [Fintype K] in
lemma collision {x y : K} {a : H K} (n : x≠y) (e : slope x a=slope y a) :
    a.1+a.2*(x+y)=0 := by
  have h : (a.1+a.2*(x+y))*(x-y)=0 := by
    rw [show (a.1+a.2*(x+y))*(x-y)=slope x a-slope y a by unfold slope; ring,e,sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr n)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Balanced K] [Fintype K] in
lemma two (a : H K) (nz : a≠0) (v : K) :
    (univ.filter (fun i => slope (c i) a=v)).card ≤ 2 := by
  let s := univ.filter (fun i => slope (c i) a=v)
  by_cases b : ∃ i∈s,∃ j∈s,i≠j
  · obtain ⟨i,hi,j,hj,n⟩ := b
    have m : s ⊆ {i,j} := by
      intro l hl
      by_cases q : i=l
      · simp [q]
      have z := collision (c.injective.ne n) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have t := collision (c.injective.ne q) ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
      have w : a.2 ≠ 0 := fun e => nz (Prod.ext (by simpa [e] using z) e)
      have r := c.injective (add_left_cancel (mul_left_cancel₀ w (add_left_cancel (z.trans t.symm))))
      simp [r]
    exact (card_le_card m).trans (by simp [n])
  · apply le_trans _ (by decide : 1≤2)
    exact card_le_one.mpr (fun i hi j hj => by_contra fun h => b ⟨i,hi,j,hj,h⟩)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma hub_sum {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    (∑ b∈hub A B,f b) = ∑ a, if a=0 then 0 else f (a,0) := by
  rw [hub,sum_image (fun _ _ _ _ e => congrArg (Prod.fst : A × B → A) e)]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ (0:A)),if_pos rfl,zero_add]
  exact sum_congr rfl fun a h => (if_neg (mem_erase.mp h).1).symm

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma hub_count {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] :
    (hub A B).card ≤ Fintype.card A :=
  card_image_le.trans (by simp)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Balanced K] [Cube Z] in
lemma room (a : V K Z I) :
    (∑ b∈hub (H K) Z,∑ i, if p c i b=a then (1:ℝ) else 0)≤2 := by
  rw [hub_sum]
  rw [sum_eq_single_of_mem a.1 (mem_univ _)]
  · split
    · norm_num
    next z =>
      let T := univ.filter (fun i => slope (c i) a.1=a.2.1)
      have v : (∑ i,if p c i (a.1,(0:Z))=a then (1:ℝ) else 0)≤
          ∑ i∈T,(1:ℝ) := by
        rw [show T=univ.filter (fun i => slope (c i) a.1=a.2.1) from rfl,sum_filter]
        apply sum_le_sum
        intro i _
        split
        · next h =>
          rw [if_pos (show slope (c i) a.1=a.2.1 from congrArg
            (fun q : V K Z I => q.2.1) h)]
        · split <;> norm_num
      apply v.trans
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast two c _ z a.2.1
  
  · intro d _ ne
    split
    · rfl
    exact sum_eq_zero (fun i _ => by
      rw [if_neg (show p c i (d,(0:Z))≠a from
        fun e => ne (congrArg (Prod.fst : V K Z I → H K) e))])

end Planes
end
end KStage
end

-- Curve
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Curve

open Polynomial
variable {K : Type} [Field K] [CharP K 2] [Cube K] [Fintype K]

variable {n : ℕ}
def code (c : Fin (n + 1) → K) : K →+ K :=
  AddMonoidHom.mk' (fun x => ∑ i,c i*x^(2^i.val)) (by
    intro x y
    simp only [add_pow_char_pow x y 2,mul_add,sum_add_distrib])

def poly (b : K) (c : Fin (n + 1) → K) : K[X] :=
  C b + ∑ i,C (c i) * X^(2^i.val)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [CharP K 2] [Cube K] [Fintype K] in
lemma poly_ne {b : K} {c : Fin (n + 1) → K} (h : b≠0 ∨ c≠0) : poly b c≠0 := by
  intro e
  have t (j : ℕ) := congrArg (fun p : K[X] => p.coeff j) e
  simp only [poly,coeff_add,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at t
  rcases h with h|h
  · apply h
    simpa [eq_comm (a:=0)] using t 0
  · apply h
    ext i
    have m := t (2^i.val)
    rw [sum_eq_single_of_mem i (mem_univ i)] at m
    · simpa [coeff_C] using m
    · exact fun j _ hji => if_neg (fun e' =>
        hji (Fin.ext (Nat.pow_right_injective (le_refl 2) e').symm))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [CharP K 2] [Cube K] [Fintype K] in
lemma degree_bound (b : K) (c : Fin (n + 1) → K) : (poly b c).natDegree ≤ 2^n := by
  apply natDegree_add_le_of_degree_le (by simp)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] in
lemma count_roots {b : K} {c : Fin (n + 1) → K} (h : b≠0 ∨ c≠0) :
    (univ.filter (fun x => b+code c x=0)).card ≤ 2^n := by
  apply le_trans _ ((poly b c).roots.toFinset_card_le.trans
    ((card_roots' _).trans (degree_bound b c)))
  apply card_le_card
  intro x hx
  rw [Multiset.mem_toFinset,mem_roots (poly_ne h)]
  simpa only [IsRoot,poly,eval_add,eval_C,eval_finsetSum,eval_mul,eval_pow,eval_X]
    using (show b+∑ i,c i*x^(2^i.val)=0 from (mem_filter.mp hx).2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [CharP K 2] in
lemma subgroup {L : K →+ K} {b : K} {x : K} (h : b+L x=0) :
    (univ.filter (fun y => b+L y=0)).card ∣ Fintype.card K := by
  have eq : univ.filter (fun y => b+L y=0) =
      (univ.filter (fun y => L y=0)).image (fun y => x+y) := by
    ext y
    rw [mem_image,mem_filter]
    constructor
    · intro p
      refine ⟨y+x,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [add_comm x,self_move]⟩
      rw [map_add,show L y=L x from add_left_cancel (p.2.trans h.symm),Cube.two]
    rintro ⟨z,q,rfl⟩
    exact ⟨mem_univ _,by rw [map_add,(mem_filter.mp q).2,add_zero,h]⟩
  have p := L.ker.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype] at p
  rw [eq,card_image_of_injOn (fun _ _ _ _ h => add_left_cancel h)]
  simpa only [AddMonoidHom.mem_ker] using p

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [CharP K 2] in
lemma sub_sum (L : K →+ K) (a b : K) {R : Finset K}
    (hr : R=univ.filter (fun y => b+L y=0))
    (h : raw R a≠0) (x : K) (hx : x∈R) : raw R a=R.card * χ a x := by
  have m (y : K) (hy : y∈R) : χ a y=χ a x := by
    have l : L y=L x :=
      add_left_cancel ((mem_filter.mp (hr ▸ hy)).2.trans (mem_filter.mp (hr ▸ hx)).2.symm)
    have eq : R.image (fun z => z+(x+y))=R := by
      have p (z) : z∈R ↔ z+(x+y)∈R := by
        simp [hr,map_add,l,Cube.two]
      ext z
      rw [mem_image]
      constructor
      · rintro ⟨c,hc,rfl⟩;exact (p _).mp hc
      intro hz
      exact ⟨_, (p _).mp hz,self_move _ _⟩
    have q := raw_shift R a (x+y)
    rw [eq] at q
    have e : χ a (x+y)=1 := mul_left_cancel₀ h (q.symm.trans (mul_one _).symm)
    rw [χ_add] at e
    exact mul_left_cancel₀ (show χ a x≠0 from
      fun q => by rw [q,zero_mul] at e;exact zero_ne_one e) (e.trans (χ_sq a x).symm)
  rw [raw,sum_congr rfl m,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma dyadic (a b : K) (c : Fin 11 → K) (h : a≠0 ∨ b≠0 ∨ c≠0) :
    Dyadic (raw (univ.filter (fun y => b+code c y=0)) a) := by
  by_cases p : b≠0 ∨ c≠0
  · let R := univ.filter (fun y => b+code c y=0)
    by_cases z : raw R a=0
    · change Dyadic (raw R a); rw [z];exact Dyadic.zero
    obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero z
    have dv : R.card ∣ Fintype.card K := subgroup (mem_filter.mp hx).2
    obtain ⟨t,_,ct⟩ := FiniteField.card K 2
    rw [ct] at dv
    obtain ⟨n,_,hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
    have bd := count_roots (n := 10) p
    have le : n≤10 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hn ▸ bd)
    refine ⟨R.card^2,?_,Nat.pow_le_pow_left bd _,Or.inr ?_⟩
    · change raw R a ^2=_
      rw [sub_sum (code c) a b rfl z x hx,mul_pow,bin,mul_one,Nat.cast_pow]
    · rw [hn,← pow_mul];exact Nat.pow_dvd_pow 2 (show n*2≤24 by omega)
  push Not at p
  obtain ⟨rfl,rfl⟩ := p
  have z : a≠0 := h.resolve_right (by simp)
  have l : code (0 : Fin 11 → K)=0 := by ext; simp [code]
  simpa [raw,l,orth z] using Dyadic.zero

abbrev Domain (K : Type) := (K × K) × (Fin 11 → K)

def curve (x y : K) : Domain K := ((x,y),fun i => x^(2^i.val)*y)

variable [Balanced K]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] in
lemma at_curve (a b : K) (c : Fin 11 → K) (x y : K) :
    χ ((a,b),c) (curve x y)=χ a x * χ (b+code c x) y := by
  have e : bit c (fun i : Fin 11 => x^(2^i.val)*y) = bit (code c x) y := by
    change (∑ i,bit (c i) (x^(2^i.val)*y))=bit (∑ i,c i*x^(2^i.val)) y
    simp only [Balanced.mul]
    let f := AddMonoidHom.mk' (fun i => bit i y) (fun a b => badd a b y)
    exact (map_sum f (fun i : Fin 11 => c i*x^(2^i.val)) univ).symm
  rw [curve,χ_prod,χ_prod,χ_left,mul_assoc]
  exact congrArg (χ a x * ·) (congrArg (χ b y * ·) (congrArg sign e))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma cap (v : Domain K) (h : v ≠ 0) :
    Dyadic ((∑ x,∑ y, χ v (curve x y))/size K) := by
  obtain ⟨⟨a,b⟩,c⟩ := v
  have eq (x : K) : (∑ y,χ ((a,b),c) (curve x y)) =
      if b+code c x=0 then χ a x * size K else 0 := by
    simp only [at_curve,← mul_sum]
    by_cases z : b+code c x=0
    · simp [z,zero_χ,size]
    · rw [if_neg z,orth z,mul_zero]
  rw [sum_congr rfl (fun x _ => eq x),← sum_filter,← sum_mul,mul_div_cancel_right₀ _
    (size_pos K).ne']
  exact dyadic a b c (by by_contra! t; exact h (Prod.ext (Prod.ext t.1 t.2.1) t.2.2))

end Curve
end
end KStage
end

-- Projected
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Curve

variable {H Z K : Type} [AddCommGroup H] [Cube H] [Fintype H]
  [AddCommGroup Z] [Cube Z] [Fintype Z]
  [Field K] [CharP K 2] [Cube K] [Balanced K] [Fintype K]

omit [Fintype H] [Fintype Z] in
def projected (p : Domain K →+ H × Z) (sur : Function.Surjective p)
    (key : ∀ x y x' y', (p (curve x y)).1=(p (curve x' y')).1 → x=x' ∧ y=y') :
    Mark H Z (Fintype.card K) where
  sets := univ.image (fun q : K × K => p (curve q.1 q.2))
  count := by
    rw [card_image_of_injOn,card_univ,Fintype.card_prod,pow_two]
    intro x _ y _ e
    exact Prod.ext (key _ _ _ _ (congrArg Prod.fst e)).1 (key _ _ _ _ (congrArg Prod.fst e)).2
  pos := Fintype.card_pos
  ok := by
    intro x hx y hy e
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hy
    obtain ⟨rfl,rfl⟩ := key i j u v e
    rfl
  good := by
    intro b h
    rw [raw,sum_image,Fintype.sum_prod_type]
    · have eq (x y : K) : χ b (p (curve x y))=χ (adj p b) (curve x y) := by
        rw [χ_symm b,← adj_eq,χ_symm]
      simp only [eq]
      exact cap _ (adj_ne sur h)
    intro x _ y _ e
    exact Prod.ext (key _ _ _ _ (congrArg Prod.fst e)).1 (key _ _ _ _ (congrArg Prod.fst e)).2

variable [Module F H] [Module F Z] [Module F K]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem mark (h₁ : Fintype.card K ^ 2 ≤ Fintype.card H)
    (h₂ : Fintype.card H * Fintype.card Z ≤ Fintype.card K ^ 13) :
    Nonempty (Mark H Z (Fintype.card K)) := by
  have n : Fintype.card (K × K) ≤ Fintype.card H := by
    rw [Fintype.card_prod,← sq];exact h₁
  rw [bit_card (K × K),bit_card H] at n
  have a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp n
  let B := Fin (Module.finrank F H - Module.finrank F (K × K)) → F
  have m : Fintype.card ((K × K) × B) = Fintype.card H := by
    rw [Fintype.card_prod,bit_card (K × K),bit_card H]
    simp only [B,Fintype.card_fun,Fintype.card_fin,F,ZMod.card,← pow_add,Nat.add_sub_of_le a]
  have l : Fintype.card (B × Z) ≤ Fintype.card (Fin 11 → K) := by
    rw [Fintype.card_prod,Fintype.card_fun (α:=Fin 11) (β:=K),Fintype.card_fin]
    rw [← m,Fintype.card_prod,Fintype.card_prod,← sq,show (13:ℕ)=2+11 by decide,
      pow_add,mul_assoc] at h₂
    exact le_of_mul_le_mul_left h₂ (Nat.pow_pos Fintype.card_pos)
  let f := equivCard m
  obtain ⟨g,sg⟩ := project (G:=Fin 11 → K) (H:=B × Z) l
  let p := AddMonoidHom.mk' (fun v : Domain K => (f (v.1,(g v.2).1),(g v.2).2))
    (by
      intro x y
      apply Prod.ext
      · exact (congrArg (fun r : B × Z => f (x.1+y.1,r.1)) (map_add g x.2 y.2)).trans
          (map_add f (x.1,(g x.2).1) (y.1,(g y.2).1))
      · exact congrArg (Prod.snd : B × Z → Z) (map_add g x.2 y.2))
  refine ⟨projected p ?_ ?_⟩
  · rintro ⟨y,z⟩
    obtain ⟨⟨q,b⟩,rfl⟩ := f.surjective y
    obtain ⟨r,hr⟩ := sg (b,z)
    exact ⟨(q,r),by simp [p,hr]⟩
  intro x y u v h
  change f ((x,y),_) = f ((u,v),_) at h
  exact Prod.mk.inj (congrArg Prod.fst (f.injective h))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma from_powers {t : ℕ} (ht : t≠0)
    (h₁ : (2^t)^2 ≤ Fintype.card H)
    (h₂ : Fintype.card H * Fintype.card Z ≤ (2^t)^13) :
    Nonempty (Mark H Z (2^t)) := by
  rw [← card_GF ht] at h₁ h₂ ⊢
  exact mark (K:=GF t) h₁ h₂

end Curve
end
end KStage
end

-- Gates
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Planes

variable {K Z I : Type} [Field K] [Cube K] [Fintype K]
  [AddCommGroup Z] [Cube Z] [Fintype I] (c : I ↪ K)
  {d : I → ℕ} (m : ∀ i,Mark (H K) Z (d i))

def align (a b : H K) (v : K) : Prop :=
  a.2 - b.2 = v * (a.1-b.1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Fintype K] in
lemma reverse (a b : H K) (v w : K) (p : align a b (v+w)) :
    align b a (w+v) := by
  unfold align at *
  rw [show b.2-a.2= -(a.2-b.2) by ring,p]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Cube K] [Fintype K] [Fintype I] [Cube Z] in
lemma coincide (i j : I) (x : V K Z I) (t : W K Z) :
    align (view c i x+t).1 (view c j x+t).1 (c i+c j) := by
  simp only [align,view,Prod.fst_add,Prod.snd_add]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma shifted {U : Type} [AddCommGroup U] [Cube U] {q : U} {d : ℕ} {b : Mark U Z d} (t : U)
    (h : q∈(b.shift t).base) :
    ∃ a ∈ b.base,q = a+t := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  obtain ⟨r',e,rfl⟩ := mem_image.mp hr
  exact ⟨r'.1,mem_image.mpr ⟨r',e,rfl⟩,rfl⟩

def avoids (c : I ↪ K) (s : Finset I) (m : ∀ i,Mark (H K) Z (d i)) :=
  ∀ i∈s, ∀ j∈s,i≠j → ∀ a∈(m i).base,∀ b∈(m j).base, ¬align a b (c i+c j)

def forbid (v : K) (a b : H K) := b.2 + v*(a.1-b.1)-a.2

def banned (s : Finset I) (i : I) :=
  s.biUnion fun j => ((m i).base ×ˢ (m j).base).image
    fun p => forbid (c i+c j) p.1 p.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype I] [Fintype K] in
lemma banned_size {M : ℕ} (upper : ∀ i,d i ^2≤M) (s : Finset I) (i : I) :
    (banned c m s i).card ≤ s.card*(M*M) := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j _
  apply card_image_le.trans
  rw [card_product, Mark.count_base,Mark.count_base]
  exact Nat.mul_le_mul (upper _) (upper _)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma fresh {M : ℕ} (upper : ∀ i,d i ^2≤M)
    (big : Fintype.card I*(M*M) < Fintype.card K) (s : Finset I) (i : I) :
    ∃ t : K, t∉banned c m s i := by
  by_contra! h
  have q := card_le_card (show univ ⊆ banned c m s i from fun j _ => h j)
  rw [card_univ] at q
  exact (not_le.mpr big) (q.trans ((banned_size c m upper s i).trans
    (Nat.mul_le_mul_right _ (card_le_univ _))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype I] [Fintype K] in
lemma distinct {s : Finset I} {i : I} {t : K} (ht : t∉banned c m s i)
    {j} (hj : j∈s) {a b} (ha : a∈((m i).shift (0,t)).base) (hb : b∈(m j).base) :
    ¬align a b (c i+c j) := by
  obtain ⟨v,hv,rfl⟩ := shifted _ ha
  intro q
  apply ht
  have l : forbid (c i+c j) v b=t := by
    simp only [align,Prod.fst_add,Prod.snd_add,add_zero] at q
    unfold forbid
    rw [← q]
    ring
  exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨(v,b),mem_product.mpr ⟨hv,hb⟩,l⟩⟩

include m in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma disjoint {M : ℕ} (upper : ∀ i,d i ^2≤M)
    (big : Fintype.card I*(M*M) < Fintype.card K) (s : Finset I) :
    ∃ v : ∀ i,Mark (H K) Z (d i), avoids c s v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨m,by simp [avoids]⟩
  | @insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨t,ht⟩ := fresh c v upper big s i
    let u := fun j => if j=i then (v j).shift (0,t) else v j
    refine ⟨u,?_⟩
    intro j hj l hl ne a ha b hb
    rcases mem_insert.mp hj with rfl|r
    · have hli := ne.symm
      simp only [u,if_pos rfl,if_neg hli] at ha hb
      exact distinct c v ht ((mem_insert.mp hl).resolve_left hli) ha hb
    have ji : j≠i := fun e => hi (e ▸ r)
    simp only [u,if_neg ji] at ha
    rcases mem_insert.mp hl with rfl|q
    · simp only [u,if_pos rfl] at hb
      exact fun e => distinct c v ht r hb ha (reverse _ _ _ _ e)
    have li : l≠i := fun e => hi (e ▸ q)
    simp only [u,if_neg li] at hb
    exact hv j r l q ne a ha b hb

end Planes
end
end KStage
end

-- Levels
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Planes

variable {K Z I : Type} [Field K] [Cube K] [Balanced K] [Fintype K]
  [AddCommGroup Z] [Cube Z] [Fintype Z] [Fintype I] [LinearOrder I] (c : I ↪ K)
  {d : I → ℕ} (m : ∀ i,Mark (H K) Z (d i))

def u (l i : I) (b : W K Z) :=
  if i=l then (m i).scale b
  else if i<l then ((d i:ℝ)/d l) *
    (if b.2=0 then size Z * (m i).scale b else 0) else 0

def gap (Z : Type) [Fintype Z] (K : Type) [Fintype K] (d : I → ℕ) (l : I) : ℝ :=
  size (W K Z) / d l

def hit (l i : I) (y : W K Z) : Prop :=
  (i=l ∧ y∈(m i).sets) ∨ (i<l ∧ y.1∈(m i).base)

def liveOn (l : I) (x : V K Z I) (t : W K Z) : Prop :=
  ∃ i, hit m l i (view c i x+t)

def signal (l : I) (x : V K Z I) (t : W K Z) :=
  synthesis (fun b => Select.dot (p c) (u m) l b (fun a => χ a x)) t

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Fintype K] [Balanced K] [Fintype Z] [Fintype I] in
lemma from_hit {i l : I} {y : W K Z} (e : hit m l i y) :
    i ≤ l ∧ y.1∈(m i).base := by
  rcases e with ⟨rfl,h⟩|⟨a,b⟩
  · refine ⟨le_rfl,?_⟩
    exact (show ∀ (U : Type) [AddCommGroup U] [Cube U] {d} (q : Mark U Z d) z,
        z∈q.sets → z.1∈q.base from fun _ _ _ _ _ z g => mem_image.mpr ⟨z,g,rfl⟩) _ (m i) y h
  exact ⟨a.le,b⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Balanced K] [Fintype I] in
lemma term (l i : I) (y : W K Z) :
    (∑ b,u m l i b*χ b y)=if hit m l i y then gap Z K d l else 0 := by
  rcases lt_trichotomy i l with lt|eq|gt
  · have p : (∑ b,u m l i b*χ b y) =
        ((d i:ℝ)/d l) * (∑ b : W K Z,
          (if b.2=0 then size Z*(m i).scale b else 0) * χ b y) := by
      simp only [u,if_neg lt.ne,if_pos lt,mul_sum,mul_assoc]
    rw [p,(m i).floor]
    have h : (d i:ℝ)≠0 := by exact_mod_cast (m i).pos.ne'
    simp only [hit,lt.ne,lt,false_and,true_and,false_or,gap]
    split
    · unfold W;field_simp
    · rw [mul_zero]
  · subst i
    simp only [u]
    change synthesis (m l).scale y=_
    rw [(m l).atom]
    simp [hit,gap]
  simp [hit,u,gt.ne',not_lt.mpr gt.le]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma evaluate (a : avoids c univ m) (l : I) (x : V K Z I) (t : W K Z) :
    signal c m l x t = if liveOn c m l x t then gap Z K d l else 0 := by
  have e : signal c m l x t=∑ i,if hit m l i (view c i x+t) then gap Z K d l else 0 := by
    simp only [signal,synthesis,Select.dot,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by
      rw [← term m]
      simp only [feature,χ_add,mul_assoc]
  rw [e]
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ ji => ?_),if_pos hi]
    exact if_neg fun hj => a j (mem_univ _) i (mem_univ _) ji _
      (from_hit m hj).2 _ (from_hit m hi).2 (coincide c j i x t)
  next h => exact sum_eq_zero fun i _ => if_neg fun v => h ⟨i,v⟩

include m in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Balanced K] [Fintype I] [LinearOrder I] in
lemma positive (l : I) : 0<gap Z K d l :=
  div_pos (size_pos _) (by exact_mod_cast (m l).pos)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma binary (a : avoids c univ m) (l : I) (x : V K Z I) (t : W K Z) :
    signal c m l x t=0 ∨ signal c m l x t=gap Z K d l := by
  rw [evaluate c m a];split <;> simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma monotone (a : avoids c univ m) : nested (signal c m) := by
  apply nested_of (binary c m a) (positive m)
  intro l j h x t
  rw [evaluate c m a,evaluate c m a]
  intro r
  have y : liveOn c m l x t := by_contra fun v => r (if_neg v)
  obtain ⟨i,hi⟩ := y
  obtain ⟨le,w⟩ := from_hit m hi
  rw [if_pos (show liveOn c m j x t from ⟨i, Or.inr ⟨lt_of_le_of_lt le h,w⟩⟩)]
  exact (positive m j).ne'

def spread (Z : Type) [Fintype Z] (d : I → ℕ) :=
  ∀ i l,i<l → Fintype.card I * Fintype.card Z * d i ≤ d l

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Balanced K] [Fintype I] in
lemma diagonal (i : I) {b : W K Z} (h : b∈hub (H K) Z) :
    |u m i i b| ≤ 1024 := by
  obtain ⟨v,hv,rfl⟩ := hub_mem h
  simp only [u]
  exact ((m i).good _ (fun eq => hv (congrArg Prod.fst eq))).bound

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Balanced K] in
lemma small (sp : spread Z d) (l i : I) (ne : l≠i) {b : W K Z} (h : b∈hub (H K) Z) :
    |u m l i b| * Fintype.card I ≤ 1024 := by
  obtain ⟨v,hv,rfl⟩ := hub_mem h
  simp only [u,if_neg ne.symm]
  by_cases a : i<l
  · rw [if_pos a,ite_true]
    have p : (0:ℝ)<d l := by exact_mod_cast (m l).pos
    have z := ((m i).good (v,0) (fun eq => hv (congrArg Prod.fst eq))).bound
    unfold Mark.scale
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(d i:ℝ)/d l),
      abs_of_pos (size_pos Z)]
    have f : ((Fintype.card I:ℝ) * size Z * d i) / d l ≤ 1 := by
      apply (div_le_one p).mpr
      unfold size
      exact_mod_cast sp i l a
    calc
      _ = ((Fintype.card I:ℝ)*size Z*d i/d l) *
          |raw (m i).sets (v,0)/(d i:ℝ)| := by ring
      _ ≤ 1*1024 := mul_le_mul f z (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  simp [a]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [LinearOrder I] in
lemma limit_line {i : I} (f : I → ℝ) (diag : |f i| ≤ 1024)
    (off : ∀ j,j≠i → |f j| * Fintype.card I ≤ 1024) :
    (∑ j,|f j|) ≤ 2048 := by
  have v : (0:ℝ)< Fintype.card I := by
    have : Nonempty I := ⟨i⟩
    exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  have a : (∑ j∈univ.erase i,|f j|) ≤ 1024 := by
    apply le_of_mul_le_mul_right _ v
    rw [sum_mul]
    calc
      _ ≤ ∑ _ ∈ univ.erase i,(1024:ℝ) :=
        sum_le_sum fun j hj => off j (mem_erase.mp hj).1
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        rw [mul_comm (1024:ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) (by norm_num)
  rw [← add_sum_erase _ _ (mem_univ i)]
  linarith only [a,diag]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma align_dec {A B T : Type} [Fintype T] [inst : DecidableEq A] (J : Finset B)
    (f : T → B → A) (q : A)
    (r : (∑ b ∈ J,∑ i, @ite ℝ (f i b=q) (inst _ _) 1 0)≤2) :
    (∑ b∈J,∑ i,@ite ℝ (f i b=q) (Classical.propDecidable _) 1 0)≤2 := by
  refine le_trans ?_ r
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro i _
  split <;> simp_all

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
omit [Balanced K] in
lemma price (sp : spread Z d) (q : V K Z I) :
    load (Select.A (hub (H K) Z) (p c) (u m)) q ≤ (Capacity:ℝ) := by
  apply (Select.bounded (hub (H K) Z) (p c) (u m) q (by norm_num : 0≤(2048:ℝ)) (align_dec _ _ q (room c q)) ?_ ?_).trans
  · norm_num [Capacity]
  · exact fun b h i => limit_line (fun l => u m l i b) (diagonal m i h) (fun l n => small m sp l i n h)
  · exact fun b h l => limit_line (fun i => u m l i b) (diagonal m l h) (fun i n => small m sp l i n.symm h)

end Planes
end
end KStage
end

-- Construct
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

namespace Planes

variable {K Z I : Type} [Field K] [Cube K] [Balanced K] [Fintype K]
  [AddCommGroup Z] [Cube Z] [Fintype Z] [Fintype I] [LinearOrder I] (c : I ↪ K)
  {d : I → ℕ} (m : ∀ i,Mark (H K) Z (d i))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma different_erase {A : Type} [Fintype A] [Zero A] [inst : DecidableEq A] (f : A → ℝ) :
    (∑ i ∈ @erase A (fun x y => Classical.propDecidable (x=y)) univ 0,f i)=
    (∑ i ∈ @erase A inst univ 0,f i) := by
  rw [Subsingleton.elim (fun x y => Classical.propDecidable (x=y) : DecidableEq A) inst]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma split_fix {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A × B → ℝ) :
    (∑ i ∈ @erase (A × B) (fun x y => Classical.propDecidable (x=y)) univ 0,f i)=
    (∑ b∈slot A B, f b)+∑ b∈hub A B, f b :=
  (different_erase f).trans (split_slots f)

def plan (v : avoids c univ m) (sp : spread Z d) :
    Scheme (V K Z I) (W K Z) I Capacity where
  J := hub (H K) Z
  M := slot (H K) Z
  split := split_fix
  p := p c
  pzero := pzero c
  nz := nz c
  nm := nm c
  outer := outer c
  inj := inj c
  u := u m
  single := by
    intro l i b hb ne
    simp [u,ne,(mem_filter.mp hb).2]
  n := fun i => (m i).amount
  sq := by
    intro i b hb
    have h : b≠0 := fun q => (mem_filter.mp hb).2 (congrArg Prod.snd q)
    simp only [u,ite_true]
    exact ((m i).credit h).1
  div := by
    intro i b hb
    have h : b≠0 := fun q => (mem_filter.mp hb).2 (congrArg Prod.snd q)
    exact ((m i).credit h).2
  budget := price c m sp
  r := gap Z K d
  pos := positive m
  levels := binary c m v
  nest := monotone c m v

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma charge {r k H U A D : ℕ} (r0 : 0<r) (h : 0<H) (dim : 16*r*Capacity≤k)
    (aux : 2*(k*k)+k≤U) (z : 2≤U) (a : A≤H)
    (cost : D=H*U+(2*(A*(k*k))+A*k)) :
    0 < k*(H*(U-1)) ∧ 4*r*Capacity*D ≤ k*(H*(U-1)) := by
  have kc : 0<k := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) r0)
    (show 0<Capacity by decide)) dim
  have d : D≤2*(H*U) := by
    calc
      D = H*U+A*(2*(k*k)+k) := by rw [cost];ring
      _ ≤ H*U+H*U := by gcongr
      _ = _ := by ring
  refine ⟨Nat.mul_pos kc (Nat.mul_pos h (by omega)),?_⟩
  calc
    _ ≤ 4*r*Capacity*(2*(H*(2*(U-1)))) := by
      exact Nat.mul_le_mul_left _ (d.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (show U ≤ 2*(U-1) by omega))))
    _ = 16*r*Capacity*(H*(U-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ dim

variable [Module F K] [Module F Z]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma launch (v : avoids c univ m) (sp : spread Z d)
    {r : ℕ} (r0 : 0<r) (dim : 16*r*Capacity ≤ Fintype.card I)
    (aux : 2*(Fintype.card I*Fintype.card I)+Fintype.card I ≤ Fintype.card Z)
    (z : 2≤Fintype.card Z) :
    ∃ n q, 2≤n ∧ r*q<n ∧ Equi n q := by
  let s := plan c m v sp
  have k : 4*r ≤ Fintype.card I := by unfold Capacity at dim; omega
  have size : 4*r ≤ Fintype.card (V K Z I) := by
    have i : Fintype.card I ≤ Fintype.card K := Fintype.card_le_of_embedding c
    simp only [V,Fintype.card_prod]
    exact k.trans (i.trans ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos Fintype.card_pos))))
  have a : (∑ i,∑ b∈s.M,s.n i b) =
      Fintype.card I*(Fintype.card (H K)*(Fintype.card Z-1)) := by
    change (∑ i,∑ b∈slot (H K) Z,(m i).amount b)=_
    simp only [Mark.mass,sum_const,card_univ,smul_eq_mul]
  have eq : s.cost=Fintype.card (H K)*Fintype.card Z+
      (2*((hub (H K) Z).card*(Fintype.card I*Fintype.card I))+
         (hub (H K) Z).card*Fintype.card I) := by
    rw [Scheme.cost, show Fintype.card (W K Z)=_ from Fintype.card_prod (H K) Z]
    rfl
  have b := charge r0 Fintype.card_pos dim aux z hub_count eq
  exact s.obtain_equi (by decide) size (by rw [a];exact b.1) (by rw [a];exact b.2)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
lemma field_launch {t : I → ℕ} {r M : ℕ}
    (r0 : 0<r) (dim : 16*r*Capacity ≤ Fintype.card I)
    (aux : 2*(Fintype.card I*Fintype.card I)+Fintype.card I ≤ Fintype.card Z)
    (z : 2≤Fintype.card Z)
    (sz : Fintype.card I ≤ Fintype.card K)
    (nz : ∀ i,t i≠0)
    (h₁ : ∀ i,(2^t i)^2 ≤ Fintype.card (H K))
    (h₂ : ∀ i,Fintype.card (H K)*Fintype.card Z ≤ (2^t i)^13)
    (upper : ∀ i,(2^t i)^2 ≤ M)
    (big : Fintype.card I*(M*M) < Fintype.card K)
    (sp : spread Z (fun i => 2^t i)) :
    ∃ n q, 2≤n ∧ r*q<n ∧ Equi n q := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le sz
  let v : ∀ i, Mark (H K) Z (2^t i) :=
    fun i => Classical.choice (Curve.from_powers (nz i) (h₁ i) (h₂ i))
  obtain ⟨w,a⟩ := disjoint f v upper big univ
  exact launch f w a sp r0 dim aux z

end Planes
end
end KStage
end

-- KusnerCounterexample
section
open Growth Classical
namespace KStage
open Finset
noncomputable section

open Planes

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem scales {k j m T r : ℕ} {t : Fin k → ℕ} (r0 : 0<r)
    (dim : 16*r*Capacity≤k)
    (j0 : 0<j)
    (budget : 2*(k*k)+k ≤ 2^j)
    (km : k ≤ 2^j)
    (big : j+4*T< m)
    (hi : ∀ i,t i≤T)
    (low : ∀ i,2*m+j ≤ 13*t i)
    (sp : ∀ i l,i<l → j+j+t i≤t l) :
    ∃ n q, 2≤n ∧ r*q<n ∧ Equi n q := by
  have b : m≠0 := by omega
  have v : j≠0 := by omega
  have p : ∀ i,t i≠0 := fun i => by have h := low i; omega
  apply field_launch (I:=Fin k) (K:=GF m) (Z:=GF j) (t:=t) (M:=2^(2*T)) r0
  · simpa only [Fintype.card_fin] using dim
  · simpa only [Fintype.card_fin,card_GF v] using budget
  · rw [card_GF v];exact Nat.le_self_pow v 2
  · rw [Fintype.card_fin,card_GF b]
    exact km.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact p
  · intro i
    simp only [H,Fintype.card_prod,card_GF b,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h := hi i
    omega
  · intro i
    simp only [H,Fintype.card_prod,card_GF b,card_GF v,← pow_add,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h := low i
    omega
  · intro i
    rw [← pow_mul,mul_comm (t i)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hi i))
  · rw [Fintype.card_fin,card_GF b]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ km)
    rw [← pow_add,← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · intro i l il
    rw [Fintype.card_fin,card_GF v]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ km))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (sp i l il)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem any_ratio (r : ℕ) (r0 : 0<r) : ∃ n q, 2≤n ∧ r*q<n ∧ Equi n q := by
  let k := 16*r*Capacity
  let j := (k+k)+2
  let A := j*(k+1)
  let T := 18*A
  let m := 80*A
  let t := fun i : Fin k => 16*A + j*i.val + j*i.val
  have h : 0<j := by unfold j;omega
  have v : j≤A := Nat.le_mul_of_pos_right j (Nat.succ_pos _)
  have small : k ≤ 2^k := Nat.lt_two_pow_self.le
  have powers : 2*(k*k)+k ≤ 2^j := by
    calc
      _ ≤ 4*(2^k*2^k) := by
        have a := Nat.mul_le_mul small small
        have b : 2^k ≤ 2^k*2^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        omega
      _ = _ := by rw [show 4=(2^2:ℕ) by decide,← pow_add,← pow_add,add_comm]
  apply scales (k:=k) (j:=j) (m:=m) (T:=T) (t:=t) r0 (le_refl k) h powers (by omega)
  · unfold T m;omega
  · intro i
    have a : j*i.val≤A := Nat.mul_le_mul_left _ (by omega)
    unfold t T;omega
  · intro i
    unfold t m
    omega
  · intro i l il
    have b : j*i.val+j ≤ j*l.val := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left j (show i.val+1≤l.val from il)
    unfold t
    omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem positive_dimension {n d : ℕ} (h : 2≤n) (p : Equi n d) : 0<d := by
  by_contra! zero
  obtain ⟨X,δ,pos,e⟩ := p
  obtain rfl := Nat.eq_zero_of_le_zero zero
  have b := e ⟨0,by omega⟩ ⟨1,by omega⟩ (by intro he;have hne := congrArg Fin.val he; exact Nat.zero_ne_one hne)
  simp only [Fintype.sum_empty] at b
  exact pos.ne b

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem unbounded (r : ℕ) :
    ∃ (n d : ℕ) (X : Fin n → Fin d → ℝ) (δ : ℝ),
      0<d ∧ 2≤n ∧ r*d<n ∧ 0<δ ∧
      ∀ x y, x≠y → ∑ j, |X x j-X y j|=δ := by
  obtain ⟨n,d,h,a,b⟩ := any_ratio (r+1) (by omega)
  have q := positive_dimension h b
  obtain ⟨X,δ,p,e⟩ := b
  exact ⟨n,d,X,δ,q,h,lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega : r≤r+1)) a,p,e⟩

/- Equilateral sets for the sum of absolute differences on genuine real d-tuples. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem sizes (r : ℕ) :
    ∃ (d : ℕ) (S : Set (Fin d → ℝ)), 0<d ∧ S.Finite ∧ S.ncard=r*d+1 ∧
      ∀ x∈S, ∀ y∈S,x≠y → ∑ j,|x j-y j|=1 := by
  obtain ⟨n,d,X,δ,p,_,m,h,e⟩ := unbounded r
  let f := fun i : Fin (r*d+1) => Fin.castLE (show r*d+1 ≤ n from m) i
  let Y := fun i j => X (f i) j / δ
  have z (i l) (ne : i≠l) : ∑ j,|Y i j-Y l j|=1 := by
    have q : f i ≠ f l := (Fin.castLE_injective m).ne ne
    simp only [Y,← sub_div,abs_div,abs_of_pos h]
    simp only [div_eq_mul_inv,← sum_mul,e _ _ q,
      mul_inv_cancel₀ h.ne']
  have inj : Function.Injective Y := by
    intro i l b
    by_contra t
    have v := z i l t
    simp [b] at v
  refine ⟨d,Set.range Y,p,Set.finite_range _,?_,?_⟩
  · rw [Set.ncard_range_of_injective inj,Nat.card_fin]
  rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩ ne
  exact z i l (fun q => ne (congrArg Y q))

/- A counterexample to the proposed upper bound of 2d. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem counterexample :
    ∃ (d : ℕ) (S : Set (Fin d → ℝ)), 0<d ∧ S.Finite ∧ S.ncard=2*d+1 ∧
      ∀ x∈S, ∀ y∈S,x≠y → ∑ j,|x j-y j|=1 := sizes 2

end
end KStage
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_kusner_conjecture.main) := by
  intro bound
  obtain ⟨d, S, hd, hS, hcard, hdist⟩ := KStage.counterexample
  have h := bound d hd hS.toFinset ⟨1, by
    intro x hx y hy hxy
    exact hdist x (hS.mem_toFinset.mp hx) y (hS.mem_toFinset.mp hy) hxy⟩
  rw [Set.ncard_eq_toFinset_card S hS] at hcard
  omega
