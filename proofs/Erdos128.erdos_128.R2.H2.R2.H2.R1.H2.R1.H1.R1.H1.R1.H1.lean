import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

-- Credit: @damred
-- Independent certificate for the genuine 16-site near-pentagon case.
-- The merged parent reductions credit @AmfixXx and @sanchan, and report
-- an earlier offline near-pentagon calculation. No priority claim.
-- Verified through a universal 16-type upper graph and two orbits
-- of eligible one-pivot halves; the far-pentagon region remains open.
/- Exact homogeneous quadratic semantics for the 16-site near-pentagon certificate. -/
namespace V16Sparse
open Finset
abbrev V := Fin 8 ⊕ Fin 8

def idx : V → ℕ
  | .inl i => i.val
  | .inr i => 8+i.val

def adj (x y : V) : Prop :=
  match x,y with
  | .inl p,.inl q => 3 ≤ (q.val+8-p.val)%8 ∧ (q.val+8-p.val)%8 ≤ 5
  | .inl p,.inr t | .inr t,.inl p =>
    ((t.val=0 ∨ t.val=3) ∧ p.val<3) ∨
    ((t.val=4 ∨ t.val=1) ∧ 3≤p.val ∧ p.val<6) ∨
    ((t.val=2 ∨ t.val=5) ∧ 6≤p.val)
  | .inr a,.inr b =>
    (a.val<6 ∧ b.val<6 ∧ ((a.val+1)%6=b.val ∨ (b.val+1)%6=a.val)) ∨
    (a.val=6 ∧ (b.val=0 ∨ b.val=4 ∨ b.val=2 ∨ b.val=7)) ∨
    (b.val=6 ∧ (a.val=0 ∨ a.val=4 ∨ a.val=2 ∨ a.val=7)) ∨
    (a.val=7 ∧ (b.val=3 ∨ b.val=1 ∨ b.val=5 ∨ b.val=6)) ∨
    (b.val=7 ∧ (a.val=3 ∨ a.val=1 ∨ a.val=5 ∨ a.val=6))
instance decAdj (x y : V) : Decidable (adj x y) := by
  cases x <;> cases y <;> unfold adj <;> infer_instance
def aI (i j : V) : ℤ := if adj i j then 1 else 0
def bitI (m : ℕ) (i : V) : ℤ := if m.testBit (idx i) then 1 else 0
def dI (p i : V) : ℤ := if i=p then 1 else 0
def lin (w : V → ℝ) (F : V → ℤ) := ∑ i, (F i : ℝ)*w i
def qu (w : V → ℝ) (R : V → V → ℤ) := ∑ i, ∑ j, (R i j : ℝ) * (w i*w j)
def sympr (F G : V → ℤ) (i j : V) : ℤ := F i*G j+G i*F j
def bilin (f g : V → ℝ) := ∑ i, ∑ j, (aI i j : ℝ)*(f i*g j)
def selM (m : ℕ) : Finset V := univ.filter (fun i => m.testBit (idx i))
def cap (w : V → ℝ) (S : Finset V) := ∑ i ∈ S, w i
noncomputable def profile (w : V → ℝ) (S : Finset V) (p : V) (i : V) :=
  if i∈S then w i else if i=p then 1/2-cap w S else 0
def Q (f : V → ℝ) := ∑ i, ∑ j, if adj i j then f i * f j else 0

theorem qu_add (w : V → ℝ) (R T : V → V → ℤ) :
    qu w (fun i j => R i j+T i j)=qu w R+qu w T := by
  simp only [qu, Int.cast_add, add_mul, sum_add_distrib]
theorem qu_smul (w : V → ℝ) (b : ℤ) (R : V → V → ℤ) :
    qu w (fun i j => b*R i j)=(b:ℝ)*qu w R := by
  simp only [qu, Int.cast_mul, mul_assoc, mul_sum]
theorem lin_one (w : V → ℝ) : lin w (fun _=>1)=∑ i,w i := by simp [lin]
theorem lin_add (w : V → ℝ) (F G : V → ℤ) :
    lin w (fun i=>F i+G i)=lin w F+lin w G := by simp [lin,add_mul,sum_add_distrib]
theorem lin_sub (w : V → ℝ) (F G : V → ℤ) :
    lin w (fun i=>F i-G i)=lin w F-lin w G := by simp [lin,sub_mul,sum_sub_distrib]
theorem lin_smul (w : V → ℝ) (b : ℤ) (F : V → ℤ) :
    lin w (fun i=>b*F i)=(b:ℝ)*lin w F := by simp only [lin,Int.cast_mul,mul_assoc,Finset.mul_sum]
theorem lin_bit (w : V → ℝ) (m : ℕ) : lin w (bitI m)=cap w (selM m) := by
  classical
  rw [cap,selM, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : m.testBit (idx i) <;> simp [bitI,h]
theorem qu_outer (w : V → ℝ) (F G : V → ℤ) :
    qu w (fun i j=>F i*G j)=lin w F*lin w G := by
  unfold qu lin
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast
  ring
theorem qu_sympr (w : V → ℝ) (F G : V → ℤ) :
    qu w (sympr F G)=2*lin w F*lin w G := by
  unfold sympr
  rw [qu_add,qu_outer,qu_outer]
  ring
theorem qu_nonpos (w : V → ℝ) (R : V → V → ℤ) (hw : ∀ i,0≤w i)
    (h : ∀ i j,R i j≤0) : qu w R≤0 := by
  apply sum_nonpos; intro i _
  apply sum_nonpos; intro j _
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i j) (mul_nonneg (hw _) (hw _))
theorem Q_as_bilin (f : V → ℝ) : Q f=bilin f f := by
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  by_cases ha:adj i j <;> simp [aI,ha]
theorem bare_symm : ∀ i j : V, aI i j=aI j i := by decide +kernel
theorem bare_loop : ∀ i : V, aI i i=0 := by decide +kernel
theorem bilin_symm (f g : V → ℝ) : bilin f g=bilin g f := by
  unfold bilin
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  rw [bare_symm j i, mul_comm (f j) (g i)]
theorem bilin_add_r (f g h : V → ℝ) : bilin f (fun i=>g i+h i)=bilin f g+bilin f h := by
  simp only [bilin,mul_add,sum_add_distrib]
theorem bilin_add_l (f g h : V → ℝ) : bilin (fun i=>f i+g i) h=bilin f h+bilin g h := by
  rw [bilin_symm,bilin_add_r,bilin_symm h f,bilin_symm h g]
theorem bilin_pivot (f : V → ℝ) (p : V) (h : ℝ) :
    bilin (fun i=>if i=p then h else 0) f = h * ∑ j, (aI p j : ℝ)*f j := by
  classical
  unfold bilin
  rw [sum_eq_single p]
  · rw [mul_sum]
    apply sum_congr rfl; intro j _
    simp
    ring
  · intro i _ ne
    simp [ne]
  · simp
theorem pivot_self (p : V) (h : ℝ) :
    bilin (fun i=>if i=p then h else 0) (fun i=>if i=p then h else 0)=0 := by
  rw [bilin_pivot]
  simp [mul_ite,bare_loop]
theorem lin_basis (w : V → ℝ) (p : V) : lin w (dI p)= w p := by
  classical
  simp [lin,dI,ite_mul]
end V16Sparse

namespace V16Certificate
inductive Form where
  | pos (mask : ℕ)
  | cap (mask : ℕ)
  | heavy
inductive Term where
  | prod (mult : ℤ) (l r : Form)
  | sel (mult : ℤ) (mask pivot : ℕ)
def nbit (m i : ℕ) : ℤ := if m.testBit i then 1 else 0
def row : ℕ → ℕ
  | 0 => 18482
  | 1 => 5189
  | 2 => 10378
  | 3 => 20756
  | 4 => 9737
  | 5 => 47041
  | 6 => 60322
  | 7 => 55140
  | 8 => 44776
  | 9 => 55792
  | 10 => 51634
  | 11 => 38725
  | 12 => 43690
  | 13 => 53620
  | 14 => 42697
  | 15 => 65504
  | _ => 0
def ad (i j : ℕ) : ℤ := nbit (row i) j
def form : Form → ℕ → ℤ
  | .pos m,i => nbit m i
  | .cap m,i => 2-5*nbit m i
  | .heavy,i => 10*nbit 31 i-9
def value (i j : ℕ) : Term → ℤ
  | .prod w l r => w*(form l i*form r j+form l j*form r i)
  | .sel w m p =>
    let x := nbit m i
    let y := nbit m j
    w*(100*ad i j*x*y+50*((1-2*x)*y*ad p j+(1-2*y)*x*ad p i)-4)
def terms : List Term := [
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 1097) (.pos 512),
  .prod 1080 (.cap 5189) (.pos 32),
  .prod 90 (.cap 5189) .heavy,
  .prod 72 (.cap 5189) (.cap 5189),
  .sel 9 46149 3,
  .sel 27 46917 3,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 2194) (.pos 32),
  .prod 1080 (.cap 10378) (.pos 64),
  .prod 90 (.cap 10378) .heavy,
  .prod 72 (.cap 10378) (.cap 10378),
  .sel 9 59530 4,
  .sel 27 60074 4,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 4357) (.pos 64),
  .prod 1080 (.cap 20756) (.pos 128),
  .prod 90 (.cap 20756) .heavy,
  .prod 72 (.cap 20756) (.cap 20756),
  .sel 9 54548 0,
  .sel 27 54644 0,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 8714) (.pos 128),
  .prod 1080 (.cap 9737) (.pos 256),
  .prod 90 (.cap 9737) .heavy,
  .prod 72 (.cap 9737) (.cap 9737),
  .sel 9 44553 1,
  .sel 27 44745 1,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 16436) (.pos 256),
  .prod 1080 (.cap 18482) (.pos 512),
  .prod 90 (.cap 18482) .heavy,
  .prod 72 (.cap 18482) (.cap 18482),
  .sel 9 55346 2,
  .sel 27 55730 2,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 1541) (.pos 64),
  .prod 1080 (.cap 9737) (.pos 32),
  .prod 90 (.cap 9737) .heavy,
  .prod 72 (.cap 9737) (.cap 9737),
  .sel 9 46601 2,
  .sel 27 46793 2,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 2090) (.pos 128),
  .prod 1080 (.cap 18482) (.pos 64),
  .prod 90 (.cap 18482) .heavy,
  .prod 72 (.cap 18482) (.cap 18482),
  .sel 9 59442 3,
  .sel 27 59826 3,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 4180) (.pos 256),
  .prod 1080 (.cap 5189) (.pos 128),
  .prod 90 (.cap 5189) .heavy,
  .prod 72 (.cap 5189) (.cap 5189),
  .sel 9 54341 4,
  .sel 27 55109 4,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 8329) (.pos 512),
  .prod 1080 (.cap 10378) (.pos 256),
  .prod 90 (.cap 10378) .heavy,
  .prod 72 (.cap 10378) (.cap 10378),
  .sel 9 44170 0,
  .sel 27 44714 0,
  .prod 44 .heavy (.pos 32768),
  .prod 900 (.cap 16658) (.pos 32),
  .prod 1080 (.cap 20756) (.pos 512),
  .prod 90 (.cap 20756) .heavy,
  .prod 72 (.cap 20756) (.cap 20756),
  .sel 9 55572 1,
  .sel 27 55668 1]
def indep (m : ℕ) : Bool := (List.range 16).all fun i=>
  (List.range 16).all fun j=> !(m.testBit i && m.testBit j && (row i).testBit j)
def validForm : Form → Bool
  | .pos m => decide (m < 65536)
  | .cap m => indep m
  | .heavy => true
def valid : Term → Bool
  | .prod a l r => decide (0≤a) && validForm l && validForm r
  | .sel a m p => decide (0<a) && decide (p<5) && !(m.testBit p) &&
    indep (31 &&& m) && indep (31 &&& (65535 ^^^ (m ||| (2^p))))
theorem all_valid : terms.all valid = true := by decide +kernel
theorem has_selector : terms.any (fun t=>match t with | .sel _ _ _=>true | _=>false)=true := by
  decide +kernel
theorem nonpos : ∀ i j : Fin 16, (terms.map (value i.val j.val)).sum≤0 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in decide +kernel
end V16Certificate

namespace V16Certificate
def eligible (m p : ℕ) : Prop := ∀ i:Fin 16,
  nbit m i ≤ nbit (31 &&& m) i+1-nbit 31 i ∧
  nbit 31 i ≤ nbit m i+(if i.val=p then 1 else 0)+nbit (31 &&& (65535 ^^^ (m ||| 2^p))) i
def extra : Term → Bool
  | .prod _ _ _ => true
  | .sel _ m p => decide (∀ i:Fin 16,
    nbit m i ≤ nbit (31 &&& m) i+1-nbit 31 i ∧
    nbit 31 i ≤ nbit m i+(if i.val=p then 1 else 0)+nbit (31 &&& (65535 ^^^ (m ||| 2^p))) i)
theorem all_extra : terms.all extra=true := by decide +kernel
end V16Certificate

/- Map the genuine graph to the universal incidence envelope of a fixed pentagon. -/
namespace V16Sparse
open Finset
open V16Certificate (nbit ad)
abbrev Codes := V → ℕ
structure Good (τ : Codes) : Prop where
  range : ∀ i, τ i<16
  edge : ∀ i j, adj i j → ad (τ i) (τ j)=1
  pivot : ∀ p<5, ∃ v,τ v=p ∧ ∀ z,τ z=p → z=v

def mask (τ : Codes) (m : ℕ) : Finset V := univ.filter (fun i=> m.testBit (τ i))
def b (τ : Codes) (m : ℕ) (i : V) : ℤ := nbit m (τ i)
def ar (τ : Codes) (i j : V) := ad (τ i) (τ j)
theorem nbit_nonneg (m i : ℕ) : 0≤nbit m i := by
  unfold V16Certificate.nbit
  split <;> decide
theorem nbit_le_one (m i : ℕ) : nbit m i≤1 := by
  unfold V16Certificate.nbit
  split <;> decide
theorem ar_nonneg (τ : Codes) (i j : V) : 0≤ar τ i j := nbit_nonneg _ _
theorem aI_le (τ : Codes) (hτ : Good τ) (i j : V) : aI i j≤ar τ i j := by
  by_cases h : adj i j
  · simp [aI,h,ar,hτ.edge i j h]
  · simpa [aI,h] using ar_nonneg τ i j
theorem lin_mask_eq (w : V → ℝ) (τ : Codes) (m : ℕ) : lin w (b τ m)=cap w (mask τ m) := by
  classical
  rw [cap,mask,sum_filter]
  apply sum_congr rfl; intro i _
  by_cases h : m.testBit (τ i) <;> simp [b,V16Certificate.nbit,h]
theorem mask_mem (τ : Codes) (m : ℕ) (i : V) :
    i∈mask τ m ↔ m.testBit (τ i)=true := by simp [mask]
theorem phys_ind (τ : Codes) (hτ : Good τ) (m : ℕ) (h : V16Certificate.indep m=true) :
    ∀ x∈mask τ m,∀ y∈mask τ m, ¬ adj x y := by
  intro x hx y hy ha
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h (τ x) (List.mem_range.mpr (hτ.range x)))
    (τ y) (List.mem_range.mpr (hτ.range y))
  have ee:=hτ.edge x y ha
  have er : (V16Certificate.row (τ x)).testBit (τ y)=true := by
    by_contra! h0
    simp [V16Certificate.ad,V16Certificate.nbit,h0] at ee
  simp [(mask_mem τ m x).mp hx,(mask_mem τ m y).mp hy,er] at hh
theorem local_b_le (w : V → ℝ) (hw : ∀ i,0≤w i) (F G : V→ℤ) (hh : ∀ i,F i≤G i) :
    lin w F≤lin w G := by
  apply sum_le_sum;intro i _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh i) (hw i)
theorem cap_nonneg (w : V → ℝ) (hw : ∀ i,0≤w i) (S : Finset V) : 0≤cap w S :=
  sum_nonneg (fun i _=>hw i)
theorem true_profile (w : V → ℝ) (S : Finset V) (p : V) (hp : p∉S) :
    Q (profile w S p)=bilin (fun i=>if i∈S then w i else 0) (fun i=>if i∈S then w i else 0)
     +2*(1/2-cap w S)*(∑ j,(aI p j:ℝ)*(if j∈S then w j else 0)) := by
  let f : V→ℝ := fun i=>if i∈S then w i else 0
  let h:=1/2-cap w S
  let g : V→ℝ := fun i=>if i=p then h else 0
  have he : profile w S p=fun i=>f i+g i := by
    funext i
    by_cases h0:i∈S
    · have h1:i≠p:=fun e=>hp (e ▸ h0)
      simp [profile,f,g,h0,h1]
    · simp [profile,f,g,h0,h]
  rw [Q_as_bilin,he,bilin_add_l,bilin_add_r,bilin_add_r]
  have eg:bilin f g=bilin g f:=bilin_symm _ _
  have g0:bilin g g=0:=pivot_self _ _
  rw [eg,g0]
  have ev:bilin g f=h*(∑ j,(aI p j:ℝ)*f j):=bilin_pivot _ _ _
  rw [ev]
  change bilin f f+h*(∑ j,(aI p j:ℝ)*f j)+(h*(∑ j,(aI p j:ℝ)*f j)+0)=
    bilin f f+2*h*(∑ j,(aI p j:ℝ)*f j)
  ring
theorem occ (τ : Codes) (m : ℕ) (w : V→ℝ) (i : V) :
    (if i∈mask τ m then w i else 0)=(b τ m i:ℝ)*w i := by
  by_cases hh:m.testBit (τ i) <;> simp [mask,b,V16Certificate.nbit,hh]
def resQ (τ : Codes) (m : ℕ) (i j : V) := ar τ i j * b τ m i * b τ m j
def loadF (τ : Codes) (m p : ℕ) (i : V) := b τ m i * ad p (τ i)
theorem res_upper (τ : Codes) (hτ : Good τ) (m : ℕ) (w : V→ℝ) (hw : ∀ i,0≤w i) :
    bilin (fun i=>if i∈mask τ m then w i else 0) (fun i=>if i∈mask τ m then w i else 0)
      ≤ qu w (resQ τ m) := by
  apply sum_le_sum; intro i _
  apply sum_le_sum; intro j _
  change (aI i j:ℝ)*((if i∈mask τ m then w i else 0)*(if j∈mask τ m then w j else 0)) ≤ _
  rw [occ,occ]
  calc
    _ ≤ (ar τ i j:ℝ)*(((b τ m i:ℝ)*w i)*((b τ m j:ℝ)*w j)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast aI_le τ hτ i j)
        (mul_nonneg (mul_nonneg (by exact_mod_cast nbit_nonneg m (τ i)) (hw i))
          (mul_nonneg (by exact_mod_cast nbit_nonneg m (τ j)) (hw j)))
    _ = _ := by unfold resQ; push_cast; ring
theorem load_upper (τ : Codes) (hτ : Good τ) (m p : ℕ) (v : V) (hv : τ v=p)
    (w : V→ℝ) (hw : ∀ i,0≤w i) :
    (∑j,(aI v j:ℝ)*(if j∈mask τ m then w j else 0)) ≤lin w (loadF τ m p) := by
  apply sum_le_sum; intro i _
  rw [occ]
  calc
    _ ≤ (ar τ v i:ℝ)*((b τ m i:ℝ)*w i) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast aI_le τ hτ v i)
        (mul_nonneg (by exact_mod_cast nbit_nonneg m (τ i)) (hw i))
    _ = _ := by unfold ar loadF; rw [hv]; push_cast; ring
end V16Sparse

namespace V16Sparse
open Finset
open V16Certificate (Term Form form validForm valid extra all_valid all_extra)
abbrev Independent (I : Finset V) := ∀x∈I,∀y∈I,¬adj x y
abbrev SmallInd (w : V→ℝ) := ∀ I, Independent I → cap w I<2/5
abbrev Witness (w : V→ℝ) := ∃ (I : Finset V) (p : V), p∉I ∧ cap w I≤1/2 ∧
  1/2-cap w I≤w p ∧ 25*Q (profile w I p)≤1
def cv (τ : Codes) (f : Form) (i : V) := form f (τ i)
theorem lin_const (w : V→ℝ) (hn : ∑ i,w i=1) (c : ℤ) :
    lin w (fun _=>c)=(c:ℝ) := by
  simp [lin,←mul_sum,hn]
theorem qu_const (w : V→ℝ) (hn : ∑ i,w i=1) (c : ℤ) :
    qu w (fun _ _=>c)=(c:ℝ) := by
  calc
    _ = qu w (fun _ _ => c*(1:ℤ)) := by simp
    _ = _ := by rw [qu_outer,lin_const w hn,lin_const w hn]; simp
theorem f_nonneg (w : V→ℝ) (hw : ∀ i,0≤w i) (hn : ∑ i,w i=1) (ha : SmallInd w)
    (τ : Codes) (hτ : Good τ) (heavy : 9/10 ≤ cap w (mask τ 31)) (f : Form)
    (hf : validForm f=true) : 0≤lin w (cv τ f) := by
  cases f with
  | pos m =>
    change 0≤lin w (b τ m); rw [lin_mask_eq]; exact cap_nonneg _ hw _
  | cap m =>
    have h := ha (mask τ m) (phys_ind τ hτ m hf)
    change 0≤lin w (fun i=>2-5*b τ m i)
    rw [lin_sub,lin_const w hn,lin_smul,lin_mask_eq]; norm_num; linarith
  | heavy =>
    change 0≤lin w (fun i=>10*b τ 31 i-9)
    rw [lin_sub,lin_smul,lin_const w hn,lin_mask_eq]; norm_num; linarith
theorem weights (τ : Codes) (hτ : Good τ) (w : V→ℝ) (hw :∀ i,0≤w i)
    (hn : ∑ i,w i=1) (ha : SmallInd w) (heavy : 9/10≤cap w (mask τ 31))
    (m p : ℕ) (hm : V16Certificate.eligible m p) (v : V)
    (hu : ∀z,τ z=p↔z=v) (hD : V16Certificate.indep (31 &&& m)=true)
    (hE : V16Certificate.indep (31 &&& (65535 ^^^ (m ||| 2^p)))=true) :
    cap w (mask τ m)≤1/2 ∧ 1/2-cap w (mask τ m)≤w v := by
  let D := 31 &&& m
  let E := 31 &&& (65535 ^^^ (m ||| 2^p))
  have hd:=ha _ (phys_ind τ hτ D hD)
  have he:=ha _ (phys_ind τ hτ E hE)
  have u1 : ∀i,b τ m i≤b τ D i+1-b τ 31 i :=
    fun i=>(hm ⟨τ i,hτ.range i⟩).1
  have u2 : ∀i,b τ 31 i≤b τ m i+dI v i+b τ E i := by
    intro i
    simpa [b,dI,hu i,E] using (hm ⟨τ i,hτ.range i⟩).2
  have a:=local_b_le w hw _ _ u1
  have b':=local_b_le w hw _ _ u2
  rw [lin_sub,lin_add,lin_const w hn,lin_mask_eq,lin_mask_eq,lin_mask_eq] at a
  rw [lin_add,lin_add,lin_basis,lin_mask_eq,lin_mask_eq,lin_mask_eq] at b'
  norm_num at a
  constructor <;> linarith
theorem qu_sub (w : V→ℝ) (R S : V→V→ℤ) :
    qu w (fun i j=>R i j-S i j)=qu w R-qu w S := by
  simp [qu, sub_mul, sum_sub_distrib]
theorem qu_value_prod (w : V→ℝ) (τ : Codes) (α : ℤ) (l r : Form) :
    qu w (fun i j=>V16Certificate.value (τ i) (τ j) (.prod α l r)) =
      (α:ℝ)*(2*lin w (cv τ l)*lin w (cv τ r)) := by
  change qu w (fun i j=>α*(cv τ l i*cv τ r j+cv τ l j*cv τ r i))=_
  have eq : (fun i j=>cv τ l i*cv τ r j+cv τ l j*cv τ r i)=sympr (cv τ l) (cv τ r) := by
    funext i j; unfold sympr; ring
  rw [qu_smul,eq,qu_sympr]
theorem qu_value_sel (w : V→ℝ) (hn : ∑ i,w i=1) (τ : Codes) (α : ℤ) (m p : ℕ) :
    qu w (fun i j=>V16Certificate.value (τ i) (τ j) (.sel α m p)) =
      (α:ℝ)*(100*(qu w (resQ τ m)+2*(1/2-cap w (mask τ m))*lin w (loadF τ m p))-4) := by
  let X : V→ℤ := fun i=>1-2*b τ m i
  have e : (fun i j=>V16Certificate.value (τ i) (τ j) (.sel α m p)) =
      fun i j=> α*(100*resQ τ m i j + 50*sympr X (loadF τ m p) i j - 4) := by
    funext i j; simp only [V16Certificate.value,resQ,loadF,sympr,ar,X,b]; ring
  rw [e,qu_smul,qu_sub,qu_add,qu_smul,qu_smul,qu_const w hn,qu_sympr]
  change _*(100*qu w (resQ τ m)+50*(2*lin w (fun i=>1-2*b τ m i)*lin w (loadF τ m p))-4)=_
  rw [lin_sub,lin_const w hn,lin_smul,lin_mask_eq]
  push_cast; ring
end V16Sparse

namespace V16Sparse
open Finset
open V16Certificate (Term Form terms valid all_valid extra all_extra)
def qm (w : V→ℝ) (τ : Codes) (t : Term) := qu w (fun i j=>V16Certificate.value (τ i) (τ j) t)
theorem qsels (w : V→ℝ) (hw : ∀i,0≤w i) (hn : ∑i,w i=1) (ha :SmallInd w)
    (τ : Codes) (hτ : Good τ) (heavy : 9/10≤cap w (mask τ 31)) (bad : ¬ Witness w)
    (α : ℤ) (m p : ℕ) (hv : valid (.sel α m p)=true)
    (hx : extra (.sel α m p)=true) : 0<qm w τ (.sel α m p) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨⟨hpos,hpr⟩,hp0⟩,hD⟩,hE⟩ := hv
  have hp : p<5:=hpr
  obtain ⟨v,hv,hu⟩ := hτ.pivot p hp
  have hu' : ∀z,τ z=p↔z=v := by
    intro z; constructor
    · exact hu z
    · intro h; exact h ▸ hv
  have hh : V16Certificate.eligible m p := by
    unfold V16Certificate.eligible; exact of_decide_eq_true hx
  obtain ⟨h1,h2⟩:=weights τ hτ w hw hn ha heavy m p hh v hu' hD hE
  have hnot : v∉mask τ m := by
    intro hm
    have :=(mask_mem τ m v).mp hm
    simp [hv,hp0] at this
  have hcost : 1<25*Q (profile w (mask τ m) v) := by
    by_contra! h
    exact bad ⟨mask τ m,v,hnot,h1,h2,h⟩
  have h3 :=res_upper τ hτ m w hw
  have h4 :=load_upper τ hτ m p v hv w hw
  rw [true_profile _ _ _ hnot] at hcost
  have d0 : 0≤2*(1/2-cap w (mask τ m)) := by linarith
  have bound:=add_le_add h3 (mul_le_mul_of_nonneg_left h4 d0)
  rw [qm,qu_value_sel w hn]
  exact mul_pos (by exact_mod_cast hpos) (by linarith)
theorem wterms (w : V→ℝ) (hw : ∀i,0≤w i) (hn : ∑i,w i=1) (ha :SmallInd w)
    (τ : Codes) (hτ : Good τ) (heavy : 9/10≤cap w (mask τ 31)) (bad : ¬ Witness w)
    (t:Term) (ht:t∈terms) : 0≤qm w τ t := by
  have hv:=List.all_eq_true.mp all_valid t ht
  cases t with
  | prod α l r =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [qm,qu_value_prod]
    exact mul_nonneg (by exact_mod_cast hv.1.1) (mul_nonneg (mul_nonneg (by norm_num)
      (f_nonneg w hw hn ha τ hτ heavy l hv.1.2)) (f_nonneg w hw hn ha τ hτ heavy r hv.2))
  | sel α m p =>
    exact (qsels w hw hn ha τ hτ heavy bad α m p hv (List.all_eq_true.mp all_extra _ ht)).le
theorem qu_terms (w : V→ℝ) (τ : Codes) (ts : List Term) :
    qu w (fun i j=>(ts.map (V16Certificate.value (τ i) (τ j))).sum)=(ts.map (qm w τ)).sum := by
  induction ts with
  | nil => simp [qu]
  | cons hd tl ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [qu_add,ih]; rfl
theorem list_positive (ts:List ℝ) (hn:∀x∈ts,0≤x) (hp:∃ x∈ts,0<x) : 0<ts.sum := by
  induction ts with
  | nil => simp at hp
  | cons hd tl ih =>
    obtain ⟨x,hx,hx'⟩:=hp
    simp only [List.mem_cons] at hx
    have hdn:=hn hd (by simp)
    have htl:∀x∈tl,0≤x:=fun x h=>hn x (List.mem_cons_of_mem _ h)
    rcases hx with rfl|hx
    · exact add_pos_of_pos_of_nonneg hx' (List.sum_nonneg htl)
    · exact add_pos_of_nonneg_of_pos hdn (ih htl ⟨x,hx,hx'⟩)
theorem mapped (w : V→ℝ) (hw : ∀i,0≤w i) (hn : ∑i,w i=1) (ha :SmallInd w)
    (τ : Codes) (hτ : Good τ) (heavy : 9/10≤cap w (mask τ 31)) : Witness w := by
  by_contra bad
  let ys:=terms.map (qm w τ)
  have nn:∀x∈ys,0≤x:=by
    intro x hx
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
    exact wterms w hw hn ha τ hτ heavy bad t ht
  have pt:Term.sel 9 46149 3∈terms := by
    simp [terms]
  have pos:∃x∈ys,0<x := ⟨_,List.mem_map_of_mem pt, qsels w hw hn ha τ hτ heavy bad _ _ _
    (List.all_eq_true.mp all_valid _ pt) (List.all_eq_true.mp all_extra _ pt)⟩
  have gt:=list_positive ys nn pos
  have le:=qu_nonpos w (fun i j=>(terms.map (V16Certificate.value (τ i) (τ j))).sum) hw
    (fun i j=>V16Certificate.nonpos ⟨τ i,hτ.range i⟩ ⟨τ j,hτ.range j⟩)
  rw [qu_terms] at le
  exact (not_lt.mpr le) gt
end V16Sparse

namespace V16Packet
def grData : Array ℕ := #[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
def gr (i : ℕ) : ℕ := grData[i]?.getD 0
def maskAtData : Array ℕ := #[91,107,109,173,181,182,214,218,331,333,397,405,406,602,618,620,684,692,842,844,908,916,1234,1618,1634,1636,1700,1858,1860,1924,2123,2125,2189,2197,2198,3145,3209,3217,3218,3593,3601,3602,3617,3618,3620,3841,3842,3844,4186,4202,4204,4268,4276,6218,6220,6284,6292,7240,7304,7312,7688,7696,7712,8402,8521,8585,8593,8594,9032,9096,9104,10048,10112,12370,12386,12388,12452,12553,12561,12562,12577,12578,12580,13064,13072,13088,14402,14404,14468,14593,14594,14596,15424,15488,17730,17732,17796,19713,19714,19716,20745,20753,20754,20769,20770,20772,21256,21264,21280,21576,21640,21648,22024,22032,22048,22785,22786,22788,25920,25984,29760,29824,35337,35345,35346,35361,35362,35364,35585,35586,35588,39432,39440,39456,41544,41608,41616,42560,42624,43074,43076,43140,43265,43266,43268,44096,44160,45576,45584,45600,51457,51458,51460,53768,53776,53792,58432,58496]
def maskAt (i : ℕ) : ℕ := maskAtData[i]?.getD 0
def codeData : Array ℕ := #[18409281164073506608,18409281162989935920,18409281164599956432,18409281162083767184,18409281162016043936,18409281162116690698,18435183182008668934,18436714075847212300,18002831253680561456,18002831255290581968,18002831252774392720,18002831252706669472,18002831252807316234,9195326981748635916,9195326980665063948,9195326982275412140,9195326979759222892,9195326979607613644,9918998084626295309,9918998085699641517,9918998083183321245,9918998083082043613,17930769402279615750,8689382308181039366,8689382307097467398,8689382308707815590,8689382306191626342,10209574818591721993,10209574819665068201,10209574817148747929,11491582535690755376,11491582537300775888,11491582534784586640,11491582534716863392,11491582534817510154,10987168757571722704,10987168755055533456,10987168754987810208,10987168755088456970,15634882911767566736,15634882911699843488,15634882911800490250,15634882910616271520,15634882910716918282,15634882912327266474,15882299372205750944,15882299372306397706,15882299373916745898,17857539731537082636,17857539730453510668,17857539732063858860,17857539729547669612,17857539729396060364,11007723782506686989,11007723783580033197,11007723781063712925,11007723780962435293,10206338454428126414,10206338451911609486,10206338451843886318,14813520147547555982,14813520147479832814,14813520146396262126,10321227173663464710,9888875246945377744,9888875244429188496,9888875244361465248,9888875244462112010,15576818904840342734,15576818902323825806,15576818902256102638,15873325167287975656,15873325164771655304,9742052829353335046,9742052828269763078,9742052829880111270,9742052827363922022,10174405222713727376,10174405222646004128,10174405222746650890,10174405221562432160,10174405221663078922,10174405223273427114,14786608484621879163,14786608484520601531,14786608482900159419,15574374380186028553,15574374381259374761,15574374378743054489,15862602995501820576,15862602995568904714,15862602996642250922,15871566249332370359,15871566246816181111,9487029240560183817,9487029241634578601,9487029239117406361,15162850018921372320,15162850019022076426,15162850020633342122,9498857580315482512,9498857580465863072,9498857580298074378,9498857582871952032,9498857582704163338,9498857580019544234,14111075135019157371,14111075135186315195,14111075137860840379,9485938405844518501,9485938403328001781,9485938403260278357,14093120154798526453,14093120154730803029,14093120153647228245,15187067451724458656,15187067451556661770,15187067448871911594,15153875814019194600,15153875811501956744,15151166247993402719,15151166245477213695,4074153661712505232,4074153661862885792,4074153661695097098,4074153664268974752,4074153664101186058,4074153661416566954,4380116921014270624,4380116920846481930,4380116918161862826,3302330493393569934,3302330493560727790,3302330496235253486,4047480756419233381,4047480753902716661,4047480753834993237,4344215717285442911,4344215714769122815,4047973602838276617,4047973603912671401,4047973601395499161,4336203111507253920,4336203111574403594,4336203112648798378,4345166365355629495,4345166362838391671,3257463850247262197,3257463850145984341,3257463848525538645,3660667567729892000,3660667567562160650,3660667564878459050,2581930500644540405,2581930500811698005,2581930503486219605,3624766364016661855,3624766361499424255]
def code (i : ℕ) : ℕ := codeData[i]?.getD 0
def cenData : Array ℕ := #[267824,333360,337456,337712,337728,337729,403265,407361,529968,534064,534320,534336,534337,407873,407889,407890,473426,477522,562017,562018,562034,562290,436033,436545,436561,436562,502098,563809,563810,563826,726576,730672,730928,730944,730945,763440,763696,763712,763713,764208,764224,764225,764240,764241,764242,764288,764289,764290,408641,408657,408658,474194,478290,770913,770914,770930,771186,834147,834163,834164,834195,834196,834197,448321,579120,579376,579392,579393,626019,626035,626036,887206,887207,449601,449617,449618,515154,580656,580672,580673,580688,580689,580690,841875,841876,841877,773473,773474,773490,773504,773505,773506,904102,904103,584289,584290,584306,765568,765569,765570,584752,584768,584769,584784,584785,584786,845971,845972,845973,846435,846451,846452,846483,846484,846485,773760,773761,773762,888486,888487,904870,904871,784688,784704,784705,784720,784721,784722,784768,784769,784770,835475,835476,835477,654691,654707,654708,915878,915879,785761,785762,785778,785792,785793,785794,916390,916391,843667,843668,843669,786048,786049,786050,847763,847764,847765,917158,917159]
def cen (i : ℕ) : ℕ := cenData[i]?.getD 0
def slot (n : ℕ) : ℕ := (if n≤12561 then (if n≤3593 then (if n≤844 then (if n≤333 then (if n≤181 then (if n≤109 then (if n≤107 then (if n≤91 then 0 else 1) else 2) else (if n≤173 then 3 else 4)) else (if n≤218 then (if n≤214 then (if n≤182 then 5 else 6) else 7) else (if n≤331 then 8 else 9))) else (if n≤618 then (if n≤406 then (if n≤405 then (if n≤397 then 10 else 11) else 12) else (if n≤602 then 13 else 14)) else (if n≤692 then (if n≤684 then (if n≤620 then 15 else 16) else 17) else (if n≤842 then 18 else 19)))) else (if n≤1924 then (if n≤1634 then (if n≤1234 then (if n≤916 then (if n≤908 then 20 else 21) else 22) else (if n≤1618 then 23 else 24)) else (if n≤1858 then (if n≤1700 then (if n≤1636 then 25 else 26) else 27) else (if n≤1860 then 28 else 29))) else (if n≤2198 then (if n≤2189 then (if n≤2125 then (if n≤2123 then 30 else 31) else 32) else (if n≤2197 then 33 else 34)) else (if n≤3217 then (if n≤3209 then (if n≤3145 then 35 else 36) else 37) else (if n≤3218 then 38 else 39))))) else (if n≤7312 then (if n≤4202 then (if n≤3620 then (if n≤3617 then (if n≤3602 then (if n≤3601 then 40 else 41) else 42) else (if n≤3618 then 43 else 44)) else (if n≤3844 then (if n≤3842 then (if n≤3841 then 45 else 46) else 47) else (if n≤4186 then 48 else 49))) else (if n≤6220 then (if n≤4276 then (if n≤4268 then (if n≤4204 then 50 else 51) else 52) else (if n≤6218 then 53 else 54)) else (if n≤7240 then (if n≤6292 then (if n≤6284 then 55 else 56) else 57) else (if n≤7304 then 58 else 59)))) else (if n≤9096 then (if n≤8521 then (if n≤7712 then (if n≤7696 then (if n≤7688 then 60 else 61) else 62) else (if n≤8402 then 63 else 64)) else (if n≤8594 then (if n≤8593 then (if n≤8585 then 65 else 66) else 67) else (if n≤9032 then 68 else 69))) else (if n≤12386 then (if n≤10112 then (if n≤10048 then (if n≤9104 then 70 else 71) else 72) else (if n≤12370 then 73 else 74)) else (if n≤12452 then (if n≤12388 then 75 else 76) else (if n≤12553 then 77 else 78)))))) else (if n≤25920 then (if n≤19714 then (if n≤14468 then (if n≤13064 then (if n≤12578 then (if n≤12577 then (if n≤12562 then 79 else 80) else 81) else (if n≤12580 then 82 else 83)) else (if n≤14402 then (if n≤13088 then (if n≤13072 then 84 else 85) else 86) else (if n≤14404 then 87 else 88))) else (if n≤15488 then (if n≤14596 then (if n≤14594 then (if n≤14593 then 89 else 90) else 91) else (if n≤15424 then 92 else 93)) else (if n≤17796 then (if n≤17732 then (if n≤17730 then 94 else 95) else 96) else (if n≤19713 then 97 else 98)))) else (if n≤21280 then (if n≤20769 then (if n≤20753 then (if n≤20745 then (if n≤19716 then 99 else 100) else 101) else (if n≤20754 then 102 else 103)) else (if n≤21256 then (if n≤20772 then (if n≤20770 then 104 else 105) else 106) else (if n≤21264 then 107 else 108))) else (if n≤22032 then (if n≤21648 then (if n≤21640 then (if n≤21576 then 109 else 110) else 111) else (if n≤22024 then 112 else 113)) else (if n≤22786 then (if n≤22785 then (if n≤22048 then 114 else 115) else 116) else (if n≤22788 then 117 else 118))))) else (if n≤42624 then (if n≤35585 then (if n≤35345 then (if n≤29824 then (if n≤29760 then (if n≤25984 then 119 else 120) else 121) else (if n≤35337 then 122 else 123)) else (if n≤35362 then (if n≤35361 then (if n≤35346 then 124 else 125) else 126) else (if n≤35364 then 127 else 128))) else (if n≤39456 then (if n≤39432 then (if n≤35588 then (if n≤35586 then 129 else 130) else 131) else (if n≤39440 then 132 else 133)) else (if n≤41616 then (if n≤41608 then (if n≤41544 then 134 else 135) else 136) else (if n≤42560 then 137 else 138)))) else (if n≤45584 then (if n≤43266 then (if n≤43140 then (if n≤43076 then (if n≤43074 then 139 else 140) else 141) else (if n≤43265 then 142 else 143)) else (if n≤44160 then (if n≤44096 then (if n≤43268 then 144 else 145) else 146) else (if n≤45576 then 147 else 148))) else (if n≤53768 then (if n≤51458 then (if n≤51457 then (if n≤45600 then 149 else 150) else 151) else (if n≤51460 then 152 else 153)) else (if n≤53792 then (if n≤53776 then 154 else 155) else (if n≤58432 then 156 else 157)))))))
def nbr : ℕ → List ℕ
  | 0 => [3,4,5,8,11]
  | 1 => [4,5,6,8,11]
  | 2 => [5,6,7,8,11]
  | 3 => [0,6,7,9,12]
  | 4 => [0,1,7,9,12]
  | 5 => [0,1,2,9,12]
  | 6 => [1,2,3,10,13]
  | 7 => [2,3,4,10,13]
  | 8 => [0,1,2,9,13,14]
  | 9 => [3,4,5,8,10,15]
  | 10 => [6,7,9,11,14]
  | 11 => [0,1,2,10,12,15]
  | 12 => [3,4,5,11,13,14]
  | 13 => [6,7,8,12,15]
  | 14 => [8,10,12,15]
  | 15 => [9,11,13,14]
  | _ => []
def edge (i j : ℕ) := (gr i).testBit j
def T (k i : ℕ) := ((code k) >>> (4*i)) % 16
def five (a b c d e : ℕ) := (2^a) ||| (2^b) ||| (2^c) ||| (2^d) ||| (2^e)
def Info (k : ℕ) : Prop :=
  (∀ i j : Fin 16, edge i j=true → V16Certificate.ad (T k i) (T k j)=1) ∧
  (∀ p : Fin 5, ∃ v : Fin 16,T k v=p.val ∧ ∀ z:Fin 16,T k z=p.val → z=v) ∧
  (∀ i : Fin 16, (31:ℕ).testBit (T k i.val)=(maskAt k).testBit i.val)
instance (k) : Decidable (Info k) := by unfold Info; infer_instance
def Walk (a : ℕ) : Prop := ∀ b : Fin 16,edge a b=true → ∀ c : Fin 16,edge b c=true →
  ∀ d : Fin 16,edge c d=true → ∀ e : Fin 16,edge d e=true → edge e a=true →
  let m := five a b c d e
  slot m<158 ∧ maskAt (slot m)=m ∧ [a,b.val,c.val,d.val,e.val].Nodup
instance (a) : Decidable (Walk a) := by unfold Walk; infer_instance

def C (k p:ℕ) := ((cen k) >>> (4*p))%16
def walkVal (a b c d e : ℕ) : Bool :=
  let m:=five a b c d e
  decide (slot m<158 ∧ maskAt (slot m)=m ∧ [a,b,c,d,e].Nodup)
def walks (a : ℕ) := (nbr a).all fun b=>(nbr b).all fun c=>(nbr c).all fun d=>
  (nbr d).all fun e=>if edge e a then walkVal a b c d e else true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nbrs : ∀ i j:Fin 16, j.val ∈ nbr i.val ↔ edge i.val j.val=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem get_walk (a: Fin 16) (h:walks a.val=true) : Walk a.val := by
  intro b hb c hc d hd e he ea
  have v:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ ((nbrs a b).mpr hb))
    _ ((nbrs b c).mpr hc)) _ ((nbrs c d).mpr hd)) _ ((nbrs d e).mpr he)
  simp only [ea,if_true] at v
  exact of_decide_eq_true v
def infoB (k:ℕ) : Bool :=
  ((List.range 16).all fun i=>(nbr i).all fun j=>decide (V16Certificate.ad (T k i) (T k j)=1)) &&
  ((List.range 5).all fun p=>(decide (T k (C k p)=p)) &&
     (List.range 16).all fun z=>decide (T k z≠p ∨ z=C k p)) &&
  ((List.range 16).all fun i=>(31:ℕ).testBit (T k i)==(maskAt k).testBit i)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem get_info (k:ℕ) (h:infoB k=true) : Info k := by
  simp only [infoB,Bool.and_eq_true] at h
  obtain ⟨⟨he,hp⟩,hc⟩:=h
  constructor
  · intro i j hh
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp he _ (List.mem_range.mpr i.isLt))
      _ ((nbrs i j).mpr hh))
  constructor
  · intro p
    have pp:= List.all_eq_true.mp hp _ (List.mem_range.mpr p.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at pp
    refine ⟨⟨C k p,Nat.mod_lt _ (by decide)⟩,pp.1,?_⟩
    intro z hz
    have z':=List.all_eq_true.mp pp.2 _ (List.mem_range.mpr z.isLt)
    exact Fin.ext ((of_decide_eq_true z').resolve_left (not_not.mpr hz))
  · intro i; exact beq_iff_eq.mp (List.all_eq_true.mp hc _ (List.mem_range.mpr i.isLt))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB0 : ([0] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB1 : ([1] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB2 : ([2] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB3 : ([3] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB4 : ([4] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB5 : ([5] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB6 : ([6] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB7 : ([7] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB8 : ([8] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB9 : ([9] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB10 : ([10] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB11 : ([11] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB12 : ([12] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB13 : ([13] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB14 : ([14] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB15 : ([15] : List ℕ).all walks=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wB_all : (List.range 16).all walks=true := by
  change (([0] ++ [1] ++ [2] ++ [3] ++ [4] ++ [5] ++ [6] ++ [7] ++ [8] ++ [9] ++ [10] ++ [11] ++ [12] ++ [13] ++ [14] ++ [15] : List ℕ).all walks)=true
  simp only [List.all_append,wB0,wB1,wB2,wB3,wB4,wB5,wB6,wB7,wB8,wB9,wB10,wB11,wB12,wB13,wB14,wB15,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB0 : ([0,1,2,3,4,5] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB6 : ([6,7,8,9,10,11] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB12 : ([12,13,14,15,16,17] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB18 : ([18,19,20,21,22,23] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB24 : ([24,25,26,27,28,29] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB30 : ([30,31,32,33,34,35] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB36 : ([36,37,38,39,40,41] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB42 : ([42,43,44,45,46,47] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB48 : ([48,49,50,51,52,53] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB54 : ([54,55,56,57,58,59] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB60 : ([60,61,62,63,64,65] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB66 : ([66,67,68,69,70,71] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB72 : ([72,73,74,75,76,77] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB78 : ([78,79,80,81,82,83] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB84 : ([84,85,86,87,88,89] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB90 : ([90,91,92,93,94,95] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB96 : ([96,97,98,99,100,101] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB102 : ([102,103,104,105,106,107] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB108 : ([108,109,110,111,112,113] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB114 : ([114,115,116,117,118,119] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB120 : ([120,121,122,123,124,125] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB126 : ([126,127,128,129,130,131] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB132 : ([132,133,134,135,136,137] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB138 : ([138,139,140,141,142,143] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB144 : ([144,145,146,147,148,149] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB150 : ([150,151,152,153,154,155] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB156 : ([156,157] : List ℕ).all infoB=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem iB_all : (List.range 158).all infoB=true := by
  change (([0,1,2,3,4,5] ++ [6,7,8,9,10,11] ++ [12,13,14,15,16,17] ++ [18,19,20,21,22,23] ++ [24,25,26,27,28,29] ++ [30,31,32,33,34,35] ++ [36,37,38,39,40,41] ++ [42,43,44,45,46,47] ++ [48,49,50,51,52,53] ++ [54,55,56,57,58,59] ++ [60,61,62,63,64,65] ++ [66,67,68,69,70,71] ++ [72,73,74,75,76,77] ++ [78,79,80,81,82,83] ++ [84,85,86,87,88,89] ++ [90,91,92,93,94,95] ++ [96,97,98,99,100,101] ++ [102,103,104,105,106,107] ++ [108,109,110,111,112,113] ++ [114,115,116,117,118,119] ++ [120,121,122,123,124,125] ++ [126,127,128,129,130,131] ++ [132,133,134,135,136,137] ++ [138,139,140,141,142,143] ++ [144,145,146,147,148,149] ++ [150,151,152,153,154,155] ++ [156,157] : List ℕ).all infoB)=true
  simp only [List.all_append,iB0,iB6,iB12,iB18,iB24,iB30,iB36,iB42,iB48,iB54,iB60,iB66,iB72,iB78,iB84,iB90,iB96,iB102,iB108,iB114,iB120,iB126,iB132,iB138,iB144,iB150,iB156,Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_walk (a : Fin 16) : Walk a.val := get_walk a (List.all_eq_true.mp wB_all _ (List.mem_range.mpr a.isLt))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem all_info (k : Fin 158) : Info k.val := get_info _ (List.all_eq_true.mp iB_all _ (List.mem_range.mpr k.isLt))
end V16Packet

namespace V16Sparse
open Finset
def toN (v:V) : Fin 16 := ⟨idx v, by cases v with
  | inl a => change a.val<16; omega
  | inr a => change 8+a.val<16; omega⟩
def toV (i:Fin 16) : V :=
  if h:i.val<8 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-8,by omega⟩
theorem idx_inj : ∀ a b:V,idx a=idx b↔a=b := by decide +kernel
theorem idx_toV : ∀ i:Fin 16,idx (toV i)=i.val := by decide +kernel
theorem edge_toN : ∀ i j:V,adj i j↔V16Packet.edge (idx i) (idx j)=true := by
  decide +kernel
def typer (k : ℕ) (i : V) := V16Packet.T k (idx i)
theorem good_packet (k:Fin 158) : Good (typer k.val) := by
  obtain ⟨he,hp,hc⟩ := V16Packet.all_info k
  constructor
  · intro i; apply Nat.mod_lt; decide
  · intro i j h; exact he (toN i) (toN j) ((edge_toN i j).mp h)
  · intro p hpr
    obtain ⟨v,hv,hu⟩ := hp ⟨p,hpr⟩
    refine ⟨toV v,?_,?_⟩
    · simpa [typer,idx_toV] using hv
    · intro z hz
      have hh := hu (toN z) hz
      apply (idx_inj z (toV v)).mp; rw [idx_toV]; exact congrArg Fin.val hh
theorem cycle_map (a b c d e:V) (hab:adj a b) (hbc:adj b c) (hcd:adj c d) (hde:adj d e)
    (hea:adj e a) (w:V→ℝ) : ∃k:Fin 158, cap w (mask (typer k.val) 31)=w a+w b+w c+w d+w e := by
  have H := V16Packet.all_walk (toN a) (toN b) ((edge_toN _ _).mp hab)
    (toN c) ((edge_toN _ _).mp hbc) (toN d) ((edge_toN _ _).mp hcd)
    (toN e) ((edge_toN _ _).mp hde) ((edge_toN _ _).mp hea)
  let m:=V16Packet.five (idx a) (idx b) (idx c) (idx d) (idx e)
  change V16Packet.slot m<158 ∧ V16Packet.maskAt (V16Packet.slot m)=m ∧
    [idx a,idx b,idx c,idx d,idx e].Nodup at H
  obtain ⟨hk,hm,hdis⟩:=H
  let k:Fin 158:=⟨V16Packet.slot m,hk⟩
  refine ⟨k,?_⟩
  have es : mask (typer k.val) 31={a,b,c,d,e} := by
    ext x; rw [mask_mem]
    have ht:=(V16Packet.all_info k).2.2 (toN x)
    change (31:ℕ).testBit (typer k.val x)=(V16Packet.maskAt (V16Packet.slot m)).testBit (idx x) at ht
    rw [ht,hm]
    simp only [m,V16Packet.five,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,idx_inj,Finset.mem_insert,Finset.mem_singleton,
      or_assoc]
    constructor <;> rintro (h|h|h|h|h) <;> subst x <;> simp
  simp [List.nodup_cons,idx_inj] at hdis
  rcases hdis with ⟨⟨hab',hac',had',hae'⟩,⟨hbc',hbd',hbe'⟩,⟨hcd',hce'⟩,hde'⟩
  rw [es]
  simp [cap,hab',hac',had',hae',hbc',hbd',hbe',hcd',hce',hde']
  ring
end V16Sparse

private theorem NearEnergyIte {B : Type} {q : Prop} {d e : Decidable q} {a b c f : B}
    (h : a=b) (k : c=f) : @ite B q d a c = @ite B q e b f := by
  rw [Subsingleton.elim d e,h,k]

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1
  dsimp only
  intro w hw hn _ _ _ _ _ _ ha _ ⟨a,b,c,d,e,ab,bc,cd,de,ea,heavy⟩ _
  obtain ⟨k,hk⟩ := V16Sparse.cycle_map a b c d e ab bc cd de ea w
  have H := V16Sparse.mapped w hw hn ha (V16Sparse.typer k.val) (V16Sparse.good_packet k) (by rwa [hk])
  obtain ⟨I,p,hp,hI,hF,hQ⟩:=H
  refine ⟨I,p,hp,hI,hF,?_⟩
  calc
    _ = 25 * V16Sparse.Q (V16Sparse.profile w I p) := by
      congr 1
      unfold V16Sparse.Q
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      unfold V16Sparse.adj V16Sparse.profile V16Sparse.cap
      apply NearEnergyIte
      · apply congrArg₂ (· * ·)
        · exact NearEnergyIte rfl (NearEnergyIte rfl rfl)
        · exact NearEnergyIte rfl (NearEnergyIte rfl rfl)
      · rfl
    _ ≤ 1 := hQ
