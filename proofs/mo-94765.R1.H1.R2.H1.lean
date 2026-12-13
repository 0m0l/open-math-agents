import OMAReductions.R_mo_94765_R1_H1_R2

/-!
# Recognition of the mixed decimal boundary from thirty digit sums
Given k≥4, Q=10^k and Q≤x,y<10Q with nonzero units, agreement for the first
30 positive multipliers transfers the property of having only zeros or only
nines in the interior decimal places. Positive forms hQ+c require only 16.

The two finite recognizers process decimal digits units-first. Each row tracks
the carry and remaining budget for the corresponding multiplier. For the
negative boundary we use the digitwise nines complement. Transitions fixing a
state can be repeated arbitrarily often; the soundness proof handles them by
induction on the remaining input. Finite checks are reduced in the Lean kernel.

The original conjecture is from MathOverflow 94765. The lower-block approach,
mixed-boundary statement and notation are due to @csjune. We use the decimal
lemmas of the previously merged OMA reductions. Prepared by @PianothShaveck.
-/

/-! Multiplication transducer for decimal digit-sum signatures. -/
namespace DecimalRecognition
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_split ds_small ds_block)

structure Row where
  t : Nat
  carry : Nat
  remain : Nat
deriving DecidableEq, Repr

structure State where
  rows : List Row
  pos : Nat
  nz : Nat
deriving DecidableEq, Repr

def dsum (n : Nat) : Nat := if h : n < 10 then n else n%10 + dsum (n/10)
termination_by n
decreasing_by omega

theorem dsum_eq (n : Nat) : dsum n = digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [dsum]
    split_ifs with h
    · exact (ds_small _ h).symm
    · rw [ih _ (by omega : n/10<n),ds_split n]
      omega

theorem ds_pos {n : Nat} (h : 0<n) : 0<digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<10
    · rwa [ds_small _ small]
    · have hp := ih (n/10) (by omega) (by omega)
      rw [ds_split n]
      omega

def Row.next (a : Row) (d : Nat) : Row :=
  ⟨a.t, (a.t*d+a.carry)/10, a.remain-(a.t*d+a.carry)%10⟩

def State.next (st : State) (d : Nat) : State :=
  ⟨st.rows.map (fun a => a.next d), min 5 (st.pos+1), min 3 (st.nz + if d=0 then 0 else 1)⟩

def admissible (st : State) (d : Nat) : Bool :=
  (!(st.pos == 0 && d == 0)) && st.rows.all (fun a => (a.t*d+a.carry)%10 ≤ a.remain)

def terminal (st : State) : Bool := st.rows.all fun a => dsum a.carry == a.remain
def extendible (st : State) : Bool := st.rows.all fun a => 0 < a.remain

def safe : Nat → State → Bool
  | 0, _ => false
  | f+1, st => (List.range 10).all fun d =>
    if admissible st d then
      let u := st.next d
      (!(d != 0 && terminal u) || u.pos < 5 || u.nz == 2) &&
        (!extendible u || u == st || safe f u)
    else true

def holds (st : State) (n : Nat) : Prop :=
  ∀ a ∈ st.rows, 0 < a.t ∧ digitSum (a.t*n+a.carry)=a.remain

private theorem update_sum (a : Row) (n : Nat) :
    digitSum (a.t*n+a.carry) =
    (a.t*(n%10)+a.carry)%10 + digitSum (a.t*(n/10)+(a.t*(n%10)+a.carry)/10) := by
  have num : a.t*n+a.carry =
      10*(a.t*(n/10))+(a.t*(n%10)+a.carry) := by
    conv_lhs => rw [← Nat.mod_add_div n 10]
    ring
  rw [ds_split (a.t*n+a.carry),num]
  have hdiv : (10*(a.t*(n/10))+(a.t*(n%10)+a.carry))/10 = a.t*(n/10)+(a.t*(n%10)+a.carry)/10 := by omega
  rw [hdiv]
  omega

private theorem unzip (st : State) (n : Nat) (h : holds st n) :
    (∀ a ∈ st.rows, (a.t*(n%10)+a.carry)%10 ≤ a.remain) ∧ holds (st.next (n%10)) (n/10) := by
  constructor
  · intro a ha
    have := (h a ha).2
    rw [update_sum] at this
    omega
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    have ht := (h a ha).1
    have he := (h a ha).2
    rw [update_sum] at he
    constructor
    · exact ht
    · dsimp [Row.next]
      omega

def width (n : Nat) : Nat := if n=0 then 0 else width (n/10)+1
termination_by n
decreasing_by omega

def nonzero (n : Nat) : Nat :=
  if n=0 then 0 else nonzero (n/10) + if n%10=0 then 0 else 1
termination_by n
decreasing_by omega

theorem safe_sound (n : Nat) (hn : 0<n) (st : State) (f : Nat)
    (hu : st.pos=0 → n%10≠0) (h : holds st n) (ok : safe f st=true) :
    st.pos + width n < 5 ∨ st.nz + nonzero n = 2 := by
  induction n using Nat.strong_induction_on generalizing st f with
  | h n ih =>
    cases f with
    | zero => simp [safe] at ok
    | succ f =>
      let d := n%10
      let u := st.next d
      obtain ⟨hrem,hu'⟩ := unzip st n h
      have ad : admissible st d = true := by
        simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
          beq_iff_eq, beq_eq_false_iff_ne, List.all_eq_true, decide_eq_true_eq]
        exact ⟨hu,hrem⟩
      have checked := (List.all_eq_true.mp ok) d (List.mem_range.mpr (Nat.mod_lt n (by decide)))
      simp only [ad, if_true,Bool.and_eq_true] at checked
      have pos : u.pos = min 5 (st.pos+1) := rfl
      have nz : u.nz = min 3 (st.nz + if d=0 then 0 else 1) := rfl
      rw [width,nonzero,if_neg (by omega : n≠0),if_neg (by omega : n≠0)]
      by_cases last : n/10=0
      · have hd : d≠0 := by dsimp [d]; omega
        have fin : terminal u=true := by
          apply List.all_eq_true.mpr
          intro a ha
          have e := (hu' a ha).2
          simpa [last,dsum_eq] using e
        have tests := checked.1
        change (!(d != 0 && terminal u) || decide (u.pos < 5) || u.nz == 2) = true at tests
        simp [hd,fin] at tests
        simp only [last,show width 0=0 by rw [width]; decide,show nonzero 0=0 by rw [nonzero]; decide,
          Nat.zero_add]
        change st.pos + 1 < 5 ∨ st.nz + (if d=0 then 0 else 1) = 2
        omega
      · have ext : extendible u=true := by
          apply List.all_eq_true.mpr
          intro a ha
          obtain ⟨ht,he⟩ := hu' a ha
          rw [←he]
          exact decide_eq_true (ds_pos (by positivity))
        have next := checked.2
        change (!extendible u || u == st || safe f u)=true at next
        simp only [ext,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at next
        have smaller : u.pos+width (n/10)<5 ∨ u.nz+nonzero (n/10)=2 := by
          rcases next with e|e
          · exact ih (n/10) (by omega) (by omega) u (f+1) (by simp [pos]) hu' (e ▸ ok)
          · exact ih (n/10) (by omega) (by omega) u f (by simp [pos]) hu' e
        dsimp only [d] at nz
        omega

end DecimalRecognition

namespace DecimalRecognition
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_block)

theorem width_lower (k y : Nat) (lo : 10^k≤y) : k+1≤width y := by
  induction k generalizing y with
  | zero =>
    have hy : y≠0 := by norm_num at lo; omega
    rw [width,if_neg hy]
    omega
  | succ k ih =>
    rw [pow_succ] at lo
    have low : 10^k≤y/10 := by omega
    have hpos : 0<10^k := by positivity
    rw [width,if_neg (by omega : y≠0)]
    have := ih (y/10) low
    omega

theorem nz_pos (y : Nat) (hy : 0<y) : 0<nonzero y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rw [nonzero,if_neg (by omega : y≠0)]
    split
    · have hp := ih (y/10) (by omega) (by omega)
      omega
    · omega

theorem one_nonzero (k y : Nat) (lo : 10^k≤y) (hi : y<10^(k+1)) (h : nonzero y=1) :
    ∃ a : Nat, 0<a ∧ a≤9 ∧ y=a*10^k := by
  induction k generalizing y with
  | zero =>
    norm_num at lo hi ⊢
    exact ⟨by omega,by omega⟩
  | succ k ih =>
    rw [pow_succ] at lo hi
    have low : 10^k≤y/10 := by omega
    have high : y/10<10^(k+1) := by omega
    have hp : 0<10^k := by positivity
    have nz := nz_pos (y/10) (by omega)
    rw [nonzero,if_neg (by omega : y≠0)] at h
    split at h
    · rename_i hu
      obtain ⟨a,ap,al,eq⟩ := ih (y/10) low high (by omega)
      refine ⟨a,ap,al,?_⟩
      rw [pow_succ,←Nat.mul_assoc,←eq]
      omega
    · omega

theorem two_boundary (k y : Nat) (hk : 0<k) (low : 10^k≤y) (high : y<10^k*10)
    (units : y%10≠0) (two : nonzero y=2) : ∃ a c : Nat, 0<a ∧ a≤9 ∧ 0<c ∧ c≤9 ∧ y=a*10^k+c := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  rw [pow_succ] at low
  have pos : 0<10^j := by positivity
  have hq : nonzero (y/10)=1 := by
    rw [nonzero,if_neg (by omega : y≠0),if_neg units] at two
    omega
  obtain ⟨a,ap,al,eq⟩ := one_nonzero j (y/10) (by omega) (by omega) hq
  refine ⟨a,y%10,ap,al,by omega,by omega,?_⟩
  rw [pow_succ,←Nat.mul_assoc,←eq]
  omega

end DecimalRecognition

namespace DecimalRecognition

def initial (h c : Nat) : State :=
  ⟨(List.range 16).map (fun i => ⟨i+1, 0, dsum ((i+1)*h) + dsum ((i+1)*c)⟩),0,0⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ordered_certificate (h c : Nat) (hl : 1≤h) (ord : h≤c) (ch : c≤9) :
    safe 9 (initial h c)=true := by
  have hh : h≤9 := by omega
  have cl : 1≤c := by omega
  interval_cases h <;> interval_cases c <;> first | omega | decide +kernel
end DecimalRecognition

namespace DecimalRecognition
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_block)

theorem positive_boundary (k h c y : Nat) (hk : 4≤k) (hp : 0<h) (hl : h≤9)
    (cp : 0<c) (cl : c≤9) (lo : 10^k≤y) (hi : y<10^k*10) (units : y%10≠0)
    (same : ∀ t : Nat, 0<t → t<10^k → digitSum (t*(h*10^k+c))=digitSum (t*y)) :
    ∃ a b : Nat, 0<a ∧ a≤9 ∧ 0<b ∧ b≤9 ∧ y=a*10^k+b := by
  have big : 10000≤10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have hpairs (i : Nat) (le : i<16) :
      digitSum ((i+1)*y)=dsum ((i+1)*h)+dsum ((i+1)*c) := by
    rw [dsum_eq,dsum_eq,←same (i+1) (by omega) (by omega)]
    rw [show (i+1)*(h*10^k+c)=10^k*((i+1)*h)+(i+1)*c by ring]
    apply ds_block
    nlinarith only [Nat.mul_le_mul (show i+1≤16 by omega) cl,big]
  have holds0 : holds (initial h c) y := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact ⟨by dsimp; omega, by simpa using hpairs i (List.mem_range.mp hi)⟩
  have eq : initial h c = initial c h := by simp [initial,Nat.add_comm]
  have checked : safe 9 (initial h c)=true := by
    rcases le_total h c with ord|ord
    · exact ordered_certificate h c hp ord cl
    · rw [eq]; exact ordered_certificate c h cp ord hl
  have res := safe_sound y (by omega) (initial h c) 9 (fun _ => units) holds0 checked
  have wl := width_lower k y lo
  change 0+width y<5 ∨ 0+nonzero y=2 at res
  exact two_boundary k y (by omega) lo hi units (by omega)

end DecimalRecognition

namespace NegativeDecimalRecognition
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_split ds_small ds_block)
open DecimalRecognition (Row dsum dsum_eq width)

theorem width_zero : width 0 = 0 := by rw [width]; decide

theorem width_le_iff (n k : Nat) : width n ≤ k ↔ n < 10^k := by
  induction k generalizing n with
  | zero =>
    by_cases h : n=0
    · simp [h,width_zero]
    · rw [width,if_neg h]
      simp only [pow_zero]
      omega
  | succ k ih =>
    by_cases h : n=0
    · simp [h,width_zero]
    · rw [width,if_neg h,pow_succ]
      have hd : n/10<10^k ↔ n<10^k*10 := Nat.div_lt_iff_lt_mul (by decide)
      constructor
      · intro w
        exact hd.mp ((ih (n/10)).mp (by omega))
      · intro w
        have v := (ih (n/10)).mpr (hd.mpr w)
        omega

private theorem sum_bound (n : Nat) : digitSum n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<10
    · simp [ds_small n small]
    · rw [ds_split n]
      have h := ih (n/10) (by omega)
      omega

private theorem sum_bound_pow (n k : Nat) (hn : n<10^k) : digitSum n ≤ 9*k := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hn
    have := ih (n/10) (by omega)
    rw [ds_split n]
    omega

theorem sum_bound_mul (n t c : Nat) (hc : c<t) :
    digitSum (t*n+c) ≤ 9*width n+(t-1) := by
  let q := 10^width n
  let z := t*n+c
  have hn : n<q := (width_le_iff n (width n)).mp (by rfl)
  have hz : z<t*q := by
    have h := Nat.mul_le_mul_left t (show n+1≤q by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    dsimp [z]
    omega
  have qpos : 0<q := by dsimp [q]; positivity
  have hhi : z/q<t := (Nat.div_lt_iff_lt_mul qpos).mpr hz
  have hlo : z%q<q := Nat.mod_lt _ qpos
  have he : z=q*(z/q)+z%q := by have := Nat.mod_add_div z q; omega
  change digitSum z ≤ _
  rw [he, ds_block (width n) (z/q) (z%q) hlo]
  have hi := sum_bound (z/q)
  have lo := sum_bound_pow (z%q) (width n) hlo
  omega

structure State where
  rows : List Row
  pos : Nat
  bad : Bool
deriving DecidableEq, Repr

def Row.next (a : Row) (d : Nat) : Row :=
  ⟨a.t, (a.t*d+a.carry)/10, a.remain-(9-(a.t*d+a.carry)%10)⟩

def State.next (st : State) (d : Nat) : State :=
  ⟨st.rows.map (fun a => Row.next a d), min 5 (st.pos+1), st.bad || (st.pos != 0 && d != 9)⟩

def admissible (st : State) (d : Nat) : Bool :=
  (!(st.pos == 0 && d == 0)) && st.rows.all (fun a => 9-(a.t*d+a.carry)%10 ≤ a.remain)

def terminal (st : State) : Bool :=
  st.rows.all fun a => dsum a.carry + a.remain == a.t-1

def safe : Nat → State → Bool
  | 0, _ => false
  | f+1, st => (List.range 10).all fun d =>
    if admissible st d then
      let u := st.next d
      (!(d != 0 && terminal u) || u.pos < 5 || !st.bad) &&
        (u == st || safe f u)
    else true

def holds (st : State) (n : Nat) : Prop :=
  ∀ a ∈ st.rows, a.carry<a.t ∧ digitSum (a.t*n+a.carry)+a.remain=9*width n+(a.t-1)

private theorem update_sum (a : Row) (n : Nat) :
    digitSum (a.t*n+a.carry) =
    (a.t*(n%10)+a.carry)%10 + digitSum (a.t*(n/10)+(a.t*(n%10)+a.carry)/10) := by
  have num : a.t*n+a.carry =
      10*(a.t*(n/10))+(a.t*(n%10)+a.carry) := by
    conv_lhs => rw [← Nat.mod_add_div n 10]
    ring
  rw [ds_split (a.t*n+a.carry),num]
  have hdiv : (10*(a.t*(n/10))+(a.t*(n%10)+a.carry))/10 = a.t*(n/10)+(a.t*(n%10)+a.carry)/10 := by omega
  rw [hdiv]
  omega

private theorem next_carry (a : Row) (d : Nat) (hc : a.carry<a.t) (hd : d<10) :
    (a.t*d+a.carry)/10<a.t := by
  have h := Nat.mul_le_mul_left a.t (show d+1≤10 by omega)
  rw [Nat.mul_add,Nat.mul_one] at h
  exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)

private theorem row_update (a : Row) (n : Nat) (hn : n≠0)
    (hc : a.carry<a.t) (he : digitSum (a.t*n+a.carry)+a.remain=9*width n+(a.t-1)) :
    9-(a.t*(n%10)+a.carry)%10 ≤ a.remain ∧
    (Row.next a (n%10)).carry<a.t ∧
    digitSum (a.t*(n/10)+(Row.next a (n%10)).carry)+(Row.next a (n%10)).remain =
      9*width (n/10)+(a.t-1) := by
  have h := next_carry a (n%10) hc (Nat.mod_lt n (by decide))
  have b := sum_bound_mul (n/10) a.t _ h
  rw [width,if_neg hn,update_sum] at he
  dsimp [Row.next]
  omega

private theorem unzip (st : State) (n : Nat) (hn : n≠0) (h : holds st n) :
    (∀ a ∈ st.rows, 9-(a.t*(n%10)+a.carry)%10 ≤ a.remain) ∧ holds (st.next (n%10)) (n/10) := by
  constructor
  · intro a ha
    exact (row_update a n hn (h a ha).1 (h a ha).2).1
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact (row_update a n hn (h a ha).1 (h a ha).2).2

def middle (p n : Nat) : Prop :=
  ∀ j : Nat, (if p=0 then 1 else 0) ≤ j → j+1 < width n → n/10^j%10=9

theorem safe_sound (n : Nat) (hn : 0<n) (st : State) (f : Nat)
    (hu : st.pos=0 → n%10≠0) (h : holds st n) (ok : safe f st=true) :
    st.pos + width n < 5 ∨ st.bad=false ∧ middle st.pos n := by
  induction n using Nat.strong_induction_on generalizing st f with
  | h n ih =>
    cases f with
    | zero => simp [safe] at ok
    | succ f =>
      let d := n%10
      let u := st.next d
      obtain ⟨hrem,hu'⟩ := unzip st n (by omega) h
      have ad : admissible st d = true := by
        simp only [admissible, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp,
          beq_iff_eq, beq_eq_false_iff_ne, List.all_eq_true, decide_eq_true_eq]
        exact ⟨hu,hrem⟩
      have checked := (List.all_eq_true.mp ok) d (List.mem_range.mpr (Nat.mod_lt n (by decide)))
      simp only [ad, if_true,Bool.and_eq_true] at checked
      have pos : u.pos = min 5 (st.pos+1) := rfl
      have ppos : u.pos≠0 := by rw [pos]; omega
      have w : width n = width (n/10) + 1 := by rw [width,if_neg (by omega : n≠0)]
      by_cases last : n/10=0
      · have hd : d≠0 := by dsimp [d]; omega
        have fin : terminal u=true := by
          apply List.all_eq_true.mpr
          intro a ha
          have e := (hu' a ha).2
          simpa [last,dsum_eq,width_zero] using e
        have tests := checked.1
        change (!(d != 0 && terminal u) || decide (u.pos < 5) || !st.bad) = true at tests
        simp [hd,fin] at tests
        have one : width n=1 := by simp [w,last,width_zero]
        by_cases short : st.pos+width n<5
        · exact Or.inl short
        · refine Or.inr ⟨?_,?_⟩
          · have p : ¬u.pos<5 := by rw [pos]; omega
            simpa [p] using tests
          · intro j low high
            omega
      · have next := checked.2
        change (u == st || safe f u)=true at next
        simp only [Bool.or_eq_true,beq_iff_eq] at next
        have smaller : u.pos+width (n/10)<5 ∨ u.bad=false ∧ middle u.pos (n/10) := by
          rcases next with e|e
          · exact ih (n/10) (by omega) (by omega) u (f+1) (by simp [ppos]) hu' (e ▸ ok)
          · exact ih (n/10) (by omega) (by omega) u f (by simp [ppos]) hu' e
        rcases smaller with small | ⟨good, mid⟩
        · left
          rw [pos] at small
          omega
        · have g : st.bad=false ∧ (st.pos≠0 → d=9) := by
            simpa [u,State.next,Bool.or_eq_false_iff,Bool.and_eq_false_imp] using good
          right
          refine ⟨g.1,?_⟩
          intro j low high
          cases j with
          | zero =>
            have hp : st.pos≠0 := by
              intro e
              simp [e] at low
            simpa [d] using g.2 hp
          | succ j =>
            have result := mid j (by simp [ppos]) (by omega)
            rw [pow_succ, Nat.mul_comm (10^j), ← Nat.div_div_eq_div_mul]
            exact result

end NegativeDecimalRecognition

namespace NegativeDecimalRecognition
open OMA.S_mo_94765
open OMA.R_mo_94765_R1 (ds_split ds_small ds_block)
open DecimalRecognition (Row dsum dsum_eq width)

def initial (a c : Nat) : State :=
  ⟨(List.range 30).map (fun i =>
    let t := i+1
    ⟨t,0,9+(t-1)+dsum (t*c-1)-dsum (t*a-1)⟩),0,false⟩

private theorem complement_sum (k b : Nat) (hb : b<10^k) :
    digitSum (10^k-1-b)+digitSum b=9*k := by
  induction k generalizing b with
  | zero =>
    have : b=0 := by simpa using hb
    simp [this,digitSum]
  | succ k ih =>
    rw [pow_succ] at hb ⊢
    have pair : 10^k*10-1-b = 10*(10^k-1-b/10)+(9-b%10) := by omega
    rw [pair, ds_split (10*(10^k-1-b/10)+(9-b%10)), ds_split b]
    have eq1 : (10*(10^k-1-b/10)+(9-b%10))/10=10^k-1-b/10 := by omega
    have eq2 : (10*(10^k-1-b/10)+(9-b%10))%10=9-b%10 := by omega
    rw [eq1,eq2]
    have h := ih (b/10) (by omega)
    omega

private theorem sig (a c t k : Nat) (hA : 2≤a) (ht : 0<t) (hc : 0<c)
    (htc : t*c<10^k) :
    digitSum (t*(a*10^k-c))+digitSum (t*c-1)=digitSum (t*a-1)+9*k := by
  let q := 10^k
  have p := Nat.mul_pos ht (show 0<a by omega)
  have p' := Nat.mul_pos ht hc
  have step := congrArg (fun z=>q*z) (show t*a-1+1=t*a by omega)
  rw [Nat.mul_add,Nat.mul_one] at step
  have decomp : t*(a*q-c)=q*(t*a-1)+(q-1-(t*c-1)) := by
    rw [Nat.mul_sub_left_distrib, show t*(a*q)=q*(t*a) by ring]
    have z : t*c<q := htc
    omega
  change digitSum (t*(a*q-c))+digitSum (t*c-1)=_
  rw [decomp, ds_block _ _ _ (by change q-1-(t*c-1)<q; omega)]
  have he := complement_sum k (t*c-1) (by omega)
  change digitSum (q-1-(t*c-1))+digitSum (t*c-1)=9*k at he
  omega

private theorem small_head (a t : Nat) (ha : 2≤a) (ha' : a≤10) (ht : 0<t) :
    digitSum (t*a-1)≤9+(t-1) := by
  have h : t*a-1=t*(a-1)+(t-1) := by
    calc
      t*a-1=t*((a-1)+1)-1 := by rw [show (a-1)+1=a by omega]
      _=t*(a-1)+(t-1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have w : width (a-1)=1 := by
    have one := (width_le_iff (a-1) 1).2 (by simp; omega)
    have zero : ¬width (a-1)≤0 := by
      rw [width_le_iff]
      simp
      omega
    omega
  rw [h]
  have e := sum_bound_mul (a-1) t (t-1) (by omega)
  rwa [w] at e

theorem initial_holds (a c k y : Nat) (hk : 4≤k) (ha : 2≤a) (ha' : a≤10)
    (hc : 0<c) (hc' : c≤9) (wy : width y=k+1)
    (eqs : ∀ t : Nat, 0<t → t<10^k → digitSum (t*(a*10^k-c))=digitSum (t*y)) :
    holds (initial a c) y := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have ilt : i<30 := List.mem_range.mp hi
  let t := i+1
  have ht : 0<t := by dsimp [t]; omega
  have ht' : t≤30 := by dsimp [t]; omega
  have qmin : 10^4≤10^k := Nat.pow_le_pow_right (by decide : 0<10) hk
  have htc : t*c<10^k := by
    have b := Nat.mul_le_mul ht' hc'
    norm_num at qmin
    omega
  have eq := eqs t ht (by
    have b := Nat.mul_le_mul_left t hc
    simpa using (by omega : t<10^k))
  have p := sig a c t k ha ht hc htc
  have g := small_head a t ha ha' ht
  change 0<t ∧ digitSum (t*y+0)+(9+(t-1)+dsum (t*c-1)-dsum (t*a-1)) =
    9*width y+(t-1)
  rw [dsum_eq,dsum_eq,Nat.add_zero,wy]
  omega

private theorem mod_power (n q : Nat) (hq : 0<q) :
    n%(q*10)=10*(n/10%q)+n%10 := by
  have hlo : n/10%q<q := Nat.mod_lt _ hq
  have he : n=(10*(n/10%q)+n%10)+(q*10)*(n/10/q) := by
    calc n = n%10+10*(n/10) := (Nat.mod_add_div n 10).symm
         _ = n%10+10*(n/10%q+q*(n/10/q)) := by rw [Nat.mod_add_div (n/10) q,Nat.mod_add_div n 10]
         _ = _ := by ring
  have hs : 10*(n/10%q)+n%10<q*10 := by omega
  conv_lhs => rw [he]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

theorem all_nine_mod (n k : Nat) (digits : ∀ j<k, n/10^j%10=9) :
    n%10^k+1=10^k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have low := digits 0 (by omega)
    simp at low
    have hh := ih (n/10) (by
      intro j hj
      have hh := digits (j+1) (by omega)
      rwa [pow_succ,Nat.mul_comm (10^j),← Nat.div_div_eq_div_mul] at hh)
    rw [pow_succ,mod_power n _ (by positivity),low]
    omega

theorem boundary_of_middle (k y : Nat) (hk : 4≤k) (hy : 10^k≤y) (hy' : y<10^k*10)
    (hu : y%10≠0) (hm : middle 0 y) :
    ∃ h d : Nat, 0<h ∧ h≤9 ∧ 0<d ∧ d≤9 ∧ y=(h+1)*10^k-d := by
  have wy : width y=k+1 := by
    have up : width y≤k+1 := (width_le_iff _ _).mpr (by rwa [pow_succ])
    have low : ¬width y≤k := by rw [width_le_iff]; omega
    omega
  let q := 10^(k-1)
  have qpos : 0<q := by dsimp [q]; positivity
  have qeq : 10^k=q*10 := by
    have e : k=k-1+1 := by omega
    conv_lhs => rw [e,pow_succ]
  let h := y/(q*10)
  let d := 10-y%10
  have hd : 0<d ∧ d≤9 := by dsimp [d]; omega
  have hpos : 0<h := by
    dsimp [h]
    have w : q*10≤y := by rwa [←qeq]
    exact Nat.div_pos w (by omega)
  have hle : h≤9 := by
    dsimp [h]
    have w : y<10*(q*10) := by rw [←qeq]; omega
    have r := (Nat.div_lt_iff_lt_mul (by omega : 0<q*10)).mpr w
    omega
  have low := all_nine_mod (y/10) (k-1) (by
    intro j hj
    have e := hm (j+1) (by simp) (by omega)
    rwa [pow_succ,Nat.mul_comm (10^j),← Nat.div_div_eq_div_mul] at e)
  change y/10%q+1=q at low
  have ys : y/10%q+q*h=y/10 := by
    have e := Nat.mod_add_div (y/10) q
    rwa [Nat.div_div_eq_div_mul,Nat.mul_comm 10 q] at e
  have ih : y=(h+1)*10^k-d := by
    rw [qeq,Nat.add_mul,Nat.one_mul,← Nat.mul_assoc,Nat.mul_comm h q]
    dsimp [d]
    omega
  exact ⟨h,d,hpos,hle,hd.1,hd.2,ih⟩

end NegativeDecimalRecognition

namespace NegativeDecimalRecognition

open OMA.S_mo_94765
open DecimalRecognition (width)


set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed2 (c : Fin 9) : safe 10 (initial 2 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed3 (c : Fin 9) : safe 10 (initial 3 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed4 (c : Fin 9) : safe 10 (initial 4 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed5 (c : Fin 9) : safe 10 (initial 5 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed6 (c : Fin 9) : safe 10 (initial 6 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed7 (c : Fin 9) : safe 10 (initial 7 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed8 (c : Fin 9) : safe 10 (initial 8 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed9 (c : Fin 9) : safe 10 (initial 9 (c.val+1))=true := by
  fin_cases c <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem seed10 (c : Fin 9) : safe 10 (initial 10 (c.val+1))=true := by
  fin_cases c <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem certified (a c : Nat) (ha : 2≤a) (ha' : a≤10) (hc : 0<c) (hc' : c≤9) :
    safe 10 (initial a c)=true := by
  let i : Fin 9 := ⟨c-1, by omega⟩
  have e : i.val+1=c := by dsimp [i]; omega
  rw [←e]
  interval_cases a
  · exact seed2 i
  · exact seed3 i
  · exact seed4 i
  · exact seed5 i
  · exact seed6 i
  · exact seed7 i
  · exact seed8 i
  · exact seed9 i
  · exact seed10 i

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem negative_boundary (a c k y : Nat) (hk : 4≤k) (ha : 2≤a) (ha' : a≤10)
    (hc : 0<c) (hc' : c≤9) (hy : 10^k≤y) (hy' : y<10^k*10) (hu : y%10≠0)
    (eqs : ∀ t : Nat, 0<t → t<10^k → digitSum (t*(a*10^k-c))=digitSum (t*y)) :
    ∃ h d : Nat, 0<h ∧ h≤9 ∧ 0<d ∧ d≤9 ∧ y=(h+1)*10^k-d := by
  have wy : width y=k+1 := by
    have up := (width_le_iff y (k+1)).mpr (by rwa [pow_succ])
    have low : ¬width y≤k := by rw [width_le_iff]; omega
    omega
  have hp : 0<y := lt_of_lt_of_le (by positivity : 0<10^k) hy
  have good := safe_sound y hp
    (initial a c) 10 (fun _ => hu) (initial_holds a c k y hk ha ha' hc hc' wy eqs)
    (certified a c ha ha' hc hc')
  have m : middle 0 y := by
    change 0+width y<5 ∨ false=false ∧ middle 0 y at good
    have big : ¬(0+width y<5) := by omega
    exact (good.resolve_left big).2
  exact boundary_of_middle k y hk hy hy' hu m


end NegativeDecimalRecognition

namespace DecimalRecognition
open OMA.S_mo_94765
def Boundary (q x : Nat) : Prop :=
  ∃ h c : Nat, 0<h ∧ h≤9 ∧ 0<c ∧ c≤9 ∧ (x=h*q+c ∨ x=(h+1)*q-c)

theorem boundary_of_signature (k x y : Nat) (hk : 4≤k) (low : 10^k≤y) (high : y<10^k*10)
    (units : y%10≠0) (hx : Boundary (10^k) x)
    (signature : ∀ t : Nat, 0<t → t<10^k → digitSum (t*x)=digitSum (t*y)) :
    Boundary (10^k) y := by
  obtain ⟨h,c,hp,hl,cp,cl,hx|hx⟩ := hx
  · subst x
    obtain ⟨a,b,ap,al,bp,bl,eq⟩ := positive_boundary k h c y hk hp hl cp cl low high units signature
    exact ⟨a,b,ap,al,bp,bl,Or.inl eq⟩
  · subst x
    obtain ⟨a,b,ap,al,bp,bl,eq⟩ :=
      NegativeDecimalRecognition.negative_boundary (h+1) c k y hk (by omega) (by omega) cp cl low high units signature
    exact ⟨a,b,ap,al,bp,bl,Or.inr eq⟩
end DecimalRecognition

theorem OMA.solution : OMA.R_mo_94765_R1_H1_R2.H1 := by
  intro k a b hk qa ab bt ua ub
  dsimp only
  intro side _alphabet lower
  change (DecimalRecognition.Boundary (10^k) a ∧ ¬DecimalRecognition.Boundary (10^k) b) ∨
    (¬DecimalRecognition.Boundary (10^k) a ∧ DecimalRecognition.Boundary (10^k) b) at side
  exfalso
  rcases side with ⟨h,n⟩ | ⟨n,h⟩
  · exact n (DecimalRecognition.boundary_of_signature k a b hk (qa.trans ab.le) bt ub h lower)
  · exact n (DecimalRecognition.boundary_of_signature k b a hk qa (ab.trans bt) ua h
      (fun t tp tq => (lower t tp tq).symm))
