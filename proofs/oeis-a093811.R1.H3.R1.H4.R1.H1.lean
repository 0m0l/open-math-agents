import OMAReductions.R_oeis_a093811_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6
namespace RecordDigitBound
open Finset

def digitProd (n : ℕ) := (Nat.digits 10 n).prod

theorem digitProd_suffix_bound (n s : ℕ) : digitProd n ≤ digitProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digitProd n ≤ digitProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digitProd]
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn), List.prod_cons, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]

def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)

theorem spoiled_suffix (n k : ℕ) (h : n%10^(k+1)≠10^(k+1)-1) :
    digitProd n ≤ 8*9^k*digitProd (n/10^(k+1)) := by
  induction k generalizing n with
  | zero =>
    by_cases nz : n=0
    · simp [nz,digitProd]
    have d : n%10≤8 := by norm_num at h; omega
    unfold digitProd
    rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero nz), List.prod_cons]
    simpa using Nat.mul_le_mul_right ((Nat.digits 10 (n/10)).prod) d
  | succ k ih =>
    by_cases nz : n=0
    · simp only [nz,Nat.zero_div,digitProd,Nat.digits_zero,List.prod_nil,mul_one]
      have hh : 0 < (9:ℕ)^(k+1) := by positivity
      omega
    have eq : digitProd n=(n%10)*digitProd (n/10) := by
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero nz), List.prod_cons]
    have divs : n/10/10^(k+1)=n/10^(k+1+1) := by rw [Nat.div_div_eq_div_mul,pow_succ' 10 (k+1)]
    rw [eq]
    by_cases nine : n%10=9
    · have b : n/10%10^(k+1)≠10^(k+1)-1 := by
        intro hh
        apply h
        rw [pow_succ' 10 (k+1),Nat.mod_mul,nine,hh]
        have hp : 0<(10:ℕ)^(k+1) := by positivity
        omega
      have hi := Nat.mul_le_mul_left 9 (ih (n/10) b)
      rw [divs] at hi
      rw [nine,pow_succ 9]
      nlinarith only [hi]
    · have hd : n%10≤8 := by omega
      have hi := Nat.mul_le_mul hd (digitProd_suffix_bound (n/10) (k+1))
      rw [divs] at hi
      simpa [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hi

theorem split_low_full (w n : ℕ) (long : 0<w → 10^(w-1)≤n) :
    digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have hn : 10^w≤n := by simpa using long (by omega)
    have pos : 0<n := (by positivity : 0<(10:ℕ)^w).trans_le hn
    have step : digitProd n=n%10*digitProd (n/10) := by
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) pos,List.prod_cons]
    have tail : 0<w → 10^(w-1)≤n/10 := by
      intro wp
      obtain ⟨u,rfl⟩ : ∃ u,w=u+1 := ⟨w-1,by omega⟩
      rw [pow_succ] at hn
      simpa using (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr hn
    rw [step,lowProduct,ih _ tail,Nat.div_div_eq_div_mul,pow_succ' 10 w,mul_assoc]

theorem half_record_cap {n t : ℕ} (lt : n<10^(t+2)-2) :
    digitProd (n/2) ≤ 32*9^t := by
  let d:=n/2
  let b:ℕ:=10^(t+1)
  have bp : 0<b := by dsimp [b]; positivity
  have nd : d<5*b-1 := by
    change n/2<5*10^(t+1)-1
    rw [show t+2=(t+1)+1 by omega,pow_succ] at lt
    omega
  have small : d/b<5 := (Nat.div_lt_iff_lt_mul bp).mpr (by omega)
  by_cases head : d/b=4
  · have rem : d%b≠b-1 := by
      have h:=Nat.div_add_mod' d b
      rw [head] at h
      omega
    have h:=spoiled_suffix d t rem
    change digitProd d≤_
    change digitProd d≤8*9^t*digitProd (d/b) at h
    rw [head,show digitProd 4=4 by decide] at h
    omega
  · have dp : ∀ u<4, digitProd u≤3 := by decide +revert
    have h:=digitProd_suffix_bound d (t+1)
    change digitProd d≤digitProd (d/b)*9^(t+1) at h
    have hh:=h.trans (Nat.mul_le_mul_right _ (dp _ (by omega : d/b<4)))
    rw [pow_succ] at hh
    change digitProd d≤32*9^t
    omega

/-- A prefix of the input puts the corresponding quotient prefix in at most
two consecutive integers, uniformly in the length of the unseen suffix. -/
theorem quotient_prefix_choice {n p q j h : ℕ} (band : 10^j≤q)
    (lo : p*10^j*10^h≤n) (hi : n<(p+1)*10^j*10^h) :
    (n/q)/10^h=p*10^j/q ∨ (n/q)/10^h=((p+1)*10^j-1)/q := by
  have pos : 0<q := (by positivity : 0<(10:ℕ)^j).trans_le band
  have hp : 0<(10:ℕ)^h := by positivity
  have low := (Nat.le_div_iff_mul_le hp).mpr lo
  have high := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have commute : n/q/10^h=n/10^h/q := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm q _]
  rw [commute]
  have l := Nat.div_le_div_right (c:=q) low
  have u := Nat.div_le_div_right (c:=q) (show n/10^h≤(p+1)*10^j-1 by omega)
  have step : ((p+1)*10^j-1)/q<p*10^j/q+2 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    have base := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (p*10^j/q))
    rw [Nat.succ_mul] at base
    rw [Nat.succ_mul,show p*10^j/q+2=(p*10^j/q+1)+1 by omega,Nat.succ_mul,Nat.succ_mul]
    omega
  omega

/-- The uniform upper bound summed in both record certificates. -/
theorem ordinary_node_bound {n p q j h w : ℕ} (band : 10^j≤q) (room : w≤h)
    (long : 0<w → 10^(w-1)≤n/q)
    (lo : p*10^j*10^h≤n) (hi : n<(p+1)*10^j*10^h) :
    digitProd (n/q) ≤ max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q)) *
      9^(h-w)*lowProduct w (n/q) := by
  have choice := quotient_prefix_choice band lo hi
  have cap : digitProd (n/q/10^h) ≤
      max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q)) := by
    rcases choice with eq|eq
    · rw [eq]; exact le_max_left _ _
    · rw [eq]; exact le_max_right _ _
  have middle := digitProd_suffix_bound (n/q/10^w) (h-w)
  rw [Nat.div_div_eq_div_mul (n/q) (10^w) (10^(h-w)),← pow_add,Nat.add_sub_of_le room] at middle
  rw [split_low_full w (n/q) long, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (middle.trans (Nat.mul_le_mul_right _ cap))

/-- Upper bound for the last four digits of a quotient. The residue x is the
ending of the input, and u is the ending of the cofactor. -/
def suffixCap4 (x u : ℕ) : ℕ :=
  ((range 10000).filter fun y => (u*y)%10000=x).sup (lowProduct 4)

theorem low_four_mod (d : ℕ) : lowProduct 4 (d%10000)=lowProduct 4 d := by
  have a : d%10000%10=d%10 := by omega
  have b : d%10000/10%10=d/10%10 := by omega
  have c : d%10000/10/10%10=d/10/10%10 := by omega
  have e : d%10000/10/10/10%10=d/10/10/10%10 := by omega
  simp only [lowProduct,a,b,c,e]

theorem suffix_cap_of_dvd {q n : ℕ} (dvd : q∣n) :
    lowProduct 4 (n/q) ≤ suffixCap4 (n%10000) (q%10000) := by
  let y:=n/q%10000
  have mg : (q%10000*y)%10000=n%10000 := by
    rw [← Nat.mul_mod,q.mul_div_cancel' dvd]
  have mem : y∈(range 10000).filter (fun y => (q%10000*y)%10000=n%10000) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mg⟩
  exact (low_four_mod _).symm.le.trans (le_sup (f:=lowProduct 4) mem)

def nodeHead (p j q : ℕ) : ℕ :=
  max (digitProd (p*10^j/q)) (digitProd (((p+1)*10^j-1)/q))

def rawNodeWeight (p J x q : ℕ) : ℕ :=
  let j:=Nat.log 10 q
  nodeHead p j q * 9^(J-1-j) * suffixCap4 x (q%10000)

/-- The digit product of one actual divisor, in the common integer units
of a prefix node. All dependence on the exponent K is in the last power. -/
theorem raw_weight_bound {n K t J p q : ℕ} (ts : 1≤t) (room : t+(J-1)+4≤K)
    (lower : 10^(K-1)≤n) (head : n/10^(K-t)=p) (dvd : q∣n) (qpos : 0<q)
    (small : q<10^J) :
    digitProd (n/q) ≤ rawNodeWeight p J (n%10000) q * 9^(K-(t+(J-1)+4)) := by
  let j:=Nat.log 10 q
  have lowq : 10^j≤q := Nat.pow_log_le_self _ qpos.ne'
  have highq : q<10^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have jlt : j<J := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (lowq.trans_lt small)
  let h:=K-t-j
  have kh : K-t=j+h := by dsimp [h]; omega
  have lo : p*10^j*10^h≤n := by
    rw [mul_assoc,←pow_add,←kh,←head]
    exact Nat.div_mul_le_self _ _
  have hi : n<(p+1)*10^j*10^h := by
    rw [mul_assoc,←pow_add,←kh,←head]
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(K-t))).mp (Nat.lt_succ_self _)
  have long : 10^3≤n/q := by
    apply (Nat.le_div_iff_mul_le qpos).mpr
    calc
      10^3*q ≤ 10^3*10^(j+1) := Nat.mul_le_mul_left _ highq.le
      _ = 10^(3+(j+1)) := (pow_add ..).symm
      _ ≤ 10^(K-1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := lower
  have b := ordinary_node_bound (w:=4) lowq (by dsimp [h]; omega) (fun _ => long) lo hi
  change digitProd (n/q) ≤ nodeHead p j q * 9^(h-4)*lowProduct 4 (n/q) at b
  have eh : h-4=(J-1-j)+(K-(t+(J-1)+4)) := by dsimp [h]; omega
  calc
    _ ≤ nodeHead p j q*9^(h-4)*suffixCap4 (n%10000) (q%10000) :=
      b.trans (Nat.mul_le_mul_left _ (suffix_cap_of_dvd dvd))
    _ = _ := by rw [eh,pow_add]; unfold rawNodeWeight; change _ = nodeHead p j q * _ * _ * _; ring

/-- A number ending in 9998 or 9999 behind an all-nine prefix must spoil
one of its middle digits if it precedes the two-below record. -/
theorem record_spoiled_middle {n p b K : ℕ}
    (head : n/10000/10^(b+1)=p) (shape : (p+1)*10^(b+1)*10000=10^K)
    (last : 9998≤n%10000) (before : n<10^K-2) :
    digitProd (n/10000)≤8*9^b*digitProd p := by
  rw [←head]
  apply spoiled_suffix
  intro nine
  have recover:=Nat.div_add_mod' (n/10000) (10^(b+1))
  rw [head,nine] at recover
  have hpos : 0<(10:ℕ)^(b+1) := by positivity
  have mid : n/10000+1=(p+1)*10^(b+1) := by rw [Nat.add_mul,one_mul]; omega
  rw [←mid] at shape
  omega

/-- Integer weight after the two corrections for the excluded endpoints. -/
def twoNodeWeight (p t J x q : ℕ) : ℕ :=
  let raw:=rawNodeWeight p J x q
  if q=1 ∧ p+1=10^t ∧ 9998≤x then
    8*9^(J-2)*digitProd p*suffixCap4 x 1
  else if q=2 then min raw (32*9^(t+(J-1)+4-2)) else raw

theorem two_weight_bound {n K t J p q : ℕ} (ts : 1≤t) (js : 2≤J)
    (room : t+(J-1)+4≤K) (lower : 10^(K-1)≤n) (before : n<10^K-2)
    (head : n/10^(K-t)=p) (dvd : q∣n) (qpos : 0<q) (small : q<10^J) :
    digitProd (n/q) ≤ twoNodeWeight p t J (n%10000) q * 9^(K-(t+(J-1)+4)) := by
  have raw:=raw_weight_bound ts room lower head dvd qpos small
  unfold twoNodeWeight
  dsimp only
  split_ifs with h two
  · obtain ⟨rfl,all9,last⟩:=h
    simp only [Nat.div_one]
    let b:=K-t-5
    have kh : 4+(b+1)=K-t := by dsimp [b]; omega
    have hp : n/10000/10^(b+1)=p := by
      rw [Nat.div_div_eq_div_mul,show 10000=10^4 by decide,←pow_add,kh,head]
    have shape : (p+1)*10^(b+1)*10000=10^K := by
      rw [all9,show 10000=10^4 by decide,←pow_add,←pow_add]
      congr 1; omega
    have middle:=record_spoiled_middle hp shape last before
    have long : 0<4 → 10^(4-1)≤n := fun _ =>
      (Nat.pow_le_pow_right (by decide) (by omega : 4-1≤K-1)).trans lower
    have low : lowProduct 4 n ≤ suffixCap4 (n%10000) 1 := by
      simpa using suffix_cap_of_dvd (one_dvd n)
    have be : b=J-2+(K-(t+(J-1)+4)) := by dsimp [b]; omega
    rw [split_low_full 4 n long]
    calc
      _ ≤ suffixCap4 (n%10000) 1*(8*9^b*digitProd p) := Nat.mul_le_mul low middle
      _ = _ := by rw [be,pow_add]; ring
  · subst q
    rw [← Nat.mul_min_mul_right]
    refine le_min raw ?_
    have eq : K=(K-2)+2 := by omega
    have lt : n<10^((K-2)+2)-2 := eq ▸ before
    have le:=half_record_cap lt
    have e : (t+(J-1)+4-2)+(K-(t+(J-1)+4))=K-2 := by omega
    rwa [mul_assoc,←pow_add,e]
  · exact raw

def twoNodeScore (p t J x : ℕ) : ℕ :=
  ∑ q ∈ Ico 1 (10^J), twoNodeWeight p t J x q

def twoNodeCloses (p t J x rate : ℕ) : Prop :=
  3000*twoNodeScore p t J x + 3*rate*9^(t+(J-1)+4) ≤ 4000*9^(t+(J-1)+4)

/-- The score controls all actual smaller cofactors, whether or not this
particular node already meets the final record threshold. -/
theorem two_node_weight_sum {n K t J p : ℕ} (ts : 1≤t) (js : 2≤J)
    (room : t+(J-1)+4≤K) (lower : 10^(K-1)≤n) (before : n<10^K-2)
    (head : n/10^(K-t)=p) :
    (∑ q∈n.divisors with q<10^J,digitProd (n/q)) ≤
      twoNodeScore p t J (n%10000)*9^(K-(t+(J-1)+4)) := by
  let B:=n.divisors.filter (fun q => q<10^J)
  let S:=t+(J-1)+4
  let f:=twoNodeWeight p t J (n%10000)
  have np : 0<n := (by positivity : 0<(10:ℕ)^(K-1)).trans_le lower
  have sub : B⊆Ico 1 (10^J) := by
    intro q hq
    obtain ⟨d,less⟩:=mem_filter.mp hq
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d).1 np,less⟩
  have s : (∑ q∈B,digitProd (n/q))≤twoNodeScore p t J (n%10000)*9^(K-S) := by
    calc
      _ ≤ ∑ q∈B,f q*9^(K-S) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨d,less⟩:=mem_filter.mp hq
        exact two_weight_bound ts js room lower before head (Nat.mem_divisors.mp d).1
          (mem_Ico.mp (sub hq)).1 less
      _ = (∑ q∈B,f q)*9^(K-S) := (sum_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_le_sum_of_subset sub)
  exact s

end RecordDigitBound

theorem OMA.solution : OMA.R_oeis_a093811_R1_H3_R1_H4_R1.H1 := by
  intro K n t large lower before lo hi
  exact RecordDigitBound.two_node_weight_sum (J:=9) lo (by decide) (by omega) lower before rfl
