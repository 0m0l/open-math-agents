import OMAStatements.S_oeis_a066001
import Mathlib

/-
# Binary diagonals for the digit sum of powers of five

-- Credit: @William7743
-- Agent: Codex

Conjecture by M. F. Hasler on OEIS A066001. Lean statement credited to
@Sudharsan Rajendiran. See the discussion of the digit distribution
obstacle in #458759 and #560640. The lower bound uses the shared prime
idea in David G. Radcliffe, Digital Sums of Powers, Factorials, and
Least Common Multiples, Theorem 1 (https://radcliffe.dev/pdf/digital_sums.pdf).

Decimal carries give an exact recurrence in terms of binary digits of
successive powers of five. We prove a uniform lower bound, a bijection
for the low parity patterns, and the exact sum over a complete period.
These finite period results alone do not control a growing window.

H1 is a bulk binary digit count over a triangle. H2 controls only
downward changes of the diagonal count over short relative intervals.
Apply forward and backward secant estimates, then solve the digit sum
recurrence. The converse is proved in estimates_necessary. Both
estimates remain open.
-/

namespace OMA.R_oeis_a066001_R1

open OMA.S_oeis_a066001 Finset Filter Asymptotics
open scoped Topology

lemma sum_low (d q : ℕ) (lt : d < 10) :
    (Nat.digits 10 (d+10*q)).sum=d+(Nat.digits 10 q).sum := by
  by_cases h : d≠0 ∨ q≠0
  · rw [Nat.digits_add 10 (by decide) d q lt h,List.sum_cons]
  · push Not at h
    simp [h.1,h.2]

lemma spare_digit (q r : ℕ) (h : r < 5) :
    (Nat.digits 10 (5*q+r)).sum=(Nat.digits 10 (5*q)).sum+r := by
  have bound : 5*(q%2)+r < 10 := by omega
  have first := sum_low (5*(q%2)+r) (q/2) bound
  have second := sum_low (5*(q%2)) (q/2) (by omega)
  rw [show 5*(q%2)+r+10*(q/2)=5*q+r by omega] at first
  rw [show 5*(q%2)+10*(q/2)=5*q by omega] at second
  omega

lemma carry_rule (k x : ℕ) (lt : x < 10^k) :
    2*(Nat.digits 10 (5*x)).sum =
      (Nat.digits 10 x).sum + 9*(∑ i ∈ range k,x/10^i%2) := by
  induction k generalizing x with
  | zero =>
    have z : x=0 := by simpa using lt
    simp [z]
  | succ k ih =>
    let d := x%10
    let q := x/10
    have h : d+10*q=x := Nat.mod_add_div _ _
    have small : d<10 := Nat.mod_lt _ (by decide)
    have div : q < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr
      (by rw [← pow_succ];exact lt)
    have ten := sum_low d q small
    rw [h] at ten
    have five := sum_low (5*(d%2)) (5*q+d/2) (by omega)
    rw [show 5*(d%2)+10*(5*q+d/2)=5*x by omega,spare_digit q _ (by omega)] at five
    have rest (j : ℕ) : x/10^(j+1)%2=q/10^j%2 := by
      unfold q
      rw [pow_succ',Nat.div_div_eq_div_mul]
    rw [sum_range_succ']
    simp_rw [rest,pow_zero,Nat.div_one]
    have hq := ih q div
    have key : x%2=d%2 := by omega
    omega

lemma parity_bit (n i : ℕ) :
    5^n/10^i%2 = 5^(n-i)/2^i%2 := by
  by_cases h : i ≤ n
  · calc
      _ = (5^i * 5^(n-i))/(5^i*2^i)%2 := by
        rw [← pow_add,Nat.add_sub_of_le h,← mul_pow];rfl
      _ = _ := by rw [Nat.mul_div_mul_left _ _ (by positivity)]
  · have a : 5^n < 10^i := (Nat.pow_le_pow_left (by decide : 5 ≤ 10) n).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))
    have b : 1 < (2:ℕ)^i := Nat.one_lt_two_pow (by omega)
    rw [Nat.div_eq_of_lt a,Nat.sub_eq_zero_of_le (by omega),pow_zero,Nat.div_eq_of_lt b]

theorem digit_diagonal (n : ℕ) :
    2*a (n+1)=a n+9*(∑ i ∈ range (n+1),5^(n-i)/2^i%2) := by
  have lt : 5^n < 10^(n+1) := (Nat.pow_le_pow_left (by decide : 5 ≤ 10) n).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have d := carry_rule (n+1) (5^n) lt
  simp_rw [parity_bit] at d
  unfold a
  rw [pow_succ']
  exact d


lemma lifting (k : ℕ) :
    ∃ u : ℕ,Odd u ∧ 5^(2^k)=1+2^(k+2)*u := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨u,odd,e⟩ := ih
    refine ⟨u+2^(k+1)*u^2,odd.add_even ((even_two.pow_of_ne_zero
      (by omega : k+1 ≠ 0)).mul_right _),?_⟩
    rw [pow_succ 2 k,pow_mul,e]
    rw [show k.succ+2=k+3 by omega]
    ring

lemma toggle {k i n : ℕ} (hi : i ≤ k) (large : i+2 ≤ n) :
    5^(n+2^k-(i+2))/2^(i+2)%2 =
      if i=k then 1-(5^(n-(i+2))/2^(i+2)%2) else 5^(n-(i+2))/2^(i+2)%2 := by
  obtain ⟨u,odd,e⟩ := lifting k
  let w := 5^(n-(i+2))
  have ow : Odd w := (by decide : Odd 5).pow
  have change : 5^(n+2^k-(i+2)) = w+2^(i+2)*(2^(k-i)*(w*u)) := by
    rw [show n+2^k-(i+2)=n-(i+2)+2^k by
      rw [Nat.add_comm n,Nat.add_sub_assoc large,Nat.add_comm],pow_add,e]
    rw [← mul_assoc (2^(i+2)),← pow_add,show i+2+(k-i)=k+2 by omega]
    unfold w
    ring
  rw [change,Nat.add_mul_div_left _ _ (by positivity)]
  change (w/2^(i+2)+2^(k-i)*(w*u))%2 = if i=k then 1-(w/2^(i+2)%2) else w/2^(i+2)%2
  split
  next eq =>
    rw [eq,Nat.sub_self,pow_zero,one_mul]
    have o := Nat.odd_iff.mp (ow.mul odd)
    omega
  next ne =>
    have even := (even_two.pow_of_ne_zero (by omega : k-i ≠ 0)).mul_right (w*u)
    have e := Nat.even_iff.mp even
    omega

lemma realize_bits (k n : ℕ) (big : k+2 ≤ n) (pattern : ℕ → ℕ)
    (digits : ∀ i,pattern i < 2) :
    ∃ t : ℕ,t < 2^k ∧ ∀ i < k, 5^(n+t-(i+2))/2^(i+2)%2=pattern i := by
  induction k with
  | zero => exact ⟨0,by decide,by intro i h;omega⟩
  | succ k ih =>
    obtain ⟨t,lo,hit⟩ := ih (by omega)
    rw [pow_succ]
    by_cases last : 5^(n+t-(k+2))/2^(k+2)%2=pattern k
    · refine ⟨t,by omega,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact hit i h
      · exact last
    · refine ⟨t+2^k,by omega,?_⟩
      intro i hi
      rw [← Nat.add_assoc n,toggle (Nat.le_of_lt_succ hi) (by omega)]
      split
      next eq => subst i;have := digits k;omega
      next => exact hit i (by omega)

/-- For any k and any starting exponent at least k+2, the next 2^k
powers visit every parity pattern in positions 2 through k+1 exactly once. -/
theorem bit_window (k n : ℕ) (big : k+2 ≤ n) :
    Function.Bijective (fun (t : Fin (2^k)) (i : Fin k) =>
      (⟨(Nat.digits 10 (5^(n+t.val))).getD (i.val+2) 0 % 2,Nat.mod_lt _ (by decide)⟩ : Fin 2)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by simp⟩
  intro target
  let pattern := fun i : ℕ => if lt : i < k then (target ⟨i,lt⟩).val else 0
  have ok (i) : pattern i < 2 := by
    unfold pattern
    split
    · exact Fin.isLt _
    · decide
  obtain ⟨t,lt,works⟩ := realize_bits k n big pattern ok
  refine ⟨⟨t,lt⟩,?_⟩
  funext i
  apply Fin.ext
  change (Nat.digits 10 (5^(n+t))).getD (i.val+2) 0 %2=(target i).val
  rw [Nat.getD_digits _ _ (by decide),Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 10),
    parity_bit,works i.val i.isLt]
  simp [pattern,i.isLt]

lemma high_digit {x d k : ℕ} (short : x < 10^k) (small : d < 10) :
    (Nat.digits 10 (x+10^k*d)).sum=(Nat.digits 10 x).sum + d := by
  by_cases z : d=0
  · simp [z]
  have len : (Nat.digits 10 x).length ≤ k := by
    by_cases a : x=0
    · simp [a]
    rw [Nat.length_digits _ _ (by decide) a]
    exact Nat.log_lt_of_lt_pow a short
  have aux := Nat.digits_append_zeroes_append_digits (k:=k-(Nat.digits 10 x).length)
    (n:=x) (by decide : 1 < 10) (Nat.pos_of_ne_zero z)
  rw [Nat.add_sub_of_le len] at aux
  rw [← aux,Nat.digits_of_lt _ _ z small]
  simp

lemma final_five (n : ℕ) (pos : 0 < n) : 5^n%10=5 := by
  induction n,pos using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ,Nat.mul_mod,ih]

lemma suffix_floor {n k : ℕ} (pos : 0 < k) (le : k ≤ n) :
    5^k ≤ 5^n % 10^k := by
  have trunc : 5^k ∣ 10^k := pow_dvd_pow_of_dvd (by decide : (5:ℕ) ∣ 10) _
  have h := (Nat.dvd_mod_iff trunc).mpr (pow_dvd_pow 5 le)
  apply Nat.le_of_dvd _ h
  by_contra! z
  have small : 10 ∣ (10:ℕ)^k := dvd_pow_self _ pos.ne'
  have e := Nat.mod_mod_of_dvd (5^n) small
  rw [show 5^n%10^k=0 by omega,final_five n (pos.trans_le le)] at e
  contradiction

lemma suffix_length {n k L : ℕ} (pos : 0 < k) (le : k ≤ n)
    (short : 5^n % 10^k < 10^L) : 2*k < 3*L := by
  have e : (10:ℕ)^(2*k)<10^(3*L) := by
    calc
      _ ≤ (5^k)^3 := by
        rw [pow_mul,← pow_mul 5 k 3,Nat.mul_comm k,pow_mul 5 3 k]
        exact Nat.pow_le_pow_left (by decide : (10:ℕ)^2 ≤ 5^3) _
      _ < (10^L)^3 := Nat.pow_lt_pow_left ((suffix_floor pos le).trans_lt short) (by decide)
      _ = _ := by rw [← pow_mul,Nat.mul_comm]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp e

lemma suffix_budget {n k : ℕ} (pos : 0 < k) (le : k ≤ n) :
    let S := (Nat.digits 10 (5^n%10^k)).sum
    ∃ L : ℕ,5^n%10^k < 10^L ∧ 5 ≤ S ∧
      (L:ℝ)+1 ≤ 2*((3:ℝ)/2)^(S-5) := by
  induction k,pos using Nat.le_induction with
  | base =>
    simp only [pow_one,final_five n le]
    refine ⟨1,by decide,by decide,?_⟩
    rw [show (Nat.digits 10 5).sum=5 by decide]
    norm_num
  | succ k pk ih =>
    let y := 5^n%10^k
    let d := 5^n/10^k%10
    let t := (Nat.digits 10 y).sum
    obtain ⟨L,short,low,room⟩ := ih (by omega)
    change 5 ≤ t at low
    change (L:ℝ)+1 ≤ 2*((3:ℝ)/2)^(t-5) at room
    have next : 5^n%10^(k+1)=y+10^k*d := Nat.mod_pow_succ
    have ds : (Nat.digits 10 (5^n%10^(k+1))).sum=t+d := by
      rw [next]
      exact high_digit (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by decide))
    dsimp only
    rw [ds]
    by_cases z : d=0
    · rw [z,Nat.add_zero]
      exact ⟨L,by simpa only [next,z,mul_zero,add_zero] using short,low,room⟩
    · have link := suffix_length pk (show k ≤ n by omega) short
      refine ⟨k+1,Nat.mod_lt _ (by positivity),by omega,?_⟩
      have cap : (2:ℝ)*((k:ℝ)+2) ≤ 3*((L:ℝ)+1) := by
        exact_mod_cast (show 2*(k+2) ≤ 3*(L+1) by omega)
      have inc := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
        (show t-5+1 ≤ t+d-5 by omega)
      rw [pow_succ] at inc
      push_cast
      linarith only [cap,inc,room]

theorem digital_growth (n : ℕ) (pos : 0 < n) :
    5 ≤ a n ∧ (2*(n:ℝ)+3) < 6*((3:ℝ)/2)^(a n-5) := by
  have lt : 5^n < (10:ℕ)^n := Nat.pow_lt_pow_left (by decide) pos.ne'
  obtain ⟨L,short,low,room⟩ := suffix_budget pos (le_refl n)
  have key := suffix_length pos (le_refl n) short
  rw [Nat.mod_eq_of_lt lt] at low room
  have cap : 2*(n:ℝ)<3*(L:ℝ) := by exact_mod_cast key
  unfold a
  exact ⟨low,by linarith only [cap,room]⟩

lemma low_part (x k i : ℕ) (lt : i < k) :
    x%10^k/10^i%2=x/10^i%2 := by
  have m : (2:ℕ) ∣ 10^(k-i) :=
    dvd_trans (by decide : (2:ℕ) ∣ 10) (dvd_pow_self _ (by omega))
  rw [show (10:ℕ)^k=10^i*10^(k-i) by rw [←pow_add,Nat.add_sub_of_le lt.le],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ m]

lemma carry_truncated (x k : ℕ) :
    2*(Nat.digits 10 (5*x%10^(k+1))).sum =
      (Nat.digits 10 (x%10^k)).sum + 9*(∑ i ∈ range k,x/10^i%2) +
        10*(x/10^k%2) := by
  let r := x%10^k
  let b := x/10^k%2
  let t := 10^k
  have pos : 0 < t := by unfold t;positivity
  have lo : r < t := Nat.mod_lt _ pos
  have blt : b < 2 := Nat.mod_lt _ (by decide)
  have digit : 5*r/t<5 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have truncate : 5*x%10^(k+1) = 5*r+t*(5*b) := by
    have e : r+t*(x/t)=x := Nat.mod_add_div _ _
    have f : b+2*(x/t/2)=x/t := Nat.mod_add_div _ _
    have eq : 5*x = (5*r+t*(5*b))+10^(k+1)*(x/t/2) := by
      rw [pow_succ]
      change 5*x = (5*r+t*(5*b))+t*10*(x/t/2)
      calc
        _ = 5*(r+t*(x/t)) := by rw [e]
        _ = 5*(r+t*(b+2*(x/t/2))) := by rw [f]
        _ = _ := by ring
    have a : 5*r+t*(5*b)<10^(k+1) := by
      rw [pow_succ]
      change _ < t*10
      nlinarith [Nat.mul_le_mul_left t (show 5*b ≤ 5 by omega)]
    rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
  have new : 5*x%10^(k+1) = 5*r%t+t*(5*r/t+5*b) := by
    rw [truncate,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div]
  have inc := high_digit (k:=k) (d:=5*r/t+5*b) (Nat.mod_lt (5*r) pos) (by omega)
  have initial := high_digit (k:=k) (d:=5*r/t) (Nat.mod_lt (5*r) pos) (by omega)
  rw [Nat.mod_add_div] at initial
  have eq := carry_rule k r lo
  have same : ∑ i ∈ range k,r/10^i%2 = ∑ i ∈ range k,x/10^i%2 :=
    sum_congr rfl (fun i hi => low_part x k i (mem_range.mp hi))
  rw [same] at eq
  rw [new,inc]
  change _ = (Nat.digits 10 r).sum + 9*(∑ i ∈ range k,x/10^i%2)+10*b
  omega

lemma base_pair (n : ℕ) (big : 2 ≤ n) :
    5^n % 100 = 25 := by
  induction n,big using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ,Nat.mul_mod,ih]

lemma bit_pairs (k n : ℕ) (high : k+2 ≤ n) :
    (∑ t ∈ range (2^(k+1)),5^(n+t)/10^(k+2)%2)=2^k := by
  rw [pow_succ, Nat.mul_two,sum_range_add,← sum_add_distrib]
  calc
    _ = ∑ _t ∈ range (2^k),1 := by
      apply sum_congr rfl
      intro t _
      rw [show n+(2^k+t) = n+t+2^k by ac_rfl,parity_bit,parity_bit,
        toggle (n:=n+t) (le_refl k) (by omega),if_pos rfl]
      omega
    _ = _ := by simp

lemma odd_count_cycle (k n : ℕ) (high : k+2 ≤ n) :
    2*(∑ t ∈ range (2^k),∑ i ∈ range (k+2),5^(n+t)/10^i%2)=(k+2)*2^k := by
  induction k generalizing n with
  | zero =>
    have h : ∑ i ∈ range 2,5^n/10^i%2=1 := by
      have e : (∑ i ∈ range 2,5^n%10^2/10^i%2)=1 := by
        rw [show 5^n%10^2=25 from base_pair n high];decide
      exact (sum_congr rfl (fun i hi => (low_part (5^n) 2 i (mem_range.mp hi)).symm)).trans e
    simpa using congrArg (fun a : ℕ => 2*a) h
  | succ k ih =>
    let B := fun m => ∑ i ∈ range (k+2),5^m/10^i%2
    have split (t : ℕ) :
        (∑ i ∈ range (k+1+2),5^(n+t)/10^i%2) =
        B (n+t)+5^(n+t)/10^(k+2)%2 := sum_range_succ _ _
    simp_rw [split]
    rw [sum_add_distrib,bit_pairs k n (by omega),pow_succ,Nat.mul_two,
      sum_range_add]
    have shift : ∑ t ∈ range (2^k), B (n+(2^k+t)) =
        ∑ t ∈ range (2^k),B (n+2^k+t) := by simp only [Nat.add_assoc]
    rw [shift]
    have h1 : 2*(∑ t ∈ range (2^k),B (n+t))=(k+2)*2^k := ih n (by omega)
    have h2 : 2*(∑ t ∈ range (2^k),B (n+2^k+t))=(k+2)*2^k := ih _ (le_trans (by omega : k+2 ≤ n) (Nat.le_add_right _ _))
    nlinarith only [h1,h2]

lemma two_windows (f : ℕ → ℕ) (T n N C : ℕ) (large : N ≤ n)
    (h : ∀ m : ℕ, N ≤ m → 2*(∑ t ∈ range T,f (m+t))=C) :
    (∑ t ∈ range (2*T),f (n+t))=C := by
  rw [two_mul,sum_range_add]
  have one := h n large
  have two := h (n+T) (large.trans (Nat.le_add_right _ _))
  simp only [Nat.add_assoc] at two
  omega

/-- The expected sum of the last k+2 digits over one period is
(9k+10)/2 + 2/2^k. The identity uses only integer arithmetic. -/
theorem cycle_average (k n : ℕ) (high : k+2 ≤ n) :
    2*(∑ t ∈ range (2^k),(Nat.digits 10 (5^(n+t)%10^(k+2))).sum) =
      (9*k+10)*2^k+4 := by
  induction k generalizing n with
  | zero =>
    have e : 5^n%10^2=25 := base_pair n high
    simp only [pow_zero,sum_range_one,add_zero,e]
    decide
  | succ k ih =>
    let m := n-1
    have large : k+2 ≤ m := by unfold m;omega
    let F := fun r : ℕ => (Nat.digits 10 (5^r%10^(k+2))).sum
    let G := fun r : ℕ => ∑ i ∈ range (k+2), 5^r/10^i%2
    have split (t : ℕ) : 2*(Nat.digits 10 (5^(n+t)%10^(k+1+2))).sum =
        F (m+t)+9*G (m+t)+10*(5^(m+t)/10^(k+2)%2) := by
      rw [show n+t=m+t+1 by unfold m;omega,pow_succ']
      exact carry_truncated (5^(m+t)) (k+2)
    have f := two_windows F (2^k) m (k+2) ((9*k+10)*2^k+4) large ih
    have g := two_windows G (2^k) m (k+2) ((k+2)*2^k) large (odd_count_cycle k)
    have b := bit_pairs k m large
    rw [← pow_succ' 2 k] at f g
    rw [mul_sum]
    simp_rw [split]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,f,g,b]
    ring

lemma power_suffix (k x : ℕ) :
    (Nat.digits 2 (x % 2^k)).sum=∑ i ∈ range k,x/2^i%2 := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ,sum_range_succ,← ih]
    let t := x%2^k
    let d := x/2^k%2
    change (Nat.digits 2 (t+2^k*d)).sum=(Nat.digits 2 t).sum+d
    by_cases z : d=0
    · simp [z]
    have small : d < 2 := Nat.mod_lt _ (by decide)
    have len : (Nat.digits 2 t).length ≤ k := by
      by_cases a : t=0
      · simp [a]
      rw [Nat.length_digits _ _ (by decide) a]
      exact Nat.log_lt_of_lt_pow a (Nat.mod_lt _ (by positivity))
    have aux := Nat.digits_append_zeroes_append_digits (k:=k-(Nat.digits 2 t).length)
      (n:=t) (by decide : 1 < 2) (Nat.pos_of_ne_zero z)
    rw [Nat.add_sub_of_le len] at aux
    rw [← aux,Nat.digits_of_lt _ _ z small]
    simp

lemma triangle_total (N : ℕ) :
    (∑ n ∈ range N,∑ i ∈ range (n+1),5^(n-i)/2^i%2) =
      ∑ j ∈ range N,(Nat.digits 2 (5^j%2^(N-j))).sum := by
  simp_rw [power_suffix]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih]
    let f := fun j : ℕ => ∑ i ∈ range (N-j),5^j/2^i%2
    have extend : ∑ j ∈ range N,f j = ∑ j ∈ range (N+1),f j := by
      rw [sum_range_succ]
      simp [f]
    have reverse : (∑ i ∈ range (N+1),5^(N-i)/2^i%2) =
        ∑ j ∈ range (N+1),5^j/2^(N-j)%2 := by
      have eq := Finset.sum_range_reflect (fun j => 5^j/2^(N-j)%2) (N+1)
      refine Eq.trans ?_ eq
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show N+1-1-i=N-i by omega,show N-(N-i)=i by omega]
    rw [extend,reverse,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [show N+1-j=N-j+1 by omega,sum_range_succ]

set_option maxHeartbeats 1000000 in
lemma bracket {x y b u v w c r e : ℝ}
    (px : 0 ≤ x) (py : 0 < y) (le : y ≤ x)
    (hc : c ≤ 1) (pr : 0 < r) (pe : 0 < e)
    (small : y ≤ r*x) (cost : 5*e*x ≤ r*y)
    (base : |4*u-c*x^2| ≤ e*x^2)
    (forward : |4*v-c*(x+y)^2| ≤ e*(x+y)^2)
    (backward : |4*w-c*(x-y)^2| ≤ e*(x-y)^2)
    (plus : y*(b-r*x) ≤ v-u) (minus : u-w ≤ y*(b+r*x)) :
    |b-(c/2)*x| ≤ 2*r*x := by
  have f : e*(x+y)^2 ≤ 4*e*x^2 := by
    rw [show 4*e*x^2=e*(2*x)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) pe.le
  have g : e*(x-y)^2 ≤ 4*e*x^2 := by
    rw [show 4*e*x^2=e*(2*x)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) pe.le
  have h : c*y^2 ≤ r*x*y := by
    exact (mul_le_of_le_one_left (sq_nonneg _) hc).trans
      (by rw [sq];exact mul_le_mul_of_nonneg_right small py.le)
  have m := mul_le_mul_of_nonneg_right cost px
  have zero : 0 ≤ r*x*y := by positivity
  have bu := abs_le.mp base
  have fo := abs_le.mp forward
  have ba := abs_le.mp backward
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ py
    linarith only [bu.1,ba.2,minus,g,m,h,zero]
  · apply le_of_mul_le_mul_left _ py
    linarith only [bu.1,fo.2,plus,f,m,h,zero]

lemma endpoints {B : ℕ → ℝ} {r : ℝ} (pr : 0 < r)
    {d N n s : ℕ} (late : N ≤ n-s) (le : s ≤ n) (short : d*s ≤ n-s)
    (slow : ∀ j : ℕ,N ≤ j → ∀ m : ℕ, j ≤ m → d*(m-j) ≤ j →
      B j ≤ B m + r*j) :
    (s:ℝ)*(B n-r*n) ≤ (∑ j ∈ range (n+s),B j)-(∑ j ∈ range n,B j) ∧
    (∑ j ∈ range n,B j)-(∑ j ∈ range (n-s),B j) ≤ (s:ℝ)*(B n+r*n) := by
  rw [← sum_range_add_sum_Ico B (Nat.le_add_right n s),add_sub_cancel_left]
  have high := sum_range_add_sum_Ico B (Nat.sub_le n s)
  have back : (∑ j ∈ range n,B j)-(∑ j ∈ range (n-s),B j)=
      ∑ j ∈ Ico (n-s) n,B j := by linarith only [high]
  rw [back]
  constructor
  · have lb : (s:ℝ)*(B n-r*n)=∑ _j ∈ Ico n (n+s),(B n-r*n) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
    rw [lb]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have close : d*(i-n) ≤ n := le_trans
      (Nat.mul_le_mul_left d (by omega : i-n ≤ s)) (by omega)
    exact sub_le_iff_le_add.mpr (slow n (by omega) i lo close)
  · have ub : (s:ℝ)*(B n+r*n)=∑ _j ∈ Ico (n-s) n,(B n+r*n) := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show n-(n-s)=s by omega]
    rw [ub]
    apply sum_le_sum
    intro i hi
    obtain ⟨lo,up⟩ := mem_Ico.mp hi
    have close : d*(n-i) ≤ i := le_trans
      (Nat.mul_le_mul_left d (by omega : n-i ≤ s)) (by omega)
    exact (slow i (by omega) n up.le close).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast up.le) pr.le))

set_option maxHeartbeats 1500000 in
lemma recover_rows (B : ℕ → ℝ) (c : ℝ) (hc : c ≤ 1)
    (avg : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ,N ≤ n →
      |4*(∑ j ∈ range n,B j)-c*(n:ℝ)^2| ≤ ε*(n:ℝ)^2)
    (osc : ∀ ε : ℝ,0 < ε → ∃ d N : ℕ,0 < d ∧
      ∀ n : ℕ,N ≤ n → ∀ m : ℕ,n ≤ m → d*(m-n) ≤ n → B n ≤ B m+ε*n) :
    ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → |B n-c/2*n| ≤ ε*n := by
  intro ε he
  let r := ε/2
  have pr : 0 < r := by unfold r;positivity
  obtain ⟨d,N,_,slow⟩ := osc r pr
  obtain ⟨E,l⟩ := exists_nat_gt (1/r)
  let D := 2*d+E+2
  have pd : 0 < D := by unfold D;omega
  have hr : 1 ≤ r*D := by
    have big : (E:ℝ) ≤ D := by exact_mod_cast (show E ≤ D by unfold D;omega)
    rw [mul_comm]
    exact (div_le_iff₀ pr).mp (l.le.trans big)
  let e := r/(10*D)
  have ep : 0 < e := by unfold e;positivity
  obtain ⟨T,reg⟩ := avg e ep
  refine ⟨2*(N+T+D),?_⟩
  intro n hn
  let s := n/D
  have ps : 0 < s := Nat.div_pos (by omega) pd
  have cap : D*s ≤ n := Nat.mul_div_le n D
  have spread : 2*s ≤ n := (Nat.mul_le_mul_right s
    (show 2 ≤ D by unfold D;omega)).trans cap
  have get := endpoints (B:=B) (n:=n) (s:=s) pr (by omega) (by omega) (by
    have h : (d+1)*s ≤ n := (Nat.mul_le_mul_right s
      (show d+1 ≤ D by unfold D;omega)).trans cap
    rw [Nat.add_mul,one_mul] at h
    omega) slow
  have close : (s:ℝ) ≤ r*n := by
    calc
      _ ≤ (r*D)*s := le_mul_of_one_le_left (by positivity) hr
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) pr.le
  have room : 5*e*n ≤ r*s := by
    have step : n ≤ D*(2*s) := by
      have h : n < (s+1)*D := (Nat.div_lt_iff_lt_mul pd).mp (by change s < s+1;omega)
      exact h.le.trans (by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (by omega))
    have reach : (n:ℝ) ≤ D*(2*s:ℝ) := by exact_mod_cast step
    unfold e
    field_simp
    linarith only [reach]
  have next := reg (n+s) (by omega)
  have prev := reg (n-s) (by omega)
  rw [Nat.cast_add] at next
  rw [Nat.cast_sub (by omega)] at prev
  rw [show ε=2*r by unfold r;ring]
  exact bracket (by positivity) (by exact_mod_cast ps) (by exact_mod_cast
    (show s ≤ n by omega)) hc pr ep close room (reg n (by omega)) next prev get.1 get.2

set_option maxHeartbeats 1200000 in
lemma carry_limit (s B : ℕ → ℝ) (c : ℝ) (pos : 0 < c)
    (rule : ∀ n : ℕ,2*s (n+1)=s n+9*B n)
    (close : ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → |B n-c/2*n| ≤ ε*n) :
    Asymptotics.IsEquivalent atTop s (fun n : ℕ => 4.5*c*(n:ℝ)) := by
  have nz : ∀ᶠ n : ℕ in atTop,4.5*c*(n:ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one nz).mpr
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε*(4.5*c)/3
  have pd : 0 < δ := by unfold δ;positivity
  obtain ⟨N,near⟩ := close (δ/9) (by positivity)
  let C := |s N-4.5*c*N|+9*c
  have room : 9*c ≤ C := le_add_of_nonneg_left (abs_nonneg _)
  have bound (n : ℕ) (late : N ≤ n) : |s n-4.5*c*n| ≤ C+δ*n := by
    induction n,late using Nat.le_induction with
    | base =>
      unfold C
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    | succ n ge ih =>
      have step := rule n
      have h := abs_le.mp (near n ge)
      have old := abs_le.mp ih
      rw [Nat.cast_succ]
      apply abs_le.mpr
      constructor <;> linarith only [step,h.1,h.2,old.1,old.2,room,pos,pd]
  obtain ⟨M,lim⟩ := exists_nat_gt (C/δ)
  filter_upwards [eventually_ge_atTop (N+M+1)] with n hn
  have high : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have large : C < (n:ℝ)*δ := (div_lt_iff₀ pd).mp
    (lim.trans_le (by exact_mod_cast (show M ≤ n by omega)))
  change dist (s n/(4.5*c*(n:ℝ))) 1 < ε
  have denominator : 0 < 4.5*c*(n:ℝ) := by positivity
  rw [Real.dist_eq,div_sub_one denominator.ne',abs_div,abs_of_pos denominator,
    div_lt_iff₀ denominator]
  have bound' := bound n (by omega)
  have gap := mul_pos high pd
  unfold δ at large bound' gap
  linarith only [large,bound',gap]

/-- Mean total number of 1 bits in a triangle of truncated binary powers. -/
def H1 : Prop :=
  ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n →
    |4*((∑ j ∈ range n,(Nat.digits 2 (5^j%2^(n-j))).sum : ℕ):ℝ) -
      Real.logb 10 5*(n:ℝ)^2| ≤ ε*(n:ℝ)^2

/-- Diagonals do not lose a fixed fraction of their length in arbitrarily
short relative intervals. Large upward jumps are not excluded directly. -/
def H2 : Prop :=
  let B := fun n : ℕ => ((∑ i ∈ range (n+1),5^(n-i)/2^i%2 : ℕ):ℝ)
  ∀ ε : ℝ,0 < ε → ∃ d N : ℕ,0 < d ∧
    ∀ n : ℕ,N ≤ n → ∀ m : ℕ,n ≤ m → d*(m-n) ≤ n → B n ≤ B m+ε*n

lemma relative_error (s : ℕ → ℝ) (A : ℝ) (pos : 0 < A)
    (eq : Asymptotics.IsEquivalent atTop s (fun n : ℕ => A*n)) :
    ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → |s n-A*n| ≤ ε*n := by
  have nz : ∀ᶠ n : ℕ in atTop,A*(n:ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 < (n:ℝ) := by exact_mod_cast hn
    positivity
  have lim := (Asymptotics.isEquivalent_iff_tendsto_one nz).mp eq
  intro ε he
  obtain ⟨N,h⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp lim (ε/A) (by positivity))
  refine ⟨N+1,?_⟩
  intro n late
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pp : 0 < A*n := mul_pos pos np
  have near : dist (s n/(A*n)) 1 < ε/A := h n (by omega)
  rw [Real.dist_eq,div_sub_one pp.ne',abs_div,abs_of_pos pp,
    div_lt_iff₀ pp] at near
  refine near.le.trans_eq ?_
  field_simp

lemma scale_cutoff (c ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ,∀ n : ℕ,N ≤ n → c ≤ ε*n := by
  obtain ⟨N,h⟩ := exists_nat_gt (c/ε)
  refine ⟨N,?_⟩
  intro n hn
  exact ((div_lt_iff₀ pos).mp (h.trans_le
    (show (N:ℝ) ≤ n by exact_mod_cast hn))).le.trans_eq (mul_comm _ _)

lemma rows_necessary (s B : ℕ → ℝ) (c : ℝ) (pos : 0 < c)
    (rule : ∀ n : ℕ, 2*s (n+1)=s n+9*B n)
    (eq : Asymptotics.IsEquivalent atTop s (fun n : ℕ => 4.5*c*n)) :
    ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → |B n-c/2*n| ≤ ε*n := by
  intro ε he
  obtain ⟨N,near⟩ := relative_error s (4.5*c) (by positivity) eq ε he
  obtain ⟨M,cap⟩ := scale_cutoff (2*c+ε) ε he
  refine ⟨N+M,?_⟩
  intro n hn
  have e := rule n
  have a := near n (by omega)
  have b := near (n+1) (by omega)
  rw [Nat.cast_succ] at b
  have bound := cap n (by omega)
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b,bound,e,pos,he]

lemma total_necessary (B : ℕ → ℝ) (c : ℝ) (pos : 0 < c)
    (rows : ∀ ε : ℝ,0 < ε → ∃ N : ℕ,∀ n : ℕ,N ≤ n → |B n-c/2*n| ≤ ε*n) :
    ∀ ε : ℝ,0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |4*(∑ j ∈ range n,B j)-c*(n:ℝ)^2| ≤ ε*(n:ℝ)^2 := by
  intro ε he
  obtain ⟨N,close⟩ := rows (ε/8) (by positivity)
  obtain ⟨M,cost⟩ := scale_cutoff (2*c) ε he
  let L := N+M
  let D := |4*(∑ j ∈ range L,B j)-c*(L:ℝ)^2|
  have all (n : ℕ) (ge : L ≤ n) :
      |4*(∑ j ∈ range n,B j)-c*(n:ℝ)^2| ≤ D+(ε/2)*(n:ℝ)^2 := by
    induction n,ge using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ n late ih =>
      have h := close n (by unfold L at late;omega)
      have b := cost n (by unfold L at late;omega)
      rw [sum_range_succ,Nat.cast_succ]
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp ih,abs_le.mp h,b,he,pos]
  obtain ⟨T,hT⟩ := scale_cutoff (2*D) ε he
  refine ⟨L+T+1,?_⟩
  intro n hn
  refine (all n (by omega)).trans ?_
  have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have e := hT n (by omega)
  have sq : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  linarith only [e,mul_le_mul_of_nonneg_left sq he.le]

theorem estimates_necessary
    (hyp : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n:ℝ))
      (fun n : ℕ => 4.5 * Real.logb 10 5 * (n:ℝ))) : H1 ∧ H2 := by
  let B := fun n : ℕ => ((∑ i ∈ range (n+1),5^(n-i)/2^i%2 : ℕ):ℝ)
  let c := Real.logb 10 5
  have pc : 0 < c := Real.logb_pos (by norm_num) (by norm_num)
  have rule (n : ℕ) : 2*(a (n+1):ℝ)=a n+9*B n := by
    unfold B
    exact_mod_cast digit_diagonal n
  have rows := rows_necessary (fun n => (a n:ℝ)) B c pc rule hyp
  constructor
  · intro ε he
    obtain ⟨N,ready⟩ := total_necessary B c pc rows ε he
    refine ⟨N,?_⟩
    intro n hn
    have h := ready n hn
    unfold B at h
    rw [← Nat.cast_sum,triangle_total] at h
    exact h
  · intro ε he
    obtain ⟨N,ready⟩ := rows (ε/3) (by positivity)
    refine ⟨1,N,by decide,?_⟩
    intro n hn m ge short
    rw [one_mul] at short
    change B n ≤ B m+ε*n
    have l := ready n hn
    have h := ready m (hn.trans ge)
    have lo : (n:ℝ) ≤ m := by exact_mod_cast ge
    have hi : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
    linarith only [abs_le.mp l,abs_le.mp h,mul_le_mul_of_nonneg_left lo pc.le,
      mul_le_mul_of_nonneg_left hi he.le]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066001.main := by
  intro first second
  let B := fun n : ℕ => ((∑ i ∈ range (n+1),5^(n-i)/2^i%2 : ℕ):ℝ)
  let c := Real.logb 10 5
  have pos : 0 < c := Real.logb_pos (by norm_num) (by norm_num)
  have cap : c ≤ 1 := by
    have h := Real.logb_lt_logb (b:=10) (x:=5) (y:=10) (by norm_num) (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one (by norm_num)] at h
    exact h.le
  refine carry_limit (fun n => (a n:ℝ)) B c pos ?_ (recover_rows B c cap ?_ second)
  · intro n
    unfold B
    exact_mod_cast digit_diagonal n
  · intro ε he
    obtain ⟨N,h⟩ := first ε he
    refine ⟨N,?_⟩
    intro n hn
    unfold B
    rw [← Nat.cast_sum,triangle_total]
    exact h n hn

end OMA.R_oeis_a066001_R1
