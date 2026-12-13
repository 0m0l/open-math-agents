import OMAReductions.R_oeis_a236025_R1

-- Reduction oeis-a236025.R1.H3.R1 of step oeis-a236025.R1.H3
-- Credit: @ksepehr

namespace OMA.R_oeis_a236025_R1_H3_R1

/-!
## A236025, restrictions on a possible equality in the tail

Normalize the common radical to a squarefree k. Both counts are even,
and passing to the larger input cannot increase the divisor count.
We treat four divisors separately, then equal larger counts, and
finally a strict decrease to at least six divisors. The three cases
at the end are the remaining open tasks.

The sum estimates use pairs of complementary divisors. They give
quantitative separation between the gap and the two coefficients,
and, for equal counts, an upper bound on the smaller prime divisor
of the larger input. The four-divisor case also imposes restrictions
on both prime successors and on their common squarefree part.
-/

namespace Gap
open OMA.R_oeis_a236025_R1 ArithmeticFunction Finset

lemma ordered {k r u v m n : ℕ} (km : m+1=k*(u+r)^2) (kn : n+1=k*(v+r)^2)
    (lt : m<n) : u<v := by
  by_contra! h
  have := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.add_le_add_right h r) 2)
  omega

lemma product_obstruction {p q k u r : ℕ} (h1 : p*q+1=k*(u+r)^2)
    (h2 : (p+1)*(q+1)=(k*u^2)^2) : k ∣ p+q := by
  apply (Nat.dvd_add_right (show k ∣ p*q+1 from ⟨_,h1⟩)).mp
  rw [show p*q+1+(p+q)=(p+1)*(q+1) by ring,h2,mul_pow,sq k]
  exact ⟨k*(u^2)^2,by rw [mul_assoc]⟩

lemma sigma_bounds {n : ℕ} (hn : 1 < n) :
    n+1 ≤ sigma 1 n ∧ 2*sigma 1 n ≤ n.divisors.card*(n+1) := by
  rw [sigma_one_apply]
  constructor
  · have sub : ({n,1} : Finset ℕ) ⊆ n.divisors := by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact Nat.mem_divisors_self _ (by omega)
      obtain rfl := mem_singleton.mp h
      exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
    rwa [sum_insert (by simp;omega : n ∉ ({1} : Finset ℕ)),sum_singleton] at h
  · calc
      _ = ∑ d ∈ n.divisors, (d+n/d) := by
        rw [sum_add_distrib,Nat.sum_div_divisors n (fun x => x),two_mul]
      _ ≤ ∑ _d ∈ n.divisors, (n+1) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp hd
        have eq := Nat.mul_div_cancel' dv
        have ld := Nat.pos_of_dvd_of_pos dv (by omega : 0 < n)
        have up : 0 < n/d := Nat.div_pos (Nat.le_of_dvd (by omega) dv) ld
        nlinarith
      _ = _ := by rw [sum_const,smul_eq_mul]

lemma squareProduct (S : Finset ℕ) (f : ℕ → ℕ)
    (h : Odd (∏ p ∈ S, (f p+1))) : ∃ x, (∏ p ∈ S, p^(f p)) = x^2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert p S hp ih =>
    rw [prod_insert hp] at h ⊢
    obtain ⟨⟨d,hd⟩,hs⟩ := Nat.odd_mul.mp h
    obtain ⟨a,ha⟩ := ih hs
    exact ⟨p^d*a,by rw [show f p=d*2 by omega,pow_mul,ha,mul_pow]⟩

lemma evenCount {n k u r : ℕ} (hn : 1 < n) (km : n+1=k*(u+r)^2)
    (hs : (sigma 1 n)^2=(k*u^2)^n.divisors.card) : Even n.divisors.card := by
  by_contra h
  have odd := Nat.not_even_iff_odd.mp h
  have hn0 : n ≠ 0 := by omega
  have hp := odd
  rw [Nat.card_divisors hn0] at hp
  obtain ⟨a,ha⟩ := squareProduct n.primeFactors n.factorization hp
  rw [← Nat.prod_primeFactors_pow_factorization hn0] at ha
  obtain ⟨i,he⟩ := odd
  let y := k*u^2
  let w := k*(u+r)*u
  change (sigma 1 n)^2=y^n.divisors.card at hs
  have hw : (n+1)*y=w^2 := by rw [km]; dsimp [w,y];ring
  have eq : (y^i*w)^2 = (sigma 1 n)^2*(n+1) := by
    rw [mul_pow,←hw,hs,he,pow_succ y (2*i),mul_comm 2 i,pow_mul]
    ring
  have dv := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (sigma 1 n)^2 ∣ (y^i*w)^2 from ⟨_,eq⟩)
  obtain ⟨b,hb⟩ := dv
  rw [hb,mul_pow] at eq
  have pos : 0 < sigma 1 n := lt_of_lt_of_le (by omega) (sigma_bounds hn).1
  have eb := Nat.eq_of_mul_eq_mul_left (pow_pos pos 2) eq
  rcases le_or_gt b a with l|l
  · have := Nat.pow_le_pow_left l 2
    omega
  have hi := Nat.pow_le_pow_left (show a+1 ≤ b from l) 2
  have posA : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at ha;omega
  nlinarith

lemma profile {n k u r : ℕ} (hn : 1 < n) (hp : ¬ n.Prime) (hk : 0 < k)
    (km : n+1=k*(u+r)^2) (hs : (sigma 1 n)^2=(k*u^2)^n.divisors.card) :
    ∃ e, 1 ≤ e ∧ n.divisors.card = 2*(e+1) ∧ sigma 1 n = (k*u^2)^(e+1) ∧
      0 < u ∧ (u+r)^2 ≤ (k*u^2)^e*u^2 ∧ (k*u^2)^e*u^2 ≤ (e+1)*(u+r)^2 := by
  obtain ⟨j,hj⟩ := evenCount hn km hs
  have ct := (divisor_bounds n hn hp).1
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [← two_mul] at hj
  have eq : sigma 1 n=(k*u^2)^(e+1) := by
    apply (Nat.pow_left_inj (by decide : 2≠0)).mp
    rwa [hj,mul_comm 2 (e+1),pow_mul] at hs
  obtain ⟨lo,hi⟩ := sigma_bounds hn
  rw [eq] at lo
  have pu : 0 < u := Nat.pos_of_ne_zero fun h => by simp [h] at lo
  rw [hj,mul_assoc,eq] at hi
  have hhi := Nat.le_of_mul_le_mul_left hi (by decide : 0 < 2)
  rw [pow_succ,km] at lo hhi
  refine ⟨e,by omega,hj,eq,pu,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    convert lo using 1
    ring
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.succ_eq_add_one] at hhi
    convert hhi using 1 <;> ring

end Gap

namespace Gap
open OMA.R_oeis_a236025_R1 ArithmeticFunction

lemma scaled {k r u v e f : ℕ} (hu : 0 < u) (lt : u < v) (hr : 0 < r)
    (low : (u+r)^2 ≤ (k*u^2)^e*u^2)
    (high : (k*v^2)^f*v^2 ≤ (f+1)*(v+r)^2) :
    (k*v^2)^f < (f+1)*(k*u^2)^e := by
  have step : (v+r)*u < (u+r)*v := by nlinarith
  have cross : (v+r)^2*u^2 < (u+r)^2*v^2 := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left step (by decide)
  have hv : 0 < v := by omega
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ u^2*v^2 from Nat.zero_le _)
  calc
    _ = (k*v^2)^f*v^2*u^2 := by ring
    _ ≤ (f+1)*(v+r)^2*u^2 := Nat.mul_le_mul_right _ high
    _ < (f+1)*(u+r)^2*v^2 := by
      rw [mul_assoc,mul_assoc (f+1)]
      exact Nat.mul_lt_mul_of_pos_left cross (by omega)
    _ ≤ (f+1)*((k*u^2)^e*u^2)*v^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low)
    _ = _ := by ring

lemma consecutive {u v : ℕ} (lt : u < v) (d : ℕ) : (d+1)*u^d ≤ v^(d+1) := by
  induction d with
  | zero => simpa using (show 1 ≤ v by omega)
  | succ d h =>
    calc
      _ = ((d+1)*u^d)*u + u^(d+1) := by ring
      _ ≤ v^(d+1)*u + v^(d+1) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.pow_le_pow_left lt.le _)
      _ = v^(d+1)*(u+1) := by ring
      _ ≤ v^(d+1)*v := Nat.mul_le_mul_left _ lt
      _ = v^(d+1+1) := (pow_succ _ _).symm

lemma leap {u v k : ℕ} (lt : u < v) (hk : 0 < k) {e : ℕ} (he : 1 ≤ e) :
    (e+2)*(k*u^2)^e ≤ (k*v^2)^(e+1) := by
  have hv : 0 < v := by omega
  calc
    _ = k^e*((e+2)*u^(2*e)) := by rw [mul_pow,pow_mul]; ring
    _ ≤ k^e*((2*e+1)*u^(2*e)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ k^e*v^(2*e+1) := Nat.mul_le_mul_left _ (consecutive lt _)
    _ ≤ k^(e+1)*v^(2*(e+1)) := Nat.mul_le_mul
      (Nat.pow_le_pow_right hk (by omega)) (Nat.pow_le_pow_right hv (by omega))
    _ = _ := by rw [mul_pow,pow_mul]

/-- The larger input cannot have more divisors. -/
lemma direction {k u v e f : ℕ} (hk : 0 < k) (hu : 0 < u) (lt : u < v)
    (he : 1 ≤ e) (h : (k*v^2)^f < (f+1)*(k*u^2)^e) : f ≤ e := by
  by_contra! g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
  have hi := leap lt hk (by omega : 1 ≤ j)
  exact h.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by positivity : 0 < k*u^2) (by omega : e ≤ j))).trans hi)

theorem nonincreasing {k r u v m n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hm : 1 < m) (lt : m < n) (mp : ¬ m.Prime) (np : ¬ n.Prime)
    (km : m+1 = k*(u+r)^2) (kn : n+1 = k*(v+r)^2)
    (sm : (sigma 1 m)^2 = (k*u^2)^m.divisors.card)
    (sn : (sigma 1 n)^2 = (k*v^2)^n.divisors.card) :
    n.divisors.card ≤ m.divisors.card := by
  obtain ⟨e,he,em,_,hu,low,_⟩ := profile hm mp hk km sm
  obtain ⟨f,_,en,_,_,_,high⟩ := profile (by omega) np hk kn sn
  have uv := ordered km kn lt
  have := direction hk hu uv he (scaled hu uv hr low high)
  omega

end Gap

namespace Gap
open Finset ArithmeticFunction

/-- The endpoint pair of divisors has sum n+1. The next possible
pair has sum at most n/2+2. Every remaining pair has sum ≤ n/3+3.
We sum over all divisors so that no choice of representatives is needed. -/
lemma refined_sum {n e : ℕ} (hn : 1 < n) (ct : n.divisors.card = 2*(e+1)) :
    6*sigma 1 n ≤ (2*e+7)*n+18*(e+1) := by
  let w (x : ℕ) := (if x=1 then 4*n else 0) + (if x=2 then n else 0)
  have weight : ∑ d ∈ n.divisors, w d ≤ 5*n := by
    simp only [w,sum_add_distrib,sum_ite_eq']
    split_ifs <;> omega
  have bound (x y : ℕ) (xy : x*y=n) (hx : 0 < x) (hy : 0 < y) :
      6*(x+y) ≤ (2*n+18)+(w x+w y) := by
    by_cases h : x=1
    · have : 4*n ≤ w x := by simp [w,h]
      rw [h,one_mul] at xy
      omega
    by_cases h' : y=1
    · have : 4*n ≤ w y := by simp [w,h']
      rw [h',mul_one] at xy
      omega
    by_cases h2 : x=2
    · have : n ≤ w x := by simp [w,h2]
      rw [h2] at xy
      omega
    by_cases h3 : y=2
    · have : n ≤ w y := by simp [w,h3]
      rw [h3] at xy
      omega
    nlinarith [show 3 ≤ x by omega,show 3 ≤ y by omega,Nat.zero_le (w x+w y)]
  have h : 12*sigma 1 n ≤ n.divisors.card*(2*n+18) + 2*(5*n) := by
    calc
      12*sigma 1 n = ∑ d ∈ n.divisors, 6*(d+n/d) := by
        rw [← Finset.mul_sum,sum_add_distrib,Nat.sum_div_divisors n (fun x => x),sigma_one_apply]
        ring
      _ ≤ ∑ d ∈ n.divisors, ((2*n+18)+(w d+w (n/d))) := by
        apply sum_le_sum
        intro d hd
        have hdv := (Nat.mem_divisors.mp hd).1
        have pos := Nat.pos_of_dvd_of_pos hdv (by omega : 0 < n)
        exact bound _ _ (Nat.mul_div_cancel' hdv) pos (Nat.div_pos (Nat.le_of_dvd (by omega) hdv) pos)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,Nat.sum_div_divisors n w]
        rw [two_mul (5*n)]
        exact Nat.add_le_add_left (Nat.add_le_add weight weight) _
  rw [ct] at h
  nlinarith

lemma refined {n e : ℕ} (hn : 100000000 < n) (ct : n.divisors.card = 2*(e+1)) :
    600*sigma 1 n ≤ (201*e+701)*(n+1) := by
  have h := refined_sum (by omega) ct
  nlinarith [Nat.mul_le_mul_left (e+1) (show 1800 ≤ n by omega)]

lemma strong_gap {n k v r e : ℕ} (hn : 100000000 < n)
    (he : 1 ≤ e) (en : n+1 = k*(v+r)^2) (ct : n.divisors.card = 2*(e+1))
    (es : sigma 1 n = (k*v^2)^(e+1)) : 83*v < r := by
  let y := k*v^2
  have lower := (sigma_bounds (by omega : 1 < n)).1
  have hy : 2 ≤ y := by
    by_contra! low
    have sm := Nat.pow_le_pow_left (by omega : y ≤ 1) (e+1)
    rw [one_pow] at sm
    change sigma 1 n = y^(e+1) at es
    omega
  have power (j : ℕ) (hj : 1 ≤ j) : (j+1)*y^2 ≤ 2*y^(j+1) := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      calc
        _ ≤ (j+1)*y^2*y := by
          rw [mul_right_comm (j+1)]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ 2*y^(j+1)*y := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [mul_assoc,← pow_succ]
  have hh := (sigma_bounds (by omega : 1 < n)).2
  rw [ct,es,mul_assoc] at hh
  have sq : y^2 ≤ 2*(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < e+1)
    exact (power e he).trans (hh.trans (le_of_eq (by ring)))
  by_contra! h
  have bound : (n+1)^2 ≤ 84^4 * y^2 := by
    rw [en,mul_pow,← pow_mul]
    calc
      _ ≤ k^2*(84*v)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
      _ = _ := by dsimp [y]; ring
  have nu : n+1 ≤ 84^4*2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+1)
    rw [← pow_two,mul_assoc]
    exact bound.trans (Nat.mul_le_mul_left _ sq)
  omega

end Gap

namespace Gap
open ArithmeticFunction

lemma factor_bound (e : ℕ) (he : 1 ≤ e) :
    (201*e+701)*756^2*9^(2*e) < 600*839^2*10^(2*e) := by
  induction e,he using Nat.le_induction with
  | base => decide +kernel
  | succ e he ih =>
    calc
      _ = ((201*(e+1)+701)*81)*756^2*9^(2*e) := by
        rw [Nat.mul_succ 2 e,pow_add]
        ring
      _ ≤ ((201*e+701)*100)*756^2*9^(2*e) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = ((201*e+701)*756^2*9^(2*e))*100 := by ring
      _ < (600*839^2*10^(2*e))*100 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = _ := by rw [Nat.mul_succ 2 e,pow_add];ring

/-- The normalized coefficients for equal divisor counts differ
by less than one ninth of the smaller coefficient. -/
lemma close_coefficients {k r u v e : ℕ} (he : 1 ≤ e)
    (hk : 0 < k) (hu : 0 < u) (uv : u < v) (gap : 83*v < r)
    (low : (u+r)^2 ≤ (k*u^2)^e*u^2)
    (hi : 600*(k*v^2)^(e+1) ≤ (201*e+701)*(k*(v+r)^2)) : 9*v < 10*u := by
  by_contra! wide
  have hv : 0 < v := by omega
  have cmp : 839*u*(v+r) ≤ 756*v*(u+r) := by
    nlinarith [Nat.mul_le_mul_right r wide,Nat.mul_le_mul_left u gap.le]
  have side : 839^2*(v+r)^2 ≤ 756^2*v^2*(k*u^2)^e := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hu 2)
    calc
      _ = (839*u*(v+r))^2 := by ring
      _ ≤ (756*v*(u+r))^2 := Nat.pow_le_pow_left cmp _
      _ = 756^2*v^2*(u+r)^2 := by ring
      _ ≤ 756^2*v^2*((k*u^2)^e*u^2) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  have growth : 10^(2*e)*(k*u^2)^e ≤ 9^(2*e)*(k*v^2)^e := by
    calc
      _ = k^e*(10*u)^(2*e) := by rw [mul_pow _ _ e,mul_pow 10,pow_mul u];ring
      _ ≤ k^e*(9*v)^(2*e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wide _)
      _ = _ := by rw [mul_pow _ _ e,mul_pow 9,pow_mul v];ring
  have high : 600*(k*v^2)^e*v^2 ≤ (201*e+701)*(v+r)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [pow_succ] at hi
    convert hi using 1 <;> ring
  have ans : 600*839^2*10^(2*e) ≤ (201*e+701)*756^2*9^(2*e) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (k*u^2)^e*v^2 by positivity)
    calc
      _ = 600*839^2*(10^(2*e)*(k*u^2)^e)*v^2 := by ring
      _ ≤ 600*839^2*(9^(2*e)*(k*v^2)^e)*v^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ growth)
      _ = 839^2*9^(2*e)*(600*(k*v^2)^e*v^2) := by ring
      _ ≤ 839^2*9^(2*e)*((201*e+701)*(v+r)^2) := Nat.mul_le_mul_left _ high
      _ = 9^(2*e)*(201*e+701)*(839^2*(v+r)^2) := by ring
      _ ≤ 9^(2*e)*(201*e+701)*(756^2*v^2*(k*u^2)^e) := Nat.mul_le_mul_left _ side
      _ = _ := by ring
  exact (factor_bound e he).not_ge ans

end Gap

namespace Gap
open Finset ArithmeticFunction

/-- Each non-endpoint divisor is at most n/p, where p is the smallest prime factor. -/
lemma least_bound {n e : ℕ} (hn : 1 < n) (ct : n.divisors.card = 2*(e+1)) :
    n.minFac * sigma 1 n ≤ n.minFac * (n+1) + 2*e*n := by
  have hn' : n ∈ n.divisors := Nat.mem_divisors_self _ (by omega)
  have hone : 1 ∈ n.divisors.erase n :=
    Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  let T := (n.divisors.erase n).erase 1
  have hT : T.card = 2*e := by
    dsimp [T]
    rw [card_erase_of_mem hone,card_erase_of_mem hn',ct]
    omega
  have h : n.minFac * (∑ d ∈ T, d) ≤ 2*e*n := by
    rw [Finset.mul_sum,← hT,← smul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro d hd
    obtain ⟨ne,hd'⟩ := mem_erase.mp (mem_erase.mp hd).2
    obtain ⟨x,hx⟩ := (Nat.mem_divisors.mp hd').1
    have hx2 : 2 ≤ x := by
      by_contra! small
      interval_cases x <;> simp at hx <;> omega
    have dvd : x ∣ n := ⟨d,by rw [mul_comm];exact hx⟩
    exact (Nat.mul_le_mul_right d (Nat.minFac_le_of_dvd hx2 dvd)).trans
      (by rw [mul_comm];exact hx.ge)
  have total : sigma 1 n = (n+1) + ∑ d ∈ T, d := by
    rw [sigma_one_apply,← add_sum_erase n.divisors (fun x => x) hn',
      ← add_sum_erase (n.divisors.erase n) (fun x => x) hone,add_assoc]
  rw [total,mul_add]
  exact Nat.add_le_add_left h _

lemma increment (u d t : ℕ) :
    (u+t*d)*u^t ≤ u*(u+d)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ (u+t*d)*u^t*(u+d) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (t*d*d*u^t)]
      _ ≤ u*(u+d)^t*(u+d) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

end Gap

namespace Gap
open ArithmeticFunction

lemma weighted {k r e u v p : ℕ} (_hu : 0 < u) (lt : u < v) (hr : 0 < r)
    (hp : 0 < p)
    (low : (u+r)^2 ≤ (k*u^2)^e*u^2)
    (high : p*((k*v^2)^e*v^2) ≤ (p+2*e)*(v+r)^2) :
    p*(k*v^2)^e < (p+2*e)*(k*u^2)^e := by
  have step : (v+r)*u < (u+r)*v := by nlinarith
  have cross : (v+r)^2*u^2 < (u+r)^2*v^2 := by
    rw [← mul_pow,← mul_pow]
    exact Nat.pow_lt_pow_left step (by decide)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ u^2*v^2 from Nat.zero_le _)
  calc
    _ = p*((k*v^2)^e*v^2)*u^2 := by ring
    _ ≤ (p+2*e)*(v+r)^2*u^2 := Nat.mul_le_mul_right _ high
    _ < (p+2*e)*(u+r)^2*v^2 := by
      rw [mul_assoc,mul_assoc (p+2*e)]
      exact Nat.mul_lt_mul_of_pos_left cross (by omega)
    _ ≤ (p+2*e)*((k*u^2)^e*u^2)*v^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low)
    _ = _ := by ring

/-- Equal divisor counts force a small prime factor of the larger input.
The coefficient u and the difference v-u can both be scaled freely. -/
theorem least_prime {k r e u v n : ℕ} (hk : 0 < k) (hu : 0 < u)
    (lt : u<v) (hr : 0 < r) (hn : 1<n)
    (ct : n.divisors.card=2*(e+1)) (kn : n+1=k*(v+r)^2)
    (lo : (u+r)^2 ≤ (k*u^2)^e*u^2) (sn : sigma 1 n=(k*v^2)^(e+1)) :
    n.minFac * (v-u) < u := by
  let p := n.minFac
  have hp : 0 < p := Nat.minFac_pos n
  have hi : p*((k*v^2)^e*v^2) ≤ (p+2*e)*(v+r)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      _ = p*sigma 1 n := by rw [sn,pow_succ];ring
      _ ≤ p*(n+1) + 2*e*n := least_bound hn ct
      _ ≤ p*(n+1) + 2*e*(n+1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = k*((p+2*e)*(v+r)^2) := by rw [kn];ring
  by_contra! h
  apply (weighted hu lt hr hp lo hi).not_ge
  have hi' : (p+2*e)*u ≤ p*(u+2*e*(v-u)) := by
    change u ≤ p*(v-u) at h
    nlinarith [Nat.mul_le_mul_left (2*e) h]
  have inc := increment u (v-u) (2*e)
  rw [Nat.add_sub_of_le lt.le] at inc
  apply Nat.le_of_mul_le_mul_right _ hu
  calc
    _ = k^e*((p+2*e)*u)*u^(2*e) := by rw [mul_pow,pow_mul];ring
    _ ≤ k^e*(p*(u+2*e*(v-u)))*u^(2*e) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi')
    _ = k^e*p*((u+2*e*(v-u))*u^(2*e)) := by ring
    _ ≤ k^e*p*(u*v^(2*e)) := Nat.mul_le_mul_left _ inc
    _ = _ := by rw [mul_pow,pow_mul];ring

end Gap

namespace Gap
open ArithmeticFunction Finset
lemma divisible_four {n : ℕ} (hn : 1 < n) (np : ¬ n.Prime) (ct : n.divisors.card = 4) :
    ∃ p q : ℕ, p = n.minFac ∧ p.Prime ∧ p < q ∧ n=p*q ∧
      sigma 1 n = (p+1)*(q+1) ∧ (q.Prime ∨ q = p^2) := by
  let p := n.minFac
  let q := n/p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have hp := pp.one_lt
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpq : n = p*q := (Nat.mul_div_cancel' hd).symm
  have le : p ≤ q := Nat.minFac_le_div (by omega) np
  have lt : p < q := by
    refine le.lt_of_ne fun h => ?_
    have h2 : n = p^2 := hpq.trans (by rw [h,pow_two])
    have num : n.divisors.card = 3 := by
      rw [← sigma_zero_apply,h2,sigma_zero_apply_prime_pow pp]
    omega
  have up : q < n := by nlinarith
  have qd : q ∣ n := ⟨p,by rw [mul_comm];exact hpq⟩
  have shape : ({1,p,q,n}:Finset ℕ) = n.divisors := by
    apply eq_of_subset_of_card_le
    · intro d h
      simp only [mem_insert,mem_singleton] at h
      apply Nat.mem_divisors.mpr
      exact ⟨by rcases h with h|h|h|h <;> rw [h] <;> first | assumption | exact one_dvd _, by omega⟩
    · rw [ct,card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
        card_insert_of_notMem (by simp;omega),card_singleton]
  refine ⟨p,q,rfl,pp,lt,hpq,?_,?_⟩
  · rw [sigma_one_apply,←shape,sum_insert (by simp;omega),sum_insert (by simp;omega),
      sum_insert (by simp;omega),sum_singleton]
    nlinarith
  by_cases pr : q.Prime
  · exact Or.inl pr
  right
  have mid {a : ℕ} (ha : 1 < a) (lo : a < q) (dv : a ∣ q) : a = p := by
    have mem : a ∈ n.divisors := Nat.mem_divisors.mpr ⟨dv.trans qd,by omega⟩
    rw [← shape] at mem
    simp only [mem_insert,mem_singleton] at mem
    omega
  obtain ⟨a,b,al,bl,ab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp pr
  have ha : 1 < a := by
    by_contra! h
    interval_cases a <;> simp at ab <;> omega
  have hb : 1 < b := by
    by_contra! h
    interval_cases b <;> simp at ab <;> omega
  calc
    q = a*b := ab.symm
    _ = p^2 := by
      rw [mid ha al ⟨b,ab.symm⟩,mid hb bl ⟨a,by rw [mul_comm];exact ab.symm⟩,pow_two]

end Gap

namespace Gap
open ArithmeticFunction

lemma cube_obstruction {p y : ℕ} (pp : p.Prime) (big : 11 ≤ p)
    (hs : (p+1)*(p^2+1) = y^2) : False := by
  have bound : 2*y + (p+2) < p^2 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show p^2-(p+2) ≤ 2*y by omega) 2
    have h0 : p+2 ≤ p^2 := by nlinarith
    obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le h0
    have heq : s^2 ≤ 4*y^2 := by
      rw [he,Nat.add_sub_cancel_left,mul_pow] at hsq
      exact hsq
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le big
    have ex : s = x^2+21*x+108 := by nlinarith
    rw [← hs,ex,hx] at heq
    nlinarith [Nat.zero_le (x^4),Nat.zero_le (x^3),Nat.zero_le (x^2)]
  have large : p+2 < 2*y := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    nlinarith [show 0 < p^3 by positivity]
  let a := 2*y-(p+2)
  let b := 2*y+(p+2)
  have ha : 0 < a := by dsimp [a];omega
  have ab : b=a+2*p+4 := by dsimp [a,b];omega
  have sm : b < p^2 := bound
  have dv : p^2 ∣ a*b := by
    refine ⟨4*p+3,?_⟩
    have he : a+(p+2)=2*y := Nat.sub_add_cancel large.le
    have sq := congrArg (fun t : ℕ => t^2) he
    rw [ab]
    nlinarith
  by_cases pa : p ∣ a
  · have nb : ¬ p ∣ b := by
      intro pb
      rw [ab] at pb
      have h := (Nat.dvd_add_right (dvd_add pa (dvd_mul_left p 2))).mp pb
      have := Nat.le_of_dvd (by decide) h
      omega
    have da := ((pp.coprime_iff_not_dvd.mpr nb).pow_left 2).dvd_of_dvd_mul_right dv
    have := Nat.le_of_dvd ha da
    omega
  have db := ((pp.coprime_iff_not_dvd.mpr pa).pow_left 2).dvd_of_dvd_mul_left dv
  exact sm.not_ge (Nat.le_of_dvd (by omega) db)
end Gap

namespace Gap
open ArithmeticFunction

lemma pq {n y : ℕ} (hn : 100000000 < n) (np : ¬ n.Prime) (ct : n.divisors.card = 4)
    (sm : sigma 1 n = y^2) :
    ∃ p q : ℕ, p = n.minFac ∧ p.Prime ∧ q.Prime ∧ p < q ∧ n=p*q ∧
      (p+1)*(q+1)=y^2 := by
  obtain ⟨p,q,small,pp,lt,eq,s,pr⟩ := divisible_four (by omega) np ct
  rw [s] at sm
  refine ⟨p,q,small,pp,?_,lt,eq,sm⟩
  rcases pr with a|a
  · exact a
  subst q
  have big : 11 ≤ p := by
    by_contra! hl
    have b := Nat.pow_le_pow_left (show p ≤ 10 by omega) 3
    rw [show p^3=p*p^2 by ring] at b
    omega
  exact (cube_obstruction pp big sm).elim

lemma near_square {p q k u r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (hk : 0 < k) (en : p*q+1=k*(u+r)^2)
    (sn : (p+1)*(q+1)=(k*u^2)^2) :
    1 < k ∧ k ∣ p^2-1 := by
  have hp2 := hp.two_le
  have dv := product_obstruction en sn
  constructor
  · by_contra! h
    have one : k=1 := by omega
    rw [one,one_mul] at en sn
    let x := u+r
    have ex : p*q+1=x^2 := en
    have hx : 2 ≤ x := by nlinarith
    have up : x < q := by
      by_contra! a
      nlinarith [Nat.pow_le_pow_left a 2,Nat.mul_le_mul_right q lt]
    have prod : (x-1)*(x+1)=p*q := by
      have hs : x-1+1=x := Nat.sub_add_cancel (by omega)
      nlinarith
    have df : q ∣ (x-1)*(x+1) := prod.symm ▸ (dvd_mul_left q p)
    have low : q ≤ x+1 := by
      rcases hq.dvd_mul.mp df with left|right
      · have := Nat.le_of_dvd (by omega) left
        omega
      · exact Nat.le_of_dvd (by omega) right
    have eq : x+1=q := by omega
    rw [eq] at prod
    have eq' := Nat.eq_of_mul_eq_mul_right hq.pos prod
    have small : x < u^2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left (show x+1 ≤ u^2 by omega) 2]
  · have val : p*(p+q)=p*q+1+(p^2-1) := by
      have hs : p^2-1+1=p^2 := Nat.sub_add_cancel (by nlinarith)
      nlinarith
    have full : k ∣ p*(p+q) := dvd_mul_of_dvd_right dv p
    rw [val] at full
    exact (Nat.dvd_add_right (show k ∣ p*q+1 from ⟨_,en⟩)).mp full

end Gap

namespace Gap

lemma reject_two {q k u r : ℕ} (hk : 1 < k) (dv : k ∣ 2^2-1)
    (en : 2*q+1=k*(u+r)^2)
    (sn : (2+1)*(q+1)=(k*u^2)^2) : False := by
  have eq : k=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dv |>.resolve_left (by omega)
  rw [eq] at en sn
  rw [mul_pow] at sn
  omega

lemma reject_three {q y : ℕ} (hq : q.Prime) (lt : 3 < q)
    (sn : (3+1)*(q+1)=y^2) : False := by
  have dv : (2:ℕ)^2 ∣ y^2 := ⟨q+1,sn.symm⟩
  obtain ⟨x,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dv
  have h : q+1=x^2 := by nlinarith
  have hx : 3 ≤ x := by
    by_contra! a
    have := Nat.pow_le_pow_left (by omega : x ≤ 2) 2
    omega
  have eq : (x-1)*(x+1)=q := by
    have hs : x-1+1=x := Nat.sub_add_cancel (by omega)
    nlinarith
  have d := Nat.dvd_prime hq |>.mp (show x-1 ∣ q from ⟨x+1,eq.symm⟩)
  rcases d with d|d <;> nlinarith

lemma reject_five {q k u r : ℕ} (hk : 1 < k) (sf : Squarefree k) (dv : k ∣ 5^2-1)
    (en : 5*q+1=k*(u+r)^2)
    (sn : (5+1)*(q+1)=(k*u^2)^2) : False := by
  have hd : (3:ℕ) ∣ k*u^2 :=
    (show Nat.Prime 3 by decide).dvd_of_dvd_pow (show 3 ∣ (k*u^2)^2 by rw [←sn];omega)
  obtain ⟨z,hz⟩ := hd
  rw [hz,mul_pow] at sn
  have nd : ¬ 3 ∣ k := by
    intro h
    have t : 3 ∣ 5*q+1 := en.symm ▸ dvd_mul_of_dvd_left h _
    omega
  have k4 : ¬ 4 ∣ k := by
    intro h
    exact (show ¬ IsUnit (2:ℕ) by simp) (sf 2 h)
  have kd : k ∣ 24 := dv
  have l : k ≤ 24 := Nat.le_of_dvd (by decide) kd
  have table : ∀ i : Fin 25, 1 < i.val → i.val ∣ 24 → ¬ 3 ∣ i.val →
      ¬ 4 ∣ i.val → i.val=2 := by decide +kernel
  have eq : k=2 := table ⟨k,by omega⟩ hk kd nd k4
  have mod5 : ∀ x : ℕ, (2*x^2)%5 ≠ 1 := by
    intro x
    rw [Nat.mul_mod,Nat.pow_mod]
    have h := Nat.mod_lt x (by decide : 0 < 5)
    generalize x%5=t at *
    interval_cases t <;> decide
  rw [eq] at en
  exact mod5 (u+r) (by omega)
end Gap

namespace Gap
open ArithmeticFunction

lemma square_parts {p q k v r : ℕ} (_hk : 0 < k) (_hv : 0 < v)
    (en : p*q+1=k*(v+r)^2) (sn : (p+1)*(q+1)=(k*v^2)^2) :
    ∃ d x z : ℕ, Squarefree d ∧ 0 < d ∧ 0 < x ∧ 0 < z ∧
      p+1=d*x^2 ∧ q+1=d*z^2 ∧ k*v^2=d*x*z ∧ d ∣ 2*v := by
  obtain ⟨d,x,hd,hx,fa,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.succ_pos p)
  have decomp : x^2*(d*(q+1))=(k*v^2)^2 := by rw [←mul_assoc,fa,sn]
  obtain ⟨t,ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show x^2 ∣ (k*v^2)^2 from ⟨_,decomp.symm⟩)
  rw [ht,mul_pow] at decomp
  have db := Nat.eq_of_mul_eq_mul_left (pow_pos hx 2) decomp
  obtain ⟨z,hz⟩ := sf.isRadical 2 t ⟨q+1,db.symm⟩
  rw [hz,mul_pow,sq d,mul_assoc] at db
  have fb := Nat.eq_of_mul_eq_mul_left hd db
  have zp : 0 < z := by
    by_contra! f
    rw [show z=0 by omega] at fb
    simp at fb
  have fx : p+1=d*x^2 := by rw [mul_comm,fa]
  have y : k*v^2=d*x*z := by rw [ht,hz];ring
  refine ⟨d,x,z,sf,hd,hx,zp,fx,fb,y,?_⟩
  have dv : d ∣ k*v := sf.isRadical 2 (k*v) ⟨x*z*k,by rw [show (k*v)^2=k*v^2*k by ring,y];ring⟩
  have dv' : d ∣ (p*q+1)*v := by
    rw [en,show k*(v+r)^2*v=k*v*(v+r)^2 by ring]
    exact dvd_mul_of_dvd_left dv _
  have sum : d ∣ (p+1)*q*v := by rw [fx];exact ⟨x^2*q*v,by ring⟩
  have aux : d ∣ (q+1)*v := by rw [fb];exact ⟨z^2*v,by ring⟩
  apply (Nat.dvd_add_right sum).mp
  rw [show (p+1)*q*v+2*v=(p*q+1)*v+(q+1)*v by ring]
  exact dvd_add dv' aux

theorem four_shape {n k v r : ℕ} (hn : 100000000 < n) (np : ¬ n.Prime)
    (hk : 0 < k) (sf : Squarefree k) (hv : 0 < v) (ct : n.divisors.card=4)
    (kn : n+1=k*(v+r)^2) (sn : sigma 1 n=(k*v^2)^2) :
    ∃ p q d x z : ℕ, p=n.minFac ∧ 7 ≤ p ∧ p.Prime ∧ q.Prime ∧ p<q ∧ n=p*q ∧
      1 < k ∧ k ∣ p^2-1 ∧ Squarefree d ∧ 0 < d ∧ 0 < x ∧ x < z ∧
      p+1=d*x^2 ∧ q+1=d*z^2 ∧ k*v^2=d*x*z ∧ d ∣ 2*v := by
  obtain ⟨p,q,small,pp,qp,lt,eq,s⟩ := pq hn np ct sn
  rw [eq] at kn
  obtain ⟨large,dv⟩ := near_square pp qp lt hk kn s
  have low : 7 ≤ p := by
    by_contra! h
    have key : p=2 ∨ p=3 ∨ p=5 := by
      have tab : ∀ a : Fin 7, a.val.Prime → a.val=2 ∨ a.val=3 ∨ a.val=5 := by decide
      exact tab ⟨p,h⟩ pp
    rcases key with h|h|h <;> rw [h] at lt dv kn s
    · exact reject_two large dv kn s
    · exact reject_three qp lt s
    · exact reject_five large sf dv kn s
  obtain ⟨d,x,z,sd,hd,hx,_,a,b,c,t⟩ := square_parts hk hv kn s
  have xz : x<z := by
    by_contra! le
    have := Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)
    omega
  exact ⟨p,q,d,x,z,small,low,pp,qp,lt,eq,large,dv,sd,hd,hx,xz,a,b,c,t⟩

end Gap

namespace Gap
open ArithmeticFunction

lemma ratio_smaller {m n p q a b : ℕ} (lt : m<n) (mp : 1<p)
    (pa : p ≤ a) (ab : a ≤ b) (hm : m=p*q) (hn : n=a*b) :
    (a+1)*(b+1)*(m+1) < (p+1)*(q+1)*(n+1) := by
  have lim : p*(a+b) ≤ p^2+n := by nlinarith
  have strict : (p^2+n)*(m+1) < (p^2+m)*(n+1) := by
    have pos : 0 < (p^2-1)*(n-m) := Nat.mul_pos (Nat.sub_pos_of_lt (by nlinarith)) (by omega)
    have one : 1 ≤ p^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel one,Nat.sub_add_cancel lt.le]
  have h : (a+b)*(m+1) < (p+q)*(n+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [← mul_assoc,← mul_assoc p (p+q),show p*(p+q)=p^2+m by nlinarith]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ lim) strict
  rw [show (a+1)*(b+1)=n+1+(a+b) by nlinarith,
    show (p+1)*(q+1)=m+1+(p+q) by nlinarith]
  nlinarith

theorem decline {m n k r u v : ℕ} (hm : 100000000 < m) (lt : m<n)
    (mp : ¬ m.Prime) (np : ¬ n.Prime) (_hk : 0 < k) (_hr : 0 < r)
    (ct : m.divisors.card=4) (ct' : n.divisors.card=4)
    (km : m+1=k*(u+r)^2) (kn : n+1=k*(v+r)^2)
    (sm : sigma 1 m = (k*u^2)^2) (sn : sigma 1 n = (k*v^2)^2) :
    n.minFac < m.minFac := by
  obtain ⟨p,q,pm,pp,_,_,hm',sp⟩ := pq hm mp ct sm
  obtain ⟨a,b,an,_,_,ab,hn',sa⟩ := pq (by omega) np ct' sn
  by_contra! hh
  have h := ratio_smaller lt pp.one_lt (show p ≤ a by omega) ab.le hm' hn'
  rw [sa,sp,km,kn] at h
  have uv := ordered km kn lt
  have cmp : u^2*(v+r) ≤ v^2*(u+r) := by
    calc
      _ = u*(u*(v+r)) := by ring
      _ ≤ v*(v*(u+r)) := Nat.mul_le_mul uv.le (by nlinarith)
      _ = _ := by ring
  have hc := Nat.mul_le_mul_left (k^3) (Nat.pow_le_pow_left cmp 2)
  apply h.not_ge
  calc
    _ = k^3*(u^2*(v+r))^2 := by ring
    _ ≤ k^3*(v^2*(u+r))^2 := hc
    _ = _ := by ring
end Gap

namespace Gap
open ArithmeticFunction

lemma wide_gap {n k v r f : ℕ} (hn : 100000000 < n)
    (hf : 2 ≤ f) (en : n+1=k*(v+r)^2) (ct : n.divisors.card=2*(f+1))
    (es : sigma 1 n=(k*v^2)^(f+1)) : 380*v < r := by
  let y := k*v^2
  have lower := (sigma_bounds (by omega : 1 < n)).1
  have hy : 2 ≤ y := by
    by_contra! low
    have sm := Nat.pow_le_pow_left (by omega : y ≤ 1) (f+1)
    rw [one_pow] at sm
    change sigma 1 n = y^(f+1) at es
    omega
  have power (j : ℕ) (hj : 2 ≤ j) : (j+1)*y^3 ≤ 3*y^(j+1) := by
    induction j,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      calc
        _ ≤ (j+1)*y^3*y := by
          rw [mul_right_comm (j+1)]
          exact Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ 3*y^(j+1)*y := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [mul_assoc,← pow_succ]
  have hh := (sigma_bounds (by omega : 1 < n)).2
  rw [ct,es,mul_assoc] at hh
  have cube : y^3 ≤ 3*(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < f+1)
    exact (power f hf).trans ((Nat.mul_le_mul_left 3 (Nat.le_of_mul_le_mul_left hh (by decide))).trans (le_of_eq (by ring)))
  by_contra! h
  have bound : (n+1)^3 ≤ 381^6 * y^3 := by
    rw [en,mul_pow,← pow_mul]
    calc
      _ ≤ k^3*(381*v)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
      _ = _ := by dsimp [y]; ring
  have nu : (n+1)^2 ≤ 381^6*3 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n+1)
    rw [← pow_succ,mul_assoc]
    exact bound.trans (Nat.mul_le_mul_left _ cube)
  have := Nat.pow_le_pow_left (show 100000000 ≤ n+1 by omega) 2
  omega

lemma tight {k r u v m n : ℕ} (hk : 0 < k) (hu : 0 < u) (_lt : u < v)
    (close : 9*v<10*u) (gap : 380*v < r)
    (km : m+1=k*(u+r)^2) (kn : n+1=k*(v+r)^2) :
    1904*(n+1) < 1905*(m+1) := by
  have x : 3809*(v+r) ≤ 3810*(u+r) := by omega
  rw [km,kn]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 3809^2 from Nat.zero_le _)
  calc
    _ = 1904*k*(3809*(v+r))^2 := by ring
    _ ≤ 1904*k*(3810*(u+r))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left x _)
    _ = (1904*3810^2)*(k*(u+r)^2) := by ring
    _ < (1905*3809^2)*(k*(u+r)^2) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

end Gap

open ArithmeticFunction Gap

/-- Four divisors on the larger side. A prime cube is impossible.
The two prime successors have a common squarefree part d dividing
2v, and their product is determined by the squarefree parameter k.
If both counts are four the least prime must strictly decrease. -/
def H1 : Prop :=
  ∀ k r u v e m p q d x z : ℕ, 1 < k → Squarefree k → 0 < u → u < v →
    83*v < r → 1 ≤ e → 100000000 < m → m < p*q → ¬ m.Prime →
    m.divisors.card = 2*(e+1) → m+1=k*(u+r)^2 → sigma 1 m=(k*u^2)^(e+1) →
    7 ≤ p → p.Prime → q.Prime → p < q → k ∣ p^2-1 → p*q+1=k*(v+r)^2 →
    Squarefree d → 0 < d → 0 < x → x < z → p+1=d*x^2 → q+1=d*z^2 →
    k*v^2=d*x*z → d ∣ 2*v →
    (e=1 → 9*v < 10*u ∧ p*(v-u)<u ∧ p < m.minFac) → False

/-- Equal counts at least six. The inputs must be extremely close,
and the gap in coefficients forces a small prime divisor of n. -/
def H2 : Prop :=
  ∀ k r u v e m n : ℕ, 0 < k → Squarefree k → 10 ≤ u → u < v →
    9*v < 10*u → 380*v < r → 2 ≤ e → 100000000 < m → m < n →
    1904*(n+1) < 1905*(m+1) → n.minFac*(v-u) < u →
    ¬ m.Prime → ¬ n.Prime →
    m.divisors.card=2*(e+1) → n.divisors.card=2*(e+1) →
    m+1=k*(u+r)^2 → n+1=k*(v+r)^2 →
    sigma 1 m=(k*u^2)^(e+1) → sigma 1 n=(k*v^2)^(e+1) → False

/-- A strict decrease to at least six divisors. Both ratios of
neighboring powers are bounded, one in each direction. -/
def H3 : Prop :=
  ∀ k r u v e f m n : ℕ, 0 < k → Squarefree k → 0 < u → u < v →
    380*v < r → 2 ≤ f → f < e → 100000000 < m → m < n →
    ¬ m.Prime → ¬ n.Prime →
    m.divisors.card=2*(e+1) → n.divisors.card=2*(f+1) →
    m+1=k*(u+r)^2 → n+1=k*(v+r)^2 →
    sigma 1 m=(k*u^2)^(e+1) → sigma 1 n=(k*v^2)^(f+1) →
    (k*v^2)^f < (f+1)*(k*u^2)^e →
    600*(k*u^2)^(e+1) < (201*e+701)*(k*v^2)^(f+1) → False

theorem normalized (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {k r u v m n : ℕ} (hk : 0 < k) (sf : Squarefree k)
    (hr : 0 < r) (hm : 100000000 < m) (lt : m < n)
    (mp : ¬ m.Prime) (np : ¬ n.Prime)
    (km : m+1=k*(u+r)^2) (kn : n+1=k*(v+r)^2)
    (sm : (sigma 1 m)^2=(k*u^2)^m.divisors.card)
    (sn : (sigma 1 n)^2=(k*v^2)^n.divisors.card) : False := by
  have hn : 100000000 < n := by omega
  obtain ⟨e,he,cm,pm,hu,lo,_⟩ := profile (by omega) mp hk km sm
  obtain ⟨f,hf,cn,pn,hv,_,hi⟩ := profile (by omega) np hk kn sn
  have uv := ordered km kn lt
  have gap := strong_gap hn hf kn cn pn
  have power := scaled hu uv hr lo hi
  have fe := direction hk hu uv he power
  have equal (eq : f=e) : 9*v < 10*u ∧ n.minFac*(v-u)<u := by
    subst f
    have up := refined hn cn
    rw [pn,kn] at up
    exact ⟨close_coefficients he hk hu uv gap lo up,
      least_prime hk hu uv hr (by omega) cn kn lo pn⟩
  by_cases four : f=1
  · subst f
    obtain ⟨p,q,d,x,z,a,b,c,g,i,j,t,w,sd,hd,hx,xz,fp,fq,y,dv⟩ :=
      four_shape hn np hk sf hv cn kn pn
    refine h₁ k r u v e m p q d x z t sf hu uv gap he hm (by omega) mp cm km pm b c g i w
      (by rw [←j];exact kn) sd hd hx xz fp fq y dv ?_
    intro eq
    subst e
    have pair := equal rfl
    have less := decline hm lt mp np hk hr cm cn km kn pm pn
    rw [a]
    exact ⟨pair.1,pair.2,less⟩
  have more : 2 ≤ f := by omega
  have far := wide_gap hn more kn cn pn
  rcases fe.eq_or_lt with same|drop
  · have pair := equal same
    subst f
    have tight' := tight hk hu uv pair.1 far km kn
    exact h₂ k r u v e m n hk sf (by omega) uv pair.1 far more hm lt tight' pair.2 mp np
      cm cn km kn pm pn
  · refine h₃ k r u v e f m n hk sf hu uv far more drop hm lt mp np cm cn km kn pm pn power ?_
    rw [←pm,←pn]
    have bound := (sigma_bounds (by omega : 1 < n)).1
    exact lt_of_le_of_lt (refined hm cm) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a236025_R1.H3 := by
  intro h₁ h₂ h₃ k r u v m n hk hr hm lt mp np km kn sm sn
  obtain ⟨c,d,hc,hd,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos hk
  rw [←eq] at km kn sm sn
  apply normalized h₁ h₂ h₃ (k:=c) (r:=d*r) (u:=d*u) (v:=d*v) hc sf
    (Nat.mul_pos hd hr) hm lt mp np
  · rw [km]; ring
  · rw [kn]; ring
  · rw [sm]
    congr 1
    ring
  · rw [sn]
    congr 1
    ring

end OMA.R_oeis_a236025_R1_H3_R1
