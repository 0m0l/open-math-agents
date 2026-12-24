import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Cameron-Lyons
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Eleven strict records for the sum of divisor digit products

For K from 5 to 15 it suffices to beat every earlier score by the
contribution from the divisors n, n/2 and n/4 of n = 10^K - 4.
This contribution is 94 times 9^(K-2) by the parent reduction.

We normalize by multiplying the score by 81000 and using units of 9^K.
The target is then 94000. Induction on the decade also keeps bounds
for short intervals, including one for odd multiples of five. This
lets us remove all factors of ten and treat a bounded number of rows
of complementary divisors q = g*r with r coprime to ten.

For large q, digit blocks are bounded by divisor counts or by Cauchy
applied to the high and low product projections. The tables below
certify which estimates suffice. For small q, a prefix of n and a
suffix of n divided by the scale determine an interval of possible
leading digits and a unique final residue of each contributing divisor.
The interval in the middle can be left free. The cover refines either
end when needed and can check a single length more sharply.

All constants, split choices and cutoffs in the certificates are
checked by reduction in the kernel. The soundness lemmas allow
arbitrary input data, including an incorrect inverse guess.
-/

-- Based on the following digit, counting and Cauchy-Schwarz lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/317311
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R2.H2.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R2.H2.R1.H2.R1.H4.lean
-- Here the ranges refer to the divisor itself. The cofactor can be in any decade.
set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 12000000 in
section
namespace SmallRecords
open Finset
theorem sum_tens {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ v ∈ range (n*10), f v) = ∑ p ∈ range n, ∑ d ∈ range 10, f (p*10+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ (fun p => ∑ d ∈ range 10, f (p*10+d)) n]

def digitProd (n : ℕ) := (Nat.digits 10 n).prod

theorem digitProd_append {a d : ℕ} (ha : 0< a) (hd : d<10) : digitProd (a*10+d) = d*digitProd a := by
  unfold digitProd
  rw [Nat.digits_def' (by decide : 1<10) (by omega : 0< a*10+d),List.prod_cons,
    show (a*10+d)%10=d by omega,show (a*10+d)/10=a by omega]

theorem digitProd_suffix_bound (n s : ℕ) : digitProd n ≤ digitProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digitProd n ≤ digitProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digitProd]
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn),List.prod_cons,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))).trans_eq
      (by rw [Nat.div_div_eq_div_mul,pow_succ' 10,pow_succ 9,Nat.mul_assoc])
def divisorWeight (E p : ℕ) : ℚ≥0 := if p<2^E then (range 9).sup (fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) else 1
def divisorConstant (E : ℕ) : ℚ≥0 := ∏ p∈(range 64).filter Nat.Prime,divisorWeight E p

theorem divisor_weight_one (E p : ℕ) : 1≤ divisorWeight E p := by
  unfold divisorWeight; split_ifs
  · simpa using (le_sup (s:=range 9) (f:=fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) (show 0∈range 9 by decide))
  · rfl

private theorem local_power_step {E a : ℕ} (ex : E=4 ∨ E=5) (large : 8≤ a) : (a+2)^E≤2*(a+1)^E := by
  have ratio : (10:ℕ)^E≤2*9^E := by rcases ex with rfl|rfl <;> decide
  have raised:=Nat.pow_le_pow_left (show (a+2)*9≤(a+1)*10 by omega) E
  rw [mul_pow,mul_pow] at raised
  exact Nat.le_of_mul_le_mul_right (c:=9^E) (raised.trans ((Nat.mul_le_mul_left _ ratio).trans_eq (by ring))) (by positivity)

theorem divisor_local_power {E p : ℕ} (ex : E=4 ∨ E=5) (prime : p.Prime) (a : ℕ) :
    ((a+1:ℕ):ℚ≥0)^E≤ divisorWeight E p*(p:ℚ≥0)^a := by
  by_cases small : p<2^E
  · have pp : 0<(p:ℚ≥0) := by exact_mod_cast prime.pos
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases short : a<9
      · rw [divisorWeight,if_pos small]; exact (div_le_iff₀ (pow_pos pp _)).mp (le_sup (s:=range 9) (f:=fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) (mem_range.mpr short))
      · obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
        have step : ((b+2:ℕ):ℚ≥0)^E ≤ 2*((b+1:ℕ):ℚ≥0)^E := by exact_mod_cast local_power_step ex (by omega)
        have p2 : (2:ℚ≥0)≤ p := by exact_mod_cast prime.two_le
        exact step.trans ((mul_le_mul' p2 (ih b (Nat.lt_succ_self _))).trans_eq (by rw [pow_succ]; ring))
  · rw [divisorWeight,if_neg small,one_mul]
    exact_mod_cast (show (a+1)^E≤ p^a from (Nat.pow_le_pow_left a.lt_two_pow_self E).trans ((by rw [←pow_mul,←pow_mul,Nat.mul_comm a E] : (2^a)^E=(2^E)^a) ▸ Nat.pow_le_pow_left (by omega) a))

theorem divisor_count_power {E n : ℕ} (ex : E=4 ∨ E=5) (np : 0< n) : (n.divisors.card:ℚ≥0)^E≤ divisorConstant E*n := by
  let S:=n.primeFactors; have cut : 2^E≤64 := by rcases ex with rfl|rfl <;> decide
  have prune : (∏ p∈S,divisorWeight E p)=∏ p∈S with p<64,divisorWeight E p := by
    rw [prod_filter]
    refine prod_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [divisorWeight,if_neg (by omega)]
  have sub : S.filter (fun p => p<64)⊆(range 64).filter Nat.Prime := fun p hp => by
    obtain ⟨d,lt⟩:=mem_filter.mp hp; exact mem_filter.mpr ⟨mem_range.mpr lt,Nat.prime_of_mem_primeFactors d⟩
  have weights : (∏ p∈S,divisorWeight E p)≤ divisorConstant E := by rw [prune]; exact prod_le_prod_of_subset_of_one_le' sub fun _ _ _ => divisor_weight_one E _
  have factors : (∏ p∈S,(p:ℚ≥0)^(n.factorization p))=n := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization np.ne').symm
  rw [Nat.card_divisors np.ne',Nat.cast_prod,←prod_pow]
  calc (∏ p∈S, ((n.factorization p + 1 : ℕ) : ℚ≥0)^E)
      ≤ ∏ p∈S, (divisorWeight E p * (p : ℚ≥0)^(n.factorization p)) := prod_le_prod' fun p hp => divisor_local_power ex (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p∈S, divisorWeight E p) * (n : ℚ≥0) := by rw [prod_mul_distrib, factors]
    _ ≤ divisorConstant E * n := mul_le_mul_of_nonneg_right weights (by positivity)

theorem digit_step {n : ℕ} (hn : 0< n) : digitProd n=n%10*digitProd (n/10) := by
  unfold digitProd; rw [Nat.digits_def' (by decide : 1<10) hn,List.prod_cons]

def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)

theorem split_low_product (w n : ℕ) (long : 10^w≤ n+1) : digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have p : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at long
    rw [digit_step (show 0< n by omega),lowProduct,ih (n/10) (by omega),Nat.div_div_eq_div_mul,pow_succ' 10 w,mul_assoc]

theorem prefix_low_bound (n k w : ℕ) (room : w≤ k) (long : 10^w≤ n+1) :
    digitProd n≤ digitProd (n/10^k)*9^(k-w)*lowProduct w n := by
  rw [split_low_product w n long]
  have h := digitProd_suffix_bound (n/10^w) (k-w)
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le room] at h
  simpa only [mul_comm (lowProduct w n)] using Nat.mul_le_mul_left (lowProduct w n) h

theorem digit_rectangle (f : ℕ→ℕ) (width count : ℕ) :
    (∑ z∈range (count*width),f z)=∑ z∈range width,∑ d∈range count,f (d*width+z) := by
  rw [sum_comm]; induction count with | zero => simp | succ count ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem high_low_product (w d z : ℕ) (hz : z<10^w) : lowProduct (w+1) (d*10^w+z)=(d%10)*lowProduct w z := by
  induction w generalizing z with
  | zero => simp [show z=0 by simpa using hz,lowProduct]
  | succ w ih =>
    have pos : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at hz ⊢; rw [←Nat.mul_assoc]
    change (d*10^w*10+z)%10*lowProduct (w+1) ((d*10^w*10+z)/10)=d%10*(z%10*lowProduct w (z/10))
    rw [show (d*10^w*10+z)%10=z%10 by omega,show (d*10^w*10+z)/10=d*10^w+z/10 by omega,ih _ (by omega)]; ring

theorem low_product_residue (w z : ℕ) : lowProduct w (z%10^w)=lowProduct w z := by
  induction w generalizing z with | zero => rfl | succ w ih => simp only [lowProduct,pow_succ' 10,Nat.mod_mul_right_div_self,ih,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

def suffixSquareMass (p w : ℕ) := ∑ z∈range (10^w),if p^w∣z then (lowProduct w z)^2 else 0
def squareDigitClass (p k u : ℕ) := ∑ d∈range 10,if (d*k+u)%p=0 then d^2 else 0
private theorem digit_classes_two : ∀ i : Fin 2, 0 < i.val → ∀ u : Fin 2, squareDigitClass 2 i u ≤ 165 := by decide +kernel
private theorem digit_classes_five : ∀ i : Fin 5, 0 < i.val → ∀ u : Fin 5, squareDigitClass 5 i u ≤ 97 := by decide +kernel

private theorem square_fiber {p q w z M : ℕ} (size : z<10^w) (decimal : p*q=10) (pos : 0< p)
    (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤ M) :
    (∑ d∈range 10,if p^(w+1)∣d*10^w+z then (lowProduct (w+1) (d*10^w+z))^2 else 0) ≤ M*(if p^w∣z then (lowProduct w z)^2 else 0) := by
  have pow : (10:ℕ)^w=p^w*q^w := by rw [←decimal,mul_pow]
  have pp : 0< p^w := by positivity
  by_cases hz : p^w∣z
  · let u:=z/p^w; have ze : z=p^w*u := (Nat.mul_div_cancel' hz).symm
    have good (d : ℕ) : p^(w+1)∣d*10^w+z ↔ (d*(q^w%p)+u%p)%p=0 := by
      have eq : d*10^w+z=p^w*(d*q^w+u) := by rw [pow,ze]; ring
      rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left pp,Nat.dvd_iff_mod_eq_zero]
      have h : d*q^w+u ≡ d*(q^w%p)+u%p [MOD p] := ((Nat.mod_modEq _ _).symm.mul_left d).add (Nat.mod_modEq _ _).symm
      rw [show (d*q^w+u)%p=(d*(q^w%p)+u%p)%p from h]
    rw [if_pos hz]
    have hsum : (∑ d∈range 10,if p^(w+1)∣d*10^w+z then (lowProduct (w+1) (d*10^w+z))^2 else 0) = squareDigitClass p (q^w%p) (u%p)*(lowProduct w z)^2 := by
      unfold squareDigitClass; rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      simp only [good,high_low_product _ _ _ size,Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
      split_ifs <;> simp
    exact hsum.trans_le (Nat.mul_le_mul_right _ (bound u))
  · rw [if_neg hz,mul_zero]; refine le_of_eq (sum_eq_zero fun d _ => if_neg fun h => hz ?_)
    exact (Nat.dvd_add_iff_right (by rw [pow]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)).mpr ((pow_dvd_pow p (by omega : w≤ w+1)).trans h)

theorem square_mass_step {p q M w : ℕ} (decimal : p*q=10) (pos : 0< p) (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤ M) :
    suffixSquareMass p (w+1)≤ M*suffixSquareMass p w := by
  unfold suffixSquareMass; rw [pow_succ' 10,digit_rectangle,mul_sum]
  exact sum_le_sum fun z hz => square_fiber (mem_range.mp hz) decimal pos bound

theorem square_mass_two (w : ℕ) : suffixSquareMass 2 (w+1) ≤ 165*suffixSquareMass 2 w :=
  square_mass_step (q:=5) (by decide) (by decide) fun u => digit_classes_two ⟨_,Nat.mod_lt _ (by decide)⟩
    (Nat.pos_of_ne_zero fun h => (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))) ⟨_,Nat.mod_lt _ (by decide)⟩

theorem square_mass_five (w : ℕ) : suffixSquareMass 5 (w+1) ≤ 97*suffixSquareMass 5 w :=
  square_mass_step (q:=2) (by decide) (by decide) fun u => digit_classes_five ⟨_,Nat.mod_lt _ (by decide)⟩
    (Nat.pos_of_ne_zero fun h => (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))) ⟨_,Nat.mod_lt _ (by decide)⟩

def restrictedSquares (p a W : ℕ) := ∑ z∈range (10^W),if p^a∣z then (lowProduct W z)^2 else 0

theorem restricted_lift {p a W : ℕ} (ten : p∣10) (width : a≤ W) : restrictedSquares p a (W+1)=285*restrictedSquares p a W := by
  unfold restrictedSquares; rw [pow_succ' 10,digit_rectangle,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have test (d : ℕ) : p^a∣d*10^W+z ↔ p^a∣z :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ((pow_dvd_pow p width).trans (pow_dvd_pow_of_dvd ten _)) _)).symm
  by_cases yes : p^a∣z
  · rw [if_pos yes,←(by decide : (∑ d∈range 10,d^2)=285),sum_mul]
    exact sum_congr rfl fun d hd => by rw [if_pos ((test d).mpr yes),high_low_product _ _ _ (mem_range.mp hz),Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
  · simp only [if_neg yes,mul_zero]; exact sum_eq_zero fun d _ => if_neg fun h => yes ((test d).mp h)

theorem restricted_squares_eq (p a b : ℕ) (ten : p∣10) : restrictedSquares p a (a+b)=285^b*suffixSquareMass p a := by
  induction b with
  | zero => simp [restrictedSquares,suffixSquareMass]
  | succ b ih => rw [Nat.add_succ,restricted_lift ten (by omega),ih,pow_succ']; ring

def squareCap (p w : ℕ) : ℕ := if w≤4 then suffixSquareMass p w else (if p=2 then 165 else 97)^(w-4)*suffixSquareMass p 4

theorem square_cap_valid {p w : ℕ} (pr : p=2 ∨ p=5) : suffixSquareMass p w ≤ squareCap p w := by
  induction w with
  | zero => simp [squareCap]
  | succ w ih =>
    by_cases small : w+1≤4
    · simp [squareCap,small]
    have step : suffixSquareMass p (w+1)≤(if p=2 then 165 else 97)*suffixSquareMass p w := by rcases pr with rfl|rfl; exact square_mass_two w; exact square_mass_five w
    refine step.trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    conv_rhs => unfold squareCap
    rw [if_neg small]
    by_cases edge : w=4
    · subst w; simp [squareCap]
    · rw [squareCap,if_neg (show ¬w≤4 by omega),show w+1-4=(w-4)+1 by omega,pow_succ',Nat.mul_assoc]

theorem all_low_squares (W : ℕ) : (∑ z∈range (10^W),(lowProduct W z)^2)=285^W := by
  simpa [restrictedSquares,suffixSquareMass,lowProduct] using restricted_squares_eq 1 0 W (one_dvd 10)

def natMin (x y : ℕ) : ℕ := if Nat.ble x y then x else y
def natMax (x y : ℕ) : ℕ := if Nat.ble x y then y else x

private theorem natMin_eq (x y : ℕ) : natMin x y = min x y := by
  unfold natMin
  cases h : Nat.ble x y
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    simp only [Bool.false_eq_true,↓reduceIte]
    exact (min_eq_right (by omega)).symm
  · rw [Nat.ble_eq] at h; exact (min_eq_left h).symm

private theorem le_natMax_left (x y : ℕ) : x ≤ natMax x y := by
  unfold natMax
  cases h : Nat.ble x y
  · exact le_refl x
  · rw [Nat.ble_eq] at h; exact h

private theorem le_natMax_right (x y : ℕ) : y ≤ natMax x y := by
  unfold natMax
  cases h : Nat.ble x y
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    simp only [Bool.false_eq_true,↓reduceIte]; omega
  · exact le_refl y

def copRemTbl (r : ℕ) : ℕ :=
  if Nat.ble r 4 then (if Nat.ble r 2 then (if Nat.ble r 0 then 0 else 1) else 2) else (if Nat.ble r 6 then 3 else 4)
def copGCount (D g : ℕ) : ℕ := let m:=D/g+1; 4*(m/10)+copRemTbl (m%10)

private theorem cop_rem_card : ∀ x : Fin 10, ∀ r : Fin 10, (∑ i∈range r.1, if Nat.Coprime (x.1+i) 10 then 1 else 0) ≤ copRemTbl r.1 := by decide +kernel
private theorem cop_ten_card : ∀ x : Fin 10, (∑ i∈range 10, if Nat.Coprime (x.1+i) 10 then 1 else 0) = 4 := by decide +kernel
private theorem coprime_ten_mod (a : ℕ) : Nat.Coprime a 10 ↔ Nat.Coprime (a%10) 10 := by
  unfold Nat.Coprime; rw [Nat.gcd_comm a 10,Nat.gcd_rec 10 a,Nat.gcd_comm]

private theorem cop_range_sum (x k r : ℕ) (hr : r<10) :
    (∑ i∈range (10*k+r), if Nat.Coprime (x+i) 10 then 1 else 0) ≤ 4*k+copRemTbl r := by
  have shift (a m : ℕ) : (∑ i∈range m, if Nat.Coprime (a+i) 10 then 1 else 0) =
      ∑ i∈range m, if Nat.Coprime (a%10+i) 10 then 1 else 0 :=
    sum_congr rfl fun i _ => by simp [show Nat.Coprime (a+i) 10 ↔ Nat.Coprime (a%10+i) 10 by rw [coprime_ten_mod,show (a+i)%10=(a%10+i)%10 by omega,←coprime_ten_mod]]
  induction k with
  | zero => simpa [shift] using cop_rem_card ⟨x%10,Nat.mod_lt _ (by decide)⟩ ⟨r,hr⟩
  | succ k ih =>
    rw [show 10*(k+1)+r=(10*k+r)+10 by omega,sum_range_add]
    have hb : (∑ j∈range 10, if Nat.Coprime (x+(10*k+r+j)) 10 then 1 else 0)=4 := by
      have h1 : ∀ j, x+(10*k+r+j)=(x+(10*k+r))+j := fun j => by omega
      simp_rw [h1]; rw [shift]; exact cop_ten_card ⟨(x+(10*k+r))%10,Nat.mod_lt _ (by decide)⟩
    omega

theorem cop_g_card_le {S : Finset ℕ} {D gq gt : ℕ} (hgq : 1≤ gq) (hgt : gq≤ gt)
    (hdiv : ∀ q∈S, gt∣q) (hcop : ∀ q∈S, Nat.Coprime (q/gt) 10)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ D) : S.card ≤ copGCount D gq := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  let q0:=S.min' hne; have hq0 : q0∈S := min'_mem S hne
  let x:=q0/gt; let m:=D/gq+1; have hgtp : 0< gt := by omega
  have hcard : S.card ≤ ((range m).filter fun i => Nat.Coprime (x+i) 10).card := by
    apply card_le_card_of_injOn (fun q => q/gt-x)
    · intro q hq
      have hle:=min'_le S q hq; have hxle : x≤ q/gt := Nat.div_le_div_right hle
      have hmul : gt*(q/gt-x)≤ D := by rw [Nat.mul_sub,Nat.mul_div_cancel' (hdiv q hq),Nat.mul_div_cancel' (hdiv q0 hq0)]; exact hspan q0 hq0 q hq hle
      have h1 : q/gt-x≤ D/gt := (Nat.le_div_iff_mul_le hgtp).mpr (by rwa [Nat.mul_comm])
      have h2 : D/gt≤ D/gq := Nat.div_le_div_left hgt (by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [m]; omega),by rw [Nat.add_sub_of_le hxle]; exact hcop q hq⟩
    · intro q1 hq1 q2 hq2 heq
      have hx1 : x≤ q1/gt := Nat.div_le_div_right (min'_le S q1 hq1)
      have hx2 : x≤ q2/gt := Nat.div_le_div_right (min'_le S q2 hq2)
      have hqeq : q1/gt=q2/gt := by change q1/gt-x=q2/gt-x at heq; omega
      rw [←Nat.mul_div_cancel' (hdiv q1 hq1),←Nat.mul_div_cancel' (hdiv q2 hq2),hqeq]
  refine hcard.trans ?_
  rw [card_filter,←Nat.div_add_mod m 10]
  exact cop_range_sum x (m/10) (m%10) (Nat.mod_lt m (by decide))

-- 2. Small digitProd and 1D Gap DP
def dpSmall (v : ℕ) : ℕ := if v=0 then 1 else if v<10 then v else (v/10)*(v%10)
private theorem dpSmall_eq_fin : ∀ v : Fin 100, dpSmall v.1 = digitProd v.1 := by decide +kernel
theorem dpSmall_eq {v : ℕ} (hv : v<100) : dpSmall v = digitProd v := dpSmall_eq_fin ⟨v,hv⟩

def lowSq (w i : ℕ) : ℕ := (lowProduct w i)^2
def gapDpVal (f : ℕ → ℕ) (G : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if G=0 then f n+gapDpVal f G n else max (f n+gapDpVal f G (n+1-G)) (gapDpVal f G n)

theorem gap_dp_bound {f : ℕ → ℕ} {G : ℕ} (hG : 1≤ G) :
    ∀ N (S : Finset ℕ), (∀ x∈S, x< N) → (∀ x∈S, ∀ y∈S, x< y → x+G≤ y) → ∑ x∈S, f x ≤ gapDpVal f G N := by
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hN hgap; cases N with
    | zero => simp [eq_empty_iff_forall_notMem.mpr fun x hx => by have:=hN x hx; omega]
    | succ n =>
      rw [gapDpVal,if_neg (by omega)]
      by_cases hn : n∈S
      · rw [←insert_erase hn,sum_insert (notMem_erase n S)]
        have hsub : ∀ x∈S.erase n, x< n+1-G := fun x hx => by
          have ⟨hne,hxS⟩:=mem_erase.mp hx; have:=hN x hxS; have:=hgap x hxS n hn (by omega); omega
        exact (Nat.add_le_add_left (ih (n+1-G) (by omega) (S.erase n) hsub fun x hx y hy => hgap x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) (f n)).trans (le_max_left _ _)
      · exact (ih n (Nat.lt_succ_self n) S (fun x hx => by have:=hN x hx; have : x≠n := fun h => hn (h ▸ hx); omega) hgap).trans (le_max_right _ _)

def gapDpStep (f : ℕ → ℕ) (G : ℕ) (acc : List ℕ) (n : ℕ) : List ℕ :=
  max (f n + if n+1< G then 0 else (acc.drop (G-1)).headD 0) (acc.headD 0) :: acc
def gapDpList (f : ℕ → ℕ) (G : ℕ) : ℕ → List ℕ | 0 => [0] | n+1 => gapDpStep f G (gapDpList f G n) n

private theorem gapDpList_drop_head (f : ℕ → ℕ) {G : ℕ} (hG : 1≤ G) :
    ∀ k i, i≤ k → ((gapDpList f G k).drop i).headD 0 = gapDpVal f G (k-i) := by
  intro k; induction k with
  | zero => intro i hi; rw [show i=0 by omega]; simp [gapDpList,gapDpVal]
  | succ n ih =>
    intro i hi; cases i with
    | zero =>
      simp only [List.drop_zero,gapDpList,gapDpStep,List.headD_cons,Nat.sub_zero,gapDpVal,if_neg (show G≠0 by omega)]
      rw [show (gapDpList f G n).headD 0 = gapDpVal f G n by simpa using ih 0 (Nat.zero_le n)]
      split_ifs with hlt
      · rw [show n+1-G=0 by omega,gapDpVal]
      · have hb:=ih (G-1) (by omega); rw [show n-(G-1)=n+1-G by omega] at hb; rw [hb]
    | succ j => simp only [gapDpList,gapDpStep,List.drop_succ_cons,Nat.succ_sub_succ]; exact ih j (by omega)

def mgs1Tbl (g : ℕ) : ℕ :=
  if Nat.ble g 4 then (if Nat.ble g 2 then (if Nat.ble g 1 then 285 else 165) else (if Nat.ble g 3 then 126 else 107))
  else (if Nat.ble g 6 then (if Nat.ble g 5 then 97 else 90) else (if Nat.ble g 7 then 85 else (if Nat.ble g 8 then 82 else 81)))
def mgs2Tbl (g : ℕ) : ℕ :=
  (if Nat.ble g 32 then (if Nat.ble g 13 then (if Nat.ble g 6 then (if Nat.ble g 3 then (if Nat.ble g 1 then 81225 else (if Nat.ble g 2 then 47025 else 35910)) else (if Nat.ble g 4 then 30211 else (if Nat.ble g 5 then 27645 else 23094))) else (if Nat.ble g 10 then (if Nat.ble g 7 then 23089 else (if Nat.ble g 8 then 23086 else 23085)) else (if Nat.ble g 11 then 16717 else (if Nat.ble g 12 then 14788 else 13563)))) else (if Nat.ble g 24 then (if Nat.ble g 21 then (if Nat.ble g 14 then 13385 else (if Nat.ble g 20 then 13365 else 11271)) else (if Nat.ble g 22 then 10454 else (if Nat.ble g 23 then 10242 else 10231))) else (if Nat.ble g 27 then (if Nat.ble g 25 then 10222 else (if Nat.ble g 26 then 10215 else 10210)) else (if Nat.ble g 30 then (if Nat.ble g 28 then 10207 else 10206) else (if Nat.ble g 31 then 9306 else 8782))))) else (if Nat.ble g 71 then (if Nat.ble g 51 then (if Nat.ble g 40 then (if Nat.ble g 33 then 8730 else (if Nat.ble g 34 then 8686 else 8667)) else (if Nat.ble g 41 then 8210 else (if Nat.ble g 50 then 7857 else 7585))) else (if Nat.ble g 61 then (if Nat.ble g 52 then 7345 else (if Nat.ble g 60 then 7290 else 7137)) else (if Nat.ble g 62 then 7002 else (if Nat.ble g 70 then 6885 else 6817)))) else (if Nat.ble g 82 then (if Nat.ble g 74 then (if Nat.ble g 72 then 6757 else (if Nat.ble g 73 then 6705 else 6661)) else (if Nat.ble g 80 then 6642 else (if Nat.ble g 81 then 6625 else 6610))) else (if Nat.ble g 85 then (if Nat.ble g 83 then 6597 else (if Nat.ble g 84 then 6586 else 6577)) else (if Nat.ble g 87 then (if Nat.ble g 86 then 6570 else 6565) else (if Nat.ble g 88 then 6562 else 6561))))))

private theorem mgs1_tbl_ok : ∀ G : Fin 10, (gapDpList (lowSq 1) (G.1+1) 10).headD 0 = mgs1Tbl (G.1+1) := by decide +kernel
private theorem mgs2_tbl_ok : ∀ G : Fin 100, (gapDpList (lowSq 2) (G.1+1) 100).headD 0 = mgs2Tbl (G.1+1) := by decide +kernel

theorem gap_dp_mgs1 {G : ℕ} (h1 : 1≤ G) (h2 : G≤10) : gapDpVal (lowSq 1) G 10 = mgs1Tbl G := by
  have h:=gapDpList_drop_head (lowSq 1) h1 10 0 (Nat.zero_le _); simp only [List.drop_zero,Nat.sub_zero] at h
  rw [←h]; simpa [show G-1+1=G by omega] using mgs1_tbl_ok ⟨G-1,by omega⟩

theorem gap_dp_mgs2 {G : ℕ} (h1 : 1≤ G) (h2 : G≤100) : gapDpVal (lowSq 2) G 100 = mgs2Tbl G := by
  have h:=gapDpList_drop_head (lowSq 2) h1 100 0 (Nat.zero_le _); simp only [List.drop_zero,Nat.sub_zero] at h
  rw [←h]; simpa [show G-1+1=G by omega] using mgs2_tbl_ok ⟨G-1,by omega⟩

-- 3. Low-square bounds for all 6 modes
def sqCapFast (p w : ℕ) : ℕ :=
  if p=2 then match w with | 0=>1 | 1=>120 | 2=>16200 | 3=>2230020 | 4=>319644720 | _=>165^(w-4)*319644720
  else match w with | 0=>1 | 1=>25 | 2=>1325 | 3=>93125 | 4=>4067525 | _=>97^(w-4)*4067525

private theorem sum_step_mul (step k r : ℕ) (hr : r< step) (f : ℕ → ℕ) :
    (∑ z∈range (k*step), if z%step=r then f z else 0) = ∑ t∈range k, f (t*step+r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]; congr 1
    have hc : (∑ j∈range step, if (k*step+j)%step=r then f (k*step+j) else 0) = ∑ j∈range step, if j=r then f (k*step+j) else 0 :=
      sum_congr rfl fun j hj => by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [hc]; simp [mem_range.mpr hr]

private theorem suffix_mass_fast (p k : ℕ) (hdvd : p^k∣10^k) :
    suffixSquareMass p k = ∑ t∈range (10^k/p^k), (lowProduct k (t*p^k))^2 := by
  unfold suffixSquareMass; have hpos : 0< p^k := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  conv_lhs => rw [←Nat.div_mul_cancel hdvd]
  rw [show (∑ z∈range ((10^k/p^k)*p^k), if p^k∣z then (lowProduct k z)^2 else 0) =
    ∑ z∈range ((10^k/p^k)*p^k), if z%p^k=0 then (lowProduct k z)^2 else 0 from sum_congr rfl fun _ _ => by simp [Nat.dvd_iff_mod_eq_zero]]
  simpa using sum_step_mul (p^k) (10^k/p^k) 0 hpos fun z => (lowProduct k z)^2

private theorem s2_vals : suffixSquareMass 2 0=1 ∧ suffixSquareMass 2 1=120 ∧ suffixSquareMass 2 2=16200 ∧
    suffixSquareMass 2 3=2230020 ∧ suffixSquareMass 2 4=319644720 := by
  rw [suffix_mass_fast 2 0 (by decide),suffix_mass_fast 2 1 (by decide),suffix_mass_fast 2 2 (by decide),
    suffix_mass_fast 2 3 (by decide),suffix_mass_fast 2 4 (by decide)]; decide +kernel

private theorem s5_vals : suffixSquareMass 5 0=1 ∧ suffixSquareMass 5 1=25 ∧ suffixSquareMass 5 2=1325 ∧
    suffixSquareMass 5 3=93125 ∧ suffixSquareMass 5 4=4067525 := by
  rw [suffix_mass_fast 5 0 (by decide),suffix_mass_fast 5 1 (by decide),suffix_mass_fast 5 2 (by decide),
    suffix_mass_fast 5 3 (by decide),suffix_mass_fast 5 4 (by decide)]; decide +kernel

theorem sqCapFast_eq {p w : ℕ} (hp : p=2 ∨ p=5) : sqCapFast p w = squareCap p w := by
  rcases hp with rfl | rfl
  · by_cases hw : w≤4
    · interval_cases w <;> simp [sqCapFast,squareCap,s2_vals]
    · simp only [sqCapFast,squareCap,hw,if_true,if_false]
      match w, hw with | 0,h|1,h|2,h|3,h|4,h => omega | _+5,_ => simp [s2_vals]
  · by_cases hw : w≤4
    · interval_cases w <;> simp [sqCapFast,squareCap,s5_vals]
    · simp only [sqCapFast,squareCap,hw,show (5:ℕ)≠2 by decide,if_false]
      match w, hw with | 0,h|1,h|2,h|3,h|4,h => omega | _+5,_ => simp [s5_vals]

theorem residue_mass_lift {P : ℕ → Prop} [DecidablePred P] {w0 W : ℕ}
    (hle : w0≤ W) (hper : ∀ z, P z ↔ P (z%10^w0)) :
    (∑ z∈range (10^W), if P z then (lowProduct W z)^2 else 0) =
      285^(W-w0)*(∑ z∈range (10^w0), if P z then (lowProduct w0 z)^2 else 0) := by
  obtain ⟨k,rfl⟩ : ∃ k, W=w0+k := ⟨W-w0,by omega⟩; clear hle; rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,pow_succ' 10,digit_rectangle,pow_succ' 285,Nat.mul_assoc,←ih,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨c,hc⟩ := pow_dvd_pow 10 (Nat.le_add_right w0 k)
    have htest (d : ℕ) : P (d*10^(w0+k)+z) ↔ P z := by
      rw [hper,hper z,hc,show d*(10^w0*c)+z=z+(d*c)*10^w0 by ring,Nat.add_mul_mod_self_right]
    by_cases hpz : P z
    · rw [if_pos hpz,←(by decide : (∑ d∈range 10,d^2)=285),sum_mul]
      exact sum_congr rfl fun d hd => by rw [if_pos ((htest d).mpr hpz),high_low_product _ _ _ (mem_range.mp hz),Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
    · simp only [if_neg hpz,mul_zero]; exact sum_eq_zero fun d _ => if_neg fun h => hpz ((htest d).mp h)

private theorem mode_bases :
    (∑ z∈range 10, if Nat.Coprime z 10 then (lowProduct 1 z)^2 else 0) = 140 ∧
    (∑ z∈range 10, if 2∣z ∧ ¬5∣z then (lowProduct 1 z)^2 else 0) = 120 ∧
    (∑ z∈range 100, if 2∣z ∧ ¬4∣z ∧ ¬5∣z then (lowProduct 2 z)^2 else 0) = 18000 ∧
    (∑ z∈range 100, if 4∣z ∧ ¬5∣z then (lowProduct 2 z)^2 else 0) = 16200 := by decide +kernel

private theorem mode2_base3 : (∑ z∈range 1000, if 4∣z ∧ ¬8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) = 2386980 := by
  have hc : (∑ z∈range (125*8), if 4∣z ∧ ¬8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) =
      ∑ z∈range (125*8), if z%8=4 then (if ¬5∣z then (lowProduct 3 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%8=4
    · simp [h,show 4∣z by omega,show ¬8∣z by omega]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (1000:ℕ)=125*8 by decide,hc,sum_step_mul 8 125 4 (by decide)]; decide +kernel

private theorem mode3_base3 : (∑ z∈range 1000, if 8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) = 2230020 := by
  have hc : (∑ z∈range (125*8), if 8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) =
      ∑ z∈range (125*8), if z%8=0 then (if ¬5∣z then (lowProduct 3 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%8=0
    · simp [h,Nat.dvd_iff_mod_eq_zero.mpr h]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (1000:ℕ)=125*8 by decide,hc,sum_step_mul 8 125 0 (by decide)]; decide +kernel

private theorem mode3_base4 : (∑ z∈range 10000, if 8∣z ∧ ¬16∣z ∧ ¬5∣z then (lowProduct 4 z)^2 else 0) = 315910980 := by
  have hc : (∑ z∈range (625*16), if 8∣z ∧ ¬16∣z ∧ ¬5∣z then (lowProduct 4 z)^2 else 0) =
      ∑ z∈range (625*16), if z%16=8 then (if ¬5∣z then (lowProduct 4 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%16=8
    · simp [h,show 8∣z by omega,show ¬16∣z by omega]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (10000:ℕ)=625*16 by decide,hc,sum_step_mul 16 625 8 (by decide)]; decide +kernel

def mode45Max (p gq W Dseg : ℕ) : List ℕ → ℕ
  | [] => 0
  | k::ks => natMax ((Dseg/(gq*(10^W/p^k))+1)*285^(W-k)*sqCapFast p k) (mode45Max p gq W Dseg ks)

private theorem le_mode45Max {p gq W Dseg k : ℕ} {ks : List ℕ} (hk : k∈ks) :
    (Dseg/(gq*(10^W/p^k))+1)*285^(W-k)*sqCapFast p k ≤ mode45Max p gq W Dseg ks := by
  induction ks with
  | nil => simp at hk
  | cons a r ih =>
    simp only [mode45Max]
    rcases List.mem_cons.mp hk with rfl|hr
    · exact le_natMax_left _ _
    · exact (ih hr).trans (le_natMax_right _ _)

def exactLowSq (mode gq param W Dseg : ℕ) : ℕ :=
  match mode with
  | 0 => (Dseg/(gq*10^W)+1)*140*285^(W-1)
  | 1 => (Dseg/(gq*(10^W/2))+1)*(if W=1 then 120 else 18000*285^(W-2))
  | 2 => (Dseg/(gq*(10^W/4))+1)*(if W=2 then 16200 else 2386980*285^(W-3))
  | 3 => (Dseg/(gq*(10^W/8))+1)*(if W=3 then 2230020 else 315910980*285^(W-4))
  | 4 => mode45Max 2 gq W Dseg (if W< param then [W] else List.range' param (W+1-param))
  | _ => mode45Max 5 gq W Dseg (if W< param then [W] else List.range' param (W+1-param))

def modeValidW (mode W : ℕ) : Bool := match mode with | 2 => Nat.ble 2 W | 3 => Nat.ble 3 W | _ => Nat.ble 1 W

def SliceModeOk (n : ℕ) (B : Finset ℕ) (mode param : ℕ) : Prop :=
  match mode with
  | 0 => ∀ q∈B, Nat.Coprime (n/q) 10
  | 1 => ∀ q∈B, 2∣n/q ∧ ¬4∣n/q ∧ ¬5∣n/q
  | 2 => ∀ q∈B, 4∣n/q ∧ ¬8∣n/q ∧ ¬5∣n/q
  | 3 => ∀ q∈B, 8∣n/q ∧ ¬16∣n/q ∧ ¬5∣n/q
  | 4 => ∃ k, param≤ k ∧ ∀ q∈B, 2^k∣n/q ∧ ¬2^(k+1)∣n/q ∧ ¬5∣n/q
  | _ => ∃ k, param≤ k ∧ ∀ q∈B, 5^k∣n/q ∧ ¬5^(k+1)∣n/q ∧ ¬2∣n/q

theorem cofactor_span_fiber_card {n W gq gt Dseg y : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg) (gy : ℕ) (hgy : (10^W).gcd y = gy) :
    (S.filter fun q => n/q%10^W=y).card ≤ Dseg/(gq*(10^W/gy))+1 := by
  let M:=10^W; let m:=M/gy; let F:=S.filter fun q => n/q%M=y
  rcases F.eq_empty_or_nonempty with he | hne
  · change F.card≤_; rw [he]; simp
  have hMp : 0< M := by dsimp [M]; positivity
  have hmp : 0 < m := Nat.div_pos (Nat.le_of_dvd hMp (hgy ▸ Nat.gcd_dvd_left M y)) (hgy ▸ Nat.gcd_pos_of_pos_left y hMp)
  have hgtp : 0< gt := by omega
  let q0:=F.min' hne; have hq0F : q0∈F := min'_mem F hne; have hq0S : q0∈S := (mem_filter.mp hq0F).1
  have hdn : gt∣n := (hdiv q0 hq0S).trans (hd q0 hq0S)
  have hprod (q : ℕ) (hq : q∈S) : (q/gt)*(n/q)=n/gt := Nat.eq_of_mul_eq_mul_left hgtp (by
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' (hdiv q hq),Nat.mul_div_cancel' (hd q hq),Nat.mul_div_cancel' hdn])
  have hmy (q : ℕ) (hq : q∈F) : (q/gt)*y ≡ n/gt [MOD M] := by
    have ⟨hqS,hqy⟩:=mem_filter.mp hq
    simpa only [hprod q hqS] using (hqy ▸ Nat.mod_modEq (n/q) M : y ≡ n/q [MOD M]).mul_left (q/gt)
  have hmm (q : ℕ) (hq : q∈F) : q/gt ≡ q0/gt [MOD m] := by
    simpa only [M,m,hgy] using Nat.ModEq.cancel_right_div_gcd hMp ((hmy q hq).trans (hmy q0 hq0F).symm)
  have hcard : F.card ≤ (range (Dseg/(gq*m)+1)).card := by
    apply card_le_card_of_injOn fun q => (q/gt-q0/gt)/m
    · intro q hq
      have hqS:=(mem_filter.mp hq).1; have hle:=min'_le F q hq
      have hmul : gt*(q/gt-q0/gt)≤ Dseg := by rw [Nat.mul_sub,Nat.mul_div_cancel' (hdiv q hqS),Nat.mul_div_cancel' (hdiv q0 hq0S)]; exact hspan q0 hq0S q hqS hle
      have h1 : q/gt-q0/gt≤ Dseg/gt := (Nat.le_div_iff_mul_le hgtp).mpr (by rwa [Nat.mul_comm])
      have h2 : (q/gt-q0/gt)/m≤ Dseg/(gt*m) := by rw [←Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right h1
      have h3 : Dseg/(gt*m)≤ Dseg/(gq*m) := Nat.div_le_div_left (Nat.mul_le_mul_right m hgt) (Nat.mul_pos (by omega) hmp)
      exact mem_range.mpr (Nat.lt_succ_of_le (h2.trans h3))
    · intro q1 hq1 q2 hq2 heq
      have hle1 : q0/gt≤ q1/gt := Nat.div_le_div_right (min'_le F q1 hq1)
      have hle2 : q0/gt≤ q2/gt := Nat.div_le_div_right (min'_le F q2 hq2)
      have hd1 : m∣q1/gt-q0/gt := (Nat.modEq_iff_dvd' hle1).mp (hmm q1 hq1).symm
      have hd2 : m∣q2/gt-q0/gt := (Nat.modEq_iff_dvd' hle2).mp (hmm q2 hq2).symm
      have hsub : q1/gt-q0/gt=q2/gt-q0/gt := by rw [←Nat.mul_div_cancel' hd1,←Nat.mul_div_cancel' hd2]; exact congrArg (m*·) heq
      rw [←Nat.mul_div_cancel' (hdiv q1 (mem_filter.mp hq1).1),←Nat.mul_div_cancel' (hdiv q2 (mem_filter.mp hq2).1),show q1/gt=q2/gt by omega]
  simpa [F,M,m] using hcard

private theorem sum_low_sq_via_pred {n W gq gt Dseg gy : ℕ} {S : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hP : ∀ q∈S, P (n/q%10^W)) (hgy : ∀ y∈range (10^W), P y → (10^W).gcd y=gy) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ (Dseg/(gq*(10^W/gy))+1)*(∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) := by
  let M:=10^W; have hMp : 0< M := by dsimp [M]; positivity
  calc _ = ∑ q∈S, ∑ y∈range M, if n/q%M=y then (lowProduct W y)^2 else 0 := sum_congr rfl fun q _ => by simp [mem_range.mpr (Nat.mod_lt (n/q) hMp),M,low_product_residue]
    _ = ∑ y∈range M, ∑ q∈S, if n/q%M=y then (lowProduct W y)^2 else 0 := sum_comm
    _ ≤ ∑ y∈range M, (Dseg/(gq*(M/gy))+1)*(if P y then (lowProduct W y)^2 else 0) := sum_le_sum fun y hy => by
      rw [←sum_filter]; by_cases hPy : P y
      · rw [if_pos hPy]; simpa using Nat.mul_le_mul_right ((lowProduct W y)^2) (cofactor_span_fiber_card hgq hgt hd hdiv hspan gy (hgy y hy hPy))
      · rw [if_neg hPy,mul_zero,show S.filter (fun q => n/q%M=y)=∅ from eq_empty_iff_forall_notMem.mpr fun q hq => hPy ((mem_filter.mp hq).2 ▸ hP q (mem_filter.mp hq).1)]; simp
    _ = _ := (mul_sum ..).symm

private theorem gcd_pow10_of_prime_pow {p r W k y : ℕ} (hp : Nat.Prime p) (hpr : p*r=10)
    (hnotr : ¬r∣y) (hkW : k≤ W) (hdiv : p^k∣y) (hmax : k=W ∨ ¬p^(k+1)∣y) : (10^W).gcd y = p^k := by
  have h10 : 10^W=p^W*r^W := by rw [←hpr,mul_pow]
  have hrp : Nat.Prime r := by
    have : (p=2 ∧ r=5) ∨ (p=5 ∧ r=2) := by
      have:=hp.two_le; have:=Nat.le_of_dvd (by decide) ⟨r,hpr.symm⟩
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    rcases this with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  rw [h10,Nat.Coprime.gcd_mul_right_cancel (p^W) ((hrp.coprime_iff_not_dvd.mpr hnotr).pow_left W)]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (pow_dvd_pow p hkW) hdiv)
  obtain ⟨a,ha,hEq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^W) y)
  rw [hEq]; apply pow_dvd_pow p
  rcases hmax with rfl | hnot; exact ha
  by_contra! hgt; exact hnot ((pow_dvd_pow p hgt).trans (hEq ▸ Nat.gcd_dvd_right (p^W) y))

private theorem low_sq_mode_45 {n W gq gt p r param Dseg : ℕ} {S : Finset ℕ}
    (hp25 : (p=2 ∧ r=5) ∨ (p=5 ∧ r=2)) (hgq : 1≤ gq) (hgt : gq≤ gt) (hW1 : 1≤ W)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : ∃ kt, param≤ kt ∧ ∀ q∈S, p^kt∣n/q ∧ ¬p^(kt+1)∣n/q ∧ ¬r∣n/q) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ mode45Max p gq W Dseg (if W< param then [W] else List.range' param (W+1-param)) := by
  have hp : Nat.Prime p := by rcases hp25 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hpr : p*r=10 := by rcases hp25 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hpten : p∣10 := ⟨r,hpr.symm⟩; have hrten : r∣10 := ⟨p,by rw [Nat.mul_comm,hpr]⟩
  have hp25' : p=2 ∨ p=5 := by rcases hp25 with ⟨rfl,_⟩|⟨rfl,_⟩; exact Or.inl rfl; exact Or.inr rfl
  obtain ⟨kt,hkt,hspec⟩ := hmode; let k:=min kt W; have hkW : k≤ W := min_le_right kt W
  have hrd : r∣10^W := hrten.trans (dvd_pow_self 10 (by omega))
  have hpkd : p^k∣10^W := (pow_dvd_pow p hkW).trans (pow_dvd_pow_of_dvd hpten W)
  let P := fun y : ℕ => p^k∣y ∧ (k=W ∨ ¬p^(k+1)∣y) ∧ ¬r∣y
  have hP : ∀ q∈S, P (n/q%10^W) := fun q hq => by
    obtain ⟨h1,h2,h3⟩ := hspec q hq
    refine ⟨(Nat.dvd_mod_iff hpkd).mpr ((pow_dvd_pow p (min_le_left kt W)).trans h1),?_,fun h => h3 ((Nat.dvd_mod_iff hrd).mp h)⟩
    by_cases hlt : k< W
    · right; have hkeq : k=kt := by dsimp [k]; omega
      exact fun h => h2 (hkeq ▸ (Nat.dvd_mod_iff ((pow_dvd_pow p hlt).trans (pow_dvd_pow_of_dvd hpten W))).mp h)
    · left; omega
  have h1 := sum_low_sq_via_pred (P:=P) hgq hgt hd hdiv hspan hP fun y _ ⟨a,b,c⟩ => gcd_pow10_of_prime_pow hp hpr c hkW a b
  have hmass : (∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) ≤ 285^(W-k)*sqCapFast p k := by
    have hle1 : (∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) ≤ restrictedSquares p k W := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : P y
      · rw [if_pos h,if_pos h.1]
      · rw [if_neg h]; exact Nat.zero_le _
    have heq:=restricted_squares_eq p k (W-k) hpten; rw [Nat.add_sub_of_le hkW] at heq
    exact hle1.trans (by rw [heq,sqCapFast_eq hp25']; exact Nat.mul_le_mul_left _ (square_cap_valid hp25'))
  have hmem : k∈(if W< param then [W] else List.range' param (W+1-param)) := by
    split_ifs with hlt
    · simp [k,show min kt W=W by omega]
    · simp only [List.mem_range'_1,k]; omega
  exact h1.trans ((Nat.mul_le_mul_left _ hmass).trans (by rw [←Nat.mul_assoc]; exact le_mode45Max hmem))

private theorem low_sq_2exact {n W gq gt e Dseg baseE baseG : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (he : 1≤ e) (hWe : e≤ W)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : ∀ q∈S, 2^e∣n/q ∧ ¬2^(e+1)∣n/q ∧ ¬5∣n/q)
    (hbE : (∑ z∈range (10^e), if 2^e∣z ∧ ¬5∣z then (lowProduct e z)^2 else 0) = baseE)
    (hbG : (∑ z∈range (10^(e+1)), if 2^e∣z ∧ ¬2^(e+1)∣z ∧ ¬5∣z then (lowProduct (e+1) z)^2 else 0) = baseG) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ (Dseg/(gq*(10^W/2^e))+1)*(if W=e then baseE else baseG*285^(W-(e+1))) := by
  have h5d : 5∣10^W := (by decide : 5∣10).trans (dvd_pow_self 10 (by omega))
  have h2ed : 2^e∣10^W := (pow_dvd_pow 2 hWe).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) W)
  by_cases hWeq : W=e
  · subst hWeq
    have h1 := sum_low_sq_via_pred (P:=fun y => 2^W∣y ∧ ¬5∣y) hgq hgt hd hdiv hspan
      (fun q hq => ⟨(Nat.dvd_mod_iff h2ed).mpr (hmode q hq).1,fun h => (hmode q hq).2.2 ((Nat.dvd_mod_iff h5d).mp h)⟩)
      (fun y _ ⟨a,b⟩ => gcd_pow10_of_prime_pow Nat.prime_two (by decide) b (le_refl W) a (Or.inl rfl))
    simpa only [hbE,if_true] using h1
  · have hW1 : e+1≤ W := by omega
    have h2e1d : 2^(e+1)∣10^W := (pow_dvd_pow 2 hW1).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) W)
    have h1 := sum_low_sq_via_pred (P:=fun y => 2^e∣y ∧ ¬2^(e+1)∣y ∧ ¬5∣y) hgq hgt hd hdiv hspan
      (fun q hq => ⟨(Nat.dvd_mod_iff h2ed).mpr (hmode q hq).1,fun h => (hmode q hq).2.1 ((Nat.dvd_mod_iff h2e1d).mp h),fun h => (hmode q hq).2.2 ((Nat.dvd_mod_iff h5d).mp h)⟩)
      (fun y _ ⟨a,b,c⟩ => gcd_pow10_of_prime_pow Nat.prime_two (by decide) c hWe a (Or.inr b))
    have hd1 : 2^e∣10^(e+1) := (pow_dvd_pow 2 (Nat.le_succ e)).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) (e+1))
    have hd2 : 2^(e+1)∣10^(e+1) := pow_dvd_pow_of_dvd (by decide : 2∣10) (e+1)
    have hd5 : 5∣10^(e+1) := (by decide : 5∣10).trans (dvd_pow_self 10 (by omega))
    have hlift := residue_mass_lift (P:=fun y => 2^e∣y ∧ ¬2^(e+1)∣y ∧ ¬5∣y) hW1 (fun z => by simp only [Nat.dvd_mod_iff hd1,Nat.dvd_mod_iff hd2,Nat.dvd_mod_iff hd5])
    rw [hlift,hbG] at h1; simpa only [hWeq,if_false,Nat.mul_comm (285^(W-(e+1))) baseG] using h1

theorem slice_low_squares_le {n W gq gt mode param Dseg : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hW : modeValidW mode W = true)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : SliceModeOk n S mode param) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ exactLowSq mode gq param W Dseg := by
  match mode with
  | 0 =>
    have hW1 : 1≤ W := Nat.ble_eq.mp hW
    have h1 := sum_low_sq_via_pred (P:=fun y => Nat.Coprime y 10) hgq hgt hd hdiv hspan
      (fun q hq => by rw [coprime_ten_mod,Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega)),←coprime_ten_mod]; exact hmode q hq)
      (fun y _ hy => hy.symm.pow_left W)
    have hlift := residue_mass_lift (P:=fun y => Nat.Coprime y 10) hW1 fun z => by simp [coprime_ten_mod]
    rw [pow_one,mode_bases.1] at hlift; rw [hlift,Nat.div_one] at h1
    simpa only [exactLowSq,Nat.mul_assoc,Nat.mul_comm (285^(W-1)) 140] using h1
  | 1 => exact low_sq_2exact (e:=1) hgq hgt (le_refl 1) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode_bases.2.1) (by simpa using mode_bases.2.2.1)
  | 2 => exact low_sq_2exact (e:=2) hgq hgt (by decide) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode_bases.2.2.2) (by simpa using mode2_base3)
  | 3 => exact low_sq_2exact (e:=3) hgq hgt (by decide) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode3_base3) (by simpa using mode3_base4)
  | 4 => exact low_sq_mode_45 (Or.inl ⟨rfl,rfl⟩) hgq hgt (Nat.ble_eq.mp hW) hd hdiv hspan hmode
  | _+5 => exact low_sq_mode_45 (Or.inr ⟨rfl,rfl⟩) hgq hgt (Nat.ble_eq.mp hW) hd hdiv hspan hmode

-- 4. High-square bounds
def exactSumZ (a j gq v w : ℕ) : ℕ :=
  let Nv := copGCount (((a+1)*10^(j+1)-1)/(v*(v+1))) gq
  let G := (2*gq*v*v*10^w)/((a+1)*10^(j+1))
  if 1≤ G then min (if w=0 then 1 else if w=1 then mgs1Tbl (min G 10) else 285^(w-2)*mgs2Tbl (min G 100)) (Nv*81^w)
  else if w=0 then Nv else min (copGCount (((a+1)*10^(j+1)-1)/(v*v*10^w)) gq * 285^w) (Nv*81^w)

private theorem lowProduct_le_pow9 (w z : ℕ) : lowProduct w z ≤ 9^w := by
  induction w generalizing z with | zero => simp [lowProduct] | succ w ih => rw [lowProduct,pow_succ']; exact Nat.mul_le_mul (by omega) (ih _)

private theorem lowProduct_split (w1 w2 z : ℕ) : lowProduct (w1+w2) z = lowProduct w2 z * lowProduct w1 (z/10^w2) := by
  induction w2 generalizing z with | zero => simp [lowProduct] | succ w2 ih => rw [Nat.add_succ,lowProduct,lowProduct,ih (z/10),Nat.div_div_eq_div_mul,pow_succ' 10 w2,Nat.mul_assoc]

theorem q_span_seg {n a h j v1 v2 q1 q2 : ℕ} (hj : j+1≤ h) (hv1 : 1≤ v1) (hv12 : v1≤ v2) (nhi : n<(a+1)*10^h)
    (hd1 : q1∣n) (hd2 : q2∣n) (h10_1 : 1≤q1) (_h10_2 : 1≤q2)
    (hvq1 : n/q1/10^(h-j-1)≤ v2) (hvq2 : v1≤ n/q2/10^(h-j-1)) (hle : q1≤ q2) :
    q2-q1 ≤ (((a+1)*10^(j+1)*(v2+1-v1)-1)/(v1*(v2+1))) := by
  let sh:=h-j-1; have h10sh : 0<(10:ℕ)^sh := by positivity
  have h10h : (10:ℕ)^h=10^(j+1)*10^sh := by rw [←pow_add]; congr 1; dsimp [sh]; omega
  have hmul2 : q2*v1*10^sh ≤ n := by
    calc q2*v1*10^sh = q2*(v1*10^sh) := by ring
      _ ≤ q2*(n/q2) := Nat.mul_le_mul_left q2 ((Nat.le_div_iff_mul_le h10sh).mp hvq2)
      _ = n := Nat.mul_div_cancel' hd2
  have hmul1 : n < q1*(v2+1)*10^sh := by
    calc n = q1*(n/q1) := (Nat.mul_div_cancel' hd1).symm
      _ < q1*((v2+1)*10^sh) := Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul h10sh).mp (Nat.lt_succ_of_le hvq1)) (h10_1)
      _ = q1*(v2+1)*10^sh := by ring
  have hA : (q2*v1*(v2+1))*10^sh ≤ (v2+1)*n := by
    calc (q2*v1*(v2+1))*10^sh = (v2+1)*(q2*v1*10^sh) := by ring
      _ ≤ (v2+1)*n := Nat.mul_le_mul_left _ hmul2
  have hB : v1*n < (q1*v1*(v2+1))*10^sh := by
    calc v1*n < v1*(q1*(v2+1)*10^sh) := Nat.mul_lt_mul_of_pos_left hmul1 (by omega)
      _ = (q1*v1*(v2+1))*10^sh := by ring
  have hsub : ((q2-q1)*(v1*(v2+1)))*10^sh < (v2+1-v1)*n := by
    have hL : (q2*v1*(v2+1))*10^sh = (q1*v1*(v2+1))*10^sh + ((q2-q1)*(v1*(v2+1)))*10^sh := by
      conv_lhs => rw [←Nat.add_sub_of_le hle]
      ring
    have hR : (v2+1)*n = v1*n + (v2+1-v1)*n := by
      conv_lhs => rw [←Nat.add_sub_of_le (show v1≤ v2+1 by omega)]
      ring
    omega
  have hlt_mul : ((q2-q1)*(v1*(v2+1)))*10^sh < ((a+1)*10^(j+1)*(v2+1-v1))*10^sh := by
    calc ((q2-q1)*(v1*(v2+1)))*10^sh < (v2+1-v1)*n := hsub
      _ ≤ (v2+1-v1)*((a+1)*10^h) := Nat.mul_le_mul_left _ nhi.le
      _ = ((a+1)*10^(j+1)*(v2+1-v1))*10^sh := by rw [h10h]; ring
  have hlt := Nat.lt_of_mul_lt_mul_right hlt_mul
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < v1*(v2+1))).mpr (by omega)

private theorem gap_sum_via_dp {B : Finset ℕ} {g : ℕ → ℕ} {N G w : ℕ}
    (hG : 1≤ G) (hN : ∀ q∈B, g q < N) (hgap : ∀ q1∈B, ∀ q2∈B, q1< q2 → g q2+G ≤ g q1) :
    (∑ q∈B, (lowProduct w (g q))^2) ≤ gapDpVal (lowSq w) G N := by
  have hinj : Set.InjOn g ↑B := fun q1 h1 q2 h2 e => by
    rcases lt_trichotomy q1 q2 with h|h|h
    · have:=hgap q1 h1 q2 h2 h; omega
    · exact h
    · have:=hgap q2 h2 q1 h1 h; omega
  have hEq : (∑ q∈B, (lowProduct w (g q))^2) = ∑ x∈B.image g, lowSq w x := by rw [sum_image hinj]; rfl
  rw [hEq]; refine gap_dp_bound hG N (B.image g) (fun x hx => by obtain ⟨q,hq,rfl⟩:=mem_image.mp hx; exact hN q hq) ?_
  intro x hx y hy hxy; obtain ⟨q1,h1,rfl⟩:=mem_image.mp hx; obtain ⟨q2,h2,rfl⟩:=mem_image.mp hy
  rcases lt_trichotomy q1 q2 with h|rfl|h
  · have:=hgap q1 h1 q2 h2 h; omega
  · omega
  · exact hgap q2 h2 q1 h1 h

theorem fiber_v_high_sum_le {n a h j gq gt v w s : ℕ} {Bv : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hv : 1≤ v) (hs : s+w=h-j-1) (hj : j+1≤ h) (nhi : n<(a+1)*10^h)
    (hd : ∀ q∈Bv, q∣n) (hband : ∀ q∈Bv, 1≤ q ∧ 1≤q) (hdiv : ∀ q∈Bv, gt∣q)
    (hcop : ∀ q∈Bv, Nat.Coprime (q/gt) 10) (hv_eq : ∀ q∈Bv, n/q/10^(h-j-1)=v) :
    (∑ q∈Bv, (digitProd (n/q/10^s))^2) ≤ (digitProd v)^2 * exactSumZ a j gq v w := by
  let sh:=h-j-1
  have h10sh : 0<(10:ℕ)^sh := by positivity
  have h10s : 0<(10:ℕ)^s := by positivity
  have h10w : 0<(10:ℕ)^w := by positivity
  have h10h : (10:ℕ)^h=10^(j+1)*10^sh := by rw [←pow_add]; congr 1; dsimp [sh]; omega
  have h10sw : (10:ℕ)^sh=10^s*10^w := by rw [←pow_add,hs]
  let z (q : ℕ) := (n/q/10^s)%10^w
  have hdw (q : ℕ) (hq : q∈Bv) : (n/q/10^s)/10^w = v := by rw [Nat.div_div_eq_div_mul,←pow_add,hs]; exact hv_eq q hq
  have hfac (q : ℕ) (hq : q∈Bv) : (digitProd (n/q/10^s))^2 = (digitProd v)^2*(lowProduct w (z q))^2 := by
    have hge : 10^w ≤ n/q/10^s := (Nat.le_mul_of_pos_left (10^w) hv).trans ((Nat.le_div_iff_mul_le h10w).mp (hdw q hq).ge)
    rw [split_low_product w _ (by omega),hdw q hq,←low_product_residue w,mul_pow,Nat.mul_comm]
  rw [sum_congr rfl hfac,←mul_sum]; apply Nat.mul_le_mul_left
  let Dv:=((a+1)*10^(j+1)-1)/(v*(v+1)); let Nv:=copGCount Dv gq
  have hNv : Bv.card ≤ Nv := cop_g_card_le hgq hgt hdiv hcop fun q1 h1 q2 h2 hle =>
    (q_span_seg hj hv (le_refl v) nhi (hd q1 h1) (hd q2 h2) (hband q1 h1).1 (hband q2 h2).2 (hv_eq q1 h1).le (hv_eq q2 h2).ge hle).trans_eq (by simp [Dv])
  have htriv : (∑ q∈Bv, (lowProduct w (z q))^2) ≤ Nv*81^w := by
    calc (∑ q∈Bv, (lowProduct w (z q))^2)
        ≤ ∑ _q∈Bv, (9^w)^2 := sum_le_sum fun q _ => Nat.pow_le_pow_left (lowProduct_le_pow9 w (z q)) 2
      _ = Bv.card*81^w := by rw [sum_const,smul_eq_mul,←pow_mul,Nat.mul_comm w 2,pow_mul]; norm_num
      _ ≤ Nv*81^w := Nat.mul_le_mul_right _ hNv
  have hgap_id {q1 q2 : ℕ} (h1 : q1∈Bv) (h2 : q2∈Bv) (hle : q1≤ q2) : (q2-q1)*(v*v)*10^sh*10^sh ≤ n*(n/q1-n/q2) := by
    have heq : (q2-q1)*(n/q1)*(n/q2) = n*(n/q1-n/q2) := by
      calc (q2-q1)*(n/q1)*(n/q2) = q2*(n/q2)*(n/q1)-q1*(n/q1)*(n/q2) := by rw [Nat.sub_mul,Nat.sub_mul]; ring_nf
        _ = n*(n/q1)-n*(n/q2) := by rw [Nat.mul_div_cancel' (hd q2 h2),Nat.mul_div_cancel' (hd q1 h1)]
        _ = _ := (Nat.mul_sub ..).symm
    rw [←heq]
    have hv1 := (Nat.le_div_iff_mul_le h10sh).mp (hv_eq q1 h1).ge; have hv2 := (Nat.le_div_iff_mul_le h10sh).mp (hv_eq q2 h2).ge
    calc _ = (q2-q1)*(v*10^sh)*(v*10^sh) := by ring
      _ ≤ (q2-q1)*(n/q1)*(n/q2) := by gcongr
  let G := (2*gq*v*v*10^w)/((a+1)*10^(j+1)); unfold exactSumZ; change _ ≤ if 1≤ G then _ else _
  by_cases hG1 : 1≤ G
  · rw [if_pos hG1]
    have hz_gap : ∀ q1∈Bv, ∀ q2∈Bv, q1< q2 → z q2+G ≤ z q1 := fun q1 h1 q2 h2 hlt => by
      have odd (q : ℕ) (hq : q∈Bv) : q/gt%2=1 := by have:=Nat.prime_two.coprime_iff_not_dvd.mp ((hcop q hq).coprime_dvd_right (by decide : 2∣10)).symm; omega
      have hq1':=Nat.mul_div_cancel' (hdiv q1 h1); have hq2':=Nat.mul_div_cancel' (hdiv q2 h2)
      have hlt' : q1/gt< q2/gt := by by_contra! hge; have:=Nat.mul_le_mul_left gt hge; rw [hq1',hq2'] at this; omega
      have hdiff : 2*gq ≤ q2-q1 := by
        calc 2*gq ≤ gt*2 := by nlinarith
          _ ≤ gt*(q2/gt-q1/gt) := Nat.mul_le_mul_left gt (by have:=odd q1 h1; have:=odd q2 h2; omega)
          _ = q2-q1 := by rw [Nat.mul_sub,hq2',hq1']
      have hstep1 : G*((a+1)*10^(j+1))*10^s*10^sh ≤ n*(n/q1-n/q2) := by
        calc _ ≤ (2*gq*v*v*10^w)*10^s*10^sh := by have:=Nat.div_mul_le_self (2*gq*v*v*10^w) ((a+1)*10^(j+1)); gcongr
          _ = (2*gq)*(v*v)*10^sh*10^sh := by rw [h10sw]; ring
          _ ≤ (q2-q1)*(v*v)*10^sh*10^sh := by gcongr
          _ ≤ _ := hgap_id h1 h2 hlt.le
      have hstep2 : G*10^s ≤ n/q1-n/q2 := by
        by_contra! hlt_d
        have hlt_n := (Nat.mul_le_mul_left n hlt_d.le).trans_lt (Nat.mul_lt_mul_of_pos_right nhi (Nat.mul_pos (by omega) h10s))
        rw [h10h] at hlt_n
        have heq_g : G*((a+1)*10^(j+1))*10^s*10^sh=(a+1)*(10^(j+1)*10^sh)*(G*10^s) := by ring
        omega
      have hle_d : n/q2≤ n/q1 := Nat.div_le_div_left hlt.le ((hband q1 h1).1)
      have hdg := Nat.div_le_div_right (c:=10^s) (show n/q2+G*10^s≤ n/q1 by omega); rw [Nat.add_mul_div_right _ _ h10s] at hdg
      have hr1 : n/q1/10^s=v*10^w+z q1 := by rw [←hdw q1 h1]; exact (Nat.div_add_mod' _ _).symm
      have hr2 : n/q2/10^s=v*10^w+z q2 := by rw [←hdw q2 h2]; exact (Nat.div_add_mod' _ _).symm
      omega
    refine le_min ?_ htriv
    by_cases hw0 : w=0
    · subst hw0; rw [if_pos rfl]
      have h1 : Bv.card≤1 := by
        by_contra! hgt1; obtain ⟨q1,h1,q2,h2,hne⟩:=Finset.one_lt_card.mp hgt1
        rcases lt_or_gt_of_ne hne with h|h
        · have:=hz_gap q1 h1 q2 h2 h; simp [z] at this; omega
        · have:=hz_gap q2 h2 q1 h1 h; simp [z] at this; omega
      simpa [lowProduct] using h1
    · rw [if_neg hw0]; by_cases hw1 : w=1
      · subst hw1; rw [if_pos rfl,←gap_dp_mgs1 (by omega) (min_le_right G 10)]
        exact gap_sum_via_dp (by omega) (fun _ _ => Nat.mod_lt _ (by decide)) fun q1 h1 q2 h2 h => (Nat.add_le_add_left (min_le_left G 10) _).trans (hz_gap q1 h1 q2 h2 h)
      · rw [if_neg hw1]
        have hhi_m : ∀ q∈Bv, z q/100 ∈ range (10^(w-2)) := fun q _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0<100)).mpr ((Nat.mod_lt _ h10w).trans_eq (by rw [show w=(w-2)+2 by omega,pow_add]; norm_num)))
        have hsp (q : ℕ) : (lowProduct w (z q))^2 = (lowProduct (w-2) (z q/100))^2*(lowProduct 2 (z q%100))^2 := by
          have h1:=lowProduct_split (w-2) 2 (z q); rw [show w-2+2=w by omega,show (10:ℕ)^2=100 by decide] at h1; rw [h1,←low_product_residue 2,show (10:ℕ)^2=100 by decide,mul_pow,Nat.mul_comm]
        rw [←sum_fiberwise_of_maps_to hhi_m]
        calc _ = ∑ hi∈range (10^(w-2)), (lowProduct (w-2) hi)^2 * ∑ q∈Bv with z q/100=hi, (lowProduct 2 (z q%100))^2 :=
              sum_congr rfl fun hi _ => by rw [mul_sum]; exact sum_congr rfl fun q hq => by rw [hsp q,(mem_filter.mp hq).2]
          _ ≤ ∑ hi∈range (10^(w-2)), (lowProduct (w-2) hi)^2 * mgs2Tbl (min G 100) := sum_le_sum fun hi _ => Nat.mul_le_mul_left _ (by
              rw [←gap_dp_mgs2 (by omega) (min_le_right G 100)]
              refine gap_sum_via_dp (by omega) (fun _ _ => Nat.mod_lt _ (by decide)) fun q1 h1 q2 h2 hlt => ?_
              have hzg:=hz_gap q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hlt
              have hr1 : z q1=hi*100+z q1%100 := by rw [←(mem_filter.mp h1).2]; exact (Nat.div_add_mod' _ _).symm
              have hr2 : z q2=hi*100+z q2%100 := by rw [←(mem_filter.mp h2).2]; exact (Nat.div_add_mod' _ _).symm
              have := min_le_left G 100; omega)
          _ = 285^(w-2)*mgs2Tbl (min G 100) := by rw [←sum_mul,all_low_squares]
  · rw [if_neg hG1]
    by_cases hw0 : w=0
    · subst hw0; rw [if_pos rfl]; simpa [lowProduct] using hNv
    · rw [if_neg hw0]; refine le_min ?_ htriv
      let mu := copGCount (((a+1)*10^(j+1)-1)/(v*v*10^w)) gq
      rw [←sum_fiberwise_of_maps_to (fun q (_ : q∈Bv) => mem_range.mpr (Nat.mod_lt (n/q/10^s) h10w))]
      calc _ = ∑ u∈range (10^w), (Bv.filter fun q => z q=u).card*(lowProduct w u)^2 := sum_congr rfl fun u _ => by
            change (∑ q∈Bv.filter fun q => z q=u, (lowProduct w (z q))^2) = _
            rw [←smul_eq_mul,←sum_const]; exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
        _ ≤ ∑ u∈range (10^w), mu*(lowProduct w u)^2 := sum_le_sum fun u _ => Nat.mul_le_mul_right _ (cop_g_card_le hgq hgt
            (fun q hq => hdiv q (mem_filter.mp hq).1) (fun q hq => hcop q (mem_filter.mp hq).1) fun q1 h1 q2 h2 hle => by
              have hq1:=(mem_filter.mp h1).1; have hq2:=(mem_filter.mp h2).1
              have hsame : n/q1/10^s = n/q2/10^s := by
                rw [←Nat.div_add_mod' (n/q1/10^s) (10^w),←Nat.div_add_mod' (n/q2/10^s) (10^w),hdw q1 hq1,hdw q2 hq2]
                change v*10^w+z q1=v*10^w+z q2; rw [(mem_filter.mp h1).2,(mem_filter.mp h2).2]
              have hdiff : n/q1-n/q2 < 10^s := by
                have e1 : n/q1=(n/q1/10^s)*10^s+n/q1%10^s := (Nat.div_add_mod' _ _).symm
                have e2 : n/q2=(n/q2/10^s)*10^s+n/q2%10^s := (Nat.div_add_mod' _ _).symm
                rw [hsame] at e1; have hm1 := Nat.mod_lt (n/q1) h10s; omega
              have hnp : 0< n := by
                have hq1p : 0< q1 := (hband q1 hq1).1
                have hd1p : 0< n/q1 := by have:=(Nat.le_div_iff_mul_le h10sh).mp (hv_eq q1 hq1).ge; nlinarith
                rw [←Nat.mul_div_cancel' (hd q1 hq1)]; exact Nat.mul_pos hq1p hd1p
              have hlt_all : (q2-q1)*(v*v*10^w)*(10^s*10^sh) < ((a+1)*10^(j+1))*(10^s*10^sh) := by
                calc _ = (q2-q1)*(v*v)*10^sh*10^sh := by rw [h10sw]; ring
                  _ ≤ n*(n/q1-n/q2) := hgap_id hq1 hq2 hle
                  _ < n*10^s := Nat.mul_lt_mul_of_pos_left hdiff hnp
                  _ ≤ ((a+1)*10^h)*10^s := Nat.mul_le_mul_right _ nhi.le
                  _ = _ := by rw [h10h]; ring
              exact (Nat.le_div_iff_mul_le (by positivity : 0< v*v*10^w)).mpr (by have:=Nat.lt_of_mul_lt_mul_right hlt_all; omega))
        _ = mu*285^w := by rw [←mul_sum,all_low_squares]

-- 5. Segment, Slice, and Packed Cert Engine
structure Seg where
  v2 : ℕ
  W : ℕ
  w : ℕ
  R : ℕ

def segHighInt (a j gq v1 v2 w : ℕ) : ℕ :=
  (List.range' v1 (v2+1-v1)).foldl (fun acc v => let d:=dpSmall v; if d=0 then acc else acc+d*d*exactSumZ a j gq v w) 0

private theorem foldl_range'_add (f : ℕ→ℕ) (start len init : ℕ) :
    (List.range' start len).foldl (fun acc v => acc+f v) init = init + ∑ v∈Ico start (start+len), f v := by
  induction len generalizing start init with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ,List.foldl_cons,ih]
    have hi : Ico start (start+(len+1))=insert start (Ico (start+1) (start+1+len)) := by ext x; simp only [mem_Ico,mem_insert]; omega
    rw [hi,sum_insert (by simp)]; omega

private theorem segHighInt_eq (a j gq v1 v2 w : ℕ) (hv12 : v1≤ v2) (hv2 : v2<100) :
    segHighInt a j gq v1 v2 w = ∑ v∈Icc v1 v2, (digitProd v)^2*exactSumZ a j gq v w := by
  unfold segHighInt
  have hst : (fun acc v => let d:=dpSmall v; if d=0 then acc else acc+d*d*exactSumZ a j gq v w) =
      (fun acc v => acc+(dpSmall v)^2*exactSumZ a j gq v w) := by funext acc v; dsimp only; split_ifs with h; simp [h]; simp [sq]
  rw [hst,foldl_range'_add,Nat.zero_add,show Ico v1 (v1+(v2+1-v1))=Icc v1 v2 by ext x; simp only [mem_Ico,mem_Icc]; omega]
  exact sum_congr rfl fun v hv => by rw [dpSmall_eq (by have:=(mem_Icc.mp hv).2; omega)]

def checkSeg (a j gq mode param Kreq v1 : ℕ) (s : Seg) : Bool :=
  decide (v1 ≤ s.v2) && decide (s.v2 < 100) && modeValidW mode s.W && decide (j+s.w+s.W+2 ≤ Kreq) &&
  let H := segHighInt a j gq v1 s.v2 s.w
  if H==0 then true else
    let Dseg := (((a+1)*10^(j+1)*(s.v2+1-v1)-1)/(v1*(s.v2+1)))
    decide (81000^2*H*exactLowSq mode gq param s.W Dseg ≤ s.R^2*81^(j+s.w+s.W+2))

theorem seg_cs_bound {n K a j gq gt mode param Kreq v1 : ℕ} {B : Finset ℕ} {seg : Seg}
    (hK : Kreq ≤ K) (_ha1 : 1 ≤ a) (hv1 : 1 ≤ v1) (hgq : 1 ≤ gq) (hgt : gq ≤ gt)
    (nhi : n < (a+1)*10^(K-1))
    (hd : ∀ q∈B, q∣n) (hband : ∀ q∈B, 1≤ q ∧ 1≤q) (hdiv : ∀ q∈B, gt∣q) (hcop : ∀ q∈B, Nat.Coprime (q/gt) 10)
    (hmode : SliceModeOk n B mode param) (hchk : checkSeg a j gq mode param Kreq v1 seg = true) :
    81000*(∑ q∈B with v1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ seg.v2, digitProd (n/q)) ≤ seg.R*9^K := by
  simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hv12,hv2_lt⟩,hWok⟩,hKroom⟩,hcs⟩ := hchk
  have hW1 : 1 ≤ seg.W := by unfold modeValidW at hWok; match mode with | 2|3 => have:=Nat.ble_eq.mp hWok; omega | 0|1|_+4 => exact Nat.ble_eq.mp hWok
  let sh:=K-1-j-1; let s:=sh-seg.w; let S:=B.filter fun q => v1 ≤ n/q/10^sh ∧ n/q/10^sh ≤ seg.v2
  have hSsub : S⊆B := filter_subset ..
  let H_int:=segHighInt a j gq v1 seg.v2 seg.w
  have hHigh : (∑ q∈S, (digitProd (n/q/10^s))^2) ≤ H_int := by
    rw [←sum_fiberwise_of_maps_to (fun q (hq : q∈S) => mem_Icc.mpr (mem_filter.mp hq).2),
      show H_int=segHighInt a j gq v1 seg.v2 seg.w from rfl,segHighInt_eq a j gq v1 seg.v2 seg.w hv12 hv2_lt]
    exact sum_le_sum fun v hv => fiber_v_high_sum_le hgq hgt (by have:=(mem_Icc.mp hv).1; omega) (by dsimp [s,sh]; omega) (by omega) nhi
      (fun q hq => hd q (hSsub (mem_filter.mp hq).1)) (fun q hq => hband q (hSsub (mem_filter.mp hq).1))
      (fun q hq => hdiv q (hSsub (mem_filter.mp hq).1)) (fun q hq => hcop q (hSsub (mem_filter.mp hq).1)) (fun q hq => (mem_filter.mp hq).2)
  have hstep (q : ℕ) (hq : q∈S) : digitProd (n/q) ≤ 9^(s-seg.W)*(digitProd (n/q/10^s)*lowProduct seg.W (n/q)) := by
    have hge : 10^sh ≤ n/q := (Nat.le_mul_of_pos_left (10^sh) (by omega : 0< v1)).trans ((Nat.le_div_iff_mul_le (by positivity)).mp (mem_filter.mp hq).2.1)
    have hlong : 10^seg.W ≤ n/q+1 := by
      have : 10^seg.W≤10^sh := Nat.pow_le_pow_right (by decide) (by dsimp [sh]; omega)
      omega
    have hb := prefix_low_bound (n/q) s seg.W (by dsimp [s,sh]; omega) hlong
    linarith [show digitProd (n/q/10^s)*9^(s-seg.W)*lowProduct seg.W (n/q) = 9^(s-seg.W)*(digitProd (n/q/10^s)*lowProduct seg.W (n/q)) by ring]
  by_cases hH0 : H_int=0
  · have hsum0 : ∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q) = 0 := sum_eq_zero fun q hq => by
      have : (digitProd (n/q/10^s))^2 = 0 := by
        have:=Finset.single_le_sum (f:=fun x => (digitProd (n/x/10^s))^2) (fun _ _ => Nat.zero_le _) hq
        omega
      have : digitProd (n/q/10^s) = 0 := by nlinarith
      simp [this]
    have hS0 : ∑ q∈S, digitProd (n/q) = 0 := by
      have h1:=sum_le_sum hstep
      rw [←mul_sum,hsum0,mul_zero] at h1
      omega
    change 81000*(∑ q∈S, digitProd (n/q))≤_; rw [hS0,mul_zero]; exact Nat.zero_le _
  · rw [show (H_int==0)=false by simp [hH0]] at hcs; simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hcs
    have hmodeS : SliceModeOk n S mode param := by
      match mode with | 0|1|2|3 => exact fun q hq => hmode q (hSsub hq) | 4|_+5 => obtain ⟨k,hk,hs'⟩:=hmode; exact ⟨k,hk,fun q hq => hs' q (hSsub hq)⟩
    have hLow := slice_low_squares_le hgq hgt hWok (fun q hq => hd q (hSsub hq)) (fun q hq => hdiv q (hSsub hq))
      (fun q1 h1 q2 h2 hle => q_span_seg (by omega) (by omega) hv12 nhi (hd q1 (hSsub h1)) (hd q2 (hSsub h2)) (hband q1 (hSsub h1)).1 (hband q2 (hSsub h2)).2 (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1 hle) hmodeS
    have hbase : 81000*(∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q)) ≤ seg.R*9^(j+seg.w+seg.W+2) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm (j+seg.w+seg.W+2) 2,pow_mul,show (9:ℕ)^2=81 by decide]
      exact (Nat.mul_le_mul_left (81000^2) ((Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans (Nat.mul_le_mul hHigh hLow))).trans (by simpa only [Nat.mul_assoc] using hcs)
    have hwhole := sum_le_sum hstep; rw [←mul_sum] at hwhole
    change 81000*(∑ q∈S, digitProd (n/q))≤ seg.R*9^K
    calc _ ≤ 9^(s-seg.W)*(81000*∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q)) := (Nat.mul_le_mul_left _ hwhole).trans_eq (by ring)
      _ ≤ 9^(s-seg.W)*(seg.R*9^(j+seg.w+seg.W+2)) := Nat.mul_le_mul_left _ hbase
      _ = seg.R*9^K := by rw [←Nat.mul_assoc,Nat.mul_comm (9^(s-seg.W)) seg.R,Nat.mul_assoc,←pow_add,show s-seg.W+(j+seg.w+seg.W+2)=K by dsimp [s,sh]; omega]

-- Fast kernel-native evaluator + R-free 13-bit hex slice checker
def exactSumZFast (a10j1 gq w p10w p81w p285w p285w2 v : ℕ) : ℕ :=
  let Nv := copGCount ((a10j1-1)/(v*(v+1))) gq
  let G := (2*gq*v*v*p10w)/a10j1
  if Nat.ble 1 G then
    natMin (if w==0 then 1 else if w==1 then mgs1Tbl (natMin G 10) else p285w2*mgs2Tbl (natMin G 100)) (Nv*p81w)
  else if w==0 then Nv
  else natMin (copGCount ((a10j1-1)/(v*v*p10w)) gq * p285w) (Nv*p81w)

private theorem exactSumZFast_eq (a j gq w v : ℕ) :
    exactSumZFast ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) v = exactSumZ a j gq v w := by
  unfold exactSumZFast exactSumZ
  simp only [natMin_eq,beq_iff_eq]
  cases h : Nat.ble 1 (2*gq*v*v*10^w/((a+1)*10^(j+1)))
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    rw [if_neg h]; simp only [Bool.false_eq_true,↓reduceIte]
  · rw [Nat.ble_eq] at h
    rw [if_pos h]; simp only [↓reduceIte]

def segHighGo (a10j1 gq w p10w p81w p285w p285w2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | len+1, v, acc =>
    let d := dpSmall v
    let acc' := if d==0 then acc else acc + d*d*exactSumZFast a10j1 gq w p10w p81w p285w p285w2 v
    segHighGo a10j1 gq w p10w p81w p285w p285w2 len (v+1) acc'

def segHighFast (a j gq v1 v2 w : ℕ) : ℕ :=
  segHighGo ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) (v2+1-v1) v1 0

private theorem segHighGo_eq (a j gq w len v1 acc : ℕ) :
    segHighGo ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) len v1 acc =
      (List.range' v1 len).foldl (fun s v => let d:=dpSmall v; if d=0 then s else s+d*d*exactSumZ a j gq v w) acc := by
  induction len generalizing v1 acc with
  | zero => rfl
  | succ len ih =>
    simp only [segHighGo,List.range'_succ,List.foldl_cons,exactSumZFast_eq,beq_iff_eq]
    exact ih (v1+1) _

private theorem segHighFast_eq (a j gq v1 v2 w : ℕ) :
    segHighFast a j gq v1 v2 w = segHighInt a j gq v1 v2 w := segHighGo_eq a j gq w (v2+1-v1) v1 0

def segRGo (num den : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r+1
  | k+1, b, r => let mid := r+b; segRGo num den k (b/2) (if Nat.blt (mid*mid*den) num then mid else r)

def segR (num den : ℕ) : ℕ := if num==0 then 0 else segRGo num den 16 32768 0

def checkSegsHex (a j gq mode param Kreq vHi : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, vCur, packed, rem => if packed==0 && Nat.blt vHi vCur then some rem else none
  | fuel+1, vCur, packed, rem =>
    if packed==0 then if Nat.blt vHi vCur then some rem else none
    else
      let code := packed % 8192
      let v2 := code / 64; let W := (code / 8) % 8; let w := code % 8
      if Nat.ble vCur v2 && Nat.blt v2 100 && modeValidW mode W && Nat.ble (j+w+W+2) Kreq then
        let H := segHighFast a j gq vCur v2 w
        if H==0 then checkSegsHex a j gq mode param Kreq vHi fuel (v2+1) (packed/8192) rem
        else
          let Dseg := (((a+1)*10^(j+1)*(v2+1-vCur)-1)/(vCur*(v2+1)))
          let num := 6561000000*H*exactLowSq mode gq param W Dseg
          let den := 81^(j+w+W+2)
          let R := segR num den
          if Nat.ble R rem && Nat.ble num (R*R*den) then
            checkSegsHex a j gq mode param Kreq vHi fuel (v2+1) (packed/8192) (rem-R)
          else none
      else none

theorem slice_hex_bound {n K a j gq gt mode param Kreq vHi rem' : ℕ} {B : Finset ℕ}
    (hK : Kreq≤ K) (ha1 : 1≤ a) (hgq : 1≤ gq) (hgt : gq≤ gt)
    (nhi : n<(a+1)*10^(K-1))
    (hd : ∀ q∈B, q∣n) (hband : ∀ q∈B, 1≤ q ∧ 1≤q) (hdiv : ∀ q∈B, gt∣q) (hcop : ∀ q∈B, Nat.Coprime (q/gt) 10)
    (hmode : SliceModeOk n B mode param) :
    ∀ (fl vCur pk rm : ℕ), 1 ≤ vCur → checkSegsHex a j gq mode param Kreq vHi fl vCur pk rm = some rem' →
      rem' ≤ rm ∧ 81000*(∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤ (rm-rem')*9^K := by
  intro fl; induction fl with
  | zero =>
    intro vCur pk rm _ h0; unfold checkSegsHex at h0
    split_ifs at h0 with hc
    simp only [Option.some.injEq] at h0; subst h0
    simp only [Bool.and_eq_true,Nat.blt_eq] at hc
    have hem : (B.filter fun q => vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q hq => by have:=(mem_filter.mp hq).2; omega
    rw [hem,sum_empty,mul_zero]; exact ⟨le_refl _,Nat.zero_le _⟩
  | succ fl ih =>
    intro vCur pk rm hvge h1; unfold checkSegsHex at h1
    by_cases hpk : (pk==0) = true
    · rw [if_pos hpk] at h1
      by_cases hlt : Nat.blt vHi vCur = true
      · rw [if_pos hlt] at h1; simp only [Option.some.injEq] at h1; subst h1
        rw [Nat.blt_eq] at hlt
        have hem : (B.filter fun q => vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun q hq => by have:=(mem_filter.mp hq).2; omega
        rw [hem,sum_empty,mul_zero]; exact ⟨le_refl _,Nat.zero_le _⟩
      · rw [if_neg hlt] at h1; simp at h1
    · rw [if_neg hpk] at h1; dsimp only at h1
      let code := pk%8192; let v2 := code/64; let W := (code/8)%8; let w := code%8
      by_cases hok : (Nat.ble vCur v2 && Nat.blt v2 100 && modeValidW mode W && Nat.ble (j+w+W+2) Kreq) = true
      · rw [if_pos hok] at h1
        simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hok
        by_cases hH0 : (segHighFast a j gq vCur v2 w == 0) = true
        · rw [if_pos hH0] at h1
          have hchk_seg : checkSeg a j gq mode param Kreq vCur ⟨v2,W,w,0⟩ = true := by
            simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq,←segHighFast_eq]
            refine ⟨⟨⟨⟨hok.1.1.1,hok.1.1.2⟩,hok.1.2⟩,hok.2⟩,?_⟩
            rw [if_pos hH0]
          have hseg := seg_cs_bound hK ha1 hvge hgq hgt nhi hd hband hdiv hcop hmode hchk_seg
          have ⟨hle',htail⟩ := ih (v2+1) (pk/8192) rm (by have:=hok.1.1.1; omega) h1
          have hsplit : (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤
              (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ v2, digitProd (n/q)) +
              (∑ q∈B with v2+1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) := by
            simp only [sum_filter,←sum_add_distrib]; exact sum_le_sum fun q _ => by split_ifs <;> omega
          exact ⟨hle',(Nat.mul_le_mul_left _ hsplit).trans ((Nat.mul_add ..).trans_le ((Nat.add_le_add hseg htail).trans_eq (by simp)))⟩
        · rw [if_neg hH0] at h1
          let H := segHighFast a j gq vCur v2 w
          let Dseg := (((a+1)*10^(j+1)*(v2+1-vCur)-1)/(vCur*(v2+1)))
          let num := 6561000000*H*exactLowSq mode gq param W Dseg
          let den := 81^(j+w+W+2)
          let R := segR num den
          by_cases hR : (Nat.ble R rm && Nat.ble num (R*R*den)) = true
          · rw [if_pos hR] at h1
            simp only [Bool.and_eq_true,Nat.ble_eq] at hR
            have hchk_seg : checkSeg a j gq mode param Kreq vCur ⟨v2,W,w,R⟩ = true := by
              simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq,←segHighFast_eq]
              refine ⟨⟨⟨⟨hok.1.1.1,hok.1.1.2⟩,hok.1.2⟩,hok.2⟩,?_⟩
              rw [if_neg hH0]
              simp only [decide_eq_true_eq,show (81000:ℕ)^2=6561000000 by decide,sq]; exact hR.2
            have hseg := seg_cs_bound hK ha1 hvge hgq hgt nhi hd hband hdiv hcop hmode hchk_seg
            have ⟨hle',htail⟩ := ih (v2+1) (pk/8192) (rm-R) (by have:=hok.1.1.1; omega) h1
            have hsplit : (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤
                (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ v2, digitProd (n/q)) +
                (∑ q∈B with v2+1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) := by
              simp only [sum_filter,←sum_add_distrib]; exact sum_le_sum fun q _ => by split_ifs <;> omega
            refine ⟨by have:=hR.1; omega,(Nat.mul_le_mul_left _ hsplit).trans ((Nat.mul_add ..).trans_le ((Nat.add_le_add hseg htail).trans_eq ?_))⟩
            rw [←Nat.add_mul]; congr 1; dsimp only; have:=hR.1; omega
          · rw [if_neg hR] at h1; simp at h1
      · rw [if_neg hok] at h1; simp at h1

end SmallRecords
end
end


namespace SmallRecords
open Finset
set_option maxHeartbeats 2000000 in
section
/-- Counting only cofactors relatively prime to ten allows the two smallest
decimal primes to be used as extra factors in the divisor bound. -/
theorem inflate_count {M m g : ℕ} {B : Finset ℕ} (hM : 0 < M) (hpow : M ∣ 10^6)
    (hm : 0 < m) (hg : ∀ q ∈ B, g ∣ q)
    (hc : ∀ q ∈ B, Nat.Coprime (q/g) 10) (hd : ∀ q ∈ B, q/g ∣ m) :
    M.divisors.card * B.card ≤ (M*m).divisors.card := by
  rw [← card_product]
  let u (p : ℕ × ℕ) := p.1 * (p.2/g)
  refine card_le_card_of_injOn u ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (hd b hb),by positivity⟩
  · have D (a b r t : ℕ) (ha : a ∈ M.divisors) (hr : r ∈ B)
        (h : a*(b/g)=t*(r/g)) : r/g ∣ b/g := by
      have co : Nat.Coprime (r/g) a := ((hc r hr).pow_right 6).coprime_dvd_right
        ((Nat.dvd_of_mem_divisors ha).trans hpow)
      exact co.dvd_of_dvd_mul_left ⟨t,h.trans (Nat.mul_comm ..)⟩
    rintro ⟨a,b⟩ hp ⟨t,r⟩ hv eq
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ht,hr⟩ := mem_product.mp hv
    change a*(b/g)=t*(r/g) at eq
    have E := Nat.dvd_antisymm (D t r b a ht hb eq.symm) (D a b r t ha hr eq)
    have ebr : b = r := by rw [←Nat.mul_div_cancel' (hg b hb),←Nat.mul_div_cancel' (hg r hr),E]
    rw [E] at eq
    have pos := Nat.pos_of_dvd_of_pos (hd r hr) hm
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right pos eq) ebr

private theorem small_power {M C e m g : ℕ} {B : Finset ℕ}
    (he : e=4 ∨ e=5) (hM : 0<M) (hs : M∣10^6)
    (hcst : divisorConstant e * M ≤ C * (M.divisors.card:ℚ≥0)^e)
    (hm : 0 < m) (hg : ∀ q ∈ B, g ∣ q)
    (hc : ∀ q ∈ B, Nat.Coprime (q/g) 10) (hd : ∀ q ∈ B, q/g ∣ m) :
    B.card^e ≤ C*m := by
  have hcard := inflate_count hM hs hm hg hc hd
  have Z : 0 < M.divisors.card := card_pos.mpr ⟨M,Nat.mem_divisors.mpr ⟨dvd_refl M,hM.ne'⟩⟩
  have ineq : (M.divisors.card:ℚ≥0)^e * B.card^e ≤ (M.divisors.card:ℚ≥0)^e * ((C:ℚ≥0)*m) := by
    calc
      _ = ((M.divisors.card:ℚ≥0)*B.card)^e := (mul_pow ..).symm
      _ ≤ ((M*m).divisors.card:ℚ≥0)^e :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) e
      _ ≤ divisorConstant e * ((M*m:ℕ):ℚ≥0) := divisor_count_power he (by positivity)
      _ = divisorConstant e * M * m := by rw [Nat.cast_mul,mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcst (Nat.cast_nonneg m)).trans_eq (by ring)
  exact_mod_cast (le_of_mul_le_mul_left ineq (by positivity))

private theorem pow4const : divisorConstant 4 * 800 ≤ 39 * (18:ℚ≥0)^4 := by decide +kernel
private theorem pow5const : divisorConstant 5 * 1600 ≤ 6884 * (21:ℚ≥0)^5 := by decide +kernel
private theorem pow4num : (800:ℕ).divisors.card = 18 := by decide +kernel
private theorem pow5num : (1600:ℕ).divisors.card = 21 := by decide +kernel

theorem unit_count {n b m g : ℕ} {B : Finset ℕ} (hn : n=b*m) (hm : 0 < m)
    (hg : ∀ q ∈ B, g ∣ q) (hc : ∀ q ∈ B, Nat.Coprime (q/g) 10) (hd : ∀ q ∈ B, q/g ∣ m) :
    b*B.card^4 ≤ 39*n ∧ b*B.card^5 ≤ 6884*n := by
  rw [hn]
  constructor
  · have h := small_power (M:=800) (e:=4) (C:=39) (Or.inl rfl) (by decide) (by decide)
      (by rw [pow4num]; exact_mod_cast pow4const) hm hg hc hd
    exact (Nat.mul_le_mul_left b h).trans_eq (by ring)
  · have h := small_power (M:=1600) (e:=5) (C:=6884) (Or.inr rfl) (by decide) (by decide)
      (by rw [pow5num]; exact_mod_cast pow5const) hm hg hc hd
    exact (Nat.mul_le_mul_left b h).trans_eq (by ring)
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2500000 in
section

structure Layer (n K a b g mo par : ℕ) (S : Finset ℕ) : Prop where
  kl : 5 ≤ K
  kh : K ≤ 15
  np : 0 < n
  ap : 1 ≤ a
  bp : 1 ≤ b
  gp : 1 ≤ g
  hi : n < (a+1)*10^(K-1)
  dvd : ∀ q∈S, q∣n
  mult : ∀ q∈S, g∣q
  unit : ∀ q∈S, Nat.Coprime (q/g) 10
  filt : SliceModeOk n S mo par
  card : b*S.card^4 ≤ 39*n ∧ b*S.card^5 ≤ 6884*n

def smallSum (n K j z : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ q ∈ S with n/q*10^j < z*10^K, digitProd (n/q)

def boundOK (n K j z v : ℕ) (S : Finset ℕ) : Prop :=
  81000 * smallSum n K j z S ≤ v * 9^K

def countCheck (a b j z req v : ℕ) : Bool :=
  let M := (a+1)*10^(req-2)
  let h := 81000*(z-1)
  let u := v*9^j
  Nat.ble req 5 || Nat.ble req j ||
  Nat.ble ((39*M)*h^4) (b*u^4) || Nat.ble ((6884*M)*h^5) (b*u^5)

theorem cardinalScale {m b A B N h t e : ℕ} (he : e≠0) (hb : 1 ≤ b)
    (hcard : b*m^e ≤ A*N) (hN : N ≤ B) (chk : A*B*h^e ≤ b*t^e) : h*m ≤ t := by
  apply (Nat.pow_le_pow_iff_left he).mp
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [mul_pow, Nat.mul_comm (h^e), ←Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (hcard.trans (Nat.mul_le_mul_left _ hN))).trans chk

variable {n K a b g mo par j z v req : ℕ} {S : Finset ℕ}

theorem count_sound (L : Layer n K a b g mo par S)
    (small : K < req) (hz : z ≤ 10) (hz2 : 2 ≤ z) (chk : countCheck a b j z req v = true) :
    boundOK n K j z v S := by
  by_cases big : K < j
  · have high : z*10^K ≤ 10^j := by
      have w := Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) (show K+1 ≤ j by omega)
      rw [pow_succ'] at w
      exact (Nat.mul_le_mul_right _ hz).trans w
    have hem : S.filter (fun q => n/q*10^j < z*10^K) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro q hq
      obtain ⟨hu,lt⟩ := mem_filter.mp hq
      have d := L.dvd q hu
      have p := Nat.div_pos (Nat.le_of_dvd L.np d) (Nat.pos_of_dvd_of_pos d L.np)
      exact (not_lt.mpr (high.trans (Nat.le_mul_of_pos_left _ p))) lt
    simp [boundOK,smallSum,hem]
  have de : 10^K=10^(K-j)*10^j := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have per (q : ℕ) (hq : n/q*10^j < z*10^K) : digitProd (n/q) ≤ (z-1)*9^(K-j) := by
    have lt : n/q/10^(K-j) < z := by
      rw [de,←Nat.mul_assoc] at hq
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (Nat.lt_of_mul_lt_mul_right hq)
    refine (digitProd_suffix_bound (n/q) (K-j)).trans (Nat.mul_le_mul_right _ ?_)
    · set d := n/q/10^(K-j)
      rcases Nat.eq_zero_or_pos d with h0 | hp
      · rw [h0]; have : 1 ≤ z-1 := by omega
        exact this
      · rw [digit_step hp,Nat.div_eq_of_lt (by omega : d<10),Nat.mod_eq_of_lt (by omega : d<10)]
        simpa [digitProd] using (show d ≤ z-1 by omega)
  have lim : n ≤ (a+1)*10^(req-2) :=
    L.hi.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have cb : (81000*(z-1))*S.card ≤ v*9^j := by
    simp only [countCheck,Bool.or_eq_true,Nat.ble_eq] at chk
    rcases chk with ((h|h)|h)|h
    · exact False.elim (by have := L.kl; omega)
    · exact False.elim (by omega)
    · exact cardinalScale (by decide) L.bp L.card.1 lim h
    · exact cardinalScale (by decide) L.bp L.card.2 lim h
  have le : smallSum n K j z S ≤ S.card*((z-1)*9^(K-j)) := by
    unfold smallSum
    calc _ ≤ ∑ _q ∈ S with n/_q*10^j < z*10^K, (z-1)*9^(K-j) :=
            sum_le_sum fun q hq => per q (mem_filter.mp hq).2
         _ ≤ ∑ _q ∈ S, (z-1)*9^(K-j) := sum_le_sum_of_subset (filter_subset ..)
         _ = _ := by rw [sum_const,smul_eq_mul]
  unfold boundOK
  calc
    _ ≤ 81000*(S.card*((z-1)*9^(K-j))) := Nat.mul_le_mul_left _ le
    _ = (81000*(z-1))*S.card*9^(K-j) := by ring
    _ ≤ v*9^j*9^(K-j) := Nat.mul_le_mul_right _ cb
    _ = v*9^K := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]

end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2000000 in
section

variable {n K a b g mo par j z v v' req w : ℕ} {S : Finset ℕ}

theorem decade_start (h : boundOK n K (j+1) 10 v S) : boundOK n K j 1 v S := by
  have test (q : ℕ) : n/q*10^(j+1)<10*10^K ↔ n/q*10^j<1*10^K := by
    rw [pow_succ,←Nat.mul_assoc]; omega
  simpa only [boundOK,smallSum,test] using h

theorem digit_layer {d : ℕ} (space : j+w ≤ K)
    (lo : z*10^K ≤ d*10^j) (hi : d*10^j < (z+1)*10^K) :
    z*10^w ≤ d/10^(K-(j+w)) ∧ d/10^(K-(j+w)) ≤ (z+1)*10^w-1 := by
  let x := 10^(K-(j+w))
  have xp : 0 < x := by unfold x; positivity
  have eq : (10:ℕ)^K=10^w*x*10^j := by
    unfold x
    rw [←pow_add,←pow_add,show w+(K-(j+w))+j=K by omega]
  rw [eq,←Nat.mul_assoc,←Nat.mul_assoc] at lo hi
  exact ⟨(Nat.le_div_iff_mul_le xp).mpr (Nat.le_of_mul_le_mul_right lo (by positivity)),
    Nat.le_sub_one_of_lt ((Nat.div_lt_iff_lt_mul xp).mpr (Nat.lt_of_mul_lt_mul_right hi))⟩

def bandCheck (a b g mo par j z v v' req w pk : ℕ) : Bool :=
  countCheck a b j (z+1) req v' &&
    (Nat.blt 15 req ||
     (Nat.ble (j+w) req && Nat.ble v v' &&
      (checkSegsHex a (j+w-2) g mo par req ((z+1)*10^w-1) 10 (z*10^w) pk (v'-v)).isSome))

theorem band_sound {pk : ℕ} (L : Layer n K a b g mo par S)
    (hj : 2 ≤ j) (hz : 1 ≤ z) (hz' : z ≤ 9)
    (prev : boundOK n K j z v S)
    (h : bandCheck a b g mo par j z v v' req w pk = true) :
    boundOK n K j (z+1) v' S := by
  simp only [bandCheck,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  by_cases sm : K < req
  · exact count_sound L sm (by omega) (by omega) h.1
  have hh := h.2.resolve_left (by have := L.kh; omega)
  obtain ⟨⟨room,ord⟩,ok⟩ := hh
  obtain ⟨rem,valid⟩ := Option.isSome_iff_exists.mp ok
  have qp (q : ℕ) (h : q ∈ S) : 1 ≤ q := Nat.pos_of_dvd_of_pos (L.dvd q h) L.np
  have bound := slice_hex_bound (j:=j+w-2) (le_of_not_gt sm) L.ap L.gp (le_refl _) L.hi L.dvd
    (fun q hq => ⟨qp q hq,qp q hq⟩) L.mult L.unit L.filt
    10 (z*10^w) pk (v'-v) (Nat.mul_pos hz (by positivity)) valid
  rw [show K-1-(j+w-2)-1=K-(j+w) by omega] at bound
  let test (q : ℕ) := z*10^w ≤ n/q/10^(K-(j+w)) ∧ n/q/10^(K-(j+w)) ≤ (z+1)*10^w-1
  have split : smallSum n K j (z+1) S ≤ smallSum n K j z S +
      ∑ q ∈ S with test q, digitProd (n/q) := by
    simp only [smallSum,sum_filter,←sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    by_cases hh : n/q*10^j < (z+1)*10^K
    · rw [if_pos hh]
      by_cases hl : n/q*10^j < z*10^K
      · rw [if_pos hl]; omega
      · have bt : test q := digit_layer (by omega) (le_of_not_gt hl) hh
        rw [if_neg hl,if_pos bt]; omega
    · rw [if_neg hh]; omega
  have vlt := Nat.sub_le (v'-v) rem
  unfold boundOK at *
  calc
    _ ≤ 81000*(smallSum n K j z S + ∑ q ∈ S with test q,digitProd (n/q)) :=
      Nat.mul_le_mul_left _ split
    _ ≤ v*9^K + (v'-v-rem)*9^K := by rw [Nat.mul_add]; exact Nat.add_le_add prev bound.2
    _ ≤ v'*9^K := by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 1800000 in
section

def rateAt (tab j z : ℕ) : ℕ :=
  tab / 2^(20*((6-j)*9+z-1)) % 1048576

/-- Each cell gives the next digit cutoff, the length at which the
square-sum estimate takes over, and its decimal partitions. -/
def bandsOK (a b g mo par tab : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, i, code =>
    let j:=6-i/9
    let z:=i%9+1
    let size:=2^(13*(code/32%16))
    bandCheck a b g mo par j z (rateAt tab j z) (rateAt tab j (z+1))
      (code%16+1) (code/16%2) (code/512%size) &&
    bandsOK a b g mo par tab t (i+1) (code/512/size)

def profileOK (a b g mo par tab code : ℕ) : Bool :=
  countCheck a b 7 10 16 (rateAt tab 6 1) && bandsOK a b g mo par tab 45 0 code

variable {n K a b g mo par j z tab code : ℕ} {S : Finset ℕ}

theorem bands_read {f i p : ℕ} (ok : bandsOK a b g mo par tab f i code = true)
    (l : i ≤ p) (r : p < i+f) :
    ∃ req w pk, bandCheck a b g mo par (6-p/9) (p%9+1)
      (rateAt tab (6-p/9) (p%9+1)) (rateAt tab (6-p/9) (p%9+1+1)) req w pk = true := by
  induction f generalizing i code with
  | zero => omega
  | succ f ih =>
    simp only [bandsOK,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le l with rfl | lt
    · exact ⟨_,_,_,ok.1⟩
    · exact ih ok.2 (by omega) (by omega)

theorem profile_cell (L : Layer n K a b g mo par S)
    (ok : profileOK a b g mo par tab code = true)
    (hj : 2 ≤ j) (hj6 : j ≤ 6) (hz : 1 ≤ z) (hz10 : z ≤ 10) :
    boundOK n K j z (rateAt tab j z) S := by
  simp only [profileOK,Bool.and_eq_true] at ok
  suffices all : ∀ t j z : ℕ, 2 ≤ j → j ≤ 6 → 1 ≤ z → z ≤ 10 →
      (6-j)*10+z ≤ t → boundOK n K j z (rateAt tab j z) S from
    all 50 j z hj hj6 hz hz10 (by omega)
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro u x hu h6 hx h10 ht
    rcases eq_or_lt_of_le hx with h|h
    · subst x
      rcases eq_or_lt_of_le h6 with e|e
      · subst u
        exact decade_start (count_sound L (by have := L.kh; omega) (by decide) (by decide) ok.1)
      · have hnew := ih (u+1) 10 (by omega) (by omega) (by decide) (by decide) (by omega)
        have eq : rateAt tab (u+1) 10 = rateAt tab u 1 := by
          unfold rateAt; rw [show (6-(u+1))*9+10-1=(6-u)*9+1-1 by omega]
        rw [eq] at hnew
        exact decade_start hnew
    · obtain ⟨y,rfl⟩ : ∃ y,x=y+1 := ⟨x-1,by omega⟩
      let p := (6-u)*9+(y-1)
      have step := bands_read (p:=p) ok.2 (by omega) (by dsimp [p]; omega)
      rw [show 6-p/9=u by dsimp [p]; omega, show p%9+1=y by dsimp [p]; omega] at step
      obtain ⟨req,w,pk,hstep⟩ := step
      exact band_sound L hu (by omega) (by omega)
        (ih u y hu h6 (by omega) (by omega) (by omega)) hstep

theorem rate_cut {r : ℕ} (L : Layer n K a b g mo par S)
    (ok : profileOK a b g mo par tab code = true)
    (hj : 2 ≤ j) (hj6 : j ≤ 6) (hz : 1 ≤ z) (hz10 : z ≤ 10)
    (cond : (a+1)*10^(j-1) ≤ z*(g*r)) :
    81000*(∑ q ∈ S with g*r ≤ q,digitProd (n/q)) ≤ rateAt tab j z * 9^K := by
  apply le_trans _ (profile_cell L ok hj hj6 hz hz10)
  apply Nat.mul_le_mul_left
  apply sum_le_sum_of_subset
  intro q hq
  obtain ⟨mem,gq⟩ := mem_filter.mp hq
  have aux := cond.trans (Nat.mul_le_mul_left z gq)
  suffices ht : n/q*10^j*q < z*10^K*q from mem_filter.mpr ⟨mem,Nat.lt_of_mul_lt_mul_right ht⟩
  calc
    n/q*10^j*q = n*10^j := by rw [Nat.mul_right_comm,Nat.div_mul_cancel (L.dvd q mem)]
    _ < (a+1)*10^(K-1)*10^j := Nat.mul_lt_mul_of_pos_right L.hi (by positivity)
    _ = (a+1)*10^(j-1)*10^K := by
      rw [Nat.mul_assoc,Nat.mul_assoc (a+1) (10^(j-1)),←pow_add,←pow_add,show K-1+j=j-1+K by have := L.kl; omega]
    _ ≤ z*q*10^K := Nat.mul_le_mul_right _ aux
    _ = z*10^K*q := by ring
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2200000 in
section

def row (n g : ℕ) := n.divisors.filter (fun q => g∣q ∧ Nat.Coprime (q/g) 10)
def unitSum (n : ℕ) := ∑ q ∈ n.divisors with Nat.Coprime q 10, digitProd (n/q)

def groups (s : ℕ) : List ℕ :=
  if s=1 ∨ s=5 then [1] else if s=2 then [1,2] else if s=4 then [1,2,4] else [1,2,4,8]
def shape (s n : ℕ) : Prop :=
  if s=5 then 5∣n ∧ ¬2∣n else s∣n ∧ ¬5∣n ∧ (s=16 ∨ ¬(s*2)∣n)
def legal (s : ℕ) : Prop := s=1 ∨ s=2 ∨ s=4 ∨ s=8 ∨ s=16 ∨ s=5
def zone (y : ℕ) : Prop := y=2 ∨ y=4 ∨ y=5 ∨ y=7 ∨ y=9 ∨ y=10
def scale (s : ℕ) := if s=5 then 1 else if s=16 then 8 else s
def rowMode (s g : ℕ) := if s=5 then 5 else if s=16 then 4 else Nat.log 2 (s/g)
def rowParam (s g : ℕ) := if s=5 then 1 else if s=16 then Nat.log 2 (16/g) else 0

theorem unit_iff (r : ℕ) : Nat.Coprime r 10 ↔ ¬2∣r ∧ ¬5∣r := by
  rw [show 10=2*5 by decide,Nat.coprime_mul_iff_right,@Nat.coprime_comm r 2,@Nat.coprime_comm r 5,
    Nat.prime_two.coprime_iff_not_dvd,(by decide : Nat.Prime 5).coprime_iff_not_dvd]

variable {n K s g r m y : ℕ}
theorem sh_dvd (h : shape s n) : s ∣ n := by
  unfold shape at h
  split at h
  · subst s; exact h.1
  · exact h.1

theorem factors (h : legal s) (hg : g∈groups s) :
    1 ≤ s ∧ s∣10^4 ∧ 1 ≤ g ∧ g∣scale s ∧ scale s∣s := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [groups] at hg <;>
    repeat' first | (rcases hg with rfl|hg) | decide

theorem row_dvd {q : ℕ} (h : q∈row n g) : q∣n := Nat.dvd_of_mem_divisors (mem_filter.mp h).1
theorem row_mult {q : ℕ} (h : q∈row n g) : g∣q := (mem_filter.mp h).2.1
theorem row_unit {q : ℕ} (h : q∈row n g) : Nat.Coprime (q/g) 10 := (mem_filter.mp h).2.2

theorem row_value (hn : 0 < n) (hg : g ∣ n) : (∑ q ∈ row n g, digitProd (n/q)) = unitSum (n/g) := by
  have gp := Nat.pos_of_dvd_of_pos hg hn
  have p := Nat.div_pos (Nat.le_of_dvd hn hg) gp
  unfold unitSum
  apply sum_bij' (fun q _ => q/g) (fun r _ => g*r)
  · intro q hq
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hg).mpr ?_,p.ne'⟩,row_unit hq⟩
    rw [Nat.mul_div_cancel' (row_mult hq)]; exact row_dvd hq
  · intro r hr
    have d := Nat.dvd_of_mem_divisors (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hg).mp d,hn.ne'⟩,
      dvd_mul_right g r,by rw [Nat.mul_div_cancel_left _ gp]; exact (mem_filter.mp hr).2⟩
  · intro q hq; exact Nat.mul_div_cancel' (row_mult hq)
  · intro r _; exact Nat.mul_div_cancel_left _ gp
  · intro q hq; rw [Nat.div_div_eq_div_mul,Nat.mul_div_cancel' (row_mult hq)]

theorem preserve {q p : ℕ} (hq : q∈row n g) (hp : p ∣ 10^6) :
    p∣n/q ↔ p∣n/g := by
  have co := ((row_unit hq).pow_right 6).coprime_dvd_right hp
  have e : n/g = (q/g)*(n/q) := by
    rw [Nat.mul_comm (q/g),←Nat.mul_div_assoc _ (row_mult hq),Nat.div_mul_cancel (row_dvd hq)]
  rw [e,co.symm.dvd_mul_left]

theorem pow_uniform {p r param : ℕ} (hp : Nat.Prime p)
    (hp10 : p∣10) (hr10 : r∣10) (hn : 0 < n) (hg : g∣n)
    (h1 : p^param ∣ n/g) (h2 : ¬r∣n/g) :
    ∃ k, param ≤ k ∧ ∀ q∈row n g, p^k∣n/q ∧ ¬p^(k+1)∣n/q ∧ ¬r∣n/q := by
  have nz := (Nat.div_pos (Nat.le_of_dvd hn hg) (Nat.pos_of_dvd_of_pos hg hn)).ne'
  obtain ⟨k,u,hpu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz p hp.ne_one
  have copu := hp.coprime_iff_not_dvd.mpr hpu
  rw [eq,(copu.pow_left param).dvd_mul_right,Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h1
  refine ⟨k,h1,fun q hq => ?_⟩
  have co := ((row_unit hq).coprime_dvd_right hp10).symm
  have e : n/g = (q/g)*(n/q) := by
    rw [Nat.mul_comm (q/g),←Nat.mul_div_assoc _ (row_mult hq),Nat.div_mul_cancel (row_dvd hq)]
  have hqk (j : ℕ) : p^j∣n/q ↔ j≤k := by
    rw [←(co.pow_left j).dvd_mul_left,←e,eq,(copu.pow_left j).dvd_mul_right,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  exact ⟨(hqk k).mpr le_rfl,fun h => by have := (hqk (k+1)).mp h; omega,
    fun h => h2 ((preserve hq (hr10.trans (by decide))).mp h)⟩
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 3000000 in
section
variable {s g n y K : ℕ}

theorem row_filter (ls : legal s) (sh : shape s n) (hg : g∈groups s) (hn : 0 < n) :
    SliceModeOk n (row n g) (rowMode s g) (rowParam s g) := by
  have d := factors ls hg
  have dn := d.2.2.2.1.trans (d.2.2.2.2.trans (sh_dvd sh))
  have f2 (q : ℕ) (hq : q∈row n g) : 2∣n/q ↔ 2∣n/g := preserve hq (by decide)
  have f4 (q : ℕ) (hq : q∈row n g) : 4∣n/q ↔ 4∣n/g := preserve hq (by decide)
  have f5 (q : ℕ) (hq : q∈row n g) : 5∣n/q ↔ 5∣n/g := preserve hq (by decide)
  have f8 (q : ℕ) (hq : q∈row n g) : 8∣n/q ↔ 8∣n/g := preserve hq (by decide)
  have f16 (q : ℕ) (hq : q∈row n g) : 16∣n/q ↔ 16∣n/g := preserve hq (by decide)
  have M0 (h2 : ¬2∣n/g) (h5 : ¬5∣n/g) : SliceModeOk n (row n g) 0 0 :=
    fun q hq => (unit_iff _).mpr ⟨mt (f2 q hq).mp h2,mt (f5 q hq).mp h5⟩
  have M1 (h2 : 2∣n/g) (h4 : ¬4∣n/g) (h5 : ¬5∣n/g) : SliceModeOk n (row n g) 1 0 :=
    fun q hq => ⟨(f2 q hq).mpr h2,mt (f4 q hq).mp h4,mt (f5 q hq).mp h5⟩
  have M2 (h4 : 4∣n/g) (h8 : ¬8∣n/g) (h5 : ¬5∣n/g) : SliceModeOk n (row n g) 2 0 :=
    fun q hq => ⟨(f4 q hq).mpr h4,mt (f8 q hq).mp h8,mt (f5 q hq).mp h5⟩
  have M3 (h8 : 8∣n/g) (h16 : ¬16∣n/g) (h5 : ¬5∣n/g) : SliceModeOk n (row n g) 3 0 :=
    fun q hq => ⟨(f8 q hq).mpr h8,mt (f16 q hq).mp h16,mt (f5 q hq).mp h5⟩
  have M4 (t : ℕ) (h1 : 2^t∣n/g) (h5 : ¬5∣n/g) : SliceModeOk n (row n g) 4 t :=
    pow_uniform Nat.prime_two (by decide) (by decide) hn dn h1 h5
  have M5 (h1 : 5∣n/g) (h2 : ¬2∣n/g) : SliceModeOk n (row n g) 5 1 :=
    pow_uniform (by decide : Nat.Prime 5) (by decide) (by decide) hn dn (param:=1) h1 h2
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [shape] at sh <;> simp [groups] at hg <;>
    repeat' first | (rcases hg with rfl|hg) |
      (apply M0 <;> omega) | (apply M1 <;> omega) | (apply M2 <;> omega) | (apply M3 <;> omega) |
      (apply M4 4 <;> norm_num <;> omega) | (apply M4 3 <;> norm_num <;> omega) |
      (apply M4 2 <;> norm_num <;> omega) | (apply M4 1 <;> norm_num <;> omega) | (apply M5 <;> omega)

theorem row_layer (hk : 5 ≤ K) (hk' : K ≤ 15) (hn : 0 < n)
    (ls : legal s) (sh : shape s n) (mg : g∈groups s) (ly : zone y)
    (hi : n < y*10^(K-1)) :
    Layer n K (y-1) s g (rowMode s g) (rowParam s g) (row n g) := by
  have d := factors ls mg
  have yp : 2 ≤ y := by unfold zone at ly; omega
  have ds := sh_dvd sh
  refine ⟨hk,hk',hn,by omega,d.1,d.2.2.1,by rwa [Nat.sub_add_cancel (by omega)],
    fun _ h => row_dvd h,fun _ h => row_mult h,fun _ h => row_unit h,row_filter ls sh mg hn,?_⟩
  refine unit_count (g:=g) (m:=n/s) (Nat.mul_div_cancel' ds).symm
    (Nat.div_pos (Nat.le_of_dvd hn ds) d.1) (fun _ h => row_mult h)
    (fun _ h => row_unit h) (fun q hq => ?_)
  have cop := ((row_unit hq).pow_right 4).coprime_dvd_right d.2.1
  exact cop.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' ds]; exact
    (Nat.div_dvd_of_dvd (row_mult hq)).trans (row_dvd hq))
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 12000000 in
section

structure Verified (P : Prop) : Type where
  ok : P

def costs (s g y : ℕ) : ℕ := match s,g,y with
  | 1,1,2 => 0x12c950fe5c0d5460b15309282078d406449054e00491103f6e03a4303573030db02c9502882024390205a01cb6019e801868016e601562013c70120b0103c00eb800cc800b3f00a6e009a0008da0083800788006d30062f0056c004d10047e0042d003de0039d0035800311002d50028700287
  | 1,1,4 => 0x14cfb11ec20f5ac0d1b90b2e80993a084af073d20652905999053b104dff0484b041de03bda035d60305a02a7f025880232c0209e01e0101b520190c016b1013d10118600f9400ea700da600c9f00b9100a730096900848007530069000605005a000538004ce0045d003dc0036a002e8002e8
  | 1,1,5 => 0x15d0d12ed4105be0e1cb0c2fa0a94c094400828a073e1066e70607f059fb0527c04bb00454803f04038c00317902bc4028e4025fd022e20204a01dc801a62017040142b011ee010ce00fa900e7100d3600bd800a82009300081100730006be0064b005d100555004cc0042c003a60030900309
  | 1,1,7 => 0x17834149fb120e50fcf20de210c3f40ad7909a3e086f9077bb07066067d505fe8058370509a0490b0410203aa5034c20310302d6b02a64027620235101f6801c3d018ee015dd01463012fb0118500fdf00e4700cbf00af1009a500872007dc0074f006bc006160055a004c00040a0034000340
  | 1,1,9 => 0x1956f1673613e2011a2d0fb2c0e01b0c87e0b28009cd908b1d0817a0786b06f72065bb05d390548604abe0424203b69037fa034840310102d0202877023a701fd201ba7018c50172d01582013d8012470107f00e9c00cb300b1100998008f80085100791006cc005ea0052c0044f0036a0036a
  | 1,1,10 => 0x1a45c1762314d0d1291a109d40edba0d5f50bff70a8e70957008bcd0822d078a706fa60666f05ca00519d04852040ca03d0503962035a8030c702c04026590220a01d4701a5501893016b50153f013560117800f4000d8f00bb200a1c0096c008b0007d7006f30063700558004670037d0037d
  | 2,1,2 => 0x11b280f05d0ca530a90a08c83074bd061b8053740488603dd80390f0349a0305902c640270f0220501df701a25017c9015e10142f012b30112400f9200e6400cfe00b3e00a1b0095600892007da00741006a80060a0057f004d00045000402003b50036c0032f002f2002b30027a0023400234
  | 2,1,4 => 0x141271165c0f0520cf090b28209abc087b70781b065a205933053bc04c47044d003d42036110306502aab0259e0213b01ee501cd101a74018270161c013ec0114a00f5600d9d00cbf00bef00b0900a200091b0083e0073600664005b700544004f2004970043b003d40035c002f40028700287
  | 2,1,5 => 0x15187126bc100b20df690c2e20ab1c097a00873b07409066c705e64055dc04d0b044c103e02036610308202b220268d024370218c01f5401cfb01ab4017970146a011f500fe700efd00dfa00cee00bd200a8d00955008160072000651005f50058f00526004b600436003ac0032f002a5002a5
  | 2,1,7 => 0x17204147391212f0ffe60e35f0cb230b65309d25085850777506ddc063c9059b9051a1048cc04129039c1033e402e8502b49029050262a0236d01f9f01bf10190f0160b0133c01201010cb00f6a00e5700cda00b69009d3008a4007890070e00694006090056e004bd0042b0038c002d4002d4
  | 2,1,9 => 0x1853315a681345e113150f6610dd510c7750abc00937a0869d07b4806fc80665705d0b0538104b4a0427f03b18034f90325302f0e02bde02825023de01f5701c030183b015d501473012df0119f0102900e7d00cb800b4a009ce0087d007f200754006a3005eb0052e0047c003c0002f9002f9
  | 2,1,10 => 0x1938a168bf142b51216c104780ea740d4730b7a809f57092150865407b8a07219066a705d1d053c504a110419803a8d03707033930304402ba5027260224f01e9301a3e0177d015db0147a0132e0115f00f9b00db300c3c00a890090900865007b2006f00061800566004a7003d50030900309
  | 2,2,2 => 0x1197c0eb430c22d09e3a07f69065bb05130041c7037810302c02b09026780227901ef701bd7018fe015c7013360110a00ff700ee400dd400cd200bca00ab2009760086d0079400728006c000655005ca00541004d300457003ef003990036f003460031c002e4002bb0028e0025d0023400234
  | 2,2,4 => 0x12c950fe5c0d5460b15309282078d406449054e00491103f6e03a4303573030db02c9502882024390205a01cb6019e801868016e601562013c70120b0103c00eb800cc800b3f00a6e009a0008da0083800788006d30062f0056c004d10047e0042d003de0039d0035800311002d50028700287
  | 2,2,5 => 0x1334f105160dc000b80d0993c07f8e06b0305b6004f7d0454c03fe203ae3035e70310402cf102869023e501fc701c8d01adc0192d017670157a01364011a900fd600dad00c6a00b8300aa5009f4009320085f0078b006d4005fa00554004f8004a000437003ea0039800345002fd002a5002a5
  | 2,2,7 => 0x14269114300eb1a0c7270a85608ea807a1d0698c05c94051bb04bd3046210406d03b8a035e0030b702bec026a40227b0206401e4101bff01975016ef014ea012550104400ea300dd100cfa00c1700b1700a11008f4007f1006c00061c005ae00548004ef0048a00423003b30034c002d4002d4
  | 2,2,9 => 0x152881244f0fb390d7460b87509ec7089d6078200697705dd905771050ed04b39044cc03ec80384e0329302c430274c024d70224401f5701c8e01a3f0179501491012170102500f2f00e2c00d0600bea00ab6009ab0087b0077b006b800647005e00056c004fc00483003fd00386002f9002f9
  | 2,2,10 => 0x15d0d12ed4105be0e1cb0c2fa0a94c094400828a073e1066e70607f059fb0527c04bb00454803f04038c00317902bc4028e4025fd022e20204a01dc801a62017040142b011ee010ce00fa900e7100d3600bd800a82009300081100730006be0064b005d100555004cc0042c003a60030900309
  | 4,1,2 => 0x1673a12ffb0fee00d3e80af1309062077d4065690574c04bc80431903b61034a002d89026b70219901dc0019df016e9015190137d011e70100600e3300ca700b2c009ca008a5008100077c006d900651005c30052c004ac00423003b0003750033b002fc002c60028f0025400222001eb001eb
  | 4,1,4 => 0x180fa149bb118a00eda80c8d30aa220919407c6906ae305f5d054bb04b47041ba03a0d033a702e4502874023c10205901d8701ac3018b401677014370120700fe700e0000c5700b8c00ac6009ea0090c008170074600670005b600510004c1004730041c003c400364002f20029e0023400234
  | 4,1,5 => 0x190ae1596f128540fd5c0d8870b9d609ff4088fc071f50666205bc0052b6049c10421403bae0347102d98027d0024450216001f1301cb001a16017830151e012640101900e3600d5700c5b00b6900a5a00950008600074e00668005ab00553004f10049200426003aa0033d002d10024d0024d
  | 4,1,7 => 0x1a58c16e4d13d321123a0ed650cdf40b1bb097720806b073d206b0f060d3057de05031047d003fa10369c02f7f02ae60280902509021fa01ee401c05018e00164c01373011240100300edc00d9300c8d00b6600a31008cd007b0006c900657005e300561004cb00420003a70031b0027600276
  | 4,1,9 => 0x1b962182231510812610101010df6b0c0cb0a68208f7b0817a075f606bba062c5059f305061046df03eda036c70314702dcd02a43026af0235b01fe701c190190d0157001358012080109000f6e00e1d00cc700b4b00a19008b1007930070f0067b005d80052700487003f1003440029700297
  | 4,1,10 => 0x1cd6a1962b1651013a181145d0f2c70d4270b19c09a8a08b1007f8c0755006c5b061800575504c110435303ac5034d2030f602d2b02970025e70221501e8501b0201745014f10136401218010e300f7e00e0a00c5c00afc0096e008280078c006e00062800559004c70041f00356002a5002a5
  | 4,2,2 => 0x105c20daf70b4ed093a40771d05f5704c5203e0e0348b02dc1028ff024c50211201dd201aee0184b014bb012070108d00f3e00e0b00cfe00bb800aa80099e008a6007b3006ea0068400621005c10053b004b900451003e6003870033800310002e8002c10028c002660023d00212001eb001eb
  | 4,2,4 => 0x11b280f05d0ca530a90a08c83074bd061b8053740488603dd80390f0349a0305902c640270f0220501df701a25017c9015e10142f012b30112400f9200e6400cfe00b3e00a1b0095600892007da00741006a80060a0057f004d00045000402003b50036c0032f002f2002b30027a0023400234
  | 4,2,5 => 0x123e50f91a0d3100b1c70954007d7a06a7505bfb050fa045290402503b85036e80309d02b48025870214601d5c01a730188a016d80151d01373011a60100300e5000c4100b2300a4700975008cd0082800777006ae0060300534004b50045f0040c003b80037700331002e20029e0024d0024d
  | 4,2,7 => 0x137d210d070e6fd0c5b40a92d0916707e6206f0b05e11051d204c5b0471503fbe039580326f02d070274e0229801ebc01ccd01ab9018c20169a014a4012c00104f00e7300cf000c2e00b6200a9c009c8008dc007e5006ef005f30055b004f5004a40045600402003a40033a002d90027600276
  | 4,2,9 => 0x1488811dbd0f7b30d66a0b9e30a21d08eba07e5506b2305e60058710500e04897041090396e0333b02d70027dc02325020cf01e8601c0201a00017d70154f0127c0104e00e7500d8d00caa00bb300abd009990089b0077f006a4005eb0058f00536004d4004730040000381003110029700297
  | 4,2,10 => 0x15187126bc100b20df690c2e20ab1c097a00873b07409066c705e64055dc04d0b044c103e02036610308202b220268d024370218c01f5401cfb01ab4017970146a011f500fe700efd00dfa00cee00bd200a8d00955008160072000651005f50058f00526004b600436003ac0032f002a5002a5
  | 4,4,2 => 0x10faa0e1710b85b094680759705be90475e037f502daf027c7022a401e1301a14016a7013cc0116400f4100d1c00ba900af200a3800962008a0007e90073600682005e70056500511004c6004860043b003f20039000349002f7002c4002a80028e00275002580023b0021f00203001eb001eb
  | 4,4,4 => 0x1197c0eb430c22d09e3a07f69065bb05130041c7037810302c02b09026780227901ef701bd7018fe015c7013360110a00ff700ee400dd400cd200bca00ab2009760086d0079400728006c000655005ca00541004d300457003ef003990036f003460031c002e4002bb0028e0025d0023400234
  | 4,4,5 => 0x11d210eee80c5d20a1df0830e06960054d50456c03ae60339102e6e029dd025c50220501ebd01b7b018440158a0133801203010df00fb400e9100d6500c1700ada009ac008a600830007bd0071a0067e005dd00559004cf00458003f1003c3003950035400316002e7002b20027c0024d0024d
  | 4,4,7 => 0x126b30f87a0cf640ab7108ca0072f205e6704efe043c003b8d0366a031bc02d5d0296d0255a0211101d7501a46017a401647014f001390012260108b00ed600d6f00bb600a68009d70091d00862007b60071400668005b400507004830044a00400003b60037800338002f3002bb0027600276
  | 4,4,9 => 0x12e8f100560d7400b34d0947c07ace06643056da04b0b0416803c25037260328e02e4802a35025ec021c801dfd01b1c01989017f70165501493012ac010dc00f3e00d3900bcd00af200a1e0094100891007d10071200670005a500504004ad0045900402003bd0037200327002e70029700297
  | 4,4,10 => 0x1334f105160dc000b80d0993c07f8e06b0305b6004f7d0454c03fe203ae3035e70310402cf102869023e501fc701c8d01adc0192d017670157a01364011a900fd600dad00c6a00b8300aa5009f4009320085f0078b006d4005fa00554004f8004a000437003ea0039800345002fd002a5002a5
  | 8,1,2 => 0x1d40518c0014bfc113f80e3f50bbf209bf0083ee06d4c05e49052f8048e80401a036dc02df7026da01f4e01a95018410159101378011a200fb500df900c7800af10097b00894007f300756006bf0060c0055d004b500448003c2003520031e002e6002a900276002420020a001e0001ab001ab
  | 8,1,4 => 0x1fe341b62f1762b13e2710e240e6210c61f0a42c087a80784806a6b05e19051a6046fa03c160320602af1024fb0212701e4301bb101918016dd014b00122100ff900dac00c4f00b4a00a4b0094a0084f0075a006a5005d6005250049e004550040e003ba003690030c002a10024f001eb001eb
  | 8,1,5 => 0x2214d1d94819944161401313d1093a0dbf60b2610945c083f70761a067e005b6d04f7f042ec0372002fdd0296e025280224401f4d01cb401a300176101465011d100f3e00da400c7f00b5d00a4000928008640079100690005be0051c004c8004690040f003a700333002e00027b0020100201
  | 8,1,7 => 0x245681fd631bd5f1855b1555811cc30ef7f0c5ea0a7e50953f0853e07704067c5058ae04a9f04094037d7030f702b3d027e7024eb021f601e9701b0401826014cb011c30102e00ed400d7f00c3700b4a00a470092b00802006f500625005ba0054c004d000444003a800339002b40022500225
  | 8,1,9 => 0x27846230411f03d1b8391745313bbe1044d0d44a0b6450a65d0965c084ef0735406353054d504aac04107038ae0314702de502a79026cd022e601e7c01ad001706013cb011bf0103800f2700e2800d1100bd400a6800942007eb006d80065a005cc00531004870040c0037e002d80024100241
  | 8,1,10 => 0x27e39236341f6301be2c17a46141b110a400da3d0bc2a0abc5099e008873076d8065f9059b804e2a0442703b4f033af02ff402c4a0283b023d501fbf01b8101783014be012a20114b0104800f2600dec00c9100afa009b40083e00760006cb0062b0057f004ca00444003a3002e80024d0024d
  | 8,2,2 => 0x14e97117580e63d0bb4509670077bf05f3104cc60407f037bc0319802c230275c0219201cbf018050142e0119d00fe400e9c00d7800c7900b4400a21008e0007e5006f100647005d90056d005020049d0042f003d40036e00317002d4002ad00287002630023b0021b001f7001ce001ab001ab
  | 8,2,4 => 0x1673a12ffb0fee00d3e80af1309062077d4065690574c04bc80431903b61034a002d89026b70219901dc0019df016e9015190137d011e70100600e3300ca700b2c009ca008a5008100077c006d900651005c30052c004ac00423003b0003750033b002fc002c60028f0025400222001eb001eb
  | 8,2,5 => 0x16d14135d5104ba0d9c20b4ed0963c07dae06ad005b8004ffc0474d03f95037500303902a45025270211e01c8d018fb0172b0155b013400111f00f7900db900c1400acb009c0009190087a007db0074100699005dd005380048700415003d30038d0034f00313002d200288002470020100201
  | 8,2,7 => 0x17b20143e1112c60e7ce0c2f90a44808bba077930660d05a88051d90486503ed8036a80304202b21025620214701e2801be601965016c3014c9012b10109d00e9f00ce500b7a00ad700a220096100898007b6006e50061d00558004ca0046f00428003de0038f00336002d0002810022500225
  | 8,2,9 => 0x18b7a1543b123200f8280d3530b4a209b7b0865006f49063be0591c04e32044cf03d22036bc030db02a8c025a10223901f6701c9f01a52017ee0158401349010dc00edf00d2f00c6400b8800a9e009b50089b007b8006ca006020055800508004b200456003fa0038c00312002b40024100241
  | 8,2,10 => 0x190ae1596f128540fd5c0d8870b9d609ff4088fc071f50666205bc0052b6049c10421403bae0347102d98027d0024450216001f1301cb001a16017830151e012640101900e3600d5700c5b00b6900a5a00950008600074e00668005ab00553004f10049200426003aa0033d002d10024d0024d
  | 8,4,2 => 0xfcbb0d1f00abe608a9d06e16056500434b0350702b840260d0214b01d110195e016320138d0115200f5700d2a00bb000ac1009ce008d2007e5007250064c005a500525004ae0046b0043700400003bc0037a0031f002dd0029600267002540023f002290020e001f3001da001c0001ab001ab
  | 8,4,4 => 0x105c20daf70b4ed093a40771d05f5704c5203e0e0348b02dc1028ff024c50211201dd201aee0184b014bb012070108d00f3e00e0b00cfe00bb800aa80099e008a6007b3006ea0068400621005c10053b004b900451003e6003870033800310002e8002c10028c002660023d00212001eb001eb
  | 8,4,5 => 0x10cab0e1e00bbd609a8d07e06066400533b044f703b39031c902d07028cd025030218b01e8101a4f01688013b201206010ac00f7900e1900cd300bb600a96009ae00896007b100742006d700644005b000530004c100448003da003800035400329002ee002b4002880025c0022d0020100201
  | 8,4,7 => 0x116c20ebf70c5ed0a4a40881d0705705d5204f0e044a603a9f035dd0318802d7c029d70249801fd901bcd017fc015ea01488012d60115a0100500ea500d3400bfa00a5900936008ae007fd00752006cb00642005b4005100046c003f9003c30037e0033b00305002cf00297002660022500225
  | 8,4,9 => 0x11df80f32d0cd230abda08f530778d064880564404b56040a803bc903729032e802d50027fb022f101ecc01aef018850169c014ea01364011d50102500ed900d5b00b8300a80009b8008f40082f00793006ef00649005b5004fb0047500425003d8003850034800307002c60028b0024100241
  | 8,4,10 => 0x123e50f91a0d3100b1c70954007d7a06a7505bfb050fa045290402503b85036e80309d02b48025870214601d5c01a730188a016d80151d01373011a60100300e5000c4100b2300a4700975008cd0082800777006ae0060300534004b50045f0040c003b80037700331002e20029e0024d0024d
  | 8,8,2 => 0x10a1c0dbe30b2cd08eda070090565b041d00326702821022fe01ddb0194a0154b011de00f0300cba00af90098c00869007cf00740006b200627005b300531004bc00446003ea003b9003880035500325002f7002c500290002610023d0022a0021700203001f0001de001ce001bd001ab001ab
  | 8,8,4 => 0x10faa0e1710b85b094680759705be90475e037f502daf027c7022a401e1301a14016a7013cc0116400f4100d1c00ba900af200a3800962008a0007e90073600682005e70056500511004c6004860043b003f20039000349002f7002c4002a80028e00275002580023b0021f00203001eb001eb
  | 8,8,5 => 0x111720e3390ba23096300775f05db104926039bd02f77029850246201fd101bd20186501586013060109400e6f00cd400c0300b4900a73009a4008e2008130073e00694005f90059a00551004fd004ad00456003e80039400339002fc002de002c1002a0002800025d0023d0021b0020100201
  | 8,8,7 => 0x116020e7c90beb309ac007bef0624104db603e4d0340702d8b02868023d701fd801c66019460166d013fb0119200f9800e8500d8200c8200b9900aa7009b50089d007ad006e90069600632005cd00560004de004790040a003ab0035e0033d00315002ed002c20029d002770024b0022500225
  | 8,8,9 => 0x11b0e0ecd50c3bf09fcc080fb0674d052c20435903913031be02c9b0280a024050206901d21019df016a801417011f2010cf00fab00e9b00d8b00c7200b46009ed008d9007fa0078b00719006a300611005800050a0048300416003bd003910036300335002fb002cf002a10026c0024100241
  | 8,8,10 => 0x11d210eee80c5d20a1df0830e06960054d50456c03ae60339102e6e029dd025c50220501ebd01b7b018440158a0133801203010df00fb400e9100d6500c1700ada009ac008a600830007bd0071a0067e005dd00559004cf00458003f1003c3003950035400316002e7002b20027c0024d0024d
  | 16,1,2 => 0x114850e9ba0c3b00a267085e006e1a05b1504cd1041e3037350326c02df7029eb026460219c01d580197f016b901465012e3011b80108300f4000dea00c6900b51009e2008dc0083b0079f0070800654005a4005210048a003fe00393003580031d002e10029a0025000202001c20017400174
  | 16,1,4 => 0x1368010bb50e5ab0c4620a7db0901507d1006d7405bee0506804af10442203d9a03734030ce02b6c0273a0228901ebf01cdf01ae3018d4016990146c012a30107b00e2b00cc700bc500ac600a08009460087e00789006b9005bf004fd0049a00435003c400352002f9002930021b001ab001ab
  | 16,1,5 => 0x146da11c0f0f6050d4bc0b8350a06f08cf307c8e0695c05dc90562104eab0473403f8703921031e402cd20270a022c40208a01e3d01bda01956016e101460011d200fba00e1f00d0900c3600b6d00a87009860085e00765006440059800524004a80042a003b50034a002cc00238001bf001bf
  | 16,1,7 => 0x1653f13a741146a0f3210d69a0be5e0a98e090600795906cc00645905bd1052dc04b2f042ce03cab0367602f96029e002703024070211201e7001b4f0187101511012aa0107d00f8800e8500d7300c3d00ae4009c7008760077400689005f10056f004fc0047b003ea003430027d001de001de
  | 16,1,9 => 0x1763014b651255b104120e75e0ce4e0b87209e29087220792106f880654c05c570538504ac8043d703c69035e10309902d37029cb027440243a020d201d2e019400163a0137c012580112000fbd00e3c00ce800b7a009de0089c00776006fe0067a005e6005460048b003b7002c0001f6001f6
  | 16,1,10 => 0x183fe1593313329111e00f4ec0dae80c4e70a81c0910a081900760c06bd0062db058000505d048b903ffb03967033f00303502d0602a4902689022f701eb501bd20186d015700141e012b30112400f7100e1300c6e00aad009400080400775006dc006370057f004b7003cb002de0020100201
  | 16,2,2 => 0x104960d9cb0b3c109278075f105e2b04b2603ce20335f02c95027d30239901fe601ca6019c20171f013ec0115b00fa200e5a00d3600c3700b02009e50090b008100072b00667005fc005930053a004ce00467003ec0037f0031d002c60029c00273002460021b001f2001c20019d0017400174
  | 16,2,4 => 0x116ef0ec240c61a0a4d10884a0708405d7f04f3b0444d0399f034d60306102c200282b0238101f3d01b640189e0164a0147a012de011770103400ede00d5d00bde00a6f0094b008aa0080e00777006c0006050056f004d800449003d500396003580031c002d40028a0023a001fa001ab001ab
  | 16,2,5 => 0x11ee30f4180ce0e0acc50903e0787806573056f904bf80407403b70036d00323302c9b027bd0229f01e9601b39018ac016dc0157d014090128b010e500f3400dc900c1e00ac000a11009650089c007cd006ec0064200582004d90044b00406003c20037300321002c70026d0021e001bf001bf
  | 16,2,7 => 0x1328a107bf0e1b50c06c0a3e508c1f0791a069c3058c904d44047cd042f103c6b036930302d02b0c0256e0215501e1f01c6d01abf018ea016f0014ea012b5010c300e7e00cda00c0d00b1900a1c0095a00887007a9006af005ca0051a004c900469004050039900320002c30025b001de001de
  | 16,2,9 => 0x141c4116f90f0ef0cfa60b31f09b59087f6077910645f058d40535d04be80451703d89037230314202b390264e022810209701e7f01c33019e30177a014f1012bb0100800e8d00d7b00c5b00b6b00a7e0098b0087f007a100691005ba0054e004db00465003e80036b002fb0027a001f6001f6
  | 16,2,10 => 0x1497f11eb40f8aa0d7610bada0a31408f9807f3306c010606e058c605150049d90422c03bc60348902f77029af025690232f020e201e7f01bfb01947016c6014380114100f9300e6b00d5600c7200b7500a680093c0083a0070f00619005a40051f004a00040e0039d0031e002870020100201
  | 16,4,2 => 0xfc800d1b50abab08a6206ddb0561504310034cc02b49025d20211001cd601923015f7013520111700f1c00cfa00bb000ad600a010092c008510079b006cd006210057b004ee004ae0046b00425003cb0037300322002d5002930025c00243002280020c001e8001cc001ac0018e0017400174
  | 16,4,4 => 0x1060c0db410b537093ee0776705fa104c9c03e58034d502e0b029490250f0215c01e1c01b380189501562012d10111800fd000eac00dad00c7800b5b00a8100986008560076a006e500661005e60056d004ff00481003fe0038600329002f4002c00028f0025f0023400202001da001ab001ab
  | 16,4,5 => 0x10d7a0e2af0bca509b5c07ed50670f0540a045c603c080329802dd60299c025d20225a01f5001b1e01757014a60129d011550103100ee300da300c6300b5400a23008f70082b007970070a0067f0060100584004f000478003e7003780033e00306002c7002950026300229001f9001bf001bf
  | 16,4,7 => 0x116a70ebdc0c5d20a489088020703c05d3704ef30448b03a84035c20316d02d61029bc0247d0203901c62018c30161d014cd01331011bc0103c00efe00da100bfc00a9100988008f500854007c20072800678005bb005160046800400003b90036d00334002f7002b10026600225001de001de
  | 16,4,9 => 0x11f780f4ad0cea30ad5a090d30790d06608057c404cd60422803d49038a90346802ed00297b024710208201c780193b0176b015c10140a012ba0113700f7a00d8900bf500ab0009fa00953008a7007ea0070f0065c00598004ef0046f0041a003d8003950034b002f50029e00250001f6001f6
  | 16,4,10 => 0x1234d0f8820d2780b12f094a807ce2069dd05b6305062044de03fda03b3a0369d0305202b74026560224d01e8001b5a0198a017c401650014d20132c0111500ed000d1200b9f00ae900a39009610088f007a9006d6005f100542004b00046900424003d00037d00323002bc002620020100201
  | 16,8,2 => 0xf7b40cce90a6df085960690f0514903e44030000267d021bb01cf9018bf0150c011e000f3b00d1e00b7e00a2c008db0084c007c80074400690005f80055b004c300450003f0003b00037d0034d0031f002ec002ab002740023900212001fd001ea001d7001c4001b00019c001860017400174
  | 16,8,4 => 0xfe4f0d3840ad7a08c3106faa057e4044df0369b02d18027a1022df01ea501af2017c601521012e6010eb00ec900d0000c1100b1e00a490096900882007a2006bb0060b0056700525004e00049400438003dd003860032b002e6002a50028b00270002520022c0020e001eb001c7001ab001ab
  | 16,8,5 => 0x101590d68e0b08408f3b072b405aee047e9039a50302202aa1025df021a501df201ac60181d015cd012d30104e00e6c00d7900c8600b8100a870098d0088f007d5007050063b005ed0059c00530004ca00459003f80038c0033a002eb002cc002ac0028100258002320020a001df001bf001bf
  | 16,8,7 => 0x106480db7d0b5730942a077a305fdd04cd803e940351102f1002a4e026140226101f3001c4c019a901676013950119c0108b00f6100e2b00cfe00bc200a850099b008790078800723006a80062d005a100529004ad0042a003b8003590033100300002d00029d0026d0023b0020c001de001de
  | 16,8,9 => 0x10dc70e2fc0bcf209ba907f220675c054570461303c90033a402ee202aa8026ef023970208d01c96019630161b01407012b80115500ff700e9800d3400c2d00b0e009b2008930080100776006de00656005cc0053b004a30041b003ab003720033b002ff002ca002930025a0022d001f6001f6
  | 16,8,10 => 0x1112f0e6640c05a09f110828a06ac4057bf0497b03fbd0364d0318b02d51029870260f0230501ed301b0c0179301551013f10127b0110d00f9300e1100cfb00bbc00a3c0092300889007f60073a006aa0061200578004fb00465003e9003ac0037100321002e8002ac0026f0023e0020100201
  | 5,1,2 => 0x978808400072a3063720566c04b92042e303c600355102e1102afa028190255a0223901ec701b3d018b0015cf013920125e011360100600eac00d3b00c1a00ac800986008a00081200776006fe00673005dd00540004b700424003af0037700339002fb002c4002890024b00215001d5001d5
  | 5,1,4 => 0xb6300a2a80914b0821a0751406a3a0618b0577704bd80440503fb303b88036b60317402c57028c50247c020c801da401ba0019a10181e0167f0147d012760103700e3c00ca800bdb00b0c00a250093f008380076d00687005c00051a004c9004770041b003c10035a002f7002940021b0021b
  | 5,1,5 => 0xc89f0b5170a3ba094890878307ca9070150631f0554404c8e047dd0425b03c7f036a80326a02d760289f024810211801edb01d3501b770192e017010149b0129e0104700e7200d8900c8600b8500a660098100890007770068a005c50056a005030049e0042c003a900341002c70023400234
  | 5,1,7 => 0xe49b0d1130bfb60b0850a37f093da0866a078560691005dc00578e0508d049be044a603ee803931032a702d050285e026390240f0216501ebf01bed018cd01612013150113f0100900ed300d8b00c7600b5400a1300901007d5006cc00652005d70054d004af0042a003a0002f90025b0025b
  | 5,1,9 => 0xfe8c0eb040d9a70ca760b7ee0a7c1096790850b075c506bd3063de05c17056260504d049bd0430603bc50349502ee402c5b0294f026450231601f8b01ca50194a0160c013d20126e0112b00fec00eaa00d4600bb100a60008de007c70073a0069c005e90053f004a3003f3003230027a0027a
  | 5,1,10 => 0x10bc80f8400e6e30d7b20c5020b4370a2d108e0907ebc0734f06a8e063c405dd30566704f4c046e30409e038ba032ad02f4102c00028c50253b0216201e1501a7d0176601506013ad012590110900fa300e1f00c5d00af50094c00844007a2006f10062a00591004ea00427003420028700287
  | _,_,_ => 0
def parts (s g y : ℕ) : ℕ := match s,g,y with
  | 1,1,2 => 0x49024104090390240c4090290240840901902404489009224124890412240e4890312240a4890212244e42120a87493449724a92952688db1937c9b649dac934892b4f266131c93b45261930497a4bc216cec9704b525a12cc96443598a0364e8a144ae7513489744a945085b93488242d21442631a37d1b655a2131651a455020f13d1988c72a310988a94149ea4f084cbb49c24d52669322172c591ca7690b45a3ad1a68bb45532842e89c43bc6d5f6ada67bb2d5268b73da98d4768f715b7edbc20f8edb70db46d9b6c885e3188789e3431974ec65e32ae14213a0f
  | 1,1,4 => 0x124090410240e4090310240a409021024065090112242640d2451074124890412240e4890312247643420a8c485842820e89c9484a124f92953a49b24a925084a93446a22883b63270937c9ba4db256d649a84d126810969e4cc264131c98c42da2a036768b42991077628ac45410774e8a4450a27ca3c42dcea46d22a91421304da1ad0a20f38d2c295f4aea56d25cd94aa25452a042667a53129094621331591cbb65a24c883cb169634a083d276923485a3e99e217475b36d956ca109b2718d8c5107cc6ddf6edb67cb2dd46e8b74084e4f6e63721b8c42722c43c771346d9107c6312c894107c4f1a48d0c67dc3c42f4ec66e32b194213a0f
  | 1,1,5 => 0x49024104090390240c409029024085090194240450909923891649d049224104890392248a43d20a8ec86a4151892b495449d53928894049e212a7493449924c125c92843549a23911650a212d8c9bc4db26d1096b24d326913449a042da7932098e4c6212d1517a53c20eeed16a895d8a2b515452929410b74e8a2450227884b9d48d246523091748a10d826d0e685a62884ce34af256d2b44266ca54d2a295021333d29094620f31597a93c20f2ed96a933499109962d2d69526a084d276913481a3c4268eb669b2ed9421364e31d18b705109cc6ddc6cb965ba6dd26e8109c9edc86e3107c8b13d51e107c771356d9b6c884e31894b6a083e278d1468233c4274eb86e32f194213a0f
  | 1,1,7 => 0x49024104090390240c409029424085090194243a41420a84c91e48a20e8249120824493c88e4152290fc82a3b25b92cc93ab125592a493aa7251928093e49e216a7512841589a43d21441df1937c9bc4dd26e136c9b443daca0369e8c72a310778a8bf44aeed16e8b32991097628ab45494a084ba7491a48123e91e21707592841609b431a1441e71a57d2b895a21336591ccf663a51883cc565fa4f927a93c2172eda6ed334d9109a62d2b694a6a084d27691b48133ed1e217476228416c9c63231441f31b77dbb8dda21396621e4f8a3a91883e4589fb6f5b784271dc4de266db22138c63571a9714109d4f1a38d0387e33c42f4ec65e32ae14213a0f
  | 1,1,9 => 0x124090410240e4090312240a509021424064890e905882a13246922883a092449648a241527912482a4522010f083a3b25a12c883ab125612a083aa7250928093e49e216a7512c49528a10962690d4851077c688deca344aa041de7a32512bc546022f083bbb45a22c883bb145622a8a52528216e9d24292048fa47885c1d64b245522842609b635b1441eb1b239b2cd14a810799ed4968b515a80d3c20f4eda689b220f4c5a58d2a4d4a6a085d276d0b681b3ed9e21767622cd9420f64e31b18a20f98e21e598a8b74083e4f8a4b71db8c42722c50227841f1dc6d1c6441f58c6b235041f53c68633f19e213a76b2d21420fc0f
  | 1,1,10 => 0x49024104090390240c509029224085090194243a41724a84c92048c245922885a6322d1054b245220a93c89441522930497a49d5d92e096a4b3252ac495e4ad25592a085aa725192889424a024f10d53a89744ac4d22090c485a42885be346d1057b28d22a810779e8ca44af151828bd29e1097768b845aa2cca6442dd8a2bd15a8ab45410b74e923491248524091e21b07592e91420f04db20d8c6c5b62885d6366d1059b2cd24a810799ed4a68b515a82d3d4de109a76d3869ab4cd36442e98b4bda5ad2b69410ba4eda36d0b681b3c42ecec45db2841ec9b84a31f18d8c510bcc715a20b9662a4dd020f93db991476e3109c8b14189eb6f084e3b8dc46d6366e32217ac635f1ad8d5c6a085ea7713468a34119e217a76b2f21420fc0f
  | 2,1,2 => 0x49024104090390240c409029024084090190240448909903481441d049224104890392240c4890292246242c21410744e80d4ea0352688d4451076c64e126f93749b64ad8422269e80d832226768342591076628ac45410774e8a4450a27d14b9d44da255128425c9b435a1441e71a3851be8dd46da2b8b28d4468a34084c4f466232118c42622a50928093d49e10b976cb4499107962cac65410794ed24690b47d33c42e8eb46da2ad1421344e21b10a20f78dabed5b4ed109bb2d546a8a67b9ed4c6a4351884d868c58ee268db220f8c625912820f89e3431974ec66e32ae14213a0f
  | 2,1,4 => 0x49024104090390240c409029024084090194240488909a034124890412240e48922910087841d1d90dc86841d18a0354e80d4ea05492841d49a23d11a88b44510b612889aca14082b4f42420568a84041e1076768b745a2277628ac45522a084ba7451227883b9d64aa45083c13687b435a1698a21738d2c095e4ae256d2b44366cb34082ccf664251d28c42662b30197841e5db2dd9689322132c5a58d2a694109a4ed2268f107a3b1156ca107b2718f8c6c62dc1442f31b76dbb441f2cc54082e4f8a4371883e458a044f083e3b89bc4d1b6442718c4b225512821389e34519e20fa76a2b19420fa0f
  | 2,1,5 => 0x248120820481c812062048148120428480ca120228484d01a092448209124f22510548a44121e90740a8894222254e80d4ea25d12b13488243121690a216f8d0b4415aca1489a041da7a32912bc5460a2f4a78425dda2e116a8b3452ec515e8ad455a2a085ba7451a2891428a044f10d73a91b64aa45084c136883431a1698a21738d9b44166cb3492a041e67b32992cc5660b2f52784265db2e196a934499a4c886cb1697b4b5a56d2821749da46d21690347885d1d6cdc455b28426c9c64231918a21398e2b44172cc549ba041f27c52a22e458a0c4f5b784271dc4e226adb22138c635f1ad8d5c6a085ea78d1b88a34119e217a76a2f19420fa0f
  | 2,1,7 => 0x49024104090390240c409029424085090194243a41820a90742688d449224b245422810749e44b22410740c8895da0356280d53a07c93c41d4ea26112a89d89a43521890a212f8d0ba815aca3511a041de7a32d19089de2a30917e8bd452eed1728b745aa2cd164435d8a2b91548a945410b74ec9f48f10783ac9864aa45084c13686a631a1442671b3752b441e6cb3519a041e67b31d28c41e62b509a7ed3d6934eda72d3769ab4cd36443698b4b9a54d2969410ba4f09f4cf107a3b11888ab65084d938c6b83231442731c575bb441f2cc5522a041f27c51db8c41f22c50a27edbc2138ee26f135899a8c885e318d5c6a5c5042753d47dc3c41f4ed46232d194213a0f
  | 2,1,9 => 0x248120820481c81206244814a120428480d1121d40684d11ae322f116883a5922a914883a07444b1501a85444ac501aa7410127c93c4254ea26512c894212c4d22290e485a42885be346f236883bd946aa34913bcf466232518e8a5e2a30117c8bc212eed16c8b34591097628ac455a2a91528a821ae9d94091f48f10983ac9964b325084c136c8b639b16d8a21758d9bccda20f3659a295020f33da98d496a3a71885d456a034f9a784269db4d9a66d322134c5a58d2a694a6a085d27890367883d9d88cc45a228426c9c64631d18b70510bcc715e8ad107cb31516e8107c9f14c8a4b71db8c42f22c50227d13c2138ee36d1b38d9109d631ac8d546a5c5042f53d48233c41f4ed666b2d594213c0f
  | 2,1,10 => 0x920482081207204818a1205244810a120328487501a13446a24a1288444b3d01a86444a15112b1406a9d0428154ea26912e895452c4d22090f486242885be346fa36cab4425eca34912bcf466231d13bc5461a30517a8bc216eed1708b545a22cd164435d8a4bd25c92a49410b84eca1490247884c1d64d325d22cc9421704db20d8f6c6362885d6366fb36d2b44266cb549a2d4f6a6351da3d456a1b505a7a9bc2174eda70d3569a34cda6443698c23a4f1216d0367884d9d88d445db2d11421764ea1e638afc56dbb44272cc549ba041f27c53228edc621391628313d6de109c771b88dac6ce36442f58d43d4f5218d0467884e9dacd565e42d594217c0f
  | 2,2,2 => 0x9204820812072048188120520481081203204808812012448248120820481c812062448149120424480c9121d20b925526490246122c91442d71916882ad922910559e44a20ab149824bd24ecec9704b52599296624af25692ac95042d93928c9424a024f10b63a89744ae4d22090c4851098c68da20b1651a455020f13d19489622a30517a53c2130ed1708b5459a2986292f495a4a084ca7491a48123c4264eb45da2d136c83631b14426f1b56882dd96a9274083dcf6a5345b8ad4169ea6f084dbb6d9105c62da96cb89db46da06cf109c3b1978cba0f
  | 2,2,4 => 0x49024104090390240c4090290240840901902404489009224124890412240e4890312240a4890212244e42120a87493449724a92952688db1937c9b649dac934892b4f266131c93b45261930497a4bc216cec9704b525a12cc96443598a0364e8a144ae7513489744a945085b93488242d21442631a37d1b655a2131651a455020f13d1988c72a310988a94149ea4f084cbb49c24d52669322172c591ca7690b45a3ad1a68bb45532842e89c43bc6d5f6ada67bb2d5268b73da98d4768f715b7edbc20f8edb70db46d9b6c885e3188789e3431974ec65e32ae14213a0f
  | 2,2,5 => 0x248120820481c812062048148120420480ca120228484c816415049224104890392240c4890292246242920a89c84441e20e87493449824a10952688b2851076c64dc24ad649a64d124ed3c9904c620ed149804bd25e1096764b725a92d09664b221acc515252820ee9d14489e20ee74a3889944ba254a28435c9b42d31441e71a370ab655a2131651a68d12a810989e9484a310798a94049ea4f084cbb49ba4d126442658b2a525041e53b489a3c41e8ea671a32d1768aa65086d138c5b82883e636ae345bb2d536a8a74084dcf6a4351883dc56df365c76db76dab6d1b66db221b8c6252da820f89e34519e20fa7633519420fa0f
  | 2,2,7 => 0x124090410240e4090310240a409021024065090114242640c24a8249120824481c912062448ec8664151890ac82a27251928093c4254e926c93249624a925086a93446142883b6326f13709b4425ac935c9aa4d126810b69e4ca263931884b4526012fc97c4bd25e10d6768332591076628ab44ae9d1468a044f10973a91748aa45084c13686262883ce34af25712b44266ca55d2aa9514a810b99e94a4a3a51884cc54a024f92784265db2cd26441e58b2ad25492821329da46d2068f109a3ad174cab45084d138c6382883e636af3571ab4426ecb755ba2dd021393db94dc76e3109c8adc06df36f084e3b899a8c883e31895b6a083e278d1c68233c4274ec65dc2b194213a0f
  | 2,2,9 => 0x124090410240e4090310240a409021424064890114242648d2451074124890412240e4892290f082a3b21a10546242c21410744e4a124f92753a49824b925892a49421aa4d11a88a20ed8c9c24df26e936885b5926a13449a0425a7932c9924c726310b68a83c20aced1685332991097628ac45410774e8a144f947884b9d48c245d22c91548a10d826d0d6851079c69614afa5752b442e6ca5512a295021333d2969494a3a51885cc565e105976cb4499a4c884cb169634a083d27690b47d33c4268eb661b2cd9421364e31b18a20f98dbbeddd6ed109cb2dd46e8a94084e4f6e5b721b8c42722c4f082e3b89a36c883e3189644a083e278d0c67dc3c4274ec66232d194213a0f
  | 2,2,10 => 0x49024104090390240c409029024085090194240450909923891649d049224104890392248a43d20a8ec86a4151892b495449d53928894049e212a7493449924c125c92843549a23911650a212d8c9bc4db26d1096b24d326913449a042da7932098e4c6212d1517a53c20eeed16a895d8a2b515452929410b74e8a2450227884b9d48d246523091748a10d826d0e685a62884ce34af256d2b44266ca54d2a295021333d29094620f31597a93c20f2ed96a933499109962d2d69526a084d276913481a3c4268eb669b2ed9421364e31d18b705109cc6ddc6cb965ba6dd26e8109c9edc86e3107c8b13d51e107c771356d9b6c884e31894b6a083e278d1468233c4274eb86e32f194213a0f
  | 4,1,2 => 0x4a0241080903a0240c80902a0240880901a0240488900a224128090420240e8090320240a8090222254e80d4ea05502a93447a23511688a416c251135942820569e84840ad1508083c40eced16e8b444eec51588aa45420974ec0dceb05512881dc9b43da1ad0b68520b9c6c0e2cb14102c4f624231903c4566032f103cbb65bb2d193cb165632a995082653b489a3c81e8ec255a2881e89c43e21b10b6c520bbc708eecc34102dcf864351903dc58a044f103e3b89bc4d1b6482718c4b225512841389e34519e40fa76a2ae1440fa0f
  | 4,1,4 => 0x940482101207404819012054048110120344480911213446a250120840481d01206444a15112b1406a9d03e8154ea25512b13646f8d0bc815aca1550a281da7a32112bc545ea25776c0dd8b0374ec1f44f20773ac9564b04da1ed0d685b42905ce366f3259b2cd5668a54104ccf66432598acc065f32f104cbb65ab2c903cb1696b4a9a52d2841749e13ed1e40f475b3711788a209b2718f8c6c62dc1482f31c579bb6dda4139662ab1516cf93e29111722c4f622e3b89ac4c903e31896c4aa25312841789ea3ee1e40fa76a2b19440fa0f
  | 4,1,5 => 0x4a0241080903a0240c80902a0240888901a2240488909a235128090422250e8894322250a8894222254e82140aa7513489744aa29626c8df1a37d1b689deca34912bcf466231d13bc5606eed81bb1606e9d842c15ceb26992ec9565304e11ce366fb36d2b48266cb34992ccf666331d93cc5661b30597acbc4172eda70d35699b4c905d3184749e142d2068f209a3ad9b88ac47b2750f31c57e2b6dda4139662a4dd040f93e2991476e3209c8b14189eb6f104e3b89c44d5b6482718d43d4f5218cfc67904e9da8d545e32b194417a0f
  | 4,1,7 => 0x940482101207404819012054448111120344480911213445a255128894422250e8894322257680d58a0a902aa7411207d03a9d606c4d91690a40ef8d1c08dd46d2097b28d4469234104bcf606f1581bbb606ec5854c15d3b28993e91e413075930c9664ab25105c13845b42903ce367033759b48266cb3519a4cd041333d996cc966320998ad4269fb4f5a7882e9dc23a630aa694207a4f0a284fb47904d1d88c4459b2ad9441764ea1718a40f98e2c115d8ad209cb31548a9454104e4f8a5c52628c82722c50a27edbc4138ee26f135899b6c905e31a9546a103ea7a91547e33c8274ed662b2d214413c0f
  | 4,1,9 => 0x940482101207404819112054448111120344487501a134462255128894422250e88962a0357683340aac505681553a28d14089e412c7581b136463257c68de46e236904bd9606f3d81bc5606eed8668b240eec5856c15d3b28d940c9e41307592ec9664ab25105c13886362db14826b1b3799b8cda4133659aecd5669b34105ccf6a5351da8c826a2c23a770b3699207a630ab694b4a104d27891c48223c826cec45db2b11441364ea18e0b8c5209cc715e8ae456904e598aac54e2a082727c52a28edc641391628113e89ec4f105e3ba99b8c903eb1a95c6a103ea7a91d48233c8274ed65e42b594413c0f
  | 4,1,10 => 0x250120840481d012064448151120444480d1121d40684d11a88a40ea2511288444b3d01a86444aed06881558a0b105081d53a29114289f452c7581b13646b22903be3606f6581bcf606f1581bbb61a22c903bb165632a103c27652328593eca60eb46da2ad1441324e21b10a40f58d9c2cdf66eb36d95cd96aa3545aa0826a7b531a90d476a320ba8b08e9dc2d1a6481e98c2b215081e93c492242da088f20bb3b11b88ac45104d93a86c62e31482731c5862bf15d8adb76906e598a9374103e4f8a64521b8c82722c50628113d6de20bc775348d9207d6352ca94207d4f524a90c68233c82f4ed66eb2b594413c0f
  | 4,2,2 => 0x9204820812072048188120520481081203204808812012448248120820481c812062448149120424489c8424150ea0352688d84942610889a7a0360c88982a2266280d93a28512b9d44d225d12a8a5c9b238c68da20b1651a489627a33118e89e22a30517a8bc2130ed1708b544f0c591ca7650a48123c4264eb469a2ed154ca10ba2710ef1b56882dd96a9345b9ed4c6a3a47b8ad4169ea67b76db56cb8c621e27890c45c3b19420ba0f
  | 4,2,4 => 0x49024104090390240c409029024084090190240448909903481441d049224104890392240c4890292246242c21410744e80d4ea0352688d4451076c64e126f93749b64ad8422269e80d832226768342591076628ac45410774e8a4450a27d14b9d44da255128425c9b435a1441e71a3851be8dd46da2b8b28d4468a34084c4f466232118c42622a50928093d49e10b976cb4499107962cac65410794ed24690b47d33c42e8eb46da2ad1421344e21b10a20f78dabed5b4ed109bb2d546a8a67b9ed4c6a4351884d868c58ee268db220f8c625912820f89e3431974ec66e32ae14213a0f
  | 4,2,5 => 0x9204820812072048188120520481081203284808a1213207102c83a092448209120724491487a4150292246242d21510744e80d4ea0352688e445a276128898422269e80da2a0f497841d9da0d502b31456a2a913ba7451228113c425cea26912e894212e4da1cd0b4c51099c68de46da36884c5946b23491a042627a52128c41e62b2f527841e5db2d52669322132c595292820f29da44d2068f109a3ad1a68bb45084d138c7462dc1442731b5713b441eecb54da2dcf6e4371883e4589eb65c771356d9b6c884e31894b6a083e278d1468233c4274eb86e32f194213a0f
  | 4,2,7 => 0x9204820812072048188120520481081203284808a12134068249120824493c88e4150312247643721990746280d41a2253a81420aa4d11e88a20ed8d01b08444d3d08e4c620ed1507e8159da2dd166532212ec51568a944ee9d1468a044fa27885b9d64a105826d0c6851079c6c8e6ca55d2aa9514a810b99ecc74a310798acbf49ea4f084cbb65bb2cd26442658b4ada529a821349da46d2068f109a3b09420b44e31918a20f98dabed5b6ad109bb2dd56e8b74084e4f8a3b71883e4589fb6f083e3b89bc4cd46442718c4adb5512821389e3471a08cf109d3b51420ba0f
  | 4,2,9 => 0x49024104090390240c409029024085090192240450909a034124892c914482a0724491488043c20e8ec86843220e8c501aa7406a7502c81549a23511441d84a226b285126810769e84940ad151808bc20eeed1688b220eec51588a820ee9d1488a044fa27885b9d64b245522842609b435a1441e71a5812b895a2133659a295020f33d9929474a310998acc065e107976cb4499107962d2c69526a535042e93b491a40d1f68f10ba3b1166ca107b2718d8c5107c1318b2cc545ba041f27c525b8c41f22c50227841f1dc4d1b6441f18c4b225041f13c69234119e213a76a2d19420fa0f
  | 4,2,10 => 0x248120820481c812062048148120428480ca120228484d01a092448209124f22510548a44121e90740a8894222254e80d4ea25d12b13488243121690a216f8d0b4415aca1489a041da7a32912bc5460a2f4a78425dda2e116a8b3452ec515e8ad455a2a085ba7451a2891428a044f10d73a91b64aa45084c136883431a1698a21738d9b44166cb3492a041e67b32992cc5660b2f52784265db2e196a934499a4c886cb1697b4b5a56d2821749da46d21690347885d1d6cdc455b28426c9c64231918a21398e2b44172cc549ba041f27c52a22e458a0c4f5b784271dc4e226adb22138c635f1ad8d5c6a085ea78d1b88a34119e217a76a2f19420fa0f
  | 4,4,2 => 0x124090410240e4090310240a4090210240640901102402489049024104090390240c409029024084890192240448909923891649d449225104894392258a43d20aaec86a4155892b495449d93928894049e212c7511b93487242d23c6326e1257b288e27a2388a8bd28b0ed16a89618a2b4a568a821309d24491e20f27523491748a109926d8e6c5b67b12d8aecb43b9ed0ee2b4f537841eddb4d5a2db16d6b6a9b3e276d1367883e1d8c7a0f
  | 4,4,4 => 0x9204820812072048188120520481081203204808812012448248120820481c812062448149120424480c9121d20b925526490246122c91442d71916882ad922910559e44a20ab149824bd24ecec9704b52599296624af25692ac95042d93928c9424a024f10b63a89744ae4d22090c4851098c68da20b1651a455020f13d19489622a30517a53c2130ed1708b5459a2986292f495a4a084ca7491a48123c4264eb45da2d136c83631b14426f1b56882dd96a9274083dcf6a5345b8ad4169ea6f084dbb6d9105c62da96cb89db46da06cf109c3b1978cba0f
  | 4,4,5 => 0x248120820481c812062048148120420480c81202284804a120920482081207244818912052448109122720f10543a41824a10752688db1917082ad922990559e4cb26392768a4be24acec96c4b42591096624ac25492a084b2744f10573a89844a107726911486a42d21442e31a370ab441e2ca34d12c4f465a31ca8c42622a2f912c3b45b22d116442618a4b125292821329d93c4164eb461a2841e89b645b1ad8c6c510bbc6d5c4ed107bb2d5368b73da96d474e3109b8ad3e68b6edb6cdb46d9109c62dac6d4107c4f11e20b87633119420fa0f
  | 4,4,7 => 0x248120820481c812062048148120420480c81202284804a120920482091207244818912052448109122721010543a49924b125084a93446d8c8bc4da20ed649aa4d124ed3c9984c926310968a4c025f12f084b3b25b12cc9644259892b09544a8212c9d14051f24f10973a89944b225084b93488a43921690a21718d1bc8da20f1651aa8d12a810989e8cc464a31884c454a024f92784265da4d92669322132c525892a49410994eca048f10793ad1968b345084d136c8b639b16d8a21778dabcd5a20f765aaad514cf73da98d496a3109b8adc06de107c76db46cb8c5b56da820f89e3411974ec66632d194213a0f
  | 4,4,9 => 0x124090410240e4090310240a409021024064090114242640a20a8249120824481c912062448149123121410544e42120a87492e49524a10952688a20ad8c9be4dc24ed649ac4d326810969e4ca264131884b4526092f083b3b25c12d09664b2216cc5150415d3a284a3e51e212e7512e89528a109726d0a20b38d1be8dc2ad956885c5946b234d1a042627a3291908c621311528293c20f2ed270934499109962ca820b29da4299f4cf109a3ad1768aa65084d13885105bc6d5b4ed107bb2d566a9b54084dcf6a5352138c426e2b705b7841f1db6e1b68db36d910bc6312820b89e3431974ec65dc2ae14213a0f
  | 4,4,10 => 0x248120820481c812062048148120420480ca120228484c816415049224104890392240c4890292246242920a89c84441e20e87493449824a10952688b2851076c64dc24ad649a64d124ed3c9904c620ed149804bd25e1096764b725a92d09664b221acc515252820ee9d14489e20ee74a3889944ba254a28435c9b42d31441e71a370ab655a2131651a68d12a810989e9484a310798a94049ea4f084cbb49ba4d126442658b2a525041e53b489a3c41e8ea671a32d1768aa65086d138c5b82883e636ae345bb2d536a8a74084dcf6a4351883dc56df365c76db76dab6d1b66db221b8c6252da820f89e34519e20fa7633519420fa0f
  | 8,1,2 => 0x4b02410c0903b0240cc0902b02408c0901b02404c0900b22512c094430250ec094330250ac0942302506c094eb03626c8dc4b22710c89e7b0370cc89ddb03762c0dd3b07d82b9d64cb259928c2609c239c6cde64b3659aacd164f33d990c9662c0397700e58c0394f09f84b47612b09689c43e21710a61378e1bd096ecc34182dcf864425b8b13d88b8ee26b13260f8c625b12a894309c4f51f8cf307d3b5158cba0f
  | 8,1,4 => 0x12c090430240ec090330240ac0902302406c0901322526c0d44b02510c0943b0250cc0942b02508c0953b0363ac0d89b23192b89644f6581b87644f1581bbb619305762c2b60ae9d946ca064f07601c138464259c6ce066db279b2cd266830799f00e62c0397703260b2c615709693c27e12d1d88dc45e228c26c9d432314c1f31c5822b711f2cc54a2a0c1f27c52222e458a0c4f183e3b89ac4c983e31896c4aa25312861789ea3f5174ed46ea2f514613a0f
  | 8,1,5 => 0x12c090430240ec090330240ac0902302406c0901322526c0d44b02510c0943b0250cc0942b02508c0953b0363ac0d89b235914c1df1b03710c89e7b0378ac0dddb0d182bb161630a183ba7652328593eca60ec0382708d8453079c700e6cc0399f00e62c039770b4699307a630ac854307a4f0a4850c27e14d1d88dc456228c26c9d436a14c1f31c57e2b711f2cc5522a315061393e2991488a3309c8b14189e307c774b4899307c6352ca94307d4f524a90d47e33cc2f4ed46ea2b194613a0f
  | 8,1,7 => 0x258120860481d812066048158120460480d81202644a4d91b09604a2181287604a1981285604ac581b27606c7581b13647322d93b89644f6581bcf606f1587cc15ddb0d9864c1dd8b2b5954c9e13c0383b00e09c43a21711eb1c039b300e67c23a8b0be69e307a770b6859307a630ad855427a4f122890447e23cc2ecec46622b11461364ea1d50b8c5309cc715e8adc56984e598aac54a2a315061793e2991488a3309c8b4be89e307c77138a59c4c984e31a96d4aaa3ea7a91548233cc274ed666b2b214613c0f
  | 8,1,9 => 0x960482181207604819812056048118120360487581a93646c2581288604a1d81286604a1591331606c9d81b1d60ab05626c8f646b22d914c2df1b037b2c0de7b11d82bc561fb05776cb7659b27862cab654b2784f00e0ec255a28c1e49c43e21b10b88530bac700e6cc23a9f0c76a3307a8b0bf84b4ee16f0b3699309a630ab854c27a4f123890447e23cc2ecec45e22b11461364ea1918b8c5309cc715f8ae456984e598ab454a2a0c2727d31e28cc1f22d2fe27d13c6138eea6f5338d9309d6352ba94c6a184ea7a91d48233cc274ed65eb2b594613c0f
  | 8,1,10 => 0x258120860481d812066048158120460480d8121d606a4d91b09604a2181287604a1981285644cc581b27606c7582ac1589b23d91ac8b64530b7c6c0decb14182bcf62430578ac4061e307776cb765a32786300e13c0383b09568a30792710f886c42e214c2eb1c23ab30d060b53e190d476a3309a8b0c085e307a770b785a427a630ac85542a184d27891447983d9d88d445e228c26c9d63eb1b58b90530bdc715b8ad307cb34d060b93e99114660f916a8153c60faeea6f5348d9309d6352ca9554a184ea7a91468233cc274ed66ab2f594613c0f
  | 8,2,2 => 0x128090420240e8090320240a809022024068090120240288904a0241080903a0240c80902a0240880901a2253a80d49a23511481d84a22610889a7a0360c8899da0d102b3141620a103b27452228513e8a5ceb03726c8d6452078c6c0e2cb0389ec0e22b03876c34459207862cac65420794eca4650b27d94c9d68db45592882689c43621481ef1b56902dd96a9345b9ed4c6a3b51904dc58476ee268db240f8c625912840f89db4b11f88f87633719440fa0f
  | 8,2,4 => 0x4a0241080903a0240c80902a0240880901a0240488900a224128090420240e8090320240a8090222254e80d4ea05502a93447a23511688a416c251135942820569e84840ad1508083c40eced16e8b444eec51588aa45420974ec0dceb05512881dc9b43da1ad0b68520b9c6c0e2cb14102c4f624231903c4566032f103cbb65bb2d193cb165632a995082653b489a3c81e8ec255a2881e89c43e21b10b6c520bbc708eecc34102dcf864351903dc58a044f103e3b89bc4d1b6482718c4b225512841389e34519e40fa76a2ae1440fa0f
  | 8,2,5 => 0x128090420240e8090320240a809022024068890122242680d04a0241080903a0240c80902a2250888953a0353a81740aa4d81b6342d2056b285240ad3d094815a2a10507a81d9da2e116a8b3452ec581ba7606e7592ec9609b441a18d0a41338d8b48162cb34992ccf66532598acc165ea4f104cbb65c32d5966ca658b2bd956ca841329da46d21690347905d1d84bb455a2882689c64231918a41398e1b4816ecc349aa081ee7c52a22e458a0c4f5b788271dc4e226b1336d920bc6312d895c4a104e27a87a76a2f19440fa0f
  | 8,2,7 => 0x940482101207404819012054048110120344480911213446a250120840481d01206404815112b1406a9d03e8154ea26112a89d89b237c685d40ad650a885040ed3d08e815a2a30917e8bd452eed81bb1606e9d83e89e40ee75930c9564f04da1ad0c6852099c6cdd64b3659a8cd040f33d98e94640f315984cbf65eb29976cb965ab2cd96482e58b4ada54d2841349e13ed1e40f476230d966ca209b2718d8c6462904e636b0c36dab4826ecc5522a081f27c52db92dc641391628513f6de209c77137899b6c904e31895b6a625082713d47e33c81f4ed462a2ae14413a0f
  | 8,2,9 => 0x250120840481d012064048150120444480d1120244484d11a8940482101207444a1911285444ac501aa741020553a89944b225104b13646f8d0bc85a40ed651aa8d244ef3d1988c9463a2978ac0dddb03762c0dd3b08182b9d64cb25992882609b445a1cd0b68520b9c6cde66d2079b2cd14a820799eccc66320798acc065f32f104cbb65b32cd96482658c23a4f0a068fb47904d1d88cc45a228826c9c64631d18b8c520bcc715e8ad207cb31516e8207c9f14c8a3207c8b14089f44f104e3b89a36c903e3189644ae25082713d481c3c81f4ed466a2d194413a0f
  | 8,2,10 => 0x4a0241080903a0240c80902a0240888901a2240488909a235128090422250e8894322250a8894222254e82140aa7513489744aa29626c8df1a37d1b689deca34912bcf466231d13bc5606eed81bb1606e9d842c15ceb26992ec9565304e11ce366fb36d2b48266cb34992ccf666331d93cc5661b30597acbc4172eda70d35699b4c905d3184749e142d2068f209a3ad9b88ac47b2750f31c57e2b6dda4139662a4dd040f93e2991476e3209c8b14189eb6f104e3b89c44d5b6482718d43d4f5218cfc67904e9da8d545e32b194417a0f
  | 8,4,2 => 0x9204820812072048188120520481081203204808812012448248120820481c812062048148120424480c91202284a4d01a89244a20912cf22510558a44121e90750a8898222264e80d8ea25d12b93488243121442631a16882bd946922589e8ca44b1151828bd44f0ed1708b5459a298628af454a2a084c27491a48123c4264eb25d92c936c83631b14426f1b56882dd96a9265b9ed4a68b715a82d3d4de109b76d3568b6c5b5adab6d4109c4eda26cf107c3b1978cba0f
  | 8,4,4 => 0x9204820812072048188120520481081203204808812012448248120820481c812062448149120424489c8424150ea0352688d84942610889a7a0360c88982a2266280d93a28512b9d44d225d12a8a5c9b238c68da20b1651a489627a33118e89e22a30517a8bc2130ed1708b544f0c591ca7650a48123c4264eb469a2ed154ca10ba2710ef1b56882dd96a9345b9ed4c6a3a47b8ad4169ea67b76db56cb8c621e27890c45c3b19420ba0f
  | 8,4,5 => 0x49024104090390240c409029024084090190240450909902c82a0920482081207244818912052448c485241513908883c41d0ea0352688b2851076128898422269e80d8322267680d98a0a495041d93a28913c41dcea269130894212e4d91690a20f18d1b88962ca34d1a289e27a32118c41e22a2f912c3b49ba4d52669322172c595292820f29d944c9e20f275a34d164caa65085d13885b62883de36ae345bb2d5368b73da909c620f715a7cd16ddc43c631296cb89e24511e20f87633519420fa0f
  | 8,4,7 => 0x124090410240e4090310240a409021024064090114242640c20a8248120824481c912062448ec8664151890ac82a03444a7501a934462256c680d8422260e889a2a0367683325910766282b40ac9d1468a044f10973a89b44ca25912a89421ae4d91890a20f18d1bc8dc46d1098b28d5468a34084c4f465231d18c42622a50127c93c2132ed96693220f2c595692a49410994eca3650247884c9d68db465a2cd1421744e218d8a20f78dabcd5a20f765aaad514e8109b9ed4a6a3b51884dc58878ee266db220f8c6256da820f89e3471a08cf109d3b1978cba0f
  | 8,4,9 => 0x248120820481c812062048148120420480c8120228484c81a40a20e8249120824481c912062448149123121610a083a27406a7501a93446a22883b09444c211134f406d150784159da0d102b3145622a083ba7452227d13b9d44c225912a894216e4da1ad0a20f38d1c28df46ea36885c5946a23451a042627b2398acbc20b2ed968933499109962cac65410794ed2468fa67884d1d68c3455a2842689c43621441ef1b57dabad5a213765aa8d5168f73da94d474e3109b8b13c20b8ee268db220f8c625912820f89e34319f8cfa7633119420fa0f
  | 8,4,10 => 0x9204820812072048188120520481081203284808a1213207102c83a092448209120724491487a4150292246242d21510744e80d4ea0352688e445a276128898422269e80da2a0f497841d9da0d502b31456a2a913ba7451228113c425cea26912e894212e4da1cd0b4c51099c68de46da36884c5946b23491a042627a52128c41e62b2f527841e5db2d52669322132c595292820f29da44d2068f109a3ad1a68bb45084d138c7462dc1442731b5713b441eecb54da2dcf6e4371883e4589eb65c771356d9b6c884e31894b6a083e278d1468233c4274eb86e32f194213a0f
  | 8,8,2 => 0x248120820481c812062048148120420480c8120220480481209204820812072048188120520481081203244808912132059054124894412250e4894312250a4895890a482aa7211127883b1d24d126092842589a22ca1441df1937092bd9269934493bcf264131883bc54470152143145494584e8a244f10783a91848a107926d0b4c5107ac695c48b5652a6916a7b43b8ad0ec2b62b62da94cb89db44d9e20f875b30d9420f80f
  | 8,8,4 => 0x124090410240e4090310240a4090210240640901102402489049024104090390240c409029024084890192240448909923891649d449225104894392258a43d20aaec86a4155892b495449d93928894049e212c7511b93487242d23c6326e1257b288e27a2388a8bd28b0ed16a89618a2b4a568a821309d24491e20f27523491748a109926d8e6c5b67b12d8aecb43b9ed0ee2b4f537841eddb4d5a2db16d6b6a9b3e276d1367883e1d8c7a0f
  | 8,8,5 => 0x248120820481c812062048148120420480c81202204804a120920482081207204818812052448109120324487482841509923c91848a212a2491288244b3c88c4156290f882abb25b12c883b3125712a083b27252928493c4258ea25082b93487a43121442631937492b8848513d18c41622a2f8a7841e1da2d916441e18a2b915041e13a48523c41e4eb25082c936c7b631b14426f1b43b10d8ae7b51882dc569f265b76d36699107b62dae6d4107c4eda16cf107c3b19420ba0f
  | 8,8,7 => 0x9204820812072048188120520481081203204808812012848248120820481c812062448149120424480c9121d20b10542648d2451075124896c914482acf22490558a4c025e1076764b424acc49584aa25410964e4a124f927884b1d44b145083b93486a42883c634471651a251627a32512c4546022f083c3b45a22586292c49524a084ca7490a47883c9d68b265083d136c6b62883de3687765aa2996e7b525a2dc56a034f083dbb6da365c62dac6d4107c4eda16cf107c3b19670ba0f
  | 8,8,9 => 0x49024104090390240c4090290240840901902404409009424124090410240e4890312240a489021224064890e905c92a932881438a1650a216d8c8b64156c914c82acf225131883b4526092f893b3b25c12cc93b3125692a083b27406c7512e51420ee4d22090e485a42885c6346d956883c59469954083c4f465231883c45460a2f8a7a53c2170ed1708b329910986292d49410794ec8e4eb45da2d136c83639b16d8a21778dab6996ecb54da2dcf6a5351883dc56a0b4f9378426ddb6e1b66d9f18b6b5b5041f13c43c3b1978cba0f
  | 8,8,10 => 0x248120820481c812062048148120420480c81202284804a120920482081207244818912052448109122720f10543a41824a10752688db1917082ad922990559e4cb26392768a4be24acec96c4b42591096624ac25492a084b2744f10573a89844a107726911486a42d21442e31a370ab441e2ca34d12c4f465a31ca8c42622a2f912c3b45b22d116442618a4b125292821329d93c4164eb461a2841e89b645b1ad8c6c510bbc6d5c4ed107bb2d5368b73da96d474e3109b8ad3e68b6edb6cdb46d9109c62dac6d4107c4f11e20b87633119420fa0f
  | 16,1,2 => 0x248120820481c812062048148120420480c8120224484c81a40a20e8249120824481ca1286284a14a1284284a9d01a9d44a945083b13646e25213d946810579e8c844af151808bc20eeed16e8b444eec581ba764fa47883c1d48db25d92842609b43e11441e71b37992cd966ab3452a042667b32192cc58072ee06441658c2ae12d2784fb47883d1d88dc45e228426c9c63ea1441f31c5822b6dda2139662a4dd020f93e29111722c50627841f1dc4d626441f18c4b625512821389ea3f5174ed46ea2f514213a0f
  | 16,1,4 => 0x124090410240e4090310240a409021024065090122242688d449224108894394250c50942a2256280d53a27ca3c41d8ea254a2841d89b23121441df1a37912bd946aa34513bcf46422578ac0dddb0c882bb1655a4a925292821709d946ca064f07602841609c43e21910a21358d9c0cdb4ad1099b2cd266810799f0c76a3107a8b0bf84b4ee16d0b220f4c615d0a820f49e24b12188f109b3b11b88b445084d93a87d432a1442731c5822b8dda2139662a515020f93e98f11722c50e27f13c2138eea6d53220fac635d1ada9554a085ea7a92d486a3c4274ed662b2b214213c0f
  | 16,1,5 => 0x124090410240e4090310240a409021424065090114242688d44a225105094394250c88942a2250888953a28512b1d44d225d12a8a589b23591441df1a37d1b689deca34912bcf466231d13bc5606eed968c9618b2b195041e13b29194292064f10b83b09568a10792710f886c42db1442eb1c23ab30d020b53e190d476a3109a8b0c085e107a770b785a34c884d3185642aa15042693c48a23c41ecec46a22f11421364eb1f20dac5c82885ee38adc56883e59a68105c9f14c8a54521b8c42f22d502a7841f5dd4de36b1b48d910bd6352ca9554a084ea7a91547883e9dacd5662b2b594217c0f
  | 16,1,7 => 0x248120820481c81206204814a120428480ca120244484d1168954494251050943a2250c8895da035628aa44ac9d14489f28f10963ac0d89b23991690a212f8d1c08dd46d1097b2c0de7b0378acbe64b0ed96ccb220f0c595acaa64f09e01c1d84bc25927110887442e21442eb1c36dab441eacc34e12d4f865431883d45860c2f9a784269dc2e216709e98c4b625041ed3c48a23ed9e213676a2f19420f84eb2158eac5d62885ee3a6db76883e598ebd5463a042767d52aa8c41f62d50637b1bc213aeea715338d9109d6352c8d546a084ea7a91547e33c4274ed662b2b214213c0f
  | 16,1,9 => 0x49024104090390240c4890294240850901a2243a80d09a23112a89284a2111287444b1501abb45994c883b31455a2564e8a3450227884b1d64aa45083b93687b435a16d0a21718d81bd9606f3d98e94620f11597e93e49ea4f085c3b65bb2cd26442618b2ad254ca821309e03ec9e20f07613109568a109927111887c42db1442eb1c37612d5986a434083d4f865c321a8c426a2c2fe17ad3c2134ee273137899b6c885db1895c4a6250426d3c48e23f11e213676a311958ca109c27211ac7d62e41442f71c786ab71da213b66aa955020fb3ea971c88e3109d8b1c4a9f54f084ebba9bd4ce36442758c6bea595298d410bd4f5a3acfd67884f1dacdd666b2d594217c0f
  | 16,1,10 => 0x124090410240e4090314240a489021424065090ea0342688d4451075128894422259e80d432225768b444acc51588a820ec9d1488a144fa2963ac9548a107726d0f686b42da1442e31b037b2cd020b13d990c9622b30197841e1db2dd968c9e18b2b1954ca821309e13ed1e20f27612ad1420f24e21ed8e886c42db14436b1c37a12d5986ac345aa0426a7c321a8ed4621351628113e89e109b77135899107b6312d895c4a625042ed3d27e23c41eced45632841f09d63e41b58b90510bdc755ea8bb66aab5518e8109d9f1cc8e5471e38c42f62d4f637841f5dd4d63671b2213ac6a571aa8d4c6a085ea7c8fd67883f1dacd565eb2b594217c0f
  | 16,2,2 => 0x49024104090390240c4090290240840901902404409009224124090410240e4090312240a489021224065094ea0352688d4451076128898422269e80d832226768342591076628ac45410774e8a4450a27d14b9d64aa45083c13687b435a16d0a21738d81c5962810589ecc864b315980cbc20f2ed96ecb464f2c5958caa65410994ed2268f107a3b09568a107a2710f6c7442884de38477661a0416e7c321a8c41ee2c50227841f1dc4de26911f18c4b225512821389e34519e20fa76a2ae1420fa0f
  | 16,2,4 => 0x124090410240e4090310240a409021024064090112242640d2051074124890412240e4890312240a5094214254e80d4ea254a2841d89b23712889aca14082b4f46422578a8c045e1077768b745a227762c0dd3b07d13c41dcea46d92ec9421304da1ed0d685b42885ce366f3259b2cd5668a54084ccf66432598acc065f32f084cbb65ab2c883cb1696b4a9a5042693c27da3c41e8eb66e22f11421364e31f18b705109cc715e6ee376884e598aac545ba042727c52222e458a044fa2784271dc4d626441f18c4b625512821389ea3ee1e20fa76a2b19420fa0f
  | 16,2,5 => 0x124090410240e4090310240a409021024065090114242680d049224104890392240c50942a2250888953a0353a89744ac4d91be342d1056b28d244af3d194895e2a30517a53c212eed1708b5459a29762c0dd3b28524091e213075934c9748b325085c1384738d9becdb4ad1099b2cd264b33d998cc74a310998acc165ea4f084cbb65c32d5966cb22172c611d27692c27d33c4268ec46a22f1156ca10bb271908c5c62884e638afc56dbb44272cc54a22e4f8a6451db8c42722c50627adbc2138ee27113588f8c6a1ea78d2d47dc3c4274ed45e32d194213a0f
  | 16,2,7 => 0x9204820812072048188120520481081203284808a1213446a2491208284a1ca1286444a15112b1406a9d03e49e20ea7513089528a109626c8b4851077c68dd44af651a88d020ef3d1968c844ef151848bf45ea29776c0dd8b0a91528a8212e9d944c9f48f10983ac9864b245592842e09c22da1441e71b3819bacda2133659a8cd266810999eccd665b32528c42e62b509a7ed3d69e10ba7708e98c2a9a5041e93c28a13ed1e2134762311166ca109b2750b705107cc71608aec56884e598aa454a2a042727c53628edc621391628513f88f8ee271135899b6c885e31a9546a083ea7a91547e33c4274ed66242d214213c0f
  | 16,2,9 => 0x248120820481c812062048148120428480c9120228484d11a89284a20a1287444b1488043c20e815112b1406a9d04049f24f10953a89944b225084b13646242883be346f236883bd946aa34913bcf466232518e546216f1581bbb619a2c883bb1655a4a083c27651b28123e91e21707592ec9664ab25085c13886362db14426b1b3799b8cda2133659aecd5669a54085ccf6a5351da8c426a2c23a770b3699107a630ab84b49e2471206cf109b3b1176cb445084d93a86462e31442731c57a2b915a2139662a6dd020f93e2951476e3109c8b14089f44f084e3ba99c65d6352ba94107d4f5238d1547dc3c42f4ed65e42b594213c0f
  | 16,2,10 => 0x248120820481c812062048148120428480ca120228484d11a89444a20a1287284a1911285444a11112a7450a2563a89a44ba25514b13646b22883be346fa36d13bd946922579e8cc463a2778ac0dddb0d11668b2212ec5958ca820f09d948ca1490327885c1d64db25592842609c43621441eb1b3859becdd66da56886cd96a93545aa0426a7b531a90d476a310ba8b08e9dc2d1a6441e98c2b215041e93c492242da06cf10bb3b11b88ac45084d93a86d42883e638afc5762b6dda217965bad1516e8109c9f14c8a4371884e458a1c50227adbc2178eea691b220fac6a5952820fa9ea49521a8fc67885e9dacdd662b2b594217c0f
  | 16,4,2 => 0x9204820812072048188120520481081203204808812012448248120820481c812062048148120424480c91202284a4d11b09444c20a1307284c1911305444c1111327450a2573a89a44ba25514b9364718d1be8db44f1651a489627a33118e89e22a30517a53c2130ed1708b544f011a14a7650a47883c9d68bb45532842689c43bc6d5f6ada56884dd96a9345b9ed4c6a3b47b8ad4169ea47b0b18b02462c4f1216cf107c3b19420ba0f
  | 16,4,4 => 0x9204820812072048188120520481081203204808812012448248120820481c812062448149120424480ca129d406a4d11a88a20ec2511308444d3d01b06444ced0684b220ecc51588a820ee9d1488a144fa2973a89b44aa25084b93646b22883c6346fa3751b68262ca3511a28d021313d1988c846310980cd0a5db2d126441e58b2b195041e53b491a42d1f693475a36d1568a109a2710d885107bc6d5f6adb47bb2d546a8b47b9ed4c6a4351884d868c58ee268db220f8c625912820f89e33c4174ec66e32ae14213a0f
  | 16,4,5 => 0x49024104090390240c409029024084090190240450909902c82a0920482081207244818912052448c485241513908883c41d0ea0352688e445942884b09444c211134f406d1507a4bc20eced06a4b32591096628a929410774e8a2450227884b9d64704da1cd0b4c51099c68de46d956884c5946b23491a042627a52128c41e62b2f527841e5db2d52669322132c595a92b65410994ed22690347884d1d68d345da2842689c439b1b10a21378dab8d16ecb559aa4d5021373e11dc589eb65c771356d9107c6312d6d5c4a084e278d1467883e9da87a0f
  | 16,4,7 => 0x49024104090390240c409029024084090190240450909903082a09204820912072448189123b21990540850941a2253a81420aa4d11888a20ed8d01b08444d3d08e4c620ed1507e4bd25e1096768b745994c884bb1455a2a513ba7451a28113e89e216e7592841609b431a1441e71b23910d0a67b31d28c41e62b2fd27a93c2132ed96ecb3499109962cab49532a084ca7691b481a3c4268ec25082d138c6462883e636afb56d3b4426ecc23b9f1476e3107c8b13f6deb6f084e3b89bc4cdb6442718c4ae25311f13c68e34119e213a76a2ae1420fa0f
  | 16,4,9 => 0x49024104090390240c409029024084090190240450909903481441d049224104890392240c4890292246242c21410744e80d4ea05892a494212a4d11a88a20ec2511359428934083b4f424932098e4c6216d151808bc20eeed1688b220eec51588a820ee9d1488a044fa27885b9d64b245522842609b435a1441e44b429b2cd14a810799ecc94a3a51884cc566032f083cbb65a24c883cb169634a083d276923481a3ed1e21747622cd9420f64e31b18a20f826316598a8b65c9f1496e4371db8c42f22c50227841f1dc4d1b6441f18c4b225041f13c69233f19e213a76a2d19420fa0f
  | 16,4,10 => 0x124090410240e4090310240a409021024065090114242680d049224104890392248a43d20a81511284444a9d01a9d44ba25626910486242d21442df1a16882b5942913449a0425a7a32912bc5460a2f4a78425dda2e116a8b3452ec515e8ad455a2a085ba7451a2891428a044f10d73ac9748aa45084c136883431a1442671b36882cd9669254083ccf4a6331d28c42662b30597a93c2132ed970cb5659a4c885cb1696b4ada5042693b489a40d1e21347622ed956ca109b271908c6462884e638ad105cb31526e8107c9edcc8a3b71884e458a0c4f5b784271dc4e226b1336d910bc6312f894b6a084e27a87a76a2f19420fa0f
  | 16,8,2 => 0x124090410240e4090310240a4090210240640901102402409049024104090390240c409029024084090192240448909903881641d049225104894392258a43d20aa1491284284c9c8444a024f10963a88dc9a43921691e31937092bd944713d11c4545e94f083c3b45aa258628a929410784e922490247884c9d48d245d22842649b639b16d9ec4b62bb2d0ee7b43b8ad3d4cb6eda6ad16d8b6a5b2e276d1367883e1d8c7a0f
  | 16,8,4 => 0x248120820481c812062048148120420480c8120220480491209204820812072048188120520481091203244808a12932081430a1650a216c2491288244a1ca1306284cec8704352199095624af25692ac95042d93a0363a89744ae4d22090c485a42885c6346d1058b28d22a810789e8ca44b1151828bd29e1098768b845aa2cd14c31496a4ad25042653a48924091e213275a2ed1689b641b1cd8b6c510bbc6d5a20b765aa49d020f73da94d16e2b505a7a91eddb6c882e316d6b6adb5042713c43c3b1978cba0f
  | 16,8,5 => 0x49024104090390240c4090290240840901902404409009424124090410240e4090310240a4890212244e41e20a87483041420e84d11b09284c2091287284c18a133b25b12d09644259892b09524a8212c9d13c415cea26112841dc9a43d21890a21318d1b855a20f1651a689627a32d18e54621311517c8961da2d91688b22130c525892949410994ec9e20b275a30d1420f44db1ad8b6c5109bc6d5c68b765aa6d16e7b51882dc569f345b76db66d9107c62dac6d4107c4f11e20b87633119420fa0f
  | 16,8,7 => 0x248120820481c812062048148120420480c81202204804a120920482081207204818912052448109120324487483241620a10942688d84942610509a79130892446212b149804be25e1096764b425992c884b3125612a895042593a280a3e51e212e7513289644a109726911487242d21442e31a3791b441e2ca3551a255021313d1988c946310988a8c045f22f084c3b49b24cd26442658a4b125692a49410b94eca048fa47884c9d68cb459a2842689b645b1cd8b6c510bbc6d5e6ad107bb2d556a8a54084dcf6a63525a8c426e2b701b7841f1db6d1b2e3188789e3411974ec66632d194213a0f
  | 16,8,9 => 0x49024104090390240c409029024084090190240440909902882a0920482081207244818912052448c48504150194253a41724a925084a93445105612509ac91588a6450212b3c8944c826310968a4c125e1076764b825a12cc96442d98a2a082ba7450a2573a89a44a945084b936451058c68db2ad1078b28d6469a34084c4f465232118c42622a50527841e5da4e12689322132c595041653b28592c9d68d345532842689c42882de36ada76883dd96ab354daa0426e7b529a90d46213715b82dbc20f8edb70db46d9109c6312820b89e3431974ec65e32ae14213a0f
  | 16,8,10 => 0x9204820812072048188120520481081203204808a12132059054124090410240e4890312240a4891890a482a27211107883a1d20d106092842549a22ca1441d849426b245322890759e4c826310768a4c025e92f084b3b25b92d49664b2216cc515252820ee9d14489e20ee74a3889944ba254a28435c9b42d31441e71a37112c59469a34513c4f4a4251883cc54a024f52784265da4dd2689322132c595292820f29da44d1e20f475a34d164caa65085d13885b62883de36ae345bb2d5368b73da90d4620f715b7cd971dc43c631296cb89e34519e20fa7633119420fa0f
  | 5,1,2 => 0x124090410240e4090310240a4090210240640901122426410206102c81442d049224104890392240c4890292246242f21690ac85042d13a0353a81724b125492842d49a24111888b44510b6c685a20ad650a44d020ed3d094815a2a10507a4bc212ced07083541992c885b31457a2a4a50425d3a28d1428a044f10b73ac9748aa45084c136883431a16d0a21738d8b655a20f1658a48d020f13d994cc620f315982cbd49e109976cb865ab2cd26442e58b2b5956ca821329da46d2068f109a3b09768aa65084d138c8463231442731c36d3b441eecc349aa041ee7c52a28c41f22c50627adbc2138ee271135899b6c885e31896c4ae25042713c68a34119e213a76a2f19420fa0f
  | 5,1,4 => 0x248120820481c812062048148120420480ca120244484d01a092448209120724491488644121e90f085a3b21c10d486843321910d46280d53a08494049e212a7513489744aa29626c8a20af8d0be85b26d1096b285226810769e8cc463951884bc5461a30517a53c216eed1708b545a22cd164435d8b0a082ba7610a28113c425ceb25d92a91421304e11441671b37d9b695a2133659accd366810999eccc663a51884cc5660b2f59784265db2e1968cb349910b9630a820b49e142d1f4cf109a3b11788ab65084d93a85c62883e638afc56db3e598a9374083e4f8a6451db8c42722c50627b13c2138ee271134899c4c885e318d6d45d4f5228d0467884e9da8c545a32b194217a0f
  | 5,1,5 => 0x49024104090390240c409029024085090194240450909a02c91441d0492241048927912088c41d22910087a43c212815112b141492a083aa7411207883a9d44d226112842589b22d21441df1a1709b64da212d651a68d12a810979e8c846310778a8c045ea2f084bbb45ba2d51688b345910d762c2945410774eca248fa47884c1d48e326592ec9564a10d82708b6851079c6ce066eb36884cd94ab33452a042667b32d992cc74a310b98acc065ea4f084cbb69bb4d5a68d3369910da630a94d4107a4f0a284f107a3b11888a107b2750c8c5107cc71608aec56884e598ab4545ba042727c5362931476e310bc8b14089eb6f084e3b89b44cdb6442718d4ae352e28213a9ea4551f8cf109d3b51a8cc465a32b19421ba0f
  | 5,1,7 => 0x124090410240e4090310240a509021424065090122242680c2451074124892c915c8aa45122810b49e44a223911884a06444aed0664b220eac50564aa25410954e823410207884a9d44ba25912a894216c4d91890a20ef8d1bc8dc46d1097b28d746aa344aa042de7a32918e8c6212f151808be45ea2f085bbb61994c883bb1615a2a9150425d3b28d94091e213075932c9648ab25085c13886362883d6366f33719b44266cb3559a2cd021333da98d496a3109a8ad4069f34f5a7842e9dc2cd36441e98c2ada529a821349e24712088f109b3b11988b445622842ec9c64aa1b50a21398e2bd15c8ad109cb31558a8c54084e4f8a5451e28c42722c50227b13c2138eea691b220fac6a591aa8d4109d4f5248d1547e33c42f4ed666b2d594213c0f
  | 5,1,9 => 0x49024104090390240c4890294240850901a2243a80d09a23511441d7191848be45d22d10b4b2454228914084a07444b150784155da0d09664b2212ac505882820ea9d14289f44ec7513089744b225512843589b23591441df1a3851b655a212f651a88d146810979e8cb464a32118e8c621af1587a53c20eeed8688b3459109762cac65410784eca164fa47884c1d68c345da2cd1421724e21b10a20f58d9c2cdf66eb36885cd96ab354daa0426a7b529a90d476a310ba8b0bd4de107a770b4699b4c884d3185642a083d27890c47db3c426cec46222d11588a10bb2758e906482e41442f71c57e2bb15a2139662a91516e8109c9f14b8a4c52228c42f22c70ea7ae3c213aeea6b1b220fac636152ca94c6a085ea7a92548a34119f8cf10dd3b59aacc565a42b59421bc0f
  | 5,1,10 => 0x49024104090390240c509029224085090194243a80d09a23911650a212b8c8bc45b22d10941088967a0358a83d25e10757683525a12cc96442d58a0b4956828212a9d1448a044f10963ac0d89b23991690a212f8d1bc8db2ad1097b28d646923451a042de7a32118e8c6212f1587a53c20eeed86a8b4459a2c885bb1656a4ad95042613b289940c9e21307611c93887442db14426b1b579ab69da213565aacd526a8b54085d4f6a6b52da92d476a310da8b0bd4de107a770b569a34cda6442e98c2b6154d2969410ba4f122890447884d9d88cc45a22b11421764eb1d58b905109dc715e8adc56884e598ab454a2a042727c5322951498a3c51886e45a9f46f083ebba9b46d236442758d4b6a551a8213a9ea4b1a28d0467885e9daccd65eb2b594217c0f
  | _,_,_ => 0

def inspect (s g y : ℕ) : Bool :=
  profileOK (y-1) s g (rowMode s g) (rowParam s g) (costs s g y) (parts s g y)
def p0 : Verified (inspect 1 1 2 = true) := ⟨by decide +kernel⟩
def p1 : Verified (inspect 1 1 4 = true) := ⟨by decide +kernel⟩
def p2 : Verified (inspect 1 1 5 = true) := ⟨by decide +kernel⟩
def p3 : Verified (inspect 1 1 7 = true) := ⟨by decide +kernel⟩
def p4 : Verified (inspect 1 1 9 = true) := ⟨by decide +kernel⟩
def p5 : Verified (inspect 1 1 10 = true) := ⟨by decide +kernel⟩
def p6 : Verified (inspect 2 1 2 = true) := ⟨by decide +kernel⟩
def p7 : Verified (inspect 2 1 4 = true) := ⟨by decide +kernel⟩
def p8 : Verified (inspect 2 1 5 = true) := ⟨by decide +kernel⟩
def p9 : Verified (inspect 2 1 7 = true) := ⟨by decide +kernel⟩
def p10 : Verified (inspect 2 1 9 = true) := ⟨by decide +kernel⟩
def p11 : Verified (inspect 2 1 10 = true) := ⟨by decide +kernel⟩
def p12 : Verified (inspect 2 2 2 = true) := ⟨by decide +kernel⟩
def p13 : Verified (inspect 2 2 4 = true) := ⟨by decide +kernel⟩
def p14 : Verified (inspect 2 2 5 = true) := ⟨by decide +kernel⟩
def p15 : Verified (inspect 2 2 7 = true) := ⟨by decide +kernel⟩
def p16 : Verified (inspect 2 2 9 = true) := ⟨by decide +kernel⟩
def p17 : Verified (inspect 2 2 10 = true) := ⟨by decide +kernel⟩
def p18 : Verified (inspect 4 1 2 = true) := ⟨by decide +kernel⟩
def p19 : Verified (inspect 4 1 4 = true) := ⟨by decide +kernel⟩
def p20 : Verified (inspect 4 1 5 = true) := ⟨by decide +kernel⟩
def p21 : Verified (inspect 4 1 7 = true) := ⟨by decide +kernel⟩
def p22 : Verified (inspect 4 1 9 = true) := ⟨by decide +kernel⟩
def p23 : Verified (inspect 4 1 10 = true) := ⟨by decide +kernel⟩
def p24 : Verified (inspect 4 2 2 = true) := ⟨by decide +kernel⟩
def p25 : Verified (inspect 4 2 4 = true) := ⟨by decide +kernel⟩
def p26 : Verified (inspect 4 2 5 = true) := ⟨by decide +kernel⟩
def p27 : Verified (inspect 4 2 7 = true) := ⟨by decide +kernel⟩
def p28 : Verified (inspect 4 2 9 = true) := ⟨by decide +kernel⟩
def p29 : Verified (inspect 4 2 10 = true) := ⟨by decide +kernel⟩
def p30 : Verified (inspect 4 4 2 = true) := ⟨by decide +kernel⟩
def p31 : Verified (inspect 4 4 4 = true) := ⟨by decide +kernel⟩
def p32 : Verified (inspect 4 4 5 = true) := ⟨by decide +kernel⟩
def p33 : Verified (inspect 4 4 7 = true) := ⟨by decide +kernel⟩
def p34 : Verified (inspect 4 4 9 = true) := ⟨by decide +kernel⟩
def p35 : Verified (inspect 4 4 10 = true) := ⟨by decide +kernel⟩
def p36 : Verified (inspect 8 1 2 = true) := ⟨by decide +kernel⟩
def p37 : Verified (inspect 8 1 4 = true) := ⟨by decide +kernel⟩
def p38 : Verified (inspect 8 1 5 = true) := ⟨by decide +kernel⟩
def p39 : Verified (inspect 8 1 7 = true) := ⟨by decide +kernel⟩
def p40 : Verified (inspect 8 1 9 = true) := ⟨by decide +kernel⟩
def p41 : Verified (inspect 8 1 10 = true) := ⟨by decide +kernel⟩
def p42 : Verified (inspect 8 2 2 = true) := ⟨by decide +kernel⟩
def p43 : Verified (inspect 8 2 4 = true) := ⟨by decide +kernel⟩
def p44 : Verified (inspect 8 2 5 = true) := ⟨by decide +kernel⟩
def p45 : Verified (inspect 8 2 7 = true) := ⟨by decide +kernel⟩
def p46 : Verified (inspect 8 2 9 = true) := ⟨by decide +kernel⟩
def p47 : Verified (inspect 8 2 10 = true) := ⟨by decide +kernel⟩
def p48 : Verified (inspect 8 4 2 = true) := ⟨by decide +kernel⟩
def p49 : Verified (inspect 8 4 4 = true) := ⟨by decide +kernel⟩
def p50 : Verified (inspect 8 4 5 = true) := ⟨by decide +kernel⟩
def p51 : Verified (inspect 8 4 7 = true) := ⟨by decide +kernel⟩
def p52 : Verified (inspect 8 4 9 = true) := ⟨by decide +kernel⟩
def p53 : Verified (inspect 8 4 10 = true) := ⟨by decide +kernel⟩
def p54 : Verified (inspect 8 8 2 = true) := ⟨by decide +kernel⟩
def p55 : Verified (inspect 8 8 4 = true) := ⟨by decide +kernel⟩
def p56 : Verified (inspect 8 8 5 = true) := ⟨by decide +kernel⟩
def p57 : Verified (inspect 8 8 7 = true) := ⟨by decide +kernel⟩
def p58 : Verified (inspect 8 8 9 = true) := ⟨by decide +kernel⟩
def p59 : Verified (inspect 8 8 10 = true) := ⟨by decide +kernel⟩
def p60 : Verified (inspect 16 1 2 = true) := ⟨by decide +kernel⟩
def p61 : Verified (inspect 16 1 4 = true) := ⟨by decide +kernel⟩
def p62 : Verified (inspect 16 1 5 = true) := ⟨by decide +kernel⟩
def p63 : Verified (inspect 16 1 7 = true) := ⟨by decide +kernel⟩
def p64 : Verified (inspect 16 1 9 = true) := ⟨by decide +kernel⟩
def p65 : Verified (inspect 16 1 10 = true) := ⟨by decide +kernel⟩
def p66 : Verified (inspect 16 2 2 = true) := ⟨by decide +kernel⟩
def p67 : Verified (inspect 16 2 4 = true) := ⟨by decide +kernel⟩
def p68 : Verified (inspect 16 2 5 = true) := ⟨by decide +kernel⟩
def p69 : Verified (inspect 16 2 7 = true) := ⟨by decide +kernel⟩
def p70 : Verified (inspect 16 2 9 = true) := ⟨by decide +kernel⟩
def p71 : Verified (inspect 16 2 10 = true) := ⟨by decide +kernel⟩
def p72 : Verified (inspect 16 4 2 = true) := ⟨by decide +kernel⟩
def p73 : Verified (inspect 16 4 4 = true) := ⟨by decide +kernel⟩
def p74 : Verified (inspect 16 4 5 = true) := ⟨by decide +kernel⟩
def p75 : Verified (inspect 16 4 7 = true) := ⟨by decide +kernel⟩
def p76 : Verified (inspect 16 4 9 = true) := ⟨by decide +kernel⟩
def p77 : Verified (inspect 16 4 10 = true) := ⟨by decide +kernel⟩
def p78 : Verified (inspect 16 8 2 = true) := ⟨by decide +kernel⟩
def p79 : Verified (inspect 16 8 4 = true) := ⟨by decide +kernel⟩
def p80 : Verified (inspect 16 8 5 = true) := ⟨by decide +kernel⟩
def p81 : Verified (inspect 16 8 7 = true) := ⟨by decide +kernel⟩
def p82 : Verified (inspect 16 8 9 = true) := ⟨by decide +kernel⟩
def p83 : Verified (inspect 16 8 10 = true) := ⟨by decide +kernel⟩
def p84 : Verified (inspect 5 1 2 = true) := ⟨by decide +kernel⟩
def p85 : Verified (inspect 5 1 4 = true) := ⟨by decide +kernel⟩
def p86 : Verified (inspect 5 1 5 = true) := ⟨by decide +kernel⟩
def p87 : Verified (inspect 5 1 7 = true) := ⟨by decide +kernel⟩
def p88 : Verified (inspect 5 1 9 = true) := ⟨by decide +kernel⟩
def p89 : Verified (inspect 5 1 10 = true) := ⟨by decide +kernel⟩

theorem tables_checked {s g y : ℕ} (ls : legal s) (mg : g∈groups s) (ly : zone y) :
    inspect s g y = true := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [groups] at mg
    rcases mg with rfl
    rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p0.ok
    · exact p1.ok
    · exact p2.ok
    · exact p3.ok
    · exact p4.ok
    · exact p5.ok
  · simp [groups] at mg
    rcases mg with rfl|rfl <;> rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p6.ok
    · exact p7.ok
    · exact p8.ok
    · exact p9.ok
    · exact p10.ok
    · exact p11.ok
    · exact p12.ok
    · exact p13.ok
    · exact p14.ok
    · exact p15.ok
    · exact p16.ok
    · exact p17.ok
  · simp [groups] at mg
    rcases mg with rfl|rfl|rfl <;> rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p18.ok
    · exact p19.ok
    · exact p20.ok
    · exact p21.ok
    · exact p22.ok
    · exact p23.ok
    · exact p24.ok
    · exact p25.ok
    · exact p26.ok
    · exact p27.ok
    · exact p28.ok
    · exact p29.ok
    · exact p30.ok
    · exact p31.ok
    · exact p32.ok
    · exact p33.ok
    · exact p34.ok
    · exact p35.ok
  · simp [groups] at mg
    rcases mg with rfl|rfl|rfl|rfl <;> rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p36.ok
    · exact p37.ok
    · exact p38.ok
    · exact p39.ok
    · exact p40.ok
    · exact p41.ok
    · exact p42.ok
    · exact p43.ok
    · exact p44.ok
    · exact p45.ok
    · exact p46.ok
    · exact p47.ok
    · exact p48.ok
    · exact p49.ok
    · exact p50.ok
    · exact p51.ok
    · exact p52.ok
    · exact p53.ok
    · exact p54.ok
    · exact p55.ok
    · exact p56.ok
    · exact p57.ok
    · exact p58.ok
    · exact p59.ok
  · simp [groups] at mg
    rcases mg with rfl|rfl|rfl|rfl <;> rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p60.ok
    · exact p61.ok
    · exact p62.ok
    · exact p63.ok
    · exact p64.ok
    · exact p65.ok
    · exact p66.ok
    · exact p67.ok
    · exact p68.ok
    · exact p69.ok
    · exact p70.ok
    · exact p71.ok
    · exact p72.ok
    · exact p73.ok
    · exact p74.ok
    · exact p75.ok
    · exact p76.ok
    · exact p77.ok
    · exact p78.ok
    · exact p79.ok
    · exact p80.ok
    · exact p81.ok
    · exact p82.ok
    · exact p83.ok
  · simp [groups] at mg
    rcases mg with rfl
    rcases ly with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p84.ok
    · exact p85.ok
    · exact p86.ok
    · exact p87.ok
    · exact p88.ok
    · exact p89.ok
end
end SmallRecords

namespace SmallRecords
open Finset

def chooseJ (y q : ℕ) : ℕ :=
  if y*10000 ≤ q then 6 else if y*1000 ≤ q then 5 else if y*100 ≤ q then 4 else
   if y*10 ≤ q then 3 else 2

def chooseZ (y q j : ℕ) : ℕ := (y * 10^(j-1) - 1) / q + 1

def tailRate (s g y r : ℕ) : ℕ :=
  rateAt (costs s g y) (chooseJ y (g*r)) (chooseZ y (g*r) (chooseJ y (g*r)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem tail_sound {n K s g y r : ℕ} (hk : 5 ≤ K) (hk' : K ≤ 15) (hn : 0 < n)
    (ls : legal s) (sh : shape s n) (mg : g∈groups s) (ly : zone y)
    (hi : n < y*10^(K-1)) (hr : y ≤ g*r) :
    81000*(∑ q ∈ row n g with g*r ≤ q,digitProd (n/q)) ≤ tailRate s g y r * 9^K := by
  let j:=chooseJ y (g*r)
  have yp : 2 ≤ y := by unfold zone at ly; omega
  have jp : 2 ≤ j ∧ j ≤ 6 ∧ y*10^(j-1) ≤ 10*(g*r) := by
    dsimp [j,chooseJ]
    split_ifs with h6 h5 h4 h3
    · exact ⟨by decide,by decide,(show y*10^(6-1)=10*(y*10000) by ring).trans_le (Nat.mul_le_mul_left _ h6)⟩
    · exact ⟨by decide,by decide,(show y*10^(5-1)=10*(y*1000) by ring).trans_le (Nat.mul_le_mul_left _ h5)⟩
    · exact ⟨by decide,by decide,(show y*10^(4-1)=10*(y*100) by ring).trans_le (Nat.mul_le_mul_left _ h4)⟩
    · exact ⟨by decide,by decide,(show y*10^(3-1)=10*(y*10) by ring).trans_le (Nat.mul_le_mul_left _ h3)⟩
    · exact ⟨by decide,by decide,(show y*10^(2-1)=10*y by ring).trans_le (Nat.mul_le_mul_left _ hr)⟩
  have pos : 0 < g*r := by omega
  have h : y*10^(j-1)-1 < 10*(g*r) := by omega
  have m := (Nat.div_lt_iff_lt_mul pos).mpr h
  have high : chooseZ y (g*r) j ≤ 10 := m
  have c := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((y*10^(j-1)-1)/(g*r)))
  apply rate_cut (row_layer hk hk' hn ls sh mg ly hi) (tables_checked ls mg ly) jp.1 jp.2.1 (Nat.succ_pos _) high
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]
  exact le_trans (show y*10^(j-1) ≤ (y*10^(j-1)-1)+1 by omega) c
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 1800000 in
section
theorem low_le (w x : ℕ) : lowProduct w x ≤ 9^w := by
  induction w generalizing x with
  | zero => simp [lowProduct]
  | succ w ih =>
    rw [lowProduct,pow_succ']
    exact Nat.mul_le_mul (by omega) (ih _)

theorem not_nines (w x : ℕ) (h : x%10^w+1 < 10^w) :
    9*lowProduct w x ≤ 8*9^w := by
  induction w generalizing x with
  | zero => simp at h
  | succ w ih =>
    rw [pow_succ' 10] at h
    have lift (u : x%10=9) : x/10%10^w+1 < 10^w := by
      rw [←Nat.mod_mul_right_div_self]
      have hr : (x%(10*10^w))%10 = x%10 := Nat.mod_mod_of_dvd x (dvd_mul_right ..)
      omega
    rw [lowProduct,pow_succ 9]
    by_cases u : x%10 = 9
    · rw [u]; have := ih (x/10) (lift u); omega
    · have e := Nat.mul_le_mul (show x%10 ≤ 8 by omega) (low_le w (x/10)); omega

theorem paired_nines (w x : ℕ) (h : x%10^w+1 < 10^w) :
    9*(2*lowProduct w (2*x+1)+lowProduct w x) ≤ 22*9^w := by
  induction w generalizing x with
  | zero => simp at h
  | succ w ih =>
    rw [pow_succ' 10] at h
    have lift (u : x%10=9) : x/10%10^w+1 < 10^w := by
      rw [←Nat.mod_mul_right_div_self]
      have hr : (x%(10*10^w))%10 = x%10 := Nat.mod_mod_of_dvd x (dvd_mul_right ..)
      omega
    rw [lowProduct,lowProduct,pow_succ 9]
    by_cases u : x%10=9
    · rw [u,show (2*x+1)%10=9 by omega,show (2*x+1)/10=2*(x/10)+1 by omega]
      have := ih (x/10) (lift u); omega
    · have d : 2*((2*x+1)%10)+x%10 ≤ 22 := by omega
      have a := Nat.mul_le_mul_left ((2*x+1)%10) (low_le w ((2*x+1)/10))
      have b := Nat.mul_le_mul_left (x%10) (low_le w (x/10))
      have e := Nat.mul_le_mul_right (9^w) d
      rw [Nat.add_mul,Nat.mul_assoc] at e
      omega
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2400000 in
section

theorem initial_le {x a t : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 10)
    (h : x < a*10^t) : digitProd x ≤ (a-1)*9^t := by
  have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^t)).mpr h
  apply (digitProd_suffix_bound x t).trans
  apply Nat.mul_le_mul_right
  rcases Nat.eq_zero_or_pos (x/10^t) with eq|pos
  · rw [eq]; exact (show 1 ≤ a-1 by omega)
  · have sm : x/10^t < 10 := by omega
    rw [digit_step pos,Nat.mod_eq_of_lt sm,Nat.div_eq_of_lt sm]
    simpa [digitProd] using (show x/10^t ≤ a-1 by omega)

theorem ordinary_le (x t : ℕ) (h : x < 10^t) : digitProd x ≤ 9^t := by
  have H := digitProd_suffix_bound x t
  simpa [Nat.div_eq_of_lt h,digitProd] using H

theorem lossTop {x a b t : ℕ} (ha : 2 ≤ a) (h : x+1 < a*10^t)
    (main : digitProd (a-1) ≤ b) (prev : x/10^t < a-1 → 9*digitProd (x/10^t) ≤ 8*b) :
    9*digitProd x ≤ 8*b*9^t := by
  have lt := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^t)).mpr
    (show x < a*10^t by omega)
  by_cases h0 : x/10^t < a-1
  · exact (Nat.mul_le_mul_left 9 (digitProd_suffix_bound x t)).trans (by
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (prev h0))
  have hq : x/10^t=a-1 := by omega
  have w : 10^t≤x := (Nat.one_mul (10^t)).symm.trans_le
    ((Nat.le_div_iff_mul_le (by positivity : 0 < (10:ℕ)^t)).mp (by omega : 1≤x/10^t))
  have he := Nat.div_add_mod' x (10^t)
  rw [hq, Nat.sub_mul,Nat.one_mul] at he
  have l := not_nines t x (by omega)
  rw [split_low_product t x (by omega),hq,←Nat.mul_assoc]
  exact (Nat.mul_le_mul l main).trans_eq (by ring)

theorem loss_initial {x a t : ℕ} (ha : 3 ≤ a) (ha' : a ≤ 10) (h : x+1 < a*10^t) :
    9*digitProd x ≤ 8*(a-1)*9^t := by
  apply lossTop (by omega) h
  · have hp : 0 < a-1 := by omega
    rw [digit_step hp,Nat.mod_eq_of_lt (by omega : a-1 < 10),Nat.div_eq_of_lt (by omega : a-1 < 10)]
    simp [digitProd]
  · intro lt
    have hi := initial_le (x:=x/10^t) (a:=a-1) (t:=0) (by omega) (by omega) (by simpa using lt)
    rw [pow_zero,Nat.mul_one] at hi; omega

theorem loss_quarter {x t : ℕ} (lo : 20*10^t ≤ x) (h : x+1 < 25*10^t) :
    9*digitProd x ≤ 8*8*9^t := by
  apply lossTop (by decide) h (by decide)
  have le := (Nat.le_div_iff_mul_le (by positivity : 0 < (10:ℕ)^t)).mpr lo
  intro lt
  generalize x/10^t=z at *
  interval_cases z <;> decide

/-- The two largest cofactors cannot attain their separate maxima together. -/
theorem two_pair {m t : ℕ} (hm : 0 < m) (h : 2*m+4 < 100*10^t) :
    digitProd (2*m) + digitProd m ≤ 88*9^t := by
  rw [digit_step (by omega : 0 < 2*m), digit_step hm]
  by_cases h9 : m%10=9
  · let u := m/10
    rw [h9,show (2*m)%10=8 by omega,show 2*m/10=2*u+1 by unfold u; omega]
    have hu : u+1 < 5*10^t := by unfold u; omega
    by_cases small : u < 4*10^t
    · have a := initial_le (by decide : 2 ≤ 4) (by decide) small
      have b := initial_le (by decide : 2 ≤ 8) (by decide) (show 2*u+1 < 8*10^t by omega)
      change 8*digitProd (2*u+1)+9*digitProd u ≤ 88*9^t
      omega
    have pos : 0 < (10:ℕ)^t := by positivity
    have u4 : u/10^t=4 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have u9 : (2*u+1)/10^t=9 ∨ (2*u+1)/10^t=8 := by
      have a := (Nat.le_div_iff_mul_le pos).mpr (by omega : 8*10^t≤2*u+1)
      have b := (Nat.div_lt_iff_lt_mul pos).mpr (by omega : 2*u+1 < 10*10^t)
      omega
    have ed := Nat.div_add_mod' u (10^t)
    rw [u4] at ed
    have lp := paired_nines t u (by omega)
    change 8*digitProd (2*u+1)+9*digitProd u ≤ 88*9^t
    rw [split_low_product t (2*u+1) (by omega),split_low_product t u (by omega),u4,
      show digitProd 4 = 4 by decide]
    rcases u9 with h|h <;> rw [h] <;> norm_num [show digitProd 8=8 by decide,show digitProd 9=9 by decide] <;> omega
  · have a := initial_le (by decide : 2 ≤ 5) (by decide) (show m/10 < 5*10^t by omega)
    have b := initial_le (by decide : 2 ≤ 10) (by decide) (show 2*m/10 < 10*10^t by omega)
    have d : (2*m%10)*9+(m%10)*4≤88 := by omega
    have l := Nat.add_le_add (Nat.mul_le_mul_left (2*m%10) b) (Nat.mul_le_mul_left (m%10) a)
    refine l.trans ?_
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ d
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2000000 in
section

def firstTerms (s n : ℕ) := ((groups s).map fun g => digitProd (n/g)).sum

def cap (s a b : ℕ) : ℕ :=
  if s=1 then 72000 else if s=2 then 88000 else
    if s=4 ∧ 8≤a ∧ b=9 then 83556 else 324000

theorem four_pair {n t : ℕ} (hd : 4∣n) (lo : 80*10^t ≤ n) (h : n+4 < 100*10^t)
    (he : n/4%10=9) :
    9*(digitProd n + digitProd (n/2) + digitProd (n/4)) ≤ 8*94*9^t := by
  have m := loss_quarter (t:=t) (show 20*10^t≤n/4 by omega) (by omega)
  have a := loss_initial (by decide : 3 ≤ 10) (by decide) (show n/10+1 < 10*10^t by omega)
  have b := loss_initial (by decide : 3 ≤ 5) (by decide) (show n/2/10+1 < 5*10^t by omega)
  rw [digit_step (show 0<n by omega),digit_step (show 0<n/2 by omega),
    show n%10=6 by omega,show n/2%10=8 by omega]
  omega

/-- The clip always suffices up to the record index. Even when testing
the four final integers of the decade the excess is strictly controlled. -/
theorem cap_valid {n K s a b : ℕ} (ls : legal s) (sh : shape s n) (hn : 0<n)
    (hk : 5≤K) (hu : n<10^K) (ha : a*10^(K-1)≤n) (hb : n/scale s%10=b) :
    81000*firstTerms s n ≤ cap s a b * 9^K + (if n+4<10^K then 0 else 68000*9^K) := by
  have com : ∀ g ∈ groups s, digitProd (n/g) ≤ 9^K := fun g _ =>
    ordinary_le _ _ ((Nat.div_le_self ..).trans_lt hu)
  have all : 81000 * firstTerms s n ≤ 324000 * 9^K := by
    have h1 := ordinary_le n K hu
    have h2 := ordinary_le (n/2) K ((Nat.div_le_self ..).trans_lt hu)
    have h4 := ordinary_le (n/4) K ((Nat.div_le_self ..).trans_lt hu)
    have h8 := ordinary_le (n/8) K ((Nat.div_le_self ..).trans_lt hu)
    rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [firstTerms,groups] <;> omega
  obtain ⟨t,rfl⟩ : ∃ t,K=t+2 := ⟨K-2,by omega⟩
  rw [show t+2-1=t+1 by omega,pow_succ] at ha
  norm_num [pow_add] at hu com all ⊢
  have h1 : digitProd n ≤ 81*9^t := by have := com 1 (by unfold groups; split_ifs <;> simp); rw [Nat.div_one] at this; omega
  have h2 : digitProd (n/2) ≤ 36*9^t := by
    have := initial_le (a:=5) (t:=t+1) (x:=n/2) (by decide) (by decide) (by rw [pow_succ]; omega)
    rw [pow_succ] at this; omega
  have h4 : digitProd (n/4) ≤ 18*9^t := by
    have := initial_le (a:=3) (t:=t+1) (x:=n/4) (by decide) (by decide) (by rw [pow_succ]; omega)
    rw [pow_succ] at this; omega
  unfold cap
  split_ifs with i j k l
  all_goals first
    | exact all.trans (Nat.le_add_right ..)
    | exact all
    | skip
  all_goals try
    subst s
    simp [firstTerms,groups]
    first
    | omega
    | have l1 := loss_initial (a:=10) (t:=t+1) (x:=n) (by decide) (by decide) (by rw [pow_succ]; omega)
      rw [pow_succ] at l1; omega
    | have dv := sh_dvd sh
      have l2 := two_pair (m:=n/2) (t:=t) (by omega) (by omega)
      rw [show 2*(n/2)=n by omega] at l2
      omega
  all_goals
    obtain ⟨rfl,ar,br⟩ : s=4 ∧ 8≤a ∧ b=9 := by assumption
    simp [firstTerms,groups]
    first
    | omega
    | have alo := Nat.mul_le_mul_right (10^t*10) ar
      simp [scale] at hb
      have l4 := four_pair (t:=t) (sh_dvd sh) (by omega) (by omega) (by omega)
      omega
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2500000 in
section
/-- At a leading padding position use the empty product. -/
def headDigit (x : ℕ) := Nat.add (Nat.mod x 10) (Nat.sub 1 x)
def headTwo (x : ℕ) := Nat.mul (headDigit x) (headDigit (Nat.div x 10))
def headFour (x : ℕ) := Nat.mul (headTwo x) (headTwo (Nat.div x 100))
def headEight (x : ℕ) := Nat.mul (headFour x) (headFour (Nat.div x 10000))
def hdProd (x : ℕ) :=
  if Nat.blt x 100 then headTwo x else
  if Nat.blt x 10000 then headFour x else
  if Nat.blt x 100000000 then headEight x else
    Nat.mul (headEight x) (headEight (Nat.div x 100000000))

theorem head_digit (x : ℕ) : digitProd x = headDigit x * digitProd (x/10) := by
  rcases Nat.eq_zero_or_pos x with rfl|hp
  · decide
  rw [digit_step hp]
  rw [headDigit,show Nat.sub 1 x=0 from Nat.sub_eq_zero_of_le hp]; rfl

theorem head_two (x : ℕ) : digitProd x = headTwo x * digitProd (x/100) := by
  rw [head_digit x,head_digit (x/10),Nat.div_div_eq_div_mul,←Nat.mul_assoc]; rfl

theorem head_four (x : ℕ) : digitProd x = headFour x * digitProd (x/10000) := by
  rw [head_two x,head_two (x/100),Nat.div_div_eq_div_mul,←Nat.mul_assoc]; rfl

theorem head_eight (x : ℕ) : digitProd x = headEight x * digitProd (x/100000000) := by
  rw [head_four x,head_four (x/10000),Nat.div_div_eq_div_mul,←Nat.mul_assoc]; rfl

theorem hd_eq {x : ℕ} (hx : x < 10^16) : hdProd x = digitProd x := by
  have z : digitProd 0=1 := by decide
  unfold hdProd
  split_ifs with a b c
  · rw [head_two x,Nat.div_eq_of_lt (Nat.blt_eq.mp a),z,Nat.mul_one]
  · rw [head_four x,Nat.div_eq_of_lt (Nat.blt_eq.mp b),z,Nat.mul_one]
  · rw [head_eight x,Nat.div_eq_of_lt (Nat.blt_eq.mp c),z,Nat.mul_one]
  · rw [head_eight x,head_eight (x/100000000),Nat.div_div_eq_div_mul,
      Nat.div_eq_of_lt (show x < 100000000*100000000 from hx),z,Nat.mul_one]
    rfl
end

def spanMax : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 9^16
  | f+1, l, h =>
    if Nat.blt (Nat.div l 10) (Nat.div h 10) then
      natMax (hdProd h) (Nat.mul 9 (spanMax f (Nat.div l 10) (Nat.sub (Nat.div h 10) 1)))
    else hdProd h

theorem span_bound {l n h : ℕ} (f : ℕ) (hl : l≤n) (hh : n≤h)
    (hx : h < 10^16) : digitProd n ≤ spanMax f l h := by
  induction f generalizing l n h with
  | zero => exact ordinary_le n 16 (hh.trans_lt hx)
  | succ f ih =>
    rw [spanMax]
    by_cases hi : n/10=h/10
    · have ht : digitProd n ≤ hdProd h := by
        rw [hd_eq hx,head_digit n,head_digit h,hi]
        apply Nat.mul_le_mul_right
        change n%10+(1-n) ≤ h%10+(1-h)
        omega
      split_ifs
      · unfold natMax; split <;> first | exact ht | (rename_i H; exact ht.trans (Nat.ble_eq.mp H))
      · exact ht
    · have lo : Nat.div l 10 < Nat.div h 10 := (show l/10 < h/10 by omega)
      rw [if_pos (Nat.blt_eq.mpr lo)]
      have bnd := ih (l:=l/10) (n:=n/10) (h:=h/10-1) (by omega) (by omega) (by omega)
      have r : digitProd n ≤ 9*spanMax f (l/10) (h/10-1) := by
        rw [head_digit n]
        exact Nat.mul_le_mul (show n%10+(1-n)≤9 by omega) bnd
      unfold natMax
      split
      · exact r
      · rename_i H
        exact r.trans (le_of_not_ge (fun h => H (Nat.ble_eq.mpr h)))
end SmallRecords

namespace SmallRecords

def together (s : ℕ) (f : ℕ → ℕ) :=
  if Nat.beq s 1 then f 1 else
  if Nat.beq s 2 then Nat.add (f 1) (f 2) else
  if Nat.beq s 4 then Nat.add (Nat.add (f 1) (f 2)) (f 4) else
  Nat.add (Nat.add (f 1) (f 2)) (Nat.add (f 4) (f 8))

def edge (m l h v : ℕ) :=
  if Nat.blt v (Nat.div m 10) then
    if Nat.beq l 0 then hdProd v else 0
  else Nat.mul (hdProd v) (spanMax 16 l h)

def inv3 (r : ℕ) :=
  Nat.land (Nat.shiftRight 0xf9c005340000000d64001bc00e3400e6c0000000a1c00694009ac00e44000000009400e8c00204004bc000000006c00a04006dc0017400000009a40089c008940046c0000000c9c00a540072c00da4000000095400f2c002a400d7c0000000f6c0078400a9c003f40000000f44002fc00f74000ac00000008dc001940018c003a40000000bd40034c0002400cdc000000088c0082400b3c00cb40000000ea40007c003940032c0000000e7c00b940086c00f84000000081400a2c00a24002dc0000000b0c00be4008bc00c1400000007c40011c0043400bec0000000ddc0091400c2c002640000000db40048c0016400ebc000000074c003240031c002140000000a44004dc001b400b4c00000006fc009b400ccc00b240000000d140020c005240019c0000000cec00d24009fc00df4000000068400bbc00bb40014c000000097c00d7400a4c00a840000000634002ac005c400a5c0000000c4c00aa400dbc000d40000000c240061c002f400d2c00000005bc004b4004ac0008400000008b40066c00344009bc000000056c00b4400e5c009940000000b840039c006b40000c0000000b5c00eb400b8c00c6400000004f400d4c00d4400f5c00000007ec00f0400bdc008f400000004a40043c00754008cc0000000abc00c3400f4c00ee40000000a94007ac0048400b9c000000042c006440063c00e940000000724007fc004d40082c00000003dc00cd40004c0080400000009f40052c0084400e1c00000009cc000a400d1c00ad4000000036400edc00ed400dcc000000065c000f400d6c007640000000314005cc008e40073c000000092c00dc40013c00d5400000009040093c0061400a0c000000029c007d4007cc00d0400000005940098c006640069c000000024c00e64001dc006740000000864006bc009d400c8c000000083c0023400eac0094400000001d4000cc000c400c3c00000004cc0028400efc005d400000001840075c00a74005ac000000079c00f54002cc00bc4000000077400acc007a40087c000000010c009640095c00b74000000040400b1c007f40050c00000000bc000540036c004e400000006d40084c00b6400afc00000006ac003c40009c007b400000000440025c0025400aac000000033c00414000ec004440000000f94008ec00c040041c000000060c001440045c00a3400000005e400c5c00934006ec0000000f1c00af400aec009e4000000027400cac009840037c0000000ecc001e4004fc003540000000544009dc00cf40096c000000051c005540022c006240000000e54003ec003e40091c00000001ac005a40027c002b40000000e0400a7c00d940028c000000047c002d4005ec008a4000000045400dec00ac40055c0000000d8c00c8400c7c0085400000000e400e3c00b14001ec0000000d3c003740068c001c400000003b400b6c00e84007dc000000038c006e4003bc004940000000cc40057c005740078c000000001c007340040c001240000000c7400c0c00f24000fc00000002ec004640077c0071400000002c400f7c00c54003cc0000000bfc00e1400e0c006c40000000ef40002c00ca40005c0000000bac005040081c00034000000022400cfc000740064c00000001fc008740054c003040000000b340070c00704005fc0000000e2c008c40059c00f340000000ae400d9c0011400f0c000000015c005f40090c0058400000001340016c00de40023c0000000a6c0000400 (Nat.mul 10 (Nat.mod r 1000))) 1023

def liftInv (r m u : ℕ) :=
  Nat.mod (Nat.mul u (Nat.sub (Nat.add m 2) (Nat.mod (Nat.mul r u) m))) m

def guess (m t r : ℕ) :=
  let i := inv3 r
  let v := if Nat.ble m 1000 then i else
    let j := liftInv r m i
    if Nat.ble m 1000000 then j else
      let k := liftInv r m j
      if Nat.ble m 1000000000000 then k else liftInv r m k
  Nat.mod (Nat.mul t v) m

def highSide (s m L H t : ℕ) :=
  together s fun g =>
    edge m (Nat.div L g) (Nat.div H g) (Nat.mod (Nat.mul (Nat.div s g) t) m)

def univBound (s m L H t r : ℕ) :=
  let v := guess m t r
  if Nat.beq (Nat.mod (Nat.mul r v) m) t then
    highSide s m (Nat.div L r) (Nat.div H r) v
  else 4*9^15

def fixedSum (s x : ℕ) :=
  together s fun g => hdProd (Nat.div x g)

def fixedBound (s n r : ℕ) :=
  if Nat.beq (Nat.mod n r) 0 then fixedSum s (Nat.div n r) else 0

def resolve (s m v i j : ℕ) :=
  if Nat.blt i j then
    if Nat.beq (Nat.add i 1) j then fixedSum s (Nat.mul s (Nat.add (Nat.mul i m) v))
    else together s fun g =>
      let c := Nat.div s g
      let a := Nat.mul c v
      let b := Nat.div a m
      edge m (Nat.add (Nat.mul c i) b) (Nat.add (Nat.mul c (Nat.sub j 1)) b) (Nat.mod a m)
  else 0

def exactBound (s m L H t r : ℕ) :=
  let v := guess m t r
  if Nat.beq (Nat.mod (Nat.mul r v) m) t then
    let q := Nat.mul s r
    let k := Nat.sub q (Nat.div (Nat.mul q v) m)
    resolve s m v (Nat.div (Nat.sub (Nat.add L k) 1) q) (Nat.div (Nat.add H k) q)
  else 4*9^15

def fourSum (f : ℕ → ℕ) (a : ℕ) :=
  Nat.add (Nat.add (f (Nat.add a 3)) (f (Nat.add a 7)))
    (Nat.add (f (Nat.add a 9)) (f (Nat.add a 11)))

def natRun (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.add (natRun f k) (f k)

def someFour (f : ℕ → ℕ) (a k : ℕ) :=
  if Nat.beq k 0 then 0 else if Nat.beq k 1 then f (Nat.add a 3) else
    if Nat.beq k 2 then Nat.add (f (Nat.add a 3)) (f (Nat.add a 7)) else
    Nat.add (Nat.add (f (Nat.add a 3)) (f (Nat.add a 7))) (f (Nat.add a 9))

/-- Sum over the first k positive units after 1, in chunks of 256. -/
def runUnits (f : ℕ → ℕ) (k : ℕ) :=
  let h := Nat.div k 256
  let b := Nat.mul h 640
  Nat.add (natRun (fun i => natRun (fun j => fourSum f (Nat.add (Nat.mul 640 i) (Nat.mul 10 j))) 64) h)
    (Nat.add (natRun (fun j => fourSum f (Nat.add b (Nat.mul 10 j))) (Nat.div (Nat.mod k 256) 4))
      (someFour f (Nat.mul 10 (Nat.div k 4)) (Nat.mod k 4)))

end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 1800000 in
section

theorem bounded_low (w v : ℕ) (hv : v < 10^(w+1)) :
    lowProduct (w+1) v = if v < 10^w then 0 else digitProd v := by
  have l : lowProduct (w+1) v = v/10^w%10 * lowProduct w v := by
    have a := high_low_product w (v/10^w) (v%10^w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod' v (10^w), low_product_residue] at a
    exact a
  rw [l]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]; simp
  · have pos : 0 < v/10^w := Nat.div_pos (by omega) (by positivity)
    rw [pow_succ' 10] at hv
    have small := (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^w)).mpr hv
    rw [split_low_product w v (by omega),digit_step pos,Nat.div_eq_of_lt small,
        show digitProd 0=1 by decide,Nat.mul_one,Nat.mul_comm]

/-- A fixed low block, a free middle block, and an interval of possible
initial digits. If the divisor is shorter, there is no leading zero. -/
theorem edge_bound {w v d l h e : ℕ} (hw : 1≤w) (hw' : w≤15)
    (res : d%10^w = v) (lo : l ≤ d/10^(w+e)) (hi : d/10^(w+e) ≤ h)
    (hh : h < 10^16) : digitProd d ≤ edge (10^w) l h v * 9^e := by
  obtain ⟨a,rfl⟩ : ∃ a, w=a+1 := ⟨w-1,by omega⟩
  have vv : v < 10^(a+1) := res ▸ Nat.mod_lt _ (by positivity)
  have vx := vv.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : a+1≤16))
  have low := bounded_low a v vv
  rw [←res,low_product_residue,res] at low
  have hp := span_bound 16 lo hi hh
  have nz : 0<(9:ℕ)^e := by positivity
  unfold edge
  have qt : Nat.div (10^(a+1)) 10=10^a := by
    change 10^(a+1)/10=10^a
    rw [pow_succ,Nat.mul_div_cancel _ (by decide)]
  rw [qt]
  by_cases sh : d<10^(a+1)
  · have de := Nat.div_eq_of_lt (sh.trans_le (Nat.pow_le_pow_right (by decide) (by omega : a+1≤a+1+e)))
    rw [de] at lo hp
    have el : l=0 := by omega
    rw [Nat.mod_eq_of_lt sh] at res
    rw [el,show digitProd d=digitProd v by rw [res]]
    have z : 1 ≤ spanMax 16 0 h := by rw [el] at hp; exact hp
    split
    · rw [if_pos (by decide),hd_eq vx]
      exact Nat.le_mul_of_pos_right _ nz
    · rw [hd_eq vx]
      exact (Nat.le_mul_of_pos_right _ z).trans (Nat.le_mul_of_pos_right _ nz)
  have init := prefix_low_bound d (a+1+e) (a+1) (by omega) (by omega)
  rw [low, Nat.add_sub_cancel_left] at init
  by_cases ht : v < 10^a
  · rw [if_pos ht,Nat.mul_zero] at init
    exact init.trans (Nat.zero_le _)
  · rw [if_neg ht] at init
    rw [if_neg (fun h => ht (Nat.blt_eq.mp h)),hd_eq vx]
    exact init.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp)).trans_eq (by change _ = digitProd v * spanMax 16 l h * 9^e; ring))
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2000000 in
section
variable {n w s t r L H e : ℕ}

theorem together_eq (ls : legal s) (f : ℕ → ℕ) :
    together (scale s) f = ((groups s).map f).sum := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [groups,scale,together,Nat.beq_eq,←Nat.add_assoc]

theorem first_le (ls : legal s) (hn : n < 10^15) : firstTerms s n ≤ 4*9^15 := by
  have lim : ∀ g∈groups s, digitProd (n/g) ≤ 9^15 :=
    fun _ _ => ordinary_le _ _ ((Nat.div_le_self ..).trans_lt hn)
  apply (List.sum_le_sum lim).trans
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem scale_facts (ls : legal s) : 0 < scale s ∧ scale s ∣ s ∧ scale s ∣ 10^4 := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fixed_eq (ls : legal s) (hn : n<10^16) :
    fixedSum (scale s) n = firstTerms s n := by
  rw [fixedSum,together_eq ls]
  unfold firstTerms
  apply congrArg List.sum
  exact List.map_congr_left (fun g _ => hd_eq ((Nat.div_le_self n g).trans_lt hn))

theorem fixed_bound (ls : legal s) (hn : n<10^15) (hr : r∣n) :
    firstTerms s (n/r) ≤ fixedBound (scale s) n r := by
  have o : n/r < 10^16 := (Nat.div_le_self n r).trans_lt (hn.trans (by decide))
  unfold fixedBound
  rw [if_pos (show Nat.beq (Nat.mod n r) 0=true from Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hr))]
  exact (fixed_eq ls o).symm.le

theorem hi_bound (ls : legal s) (hw : 1≤w) (hw' : w≤15)
    (dvd : scale s ∣ n) (ht : n/scale s%10^w=t)
    (lo : L ≤ n/10^(w+e)) (hi : n/10^(w+e) ≤ H) (mx : H<10^16) :
    firstTerms s n ≤ highSide (scale s) (10^w) L H t * 9^e := by
  rw [highSide,together_eq ls,←List.sum_map_mul_right]
  apply List.sum_le_sum
  intro g hg
  have dg := (factors ls hg).2.2.2.1
  have eg : n/g=scale s/g*(n/scale s) := by
    rw [Nat.mul_comm,←Nat.mul_div_assoc _ dg,Nat.div_mul_cancel dvd]
  apply edge_bound hw hw'
  · change n/g%10^w=(scale s/g*t)%10^w
    rw [←ht,Nat.mul_mod_mod,eg]
  · rw [Nat.div_right_comm]; exact Nat.div_le_div_right lo
  · rw [Nat.div_right_comm]; exact Nat.div_le_div_right hi
  · exact (Nat.div_le_self ..).trans_lt mx

theorem guess_right (ls : legal s) (dvd : scale s ∣ n) (ht : n/scale s%10^w=t)
    (co : Nat.Coprime r 10) (hr : r∣n)
    (test : (r*guess (10^w) t r)%10^w=t) :
    scale s ∣ n/r ∧ n/r/scale s%10^w = guess (10^w) t r := by
  have cop := (co.pow_right 4).coprime_dvd_right (scale_facts ls).2.2
  have a : r ∣ n/scale s := cop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' dvd])
  have b : scale s ∣ n/r := cop.symm.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hr])
  refine ⟨b,?_⟩
  rw [Nat.div_right_comm]
  have he : r*(n/scale s/r) ≡ r*guess (10^w) t r [MOD 10^w] := by
    rw [Nat.mul_div_cancel' a]
    exact ht.trans test.symm
  have c := Nat.ModEq.cancel_left_of_coprime (co.pow_right w).symm he
  have small : guess (10^w) t r < 10^w := Nat.mod_lt _ (by positivity)
  exact c.trans (Nat.mod_eq_of_lt small)

theorem univ_sound (ls : legal s) (hw : 1≤w) (hw' : w≤15) (hn : n<10^15)
    (dvd : scale s ∣ n) (ht : n/scale s%10^w=t) (co : Nat.Coprime r 10) (hr : r∣n)
    (lo : L ≤ n/10^(w+e)) (hi : n/10^(w+e) ≤ H) (mx : H<10^16) :
    firstTerms s (n/r) ≤ univBound (scale s) (10^w) L H t r * 9^e := by
  unfold univBound
  dsimp only
  split_ifs with test
  · have a := guess_right ls dvd ht co hr (Nat.beq_eq.mp test)
    apply hi_bound ls hw hw' a.1 a.2 _ _ ((Nat.div_le_self H r).trans_lt mx)
    · rw [Nat.div_right_comm]; exact Nat.div_le_div_right lo
    · rw [Nat.div_right_comm]; exact Nat.div_le_div_right hi
  · exact (first_le ls ((Nat.div_le_self _ _).trans_lt hn)).trans (Nat.le_mul_of_pos_right _ (by positivity))
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2000000 in
section

variable {w n i j s z v L H q r t : ℕ}

theorem carry_div (q z w : ℕ) :
    q*z/10^w = q*(z/10^w)+q*(z%10^w)/10^w := by
  conv => lhs; lhs; rhs; rw [←Nat.div_add_mod' z (10^w)]
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.add_comm]

def firstIndex (q m v L : ℕ) := (L+(q-q*v/m)-1)/q
def stopIndex (q m v H : ℕ) := (H+(q-q*v/m))/q

theorem locate (hq : 0 < q) (ht : z%10^w=v)
    (lo : L ≤ q*z/10^w) (hi : q*z/10^w ≤ H) :
    firstIndex q (10^w) v L ≤ z/10^w ∧ z/10^w < stopIndex q (10^w) v H := by
  have hv : v < 10^w := ht ▸ Nat.mod_lt _ (by positivity)
  have c := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^w)).mpr (Nat.mul_lt_mul_of_pos_left hv hq)
  rw [carry_div,ht] at lo hi
  unfold firstIndex stopIndex
  constructor
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,Nat.mul_comm (z/10^w)]
    omega
  · apply Nat.succ_le_iff.mp
    rw [Nat.le_div_iff_mul_le hq,Nat.succ_mul,Nat.mul_comm (z/10^w)]
    omega

theorem scaled_div (ls : legal s) {g : ℕ} (hg : g∈groups s) (z : ℕ) :
    scale s*z/g=scale s/g*z := by
  rw [Nat.mul_comm, Nat.mul_div_assoc _ (factors ls hg).2.2.2.1, Nat.mul_comm]

theorem resolve_bound (ls : legal s) (hw : 1≤w) (hw' : w≤15)
    (hz : scale s*z < 10^16) (ht : z%10^w=v)
    (lo : i ≤ z/10^w) (hi : z/10^w < j) (hj : scale s*j < 10^16) :
    firstTerms s (scale s*z) ≤ resolve (scale s) (10^w) v i j := by
  have a : i<j := by omega
  unfold resolve
  rw [if_pos (Nat.blt_eq.mpr a)]
  split_ifs with h
  · have eq : i+1=j := Nat.beq_eq.mp h
    have r : z=i*10^w+v := by rw [←ht,show i=z/10^w by omega, Nat.div_add_mod']
    change _ ≤ fixedSum (scale s) (scale s*(i*10^w+v))
    rw [←r,fixed_eq ls hz]
  rw [together_eq ls]
  apply List.sum_le_sum
  intro g hg
  let c := scale s/g
  have e : scale s*z/g=c*z := scaled_div ls hg z
  rw [e]
  have p := Nat.mod_lt z (by positivity : 0 < (10:ℕ)^w)
  rw [ht] at p
  have b : c*v/10^w < c := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10:ℕ)^w)).mpr
    (Nat.mul_lt_mul_of_pos_left p (Nat.div_pos
      (Nat.le_of_dvd (scale_facts ls).1 (factors ls hg).2.2.2.1) (factors ls hg).2.2.1))
  have m := Nat.mul_le_mul_left c (show z/10^w ≤ j-1 by omega)
  change _ ≤ edge (10^w) (c*i+c*v/10^w) (c*(j-1)+c*v/10^w) (c*v%10^w)
  rw [←Nat.mul_one (edge ..),←pow_zero 9]
  apply edge_bound hw hw'
  · rw [←ht,Nat.mul_mod_mod]
  · rw [Nat.add_zero,carry_div c z,ht]; exact Nat.add_le_add (Nat.mul_le_mul_left c lo) le_rfl
  · rw [Nat.add_zero,carry_div c z,ht]; exact Nat.add_le_add m le_rfl
  · have jp : 1≤j := by omega
    have cj : c ≤ c*j := Nat.le_mul_of_pos_right c jp
    have cl : c*j<10^16 := (Nat.mul_le_mul_right j (Nat.div_le_self _ _)).trans_lt hj
    rw [Nat.mul_sub,pow_zero,Nat.mul_one]; omega
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2000000 in
section

variable {w s n L H r t : ℕ}

theorem scale_max (ls : legal s) : scale s ≤ 8 := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem index_max {q m v : ℕ} (hq : 0 < q) (h : H < 10^15) :
    stopIndex q m v H ≤ 10^15 := by
  have e : H≤H*q := Nat.le_mul_of_pos_right H hq
  have sub := Nat.sub_le q (q*v/m)
  apply le_trans _ (show H+1≤10^15 by omega)
  unfold stopIndex
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,Nat.succ_mul]; omega

theorem exact_sound (ls : legal s) (hw : 1≤w) (hw' : w≤15) (hn : n<10^15)
    (dvd : scale s ∣ n) (ht : n/scale s%10^w=t) (co : Nat.Coprime r 10) (hr : r∣n)
    (lo : L ≤ n/10^w) (hi : n/10^w ≤ H) (mx : H<10^15) :
    firstTerms s (n/r) ≤ exactBound (scale s) (10^w) L H t r := by
  unfold exactBound
  dsimp only
  split_ifs with test
  · let b := scale s
    let q := b*r
    let z := n/r/b
    let v := guess (10^w) t r
    have a := guess_right ls dvd ht co hr (Nat.beq_eq.mp test)
    have bq : b*z=n/r := Nat.mul_div_cancel' a.1
    have qp : 0<q := Nat.mul_pos (scale_facts ls).1 (by have := (unit_iff r).mp co; omega)
    have eq : q*z=n := by unfold q; rw [Nat.mul_comm b r,Nat.mul_assoc,bq,Nat.mul_div_cancel' hr]
    have ind := locate (L:=L) (H:=H) qp a.2 (by exact eq.symm ▸ lo) (by exact eq.symm ▸ hi)
    have sm : b*z<10^16 := bq.trans_lt ((Nat.div_le_self ..).trans_lt (hn.trans (by decide)))
    have bound : b*stopIndex q (10^w) v H < 10^16 :=
      (Nat.mul_le_mul (scale_max ls) (index_max qp mx)).trans_lt (by decide)
    rw [←bq]
    exact resolve_bound ls hw hw' sm a.2 ind.1 ind.2 bound
  · exact first_le ls ((Nat.div_le_self n r).trans_lt hn)

theorem locate_n (ls : legal s)
    (dvd : scale s ∣ n) (ht : n/scale s%10^w=t)
    (lo : L ≤ n/10^w) (hi : n/10^w ≤ H) :
    firstIndex (scale s) (10^w) t L ≤ n/scale s/10^w ∧
    n/scale s/10^w < stopIndex (scale s) (10^w) t H :=
  locate (scale_facts ls).1 ht (by rwa [Nat.mul_div_cancel' dvd]) (by rwa [Nat.mul_div_cancel' dvd])

theorem unique_n (ls : legal s)
    (dvd : scale s ∣ n) (ht : n/scale s%10^w=t)
    (lo : L ≤ n/10^w) (hi : n/10^w ≤ H)
    (uniq : stopIndex (scale s) (10^w) t H ≤ firstIndex (scale s) (10^w) t L + 1) :
    n = scale s*(firstIndex (scale s) (10^w) t L*10^w+t) := by
  have a := locate_n ls dvd ht lo hi
  have e : firstIndex (scale s) (10^w) t L = n/scale s/10^w := by omega
  rw [e,←ht,Nat.div_add_mod',Nat.mul_div_cancel' dvd]
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2200000 in
section

def unitR (i : ℕ) := (i/4)*10 + (i%4)*2 + (i%4/2)*2 + 1

theorem ur_unit (i : ℕ) : Nat.Coprime (unitR i) 10 := by
  rw [unit_iff]; unfold unitR
  have := Nat.mod_lt i (by decide : 0<4)
  generalize i%4=a at *
  interval_cases a <;> omega

theorem ur_next {i r : ℕ} (lo : unitR i ≤ r) (hi : r < unitR (i+1))
    (hr : Nat.Coprime r 10) : r = unitR i := by
  rw [unit_iff] at hr
  unfold unitR at *
  have := Nat.mod_lt i (by decide : 0<4)
  rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with h|h|h|h <;> omega

theorem nat_run_eq (f : ℕ → ℕ) (k : ℕ) : natRun f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [natRun]
  | succ k ih => rw [natRun, sum_range_succ,ih]; rfl

theorem range_blocks (k b : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (k*b), f i) = ∑ i ∈ range k, ∑ j ∈ range b, f (i*b+j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem partial_sum (f : ℕ → ℕ) (i n : ℕ) (hn : n<4) :
    (∑ j ∈ range n, f (unitR (i*4+j+1))) = someFour f (10*i) n := by
  have a : unitR (i*4+0+1)=10*i+3 := by unfold unitR; omega
  have b : unitR (i*4+1+1)=10*i+7 := by unfold unitR; omega
  have c : unitR (i*4+2+1)=10*i+9 := by unfold unitR; omega
  interval_cases n <;> simp only [sum_range_succ,sum_range_zero,a,b,c,zero_add] <;> rfl

theorem whole_sum (f : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ range 4, f (unitR (i*4+j+1))) = fourSum f (10*i) := by
  rw [sum_range_succ,partial_sum f i 3 (by decide),
    show unitR (i*4+3+1)=10*i+11 by unfold unitR; omega]
  change f (10*i+3)+f (10*i+7)+f (10*i+9)+f (10*i+11)=
    f (10*i+3)+f (10*i+7)+(f (10*i+9)+f (10*i+11))
  rw [Nat.add_assoc (_+_)]

theorem run_units_eq (f : ℕ → ℕ) (k : ℕ) :
    runUnits f k = ∑ i ∈ range k, f (unitR (i+1)) := by
  have a : (∑ i ∈ range k, f (unitR (i+1))) =
      (∑ i ∈ range (k/4), fourSum f (10*i)) + someFour f (10*(k/4)) (k%4) := by
    conv => lhs; arg 1; arg 1; rw [←Nat.div_add_mod' k 4]
    rw [sum_range_add,range_blocks (k/4) 4,partial_sum _ _ _ (by omega)]
    simp only [whole_sum]
  rw [a]
  have block : k/4=k/256*64+k%256/4 := by omega
  conv => rhs; lhs; arg 1; arg 1; rw [block]
  rw [sum_range_add,range_blocks (k/256) 64]
  unfold runUnits
  dsimp only
  change natRun _ _ + (natRun _ _ + someFour f (10*(k/4)) (k%4)) = _
  rw [←Nat.add_assoc]
  congr 1
  simp only [nat_run_eq]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact congrArg (fourSum f) (show 640*i+10*j=10*(i*64+j) by omega)
  · refine sum_congr rfl fun j _ => ?_
    exact congrArg (fourSum f) (show k/256*640+10*j=10*(k/256*64+j) by omega)

end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 1900000 in
section

def rowRest (n g R : ℕ) :=
  ∑ q ∈ row n g with g*R ≤ q, digitProd (n/q)

def rest (s n R : ℕ) :=
  ((groups s).map (fun g => rowRest n g R)).sum

def unitPart (s n : ℕ) :=
  ((groups s).map (fun g => unitSum (n/g))).sum

variable {n s g K y R : ℕ}

theorem all_rows (hn : 0<n) (ls : legal s) (sh : shape s n) :
    unitPart s n = rest s n 1 := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have F := factors ls hg
  have gd := F.2.2.2.1.trans (F.2.2.2.2.trans (sh_dvd sh))
  rw [←row_value hn gd,rowRest]
  have h : (row n g).filter (fun q => g*1 ≤ q) = row n g :=
    filter_true_of_mem (fun q hq => by
      rw [Nat.mul_one]
      exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (row_dvd hq) hn) (row_mult hq))
  rw [h]

theorem row_step (n g i : ℕ) (gp : 0<g) :
    rowRest n g (unitR i) ≤ (if unitR i∣n then digitProd (n/unitR i/g) else 0) +
        rowRest n g (unitR (i+1)) := by
  let a := g*unitR i
  let b := g*unitR (i+1)
  have split (q : ℕ) (hq : q∈row n g) (lo : a ≤ q) (hi : q<b) : q=a := by
    have r : q/g=unitR i := ur_next
      ((Nat.le_div_iff_mul_le gp).mpr (by rw [Nat.mul_comm]; exact lo))
      ((Nat.div_lt_iff_lt_mul gp).mpr (by rw [Nat.mul_comm]; exact hi)) (row_unit hq)
    exact (Nat.mul_div_cancel' (row_mult hq)).symm.trans (congrArg (g*·) r)
  rw [rowRest,rowRest,sum_filter,sum_filter]
  calc
    _ ≤ ∑ q ∈ row n g, ((if a=q then digitProd (n/q) else 0)+
        (if b ≤ q then digitProd (n/q) else 0)) := by
      refine sum_le_sum fun q hq => ?_
      by_cases h : b≤q
      · rw [if_pos h]; split_ifs <;> omega
      by_cases l : g*unitR i≤q
      · rw [if_pos l,if_pos (split q hq l (by omega)).symm]
        exact Nat.le_add_right ..
      · rw [if_neg l]; exact Nat.zero_le _
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq]
      apply Nat.add_le_add_right
      by_cases h : a∈row n g
      · have dv : unitR i∣n := (dvd_mul_left (unitR i) g).trans (row_dvd h)
        rw [if_pos h,if_pos dv,Nat.div_div_eq_div_mul,Nat.mul_comm (unitR i)]
      · rw [if_neg h]; exact Nat.zero_le _

theorem rest_step (n i : ℕ) (ls : legal s) :
    rest s n (unitR i) ≤ (if unitR i∣n then firstTerms s (n/unitR i) else 0) +
        rest s n (unitR (i+1)) := by
  have h := List.sum_le_sum (l:=groups s) (fun g hg => row_step n g i (factors ls hg).2.2.1)
  rw [List.sum_map_add] at h
  unfold rest firstTerms
  split_ifs with d
  · simpa only [if_pos d] using h
  · simpa [d] using h

theorem advance (hn : 0<n) (ls : legal s) (sh : shape s n)
    (B : ℕ → ℕ) (e : ℕ)
    (ok : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ B r*9^e)
    (k : ℕ) :
    unitPart s n ≤ firstTerms s n + runUnits B k * 9^e + rest s n (unitR (k+1)) := by
  rw [run_units_eq]
  induction k with
  | zero =>
    rw [sum_range_zero,zero_mul,add_zero,all_rows hn ls sh]
    simpa only [show unitR 0=1 by decide,one_dvd,if_true,Nat.div_one] using rest_step n 0 ls
  | succ k ih =>
    have step := rest_step n (k+1) ls
    have h : rest s n (unitR (k+1)) ≤ B (unitR (k+1))*9^e + rest s n (unitR (k+1+1)) := by
      refine step.trans (Nat.add_le_add_right ?_ _)
      split_ifs with d
      · exact ok _ (ur_unit _) d
      · exact Nat.zero_le _
    rw [sum_range_succ,Nat.add_mul]
    omega

def tailTotal (s y R : ℕ) :=
  together (scale s) (fun g => tailRate s g y R)

theorem tail_total (hk : 5≤K) (hk' : K≤15) (hn : 0<n)
    (ls : legal s) (sh : shape s n) (ly : zone y)
    (hi : n<y*10^(K-1)) (hr : y ≤ R) :
    81000*rest s n R ≤ tailTotal s y R*9^K := by
  rw [tailTotal,together_eq ls,rest,←List.sum_map_mul_left,←List.sum_map_mul_right]
  refine List.sum_le_sum fun g hg => tail_sound hk hk' hn ls sh hg ly hi ?_
  exact hr.trans (Nat.le_mul_of_pos_left _ (factors ls hg).2.2.1)
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2000000 in
section

variable {s n K y R g T : ℕ}

def tinyTop (n R g : ℕ) := spanMax 16 0 (n/(g*R))

def cardTest (s n T : ℕ) :=
  Nat.blt (39*n) (s*(T+1)^4) || Nat.blt (6884*n) (s*(T+1)^5)

theorem row_limit (hk : 5≤K) (hk' : K≤15) (hn : 0<n) (hn' : n<10^15)
    (ls : legal s) (sh : shape s n) (mg : g∈groups s) (ly : zone y)
    (hi : n<y*10^(K-1)) (rp : 0<R) (h : cardTest s n T = true) :
    rowRest n g R ≤ T * tinyTop n R g := by
  have A := row_layer hk hk' hn ls sh mg ly hi
  have c : (row n g).card ≤ T := by
    by_contra! gt
    simp only [cardTest,Bool.or_eq_true,Nat.blt_eq] at h
    rcases h with h|h
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left s (Nat.pow_le_pow_left gt 4)).trans A.card.1)) h
    · exact (not_lt_of_ge ((Nat.mul_le_mul_left s (Nat.pow_le_pow_left gt 5)).trans A.card.2)) h
  unfold rowRest
  have b := (card_filter_le (row n g) (fun q => g*R ≤ q)).trans c
  refine (sum_le_card_nsmul _ _ (tinyTop n R g) ?_).trans ?_
  · intro q hq
    exact span_bound 16 (Nat.zero_le _) (Nat.div_le_div_left (mem_filter.mp hq).2
      (Nat.mul_pos (factors ls mg).2.2.1 rp))
      ((Nat.div_le_self n (g*R)).trans_lt (hn'.trans (by decide)))
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ b

def topRate (s n R : ℕ) := 81000*together (scale s) (tinyTop n R)

def smallTailTest (s n R a b : ℕ) : Bool :=
  Nat.blt a b && cardTest s n ((b-1-a)/topRate s n R)

theorem small_tail (hk : 5≤K) (hk' : K≤15) (hn : 0<n) (hn' : n<10^15)
    (ls : legal s) (sh : shape s n) (ly : zone y)
    (hi : n<y*10^(K-1)) (rp : 0<R) {a b : ℕ} (h : smallTailTest s n R a b = true) :
    a+81000*rest s n R < b := by
  simp only [smallTailTest,Bool.and_eq_true,Nat.blt_eq] at h
  let T := (b-1-a)/topRate s n R
  have p : rest s n R ≤ T*together (scale s) (tinyTop n R) := by
    rw [together_eq ls,←List.sum_map_mul_left]
    exact List.sum_le_sum (fun _ mg => row_limit hk hk' hn hn' ls sh mg ly hi rp h.2)
  have u : 81000*rest s n R ≤ b-1-a := by
    refine (Nat.mul_le_mul_left _ p).trans ?_
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ (topRate s n R)
  omega
end
end SmallRecords

namespace SmallRecords

def band (a : ℕ) : ℕ :=
  if a=1 then 2 else if a≤3 then 4 else if a=4 then 5 else
  if a≤6 then 7 else if a≤8 then 9 else 10

def budget (s a : ℕ) : ℕ :=
  if s=5 then if a=1 then 18450 else if a<5 then 39510 else 57550
  else if s=16 then if a=1 then 32400 else 83555
  else if a=1 then 36450 else 94000

def maxRun (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => natMax (maxRun f k) (f k)

def joint (b m L H t room : ℕ) :=
  let d := highSide b m L H t
  if 1 < b ∧ 1 ≤ room ∧ 10*b ≤ L then
    natMin d (maxRun (fun u => highSide b (10*m) (L/10) (H/10) (u*m+t)) 10)
  else d

def pay (c j i d : ℕ) (f : ℕ → ℕ) :=
  natMin (81000*d) (c*9^j) + 81000*runUnits f (i-1)

def tableFit (s a j i v : ℕ) : Bool :=
  Nat.ble (band a) (unitR i) &&
  Nat.blt (v+tailTotal s (band a) (unitR i)*9^j) (budget s a*9^j)

def uniFit (s a b p x t w j i : ℕ) :=
  let m := 10^w
  let h := j-(x+w)
  let L := p*10^h
  let H := (p+1)*10^h-1
  let d := joint (scale s) m L H t h
  tableFit s a j i (pay (cap s a b) j i d (univBound (scale s) m L H t))

def fixedFit (s a b j i n : ℕ) (tiny : Bool) :=
  let v := pay (cap s a b) j i (fixedSum (scale s) n) (fixedBound (scale s) n)
  if tiny then Nat.ble 1 i && smallTailTest s n (unitR i) v (budget s a*9^j)
  else tableFit s a j i v

def exactFit (s a b p x t w j i : ℕ) (tiny : Bool) :=
  let m := 10^w
  let h := j-(x+w)
  let L := p*10^h
  let H := (p+1)*10^h-1
  let u := firstIndex (scale s) m t L
  let v := stopIndex (scale s) m t H
  if Nat.ble v u then true else
  if Nat.ble v (u+1) then fixedFit s a b j i (scale s*(u*m+t)) tiny else
  let f := exactBound (scale s) m L H t
  tableFit s a j i (pay (cap s a b) j i (f 1) f)

end SmallRecords

namespace SmallRecords

/-- The two outside blocks specify an interval for n and a congruence
for n divided by the scale. The intervening digits need not be known. -/
structure Cell where
  p : ℕ
  x : ℕ
  t : ℕ
  w : ℕ
  lo : ℕ
  hi : ℕ

def nextCell (z : Cell) := {z with lo := z.lo+1}

def subCell (z : Cell) (high : Bool) (d l h : ℕ) : Cell :=
  if high then ⟨z.p*10+d,z.x+1,z.t,z.w,l,h⟩
  else ⟨z.p,z.x,z.t+10^z.w*d,z.w+1,l,h⟩

def across (f : ℕ → ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0, z => some z
  | k+1, z => (f k z).bind (across f k)

def cutWord (n : ℕ) : ℕ × ℕ :=
  if Nat.beq (n%2) 0 then (n/2%128,n/256) else (n/2%16384,n/32768)

inductive Cmd where
  | one (i : ℕ) (tiny : Bool) (rest : ℕ)
  | all (i rest : ℕ)
  | fork (high : Bool) (skip i rest : ℕ)

def readCmd (bits : ℕ) : Cmd :=
  if Nat.beq (bits%2) 0 then .one 0 false (bits/2) else
  if Nat.beq (bits%4) 1 then
    let k := cutWord (bits/4)
    .one k.1 false k.2
  else if Nat.beq (bits%8) 3 then
    let k := cutWord (bits/8)
    .one k.1 true k.2
  else if Nat.beq (bits%16) 7 then
    let k := cutWord (bits/16)
    .all k.1 k.2
  else
    let b := Nat.beq (bits/16%2) 1
    let v := bits/32%16
    if Nat.beq v 0 then .fork b 0 0 (bits/512)
    else
      let k := cutWord (bits/512)
      .fork b v k.1 k.2

def forkFit (s a b : ℕ) (z : Cell) (skip i : ℕ) : Bool :=
  Nat.blt (z.x+z.w) z.lo &&
   (Nat.beq skip 0 || uniFit s a b z.p z.x z.t z.w (z.lo+skip) i)

def forkTop (z : Cell) (skip : ℕ) :=
  if Nat.beq skip 0 then z.hi else z.lo+skip-1

def verify (s a b : ℕ) : ℕ → Cell → ℕ → Option ℕ
  | 0, _, _ => none
  | f+1, z, bits =>
    if Nat.blt z.hi z.lo then some bits else
    match readCmd bits with
    | .one i t u =>
      if exactFit s a b z.p z.x z.t z.w z.lo i t then verify s a b f (nextCell z) u else none
    | .all i u =>
      if uniFit s a b z.p z.x z.t z.w z.lo i then some u else none
    | .fork high m i u =>
      if forkFit s a b z m i then
        across (fun d => verify s a b f (subCell z high d z.lo (forkTop z m))) 10 u
      else none

def verifyOK (s a b p x t w l h bits : ℕ) :=
  (verify s a b 32 ⟨p,x,t,w,l,h⟩ bits).isSome

end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 1800000 in
section

structure Region (s a b n K : ℕ) : Prop where
  kl : 5 ≤ K
  kh : K ≤ 15
  np : 0 < n
  nk : n < 10^K
  ls : legal s
  sh : shape s n
  la : a*10^(K-1) ≤ n
  hi : n < band a*10^(K-1)
  dig : n/scale s%10 = b

structure Inside (s n K : ℕ) (z : Cell) : Prop where
  left : z.lo ≤ K
  right : K ≤ z.hi
  gap : z.x+z.w ≤ z.lo
  low : 1 ≤ z.w
  top : n/10^(K-z.x) = z.p
  rem : n/scale s%10^z.w = z.t

def bonus (n K : ℕ) := if n+4 < 10^K then 0 else 68000*9^K

def Wins (s a n K : ℕ) : Prop :=
  81000*unitPart s n < budget s a*9^K + bonus n K

def lower (z : Cell) (j : ℕ) := z.p*10^(j-(z.x+z.w))
def upper (z : Cell) (j : ℕ) := (z.p+1)*10^(j-(z.x+z.w))-1

variable {s a b n K j w t L H e : ℕ} {z : Cell}

theorem band_zone (a : ℕ) : zone (band a) := by
  unfold zone band; split_ifs <;> omega

theorem Region.sz (C : Region s a b n K) : n<10^15 :=
  C.nk.trans_le (Nat.pow_le_pow_right (by decide) C.kh)

theorem Region.dv (C : Region s a b n K) : scale s∣n :=
  (scale_facts C.ls).2.1.trans (sh_dvd C.sh)

theorem Inside.width (C : Region s a b n K) (Z : Inside s n K z) : z.w≤15 := by
  have := Z.gap; have := Z.left; have := C.kh; omega

theorem slice (C : Region s a b n K) (Z : Inside s n K z) (jl : z.lo≤j) (jh : j≤K) :
    lower z j ≤ n/10^(z.w+(K-j)) ∧ n/10^(z.w+(K-j)) ≤ upper z j ∧ upper z j < 10^15 := by
  let h := j-(z.x+z.w)
  have g := Z.gap
  have r : n/10^(z.w+(K-j))/10^h = z.p := by
    rw [Nat.div_div_eq_div_mul,←pow_add,show z.w+(K-j)+h=K-z.x by unfold h; omega,Z.top]
  have lp := Nat.div_mul_le_self (n/10^(z.w+(K-j))) (10^h)
  have rp := (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^h)).mp
    (Nat.lt_succ_self (n/10^(z.w+(K-j))/10^h))
  rw [r] at lp rp
  have smaller : z.p < 10^z.x := by
    rw [←Z.top,Nat.div_lt_iff_lt_mul (by positivity),←pow_add,Nat.add_sub_of_le (by omega : z.x≤K)]
    exact C.nk
  have q := (Nat.mul_le_mul_right (10^h) (show z.p+1 ≤ 10^z.x by omega))
  rw [←pow_add] at q
  have mx := q.trans (Nat.pow_le_pow_right (by decide) (show z.x+h≤15 by
    have := C.kh; unfold h; omega))
  unfold lower upper
  exact ⟨lp,Nat.le_sub_one_of_lt rp,show (z.p+1)*10^h-1 < 10^15 by omega⟩

theorem low_lift {x : ℕ} (ht : x%10^w=t) :
    ∃ d, d<10 ∧ x%10^(w+1)=d*10^w+t := by
  let v := x%10^(w+1)
  have h : v < 10*10^w := by rw [←pow_succ']; exact Nat.mod_lt _ (by positivity)
  have low : v%10^w=t := by
    unfold v; rw [pow_succ,Nat.mod_mod_of_dvd _ (dvd_mul_right ..),ht]
  exact ⟨v/10^w,(Nat.div_lt_iff_lt_mul (by positivity)).mpr h,
    (show v=v/10^w*10^w+t by rw [←low,Nat.div_add_mod'])⟩

theorem max_run_le (f : ℕ → ℕ) {i k : ℕ} (hi : i<k) : f i ≤ maxRun f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [maxRun,natMax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · have := ih lt; split_ifs with h
      · exact this.trans (Nat.ble_eq.mp h)
      · exact this
    · split_ifs with h
      · exact le_rfl
      · exact le_of_not_ge (fun a => h (Nat.ble_eq.mpr a))

theorem joint_sound (C : Region s a b n K) (Z : Inside s n K z) (jl : z.lo≤j) (jh : j≤K) :
    firstTerms s n ≤ joint (scale s) (10^z.w) (lower z j) (upper z j) z.t (j-(z.x+z.w))*9^(K-j) := by
  obtain ⟨lo,hi,mx⟩ := slice C Z jl jh
  have base := hi_bound C.ls Z.low (Inside.width C Z) C.dv Z.rem lo hi (mx.trans (by decide))
  unfold joint
  dsimp only
  split_ifs with h
  · unfold natMin
    split
    · exact base
    obtain ⟨u,hu,v⟩ := low_lift Z.rem
    have g : z.w+1≤15 := by have := C.kh; omega
    have eq : n/10^(z.w+(K-j))/10 = n/10^(z.w+1+(K-j)) := by
      rw [Nat.div_div_eq_div_mul,←pow_succ,show z.w+(K-j)+1=z.w+1+(K-j) by omega]
    have l := Nat.div_le_div_right (c:=10) lo
    have r := Nat.div_le_div_right (c:=10) hi
    rw [eq] at l r
    have bound := hi_bound C.ls (Nat.succ_pos _) g C.dv v l r
      ((Nat.div_le_self ..).trans_lt (mx.trans (by decide)))
    rw [pow_succ' 10 z.w] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (max_run_le (fun u => highSide (scale s) (10*10^z.w) (lower z j/10) (upper z j/10) (u*10^z.w+z.t)) hu))
  · exact base
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2200000 in
section
variable {s a b n K j e i d : ℕ} {B : ℕ → ℕ}

theorem payment (C : Region s a b n K) (eq : j+e=K) (ip : 1 ≤ i)
    (base : firstTerms s n ≤ d*9^e)
    (yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ B r*9^e) :
    81000*unitPart s n ≤ pay (cap s a b) j i d B*9^e + 81000*rest s n (unitR i) + bonus n K := by
  have parts := advance C.np C.ls C.sh B e yes (i-1)
  rw [Nat.sub_add_cancel ip] at parts
  have h : 81000*firstTerms s n ≤ natMin (81000*d) (cap s a b*9^j)*9^e+bonus n K := by
    unfold natMin
    split
    · rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ base).trans (Nat.le_add_right ..)
    · rw [Nat.mul_assoc,←pow_add,eq]
      exact cap_valid C.ls C.sh C.np C.kl C.nk C.la C.dig
  unfold pay
  rw [Nat.add_mul,Nat.mul_assoc 81000 (runUnits ..)]
  omega

theorem table_sound (C : Region s a b n K) (eq : j+e=K)
    (base : firstTerms s n ≤ d*9^e)
    (yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ B r*9^e)
    (ok : tableFit s a j i (pay (cap s a b) j i d B) = true) :
    Wins s a n K := by
  simp only [tableFit,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at ok
  have ip : 1 ≤ i := by
    by_contra! h
    have m := ok.1
    rw [show i=0 by omega,show unitR 0=1 by decide] at m
    have := band_zone a; unfold zone at this; omega
  have tail := tail_total C.kl C.kh C.np C.ls C.sh (band_zone a) C.hi ok.1
  have up := Nat.mul_lt_mul_of_pos_right ok.2 (by positivity : 0 < (9:ℕ)^e)
  rw [Nat.add_mul,Nat.mul_assoc (tailTotal ..),Nat.mul_assoc (budget ..),←pow_add,eq] at up
  unfold Wins
  exact (payment C eq ip base yes).trans_lt
    (Nat.add_lt_add_right (lt_of_le_of_lt (Nat.add_le_add_left tail _) up) _)

theorem fixed_sound (C : Region s a b n K) {tiny : Bool}
    (ok : fixedFit s a b K i n tiny = true) : Wins s a n K := by
  have eq : K+0=K := rfl
  have base : firstTerms s n ≤ fixedSum (scale s) n*9^0 := by
    rw [fixed_eq C.ls (C.sz.trans (by decide)),pow_zero,Nat.mul_one]
  have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ fixedBound (scale s) n r*9^0 :=
    fun r _ hd => by rw [pow_zero,Nat.mul_one]; exact fixed_bound C.ls C.sz hd
  unfold fixedFit at ok
  dsimp only at ok
  split_ifs at ok
  · simp only [Bool.and_eq_true,Nat.ble_eq] at ok
    have r : 0 < unitR i := by unfold unitR; omega
    have hl := small_tail C.kl C.kh C.np C.sz C.ls C.sh (band_zone a) C.hi r ok.2
    have u := payment C eq ok.1 base yes
    rw [pow_zero,Nat.mul_one] at u
    exact u.trans_lt (Nat.add_lt_add_right hl _)
  · exact table_sound C eq base yes ok

end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 1800000 in
section
variable {s a b n K i j : ℕ} {z : Cell}

theorem uni_sound (C : Region s a b n K) (Z : Inside s n K z)
    (jl : z.lo ≤ j) (jh : j ≤ K)
    (ok : uniFit s a b z.p z.x z.t z.w j i = true) : Wins s a n K := by
  obtain ⟨lo,hi,mx⟩ := slice C Z jl jh
  let F := univBound (scale s) (10^z.w) (lower z j) (upper z j) z.t
  have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ F r*9^(K-j) := fun _ co hr =>
    univ_sound C.ls Z.low (Inside.width C Z) C.sz C.dv Z.rem co hr lo hi (mx.trans (by decide))
  exact table_sound C (Nat.add_sub_of_le jh) (joint_sound C Z jl jh) yes ok

theorem ex_sound (C : Region s a b n K) (Z : Inside s n K z) {tiny : Bool}
    (ok : exactFit s a b z.p z.x z.t z.w K i tiny = true) : Wins s a n K := by
  obtain ⟨lo,hi,mx⟩ := slice C Z Z.left le_rfl
  rw [Nat.sub_self,Nat.add_zero] at lo hi
  have m := locate_n C.ls C.dv Z.rem lo hi
  let L := lower z K
  let H := upper z K
  let u := firstIndex (scale s) (10^z.w) z.t L
  let v := stopIndex (scale s) (10^z.w) z.t H
  let f := exactBound (scale s) (10^z.w) L H z.t
  change (if Nat.ble v u then true else if Nat.ble v (u+1) then
      fixedFit s a b K i (scale s*(u*10^z.w+z.t)) tiny else
      tableFit s a K i (pay (cap s a b) K i (f 1) f)) = true at ok
  split_ifs at ok with h h'
  · exact False.elim ((not_lt_of_ge (Nat.ble_eq.mp h)) (m.1.trans_lt m.2))
  · have E : n = scale s*(u*10^z.w+z.t) := unique_n C.ls C.dv Z.rem lo hi (Nat.ble_eq.mp h')
    rw [←E] at ok
    exact fixed_sound C ok
  · have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ f r*9^0 := by
      intro r co hr
      rw [pow_zero,Nat.mul_one]
      exact exact_sound C.ls Z.low (Inside.width C Z) C.sz C.dv Z.rem co hr lo hi mx
    have base := yes 1 (by decide) (one_dvd _)
    rw [Nat.div_one] at base
    exact table_sound C (show K+0=K from rfl) base yes ok

end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 1800000 in
section
variable {s a b n K i j m z0 : ℕ} {z : Cell}

theorem sub_inside (Z : Inside s n K z) (high : Bool) (room : z.x+z.w < z.lo)
    (lo : z.lo ≤ j) (kl : j ≤ K) (kh : K ≤ m) :
    ∃ d, d<10 ∧ Inside s n K (subCell z high d j m) := by
  cases high
  · obtain ⟨d,hd,eq⟩ := low_lift Z.rem
    refine ⟨d,hd,kl,kh,?_,?_,Z.top,?_⟩
    · change z.x+(z.w+1) ≤ j; omega
    · exact Nat.succ_pos _
    · change n/scale s%10^(z.w+1) = z.t+10^z.w*d
      rw [eq,Nat.mul_comm d,Nat.add_comm]
  · let u := n/10^(K-(z.x+1))
    have eq : u/10=z.p := by
      unfold u
      rw [Nat.div_div_eq_div_mul,←pow_succ,show K-(z.x+1)+1=K-z.x by omega,Z.top]
    refine ⟨u%10,Nat.mod_lt _ (by decide),kl,kh,?_,Z.low,?_,Z.rem⟩
    · change z.x+1+z.w ≤ j; omega
    · change u=z.p*10+u%10
      rw [←eq,Nat.div_add_mod']

theorem trimmer (C : Region s a b n K) (Z : Inside s n K z)
    (fit : forkFit s a b z m i=true) :
    Wins s a n K ∨ (z.x+z.w < z.lo ∧ K ≤ forkTop z m) := by
  simp only [forkFit,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true,Nat.beq_eq] at fit
  by_cases em : m=0
  · exact Or.inr ⟨fit.1,by simpa [forkTop,em] using Z.right⟩
  by_cases big : z.lo+m ≤ K
  · exact Or.inl (uni_sound C Z (by omega) big (fit.2.resolve_left em))
  · exact Or.inr ⟨fit.1,by rw [forkTop,if_neg (fun h => em (Nat.beq_eq.mp h))]; omega⟩

theorem across_ok {f : ℕ → ℕ → Option ℕ} {k bits u d : ℕ}
    (h : across f k bits = some u) (hd : d<k) :
    ∃ inp out, f d inp = some out := by
  induction k generalizing bits with
  | zero => omega
  | succ k ih =>
    rw [across,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,rest⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with small|rfl
    · exact ih rest small
    · exact ⟨_,_,hv⟩

theorem verify_sound (C : Region s a b n K) (Z : Inside s n K z)
    {f bits u : ℕ} (h : verify s a b f z bits = some u) : Wins s a n K := by
  induction f generalizing z bits u with
  | zero => simp [verify] at h
  | succ f ih =>
    rw [verify,if_neg (fun h => (not_lt_of_ge (Z.left.trans Z.right)) (Nat.blt_eq.mp h))] at h
    split at h
    · split_ifs at h with fit
      · rcases eq_or_lt_of_le Z.left with eq|lt
        · rw [eq] at fit
          exact ex_sound C Z fit
        · exact ih (z:=nextCell z) ⟨lt,Z.right,Z.gap.trans (Nat.le_succ _),Z.low,Z.top,Z.rem⟩ h
    · split_ifs at h with fit
      · exact uni_sound C Z le_rfl Z.left fit
    · rename_i high skip i u' eqcmd
      split_ifs at h with fit
      · rcases trimmer C Z fit with got|⟨room,kh⟩
        · exact got
        obtain ⟨d,hd,D⟩ := sub_inside Z high room le_rfl Z.left kh
        obtain ⟨input,out,yes⟩ := across_ok h hd
        exact ih D yes

end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2400000 in
section

/-- Check independent subtrees separately to control peak memory. -/
structure Covered (s a b : ℕ) (z : Cell) : Type where
  run : ∀ {n K}, Region s a b n K → Inside s n K z → Wins s a n K

def cc (s a b p x t w l h bits : ℕ) (ok : verifyOK s a b p x t w l h bits = true) :
    Covered s a b ⟨p,x,t,w,l,h⟩ where
  run C Z := by
    obtain ⟨u,yes⟩ := Option.isSome_iff_exists.mp ok
    exact verify_sound C Z yes

def linked (s a b p x t w l h k m i bits : ℕ) :=
  Nat.ble l k &&
  verifyOK s a b p x t w l (k-1) bits &&
  forkFit s a b ⟨p,x,t,w,k,h⟩ m i

abbrev Child (s a b p x t w k h m : ℕ) (high : Bool) (d : ℕ) :=
  Covered s a b (subCell ⟨p,x,t,w,k,h⟩ high d k (forkTop ⟨p,x,t,w,k,h⟩ m))

def combine (s a b p x t w l h k m i bits : ℕ) (high : Bool)
    (ok : linked s a b p x t w l h k m i bits = true)
    (sons : ∀ d, d < 10 → Child s a b p x t w k h m high d) :
    Covered s a b ⟨p,x,t,w,l,h⟩ where
  run {n K} C Z := by
    simp only [linked,Bool.and_eq_true,Nat.ble_eq] at ok
    by_cases lt : K<k
    · exact (cc s a b p x t w l (k-1) bits ok.1.2).run C
        ⟨Z.left,Nat.le_sub_one_of_lt lt,Z.gap,Z.low,Z.top,Z.rem⟩
    have W : Inside s n K ⟨p,x,t,w,k,h⟩ :=
      ⟨le_of_not_gt lt,Z.right,Z.gap.trans ok.1.1,Z.low,Z.top,Z.rem⟩
    rcases trimmer C W ok.2 with done|⟨room,kh⟩
    · exact done
    obtain ⟨d,hd,mem⟩ := sub_inside W high room le_rfl W.left kh
    exact (sons d hd).run C mem

def cm (s a b p x t w l h k m i bits : ℕ) (high : Bool)
    (ok : linked s a b p x t w l h k m i bits = true)
    (a0 : Child s a b p x t w k h m high 0)
    (a1 : Child s a b p x t w k h m high 1)
    (a2 : Child s a b p x t w k h m high 2)
    (a3 : Child s a b p x t w k h m high 3)
    (a4 : Child s a b p x t w k h m high 4)
    (a5 : Child s a b p x t w k h m high 5)
    (a6 : Child s a b p x t w k h m high 6)
    (a7 : Child s a b p x t w k h m high 7)
    (a8 : Child s a b p x t w k h m high 8)
    (a9 : Child s a b p x t w k h m high 9) :
    Covered s a b ⟨p,x,t,w,l,h⟩ :=
  combine s a b p x t w l h k m i bits high ok (by
    intro d hd
    interval_cases d
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
    · exact a8
    · exact a9)
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2000000 in
section

def Allowed (s b : ℕ) : Prop :=
  if s=5 then b=5 else if s=16 then b=2 ∨ b=4 ∨ b=6 ∨ b=8
  else b=1 ∨ b=3 ∨ b=7 ∨ b=9

theorem allowed_end {s n : ℕ} (ls : legal s) (sh : shape s n) :
    Allowed s (n/scale s%10) := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Allowed,shape,scale] at * <;> omega

abbrev Initial (s a b : ℕ) := Covered s a b ⟨a,1,b,1,5,15⟩

def Runs (s b : ℕ) :=
  ∀ {a n K}, 1≤a → a≤9 → Region s a b n K → n/10^(K-1)=a → Wins s a n K

theorem nine {s b : ℕ} (r1 : Initial s 1 b) (r2 : Initial s 2 b) (r3 : Initial s 3 b)
    (r4 : Initial s 4 b) (r5 : Initial s 5 b) (r6 : Initial s 6 b)
    (r7 : Initial s 7 b) (r8 : Initial s 8 b) (r9 : Initial s 9 b) : Runs s b := by
  intro a n K ha hb C eq
  have Z : Inside s n K ⟨a,1,b,1,5,15⟩ :=
    ⟨C.kl,C.kh,(by decide : 1+1≤5),le_rfl,eq,C.dig⟩
  interval_cases a
  · exact r1.run C Z
  · exact r2.run C Z
  · exact r3.run C Z
  · exact r4.run C Z
  · exact r5.run C Z
  · exact r6.run C Z
  · exact r7.run C Z
  · exact r8.run C Z
  · exact r9.run C Z

def Evaluated := ∀ {s n K : ℕ}, 5≤K → K≤15 → 10^(K-1)≤n → n<10^K →
    legal s → shape s n → Wins s (n/10^(K-1)) n K

theorem from_roots (verifyAll : ∀ s b, legal s → Allowed s b → Runs s b) : Evaluated := by
  intro s n K hk hk' lo hi ls sh
  let a := n/10^(K-1)
  have P : 0 < (10:ℕ)^(K-1) := by positivity
  have la : 1 ≤ a := Nat.div_pos lo P
  have ua : a < 10 := by
    apply (Nat.div_lt_iff_lt_mul P).mpr
    rwa [←pow_succ',Nat.sub_add_cancel (by omega : 1≤K)]
  have ar : a < band a := by unfold band; split_ifs <;> omega
  have C : Region s a (n/scale s%10) n K :=
    ⟨hk,hk',P.trans_le lo,hi,ls,sh,Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul P).mp ar,rfl⟩
  exact verifyAll _ _ ls (allowed_end ls sh) la (by omega) C rfl

end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2200000 in
section
def score (n : ℕ) := ∑ d ∈ n.divisors, digitProd d

theorem dual_score (n : ℕ) : score n = ∑ q ∈ n.divisors, digitProd (n/q) :=
  (Nat.sum_divisorsAntidiagonal (n:=n) (fun d _ => digitProd d)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => digitProd d))

variable {n p s : ℕ}

theorem score_step (hn : 0<n) (hp : p=2 ∨ p=5)
    (free : (p=2 ∧ ¬5∣n) ∨ (p=5 ∧ ¬2∣n)) :
    score n = unitSum n + if p∣n then score (n/p) else 0 := by
  have g : 0<p := by omega
  have h1 : (n.divisors.filter (fun q => ¬p∣q)) = n.divisors.filter (fun q => Nat.Coprime q 10) := by
    apply filter_congr
    intro q hq
    have d := Nat.dvd_of_mem_divisors hq
    rw [unit_iff]
    rcases free with ⟨rfl,h5⟩|⟨rfl,h2⟩
    · exact ⟨fun u => ⟨u,fun f => h5 (f.trans d)⟩,And.left⟩
    · exact ⟨fun u => ⟨fun f => h2 (f.trans d),u⟩,And.right⟩
  rw [dual_score,←sum_filter_add_sum_filter_not n.divisors (fun q => p∣q),h1,Nat.add_comm]
  unfold unitSum
  congr 1
  split_ifs with hd
  · have nz := (Nat.div_pos (Nat.le_of_dvd hn hd) g).ne'
    rw [dual_score]
    apply sum_bij' (fun q _ => q/p) (fun r _ => p*r)
    · intro q hq
      obtain ⟨hq,d⟩ := mem_filter.mp hq
      refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr ?_,nz⟩
      rw [Nat.mul_div_cancel' d]
      exact Nat.dvd_of_mem_divisors hq
    · intro r hr
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩,dvd_mul_right p r⟩
      exact (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.dvd_of_mem_divisors hr)
    · intro q hq; exact Nat.mul_div_cancel' (mem_filter.mp hq).2
    · intro r _; exact Nat.mul_div_cancel_left _ g
    · intro q hq; rw [Nat.div_div_eq_div_mul,Nat.mul_div_cancel' (mem_filter.mp hq).2]
  · apply sum_eq_zero
    intro q hq
    exact False.elim (hd ((mem_filter.mp hq).2.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)))

theorem component (hn : 0<n) (ls : legal s) (sh : shape s n) :
    score n = unitPart s n + if s=16 then score (n/16) else if s=5 then score (n/5) else 0 := by
  by_cases hs : s=5
  · subst s
    simp only [shape,if_true] at sh
    simpa [unitPart,groups,sh.1] using score_step hn (Or.inr rfl) (Or.inr ⟨rfl,sh.2⟩)
  have h : ¬5∣n := by unfold shape at sh; rw [if_neg hs] at sh; exact sh.2.1
  have step (u : ℕ) (d : u∣n) :
      score u = unitSum u + if 2∣u then score (u/2) else 0 :=
    score_step (Nat.pos_of_dvd_of_pos d hn) (Or.inl rfl) (Or.inl ⟨rfl,fun f => h (f.trans d)⟩)
  have small := step n (dvd_refl _)
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [shape] at sh
    simp [small,unitPart,groups,sh]
  · norm_num [shape] at sh
    have mid := step (n/2) (Nat.div_dvd_of_dvd sh.1)
    simp [small,mid,unitPart,groups,sh.1,show ¬2∣n/2 by omega]
  · norm_num [shape] at sh
    have mid := step (n/2) (Nat.div_dvd_of_dvd (by omega))
    have q := step (n/4) (Nat.div_dvd_of_dvd sh.1)
    simp [small,mid,q,unitPart,groups,show 2∣n by omega,show 2∣n/2 by omega,show ¬2∣n/4 by omega,
      Nat.div_div_eq_div_mul]
  · norm_num [shape] at sh
    have mid := step (n/2) (Nat.div_dvd_of_dvd (by omega))
    have q := step (n/4) (Nat.div_dvd_of_dvd (by omega))
    have e := step (n/8) (Nat.div_dvd_of_dvd sh.1)
    norm_num [small,mid,q,e,unitPart,groups,show 2∣n by omega,show 2∣n/2 by omega,
      show 2∣n/4 by omega,show ¬2∣n/8 by omega,Nat.div_div_eq_div_mul]
  · norm_num [shape] at sh
    have mid := step (n/2) (Nat.div_dvd_of_dvd (by omega))
    have q := step (n/4) (Nat.div_dvd_of_dvd (by omega))
    have e := step (n/8) (Nat.div_dvd_of_dvd (by omega))
    norm_num [small,mid,q,e,unitPart,groups,show 2∣n by omega,show 2∣n/2 by omega,
      show 2∣n/4 by omega,show 2∣n/8 by omega,Nat.div_div_eq_div_mul,Nat.add_assoc]
  · contradiction

end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2000000 in
section

variable {m n : ℕ}

theorem restrict_sum (hn : 0<n) (d : m∣n) :
    (∑ i ∈ n.divisors, if i∣m then digitProd i else 0) = score m := by
  have eq : n.divisors.filter (fun i => i∣m) = m.divisors := by
    ext i
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,(Nat.pos_of_dvd_of_pos d hn).ne'⟩,fun h => ⟨⟨h.1.trans d,hn.ne'⟩,h.1⟩⟩
  rw [←sum_filter,eq]; rfl

/-- Divisors ending in zero contribute nothing. The remaining divisors
either divide the odd part or survive removal of a factor of five. -/
theorem mult_ten (hn : 0<n) (h : 10∣n) :
    ∃ m, 0 < m ∧ 2*m ≤ n ∧ 5∣m ∧ ¬2∣m ∧ score n ≤ score m + score (n/5) := by
  have hf : 5∣n := by omega
  obtain ⟨k,m,odd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have dm : m∣n := eq ▸ dvd_mul_left m (2^k)
  have kp : k≠0 := by intro e; rw [e,pow_zero,one_mul] at eq; omega
  have d5 : 5∣m := ((by decide : Nat.Coprime 5 2).pow_right k).dvd_of_dvd_mul_left (by rwa [←eq])
  have pp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤k)
  rw [pow_one] at pp
  refine ⟨m,Nat.pos_of_dvd_of_pos dm hn,(Nat.mul_le_mul_right m pp).trans_eq eq.symm,d5,odd,?_⟩
  rw [←restrict_sum hn dm,←restrict_sum hn (Nat.div_dvd_of_dvd hf),←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have div := Nat.dvd_of_mem_divisors hd
  by_cases t : 2∣d
  · by_cases f : 5∣d
    · have z : 10∣d := by omega
      rw [digit_step (Nat.pos_of_dvd_of_pos div hn),Nat.mod_eq_zero_of_dvd z,zero_mul]
      exact Nat.zero_le _
    · have c := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr f).symm
      have df : d∣n/5 := c.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' hf])
      rw [if_pos df]; exact Nat.le_add_left ..
  · have c := (Nat.prime_two.coprime_iff_not_dvd.mpr t).symm.pow_right k
    have dm : d∣m := c.dvd_of_dvd_mul_left (by rwa [←eq])
    rw [if_pos dm]; exact Nat.le_add_right ..
end
end SmallRecords

namespace SmallRecords
open Finset
set_option maxHeartbeats 2200000 in
section

def pairTest (n d : ℕ) : ℕ :=
  if Nat.beq (Nat.mod n d) 0 then Nat.add (headFour d) (headFour (Nat.div n d)) else 0

def lowBudget (n : ℕ) := if Nat.blt n 2000 then 36450 else if Nat.blt n 7000 then 94000 else 162000
def fourOk (n : ℕ) :=
  Nat.blt (81000*natRun (pairTest n) 100) (lowBudget n*9^4)
def doAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && doAll f k
def fourChunk (i : ℕ) := doAll (fun x => fourOk (400*i+x+1)) 400

theorem head_four_eq {n : ℕ} (hn : n<10000) : headFour n = digitProd n := by
  rw [head_four n,Nat.div_eq_of_lt hn,show digitProd 0=1 by decide,Nat.mul_one]

theorem four_score {n : ℕ} (hn : 0<n) (hi : n < 10000) :
    score n ≤ natRun (pairTest n) 100 := by
  let f (d : ℕ) := if d<100 then digitProd (n/d) else 0
  have dual : (∑ d ∈ n.divisors, f d) = ∑ d ∈ n.divisors, f (n/d) :=
    (Nat.sum_divisorsAntidiagonal (n:=n) (fun d _ => f d)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => f d))
  have cover : score n ≤ ∑ d ∈ n.divisors, (f d + if d<100 then digitProd d else 0) := by
    rw [sum_add_distrib,dual,←sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have e := Nat.dvd_of_mem_divisors hd
    have dp := Nat.pos_of_dvd_of_pos e hn
    by_cases small : d<100
    · rw [if_pos small]; exact Nat.le_add_left ..
    · have lt : n/d<100 := (Nat.div_lt_iff_lt_mul dp).mpr (by omega)
      rw [show f (n/d)=digitProd d by dsimp [f]; rw [if_pos lt,Nat.div_div_self e hn.ne']]
      exact Nat.le_add_right ..
  rw [nat_run_eq]
  apply cover.trans
  have eq : (∑ d ∈ n.divisors, (f d + if d < 100 then digitProd d else 0)) =
      ∑ d ∈ n.divisors with d<100, (digitProd d + digitProd (n/d)) := by
    rw [sum_filter]; refine sum_congr rfl (fun d _ => ?_)
    unfold f; split_ifs <;> simp [Nat.add_comm]
  rw [eq]
  have sub : n.divisors.filter (fun d => d<100) ⊆ range 100 :=
    fun d hd => mem_range.mpr (mem_filter.mp hd).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=pairTest n) sub (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  · intro d hd
    have dv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have sm := (mem_filter.mp hd).2
    dsimp [pairTest]
    rw [if_pos (Nat.beq_eq.mpr (show Nat.mod n d=0 from Nat.mod_eq_zero_of_dvd dv))]
    change _ ≤ headFour d+headFour (n/d)
    rw [head_four_eq (by omega : d<10000),head_four_eq ((Nat.div_le_self n d).trans_lt hi)]

theorem all_ok {f : ℕ → Bool} {i k : ℕ} (h : doAll f k=true) (hi : i<k) : f i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [doAll,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · exact ih h.2 lt
    · exact h.1
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 16000000 in
section
set_option maxRecDepth 80000 in
section
def fcheck0 : Verified (fourChunk 0=true) := ⟨by decide +kernel⟩
def fcheck1 : Verified (fourChunk 1=true) := ⟨by decide +kernel⟩
def fcheck2 : Verified (fourChunk 2=true) := ⟨by decide +kernel⟩
def fcheck3 : Verified (fourChunk 3=true) := ⟨by decide +kernel⟩
def fcheck4 : Verified (fourChunk 4=true) := ⟨by decide +kernel⟩
def fcheck5 : Verified (fourChunk 5=true) := ⟨by decide +kernel⟩
def fcheck6 : Verified (fourChunk 6=true) := ⟨by decide +kernel⟩
def fcheck7 : Verified (fourChunk 7=true) := ⟨by decide +kernel⟩
def fcheck8 : Verified (fourChunk 8=true) := ⟨by decide +kernel⟩
def fcheck9 : Verified (fourChunk 9=true) := ⟨by decide +kernel⟩
def fcheck10 : Verified (fourChunk 10=true) := ⟨by decide +kernel⟩
def fcheck11 : Verified (fourChunk 11=true) := ⟨by decide +kernel⟩
def fcheck12 : Verified (fourChunk 12=true) := ⟨by decide +kernel⟩
def fcheck13 : Verified (fourChunk 13=true) := ⟨by decide +kernel⟩
def fcheck14 : Verified (fourChunk 14=true) := ⟨by decide +kernel⟩
def fcheck15 : Verified (fourChunk 15=true) := ⟨by decide +kernel⟩
def fcheck16 : Verified (fourChunk 16=true) := ⟨by decide +kernel⟩
def fcheck17 : Verified (fourChunk 17=true) := ⟨by decide +kernel⟩
def fcheck18 : Verified (fourChunk 18=true) := ⟨by decide +kernel⟩
def fcheck19 : Verified (fourChunk 19=true) := ⟨by decide +kernel⟩
def fcheck20 : Verified (fourChunk 20=true) := ⟨by decide +kernel⟩
def fcheck21 : Verified (fourChunk 21=true) := ⟨by decide +kernel⟩
def fcheck22 : Verified (fourChunk 22=true) := ⟨by decide +kernel⟩
def fcheck23 : Verified (fourChunk 23=true) := ⟨by decide +kernel⟩
def fcheck24 : Verified (fourChunk 24=true) := ⟨by decide +kernel⟩
theorem four_chunks (i : ℕ) (hi : i<25) : fourChunk i=true := by
  interval_cases i
  · exact fcheck0.ok
  · exact fcheck1.ok
  · exact fcheck2.ok
  · exact fcheck3.ok
  · exact fcheck4.ok
  · exact fcheck5.ok
  · exact fcheck6.ok
  · exact fcheck7.ok
  · exact fcheck8.ok
  · exact fcheck9.ok
  · exact fcheck10.ok
  · exact fcheck11.ok
  · exact fcheck12.ok
  · exact fcheck13.ok
  · exact fcheck14.ok
  · exact fcheck15.ok
  · exact fcheck16.ok
  · exact fcheck17.ok
  · exact fcheck18.ok
  · exact fcheck19.ok
  · exact fcheck20.ok
  · exact fcheck21.ok
  · exact fcheck22.ok
  · exact fcheck23.ok
  · exact fcheck24.ok
end
end
theorem first_four {n : ℕ} (hn : 0 < n) (hi : n<10000) :
    81000*score n < lowBudget n * 9^4 := by
  have h := @all_ok (fun x => fourOk (400*((n-1)/400)+x+1)) ((n-1)%400) 400
    (four_chunks _ (by omega)) (by omega)
  rw [show 400*((n-1)/400)+(n-1)%400+1=n by omega] at h
  exact (Nat.mul_le_mul_left _ (four_score hn hi)).trans_lt (Nat.blt_eq.mp h)
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2800000 in
section

def decade (K : ℕ) := ∀ n, 0<n → n<10^K →
  (n < 2*10^(K-1) → 81000*score n < 36450*9^K) ∧
  (n < 7*10^(K-1) → 81000*score n < 94000*9^K) ∧
  81000*score n < 162000*9^K

/-- The extra inequality for odd multiples of five is used when n ends
in zero. In the final four positions we only need the relaxed bound. -/
def guarded (K n : ℕ) :=
  (n < 2*10^(K-1) → 81000*score n < 36450*9^K) ∧
  (n < 5*10^(K-1) → 5∣n → ¬2∣n → 81000*score n < 57510*9^K) ∧
  81000*score n < 94000*9^K + bonus n K

variable {K n s : ℕ}

theorem place (hk : 1≤K) : 10^K = 10*10^(K-1) ∧ 9^K=9*9^(K-1) := by
  rw [←pow_succ',←pow_succ',Nat.sub_add_cancel hk]; exact ⟨rfl,rfl⟩

theorem no_five (h : ¬5∣n) :
    ∃ s, legal s ∧ shape s n ∧ s≠5 := by
  by_cases a : 16∣n
  · exact ⟨16,by unfold legal; omega,by simp [shape,a,h],by decide⟩
  by_cases b : 8∣n
  · exact ⟨8,by unfold legal; omega,by norm_num [shape,b,h,a],by decide⟩
  by_cases c : 4∣n
  · exact ⟨4,by unfold legal; omega,by norm_num [shape,c,h,b],by decide⟩
  by_cases d : 2∣n
  · exact ⟨2,by unfold legal; omega,by norm_num [shape,d,h,c],by decide⟩
  · exact ⟨1,by unfold legal; omega,by norm_num [shape,h,d],by decide⟩

theorem prior (hk : 5≤K) (prev : decade (K-1)) (hn : 0<n) (short : n<10^(K-1)) :
    81000*score n < 18000*9^K := by
  have h := (prev n hn short).2.2
  rw [(place (by omega : 1≤K)).2]; omega

theorem big_power (hk : 5≤K) (prev : decade (K-1))
    (hn : 0<n) (hn' : n<10^K) (dv : 16∣n) :
    81000*score (n/16)<10445*9^K ∧
    (n<2*10^(K-1) → 81000*score (n/16)<4050*9^K) := by
  have a := (place (by omega : 1≤K)).1
  have b := (place (by omega : 1≤K-1)).1
  have z := prev (n/16) (by omega) (by omega)
  have r := z.2.1 (by omega)
  rw [(place (by omega : 1≤K)).2]
  refine ⟨by omega,fun h => ?_⟩
  have := z.1 (by omega); omega

theorem five_free (E : Evaluated) (hk : 5≤K) (hk' : K≤15) (prev : decade (K-1))
    (hn : 0<n) (hn' : n<10^K) (lo : 10^(K-1)≤n) (h : ¬5∣n) : guarded K n := by
  obtain ⟨s,ls,sh,ns⟩ := no_five h
  have low := E hk hk' lo hn' ls sh
  have pos : 0 < (10:ℕ)^(K-1) := by positivity
  have early : n/10^(K-1)=1 ↔ n<2*10^(K-1) := by
    have f := Nat.div_pos lo pos
    rw [←Nat.div_lt_iff_lt_mul pos]; omega
  have eq := component hn ls sh
  have upper := (place (by omega : 1≤K)).1
  unfold Wins budget at low
  simp only [if_neg ns,early] at low
  have l := sh_dvd sh
  unfold guarded bonus
  unfold bonus at low
  by_cases u : s=16
  · have t := big_power hk prev hn hn' (u ▸ l)
    rw [if_pos u] at eq low
    split_ifs at low ⊢ <;> omega
  · rw [if_neg u,if_neg ns] at eq
    rw [if_neg u] at low
    split_ifs at low ⊢ <;> omega
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 2200000 in
section

variable {K n : ℕ}

theorem first_decade : decade 4 := by
  intro n hp h
  have a := first_four hp h
  simp only [lowBudget,Nat.blt_eq] at a
  norm_num at a ⊢
  split_ifs at a <;> omega

theorem five_case (E : Evaluated) (hk : 5≤K) (hk' : K≤15) (prev : decade (K-1))
    (hn : 0<n) (hn' : n<10^K) (lo : 10^(K-1)≤n) (h : 5∣n) (odd : ¬2∣n)
    (ih : ∀ u, u<n → 0<u → guarded K u) : guarded K n := by
  have ls : legal 5 := by unfold legal; omega
  have sh : shape 5 n := by simp only [shape,if_true]; exact ⟨h,odd⟩
  have part := E hk hk' lo hn' ls sh
  have eq := component hn ls sh
  norm_num only [if_true] at eq
  have pos : 0 < (10:ℕ)^(K-1) := by positivity
  have early : n/10^(K-1)=1 ↔ n<2*10^(K-1) := by
    have := Nat.div_pos lo pos
    rw [←Nat.div_lt_iff_lt_mul pos]; omega
  have half : n/10^(K-1)<5 ↔ n<5*10^(K-1) := Nat.div_lt_iff_lt_mul pos
  have upper := (place (by omega : 1≤K)).1
  have p : 0<n/5 := by omega
  have e : score n=unitPart 5 n+score (n/5) := by simpa using eq
  simp only [Wins,budget,if_true,early,half] at part
  unfold guarded
  by_cases small : n<5*10^(K-1)
  · have extra := prior hk prev p (by omega)
    have z : bonus n K=0 := if_pos (by omega : n+4<10^K)
    rw [z,if_pos small] at part
    rw [z]
    split_ifs at part <;> omega
  · have extra := (ih (n/5) (by omega) p).1 (by omega)
    rw [if_neg small,if_neg (by omega : ¬n<2*10^(K-1))] at part
    omega

theorem ten_case (hk : 5≤K) (prev : decade (K-1)) (hn : 0<n) (hn' : n<10^K)
    (h : 10∣n) (ih : ∀ u, u<n → 0<u → guarded K u) : guarded K n := by
  obtain ⟨m,mp,mh,mf,mo,split⟩ := mult_ten hn h
  have upper := (place (by omega : 1≤K)).1
  have p : 0<n/5 := by omega
  have a := (ih (n/5) (by omega) p).1 (by omega)
  have b := (ih m (by omega) mp).2.1 (by omega) mf mo
  refine ⟨fun small => ?_,by omega,by omega⟩
  have l := prior hk prev mp (by omega)
  have r := prior hk prev p (by omega)
  omega

theorem extend_decade (E : Evaluated) (hk : 5≤K) (hk' : K≤15) (prev : decade (K-1)) :
    ∀ n, 0<n → n<10^K → guarded K n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn small
    have useIH (u : ℕ) (h : u<n) (p : 0<u) := ih u h p (h.trans small)
    by_cases short : n < 10^(K-1)
    · have := prior hk prev hn short
      unfold guarded; omega
    by_cases f : 5∣n
    · by_cases v : 2∣n
      · exact ten_case hk prev hn small (by omega) useIH
      · exact five_case E hk hk' prev hn small (by omega) f v useIH
    · exact five_free E hk hk' prev hn small (by omega) f

theorem all_decades (E : Evaluated) (lo : 4≤K) (hi : K≤15) : decade K := by
  induction K,lo using Nat.le_induction with
  | base => exact first_decade
  | succ k h ih =>
    intro n p t
    have prev : decade (k+1-1) := ih (by omega)
    obtain ⟨a,_,u⟩ := extend_decade E (K:=k+1) (by omega) hi prev n p t
    have eq := (place (by omega : 1≤k+1)).1
    have big : 10000≤ (10:ℕ)^(k+1-1) := Nat.pow_le_pow_right (by decide : 0<10) (show 4≤k+1-1 by omega)
    unfold bonus at u
    exact ⟨a,fun _ => by split_ifs at u <;> omega,by split_ifs at u <;> omega⟩

theorem finish_finite (E : Evaluated) (hk : 5≤K) (hk' : K≤15) (hn : 0<n)
    (before : n<10^K-4) : 81*score n<94*9^K := by
  have prev : decade (K-1) := all_decades E (by omega) (by omega)
  have last := (extend_decade E hk hk' prev n hn (by omega)).2.2
  rw [bonus,if_pos (by omega : n+4<10^K)] at last
  omega
end
end SmallRecords

namespace SmallRecords
set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 24000000 in
section
def c0 := cc 1 1 1 1 1 1 1 5 15 0x1047 (by decide +kernel)
def c1 := cc 1 1 3 1 1 3 1 5 15 0x1047 (by decide +kernel)
def c2 := cc 1 1 7 1 1 7 1 5 15 0x1047 (by decide +kernel)
def c3 := cc 1 1 9 1 1 9 1 5 15 0x1047 (by decide +kernel)
def c4 := cc 1 2 1 2 1 1 1 5 15 0x1047 (by decide +kernel)
def c5 := cc 1 2 3 2 1 3 1 5 15 0x1047 (by decide +kernel)
def c6 := cc 1 2 7 2 1 7 1 5 15 0x1047 (by decide +kernel)
def c7 := cc 1 2 9 2 1 9 1 5 15 0x1047 (by decide +kernel)
def c8 := cc 1 3 1 3 1 1 1 5 15 0x1047 (by decide +kernel)
def c9 := cc 1 3 3 3 1 3 1 5 15 0x1047 (by decide +kernel)
def c10 := cc 1 3 7 3 1 7 1 5 15 0x1047 (by decide +kernel)
def c11 := cc 1 3 9 3 1 9 1 5 15 0x1047 (by decide +kernel)
def c12 := cc 1 4 1 4 1 1 1 5 15 0x1047 (by decide +kernel)
def c13 := cc 1 4 3 4 1 3 1 5 15 0x1047 (by decide +kernel)
def c14 := cc 1 4 7 4 1 7 1 5 15 0x1067 (by decide +kernel)
def c15 := cc 1 4 9 4 1 9 1 5 15 0x1067 (by decide +kernel)
def c16 := cc 1 5 1 5 1 1 1 5 15 0x1067 (by decide +kernel)
def c17 := cc 1 5 3 5 1 3 1 5 15 0x1087 (by decide +kernel)
def c18 := cc 1 5 7 5 1 7 1 5 15 0x11c7 (by decide +kernel)
def c19 := cc 1 5 9 5 1 9 1 5 15 0x20ce0ce0ce0ce10e10e18e1ce1ce28e0f (by decide +kernel)
def c20 := cc 1 6 1 6 1 1 1 5 15 0x1067 (by decide +kernel)
def c21 := cc 1 6 3 6 1 3 1 5 15 0x10a7 (by decide +kernel)
def c22 := cc 1 6 7 6 1 7 1 5 15 0x20ce0ce0ce0ce0ce10e14e14e1ce1ce1f (by decide +kernel)
def c23 := cc 1 6 9 6 1 9 1 5 15 0x20ce0ce0ce10e10e14e1ce7ce38e70e0f (by decide +kernel)
def c24 := cc 1 7 1 7 1 1 1 5 15 0x10c7 (by decide +kernel)
def c25 := cc 1 7 3 7 1 3 1 5 15 0x10e7 (by decide +kernel)
def c26 := cc 1 7 7 7 1 7 1 5 15 0x10a70a70a70e70e71275072475a70a70a70a70c70e70e71874872476674843e0f (by decide +kernel)
def c27 := cc 1 7 9 7 1 9 1 5 15 0x8438538538638938c3a438438538538638738738c3923923c8387c21c29c29c31c39c49c61c61c91e41c3e10e14e14e14e18e24e30e48ecce1085214852188722490348541da0fc1e0f (by decide +kernel)
def c28 := cc 1 8 1 8 1 1 1 5 15 0x1127 (by decide +kernel)
def c29 := cc 1 8 3 8 1 3 1 5 15 0x1247 (by decide +kernel)
def c30 := cc 1 8 7 8 1 7 1 5 15 0x429c29c29c61c49c61c29c29c29c31c39c31c61c61c91e41d6907853853853853853873893893a43ad383c21c29c29c29c39c39c61c91c91e41c1e14e14e14e1ce1ce24ecceccecce14e14e14e24e24e1cecce48a838c2a0e40c29c29c31c39c49c61d21c91c6166724429c29c29c39c39c39c91c9148748702d2fe083f0187e0183c1e0f (by decide +kernel)
def c31 := cc 1 8 9 8 1 9 1 5 15 0x214e14e18e24e24e48e10e14e14e14e1ce1ce24e48e90e48e0f0870a70a70c70e7127187507787667078438538538638738938c3c8384214852148621c89230903505e05fe0ef083c21c29c29c31c49c61d21c29c29c29c31c39c49c61c4918718521c81da3ad21f0870a70a70c70e718718712491c81c83ad3e0ec0c1e10e14e14e18e1ce30e48eb4e90da3b030870a70a70c70e7127247507907664210a4290c4391246148599b47c07f6883e0183c1e1f (by decide +kernel)
def c32 := cc 1 9 1 9 1 1 1 5 15 0x10c7 (by decide +kernel)
def c33 := cc 1 9 3 9 1 3 1 5 15 0x1287 (by decide +kernel)
def c34 := cc 1 9 7 9 1 7 1 5 15 0x429c29c31c31c51ca1e81c29c31c31c31c41c51ca1ca1d41c290a4310c431104411c471206e42f078538638638838a38e3c23a838521486218862208a2388e240dc85e14e18e18e20e28e38e50e50e38b239030a4290c4310c4411c471285c9a017b830f83c29c29c31c31c41c71ca1dc9c086bb2214e18e18e20e28e38e28943903507206e4ec0c290a4310c44114471505917240c88fdc183c1e1f (by decide +kernel)
def c35 := cc 1 9 9 9 1 9 1 5 15 0x429c31c31c51e81c29c29c31c31c31c51c51c51ca1d69c1e14e18e18e18e20e50e50e38b23a82c8ee4eb483c29c31c31c41c71d41dc9d410a70c70c70c71071c710471c41287206e4e38b239030785386386388388386238e209438a2e4e38e43ad340eb487c29c31c31c31c51c71c515071c5c9d410a4290c4310c4411c47128569a01fad21485218862208a238942b4b9206447ee0c3e0f0a70c70c71071472876475a429c31c31c41c51c51c412875071c5c9d697275a43e14e14e18e20e28e38e50e38b939030a4290c4310c441144715a591021a3f60614e14e18e18e20e38e50ec8f40eb48521486218882288e250ad2043503223fd060f9060f0a70c70c71071471c71c4a1c81b93b030a4290c431104511c4a164611021a3f80614e14e18e18e20e38e50ec8f40f08852148621888238942b4c22043503222fd061f9060f0f8538638638838a3943b93ad214e14e18e18e20e28e38e50e40d91d69a07845c187c29c29c31c31c51c71ca1c81b93ad20435dc18538538638638838e3943b93e43c2214e18e18e18e20e38e50ec8f40f0881917021a83f4183e4187c29c31c31c41c71ca1d91d690a4290c431104511c4a15a611c81fb830a70a70c70c71471c7287647a07844290a4310c4411c4a15a611021a819117e830fc830a70c70c7107147287647847724290a4310c4411c4a15a611021a83211fe830a4310c441144a1505c9021a810d41908ff8183e4187c1e0f (by decide +kernel)
def c36 := cc 2 1 1 1 1 1 1 5 15 0x1107 (by decide +kernel)
def c37 := cc 2 1 3 1 1 3 1 5 15 0x11c7 (by decide +kernel)
def c38 := cc 2 1 7 1 1 7 1 5 15 0x210e14e10e20e24e14e28e20e2cea0e0f (by decide +kernel)
def c39 := cc 2 1 9 1 1 9 1 5 15 0x8238538838838b3863883a83903a839a20f (by decide +kernel)
def c40 := cc 2 2 1 2 1 1 1 5 15 0x1047 (by decide +kernel)
def c41 := cc 2 2 3 2 1 3 1 5 15 0x1047 (by decide +kernel)
def c42 := cc 2 2 7 2 1 7 1 5 15 0x1047 (by decide +kernel)
def c43 := cc 2 2 9 2 1 9 1 5 15 0x1067 (by decide +kernel)
def c44 := cc 2 3 1 3 1 1 1 5 15 0x1047 (by decide +kernel)
def c45 := cc 2 3 3 3 1 3 1 5 15 0x1047 (by decide +kernel)
def c46 := cc 2 3 7 3 1 7 1 5 15 0x1047 (by decide +kernel)
def c47 := cc 2 3 9 3 1 9 1 5 15 0x1087 (by decide +kernel)
def c48 := cc 2 4 1 4 1 1 1 5 15 0x1067 (by decide +kernel)
def c49 := cc 2 4 3 4 1 3 1 5 15 0x10c7 (by decide +kernel)
def c50 := cc 2 4 7 4 1 7 1 5 15 0x1287 (by decide +kernel)
def c51 := cc 2 4 9 4 1 9 1 5 15 0x20ce0ce10e14e18e0ce0ce18e28e2ce0f (by decide +kernel)
def c52 := cc 2 5 1 5 1 1 1 5 15 0x21ce1ce14e1ce28e18e1ce18e1ce38e0f (by decide +kernel)
def c53 := cc 2 5 3 5 1 3 1 5 15 0x218e1ce1ce38e28e38e28e38e38e8ce1f (by decide +kernel)
def c54 := cc 2 5 7 5 1 7 1 5 15 0x10e70e70e73e74670e73871c74670e70e70e71c73870e71c71c72477074641e0f (by decide +kernel)
def c55 := cc 2 5 9 5 1 9 1 5 15 0x439c51c51d19c79d71d41c29c39c51c71ce1c39c51ca1cf9d71c1e14e1ce38e38ea0e18e28e5ce70eb8e0f0a70e72473875c73e439c71d41ce170746429c39c51c38e3e70738a38a270e8ce60c188510f2384b8c60fd0183c1e1f (by decide +kernel)
def c56 := cc 2 6 1 6 1 1 1 5 15 0x21ce1ce18e1ce1ce1ce18e18e1ce28e0f (by decide +kernel)
def c57 := cc 2 6 3 6 1 3 1 5 15 0x10c70e71470e71471c71c74675c70a70c71c71473e70c70c71c71e75074641e1f (by decide +kernel)
def c58 := cc 2 6 7 6 1 7 1 5 15 0x214e18e1ce1ce1ce28e28e38e70e8ce1f (by decide +kernel)
def c59 := cc 2 6 9 6 1 9 1 5 15 0x214e1ce28e38e5ceb8e8ce14e1ce38e38e70e18e28e5ce70e8ce7c83c31c39c71c79c715070c71473873e70a439144713840b82f078638738e39f3a839f21ce38ea0eb8e708538738a3871c8ce0c714714471c71467384188510e23e4b8de0fd4183c1e1f (by decide +kernel)
def c60 := cc 2 7 1 7 1 1 1 5 15 0x230e30e24e48ea0e24e30e30e48eb4e0f (by decide +kernel)
def c61 := cc 2 7 3 7 1 3 1 5 15 0x11272475a77870e71872472876671272472475076674841e30e48ef0eb48938938938c39239a39a3b33ad3bc3a421f1271871872472475075076674843912461244c181985e05a5ed17843e0f (by decide +kernel)
def c62 := cc 2 7 7 7 1 7 1 5 15 0x118724734718718718724724569c61c91c91ca1c9109212430881881ad0fc1e24e24e48eb4e90e488c38c39a3ad3a42cce9083d21e41d997875a461c91c61ca1ca1d99cf1c9100923092248a039017a83804918481942a0ed05e1f1872472476670e4248818818b1480fca1d69d99c248818818a1283b41f893891c61c58e40cb1cb4e48a83824891122284e0ed07ea0d69c184488912d25a40b48fd4187c1e0f (by decide +kernel)
def c63 := cc 2 7 9 7 1 9 2 5 15 0x1187 (by decide +kernel)
def c64 := cc 2 7 9 7 1 19 2 5 15 0x15a7 (by decide +kernel)
def c65 := cc 2 7 9 7 1 29 2 5 15 0x893893923ad39a392224e30e50eb4e90ad39e20f (by decide +kernel)
def c66 := cc 2 7 9 7 1 39 2 5 15 0x439c61c91d21c9178748439c61d41e41d2102d2f68bc20f (by decide +kernel)
def c67 := cc 2 7 9 7 1 49 2 5 15 0x449c91ca1c9166748439c24e2472839e1c24e1c8c389250e48b3398309218448921333203f4060f1273475072c7c1e4166439c30e30e24720668e5a7306b4e09224448921383b41fa83072184488f12d3203f073849c49187143923921cf15075a3b3320e0092489e2ccda2070c5f20c3ec0c3e0f (by decide +kernel)
def c68 := cc 2 7 9 7 1 59 2 5 15 0x1507 (by decide +kernel)
def c69 := cc 2 7 9 7 1 69 2 5 15 0x224e30e48e48e90e30e58e90e48a83ad3a420f (by decide +kernel)
def c70 := cc 2 7 9 7 1 79 2 5 15 0x224e48e48ea0ea0ecce90ad3a4224e30e247143941c30e2492390348724569cc1da3ad2a0c1ef0e90893891c61c58e40c91cb4e50a83802492248962e0ed05ea0d41c01849128569666d05ea0c3e1f (by decide +kernel)
def c71 := cc 2 7 9 7 1 89 2 5 15 0x224e48e48eb4eb4e01246120658a03b417872248c248a0303c0bc39c24e2471e3969c30e48e40d21cb17875a501861122344b49c1da0fd4183fc1e4166449c61c91cb4eb470c38c278e48bc3a030c22445896938302d23f50624e18718712392248e5a750521d68ee0de1c018491485e1f0610145f40c3ee0c1e1f (by decide +kernel)
def c72 := cc 2 7 9 7 1 99 3 5 15 0x1127 (by decide +kernel)
def c73 := cc 2 7 9 7 1 199 3 5 15 0x1247 (by decide +kernel)
def c74 := cc 2 7 9 7 1 299 3 5 15 0x569cf1 (by decide +kernel)
def c75 := cc 2 7 9 7 1 399 3 5 15 0x87218440c60c80d683f (by decide +kernel)
def c76 := cc 2 7 9 7 1 499 3 5 15 0x21ce30e2472d383909224478969480fc24e48e30a43962f0eb4a830e70938c3891c91c90e68a439e1d99787049122344ccad102d23f8061f6060f (by decide +kernel)
def c77 := cc 2 7 9 7 1 599 3 5 15 0x1247 (by decide +kernel)
def c78 := cc 2 7 9 7 1 699 3 5 15 0x569d21 (by decide +kernel)
def c79 := cc 2 7 9 7 1 799 3 5 15 0x21ce1870c38b1cb4e18724720690e50bc3a030c224458969333e03f5060f (by decide +kernel)
def c80 := cc 2 7 9 7 1 899 3 5 15 0x439c30e2472839e1d690c38c268e48b33a030c224458969383f01fa830e70c38c38b1c91ccce90eb47706f0e0c2244a09e1783070a3fa061f7060f (by decide +kernel)
def c81 := cc 2 7 9 7 1 999 3 5 15 0x224e2472439e1d69093893861c612472872c521cb4eb4bc3999d69806248611625a56880b48fc1f1238c2a0e60c30891142504e0ed07ea0c49c30e308c38a1c912472d3a82a0e0c2244589413c3683f706f0e0c2244909e178309623fa061f70624e2471872839e39e1d99667061122504f0bc183851fd03072184509695a3e03f073861c68e5a7092184589695a2f01f861d21de1d990c2244909e1016940e18ffc18938c38c38f1cb1ccceccad383089128278405a503223f02d2da3839c61cb1cb4eb470c39e3b33b3205a5c0b4a24e30e30e3c72c7333ad380b4bda38308d133202d28708a3e847e38450f88a160f0a42c3e10c583c168b0f81d160f (by decide +kernel)
def c82 := cm 2 7 9 7 1 99 2 5 15 5 0 0 0x1 false (by decide +kernel) c72 c73 c74 c75 c76 c77 c78 c79 c80 c81
def c83 := cm 2 7 9 7 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c63 c64 c65 c66 c67 c68 c69 c70 c71 c82
def c84 := cc 2 8 1 8 1 1 1 5 15 0x491ca1c49d21de1d691872471874871872471872475a71272472472476674841e0f (by decide +kernel)
def c85 := cc 2 8 3 8 1 3 1 5 15 0x11871872475a7507b471271872872475a712712748728724541cb1078938c3943963a839a224e30ea0eb4ef0ea083c39c61ca1d69d69d210e71275075a72c6d1d41078938c3a83a8396368ef0a8224e30eb4e90804912461344d1901789389389230e24718491c90e80d21cb4e78bc380248c2589e2b4f80bd4187c1e1f (by decide +kernel)
def c86 := cc 2 8 7 8 1 7 1 5 15 0x923b33a838c39238c3ad3ad39e230e50e48ea0e0e4308490c2506d07e0f1871272871241c849122184cc3f6673c491c61d21c1c861092184a0fc07f68ea083d41c49c49c61c91c61ca1ca1c61247244d1c01c9222489268ad0bc3f20eb4893923923923922f0e908c3a43ad3ad381697b4541078c3893923ad39e3a839a21c8c2248c2a082d05ef0e90da3c82b48c3891c48e5a70c212430941162b41f8a1d21cb148724641cd1127123861cb4e9070c3a4396258e48bc39a2124588911a2f041688fe8183dc183c3e0f (by decide +kernel)
def c87 := cc 2 8 9 8 1 9 2 5 15 0x1187 (by decide +kernel)
def c88 := cc 2 8 9 8 1 19 2 5 15 0x5e1d99 (by decide +kernel)
def c89 := cc 2 8 9 8 1 29 2 5 15 0x8938c3923922b4e90a8396230e30e50e48da3a42124248611222c5e07e0f (by decide +kernel)
def c90 := cc 2 8 9 8 1 39 2 5 15 0x112712724724718491c916675a748401c8923092280ed05e1889230922a081e05e1ce24e2472439e1c1ce30e58e48bc39e2124308912425a6d07ea0c1e1f (by decide +kernel)
def c91 := cc 2 8 9 8 1 49 2 5 15 0x11272c75a7b4790569127187124a1c91787506188491222c4a0a407ea0c49c30e4870390c218450969781f824861122504f081691f81e24e90e0e4248611222c5687e24e30e24943942a0e80d69d4150624e247243969c0e4308911e25a6d07e0789389387230e347244f1cb4e58bc3ad2092184489212d3683f50605a5fc1b4424e30e30e28724491cb4e78bc3ad1d6912461245697841682f093923923969c248491225a4f0bc07e127287487907664248911e25a40b4509623f0422c1fe0c3f20c3e0f (by decide +kernel)
def c92 := cc 2 8 9 8 1 59 2 5 15 0x1487 (by decide +kernel)
def c93 := cc 2 8 9 8 1 69 2 5 15 0x224e24e30e48e30e50e50e48a83a43ad3a421f (by decide +kernel)
def c94 := cc 2 8 9 8 1 79 2 5 15 0x230e48e58ef0e48e30804912461244915017bc3a4368ef0ad3e0eb4893861c4924724392248e5a724569cf0e80c49124613c4f102d0bc24e30e2474873c3861c91c912c724599d2100924892290da205a45f20c1ec0c3e1f (by decide +kernel)
def c95 := cc 2 8 9 8 1 89 2 5 15 0x224e24e48e90ea0e012449184c1962f02fb4748439c24e2472839e1c30e48e90e48bc3ad280c2486112248520fc07ec0c1e24e30e48e50a83a0378750624e1871639e1c0e4308912425a5e07e078938c38b1cf0e0e4248912425a5203f0c3923922b4e80c24891122484f081691fb030e70c3923921cf0e1872c748748641de109224490999782080c7f40c1ee0c1e1f (by decide +kernel)
def c96 := cc 2 8 9 80 2 99 2 5 15 0x1127 (by decide +kernel)
def c97 := cc 2 8 9 81 2 99 2 5 15 0x1127 (by decide +kernel)
def c98 := cc 2 8 9 82 2 99 2 5 15 0x1247 (by decide +kernel)
def c99 := cc 2 8 9 83 2 99 2 5 15 0x1667 (by decide +kernel)
def c100 := cc 2 8 9 84 2 99 2 5 15 0x1667 (by decide +kernel)
def c101 := cc 2 8 9 85 2 99 2 5 15 0x2012461244b1507682f (by decide +kernel)
def c102 := cc 2 8 9 86 2 99 2 5 15 0x21ce1271271239238b1ca14872d39e2f0e00923096278ad3682f5061f (by decide +kernel)
def c103 := cc 2 8 9 87 2 99 2 5 15 0x10e70c38a1ca0e7875a424e24923922b4e788490c224490969781fa830e70c3891c90e787093923a439e2f0ecc8491223c4b4ad102d23f9060f7060f (by decide +kernel)
def c104 := cc 2 8 9 88 2 99 2 5 15 0x11272c7507345e1d41872124489413c2f01fc83127123969c0e430891242666407e127187244f1cb16675a439092244909e1480ff01893891ca0e9070390c22c4b48088b04b23f03c0f (by decide +kernel)
def c105 := cc 2 8 9 89 2 99 2 5 15 0x11272473c383909224478969480fc1ce30e48e5a7072124489413c2b41f849c91cf1cb17875a4248911e25a405c584b11fe0307861d21c91092244489213c3e03f6061ce187187123923921d214873c3bc320e009248a42f0f820b445f40c3ee0c49c91d41d20e0e4308b12d20242c0e147e1873c728641d99092244909997820e147f40c49c91d21ccce0e4308b12d202d280b48fc30e58ef0e05a5fc10e70c38c38b1cb1cccecce09224490999783e03ff040b4b839c30e3c72d380b4b861ca1d69fc1fc10e4308c2308a1cb12d2b4839092244789690f824891242665e087fc1072184589697821f0611225a5e08384a1f0e1289612f870941e138587c1c8b07817160fc060f (by decide +kernel)
def c106 := cm 2 8 9 8 1 99 2 5 15 5 0 0 0x1 true (by decide +kernel) c96 c97 c98 c99 c100 c101 c102 c103 c104 c105
def c107 := cm 2 8 9 8 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c87 c88 c89 c90 c91 c92 c93 c94 c95 c106
def c108 := cc 2 9 1 9 1 1 1 5 15 0x238e38e50e58ea0ec8eb4f08ec8c23b2308e1f (by decide +kernel)
def c109 := cc 2 9 3 9 1 3 1 5 15 0x471d91c51ca1ca1ca12c75a73a471ca1ca1c7150728611d41078a38e3943a238a2144388b11d2841f8a3943ad3ad3e43a820f1c72c75a75a7444086be42c88e39d3942c8e144388818e9283403f1470e38a250e2c720688e5a7406e4e0a21c450941283083f506144388a12225a6107e0a228458941393903f6061f07a23b23ad250e50e74eb4e50b239d250e58ea0e144388818b1162e43fc875041e38e50e50eb4eb4e01c471206509836417b93a2390f40b22288e250a035041902f1471439d3969d08e287287206a0e58b93a82a0851142324a09c9c81fb030787ca1ca1ca172750681d6914714471c50e38943941cb15a7423a03144388a1192505083f0821c4508e92d2721fb03144388a1282725903f07cb1ca1507c87845911470e38e238e2c72c4c9cc8e60dc9c144388c91d2506107ea0c288711423a4a0b20fc1c4508c9282727207ec0c3e38e2871c4a1ca0e50ad3838871142324a0c20fd018510e22c464941841f80c8b81914086ae0c28871192504e4e40fc28e1c71c714394258e5a750569d08ee4b9390e00e250a82e4810d411e8be8187dc187c1e0f (by decide +kernel)
def c110 := cc 2 9 7 9 1 7 2 5 15 0x1287 (by decide +kernel)
def c111 := cc 2 9 7 9 1 17 2 5 15 0x1847 (by decide +kernel)
def c112 := cc 2 9 7 9 1 27 2 5 15 0x721d91 (by decide +kernel)
def c113 := cc 2 9 7 9 1 37 2 5 15 0x238e38e50e64e50e50ad3962a0e50c23a8308ea0e43a821f (by decide +kernel)
def c114 := cc 2 9 7 9 1 47 2 5 15 0x11c728728728728541c0288e23894258b20bd41d1100a23894258a03c817e43c22c88a3871c50e507423871c5128728541ca18474061c4508b1282726807ec0c1e1f (by decide +kernel)
def c115 := cc 2 9 7 9 1 57 2 5 15 0x681d91 (by decide +kernel)
def c116 := cc 2 9 7 9 1 67 2 5 15 0x8e3943943a83943942b4e64943942e4e88b23a8201c471284a13a5905e1f (by decide +kernel)
def c117 := cc 2 9 7 9 1 77 2 5 15 0x8e3943943a83993ad39d2a0f08ea0b23a2390f08b921f (by decide +kernel)
def c118 := cc 2 9 7 9 1 87 2 5 15 0x8e3963a83b23a820645e11724a1ca16472c4388818a1192407903f1470e38a1c64e5071438e264e50ad3983847504388a1192504c8d00fd8183c71c50e38943941cb1447423a03647071142324a0991c81fa830a21c450911283083f01bd7021ad02e0c3e0f (by decide +kernel)
def c119 := cc 2 9 7 9 1 97 2 5 15 0x250e74ea0e50e43b2238e1c7163941cc8e287144a1c81a83942e4eb4a030e228458941393403f7060f507284388711831623a6807e0645e8172451c50e38e3a7284a1cc8e80d41c1c4508c9282726107ec0e11c284509413928440c88fdc187ca1c74e3270a21c4508b1282841f851142284a0a11010d1f911c81c23a8260c388a1192504c8c20fd418a38a1c71c74e50943991d41507503b92e4e142284a09c942204347f0887dc18a38a1ca12872839d2a0e0e22c458941423083f84591c284509414228440c88fe110a228450941423903f0a38a1ca1ca0e749d3a11d41d90f08c238508e9322844064506423f0262c3f60c3f00c1e0f (by decide +kernel)
def c120 := cm 2 9 7 9 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c110 c111 c112 c113 c114 c115 c116 c117 c118 c119
def c121 := cc 2 9 9 9 1 9 2 5 15 0x1507 (by decide +kernel)
def c122 := cc 2 9 9 9 1 19 2 5 15 0x228e50e50e50ec8e28e50e50e509d3b239920f (by decide +kernel)
def c123 := cc 2 9 9 9 1 29 2 5 15 0x8e3943b238a2144388a1203420fe11d4128728728591cc90322f90b2228e1c714471c50e40ca1ca0e60d69d08e80e11c144508a1282646807ec0c3e0f (by decide +kernel)
def c124 := cc 2 9 9 9 1 39 2 5 15 0x11473276470322f40b2228e288e38a1c713a72839836470821c4388c91d2641fa03144388a12825a5903f0821c4508e9422c81fb03144388a1282845903f07c71d41e81e1164451c50e389438e9c81a239c9d01c238288711923a4c8e40fd41c23a820e228464941393903f6061f1c7143991d08eb48510e2284b4a11010d1f871c71507284288711923a4a0c20fd01871142324c8a11047a3f70628e38e38e2c7284e9cc8ea0b23b21e11c87071142505088086a07d47f60c3f00c1e0f (by decide +kernel)
def c125 := cc 2 9 9 90 2 49 2 5 15 0x11c7 (by decide +kernel)
def c126 := cc 2 9 9 91 2 49 2 5 15 0x1287 (by decide +kernel)
def c127 := cc 2 9 9 92 2 49 2 5 15 0x4a1ca1 (by decide +kernel)
def c128 := cc 2 9 9 93 2 49 2 5 15 0x591d41 (by decide +kernel)
def c129 := cc 2 9 9 94 2 49 2 5 15 0x611d41 (by decide +kernel)
def c130 := cc 2 9 9 95 2 49 2 5 15 0x114714471c38e40ca1c50e60d41cb4e80e11c288a250a22a081905ec0c02894258a8308e40bc1f (by decide +kernel)
def c131 := cc 2 9 9 96 2 49 2 5 15 0x11471470e38e250e32728541cc8e80e11c208e2509d2c882105ec0c0288e250a8308e40bc1f (by decide +kernel)
def c132 := cc 2 9 9 97 2 49 2 5 15 0x1147287283a11c288711925a50880c88fc38e289d394308ea08711423a4b4a11021a3f60628e1c71c4a1c74e50a23991d696470071284e95a681c817c83144712c5698441902f007128569844098b0a6a2fb061f8060f (by decide +kernel)
def c133 := cc 2 9 9 98 2 49 2 5 15 0x471c71c50e40d41cc8e80e81c208e2509d2c882105ea0c0288e258a8308810d1780c8b810d72190628e50e74e72700511c4b16468103222f0a38a264ea0ea0e43c2228e38e50e74e64e5a750591d40f08810d70071285418440faa0dec5e04c587f4183c1f (by decide +kernel)
def c134 := cc 2 9 9 99 2 49 2 5 15 0x1147143991c28871142504e480868fc28e50e74e7270a21c458969502021a3f0a38a250eb4ea0e43c221c4509414220262c23b8ff4183c38e28a839421c4508b1282846807ec0c51ca1d11cc8e144388a1282845403f0e3993942c8ea08711423a4b4a11c81fc221c450941422021a83211fd8307c03147143943941ce95a7643c2390e00e250ad3088131614d45fa0c510a2288e2284a12c4a0a82b4802894264ad30883e11144a132591a0400f0071285418440c8a0f0262c23b97c28e287287283ad3a81e118470071285418440c8a06f45e04c58a250a830881914007d45e14728750742380fab871c7144744611dc9037ae0645144388e250911445410071284c9505c907b92288e258a8308801e00e250a8308819141e0645144a1506110322801e00e274b9206450fa283c3e8a4574be15c583c1f8b0f81c161fe060f (by decide +kernel)
def c135 := cm 2 9 9 9 1 49 2 5 15 5 0 0 0x1 true (by decide +kernel) c125 c126 c127 c128 c129 c130 c131 c132 c133 c134
def c136 := cc 2 9 9 9 1 59 2 5 15 0x238e50e38e58e50ea0e58eb4e64a83ad3a821f (by decide +kernel)
def c137 := cc 2 9 9 9 1 69 2 5 15 0x471ca1d41cb15072c5c9d412c728591cb1c87a0541c8764451c58e50e327284a1cb4e60d41d08ea0d69c1c4508e92d2726807ec0c3e0f (by decide +kernel)
def c138 := cc 2 9 9 9 1 79 2 5 15 0x250ea0ea0f40ea08a2388e250962084179438b1c81943941ca12873939835a7503a037270071284c9505c9021a2f5061f1470e38a250e2871c4e9cc8e80cc9ca1393983507423a030f8e3943991d08e144508a11d2505083f1d39036472c721d695040c8b810d61160628e2873a72d3a11c64ea0e58b93a821c4509412d2727207f088a1162505088086a0fa47f40c1ee0c1e38e50e50a83942e4ea0a83144288a1282505083f60650e5070510a2284748c9721f828871142324c8e40fc0645c086b0881e28e287283a81d90f90c222c728611d01871142324a09c9021a3f50628e1c7163941ce4e28728511cb172750681dc91422c4a09c964206447f40c1ee0c51c50e50943941d11447503b22c8e014258a82e4e4206445f40c511c4a1506110640bc38e287287283a2288e84772569d90f90c2380509d2c8e4208f507d22f0322c3fa0c3f20c1e1f (by decide +kernel)
def c139 := cc 2 9 9 90 2 89 2 5 15 0x11c7 (by decide +kernel)
def c140 := cc 2 9 9 91 2 89 2 5 15 0x1647 (by decide +kernel)
def c141 := cc 2 9 9 92 2 89 2 5 15 0x1647 (by decide +kernel)
def c142 := cc 2 9 9 93 2 89 2 5 15 0x40389032c4c1a03021a2f (by decide +kernel)
def c143 := cc 2 9 9 94 2 89 2 5 15 0x2288e25096280c1902f (by decide +kernel)
def c144 := cc 2 9 9 95 2 89 2 5 15 0x471c50e40ca1ca0e58a23a81d01b23803894274ad2e4d00bd41c23851c71ca1ca0e6471439d3962c8ea0c23b92e480a12c54172721021a2f9060f6061f (by decide +kernel)
def c145 := cc 2 9 9 96 2 89 2 5 15 0x228e28e288e38a1c713a7323962c8e00a23894274b23082f50708e00e2509d2b4c23902f6061f (by decide +kernel)
def c146 := cc 2 9 9 97 2 89 2 5 15 0x238e287284a1cc8e80d91d90ee4a8314471285415a41402f0a38e38c9cc8ea07143a2396308eb48071285115a611c817c220284b150611c841f48be8183dc18a39439d3962c8eb48823894274ad208417d031c7143969d40e144712c569c84006445e07851ca1ce9cc8ec87143a83a2340ee480a12c54184721037a2fa0628e38e327323a81c50ea0e88c23b920645f21142444e4b21037b43208fc0f8b07811160f9061f (by decide +kernel)
def c147 := cc 2 9 9 98 2 89 2 5 15 0x451c38e289438e9ca1507423a038475a40645c0c8b90b0303eae043584428e50ea0e84700511c4b15a61103222f0e38e288e50c23a8201c4a13a5c98440c88be11147287507727010d70e39d3b23a821c4508e93928440868fe110e2284a0a1103e943208fc120b07811160fa061f (by decide +kernel)
def c148 := cc 2 9 9 99 2 89 3 5 15 0x228e (by decide +kernel)
def c149 := cc 2 9 9 99 2 189 3 5 15 0x250e (by decide +kernel)
def c150 := cc 2 9 9 99 2 289 3 5 15 0x2c8e (by decide +kernel)
def c151 := cc 2 9 9 99 2 389 3 5 15 0x2288711625a508b207e (by decide +kernel)
def c152 := cc 2 9 9 99 2 489 3 5 15 0x8a38e38b1cc8ec870a38a258eb4ea0d03c220c85c0c8b60c1e (by decide +kernel)
def c153 := cc 2 9 9 99 2 589 3 5 15 0x4e9ca1 (by decide +kernel)
def c154 := cc 2 9 9 99 2 689 3 5 15 0xd03a83 (by decide +kernel)
def c155 := cc 2 9 9 99 2 789 3 5 15 0x20645c086b90b83 (by decide +kernel)
def c156 := cc 2 9 9 99 2 889 3 5 15 0x451c50e50e50744511d40ee4b938050962a0c239081f517d03144712c569a041902f0a38a1ca1ca0e74e84772591c0284b150611c840868bf21a0700a1445c9c841bda14d45e080587c088b0fd03 (by decide +kernel)
def c157 := cc 2 9 9 990 3 989 3 6 15 0x228e (by decide +kernel)
def c158 := cc 2 9 9 991 3 989 3 6 15 0x12c7 (by decide +kernel)
def c159 := cc 2 9 9 992 3 989 3 6 15 0x250e (by decide +kernel)
def c160 := cc 2 9 9 993 3 989 3 6 15 0x591d69 (by decide +kernel)
def c161 := cc 2 9 9 994 3 989 3 6 15 0x2b4e (by decide +kernel)
def c162 := cc 2 9 9 995 3 989 3 6 15 0x80a12c54172721c817d03 (by decide +kernel)
def c163 := cc 2 9 9 996 3 989 3 6 15 0x340e (by decide +kernel)
def c164 := cc 2 9 9 997 3 989 3 6 15 0x11471c7193969d40e2875078471422c4a0a1164204347f908a12227259081bda14d47e080583c088b (by decide +kernel)
def c165 := cc 2 9 9 998 3 989 3 6 15 0x1144a1506110262c00c845e (by decide +kernel)
def c166 := cc 2 9 9 9990 4 989 3 7 15 0x228e (by decide +kernel)
def c167 := cc 2 9 9 9991 4 989 3 7 15 0x1287 (by decide +kernel)
def c168 := cc 2 9 9 9992 4 989 3 7 15 0x250e (by decide +kernel)
def c169 := cc 2 9 9 9993 4 989 3 7 15 0x1647 (by decide +kernel)
def c170 := cc 2 9 9 9994 4 989 3 7 15 0x2a0e (by decide +kernel)
def c171 := cc 2 9 9 9995 4 989 3 7 15 0x721f21 (by decide +kernel)
def c172 := cc 2 9 9 9996 4 989 3 7 15 0x308e (by decide +kernel)
def c173 := cc 2 9 9 9997 4 989 3 7 15 0x1014288b9390837b429a8bc100b (by decide +kernel)
def c174 := cc 2 9 9 9998 4 989 3 7 15 0x8a250a830881914007d45e (by decide +kernel)
def c175 := cc 2 9 9 9999 4 989 3 7 15 0x228e50ea0e84701bd7143b23e4380a1445c9c841bda11dc5e0ded14728750742380c8b8a1d69f21c50911392c840ded07d23f06f68a3943a83c2380c8b8a1d69f21c1f4b837b451c50e50e5a7507643c2381f4b819170a38a1ca1cb4ea0ec87847037b706f6819170a3943a83c2380c8b8a1d69f21c510e22c4288711423a4b483e144508c92d28441f14250a2288b92e48a116250508b210fe42284889c964206f687c1bda0f06f68a3942504288711625050883e14450941422032283e284a15a5690e22c4a09c96421fc8450911392c840ded0f837b45096964206f6a710a1f9c4283e710a0f9c4287dc08b0fa81160f3502c1e2e8583c408b (by decide +kernel)
def c176 := cm 2 9 9 999 3 989 3 6 15 7 0 0 0x42d0b true (by decide +kernel) c166 c167 c168 c169 c170 c171 c172 c173 c174 c175
def c177 := cm 2 9 9 99 2 989 3 5 15 6 0 0 0x4220b true (by decide +kernel) c157 c158 c159 c160 c161 c162 c163 c164 c165 c176
def c178 := cm 2 9 9 99 2 89 2 5 15 5 0 0 0x1 false (by decide +kernel) c148 c149 c150 c151 c152 c153 c154 c155 c156 c177
def c179 := cm 2 9 9 9 1 89 2 5 15 5 0 0 0x1 true (by decide +kernel) c139 c140 c141 c142 c143 c144 c145 c146 c147 c178
def c180 := cc 2 9 9 9 1 99 3 5 15 0x11c7 (by decide +kernel)
def c181 := cc 2 9 9 9 1 199 3 5 15 0x1647 (by decide +kernel)
def c182 := cc 2 9 9 9 1 299 3 5 15 0x11470e38a1ca0e7270a38a250e38a8394308e80e11d915060f (by decide +kernel)
def c183 := cc 2 9 9 9 1 399 3 5 15 0x228e1c7223991c2887114250508b207e147144a1c81b23a030e228464941393403f70628e38e38e2c72c7323b23b21e11c87071142505088090b053a3fb061f8060f (by decide +kernel)
def c184 := cc 2 9 9 9 1 499 3 5 15 0x1147144a1ca1ca1507323a83144508b12d2845903f0821c450941422c81fb831471c7163991d90e1c728728569d41c87844388a128284404c583e91fd8307851c51c50e50e44744569d08ee4e438511c4a1646810640bf41805128541844098b07d22f07f418a38a238e28728541cb4ec8d038411c4a1506110420bec1805128541844098b06f62f082389d2e481316007d22f04a2c51c5128728728541d69d9184708238942a0c2208417810d4028942a0c220645037a2f082389d2e481914007d45e0fc5883871c88e8470051285418440c8a06445e1473276476440c8b810d4510e238942444e9504e4b92288e258a8308801e00e250a8308819141e0645144a1506110322801e00e274b9206450fa283c3e8a3e84be168583c1f07c1f (by decide +kernel)
def c185 := cc 2 9 9 9 1 599 3 5 15 0x1647 (by decide +kernel)
def c186 := cc 2 9 9 9 1 699 3 5 15 0x228e2c71c719394250e647306a0ec87506c8e0e228488969393903f6061f (by decide +kernel)
def c187 := cc 2 9 9 9 1 799 3 5 15 0x8a38a1c64e58a11c288a11625050880868fc50e40dc9cc1871142324a0991a01fa8303eae0435c85c18a38a1ca1ca0e889d3a11d916470a1162504e4b2103223fa0790e144388a1282144508b12828441f14250a2274b22c88a1162504e4b210fe4228474991642047a87c0c8b0a6a4fd061f9060f (by decide +kernel)
def c188 := cc 2 9 9 90 2 899 3 5 15 0x238e (by decide +kernel)
def c189 := cc 2 9 9 91 2 899 3 5 15 0x4b1ca1 (by decide +kernel)
def c190 := cc 2 9 9 92 2 899 3 5 15 0x250e (by decide +kernel)
def c191 := cc 2 9 9 93 2 899 3 5 15 0xc23a03 (by decide +kernel)
def c192 := cc 2 9 9 94 2 899 3 5 15 0x2c8e (by decide +kernel)
def c193 := cc 2 9 9 95 2 899 3 5 15 0x206f5c086b90b03 (by decide +kernel)
def c194 := cc 2 9 9 96 2 899 3 5 15 0x10a21c45896942204347e (by decide +kernel)
def c195 := cc 2 9 9 97 2 899 3 5 15 0x228e50e74e6476438a1d69d41847724508c92828459081911fd03147287327323b21c50ea0f08ee481bd7021a8a12227259081f4a19047e07c583c088b07d03 (by decide +kernel)
def c196 := cc 2 9 9 98 2 899 3 5 15 0x11471471c7143993969d41647643c2390e00e250ad340813160fa45f60c3e (by decide +kernel)
def c197 := cc 2 9 9 990 3 899 3 6 15 0x228e (by decide +kernel)
def c198 := cc 2 9 9 991 3 899 3 6 15 0x4a1ca1 (by decide +kernel)
def c199 := cc 2 9 9 992 3 899 3 6 15 0x250e (by decide +kernel)
def c200 := cc 2 9 9 993 3 899 3 6 15 0x591d69 (by decide +kernel)
def c201 := cc 2 9 9 994 3 899 3 6 15 0x2b4e (by decide +kernel)
def c202 := cc 2 9 9 995 3 899 3 6 15 0x4050962a0b9390810d17d03 (by decide +kernel)
def c203 := cc 2 9 9 996 3 899 3 6 15 0x390e (by decide +kernel)
def c204 := cc 2 9 9 997 3 899 3 6 15 0x228e2872872839d3a11d91c0645f21c8700a1445c9c841bda14d45e080587c088b (by decide +kernel)
def c205 := cc 2 9 9 998 3 899 3 6 15 0x1144a1506110262c00fa45e (by decide +kernel)
def c206 := cc 2 9 9 9990 4 899 3 7 15 0x228e (by decide +kernel)
def c207 := cc 2 9 9 9991 4 899 3 7 15 0x1287 (by decide +kernel)
def c208 := cc 2 9 9 9992 4 899 3 7 15 0x250e (by decide +kernel)
def c209 := cc 2 9 9 9993 4 899 3 7 15 0x1647 (by decide +kernel)
def c210 := cc 2 9 9 9994 4 899 3 7 15 0x2b4e (by decide +kernel)
def c211 := cc 2 9 9 9995 4 899 3 7 15 0x20435f21 (by decide +kernel)
def c212 := cc 2 9 9 9996 4 899 3 7 15 0x308e (by decide +kernel)
def c213 := cc 2 9 9 9997 4 899 3 7 15 0x1014288b9390837b429a8bc100b (by decide +kernel)
def c214 := cc 2 9 9 9998 4 899 3 7 15 0x8a250a830881914007d45e (by decide +kernel)
def c215 := cc 2 9 9 9999 4 899 3 7 15 0x8a3943a83a11c0645c50ec8f90e0285117272106f683e917837b451ca1d41d08e0322e287647c8707d2e0ded147143943969d41d90f08e07d2e0645c28e50ea0f08e0322e2875a7c8706f6e0ded147143943969d41d90f08e06f6e0645c28e50ea0f08e0322e2875a7c87144388b10a21c4508e92d20f851142324b4a1107c5094288a221c4508e92827243ee48a116250508b210fe42284889c964206f687c1bda0f06f68a3942504288711625050883e14450941422032283e284a15a5690e22c4a09c96421fc8450911392c840ded0f837b45096964206f6a710a1f9c4283e710a0f9c4287dbe8b07a81161f3502c1e2d0583c3e8b (by decide +kernel)
def c216 := cm 2 9 9 999 3 899 3 6 15 7 0 0 0x42a0b true (by decide +kernel) c206 c207 c208 c209 c210 c211 c212 c213 c214 c215
def c217 := cm 2 9 9 99 2 899 3 5 15 6 0 0 0x41c8b true (by decide +kernel) c197 c198 c199 c200 c201 c202 c203 c204 c205 c216
def c218 := cm 2 9 9 9 1 899 3 5 15 5 0 0 0x1 true (by decide +kernel) c188 c189 c190 c191 c192 c193 c194 c195 c196 c217
def c219 := cc 2 9 9 90 2 999 3 5 15 0x238e (by decide +kernel)
def c220 := cc 2 9 9 91 2 999 3 5 15 0xa83983 (by decide +kernel)
def c221 := cc 2 9 9 92 2 999 3 5 15 0x288e (by decide +kernel)
def c222 := cc 2 9 9 93 2 999 3 5 15 0x871142444b49c9c81fa83 (by decide +kernel)
def c223 := cc 2 9 9 94 2 999 3 5 15 0x2144388a1282726107e (by decide +kernel)
def c224 := cc 2 9 9 95 2 999 3 5 15 0x228e50e64e6475038a1d41ce9847644508b12827259081911fc831471c7163969d08e28744744611f21f211423a4c8b21023d41908fc098b07e8307c83 (by decide +kernel)
def c225 := cc 2 9 9 96 2 999 3 5 15 0x451c51c71c50e64e6475a7503b92288e258a830882105e00e250a8308812160c845f40c3e (by decide +kernel)
def c226 := cc 2 9 9 97 2 999 4 6 15 0x1147 (by decide +kernel)
def c227 := cc 2 9 9 97 2 1999 4 6 15 0x250e (by decide +kernel)
def c228 := cc 2 9 9 97 2 2999 4 6 15 0x2b4e (by decide +kernel)
def c229 := cc 2 9 9 97 2 3999 4 6 15 0x390e (by decide +kernel)
def c230 := cc 2 9 9 97 2 4999 4 6 15 0x1144509414220262c0fa47e (by decide +kernel)
def c231 := cc 2 9 9 97 2 5999 4 6 15 0x4a1ca1 (by decide +kernel)
def c232 := cc 2 9 9 97 2 6999 4 6 15 0x5c9d91 (by decide +kernel)
def c233 := cc 2 9 9 97 2 7999 4 6 15 0x4508b12827259081911fd03 (by decide +kernel)
def c234 := cc 2 9 9 97 2 8999 4 6 15 0x228e287287283a2288e84772591c28458941422c840c88ff21c870a2284649690a2284649694220f8a128541444388a11d2504e487dc91422c4b4a116421fc8450911392c8411dd0f846161f449e0a8587c088b (by decide +kernel)
def c235 := cc 2 9 9 97 2 9999 5 7 15 0x1147 (by decide +kernel)
def c236 := cc 2 9 9 97 2 19999 5 7 15 0x1287 (by decide +kernel)
def c237 := cc 2 9 9 97 2 29999 5 7 15 0x2a0e (by decide +kernel)
def c238 := cc 2 9 9 97 2 39999 5 7 15 0x308e (by decide +kernel)
def c239 := cc 2 9 9 97 2 49999 5 7 15 0x8a2284a0a110191408f47e (by decide +kernel)
def c240 := cc 2 9 9 97 2 59999 5 7 15 0x1287 (by decide +kernel)
def c241 := cc 2 9 9 97 2 69999 5 7 15 0x1647 (by decide +kernel)
def c242 := cc 2 9 9 97 2 79999 5 7 15 0x20435f21 (by decide +kernel)
def c243 := cc 2 9 9 97 2 89999 5 7 15 0x1142444e4b21037b429a8fc118b (by decide +kernel)
def c244 := cc 2 9 9 97 2 99999 5 7 15 0x8a38a1ca1cc8ea0ec878470a12227259081bda11dc7e0ded037ae14728750742380c8b8a1d69f21c1f4b837b451c50e50e5a7507643c2381f4b819170a38a1ca1cb4ea0ec8784703e970322e14728750784701917143ad3e43837b714728750784701917143ad3e438a2284a128488a22649c9725690a116250508b210fe42144388b12d28443e142444e4b21037b43e0ded0f837b451142509425a5695041c458941392c843f908510e22c4a0a110f850911392c840ded0f837b4288a128284406450f85096964206f6a710a1f9c4287e710a0f9c4283dc60b0fa85161f3d42c1e2d8587c408b (by decide +kernel)
def c245 := cm 2 9 9 97 2 9999 4 6 15 7 0 0 0x42a8b false (by decide +kernel) c235 c236 c237 c238 c239 c240 c241 c242 c243 c244
def c246 := cm 2 9 9 97 2 999 3 5 15 6 0 0 0x41f8b false (by decide +kernel) c226 c227 c228 c229 c230 c231 c232 c233 c234 c245
def c247 := cc 2 9 9 98 2 999 3 5 15 0x1147147144a1cc9ca1507423b9390e00e250a8308810d41908bec18a250a830881316006f62f0a3943a83a11c288a12828440645023d1f871c71507847844388a12828440645047a3f0262c51ca1d41d08e037ae1c71c511e11c0deb8191451142504288711425050883e14450941422032283e1c7444e90e2284649414221f844388a128284406450f81914388e9392032283e8a1f0fe2c7d093c2b0b0783e160f0322c3e (by decide +kernel)
def c248 := cc 2 9 9 99 2 999 4 6 15 0x228e (by decide +kernel)
def c249 := cc 2 9 9 99 2 1999 4 6 15 0x258e (by decide +kernel)
def c250 := cc 2 9 9 99 2 2999 4 6 15 0x308e (by decide +kernel)
def c251 := cc 2 9 9 99 2 3999 4 6 15 0x8a2284a09c9010d40c847e (by decide +kernel)
def c252 := cc 2 9 9 99 2 4999 4 6 15 0x11471c7223a11c288a1282844064501f51f851c512c72c5c9d910e2284a0a11010d40c88fc086a28e38e50e88e74a83a11e11c1c450941422032281911f81914288a1282844064503223f0a2284a08510e2284a0a1107c288a1282844064507c388e2889d21c4508c92827243ee48711425050880c8a1f03228711d2724064507d143e2045915d27857161f07e2c1e (by decide +kernel)
def c253 := cc 2 9 9 99 2 5999 4 6 15 0x4e9cb1 (by decide +kernel)
def c254 := cc 2 9 9 99 2 6999 4 6 15 0x681dc9 (by decide +kernel)
def c255 := cc 2 9 9 99 2 7999 4 6 15 0x8a21c4509410a21c4589413920f8a1285113a591644508b12827259087f21142444c8b21023d43e0645847727e83 (by decide +kernel)
def c256 := cc 2 9 9 990 3 8999 4 7 15 0x228e (by decide +kernel)
def c257 := cc 2 9 9 991 3 8999 4 7 15 0x1287 (by decide +kernel)
def c258 := cc 2 9 9 992 3 8999 4 7 15 0x250e (by decide +kernel)
def c259 := cc 2 9 9 993 3 8999 4 7 15 0x1647 (by decide +kernel)
def c260 := cc 2 9 9 994 3 8999 4 7 15 0x2a0e (by decide +kernel)
def c261 := cc 2 9 9 995 3 8999 4 7 15 0x20435f21 (by decide +kernel)
def c262 := cc 2 9 9 996 3 8999 4 7 15 0x340e (by decide +kernel)
def c263 := cc 2 9 9 997 3 8999 4 7 15 0x228871162144388a11d25a41f0a2284649694220f8a128511444388a11d2504e487dc91422c4a0a116421fc8450911392c840ded0f837b429a93c100b (by decide +kernel)
def c264 := cc 2 9 9 998 3 8999 4 7 15 0x8511425050880c8a0c847e (by decide +kernel)
def c265 := cc 2 9 9 9990 4 8999 4 8 15 0x228e (by decide +kernel)
def c266 := cc 2 9 9 9991 4 8999 4 8 15 0x1287 (by decide +kernel)
def c267 := cc 2 9 9 9992 4 8999 4 8 15 0x250e (by decide +kernel)
def c268 := cc 2 9 9 9993 4 8999 4 8 15 0x1647 (by decide +kernel)
def c269 := cc 2 9 9 9994 4 8999 4 8 15 0x2a0e (by decide +kernel)
def c270 := cc 2 9 9 9995 4 8999 4 8 15 0x810d7 (by decide +kernel)
def c271 := cc 2 9 9 9996 4 8999 4 8 15 0x308e (by decide +kernel)
def c272 := cc 2 9 9 9997 4 8999 4 8 15 0x80a1445c9c841bda11dc5e0ded (by decide +kernel)
def c273 := cc 2 9 9 9998 4 8999 4 8 15 0x8a250a830881914006445e (by decide +kernel)
def c274 := cc 2 9 9 9999 4 8999 4 8 15 0x8a3943a83a11c06f5c50ec8f90e284889c964206f683e91f837b451ca1d41d08e0322e2875a7c8707d2e0ded14728750742380c8b8a1d69f21c1f4b837b451c50e50e5a7507643c2381f4b819170a3943a83c2380c8b8a1d69f21c511425094244511324e4b92144388a11d25a43e1422c4a0a116421fc84288711625a50887c284889c964206f687c1bda1f06f68a2284a1284b4ad2a08388b12827259087f210a21c4589414221f0a12227259081bda1f06f68511425050880c8a1f0a12d2c840ded4e2143f38850fce2141f38850fb7d160f5022c1e684583c5a0b (by decide +kernel)
def c275 := cm 2 9 9 999 3 8999 4 7 15 8 0 0 0x43e8b true (by decide +kernel) c265 c266 c267 c268 c269 c270 c271 c272 c273 c274
def c276 := cm 2 9 9 99 2 8999 4 6 15 7 0 0 0x42a0b true (by decide +kernel) c256 c257 c258 c259 c260 c261 c262 c263 c264 c275
def c277 := cc 2 9 9 990 3 9999 4 7 15 0x228e (by decide +kernel)
def c278 := cc 2 9 9 991 3 9999 4 7 15 0x13a7 (by decide +kernel)
def c279 := cc 2 9 9 992 3 9999 4 7 15 0x258e (by decide +kernel)
def c280 := cc 2 9 9 993 3 9999 4 7 15 0x611dc9 (by decide +kernel)
def c281 := cc 2 9 9 994 3 9999 4 7 15 0x2e4e (by decide +kernel)
def c282 := cc 2 9 9 995 3 9999 4 7 15 0x1142444c8b21023d41908fc0c8b (by decide +kernel)
def c283 := cc 2 9 9 996 3 9999 4 7 15 0x851142444e48086a06447e (by decide +kernel)
def c284 := cc 2 9 9 997 3 9999 4 7 15 0x8a3943a83a11c06f5c50eb4f90f908a12227259081bda0fa47e0ded14728750742380c8b8a1d69f21c1f4b837b451c50e50e5a7507643c2381f4b819170a38a1ca1cb4ea0ec8784703e970322e14728750784701917143ad3e43837b714728750784701917143ad3e438a2284a128488a22649c9725690a116250508b210fe42144388b12d28443e142444e4b21037b43e0ded0f837b451142509425a5695041c458941392c843f908510e22c4a0a110f850911392c840ded0f837b4288a128284406450f85096964206f6a710a1f9c4287e710a0f9c4283dbf8b0fa80161f34e2c1e2e4583c400b (by decide +kernel)
def c285 := cc 2 9 9 998 3 9999 4 7 15 0x1147287647104388a1282845083f021a8821c4889c90191406447e15c58e3911d08e037ae10428e388a1284e9322c88510e2284a09c90f8388a128284404350f810d4288a128284406450f8388e9392032283e8a1f0fa28fa12f81e (by decide +kernel)
def c286 := cc 2 9 9 999 3 9999 5 8 15 0x1147 (by decide +kernel)
def c287 := cc 2 9 9 999 3 19999 5 8 15 0x250e (by decide +kernel)
def c288 := cc 2 9 9 999 3 29999 5 8 15 0x2c8e (by decide +kernel)
def c289 := cc 2 9 9 999 3 39999 5 8 15 0x10322e (by decide +kernel)
def c290 := cc 2 9 9 999 3 49999 5 8 15 0x4410e244428871142504e483e14450941422032283e147284a1645910e2284a0a11010d43e04350e23a4e480c8a0fa287c3e8a3e849e (by decide +kernel)
def c291 := cc 2 9 9 999 3 59999 5 8 15 0x1327 (by decide +kernel)
def c292 := cc 2 9 9 999 3 69999 5 8 15 0x1847 (by decide +kernel)
def c293 := cc 2 9 9 999 3 79999 5 8 15 0x106f6e08f5 (by decide +kernel)
def c294 := cc 2 9 9 999 3 89999 5 8 15 0x451c50e50e5a7507643c2381f4b837b40c8b851ca1d41e11c0645c50eb4f90e0fa5c51ca1d41e11c0645c50eb4f90e0fa5c51c50e50e5a7507643c2381f4b819170a38a1ca1cb4ea0ec878470a38e22c4b4851142324b4a1107c5094288a221c4508e92827243ee48a116250508b210fe42284889c964206f687c1bda0f06f6819170a2284a08510e22c4a0a1107c288a1282844064507c50942b4ad21c458941392c843f908a12227259081bda1f06f68a12d2c840ded4e2143f388507ce2143f38850fb7d160f5022c1e684587c5d0b (by decide +kernel)
def c295 := cc 2 9 9 999 3 99999 6 9 15 0x1147 (by decide +kernel)
def c296 := cc 2 9 9 999 3 199999 6 9 15 0x250e (by decide +kernel)
def c297 := cc 2 9 9 999 3 299999 6 9 15 0x2c8e (by decide +kernel)
def c298 := cc 2 9 9 999 3 399999 6 9 15 0x10322e (by decide +kernel)
def c299 := cc 2 9 9 999 3 499999 6 9 15 0x1144511c45094274941644510e22c4a09c907c208711425050883e043514450941422032283e104388e9392032283e1f4514450991010d41f4507c29b4be (by decide +kernel)
def c300 := cc 2 9 9 999 3 599999 6 9 15 0x12c7 (by decide +kernel)
def c301 := cc 2 9 9 999 3 699999 6 9 15 0x1847 (by decide +kernel)
def c302 := cc 2 9 9 999 3 799999 6 9 15 0x83217 (by decide +kernel)
def c303 := cc 2 9 9 999 3 899999 6 9 15 0x8a38a1ca1cb4ea0ec8784703e970322e14728750784701917143ad3e4383e97147143943969d41d90f08e06f6e0ded0322e14728750784701917143ad3e438a2284a128488a22648388a11d2504e487dc95a428458941422c843f908510e22c4b4a110f850911392c840ded0f837b43e0ded14450942509695a541071162504e4b210fe42144388b12828443e142444e4b21037b43e0ded0a2284a0a11019143e1425a59081bda9c4287e710a1f9c4283e710a1f6fa2c1ea04587cd40b (by decide +kernel)
def c304 := cc 2 9 9 9990 4 999999 6 10 15 0x228e (by decide +kernel)
def c305 := cc 2 9 9 9991 4 999999 6 10 15 0x12c7 (by decide +kernel)
def c306 := cc 2 9 9 9992 4 999999 6 10 15 0x250e (by decide +kernel)
def c307 := cc 2 9 9 9993 4 999999 6 10 15 0x1727 (by decide +kernel)
def c308 := cc 2 9 9 9994 4 999999 6 10 15 0x2c8e (by decide +kernel)
def c309 := cc 2 9 9 9995 4 999999 6 10 15 0x829d7 (by decide +kernel)
def c310 := cc 2 9 9 9996 4 999999 6 10 15 0x851142444e48086a04347e (by decide +kernel)
def c311 := cc 2 9 9 9997 4 999999 6 10 15 0x228e2872872d3a83b21e11c0dedc1bda0645c28e2872872d3a83b21e11c0dedc0c8b851c50e50e5a7507643c23851c711625a40144a1325698441e2874451100e2509d2a0b920f724050962a0c239083f21014288b9390837b41e0ded07837b40c8b851ca128200a238962a0c220f0051285418440c8a0f143ad2b480712c5417272107e420285117272106f683c1bda028569c841bdb388507ce2141f38850fce2143edf4587d408b (by decide +kernel)
def c312 := cc 2 9 9 9998 4 999999 6 10 15 0x114dae (by decide +kernel)
def c313 := cc 2 9 9 99990 5 999999 6 11 15 0x228e (by decide +kernel)
def c314 := cc 2 9 9 99991 5 999999 6 11 15 0x12c7 (by decide +kernel)
def c315 := cc 2 9 9 99992 5 999999 6 11 15 0x250e (by decide +kernel)
def c316 := cc 2 9 9 99993 5 999999 6 11 15 0x1727 (by decide +kernel)
def c317 := cc 2 9 9 99994 5 999999 6 11 15 0x2c8e (by decide +kernel)
def c318 := cc 2 9 9 99995 5 999999 6 11 15 0x1047ae08f5 (by decide +kernel)
def c319 := cc 2 9 9 99996 5 999999 6 11 15 0x1021ae (by decide +kernel)
def c320 := cc 2 9 9 99997 5 999999 6 11 15 0x228e2872872d3a83b21e11c0dedc0c8b851c50e50e5a7507643c23851c711625a40144a1325698441e284a14451100e2509d2a0b920f724050962a0c239083f21014288b9390837b41e0ded07837b40c8b8511425040144712c5418441e00a250a8308819141e284a15a56900e258a82e4e420fc84050a22e4e420ded07837b4050ad390837b6710a0f9c4283e710a1f9c4287dbe8b (by decide +kernel)
def c321 := cc 2 9 9 99998 5 999999 6 11 15 0x114dae (by decide +kernel)
def c322 := cc 2 9 9 999990 6 999999 6 12 15 0x228e (by decide +kernel)
def c323 := cc 2 9 9 999991 6 999999 6 12 15 0x12c7 (by decide +kernel)
def c324 := cc 2 9 9 999992 6 999999 6 12 15 0x250e (by decide +kernel)
def c325 := cc 2 9 9 999993 6 999999 6 12 15 0x1727 (by decide +kernel)
def c326 := cc 2 9 9 999994 6 999999 6 12 15 0x2c8e (by decide +kernel)
def c327 := cc 2 9 9 999995 6 999999 6 12 15 0x823d7 (by decide +kernel)
def c328 := cc 2 9 9 999996 6 999999 6 12 15 0x1021ae (by decide +kernel)
def c329 := cc 2 9 9 999997 6 999999 6 12 15 0x228e50ea0f08e0322e2875a7c87144388b12d2144508c92d28441f14250a2288b92e48a116250508b210fe42284889c964206f687c1bda0f06f68a2284a08510e22c4a0a1107c288a1282844064507c50942b4ad21c458941392c843f908a12227259081bda1f06f68a12d2c840ded4e2143f388507ce2141f3885 (by decide +kernel)
def c330 := cc 2 9 9 999998 6 999999 6 12 15 0x220e28e38e2873a7323b938086b819170a2284a080288e250a830883c0144a150611032283c38e749d201c4a1325417241ee48071285418440c8a0f032280713a5c9032287d141e1f450787d143e (by decide +kernel)
def c331 := cc 2 9 9 999999 6 999999 6 12 15 0x11472873238086b8410e23a428871142504e483e14450941422032283e147287645910e2284a0a11010d43e04350e23a4e480c8a0fa287c3e8a0f163b93823d7144509410a21c4589414220f8511425050880c8a0f8a1285695a4388b12827259087f21142444e4b21037b43e0ded1425a59081bda9c4287e710a0f9c428a228428871142444c883e14450941392021a83e14450991010d41f4507c58ee4b9228474991642047a87c11ea284b4b21037b538850fce214589c9023d538854e2143f388507ce2141f3885 (by decide +kernel)
def c332 := cm 2 9 9 99999 5 999999 6 11 15 12 0 0 0x5be8b true (by decide +kernel) c322 c323 c324 c325 c326 c327 c328 c329 c330 c331
def c333 := cm 2 9 9 9999 4 999999 6 10 15 11 0 0 0x5408b true (by decide +kernel) c313 c314 c315 c316 c317 c318 c319 c320 c321 c332
def c334 := cm 2 9 9 999 3 999999 6 9 15 10 0 0 0x4d08b true (by decide +kernel) c304 c305 c306 c307 c308 c309 c310 c311 c312 c333
def c335 := cm 2 9 9 999 3 99999 5 8 15 9 0 0 0x45a0b false (by decide +kernel) c295 c296 c297 c298 c299 c300 c301 c302 c303 c334
def c336 := cm 2 9 9 999 3 9999 4 7 15 8 0 0 0x4338b false (by decide +kernel) c286 c287 c288 c289 c290 c291 c292 c293 c294 c335
def c337 := cm 2 9 9 99 2 9999 4 6 15 7 0 0 0x42a0b true (by decide +kernel) c277 c278 c279 c280 c281 c282 c283 c284 c285 c336
def c338 := cm 2 9 9 99 2 999 3 5 15 6 0 0 0x4160b false (by decide +kernel) c248 c249 c250 c251 c252 c253 c254 c255 c276 c337
def c339 := cm 2 9 9 9 1 999 3 5 15 5 0 0 0x1 true (by decide +kernel) c219 c220 c221 c222 c223 c224 c225 c246 c247 c338
def c340 := cm 2 9 9 9 1 99 2 5 15 5 0 0 0x1 false (by decide +kernel) c180 c181 c182 c183 c184 c185 c186 c187 c218 c339
def c341 := cm 2 9 9 9 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c121 c122 c123 c124 c135 c136 c137 c138 c179 c340
def c342 := cc 4 1 1 1 1 1 1 5 15 0x224e28e24e24e38e24e28e28e24e40e0f (by decide +kernel)
def c343 := cc 4 1 3 1 1 3 1 5 15 0x220e24e2ce28e2ce20e24e38e2ce40e0f (by decide +kernel)
def c344 := cc 4 1 7 1 1 7 1 5 15 0x8a38b38839038838a38938a38a38b38e39438e394387c51ca1c51ca1c49c51c49c51c59c71c71ca1c712075072043e0f (by decide +kernel)
def c345 := cc 4 1 9 1 1 9 1 5 15 0x11071671c720750728451ca1ca1cd1ca11071471271671472071672872075072843e0f (by decide +kernel)
def c346 := cc 4 2 1 2 1 1 1 5 15 0x1087 (by decide +kernel)
def c347 := cc 4 2 3 2 1 3 1 5 15 0x1087 (by decide +kernel)
def c348 := cc 4 2 7 2 1 7 1 5 15 0x1107 (by decide +kernel)
def c349 := cc 4 2 9 2 1 9 1 5 15 0x10c7 (by decide +kernel)
def c350 := cc 4 3 1 3 1 1 1 5 15 0x1087 (by decide +kernel)
def c351 := cc 4 3 3 3 1 3 1 5 15 0x1087 (by decide +kernel)
def c352 := cc 4 3 7 3 1 7 1 5 15 0x12e7 (by decide +kernel)
def c353 := cc 4 3 9 3 1 9 1 5 15 0x1347 (by decide +kernel)
def c354 := cc 4 4 1 4 1 1 1 5 15 0x1287 (by decide +kernel)
def c355 := cc 4 4 3 4 1 3 1 5 15 0x1147 (by decide +kernel)
def c356 := cc 4 4 7 4 1 7 1 5 15 0x214e14e14e18e18e28e28e50e28e58e1f (by decide +kernel)
def c357 := cc 4 4 9 4 1 9 1 5 15 0x214e20e18e18e38e14e28e18e28e50e0f (by decide +kernel)
def c358 := cc 4 5 1 5 1 1 1 5 15 0x8e38e38f38e3a838a38f39c38e3ae3a320f (by decide +kernel)
def c359 := cc 4 5 3 5 1 3 1 5 15 0x238e38e38e70e38e50e38e38e38e8ce1f (by decide +kernel)
def c360 := cc 4 5 7 5 1 7 1 5 15 0x8f3b83a3228eb8e8c8a38e381cc1030a03f2871c519c791c71c70e604182065c1fa83ae39c20f1e71471471c71e71c71c72873873871c541ce10f8a3c63a3250e8ce388a39c3815f78c5412e70c60418306501f8e3a338e38f9c28e1cce1c7103c82848c1fa031c72339f21471c380afb81196f103c1e0f (by decide +kernel)
def c361 := cc 4 5 9 5 1 9 1 5 15 0x11c75c73875071471c71c72471c73871e71e4e1ca10072389030f85e00389838c1787c71e31d195078c746451ce1c71cb9c083060c501f8e39c394238e8ce0465e315c41e0f (by decide +kernel)
def c362 := cc 4 6 1 6 1 1 1 5 15 0x8e38e39738e3a338a38e39f38e3a339c20f (by decide +kernel)
def c363 := cc 4 6 3 6 1 3 1 5 15 0x228e38e38e28e38e38e38e70e70eb8e1f (by decide +kernel)
def c364 := cc 4 6 7 6 1 7 1 5 15 0x11471c72e73874678c746631d191472470e71e71440051306a02f14738714738700288e260ef05e0f1473870e73870e47130602305e30e70e388739238e2289030002322f078e3a33873a3381197704e11c74672e451d19c71c70e1472872840a20e11707e80c71c8ce14714381c8284233783f03c1e1f (by decide +kernel)
def c365 := cc 4 6 9 6 1 9 1 5 15 0x8a38e39c39439c3c63a3318e8c8a39738e38e3800a250a30bc71ce1c71ce1dc1ce1078a39c38e3923a339c238e5ce308e3923a339420f1c73871c471c91c7103897208c178e3a339c248e8ce0465dc15041e1f (by decide +kernel)
def c366 := cc 4 7 1 7 1 1 1 5 15 0x2a0eb4ea08c389248e90e4892396392248e48e3081a4103240fcb1cd1c9107ad392396392248e58e58e4896392278e48820640c0b42f4872440069206cc2f0f9e3bc3a4258e78e48e58eb4e489238c258e489239e3861040c183661f83d69cb1d41c91cf1cd1c915a75a70611e4c181985ea0e488020640c81c80bc3e0f (by decide +kernel)
def c367 := cc 4 7 3 7 1 3 1 5 15 0x13c79072c7667787247247347244b1cf1c912472475a72c724521cb107ad3a4230e28963a4392258e48ad3923963a83922a0ea0e5883c0b4bad248e48e30a8392290e0040c81a80bc91cf1c010320640d985e90e488020640cc1b30bc1e1f (by decide +kernel)
def c368 := cc 4 7 7 7 1 7 2 5 15 0x5e1d21 (by decide +kernel)
def c369 := cc 4 7 7 7 1 17 2 5 15 0x248e48e48e58e489e392290e488c240c81805a17820640c0cc2f009240cc18cc2f0020660fc05e1f (by decide +kernel)
def c370 := cc 4 7 7 7 1 27 2 5 15 0x12c7 (by decide +kernel)
def c371 := cc 4 7 7 7 1 37 2 5 15 0x491cb1c912872c7244f1c910020640d405ea0e50820640c0cc2f00c240cc18b42f0020660ed05e1f (by decide +kernel)
def c372 := cc 4 7 7 7 1 47 2 5 15 0x248e0d20818481f8c38f1c1221210f03f12381221411e07e18724385104885a4f03f1239031220a10a0da0fcc183c0f20818b43f1a7123891c68e40d21ca0e66702442423c0fcc18610508505987e05885a4b41f83e58e3082060c19687e48e5a72c448e48702442d25a0fc48e164142121330fc48e30ad39830c21210e0c0e18fd0183ed1d212471439032471e3921cf0e60d99c1a4242169b41f81221211e07e02d2fe0da2a0c3e0f (by decide +kernel)
def c373 := cc 4 7 7 7 1 57 2 5 15 0x6d1d41 (by decide +kernel)
def c374 := cc 4 7 7 7 1 67 2 5 15 0x248e90e58e78e48a83942006120640d685ecce5082c9033060b417da396248e48e2471438f1c81a438f1c913c3969cb140600612c569b41783e1f (by decide +kernel)
def c375 := cc 4 7 7 7 1 77 2 5 15 0x15a7 (by decide +kernel)
def c376 := cc 4 7 7 7 1 87 2 5 15 0x491d21ca1d41d69d99cf15072441e4819830480bd69cb102d2ef0bc21f (by decide +kernel)
def c377 := cc 4 7 7 7 1 97 2 5 15 0x9a3801a48190350179439220d240c8181685e020640c480bc101bda2cc81697b45693c72d3891c81a8398307885a402d23f50690e1641221693c0fc50e5a7143969c48e90e9083c42d25a0fe019639e1c48e5a70790908f060b447e0781e30e1e71238b1c819a3941cb4e688012258ad3202f40648a4201682f01697f06d107cd1c9103c84843c0fc48e04884845a1f861c78e0910a08b41f8f1c0a10b48f03f123a438610908905e03f2439a22442422d102063f8060f24386905885a5683f1e39031220f10b4c80fd019238f1c91c90e5a7483ad2f0e07948781800b48bc024569005a45e1e71639238f1c90e7875a599c0f290da20f0178048ad23c05e244003ca420f122002452107800d1b441e24400612c56907891244012268ad20f5a40122b4825941e096509624f0282c3f60c3ee0c1e1f (by decide +kernel)
def c378 := cm 4 7 7 7 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c368 c369 c370 c371 c372 c373 c374 c375 c376 c377
def c379 := cc 4 7 9 7 1 9 2 5 15 0x15a7 (by decide +kernel)
def c380 := cc 4 7 9 7 1 19 2 5 15 0x491ca1c915a728491d99cb12472c724461040c183330fca1c40c103060ed07e0f (by decide +kernel)
def c381 := cc 4 7 9 7 1 29 2 5 15 0x5e1d41 (by decide +kernel)
def c382 := cc 4 7 9 7 1 39 2 5 15 0x11872c72441e41830b43f487244103060c781f8c3a838d20818306b41fad396368ef0a820f (by decide +kernel)
def c383 := cc 4 7 9 7 1 49 2 5 15 0x923a8396392208190302d0bc030903306280bed1e415046120660c03c0bc79c50e2872439032c72c4b4e5a70285210330bd0180612c5411685e002c5c1f80bc1f02d2f68c8248e3c7163941cc1ad3800d1505e05e1849150402d0bc05a5de15060184f17065a0bc30e3473c38f1c0058b33202f0c3921c00613c641b417921d210048a8368819117c030783e1f (by decide +kernel)
def c384 := cc 4 7 9 7 1 59 2 5 15 0x5e1d41 (by decide +kernel)
def c385 := cc 4 7 9 7 1 69 2 5 15 0x491d41c91287487040c1832407e48e3082060819e07e50e34a439a3e0f20ad20f (by decide +kernel)
def c386 := cc 4 7 9 7 1 79 2 5 15 0x248e48e58e78e48a4394258e58e489a3922a0e58bc39e20f (by decide +kernel)
def c387 := cc 4 7 9 7 1 89 2 5 15 0x12875a72c74872c521ca10040c81983b417ad394368eccad2020640c5a0bc91c90e40c91c90e347244f0e60d41c12258a8207817969cd1002452170605a45ea0c3e1f (by decide +kernel)
def c388 := cc 4 7 9 7 1 99 2 5 15 0x258e103060c5a0fcd1c91040c1832d07e48e2c7143941cc1ad381621411987e0c20a10a0a80fc0b10c0cb41fa830c20d10e0e407e05a2e070db441f3472440b4bc82b4a839a248e2c720648e3c71e3999cc1a4384882c4282cc3f2d38488484383f01fa830f923999c50e0508504781f80e1b81c372116386105885a4f03f24390302d2f68c8280c91c68e58923921c90eb47706b4e12214116881691f81221692d07e247487123941de0e2472d38b1cb190778461162589221220a109087c5884884843c21f7840f20f103e12214116887c0910b481f0b10f08080a87c1a8b0e125f03a2c1fc0c3f00c1e0f (by decide +kernel)
def c389 := cm 4 7 9 7 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c379 c380 c381 c382 c383 c384 c385 c386 c387 c388
def c390 := cc 4 8 1 8 1 1 1 5 15 0xbc3a4248e48e50e78e48e78e68e489638c290e48ad39221f2472c71240f20c19687e58e78e508d389268eb4e489238c278e4883d69d21347244f1fc1de15a541ca1507344f1c612c71a6d1de13c541c915a72441eb4e7896392258e488d3943ad396258e78e48923923b339420f34734724491cb1c910c20818306cc3f2c7184f1c91247487b472441eb4e689a38d258e68e48a8396258e30a439220284790f02f5a72c46130601682f2c71238c268e4871638c25a7206588f200cc2f2d380309a21685e003092300c0b48bd4187c3e0f (by decide +kernel)
def c391 := cc 4 8 3 8 1 3 1 5 15 0x569cb1d21de1d215075a748491cb1d21c9124724724491cb1d21c912c72c72441e48e48e90e4896396392248e48e90e4892392278e4883c91cb1d41cb12471a4b1c912472c7507244b1c793c71e41e48e58e48bc394278e3ca4392248e58e4882c9033060b417a439420d240ca102d0bc1e1f (by decide +kernel)
def c392 := cc 4 8 7 8 1 7 2 5 15 0x4b1cb1ca1c9128724569c91c1840c20b07e58e30963a439220f (by decide +kernel)
def c393 := cc 4 8 7 8 1 17 2 5 15 0x92392396392290e489e392206130605a17804920660cb417da3b3258da3b32b48c3891c0c21211203f16390366730630e2870c2091090a407e2c73c381e1f (by decide +kernel)
def c394 := cc 4 8 7 8 1 27 2 5 15 0x13c7 (by decide +kernel)
def c395 := cc 4 8 7 8 1 37 2 5 15 0x963a439222882060c19e07e90e48859040c203901f943ad396368e48a43923e0ef0a420f (by decide +kernel)
def c396 := cc 4 8 7 8 1 47 2 5 15 0x9239222482060c19687e48e40d41cb11241621995a0fd41923830828440302d23f0f3969c1221211e03f12380b4bf82b481f68eb4ad230e30ad39831441221995a0fd419e383082442d3203f0d3941cb1048848401031f8d1c9102442425a0fc0f2c7245e1cb1247206308244242b41fa83247333812cbe4368891c0d21211683f123969ca10c38f3891cb1c913c7283999d20ef08244242480fc1a41e22d102d23f07c0f02d2f689e234e247143921c81a43999ccce5883082842d3203f4060910909e03f143941c34e30ad3a820910a09e03f784b1cb4e1e733383084843c205a47e0783e0f (by decide +kernel)
def c397 := cc 4 8 7 8 1 57 2 5 15 0x4a1cf1c912c72c7244b1c912c74872440d20510b07e78e349a39220f (by decide +kernel)
def c398 := cc 4 8 7 8 1 67 2 5 15 0x9439a39e3922005120658ad0bd21c91667344040c818b417f83bc2b4f83c8290923923891c78e3c724541c4892200b42f3c38030a422405ea0c0b4bf136883e1f (by decide +kernel)
def c399 := cc 4 8 7 8 1 77 2 5 15 0x15a7 (by decide +kernel)
def c400 := cc 4 8 7 8 1 87 2 5 15 0x4b1c915a72c4a1d21ca1b476654134718569c912471e541c9102d2ef0a420f (by decide +kernel)
def c401 := cc 4 8 7 80 2 97 2 5 15 0x13c7 (by decide +kernel)
def c402 := cc 4 8 7 81 2 97 2 5 15 0x4a1c91 (by decide +kernel)
def c403 := cc 4 8 7 82 2 97 2 5 15 0x40309030a02f (by decide +kernel)
def c404 := cc 4 8 7 83 2 97 2 5 15 0x8018479307e02f (by decide +kernel)
def c405 := cc 4 8 7 84 2 97 2 5 15 0x569ca1 (by decide +kernel)
def c406 := cc 4 8 7 85 2 97 2 5 15 0x8169778569 (by decide +kernel)
def c407 := cc 4 8 7 86 2 97 2 5 15 0x491c91c50e4872c4d1ca0e01225085a179e1cc19229080480bc05a5fc1b441f (by decide +kernel)
def c408 := cc 4 8 7 87 2 97 2 5 15 0x461c48e309238f1c90e5a7406b4e0612854103c0bc0245211682f01697f06d15061f (by decide +kernel)
def c409 := cc 4 8 7 88 2 97 2 5 15 0x491c91c48e487206a0e5a700795043c0bc05a5ed1b45419229080780bc58e5a70d38d290e788245990016917c032c7333891d21c0d278da2003862f03c1f (by decide +kernel)
def c410 := cc 4 8 7 89 2 97 3 5 15 0x2b4e (by decide +kernel)
def c411 := cc 4 8 7 89 2 197 3 5 15 0x21420f1005a47e (by decide +kernel)
def c412 := cc 4 8 7 89 2 297 3 5 15 0x491c69 (by decide +kernel)
def c413 := cc 4 8 7 89 2 397 3 5 15 0x10488504781fa03 (by decide +kernel)
def c414 := cc 4 8 7 89 2 497 3 5 15 0x248e90e1a71e39e1c48f68f688c3921d20e247b4703ca0ea082442d2780fe01923a83891de1c48e90e0910cc9683fb4491de1c48e90e0206e07969c1842821e104063f03c088b (by decide +kernel)
def c415 := cc 4 8 7 89 2 597 3 5 15 0xa839a2 (by decide +kernel)
def c416 := cc 4 8 7 89 2 697 3 5 15 0x10406fe0da2 (by decide +kernel)
def c417 := cc 4 8 7 89 2 797 3 5 15 0x258e (by decide +kernel)
def c418 := cc 4 8 7 89 2 897 3 5 15 0x8690508505e07e (by decide +kernel)
def c419 := cc 4 8 7 89 2 997 4 6 15 0x290e (by decide +kernel)
def c420 := cc 4 8 7 89 2 1997 4 6 15 0x42441e22d07e (by decide +kernel)
def c421 := cc 4 8 7 89 2 2997 4 6 15 0x1247 (by decide +kernel)
def c422 := cc 4 8 7 89 2 3997 4 6 15 0x5e1d41 (by decide +kernel)
def c423 := cc 4 8 7 89 2 4997 4 6 15 0x923a4382445a201688fc90ea082442825a0fde12472438790688b440e147e5a70169703c138b (by decide +kernel)
def c424 := cc 4 8 7 89 2 5997 4 6 15 0x290e (by decide +kernel)
def c425 := cc 4 8 7 89 2 6997 4 6 15 0x4510508b44040c7e (by decide +kernel)
def c426 := cc 4 8 7 89 2 7997 4 6 15 0x248e (by decide +kernel)
def c427 := cc 4 8 7 89 2 8997 4 6 15 0x320e (by decide +kernel)
def c428 := cc 4 8 7 890 3 9997 4 7 15 0x1247 (by decide +kernel)
def c429 := cc 4 8 7 891 3 9997 4 7 15 0x491c79 (by decide +kernel)
def c430 := cc 4 8 7 892 3 9997 4 7 15 0x268e (by decide +kernel)
def c431 := cc 4 8 7 893 3 9997 4 7 15 0x15a7 (by decide +kernel)
def c432 := cc 4 8 7 894 3 9997 4 7 15 0x290e (by decide +kernel)
def c433 := cc 4 8 7 895 3 9997 4 7 15 0x641d41 (by decide +kernel)
def c434 := cc 4 8 7 896 3 9997 4 7 15 0x41620f12d07e (by decide +kernel)
def c435 := cc 4 8 7 897 3 9997 4 7 15 0x8610908787c07e (by decide +kernel)
def c436 := cc 4 8 7 898 3 9997 4 7 15 0x209116880b447e (by decide +kernel)
def c437 := cc 4 8 7 899 3 9997 4 7 15 0x4f1d20e2475a71239e382445a200e18fc90eb47123a438f20d1168812c8fca0fe0ef083c78eb47123ad39239238f258e5072439e1d41b470610908787207e0488b4404063f1239238f258e5072439e1d41b477838048da200e18bc48e48e3c963941c90e787506d1de0e012368803862f1e39e1c48eb4e3ce247163941d21cb4e786d13c2a0bc3c481034348a1001236883c00489220f00122a083c48800a2489e20f001e4d1b441e0030922a083d410030a82f083de10783e3c7b47123ad39e39e150448eb4e3c861122048922007a8278800915041e184a1b44003c09150400f7840489e36880f00282f083c1f1e3da3891d69cb104883c407c30812212103e0a087840f8b10b20a116883e244790f20a10a087d410f214105dc50f977141e5dc507977141e5dc50f942161f1442c3e1c4583c208b (by decide +kernel)
def c438 := cm 4 8 7 89 2 9997 4 6 15 7 0 0 0x2 true (by decide +kernel) c428 c429 c430 c431 c432 c433 c434 c435 c436 c437
def c439 := cm 4 8 7 89 2 997 3 5 15 6 0 0 0x2 false (by decide +kernel) c419 c420 c421 c422 c423 c424 c425 c426 c427 c438
def c440 := cm 4 8 7 89 2 97 2 5 15 5 0 0 0x1 false (by decide +kernel) c410 c411 c412 c413 c414 c415 c416 c417 c418 c439
def c441 := cm 4 8 7 8 1 97 2 5 15 5 0 0 0x1 true (by decide +kernel) c401 c402 c403 c404 c405 c406 c407 c408 c409 c440
def c442 := cm 4 8 7 8 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c392 c393 c394 c395 c396 c397 c398 c399 c400 c441
def c443 := cc 4 8 9 80 2 9 1 5 15 0x1487 (by decide +kernel)
def c444 := cc 4 8 9 81 2 9 1 5 15 0x1507 (by decide +kernel)
def c445 := cc 4 8 9 82 2 9 1 5 15 0x569d41 (by decide +kernel)
def c446 := cc 4 8 9 83 2 9 1 5 15 0x9239e392250e309e38f290e48923a83a43ad3a439620f (by decide +kernel)
def c447 := cc 4 8 9 84 2 9 1 5 15 0x12472c724491cf1c9148734491cb1c912473c71e4612c401405e0f (by decide +kernel)
def c448 := cc 4 8 9 85 2 9 1 5 15 0x248eb4e48e90e58820660c0b42f2c7487284b1d41cb1061244c181e05e0f (by decide +kernel)
def c449 := cc 4 8 9 86 2 9 1 5 15 0x4b1d69cf12c75072c6d1d6924724569cb12471a569c9101033062d05e0f (by decide +kernel)
def c450 := cc 4 8 9 87 2 9 1 5 15 0x491c615a72c4a1c616672c461c78e07907885a1f8a1c0910788b43f0d38f1c308244282661f8d1c910d20b10a0bc0fd0183cb1c910030903306cc2f487003c903407682f247283891c90e0488504901f891cb4e2471e541cc1879090880605a47ea0c1e0f (by decide +kernel)
def c451 := cc 4 8 9 88 2 9 1 5 15 0x4b1c4920660c03c0bcb1c5920660c0280bc61c48e48e247163921cc1ad39e1c30942b48078178122a082d05ea0c3e48e3cc8396248e3cad396248e40d99d01923941c1841e21e1b41f891cb4e58891ca0e0488504f01f81e0f (by decide +kernel)
def c452 := cc 4 8 9 89 2 9 1 5 15 0x12c72440b4bda2a0a83820660c1682f1a728382442822d07e3c72c41621692d07ea0c79cb4e1841e21e101691f921c0965c096b6881e58e48923941c48e309639220910908cc3f40648e5a71238f1c184142141781f81e90e58816979059924703c8484330fc48e40d69d018259702d2c82e0ca1c308244282781f891c1a41a2141781f891cb4e2475075041622413c07f80c91ccce2473338488504011160e147e0781e0f (by decide +kernel)
def c453 := cm 4 8 9 8 1 9 1 5 15 5 0 0 0x1 true (by decide +kernel) c443 c444 c445 c446 c447 c448 c449 c450 c451 c452
def c454 := cc 4 9 1 9 1 1 1 5 15 0x2c8ec8ea0c23a8274e64e3896394274e50a2394250e88e50a2394264e50a839920f2871c511ca13a7284e9ca1010320640c5017963a83942a0e50993942c8e6483cc9c8950728591d11ca10020640d905e74ea0e64ad39d288e508020640cc1c20bc1e50e50b23a839d264e50a839d264e88e50ad394264e44b239420f3271c541ca1040cc181905ea0e50820660c1082f2c728569ca107120660c1082f50728420640cc183205e0f2c71c569cb100e2509832105e88e50807120680cc817993ad399390e64a8394390f08a220f2c75a72840081a0384179d39420040cc1e40bca1d69cc90038983407902f44728721dc96441e1f (by decide +kernel)
def c455 := cc 4 9 3 9 1 3 1 5 15 0x569d91d413272c7284b1ca150728541cb10020640d905eb4e64c23a82c8e74c239921f28732722541ca1327284103040c641f943a83a8394264e5088182060c1b20fc1e88ea0e509d394208198302d0bd41cb10020660e105e389032c402d0bc16260c1902f00e240cc18b42f0030680f205e1f6478475a4a1c8950732722420640c8181405ea0e50b93992c8e58840c819830640be11cc9a07645690f9438e2a0e58e38a8394274e508020640c81b20bd11ca108190330606417a83942008196260e105e1f32722541cb144728591cc964728721d696472840c8bc22c8b239920435e116443e0f (by decide +kernel)
def c456 := cc 4 9 7 9 1 7 2 5 15 0x12872c7287284c9ca13a728541cb144728541ca1010320640c6417a839421f (by decide +kernel)
def c457 := cc 4 9 7 9 1 17 2 5 15 0x12872c7284e9ca1507284040c819831c85f90f08a823890330603205e50e88e0a10748841f8e9c8182841d2320fd01943911c3882c4322841f911c224162141721f81e50ea0e1c4162169640fc88e0e20b10a0c20fc50e38a839830a10a08c81fb034470284282420fc0f22722382842822807e3a70284282390fc50e4470e20c9100d403f193962508a10648646107e80c1e1f (by decide +kernel)
def c458 := cc 4 9 7 9 1 27 2 5 15 0x1847 (by decide +kernel)
def c459 := cc 4 9 7 9 1 37 2 5 15 0x13a728611ca1c8784541040c1032807e0645e11504c9ca1a07645112873238a1c81a839830508504721fa033273938a1cc8e1420c90b4d00fc0f103040c183a01f9438c9c81993969cc8e1420a10a0b90fcc1a839421420c90a0c20fc0a10748e43f0a10a08647207e80c3e0f (by decide +kernel)
def c460 := cc 4 9 7 9 1 47 3 5 15 0x511c89 (by decide +kernel)
def c461 := cc 4 9 7 9 1 147 3 5 15 0x840c1831903f (by decide +kernel)
def c462 := cc 4 9 7 9 1 247 3 5 15 0x12871438e9cc1a83a11c1421691083f0e20c90e0d403f506142191006447e1c72838710888845903f16383883a4423083f0e38e2a0e8885085a4640fe81963b21c0f0e3941c142191004347e32702c4322640fc38e5a70e214119080c88fc74e648a10a08a0408f8fe4183c1f (by decide +kernel)
def c463 := cc 4 9 7 9 1 347 3 5 15 0x81917a0511 (by decide +kernel)
def c464 := cc 4 9 7 9 1 447 3 5 15 0x250e3271d3969cc1b9381921692107e0e20c90c8c20fc0e90e4806447ee0c0c8be43908a1d69c1421911903f28381d21913207e2876470e2141190808f8fcb4e888a10a08c840c88fe4183c1f (by decide +kernel)
def c465 := cc 4 9 7 9 1 547 3 5 15 0x541ca1 (by decide +kernel)
def c466 := cc 4 9 7 9 1 647 3 5 15 0x810d784591 (by decide +kernel)
def c467 := cc 4 9 7 9 1 747 3 5 15 0x12c70508504640fc50e40c1421411c87e80c89c50e327223a22b4e7270710748645c87e0648644c81fc8314214119081911f822232101f48fc1fa0674e1c41d221101911f8b1c284192169a01f8a1c50e50993941cc8e84764681c284282321021a3f032442201f51f8c9d08e2876470444642023d1f8c9d40e287285c9d9114219100a7507d23f0322c1e044587c0f (by decide +kernel)
def c468 := cc 4 9 7 9 1 847 3 5 15 0x4a1c74e40cc9ca0e5074239835070a10588505907e0508324721f8508444323903f4061f (by decide +kernel)
def c469 := cc 4 9 7 9 1 947 3 5 15 0x2a0e0a10a08a01f8c9c8182c4282500fd419439438c9ca0e88ad3991d08e0748644c81fc83112141190e40fc06f5c0c8b9083f20d91c4483a4322fa1f8e9c07d5e111438c9ca13272d3991d90ec88284282390fc28428232103223f02c432201911f8c9cc8e287323822232100c88fc74e847193c23b22284322014ea11dc7e058583f4187c0f (by decide +kernel)
def c470 := cm 4 9 7 9 1 47 2 5 15 5 0 0 0x1 false (by decide +kernel) c460 c461 c462 c463 c464 c465 c466 c467 c468 c469
def c471 := cc 4 9 7 9 1 57 2 5 15 0x132728511ca12c71c511ca15072c4c9ca1507284e9ca150728440c103060d687e0f (by decide +kernel)
def c472 := cc 4 9 7 9 1 67 2 5 15 0x993a23942a0e588389032060641780819831902f2c73238a1d41c0c90749083f143a11c50e38a839622841921c1810d1fa8307e43b92a09438e258e3271d3942647306c8e2251100641781c4b15a41082f00a1444500bd4180224e9647205e0f9438a1c88e58ad3941ca142380509922105e80c00e264ad3902f142a080640bc07d5c086b9083e50e40ca1c64e507323a030044962c8b90bc509d200c82f038992c882805e0142b48021a2f60607d5c086b9083e1f (by decide +kernel)
def c473 := cc 4 9 7 9 1 77 2 5 15 0x99399394258e58e50963942b4e64ea0e64e449d39421f (by decide +kernel)
def c474 := cc 4 9 7 9 1 87 2 5 15 0x541ca108183062807ea0e5082061019903f2871938c9ca0e60d91c0a10888c83f42381421412107e80c5083242d3403f03a4322640fc1f64728721dc964591cc90322f08ad258e44720674e6473238508324283083f306c8e648508444323903f0284322010d1f8b1cb4e28728381921912807e3273238e9ca164750450850464206447f20c1ec0c3e0f (by decide +kernel)
def c475 := cc 4 9 7 9 1 97 3 5 15 0x721cc9 (by decide +kernel)
def c476 := cc 4 9 7 9 1 197 3 5 15 0x12871d39420a10a08c81f8e9ca12060a10b49403f40650e5070e20c910880868fca0e1420e90c8e40fc0f (by decide +kernel)
def c477 := cc 4 9 7 9 1 297 3 5 15 0x82060c18a03f (by decide +kernel)
def c478 := cc 4 9 7 9 1 397 3 5 15 0x9438c9c74e507306c8e05085a4641f991c0b10a08e43f5062841d2191841f822219100868fc1f (by decide +kernel)
def c479 := cc 4 9 7 9 1 497 3 5 15 0x943911ca0e0508444641f9831420c90b4c20fc0645c086b40b21e81c8450e5070508644640fca0e8883a4392640fe81943991c38850464203223f2d380c8be4207c832873238710888c8406447e5a7010d7c8450e50b93b2208f5c0c8b0881216c8e058864403223f03c50e327223969d698476438715068101902f01bd70322e43a0c7111250942324389428880078142a0801ec880893a5c901e0032591078a150721000f044721003c0d0b07d25f143b23832450200fa8fca0e0888c8403223f143b238890b48064281f48fcc8eb48a10c88053a84771f819160f07c1f (by decide +kernel)
def c480 := cc 4 9 7 9 1 597 3 5 15 0x1c8764541 (by decide +kernel)
def c481 := cc 4 9 7 9 1 697 3 5 15 0x943903327223991c1421110c83f4063882c4383640fc1420e90c83f1420e90c8b207e0322f90b22c0c89c89287163941cc8eb4b938a144401905e0713a5910420bc0285691902f90600895072103ea2f07c1f (by decide +kernel)
def c482 := cc 4 9 7 9 1 797 3 5 15 0x22060818307083f (by decide +kernel)
def c483 := cc 4 9 7 9 1 897 3 5 15 0x250e32720664e5072839621420e90b4c20fd01b938508444323903f02842d2640fc50e5a7143941c0e90c89403f163991c64e50b23ad22842d232103223fa060f7061f (by decide +kernel)
def c484 := cc 4 9 7 90 2 997 3 5 15 0x250e (by decide +kernel)
def c485 := cc 4 9 7 91 2 997 3 5 15 0xad3983 (by decide +kernel)
def c486 := cc 4 9 7 92 2 997 3 5 15 0x2c8e (by decide +kernel)
def c487 := cc 4 9 7 93 2 997 3 5 15 0x8a10a085a6807e (by decide +kernel)
def c488 := cc 4 9 7 94 2 997 3 5 15 0x41421c1804347e (by decide +kernel)
def c489 := cc 4 9 7 95 2 997 3 5 15 0x4e9cc8e28732382821913e87e3270e20b10e4a107e3a728611d692c41420e901f14205085a40f828219103e2c43882c43920f8c92845083a42d21f5a45085a4023d43e04c583e927e0307c03 (by decide +kernel)
def c490 := cc 4 9 7 96 2 997 3 5 15 0x10322f90b22 (by decide +kernel)
def c491 := cc 4 9 7 97 2 997 3 5 15 0x250e3272c4c9ca0e5a7503b2340e0a150779001f5178058b9200c88bc64e727143991c111190806447e3274238c9e11d9116219100a750a6a3f02a2c1fa0c3e (by decide +kernel)
def c492 := cc 4 9 7 98 2 997 3 5 15 0x250e50e447323a82c8ea0700c95a4640bc00a15a72103222f90607d5c0c8b088e9d40e28764764428232101f48fc120b4470e20e9108a807e2874238b1050850407c509420a10a081f64428232103e10059921c41d221107c5085083a43221f0a10c8808ee87c1f449e0783e (by decide +kernel)
def c493 := cc 4 9 7 99 2 997 4 6 15 0x2a0e (by decide +kernel)
def c494 := cc 4 9 7 99 2 1997 4 6 15 0x2142191004347e (by decide +kernel)
def c495 := cc 4 9 7 99 2 2997 4 6 15 0x258e (by decide +kernel)
def c496 := cc 4 9 7 99 2 3997 4 6 15 0x42221913207e (by decide +kernel)
def c497 := cc 4 9 7 99 2 4997 4 6 15 0x250ec8e0c9140806423f2d3822232100c88fc50e64711216900c8505351fa11d6916219100a750a6a3f02c2c1e (by decide +kernel)
def c498 := cc 4 9 7 99 2 5997 4 6 15 0x2a0e (by decide +kernel)
def c499 := cc 4 9 7 99 2 6997 4 6 15 0x40fab81914086a (by decide +kernel)
def c500 := cc 4 9 7 99 2 7997 4 6 15 0x511cc9 (by decide +kernel)
def c501 := cc 4 9 7 99 2 8997 4 6 15 0x11421691bc81f51fd03 (by decide +kernel)
def c502 := cc 4 9 7 990 3 9997 4 7 15 0x250e (by decide +kernel)
def c503 := cc 4 9 7 991 3 9997 4 7 15 0x511cc9 (by decide +kernel)
def c504 := cc 4 9 7 992 3 9997 4 7 15 0x274e (by decide +kernel)
def c505 := cc 4 9 7 993 3 9997 4 7 15 0x2c8e (by decide +kernel)
def c506 := cc 4 9 7 994 3 9997 4 7 15 0x308e (by decide +kernel)
def c507 := cc 4 9 7 995 3 9997 4 7 15 0x22842d20086a06447e0435 (by decide +kernel)
def c508 := cc 4 9 7 996 3 9997 4 7 15 0x390e (by decide +kernel)
def c509 := cc 4 9 7 997 3 9997 4 7 15 0x2284322014ea11dc7e (by decide +kernel)
def c510 := cc 4 9 7 998 3 9997 4 7 15 0x47114228488a22648284c964400f00b15a403c00a15a72107e4258c22000f050b220c85003c14d4be (by decide +kernel)
def c511 := cc 4 9 7 9990 4 9997 4 8 15 0x250e (by decide +kernel)
def c512 := cc 4 9 7 9991 4 9997 4 8 15 0x4e9cc9 (by decide +kernel)
def c513 := cc 4 9 7 9992 4 9997 4 8 15 0x274e (by decide +kernel)
def c514 := cc 4 9 7 9993 4 9997 4 8 15 0x2c8e (by decide +kernel)
def c515 := cc 4 9 7 9994 4 9997 4 8 15 0x2e4e (by decide +kernel)
def c516 := cc 4 9 7 9995 4 9997 4 8 15 0x20435f79 (by decide +kernel)
def c517 := cc 4 9 7 9996 4 9997 4 8 15 0x4a164402805e (by decide +kernel)
def c518 := cc 4 9 7 9997 4 9997 4 8 15 0x2142c8829d400c845e (by decide +kernel)
def c519 := cc 4 9 7 9998 4 9997 4 8 15 0x204472100fa45e (by decide +kernel)
def c520 := cc 4 9 7 9999 4 9997 4 8 15 0x1287327324c9cb4e647643e4250b2201402f032170111c84037b178c9d08e28739380169053a853517911d90e327c873274238a1ce4e0a6ae447c87193e43943993993969cc8ec87a07029d703217193a11c50e72711228464814288801eb480713256901e003a5910787144681000f044721003c14ea028591053a80f002d20a750783e447c8721193e439420a10c880f8a103a432207c16900a7503e4444485046420f8c93245085a46421fc84648c84341543ed05507b41541ed0550fad5160f3e82c1e400587c538b (by decide +kernel)
def c521 := cm 4 9 7 999 3 9997 4 7 15 8 0 0 0x42d0b true (by decide +kernel) c511 c512 c513 c514 c515 c516 c517 c518 c519 c520
def c522 := cm 4 9 7 99 2 9997 4 6 15 7 0 0 0x41c8b true (by decide +kernel) c502 c503 c504 c505 c506 c507 c508 c509 c510 c521
def c523 := cm 4 9 7 99 2 997 3 5 15 6 0 0 0x4100b false (by decide +kernel) c493 c494 c495 c496 c497 c498 c499 c500 c501 c522
def c524 := cm 4 9 7 9 1 997 3 5 15 5 0 0 0x1 true (by decide +kernel) c484 c485 c486 c487 c488 c489 c490 c491 c492 c523
def c525 := cm 4 9 7 9 1 97 2 5 15 5 0 0 0x1 false (by decide +kernel) c475 c476 c477 c478 c479 c480 c481 c482 c483 c524
def c526 := cm 4 9 7 9 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c456 c457 c458 c459 c470 c471 c472 c473 c474 c525
def c527 := cc 4 9 9 9 1 9 2 5 15 0x12873a7224e9ca1327040c1831907e50e74e50a2399258e50b239620f (by decide +kernel)
def c528 := cc 4 9 9 9 1 19 2 5 15 0x94380103206582f32728591d69ce90020660e805e3890340603205e0435f215040c8bd02e49438a1c64e58a23941cc8e7274060a15040e42f0071325912105e002c591c81783e1f (by decide +kernel)
def c529 := cc 4 9 9 9 1 29 2 5 15 0x4b1d11ca150728569ca1040c1831907e64ea0e50b239d2c8e74c239d20f (by decide +kernel)
def c530 := cc 4 9 9 9 1 39 2 5 15 0x4e9d91d11cb1040cc181905e01c4819831905f90f08ad23890330603205e50e447323991cc18324282420fd41943941c5082c4322841f991d110a10a08647207e0781917a068128728382842821907e64703a4322500fc50e5071420e90c8a807e1420c90a0b20fd018b10a0890606447ec0c1e1f (by decide +kernel)
def c531 := cc 4 9 9 90 2 49 2 5 15 0x4c9ca1 (by decide +kernel)
def c532 := cc 4 9 9 91 2 49 2 5 15 0x80103306c82f (by decide +kernel)
def c533 := cc 4 9 9 92 2 49 2 5 15 0x11c48198300b42f (by decide +kernel)
def c534 := cc 4 9 9 93 2 49 2 5 15 0x810d7a0591 (by decide +kernel)
def c535 := cc 4 9 9 94 2 49 2 5 15 0x1c8784611 (by decide +kernel)
def c536 := cc 4 9 9 95 2 49 2 5 15 0x963941c88e647306b4e003254172178712854100b42f0445910640bd818071505912105e03eae0645c841f (by decide +kernel)
def c537 := cc 4 9 9 96 2 49 2 5 15 0x9439438e264e447283991cc1c23800a1506105e1c4c96440420bc0c96441902f5061f (by decide +kernel)
def c538 := cc 4 9 9 97 2 49 2 5 15 0x943941c88e64740601c4a15045017800e9646805e1c4c96440390bc0645c0c8b40b830112a0c8300c88bc50ea0e002c591a017991c0435e81143ad380142a0e42047c5e7275a4a1050844407c50819214103e0a08a040f8a11420c90a083e324e91421110c887d911d21910047d0f811f41bd93e8183c1f (by decide +kernel)
def c539 := cc 4 9 9 98 2 49 2 5 15 0x250e2c7206a0e6473938142a082105e80c0449d2c89082f001d2c8810d178a1506418003222f143a83b21c88e888445910500be41943ad381c511a04004345e507050a8390800c88bc0f8061f (by decide +kernel)
def c540 := cc 4 9 9 99 2 49 3 5 15 0x250e (by decide +kernel)
def c541 := cc 4 9 9 99 2 149 3 5 15 0x42842221907e (by decide +kernel)
def c542 := cc 4 9 9 99 2 249 3 5 15 0x238e5070508644640fc88e0648644841f871ca0e1c42223217d0fca0e748a10a08a07207f20c1e (by decide +kernel)
def c543 := cc 4 9 9 99 2 349 3 5 15 0x41d21692107e (by decide +kernel)
def c544 := cc 4 9 9 99 2 449 3 5 15 0x250e5070648644640fcc8e0a08a04021a3f143991c50850464203223f393ad2324322008fa0fa47f40c1e (by decide +kernel)
def c545 := cc 4 9 9 99 2 549 3 5 15 0x250e (by decide +kernel)
def c546 := cc 4 9 9 99 2 649 3 5 15 0x9120e90b4a107e (by decide +kernel)
def c547 := cc 4 9 9 99 2 749 3 5 15 0x4b1cc8e287647044464201f51f8c9d08e287847644a1050850407c50816214103e0888c840f8b10e20c90c883e2c4a11421110c887d91142191007d50f8141614d49fa0c1e (by decide +kernel)
def c548 := cc 4 9 9 99 2 849 3 5 15 0x2284282241810d1fa83 (by decide +kernel)
def c549 := cc 4 9 9 99 2 949 3 5 15 0x4a1ca0e74a239c9cc8e0058a8390810d17c832854100841781bdb81f540a6a0162c8803222f143941d11ce4e647010d7c85c9c162c8811f4006445e0162c88c8178a1cb4e32732380c8b8b1ce4e4473a681e810074d0214d50fa22f0842c1e090587c090b0fd03 (by decide +kernel)
def c550 := cm 4 9 9 99 2 49 2 5 15 5 0 0 0x1 false (by decide +kernel) c540 c541 c542 c543 c544 c545 c546 c547 c548 c549
def c551 := cm 4 9 9 9 1 49 2 5 15 5 0 0 0x1 true (by decide +kernel) c531 c532 c533 c534 c535 c536 c537 c538 c539 c550
def c552 := cc 4 9 9 9 1 59 2 5 15 0x128722541ca12c744728541cc932728569cc93275a732440c103060d907e0f (by decide +kernel)
def c553 := cc 4 9 9 9 1 69 2 5 15 0x963942103060c500fce9ca1040c1831907e50e287193911cc1a83991cc8e0588504721fa831420e90c8c20fc0e90c89903f07d11ca1c878456950728440c183080f207e50e32720664e507283a11d01b938508444323903f02842d2640fc50e2c7284a1c88e507323ad2b4e84750380142b4e4204345f20c3ee0c3e0f (by decide +kernel)
def c554 := cc 4 9 9 9 1 79 2 5 15 0x993912a0e509d3942c8e64ad396390ec8a82b4e50840cb14060c817b2396340ec8ad21f (by decide +kernel)
def c555 := cc 4 9 9 9 1 89 2 5 15 0x4c9ca108183062107e0818206280fc086bd02b49438e9c74e647306c8e0648504841f8388284282c83f03a4322640fd418890748846107e0a0890601911f83ea0e64810d7a05696473a4a1c88e40cc9cc8e5070a10648505c87e60d91c2841d2141841f81420e91907e1621410e4e40fd4187ca1ca0e60d11ce4e6470b10a0870604347ea0c1421411c87e03eae0435a040a10b4806447e2872838c9cc8e0a08a04c81f8c9cc8e4473a4588504393083f724748724013160fa47f60c1ee0c3e0f (by decide +kernel)
def c556 := cc 4 9 9 9 1 99 3 5 15 0x541ca1 (by decide +kernel)
def c557 := cc 4 9 9 9 1 199 3 5 15 0x943941c1421691083f1d394260c1421411907e80ca1cb4e1c4192191640fca0e1421110c8d00fc0f (by decide +kernel)
def c558 := cc 4 9 9 9 1 299 3 5 15 0x82060c18e43f (by decide +kernel)
def c559 := cc 4 9 9 9 1 399 3 5 15 0x250e4470508504390fca0e60c1d21912107ea0ca1cb4e2841d2191640fcc8e142141120c0c88fc0f (by decide +kernel)
def c560 := cc 4 9 9 9 1 499 3 5 15 0x250e50728381d21691c87ea0c3883a4322c83f01917023ee42112111120f207e2875070588644420fcb4eb48504502640fe81943991c508504642021a3f323814eb819140c8a07d031c7143993911ca0e64764611c0074b23402f0e2a0d0202805e088e42003222fd061f143911c88e727724038992c88b42f0028340e40bc38a234080841787105083a407c16219101f02c428207d690a08a040f812164487105085041f14214119083e1420e90b487c324322008fa1f029d27812160285690282c053a2f143911c88e647725c9d90e1c511a040390bc169023e800c88bc120b0142b481f54029a2f0e2002851107800e9a041e00325690780169023e83c508011264ad20f002859103ea83c00a1505c907b9200e9a0429aa0f0842c59593c1f07c1f (by decide +kernel)
def c561 := cc 4 9 9 9 1 599 3 5 15 0x240c103060cc83f (by decide +kernel)
def c562 := cc 4 9 9 9 1 699 3 5 15 0x9439033271d3991cc8e60ca10648505083f05083a4320fc5083a4392c81f82842d200868fd81943941c50e50703a4392640fc64e647143942c8ea08a10b48c8411e8fe4183c1f (by decide +kernel)
def c563 := cc 4 9 9 9 1 799 3 5 15 0x1a0764569 (by decide +kernel)
def c564 := cc 4 9 9 9 1 899 3 5 15 0x1287323911cc183242d2320fd01850448300c88fdc19d38a106485a4c83f2838508504393903f1438e9cc92c72d3941c2c4282191841fb22c8e142141140e40fc0a10b49403f1420a107480f8a1032428207c14114081f14228419216907c749d22c42821c90fb923a439200c8a1f0262c1bd93ec187c0f (by decide +kernel)
def c565 := cc 4 9 9 90 2 999 3 5 15 0x258e (by decide +kernel)
def c566 := cc 4 9 9 91 2 999 3 5 15 0xb23983 (by decide +kernel)
def c567 := cc 4 9 9 92 2 999 3 5 15 0x2a0e (by decide +kernel)
def c568 := cc 4 9 9 93 2 999 3 5 15 0x11421410e0f207e (by decide +kernel)
def c569 := cc 4 9 9 94 2 999 3 5 15 0x41421412807e (by decide +kernel)
def c570 := cc 4 9 9 95 2 999 3 5 15 0x943941c64e6470504502640fc58e6472839d390ec8832170322d0307b83 (by decide +kernel)
def c571 := cc 4 9 9 96 2 999 3 5 15 0x10322ff4b22 (by decide +kernel)
def c572 := cc 4 9 9 97 2 999 3 5 15 0x12c7323911ce90748644841fc830b48023e80c847e04459d38a10748645083f283850850450204347e2872d38c9ce9727a042d200a6a01911f8231664e847223b21c508e93a4a10a107485a43e05083a40f85885044221f84414214103e1621910047d0f816219103e1d2281014d50f841161f44be0781e (by decide +kernel)
def c573 := cc 4 9 9 98 2 999 3 5 15 0x471c50e327283a22a0e84750380142b4e4206445f20ca164403205e28414214101f1425082c428207d910888c840f813165887106486441f1621421110c887c28432200faa1f04772783e (by decide +kernel)
def c574 := cc 4 9 9 99 2 999 4 6 15 0x264e (by decide +kernel)
def c575 := cc 4 9 9 99 2 1999 4 6 15 0x42c43222107e (by decide +kernel)
def c576 := cc 4 9 9 99 2 2999 4 6 15 0x2a0e (by decide +kernel)
def c577 := cc 4 9 9 99 2 3999 4 6 15 0x42822113207e (by decide +kernel)
def c578 := cc 4 9 9 99 2 4999 4 6 15 0x12872238e9cc8ee4b23b21c1c4222281721f82d2008fa01911f82a162842d200faa05347e1c414211101f0748a0407c0c90b481f05a4011f40f8a11120c90b483e28432200faa0f85085043921f724748a04053543e10858a6d2783e (by decide +kernel)
def c579 := cc 4 9 9 99 2 5999 4 6 15 0x2a0e (by decide +kernel)
def c580 := cc 4 9 9 99 2 6999 4 6 15 0x4a10a08c8406447e (by decide +kernel)
def c581 := cc 4 9 9 99 2 7999 4 6 15 0x591d41 (by decide +kernel)
def c582 := cc 4 9 9 99 2 8999 4 6 15 0x107d2e08f50322e83 (by decide +kernel)
def c583 := cc 4 9 9 99 2 9999 5 7 15 0x264e (by decide +kernel)
def c584 := cc 4 9 9 99 2 19999 5 7 15 0x308e (by decide +kernel)
def c585 := cc 4 9 9 99 2 29999 5 7 15 0x274e (by decide +kernel)
def c586 := cc 4 9 9 99 2 39999 5 7 15 0x390e (by decide +kernel)
def c587 := cc 4 9 9 99 2 49999 5 7 15 0x25081420e903e3a40c90b481f7243883243221f050450207c1c42222810f82d2008fa07c210b142169007d50f8392029aa07c1f44be (by decide +kernel)
def c588 := cc 4 9 9 99 2 59999 5 7 15 0x288e (by decide +kernel)
def c589 := cc 4 9 9 99 2 69999 5 7 15 0x942141190b207e (by decide +kernel)
def c590 := cc 4 9 9 99 2 79999 5 7 15 0x541d41 (by decide +kernel)
def c591 := cc 4 9 9 99 2 89999 5 7 15 0x4748724019140fa8fc090b (by decide +kernel)
def c592 := cc 4 9 9 990 3 99999 5 8 15 0x250e (by decide +kernel)
def c593 := cc 4 9 9 991 3 99999 5 8 15 0x1507 (by decide +kernel)
def c594 := cc 4 9 9 992 3 99999 5 8 15 0x274e (by decide +kernel)
def c595 := cc 4 9 9 993 3 99999 5 8 15 0x2e4e (by decide +kernel)
def c596 := cc 4 9 9 994 3 99999 5 8 15 0x2c8e (by decide +kernel)
def c597 := cc 4 9 9 995 3 99999 5 8 15 0x10322e0645 (by decide +kernel)
def c598 := cc 4 9 9 996 3 99999 5 8 15 0x41421912807e (by decide +kernel)
def c599 := cc 4 9 9 997 3 99999 5 8 15 0x23a4422029aa19047e (by decide +kernel)
def c600 := cc 4 9 9 998 3 99999 5 8 15 0x20e919080c847e (by decide +kernel)
def c601 := cc 4 9 9 999 3 99999 6 9 15 0x258e (by decide +kernel)
def c602 := cc 4 9 9 999 3 199999 6 9 15 0x2e4e (by decide +kernel)
def c603 := cc 4 9 9 999 3 299999 6 9 15 0x274e (by decide +kernel)
def c604 := cc 4 9 9 999 3 399999 6 9 15 0x340e (by decide +kernel)
def c605 := cc 4 9 9 999 3 499999 6 9 15 0x10e480a6a814d47e (by decide +kernel)
def c606 := cc 4 9 9 999 3 599999 6 9 15 0x274e (by decide +kernel)
def c607 := cc 4 9 9 999 3 699999 6 9 15 0x390e (by decide +kernel)
def c608 := cc 4 9 9 999 3 799999 6 9 15 0x1507 (by decide +kernel)
def c609 := cc 4 9 9 999 3 899999 6 9 15 0x10322e0645 (by decide +kernel)
def c610 := cc 4 9 9 999 3 999999 6 9 15 0x943941ce9ce4e64701917a070535703217143941ce9ce4e64701917a0705357032171639c9c74e847053571d3b21ca0e0645cb1ce4e3a74238a102841d207c1c41420e90f819216903ee487106486443e0a08a040f83884445021f05a4011f40f853545085a401f543e0e480a6a81f07c74ec87283819140c8a06452842841d21410fa825885085043921f028428207c3a439200c8a1f0322828432207c3a4422029aa1f03a464207c504019141f4143e7d050f9f4141e7d05079f4143e598587c5a0b (by decide +kernel)
def c611 := cm 4 9 9 999 3 99999 5 8 15 9 0 0 0x4408b false (by decide +kernel) c601 c602 c603 c604 c605 c606 c607 c608 c609 c610
def c612 := cm 4 9 9 99 2 99999 5 7 15 8 0 0 0x42a0b true (by decide +kernel) c592 c593 c594 c595 c596 c597 c598 c599 c600 c611
def c613 := cm 4 9 9 99 2 9999 4 6 15 7 0 0 0x41a0b false (by decide +kernel) c583 c584 c585 c586 c587 c588 c589 c590 c591 c612
def c614 := cm 4 9 9 99 2 999 3 5 15 6 0 0 0x4160b false (by decide +kernel) c574 c575 c576 c577 c578 c579 c580 c581 c582 c613
def c615 := cm 4 9 9 9 1 999 3 5 15 5 0 0 0x1 true (by decide +kernel) c565 c566 c567 c568 c569 c570 c571 c572 c573 c614
def c616 := cm 4 9 9 9 1 99 2 5 15 5 0 0 0x1 false (by decide +kernel) c556 c557 c558 c559 c560 c561 c562 c563 c564 c615
def c617 := cm 4 9 9 9 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c527 c528 c529 c530 c551 c552 c553 c554 c555 c616
def c618 := cc 8 1 1 1 1 1 1 5 15 0x22ce68e509439039a38b39a394268e40e68e0f (by decide +kernel)
def c619 := cc 8 1 3 1 1 3 1 5 15 0x22ce38e50e50e50e2ce38e50e68e50e0f (by decide +kernel)
def c620 := cc 8 1 7 1 1 7 1 5 15 0x481ca1c59cd1ca11671c71672071c728720706320600d05e40e18cd1c4187c81cd1c71d41ca11671c71672072073472873470e650e18d41cd12843e0f (by decide +kernel)
def c621 := cc 8 1 9 1 1 9 1 5 15 0x8e3943903903a839a238e68e50e50e2ce38e2ce38e38e50e38e50e40e03190301a0bc3e0f (by decide +kernel)
def c622 := cc 8 2 1 2 1 1 1 5 15 0x1207 (by decide +kernel)
def c623 := cc 8 2 3 2 1 3 1 5 15 0x1147 (by decide +kernel)
def c624 := cc 8 2 7 2 1 7 1 5 15 0x1207 (by decide +kernel)
def c625 := cc 8 2 9 2 1 9 1 5 15 0x1147 (by decide +kernel)
def c626 := cc 8 3 1 3 1 1 1 5 15 0x12e7 (by decide +kernel)
def c627 := cc 8 3 3 3 1 3 1 5 15 0x1207 (by decide +kernel)
def c628 := cc 8 3 7 3 1 7 1 5 15 0x218e20e18e20e20e28e20e24e28e40e1f (by decide +kernel)
def c629 := cc 8 3 9 3 1 9 1 5 15 0x1287 (by decide +kernel)
def c630 := cc 8 4 1 4 1 1 1 5 15 0x228e74e58e38e44e20e88e58e38e44e0f (by decide +kernel)
def c631 := cc 8 4 3 4 1 3 1 5 15 0x21ce28e50e34e28e28e28e50e44e2ce0f (by decide +kernel)
def c632 := cc 8 4 7 4 1 7 1 5 15 0x228e2ce28e2ce38e50e64e88e64e64e1f (by decide +kernel)
def c633 := cc 8 4 9 4 1 9 1 5 15 0x228e28e28e28e50e28e34e34e28e50e0f (by decide +kernel)
def c634 := cc 8 5 1 5 1 1 1 5 15 0x4e1c79c39a838835c71067ce509238e23ce18d41c39ae38734670e648e1cc1e0465e3150571dc1d193873e70e648e20c79c3180206501f83980206e03f3e70e648e18c71c31a838837071060f38710648e20c79c3180206461f83980206a03f3870c650e1cc71d19c39a8388307ae3b83a320f (by decide +kernel)
def c635 := cc 8 5 3 5 1 3 1 5 15 0x25ce7cf18ee0ea0e5ce7cee0e8cb83a32b8e0f (by decide +kernel)
def c636 := cc 8 5 7 5 1 7 1 5 15 0xae3ae39f39238731e70e6a0e40d19cb90630040d187e48e18c91c31a838734670e68ce20c1e5ce20c79c41b839030c600819707e0e60081a80fce1c319238738c7106b8e1cd41c4183d71cf95c746519ce1c419c38832471e4b9c1cc0103701f9f38733e70e650e1cc91c39c63883079439c38f270e1cd41c399f38730010620d705e8ce20d71c81b838834671f38a1c50e20e31cc1a033e72448ce2e714383c80507d43f03c3e0f (by decide +kernel)
def c637 := cc 8 5 9 5 1 9 1 5 15 0x9f3a33a33b83a32a0f18e8ca33ae3b839238833e728710650e20d41c819438833872067ce70e04190302e0bc1e1f (by decide +kernel)
def c638 := cc 8 6 1 6 1 1 1 5 15 0x9738e38835c7206b8e40d19c712471c491c41802065c1f84180206b83f46710648e3883c71c79cb9ca1c713e738720670e38a338e201c48185017ae39030fc63a32e0e48e7ce389238e23cee0e40dc1c819f394250e3c8f3b838e318e3883c71c71c419739738e27ce7ce38a33a33903507206b8e40c3f18e8cae39c20f (by decide +kernel)
def c639 := cc 8 6 3 6 1 3 1 5 15 0x4e1ce1e31d198c75c73873870232ee0a3318e7cae39c20f (by decide +kernel)
def c640 := cc 8 6 7 6 1 7 1 5 15 0x17075c74672471c491c41b839034672068ce40c91c712871c420c0103701fa838e2a0e3883ce1c711c71c571c81ae390346720670e5c94384180306e03f7071e541c7907b83a32e0e8ca839239238833871068ce70e38a338f2a0e3881c48181c05ee0e40ef1d712061f1e710650e20ce1c41a339c38f28ce40d41c71040c8182305f18e40c91c70e3871f38e1c712e39033e72339425072440714641182f07c3e0f (by decide +kernel)
def c641 := cc 8 6 9 6 1 9 1 5 15 0x28ce8cea0e8ce3ce1cce1ce1c419438e250e20d19ce1c81a339034671c4020640c501787d41d71d71d195072471c4e1c712471c4b9c715072065ce48a339425ce389c38e2e0e40c1e0f (by decide +kernel)
def c642 := cc 8 7 1 70 2 1 1 5 15 0x1787 (by decide +kernel)
def c643 := cc 8 7 1 71 2 1 1 5 15 0x1f07b4599 (by decide +kernel)
def c644 := cc 8 7 1 72 2 1 1 5 15 0x5e1d41 (by decide +kernel)
def c645 := cc 8 7 1 73 2 1 1 5 15 0x9639035a7206b4e40c40c8180501788190300a02f2c7206b4e40d69c81a839035072060f (by decide +kernel)
def c646 := cc 8 7 1 74 2 1 1 5 15 0x12c7206f0e40d99c81ad39035a720678e10320603c0bc20640c06617ad39035a72060f (by decide +kernel)
def c647 := cc 8 7 1 75 2 1 1 5 15 0x963903907206f0e40d99c81ad39032c720720e40e41c81820640c0cc2f040c8181685e0f (by decide +kernel)
def c648 := cc 8 7 1 76 2 1 1 5 15 0x12c7244040c818f01780819031682f667206b4e40cb1c81da3b3240ed1c81b339035a72060f (by decide +kernel)
def c649 := cc 8 7 1 77 2 1 1 5 15 0x4d1c819a3999d01a41d01969c90e2c7244cce58a41cf1306b4e3c72840fb47784818040c818f02f00819031e05e68e40d69c78e588d1c4880506781f84880607683f2d38f1c9120668e787406b473c40ff0778481bc39037872060f (by decide +kernel)
def c650 := cc 8 7 1 78 2 1 1 5 15 0x12c720605a5e4120768e40d99c81ad39032c72440e1bbc300da3bc2ccb339035a72060f (by decide +kernel)
def c651 := cc 8 7 1 79 2 1 1 5 15 0x4b1c81963a41cb14839a25a72c4a0e2c7483a83483a83333941c8183c0b4b8103641206f0e40e41c819639035a728478e508b1d68e80d68e80cb4e48716389100c0d683f0b100a0f887e60c1e58e3c72c458e50941cb4e6672d39e27873c4c180245419e05ef075060f80103207202f0020640ed05e0f (by decide +kernel)
def c652 := cm 8 7 1 7 1 1 1 5 15 5 0 0 0x1 true (by decide +kernel) c642 c643 c644 c645 c646 c647 c648 c649 c650 c651
def c653 := cc 8 7 3 7 1 3 1 5 15 0xbc3bc3a4390350720678e58a839035a7206cce40c040c8186617c83903787207e0e40c3e90e40d41c81b339035a7206b4e40d21c81a8390366720640c01032d0fc40c0103661f83d21c819e3903667206a0e40d69c81a43903487206cce40c81802065a1f88180206cc3f07c83c83ad3ad3903487206a0e40c20640c05a17bc390378720768e40c01032069017f83bc240c3eb4e40d69c81a439035a7206cce40d69c81ad39035072c440c01035a1f88180206f03f07a839035a720690e40d21c81bc3903507206b4e40c81802065a1fa839622060081da0fc1e0f (by decide +kernel)
def c654 := cc 8 7 7 7 1 7 2 5 15 0x4d1c81bc39035a7206b4e40d41c81963903787206b4e40c81802065a1fa839620f (by decide +kernel)
def c655 := cc 8 7 7 7 1 17 2 5 15 0x9a3903507206f0e40d69c81ad3903347206a0e40de1c819030040cb43f1030040d987e0f (by decide +kernel)
def c656 := cc 8 7 7 7 1 27 2 5 15 0x1787 (by decide +kernel)
def c657 := cc 8 7 7 7 1 37 2 5 15 0x2a0e40d41c819a39e1cb13c39e25a72c4b4e788b1c913c3a833c3a8312201019687e6672060ff07207e0e40d41c81ad39033c72838f1ca12d3999ccce80ccce78a41cf13062840283901fbc1d8183f68ef0b33e0ef0b320f (by decide +kernel)
def c658 := cc 8 7 7 7 1 47 2 5 15 0xa83903787206a0e40c40c81807817bc3903f0778481da3bc240d21c78e58ad1d4189100a0ccc3f483941c90e58903b4740680de1cf13c3a0303cf1c911639227874066674065a740650724385080607203f33396240d99cb103d41c90e02d2e80d20e80d20ea0ca0e50701917f05c18f100a0d683f0f100c0ed07e60c1e1f (by decide +kernel)
def c659 := cc 8 7 7 7 1 57 2 5 15 0x2a0e40d21c819e3903787206cce40d69c81a839034872c6d1d411030040de07e0f (by decide +kernel)
def c660 := cc 8 7 7 7 1 67 2 5 15 0x521cb15a720690e40d69c81840c8180b42f667206cce40de1c818020640ccc2ff072061f (by decide +kernel)
def c661 := cc 8 7 7 7 1 77 2 5 15 0x5e1d69 (by decide +kernel)
def c662 := cc 8 7 7 7 1 87 2 5 15 0xbc3903787206b4e40d41c81a439223c7285e0e80cf0e789e1d01921cb1243962f07b45818a100a0cf03f0c180507683f2060fb4720720e40c81802065a1fad39a290e5a7206a0e5a7344b4e5885880507203f3c3a03783da2a0de0e80cb4e5a7243921de0eb4969d41333941c90e7894216200f10f9e2588d116216201690f9412d24843c407821fd06070cbf00c1ea0c3e0f (by decide +kernel)
def c663 := cc 8 7 7 7 1 97 2 5 15 0xda3903b47206b4e40d69c81a439224872c405a5fc14067874069074064872c490e7880c8b81695c18c180506961f860c0283b41f98307da3bc240fc1e4120640c0103330fc40c0103781fad3860c0203781f9035072d3a032d39621e20141da0fd20ea0c0b45c0e1a05a550602d2f20a03243999d019e39625a7484b4e078bc2090179e1d69016975a568e908b12422c4789e12d25a450804841f0d100a087d41282000e1a1ff061c249f20c3ec0c3e0f (by decide +kernel)
def c664 := cm 8 7 7 7 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c654 c655 c656 c657 c658 c659 c660 c661 c662 c663
def c665 := cc 8 7 9 7 1 9 1 5 15 0xbc3ad268e40d69c81ad3903487206cce40cd1c81ad39035a720690e5888180206cc3f07da3ad368f20ad290e40d69c81f83903667207e0e40d21c81ad3903f07904819030040cf03f02d2ef0b320fb475a4f1c81ad3903487206b4e40d99c81a43903667206b4e589030040ccc3f1030040e407e0f48720678e40d21c81a83903667206a0e40d41c819030040cb43f5a734440c0103781f83d21c81a439033c7206b4e40d99c81a839035a720640c0103280fc40c0103661f88180207203f07a83903787206b4e40d69c8181c3702d2c8240d69c81da390320600819987e2060081bc0fcf1ca12d39a23c72c4b4e78ad1d41941d01999d418b100789407e1830080d987e40cb10f100a087d019423c458878805a43e3c4b48f11410160c3ee0c0c897d4183c1e0f (by decide +kernel)
def c666 := cc 8 8 1 8 1 1 2 5 15 0x599d21 (by decide +kernel)
def c667 := cc 8 8 1 8 1 11 2 5 15 0xa8396250e40c9100e0d2c3f40624402d2f03f2d392248724450eb47484f0e90969cf1243962079a396240fc1ed17854189100a0e407e507244cce688d1c91783c8278a41d412839a26672c40ff07206b4e40d41c81ad3903507123ad1cb13c39625a72c490e50891d68ea0cf0ea0c0f5a72062440282b43f1e3942f07904b15a39625072c4b4e508f1c91783c82c0d68ea081f68ecc9035a72060f (by decide +kernel)
def c668 := cc 8 8 1 8 1 21 2 5 15 0x13c72840e1bc832081c37b4641786d1c81b339033c7206070de41206070dfc178481da39036672060f (by decide +kernel)
def c669 := cc 8 8 1 8 1 31 2 5 15 0x2a0e58a439222060081bc0fde1c81bc390350720690e40de1c81bc39037872060f (by decide +kernel)
def c670 := cc 8 8 1 8 1 41 2 5 15 0x2a0e40d69d69c81b3390350720601032062d0bde1c81bc3903787207e0eccbc21f (by decide +kernel)
def c671 := cc 8 8 1 8 1 51 2 5 15 0x1787 (by decide +kernel)
def c672 := cc 8 8 1 8 1 61 2 5 15 0x521c81a4390308190301685f20e40d99c81f8390350728468e488b1ca13c3a42907484b4e4871a392240d99cb130720e7881ea0e48921c58e78748520e90941cd11e39622c712201819e07e1220141c80fcc183c9100909687e60d21c58e48ad1cb17839a26672838b1c915a3a83783c82c0c0f4871e39425a7206cce489e1d20e9080b4bc8278bc1cd11622c448922b4b8366412290800f162244588b102d127969cb11e39222c7783ad202d2ea0c035a73c490e2c70245e10640bc0a1b44005a45e0783e1f (by decide +kernel)
def c673 := cc 8 8 1 8 1 71 2 5 15 0x9e39034872061032060280bd99c81b33903b4720605a5de15a569ca12439422c7244cce789e1cf1333941c58e78709100b4bc0fcc183d99c81a838d1cf0e589e1cb12d39a2507163a41d419e1d4103d99d212839a240cb1c9112201c1bc07e1620181da0fccce50969c68ef07485e0e9081e1f (by decide +kernel)
def c674 := cc 8 8 1 8 1 81 2 5 15 0x9030040ccc3f1030040de07ea0e40d21c81c83903667206f0e40d41c81a439039072060f (by decide +kernel)
def c675 := cc 8 8 1 8 1 91 2 5 15 0x2a0e40d21c81ad3903040c8181985ea0e40d69c81bc39030020640de05ef0e40fc1de12061f (by decide +kernel)
def c676 := cm 8 8 1 8 1 1 1 5 15 5 0 0 0x1 false (by decide +kernel) c666 c667 c668 c669 c670 c671 c672 c673 c674 c675
def c677 := cc 8 8 3 8 1 3 1 5 15 0xbc3a4368e90a4394368ef0ad3e0ef0b32cce40d99c81a83903b4766481f83b3240de1c81b3390307a439222060081ad0fc40c0103781fbc390378720690e40d69c81bc3903787206f0e40c1ea0e5888180206783f1030040de07ea0e40d99c81a83903487206f0e40d69c81b3390307bc3a4320ea09030040ccc3f1030040d687e90e40fc1d9920605a5de1206cce40d69c81a43903f0766481816976648183c8180206781f88180206cc3f507206b4e40de1c81bc3903667206a0e40d69c81bc390307a839622060081ad0fd41c819e3903907206b4e40d69c81a839033c720720e40c1e0f (by decide +kernel)
def c678 := cc 8 8 7 8 1 7 2 5 15 0x521ca12060081ad07e2060081b30fd69c81ad39033c720768e40d99c81ad39035a72060f (by decide +kernel)
def c679 := cc 8 8 7 8 1 17 2 5 15 0xa83a43903487206a0e40d21cb15a7206b4e40d99c8190320600b42f7872061f (by decide +kernel)
def c680 := cc 8 8 7 8 1 27 2 5 15 0x5e1d41 (by decide +kernel)
def c681 := cc 8 8 7 8 1 37 2 5 15 0x120600819687ea0e5896392240c9100c0d683f4062440303901f969c912d39422c724568e90a41d212d39e25a73440ff0770481da3bc240d41c81a839032c71639224872d3969ccce589831220141bc0fd20ea0d68e9080b4ba420ff83bc240ed1d992060f (by decide +kernel)
def c682 := cc 8 8 7 8 1 47 2 5 15 0x2a0e40d21c915a7206f0e40d69c818040c819202fb47784819e39222c7244f0e78999cf12d39e23c728458e589e1d419e1c2840282b43f2060f3472438d1ca12839035a7333999d414839e27872c42858180b41783eb4e3c72c48181697e2581b0324403035a0fc2c40283781f941c911e394202d2f68a82b473c4f0e9081e1f (by decide +kernel)
def c683 := cc 8 8 7 8 1 57 2 5 15 0x521c81a439035072c569c81ad390366720600819033c0bde1c81bc3903b472061f (by decide +kernel)
def c684 := cc 8 8 7 8 1 67 2 5 15 0x4f1c81a4390348728569c81a439035a720600819032d0bd99c81ad39037872061f (by decide +kernel)
def c685 := cc 8 8 7 8 1 77 2 5 15 0x5e1cd1 (by decide +kernel)
def c686 := cc 8 8 7 8 1 87 2 5 15 0xda3b32b488180307203f5a720690e40d69c819a396202d2f68da2787284f0e58921ca11e392202d2f20a833c3a427874840fb4778481bc3ad240d69c81a439032c71a39225072d3999ccce789e1cb10a100c0ed07e60fc1d418168bf12b483e0f (by decide +kernel)
def c687 := cc 8 8 7 8 1 97 2 5 15 0x40b4bc82f088180307683f5a7206b4e40d69c819e396224448922488d1091009087ca08f11e216201990f9999060644be9073c4f0e58941ca12439620322f68a82b47484f0ea0c0f02d2ecc903b47206cce40d41c819e39224872839226672839a26673c4f0e7885880607e03f307e0f00b03163921c90e5a7283942787506f0eb475a568e588d11a228468962b4810169096912200b107c588588002d287c0c849e0f83e0f (by decide +kernel)
def c688 := cm 8 8 7 8 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c678 c679 c680 c681 c682 c683 c684 c685 c686 c687
def c689 := cc 8 8 9 8 1 9 1 5 15 0x6d1d69487284f1c81a439035a720678e50a839035a7206a0e40c81903005a17b339030fa4390348724541c81ad390334720678e50a43903507206a0e40c40c81805a1787ed1d215072c440c01035a1f88180307683f66720720eb4903507206b4e40e41d69206cce40e59d692060fb475a521c819e39034872c569c819e390350720600819032d0bd41c81ad39036672061f50720690e40d41c81820640c0b42f3c720690e40d21c8180103206a02f507206b4e40c3f68eb4ad39a22060081bc0fd69c81ad3903f0766481ad3903787206b4e40d69c81f83b3240c1e0f (by decide +kernel)
def c690 := cc 8 9 1 9 1 1 2 5 15 0x611d41 (by decide +kernel)
def c691 := cc 8 9 1 9 1 11 2 5 15 0x2b4e40cc9c0435f21706c876450194201419907e16201415a1f8c9c0435f21406c87444c8e80cb4e6481ea0e64808fbe42c0d90ee0d0196201419907e1620141721f941ca1014d7a0501b21d413239d28475040f0322f08b2220600c1c20fd69c81b23a8264720664e0322f90d0219201c1e40fcc8e64969cc919380c8be42a0d90ea0c0f507283941cc932399240c6480506c83f423a83423a82021ae8880c8bd0340814ebe42e0c1f0322f089038472060f (by decide +kernel)
def c692 := cc 8 9 1 9 1 21 2 5 15 0xad390332728590ec0d08ec0cc1b93991c74ec87406847444c8e74991c0f4472c508ec0d90ee0d4196201419c87e1920141b20fc88e50a11d01b21d41393a03323a2207810d7845b9c8764569c81b23941d1120664e508a100e0d903f0c900e0f207e647324a0e648c9ca1643a83643a8303cc9cb12d3941cc93939031420141b20fce4ea0d08ea0b21d410b100e0f207e021aee0c1f021aee4903c872060f (by decide +kernel)
def c693 := cc 8 9 1 9 1 31 2 5 15 0x2c8e40d69c81e43b9260f21dc964721d69647206c8e40f21dc920790ec8903c872060f (by decide +kernel)
def c694 := cc 8 9 1 9 1 41 2 5 15 0x611c81b23903021af089032060081a107e20600c1c20fe11c81b23903c8784481d039038472060f (by decide +kernel)
def c695 := cc 8 9 1 9 1 51 2 5 15 0x611d41 (by decide +kernel)
def c696 := cc 8 9 1 90 2 61 2 5 15 0x569cc9 (by decide +kernel)
def c697 := cc 8 9 1 91 2 61 2 5 15 0xb23903 (by decide +kernel)
def c698 := cc 8 9 1 92 2 61 2 5 15 0xb93903 (by decide +kernel)
def c699 := cc 8 9 1 93 2 61 2 5 15 0xe43903 (by decide +kernel)
def c700 := cc 8 9 1 94 2 61 2 5 15 0x1c8784591 (by decide +kernel)
def c701 := cc 8 9 1 95 2 61 2 5 15 0x2c8e64941cc9193942a0750590ea0991cb4e88911c5080606841f86480607903f3060f (by decide +kernel)
def c702 := cc 8 9 1 96 2 61 2 5 15 0x2e4e40d69c74ea0732540e74991ce928399232728540ec0d40ea0c0f (by decide +kernel)
def c703 := cc 8 9 1 97 2 61 2 5 15 0x1647504a0e88903327285f4f40c22021af40c22647324a0e648c9ca1010d75060322ea0c0f (by decide +kernel)
def c704 := cc 8 9 1 98 2 61 2 5 15 0xb939d25a732464e589030322f90b8350607d5f217062840283390fcc8e3272840645f213a407d5e815040f (by decide +kernel)
def c705 := cc 8 9 1 99 2 61 2 5 15 0x993941cc8e647324142c0c08417b21d81b21d4150607d5fe9504c8e74941cc9193b21dc9643b227272d38c9cc9c873a641e43a8207991cc92d38c9c07d5d9101f57644c8ea0991c64e002878181f517800c9c840fa8be4183c1f (by decide +kernel)
def c706 := cm 8 9 1 9 1 61 2 5 15 5 0 0 0x1 true (by decide +kernel) c696 c697 c698 c699 c700 c701 c702 c703 c704 c705
def c707 := cc 8 9 1 9 1 71 2 5 15 0x1021af0890384720640c01032d0fd41cc919396240c086be42e0d419420181a107e1920181b90fca0e588c9cb1010d7a0541423a827275040f6472839d240c086bb835065880706a01f86480607083f2d396250732590f40a83643a828e7506078191784481d039035a720674e50728399264732399260cb100c0d083f423a83643a83010d74440645f79c841f3a7284c8e647323a033239921d20181d00fcc1c23a83010d7c85418086bc2288814ebfd39083e0f (by decide +kernel)
def c708 := cc 8 9 1 9 1 81 2 5 15 0x184764481c23ad240d91cc95a7324086bb92e4e4390384764481b239035a72060645e112060f (by decide +kernel)
def c709 := cc 8 9 1 9 1 91 2 5 15 0x15a72060819030320bd91c81b9390384720790ee4b9308e40f21dc920790ec89030322f08b221f (by decide +kernel)
def c710 := cm 8 9 1 9 1 1 1 5 15 5 0 0 0x1 false (by decide +kernel) c690 c691 c692 c693 c694 c695 c706 c707 c708 c709
def c711 := cc 8 9 3 9 1 3 2 5 15 0x721d69 (by decide +kernel)
def c712 := cc 8 9 3 9 1 13 2 5 15 0x681d69 (by decide +kernel)
def c713 := cc 8 9 3 9 1 23 2 5 15 0x2b4e40c0c8bc2260c0c8bc2260c8180206841f88180207083f5a72060645e112060645e1120708ec8903a072060f (by decide +kernel)
def c714 := cc 8 9 3 9 1 33 2 5 15 0x2b4e40d69c81c23b2240c8180306841f88180207083f5a7206b4e40f21c81c239038472060f (by decide +kernel)
def c715 := cc 8 9 3 9 1 43 2 5 15 0x2b4e40d69c81ad390300819031905ee4e40e11c81b9390310330603205f08e40e11d912061f (by decide +kernel)
def c716 := cc 8 9 3 9 1 53 2 5 15 0x1c87a0541 (by decide +kernel)
def c717 := cc 8 9 3 9 1 63 2 5 15 0x681d41 (by decide +kernel)
def c718 := cc 8 9 3 9 1 73 2 5 15 0x840c8180b42f647206c8e40dc9c818020640d082fc8730790e40c0c8bc2240d91cc92d399250720708ea0cc1c23a83393991c88e50a11ce94239d207a23941ca0e64991ce4e72750672744508e889830064b83500bc0435dc183e1f (by decide +kernel)
def c719 := cc 8 9 3 9 1 83 2 5 15 0x308e40dc9c81b239922060081b20ff21d9172611c81b93903647206c8e40f21e112060f (by decide +kernel)
def c720 := cc 8 9 3 9 1 93 2 5 15 0xad39035a732569c81b239037272060040c81c20bdc9c81e43903a0720790ee4b921f (by decide +kernel)
def c721 := cm 8 9 3 9 1 3 1 5 15 5 0 0 0x1 false (by decide +kernel) c711 c712 c713 c714 c715 c716 c717 c718 c719 c720
def c722 := cc 8 9 7 9 1 7 2 5 15 0x2a0e40f21dc920708ee49832060081a107e2060081b90fd41c81e43c2240f21c81c239038472060f (by decide +kernel)
def c723 := cc 8 9 7 9 1 17 2 5 15 0x2b4e40d91c8180819030c82f847206e4e40f21dc920640c8180420bf21dc930790e40f21e113061f (by decide +kernel)
def c724 := cc 8 9 7 9 1 27 2 5 15 0x721d69 (by decide +kernel)
def c725 := cc 8 9 7 9 1 37 3 5 15 0xb93903 (by decide +kernel)
def c726 := cc 8 9 7 9 1 137 3 5 15 0xb93903 (by decide +kernel)
def c727 := cc 8 9 7 9 1 237 3 5 15 0x14473240645f21706021af90b835065880606841f86480607083f2239420322f90a82021af90a83423a828475040f (by decide +kernel)
def c728 := cc 8 9 7 9 1 337 3 5 15 0x1507324a0e58903a0760680cc900a0ce43f0b100a0dc87e507284a0e64a81d41393a228475040f (by decide +kernel)
def c729 := cc 8 9 7 9 1 437 3 5 15 0x1507324a0e64903a0760680cb100a0ce43f0c900c0d907e5a7324a0e64b21d41393a827275040f (by decide +kernel)
def c730 := cc 8 9 7 9 1 537 3 5 15 0xb93903 (by decide +kernel)
def c731 := cc 8 9 7 9 1 637 3 5 15 0xc23903 (by decide +kernel)
def c732 := cc 8 9 7 9 1 737 3 5 15 0xa83991cc8e72740660c5880606e43f643b03643a8301917c8581814ebe43908c9ca0e507324c8e727423a11d69643ad320c01939080868bc0c85f2107c1f (by decide +kernel)
def c733 := cc 8 9 7 9 1 837 3 5 15 0x274e50969ca0e64991ce932399240e11ce4ea0a11d41503a223240383640fc1f (by decide +kernel)
def c734 := cc 8 9 7 9 1 937 3 5 15 0xa239426472d3992647504c8e6487480607083f306e4ea0a11d414239d21d201c1e40fc1f (by decide +kernel)
def c735 := cm 8 9 7 9 1 37 2 5 15 5 0 0 0x1 false (by decide +kernel) c725 c726 c727 c728 c729 c730 c731 c732 c733 c734
def c736 := cc 8 9 7 9 1 47 3 5 15 0xc23903 (by decide +kernel)
def c737 := cc 8 9 7 9 1 147 3 5 15 0xb23903 (by decide +kernel)
def c738 := cc 8 9 7 9 1 247 3 5 15 0x511cb101917029ab8301917021ac837066480606841f880c0383c81f911ca101917021aa8301917029ab03423a82021aec0c0f (by decide +kernel)
def c739 := cc 8 9 7 9 1 347 3 5 15 0xad399250732481810d760680cb100a0d083f0c900c0dc87e5a7324a0e648086ba828475067275040f (by decide +kernel)
def c740 := cc 8 9 7 9 1 447 3 5 15 0xa8399264744481810d7706c0cc900c0ce43f10180646807e5072c4c8e74be9f2150684750590ea0c0f (by decide +kernel)
def c741 := cc 8 9 7 9 1 547 3 5 15 0xc23903 (by decide +kernel)
def c742 := cc 8 9 7 9 1 647 3 5 15 0xb93903 (by decide +kernel)
def c743 := cc 8 9 7 9 1 747 3 5 15 0x2a0e6475065a73a508ea09831d20181c20fc0435f21706847506053ae05356062845099200b13a40f2223a48882c591001e644b49699060644be447323941ce9393a820c964406417b21d08eb480a6bb2340c019390b205e3a4a08b1322844b499119232406420f8a080032287c088b07d24f07c1f (by decide +kernel)
def c744 := cc 8 9 7 9 1 847 3 5 15 0x15a7323991cc8ea09c9cc93066480706c81f9c9d41643a82c873a4047de818441f (by decide +kernel)
def c745 := cc 8 9 7 9 1 947 3 5 15 0x541cb1393991ce4ea0991cc914100c0f207e60dc9d41010d7606a073a40a75f79c841f (by decide +kernel)
def c746 := cm 8 9 7 9 1 47 2 5 15 5 0 0 0x1 false (by decide +kernel) c736 c737 c738 c739 c740 c741 c742 c743 c744 c745
def c747 := cc 8 9 7 9 1 57 2 5 15 0xb93903647206a0e58e43b92c8e43b22c8b93903647206b4e40c086bc2240f21e112060f (by decide +kernel)
def c748 := cc 8 9 7 9 1 67 2 5 15 0x840c8180c82f727206c8e40e81c818020640d082f021af0898384720790f0890308198303205e0435e114061f (by decide +kernel)
def c749 := cc 8 9 7 9 1 77 2 5 15 0x2b4e40d69c81a83992a0e5888180206c83f5a7206c8e40d41c81a839036472060f (by decide +kernel)
def c750 := cc 8 9 7 9 1 87 3 5 15 0x20645c0a6b40983 (by decide +kernel)
def c751 := cc 8 9 7 9 1 187 3 5 15 0x1021af08983 (by decide +kernel)
def c752 := cc 8 9 7 9 1 287 3 5 15 0x9030040ce43f (by decide +kernel)
def c753 := cc 8 9 7 9 1 387 3 5 15 0x88180206e43f (by decide +kernel)
def c754 := cc 8 9 7 9 1 487 3 5 15 0x2c8e88969d1120664e50941cb4e647323a828470c900e4c20fd90f08c83021aec88b119214201410f9696454128216201c90fa113226440644be0fb833240403011f1f8086bc2308991cb12d3a03223941ca0e64991d41c23a11d91423ad2c875a4324064204347e03eae0645c841f010d7a054180c8be42c0c0f (by decide +kernel)
def c755 := cc 8 9 7 9 1 587 3 5 15 0x207d5c0a6b40903 (by decide +kernel)
def c756 := cc 8 9 7 9 1 687 3 5 15 0x10322f08903 (by decide +kernel)
def c757 := cc 8 9 7 9 1 787 3 5 15 0xc23903 (by decide +kernel)
def c758 := cc 8 9 7 9 1 887 3 5 15 0xb93903 (by decide +kernel)
def c759 := cc 8 9 7 9 1 987 3 5 15 0x541ca1393991d01a11d41423a03010d7a061140790ee4b031d3969ca0e647323a11d81b93ad2c8764590e88822390800fa8bc1f1938e9cb12d3991d41647393a828473a40c98441902f533b220322ec883e3272c4b4ea0a839d2647504e4ec87503b2203eaec880c8be42a08e92823a474a1132264458805041f0c900a087d412820014ea1f0262c3e893ec187c1f (by decide +kernel)
def c760 := cm 8 9 7 9 1 87 2 5 15 5 0 0 0x1 false (by decide +kernel) c750 c751 c752 c753 c754 c755 c756 c757 c758 c759
def c761 := cc 8 9 7 90 2 97 2 5 15 0xb23903 (by decide +kernel)
def c762 := cc 8 9 7 91 2 97 2 5 15 0x820640c1902f (by decide +kernel)
def c763 := cc 8 9 7 92 2 97 2 5 15 0xd03903 (by decide +kernel)
def c764 := cc 8 9 7 93 2 97 2 5 15 0x541cc8e647393a83323962003a581c20bcc1ad3a03423a82647324101b030500bc1f (by decide +kernel)
def c765 := cc 8 9 7 94 2 97 2 5 15 0x264e58911ca1283962647206b4e749c9cc8e648192c0c1082f323a828475041f (by decide +kernel)
def c766 := cc 8 9 7 95 2 97 2 5 15 0x541ce900192a0b20bc81b23a11d413939920a0b030640bd08ea080c8be42c0c0435e113a4e4e847283991c08f5fe9644c8ea0a11dc92d3991d41504a08c9282644a09c919200e907c32402821f504a080037a87c088b06f64fa060f7061f (by decide +kernel)
def c767 := cc 8 9 7 96 2 97 2 5 15 0x993942507283991cc8e727444c8e64800c9607082f30708ea0d90ea0c1f (by decide +kernel)
def c768 := cc 8 9 7 97 2 97 2 5 15 0x1847506a0760680d91cc8e507283a82a0814d7c8681c2388880846807e5072839d2021ae043564508ea076440f423a22a07504e4e647223991cb4e647504c8e0044611a017b83847010d7c85b9643a223a4a08c9222a0c220445b226e458804441f0e900a087c5a40019143e07d24f07c0f (by decide +kernel)
def c769 := cc 8 9 7 98 2 97 2 5 15 0x9939424472c4c8e002c541b20bc81b23a8284750508e888086bd03088086bb83393ad27272d3941c02220405807d45e727444e4ec0d41cc928380c8b811f59103c1f (by decide +kernel)
def c770 := cc 8 9 7 99 2 97 3 5 15 0xe43a22 (by decide +kernel)
def c771 := cc 8 9 7 99 2 197 3 5 15 0x1c87606 (by decide +kernel)
def c772 := cc 8 9 7 99 2 297 3 5 15 0xb239d2 (by decide +kernel)
def c773 := cc 8 9 7 99 2 397 3 5 15 0x2c8ea0983 (by decide +kernel)
def c774 := cc 8 9 7 99 2 497 3 5 15 0x569cb4e888c922214201410f9917254132216202110fb213227240fa4bec87010d764641a83a226471d2504649914220445ad2644648c9019083e282000c8a1f03e9278c90108b207e021af90e4207d03 (by decide +kernel)
def c775 := cc 8 9 7 99 2 597 3 5 15 0x1c87606 (by decide +kernel)
def c776 := cc 8 9 7 99 2 697 3 5 15 0x810d7706 (by decide +kernel)
def c777 := cc 8 9 7 99 2 797 3 5 15 0x2e4e (by decide +kernel)
def c778 := cc 8 9 7 99 2 897 3 5 15 0x91100a0d907e (by decide +kernel)
def c779 := cc 8 9 7 99 2 997 3 5 15 0x14472c4c8ea0d69d11423b22847050781800fa8bd40ec881f4b81bd61101f57c8541393a22847644a0e647283941c06f5dc9423b21ca0e50701f5703228c90108a107ec87c841e72764508f08969cc8eb49d3991d41d113939c9d90e84701bd78440435c889691d2505909914222c402820f888805a43eb49690014d50f8535445793c208b0f821160f0222c3e (by decide +kernel)
def c780 := cm 8 9 7 99 2 97 2 5 15 5 0 0 0x1 false (by decide +kernel) c770 c771 c772 c773 c774 c775 c776 c777 c778 c779
def c781 := cm 8 9 7 9 1 97 2 5 15 5 0 0 0x1 true (by decide +kernel) c761 c762 c763 c764 c765 c766 c767 c768 c769 c780
def c782 := cm 8 9 7 9 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c722 c723 c724 c735 c746 c747 c748 c749 c760 c781
def c783 := cc 8 9 9 9 1 9 2 5 15 0xa839035a7206020640c2d0bd91c81b2390364720640c8180320bdc9c81b239036472061f (by decide +kernel)
def c784 := cc 8 9 9 9 1 19 2 5 15 0xad390364720708e40c8180206641f88180207083f5a7206e4e40e11c81b23903a072060f (by decide +kernel)
def c785 := cc 8 9 9 9 1 29 2 5 15 0x569c81ad3903727206c8e6488180206c83f5a7206c8e40dc9c81b239036472060f (by decide +kernel)
def c786 := cc 8 9 9 9 1 39 2 5 15 0xa83903647206b4e40c020640c6417b23903647206b4e40c40c81807217b239037272061f (by decide +kernel)
def c787 := cc 8 9 9 9 1 49 2 5 15 0x2c8e40e11c81b93903c8772591c87206a0e5a7324e4ea0991d08ea0911cb12d3a8284760672714100c0e107e60c1f90e40d11cc92d3a2240e11d81a0372711100c0e107e4472c4b4e74a11d41323a828475040f0322f089834472c4c8e88b21d69393a82a0760660d11cc9323a82c877063a40303420fc5040383c81f81e1f (by decide +kernel)
def c788 := cc 8 9 9 9 1 59 2 5 15 0x16475a7206b4e40d91c818020640cc82f647206c8e40dc9c81840c8180c82f6472061f (by decide +kernel)
def c789 := cc 8 9 9 9 1 69 2 5 15 0x2b4e40e11c81b2396240c0183390fc40c0183c81fad3903847206c8e40e11c81810d72060f (by decide +kernel)
def c790 := cc 8 9 9 9 1 79 2 5 15 0x569c81ad3992b4e40d91c81b239030020640e105ec8e40dc9c81b23903040c8181c85e1f (by decide +kernel)
def c791 := cc 8 9 9 9 1 89 2 5 15 0xad390364720640c0103280fc40c0103641f88180307083f5a7206c8e40d41c81b939038472060f (by decide +kernel)
def c792 := cc 8 9 9 9 1 99 2 5 15 0xc23903021af0898320600819907e20600c1c20fd11cc9323a8240e81dc1a833240283390fc40601c1c20fca0e58991d01b21d419c9d41643b0303e11c818191784481b93903a07206b4e6472839d2727504c8e80c5040303c81f98364750590ec0d08e8880fabe439083e0f (by decide +kernel)
def c793 := cm 8 9 9 9 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c783 c784 c785 c786 c787 c788 c789 c790 c791 c792
def c794 := cc 16 1 2 1 1 2 1 5 15 0x8a394390224e28e28e38e2ce38e10c59c512870c638e18cd1c3987ca1ca1c8114728722449c51c51c51c198b38e386316708650e18c71c515072043e50e38a839120f (by decide +kernel)
def c795 := cc 16 1 4 1 1 4 1 5 15 0x1147207147287207347204d1c49c51c71c318a39438938a39038531472070a60f2871c449c51c81c318b39038631271472870e640e03988301a0bc1e1f (by decide +kernel)
def c796 := cc 16 1 6 1 1 6 1 5 15 0x238e50e388938838a38531c70c638e248b38a220e28e08c81c198e38431670860f1271471271471671c716708650e288e38632870c61f1c728720451c71c298a38531471c728716471c118a383312714706650e18c1e24e28e24e28e2ce40e28e14ca1c318e38533472043e0f (by decide +kernel)
def c797 := cc 16 1 8 1 1 8 1 5 15 0x4a1c71c51ca1ca1c81287204a1c51ca1c49c51c49c51c51c71c59c71c298a38532871643e0f (by decide +kernel)
def c798 := cc 16 2 2 2 1 2 1 5 15 0x1107 (by decide +kernel)
def c799 := cc 16 2 4 2 1 4 1 5 15 0x10c7 (by decide +kernel)
def c800 := cc 16 2 6 2 1 6 1 5 15 0x1207 (by decide +kernel)
def c801 := cc 16 2 8 2 1 8 1 5 15 0x1147 (by decide +kernel)
def c802 := cc 16 3 2 3 1 2 1 5 15 0x210e18e20e18e18e10e18e20e18e18e0f (by decide +kernel)
def c803 := cc 16 3 4 3 1 4 1 5 15 0x1167 (by decide +kernel)
def c804 := cc 16 3 6 3 1 6 1 5 15 0x210e10e10e20e20e10e14e10e28e20e0f (by decide +kernel)
def c805 := cc 16 3 8 3 1 8 1 5 15 0x1347 (by decide +kernel)
def c806 := cc 16 4 2 4 1 2 1 5 15 0x863963a239138a38639939d394250e28e0f (by decide +kernel)
def c807 := cc 16 4 4 4 1 4 1 5 15 0x218e18e34e28e28e18e18e44e28e28e0f (by decide +kernel)
def c808 := cc 16 4 6 4 1 6 1 5 15 0x11471670c764732591c69c69c31c51c411470c70c72c70c469c318a386386399387307a239120f (by decide +kernel)
def c809 := cc 16 4 8 4 1 8 1 5 15 0x22ce28e18e18e50e38e28e18e28e64e0f (by decide +kernel)
def c810 := cc 16 5 2 5 1 2 1 5 15 0x519c71d19c41a338832471c491c711c74670c68ce1cca1c39923873078e3b8390370720650e3883180206b83f1c77070e718e1ccb9c39ae3873078e38731c746710618c00831c0fc91c711c70c638ea0e20ce1c39923873078e38e38631c70c650e388e38732e70e63ce18d19cb9c41a338830fa339438731e70e638e18c01032e0fc18c0103501f9438632470c638eb8e1cd61c4183c91ca1c319438634670e65ce38a839033870e6b8e20c10640c070178e38e1c38e5071c4b8e5c9031e71f3871cc8e0e200c1ae0fc0f0f9c38732471063ce38e0c60081ae0fce1c319438631c70c638ee8e1cc1e3ce1cca1c418e383180106483f4672e491c319738731c72870e68ce20c1e0f (by decide +kernel)
def c811 := cc 16 5 4 5 1 4 1 5 15 0x9f3a83a838e39239c38732872e71c471c318e38633870c63ce18ce1c3983d71c79c71cb9c399238732e710638e1cc71c399c38833e746707ae3c639c318eb8a3238e1cc91c39a338832e71068ce20c71c319238835072068ce0419030280bc1e1f (by decide +kernel)
def c812 := cc 16 5 6 5 1 6 1 5 15 0xae39c238e18ce1c418f38831e738724491ce1c319238631c70c670e1cc1e70e38e3ce18c08cbae240c31802065c1fa3392238e48e18c08cbae21cdc1c39a33883078f38731e78c720618c0103230fc18c01035c1f8f38631c70c778e1cd41c39b8388307c639c248e38e18c91c319c387324724710648e18ca1c3981cc4180702f4671061f3871e7018c3180785e5ce18d19c399c3873000c640d705ea0e20d71c41c63ae21cd19c611738e21c70e38838c724481a339723e70e3879c1c402039c1f81e1f1e72471c4a1c31a338833870e6001cc81a30bd19c41ae38837071065ce388f9c3ce1c7106e0e5c9033e71c38f22470e383880407183f03c3e0f (by decide +kernel)
def c813 := cc 16 5 8 5 1 8 1 5 15 0x6f1dc146571cb9d41c79c79c319238634671e70e65ce20ca1c319c39228ce20d71c4187c71c318e38732472471c519ca12470c638e18c79c319738734670e60f5c738519d71ce11c70c65ce48e18ce1c399438733e7244a1c419c38834670e60419030460bc3e0f (by decide +kernel)
def c814 := cc 16 6 2 6 1 2 1 5 15 0x15c71c78c71c541c713871c4b9c711c70c600819c07e0c60081ae0fce1c41973873078e3c638e318e389c38e28ce388e38630040d183f0830040e307e70e1cd19c4183c71c71c91c71c419238632e71c4b9c713871c4e1c714672843e38e38e3ce3ce38e18ce1c71c712e71c4e1c510061206230bc3eb8e70e20c91c711c78c750481ae39033871e4a1c711c78c746441b838e20f1c72472471c479c7128710670e38820c81808c2f8c720718e8c8e238e2470f38a21e71c4713871c39223871c48ce388144f901405e8c75041f0f8e38e38631e70e648e389438e25ce20ce1c5146724519c715071c43e38e38e38e1cc79c711c71065ce20c91c613871e4e1c714671c43e0f (by decide +kernel)
def c815 := cc 16 6 4 6 1 4 1 5 15 0x12e75075c738519d71e31ce18c738479c512473e71c4b9c713871c479c511c718519c7938724519c91078f38e238e70e489c38a25ce388f38e238e28a338e270e389c38e20f24714471c614672067ce389f38e250e289238e2b8e38a338e2a0e40c1e1f (by decide +kernel)
def c816 := cc 16 6 6 6 1 6 1 5 15 0x11c73871c519c711c718491c71ce1c794671c471c318f383d71ca12871e71c70e638e5c71e48ce488e1c710f38e21c70a201019707e0a200f9461f8e1c5120648e07c6390346720650e38e289c38e21c71c438e707384b8e5c8e1cb9123871c41c638e280d71c7103e31c41a83883078f38831e7bc75c481ae39035c71e491c712470232ea0a82e8e20e31c71078f38731c70e638e7ce38a338e248e389438e3a338834671c41f18eb89c270e38e38e20cb9c41a339f38e28ce38b838e20465d7146519c70e1c70e3a31c712338e240ce1c38e1c74639f2078e3871c3ce38891c711f39035072339225c71e518e3880afbce31883e1f1c71c710650e20ce1c793871c519c714671c631d6146408cba3240c71c38e1e71438e1c8ce40ce1c792338f25c71c40715041782f07c3e0f (by decide +kernel)
def c817 := cc 16 6 8 6 1 8 1 5 15 0x23ce48e20ce1c711c714471c511c72471c4e1c711c70c638e18c1ea0e70a33a338e39239238832471c4a1c319738f270e38a338e2a0e3880309032305e1f1c710638e1cc71c399738e27ce389238e248e388f38833871068ce20c1f18eb89c2a0e48ae38e38f38832e710670e489738833871c519c7103890302e0bd71c81c63a8240c3e0f (by decide +kernel)
def c818 := cc 16 7 2 7 1 2 2 5 15 0x641d21 (by decide +kernel)
def c819 := cc 16 7 2 7 1 12 2 5 15 0x258e20c91d2ce489e1cb12439223c724448e96740678740620600f1240fc90e40c1e05a5fc190481bc390378720658e40d21c911a39222475a39e29073c490e588d1ca112388180506b41f84880507203f2060f0406e04b5904819030040cf03f1030040de07e0f (by decide +kernel)
def c820 := cc 16 7 2 7 1 22 2 5 15 0x1487206f0e40c81903004817bc390378720605a5c096b2c903f07785e12c7483a035a3a832d384880406f03f163a41cb15a39e260d69cf0e7881e48e2c71639223c7243969c81ad39a26672c402454187817ad1d4183e58ec87b44b1016974065a72c4f0e788b1de0f68a8301697e25818910080cb43f0b10080de07e40c1e1f (by decide +kernel)
def c821 := cc 16 7 2 7 1 32 2 5 15 0x148720668e40c0b4bb3240e41c81b3390348720678e40c12cbbc240ed1d211030040de07e0f (by decide +kernel)
def c822 := cc 16 7 2 7 1 42 2 5 15 0x134720690e40de1d69206cce40de1d6920678e40d41c81da390320600819e07f68eb4a820f (by decide +kernel)
def c823 := cc 16 7 2 7 1 52 2 5 15 0x6d1cf1 (by decide +kernel)
def c824 := cc 16 7 2 7 1 62 2 5 15 0x134724541c81a4390366720610320603c0bfc1de1207e0ef09034872c490e2871220141ad07e1420141bc0fc90e48921c9120648e48ad1cf1483a0303d21c911a39222875a3a033c3a032d3921c48e48903b47284c1bc396207ad392250716380b4bda280de0ef0a032d39a248734458e02d2f68c8202d2f68c8260c1e1f (by decide +kernel)
def c825 := cc 16 7 2 7 1 72 2 5 15 0x2cce40e59d9920678e40cb1c818b1c915a39e27873065a73062c724468eb4750620601019e07e1220141ad0fc8183cf1c81921c91783da280cb4e60d20e80c78e58921cb1012d7b45418910080ccc3f0b100a0ed07e40c1ecce40ed1d6920678e50b339225072c468e488b1c91783c8280ccce78969d018f1ca124390302d2f68c8260c1e58e48969c81a43969cc1969c910b10080ed07e7874060386f68a037839622c72839a258e48969c90e48a41cb4e90bc1d693c3962244688911625a490941162344f11a200096a1fb0609649ee0c3ea0c3e0f (by decide +kernel)
def c826 := cc 16 7 2 7 1 82 2 5 15 0x521c8180103206b42f3c7206b4e40d69c81820640c1682fb47207e0ecc903b475a48196392240d41c58e3c724490e4881227881685e5a73c4f0e689e1c912060058a83b41783e1f (by decide +kernel)
def c827 := cc 16 7 2 7 1 92 2 5 15 0x15a7206f0e40d21c81ad390302d2ef0903667206f0e40c8180206481f88180206cc3f3c724490e588a1c912439629074063c72c4a0e80c78e16200d1481f90318300a0ed07e60c1e0f (by decide +kernel)
def c828 := cm 16 7 2 7 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c818 c819 c820 c821 c822 c823 c824 c825 c826 c827
def c829 := cc 16 7 4 7 1 4 2 5 15 0x1b4778521 (by decide +kernel)
def c830 := cc 16 7 4 7 1 14 2 5 15 0x258e20d21c81ad390334720690e40cd1c81a439035a720678e48a439420f (by decide +kernel)
def c831 := cc 16 7 4 7 1 24 2 5 15 0x4f1c41da390396764481b3390378720690e40ed1c81da3ad240de1cb11030040ed07e0f (by decide +kernel)
def c832 := cc 16 7 4 7 1 34 2 5 15 0x9638833c7206b4e40d41c81ad39032c720690e40d99c819030040cb43f1030040de07e0f (by decide +kernel)
def c833 := cc 16 7 4 7 1 44 2 5 15 0x13c720690e40ed1d99206f0e40de1c81a4390350720768ef09032060081ad07f68eb4a820f (by decide +kernel)
def c834 := cc 16 7 4 7 1 54 2 5 15 0x258e20cd1c81963903487206b4e40cb1c819e39032c724541c911030040d687e0f (by decide +kernel)
def c835 := cc 16 7 4 7 1 64 2 5 15 0x290e48ad39032c720690e40cf1c9150720690e40d69c818020640cb42f7872061f (by decide +kernel)
def c836 := cc 16 7 4 7 1 74 2 5 15 0x2b4e40de1c81a43903f07664818169778481ad3903787206a0e5881c37f0641784d1c912d39032c724490e58921c910b10080d987e4872c4f0e78969ca10f100a0ed07e40c3e0f (by decide +kernel)
def c837 := cc 16 7 4 7 1 84 2 5 15 0x4f1c81a8390348720690e40de1c819e39035a720690e58ad396368eccad20f (by decide +kernel)
def c838 := cc 16 7 4 7 1 94 2 5 15 0x569c8180103207682f3c7206b4e40d69c81820640c1682f667206070dd9920768eb49033c7244b4e2c724490e58a41d01941cb4e80c90e667207e0f20bc240c1e1f (by decide +kernel)
def c839 := cm 16 7 4 7 1 4 1 5 15 5 0 0 0x1 false (by decide +kernel) c829 c830 c831 c832 c833 c834 c835 c836 c837 c838
def c840 := cc 16 7 6 7 1 6 2 5 15 0x12c7206f0e40ed1c81ad390348720658e40de1c81bc3a8240c4180206501fa439220f (by decide +kernel)
def c841 := cc 16 7 6 7 1 16 2 5 15 0x521c41bc39035a7206a0e40de1c81a43903787206b4e40d41cb11030040de07e0f (by decide +kernel)
def c842 := cc 16 7 6 7 1 26 2 5 15 0x569cb1 (by decide +kernel)
def c843 := cc 16 7 6 7 1 36 2 5 15 0x521c81a43903347783da258b21cc1999cb12d396234701037b4541bc1d4188180406661f84880406b43f2060f2c71639034839627873065072c458e2c724568e80c40c02033c0fc24402035a1f90307816975a481a43903487206b4e48921c911a380b4bda280c05a5e4140666740650734478e2448192224448891122014107c908f1162c0c910140c1f01c32f80b4be436898307bc392250724458e2c724568e80cf0e80ca0e588d1c58e489031220141da0fc8183c0b4bf1320bc20f (by decide +kernel)
def c844 := cc 16 7 6 7 1 46 2 5 15 0x1487206cce40d69c8188190301682fb475a4819639222c7244cce58969cb12d3a0320658e488b1c913c3a0312201019687e1220101b30fc0f3c71a384880506f03f2d39225a724468e489032c7244f0e78999cd12d39e2079a39222c7285e0ea0c4880406661f84880507203f1e39223c724481f83da280cc1bc39a29073c40f3c7163ad1d01999d01999d01921c68eb47786413c394260de1ca103cf1c9116392204b2fe0a035a39e2b474064871a39622871e38b1c91243969cb4e5a73c520e78b030048c82b41780b4bc8307c4880506b41f8096bc8240c1e1f (by decide +kernel)
def c845 := cc 16 7 6 7 1 56 2 5 15 0x4b1ca148720690e40d21c81840c8180b42f787206f0e40de1d4120600819035a0bfc1de12061f (by decide +kernel)
def c846 := cc 16 7 6 7 1 66 2 5 15 0xa439035a720690e40ed1c81bc3903487206cce40d41cb1b475a5211030040ed07e0f (by decide +kernel)
def c847 := cc 16 7 6 7 1 76 2 5 15 0x641d21 (by decide +kernel)
def c848 := cc 16 7 6 7 1 86 3 5 15 0x4b1c819e1ca148394250724468e2c7244f0e80d2ce80c40c0162501f8b1c912060f (by decide +kernel)
def c849 := cc 16 7 6 7 1 186 3 5 15 0x368ecc903 (by decide +kernel)
def c850 := cc 16 7 6 7 1 286 3 5 15 0xa83903 (by decide +kernel)
def c851 := cc 16 7 6 7 1 386 3 5 15 0xa43903 (by decide +kernel)
def c852 := cc 16 7 6 7 1 486 3 5 15 0x9239223c724490e5a72d3a03483a0320768e588911225892200913c4078d11e224424599000f2824858181c32f80e1bf82a0c78e2c701c37484f0e90999d211e38b1c070dfc190624403c2901fa01d4183c1f (by decide +kernel)
def c853 := cc 16 7 6 7 1 586 3 5 15 0x290e488b1c91163922907306b4730648730634728458e4888180506b41f85880507e03f2060f (by decide +kernel)
def c854 := cc 16 7 6 7 1 686 3 5 15 0x3e0ef0903 (by decide +kernel)
def c855 := cc 16 7 6 7 1 786 3 5 15 0x9030040cb43f (by decide +kernel)
def c856 := cc 16 7 6 7 1 886 3 5 15 0x569cb1 (by decide +kernel)
def c857 := cc 16 7 6 7 1 986 3 5 15 0x4d1ca0e40cf1ca12d39626672842440283b41fad1d01969ca0e788f1c68e1420201f80fcb4e50969d019e39223c7016975a40f1238b1c68e48921d01a43941cb12d3962048b8207817ad1d69016975a41f1438f1cb12c7244a0e5a73c3a01d690169750405a5cf11222c4488913225a4a0891007883e344b1162000d0b0ff030b424f8061f5061f (by decide +kernel)
def c858 := cm 16 7 6 7 1 86 2 5 15 5 0 0 0x1 false (by decide +kernel) c848 c849 c850 c851 c852 c853 c854 c855 c856 c857
def c859 := cc 16 7 6 7 1 96 3 5 15 0x102d2f00903 (by decide +kernel)
def c860 := cc 16 7 6 7 1 196 3 5 15 0x40b4bf82cc903 (by decide +kernel)
def c861 := cc 16 7 6 7 1 296 3 5 15 0xad3903 (by decide +kernel)
def c862 := cc 16 7 6 7 1 396 3 5 15 0xa83903 (by decide +kernel)
def c863 := cc 16 7 6 7 1 496 3 5 15 0x148724458e4880e1bf8280d20e80dc4e80c90e588d1cb102d170206b031220141ad07ef07965e12060f (by decide +kernel)
def c864 := cc 16 7 6 7 1 596 3 5 15 0x258e3c71639223c7244b4e5a73065a72c481ad39422440203330fd20e80c1f (by decide +kernel)
def c865 := cc 16 7 6 7 1 696 3 5 15 0x4f1c90e508b1c912439225a72d39e25a72c4cce789031220101ad0fd20ea0c1f (by decide +kernel)
def c866 := cc 16 7 6 7 1 796 3 5 15 0x9030040cf03f (by decide +kernel)
def c867 := cc 16 7 6 7 1 896 3 5 15 0x88180206cc3f (by decide +kernel)
def c868 := cc 16 7 6 7 1 996 3 5 15 0xbc39427872c490e488f1cb1163921c58e48941cb4e66748541b339621620201f10fd68ecc8168b812d59907d20e80d2cea0c48803c4b43f2d39032c7243983347283969d20e787505e0f68ad2025ae788910a1007887cf1284588910b100cc87ca09691e21e2000d8b0ff030b425f9061f7060f (by decide +kernel)
def c869 := cm 16 7 6 7 1 96 2 5 15 5 0 0 0x1 false (by decide +kernel) c859 c860 c861 c862 c863 c864 c865 c866 c867 c868
def c870 := cm 16 7 6 7 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c840 c841 c842 c843 c844 c845 c846 c847 c858 c869
def c871 := cc 16 7 8 7 1 8 2 5 15 0x290e20d69c81da39035a720690e40d21c81b33903b47206b4e58a839220f (by decide +kernel)
def c872 := cc 16 7 8 7 1 18 2 5 15 0x491c41ad39035a7206b4e40d21c819439035a7206b4e40d69ca11030040d207e0f (by decide +kernel)
def c873 := cc 16 7 8 7 1 28 2 5 15 0x4b1c4196388348720678e40d21c819639032c7206a0e40d21cb11030040d687e0f (by decide +kernel)
def c874 := cc 16 7 8 7 1 38 2 5 15 0x278e20cb1c81a4390350720690e40d21c819a3903507206b4e58a439420f (by decide +kernel)
def c875 := cc 16 7 8 7 1 48 2 5 15 0x541c81a439032c720666724520e58921c9124398316392266740690740620600d1240fca0e6890307da3ad240ed1c81ad39035a720658e48921cc18b1c912439225a72d39e25a72c4f0e589031220141c80fde0ea0c1f02d2f20ad3e0ef0ad20f (by decide +kernel)
def c876 := cc 16 7 8 7 1 58 2 5 15 0x15a720690e40d69c81bc3903b475a481ad39035a7206b4e489030040d203f02d2ef0a820f (by decide +kernel)
def c877 := cc 16 7 8 7 1 68 2 5 15 0x2b4e40cf1c81963903787206cce40d69c81a839033c7246d1d211030040ed07e0f (by decide +kernel)
def c878 := cc 16 7 8 7 1 78 2 5 15 0x258e40d21c819a3903347206b4e40d21c81ad39034872c521cb11030040de07e0f (by decide +kernel)
def c879 := cc 16 7 8 7 1 88 2 5 15 0x4f1c419e3903487206a0e40d69c81a43903507206b4e4888180206b43f1030040e407e0f (by decide +kernel)
def c880 := cc 16 7 8 7 1 98 2 5 15 0xbc3a8240d99c81ad39035a720678e40c58e48a41cd13c39a25a73c478e588f1cb15a3a831220101a587e1620141bc0fc8183ed1d6920768e40c8180206781f88180207683f5a7244a0e58921c91243962f07905019e1d01969d0189100789687e1830078ad0fc819e3941cc1963921ca0e6672d3a4278748520e7887880a0605a47ec0c3e80c1e0f (by decide +kernel)
def c881 := cm 16 7 8 7 1 8 1 5 15 5 0 0 0x1 false (by decide +kernel) c871 c872 c873 c874 c875 c876 c877 c878 c879 c880
def c882 := cc 16 8 2 8 1 2 2 5 15 0x1347244f1c9148728541c819a390334720678e40d21c81a839033472060f (by decide +kernel)
def c883 := cc 16 8 2 8 1 12 2 5 15 0x13c7244b1c81da3c82f0a031220181da0fca0e488f1c91163ad1de13c568e78941cb11e3942079238b1c819639224872d3969cb4e589e1cb109100a0e407ef0750660c3f68e40de1c819e390324401e2481f903487163b89e4124568e50921ca11e3922287713c02a0d68e9081e48e2c7163922487243922507244818910090ad0fcf0e90a41cf17839620fda39037872060f (by decide +kernel)
def c884 := cc 16 8 2 8 1 22 2 5 15 0x521ca1487206b4e40ed1c8180819030b42fb4720605a5ed1784819239227872c4f0e58921c912d3891c913c3a42787504b4e6672060f2c72064880506f01f9831220181da0fca0e48969c91163bc1d215a39e25072c4b4e7881e58e4880e1bf82c0c05a5ed150680c9100909687e1220141bc0fc68e04b2fe096202d2f689e25a72c4f0e5881e1f (by decide +kernel)
def c885 := cc 16 8 2 8 1 32 2 5 15 0x148720690e48ad3903907206b4e40c020640c7817da3ad240fc1d69207e0ef09033c72c458e40ed1d21406cce5a71e39222c75a39a25a728490e4881e1f (by decide +kernel)
def c886 := cc 16 8 2 8 1 42 2 5 15 0x278e48a439622060081bc0fde1c81c839033c720690e40de1c81bc39039072060f (by decide +kernel)
def c887 := cc 16 8 2 8 1 52 2 5 15 0x290e509e392258e40d21c81a4390348720678e40cb1c81a439035072060f (by decide +kernel)
def c888 := cc 16 8 2 8 1 62 2 5 15 0xc83ad2a088180206b43f48720668e509032c701c37906d15a39425a724478e488b1c0645e4148568e90969d2103d21c81963922b47785e13339225a724490e2c724568ecca426673c4b4e7881f68e40d99c819e39032871638f1c912d3941cb1333962787244c19220141bc07ef07905418168bda29083e48e2c71639225072439625a72c4b4e4884880507203f30768e9080b4bda29083e0f (by decide +kernel)
def c889 := cc 16 8 2 8 1 72 2 5 15 0x48180206781fda3ad2b4a4390334724481963bc1e4190520e48969c911a39222c7783bc290a41d212d39e207a4396240d69de0f68c8266724520e58921c91243922025aef0a4266748520e9081ef0e40e41d6920690e40c910090a407e60c4880485687e3c724458e4880b4bda258a41cb12d39623c724458e4880b4bbc2c0c0f2c724458e488f1c912d3921cb12d39627872442840283b41f983f07484a0e78969d41a438f1c284048205a47e5a72d38f1c911e380b4bad20783e0f (by decide +kernel)
def c890 := cc 16 8 2 8 1 82 2 5 15 0x521c81a439035a72060819030480bd99c81c83903b475a481816977852102d2eb49032c71638d1ca1283921c91206cce5a72c4cce68a41c91783c832083e1f (by decide +kernel)
def c891 := cc 16 8 2 8 1 92 2 5 15 0x9030040ccc3f1030040d987e90e40d41c81da3b3240d99c81bc3903487206b4e40ed1d692060f (by decide +kernel)
def c892 := cm 16 8 2 8 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c882 c883 c884 c885 c886 c887 c888 c889 c890 c891
def c893 := cc 16 8 4 8 1 4 2 5 15 0x134724569c9150724521c81a439032c7206b4e40d69c81a439034872060f (by decide +kernel)
def c894 := cc 16 8 4 8 1 14 2 5 15 0x1487244b1c819e390348720678e48a43903487206a0e40d21c915a72061f (by decide +kernel)
def c895 := cc 16 8 4 8 1 24 2 5 15 0x290e48da3bc2b488180207683f787206f0e40d21c81da3a8240e41d41206f0e909037872060f (by decide +kernel)
def c896 := cc 16 8 4 8 1 34 2 5 15 0x278e489e39222060081ad0fd41c81ad39033c720690e40d99c81a839036672060f (by decide +kernel)
def c897 := cc 16 8 4 8 1 44 2 5 15 0x2a0e40d21c91507206cce40cf1c81a83962b4e40d69c81bc390302d2eb4ad21f (by decide +kernel)
def c898 := cc 16 8 4 8 1 54 2 5 15 0x278e48a4394258e40d69c81ad39033c720690e40cd1c81ad39035a72060f (by decide +kernel)
def c899 := cc 16 8 4 8 1 64 2 5 15 0x290e40cd1c819e392290e40cf1c81a439034872c569c81a439035a72061f (by decide +kernel)
def c900 := cc 16 8 4 8 1 74 2 5 15 0xa839033c72061032060240bd69c81a83903787206f0ea09a368ecc903b475a481a439624872c4819e389100a0d203f0a10090b30fc90e48921c911639229072c4f0e6881e1f (by decide +kernel)
def c901 := cc 16 8 4 8 1 84 2 5 15 0x278e48a8396290e40cf1c81bc39033c7206a0e40d21c819e39037872060f (by decide +kernel)
def c902 := cc 16 8 4 8 1 94 2 5 15 0x150720690e40d41c81820640c0cc2f487206b4e40d99c8180103206cc2f78720605a5de12061f (by decide +kernel)
def c903 := cm 16 8 4 8 1 4 1 5 15 5 0 0 0x1 false (by decide +kernel) c893 c894 c895 c896 c897 c898 c899 c900 c901 c902
def c904 := cc 16 8 6 8 1 6 2 5 15 0x134724641d695a7c1d415a599c81a4390334720768eb4903f075a481ad39035072060f (by decide +kernel)
def c905 := cc 16 8 6 8 1 16 2 5 15 0x2b4e58f83b32b488180206f03f5a720768eb49035a7207e0eb4903787206b4e40ed1d692060f (by decide +kernel)
def c906 := cc 16 8 6 8 1 26 2 5 15 0x1b4766521 (by decide +kernel)
def c907 := cc 16 8 6 8 1 36 3 5 15 0x521cb1 (by decide +kernel)
def c908 := cc 16 8 6 8 1 136 3 5 15 0x569cd1 (by decide +kernel)
def c909 := cc 16 8 6 8 1 236 3 5 15 0x9e3903247247163922487283969ccce78a41ca11220259640fdc181c376641f506488912449112212200f10f9211a22c424403c21f332e0c0b497d20e58969c9116392205a2e070d02d2a8202d2f68a429074065a73440f (by decide +kernel)
def c910 := cc 16 8 6 8 1 336 3 5 15 0x4b1c819a3922f07786417839225a724468e347245e0ef0a03783a825a72c40f (by decide +kernel)
def c911 := cc 16 8 6 8 1 436 3 5 15 0x9a396240cf1c2440283781f941c912d39423c724458e489e1cf12839625a72c40f (by decide +kernel)
def c912 := cc 16 8 6 8 1 536 3 5 15 0xa43903 (by decide +kernel)
def c913 := cc 16 8 6 8 1 636 3 5 15 0xad3903 (by decide +kernel)
def c914 := cc 16 8 6 8 1 736 3 5 15 0x248e2c7244a0e5a73c4b4e589e1cb13062440303f01f80b4bc82c0cb4ea0d21c50ef072c568e58969c90e287713ad2b475a40f323a424873c4b1c489224889112200f107c688b112224403c20f969c06a080b497c244060302d23f32392248724458e02d2e040d50405a5d2103c1f (by decide +kernel)
def c915 := cc 16 8 6 8 1 836 3 5 15 0x4910090ad07e60c48803c5687e2c71e3922f07904b16439625a734458e488f1c91783bc2a0c0f (by decide +kernel)
def c916 := cc 16 8 6 8 1 936 3 5 15 0x4b1c58e2c724490e3c728490e48969c910910090ad0fc81bc3a42b474841f (by decide +kernel)
def c917 := cm 16 8 6 8 1 36 2 5 15 5 0 0 0x1 false (by decide +kernel) c907 c908 c909 c910 c911 c912 c913 c914 c915 c916
def c918 := cc 16 8 6 80 2 46 2 5 15 0x9e3903 (by decide +kernel)
def c919 := cc 16 8 6 81 2 46 2 5 15 0x521c91 (by decide +kernel)
def c920 := cc 16 8 6 82 2 46 2 5 15 0xad3903 (by decide +kernel)
def c921 := cc 16 8 6 83 2 46 2 5 15 0x320eb4903 (by decide +kernel)
def c922 := cc 16 8 6 84 2 46 2 5 15 0xda3903 (by decide +kernel)
def c923 := cc 16 8 6 85 2 46 2 5 15 0x9e3922247244f0e9089100789687e12200d15a1f8f1c911639037872c4c1ad39425a72840f (by decide +kernel)
def c924 := cc 16 8 6 86 2 46 2 5 15 0x290e2c75a3a42707344f0e68921c58e1220141da0fcf0e489837873440f (by decide +kernel)
def c925 := cc 16 8 6 87 2 46 2 5 15 0x278e488b1dc4ef09629072c520e788f1c91163bc1e416062440283480fc2440243203f2060f (by decide +kernel)
def c926 := cc 16 8 6 88 2 46 2 5 15 0x258e3c716392248724481ad380245211685e787485e0ef0a42f072c40b45ed1b441f (by decide +kernel)
def c927 := cc 16 8 6 89 2 46 2 5 15 0x521ca116392240ca1de0eb4ad1d99606cce5a7123bc1cb15a39a25a72c4b4e07a8324403035a0fc05a5de1904a0e2c7244b4e5073c4a1c4880b4405a47e12201e1f01f969ca0e28701697485e0e9081eb4748405a5ed13c40f (by decide +kernel)
def c928 := cm 16 8 6 8 1 46 2 5 15 5 0 0 0x1 true (by decide +kernel) c918 c919 c920 c921 c922 c923 c924 c925 c926 c927
def c929 := cc 16 8 6 8 1 56 2 5 15 0x16672c521c912c720768eb4903f075a481bc390348720658e40ed1d9920605a5d692060f (by decide +kernel)
def c930 := cc 16 8 6 8 1 66 2 5 15 0x150728440c0103901fad390302d2ecc903907206a0e40de1c81ad390302d2eb49039072060f (by decide +kernel)
def c931 := cc 16 8 6 8 1 76 2 5 15 0x1b47664f1 (by decide +kernel)
def c932 := cc 16 8 6 8 1 86 3 5 15 0x278e4890324402835a0fcc181697786412d39422c724478e48ad1cf101697784d12d39622c72440f (by decide +kernel)
def c933 := cc 16 8 6 8 1 186 3 5 15 0x4b1c8192201419987e60c4880485687e50724478e488b1cf0e58969cb12839e23c72440f (by decide +kernel)
def c934 := cc 16 8 6 8 1 286 3 5 15 0xa83903 (by decide +kernel)
def c935 := cc 16 8 6 8 1 386 3 5 15 0xa83903 (by decide +kernel)
def c936 := cc 16 8 6 8 1 486 3 5 15 0x248e3c72439225a728481ad39221220141bc0fde0ea0c070de4150448e58e58e48921cd15072d39e1d68e90bc1cd101c37b46d107c78e588d1cb1244488b11e22c458848806643e666d15a47881c297e0192201e15a0fd20e3c724468e070ae05a53c568e789e1d2103c1f (by decide +kernel)
def c937 := cc 16 8 6 8 1 586 3 5 15 0x49100909687e40cd1ca11a3922c8724405a5ed13c4b4e508d1c911a3922f074840645de14840f (by decide +kernel)
def c938 := cc 16 8 6 8 1 686 3 5 15 0x40e1bda2b4903 (by decide +kernel)
def c939 := cc 16 8 6 8 1 786 3 5 15 0xa83903 (by decide +kernel)
def c940 := cc 16 8 6 8 1 886 3 5 15 0xad3903 (by decide +kernel)
def c941 := cc 16 8 6 8 1 986 3 5 15 0x4a1c58e48941ccce5a73c4f0e80de0e58812cbe4368a032472c71a3921cb4e5a73c394200245e1b417b03f075a4070dc081ab483e2471638f1ca12d3969c0048b22f02f60768eb4bc1d2101c37b44d11239a39a39425072839227874b3ad1d2101697344508b1122244b4969282344589620050819141e0645080a4ff061f07c1f (by decide +kernel)
def c942 := cm 16 8 6 8 1 86 2 5 15 5 0 0 0x1 false (by decide +kernel) c932 c933 c934 c935 c936 c937 c938 c939 c940 c941
def c943 := cc 16 8 6 80 2 96 2 5 15 0x9e3903 (by decide +kernel)
def c944 := cc 16 8 6 81 2 96 2 5 15 0xa43903 (by decide +kernel)
def c945 := cc 16 8 6 82 2 96 2 5 15 0xad3903 (by decide +kernel)
def c946 := cc 16 8 6 83 2 96 2 5 15 0x820640c1682f (by decide +kernel)
def c947 := cc 16 8 6 84 2 96 2 5 15 0xda3903 (by decide +kernel)
def c948 := cc 16 8 6 85 2 96 2 5 15 0x4b1c78e2c7244a0e50724400489a2b42f206b4e789e1cd12d3922048a8303c0bc1f (by decide +kernel)
def c949 := cc 16 8 6 86 2 96 2 5 15 0x2cce589e1cb12438b1d68e9089100909987e1220121781f941c81963ad1d692c40f (by decide +kernel)
def c950 := cc 16 8 6 87 2 96 2 5 15 0xbc392278724490e2c724405a5de1484f0e789e1cf12838f1c8181697b45e13060f (by decide +kernel)
def c951 := cc 16 8 6 88 2 96 2 5 15 0x9638f1c58e48969ca0e58969cb13c3962f0778569307e0ea0c0b45f894841f (by decide +kernel)
def c952 := cc 16 8 6 89 2 96 2 5 15 0x6d1d41783a4260d69c78e4871639220965fc17860192201693c0fc24403c3203f2438b1c0965fc13c4f0e78a41cf103d68e48ad1de13c4a0e488b1c913c3a4278748581a438b1c4889124491091007887c788f114212201e10f96933380c1c297cf0e489e1cd12438b1c488911222c448848806443ecca424846884880f043e070a5f03c0f (by decide +kernel)
def c953 := cm 16 8 6 8 1 96 2 5 15 5 0 0 0x1 true (by decide +kernel) c943 c944 c945 c946 c947 c948 c949 c950 c951 c952
def c954 := cm 16 8 6 8 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c904 c905 c906 c917 c928 c929 c930 c931 c942 c953
def c955 := cc 16 8 8 8 1 8 2 5 15 0x2cce589030040d683f0386f68b32b4bc39035a7206cce40de1d41206070ded15a481bc39035a72060f (by decide +kernel)
def c956 := cc 16 8 8 8 1 18 2 5 15 0x258e48c83a422060081b30fde1c81a4390328720720e40d99c81c839034872060f (by decide +kernel)
def c957 := cc 16 8 8 8 1 28 2 5 15 0x1347244b1c915a724521c81ad39032c720658e40d69c81a439035a72060f (by decide +kernel)
def c958 := cc 16 8 8 8 1 38 2 5 15 0x2a0e40cd1c91487206b4e40cb1c81a43942b4e40d21c81a4390310320601985e1f (by decide +kernel)
def c959 := cc 16 8 8 8 1 48 2 5 15 0x569c911030040d407e68e4890324402833c0fcc189100c0fc07e50724490e488f1c913c3962f072c4a0e58921ca103c0b4bb3240de1d69206b4e40d69c819638b1c91243921cd12439225a7244818910090bc0fcf0e90ad1cf101697904d107c0b4bb2240e41d412060f (by decide +kernel)
def c960 := cc 16 8 8 8 1 58 2 5 15 0x120600819e07ea0e50bc390390750481a438b1c912439425a7244819a39225a72d39225a72d39221220141da0fc1f787206b4e40de1c81da39034871a3922487244f0e34724490e48969cb12d39035a748568e5883e0f (by decide +kernel)
def c961 := cc 16 8 8 8 1 68 2 5 15 0xb3396290e48963903b47206cce40de1c81a439032c7206f0e909036672060f (by decide +kernel)
def c962 := cc 16 8 8 8 1 78 2 5 15 0x278e48a8396268e40cb1c81ad39033c7206b4e40cf1c819639035a72060f (by decide +kernel)
def c963 := cc 16 8 8 8 1 88 2 5 15 0x541c819a390348720608190302d0bcb1c81a439035a720690e48a839036672061f (by decide +kernel)
def c964 := cc 16 8 8 8 1 98 2 5 15 0x1f07785e11030040de07eb4e40d69c81a839033472442440303e21fa41c912d392248724468e48bc1cf1483a425a73440f02d2eb490378748481ad39035a72064880484f03f3062440242a03f2439223c724590ef09627872c4b4e58921c911e3922f077858181e0f (by decide +kernel)
def c965 := cm 16 8 8 8 1 8 1 5 15 5 0 0 0x1 false (by decide +kernel) c955 c956 c957 c958 c959 c960 c961 c962 c963 c964
def c966 := cc 16 9 2 9 1 2 2 5 15 0x541c81b23903647206c8e5088180206b43f507206b4e40d91c81b939035a72060f (by decide +kernel)
def c967 := cc 16 9 2 9 1 12 3 5 15 0xad3903 (by decide +kernel)
def c968 := cc 16 9 2 9 1 112 3 5 15 0x264e50811eb81917e96060322f40b034065080506721f85080505907e3272840a75f214060322f40a033939d26473a40f (by decide +kernel)
def c969 := cc 16 9 2 9 1 212 3 5 15 0xa239420322f90b83010d7a05c1a032840283320fc3060141b20fc88e5080c8be4280c0435f214066473a4c8e80c0f (by decide +kernel)
def c970 := cc 16 9 2 9 1 312 3 5 15 0x819177c5c9 (by decide +kernel)
def c971 := cc 16 9 2 9 1 412 3 5 15 0x20645f2164591 (by decide +kernel)
def c972 := cc 16 9 2 9 1 512 3 5 15 0xad3903 (by decide +kernel)
def c973 := cc 16 9 2 9 1 612 3 5 15 0x4e9c88e60ca0e60c81b239922840283390fd40ea0d90ea080c8be4288969cc922399232728721d9180740ec8991ca0e2c7643992a073a40f323941c58e021af90ad2021aeb4b836472838b1c0435f21c843240583021a3f03c1f (by decide +kernel)
def c974 := cc 16 9 2 9 1 712 3 5 15 0x9d39625a72839833239d240c5080506c83f423a83643a82021af4ca820322f40d02327283941cc8e647393b2272750590ea0c030058d02c81780debd8307c1f (by decide +kernel)
def c975 := cc 16 9 2 9 1 812 3 5 15 0x10322ee4903 (by decide +kernel)
def c976 := cc 16 9 2 9 1 912 3 5 15 0x40c8be4308903 (by decide +kernel)
def c977 := cm 16 9 2 9 1 12 2 5 15 5 0 0 0x1 false (by decide +kernel) c967 c968 c969 c970 c971 c972 c973 c974 c975 c976
def c978 := cc 16 9 2 90 2 22 2 5 15 0xb23903 (by decide +kernel)
def c979 := cc 16 9 2 91 2 22 2 5 15 0x390ec8903 (by decide +kernel)
def c980 := cc 16 9 2 92 2 22 2 5 15 0x80819031902f (by decide +kernel)
def c981 := cc 16 9 2 93 2 22 2 5 15 0x9939426474068475066470c900a0b90fc64e509c9d01a11d0190350732508ea0c0f (by decide +kernel)
def c982 := cc 16 9 2 94 2 22 2 5 15 0x288e3a728488e58941cc1991cc8e40d91cc9423a820142a0c320bd08ea0c1f (by decide +kernel)
def c983 := cc 16 9 2 95 2 22 2 5 15 0x14472c590e80c0435f21504c8e80d90ea08e9ca1010d76060322f90b031420141320fc3a40303021a3f3060f (by decide +kernel)
def c984 := cc 16 9 2 96 2 22 2 5 15 0x13a722394240d41ca0e588050a821685e72750672744540e80c50b8300c8178086bb834061f (by decide +kernel)
def c985 := cc 16 9 2 97 2 22 2 5 15 0x274e5080fab810d5c18c9d08ec8b21e11706c8e1920191641f8c9d08ea0b21d41323991d4103dc19420141a107e2820181810d1f8e9ca12224454128450807241f0e9010887c588c9142504a080fa93c88e5a7283991d41b23a11dc9323a22c875a41430881082f01f57b060fa11d11010d75040f (by decide +kernel)
def c986 := cc 16 9 2 98 2 22 2 5 15 0x13a728407d5c086aa08086be42a0d08ea0983847504a0e284a1284648e9192324142c8800f322505c1a22053a5f01917a0721423992a073240f (by decide +kernel)
def c987 := cc 16 9 2 99 2 22 2 5 15 0x511ca1163b21d11643a82647323a8258ec8772590f08991cc8e078c9d90ea080a6bb2264744508ea0b03327643be2021aff4d8339387480646107e07b21d41019178e58198344728464e447324a0e64991ce4e84764508ea0b83c8750400a1b06021a2f1923a450969322504a08a1142032107c32406421fb0606449e0f8e9cb4e5a7323a82727503be27275040435fe964641802c6c1b205e324a08a13227c4a099116232406420f8a080032287f8183e92783e3240303640fc0645f218440f (by decide +kernel)
def c988 := cm 16 9 2 9 1 22 2 5 15 5 0 0 0x1 true (by decide +kernel) c978 c979 c980 c981 c982 c983 c984 c985 c986 c987
def c989 := cc 16 9 2 9 1 32 2 5 15 0x611c81a8390344728508ea0d4cec0cc19420141320fc2c40282c83f223942a07406c87406727324e4ea081ea0e508c9ca120708ea09032840282641f85080505907e50730632728508e649c9d01991cc903c086bb22c8c239035a720664e50969ca0e58991cc92063060101b20fd08ea09c9ce9643a2214201c1810d1f8086bb0307cc9ca1283941ca1323991cb12065080506841f991ce93239928473245080506841f83e0645e112060f (by decide +kernel)
def c990 := cc 16 9 2 9 1 42 2 5 15 0x2b4e40e11c81b23903c8764591c8720674e58941cc9423a82647324e4ea08e9cb12839928476063240222641f86480507083f2060f021af089034472c4c8e40f21d819832c40283320fc3a40283a01f911ca12d3992c87504e4e88b21d4103d11ca1283962647444c8e88983727504a0e6470b100c0d907e6472c4e4e6481e88e50969cc9010d750664744508ec8a83306a0e647010d77063240283390fc4440303c81f81e1f (by decide +kernel)
def c991 := cc 16 9 2 9 1 52 2 5 15 0x2c8e40d91c81a2394240c0103320fd91cb1647206c8e40d41c81b239036472060f (by decide +kernel)
def c992 := cc 16 9 2 9 1 62 3 5 15 0x10322ee4903 (by decide +kernel)
def c993 := cc 16 9 2 9 1 162 3 5 15 0x390edc903 (by decide +kernel)
def c994 := cc 16 9 2 9 1 262 3 5 15 0x591ca1 (by decide +kernel)
def c995 := cc 16 9 2 9 1 362 3 5 15 0xa839923a728481993911ca0e5a7504c8e889c9d110a100e4c20fd90ee4b83021af90ad2047ae04355041f5060645e117242c40303c81f941cc1911ca1193911c88e64969cc9505c9ce4eb4a11d41643a821620321029a3f023d7021ad8307c0645e81406c875040f (by decide +kernel)
def c996 := cc 16 9 2 9 1 462 3 5 15 0x9d394250732481a839421920141b90fce4e80d90ea0d90e80c0a75e81c8407d5f217065072239920322eb4a11d41423a82e0d41ca0e0322f60c5080725083f0c900e4c20fc0f6061f (by decide +kernel)
def c997 := cc 16 9 2 9 1 562 3 5 15 0x10322ee4903 (by decide +kernel)
def c998 := cc 16 9 2 9 1 662 3 5 15 0x390ec8903 (by decide +kernel)
def c999 := cc 16 9 2 9 1 762 3 5 15 0xb23903 (by decide +kernel)
def c1000 := cc 16 9 2 9 1 862 3 5 15 0x9939426472839d27273a508e589832840303640fd90f08a83029d7c85418b1c74e5073a569cc8e72744508e648142f883205ec876440645d9107c58e58a23941cc8e6472c40a17241082f503b22021af90ad20322f90a2320cc91d22c4509c93225a450803a41f162588c90006450ff0307d24f07c1f (by decide +kernel)
def c1001 := cc 16 9 2 9 1 962 3 5 15 0xa239426472839d27274067273243240303021a3f30790ea0c0a75f21506053af40a22327283a22a0e6473238192e482105e8475a40435f216440435d11192444648c93925a4c88a1008883e16201110fa224440019143fc0c1f493e4187c1f (by decide +kernel)
def c1002 := cm 16 9 2 9 1 62 2 5 15 5 0 0 0x1 false (by decide +kernel) c992 c993 c994 c995 c996 c997 c998 c999 c1000 c1001
def c1003 := cc 16 9 2 90 2 72 2 5 15 0x591cc9 (by decide +kernel)
def c1004 := cc 16 9 2 91 2 72 2 5 15 0x390ee4903 (by decide +kernel)
def c1005 := cc 16 9 2 92 2 72 2 5 15 0x308ec8903 (by decide +kernel)
def c1006 := cc 16 9 2 93 2 72 2 5 15 0x1507283a032839626473a481802c5019905e847504c8e8474060a15060320bd90ea0c1f (by decide +kernel)
def c1007 := cc 16 9 2 94 2 72 2 5 15 0x132728474e589035072839d25a730664732419280c06417a11d41323a03423a033061f (by decide +kernel)
def c1008 := cc 16 9 2 95 2 72 2 5 15 0x2b4e647504a0e64a11d41050a820320bd90ec0d08e80c0645f7950660c0192c0c04345e507393a823a728590ea0808fbe42e4941ce4ea0911c0064b93902f0022340c0c88bdc183c1f (by decide +kernel)
def c1009 := cc 16 9 2 96 2 72 2 5 15 0x274e447284a0e5073a4b4e649c9cc920600a15067217a81d41b21d41010d75041f (by decide +kernel)
def c1010 := cc 16 9 2 97 2 72 2 5 15 0x2a0e647504b4e64a11d4130600b150672178086be42e0d90ea0941d11323ad2a0cc9c3261101902f141a06000fa8bca0e64991d11193b21d4101f576440f19232450942c8b83644142a0800f050a82003c508e91d203224f323a11c74e03eaec88a1192644a09697c4c9282c8458806441f11100f887c14d49f40d91d08e3a70326c1800fa8bc64941192445417c4088b504c88a1007483e19201410f8a08003e2c3e0c824f03c1f (by decide +kernel)
def c1011 := cc 16 9 2 98 2 72 2 5 15 0x132728488e50903647323a226473a590e8882c5c181902f01917c85c180c8bd02a0cc8e647193802c6c1806445e00e9b06019117991cc8ea0cc9c0645d69019176440f7061f (by decide +kernel)
def c1012 := cc 16 9 2 99 2 72 3 5 15 0xc239d2 (by decide +kernel)
def c1013 := cc 16 9 2 99 2 172 3 5 15 0x4086ba82 (by decide +kernel)
def c1014 := cc 16 9 2 99 2 272 3 5 15 0x2a0e (by decide +kernel)
def c1015 := cc 16 9 2 99 2 372 3 5 15 0x511ca119396203eaeb4a81d41423a82c0d11cc91d399203eaf908a10108a807e19201c9841f81e (by decide +kernel)
def c1016 := cc 16 9 2 99 2 472 3 5 15 0x2a0e6471423a428402821f322c8a2250428403e21f6425a4c8819097d40ea08086bb22e0d41cb4ea08c9282284c89f1e06a099116232406420f8a080032287c0c849e32403e2c81f88880b0605347e07c03 (by decide +kernel)
def c1017 := cc 16 9 2 99 2 572 3 5 15 0x1847506 (by decide +kernel)
def c1018 := cc 16 9 2 99 2 672 3 5 15 0x810d7606 (by decide +kernel)
def c1019 := cc 16 9 2 99 2 772 3 5 15 0x2a0e (by decide +kernel)
def c1020 := cc 16 9 2 99 2 872 3 5 15 0x308e64991d11283911cc907d2e047d72681c23ad2647644a0e50714216201110fa22649111921d201c90f991322444444001f543e040583e92f81e (by decide +kernel)
def c1021 := cc 16 9 2 99 2 972 3 5 15 0x13a7284c8ea0a839d2847504e4e748086be4390a81d91032170322be20322f40a223a7323a83a11cc8e64822390800868bd08e03eaef88086ba223a4a08c9222c84c8a11001428883c0064a820f504014107d283c160b0fa24f0262c3f60c3e (by decide +kernel)
def c1022 := cm 16 9 2 99 2 72 2 5 15 5 0 0 0x1 false (by decide +kernel) c1012 c1013 c1014 c1015 c1016 c1017 c1018 c1019 c1020 c1021
def c1023 := cm 16 9 2 9 1 72 2 5 15 5 0 0 0x1 true (by decide +kernel) c1003 c1004 c1005 c1006 c1007 c1008 c1009 c1010 c1011 c1022
def c1024 := cc 16 9 2 9 1 82 2 5 15 0x10322ff4b9240c086bb9240c8180206641f88180206c83f5a732488e64903021af90b034065080506021a3f0c180607403f3239924472c40435f21406fa78e541b21d4103c0c8b810d6112060645e11206c8e40d91c81a239426472d399284750508e60c0435e397c4c1c23a82021aea080a6bc2288814ebe434083e0f (by decide +kernel)
def c1025 := cc 16 9 2 9 1 92 2 5 15 0x1c876448181917c861130640c0103390ff21d9150511cc92d3a2240c086be42e0d4196201419907e20300c0f207e3a72c4b4e64808fbe42a0d08e80d90ea0c0fc876448181f57021ac2240e11c81e43b9240d11ca1323941ce9393a0332399220300c0f207e60d91d41010d7a0541b21cc91d3969d41447324c8e5a73241117241082f323b21d914239920050741819117c830f83e0f (by decide +kernel)
def c1026 := cm 16 9 2 9 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c966 c977 c988 c989 c990 c991 c1002 c1023 c1024 c1025
def c1027 := cc 16 9 4 9 1 4 2 5 15 0x2a0e40d41c81a83962c8e40d91c81b93903647325c9c81b239036472061f (by decide +kernel)
def c1028 := cc 16 9 4 9 1 14 2 5 15 0xa8390364720740e40c8180206641f88180206c83f5a7206c8e40f21c81b239036472060f (by decide +kernel)
def c1029 := cc 16 9 4 9 1 24 2 5 15 0x2b4e40c086bc2260ce9cb1323a82c8750660ca100889407e1920141c20fc88e50991cc9643a032d399284740607e43ad2c8819176e5c95a72060435e11206a0e64728396264740640c5080406b43f423a83323992c875042840283841f8086bd02c0c1fc876448181917c86112060f (by decide +kernel)
def c1030 := cc 16 9 4 9 1 34 2 5 15 0x591c81b239036472060103206420be11c81e43b2240e11c81e43b22a0c23b2240f21d912061f (by decide +kernel)
def c1031 := cc 16 9 4 9 1 44 2 5 15 0xb23903a07206c8e40f21d9150611d9120688e50941cc9423a82647324c8e80ca0e5073a508ea08c900a09907e2820141841f90307c23b2240ce9cb12839d240e11d419832c40222641f86480507083f1d394250732508ea0991cc9423a8207e43c2240d11ca1283992c87504c8e88a11d4130688e58941d41643b031920141320fc4440303c81f81e1f (by decide +kernel)
def c1032 := cc 16 9 4 9 1 54 2 5 15 0x15072c541c81a83903647206c8e64b23903647206e4e40d91cc96472061f (by decide +kernel)
def c1033 := cc 16 9 4 9 1 64 2 5 15 0x2a0e64b2390364720708e40d91cc9c87206c8e40e11c81840c8180c82f8472061f (by decide +kernel)
def c1034 := cc 16 9 4 9 1 74 2 5 15 0x184764481e43b2240d91cc93a728481a83969ce4e5073a4c8e80cc8e588c900a0d083f393a8260f21d4107d41cc9323a2240f21e11706a0cb100a0ce43f10180607403f2839426473240435f21506727406c875040f84764481810d77c481b23903447284b4e5a73239d25a72c48199201419c87e64740684744508e648c900c0d903f07d41cb10c90080d907e5073a508e80cc8e58880c0283c81f9037274440435e81506c87324a0e64991d112239625a744541021aec8b83507444c8eb4941cc8e021af90e420783e0f (by decide +kernel)
def c1035 := cc 16 9 4 9 1 84 2 5 15 0x15a72060819030320bd91c81c23903a0720790ec8ad308e40f21d9120708ec8903021aef8b221f (by decide +kernel)
def c1036 := cc 16 9 4 9 1 94 2 5 15 0x16472060819030640bdc9c81810d772481e43b2240d91ce4e748e9cb1393b21d412d39928475065070c90080d907e40c086bd034098307c23ad240d91ce4ea09833a7324e4e2220181e40fcb4e589c9ce922396264732590ea081e0645d91206a0e64991d4122399264744481e43c72c0d01ad39d2727504b4e1d20141641f80c8be430881e1f (by decide +kernel)
def c1037 := cm 16 9 4 9 1 4 1 5 15 5 0 0 0x1 false (by decide +kernel) c1027 c1028 c1029 c1030 c1031 c1032 c1033 c1034 c1035 c1036
def c1038 := cc 16 9 6 9 1 6 2 5 15 0xa839030322ee49033a728474e50969ca0e64969ce93239921420141721fa11d4120790e74a11cc907e11d69505c9cc95a720607d5e11206c8e64969ce920688e2840303500fc2840283403f3239425a72c464e50a81d01a99d0181f08ea09037272060f (by decide +kernel)
def c1039 := cc 16 9 6 9 1 16 2 5 15 0xb23903c8772481d33b2240c8180206841f810d7645116472060435dc920790ee49038472060645d912060f (by decide +kernel)
def c1040 := cc 16 9 6 9 1 26 2 5 15 0x511c81a83903507206a0e50a839035a720688e40c40c81805017a839035072061f (by decide +kernel)
def c1041 := cc 16 9 6 9 1 36 3 5 15 0xb93903 (by decide +kernel)
def c1042 := cc 16 9 6 9 1 136 3 5 15 0xb23903 (by decide +kernel)
def c1043 := cc 16 9 6 9 1 236 3 5 15 0x9939425072c4c8e727506c875040645f215040a75f21c8464e5080c8bbe2c87845c1c23991c74e0322e88b21d41423991c0f70664e5080fab814d591014d764508ea0b036472238a1284a114200e907c888e919228403920f9912d3a0d1101f52f85880d0605347e847324c8e078c9ca114228450804441f5051122232450808441f3e2644a0823b97c07d5c086aa0a81d41393a82c0cc9cb11923245099132390a82444508a100043507c32406421f03e92780fab811f6c18a100e4a807e84703c1f (by decide +kernel)
def c1044 := cc 16 9 6 9 1 336 3 5 15 0xa2399244728481823d7021ae42e0d41e43c22e485880507083f2239424472840a75c086b90a03643c2280d08e80c0f (by decide +kernel)
def c1045 := cc 16 9 6 9 1 436 3 5 15 0xa8399250732481e43b034065080506721f85880507083f2839425072c590e80d08e80d08e80c0f (by decide +kernel)
def c1046 := cc 16 9 6 9 1 536 3 5 15 0xc23903 (by decide +kernel)
def c1047 := cc 16 9 6 9 1 636 3 5 15 0xb93903 (by decide +kernel)
def c1048 := cc 16 9 6 90 2 736 3 5 15 0x288e (by decide +kernel)
def c1049 := cc 16 9 6 91 2 736 3 5 15 0xa83992 (by decide +kernel)
def c1050 := cc 16 9 6 92 2 736 3 5 15 0x2c8e (by decide +kernel)
def c1051 := cc 16 9 6 93 2 736 3 5 15 0x2e4e74903 (by decide +kernel)
def c1052 := cc 16 9 6 94 2 736 3 5 15 0x8a100c0f207e (by decide +kernel)
def c1053 := cc 16 9 6 95 2 736 3 5 15 0x20645f21606 (by decide +kernel)
def c1054 := cc 16 9 6 96 2 736 3 5 15 0x20a75f21506 (by decide +kernel)
def c1055 := cc 16 9 6 97 2 736 3 5 15 0x5c9d412d3a82a09d38a1019080fa8fc324058303223f3939925a732474e03eaeb4808fbe42c881e (by decide +kernel)
def c1056 := cc 16 9 6 98 2 736 3 5 15 0x611cc8e3a73240fab8191611a060645e11503991c64e508a11422851128402820f94122232450808e41f39264407d4be0322ea081e (by decide +kernel)
def c1057 := cc 16 9 6 99 2 736 3 5 15 0x611cc93239d2327284508b114228402820f9416454119228406420fa113220a6a5f03e97029ab9320e11d69323a824471923a4648a1285c90222d912d228402220f8a10c900080587c19049e28428401921f324c922232432403921f322644a086480032287f8183e92f81e (by decide +kernel)
def c1058 := cm 16 9 6 9 1 736 3 5 15 5 0 0 0x1 true (by decide +kernel) c1048 c1049 c1050 c1051 c1052 c1053 c1054 c1055 c1056 c1057
def c1059 := cc 16 9 6 9 1 836 3 5 15 0x810d75067c750640d69c88e508b1c64e60d11ca0e5a7444c8e889c9cc90b100f8d00fd90ec880c8bb2300c3e021ae64a11cc92839625072c458e327223941cc8e847506e4eb4a81d41643a22192032103223f07c0f (by decide +kernel)
def c1060 := cc 16 9 6 9 1 936 3 5 15 0xb23a827275048194200e9280fca0e648086bc2340991cc93939925073a4a0e588086bd32a0c0f (by decide +kernel)
def c1061 := cm 16 9 6 9 1 36 2 5 15 5 0 0 0x1 false (by decide +kernel) c1041 c1042 c1043 c1044 c1045 c1046 c1047 c1058 c1059 c1060
def c1062 := cc 16 9 6 9 1 46 3 5 15 0xe43903 (by decide +kernel)
def c1063 := cc 16 9 6 9 1 146 3 5 15 0xc23903 (by decide +kernel)
def c1064 := cc 16 9 6 9 1 246 3 5 15 0x993942507324c8e727506847406c87a0541010d7c8681193b21e11643c22e0d91ce4e327643a22c87504c8e6474440f70674e0322eb48086bad264750581b238c9c5080c8406447e16202c1810d1f991cc9323992078e9c508a114200e907d41444748e914201c907ce496928203ea5f14232428402221f282b4a2244428403921f4225a4b480c897ce4ea09c9d4160674e03eae0645a040645c086b90a11c3240323083f03c1f (by decide +kernel)
def c1065 := cc 16 9 6 9 1 346 3 5 15 0x13a720688e58941cb114201019907e647406a07406a673240435e118440645f2150680c0c8be42a0c1f (by decide +kernel)
def c1066 := cc 16 9 6 9 1 446 3 5 15 0xb239925074448181917c8581a032840283640fc3060181e40fcc8e58941cc901917de541643a82c875040f (by decide +kernel)
def c1067 := cc 16 9 6 9 1 546 3 5 15 0x308ec8903 (by decide +kernel)
def c1068 := cc 16 9 6 9 1 646 3 5 15 0xc23903 (by decide +kernel)
def c1069 := cc 16 9 6 9 1 746 3 5 15 0x2a0e5073a4c8e72740640c5080607083f010d7c85818086bc72a0c64e507283991d41b239c9d91423a82c8750416340c0c81780fab814d6c183e647444c8e3a73240fabb9320c08fbe42f89c9cc8e3a701f573a40645d1103c64e507283991c142c880c82f533b92c875a407d5d69906748e9142724e48a100b483e14201410f8a12c4e9e0688814e93c64911142644e49692d22c45880032283e222000d0b0ff030fa24f07c1f (by decide +kernel)
def c1070 := cc 16 9 6 9 1 846 3 5 15 0x4e9ca0e507306647324e4e64903c8764590ea0c0435e8150407d5f2132407d5f21c841f (by decide +kernel)
def c1071 := cc 16 9 6 9 1 946 3 5 15 0xa239426472d399272740684732590f08b7260f21d4101f57c8541814ebd0288991cc9323941c88e649d2047de99645c1b23a826472d3941c3a4058303223f03c1f (by decide +kernel)
def c1072 := cm 16 9 6 9 1 46 2 5 15 5 0 0 0x1 false (by decide +kernel) c1062 c1063 c1064 c1065 c1066 c1067 c1068 c1069 c1070 c1071
def c1073 := cc 16 9 6 9 1 56 2 5 15 0xc23ad240d91c81a8394207d5fe98459150732464e50903c87504c19420141390fc2840283083f28396232728590e64a11ce942399207d03ad240d91c81a8390303eae0435844819d3942507223962507324b4e5885080505c87e40e11d415339d2c873242c40303c81f83e0f (by decide +kernel)
def c1074 := cc 16 9 6 9 1 66 2 5 15 0x591c81e43ad240dc9ca10322ee4b220645d9172591c81e43b2240dc9c8181917c86112060645df12060f (by decide +kernel)
def c1075 := cc 16 9 6 9 1 76 2 5 15 0x1447206a0e58a83903507206b4e40d91cc9507206a0e40d41c81a839421f (by decide +kernel)
def c1076 := cc 16 9 6 9 1 86 3 5 15 0x288e5080c8bd02c0c0645e1150660ca100a09c87e1420111501f941ca101917c84c901917844e93939d25073240f (by decide +kernel)
def c1077 := cc 16 9 6 9 1 186 3 5 15 0x274e50a81d41a11d419832840282641f85080445687e3a728590e64a81ce93239925a73240f (by decide +kernel)
def c1078 := cc 16 9 6 9 1 286 3 5 15 0x9030040d083f (by decide +kernel)
def c1079 := cc 16 9 6 9 1 386 3 5 15 0x5c9cb1 (by decide +kernel)
def c1080 := cc 16 9 6 9 1 486 4 5 15 0xb23a22 (by decide +kernel)
def c1081 := cc 16 9 6 9 1 1486 4 5 15 0x2b4e64903 (by decide +kernel)
def c1082 := cc 16 9 6 9 1 2486 4 5 15 0x264e4472c4b4e727423a82c875042c4058303223f1422c428402221f28244488850808443e846c1b225040decbf40c29ab81915c919381bdba82037aea0a11cc8ea0b2264e06f6f9080fabe4284739381e0fd83 (by decide +kernel)
def c1083 := cc 16 9 6 9 1 3486 4 5 15 0x258e509d3911ca12d3969d11323a227273245080845403f643b2300c086bef2b483e (by decide +kernel)
def c1084 := cc 16 9 6 9 1 4486 4 5 15 0x103eaf40e42 (by decide +kernel)
def c1085 := cc 16 9 6 9 1 5486 4 5 15 0x1647306 (by decide +kernel)
def c1086 := cc 16 9 6 9 1 6486 4 5 15 0xad3962 (by decide +kernel)
def c1087 := cc 16 9 6 9 1 7486 4 5 15 0x993911cc92d3991ce95062840323083f7d3b92023ef90b2206f6e0645504508a132450804443e504888e90b1010887d08991282044585352fa11cc8e32703e976440a75c086ae4f038473238c9c50800402c0fa47e192000c8a0c847e0783e (by decide +kernel)
def c1088 := cc 16 9 6 9 1 8486 4 5 15 0x9638e9ca0e5a72d3962a0e11ce4eb4b21d416439d2284068301911f83e (by decide +kernel)
def c1089 := cc 16 9 6 9 1 9486 4 5 15 0x20a75fe9506 (by decide +kernel)
def c1090 := cm 16 9 6 9 1 486 3 5 15 5 0 0 0x1 false (by decide +kernel) c1080 c1081 c1082 c1083 c1084 c1085 c1086 c1087 c1088 c1089
def c1091 := cc 16 9 6 9 1 586 3 5 15 0xb93a0328399240d11ca101917c8639023d78461132396250732488e5080fabe42a0814ebe42a0c0f (by decide +kernel)
def c1092 := cc 16 9 6 9 1 686 3 5 15 0x274e3a730650728399240c5080505687e647504c8e80d40e8885080607903f643c22c0c1f (by decide +kernel)
def c1093 := cc 16 9 6 9 1 786 3 5 15 0xc23903 (by decide +kernel)
def c1094 := cc 16 9 6 9 1 886 3 5 15 0xc23903 (by decide +kernel)
def c1095 := cc 16 9 6 90 2 986 3 5 15 0x9d3942 (by decide +kernel)
def c1096 := cc 16 9 6 91 2 986 3 5 15 0x2c8e (by decide +kernel)
def c1097 := cc 16 9 6 92 2 986 3 5 15 0x1647406 (by decide +kernel)
def c1098 := cc 16 9 6 93 2 986 3 5 15 0x1847406 (by decide +kernel)
def c1099 := cc 16 9 6 94 2 986 3 5 15 0xe439d2 (by decide +kernel)
def c1100 := cc 16 9 6 95 2 986 3 5 15 0x264e50941d01a23992507324b4e727393ad2a0750590e748086be4390b830fa03 (by decide +kernel)
def c1101 := cc 16 9 6 96 2 986 3 5 15 0x4b1c74e447283969d11323a227273a40058b93402f70790ee48086be42c883e (by decide +kernel)
def c1102 := cc 16 9 6 97 2 986 3 5 15 0x264e507283991cc8e64800c9726805ec0f21d9101f5764406f5f2144464911192324c9724088b644c88a1008883e3243240020161f07d12783e (by decide +kernel)
def c1103 := cc 16 9 6 98 2 986 3 5 15 0x4c9c64e50969cc8ea0b23a82a0750590e888193a0c007d45e053afbcc72644c88a100a083e324324001f161f1923a5c9324589c907d12783e (by decide +kernel)
def c1104 := cc 16 9 6 99 2 986 4 6 15 0x4086ba22 (by decide +kernel)
def c1105 := cc 16 9 6 99 2 1986 4 6 15 0xe43a82 (by decide +kernel)
def c1106 := cc 16 9 6 99 2 2986 4 6 15 0x2c8e (by decide +kernel)
def c1107 := cc 16 9 6 99 2 3986 4 6 15 0x541d11 (by decide +kernel)
def c1108 := cc 16 9 6 99 2 4986 4 6 15 0x2b4e3a72c4508b10a100a087ca0b22a09410b1019087d909c93220fa25f010d75a590ec8d02a0e88911c508c91923a428403221f3925a4a0819146480053a87c064507d12f8a1019080868fc3240643903f03c090b (by decide +kernel)
def c1109 := cc 16 9 6 99 2 5986 4 6 15 0x1021afbcc22 (by decide +kernel)
def c1110 := cc 16 9 6 99 2 6986 4 6 15 0xe43c22 (by decide +kernel)
def c1111 := cc 16 9 6 99 2 7986 4 6 15 0x2c8e (by decide +kernel)
def c1112 := cc 16 9 6 99 2 8986 4 6 15 0x2b4e (by decide +kernel)
def c1113 := cc 16 9 6 99 2 9986 4 6 15 0x963941d11507323a11c3240503903f010d78440deddc91422c458800a15041ea0a8250488819390801e8e4e4823b97c58e5075073239c9ce9643b21df1023d77240fa5d41222504748c95027c4e48a100a083e16201110fa22444007d143e18458fa12783f161f0402c3e (by decide +kernel)
def c1114 := cm 16 9 6 99 2 986 3 5 15 6 0 0 0x2 false (by decide +kernel) c1104 c1105 c1106 c1107 c1108 c1109 c1110 c1111 c1112 c1113
def c1115 := cm 16 9 6 9 1 986 3 5 15 5 0 0 0x1 true (by decide +kernel) c1095 c1096 c1097 c1098 c1099 c1100 c1101 c1102 c1103 c1114
def c1116 := cm 16 9 6 9 1 86 2 5 15 5 0 0 0x1 false (by decide +kernel) c1076 c1077 c1078 c1079 c1090 c1091 c1092 c1093 c1094 c1115
def c1117 := cc 16 9 6 9 1 96 3 5 15 0x99380c8bc72a0d90ea0cc19420141320fc2840222b43f1639420322f90992c874066e74065a73240f (by decide +kernel)
def c1118 := cc 16 9 6 9 1 196 3 5 15 0x511ca1643a83503b033065080504e43f0b100a0b90fc88e50b21ce9643a033939928475040f (by decide +kernel)
def c1119 := cc 16 9 6 9 1 296 3 5 15 0x1c8764541 (by decide +kernel)
def c1120 := cc 16 9 6 9 1 396 3 5 15 0x88180207083f (by decide +kernel)
def c1121 := cc 16 9 6 90 2 496 3 5 15 0x9d3962 (by decide +kernel)
def c1122 := cc 16 9 6 91 2 496 3 5 15 0x2b4e74903 (by decide +kernel)
def c1123 := cc 16 9 6 92 2 496 3 5 15 0xb23962 (by decide +kernel)
def c1124 := cc 16 9 6 93 2 496 3 5 15 0x8e900a0e807e (by decide +kernel)
def c1125 := cc 16 9 6 94 2 496 3 5 15 0x1c87506 (by decide +kernel)
def c1126 := cc 16 9 6 95 2 496 3 5 15 0x414eb810d721606 (by decide +kernel)
def c1127 := cc 16 9 6 96 2 496 3 5 15 0x20645f21406 (by decide +kernel)
def c1128 := cc 16 9 6 97 2 496 3 5 15 0x541c88e649d207d5ec1d032840392841f87480847207e5072c488e6480fabad2a0750590ea081e (by decide +kernel)
def c1129 := cc 16 9 6 98 2 496 3 5 15 0xa839923272c40a75c0a6ae4b21d9170740ec8991c88e2845096228401d21f2223a474850807243e7c4b4941d060a74bec8732590e7481e (by decide +kernel)
def c1130 := cc 16 9 6 99 2 496 3 5 15 0xa8396244732464e0322ea0808fbad2727323b2264e0322f40808fbe4272739381e021aeb48086bd32c8b83507444a0e324888a1322724080b5a4b48b1162000c8a0f88880032287c1f449e2c40583011f1f80c8be4207c83 (by decide +kernel)
def c1131 := cm 16 9 6 9 1 496 3 5 15 5 0 0 0x1 true (by decide +kernel) c1121 c1122 c1123 c1124 c1125 c1126 c1127 c1128 c1129 c1130
def c1132 := cc 16 9 6 9 1 596 3 5 15 0x274e4472c4a0e60c81ad39622840282641fa11d41503a03643e426480c8be43408086be42c0c1f (by decide +kernel)
def c1133 := cc 16 9 6 9 1 696 3 5 15 0x288e5073a4a0e58991cc92062c40282c83f423a82847406021ae888086bc23088086be42e0c1f (by decide +kernel)
def c1134 := cc 16 9 6 9 1 796 3 5 15 0x390ec8903 (by decide +kernel)
def c1135 := cc 16 9 6 9 1 896 3 5 15 0x308ea0903 (by decide +kernel)
def c1136 := cc 16 9 6 9 1 996 4 5 15 0x20645f21606 (by decide +kernel)
def c1137 := cc 16 9 6 9 1 1996 4 5 15 0x810d7c85c1983 (by decide +kernel)
def c1138 := cc 16 9 6 9 1 2996 4 5 15 0x4a100a09907e (by decide +kernel)
def c1139 := cc 16 9 6 9 1 3996 4 5 15 0x8c180505687e (by decide +kernel)
def c1140 := cc 16 9 6 9 1 4996 4 5 15 0x993941ce9406b4e8e7423ad2029aec88086ba22284749d258864805a43e504a08e90c9019087ce49c90202c1f497c508b11923a464858806e43e644c8d834443240019143e07d25f283941c11ddd91643b21d91b06a0e4474445891119244428403221f3925a4b4819145880032287c064503e92f8b10190b207e1d20321c81f81fc0c3e (by decide +kernel)
def c1141 := cc 16 9 6 9 1 5996 4 5 15 0x20645f21406 (by decide +kernel)
def c1142 := cc 16 9 6 9 1 6996 4 5 15 0x20435f21406 (by decide +kernel)
def c1143 := cc 16 9 6 9 1 7996 4 5 15 0xb939d2 (by decide +kernel)
def c1144 := cc 16 9 6 9 1 8996 4 5 15 0xad39d2 (by decide +kernel)
def c1145 := cc 16 9 6 9 1 9996 4 5 15 0x993969cb4e8474239d2021af90e42e0fe9df114216200e90f8c922232432403921f72569322444444001c161f03e92f823bb811f54116394250750541cc8ea09c9c3a40643903f6438190bb92053ae043550464e507507323991cc9643b21c08f5dc901f57504749411923a5909c939228402820f864805043ea0941001f450f85a1629b49e0e0587c0c8b0f83e (by decide +kernel)
def c1146 := cm 16 9 6 9 1 996 3 5 15 5 0 0 0x1 false (by decide +kernel) c1136 c1137 c1138 c1139 c1140 c1141 c1142 c1143 c1144 c1145
def c1147 := cm 16 9 6 9 1 96 2 5 15 5 0 0 0x1 false (by decide +kernel) c1117 c1118 c1119 c1120 c1131 c1132 c1133 c1134 c1135 c1146
def c1148 := cm 16 9 6 9 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c1038 c1039 c1040 c1061 c1072 c1073 c1074 c1075 c1116 c1147
def c1149 := cc 16 9 8 9 1 8 2 5 15 0x2b4e40f21db92060645d9120640c0103420fc40c0103641fad3903c87644818191772481c239037272060f (by decide +kernel)
def c1150 := cc 16 9 8 9 1 18 2 5 15 0xad39035a7206b4e64b2390372720708ec890384750511c8764481e43b9240f21d912061f (by decide +kernel)
def c1151 := cc 16 9 8 9 1 28 2 5 15 0x541c81ad390350720601032062d0bd91c81b23903647206c8e64b239036472061f (by decide +kernel)
def c1152 := cc 16 9 8 9 1 38 2 5 15 0x591c81a83903647206c8e5888180206c83f647206a0e40d91c81b239036472060f (by decide +kernel)
def c1153 := cc 16 9 8 9 1 48 2 5 15 0x569c81b239036472060103206640bf21d91206a0e507423a033239d2647504a0e50732540ea0c5880504c83f0c900a0b20fc8183c0fabe4308903507324b4e40c086bb033065080506721f86480506e43f2839625072c40435e81504e4e88a11d1103cc9ca1283941cc93239926473242c54101082f423a83643a8330790e6480c8bd034083ea0e50941cb101917fa541643a82c87504c1a839925073240a75f217062c40383640fc3a40303c81f81e1f (by decide +kernel)
def c1154 := cc 16 9 8 9 1 58 2 5 15 0x2a0e58b23903647206e4e40e11d6950721d9120790e40c0c8bc2240c0c8be42e4b220645dc92061f (by decide +kernel)
def c1155 := cc 16 9 8 9 1 68 2 5 15 0x420640c06417ad39035a7206e4e40c01032068417c23ad240e81c81e43b2240f21d6950721d912061f (by decide +kernel)
def c1156 := cc 16 9 8 9 1 78 2 5 15 0x541c81ad3962a0e40d69c81b239030020640d905ec8e40d91c81b93903040c8181905e1f (by decide +kernel)
def c1157 := cc 16 9 8 9 1 88 2 5 15 0x541c81b23992a0e40d91c81b239030020640e105ea0e40d91c81b23903040c8181905e1f (by decide +kernel)
def c1158 := cc 16 9 8 9 1 98 2 5 15 0x8191784481e43b9240c8180206c81f88180207083f5a73a4a0e749030322f90b835065880706c81f86480607903f2d39625072c407d5f2150590f08a03643a820781917021ac2240c0c8bc2240e11d9120708ec8903a0750508ea0cc19420111320fc2c40222b43f193911ce9447284c8e647393a827273243240423903f643b920322edcc830fb21cc9423a03323992647406327283941cc8e6470e900c8c20fd81b93a82c875a590e888a10c9008887d11324888c90e900c887ca096922222200086a1fd0607d4be0f81e0f (by decide +kernel)
def c1159 := cm 16 9 8 9 1 8 1 5 15 5 0 0 0x1 false (by decide +kernel) c1149 c1150 c1151 c1152 c1153 c1154 c1155 c1156 c1157 c1158
def c1160 := cc 5 1 5 1 1 5 1 5 15 0x208e08e10e08e08e24e24e20e40e40e0f (by decide +kernel)
def c1161 := cc 5 2 5 2 1 5 1 5 15 0x1107 (by decide +kernel)
def c1162 := cc 5 3 5 3 1 5 1 5 15 0x208e08e08e08e08e08e10e10e20e20e0f (by decide +kernel)
def c1163 := cc 5 4 5 4 1 5 1 5 15 0x419c29c21c31c51c51d41c19c19c29c21c29c51c51c51cc9d11c1e0ce0ce14e10e14e28e50e50e88ea0e8883c19c19c21c29c29c51c51ce9ce9cc95073a41e1f (by decide +kernel)
def c1164 := cc 5 5 5 5 1 5 1 5 15 0x419c19c21c39c31c39c51c51d41c19c19c21c21c29c39c51c51d41dc1c1e1f (by decide +kernel)
def c1165 := cc 5 6 5 6 1 5 1 5 15 0x10670670a70870c71c75070670670670670870a70c70e71471c70f8338338338438538638738e39f3a8387c19c19c21c29c31c39c71cf9e31d415073e41e0f (by decide +kernel)
def c1166 := cc 5 7 5 7 1 5 1 5 15 0x8538638938c39238638638638738738738c38c38c3bc3a820f0a70a70e70e70e71271871870a4310a4310e4390e46112461661fb33ad20f0a70c70c70e71271871875a7485e1d417875a41e18e18e1ce24e30e30ef0ea0bc3ad320eb48638638938938c389230e24a838c320e80e41c818521486218892248c2a0a42a081691fa030f83c29c31c39c49c49de1d69d4190750429c31c39c49c61c4918712521c6178720720e40c290a4310c4491246150521507c07e80c3e14e14e1ce24e24e48e30a4390350720720ecca030a4290c439124612449150601f80fd4183c1e0f (by decide +kernel)
def c1167 := cc 5 8 5 8 1 5 1 5 15 0x10e70e70c70a70a70e70e70c71271270e7187078538538638738738938c38939238c383c29c29c31c39c39c49c61c61c61c91c3e1ce1ce18e24e24e24eb4e48ea0e1ce14e1487385224e1c89387230e1ca838c248e24b338c21c85214872188723089230bc3e03f6061f07863853873893893923a83a42b4e14852148621c8722489230a83202f0c70e71271270c449c3918718521c4924718599d4185214862188723089230ad248da0bc8187c3e14e18e18e24e30e48e48e3086386387389389389387230e308c389248e30bc3a820f0a70c70e712712718718712491c61667206f0eb4903078538638638738938c38c38c2b4e40d99c81c83a820f078738738739239239238738738738c38c38c3a8390348718521c610c4290a4490e43924449185e102d23f6060f0a70a70e712712718718712491c619076654185214862188722489230a8290c80fc8183c29c31c39c39c49c61c91c615a750641c81f83b32a083c31c39c39c61c6124712461c610c4290a4490e4392444918599b41fa830a4290e4310e461124615a521f01f9030a4290c43912449185214854102d23f50618e1ce24e30e308c389290e30c83b32cce90852188621c892248c2a0a42a0f80fd690c70c70c7187187187787665e1d21787504310a431184491856948541064285a11f811160fc061fa060f078538638938c38c38638638638738738738c38c389248e30da3a820f0a70c70c70e712718712461c61c6166750641c8183c29c31c39c49c61c61c4924718521c81b339030a4290c439124491852148541901fa821f0c70e712724718712521c6190750641c81852188621c892248c2a0a42a081691fa830c70c70e718718718718599d41787486d1d410a70c70c712718718718599d99d21787504290a431124491854148541f041c28ffc107e0307c030f8538638738938c3a8390366720720ea08538638738938c38c38c2a0ea0e90da3a821485218892248c290a42a0da205a47f40c3ee0c29c31c39c49c61c91c915a724599d410a4290c439124612452150641b41fc8214e18e1ce24e30e48ea0eb4ea0da3c82148521c8722492248a8320da20b447f6887e8187dc183c1e0f (by decide +kernel)
def c1168 := cc 5 9 5 9 1 5 2 5 15 0x10c7 (by decide +kernel)
def c1169 := cc 5 9 5 9 1 15 2 5 15 0x1147 (by decide +kernel)
def c1170 := cc 5 9 5 9 1 25 2 5 15 0x1647 (by decide +kernel)
def c1171 := cc 5 9 5 9 1 35 2 5 15 0x8638638638838a38a38e394394394250e1f (by decide +kernel)
def c1172 := cc 5 9 5 9 1 45 2 5 15 0x8638638638a38e38e3943943942c8ea0a839421f (by decide +kernel)
def c1173 := cc 5 9 5 9 1 55 2 5 15 0x8638638638838a38e3943a83942e4ea0b93ad21f (by decide +kernel)
def c1174 := cc 5 9 5 9 1 65 2 5 15 0x218e18e20e28e38e50ea0e50c23b2390f40ad218e18e28e28e38e38e389438e2a0e40e11c81c23b92a0c1e1f (by decide +kernel)
def c1175 := cc 5 9 5 9 1 75 2 5 15 0x10c71071071c72871c5c9e11d69c87a05c90c710714714710471ca1c715071c569c81d039030c4310c441144711c4a150591c81fb03078638838838a38e39438e2b4e40dc9c81c23b92a0c310c441144511c4a150591847207ee0c1e0f (by decide +kernel)
def c1176 := cc 5 9 5 9 1 85 2 5 15 0x10c70c71071c728764750431c31c41c51c51c511c71c71c4a1c81a839037272061f0c70c710714710471c71c715a7206b4e40e11c8186218882208e2388e2a0ad2c8810d1fa83078638838a38e38e38a250e38c23903c872061886218882288e238a82b4b23903f50618e20e28e38e38e28943942e4ee4ea0e43b2218862208a2288e2a0a82c8e4206445f60c3f00c1e18e20e20e208e38a238e38a83903a0720708f08a83021af40b830c710710714714471c7128728591d41a07644310c441144511c4a150591a07207f60c31c31c41c71c71c712875a750611d91c87a04310c441144712854164681021a81911f810d41fa0c1f00c1e1f (by decide +kernel)
def c1177 := cc 5 9 5 9 1 95 2 5 15 0x431c41c71ca1ca1ca1a075a431c31c41c51c51c511c71c4a1c715a720740e40e11d915061f0c710714714714471c51287206c8e40e11d6920740ee4a830c431104511c471285416461103223f7060f0c710710710471c512871c591c81c23b2240c310c441104511c471505417240c88fd818638638a38e38e38e2a0ec8ea0b23a8340ec886218882288a238a82a0b2390819117d830fb830c70c710714714471c715a764750681d910c4311045114471505416468103222fa0431c31c41c51c71ca1d41d4172764721e810322e04350fe830fc030f8638638a388238e389438e2c8e40e11d9150618862208a2288e250a82c8d0204347ee0c31c31c41c51c71ca1d69d418476440c8bd0218862208a238942a0b2340810d41908fec187e018638638838e3943a83942e4eb4810d7a04310c441144712854164681021a837b1fd830c70c71471c71c75a7727a07844310c441144712854164681021a81911f810d4310c4411447128569844086a0ded0a6a3f0262c1fc0c3f40c1e0f (by decide +kernel)
def c1178 := cm 5 9 5 9 1 5 1 5 15 5 0 0 0x1 false (by decide +kernel) c1168 c1169 c1170 c1171 c1172 c1173 c1174 c1175 c1176 c1177
end
end
end SmallRecords

namespace SmallRecords
set_option maxHeartbeats 3200000 in
theorem evaluated : Evaluated := by
  apply from_roots
  intro s b leg h
  rcases leg with rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c0 c4 c8 c12 c16 c20 c24 c28 c32
    · exact nine c1 c5 c9 c13 c17 c21 c25 c29 c33
    · exact nine c2 c6 c10 c14 c18 c22 c26 c30 c34
    · exact nine c3 c7 c11 c15 c19 c23 c27 c31 c35
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c36 c40 c44 c48 c52 c56 c60 c84 c108
    · exact nine c37 c41 c45 c49 c53 c57 c61 c85 c109
    · exact nine c38 c42 c46 c50 c54 c58 c62 c86 c120
    · exact nine c39 c43 c47 c51 c55 c59 c83 c107 c341
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c342 c346 c350 c354 c358 c362 c366 c390 c454
    · exact nine c343 c347 c351 c355 c359 c363 c367 c391 c455
    · exact nine c344 c348 c352 c356 c360 c364 c378 c442 c526
    · exact nine c345 c349 c353 c357 c361 c365 c389 c453 c617
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c618 c622 c626 c630 c634 c638 c652 c676 c710
    · exact nine c619 c623 c627 c631 c635 c639 c653 c677 c721
    · exact nine c620 c624 c628 c632 c636 c640 c664 c688 c782
    · exact nine c621 c625 c629 c633 c637 c641 c665 c689 c793
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c794 c798 c802 c806 c810 c814 c828 c892 c1026
    · exact nine c795 c799 c803 c807 c811 c815 c839 c903 c1037
    · exact nine c796 c800 c804 c808 c812 c816 c870 c954 c1148
    · exact nine c797 c801 c805 c809 c813 c817 c881 c965 c1159
  · norm_num [Allowed] at h
    rcases h with rfl
    · exact nine c1160 c1161 c1162 c1163 c1164 c1165 c1166 c1167 c1178
end SmallRecords

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H1 := by
  intro K hk hk'
  have positive : 4<10^K :=
    (by decide : 4<10^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lower : 94*9^K ≤ 81*OMA.S_oeis_a093811.digitProductSum (10^K-4) := by
    obtain ⟨t,e⟩ : ∃ t,K=t+2 := ⟨K-2,by omega⟩
    have bound := Digit93811.four_split t
    dsimp only at bound
    rw [e,bound,pow_add 9]
    omega
  refine ⟨by omega,?_⟩
  intro n hn before
  have upper : 81*OMA.S_oeis_a093811.digitProductSum n < 94*9^K :=
    SmallRecords.finish_finite SmallRecords.evaluated hk hk' hn before
  omega
