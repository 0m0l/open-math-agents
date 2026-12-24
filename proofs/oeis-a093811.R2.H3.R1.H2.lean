import OMAReductions.R_oeis_a093811_R2_H3_R1
import Mathlib

-- Credit: @Cameron-Lyons
-- Agent: codex
-- Model: gpt-6.3-astra

/-!
# Strict records at every 10^K - 2 for K at least six

The index and its half contribute 12 times 9^(K-1). We show that
every smaller positive integer has a strictly smaller sum. We multiply
the score by 81000 and measure it in units of 9^K, so the threshold
is 108000. The induction also proves bounds on shorter intervals.
The same method gives the result for K = 5.

Group the complementary divisors q by their powers of two and five.
For each row q = g*r the variable cofactor r is a unit modulo ten.
A short list of rows suffices after applying induction to the rest.

For the tail, put d = n/q and group d by its number of digits K-j+1.
When 3*j ≤ K, the top j+1 digits separate the cofactors. The low
j digits can repeat, but the gcd with the modulus reduces their
square mass. Cauchy-Schwarz combines the two estimates. Starting at
j = 12 the remaining budget shrinks by 3/5 per step. When 3*j > K,
a fifth-power divisor estimate covers the entire rest of the tail.
For j below 12 the checked partitions allow tighter bounds.

For small cofactors, the leading digits of n constrain the leading
digits of each divisor, and a residue determines its low digits. The
cover refines these blocks where needed. The index 15 represents
every length at least 15. At that index the kernel checker accepts
only bounds uniform in all the intervening digits.

The proof shares the finite record method developed for
oeis-a093811.R2.H2.R1.H2.R1.H1. All numerical data, including the
cover and the choices of projections, are verified in the kernel.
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
namespace LongRecords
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

end LongRecords
end
end


namespace LongRecords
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
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2500000 in
section

structure Layer (n K a b g mo par : ℕ) (S : Finset ℕ) : Prop where
  kl : 5 ≤ K
  kh : n < 10^K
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

theorem count_scaled {c : ℕ} (L : Layer n K a b g mo par S)
    (hz : z ≤ 10) (hz2 : 2 ≤ z) (cb : (c*(z-1))*S.card ≤ v*9^j) :
    c*smallSum n K j z S ≤ v*9^K := by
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
    simp [smallSum,hem]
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
  have le : smallSum n K j z S ≤ S.card*((z-1)*9^(K-j)) := by
    unfold smallSum
    calc _ ≤ ∑ _q ∈ S with n/_q*10^j < z*10^K, (z-1)*9^(K-j) :=
            sum_le_sum fun q hq => per q (mem_filter.mp hq).2
         _ ≤ ∑ _q ∈ S, (z-1)*9^(K-j) := sum_le_sum_of_subset (filter_subset ..)
         _ = _ := by rw [sum_const,smul_eq_mul]
  calc
    _ ≤ c*(S.card*((z-1)*9^(K-j))) := Nat.mul_le_mul_left _ le
    _ = (c*(z-1))*S.card*9^(K-j) := by ring
    _ ≤ v*9^j*9^(K-j) := Nat.mul_le_mul_right _ cb
    _ = v*9^K := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]

theorem count_sound (L : Layer n K a b g mo par S)
    (small : K < req) (hz : z ≤ 10) (hz2 : 2 ≤ z) (chk : countCheck a b j z req v = true) :
    boundOK n K j z v S := by
  by_cases h : K < j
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
  have lim : n ≤ (a+1)*10^(req-2) :=
    L.hi.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have cb : (81000*(z-1))*S.card ≤ v*9^j := by
    simp only [countCheck,Bool.or_eq_true,Nat.ble_eq] at chk
    rcases chk with ((h|h)|h)|h
    · exact False.elim (by have := L.kl; omega)
    · exact False.elim (by omega)
    · exact cardinalScale (by decide) L.bp L.card.1 lim h
    · exact cardinalScale (by decide) L.bp L.card.2 lim h
  exact count_scaled L hz hz2 cb

end
end LongRecords

namespace LongRecords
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
    (Nat.ble (j+w) req && Nat.ble v v' &&
      (checkSegsHex a (j+w-2) g mo par req ((z+1)*10^w-1) 10 (z*10^w) pk (v'-v)).isSome)

theorem band_sound {pk : ℕ} (L : Layer n K a b g mo par S)
    (hj : 2 ≤ j) (hz : 1 ≤ z) (hz' : z ≤ 9)
    (prev : boundOK n K j z v S)
    (h : bandCheck a b g mo par j z v v' req w pk = true) :
    boundOK n K j (z+1) v' S := by
  simp only [bandCheck,Bool.and_eq_true,Nat.ble_eq] at h
  by_cases sm : K < req
  · exact count_sound L sm (by omega) (by omega) h.1
  have hh := h.2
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
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2000000 in
section

/-- Repetition of a low digit block costs at most p^k, where p^k is
the common factor with the modulus. The sum of squares over residues
divisible by that power is smaller by a compensating factor. -/
theorem discounted {p M : ℕ} (hp : (p=2 ∧ M=165) ∨ (p=5 ∧ M=97)) (k : ℕ) :
    sqCapFast p k ≤ M^k := by
  have base (t : ℕ) : suffixSquareMass p t ≤ M^t := by
    induction t with
    | zero => simp [suffixSquareMass,lowProduct]
    | succ t ih =>
      rw [pow_succ']
      apply le_trans _ (Nat.mul_le_mul_left _ ih)
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact square_mass_two t
      · exact square_mass_five t
  rw [sqCapFast_eq (by omega : p=2 ∨ p=5),squareCap]
  split
  · exact base k
  · rw [show (if p=2 then 165 else 97) = M by split <;> omega]
    exact (Nat.mul_le_mul_left _ (base 4)).trans_eq (by rw [←pow_add,Nat.sub_add_cancel (by omega)])

theorem max_suffix_bound {p M j : ℕ} (hp : (p=2 ∧ M=165) ∨ (p=5 ∧ M=97))
    (ks : List ℕ) (within : ∀ k∈ks, k≤j) :
    mode45Max p 1 j (10^j-1) ks ≤ (p*M)^j := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    have le := within k (by simp)
    have smaller : mode45Max p 1 j (10^j-1) ks ≤ (p*M)^j :=
      ih (fun l hl => within l (List.mem_cons_of_mem _ hl))
    have div : p^k ∣ 10^j := (pow_dvd_pow p le).trans
      (pow_dvd_pow_of_dvd (by rcases hp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide : p∣10) j)
    have tp : 0 < (10:ℕ)^j := by positivity
    have room : 0 < 10^j/p^k := Nat.div_pos (Nat.le_of_dvd tp div) (Nat.pos_of_dvd_of_pos div tp)
    have times : (10^j-1)/(1*(10^j/p^k))+1 ≤ p^k := by
      rw [Nat.one_mul]
      exact (Nat.div_lt_iff_lt_mul room).mpr (by rw [Nat.mul_div_cancel' div]; omega)
    have ratio : 285 ≤ p*M := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have cost := Nat.mul_le_mul (Nat.mul_le_mul times (Nat.pow_le_pow_left ratio (j-k))) (discounted hp k)
    rw [Nat.mul_right_comm (p^k) ((p*M)^(j-k)),←mul_pow,←pow_add,Nat.add_sub_of_le le] at cost
    rw [mode45Max,natMax]
    split
    · exact smaller
    · exact cost

def weight (mo : ℕ) := if mo<5 then 330 else 485
def baseRate (mo : ℕ) := if mo<5 then 160 else 1500

theorem low_uniform {n j mo par : ℕ} {S : Finset ℕ} (hp : 1 ≤ j)
    (dv : ∀ q∈S, q∣n) (span : ∀ q1∈S, ∀ q2∈S, q1≤q2 → q2-q1 ≤ 10^j-1)
    (filt : SliceModeOk n S mo par) :
    (∑ q∈S, (lowProduct j (n/q))^2) ≤ (weight mo)^j := by
  have cover : ∀ k ∈ List.range' 0 (j+1-0), k≤j := by
    intro k hk; simp only [List.mem_range'_1] at hk; omega
  by_cases t : mo<5
  · have mode : SliceModeOk n S 4 0 := by
      interval_cases mo
      · refine ⟨0,le_rfl,fun q h => ?_⟩
        have u : Nat.Coprime (n/q) 10 := filt q h
        have v : ¬2∣n/q ∧ ¬5∣n/q := by
          rw [show 10=2*5 by decide,Nat.coprime_mul_iff_right,@Nat.coprime_comm (n/q) 2,
            @Nat.coprime_comm (n/q) 5,Nat.prime_two.coprime_iff_not_dvd,
            (by decide : Nat.Prime 5).coprime_iff_not_dvd] at u
          exact u
        exact ⟨one_dvd _,v⟩
      · exact ⟨1,by decide,filt⟩
      · exact ⟨2,by decide,filt⟩
      · exact ⟨3,by decide,filt⟩
      · obtain ⟨k,_,f⟩ := filt; exact ⟨k,Nat.zero_le _,f⟩
    apply le_trans (slice_low_squares_le (mode:=4) (W:=j) le_rfl le_rfl (Nat.ble_eq.mpr hp) dv
      (fun q _ => one_dvd q) span mode)
    rw [weight,if_pos t]
    change mode45Max 2 1 j (10^j-1) (List.range' 0 (j+1-0)) ≤ _
    exact max_suffix_bound (p:=2) (M:=165) (Or.inl ⟨rfl,rfl⟩) _ cover
  · have mode : SliceModeOk n S 5 0 := by
      obtain ⟨v,rfl⟩ : ∃ v, mo=v+5 := ⟨mo-5,by omega⟩
      obtain ⟨k,_,f⟩ := filt; exact ⟨k,Nat.zero_le _,f⟩
    apply le_trans (slice_low_squares_le (mode:=5) (W:=j) le_rfl le_rfl (Nat.ble_eq.mpr hp) dv
      (fun q _ => one_dvd q) span mode)
    rw [weight,if_neg t]
    change mode45Max 5 1 j (10^j-1) (List.range' 0 (j+1-0)) ≤ _
    exact max_suffix_bound (p:=5) (M:=97) (Or.inr ⟨rfl,rfl⟩) _ cover

end
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2100000 in
section

theorem exact_digits {j x : ℕ} (lo : 10^j ≤ x) (hi : x < 10^(j+1)) :
    digitProd x = lowProduct (j+1) x := by
  induction j generalizing x with
  | zero =>
    norm_num at lo hi
    rw [digit_step lo,Nat.div_eq_of_lt hi,lowProduct]
    simp [digitProd,lowProduct]
  | succ j ih =>
    rw [pow_succ] at lo hi
    rw [digit_step (by have : 0 < (10:ℕ)^j := (by positivity); omega),lowProduct,
      ih (x:=x/10) (by omega) (by omega)]

variable {K n j : ℕ} {B : Finset ℕ}

/-- In a fixed length range there is at most one cofactor per leading
block. This is a consequence of the reciprocal map, with no estimate on
the cardinality of the complete divisor set. -/
theorem high_uniform (long : 3*j ≤ K) (pos : 1 ≤ j) (np : 0<n) (limit : n < 10^K)
    (dv : ∀ q∈B, q∣n)
    (band : ∀ q∈B, 10^(K-j) ≤ n/q ∧ n/q < 10^(K-j+1)) :
    (∑ q∈B, (digitProd (n/q/10^(K-2*j)))^2) ≤ 285^(j+1) := by
  let F := fun q => n/q/10^(K-2*j)
  have fp (q : ℕ) (h : q∈B) : 10^j ≤ F q ∧ F q < 10^(j+1) := by
    unfold F
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
      ←pow_add,←pow_add,show j+(K-2*j)=K-j by omega,show j+1+(K-2*j)=K-j+1 by omega]
    exact band q h
  have rev {q r : ℕ} (hq : q∈B) (hr : r∈B) (eq : F q=F r) (le : q≤r) : r≤q := by
    let v:=F q
    have lo : 10^j ≤ v := (fp _ hq).1
    have pw : 0 < (10:ℕ)^j := by positivity
    have vp : 1 ≤ v := by omega
    have ej : K-(2*j-1)-1=K-2*j := by omega
    have dist := q_span_seg (a:=0) (j:=2*j-1) (h:=K) (by omega) vp le_rfl
      (by simpa using limit : n < (0+1)*10^K) (dv q hq) (dv r hr)
      (Nat.pos_of_dvd_of_pos (dv _ hq) np) (Nat.pos_of_dvd_of_pos (dv _ hr) np)
      (by rw [ej]) (by rw [ej]; exact eq.le) le
    have sz : 10^(2*j) ≤ v*(v+1) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul lo (by omega)
    rw [show 2*j-1+1 = 2*j by omega,show v+1-v=1 by omega,Nat.one_mul,Nat.mul_one,
      Nat.div_eq_of_lt (by have : 0 < (10:ℕ)^(2*j) := (by positivity); omega)] at dist
    omega
  have inj : Set.InjOn F B := fun _ ha _ hb e =>
    (le_total _ _).elim (fun h => Nat.le_antisymm h (rev ha hb e h))
      (fun h => Nat.le_antisymm (rev hb ha e.symm h) h)
  calc
    _ = ∑ q∈B, (lowProduct (j+1) (F q))^2 :=
      sum_congr rfl fun q h => congrArg (fun v : ℕ => v^2) (exact_digits (fp q h).1 (fp q h).2)
    _ = ∑ z ∈ B.image F, (lowProduct (j+1) z)^2 := (sum_image (f:=fun z => (lowProduct (j+1) z)^2) inj).symm
    _ ≤ ∑ z ∈ range (10^(j+1)), (lowProduct (j+1) z)^2 := by
      refine sum_le_sum_of_subset ?_
      intro z hz
      obtain ⟨q,mem,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (fp q mem).2
    _ = _ := all_low_squares _

end
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2000000 in
section

/-- At distance j = 12+t from the leading place use a budget decaying
by a factor of 3/5 at each step. Even when the two blocks overlap the
fifth-power divisor estimate meets this budget. -/
theorem terminal_rate (t mo : ℕ) :
    6884*10^(3*(12+t)-1)*(81000*5^t*9)^5 ≤ (baseRate mo*3^t*9^(12+t))^5 := by
  induction t with
  | zero => unfold baseRate; split <;> decide +kernel
  | succ t ih =>
    rw [show 3*(12+(t+1))-1=3*(12+t)-1+3 by omega,show 12+(t+1)=12+t+1 by omega,
      pow_add 10,pow_succ 5,pow_succ 3,pow_succ 9]
    exact le_trans (by ring : _ = 6884*10^(3*(12+t)-1)*(81000*5^t*9)^5*(1000*5^5)).le
      ((Nat.mul_le_mul ih (by decide : 1000*5^5 ≤ (3*9)^5)).trans_eq (by ring))

theorem slice_rate (t mo : ℕ) :
    (81000*5^(t+1))^2*(285^(12+t+1)*(weight mo)^(12+t)) ≤
      (2*baseRate mo*3^t*9^(3*(12+t)))^2 := by
  induction t with
  | zero => unfold baseRate weight; split <;> decide +kernel
  | succ t ih =>
    have transition : 5^2*285*weight mo ≤ (3*9^3)^2 := by unfold weight; split <;> decide
    rw [show 3*(12+(t+1))=3*(12+t)+3 by omega,show 12+(t+1)=12+t+1 by omega,
      pow_succ 5 (t+1),pow_succ 285 (12+t+1),pow_succ (weight mo) (12+t),
      pow_succ 3,pow_add 9]
    exact le_trans (by ring : _ = (81000*5^(t+1))^2*(285^(12+t+1)*(weight mo)^(12+t))*
      (5^2*285*weight mo)).le ((Nat.mul_le_mul ih transition).trans_eq (by ring))

theorem short_count {n K a b g mo par t : ℕ} {S : Finset ℕ}
    (L : Layer n K a b g mo par S) (small : K < 3*(12+t)) :
    81000*5^t*smallSum n K (12+t) 10 S ≤ baseRate mo*3^t*9^K := by
  apply count_scaled L le_rfl (by decide)
  have sz : n ≤ 10^(3*(12+t)-1) :=
    L.kh.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : 1*S.card^5 ≤ 6884*n :=
    (Nat.mul_le_mul_right _ L.bp).trans L.card.2
  exact cardinalScale (by decide) le_rfl hc sz
    (by rw [Nat.one_mul]; exact terminal_rate t mo)

end
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 3000000 in
section

def strip (n K j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => 10^K ≤ n/q*10^j ∧ n/q*10^j < 10*10^K

variable {n K j t a b g mo par : ℕ} {S : Finset ℕ}

theorem one_length (L : Layer n K a b g mo par S)
    (len : j=12+t) (space : 3*j ≤ K) :
    81000*5^(t+1)*(∑ q∈strip n K j S, digitProd (n/q)) ≤ 2*baseRate mo*3^t*9^K := by
  let B := strip n K j S
  have de : (10:ℕ)^K=10^(K-j)*10^j := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have band (q : ℕ) (hq : q∈B) : 10^(K-j) ≤ n/q ∧ n/q < 10^(K-j+1) := by
    obtain ⟨_,lo,hi⟩ := mem_filter.mp hq
    rw [de] at lo hi
    rw [←Nat.mul_assoc,←pow_succ'] at hi
    exact ⟨Nat.le_of_mul_le_mul_right lo (by positivity),Nat.lt_of_mul_lt_mul_right hi⟩
  have sub : B⊆S := filter_subset ..
  have dvd : ∀ q∈B, q∣n := fun q h => L.dvd q (sub h)
  have span (q : ℕ) (_hq : q∈B) (r : ℕ) (hr : r∈B) (_h : q≤r) : r-q ≤ 10^j-1 := by
    have sm := (Nat.mul_le_mul_left r (band r hr).1)
    rw [Nat.mul_div_cancel' (dvd r hr)] at sm
    have tight := sm.trans_lt L.kh
    rw [de,Nat.mul_comm (10^(K-j))] at tight
    have := Nat.lt_of_mul_lt_mul_right tight
    omega
  have filt : SliceModeOk n B mo par := by
    have F := L.filt
    match mo with
    | 0|1|2|3 => exact fun q h => F q (sub h)
    | 4|_+5 => obtain ⟨k,h,v⟩ := F; exact ⟨k,h,fun q w => v q (sub w)⟩
  have H := high_uniform space (by omega) L.np L.kh dvd band
  have U := low_uniform (by omega : 1≤j) dvd span filt
  let A := fun q => digitProd (n/q/10^(K-2*j))
  let C := fun q => lowProduct j (n/q)
  have bound : 81000*5^(t+1)*(∑ q∈B,A q*C q) ≤ 2*baseRate mo*3^t*9^(3*j) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ ((sum_mul_sq_le_sq_mul_sq B A C).trans
      (Nat.mul_le_mul H U))).trans ?_
    rw [len]
    exact slice_rate t mo
  have step (q : ℕ) (hq : q∈B) : digitProd (n/q) ≤ 9^(K-3*j)*(A q*C q) := by
    have long : 10^j ≤ n/q+1 := (Nat.pow_le_pow_right (by decide) (by omega : j≤K-j)).trans
      ((band _ hq).1.trans (Nat.le_succ _))
    have h := prefix_low_bound (n/q) (K-2*j) j (by omega) long
    rw [show K-2*j-j=K-3*j by omega] at h
    exact h.trans_eq (by unfold A C; ring)
  have upper := sum_le_sum step
  rw [←mul_sum] at upper
  refine (Nat.mul_le_mul_left _ upper).trans ?_
  rw [←Nat.mul_assoc,Nat.mul_comm (81000*5^(t+1)),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ bound).trans_eq (by
    rw [←Nat.mul_assoc,Nat.mul_comm (9^(K-3*j)),Nat.mul_assoc,←pow_add,Nat.sub_add_cancel space])

theorem tail_parts (n K j : ℕ) (S : Finset ℕ) :
    smallSum n K j 10 S = smallSum n K (j+1) 10 S + ∑ q∈strip n K j S,digitProd (n/q) := by
  simp only [smallSum,strip,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun q h => ?_
  rw [pow_succ,←Nat.mul_assoc]
  split_ifs <;> omega

theorem unlimited (L : Layer n K a b g mo par S) :
    boundOK n K 12 10 (baseRate mo) S := by
  suffices each : ∀ f t : ℕ, K < 3*(12+t+f) →
      81000*5^t*smallSum n K (12+t) 10 S ≤ baseRate mo*3^t*9^K by
    simpa only [boundOK,pow_zero,mul_one,add_zero] using each K 0 (by omega)
  intro f
  induction f with
  | zero => intro t h; exact short_count L h
  | succ f ih =>
    intro t rem
    by_cases short : K < 3*(12+t)
    · exact short_count L short
    have layer := one_length (t:=t) L rfl (le_of_not_gt short)
    have rest := ih (t+1) (by omega)
    rw [show 12+(t+1)=12+t+1 by omega,pow_succ 3] at rest
    rw [pow_succ 5] at rest layer
    rw [tail_parts,Nat.mul_add]
    linarith only [layer,rest]
end
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 1800000 in
section

def rateAt (tab j z : ℕ) : ℕ :=
  tab / 2^(20*((11-j)*9+z-1)) % 1048576

/-- Each cell gives the next digit cutoff, the length at which the
square-sum estimate takes over, and its decimal partitions. -/
def bandsOK (a b g mo par tab : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, i, code =>
    let j:=11-i/9
    let z:=i%9+1
    let size:=2^(13*(code/64%16))
    bandCheck a b g mo par j z (rateAt tab j z) (rateAt tab j (z+1))
      (code%32+1) (code/32%2) (code/1024%size) &&
    bandsOK a b g mo par tab t (i+1) (code/1024/size)

def profileOK (a b g mo par tab code : ℕ) : Bool :=
  Nat.beq (baseRate mo) (rateAt tab 11 1) && bandsOK a b g mo par tab 90 0 code

variable {n K a b g mo par j z tab code : ℕ} {S : Finset ℕ}

theorem bands_read {f i p : ℕ} (ok : bandsOK a b g mo par tab f i code = true)
    (l : i ≤ p) (r : p < i+f) :
    ∃ req w pk, bandCheck a b g mo par (11-p/9) (p%9+1)
      (rateAt tab (11-p/9) (p%9+1)) (rateAt tab (11-p/9) (p%9+1+1)) req w pk = true := by
  induction f generalizing i code with
  | zero => omega
  | succ f ih =>
    simp only [bandsOK,Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le l with rfl | lt
    · exact ⟨_,_,_,ok.1⟩
    · exact ih ok.2 (by omega) (by omega)

theorem profile_cell (L : Layer n K a b g mo par S)
    (ok : profileOK a b g mo par tab code = true)
    (hj : 2 ≤ j) (hj6 : j ≤ 11) (hz : 1 ≤ z) (hz10 : z ≤ 10) :
    boundOK n K j z (rateAt tab j z) S := by
  simp only [profileOK,Bool.and_eq_true] at ok
  suffices all : ∀ t j z : ℕ, 2 ≤ j → j ≤ 11 → 1 ≤ z → z ≤ 10 →
      (11-j)*10+z ≤ t → boundOK n K j z (rateAt tab j z) S from
    all 100 j z hj hj6 hz hz10 (by omega)
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro u x hu h6 hx h10 ht
    rcases eq_or_lt_of_le hx with h|h
    · subst x
      rcases eq_or_lt_of_le h6 with e|e
      · subst u
        rw [←Nat.beq_eq.mp ok.1]
        exact decade_start (unlimited L)
      · have hnew := ih (u+1) 10 (by omega) (by omega) (by decide) (by decide) (by omega)
        have eq : rateAt tab (u+1) 10 = rateAt tab u 1 := by
          unfold rateAt; rw [show (11-(u+1))*9+10-1=(11-u)*9+1-1 by omega]
        rw [eq] at hnew
        exact decade_start hnew
    · obtain ⟨y,rfl⟩ : ∃ y,x=y+1 := ⟨x-1,by omega⟩
      let p := (11-u)*9+(y-1)
      have step := bands_read (p:=p) ok.2 (by omega) (by dsimp [p]; omega)
      rw [show 11-p/9=u by dsimp [p]; omega, show p%9+1=y by dsimp [p]; omega] at step
      obtain ⟨req,w,pk,hstep⟩ := step
      exact band_sound L hu (by omega) (by omega)
        (ih u y hu h6 (by omega) (by omega) (by omega)) hstep

theorem rate_cut {r : ℕ} (L : Layer n K a b g mo par S)
    (ok : profileOK a b g mo par tab code = true)
    (hj : 2 ≤ j) (hj6 : j ≤ 11) (hz : 1 ≤ z) (hz10 : z ≤ 10)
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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

theorem row_layer (hk : 5 ≤ K) (hk' : n < 10^K) (hn : 0 < n)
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
end LongRecords

namespace LongRecords
set_option maxHeartbeats 12000000 in
section

structure Verified (P : Prop) : Type where
  ok : P

def costs (s g y : ℕ) : ℕ := match s,g,y with
  | 1,1,2 => 0x12c950fe5c0d5460b15309282078d406449054e00491103f6e03a4303573030db02c9502882024390205a01cb6019e801868016e601562013c70120b0103c00eb800cc800b3f00a6e009a0008da0083800788006d30062300560004c50047200421003d2003910034c00305002be002700023300212001f2001d3001ba0019e001820016a001500013f001350012c00122001170010e00106000fe000f5000ef000eb000e7000e3000df000db000d8000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 1,1,4 => 0x14cfb11ec20f5ac0d1b90b2e80993a084af073d20652905999053b104dff0484b041de03bda035d60305a02a7f025880232c0209e01e0101b520190c016b1013d10118600f9400ea700da600c9f00b9100a730096e0084d00766006a300645005e0005780050e0049d0041c003aa0034d00300002da002b2002880025e002320020d001df001ba0019b0018c0017c0016b0015f001500014100133001270011e00118001120010d0010800103000fe000f8000f2000ea000e7000e4000e1000de000da000d6000d1000cb000c4000c1000be000bb000b8000b5000b1000ac000a7000a0
  | 1,1,5 => 0x15d8012f47106310e23e0c36d0a9bf094b3082fd074540675a060f205a6e052ef04c23045bb03f7703933031ec02c37029570267002355020bd01e3b01ad5017770149e01261011410101c00ee400da900c4c00af6009a400885007a400732006bf00645005c900540004b900433003c1003680033b0030e002de002ad002840024e00219001ec001c8001b6001a30019000180001700015b0014c0013f001330012d00127001210011b001160010f0010800101000f8000f5000f1000ed000e9000e5000df000d9000d2000ca000c7000c4000c1000bd000b9000b4000af000a8000a0
  | 1,1,7 => 0x1788714a4e121380fd450de740c4470adcc09a910874c0780e070b9068280603b0588a0510d0497e0417503b18035350317602dde02ad7027d5023c401fdb01cb60196701656014dc01374011fe010d000f3800db000be200a9600963008cd00840007ad0070700666005cc00516004940041b003e0003a90036f00334002f5002b8002720023f0020f001f7001e1001ce001bb001a20018f0017a0016b0015d001560014f00148001410013900131001290011f001130010f0010b0010600101000fa000f4000ec000e3000d8000d4000d0000cc000c7000c2000bc000b5000ac000a0
  | 1,1,9 => 0x1956f1673613e2011a2d0fb2c0e01b0c87e0b28009cd908b1d0817a0786b06f72065bb05d390548604abe0424203b6903806034900310d02d0e02883023b301fde01bb3019060176e015c301464012d30110b00f2800da800c0600a8d009ed0094600886007e80073500677005ca00526004920045300411003c60038800342002f7002bb0027b0025100238002230020d001f5001d9001c4001ab00196001850017e001750016d001650015d001540014a0013d0012e00129001230011d001160010e00106000fc000f1000e4000e0000db000d6000d0000ca000c3000ba000af000a0
  | 1,1,10 => 0x1a4e3176aa14d94129a110a5b0ee410d67c0c07e0a96e095f708c54082b40792e0702d066f605d2705224048d90415103d8c039e90362f0314e02c8b026e00229101dce01adc0191a017810160b01422012440100c00e5b00c7e00b4700a97009db0094800888007cc006ed0064200587004ee004a90045f00425003d90038e00336002f3002a90027a002630024d0023600217001f9001e1001c6001af0019c001930018c001830017900170001660015b0014d0013d00137001310012b001230011b0011100107000fb000ec000e7000e2000dc000d6000cf000c7000bd000b0000a0
  | 2,1,2 => 0x11b280f05d0ca530a90a08c83074bd061b8053740488603dd80390f0349a0305902c640270f0220501df701a25017c9015e10142f012b30112400f9200e6400cfe00b3e00a1b0095600892007da00741006a80060a0057f004d00045000402003b50036c0032f002f2002b30027a0023400207001e8001c9001b30019b0018200169001530013e0012f001260011d001140010d00106000fe000f7000f0000ea000e6000e3000e0000dd000da000d7000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 2,1,4 => 0x14132116670f05d0cf140b28d09ac7087c207826065ad0593e053c704c52044db03d4d0361c0307002ab6025a90214601ef001cdc01a7f0183201627013f70115500f6100da800cca00bfa00b1400a2b0092600849007410067d005d00057900527004cc0047000409003b20034a002fd002b80029500275002510022c00204001e1001b8001990017d0016f00162001570014c0013e00130001230011a001110010d001090010500101000fc000f7000f2000ec000e5000e2000df000dc000d9000d5000d1000cc000c7000c1000bf000bd000ba000b7000b4000b0000ac000a7000a0
  | 2,1,5 => 0x15187126bc100b20df690c2e20ab1c097a00873b07409066c705e64055dc04d0b044c103e02036610308202b220268d024370218c01f8001d2701ae0017c301496012210101300f2900e2600d1a00bfe00b17009df008a0007aa006db0067f00619005b000540004c000445003c80036700316002f2002c90029f002720024d0021c001ea001c3001a20019400183001770016700158001490013a0012e001230011f0011a00115001100010b00105000ff000f8000f0000ed000ea000e7000e3000df000da000d5000cf000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 2,1,7 => 0x17204147391212f0ffe60e35f0cb230b65309d2508585077da06e410642e05a1e05206049310418e03a260344902eea02bf8029b4026d90241c0204e01ca0019be016ba013eb012b00117a0101900f0600d8900c1800a8d0095e00843007c80074e006c300656005bf0052d0048e00417003a8003770034700310002e4002a80026e0024100212001f1001dd001cf001bd001ab00192001810016f00160001520014c00146001400013a001320012b001230011a0010e0010a0010600101000fc000f6000f0000e9000e1000d6000d2000ce000ca000c6000c1000bb000b4000ab000a0
  | 2,1,9 => 0x185ec15b2113517113ce0f71a0de0a0c82e0ac79094330875607c01070810671005dc40543a04c030433803bd1035b20330c02fc702c97028de024970201001cbc018f40168e0152c0139801258010e200f3600d7100c2200aa600972008e700849007b20071f00676005c400541004ac00426003ef003b10037f0034500303002bc002880024c002260021600202001ee001d6001bf001ab0019600184001750016e00167001610015900151001490013f0013300125001200011a001150010f0010800100000f7000ed000e0000dc000d8000d3000ce000c8000c1000b8000ae000a0
  | 2,1,10 => 0x1938a168bf142b51216c104780ea740d4730b7a809f57092150865407b8a07219066a705d1d053c504a110419803a8d03707033930304402ba502726022c201f0601aee0182d0168b01531013e5012160105200e6a00cf300b4000a2b00987008d4008510079b006e90062a00597004ec004800043e003f8003c50037d00336002eb002b00027c002510023b0022600211001f4001df001c9001b5001a00018e0018700180001780016f001660015d001530014600137001310012b001250011d001150010c00102000f7000e9000e5000e0000da000d4000cd000c5000bb000af000a0
  | 2,2,2 => 0x1193f0eb060c1f009dfd07f2c0657e050f30418a0374402fef02acc0263b0223c01eba01b9a018c10158a012f5010c900fb600ea300d9300c9100b8900a71009350082c00753006e70067f00614005890050000473003f70038f003390030f002e6002bc002840024c0021f001ee001c5001a300192001810016f00159001490013800129001180010b0010600100000fa000f3000ec000e5000df000d9000d4000d2000cf000cc000c9000c6000c3000c1000be000bb000ba000b9000b8000b6000b5000b3000b1000af000ad000ac000ab000aa000a9000a8000a6000a4000a2000a0
  | 2,2,4 => 0x12c950fe5c0d5460b15309282078d406449054e00491103f6e03a4303573030db02c9502882024390205a01cb6019e801868016e601562013c70120b0103c00eb800cc800b3f00a6e009a0008da0083800788006d30062300560004c50047200421003d2003910034c00305002be002700023300212001f2001d3001ba0019e001820016a001500013f001350012c00122001170010e00106000fe000f5000ef000eb000e7000e3000df000db000d8000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 2,2,5 => 0x1334f105160dc000b80d0993c07f8e06b0305b6004f7d0454c03fe203ae3035e70310402cf102869023e501fc701c8d01adc0192d017670157a01364011a900fd600dad00c6a00b8300aa5009f4009320085f0078b006d4005fa00554004f8004a000437003ea0039800345002fd002a500269002450022100205001e7001c6001a4001870016e001590014f00144001390012c00122001170010d00103000fb000f6000f1000ec000e8000e4000e0000dc000d7000d2000d0000ce000cc000ca000c7000c4000c1000bd000b9000b7000b5000b3000b1000af000ac000a9000a5000a0
  | 2,2,7 => 0x142851144c0eb360c7430a87208ec407a39069a805cb0051d704bef0463d0408903ba6035fc030d302c08026c0022970208001e5d01c1b019910170b01506012710106000ebf00ded00d1600c3300b3300a2d0091300810006e600642005d40057f00526004c10045a003ea003830030b002ca0029f0027d002580023000207001e8001bf0019e0018400177001690015a0014e0014000133001270011b001120010c0010700102000fe000f9000f4000ef000ea000e3000e0000dd000da000d7000d3000cf000ca000c5000bf000bd000bb000b8000b5000b2000af000ab000a6000a0
  | 2,2,9 => 0x152aa124710fb5b0d7680b89709ee9089f8078420699905dfb057930510f04b5b044ee03eea03870032b502c650276e024f90226601f7901cb001a61017b7014b3012390104700f5100e4e00d2800c0c00ad8009cd0089d007a4006e10068000619005a500535004bc0044e003d7003750032800301002d8002aa0027e0024e00225001f5001ce001af0019f0018e0017b0016d0015e0014d0013f0013200128001220011c00116001110010c00106000ff000f8000f0000ed000ea000e6000e2000de000d9000d4000ce000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 2,2,10 => 0x15d8012f47106310e23e0c36d0a9bf094b3082fd074540675a060f205a6e052ef04c23045bb03f7703933031ec02c37029570267002355020bd01e3b01ad5017770149e01261011410101c00ee400da900c4c00af6009a400885007a400732006bf00645005c900540004b900433003c1003680033b0030e002de002ad002840024e00219001ec001c8001b6001a30019000180001700015b0014c0013f001330012d00127001210011b001160010f0010800101000f8000f5000f1000ed000e9000e5000df000d9000d2000ca000c7000c4000c1000bd000b9000b4000af000a8000a0
  | 4,1,2 => 0x1673a12ffb0fee00d3e80af1309062077d4065690574c04bc80431903b61034a002d89026b70219901dc0019df016e9015190137d011e70100600e3300ca700b2c009ca008aa0081500781006de00656005c800531004b100428003b50037a0034000301002cb002940025900227001f0001ce001b7001a5001930017d0016700155001400012f0012100119001120010c00106000ff000f8000f1000eb000e6000e3000e1000de000db000d8000d5000d2000ce000ca000c8000c6000c4000c2000c0000be000bb000b8000b5000b3000b1000af000ad000ab000a9000a7000a4000a0
  | 4,1,4 => 0x1815014a11118f60edfe0c9290aa78091ea07cbf06b3905fb30551104b9d0421003a63033fd02e9b028ca02417020af01ddd01b190190a016cd0148d0125d0103d00e5600cad00be200b1c00a40009620086d0079c006c60060c0056600517004c9004720041a003ba0036800314002cb00288002690024a0022800205001e7001c6001a4001870016c0015f00153001490013e00132001280011d001140010c001080010400100000fc000f8000f3000ee000e8000e1000df000dc000d9000d6000d2000ce000ca000c5000bf000bd000bb000b8000b5000b2000af000ab000a6000a0
  | 4,1,5 => 0x190ae1596f128540fd5c0d8870b9d609ff4088fc071f50666205bc0052b6049c10421403bae0347102d98027d002445021a001f5301cf001a56017c30155e012a40105900e7600d9700c9b00ba900a9a009c0008d0007be006d80061b005c30056100502004960043f003e1003750031b002d1002af00287002610023600213001ee001cc001a800192001840017a0016e0015f0015000143001360012b001210011d00119001140010f0010a00104000fe000f7000ef000ec000e9000e6000e2000de000d9000d4000ce000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 4,1,7 => 0x1a5e316ea413d89112910edbc0ce4b0b212097c9080c20742906b660612a05835050880482703ff8036f302fd602b3d02860025600225101f3b01c5c01937016a3013ca0117b0105a00f3300dea00ce400bbd00a880096a0084d00766006f400680005fe0059600522004a900422003b20035700329002fb002c70029e002700024000217001ea001ce001c1001b3001a2001910018100172001640015600149001440013e00138001320012b001240011d00114001090010500101000fc000f8000f2000ec000e5000dd000d3000cf000cc000c8000c4000bf000ba000b3000ab000a0
  | 4,1,9 => 0x1b962182231510812610101010df6b0c0cb0a68208f7b0817a075f606bba062c5059f305061046df03f6e0375b031db02e6102ad702743023ef0207b01cad019a101604013ec0129c011240100200eb100d5b00bdf00aad009450084e007ca00736006c10063d005b700521004a80041a003c700392003580032a002f6002c100285002550022900208001f8001e5001d2001bd001ac0019b0018d0017b0016c00166001600015a001520014a00142001390012e001200011c00117001120010c00105000fe000f5000eb000de000da000d6000d1000cc000c6000bf000b7000ad000a0
  | 4,1,10 => 0x1cd6a1962b1651013a181145d0f2c70d4270b19c09a8a08b1007f8c0755006c5b061800575504c110435303ac5034d2030f602d2b02970025e70221501e8501b02017bb01567013e70129b011660100100e8d00cdf00b7f009f1009070086b007c80074e006c20063000588004fe0046100405003c800394003640032d002f4002b900281002520022e0021900204001f0001da001c8001b4001a400192001820017b001740016d001650015d001540014a0013e0012f00129001230011d001160010f00107000fe000f3000e6000e2000dd000d8000d2000cc000c4000bb000af000a0
  | 4,2,2 => 0x1059f0dad40b4ca09381076fa05f3404c2f03deb0346802d9e028dc024a2020ef01daf01acb0182801498011e40106a00f1b00de800cdb00b9500a850097b0086600773006aa00644005e100581004fb0047900411003a600347002f8002d0002a8002810024c00218001ef001c40019d0017e0016e0015e0014e0013e0012f0011f0011200106000fd000f8000f2000ec000e6000e1000dc000d7000d2000ce000cc000ca000c7000c4000c2000c0000be000bc000b9000b8000b7000b6000b5000b4000b2000b0000ae000ac000ab000aa000a9000a8000a7000a6000a4000a2000a0
  | 4,2,4 => 0x11b280f05d0ca530a90a08c83074bd061b8053740488603dd80390f0349a0305902c640270f0220501df701a25017c9015e10142f012b30112400f9200e6400cfe00b3e00a1b0095600892007da00741006a80060a0057f004d00045000402003b50036c0032f002f2002b30027a0023400207001e8001c9001b30019b0018200169001530013e0012f001260011d001140010d00106000fe000f7000f0000ea000e6000e3000e0000dd000da000d7000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 4,2,5 => 0x123e50f91a0d3100b1c70954007d7a06a7505bfb050fa045290402503b85036e80309d02b48025870214601d5c01a730188a016d80151d01373011a60100300e5000c4100b2300a4700975008cd0082800777006ae0060300534004b50045f0040c003c6003850033f002f0002ac0025b0022e0020c001f3001d9001bf001a3001890016d0015500143001390012f001240011c0011300108000ff000f8000f1000ed000ea000e7000e3000e0000dc000d8000d4000cf000cd000cb000c9000c7000c5000c2000bf000bb000b7000b5000b3000b1000af000ad000aa000a7000a4000a0
  | 4,2,7 => 0x137d210d070e6fd0c5b40a92d0916707e6206f0b05e11051d204c5b0471503fbe039580326f02d070274e0229801ebc01ccd01ab9018c20169a014a4012c00104f00e7300cf000c2e00b6200a9c009c8008dc007fb00705006280059000537004e60049800444003e60037c0031b002c80028c0026e0024e0022e0020d001e7001c9001a2001850016d0016100154001470013d00130001240011800110001080010400100000fc000f8000f3000ef000ea000e5000df000dd000db000d8000d5000d1000ce000ca000c5000bf000bd000bb000b8000b5000b2000af000ab000a6000a0
  | 4,2,9 => 0x148c911dfe0f7f40d6ab0ba240a25e08efb07e9606b6405ea1058b20504f048d80414a039af0337c02db10281d023660211001ec701c4301a5101828015a0012cd0109f00ec600dde00cfb00c0400b0e009ea008ec007d0006f50063c005e00058700525004c400451003ed0037d00327002de002ba002960026f0024800223001fb001ce001ac0018f0018100172001670015a0014c0013f00131001260011d0011900114001100010c0010700101000fc000f6000ee000eb000e8000e5000e1000dd000d8000d3000cd000c6000c3000c0000bd000ba000b6000b2000ad000a7000a0
  | 4,2,10 => 0x15187126bc100b20df690c2e20ab1c097a00873b07409066c705e64055dc04d0b044c103e02036610308202b220268d024370218c01f8001d2701ae0017c301496012210101300f2900e2600d1a00bfe00b17009df008a0007aa006db0067f00619005b000540004c000445003c80036700316002f2002c90029f002720024d0021c001ea001c3001a20019400183001770016700158001490013a0012e001230011f0011a00115001100010b00105000ff000f8000f0000ed000ea000e7000e3000df000da000d5000cf000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 4,4,2 => 0x10f910e1580b8420944f0757e05bd004745037dc02d96027ae0228b01dfa019fb0168e013b30114b00f2800d0300b9000ad900a1f0094900887007d00071d00669005b300522004ce0047a0043a003ef003a600344002f5002a3002620024100220001ff001e2001c50019e00182001610014b00140001350012b0011f001160010a000ff000f5000ec000e8000e4000e0000db000d7000d2000cd000c9000c5000c3000c1000bf000bd000bb000b9000b7000b5000b3000b2000b1000b0000af000ae000ad000ac000ab000a9000a8000a7000a6000a5000a4000a3000a2000a1000a0
  | 4,4,4 => 0x1193f0eb060c1f009dfd07f2c0657e050f30418a0374402fef02acc0263b0223c01eba01b9a018c10158a012f5010c900fb600ea300d9300c9100b8900a71009350082c00753006e70067f00614005890050000473003f70038f003390030f002e6002bc002840024c0021f001ee001c5001a300192001810016f00159001490013800129001180010b0010600100000fa000f3000ec000e5000df000d9000d4000d2000cf000cc000c9000c6000c3000c1000be000bb000ba000b9000b8000b6000b5000b3000b1000af000ad000ac000ab000aa000a9000a8000a6000a4000a2000a0
  | 4,4,5 => 0x11cf70eebe0c5a80a1b5082e406936054ab0454203abc0336702e44029b30259b021db01e9301b510181a015600130e011d9010b500f8a00e6700d3b00bed00a91009630085d007e700774006d1006350059400510004860040f003a80037a0034c0030b002cd0028d0025800222001f3001c9001b6001a30018900175001620014d0013d0012a0011c001160010f0010700100000f8000f1000eb000e4000de000db000d8000d5000d2000cf000cc000c9000c6000c3000c1000bf000bd000bb000b9000b7000b5000b3000b0000af000ae000ac000ab000a9000a7000a5000a3000a0
  | 4,4,7 => 0x126b30f87a0cf640ab7108ca0072f205e6704efe043c003b8d0366a031bc02d5d0296d0255a0211101d7501a46017a401647014f001390012260108b00ed600d6f00bb600a68009d70091d00862007a70070500659005a5004f8004740043b003f1003a70035900319002d40028d0024800214001fd001e0001c3001ac00192001770016000147001370012e001250011c001120010900101000fa000f1000eb000e7000e3000df000db000d7000d4000d0000cc000c8000c6000c4000c2000c0000be000bc000b9000b6000b3000b2000b0000ae000ac000aa000a8000a6000a3000a0
  | 4,4,9 => 0x12e8f100560d7400b34d0947c07ace06643056da04b0b0416803c25037260328e02e4802a35025ec021c801dfd01b1c01989017f70165501493012ac010dc00f3e00d3900bbd00ae200a0e0093100881007c1007020066000595004f40049d00449003f2003ad0036200317002d600286002470022500204001e6001ca001ab0018d001730015c0014a00140001360012b0011f001150010c00103000f9000f3000ee000ea000e6000e2000de000db000d7000d3000ce000cc000ca000c8000c6000c4000c1000be000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 4,4,10 => 0x1334f105160dc000b80d0993c07f8e06b0305b6004f7d0454c03fe203ae3035e70310402cf102869023e501fc701c8d01adc0192d017670157a01364011a900fd600dad00c6a00b8300aa5009f4009320085f0078b006d4005fa00554004f8004a000437003ea0039800345002fd002a500269002450022100205001e7001c6001a4001870016e001590014f00144001390012c00122001170010d00103000fb000f6000f1000ec000e8000e4000e0000dc000d7000d2000d0000ce000cc000ca000c7000c4000c1000bd000b9000b7000b5000b3000b1000af000ac000a9000a5000a0
  | 8,1,2 => 0x1d40518c0014bfc113f80e3f50bbf209bf0083ee06d4c05e49052f8048e80401a036dc02df7026da01f4e01a9501841015940137b011a500fb800dfc00c7b00af40097e00897007f600759006c20060f00560004b80044b003c50036b00337002ff002d5002a20026e002360020c001d7001b6001a400192001810016c00157001460013500124001160010e0010900103000fd000f7000f2000ec000e7000e2000df000dd000db000d8000d5000d2000cf000cc000c8000c6000c4000c2000c0000be000bc000ba000b7000b4000b2000b0000ae000ac000aa000a8000a6000a3000a0
  | 8,1,4 => 0x1fe341b62f1762b13e2710e240e6210c61f0a42c087f70789706aba05e68051f50474903c650325502b400254a0217601e9201c00019670172c014ff012700104800dfb00c9e00b9900a9a009990089e007ac006f70062800577004f0004a7004600040c003bb0035e00318002c6002800024b0022e00211001f0001d0001b80019c0018400168001580014d001440013b0013100129001210011a00111001090010500102000fe000fa000f6000f1000ec000e7000e0000de000db000d8000d5000d2000ce000ca000c5000bf000bd000bb000b8000b5000b2000af000ab000a6000a0
  | 8,1,5 => 0x221c71d9c2199be161ba131b7109b40dc700b2db094d608471076940685a05be704ff9043660379a03057029e8025a2022be01fc701d2e01aaa017db014df0124b00fb800e1e00cf900bd700aba009a2008de0080b0070a006380059600542004e30048900421003d7003840031f002cc0028c0026b002460022200206001e8001c7001aa00189001760016c00162001580014d001440013900130001260011d0011900115001110010d0010800103000fd000f7000ef000ec000e9000e6000e2000de000d9000d4000ce000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 8,1,7 => 0x245681fd631bd5f1855b1555811cc30ef7f0c5ea0a7e50953f0853e07704067c5058ae04a9f04094037d7030f702b3d027e7024eb021f601e9701b0401826014cb011c30102e00ed400d7f00c8000b9300a90009740088200775006a50063a005cc00550004f50048f00420003c10035700304002d9002ad0028c002680024000213001ed001cf001b5001a80019b0018e0017f0017100163001580014d001400013b00136001310012c001260012000119001100010500101000fd000f9000f5000ef000e9000e2000da000d1000ce000cb000c7000c3000be000b9000b3000ab000a0
  | 8,1,9 => 0x27846230411f03d1b8391745313bbe1044d0d44a0b6450a65d0965c084ef0735406353054d504aac04107038ae0314702de502a79026cd022e601e7c01ad0017060141b0120f0108800f9600e9700d8000c4300ad7009b10085a00791007130068500622005b400539004ab00437003b0003610032f0030a002e2002b6002850025c0022d00209001ea001db001cc001bc001ae0019e0018e0018000173001650015f00159001530014c001450013d00134001290011c00118001130010e0010800102000fb000f2000e9000dd000d9000d5000d0000cb000c5000bf000b7000ad000a0
  | 8,1,10 => 0x27e39236341f6301be2c17a46141b110a400da3d0bc2a0abc5099e008873076d8065f9059b804e2a0442703b4f033af02ff402c4a0283b023d501fbf01b8101783014fe012e2011da010d700fb500e7b00d2000ba900a63008ed00819007840071e006b000634005ae0050d0048d003fa003a60036c0034400318002e8002b300284002520022d0020c001fc001ec001da001c9001b8001a5001970018900179001730016d001660015e001560014d001430013700129001230011e00119001120010b00103000fa000f0000e3000df000da000d5000cf000c9000c2000b9000ae000a0
  | 8,2,2 => 0x14e74117350e61a0bb220964d0779c05f0e04ca30405c037990317502c00027390216f01c9c017e20140b0117a00fc100e7900d5500c5600b21009fe008bd007c2006ce00624005b60054a004df0047a0040c003b10034b002f4002b10028a002640024000218001f4001d0001a70018400169001590014a0013b0012d001200011100105000f9000f1000ec000e7000e2000de000da000d6000d2000ce000ca000c8000c6000c4000c2000c0000be000bc000ba000b8000b7000b6000b5000b4000b3000b2000b0000ae000ac000ab000aa000a9000a8000a7000a6000a4000a2000a0
  | 8,2,4 => 0x1673a12ffb0fee00d3e80af1309062077d4065690574c04bc80431903b61034a002d89026b70219901dc0019df016e9015190137d011e70100600e3300ca700b2c009ca008aa0081500781006de00656005c800531004b100428003b50037a0034000301002cb002940025900227001f0001ce001b7001a5001930017d0016700155001400012f0012100119001120010c00106000ff000f8000f1000eb000e6000e3000e1000de000db000d8000d5000d2000ce000ca000c8000c6000c4000c2000c0000be000bb000b8000b5000b3000b1000af000ad000ab000a9000a7000a4000a0
  | 8,2,5 => 0x16d14135d5104ba0d9c20b4ed0963c07dae06ad005b8004ffc0474d03f95037500303902a4a0252c0212301c92019000173001560013450112400f7e00dbe00c1900ad0009c50091e0089b007fc00762006ba005fe00559004a80043f003fd003b7003790033d002fc002b2002710022b00201001e7001d3001bb001a3001880017000156001420013100129001210011a001120010a00102000fa000f3000ed000ea000e7000e4000e1000de000db000d7000d3000ce000cc000ca000c8000c6000c4000c1000be000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 8,2,7 => 0x17b20143e1112c60e7ce0c2f90a44808bba077930660d05a88051d90486503ed8036a80304202b21025620214701e2801be601965016c3014c9012b10109d00e9f00ce500b7a00ad700a220096100898007b6006e50061d00570004e2004a50045e00414003c50036c00325002d6002930025b002420022500207001e7001c9001ad0018d001720015b00151001450013c00132001260011d001130010b00103000ff000fc000f8000f4000f0000ec000e7000e2000dc000da000d8000d6000d3000d0000cd000c9000c4000be000bc000ba000b8000b5000b2000af000ab000a6000a0
  | 8,2,9 => 0x18b7a1543b123200f8280d3530b4a209b7b0865006f49063be0591c04e32044cf03d22036bc030db02a8c025a10223901f6701d0701aba01856015ec013b10114400f4700d9700ccc00bf000b0600a1d0090300820007320066a005c0005700051a004be00462003f40039b0033d002ee002aa0028a00269002440021f001fe001db001b5001950017d0016f001650015a0014e0014000135001290012000117001130010f0010b0010700103000fe000f9000f3000ec000e9000e6000e3000df000db000d6000d1000cb000c4000c1000be000bb000b8000b5000b1000ac000a7000a0
  | 8,2,10 => 0x190ae1596f128540fd5c0d8870b9d609ff4088fc071f50666205bc0052b6049c10421403bae0347102d98027d002445021a001f5301cf001a56017c30155e012a40105900e7600d9700c9b00ba900a9a009c0008d0007be006d80061b005c30056100502004960043f003e1003750031b002d1002af00287002610023600213001ee001cc001a800192001840017a0016e0015f0015000143001360012b001210011d00119001140010f0010a00104000fe000f7000ef000ec000e9000e6000e2000de000d9000d4000ce000c7000c4000c1000be000bb000b7000b3000ae000a8000a0
  | 8,4,2 => 0xfcbb0d1f00abe608a9d06e16056500434b0350702b840260d0214b01d110195e016320138d0115200f5700d0200b8800a99009a6008aa007bd006fd006240057d004fd0048600443003fe003c70038300341002e6002a40025d0022100207001e9001d3001b80019d001790015f0014a001360012e001260011d0011100108000fd000f5000ed000e5000e2000de000da000d6000d2000ce000cb000c7000c4000c2000c0000be000bc000ba000b8000b6000b4000b2000b1000b0000af000ae000ad000ac000ab000aa000a9000a8000a7000a6000a5000a4000a3000a2000a1000a0
  | 8,4,4 => 0x1059f0dad40b4ca09381076fa05f3404c2f03deb0346802d9e028dc024a2020ef01daf01acb0182801498011e40106a00f1b00de800cdb00b9500a850097b0086600773006aa00644005e100581004fb0047900411003a600347002f8002d0002a8002810024c00218001ef001c40019d0017e0016e0015e0014e0013e0012f0011f0011200106000fd000f8000f2000ec000e6000e1000dc000d7000d2000ce000cc000ca000c7000c4000c2000c0000be000bc000b9000b8000b7000b6000b5000b4000b2000b0000ae000ac000ab000aa000a9000a8000a7000a6000a4000a2000a0
  | 8,4,5 => 0x10c920e1c70bbbd09a7407ded0662705322044de03b20031b002cee028b4024ea0217201e6801a360166f01399011ed0109300f6000e0000cba00b9d00a7d009950087d0079800729006be0062b00597005000049100418003aa0035000324002f9002be002840024f00223001f4001c8001a400192001800016900158001470013500126001180010d0010700100000f9000f3000ee000e8000e2000dc000d7000d4000d1000ce000cb000c9000c6000c4000c1000be000bd000bc000ba000b8000b6000b4000b2000b0000ad000ac000ab000aa000a9000a8000a6000a4000a2000a0
  | 8,4,7 => 0x116c20ebf70c5ed0a4a40881d0705705d5204f0e044a603a9f035dd0318802d7c029d70249801fd901bcd017fc015ea01488012d60115a0100500ea500d3400bfa00a5900936008ae007fd00752006cb00642005b4005100046c003f9003c30037e0033b002fd002c70028f0024e0020d001df001c9001ad00199001840016e001580014400131001240011c001140010c00106000ff000f8000f1000ea000e5000e1000de000db000d8000d5000d2000cf000cc000c8000c6000c4000c2000c0000be000bc000b9000b6000b3000b2000b0000ae000ac000aa000a8000a6000a3000a0
  | 8,4,9 => 0x11df80f32d0cd230abda08f530778d064880564404b56040a803bc903729032e802d50027fb022f101ecc01aef018850169c014ea01364011d50102500ed900d5b00b8300a80009b8008f40082f00793006ef00649005b5004fb0047500425003d8003850034800307002c60028b0024100217001f8001d9001c1001a90018f001750015e00148001380012e001240011a001130010b00102000fa000f3000ed000e9000e6000e3000e0000dd000da000d6000d2000ce000cc000ca000c8000c6000c4000c1000be000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 8,4,10 => 0x123e50f91a0d3100b1c70954007d7a06a7505bfb050fa045290402503b85036e80309d02b48025870214601d5c01a730188a016d80151d01373011a60100300e5000c4100b2300a4700975008cd0082800777006ae0060300534004b50045f0040c003c6003850033f002f0002ac0025b0022e0020c001f3001d9001bf001a3001890016d0015500143001390012f001240011c0011300108000ff000f8000f1000ed000ea000e7000e3000e0000dc000d8000d4000cf000cd000cb000c9000c7000c5000c2000bf000bb000b7000b5000b3000b1000af000ad000aa000a7000a4000a0
  | 8,8,2 => 0x109b00db770b26108e6e06f9d055ef04164031fb027b50229201d6f018de014df0117200e9700c4e00a8d00920007fd00763006d400646005bb00547004c500450003da0037e0034d0031c002e9002b100283002510021c001ed001c9001b6001a30018e001780016600152001410012f001220011a001120010a00102000fb000f4000ed000e5000df000db000d7000d4000d1000ce000cb000c8000c5000c2000c0000be000bc000ba000b9000b7000b5000b3000b2000b1000b0000af000ae000ad000ac000ab000aa000a9000a8000a7000a6000a5000a4000a3000a2000a1000a0
  | 8,8,4 => 0x10f910e1580b8420944f0757e05bd004745037dc02d96027ae0228b01dfa019fb0168e013b30114b00f2800d0300b9000ad900a1f0094900887007d00071d00669005b300522004ce0047a0043a003ef003a600344002f5002a3002620024100220001ff001e2001c50019e00182001610014b00140001350012b0011f001160010a000ff000f5000ec000e8000e4000e0000db000d7000d2000cd000c9000c5000c3000c1000bf000bd000bb000b9000b7000b5000b3000b2000b1000b0000af000ae000ad000ac000ab000a9000a8000a7000a6000a5000a4000a3000a2000a1000a0
  | 8,8,5 => 0x1114b0e3120b9fc096090773805d8a048ff0399602f500295e0243b01faa01bab0183e0155f012df0106d00e4800cad00bdc00b2200a4c0097d008a0007d1006fc00652005b700558004f4004a000450003f90038b00337002dc00297002710024a0022900209001e6001ba00198001740015c0015000144001370012a0011e0011100105000fa000f0000eb000e7000e3000de000d9000d4000cf000cb000c6000c4000c2000c0000be000bc000ba000b8000b6000b4000b3000b2000b1000b0000af000ae000ad000ac000aa000a9000a8000a7000a6000a5000a4000a3000a2000a0
  | 8,8,7 => 0x115f00e7b70bea109aae07bdd0622f04da403e3b033f502d7902856023c501fc601c54019340165b013e90118000f8600e7300d7000c7000b7300a810098f0087700787006c3006700060c005a70053a004b800434003c50035000303002d6002ae002860025b00227001fb001cf001a90018a0017d0016d0015d0014b0013c0012d0011f0011000103000fe000f8000f3000ec000e6000e0000db000d6000d1000cf000cc000c9000c6000c3000c0000be000bb000b8000b7000b6000b5000b4000b3000b2000b0000ae000ac000ab000aa000a9000a8000a7000a6000a4000a2000a0
  | 8,8,9 => 0x11ad50ec9c0c38609f93080c2067140528904320038da0318502c62027d1023cc0203001ce8019a60166f013de011b40109100f6d00e4100d3100c1800aec009930087f007a000731006bf00649005b700526004b000429003bc003630033700309002db002a1002670023900204001d9001b5001a3001900017d0016600155001430013400122001140010e0010700100000f9000f2000eb000e5000df000d9000d6000d3000d0000cd000ca000c7000c5000c2000bf000bd000bc000ba000b8000b6000b4000b2000b0000ad000ac000ab000aa000a9000a8000a6000a4000a2000a0
  | 8,8,10 => 0x11cf70eebe0c5a80a1b5082e406936054ab0454203abc0336702e44029b30259b021db01e9301b510181a015600130e011d9010b500f8a00e6700d3b00bed00a91009630085d007e700774006d1006350059400510004860040f003a80037a0034c0030b002cd0028d0025800222001f3001c9001b6001a30018900175001620014d0013d0012a0011c001160010f0010700100000f8000f1000eb000e4000de000db000d8000d5000d2000cf000cc000c9000c6000c3000c1000bf000bd000bb000b9000b7000b5000b3000b0000af000ae000ac000ab000a9000a7000a5000a3000a0
  | 16,1,2 => 0x114930e9c80c3be0a275085ee06e2805b2304cdf041f1037430327a02e05029f902654021aa01d660198d016c7014730132b01200010cb00f8800e3200cb100b9900a2a0092400883007e7007500069c006210059e005070047b00410003d50039a0035e00317002e4002ae0026e0023300206001ec001d3001c0001ab001950017e0016a001580014a001420013a001320012c001250011e001170010f0010700103000ff000fb000f7000f3000ef000ea000e5000df000dc000d9000d6000d3000d0000cd000c9000c4000be000bc000ba000b8000b5000b2000af000ab000a6000a0
  | 16,1,4 => 0x136c510bfa0e5f00c4a70a8200905a07d5506db905c33050ad04b360446703ddf037790311302bb10277f022ce01f0401d2401b2801919016de014b1012e8010c000e7000d0c00c0a00b5300a95009d30090b00816007460064c005b6005530050a004bb0046b00417003b10035800310002d2002b50029600276002540023000211001eb001cd001b3001a70019d00193001890017d00172001660015a0014d00148001420013c00136001300012900121001180010c001080010400100000fb000f5000ef000e8000df000d5000d1000cd000c9000c5000c0000ba000b3000ab000a0
  | 16,1,5 => 0x146da11c0f0f6050d4bc0b8350a06f08cf307c8e0695c05dc90562104eab0473403f8703921031e402cd20270a022c40208a01e3d01bda01956016e101460011d200fdf00e4400d7600ca300bda00af4009f3008db007e20070f006630060f005b70056200500004950042c003c40036f0032800306002e2002be0029500275002490021d001f9001e1001d2001c7001bc001ae001a100194001860017800168001620015c001560014f001480013f001360012c0011f0011b00116001110010b00105000fd000f4000ea000de000da000d5000d0000cb000c5000bf000b7000ad000a0
  | 16,1,7 => 0x1662113b561154c0f4030d77c0bf400aa700914207a3b06da20653b05cb3053be04c11043b003d8d037580307802ac2027e5024e9021f401f9b01c7a0199c0163c013d5011a8010b300fb000e9e00d6800c4300b26009d5008d3007e80078100717006a400623005a70052f004a000434003d0003a4003770034600320002ec002ba00291002650024500237002290021800208001f8001e8001d7001c4001af001a70019f001970018e00183001780016c0015d0014a001440013e0013700130001260011c0011100104000f3000ed000e7000e1000da000d2000c9000be000b1000a0
  | 16,1,9 => 0x1763014b651255b104120e75e0ce4e0b87209e29087220792106f880654c05c570538504baa044b903d4b036c30317b02e1902aad028260251c021b401e1001a9601790014d2013ae012760111300fe400e9000d2200b8600a440091e008a6008220078e0070f0067e005e40056c004e50046900436003fe003d20039c0036200322002ef002c40029f0028f0027c002690025600244002310021d00207001ef001e5001db001d1001c5001b9001ac0019d0018a001730016c001640015c00152001470013b0012d0011d0010800102000fb000f3000ea000e0000d5000c7000b6000a0
  | 16,1,10 => 0x184a3159d8133ce112850f5910db8d0c58c0a8c1091af08235076b106c7506380058a5051020495e040a003a0c03495030da02e1202b55027950240301fc101cde019790167c0152a013bf01230010bd00f5f00dba00c8300b16009da0094b008b20080d00771006dd0062e005ab00514004b5004790043b0040c003cb0038c0035900323002f4002cc002b8002a4002910027e0026b0025600240002280020d00203001f9001ee001e1001d5001c7001b7001a30018b00182001790017000164001580014a0013b00129001130010c00104000fb000f1000e6000da000cb000b8000a0
  | 16,2,2 => 0x104960d9cb0b3c109278075f105e2b04b2603ce20335f02c95027d30239901fe601ca6019c20171f013ec0115b00fa200e5a00d3600c3700b02009e50090b008100072b006750060a005a100552004e60047f00404003a800346002ef002c50029c0027d0025200229001f9001d4001ab0019000181001730016500152001450013700127001190010e0010900104000ff000f9000f3000ed000e8000e3000de000dc000da000d8000d5000d2000cf000cc000c9000c6000c4000c2000c0000be000bc000ba000b8000b5000b2000b0000af000ae000ac000aa000a8000a6000a3000a0
  | 16,2,4 => 0x117360ec6b0c6610a51808891070cb05dc604f8204494039e60351d030a802c6702872023c801f8401bab018e501691014c101325011f0010ad00f5700dd600c5700ae8009c40092300887007f0007390067e005e800551004c20044e0040f003d1003950034d00303002c8002880024d0021d00202001e8001cf001ba001a40018c001780015f001500014800140001370012e001260011e001170010f0010700103000ff000fb000f7000f3000ef000ea000e5000df000dc000d9000d6000d3000d0000cd000c9000c4000be000bc000ba000b8000b5000b2000af000ab000a6000a0
  | 16,2,5 => 0x11f250f45a0ce500ad0709080078ba065b50573b04c3a040b603bb2037120327502cdd027ff022e101ed801b7b018ee0171e015bf0144b012cd0112700f7600e1200c6700b0900a5a009ae008e50081600774006ca0060a00561004d30048e0044a003fb003a90036800320002d10028d002530023600219001f7001df001c4001a70018f0017a0016900160001570014d001440013c00132001290012000117001130010f0010b0010700102000fd000f7000f1000ea000e7000e4000e1000de000da000d6000d1000cb000c4000c1000be000bb000b8000b5000b1000ac000a7000a0
  | 16,2,7 => 0x132f81082d0e2230c0da0a45308c8d0798806a310593704db20483b0435f03cd9037010309b02b7a025dc021c301e8d01cdb01b2d019580175e01558013230113100eec00d4800c7b00b8700a8a009c8008f500817007530066e005be0056d0050d004a90045d00408003ab0035a002fa002c10029e00276002580023800215001f7001d4001b9001a1001960018a0017e00174001680015d00152001470013b00136001310012c001260012000119001120010a00100000fc000f8000f4000f0000eb000e6000df000d7000ce000cb000c7000c3000bf000bb000b6000b0000a9000a0
  | 16,2,9 => 0x141d51170a0f1000cfb70b33009b6a08807077a206470058e50536e04bf90452803d9a037340315302b4a0265f02292020a801e9001c44019f40178b0157d013470109400f1900e0700ce700c1200b2500a32009260084800738006990062d005ba00565005050049e0042e003d10035f0031c002f4002d2002ae002870025d0023800210001ee001d1001c4001b6001aa0019d0018f0018200175001680015a001540014e00148001410013a00132001290011f001130010f0010b0010600101000fb000f4000ec000e3000d8000d4000d0000cc000c7000c2000bc000b5000ac000a0
  | 16,2,10 => 0x149bf11ef40f8ea0d7a10bb1a0a35408fd807f7306c41060ae059060519004a190426c03c06034c902fb7029ef025a90236f0212201ebf01c3b019870170601478011a200ff400ecc00dea00d0600c0900afc009d0008ce007a3006ee0067900620005c50055e004ed0046e00402003930034b0032800303002dc002b300285002590022c00207001e9001da001cb001bf001b0001a200194001860017800168001620015c001560014f001480013f001360012c0011f0011b00116001110010b00105000fd000f4000ea000de000da000d5000d0000cb000c5000bf000b7000ad000a0
  | 16,4,2 => 0xfc7d0d1b20aba808a5f06dd8056120430d034c902b46025cf0210d01cd301920015f40134f0111400f1900cf700bad00ad3009fe009290084e00798006ca0060c00566004d9004990045600410003b60035e0030d002c00027e002470022e00213001f7001d3001b700197001790015f001490013f00134001290011e0011300109000ff000f5000ed000e9000e5000e1000dd000d9000d5000d1000cd000ca000c8000c6000c4000c2000c0000be000bc000ba000b8000b7000b6000b5000b4000b3000b1000af000ad000ab000aa000a9000a8000a7000a6000a5000a4000a2000a0
  | 16,4,4 => 0x1060c0db410b537093ee0776705fa104c9c03e58034d502e0b029490250f0215c01e1c01b380189501562012d10111800fd000eac00dad00c7800b5b00a8100986008560076a006e500661005e60056d004ff0048100419003a1003440030f002db002aa0027a0024f0021d001f5001c6001ab0019600186001760016300150001420013200122001160010f0010900103000fd000f7000f1000ea000e5000e0000dd000da000d8000d5000d2000cf000cc000c9000c6000c4000c2000c0000be000bc000ba000b8000b5000b2000b0000af000ae000ac000aa000a8000a6000a3000a0
  | 16,4,5 => 0x10d7a0e2af0bca509b5c07ed50670f0540a045c603c080329802dd60299c025d20225a01f5001b1e01757014a60129d011550103100ee300da300c6300b5400a230090100835007a100714006890060b0058e004fa00482003f1003a0003660032e002f7002c5002930025900229001ef001cf001bd001ab00195001800016b0015a0014600135001270011f00119001120010b00104000fd000f6000f0000ea000e7000e4000e1000de000db000d8000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 16,4,7 => 0x116d00ec050c5fb0a4b20882b0706505d6004f1c044b403aad035eb0319602d8a029e5024a60206201c8b018ec01646014f60135a011e50106500f2700dca00c2500aba009b10092d0088c007fa00760006b0005f30054e004a000438003f4003b50037c0033f002f9002bf0027e002440021900204001eb001d3001b9001a40018d0017100158001470013f001370012f001270011e001150010c00104000fd000fa000f6000f2000ee000ea000e6000e2000dd000d7000d5000d3000d1000ce000cb000c8000c4000bf000ba000b8000b6000b4000b2000af000ac000a9000a5000a0
  | 16,4,9 => 0x11fa00f4d50cecb0ad82090fb0793506630057ec04cfe0425003d71038d10349002ef8029c5024bb020cc01cc201985017b50160b01454013040118100fc400dd300c3f00afa00a440099d008f10083400759006ab005e700548004c8004810043f003fc003b20035c00317002c900287002520023500219001fd001de001c5001a80019000175001620015900150001460013c00132001270011e001150010c001080010400100000fc000f8000f3000ee000e8000e1000de000db000d8000d5000d2000ce000ca000c5000bf000bd000bb000b8000b5000b2000af000ab000a6000a0
  | 16,4,10 => 0x1234d0f8820d2780b12f094a807ce2069dd05b6305062044de03fda03b3a0369d0305202b74026560224d01eef01bce019fe01838016c401546013a00118900f4400d8600c1300b5d00aad009d500903008290075600671005c200530004e9004a400450003fd003a500352002f8002b3002770025a0023d0021b001f8001dd001bb001a1001840016f001660015d00153001480013d00132001290012000117001130010f0010b0010700102000fd000f7000f1000ea000e7000e4000e1000de000da000d6000d1000cb000c4000c1000be000bb000b8000b5000b1000ac000a7000a0
  | 16,8,2 => 0xf7980cccd0a6c30857a068f30512d03e2802fe4026610219f01cdd018a3014f0011c400f1f00d0200b6200a10008bf00830007ac0072800674005dc0053f004a700434003d4003940035400324002f6002c3002820024b00210001e3001ca001b10019e0018b00177001630014d0013b0012c001230011b001130010b00103000fa000f1000ea000e3000df000dc000d9000d5000d2000ce000ca000c7000c4000c2000c0000be000bc000ba000b8000b6000b4000b2000b1000b0000af000ae000ad000ac000ab000aa000a9000a8000a7000a6000a5000a4000a3000a2000a1000a0
  | 16,8,4 => 0xfe3c0d3710ad6708c1e06f97057d1044cc0368802d050278e022cc01e9201adf017b30150e012d3010d800eb600ced00bfe00b0b00a36009560086f0078f006a8005f80055400512004cd0048100425003ca0035c00301002b8002770025d0024200224001fe001d9001b600192001760015c0015100145001390012d001210011200107000fd000f3000ef000ea000e5000e0000db000d6000d2000ce000ca000c8000c6000c4000c2000c0000be000bc000ba000b8000b7000b6000b5000b4000b3000b1000af000ad000ab000aa000a9000a8000a7000a6000a5000a4000a2000a0
  | 16,8,5 => 0x101590d68e0b08408f3b072b405aee047e9039a50302202aa1025df021a501df201ac60181d015cd012d30104e00e6c00d7700c8400b7f00a850098b0088d007af006df00615005c7005760050a004a400433003d20036600314002c5002a6002860025b002320020c001e4001b900199001790016c0015f001520014500136001260011a0010e00103000fe000f9000f3000ed000e7000e2000dd000d8000d3000d0000ce000cb000c8000c5000c3000c1000be000bb000ba000b9000b8000b7000b5000b3000b1000af000ad000ac000ab000aa000a9000a8000a6000a4000a2000a0
  | 16,8,7 => 0x106450db7a0b57009427077a005fda04cd503e910350e02f0d02a4b026110225e01f2d01c49019a60167301392011990108800f5e00e2800cfb00bbf00a8200998008760078500720006a50062a0059e00526004aa00427003b5003560032e002fd002cd00296002660023400200001d2001ac0019c0018800178001650015200143001340012500119001130010c00106000fe000f7000f1000eb000e4000df000dc000d9000d6000d3000d0000cd000ca000c7000c4000c2000c0000be000bc000ba000b8000b6000b3000b0000af000ae000ad000ab000a9000a7000a5000a3000a0
  | 16,8,9 => 0x10dc70e2fc0bcf209ba907f220675c054570461303c90033a402ee202aa8026ef023970208d01c96019630161b01407012b80115500ff700e9800d3400c2e00b0f009b3008940080200777006df00657005cd0053c004a40041c003ac003730033c00300002cb002940025b0022e001f7001d7001c0001ae00198001830016d0015d0014b001390012b001230011c001130010b00104000fd000f6000ee000e8000e4000e1000dd000da000d7000d4000d1000ce000ca000c8000c6000c4000c2000c0000be000bb000b8000b4000b2000b0000ae000ac000aa000a8000a6000a3000a0
  | 16,8,10 => 0x1112f0e6640c05a09f110828a06ac4057bf0497b03fbd0364d0318b02d51029870260f0230501ed301b0c0179301551013f10127b0110d00f9300e1100cfb00bbc00a3c0092300889007f60074b006bb00623005890050c00476003fa003bd0038200332002f9002bd002800024f00212001ef001d6001c2001ab001940017c0016a0015600142001330012b0012200119001110010a00103000fc000f4000ee000ea000e6000e2000df000dc000d8000d4000d0000cc000ca000c8000c6000c4000c2000c0000bd000ba000b6000b4000b2000b0000ae000ac000aa000a7000a4000a0
  | 5,1,2 => 0x99fc0867407517065e6058e004e060455703ed4037c50308502d6e02a8d027ce024ad0213b01db101b240184301606014d2013aa0127a011900109300f7200e2000cff00c1900b9c00b2300aab00a4d009e7009720090e008bb0086d008490082600803007df007b900795007740075100732007220071300703006f2006e2006d3006c3006b1006a20069a006920068a006830067b006730066a0066000657006530064f0064b00646006410063c006360062f0062700624006210061e0061b00617006130060e0060800601005fe005fb005f8005f5005f1005ed005e8005e3005dc
  | 5,1,4 => 0xb7cd0a445092e8083b7076b106bd7063280591404d75045a20415003d25038530331102df402a62026190229b01f7701d7301c0101a7e018df016dd014d60131f0112400fe900f1c00e4d00dae00d0500c3700baa00afc00a70009ef009b80097d009440090a008cc00897008610082a007fa007e3007cb007b30079d007850076c007510073900721007160070b00700006f5006e9006db006cd006be006ad006a7006a000699006920068a00681006770066c0065e00659006540064f00649006420063b00632006280061b00616006120060d0060800602005fb005f3005e9005dc
  | 5,1,5 => 0xcaa80b7200a5c3096920898c07eb20721e065280574d04e97049e60446403e88038b10347302f7f02aa80268a023210218101fdb01e1d01bd4019a70174101544012ed01196010ad00fff00f4600e5a00d7500caa00be200b3b00aa900a6600a21009e0009990095500915008d5008940085b00840008250080d007f2007d7007b8007990077d0076000754007470073a0072c0071e0070e006fd006eb006d7006d0006c8006c0006b7006ae006a3006980068b0067a006740066e0066800660006580064e006440063800629006240061e00618006120060b00602005f8005ec005dc
  | 5,1,7 => 0xe5bb0d2330c0d60b1a50a49f094fa0878a0797606a3005fb10597f0527e04baf04697040d903b220349802ef602a4f0282a0260002356020b001dde01b8b018d00168e014b8013da012f7011dd010c800faf00ec300db100ccd00c0500bad00b5300afe00aad00a44009fa009a8009550090a008e8008ca008ab0088b00865008400081e007fb007d4007c5007b6007a60079600783007700075b007450072b00721007170070d00702006f5006e7006d8006c6006af006a8006a1006980068f00683006770066900659006450063e006370062f006260061c0061100603005f2005dc
  | 5,1,9 => 0xff500ebc80da6b0cb3a0b8b20a8850973d085cf0768906c97064a205dd8057e70520e04b7e044c703f37038070325602fcd02cc1029b702688022fd0201701cbc019c40178a016810153e013ff012bd011ab0108900f3800e0d00d3e00cd500c7300c1500ba900b3300ad700a7200a0b009b40098e0096b009470091b008f1008c60089f0087500848008360082400812007fc007e6007cf007b70079c0077d0077100765007590074a0073b0072a0071800701006e4006db006d1006c7006bb006ad0069e0068c006780065e006560064d00643006380062c0061e0060d005f8005dc
  | 5,1,10 => 0x10daf0fa270e8ca0d9990c6e90b61e0a4b808ff0080a30753606d9f066d5060e4059780525d049f4043af03bcb035be0325202f1102bd60284c025550220801e7001b59018f9017a00164c014fc01396012720112400ff800eb800df700d6f00d0900ca800c2800bac00b4a00ada00a6b00a0f009e0009ba0099100963009360090a008df008b2008820086f0085c008470082f00818007ff007e4007c7007a6007990078d0077f0076f0075f0074d007390072000701006f6006eb006e0006d1006c2006b10069e006880066b00662006580064d00641006340062500612005fb005dc
  | _,_,_ => 0
def parts (s g y : ℕ) : ℕ := match s,g,y with
  | 1,1,2 => 0x124088208110390220620440a408810811019022022444024888249110412220724440c4888149110212222721090521d24d125c92a4a4a4d119b1937c9b649cd649a4494d3c9984c724e68a4c326092f497842ccec9704b525a12cc964434cc501993a285129cea26912e89528a10b393488242d21442518d1be8db2ad109459469154083a27a33118e54621288a94149ea4f084a5da4e126a93349910b4b164694ed2168aa3ad1a68bb45532842d44e21af1b57dab699d765aa4d1573da98d4768eb8adbf6de10763b6dc36d1b66db2216c6310d89e343195a7632f19570a109693ac6ec71da20aeb31d28cae9f1cc8e3b91884ba2c90647aebc212f7723590af6358de9ec43616076d2841624f51cb1db6882cacdb4ad2ca7db2ad2ca2da393bd47363a8e69f643a9687762841684ff1db1ed6882d446e2acff8760df8ac17f1598fe3ba7fc773bf8ee4ff1bf96f8ff1e2cfe3c4ffc788bf8f0eff1e18fea082e13fe3c1dfcdfe5083e09fe3c09fc5811f8b13fe1e22fe3cbbfc7963f8f29ff1e4efe3c93fc79
  | 1,1,4 => 0x248110410220720440c4088148110210220328440448884c81a48a20e4124888209110392220624447643420a46242c214107227252128493e4a4a7493649524a109293446a228839b193849be4dd26d92b35926a13449a0424d3c9984c82639318859a2a0333b45a14c8839d8a2b115041ce9d1488a144f9478859cea46d22a914212826d0d6851074e34b0a57d2ba95b4969b29544a8a54084a67a53129094621298ac8d2ed96893220e962d2c6941075276923485a3e99e216a3ad9b6cab65084ac9c63631441d98dbbeddb6cecb2dd46e8b74084b27b731b90dc6212c8b10d8ee268db220ec6312c8941076278d2468633ee1e216d3b21b90ac85084b89d836c1441df8e4b4415f664a5215f3e49124620ef8b58deeeb6923220ef6362cb14107827b10d87ec3c0eda6ed2841e24f51b70a20f2c76da20b2b36d020b29f6c8b4b28ba8e6ef5696966c751cd3ec7882d0efc3a93fc6fe2883d84fe2b08fc569ff0ed17e1d9dfed2f2dd8fe3ba7fc773bf9420b727f8a20b7c7f8f167f1e27fe3c45fc7877f8f0c7f1e13fe7882e0efe3c13fc5105c63fc79b3f8f33ff1e62fe3cbbfd9105cb1fc794ff8f277f2ff9420f927f8a20b9
  | 1,1,5 => 0x124088208110390220620440a408810a110194220228442648e24592720924441048881c9112290f48291d90d48291892b495449ca9c9444a024f10929d24d126493049724a10d293447222ca14424d8c9bc4db26d10935926993489a24d021669e4c82639318849a2a2f4a7841ceed16a894ec515a8aa29494a0859d3a28914089e21273a91a48ca46122e91421a826d0e685a62884a71a5792b695a2129b29534a8a54084a67a52128c41d31597a93c20e976d3568aa62d2d69526a084a93b489a40d1e212a3ad9a6cbb65084ac9c63a316e0a212cc6ddc6cacb2dd36e9374084b27b721b8c41d91627aa3c20ec771356d9b6c884b18c6a5c5041da9e3451a08cf10969d90d485e428425c4ec1d60b9451097e392e4857d9929c857cfac6f8b5bd75e1077bbb1ad85831b14ca5827b11588253c426076d33697b4a109893d476a2ee1442658edb4416566da569653f41ca2eaf6d2cddead752cd8eaa6e2cd3ec8b63c41e877e1d49fe2f72d84fe2b08fc569ff0ed17f7b316eeff6bf96ec7f1dd3fe7882dcefe63f2841ee4ff19f8a20f7c7f8f167f1e27fe3c45fe07ef083e1dfec882e18fe3c27fc783bf9420b827f8dfcb8c7f8f367fa041733ff8c417317f1e5dfe3cb1fc794ffa1fcb93bf8f24ff19f8a20f9
  | 1,1,7 => 0x920441040881c8110310220528440850880ca110e905082909923c91441c8249110412224f22390524521f90523b25b92cc9395892ac95249ca9c9464a024f92788594ea25082989a43d21441cf8c9be4de26e93709b64da21e6b280cd3d18e54620e78a8bf44a7768b745994c8849d8a2ad15252821274e923490247d23c42d07592841504da18d0a20e9c695f4ae256884a6cb234cf663a51883a62b4fda2a9db4dda669b2212a62d2b694a6a084a93b48da4099f68f10b51d88a1055938c6462883b31b77dbb8dda212cb310d93e28ea4620ec8b13f6deb6f084b1dc6de366e32212d631ab8d4b8a084b53c68e340e1f8cf10b69daca105713b06582883bf1c97e4b925a212fb358df3eb8f215f16c7f6160eec6f633959109831b15d8a653c13da8ed3f69e21313ba1420b127a8cb85107963b6fda5959d0729fac7b4b38babfd4b377ab7d59dc79b1d94ec5a27d906c5a1df8a105a93fc7fe2883d84fe2b59f8769ffc79cb78bf8eeeff67716ec7f1dd3fe83f2dcefe5082dc9fe3bf1441ef8ff1e2cfe3c4ffe3105c45fde105c3bfd9105c31fd77eaff5042709ff3c417077f2841704ff19f9718ff1e6cfe3ccffe3105cc5fc7977fb220b963fa820b94ffa3fcb93bf9420b927f8bfcb9
  | 1,1,9 => 0x248110410220720440c488814a110214220324443a41620a42648d2451072092444b245120a49e44920a48a44021e10723b25a12c88395892b095041ca9c9424a024f92788594ea25892a51421262690d4851073e34467b28d12a81073cf464a253c546022f0839dda2d116441cec51588aa29494a0859d3a48524091f48f10b41d64b245522842504db1ad8a20eac6c8d3659a295020e99ed4968aa8ad4069e10753b69a26c883a98b4b1a549a94d410b5276d0b681b3ed9e216b3b1166ca1075938c6c62883b31c436598a8b74083b27c525b8edc6212c8b1c08de1076bb8da38c883b58c6b235041da9e44321e20ee3b59690a107713b06d82883bf1d637d9ae8c857cfae4c91883be2d902c7841e0eec6963220f06362cb14107827b50da7883c4ee85ad2841e24f61bb0a20f3c7a0e5675a371673f593a96717581abc20f377ab4b8b363b2cd94107a27d8fec5a1df8b7c5a93fc5fe2883db1fc3b59fa8ce5b4ffc778bfc0fde107bbbfda7e5bb1fd4105ba7fd07e5b9dfcc7e5b93fc77e2883df1fe3c59fc789ff8f117f784170eff1e18feabf2e13fe7882e0efe67f2e09fe37f1441f18ffb4417367f1e67ff27f2e62fe3cbbfdafec883e58feb3f5041f29ff41f97277f2ff9420f927f8dfcb9
  | 1,1,10 => 0x124088208110390220628440a488810a110194221d20b925213248123091648a2164c645a20a4b245220a49e44a20a48a4c125e9272bb25c12d49664a4ac495e4ad25592a085953928c9444a125012788694ea25d12989a44121890b48510b3e346d1053d94691540839e7a329129e2a30517a53c2127768b845aa2cca6442cec515e8ad455a2a0859d3a48d244921490247886a0eb25d22841d04db20d8c6c5b62885ab1b36882a6cb5493a041d53da94d15515a82d3d4de10953b69c34d5a669b2216a62d2f696b4ada5042d49db46da16d0367885acec45db2841d64e42120c905c82885b71c56882b2cc549ba041d93e395195b163831bd71e1096bb8dc46d6366e32216d631af8d6c6ae35042da9e44722090f10971dacbc85083b89da42d1968bb4510b863aed1057d9ae9494083be7d92ac2c22d906c7b29e0eec71635b19d89831b16d8aec5042609ed476a0b4f10989dd0be85893d876c2f61442678f5b44167675a575020f39facad4b38babdb9e1079bbd5aeacee644266c7657b2820f44fb23d8f107a1df8bfc5a93fc87e33f3db1fd6882dacff4b72de7fe3bc5fdede5bbbfd9105bb1fd57e5ba7fd0fe5b9dfcbfe5b93fc67e2883df1ff6882e2cff4082e27ff1882e22fefbe2e1dfec882e18fe3c27fd07e5c1dfcbfe5c13fc67e2883e31fe3cd9fe8105ccffe3105cc5fdffef083e5dfec882e58feb7f5041f29ff43f97277f2841724ff19f8a20f9
  | 2,1,2 => 0x490220820440e4088188110290220420440640880891109903481441c8249110412220724440c4888149111890b085041c89d0194ea03293446a228839b193849be4dd26d92b30844469e80cc191119da0d096441ccc51588a820e74e8a4450a27d149cea26d12a894212726d0d6851074e3470a37d1ba8db4568b28d4468a34084a27a3311908c621288a9424a024f527842d2ed96893220e962cac6541074a76923485a3e99e216a3ad1b68ab45084a89c43621441d78dabed5b4ed1095d96aa354533ae7b531a90d46212b0d1898ee268db220ec6312c8941076278d0c6569d8cdc655c28425a4ec1b60a20efc71df8edc677598e810574f924491883bc35827bbada4857b1ad656a083bd3d886c3f29e21303b695b4b127a8db85107963b6d105959b6810594fd0720db0a6ef5697166c751cd3ec7882d0efc3a93fc7613b8aa23f1583fe2b06fc5677f8eec7e1d93fe7882dcefe3b93fc5105be3fc78b3f8f13ff1e22fe3c3bfc7863f8f09ff1e0efe5082e09fe3c09fc5811f8b01ff1622fe3cbbfc7963f8f29ff1e4efe3c93fc79
  | 2,1,4 => 0x248110410220720440c4088148110210220328440488884d0190492220824440e48891488043c20e47643721a10723140654e80ca7502a49420e52688f446a22d11442cc25111aca140829a7a121029a2a10107841cced16e8b444e7628ac45522a0849d3a28913c41ce7592a91420e826d0f686b42d31442d38d2c095e4ae256d2b44353659a041533d9909474a31094c566032f083a5db2dd968932212962d2c69534a084a93b489a3c41d47622ad9420eb2718f8c6c62dc1442d98dbb6dda20ecb315020ac9f1486e31076458a044f083b1dc4de268db2212c631ac8d546a084b53c68a33c41da76b2b21420ee2760fb05ca2884bf1c96e4b441df66ba0415f3eb91215f16b815bc20ef775b7ada48c884bd8d8aa55041e09ec4561e20f03ba15b4b127a8fd45dc7909d452b3a5020b29fac8b0b38bac0d5e1079bbd5a5a59b1d565ca083cd3ec7882d0efc56e2d49fe37f1441ec27f15acfd4082da7ff22e2de2fe3bbbfc7763f8ee9ff3c416e77f28416e4ff19f8a20f7c7f8f167f1e27fe3c45fc7877f8f0c7f1e13fe3c1dfcbfe5c13fc77e2883e31ff83fb441f367fadfd020f99ff8f317f1e5dfe3cb1fc794ff9e20b93bf9420b927f8a20b9
  | 2,1,5 => 0x490220820440e40881881102902204284406508808a1109a0320924441048893c89441491488243d20e40a888a1111153a0329d44ba25313488243121690a2167c685a20a6b285226810734f4652253c5460a2f4a78424eed1708b5459a293b1457a2b51568a821674e8a3451228514089e21a73a91b64aa45084a09b441a18d0b4c510b4e366d1054d9669254083a67b32992a62b30597a93c212976d3869ab4cda4a98b4bda5ad2b69410b527691b485a40d1e216a3ad9b88ab65084ac9c64231918a212cc715a20acb31526e810764f8a54456458a0c4f5b784258ee2711356d91096318d7c6b63571a8216d4f1a3711468233c42da7643759574a109713b085832c14425f8ebb4415f66ba525020ef9f5caacaf8b5c1adec877bbb1ad85831b16d8aec5042609ec47621b0f10981dd0be85893d486a32e1442658f4b44165674a569653f595a9671757b3166ef5644166c765371689fd1d0efc5fd2d49fe33f2db1fd6882dacfd4af2da7fc3b45fe0fe5bbbfd9105bb1fc774ffa2fcb73bf9420b727f8cfc5107be3fc78b3f8f13ff8c417117f784170eff1e18feaff2e13fe87f2e0efe5ff2841f04ff1441718ff1e6cfe3ccffc798bfbc20b977f8f2c7f5041729ff3c417277f31f9724ff19f8a20f9
  | 2,1,7 => 0x920441040881c8110310220528440850880ca110e906082a41c84d1194492225922a114083927912c89041c8191115da032b140654e81f24f10729d44c225513989a43521890a2127c68dd44a7b28d44681073cf465a321139e2a30917e8bd4527768b945ba2d51668b221a7628ae45522a515042ce9d93e91e20e83ac9864aa45084a09b435318d0a2129c6cdd4ad1074d966a334083a67b31d28c41d315a84d3f69eb4953b69cb4dda6ad334d910d53169734a9a52d28216a4f11f6cf10759d88c4455b2842564e31ae0c8c51096638aeb76883b2cc5522a041d93e28edc620ec8b1c28dfc6f634b5dc6de36b1b371910b6b18d5c6a5c50425a9ea3ee1e20ed3b598acac85084b89d83651960a212fc75dd92d1077d9aea574083be7d71e48c41df16c7f63db0f077637b19cac884c18d8aec5041e09f43f696277431a15b4a109893d86ec2883cf1e976d2caceb535a041e73f58f6967175784166ef5677166c7657b2820f44fe9fd8b43bf1420b527f8cfcb6c7f5df8b6b3f0ed3ff8f316f17f78416eeff1dd8feabe2dd3fe7882dcefe5ff2dc9fe33f2df1fe3c59fc789ff8f117f1e1dfed7f2e18feaff2e13fe8bf3c41f077f2df9704ff1441718ff1e6cfe3ccffc798bfc0fde107cbbfd9105cb1fc794ff9e20b93bf9420b927f8dfcb9
  | 2,1,9 => 0x124088208110390220624440a508810a1101a2221d40642688cb8c8bc45a20e4b245522910720744458a80ca1511158a032a7410127c93c424a7513289644a109313488a43921690a2167c68de46d1073d946aa349139e7a3311928c745278a8c045f22f0849dda2d91668b22127628ac455a2a91528a821a74eca048fa47884a0eb26592cc94212826d916c7362db1442d58d9bccda20e9b2cd14a81074cf6a63525a8e9c6216a8ad4069f34f084a9db4d9a66d32212a62d2c69534a535042d49e240d9e20eb3b11988b445084ac9c84641d20b90510b6e38af456883b2cc545ba041d93e3991c620ed8b1c08df46f084b5dc6da3671b2212d631ac8d546a5c5042da9eb4121f90f10971daccd65ab28425c4ec2360eb05ca2885bf1d77abb441df66ba325020ef9f64cb23107845b2058fac784260eec6d633959109831b15d8a083c13e882d3c41e277433a16b4a109893d876c2f61442678f5bdada20f3b3ad1b8b39faccd631079c5d5f6af083cddecd362d18fa3a27f506c7883d0efc67e2df14213527f8efc5fe7b63f876b3f8ef3ff99fc620f78bfbc20b777fb4fcb763facfd4107ba7fc773bf97fca107b93fc87e33f14426f8ff1e2cfe3c4ffe5fe5c45fdffef083e1dfedbf2e18fea082e13fe83f2e0efe5bf2841f04ff19f9718ff1e6cff53fa041f33ff8c417317f83fbc20f977fb5fd9107cb1fd67e5ca7fcf105c9dfcc7e5bf2842724ff19f8a20f9
  | 2,1,10 => 0x248110410220720440c5088149110214220328443a80c84d1194494228844459e80ca1911142a222b140654e82140a53a89a44ba25514989a44121e90c48510b3e346fa36cab4424f651a4894f3d1988c744e78a8c3460a2f517842ceed1708b545a22cd164434ec525e92e49524a085a13b28524091e21283ad1a68bb45532842d24db20d8f6c6362885ab1b37d9b695a2129b2d5268aa9ed4c6a3b475456a1b505a7a9bc216a76d3869ab4d1a66d3221aa6308d49e242da06cf10959d88d445db2d114216b2758db8e2bf15b6ed1096598a9374083b27c73238f19db163871c18deb8f085b5dc6e236b1b38d910b6b1a86d4f5a1910487884b8ed66ab2f216aca10b713d070c75da20afb35d29281077cfb26591ec3c22d906c7b2bc213077638b1ad87831cc704fa21d0b13ba9ad4bea5754c89fa39e3d6d1059d9d696a59cfd666b1f53ce2eb0757b73c213377b3220b463e8e89fe43f16a77e28416a4ff17f96d8ffb4416f67f1de7fe3bc5fc7777f8eec7f55f96e9ff43f96e77f2ff96e4ff1df8a20f7c7f8f167f1e27fe3c45fde105c3bfc7863fa820b84ff9e20b83bf97fca107c13fc77e2883e31ff7bfb441f367fa041733ff1e62fef082e5dfec882e58fea082e53fe7882e4efe5ff2e49fe3ff19f8a2139
  | 2,2,2 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088189110292220424440648887482e41484c92048c24592288597191688296c914882967912882962930497a49ccec9704b525992933125792b49564a821664e4a3250928093c42cc7512e894e4d22090c48510946346d105459469154083a27a32912a22a30517a53c2128768b845aa2cd14a18a4bd25692821294e923490247884a4eb45da2a89b641b18d8a212bc6d5a20abb2d524e81075cf6a53455c56a0b4f53784256eda6a9b220eb62da96cac4eda36d0367884b0ec65e32b49c84241920a212ec71da20aeb31d270ae9f1ca8cae8b1c18deb8773b9191057b1917c8ae450425e9ec1c0ed85ec2c09ea3963b6d105959b6948594fb4728b6be94b277a8e613614d3ea399dd87427f8ed8f6b4416a2371567ea3a06dc5577b0eac761d53fe3b9df87627f8ef8feb4416f67f1e27fe3c45f47677fb220b809f8ae9fe1dcefe3c13fc5105c09fc5811f8b13ff1e62fe3cbbfc7909f8b09fe1e0efe3c93fc79
  | 2,2,4 => 0x124088208110390220620440a408810811019022022444024888249110412220724440c4888149110212222721090521d24d125c92a4a4a4d119b1937c9b649cd649a4494d3c9984c724e68a4c326092f497842ccec9704b525a12cc964434cc501993a285129cea26912e89528a10b393488242d21442518d1be8db2ad109459469154083a27a33118e54621288a94149ea4f084a5da4e126a93349910b4b164694ed2168aa3ad1a68bb45532842d44e21af1b57dab699d765aa4d1573da98d4768eb8adbf6de10763b6dc36d1b66db2216c6310d89e343195a7632f19570a109693ac6ec71da20aeb31d28cae9f1cc8e3b91884ba2c90647aebc212f7723590af6358de9ec43616076d2841624f51cb1db6882cacdb4ad2ca7db2ad2ca2da393bd47363a8e69f643a9687762841684ff1db1ed6882d446e2acff8760df8ac17f1598fe3ba7fc773bf8ee4ff1bf96f8ff1e2cfe3c4ffc788bf8f0eff1e18fea082e13fe3c1dfcdfe5083e09fe3c09fc5811f8b13fe1e22fe3cbbfc7963f8f29ff1e4efe3c93fc79
  | 2,2,5 => 0x490220820440e40881881102902204204406508808a1109902c8290492220824440e4888189110292223121490522721110788390e926893049421252688b28510736326e1253592699344939a7932098c41cd149804bd25e10933b25b92d49684b325910d33145494a0839d3a28913c41ce74a3889944ba254a28434e4da1698a20e9c68dc2ad956884a2ca34d1a255021289e9484a31074c54a024f52784252ed26e9344991094b1654a4a083a53b489a3c41d475338d1968bb45532843544e316e0a20ecc6d5c68abb2d536a8a74084ae7b521a8c41d715b7cd958edb6edb56da36cdb644358c6252da820ec4f1a28cf10769d8cd465083b49d82e51441df8e3b8e5a20eeb31d38cae9f2489231077c591f4857bb91bc8d6464425ec6b52e95e9ec4561e20f03b698b4a107893d45dc5963b6e5a5959b69da594fb645b1883ca2daf652c82ec29b1d54ca59a7d8f105a1df87527f8bbcb613b8aa2371567ec3ac5f8760bf8acc7f52f96e9ff3c416e77f1dc9fe2882df1fe3c59fc789ff8f117f1e1dfe3c31fc784ff9e20b83bf8f04ff1bf8a20f8c7f0f167f1e67fe3cc5fc7977fb220b963f8f29ff1e4efe3c93fc79
  | 2,2,7 => 0x490220820440e40881881102902204204406508808a110990309290492220824440e4888189111d90cc8291890ac82913928c94049e21253a49b24c925892a49421a52688c28510736326f13709b4424d649ae4d52689340859a7932898e4c621268a4c025f92f897a4bc21a676833259107331455a253a7451a28113c424e7522e91548a109413686262883a71a5792b895a2129b29574aaa5452a042d33d2949474a31094c54a024f92784252ed96693220e962d2b68aa4ed23690347884a8eb65db2ad94212b2718c7051076636af3571ab4425765baadd16e810964f6e5371db8c425915b80dbe6de10963b899a8c883b18c4adb5041d89e3471a08cf10969d8cbb856328425a4ec1928a20efc71de8ed10775992bc94e4a0425f3e49324620ef8b23f91e1077bbad9c857b1b15d85827b11d88253c426076d2f69624f51970a20f2c76e1b6e5b6884cacdb4ed2ca7db1e52c836c29bbd59cc59b1d55ea59a7d91ec5a1df87527f8cdcb613b8ab67e1da7fc3b45fc7777fb37cb763f8ee9ff47f96e77f2ff96e4ff14416f8fe1decfe3c4ffc788bf8f0eff1e18fe3c27fc783bf97fcb827f8a20b8c7f8f367fadfd020f99ff8f317f1e5dfe3cb1fd7fea083e53fe3c9dfc7927f8cfcb9
  | 2,2,9 => 0x920441040881c8110310220520440850880c9110114221324692288390492220824440e4889148784148ec8684148c485842820e44e4a124f92729d24c125c92c49524a10d293446a228839b193849be4dd26d10b35926a13449a0424d3c9964c92639318859a2a0f08299da2d0a665322127628ac4541073a7450a27ca3c424e7523091748b245522843504da1ad0a20e9c69614afa5752b442d3652a89514a81094cf4a5a52528e94621698acbc20a976cb4499a4c884a58b4b1a5041d49da42d1f4cf10951d6cc3659b2842564e31b18a20ecc6ddf6eeb76884b2cb751ba2a50212c9edcb6e4371884b22c4f082b1dc4d1b6441d8c63591a820ed4f1a18cfb87884b4ec86242b214212e2760db051077e392ec96883becc9524a041df3e4972499231097c5ade1057bbada48c883bd8d8b2c5041e09ec4329e20f03b698b4a107893d46ea2883cb1db6e52cacdb4652c83ea2945d5e1059bbd5a5c59b1d566aa083cd3ec8762d0efc3a93fc6fe2883d84fe2b08fc560ff8ad17f78416eeff69b16ec7f50416e9ff1dcefe5082dc9fe33f1441ef8ff1e2cfe3c4ffc788bf8f0eff1e18fe3c27fd0fe5c1dfcc7e5c13fc67e2883e31fe3cd9fc799ff8f317f1e5dfe3cb1fd4105ca7fc793bf9420b927f8a20b9
  | 2,2,10 => 0x124088208110390220620440a408810a110194220228442648e24592720924441048881c9112290f48291d90d48291892b495449ca9c9444a024f10929d24d126493049724a10d293447222ca14424d8c9bc4db26d10935926993489a24d021669e4c82639318849a2a2f4a7841ceed16a894ec515a8aa29494a0859d3a28914089e21273a91a48ca46122e91421a826d0e685a62884a71a5792b695a2129b29534a8a54084a67a52128c41d31597a93c20e976d3568aa62d2d69526a084a93b489a40d1e212a3ad9a6cbb65084ac9c63a316e0a212cc6ddc6cacb2dd36e9374084b27b721b8c41d91627aa3c20ec771356d9b6c884b18c6a5c5041da9e3451a08cf10969d90d485e428425c4ec1d60b9451097e392e4857d9929c857cfac6f8b5bd75e1077bbb1ad85831b14ca5827b11588253c426076d33697b4a109893d476a2ee1442658edb4416566da569653f41ca2eaf6d2cddead752cd8eaa6e2cd3ec8b63c41e877e1d49fe2f72d84fe2b08fc569ff0ed17f7b316eeff6bf96ec7f1dd3fe7882dcefe63f2841ee4ff19f8a20f7c7f8f167f1e27fe3c45fe07ef083e1dfec882e18fe3c27fc783bf9420b827f8dfcb8c7f8f367fa041733ff8c417317f1e5dfe3cb1fc794ffa1fcb93bf8f24ff19f8a20f9
  | 4,1,2 => 0x250110420220740440c8088150110220220340440488880511104a0220840440e80881901102a0220444454e80ca7502a814a4d11e88d445a22905984a2235942820534f42420534542020f10399da2dd16889cec51588aa4542093a760673ac1544a207393687b435a16d0a4169c6c0d1658a081513d8908c640e88acc065e2074bb65bb2d193a58b2b1954ca841294ed2268f20751d84ab45103a89c43e21b10b6c520b5e3846bb30d040ab9f0c86a32075c58a044f103b1dc4de268db2412c6312c89544a104b13c68a33c81da76a2ae1440ed2760fb05ca2904bf1d43759ae82057cfae44857c5ae048f103bddd6deb69232412f6362a954207827b1158581dd0ada5893d47ea2ee3c84ea2959d2820594fd645859c5d47377a8e61371513fa3a1df8acc5a93fc6fe2903d84fe2b59fa8205b07fc560df8ac17f1598fc3b27fc773bf8ee4ff1dc4fe2b88fc579ff0ef17f1e1dfe3c31fc784ff8f077f2881704ff1df8a40f813f8b023f1603fe2c45f87877f8f2c7f1e53fe7902e4efe3c93fc79
  | 4,1,4 => 0x940441080881d0110320220540440880880d1110122221344651280882101103a0220644450a888ac501953a07d0294ea25512989b233e342f20535942aa145039a7a321129e2a2f5129ddb033b160674ec1f44f20739d64ab25413687b435a16d0a4169c6cde64a9b2cd5668a54104a67b32192a62b30197ccbc412976cb56592074b1696b4a9a52d28416a4f09f68f20751d6cdc45e22882564e31f18d8c5b82905b31c579bb6dda412cb31558a8b6764f8a444564589ec4563b89ac4c903b18c6b63551a8412d4f51f70f20769d90e5662b2b214416e2798df8e4c15db92d2097d9ae82057cfae45657c5adec657bbb1ad8c903c18d8aac5362841304f99f94b03ba15b4a207893f072c76dcb6d207959d2820594fd4738ba8e6ef56bab240f363e8e89fd3f716877e2b716a4ff1ff8a40f613f8ad67f1de7fc3b45fc7777fb240b763f8ee9ff3c816e77f1dc9fe33f2df1ff83fb481f167f1e27fe3c45fc7877f8f0c7f1e13fe8bf3c81f077f2ff9704ff19f9718ffc1fda40f9b3fd6fe8207ccffc798bf8f2eff1e58febff5081f29ff3c817277f2881724ff1ff8a40f9
  | 4,1,5 => 0x940441080881d0110320220540440888880d1110122221344651280882111143a2228644450a888a1111153a0850294ea26912e895452626c8cf8d1be8db44e7b28d244a79e8cc463a273c5606776c0cec5819d3b085829ceb26992ec9565282708d38d9becdb4ad2094d96693254cf666331d93a62b30d982cbd65e20b4bb69c34d5a66d32416a6308d49e142d2068f20951d6cdc45623ac9d436638afc56dbb48259662a4dd040ec9f14c8a3b71904b22c50627adbc412c771b88dac676b1a86d4f5218cfc67904b4ec86eb2b59dc4f31bf1d77ebb725a412fb35d290af9f5ccae3c91904be2d706b7b21deeec6b6160c731c13e886d3c81e276d37a15d0f127e8e78f4b48165675a5a9673f58f29671757b3166ef564816613e1513fa8762d0efc5102d49fe37f1481ed8feb4816d67eadfd040f79ff0ed17f1dddfe3bb1fc774ff8ee77f28816e4ff19f8a40f7c7f8f167f1e27fe3c45fc7877f8f0c7f5081709ff43f97077f31f9704ff19f8a40f8c7f8f367f1e67fe3cc5fde205cbbfc7963fa840b94ff9e40b93bf9440b927f8a40b9
  | 4,1,7 => 0x4a0220840440e80881901102a2220444440688880911109a22d12944a2228844450e888a191115da032b14152052a7411207d0394eb03313645a429039f1a3811ba8da4127b28d44692341049e7b033c5606776c0cec5854c14e9d944c9f48f20941d64c325992ac9441682708b6852074e367033759b48253659a8cd26682094cf665b32598c825315a84d3f69eb4f105a9dc2353185534a103a93c489b40d9f6cf20b59d88c4459b2ad94416b2750b8c52076638b045762b48259662a91528a820964f8a5c52628c8259163851bf8dec6f105b5dd436b1a9546a103b53d68a43f21e412e3b598acb485104b89e62e51481df8ebbb5da40efb35d4ae9574104be7d726b8c81df16c8563fb0f07798e0c735562840f04fa22b4f20789dd0c685b43c49fa2f62cf1eb775b481e7675a9ad040f39fac9ba32079c5d5e205985f85463eaad8b44ff1fd4b53bf1440b527f8dfcb6c7fda40b7b3f0ed3ff1de2fe3bbbfd9205bb1fc774ffa2fcf207b9dfca205b93fc7fe2903df1fe3c59fc789ff8f117f81fbc40f877fb5fcb863fa840b84ffa0f8b83bf9440b827f8ffc5207c63fc79b3fd7fe8207ccffc798bfc0fde207cbbfc7963fadfd4207ca7fc793bf96fcb927f8cfcb9
  | 4,1,9 => 0x250110420220740440c8888151110222220344443a80c84d118894a251114422228744458a80caed066814ac5056814a9d1468a044f20931d606626c8c64a7c68de46e2369049ecb033cf60678ac0ceed8668b240e762c2b60a74eca3650327904a0eb25d92cc9564a20b413886362db1482558d9bccdc66d2094d966bb3559a6cd041699ed4a6a3b51904aa2c2353b859b4c903a98c2ada52d28412a4f123890447904acec45db2b114412b2758c905c82904b71c57a2b915a412cb31558a9c54104b27c72a38ee46412d8b50daeea66e3240ed6352b8d42076a7ad1d682b3c825c76b2f215aca209713d065a2ed1482618ebbd5da40efb35d7ae8c94104be7d92ac8c81e11731c1de6ce56481e0c735799609f447a20b4f20989dd4bea5913f466c2903cf1eb72e2ceceb4f5a081e73f58f696717c1cddfacf52d18faaf65081e89fe41b96a77e2ff16a4ff1df8a40f6c7f8ef67fa7fd040f79ffc640b78bfbc40b777f8eec7f55f96e9ff41f96e77f2ff9440f727f8cfc5207be3fed205c59fe9fe5c4ffe3205c45fde205c3bfd9205c31fd67ea103e13fe7902e0efe5bf2881f04ff17f9718ff1e6cff53fa081f33ff1e62fefff2e5dfec902e58fea102e53fe83f2e4efe5bf2881f24ff1bf8a40f9
  | 4,1,10 => 0x1280882101103a0220644440a88881111101a2221d40642688d445207289444510888b3d019432222bb41a2052b141620a103953a29114289f45263ac0cc4d91ac8a40e7c6c0cf65819e7b033c5606776c344592073b165632a103a13b291942c9f65283ad1b68ab45104a49c43621481d58dac2d5f6aeb56da5aacb551aa2d50412a9ed4c6a4351da8c82d51611a9dc2d1a6481d4c61590a840ea4f124890b68223c82d67623711588a209593ac6d62903b71c5862bf15d8adb76906b2cc74a32b67c7323911c6412d8b50daeea691b240ed6352ca942076a79135682b3c825c76b37595aca209713d06e82903c31d77ebbb5db92d20b7d9b2958584fb265922c8c82611731c1de6d2c6481e0c7459a2840f14fa21b4f20789dd4dea56e2882644fd1be8a40f3c7ada40b3b3ad040b39fac8d4b38be0e6efd69b168c7659ea840f44ff1e40b53bf9440b627f8ffc67e2904db1fe3bd9fc779ffc640b78bfc0fde207bbbfd9205bb1fd4205ba7fd07e5b9dfccfe5103dc9fe33f1481ef8ff1e2cfe3c4ffc788bfc0fcb877fb6fcb863facfd4207c27fd2fe83f3e0efe67f2e09fe3ff1bf8a4138c7fdefed207cd9fc799ffcbfcb98bf8f2eff6bfb240f963fa840b94ffa0fcb93bf9440b927f8dfcb9
  | 4,2,2 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088189110292220424444e42120a43a80ca4d1198494230844469e80cc1911182a2233140664e82140a63a89a44ba255149c9b2346346d10545946922544f466231d13a22a30517a8bc2128768b845aa2743164694eca1490247884a4eb469a2ed154ca10b513886bc6d5a20abb2d5268ab9ed4c6a3a475c56a0b4f533addb4e1a6ad1d6c621b13c48622b0ec65082b49d637638ed1057598e938574f8e3b6574591eb857bb91ac857b1ac6f4f621b0b03b69420b127a8e58edb4416422e14a7da3906d8530bb0a613614d3ec3a1df87527f0eb8f6b4416b6761d67ea3a06dc550bf8ac13f1593fe3b9dfca105b93fc77c7f8f167f1e27fe3c45fc7877f8f013f15d3fc3b9dfc7827f8a20b813f8b023f1627fc3c45fc7977f8f2c7f5041729f71e0efe3c93fc79
  | 4,2,4 => 0x490220820440e4088188110290220420440640880891109903481441c8249110412220724440c4888149111890b085041c89d0194ea03293446a228839b193849be4dd26d92b30844469e80cc191119da0d096441ccc51588a820e74e8a4450a27d149cea26d12a894212726d0d6851074e3470a37d1ba8db4568b28d4468a34084a27a3311908c621288a9424a024f527842d2ed96893220e962cac6541074a76923485a3e99e216a3ad1b68ab45084a89c43621441d78dabed5b4ed1095d96aa354533ae7b531a90d46212b0d1898ee268db220ec6312c8941076278d0c6569d8cdc655c28425a4ec1b60a20efc71df8edc677598e810574f924491883bc35827bbada4857b1ad656a083bd3d886c3f29e21303b695b4b127a8db85107963b6d105959b6810594fd0720db0a6ef5697166c751cd3ec7882d0efc3a93fc7613b8aa23f1583fe2b06fc5677f8eec7e1d93fe7882dcefe3b93fc5105be3fc78b3f8f13ff1e22fe3c3bfc7863f8f09ff1e0efe5082e09fe3c09fc5811f8b01ff1622fe3cbbfc7963f8f29ff1e4efe3c93fc79
  | 4,2,5 => 0x124088208110390220620440a4088108110194220228442640e20590720924441048881c9112290f48290292223121690a883913a0329d40652688e445a27309444610888d3d019a2a0f497841cced06a814cc515a8aa44e74e8a24502278849cea26912e894212726d0e685a62884a71a3791b68da2128b28d6469234084a27a52128c41d31597a93c20e976cb5499a4c884a58b2a525041d29da44d2068f10951d68d345da2842544e31d18b7051096636ae276883aecb54da2ae7b721b8c41d91627ad958ee26adb36d9109631894b6a083b13c68a34119e212d3ae1b8cbc65084b49d83ac1728a212fc71dc8caeb325390af9f2489231077c5adec8f083bddd6d646441dec6c5322820f04f62094f10781dd07127a8ed45dc2884cb1db6882cacdb4ad2c83ea2945d5ebc59bbd5adc59b1d54ca59a7d906c5a1df87527f8bbcb613f8ad67e1da7fc3b45f87677fb7fd9107bb1fc774ff9e20b73bf9420b727f8a20b7c7f8f167f1e27fe3c45fc7877fb8fd9107c31fc784ff8f077f1e09fe37f2e04fe2c59fc799ff8f317f1e5dfe3cb1fc794ff8f277f31f9724ff1bf8a20f9
  | 4,2,7 => 0x490220820440e40881881102902204204406508808a1109a0320924441048893c88e4148189111d90dc86641c8c501941a2229d40a105293447a228839b1a0330844469e84726310734541fa0533b45ba2cca64424ec51568a944e74e8a3450227d13c42ce7592841504da18d0a20e9c6c8d3652ae9554a8a54085a67b31d28c41d31597e93d49e1094bb65bb2cd2644252c5a56d294d4109527691b481a3c42547622841564e31918a20ecc710d965baadd16e810964f8a3b71883b22c4fdb7841d8ee26f133519109631895b6aa25042589e3471a08cf10969daca105713b06582883bf1d63788b04f9f5c774af8b5bf91e1077bbadbd6ce43bd8d8aec2c13d88ec4129e21303ba1420b127a8cd45107963d07211a8a53f48f29651757fa966ef5673166c7559aaad541099a7d905c5a1df8a105a93fc67e2883d84fe2b08fc569ff49d8b68bf8eeeff1dd8feafe2dd3fe3b9dfca105b93fc77e2883df1ff6882e2cff5bfa041f13ff1e22fe3c3bfc7863faffd4107c27fd17e7883e0efe5082e09fe2882e31fe3cd9fe8105ccffc798bf8f2eff1e58fea082e53fe3c9dfc7927f8a20b9
  | 4,2,9 => 0x124088208110390220620440a408810a110192220228442680c8249112c91448290392224522010f08391d90d086441c8c501953a0329d40b205293446a22883984a223594289340839a7a125029a2a30117841ceed1688b220e7628ac4541073a7452228113e89e21673ac9648aa45084a09b435a1441d38d2c095c4ad1094d9668a54083a67b32528e94621298acc065e1074bb65a24c883a58b4b1a549a94d410b5276923481a3ed1e216a3b1166ca1075938c6c62883b04c626598a8b74083b27c525b8c41d91628113c20ec771346d91076318d646a083b53c69234119e212d3b59690a107713b06d82883bc4d827d9ae8c857cfae4c91883be2d702b7841deeec6963220f06362cb14107827b10ca7883c0ee85ad2841e24f51ba8a20f213a8a5674a329653f593a967175784166ef5696966c7659b1689fd1d0efc5b62d49fe37f1441ec27f15acfc3b4ffe4ee5bc5fe07ef083dddfe3bb1fc774ffa1fcb73bf98fcb727f8a20b7c7f8f167f1e27ff1882e22fe3c3bfc7863f8f09ff3c417077f2841704ff19f9718ff1e6cfe3ccffc798bf8f2eff1e58fe3ca7fc793bf8f24ff19f8a20f9
  | 4,2,10 => 0x490220820440e40881881102902204284406508808a1109a0320924441048893c89441491488243d20e40a888a1111153a0329d44ba25313488243121690a2167c685a20a6b285226810734f4652253c5460a2f4a78424eed1708b5459a293b1457a2b51568a821674e8a3451228514089e21a73a91b64aa45084a09b441a18d0b4c510b4e366d1054d9669254083a67b32992a62b30597a93c212976d3869ab4cda4a98b4bda5ad2b69410b527691b485a40d1e216a3ad9b88ab65084ac9c64231918a212cc715a20acb31526e810764f8a54456458a0c4f5b784258ee2711356d91096318d7c6b63571a8216d4f1a3711468233c42da7643759574a109713b085832c14425f8ebb4415f66ba525020ef9f5caacaf8b5c1adec877bbb1ad85831b16d8aec5042609ec47621b0f10981dd0be85893d486a32e1442658f4b44165674a569653f595a9671757b3166ef5644166c765371689fd1d0efc5fd2d49fe33f2db1fd6882dacfd4af2da7fc3b45fe0fe5bbbfd9105bb1fc774ffa2fcb73bf9420b727f8cfc5107be3fc78b3f8f13ff8c417117f784170eff1e18feaff2e13fe87f2e0efe5ff2841f04ff1441718ff1e6cfe3ccffc798bfbc20b977f8f2c7f5041729ff3c417277f31f9724ff19f8a20f9
  | 4,4,2 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088188110290220424440648880891109923891649ca249114412228724458a43d20a57643520a5624ad255127327251128093c424c75119c9a43921691d18c9b8494f649a6494f3d11a22a2f4a2a1da2d512a18a2b4a568a821284e92248f10749d48d245d22842524da1cd0b4c51095634ae2455594a9a4554f686b8ad3d4de1075bb69ab455b1696a6ada5042569db44d9e20ec3ad9a6cbb65084b09c83a42b84c827598c6e9f18dd1637a995cee46b215ec6452a15e9e44521e20ef3b60e04ed17296226e14acd838cfb0710d70a4eed1c825c2903d8533ba8e64f61d04ec2a08d8540fb0a81b71542ec2a04dc5507f8ac0bf1589fc3b09dc5611b8ac1fe15837e2b85fc5763f8f09ff1e0efe3c13dc7713b8ae23715c3ee2bc5d8770bf8b013f1613fc3c1dfc7927f8a20b9
  | 4,4,4 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088189110292220424440648887482e41484c92048c24592288597191688296c914882967912882962930497a49ccec9704b525992933125792b49564a821664e4a3250928093c42cc7512e894e4d22090c48510946346d105459469154083a27a32912a22a30517a53c2128768b845aa2cd14a18a4bd25692821294e923490247884a4eb45da2a89b641b18d8a212bc6d5a20abb2d524e81075cf6a53455c56a0b4f53784256eda6a9b220eb62da96cac4eda36d0367884b0ec65e32b49c84241920a212ec71da20aeb31d270ae9f1ca8cae8b1c18deb8773b9191057b1917c8ae450425e9ec1c0ed85ec2c09ea3963b6d105959b6948594fb4728b6be94b277a8e613614d3ea399dd87427f8ed8f6b4416a2371567ea3a06dc5577b0eac761d53fe3b9df87627f8ef8feb4416f67f1e27fe3c45f47677fb220b809f8ae9fe1dcefe3c13fc5105c09fc5811f8b13ff1e62fe3cbbfc7909f8b09fe1e0efe3c93fc79
  | 4,4,5 => 0x490220820440e40881881102902204204406408808a110094220920441040881c9110312220524440848889c83c41487483049420e52688cd8c8b8414b648a6414b3c9964c724e68a4be24a6764b625a12c88499892b09524a821264e81e20a63a89844a107393488a43521690a2168c68dc2ad107459469a2544f465a31ca8c42511517c8950ed16c8b445910943149624a525042529d93c415275a30d1420ea26d916c6b631b1442d78dab89da20ebb2d5368ab9ed4b6a3a71884ae2b4f9a2addb4d9a689b2212b62dac6d410762788f10561d8cc465083b49c83641441dd8e3b8e15d663a7195d3e38c415d1647d215eee46d23220ef6322c9141077a7b0f10581db0c585083c09ea3963b6e4a5959b4729f6c620b28b6be94b20bb0a6c751cd3ec7882d0eec5082d09fc3a89dc55b3b0eb3f68c416b1761d42fe2b04fc564ff8ee77f1dc9fe3b89dc5611b8ac1ff15c37e2bbbf87763f8f09ff1e0efe3c13fc78c7f8f367f1e67fa3bc5fde105c85fc5863f0f09ff1e4efe3c93fc79
  | 4,4,7 => 0x124088208110390220620440a408810811019022022844025088248110412220724440c4888149110212222721010521d24c9258928424a4d119b191789b441cd649aa4d124e69e4cc2649318849a2930097c4bc2126764b625992c88499892b09544a821264e8a028f9278849cea26512c894212726911487242d21442d18d1bc8da20e8b28d5468954084a27a3311928c621288a94049f24f084a5da4d926693221296292c49524a084a53b28123c41d275a32d1668a1095136c8b639b16d8a216bc6d5e6ad1075d96aab54533ae7b531a92d46212b8ad4069f34f084addb6d1b2b18b6adb5041d89e240d9e20ec3b1998cb465084b49c83a416e8a212ec71de8ed1077598eac745ca0425d3e3931c620ee8b23e91e1077bb91a4857b191648a083bd3d88252c0eda5ad2841e24f51cb1da3959b695a594fb63105945b5e10593bd47363a8e69f641a9687761d09fe3b63d47411b8ab3f61d437e2b05fc5663f0ec9ff1dcefe3b93fc7713f8af67f1e27fe3c45fc7877f8f0c7f1e13fe3c1dfca105c13fc77e2883e31fe3c88fc580ff8b117e1e1dfe3cb1fc794ff9e20b93bf8f24ff1df8a20f9
  | 4,4,9 => 0x124088208110390220620440a4088108110190220228442640a20a4124888209110392220624440a4888c485041489c84241487492e49524a10929344510536326f9370939ac93589a64d021269e4ca2641318849a2930497841ccec9704b425992c885998a2a0829d3a284a3e51e21273a89744a9450849c9b42882a71a37d1b855b2ad10b45946b234d1a042513d1948c84631094454a0a4f083a5da4e1268932212962ca820a94ed214cfa67884a8eb45da2a994212a2710a20abc6d5b4ed1075d96ab354daa042573da94d484e31095c56e0b6f083b1db6e1b68db36d910b6318941056278d0c6569d8cbb855c28425a4eb14415d8e3b6e5a20eeb31d68e9c74084ba7c92a48c41df1648323c20ef7723490af635a820af4f62194b03b697b4b127a8a20b2c76dcb4b2b36d020b29f6c620b28b6bc20b20bb0a6c755041669f61d0eec5672d09fe2882d84ee2ad9da8105acfda56f1883d837e2b05fc5663fa820b74ff8ee77f1dc9fe3be3fc78b3f8f13ff1e22fe3c3bfd9105c31fc784ff8f077f1e09fe37f2e04fe2c59f8789ff8f317f1e5dfe3cb1fd4105ca7fc793bf9420b927f8a20b9
  | 4,4,10 => 0x490220820440e40881881102902204204406508808a1109902c8290492220824440e4888189110292223121490522721110788390e926893049421252688b28510736326e1253592699344939a7932098c41cd149804bd25e10933b25b92d49684b325910d33145494a0839d3a28913c41ce74a3889944ba254a28434e4da1698a20e9c68dc2ad956884a2ca34d1a255021289e9484a31074c54a024f52784252ed26e9344991094b1654a4a083a53b489a3c41d475338d1968bb45532843544e316e0a20ecc6d5c68abb2d536a8a74084ae7b521a8c41d715b7cd958edb6edb56da36cdb644358c6252da820ec4f1a28cf10769d8cd465083b49d82e51441df8e3b8e5a20eeb31d38cae9f2489231077c591f4857bb91bc8d6464425ec6b52e95e9ec4561e20f03b698b4a107893d45dc5963b6e5a5959b69da594fb645b1883ca2daf652c82ec29b1d54ca59a7d8f105a1df87527f8bbcb613b8aa2371567ec3ac5f8760bf8acc7f52f96e9ff3c416e77f1dc9fe2882df1fe3c59fc789ff8f117f1e1dfe3c31fc784ff9e20b83bf8f04ff1bf8a20f8c7f0f167f1e67fe3cc5fc7977fb220b963f8f29ff1e4efe3c93fc79
  | 8,1,2 => 0x4b0220860440ec0881981102b02204604406c0880981100b22289604510c08a1d81143302285604508c08a0d8114eb03313646712c88e21911e7b03386644776c0cec5819d3b07d829ceb26592cc9461282708d38d9bcc953659aacd164e99ecc864a98b00d2ee01a58c034a784fc2551d84ac255138c7c62e314c2598e1bd0957661a0c1573e29111591627b1158ee26b13260ec6312d89544a184b13d47e33cc1da76a2b195a4ec1d60a60efc75deacafb35d060af9f5c890af8b5bd90af775b59193077b1cc704f99f94f30781dd0ada5893f07213a8a5675a0c1661f614e2ea39bbd593059b1f4744fe9f98b43bf19f8b527f8a60b613f0ab67ea0c16d3fe99f4660f60df8ac17f1598fc3b27fc773bf9460b727f8ee27f15c47e2bcff8778bf8f0eff1e18fe3c27fd27e7983e0efe3c13fc77e2983e04fe2c08fc580ff8b117e1e1dfe3cb1fc794ff9e60b93bf8f24ff1df8a60f9
  | 8,1,4 => 0x4b0220860440ec0881981102b02204604406c0880991149b03289604510c08a1d81143302285604508c08a9d8198eb033136463253896447b2c0ce1d911e2b033bb6193053b1615b053a7651b28193a0ec034138464254e3670336d93a6cb3499a0c1d33e01a62c034bb859305531855c2552784fc2551d88dc45e228c2564ea1918a60ecc71608adc476598a9454183b27c52222b22c506278c1d8ee26b13260ec631afa94c4a184b53d47ea2b4ed66eb2f594612e2798cb053077e3af0496e43becd74a42be7d722b2be2d706b78c1deef364c160c6c5f9a9b14309827d0fda7983c4ee856d28c1e24f625e8bd853099e3d6f6a59d9d683059cfd646a59c5f07377eb260b463eabd8b44ff23f8b53bf0ea4ff1bf96c27f15acff4182dc3fe2b45fc7777f8eec7f1dd3fe3b9dfcbfe5183dc9fe2982df1ff6982e2cfe3c4ffc788bf8f0eff73fb260f863f8f09ff45f9e60f83bf9460b827f8a60b8c7fda60b9b3fd060b99ff8f317f1e5dfe3cb1fd7fea183e53fe3c9dfc7927f8cfcb9
  | 8,1,5 => 0x12c0882181103b0220660440ac0881181101b02202644526c0ca258114430228760450cc08a15811423022a760663ac0cc4d91ac8a60e7c6c0ce21911e7b033c5606776c3460a762c2c6143073a7652328593eca507601a09c236114c1d38e01a6cc034cf80698b00d2ee168d3260ea630ac854307527852428613f0a547623711588a309593a86d42983b31c57e2b711d9662a91518a830964f8a6452228cc2591628313c60ec775348d93076b1a9654a183b53d492a4351f8cf30b69dacdd656b28c25c4f31b98a60efc75e1aeed76e4b4c2df66ba525060ef9f5ccae3c91984be2e6383bcda585831cd666a183c13e87982c4ee86f42ba14613127e8dd853079e3d6d3059d9d683059cfd666b2353ce2f839bbf5a7a5a31f567aa183d13fc7982d4efc5182d49fe33f14c1ed8ff1decfe3bcffe3305bc5fe17ef183dddfe3bb1fd5fe5ba7fc773bf98fcb727f8dfcb7c7f8f167f1e27fe3c45fc7877f8f0c7f50c1709ff3cc17077f28c1704ff1bf9718ff1e6cfe3ccffc798bf8f2eff1e58fe3ca7fc793bf9460b927f8a60b9
  | 8,1,7 => 0x9604410c0881d81103302205604408c0880d81101322293646612c08a2181143b0228660450ac08ac581993b0331d606626c8e645b273896447b2c0cf3d819e2b0f9829ddb0d9864c1cec595acaa64e84f00d07601a09c43a21711d58e01a6cc034cf846a8b0be69e30753b85b42c983a98c2b615509d49e24512088fc47985acec46622b114612b2750ea85c62984b31c57a2b715a612cb31558a945462a0c2d93e2991488a3309645a9f46f183b5dd4daa64c1dac6a5b52aa8ed4f5a2910487984b8ed666b2b214612e2798ecc5ca2984bf1d77abb4c1df66bab5d2ae83097cfcc708b9beb1e30783bcdb66c983c18e6b735561e09f44169e60f13be0e44fd1de8bd8f3c7adb98b3b3e0e73fc1ce2f8fb52cddfadb664c1e8c7d55a9689fe45f16a77f2df9460f627f8dfcb6c7f8ef67f1de7ff1982de2feffe2dddfed7f64c1eec7f57fa860f74ffa0fcb73bf9460b727f8dfcb7c7f8f167f1e27ff2bf8cc1f117f81fbc60f877fb260b863fa860b84ff9e60b83bf9460b827f8dfc5307c63fed305cd9fe8305ccffc798bfbc60b977f8f2c7f57f9729ff43f9e60f93bf9460b927f8a60b9
  | 8,1,9 => 0x4b0220860440ec0881981102b02204604406c0887581949b23309604510c08a1d81143302285644662c0cc9d8198eb05582989b23d91ac8b64530b3e36067b2c0cf3d88ec14f1587ec14eed96ecb364e862cab654b2742780683b09568a307493887c43621710a616ac700d36611aa7c31da8cc1d51617f0954ee16f0b3699309531855c2a613a93c48e24111f88f30b59d88bc456228c2564eb1920a60edc715f8ae456984b2cc55a2a5150612c9f5478e33076c5a9fd456bba9bd4ce364c25ac6a575298d43096a7ad1d682b3cc25c76b2f595aca309713d065a2ed14c2618ebbf5dbacefb398e13f38f61611737f9960ef36f9b3959309831d15daa183c53e88f43f69e277c2b71460f227e8cd853079e3f073b3e0e73fc8f696717d7fb168efd677968c7d57b2860f44ff1fd8b53bf98fca307b13fc8fe37f14c26d8ff1decfe3bcffe3305bc5fe07e5bbbfdb7e5bb1fd4305ba7fcf305b9dfcb7e5183dc9fe37f14c1ef8ffb4c17167fa0c1713ff8cc17117f78c170eff71fb5fd9309c31fd6fe5c27fcf305c1dfcd7e5bf28c2704ff1bf8a60f8c7f8f367fa0c1733ff1e62fef182e5dfe3cb1fd7feaff50c2729ff3cc17277f2df9460f927f8cfcb9
  | 8,1,10 => 0x258110430220760440cc088158110230220360443ac0ca4d91984b0228860450ec08a1981142b2233160664ec0cc7582ac14c4d91ec8d645b229859f1b033d96283053cf6243053c562030f1839ddb2dd968c9d0c601a13c0341d84ab45183a49c43e21b10b88530b563846ab30d060aa9f0c86a3b51984aa2c302178c1d4ee16f0b484ea6312c89544a184ad3c48a23cc1d67623511788a309593ac7d636b1720a616dc715b8ad307659aa83056cfaa4471e38cc25b16a8153c60ed77537a9a46c984b58d4b2a55528612d4f5a2acf30771dacd565eb28c25c4f41fa0bd05309863cc70b39d060b09f9c8b23307845ce066f183c1de6df369632613063a2cd143078a7d11687983c4ef856e28c1e44fd1fb0ef453099e3f073b3e5060b39fe48d4b38bec0d9e307a3bf5a6c5a31f567aa183d13fc8be3cc1ea77f2ff9460f627f8cfc5307b63fed305bd9fe8305bcffc778bfbc60b777fb260b763f8ee9ff3cc16e77f31f96e4ff1bf8a60f7c7f8f167fa7f9713ff93f97117f81f970eff64c170c7f59fa860f84ffa0fcb83bf96fca307c13fc6fe2983e31ff7bfb4c1f367f1e67ff1982e62fe3cbbfdafec983e58feb3f50c1f29ff3cc17277f33f9724ff1df8a60f9
  | 8,2,2 => 0x250110420220740440c8088150110220220340440480880511104a0220840440e80881901102a02204404406888a7501949a23511481cc251118422234f40660c888ced068814cc505882840e64e8a4450a27d149ceb03393646b22903a31b0345960689ec0d11581a1db0d116481d0c5958ca840e94eca4650b27d94a4eb46da2ac94412a2710d8852075e36ad2055d96a93455cf6a6351da8c82571611addc4d1b6481d8c625912840ec4eda588fc4761d8cdc65103b49d636b1481dd8e3b4815d663a0815d3e391195c1ac13ddd6d232bd8c8b2b5081de9ec3c81607741c49ea3751481e426e14846a294fd0720db0a6ef56b6966c751cd3ec7902d0efc3a93f87513b8aa2371567fa3a86fc560bf8ac13f1593fc3b1dfc7727f8a40b7c7f8f023f15e7fc3bc5fc7877f8f0c7f5081700ff15cefe3c13fc7813f8b023f1603fe2c45fc7977f8f2c7f5081729f71e0efe3c93fc79
  | 8,2,4 => 0x250110420220740440c8088150110220220340440488880511104a0220840440e80881901102a0220444454e80ca7502a814a4d11e88d445a22905984a2235942820534f42420534542020f10399da2dd16889cec51588aa4542093a760673ac1544a207393687b435a16d0a4169c6c0d1658a081513d8908c640e88acc065e2074bb65bb2d193a58b2b1954ca841294ed2268f20751d84ab45103a89c43e21b10b6c520b5e3846bb30d040ab9f0c86a32075c58a044f103b1dc4de268db2412c6312c89544a104b13c68a33c81da76a2ae1440ed2760fb05ca2904bf1d43759ae82057cfae44857c5ae048f103bddd6deb69232412f6362a954207827b1158581dd0ada5893d47ea2ee3c84ea2959d2820594fd645859c5d47377a8e61371513fa3a1df8acc5a93fc6fe2903d84fe2b59fa8205b07fc560df8ac17f1598fc3b27fc773bf8ee4ff1dc4fe2b88fc579ff0ef17f1e1dfe3c31fc784ff8f077f2881704ff1df8a40f813f8b023f1603fe2c45f87877f8f2c7f1e53fe7902e4efe3c93fc79
  | 8,2,5 => 0x1280882101103a0220640440a80881101101a2220244442680c8250110420220740440c808815111422222a740653a81740a526c0cd8d0b4814d650a4814d3d094814d1508283d40e6768b845aa2cd149d8b033a760673ac9764a826d10686342904a71b16902a2cb34992a67b32992a62b30597a93c412976cb865ab2cd94a58b2bd956ca841294ed23690b481a3c82d47612ed1568a2095138c8463231482598e1b48157661a4d5040eb9f14a88ac8b14189eb6f104b1dc4e226b1336d920b631896c4ae25082589ea1b4ed45e32881da4ec2160cb052097e3aad205759ae9494103be7d72a491246412f8b5c1adec8f104bddd6d6b2bd8d8aec5081e09f31c0ee85ed2881e24f51da8a40f2c7a5a40b2b3a52b4b29fa8e71751cddeac902cd8ec3a27f4743bf0ea4ff19f96d8feb4816c23f1583fe2b45fc7777f8eec7f5ffa840f74ff8ee77f1dc9fe3be3fc78b3f8f13ff1e22fe3c3bfd9205c31fc784ff8f077f1e09fe2902e04fe2c59f8789ff8f317f1e5dfe3cb1fd4205ca7fc793bf9440b927f8dfcb9
  | 8,2,7 => 0x1280882101103a0220640440a80881101101a2220244442688ca250110420220740440c80881511158a032a740fa0529d44c225513989b233e342ea0535942a2141039a7a11d029a2a30917e8bd452776c0cec5819d3b07d13c81ce75930c9564e826d0d686342904a71b37592a6cb3519a081d33d98e94640e98acc265fb2f594a5db2e596acb365920b4b1695b4a9a5082549e13ed1e40ea3b1186cb365104ac9c63631918a412cc715d6ed2076598aa454103b27c52db92dc6412c8b14289fb6f104b1dc4de266db2412c631ab8d42076a7a8fc67903b4ed66242d214412e2760db06582904bf1d7764b481df66ba925040ef9f5c79232077c5adfd657bbb1ad8c903c18d8aec5081e09f33f296077431696d0f127a8cd45207963d2eda5908d4529fac794b38babc40b377ab5d592079b1f4744fb26f4f207a1df8a205a93fc5205b09fc56b3f8ef3fe1da2fe3bbbfc7763f8ee9ff1dcefe5102dc9fe33f2df1fe3c59fe8205c4ffe67f1903e22fe3c3bfdcfec903e18fea102e13fe8bf3c81f077f2881704ff1e31fe3cd9fe8205ccffe3205cc5fc7977f8f2c7f1e53fe3c9dfc7927f8a40b9
  | 8,2,9 => 0x250110420220740440c8088150110222220344440488884d11944a0220840440e888a1911142a222b140654e82040a53a89944b225104989b233e342f2169039aca3551a489cf3d1988c9463a293c5606776c0cec5819d3b081829ceb26592cc94412826d11687342da1482d38d9bccda40e9b2cd14a82074cf666331903a62b30197ccbc412976cb6659b2c904a58c23527850347da3c82547623311688a2095938c8c63a31718a416cc715e8ad2076598a8b74103b27c53228c81d91628113e89e20963b89a36c903b18d436a7a90387903b4ed666b2d594412e27611b06582904bf1d77abb481df66bab252928c94105be7d732b8c81df16b815bc40ef77634b19207831cc704f9a0b0b03ba16d0a207893f47313a8a5675a329673f58c81671757dabc40f377ab398b363e8e89fd41796877e2df1440f527f8cfc5207b09fc56b3f8ef3ff8c816f17f81fbc40f777fb8fd9207bb1fd5fe5ba7fd0fe5b9dfca205b93fc8fe33f14826f8ff1e2cfe3c4ffc788bf8f0eff1e18fe3c27fc783bf9440b827f8a40b8c7f8f367f1e67fe3cc5fc7977fb9fd9207cb1fc794ff8f277f2ff9440f927f8dfcb9
  | 8,2,10 => 0x940441080881d0110320220540440888880d1110122221344651280882111143a2228644450a888a1111153a0850294ea26912e895452626c8cf8d1be8db44e7b28d244a79e8cc463a273c5606776c0cec5819d3b085829ceb26992ec9565282708d38d9becdb4ad2094d96693254cf666331d93a62b30d982cbd65e20b4bb69c34d5a66d32416a6308d49e142d2068f20951d6cdc45623ac9d436638afc56dbb48259662a4dd040ec9f14c8a3b71904b22c50627adbc412c771b88dac676b1a86d4f5218cfc67904b4ec86eb2b59dc4f31bf1d77ebb725a412fb35d290af9f5ccae3c91904be2d706b7b21deeec6b6160c731c13e886d3c81e276d37a15d0f127e8e78f4b48165675a5a9673f58f29671757b3166ef564816613e1513fa8762d0efc5102d49fe37f1481ed8feb4816d67eadfd040f79ff0ed17f1dddfe3bb1fc774ff8ee77f28816e4ff19f8a40f7c7f8f167f1e27fe3c45fc7877f8f0c7f5081709ff43f97077f31f9704ff19f8a40f8c7f8f367f1e67fe3cc5fde205cbbfc7963fa840b94ff9e40b93bf9440b927f8a40b9
  | 8,4,2 => 0x248110410220720440c408814811021022032044044088049110490220820440e40881881102902204244406488808a1149a03289244510488b3c894414b1488243d20e50a888c1111193a0331d44ba25393488243121442518d0b4414f651a489513d1948951151828bd44e8768b845aa2cd14a18a2bd1528a821284e923490247884a4eb25d92a49b441a18d0a212ac6cda20aab2cd24a810754f6a53455c56a0b4f53784256eda6ad156c5a56d2820eb4eda26cf10761d8cbc656939064857638ed1057598e946574f8e5c71883ba2c6f532b9dc8c882bc24a27a7b0703b68e24f51cb1d96882c6cd838cfb0710d70a4eed1c826c29a7d4733ba8e64fe1d44de2a08bc549fa0e61b61502ec2a04dc5507f0aa77d1d49fc3b09dc5611b8ac1fe15837c2b05fc5709f8ae9fe1dcefe3c13fc5105c09dc5711b8ae1f715c36e2bbbf47709f8b09fe1e0efe3c93fc79
  | 8,4,4 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088189110292220424444e42120a43a80ca4d1198494230844469e80cc1911182a2233140664e82140a63a89a44ba255149c9b2346346d10545946922544f466231d13a22a30517a8bc2128768b845aa2743164694eca1490247884a4eb469a2ed154ca10b513886bc6d5a20abb2d5268ab9ed4c6a3a475c56a0b4f533addb4e1a6ad1d6c621b13c48622b0ec65082b49d637638ed1057598e938574f8e3b6574591eb857bb91ac857b1ac6f4f621b0b03b69420b127a8e58edb4416422e14a7da3906d8530bb0a613614d3ec3a1df87527f0eb8f6b4416b6761d67ea3a06dc550bf8ac13f1593fe3b9dfca105b93fc77c7f8f167f1e27fe3c45fc7877f8f013f15d3fc3b9dfc7827f8a20b813f8b023f1627fc3c45fc7977f8f2c7f5041729f71e0efe3c93fc79
  | 8,4,5 => 0x124088208110390220620440a4088108110190220228442640b20a4124088208110392220624440a4888c485241489c84441e20e43a80ca4d11650a20e612888c21111a7a0330644467680ccc50524a820e64e8a244f10739d44d2261128424e4d91690a20e8c68dc44a8b28d3468a2744f464231883a22a2f912a1da2dd16c8b445910b431654a4a083a53b28993c41d275a34d164caa65085a89c42db1441d78dab8d15765aa6d1573da909c620eb8ad3e68ab7710d8c6252d9589e24511e20ec3b19a8ca107693ac5c82883bb1c771c2bacc745b2ba7c721c8c41dd1647d195eeeb1bd8d6a642bd3d87882c0eda62d2841e24f517716426e14acda394fb63105906d85377a8e6c7552e9669f53c416677e1d49fe3b09d85411b0a81f715437c2abbf87609f8ac9ff3c416e77f1dc9fe3be3fc78b3f8f13fd1da2fa3b05fc5763f0ee9ff1e0efe3c13fc78c7f0f167f1e67ff1882e62fef082e5dfec882e58fc3c27fc793bf8f24ff1ff8a20f9
  | 8,4,7 => 0x920441040881c8110310220520440840880c8110114221320610520920441048881c9110312223b21990523121590520344453a80ca4d118894d8d0198422230744468a80cced0664b220e66282b40a64e8a34502278849cea26d13289644aa250869c9b23121441d18d1bc8dc46d10945946aa3451a042513d1948c74631094454a024f92784252ed96693220e962cab49524a084a53b28d94091e21293ad1b68cb459a2842d44e218d8a20ebc6d5e6ad1075d96aab5453a042573da94d476a31095c5886c771336d9107631895b6a083b13c48e240d9e212c3b1978cad2758cacaec71de8ed1077598eac745ca0425d3e49324620ef8b58deeeb67215ec6b5722820ef4f623b10587884c0eda5ed2c49ea32e1441e58ecbd6da20f2b36d5b6810794fb655b1883ca2ea39bbd59ba59b1d55da59a7d8743bf0ea4ff19b96d8f51d047e2b07fc560df8aceff1dd8fc3b27fc773bf9420b727f8ef8fd1d847e2b87fc578bf8f0eff1e18fe3c27f8773bf8f04ff1df8a20f8c7f8f223f1603fe2c06fc5877f8f2c7f1e53fe3c9dfc7927f8a20b9
  | 8,4,9 => 0x124088208110390220620440a4088108110190220228442640d20510720924441048881c9110312220524446242c21410722740653a80ca4d11a88a20e612888c21111a7a0334541e10533b41a20533145622a0839d3a29113e89ce7513089644aa250859c9b435a1441d38d1c28df46ea36885a2ca3511a28d021289ec8d3159784152ed9689334991094b165632a083a53b491a3e99e212a3ad1868ab45084a89c43621441d78dabed5d6ad1095d96aa3545a3ae7b529a8e9c6212b8b13c20ac771346d910763189644a083b13c68633f19da7633119420ed2760db051077e38efc7763b4425d663a91d020ee9f58df16b78415eeeb69215ec6b595a820ef4f621b0fca7884c0eda62d2c49ea3751441e426e14acdb4082ca7e83945d5e1059bbd5a5c59b1d541059a7d90ec5a1df87527f8a20b613b8ab67e1d83fe2b45f9e105b3bfdbfe5bb1fd4105ba7fc773bf8ee4ff1bf96f8ff1e2cfe3c4ffc788bf8f0eff1e18fc3ba7fc783bf8f04ff14417027f16047e2c4ffc798bf8f2eff1e58fe3ca7fc793bf9420b927f8a20b9
  | 8,4,10 => 0x124088208110390220620440a4088108110194220228442640e20590720924441048881c9112290f48290292223121690a883913a0329d40652688e445a27309444610888d3d019a2a0f497841cced06a814cc515a8aa44e74e8a24502278849cea26912e894212726d0e685a62884a71a3791b68da2128b28d6469234084a27a52128c41d31597a93c20e976cb5499a4c884a58b2a525041d29da44d2068f10951d68d345da2842544e31d18b7051096636ae276883aecb54da2ae7b721b8c41d91627ad958ee26adb36d9109631894b6a083b13c68a34119e212d3ae1b8cbc65084b49d83ac1728a212fc71dc8caeb325390af9f2489231077c5adec8f083bddd6d646441dec6c5322820f04f62094f10781dd07127a8ed45dc2884cb1db6882cacdb4ad2c83ea2945d5ebc59bbd5adc59b1d54ca59a7d906c5a1df87527f8bbcb613f8ad67e1da7fc3b45f87677fb7fd9107bb1fc774ff9e20b73bf9420b727f8a20b7c7f8f167f1e27fe3c45fc7877fb8fd9107c31fc784ff8f077f1e09fe37f2e04fe2c59fc799ff8f317f1e5dfe3cb1fc794ff8f277f31f9724ff1bf8a20f9
  | 8,8,2 => 0x490220820440e408818811029022042044064088088110090220920441040881c8110310220520440840880c91101122213205905209244510488a1c9114312228524456242920a54e42224f10731d24d1260928424c4d11650a20e7c64dc24a7b24d32689273cf2641318839e292f8929c2a42431454945427451227883a0ea46122841d24da1698a20eac695c48aab295348aa9e94848aa8a93e48aa0ad896c5a5299569db44d9e20ec3ad986ca107613905c857636ee2656d96e9a856cf8c6e8b18dc1641398c8a4c2bd3c88a43c41de76c1c09da2dc2c44ca280894509f68e516c1c42da28b1b56da5927b4f10591dd47327a8e626d14845a2907b8530d70a6ef61d58e839a7b8743ba8e84ff1dc4ea2a59d0740f78aa1b61542ec2a84dc564fb0ec77d1d89ee3b89b855b3a0ea1ef15836c2b05bc5609b8ae0f715ceec3b93dc78
  | 8,8,4 => 0x248110410220720440c408814811021022032044044088049110490220820440e4088188110290220424440648880891109923891649ca249114412228724458a43d20a57643520a5624ad255127327251128093c424c75119c9a43921691d18c9b8494f649a6494f3d11a22a2f4a2a1da2d512a18a2b4a568a821284e92248f10749d48d245d22842524da1cd0b4c51095634ae2455594a9a4554f686b8ad3d4de1075bb69ab455b1696a6ada5042569db44d9e20ec3ad9a6cbb65084b09c83a42b84c827598c6e9f18dd1637a995cee46b215ec6452a15e9e44521e20ef3b60e04ed17296226e14acd838cfb0710d70a4eed1c825c2903d8533ba8e64f61d04ec2a08d8540fb0a81b71542ec2a04dc5507f8ac0bf1589fc3b09dc5611b8ac1fe15837e2b85fc5763f8f09ff1e0efe3c13dc7713b8ae23715c3ee2bc5d8770bf8b013f1613fc3c1dfc7927f8a20b9
  | 8,8,5 => 0x490220820440e408818811029022042044064088088110094220920441040881c8110310220524440848880c9110e905082909923c91848a212512488a209116791188296290f88295d90d886441cac495c4a820e64e4a525092788498ea250829c9a43d21890a2128c64dd24a7b24d32681073cf46310544545f14f083a1da2d916441d0c515c8a820e84e92148f10749d64a1054936c7b631b1442578d2ba9155652a695020ea9ed4620ab8ad3e4cab76d366991075b169734a083ad3b685b3c41d87622841584e41f20c9051097638c6e11209d3e38c415d1637cd95cee46d23220ef6322820af4f60e076c2841604ed1968a20f11368a366d1ca7db1882ca2da393bb59105931b54105927d4733ba9420b327b0e827615046c2a4fd63105a45d87577b3220b563b2820b54ff0ec77f1dc9fe3be3d87611f0ad3ff1e037e2bbbfc7863f8f09ff1e0efe5082e09fc3b89dc5711b8ae1ff16037e2c05fc5863f0f09ff1e4efe3c93fc79
  | 8,8,7 => 0x124088208110390220620440a408810811019022022044025088248110410220720440c4888149110212220324443a41620a42648d2451072892445b245120a59e44920a58a4c025e10733b25a12533125612a8950424c9c94249f24f10931d44b1450839c9a43521441d18d11a2ca344a2a27a32512a22a30117841d0ed1688950c51588aa454109427490a47883a4eb25922841d24db1ad8a20ebc6c8d565aa299573da92d15715a80d3c20eb76d3468ab62dac6d41076276d0b67883b0ec659c2b49c83641441dd8e31bacc74542ba7c72632ba2c6f082b9dc8d232bd8c8b245041de9ec1c0ed85a52c09ea3963b071b36d150b29f6c9b4b28b63c20b1776b494b263a8e69f61d0eec5ad2d09fc3ae3d47411b8aa1f615036e2a85dc5563b0ea9ff1dcefc3b13fc7713f8af67f1e27fe3c45fde105c3bfc7863fa820b807f8ae77f1e09fe3c09fc5811f8b01ff1622fc3c3bfc7963f8f20ff160efe3c93fc79
  | 8,8,9 => 0x124088208110390220620440a408810811019022022044025088248110410220724440c4888149110212220324443a41724a526510287142ca1442cd8c8b6414b648a6414b3c89444620e58a4c125f12733b25c12cc9399892b495041cc9d0198ea25ca2841ce4d22090e485a42885a31a36cab441d1651a655020e89e8ca463107445460a2f8a7a53c2168768b845994c884a18a4b525041d29d91a4eb45da2a89b641b1cd8b6c510b5e36ada655d96a9b455cf6a5351883ae2b505a7c9bc212b76d38699a6c884ad8b6b5b5041d89e21b0ec65e32b49c83a41441dd8e3b6d95d663a6e15d3e38c415d163831be71e10973b91c48cdc3bd8c8b645041de9ec1c0ed85e52c09ea3963b6da85908b8529f6c620b28b6be94b277736b591079b1d4734fa8e67761d09fc3a89dc5511b8ab3f58c41681b7155dec3a84fc564ff8ee77e1d89fe3b89dc56b3f8f13f61da2fa3b05fc5763f0ee9ff1e0efe3c13fc7813f8b167f1e67fe3cc5fc7977f8f213f1613fe3c9dfc7927f8a20b9
  | 8,8,10 => 0x490220820440e40881881102902204204406408808a110094220920441040881c9110312220524440848889c83c41487483049420e52688cd8c8b8414b648a6414b3c9964c724e68a4be24a6764b625a12c88499892b09524a821264e81e20a63a89844a107393488a43521690a2168c68dc2ad107459469a2544f465a31ca8c42511517c8950ed16c8b445910943149624a525042529d93c415275a30d1420ea26d916c6b631b1442d78dab89da20ebb2d5368ab9ed4b6a3a71884ae2b4f9a2addb4d9a689b2212b62dac6d410762788f10561d8cc465083b49c83641441dd8e3b8e15d663a7195d3e38c415d1647d215eee46d23220ef6322c9141077a7b0f10581db0c585083c09ea3963b6e4a5959b4729f6c620b28b6be94b20bb0a6c751cd3ec7882d0eec5082d09fc3a89dc55b3b0eb3f68c416b1761d42fe2b04fc564ff8ee77f1dc9fe3b89dc5611b8ac1ff15c37e2bbbf87763f8f09ff1e0efe3c13fc78c7f8f367f1e67fa3bc5fde105c85fc5863f0f09ff1e4efe3c93fc79
  | 16,1,2 => 0x124088208110390220620440a4088108110190220224442640d20510720924441048881ca1143142285284508508a9d0194ea254a2841cc4d919c4a423d94681053cf4642253c546022f0839dda2dd16889cec5819d3b27d23c41d075236c9764a109413687c22883a71b37992a6cb3559a295021299ecc864a98b00d2ee1644154c615709549e13ed1e20ea3b11b88bc45084ac9c63ea1441d98e2c115b6ed1096598a9374083b27c52222b22c50627841d8ee36b1b220ed631afa94c6a084b53d47ea2b4ec86eb2f594212e2760fcc51077e3aee496883becd74a4a041df3ec8f216116c7b2960ef3644160c6c5d9a820f04fa20d0b13ba96d4b227e8cf4b3c7ada20b3b3ad020b39facad631079c5f5e105a3bf59105a31f8754ff1e20b53bf1420b527f8cfcb613f8ac23f1583fe2b45f87677f8eec7f50416e9ff1dcefe5ff2dc9fe33f2df1fe3c59fc789ff8f117f1e1dfe3c31fd4105c27fc783bf9420b827f8a20b8c7fe0fed107cd9fe8105ccffe3105cc5fc7977f8f2c7f1e53fe3c9dfc7927f8a20b9
  | 16,1,4 => 0x490220820440e4088188110290220420440650880911109a23289244410888a1ca114314228544456280ca9d13e51e20e63a89528a1073136462428839f1a379129eca3551a289cf3d190894f15819ddb0c8829d8b2ad25492949410b427651b28193a0ec05082a09c43e21910a212ac6ce066da56884a6cc2354f863b51883aa2c2fe12a9dc2da16441d4c615d0a820ea4f125890c47884acec46e22d114212b2758fac6562884b71c5822b8dda212cb31d28e81076cf8e4471883b62c70ea7b1bc212d77536a991076b18d746b6a55528216d4f5a5ad0d67884b8ed85ac2841de4f41968a20f0c765eb2d107859ce8d8584fb24d91ec8c42611737f9bc20f0779b6cd9107831d14da58a7d10e87883c4ef85b52841e44fd1be8a20f3c7aded6d107988f8549fec9f4b48bec0f4b477eb6f59107a31f95fc5aa7f91fc5a9dfccfe5083d89fe37f1441ed8ffbbf16f67f1de7fe3bc5fde105bbbfdafe5bb1fd67ea083dd3fe7882dcefe5bf2dc9fe2f72df1fe3c59fe8105c4ffe57f1883e22fe3c3bfc7863fa820b84ffa2fcb83bf9420b827f8ffc5107c63fc79b3f8f33ff8c417317f784172eff1e58fe3ca7fc793bf96fcb927f8a20b9
  | 16,1,5 => 0x920441040881c8110310220520440850880ca1101142213446512888a20a114394228644450a888a1111153a2851298ea26912e895452626c8d6451073e346fa36d139eca349129e7a33118e89cf15819ddb2d192a18b2b195041d09d948ca1490327885a0ec255a2841d24e21f10d885b62885ab1c2355986810554f864351da8c4255161810bc20ea770b785a34c884a98c4b2255128212b4f12288f10759da8ac65083b09d63e41b58b90510b6e38edc76883b6cc74e3a041db3ea911c620ed8b540a9e1076bba9bc6d63691b2216d635acad556a084b93d68a44121e212e3b99594a107793d06e82ed1442618ecbf65db2d109859b29594083c27e722c8c41e11737b2960ef46ba3220f163a2bd141078a7d10687883c4ef85752c89fc37e1441e98fcb4416767da041693fd93e96917d83ebc20f477eb5f59107a31f957ca083d53fc87e2d4efe63f2841ec4ff19f8a20f6c7fda20b7b3fd3fcb79ffc9fa3107bc5fe07e5bbbfdb7ec883dd8feabf2dd3fe83f2dcefe6ff31f94213727f8dfc5107be3fef7f6883e2cfe3c4ffe3105c45fdffe5c3bfdafe5c31fd67ea083e13fe7882e0efe5ff2e09fe37f1441f18ffb4417367f1e67fe3cc5fde105cbbfd9105cb1fd7feaff5042729ff3c417277f2df9420f927f8cfcb9
  | 16,1,7 => 0x124088208110390220620440a508810a110194220244442688b44a512508a20a1143a2228644457680cac5154894c9d14489f28f10931d606626c8e645a428849f1a3811ba8da2127b2c0cf3d819e2b2f992a1db2d996441d0c595acaa64e84f00d07612f09524e22110e885c42885ab1c36dab441d5661a709553e1950c620ea8b0c185f34f084a9dc4e2266db2212b6312d8941075a7891447db3c425676a2f19420ec27590ac7562eb1442db8eab71da20edb31d7aa8c74084b67d52aa8c41db16a831bd8de1096bbadc56ce464425cc6b5b5a820ee4f5a290fc87884b8ee65f32841de4f421a0bb45109863cedd85859ce9e74083c27e72b38c41e11747fa3c20f177a38d1a5ac884c58e8b345041e29f545aa0d4f10991df0c785083c89fc3be1441e98fdb7696967da041693fd91b16917d83ebc20f477f36f99107ab1f95fc5aa7fd17e5b1dfcb7e5b13fc87e33f3db1ff6882decff4082de7ff2bf8c41ef17f78416eeff64416ec7f50416e9ff43f9e20f73bf96fcb727f8ffc5107be3fed105c59fe8105c4ffe4ff1883e22fefff7841f0eff69f970c7f55f9709ff45fa0fcf109c1dfcbfe5c13fc5fe2883e31fe3cd9fc799ffc9fcb98bfbc20b977fb220b963faafcb94ffa0fcf107c9dfcc7e5083e49fe3ff1bf8a2139
  | 16,1,9 => 0x920441040881c8110312220528440850880d1110ea03213446225289284510888a1d11162a032bb45994c883998a2ad12993a28d14089e21263ac9548a107393687b435a16d0a2168c6c0cf65819e7b31d28c41d11597e93e49ea4f085a1db2dd966932212862cab49532a084a13c27da3c41d27613109568a109493888c43e216d8a216ac70dd84aab30d486810754f865c321a8c42551627f13d6de1095bb89cc4de266db2216b6312b894c4a084ad3c48e23f11e212b3b5188cac65084b09c846b1f58b90510b6e38f0d56e3b4425b66aa955020ed9f54b8e4471884b62d6fe47b23c212e775b7ad9c8c884b98d6aeb5041dc9ec4761fb0f10979dccc585ec2d614216f27a0ed065a2ed1442e18ecc19da20f0b39d4ce810784fd24e91883c62e8fed7841e2ef46fa34b591098b1d1668aad5042629f545a9fd4f23be99f4b7a7993f887c37e1442698fdb4416967da9ed020f49fec8f4b48bf3ef8b577f35f99107ab1f967ca083d53fe8ff3c41ec77f33f9420f627f91fc6fe2ff1442ed8ffb4416f67fa0416f3ff8c416f17f7ff96eeff6bf96ec7f57fa820f74ffa0fcb73bf98fca107b93fc6fe2883df1ff6882e2cff53fa041f13ff95fc620f88bfbefcb877fb4fcb863faafd4107c27fd17e7883e0efe5ff2841f04ff19f8a20f8c7fddfed107cd9fe8105ccffe3105cc5fde105cbbfd9105cb1fd57ea083e53fe83f2e4efe63f2841f24ff1bf8a20f9
  | 16,1,10 => 0x248110410220720440c5088149110214220328443a80c84d11a88a20e512888a2111167a032864445768b444a6628ac454107327452228513e8a4c7592a91420e726d0f686b42da1442d18d819ecb34082a27b32192a22b30197841d0ed96ecb464e862cac65532a084a13c27da3c41d27612ad1420e92710f6c74436216d8a21aac70de84aab30d5868b54084aa7c321a8ed46212a8b14089f44f084addc4d626441d6c625b12b894c4a085ad3d47e33c41d876a2b19420ec2758f906d62e41442db8eabd515b66aab5518e81096cf8e6472a38f1c6216d8b5c091f56f084b9dd6d6b6441dcc645b5aaad4109727ccfd87883bcee65f32841de4f51fa8dd451098e3cedcb6883c2ce74aca041e13f491a4620f18ba41d1e1078bbd1ae8c883c58eaab52c93f88753fa9e21323be97f4a107993f87fc33e1442698fdbdeda20f4b3ed2d8b49fec9f63107a45fa1fcffe78426aefe6bf3220f563f2df94107aa7fd07e7883d8efe5ff2841ec4ff1bf8a20f6c7fe0fed107bd9fe97e5bcffe47d1883de2ff07f2dddfee3f69fb2213763facfd4107ba7fd0fe5b9dfccfe5083dc9fe43f17f8a2137c7fdcf8b8b3fd020b89ffc620b88bfbffcb877fb5fcb863facfcb84ffa2fcf107c1dfcbfe5c13fc87e37f17f8a2178c7fdefcb9b3fd020b99ffc620b98bfbc20b977fb220b963faafd4107ca7fd0fe5c9dfcb7e5083e49fe3bf19f8a2139
  | 16,2,2 => 0x124088208110390220620440a408810811019022022044024888248110410220720440c4888149110212220328453a80ca4d11a88a20e612888c21111a7a0330644467683425910733145622a0839d3a29114289f45273ac9548a107413687b435a16d0a2169c6c0d1658a041513d990c95315980cbc20e976cb765a3274b165632a995042529da44d1e20ea3b09568a107513887b63a21442578e11aecc34082ae7c52222b22c50227841d8ee26f13488ec6312c89544a084b13c68a33c41da76a2ae1420ed2760db05107789b04fb35d020af9f5c88caf8b5bc20af77637b0b06362cb14107827b1058581dd0ad85893f47313b0a7675a041673f51cc36c29bbd47309f0a89fd1d0efc3a93fc5105b09fc56b3f0ed3fe8c416c1bf1582fe2b04fc564ff8ee77f28416e4ff1df8a20f7c7e8ec23f15e7fc3bc5fc7877f8f0c7f1e13fe7882e0efe3c13fc77e2883e31ec3bd9fe8105ccffe3105c86fc5877f0f0c7f1e53fe3c9dfc7927f8a20b9
  | 16,2,4 => 0x124088208110390220620440a4088108110190220224442640d20510720924441048881c91103122205284508508a9d0194ea254a2841cc4d919c4a2235942810534f4642253c546022f0839dda2dd16889cec5819d3b07d13c41ce75236c9764a109413687b435a16d0a2169c6cde64a9b2cd5668a54084a67b32192a62b30197ccbc212976cb56591074b1696b4a9a5042549e13ed1e20ea3ad9b88bc45084ac9c63e316e0a212cc715e6ee376884b2cc5562a2dd0212c9f14888ac8b14089f44f084b1dc4d626441d8c6a50415a9ea3ee1e20ed3b21bacbd65084b89d836c1960a212fc75deacafb35d190af9f5c8ae31077c5b1eca583bb1ad8c883c18e6a082c13e88742c4ee86742841e24fd1441678f5b44167675a041673f51ce2eaf082cc2fc2a31f4744ff1e20b53bf1420b527f8cfcb613f8ac23f1583fe2b45f87677f8eec7f50416e9ff1dcefe5ff2dc9fe33f2df1fe3c59fc789ff8f117f1e1dfe3c31fd4105c27fc783bf9420b827f8a20b8c7fe0fed107cd9fe8105ccffe3105cc5fc7977f8f2c7f1e53fe3c9dfc7927f8a20b9
  | 16,2,5 => 0x490220820440e40881881102902204204406508808a1109a0320924441048881c91103142285444508888a9d0194ea25d12989b233e342d1053594692253cf4652253c5460a2f4a78424eed1708b5459a293b160674eca1490247884a0eb26992e91664a10b4138469c6cdf66da56884a6cb34992a67b33198e94621298acc165ea4f084a5db4e1a6ad3369910b531846a4ed2584fa67884a8ec46a22f1156ca10b5938c8462e31442598e2bf15b6ed1096598a944564f8a6451db8c42591628313d6de10963b8dac656b1a86d4f1a5a8fb87884b4ed65e42d594212e2798a20afc75db90afb35d290af9f2499231077c5b1fd8f083c1dd8d6c2c18e6aa55041e09f445a1e20f13ba97d4a107913f45ec2883cf1eb6882ceceb4082ce7eb1882ce2fa3a3bf59105a31f556c5a27f8f105a9df8b7c5a93fc67e2883d84fe2b59f8769ffc620b78bfc0fde107bbbfc7763fa820b74ff9e20b73bf98fcb727f8cfc5107be3fc78b3f8f13ff1e22fef082e1dfe3c31fd67ea083e13fe3c1dfc7827f8a20b8c7f8f367f1e67fe3cc5fc7977fb9fd9107cb1fc794ff8f277f2ff9420f927f8a20b9
  | 16,2,7 => 0x124088208110390220620440a4088108110194220228442688ca249110414228728450c888a1511158a032a740f92788394ea26112a514212626c8b4851073e346ea253d946a2340839e7a32d19089cf151848bf45ea293bb606762c2a454a2a0849d3b28993e91e21283ac9864b245592842d04e116d0a20e9c6ce066eb36884a6cb3519a4cd021299eccd665b32528c42d315a84d3f69eb4f085a9dc2353185534a083a93c48a23ed9e212b3b11888b365084ac9d42dc1441d98e2c115d8ad1096598aa454a2a042593e29b1476e31096458e146fe37b1bc216d775337191076b1a9546a083b53d68ab3f21e212e3b59890b485084b89e82ed1441e18ebb725a20efb3255929574084be7d922c2c22d8fec7841e0ef3644160c7457a1629f441a1e20f13ba97d4a107913f45ec59e3d6f6a59d9d681059cfd64eb1883cc37c2a3bf5a6cc883d18fab3d5041e89fe41f1e20f53bf96fca107b13fc6fe2883db1fe3bd9fa8105b4ffe3105bc5fc7777fb220b763f8ee9ff45f96e77f2df96e4ff1ff8a20f7c7f8f167f1e27fe3c45fde105c3bfdafe5c31fd5fe5c27fcf105c1dfca105c13fc67e2883e31fe3cd9fc799ff8f317f1e5dfedbf6441f2c7f5041729ff3c417277f2df9724ff1bf8a20f9
  | 16,2,9 => 0x920441040881c8110310220520440850880c91101142213446512508a20a1143a222c522010f083902a222b140654e82024f92788494ea26512c894212626c8c4851073e346f2368839eca3551a489cf3d1988c94639518859e2b033bb619a2c8839d8b2ad25041d09d946ca048fa47885a0eb25d92cc9564a10b413886362db1442558d9bccdc66d1094d966bb3559a695021699ed4a6a3b51884aa2c2353b859b4c883a98c2ae12a93c48e240d9e212b3b1176cb445084ac9d63241441db8e2bd15c8ad1096598a9b74083b27c72a38f1c6212d8b53d8de1076bba99c656b1a95d4a083b53d68eb4121f90f10b71dacbc856b28425c4f41968a20f0c765cb2d107859b2a58584fb25591883c22e6f652c1de6d6c6441e0c74576a820f14fa23d0f10789dd4bea5913f466c2883cf1eb735b441e7675a9a9661fe1522fa3a3bf59da5a31f967c5aa7f90fc5a9dfcdfe63f28426c4ff1bf8a20f6c7f8ef67f1de7ff27f2de2fef082dddfec882dd8feb3f5041ee9ff3c416e77f28416e4ff1bf8a20f7c7f8f167fa9fd020f89ff8f117f83fbc20f877fb220b863fa820b84ff9e20b83bf96fcb827f8efc5107c63fc79b3fd020b99ffcafe3107cc5fc7977fb5fcb963fa820b94ffa3fcb93bf97fcb927f8cfcb9
  | 16,2,10 => 0x124088208110390220620440a408810a110194220228442688ca251114414228728450c888a15111422222a7450a2531d44d225d12a8a4c4d91ac8a20e7c68df46da273d94692253cf466231d139e2b033bb61a22cd164424ec5958ca820e84eca4650a48193c42d075a36d1568a109493886c42883ab1b3859becdd66da56886a6cb549aa2d50212a9ed4c6a4351da8c42d51611a9dc2d1a6441d4c61590a820ea4f124890b681b3c42d67623711588a109593ac6c82e414425b8e2bf15d8adb76885b2cc7523a31d0212d9f1cc8e4471884b62d4f5c7841daeea691b220ed6352ca941076a7ad2568644121e216e3b617b0a107793d06e82883c31d97ecb441e166ca561613ec9364620f08b9bd94b0779b5b19107831b5868b345042629f441a1e20f13ba97d4a107913f46fa2883cf1eb7b52ceceb535a041e73fd1d22faf082d1dfad7d2d18fca082d53fc87e2d4efe63f2841ec4ff19f8a20f6c7fda20b7b3fd3fcb79ffc9fa3107bc5fe07e5bbbfdb7ec883dd8feabf2dd3fe83f2dcefe6ff31f94213727f8dfc5107be3fef7f6883e2cfe3c4ffe3105c45fdffe5c3bfdafe5c31fd67ea083e13fe7882e0efe5ff2e09fe37f1441f18ffb4417367f1e67fe3cc5fde105cbbfd9105cb1fd7feaff5042729ff3c417277f2df9420f927f8cfcb9
  | 16,4,2 => 0x124088208110390220620440a408810811019022022044024888248110410220720440c40881481102122203244404508a4d11984a2230828460e508c1911182a2230444464e82125012788498ea26912e895452726c8d18d1be8db44e8b28d244a89e8cc463a27445460a2f4a784250ed1708b544e808d0929d94291e20e93ad1768aa65084a89c435e36afb56d2b4425765aa4d1573da98d4768eb8ad4169ea475858c4c0918989e242d9e20ec3b19420ad2758a20aec71da20aeb31d28cae9f20df1647f23c20ef0b609e12d1413d8381db4a105893d472c76da20b2b3656b6810794fd4730db0a6ef51cc26c29a7d4f10599df87527f0a20b513b0a96751d27ec3a86f8550bf0aa13f1581fe2b1dfc7727f8a20b713f8ae23f15e7fc3bc5fc7877f8f0c7d1d81fe2b9df87727f8f027f16047e2c07fc580df8b0eff1e58fea082e53fe7882e4eee3c13fc79
  | 16,4,4 => 0x124088208110390220620440a408810811019022022044024888248110410220720440c4888149110212220328453a80ca4d11a88a20e612888c21111a7a0330644467683425910733145622a0839d3a29114289f45273a89b44aa250849c9b23591441d18d1be8dd46da0945946a23451a042513d1988c8463109406684976cb44991074b165632a083a53b491a42d1f692a3ad1b68ab45084a89c43621441d78dabed5b68ebb2d546a8b475cf6a63521a8c42561a3131dc4d1b6441d8c625912820ec4f19e20ad3b19b8cab85084b49d836c1441df8e3b4415d664a0415f3eb1be2d6f082bddd6d242bd8d8b2c5041e09ec4361607741c49ea3751441e426e14846c29cfd0720db0a6ef5696166c765041689f61d0efc3a93fc5105b09dc5511f0ab3fe8c416c1bf1582fe2b04fc564ff8ee77f28416e4ff1df8a20f7c7e8ec23f15e7fc3bc5fc7877f8f0c7f1e13fe7882e0efe3c13fc77e2883e31ec3bd9fe8105ccffe3105c86fc5877f0f0c7f1e53fe3c9dfc7927f8a20b9
  | 16,4,5 => 0x248110410220720440c4088148110210220320440450884c8164148248110410220724440c4888149111890a482913908883c41c87501949a23911650a212612888c21111a7a0334541e92f08399da0d49664b22126628a92941073a7451228113c424e7591a09b439a1698a2129c68de46d956884a2ca3591a48d021289e9484a31074c565ea4f083a5db2d5266932212962cad495b2a084a53b489a40d1e212a3ad1a68bb45084a89c63a316e0a212cc6d5c68abb2d566a9354084ae7b721b8c41d91627ad958ee26adb220ec6312d6d5c4a084b13c68a33c41da76a1b49d83ac1728a212fc725a20af11609f3eb8c415f16b7b215eeeb6b23220ef6362db0b04f620b0f10781dd0a105893d476a5909d452b3a8e61f614e2eaf5d2cddea39b1d94105a27d916c7883d0efc3a93f867c5a89f85511f0aa1ff15a2fc3b3bf87663f8ee9fe1d8efe3b93fc5105b89fc5711f8af3ff1e22fe3c3bfc7863faefd4107c27fc783bf9420b827f8a20b813f8b023f1627fc3c45fc7977f8f2c7f5041729ff1e4efe3c93fc79
  | 16,4,7 => 0x490220820440e40881881102902204204406408808a110990308290490220824440e4888189111d90cc8290214228344453a81420a52688c445107363406610888d3d08e4c620e68a83f25e92f08499da2dd1665322127628ab454a273a7451a28113e89e21673ac9420a826d0c6851074e3646910d0933d98e94620e98acbf49ea4f084a5db2dd966932212962cab49532a084a53b48da40d1e212a3b09420aa2718c8c5107663886c1118993e28edc620ec8b13f6deb6f084b1dc4de266db2212c631ab8d4c476a78d1c68233c425a76b2b21420ee2760fb051077e3ac6fb35d020af9f5c790af8b5bf90af77633b0b063629b0b04f620b0b03ba1420b127b0bd8b3c7a5a20b211b0a73f58ee96717581abc20f377ab4d4b363b2820b407f0a877e28416a4ff19f96d8feb4416c23f1583fe2b06fc5677f0ecc7f1dd3fe7882dcefe5082dc9fe3be3fed105c59feb7f4083e27ff1882e22fe3c3bfc7863f8f09ff1e0efe3c13fc6fe2883e31fe3cd9fc799ff8f317f784172eff1e58fe3ca7fcf105c9dfc7927f8a20b9
  | 16,4,9 => 0x124088208110390220620440a4088108110190220228442640d20510720924441048881c9110312220528456242c21410722740653a81624a925084949a23511441cc25111aca1449a041cd3d0924c82639318859a2a30117841ceed1688b220e7628ac4541073a7452228113e89e21673ac9648aa45084a09b435a1441d225a126cb3452a041d33d9929474a31094c566032f083a5db2d126441d2c5a58d2820ea4ed24690347da3c42d47622cd9420eb2718d8c51076098c4cb31516cac9f1496e4371db8c42d91628113c20ec771346d91076318d646a083b53c69233f19e212d3b59690a107713b06d82883bf1d76e4b441df66ba325020ef9f5c9923c91884be2d702b7841deeec6b63220f06362cb14107827d0713ba16b4a107893d86ec2883cc4ec29d9d68c85987d8538babc20b377b3220b463e8e89fe3c416a77e28416a4ff14416c27f15acfc3b4ffc778bfbc20b777fb6fd9107bb1fc774ff9e20b73bf9420b727f8a20b7c7f8f167f1e27fe3c45fc7877fb9fd9107c31fc784ff9e20b83bf97fca107c13fc67e5c63ff07f6883e6cff5bfa041f33ff1e62fe3cbbfd9105cb1fd67e5ca7fcf105c9dfc7927f8cfcb9
  | 16,4,10 => 0x490220820440e40881881102902204204406508808a1109a0320924441048881c9112290f482902a2228444454e80ca7512e894c4d22090c485a428859f1a168829aca1489a24d021269e8ca44a78a8c145e94f0849dda2e116a8b34527628af456a2ad15042ce9d1468a2450a28113c434e7592e91548a1094136883431a1442538d9b44153659a495020e99e94c663a51884a62b30597a93c212976d3869ab4cda4a98b4b5a56d28212a4ed22690347884a8ec45db2ad94212b271908c6462884b31c56882b2cc549ba041d93db991476e31096458a0c4f5b784258ee3711b58d9c696b18d7c6b63571a8216d4f50da76b2f21420ee2760cb051077e3aedc96883becd74a4a041df3eb9524620ef8b5c191e1077bbb1ad85831b15d8a083c13e87882c4ee85ed2841e24f61db0a20f3c7ada20b3b3ad2d4b39fac620b38babd94b377b3220b463b2ad8b44ff1e20b53bf17f8b527f8cfc5107b63fad105b59f8769ffc620b78bfc2fde107bbbfc7763fa820b74ff9e20b73bf98fcb727f8cfc5107be3fc78b3f8f13ff1e22fef082e1dfe3c31fd67ea083e13fe3c1dfc7827f8a20b8c7f8f367f1e67fe3cc5fc7977fb9fd9107cb1fc794ff8f277f2ff9420f927f8a20b9
  | 16,8,2 => 0x920441040881c8110310220520440840880c811011022012044124088208110390220620440a4088108110192220224442640e205907209244510488a1c9116290f48294292228428464e42225012788498ea23393487242d23a319370929ec934c929e7a2344545e94f083a1da2d512a18a2a4a5041d09d24492048f10949d48d245d22842524da1cd0b4c51095634ad1055594a9a4554f686b8ad3d4cab76d3568ab62da96cac4eda26cf10761d8c6d2720e905c87709904e11209c1e413a2c6f4c2b9dc837b1906f4f60e076c1c09da2dd2c44da28d9b0719f60e316c1c5ddaded6441e412e1481ec299dd47327b0e826e14c45c2987b8538b68e617514c26c2a27d4743bb0ea4fd1d44ec2a88d8559fe0ea1b71582ee2b31f4764ff0ee77f1e09fe3c09bc561178ad3f51d836e2b85dc5763b0ee0ff160efc3c13fc79
  | 16,8,4 => 0x124088208110390220620440a408810811019022022044024888248110410220720440c40881481102122203244404508a4c82050c28594288598492228824450e508c18a119d90e086a4332125624af25692ac95042cc9d0198ea25d129c9a44121890b48510b46346d105459469154083a27a32912a22a30517a53c2128768b845aa2cd14a18a4b525692821294e922490247884a4eb45da2a89b641b1cd8b6c510b5e36ad1055d96a9274083ae7b529a2ae2b505a7a91d6eda6ad156c5b5adab6d4109627886c3b1978cad272109064877638ed1057598e936574f8e546574591ea857bb9191057b1914b857a7b0703b697b4b127a8e58edb4416422e14a7d838c5b60da593bd47309b0a69f53c41667762fa9684fe1d71eb6882d046e2acfd8758bb42d8b577f0ec13f1581fe2b1dfc7727f8a20b713f8ae23f15e7fc3bc5fc7877f8f0c7d1d81fe2b9df87727f8f027f16047e2c07fc580df8b0eff1e58fea082e53fe7882e4eee3c13fc79
  | 16,8,5 => 0x490220820440e408818811029022042044064088088110094220920441040881c8110310220524440848889c83c41487483041420e42688cc24a118412228728460c508cec96c4b425910933125612a4950424c9d13c414e7513089420e72690f486242884a31a370ab441d1651a689513d1968c72a310944545f22543b45b22d11644250c52589294941094a764f10549d68c345083a89b635b16d8a212bc6d5c68abb2d5368ab9ed4620ab8ad3e68ab76db66d91076316d636a083b13c47882b0ec66232841da4e41b20a20eec71dc6caeb31d38cae9f24620af8b23e70af772369191077b191648a083bd3d87882c0eda5082c49ea3963b6e3a5959b4729f6c620b28b68e4ef51cd8ea39a7d4f10599dd8a105a13f87513b0a9676a0416a1f715436c2a05dc5563f0ec9fe3c416c77e1d89fe3b89fc5711f8af3ff1e22fe3c3bf47609f8ae9ff1e0efe3c13fc5105c09fc5811f8b13fe1e22fe3cbbfc7909f8b09fe1e0efe3c93fc79
  | 16,8,7 => 0x920441040881c8110310220520440840880c811011022012844124088208110390220624440a4888109110192221d20c905882842484d1198494230828469e44c224911884962930097c4bc2126764b425992c88499892b09544a821264e8a028f9478849cea26512c894212726911487242d21442d18d1bc8da20e8b28d5468954084a27a3311928c621288a8c045f22f084a1da4d926693221296292c495a4a925042d29d94091f48f10949d68cb459a2842544db22d8e6c5b62885af1b579ab441d765aaad514a81095cf6a63525a8c425715a80d3e69e1095bb6da365631886c4f1206cf10761d8ccc65a328425a4e41d20b9051097638ef476883bacc7563a2e1dd3e48c415f1648123c20ef7723490af6360e09ec41616076d2d69624f51441658edb4416422e14a7db26d8c41e41b614c2ec29b1d4734fb20b4b43bb0e84fe14416b8f51d046e2acfd8750df8ac17f15827e2b03fc563bf8ee4ff1df8a20f713f0ac23e1583fe2bc5f87777f8f0c7f1e13fe3c1dfc7827f8a20b8c7f8f367f1e67fe3c86fc580bf8b0c7f1e53fe3c9dfca105c93fc79
  | 16,8,9 => 0x248110410220720440c4088148110210220320440440884c8144148248110410220724440c4888149111890a08290194229d20b9254928424a4d114414c24a11ac91588a645021259e44a2641318849a2930497841ccec9704b425992c885998a2a0829d3a285129cea26912a514212726c8a20a8c68db2ad10745946b234d1a042513d1948c84631094454a0a4f083a5da4e1268932212962ca820a94eca164a93ad1a68aa65084a89c42882af1b56d3b441d765aacd536a81095cf6a53521a8c425715b82dbc20ec76db86da36c884b18c4a082b13c68632b4ec65e32ae14212d2760a20afc71db70aeb32538e81077cf924491883be2c90647841deee46923220ef6362820b04f621b0b03b695b4b127a8a20b21370a566da76d020f20fb0a61b614ddea39b1d541059a7d8f105a1df87527f0a20b513b8ab67e1da7ec3a86fc560bf8acc7e50416c9ff3c416e77f31f9420f727f8ee27f15c47e2bcff8778bf8f0eff1e18fe3c27fc783bf8f04ff1e04fe2c08fc580ff8b117e1e1dfe3cb1fc794ff9e20b93bf8f24ff1df8a20f9
  | 16,8,10 => 0x124088208110390220620440a4088108110190220228442640b20a4124088208110392220624440a4888c485241489c84441e20e43a41a20c125084949a22ca1441cc24a11ac914c8a241cb3c9904c620e68a4c025e92f08499d92dc96a4b325910b33145494a0839d3a28913c41ce74a3889944ba254a28434e4da1698a20e9c68dc44a8b28d3468a2744f4a4251883a62a50127a93c21297693749a24c884a58b2a525041d29da44d1e20ea3ad1a68b265532842d44e216d8a20ebc6d5c68abb2d5368ab9ed486a31075c56df36563b886c631296cac4f1a28cf10769d8cc465083b49d82e51441df8e3b8e15d664a7215f3e49124620ef8b23e90af7758dec6c5321609ec4561e20f03b698b4a107893d45da2883cb1da3959b4720fb0a71751cddea39b1d955c5a27d916c7883d0efc3a93f867c5a89dc5511f0aa1ff15a2fc3b3bf87609f8ac9fe1d8efe3b93fc5105b89fc5711f8af3ff1e22fe3c3bfc7863faefd4107c27fc783bf9420b827f8a20b813f8b023f1627fc3c45fc7977f8f2c7f5041729ff1e4efe3c93fc79
  | 5,1,2 => 0x124088208110390220620440a40881081101902202244426410206102c81442c8249110412220724440c4888149111890bc85a42b21410b22740653a81724b125492842ca4d12088c445a228859b1a168829aca1489a041cd3d094814d151828bd25e1093bb45c22d51665322167628af45494a0849d3a28d1428a044f10b39d64ba45522842504da20d0c685b42885a71b36d2b441d3659a495020e99ecca6631074c56a0b4f52784254eda70d35699b49531696b4ada5042549e21acec65e32b09c84241920a212dc71da20adb31d28cad9f1ca923107745920c8f5c3b9dc8d646719dcc6c1bd3d87882bced862c2841de4f51441638ecb4416166ca961613ec9564620f08b6bc20b177a8e4c755041649f54169e20f23ba97d8a107993f85ec5a63d6e5a59d9d681059cff4748bf3c20b50bf8aac7e50416a9fe1d4efc5082d49fe3ff19f8a2136c7f5efad107b59faa7d4083da7fd2be8c41ed17e1d9dfe3bb1fd4105ba7fc773bf9420b727f8a20b7c7f8f167f1e27fe3c45fe1fef083e1dfe3c31fd4105c27fc783bf98fcb827f8cfcb8c7f8f367f1e67fe3cc5fe1fef083e5dfe3cb1fc794ff8f277f2ff9420f927f8a20b9
  | 5,1,4 => 0x490220820440e4088188110290220420440650880911109a0320924441048881c91122910c88243d21e10b23b21c10d486843321910d23140654e82125012788494ea26912e895452626c8a20a7c685f42d9368849aca349129e7a33118e54621278a8c3460a2f4a7842ceed1708b545a22cd164434ec5850414e9d94292048f10941d64bb25522842504e21441558d9becdb4ad1094d966b334d9a042533da98d4768ea8ad4169ea6f084a9db4e1a6ad3369910b5318941055a7890c4559d8cbc65633b09d62e41441db8e3bf1db6cedb31d28e81076cf926491e43ba2c90647b23c212e7723891a48c884b98d8a082bd3d886c3c41de76d31696b4a109813d46ea2883c71d97edb969e366da765020f10fb0a5175784164ef5644164c7559aa820f24faa4d4fda7884c8efc5752841e84fe1ff0cf85109a09f85411f8ab3fe8c416b17e81f3c20f577f35f8b563f2820b54ff22f8f107a9dfcbfe5b13fc5fe5b63feefe5bd9faa7c5b4ffe57e5bc5fe07ef083dddfec882dd8feabf2dd3fe7882dcefe67f2dc9fe47f19f8a2137c7f8f167fa041713ff93f97117f1e1dfec882e18feabe2e13fe83f2e0efe63f2841f04ff1441718ff1e6cff53fa041f33ff8c417317f784172eff644172c7f5041729ff41f97277f2df9420f927f8cfcb9
  | 5,1,5 => 0x490220820440e40881881102902204284406508808a1109a02c91441c8249110412224f224111883922910087a43c21240a888ac50524a820e54e82240f10729d44d2261128424c4d91690a20e7c68dc44a7b28d34689540849e7a32118c41cf151808bd45e1093bb45ba2d51688b345910d3b1614a2a0839d3b28923e91e21283a91c64cb25d92ac9421a82710b6c510756367033759b4425365aacd514e810954f6a5b525a8ed25515a80d3d4de10953b69bb4d5a68d3369910d531894b6a083ad3c48a23c41d67633119420ec2758c9051076e38ee4656d98e9c74633b67c92e493246212e8b24091ec8f084b9dd6ce36441dcc6c55615e9ec4561e20ef3b69ab4b5a5084c09ea3751441e38edb96da20f1b3a8e53f58c4165175784164ef56da964c7559aa820f24fe8e677e2db1684fe1bf0a20f4c7f0ea23f1567fc3ac5f9e105abbf9a6a5ab1f967ca083d53fc8bf2d8efe5bf2d89fe37f1441ed8ffbbfda20f7b3fd020b79ffc8d8b78bfbedcb777fb4f8b763faafcb74ffa1fcf107b9dfcc7e5083dc9fe33f1441ef8ff1e2cfe3c4ffe4fe5c45fde105c3bfd9105c31fd77eabf3e13fe8bf3c41f077f33f9420f827f8cfc5107c63fed105cd9fc799ff8f317f7ffbc20f977fb6fcb963f8f29ff41f97277f31f9724ff19f8a20f9
  | 5,1,7 => 0x248110410220720440c408814a110214220328440488884d118894a249112c915c8aa45122810b24f225111c88c4248191115da0cc96441cac50564aa2541092a7411a08103c424a7512e89644aa25085989b23121441cf8d1bc8dc46d1093d946ba3551a255021679e8ca463a318849e2a30117c8bd45e10b3bb61994c8839d8b2ad25492821284eca3650247884a0eb465a2cd1568a10b493886362883ab1b579ab8d5a212ab2d556a8a74084aa7b531a92d46212a8ad4069f34f5a7842d4ee266db220eb6312b88ab4f123890447884acec66632d1958ca10b613ac6c832414425b8e3bd1da20edb31d58e81076cf925491883ba2d6f637841dcee4755b4919109731b1658a083bd3d88ec4161e212f3ba15b4a107813d47ea3351442638edbb6dbb6d1098d9d6810594fd645b1883ca2eb0357841e4ef56bab220f263aadd556aa084c93fc7882d0efc5fe2d09fc3bf1441eb8feb4416b67ea7f16b3fe93f16b17e7febc20f577f37f9afcc884d58fcaff5041ec9ff43f96c77f31f96fca109b13fc6fe2ff14426d8ffb4416f67fa0416f3ff99fc8fcf78bfbffcb777fb4fd9107bb1fd4105ba7fd0fe5b9dfccfe5773dc9fe37f17f8a2137c7fdefcb8b3fd4fe8107c4ffe6ff1883e22fefb72e1dfed7f6441f0c7f55fa820f84ffa2fcf107c1dfcbfe5083e09fe3bf1441f18ffb4417367fa041733ff8c417317f784172eff644172c7f57f9729ff3c417277f2df9724ff1bf8a20f9
  | 5,1,9 => 0x490220820440e4088189110294220428440688887501909a23511441cb8c8c245f22e91688590422228744458a83c20a57683425992c884958a0b105041ca9d14289f44e63a89844ba25912a89421a626c8d6451073e3470a36cab4424f651a88d14681093cf465a3251908c746310d3c561e94f0839ddb0d11668b2212762cac654107427650b27d23c425075a30d1768b345085a49c43621441d58dac2d5f6aeb56885aacb559aa6d50212a9ed4a6a4351da8c42d51617a9bc20ea771346d91075b189644a083ad3c48623ed9e212b3b51420ac2760eb05ca2884bb1c7863b6e5a212db325492810774fae3105745adf48f083b9dd6dab6441dcc6c5962820ef4f622b10587884bceda66d2d694213027a8fd866c2884cb1e96ed2c6ceb4ada36d021329fac9d4b28babfd5e10793bd5c6ad75644264c7d1cd3fc8363c41e877e2ff1420f427f0ffc67e2884d71fd6ee2d6cfd4fe2d67fd27e8c41eb17e83f3ef8f577f37f9a7c7ab1fd67ea083d93fe8ff41f9e21363bf9afcbfe57f2842ec4ff1df8a20f6c7fda20b7b3fd2fcb79ffc8fe3107bc5fe07ef083dddfedff2dd8fea6f2dd3fe87f3c41ee77f33f95f8a109b93fc77e2883df1ff6882e2cff5bfa5f9f13ff99fc620f88bfbefde107c3bfdb7e5c31fd67ea083e13fe83f2e0efe63f2841f04ff1bf8a20f8c7fda20b9b3fd020b99ffc620b98bfbc20b977fb4fd9107cb1fd67ea083e53fe83f2e4efe5bf2841f24ff1df8a20f9
  | 5,1,10 => 0x920441040881c8110314220524440850880ca110ea03213447222ca14424a24a11442222cf40658a83d25e1072bb41a92d09664b221656282d255a0a084953a28914089e21263ac0cc4d91cc8b4851093e346f236cab4424f651ac8d2468a340859e7a32118e8c621278ac3d29e1073bb65aa4d1266932216862cad495b2a084a13b289940c9e21283b08d24e21d10b6c51095636af356d3b4425565aacd526a8b54085aa7b535a96d496a3b51886aa2c2f537841d4ee26adb46d9b6c885ad8c4b6254da96d410b5a78d1468233c425876a2841584ec1d60b9451097638ef476dcb4425b664ad25292810974fae3c71883ba2d6fe47841dceeb6d5b220ee6362db1558a084bd3d88ac4161e212f3b69ad0ada5084c09fa2882cb1db76db441e3675a7a9653f593a1651757fabc20f277ab8d5aecc884cd8faa082cd3fc8353c41e877e33f15d8a109a13f887e37f14426b8febdf16b67ea9f16b3fe93e96b17e7ff16aefe6dfb220f663fabfd4107b27fd27e83f3d8efe67f2bf94213627f90fc67e2884db1ff7ff2decff53fa041ef3ff95f4620f78bfc0fde107bbbfdafe5bb1fd57e5ba7fd1fe7883dcefe63f2841ee4ff1bf8a20f7c7fdcfcb8b3fd2fcb89ffc8fcb88bfc0fcb877fb5fcb863fb0fd5fe7c27fd0fe7883e0efe5ff2841f04ff1bf8a20f8c7fda20b9b3fd020b99ffc8fcb98bfc1fcb977fb7fd9107cb1fd6fea083e53fe83f2e4efe63f2841f24ff1bf8a20f9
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
end LongRecords

namespace LongRecords
open Finset

def chooseJ (y q : ℕ) : ℕ :=
  if y*10000 ≤ q then 6 else if y*1000 ≤ q then 5 else if y*100 ≤ q then 4 else
   if y*10 ≤ q then 3 else 2

def chooseZ (y q j : ℕ) : ℕ := (y * 10^(j-1) - 1) / q + 1

def tailRate (s g y r : ℕ) : ℕ :=
  rateAt (costs s g y) (chooseJ y (g*r)) (chooseZ y (g*r) (chooseJ y (g*r)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem tail_sound {n K s g y r : ℕ} (hk : 5 ≤ K) (hk' : n < 10^K) (hn : 0 < n)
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
  apply rate_cut (row_layer hk hk' hn ls sh mg ly hi) (tables_checked ls mg ly) jp.1 (by omega) (Nat.succ_pos _) high
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y)]
  exact le_trans (show y*10^(j-1) ≤ (y*10^(j-1)-1)+1 by omega) c
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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

/-- The two largest cofactors cannot attain their separate maxima together. -/
theorem two_pair {m t : ℕ} (hm : 0 < m) (h : 2*m+2 < 100*10^t) :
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
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2000000 in
section

def firstTerms (s n : ℕ) := ((groups s).map fun g => digitProd (n/g)).sum

def cap (s _a _b : ℕ) : ℕ :=
  if s=1 then 72000 else if s=2 then 88000 else 324000

/-- The extra allowance is confined to the final two positions. -/
theorem cap_valid {n K s a b : ℕ} (ls : legal s) (sh : shape s n) (hn : 0<n)
    (hk : 5≤K) (hu : n<10^K) (_ha : a*10^(K-1)≤n) (_hb : n/scale s%10=b) :
    81000*firstTerms s n ≤ cap s a b * 9^K + (if n+2<10^K then 0 else 54000*9^K) := by
  have com : ∀ g ∈ groups s, digitProd (n/g) ≤ 9^K := fun g _ =>
    ordinary_le _ _ ((Nat.div_le_self ..).trans_lt hu)
  have all : 81000 * firstTerms s n ≤ 324000 * 9^K := by
    have h1 := ordinary_le n K hu
    have h2 := ordinary_le (n/2) K ((Nat.div_le_self ..).trans_lt hu)
    have h4 := ordinary_le (n/4) K ((Nat.div_le_self ..).trans_lt hu)
    have h8 := ordinary_le (n/8) K ((Nat.div_le_self ..).trans_lt hu)
    rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [firstTerms,groups] <;> omega
  obtain ⟨t,rfl⟩ : ∃ t,K=t+2 := ⟨K-2,by omega⟩
  rw [show t+2-1=t+1 by omega,pow_succ] at _ha
  norm_num [pow_add] at hu com all ⊢
  have h1 : digitProd n ≤ 81*9^t := by have := com 1 (by unfold groups; split_ifs <;> simp); rw [Nat.div_one] at this; omega
  have h2 : digitProd (n/2) ≤ 36*9^t := by
    have := initial_le (a:=5) (t:=t+1) (x:=n/2) (by decide) (by decide) (by rw [pow_succ]; omega)
    rw [pow_succ] at this; omega
  unfold cap
  split_ifs with i j k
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
end
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords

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

end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
set_option maxHeartbeats 2000000 in
section
variable {n w s t r L H e : ℕ}

theorem together_eq (ls : legal s) (f : ℕ → ℕ) :
    together (scale s) f = ((groups s).map f).sum := by
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [groups,scale,together,Nat.beq_eq,←Nat.add_assoc]

theorem first_le {k : ℕ} (ls : legal s) (hn : n < 10^k) : firstTerms s n ≤ 4*9^k := by
  have lim : ∀ g∈groups s, digitProd (n/g) ≤ 9^k :=
    fun _ _ => ordinary_le _ _ ((Nat.div_le_self ..).trans_lt hn)
  apply (List.sum_le_sum lim).trans
  rcases ls with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [groups] <;> omega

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

theorem univ_sound (ls : legal s) (hw : 1≤w) (hw' : w≤15) (hn : n<10^(15+e))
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
  · rw [Nat.mul_assoc,←pow_add]
    exact first_le ls ((Nat.div_le_self _ _).trans_lt hn)
end
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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

theorem tail_total (hk : 5≤K) (hk' : n<10^K) (hn : 0<n)
    (ls : legal s) (sh : shape s n) (ly : zone y)
    (hi : n<y*10^(K-1)) (hr : y ≤ R) :
    81000*rest s n R ≤ tailTotal s y R*9^K := by
  rw [tailTotal,together_eq ls,rest,←List.sum_map_mul_left,←List.sum_map_mul_right]
  refine List.sum_le_sum fun g hg => tail_sound hk hk' hn ls sh hg ly hi ?_
  exact hr.trans (Nat.le_mul_of_pos_left _ (factors ls hg).2.2.1)
end
end LongRecords

namespace LongRecords
open Finset
set_option maxHeartbeats 2000000 in
section

variable {s n K y R g T : ℕ}

def tinyTop (n R g : ℕ) := spanMax 16 0 (n/(g*R))

def cardTest (s n T : ℕ) :=
  Nat.blt (39*n) (s*(T+1)^4) || Nat.blt (6884*n) (s*(T+1)^5)

theorem row_limit (hk : 5≤K) (hk' : n<10^K) (hn : 0<n) (hn' : n<10^15)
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

theorem small_tail (hk : 5≤K) (hk' : n<10^K) (hn : 0<n) (hn' : n<10^15)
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
end LongRecords

namespace LongRecords

def band (a : ℕ) : ℕ :=
  if a=1 then 2 else if a≤3 then 4 else if a=4 then 5 else
  if a≤6 then 7 else if a≤8 then 9 else 10

def budget (s a : ℕ) : ℕ :=
  if s=5 then if a=1 then 22500 else if a<5 then 49500 else 67500
  else if s=16 then if a=1 then 36000 else 96000
  else if a=1 then 40500 else 108000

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

end LongRecords

namespace LongRecords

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
      if Nat.blt z.lo 15 && exactFit s a b z.p z.x z.t z.w z.lo i t then verify s a b f (nextCell z) u else none
    | .all i u =>
      if uniFit s a b z.p z.x z.t z.w z.lo i then some u else none
    | .fork high m i u =>
      if forkFit s a b z m i then
        across (fun d => verify s a b f (subCell z high d z.lo (forkTop z m))) 10 u
      else none

def verifyOK (s a b p x t w l h bits : ℕ) :=
  (verify s a b 32 ⟨p,x,t,w,l,h⟩ bits).isSome

end LongRecords

namespace LongRecords
set_option maxHeartbeats 1800000 in
section

structure Region (s a b n K : ℕ) : Prop where
  kl : 5 ≤ K
  np : 0 < n
  nk : n < 10^K
  ls : legal s
  sh : shape s n
  la : a*10^(K-1) ≤ n
  hi : n < band a*10^(K-1)
  dig : n/scale s%10 = b

/-- A cell ending at 15 includes every longer length. Only a
uniform check may discharge its final length. -/
structure Inside (s n K : ℕ) (z : Cell) : Prop where
  left : z.lo ≤ min K 15
  right : min K 15 ≤ z.hi
  gap : z.x+z.w ≤ z.lo
  low : 1 ≤ z.w
  top : n/10^(K-z.x) = z.p
  rem : n/scale s%10^z.w = z.t

def bonus (n K : ℕ) := if n+2 < 10^K then 0 else 54000*9^K

def Wins (s a n K : ℕ) : Prop :=
  81000*unitPart s n < budget s a*9^K + bonus n K

def lower (z : Cell) (j : ℕ) := z.p*10^(j-(z.x+z.w))
def upper (z : Cell) (j : ℕ) := (z.p+1)*10^(j-(z.x+z.w))-1

variable {s a b n K j w t L H e : ℕ} {z : Cell}

theorem band_zone (a : ℕ) : zone (band a) := by
  unfold zone band; split_ifs <;> omega

theorem Region.sz (C : Region s a b n K) (lim : K≤15) : n<10^15 :=
  C.nk.trans_le (Nat.pow_le_pow_right (by decide) lim)

theorem Region.dv (C : Region s a b n K) : scale s∣n :=
  (scale_facts C.ls).2.1.trans (sh_dvd C.sh)

theorem Inside.width (_C : Region s a b n K) (Z : Inside s n K z) : z.w≤15 := by
  have := Z.gap; have := Z.left; omega

theorem slice (C : Region s a b n K) (Z : Inside s n K z) (jl : z.lo≤j) (jh : j≤ min K 15) :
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
    unfold h; omega))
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

theorem joint_sound (C : Region s a b n K) (Z : Inside s n K z) (jl : z.lo≤j) (jh : j≤ min K 15) :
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
    have g : z.w+1≤15 := by omega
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
end LongRecords

namespace LongRecords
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
  have tail := tail_total C.kl C.nk C.np C.ls C.sh (band_zone a) C.hi ok.1
  have up := Nat.mul_lt_mul_of_pos_right ok.2 (by positivity : 0 < (9:ℕ)^e)
  rw [Nat.add_mul,Nat.mul_assoc (tailTotal ..),Nat.mul_assoc (budget ..),←pow_add,eq] at up
  unfold Wins
  exact (payment C eq ip base yes).trans_lt
    (Nat.add_lt_add_right (lt_of_le_of_lt (Nat.add_le_add_left tail _) up) _)

theorem fixed_sound (C : Region s a b n K) (lim : K≤15) {tiny : Bool}
    (ok : fixedFit s a b K i n tiny = true) : Wins s a n K := by
  have eq : K+0=K := rfl
  have base : firstTerms s n ≤ fixedSum (scale s) n*9^0 := by
    rw [fixed_eq C.ls ((C.sz lim).trans (by decide)),pow_zero,Nat.mul_one]
  have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ fixedBound (scale s) n r*9^0 :=
    fun r _ hd => by rw [pow_zero,Nat.mul_one]; exact fixed_bound C.ls (C.sz lim) hd
  unfold fixedFit at ok
  dsimp only at ok
  split_ifs at ok
  · simp only [Bool.and_eq_true,Nat.ble_eq] at ok
    have r : 0 < unitR i := by unfold unitR; omega
    have hl := small_tail C.kl C.nk C.np (C.sz lim) C.ls C.sh (band_zone a) C.hi r ok.2
    have u := payment C eq ok.1 base yes
    rw [pow_zero,Nat.mul_one] at u
    exact u.trans_lt (Nat.add_lt_add_right hl _)
  · exact table_sound C eq base yes ok

end
end LongRecords

namespace LongRecords
set_option maxHeartbeats 1800000 in
section
variable {s a b n K i j : ℕ} {z : Cell}

theorem uni_sound (C : Region s a b n K) (Z : Inside s n K z)
    (jl : z.lo ≤ j) (jh : j ≤ min K 15)
    (ok : uniFit s a b z.p z.x z.t z.w j i = true) : Wins s a n K := by
  obtain ⟨lo,hi,mx⟩ := slice C Z jl jh
  have big : n<10^(15+(K-j)) := C.nk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let F := univBound (scale s) (10^z.w) (lower z j) (upper z j) z.t
  have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ F r*9^(K-j) := fun _ co hr =>
    univ_sound (e:=K-j) C.ls Z.low (Inside.width C Z) big C.dv Z.rem co hr lo hi (mx.trans (by decide))
  exact table_sound C (Nat.add_sub_of_le (by omega : j≤K)) (joint_sound C Z jl jh) yes ok

theorem ex_sound (C : Region s a b n K) (Z : Inside s n K z) {tiny : Bool} (lim : K≤15)
    (ok : exactFit s a b z.p z.x z.t z.w K i tiny = true) : Wins s a n K := by
  obtain ⟨lo,hi,mx⟩ := slice C Z (Z.left.trans (min_le_left ..)) (by omega : K≤ min K 15)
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
    exact fixed_sound C lim ok
  · have yes : ∀ r, Nat.Coprime r 10 → r∣n → firstTerms s (n/r) ≤ f r*9^0 := by
      intro r co hr
      rw [pow_zero,Nat.mul_one]
      exact exact_sound C.ls Z.low (Inside.width C Z) (C.sz lim) C.dv Z.rem co hr lo hi mx
    have base := yes 1 (by decide) (one_dvd _)
    rw [Nat.div_one] at base
    exact table_sound C (show K+0=K from rfl) base yes ok

end
end LongRecords

namespace LongRecords
set_option maxHeartbeats 1800000 in
section
variable {s a b n K i j m z0 : ℕ} {z : Cell}

theorem sub_inside (Z : Inside s n K z) (high : Bool) (room : z.x+z.w < z.lo)
    (lo : z.lo ≤ j) (kl : j ≤ min K 15) (kh : min K 15 ≤ m) :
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
    Wins s a n K ∨ (z.x+z.w < z.lo ∧ min K 15 ≤ forkTop z m) := by
  simp only [forkFit,Bool.and_eq_true,Nat.blt_eq,Bool.or_eq_true,Nat.beq_eq] at fit
  by_cases em : m=0
  · exact Or.inr ⟨fit.1,by simpa [forkTop,em] using Z.right⟩
  by_cases big : z.lo+m ≤ min K 15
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
      · simp only [Bool.and_eq_true,Nat.blt_eq] at fit
        rcases eq_or_lt_of_le Z.left with eq|lt
        · have eqK : z.lo=K := by omega
          have cond := fit.2
          rw [eqK] at cond
          exact ex_sound C Z (by omega) cond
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
end LongRecords

namespace LongRecords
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
    by_cases lt : min K 15<k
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
end LongRecords

namespace LongRecords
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
    ⟨le_min C.kl (by decide : 5≤15),min_le_right ..,(by decide : 1+1≤5),le_rfl,eq,C.dig⟩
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

def Evaluated := ∀ {s n K : ℕ}, 5≤K → 10^(K-1)≤n → n<10^K →
    legal s → shape s n → Wins s (n/10^(K-1)) n K

theorem from_roots (verifyAll : ∀ s b, legal s → Allowed s b → Runs s b) : Evaluated := by
  intro s n K hk lo hi ls sh
  let a := n/10^(K-1)
  have P : 0 < (10:ℕ)^(K-1) := by positivity
  have la : 1 ≤ a := Nat.div_pos lo P
  have ua : a < 10 := by
    apply (Nat.div_lt_iff_lt_mul P).mpr
    rwa [←pow_succ',Nat.sub_add_cancel (by omega : 1≤K)]
  have ar : a < band a := by unfold band; split_ifs <;> omega
  have C : Region s a (n/scale s%10) n K :=
    ⟨hk,P.trans_le lo,hi,ls,sh,Nat.div_mul_le_self ..,(Nat.div_lt_iff_lt_mul P).mp ar,rfl⟩
  exact verifyAll _ _ ls (allowed_end ls sh) la (by omega) C rfl

end
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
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
end LongRecords

namespace LongRecords
set_option maxHeartbeats 2800000 in
section

def decade (K : ℕ) := ∀ n, 0<n → n<10^K →
  (n < 2*10^(K-1) → 81000*score n < 40500*9^K) ∧
  (n < 7*10^(K-1) → 81000*score n < 108000*9^K) ∧
  81000*score n < 162000*9^K

/-- The extra inequality for odd multiples of five is used when n ends
in zero. In the final two positions we only need the relaxed bound. -/
def guarded (K n : ℕ) :=
  (n < 2*10^(K-1) → 81000*score n < 40500*9^K) ∧
  (n < 5*10^(K-1) → 5∣n → ¬2∣n → 81000*score n < 67500*9^K) ∧
  81000*score n < 108000*9^K + bonus n K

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
    81000*score (n/16)<12000*9^K ∧
    (n<2*10^(K-1) → 81000*score (n/16)<4500*9^K) := by
  have a := (place (by omega : 1≤K)).1
  have b := (place (by omega : 1≤K-1)).1
  have z := prev (n/16) (by omega) (by omega)
  have r := z.2.1 (by omega)
  rw [(place (by omega : 1≤K)).2]
  refine ⟨by omega,fun h => ?_⟩
  have := z.1 (by omega); omega

theorem five_free (E : Evaluated) (hk : 5≤K) (prev : decade (K-1))
    (hn : 0<n) (hn' : n<10^K) (lo : 10^(K-1)≤n) (h : ¬5∣n) : guarded K n := by
  obtain ⟨s,ls,sh,ns⟩ := no_five h
  have low := E hk lo hn' ls sh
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
end LongRecords

namespace LongRecords
set_option maxHeartbeats 2200000 in
section

variable {K n : ℕ}

theorem first_decade : decade 4 := by
  intro n hp h
  have a := first_four hp h
  simp only [lowBudget,Nat.blt_eq] at a
  norm_num at a ⊢
  split_ifs at a <;> omega

theorem five_case (E : Evaluated) (hk : 5≤K) (prev : decade (K-1))
    (hn : 0<n) (hn' : n<10^K) (lo : 10^(K-1)≤n) (h : 5∣n) (odd : ¬2∣n)
    (ih : ∀ u, u<n → 0<u → guarded K u) : guarded K n := by
  have ls : legal 5 := by unfold legal; omega
  have sh : shape 5 n := by simp only [shape,if_true]; exact ⟨h,odd⟩
  have part := E hk lo hn' ls sh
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
    have z : bonus n K=0 := if_pos (by omega : n+2<10^K)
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

theorem extend_decade (E : Evaluated) (hk : 5≤K) (prev : decade (K-1)) :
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
      · exact five_case E hk prev hn small (by omega) f v useIH
    · exact five_free E hk prev hn small (by omega) f

theorem all_decades (E : Evaluated) (lo : 4≤K) : decade K := by
  induction K,lo using Nat.le_induction with
  | base => exact first_decade
  | succ k h ih =>
    intro n p t
    have prev : decade (k+1-1) := ih
    obtain ⟨a,_,u⟩ := extend_decade E (K:=k+1) (by omega) prev n p t
    have eq := (place (by omega : 1≤k+1)).1
    have big : 10000≤ (10:ℕ)^(k+1-1) := Nat.pow_le_pow_right (by decide : 0<10) (show 4≤k+1-1 by omega)
    unfold bonus at u
    exact ⟨a,fun _ => by split_ifs at u <;> omega,by split_ifs at u <;> omega⟩

theorem finish_upper (E : Evaluated) (hk : 5≤K) (hn : 0<n)
    (before : n<10^K-2) : 81*score n<108*9^K := by
  have prev : decade (K-1) := all_decades E (by omega)
  have last := (extend_decade E hk prev n hn (by omega)).2.2
  rw [bonus,if_pos (by omega : n+2<10^K)] at last
  omega
end
end LongRecords

namespace LongRecords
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
def c14 := cc 1 4 7 4 1 7 1 5 15 0x1047 (by decide +kernel)
def c15 := cc 1 4 9 4 1 9 1 5 15 0x1047 (by decide +kernel)
def c16 := cc 1 5 1 5 1 1 1 5 15 0x1067 (by decide +kernel)
def c17 := cc 1 5 3 5 1 3 1 5 15 0x1067 (by decide +kernel)
def c18 := cc 1 5 7 5 1 7 1 5 15 0x10a7 (by decide +kernel)
def c19 := cc 1 5 9 5 1 9 1 5 15 0x10e7 (by decide +kernel)
def c20 := cc 1 6 1 6 1 1 1 5 15 0x1047 (by decide +kernel)
def c21 := cc 1 6 3 6 1 3 1 5 15 0x1067 (by decide +kernel)
def c22 := cc 1 6 7 6 1 7 1 5 15 0x10c7 (by decide +kernel)
def c23 := cc 1 6 9 6 1 9 1 5 15 0x208e08e0ce0ce0ce0ce10e18e18e1ce0f (by decide +kernel)
def c24 := cc 1 7 1 7 1 1 1 5 15 0x10a7 (by decide +kernel)
def c25 := cc 1 7 3 7 1 3 1 5 15 0x10a7 (by decide +kernel)
def c26 := cc 1 7 7 7 1 7 1 5 15 0x20ce10e10e14e14e14e1ce24e1ce48e1f (by decide +kernel)
def c27 := cc 1 7 9 7 1 9 1 5 15 0x20ce10e14e14e14e18e1ce48e48e90e0f (by decide +kernel)
def c28 := cc 1 8 1 8 1 1 1 5 15 0x10a7 (by decide +kernel)
def c29 := cc 1 8 3 8 1 3 1 5 15 0x10c7 (by decide +kernel)
def c30 := cc 1 8 7 8 1 7 1 5 15 0x843843843863863873a838c39238438438438538538538c38c38c38438438438538538538c389230e30eccea083c1e0f (by decide +kernel)
def c31 := cc 1 8 9 8 1 9 1 5 15 0x210e10e14e14e18e1ce48ea0e0ce10e14e14e14e18e1ce30e30e90e0f0670870a70a70c70e7127487667064210a4290a4310e461206a0bc0bc1e1f (by decide +kernel)
def c32 := cc 1 9 1 9 1 1 1 5 15 0x10a7 (by decide +kernel)
def c33 := cc 1 9 3 9 1 3 1 5 15 0x10c7 (by decide +kernel)
def c34 := cc 1 9 7 9 1 7 1 5 15 0x421c29c29c31c31c41c71d69c29c29c29c31c31c41c51c51ca1dc9c1e14e14e14e18e18e18e28e38e50e108521485218862208a240c81b20bc1e1f (by decide +kernel)
def c35 := cc 1 9 9 9 1 9 1 5 15 0x429c29c29c31c51ca1c29c29c29c31c31c31c41ca1c51ca1c1e14e14e14e18e18e20e38ea0e50b93a82148521485218862208a238903a01f83c29c29c29c31c31c51c71d91c210a4290a4310c441144715a7205e108521486218882288e250ad3402f0f8538538538638638a38e3ad3d03b22108521486218882389035a581d00bc3e0f (by decide +kernel)
def c36 := cc 2 1 1 1 1 1 1 5 15 0x10a7 (by decide +kernel)
def c37 := cc 2 1 3 1 1 3 1 5 15 0x1107 (by decide +kernel)
def c38 := cc 2 1 7 1 1 7 1 5 15 0x208e10e08e10e10e14e14e2ce10e20e1f (by decide +kernel)
def c39 := cc 2 1 9 1 1 9 1 5 15 0x208e10e14e14e20e10e18e38e24e38e0f (by decide +kernel)
def c40 := cc 2 2 1 2 1 1 1 5 15 0x1047 (by decide +kernel)
def c41 := cc 2 2 3 2 1 3 1 5 15 0x1047 (by decide +kernel)
def c42 := cc 2 2 7 2 1 7 1 5 15 0x1047 (by decide +kernel)
def c43 := cc 2 2 9 2 1 9 1 5 15 0x1047 (by decide +kernel)
def c44 := cc 2 3 1 3 1 1 1 5 15 0x1047 (by decide +kernel)
def c45 := cc 2 3 3 3 1 3 1 5 15 0x1047 (by decide +kernel)
def c46 := cc 2 3 7 3 1 7 1 5 15 0x1047 (by decide +kernel)
def c47 := cc 2 3 9 3 1 9 1 5 15 0x1047 (by decide +kernel)
def c48 := cc 2 4 1 4 1 1 1 5 15 0x1067 (by decide +kernel)
def c49 := cc 2 4 3 4 1 3 1 5 15 0x1067 (by decide +kernel)
def c50 := cc 2 4 7 4 1 7 1 5 15 0x1087 (by decide +kernel)
def c51 := cc 2 4 9 4 1 9 1 5 15 0x1167 (by decide +kernel)
def c52 := cc 2 5 1 5 1 1 1 5 15 0x1147 (by decide +kernel)
def c53 := cc 2 5 3 5 1 3 1 5 15 0x210e14e1ce18e28e10e14e1ce1ce38e0f (by decide +kernel)
def c54 := cc 2 5 7 5 1 7 1 5 15 0x214e14e14e28e38e14e1ce1ce38e8ce0f (by decide +kernel)
def c55 := cc 2 5 9 5 1 9 1 5 15 0x8438638a38e39f3853873a33a338438538738738e38538738a38e38290621061c45ca30fc1e0f (by decide +kernel)
def c56 := cc 2 6 1 6 1 1 1 5 15 0x10e7 (by decide +kernel)
def c57 := cc 2 6 3 6 1 3 1 5 15 0x210e14e1ce1ce38e10e14e1ce28e7ce0f (by decide +kernel)
def c58 := cc 2 6 7 6 1 7 1 5 15 0x20ce10e14e14e14e18e18e1ce1ce38e1f (by decide +kernel)
def c59 := cc 2 6 9 6 1 9 1 5 15 0x10870870a70c70e71c71c73e75c70870a70e71c71e70a70e71c73874673841e1f (by decide +kernel)
def c60 := cc 2 7 1 7 1 1 1 5 15 0x218e1ce18e18e1ce1ce24e30e24e30e1f (by decide +kernel)
def c61 := cc 2 7 3 7 1 3 1 5 15 0x218e1ce48e48eb4e18e24e58eb4e18e1ce18e24e24e48e48e58e489e380310e44920650ad0bc3e0f (by decide +kernel)
def c62 := cc 2 7 7 7 1 7 1 5 15 0x439c61c49c91c91d69d21c31c39c49c91cf1c49c61c61d41c01c892248c280d985e0f4870c70e71272475071272472475a70072248c260cc1bc0bc1e1f (by decide +kernel)
def c63 := cc 2 7 9 7 1 9 1 5 15 0x439c61de1c31c39c39c49c61c91ca1cf1ca1c915a73c43e18e24e30e90e188390c2206306781f8638c3923ad39e218e1ce1ce12712461c48e40ca1cb4e80d69c0e4248912425a6d07e80c3e0f1877870c712712724724748728724569d21487b47785690f863893893923923ad3a438039124612c501bc0bde1c31c39c30e247283849c61c61347245e1d018490c2244909c1f80fd4183c3e18e24e48eb4f68f20bc224e68e0e424861162306f03f0c70e7093891c90e127187184a1c916674060e430891242707683f5060f0c7127123921c188490c2344b49e07e127247206b4e60c1c861122484e0c0b48fd41863849c49c48e48e4873c4f1d68ee0d99c124488f13c202e2c2588fec187e0183c1e0f (by decide +kernel)
def c64 := cc 2 8 1 8 1 1 1 5 15 0x224e24e1ce30e48e1ce24e1ce30e90e0f (by decide +kernel)
def c65 := cc 2 8 3 8 1 3 1 5 15 0x10c70c71272471872475a77875a6d1d690c70e724724748724431c39c91d69c0188724892258bc0bc1e1f (by decide +kernel)
def c66 := cc 2 8 7 8 1 7 1 5 15 0x449c91c61c39c49c49c91c91c910e71271272475a70787386389394392248e488938738c3ad3ad383c61d69cb1c31c49c49c61d69c39c61c91c91d69c91078738638939238939a3ad3ad3a839a21ce24e1272472d3849c91c61c4948724418861092184b4da0fd4183c3e0f (by decide +kernel)
def c67 := cc 2 8 9 8 1 9 1 5 15 0x10e70e7247b475070c71271872474870e71272874875a707863893943923922a0e588738c3a83a4392218872309225881985e0f0c71272475a700621c892489a2b42f12724750734401889230922a0e405f68f20b320f0c7127247244f1c910c431124914060b4178738c3a4396218872309227881685e18e18e1ce127187143943969cd15a70031124913c5e1b417b030f83c31c61d69cf166748431c49c61c90e0c41c849162484f03f0638c3943ad396205a5fc1b458183c49cf1c39c1ce18893861c491871238c248e2c724521c00c44918491505e05ea0c3e18e1ce187163941c24e24e24923922f0e80c1c849122484b4c80fd4183c31c49c50e487062124308b13c2f01f849ca1d69d0183909224490969901fa830c7127247243a41c1ce30e30a43a420e4248912425a5e07eb48638939239e39e1c1ce30e90ecceb48390c2344b480b4a09647e044583f0183e0183c1e1f (by decide +kernel)
def c68 := cc 2 9 1 9 1 1 1 5 15 0x218e18e28e28e38e38e38e50e50e50e1f (by decide +kernel)
def c69 := cc 2 9 3 9 1 3 1 5 15 0x441ca1e11e11d690c71c71c72876473a441ca1ca1d69c086bb220f1472871471471472c72871c451c71ca1cb1ca15072841e18e28e28e38e50e58e50a83b239d2a0e88c23a221f1071471c72872871c569ce90c4411c4712840c82fc878459184750431c28e2871d3991c28e208e39d3942e4e80c20871142504e4d00fd4183c3e0f (by decide +kernel)
def c70 := cc 2 9 7 9 1 7 1 5 15 0x11472873a71071071471c71c72872872c728511ca15072843e18e20e28e38e38e50e50ea0e50b239d200c4511c4a1406e42f0f9938838a38a38e38e39438e396394250e50e5087c41c51c51c71c71ca1c71d41cb1c0208a23894274ad0bc3e28e28e28e50e50ea0e5094394308ea0b23a2390f08b221f1471c72877270c428871142506841f943a8399210438871142406c83f0a21c440c80ca0f207e20e1c714451c50e389439c9d01a23a11d9150740e0322e0435a058187c1e0f (by decide +kernel)
def c71 := cc 2 9 9 9 1 9 2 5 15 0x11c7 (by decide +kernel)
def c72 := cc 2 9 9 9 1 19 2 5 15 0x15a7 (by decide +kernel)
def c73 := cc 2 9 9 9 1 29 2 5 15 0x220e28e50ec8ec8e28e38e50ec8e74c23a820f (by decide +kernel)
def c74 := cc 2 9 9 9 1 39 2 5 15 0x218e28e38e50e50e50b23992c8e64810d7a0611c87a05410322f90c221f (by decide +kernel)
def c75 := cc 2 9 9 9 1 49 2 5 15 0x218e28e38e88e74e5080311447128501c20be11d410c7147143911c188510e2284a09907e1471c7144c9ca1847504288711425a50881911fb0307863883851c5128728728541cc8e80e11c1888238992b482105ee0c0188a250a8320c0c88bc1f0c7147143a11c0645e110a39438e2c8e80c2087114250508810d1fb030c70a38a38a1ca12872d3a82c8e008238942a0c23902f84431144a1506110640bc18e147147143943969d41d08f08c238028942a0c2206f506422f0262c3fa0c3f20c1e1f (by decide +kernel)
def c76 := cc 2 9 9 9 1 59 2 5 15 0x1847 (by decide +kernel)
def c77 := cc 2 9 9 9 1 69 2 5 15 0x8838a3943943a838e39438e2c8e50b238510e22062c480e107e0f (by decide +kernel)
def c78 := cc 2 9 9 9 1 79 2 5 15 0x8a3943b93862104388711d2841fe43d02b4943a839420435e813a441c38e288a38a1c712872d3942a0e84750501b93a11d915061f1070e38a238e44720658e847406c8e0a21c45094139204347ea0e11d41063851c51147163943941ce9327423b22c8e00a250a22c8d0206445f20c3ee0c3e0f (by decide +kernel)
def c79 := cc 2 9 9 9 1 89 2 5 15 0x441ca1c71d41cb16471070a38a228e2871c728394250e64740688e00a238942a0b23082f5061fc87845911070e38a228e28720650e727406b4e00a238942a0b2204345ea0c3114471285c90420bc18e28e38e327323851c5128750744681d9100a250a22c8e4206445f40c1ee0c3e18e1471470e38a250e50728541c0104511c511506105ea0862288e250a8208417831c51ca1d41ce4e1471c71c511ca18475a40208e250a8390819117d0307b830f883871c51c74e58943a11d41b23831c51c71c64e5a70e3943a83a2340ec88051285116472103222fa060f706188a250a8308800868bc18e28e2872d3a81c38e58e50b93b220144a144591c840c88be81883871c51c58e50e647507010d7c8611c01c4a16472108ee87d11782b161f0242c1f60c3e1f (by decide +kernel)
def c80 := cc 2 9 9 9 1 99 3 5 15 0x1107 (by decide +kernel)
def c81 := cc 2 9 9 9 1 199 3 5 15 0x1287 (by decide +kernel)
def c82 := cc 2 9 9 9 1 299 3 5 15 0x4310a21c440c80ce43f (by decide +kernel)
def c83 := cc 2 9 9 9 1 399 3 5 15 0x8638a38e38b1cc8e107147144b1c81ad3a830821c450941393903f6060f (by decide +kernel)
def c84 := cc 2 9 9 9 1 499 3 5 15 0x431c51c50e64706214450941422021a3f08388250e38ad39830821c450941393903f60618e147147143943941d41507643c2390e0c70a38a1ca0ea070a3943a83c23c2214450941422037a83211f813160fd061f9060f (by decide +kernel)
def c85 := cc 2 9 9 9 1 599 3 5 15 0x1287 (by decide +kernel)
def c86 := cc 2 9 9 9 1 699 3 5 15 0x8510e2206306407083f (by decide +kernel)
def c87 := cc 2 9 9 9 1 799 3 5 15 0x431c28e28e28720638e5a730664e84764541b9380c8b810d7217061f (by decide +kernel)
def c88 := cc 2 9 9 9 1 899 3 5 15 0x441c38e38e3a72c4a1d08ec8a837270638a38e38b1cc8e1472875a7847644288a12227259081911fd0307b8306214450941423903f083871c51c64e589439c9d915a70051285116472103222fa0790e1070e38a38c9ca1ce4ea0e021af90c23831c511420062288e250a820f0041144a15061107871ca12840288e250a22c883d9100a250a22c8e420fc84038942c8e4211dd078477429a93c150b0f812161fb061f (by decide +kernel)
def c89 := cc 2 9 9 9 1 999 3 5 15 0x441c50e38e647406b4e0322e0435c85818310a2284a09c9c81f841c71ca1cc8ec870e39d396308ec8851142444c88086a0c847f40c31c51c50e507503871cb1d91d91021af90871142645908230b0fa23f0622c1e048583e818638838a38e3943969d69d40ee4e438028942a0c2204c5853517e830f841c71ca0e0c4288a1282725083f0821c4749c90131608ee3f0e3ad3a82144508e9322a07207f20c41c38e28e327287323b22b4e0a22848899164204347f90d03841c38e28e2c7287323a838086be4308e00e250b2390847743208bc23ba1f0542c3e0485863871ce9d08e104388e9392037a81908fc38ea0f90f4087114264590823ba1f447e0ac5871282a0411dd047743e88fc150b07812160fa061f (by decide +kernel)
def c90 := cm 2 9 9 9 1 99 2 5 15 5 0 0 0x1 false (by decide +kernel) c80 c81 c82 c83 c84 c85 c86 c87 c88 c89
def c91 := cm 2 9 9 9 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c71 c72 c73 c74 c75 c76 c77 c78 c79 c90
def c92 := cc 4 1 1 1 1 1 1 5 15 0x1287 (by decide +kernel)
def c93 := cc 4 1 3 1 1 3 1 5 15 0x214e18e24e20e28e14e20e28e24e28e0f (by decide +kernel)
def c94 := cc 4 1 7 1 1 7 1 5 15 0x8838938838938a38b38b39438e39a39421f (by decide +kernel)
def c95 := cc 4 1 9 1 1 9 1 5 15 0x8638938a38a39038838a38e38e39a39420f (by decide +kernel)
def c96 := cc 4 2 1 2 1 1 1 5 15 0x1047 (by decide +kernel)
def c97 := cc 4 2 3 2 1 3 1 5 15 0x1047 (by decide +kernel)
def c98 := cc 4 2 7 2 1 7 1 5 15 0x1087 (by decide +kernel)
def c99 := cc 4 2 9 2 1 9 1 5 15 0x1087 (by decide +kernel)
def c100 := cc 4 3 1 3 1 1 1 5 15 0x1047 (by decide +kernel)
def c101 := cc 4 3 3 3 1 3 1 5 15 0x1047 (by decide +kernel)
def c102 := cc 4 3 7 3 1 7 1 5 15 0x10c7 (by decide +kernel)
def c103 := cc 4 3 9 3 1 9 1 5 15 0x10c7 (by decide +kernel)
def c104 := cc 4 4 1 4 1 1 1 5 15 0x10c7 (by decide +kernel)
def c105 := cc 4 4 3 4 1 3 1 5 15 0x10a7 (by decide +kernel)
def c106 := cc 4 4 7 4 1 7 1 5 15 0x20ce14e0ce14e28e0ce18e0ce14e34e0f (by decide +kernel)
def c107 := cc 4 4 9 4 1 9 1 5 15 0x1327 (by decide +kernel)
def c108 := cc 4 5 1 5 1 1 1 5 15 0x21ce28e28e1ce38e1ce28e28e1ce48e0f (by decide +kernel)
def c109 := cc 4 5 3 5 1 3 1 5 15 0x218e1ce28e20e28e1ce1ce38e28e38e0f (by decide +kernel)
def c110 := cc 4 5 7 5 1 7 1 5 15 0x21ce28e28e3ce38e50e5ce8cf18e8c8838f38738e3800c238ae0bc41ce1c39c79ef1dc14641e1f (by decide +kernel)
def c111 := cc 4 5 9 5 1 9 1 5 15 0x10e71c71c71c75c70e73871c72e70e71c70e71472871c439c71c39c71c1c8106081a30fc1e0f (by decide +kernel)
def c112 := cc 4 6 1 6 1 1 1 5 15 0x21ce28e28e1ce38e1ce28e38e1ce38e0f (by decide +kernel)
def c113 := cc 4 6 3 6 1 3 1 5 15 0x21ce1ce38e20e38e1ce1ce38e28e38e0f (by decide +kernel)
def c114 := cc 4 6 7 6 1 7 1 5 15 0x8839438739c38638738738838a38e38e39c3a33a338e21f1474670e74671471e70e71c706206105ca30fc61ca1c510e71c78c71c41e0f (by decide +kernel)
def c115 := cc 4 6 9 6 1 9 1 5 15 0x10e72871471c770746451cf9c71ce1c31c39c39c51c51c71c71cb9c712874672e43e0f (by decide +kernel)
def c116 := cc 4 7 1 7 1 1 1 5 15 0x491cb1d41c91de1d411873476672471872471271a72472472474872c74872843e0f (by decide +kernel)
def c117 := cc 4 7 3 7 1 3 1 5 15 0x230e34eb4e48ea0e30e48eccea0a43ad3a420f (by decide +kernel)
def c118 := cc 4 7 7 7 1 7 1 5 15 0x278e24e30e30e48e48e58e58e489a392290ea0e4887c61c61c91c61c91c91cf1c91c6148728724569c3e2ce48f68e589a392208182065a0fc61cb1c91f07905994872440b4bc82cc83d21c61c91c61c91c91c61347244d1c6948734521c9100248d240de05e1f24718724718724748728491ca1c912472c7245e1cf1079438a209208185a1f8c3a4392224e24702882c43c0fc48e03483445a1f859c58e124122141480fc78e40c2482442d2f03f4060f2c71e4490348206b41f923849040c1835a1f8c38a1c61c50e3c72d39835a70490488707e03f01841e2480fc24e2471871238b1c90e78a43a41c0184f10cc2f00184f1b441018bdc187d4187c1e0f (by decide +kernel)
def c119 := cc 4 7 9 7 1 9 1 5 15 0x12477875a521c51c91c61c91c91cb1c91247244f1c912c72440079206b42f0f8c392392396392248e48a83962248d240c0240bc10330609017804920660c5a178a3891c61c48e40cb1c90e2c72c40914840b42f4060124915045017800915a6d05e0f87cb1c49cb1c61c91d21c9118734724461c492875a73c41eb4e908c39238c3943963a4394278ea0e58a4392368ef0ad21f18748724491d21cb102d2f68b3248e2482060819987e50e184103060e407e30e2c70c3941c0910b48f03f0d3969c48e3c8610488485987e60c49c48e30e247123969cd1cf0e5a70790908f040b48fe0187d4183c1e0f (by decide +kernel)
def c120 := cc 4 8 1 8 1 1 1 5 15 0x13c75a75a7484b1c91c69c610248184b43f2c72c72472475a724491c612871441e48eb4f68e909639238c392392392248e48e309e392258e34a4392209228a030780bc3e0f (by decide +kernel)
def c121 := cc 4 8 3 8 1 3 1 5 15 0x491c61c91cf1c91c91d21d41d69c49c91d41c91c91c49c91d21cb12472872441e1f (by decide +kernel)
def c122 := cc 4 8 7 8 1 7 2 5 15 0x569cf1 (by decide +kernel)
def c123 := cc 4 8 7 8 1 17 2 5 15 0x8938c392394392396392290e48a438d290e6881848182d05e1f (by decide +kernel)
def c124 := cc 4 8 7 8 1 27 2 5 15 0x1187 (by decide +kernel)
def c125 := cc 4 8 7 8 1 37 2 5 15 0x230e30e48e50e48e50e50e48a438d290e48ad39621f (by decide +kernel)
def c126 := cc 4 8 7 8 1 47 2 5 15 0x230e58e4889389248e40d99d018c382481842d2b43f0938b1cb4e48861c0690488f03f03d41cf102d2eccbc248e78e34893892b4e80c49c68e0920910a0c80fc2ce0490508501f859c78e0308484b41f81eb4e488f38b278e58893941c124122121781f891c68e3c849ca0e02c8344b41f81e0f (by decide +kernel)
def c127 := cc 4 8 7 8 1 57 2 5 15 0x569cf1 (by decide +kernel)
def c128 := cc 4 8 7 8 1 67 2 5 15 0x230e30e48e78e48e68e48a439220049184b15a17ad394368ecca821f (by decide +kernel)
def c129 := cc 4 8 7 8 1 77 2 5 15 0x1247 (by decide +kernel)
def c130 := cc 4 8 7 8 1 87 2 5 15 0x92392392230e58eb4e509239638c23ce48e2cad39220f (by decide +kernel)
def c131 := cc 4 8 7 8 1 97 2 5 15 0x8c39239238c2a0e689638c2b4e68da3bc29081697785691270c3861c48e309238d1ca0e00248d2a0bc0bd01ad39220492454105a0bc1f34703082442d0fc30e24a4396224e24702885045a0fc58e58ad3962a08a38a1c248244282b41f8d1d20e07c033c70920610b49e07e187243849c30e249238d1c58e5a72c5e1c09250a42078178030ad23c05e2475070938f1c0b10908070c7e2475a70c3a4389214449184588611e2588d2488003c09250a420078030ad201e00249620b450782d141c297c0b8b07e030f81e1f (by decide +kernel)
def c132 := cm 4 8 7 8 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c122 c123 c124 c125 c126 c127 c128 c129 c130 c131
def c133 := cc 4 8 9 8 1 9 1 5 15 0x11e72472c778748569c61c91c61c91cd1c911872871872471a541c1e30e50e488c39238d20124612c448178c39638c248e58e30a439220f1872c71e469cd1c7900184b166179239a396248e0049184b148178012481a03b41783c61cf1c911872472444920660c0480bc61d21c791a72c71a4592c402d05e0f1875a72c491d21c91127123969c48e40c0d20b11687e80c49c58e1241221212d0fc48e0920910b4c80fc0f247049184b10330bc91c1248196205a178c3921c30e309a39620910a08f03f50630e5a70c3921c1641621e102d23f03c1e1f (by decide +kernel)
def c134 := cc 4 9 1 9 1 1 1 5 15 0x274ec8e74e43b2308e38e38e50e50e74e64e5094394288e50a83992a0e5087ca1e11d411c7144c9c71cb1d41ca12c732728471ce9c3882060b1641f83e11c71ca1ca1ce9ca1c715072c4b1c715072c541ca16473a43e0f (by decide +kernel)
def c135 := cc 4 9 3 9 1 3 1 5 15 0x4a1d41cb1e11d91c71ca1ca1c7128744728471ca1d11ca12c728541cc907b23a2238e50e88e509638e2a0e508e3943a8394288e508389033060641783e11d691c7287447284b1ca10020658a80bc71cb1d41cc944728400e240cc1b20bc1e1f (by decide +kernel)
def c136 := cc 4 9 7 9 1 7 2 5 15 0x591d41 (by decide +kernel)
def c137 := cc 4 9 7 9 1 17 2 5 15 0x8e38e39439438e2c8ec8e50ad396308e58e43b22e4800e260f205e1f (by decide +kernel)
def c138 := cc 4 9 7 9 1 27 2 5 15 0x1287 (by decide +kernel)
def c139 := cc 4 9 7 9 1 37 2 5 15 0x4a1ca1ca1cc9ca14472840071206c82f5072c5c9cb100b240cc19902f0020660f205e1f (by decide +kernel)
def c140 := cc 4 9 7 9 1 47 2 5 15 0x250e50e74ea0e50807120660c6417810d7a059114481a0301902f1c719381c42221c87e2c7284818284282390fd418e3911c2882c4322a01f941c1c4162191c81f81e38e4470a20a10c8b207e5070510588646107e1c71a541cc1e43d02a0b835070224222640fc0f1c728382842d200c88fca0e0508644021a3f0e3991c38ea0e1a71d381421913207e1c72d3871d41cc90e211119081911fd0307969d1130650e5070e3941d90e2872d3871c7164744438844464206447f20c1ee0c1e1f (by decide +kernel)
def c141 := cc 4 9 7 9 1 57 2 5 15 0x611d41 (by decide +kernel)
def c142 := cc 4 9 7 9 1 67 2 5 15 0x11c72873273a728569ca100288e260f205e349030064178289033060c81781917a04e90322f08b921f (by decide +kernel)
def c143 := cc 4 9 7 9 1 77 2 5 15 0x15a7 (by decide +kernel)
def c144 := cc 4 9 7 9 1 87 2 5 15 0x12872872873a728511c718473a591ca1c8764541c87725110322f40b221f (by decide +kernel)
def c145 := cc 4 9 7 90 2 97 2 5 15 0x1287 (by decide +kernel)
def c146 := cc 4 9 7 91 2 97 2 5 15 0x4c9ca1 (by decide +kernel)
def c147 := cc 4 9 7 92 2 97 2 5 15 0x4c9ca1 (by decide +kernel)
def c148 := cc 4 9 7 93 2 97 2 5 15 0x107120640c0e42f (by decide +kernel)
def c149 := cc 4 9 7 94 2 97 2 5 15 0x40389831902f (by decide +kernel)
def c150 := cc 4 9 7 95 2 97 2 5 15 0x943941c38e44702c4222420fc50e6471438e2a0e60c0c8b810d7216060f (by decide +kernel)
def c151 := cc 4 9 7 96 2 97 2 5 15 0x810d784511 (by decide +kernel)
def c152 := cc 4 9 7 97 2 97 2 5 15 0x4a1cc8e2875073060a10e4804347ec0cc9c2c8284222641f8a1cc8e1a71438e38b1c64e5a744541d40e847001c511c840c88be4187c0f (by decide +kernel)
def c153 := cc 4 9 7 98 2 97 2 5 15 0x471c38e28728396274e509c9c0284c91082f001c4c9647205ea0c715a403205e287323871d41d11058b220023e2fa0650e6470e3941c07d5c0c8a047d03c1f (by decide +kernel)
def c154 := cc 4 9 7 99 2 97 2 5 15 0x250e3881c42222107e2870284222320fc38e88e0a10b48c81f8c9c0a10c89403f0e3941c28832464203223f2839921c428232103223f9060f193942144192191640fc50e40c388324393903f50638e287284a1ca0e5a7001c4c9846805f08b9380c8be420322e064572438e287287223941d08ee4b2381c511c841902f00a1644010d178a1d69c38ea0e0322e287727143b93b22288a1284711922c400713259107b2238a22000f038a2390801e0142c880780142c883e941e0fa50c825f07d283c100b0f811161fa060f (by decide +kernel)
def c155 := cm 4 9 7 9 1 97 2 5 15 5 0 0 0x1 true (by decide +kernel) c145 c146 c147 c148 c149 c150 c151 c152 c153 c154
def c156 := cm 4 9 7 9 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c136 c137 c138 c139 c140 c141 c142 c143 c144 c155
def c157 := cc 4 9 9 9 1 9 2 5 15 0x1647 (by decide +kernel)
def c158 := cc 4 9 9 9 1 19 2 5 15 0x238e50e3883883061907e50ec8e588e39439422882060c19c87e50e1c4103060f207e0f (by decide +kernel)
def c159 := cc 4 9 9 9 1 29 2 5 15 0x238e50e50e389438e258e508e396396394264e50a239420f (by decide +kernel)
def c160 := cc 4 9 9 9 1 39 2 5 15 0x11c72872873a7284c9cb164732541cb1040cc183205e014481a031c85f90f08b221f (by decide +kernel)
def c161 := cc 4 9 9 9 1 49 2 5 15 0x1287327284a1ca1040c8181905e0144819831905e0645f216445120680c0640bc71cc9c0e21110c83f22398305085a4841fa831c74470d20a10c8a107e50708908888440c88fc0f1c71c71c4a1c64e4472d39836470014288b20bc2c942b48064178142c883205ec0c3e38e287143969d018051284e91105e002859184178512859100c82f0326110019117b83c87c87210d38e9c0050ad3082f283800c9847205e1c7507001c4e9a040c88bcc8eb48e38a1ca1c88e3a7393b2288ea0732380142b4814d40de8bc090b0fd830783e1f (by decide +kernel)
def c162 := cc 4 9 9 9 1 59 2 5 15 0x611d69 (by decide +kernel)
def c163 := cc 4 9 9 9 1 69 2 5 15 0x943a8394250e64e5082060c19403f287647324e9d41ce90322f40c220f (by decide +kernel)
def c164 := cc 4 9 9 9 1 79 2 5 15 0x238e2894394396391250e38a8396250e38a8396274e38ad39621f (by decide +kernel)
def c165 := cc 4 9 9 9 1 89 2 5 15 0x4a1d11ca13a76473240c8be42c8993b2399264e50e43b22a08e38a1c81943911c74e847306a0e0e20b10b4c20fce4e64850850442206447ea0c3e0f (by decide +kernel)
def c166 := cc 4 9 9 9 1 99 3 5 15 0x1287 (by decide +kernel)
def c167 := cc 4 9 9 9 1 199 3 5 15 0x840c1831903f (by decide +kernel)
def c168 := cc 4 9 9 9 1 299 3 5 15 0x4c9ca1 (by decide +kernel)
def c169 := cc 4 9 9 9 1 399 3 5 15 0x82061019903f (by decide +kernel)
def c170 := cc 4 9 9 9 1 499 3 5 15 0x8e38a1c50e507306c8e0508644841f82c82842d2c83f01917845c18690748907903f0d38e9d08e4470324422640fc38ea0e1c41d2281640fcb4ea08a10b480242c1f48fe8183c1f (by decide +kernel)
def c171 := cc 4 9 9 9 1 599 3 5 15 0x4c9ca1 (by decide +kernel)
def c172 := cc 4 9 9 9 1 699 3 5 15 0x471c64e1c71a4c9c818284282390fd41943941c38e50707106486440868fc0f (by decide +kernel)
def c173 := cc 4 9 9 9 1 799 3 5 15 0x541cc9 (by decide +kernel)
def c174 := cc 4 9 9 9 1 899 3 5 15 0x471c58e287206a0e60c1421691c87ea0ca1ca0e2870710508505907e142141120c0c88fc0f (by decide +kernel)
def c175 := cc 4 9 9 9 1 999 3 5 15 0x4a1c1121110c83f1639030508644841fa831c71438a1c88ea0a83991cc8e0648844a01fd030d20e9140c20fc1410048580c847e0f8131664e1a4162191500fc88e03eafbce421c714394250e507283b21e01b23859142508e23245083882c42d21f5a4a108908888443e03884440f85085a4014d43e048581f52f8142191008f8fc38e507143ad3828200a6a01911f8a1dc9c58e50e43c2238e2c7287283911d40ec8e0322ec870e3941c50eb4e0322e287647163d038a110881a22c7d08fc420b0785d161f07e2c1e084587c0f (by decide +kernel)
def c176 := cm 4 9 9 9 1 99 2 5 15 5 0 0 0x1 false (by decide +kernel) c166 c167 c168 c169 c170 c171 c172 c173 c174 c175
def c177 := cm 4 9 9 9 1 9 1 5 15 5 0 0 0x1 false (by decide +kernel) c157 c158 c159 c160 c161 c162 c163 c164 c165 c176
def c178 := cc 8 1 1 1 1 1 1 5 15 0x228e50e38e2ce38e28e50e38e2ce40e0f (by decide +kernel)
def c179 := cc 8 1 3 1 1 3 1 5 15 0x228e28e38e38e38e28e28e38e40e38e0f (by decide +kernel)
def c180 := cc 8 1 7 1 1 7 1 5 15 0x22ce38e28e50e68e508b38e38a3943e439420f (by decide +kernel)
def c181 := cc 8 1 9 1 1 9 1 5 15 0x228e38e2ce2ce50e28e38e38e38e68e0f (by decide +kernel)
def c182 := cc 8 2 1 2 1 1 1 5 15 0x1107 (by decide +kernel)
def c183 := cc 8 2 3 2 1 3 1 5 15 0x10c7 (by decide +kernel)
def c184 := cc 8 2 7 2 1 7 1 5 15 0x1107 (by decide +kernel)
def c185 := cc 8 2 9 2 1 9 1 5 15 0x10c7 (by decide +kernel)
def c186 := cc 8 3 1 3 1 1 1 5 15 0x1127 (by decide +kernel)
def c187 := cc 8 3 3 3 1 3 1 5 15 0x10c7 (by decide +kernel)
def c188 := cc 8 3 7 3 1 7 1 5 15 0x1207 (by decide +kernel)
def c189 := cc 8 3 9 3 1 9 1 5 15 0x1107 (by decide +kernel)
def c190 := cc 8 4 1 4 1 1 1 5 15 0x218e44e28e28e28e18e44e28e28e28e0f (by decide +kernel)
def c191 := cc 8 4 3 4 1 3 1 5 15 0x12c7 (by decide +kernel)
def c192 := cc 8 4 7 4 1 7 1 5 15 0x218e18e18e18e28e28e28e50e2ce38e1f (by decide +kernel)
def c193 := cc 8 4 9 4 1 9 1 5 15 0x1327 (by decide +kernel)
def c194 := cc 8 5 1 5 1 1 1 5 15 0x238f18e8ca839c3a338e3c63a82b8e70e8ce0f (by decide +kernel)
def c195 := cc 8 5 3 5 1 3 1 5 15 0x238e38e8ce7ce5ce38e38e8ce8ce70e0f (by decide +kernel)
def c196 := cc 8 5 7 5 1 7 1 5 15 0x11c72e72e75073e75c73e75c7707464b9c91c318e3a338835c710650e1cca1c418e3a3397203990303a0bc1e1f (by decide +kernel)
def c197 := cc 8 5 9 5 1 9 1 5 15 0x238e5ce48e38eb8e48e70e70e48ee0e0f (by decide +kernel)
def c198 := cc 8 6 1 6 1 1 1 5 15 0x471c51c319f38833e71c491c398e38c38630040c7c3f3e7244a1c318e383dc1d19ce1c61c79c398e38a3a339034671c479c711c71474670e68ce18c1f18e8ce7ce0f (by decide +kernel)
def c199 := cc 8 6 3 6 1 3 1 5 15 0x238e38e8ce7ce70e38e38ea0e8ce7ce0f (by decide +kernel)
def c200 := cc 8 6 7 6 1 7 1 5 15 0x11c72873e73873e75075c71e71c71c73e71c4f9c712471c718471c0732060461781c48181185e0f2472471c73e70e68ce388e38a238e288e3a338e28ce3883ca1c79c711c700419031405e00a240c70179238a250e388e3ae38e318e40c1e1f (by decide +kernel)
def c201 := cc 8 6 9 6 1 9 1 5 15 0x8f3943973923ae39739c39f3973b839c20f (by decide +kernel)
def c202 := cc 8 7 1 7 1 1 1 5 15 0x4b1c91c39bc3903907206a0e40cb1c8192388378720720e40c41802065a1f9639220f247667206cce40d41c819e39032475a7206f0e40d41ca13c72c41f68ea0da3bc290963a8390328710648ef0e40ed1de1206a0e40cb1c819438730040cf03fc87665690794396390328710678e40d21ca15a7206b4e40d99c818010640ccc2fb472061fb475a4b1c419638832c710658e20d99c819639032c720668e3c9639222060081bc0fc1e0f (by decide +kernel)
def c203 := cc 8 7 3 7 1 3 1 5 15 0xa83bc3a43ad3c83c83a82f0ea09239238835a7206a0e58a4392250e58eb4e40d69c81ad383ed1e415a4b1c91c41b339035a720690e40cb1cd1d99c81b339620040c81ad0bc1e1f (by decide +kernel)
def c204 := cc 8 7 7 7 1 7 1 5 15 0x19075a641d6948728710650e20ed1c81b3390366720658e40cb1c81f839030e600819987e2060081bc0fc1e58e20ca1c81da3bc240de1c81bc390334720658e40fc1ed130640c0103480fc40c0103901f83ed1d69287244f1c819238832c720658e48a439033c7206b4e40c00832064817b339030fad39438835a72c720690e40d41c41820640c0f02f66720768ecc90390766481a83921c50e247483a032439624873c458e2c72062440303f01f9830787cd1c4180103206b42f2c7206a0e40d41c81820640c1202f78720678e50941c50e2c709100a0e407e50728392240cb1c91163ad1d0181f68ecc9032c72d3903287283941cf0e5a73c568e80cf0e50891122244489411a2484488b134400d19641ec0c16893d0187c3e0f (by decide +kernel)
def c205 := cc 8 7 9 7 1 9 1 5 15 0x2b4ecce90ad3b33923883347206cce40d21c81b3390328720678e40de1c819030040ca03f1030040de07e0f667b475a5e1d21787484b1c41a839032c720678e40e41c819e39035a720690e50ad396205a5e417841e0f (by decide +kernel)
def c206 := cc 8 8 1 8 1 1 1 5 15 0x1507287244610060d683f02d2eccbc2cce40cb1c69287186d1c818169778481b339032c72060f24718401833c0fc3480207203f5a71e521c7924778720720e40d69c81a439030794392250e1a40103501fa838c290e40c91c6124718541c81a839034872060f2871e4b1cb1c81a438c250e309e3922a0e40d21c81a838d21e48180781787d21c91c612471a4f1c915a720690e40d99c818020640d682fb4720690e40c91c48e667244f0e48921c50e2473339e27874840f50724450e40c91c3080506781f83c80607683f2439222c71239e1cd17839620787c81802065a1f9e392248e30c83903b47206cce40cf1c81923c83903b475a48183d21c91487244a1c692c75a720690e40d21c819438d258eb4e40c1e50e309639638c2b4e58e3c9e38f2a0e40d21c91507206f0e40c3e0f (by decide +kernel)
def c207 := cc 8 8 3 8 1 3 1 5 15 0x15a75a72c71840103330fc3080206f03f48720678e3c9438c2cce40de1c81a439033c72060f2c73472443c80206903f50718521c61247184d1c61507206a0e40d21c8183ed1d415a75a7247184b1cb1c913c720678e3ca439030040c819685eb4e40d99c81da39030fa8394290e489438d290e40d41c795071e521c819438c290e30a8390307da3a820f (by decide +kernel)
def c208 := cc 8 8 7 8 1 7 1 5 15 0x9639030040cb43f487284f1c792c720650eb4e40d21c819e39032c71e41f20eb4ad396392218400d2503fc87665997871e599c819638d258e34f83bc240de1c81b3390307a4394258e05a5de1906d1c81b339034871e491c818169778481bc3ad240d99c8183cb1c912c7244b1d69c795071e4d1c819638c248e30ad39035072060fb475a569cb1ca1c613c71e541ca1487206b4e40d99c81800f240e405f68e40c0b4bf13209030f9639439033c71e40c240c0a02f3c7206b4e40d99c8180103207682fb4766481ad396250720668e287783bc320969c912439222c724450ef07b44f103c3e0f (by decide +kernel)
def c209 := cc 8 8 9 8 1 9 1 5 15 0x569de1d21787667287244d1c910c20081ad0fd21c615a720650e349a38d2cce40d21c81ad390307b33bc3a82f0e90b339639221840103501f9638f258e30bc39032c7206b4e40cb1c692c7206f0e40c1e0f (by decide +kernel)
def c210 := cc 8 9 1 9 1 1 2 5 15 0x1647 (by decide +kernel)
def c211 := cc 8 9 1 9 1 11 2 5 15 0x12871c4c9c81b23b2390372720790e40c7130601902f287393a82727504c1b238c9ca11439c9ca139394250728464e5081e50e8473a508e64969cb120664e508a1c3880645083f08900c0e107e64719394207943b21ca150396264728488e50903287643b03643ad272728381e1f (by decide +kernel)
def c212 := cc 8 9 1 9 1 21 2 5 15 0x128720790f08983021af089832060081a107e2060081b20fca1c71c8784481810d784481c239036472060f (by decide +kernel)
def c213 := cc 8 9 1 9 1 31 2 5 15 0x511c8196390372720640c0103390fd91cc932720664e40dc9c81b939037272060f (by decide +kernel)
def c214 := cc 8 9 1 9 1 41 2 5 15 0x4a1c819d39033a7206a0e50a83903647206a0e40c40c81807217b939038472061f (by decide +kernel)
def c215 := cc 8 9 1 9 1 51 2 5 15 0x1647 (by decide +kernel)
def c216 := cc 8 9 1 9 1 61 2 5 15 0x258e50993903507206c8e40c00e240ce42fc8772481e439035a71939032870e20181a107e1420141c20fcb4e327143a11cc9423a2207a8394232728450e40e11d41a03a075066472238a1d08e50a81cb103d91c64e508a1d90e888086ba8280d69cc919396228711201c1b207e14201c1810d1f81e1f (by decide +kernel)
def c217 := cc 8 9 1 9 1 71 2 5 15 0x4c9d11c81a839036472060081903320be81c81d039030322f08903647223942287206e4ea0983847504c8e4472c450e72728508e5081e50e2c7193911ca1323991cc8e64a11cc940600a1706a017b21dc183e1f (by decide +kernel)
def c218 := cc 8 9 1 9 1 81 2 5 15 0x2c8e40d91c81a2394258e5088180207083f647206c8e40d11c819939038472060f (by decide +kernel)
def c219 := cc 8 9 1 9 1 91 2 5 15 0x258e38a2394274e40d41c81a839030020640dc85ea0e40dc9c81b93903040c8182105e1f (by decide +kernel)
def c220 := cm 8 9 1 9 1 1 1 5 15 5 0 0 0x1 false (by decide +kernel) c210 c211 c212 c213 c214 c215 c216 c217 c218 c219
def c221 := cc 8 9 3 9 1 3 1 5 15 0x164764772784750721d692871c4c9c81b239035a7206b4e40cb1c819939036472060040c81ad0bd69cc90796394264e40c8180320bd41c81a839032c720650e38b239035a7206a0e40c1e64e40cc9c81c2390364732440c8180641799390332720708e40d91c81b23903079939032c720708e40d91c81b23903327284c9ca108190302805ee4e40d91c8183cb1c8194390384764481b2390364720658e40ca1c81e43903040c8181c85e0819030390bc1e1f (by decide +kernel)
def c222 := cc 8 9 7 9 1 7 2 5 15 0x9438e2e4e40d91c81ad3962a0e509438e2e4e40d91c81ad39035072060f (by decide +kernel)
def c223 := cc 8 9 7 9 1 17 2 5 15 0x250e38a83903847206b4e5088180206c83f2c7206a0e40e11c81b239036472060f (by decide +kernel)
def c224 := cc 8 9 7 9 1 27 2 5 15 0x1727 (by decide +kernel)
def c225 := cc 8 9 7 9 1 37 2 5 15 0xa8390350720650ea0750684750680c8900889687e14201115a1f8a1d40e50a11cc92d39625a72c40fc8772591c8764569507206a0e40d69cc932390328714201c1b207e14201c1e40fcb4e50941ca1163b21d41643a8207e43b9240f21dc92060f (by decide +kernel)
def c226 := cc 8 9 7 9 1 47 2 5 15 0x274e40d91c81b2390300819033205f40e40cc9c89193a11d4132394264732464e508c9d08ea0c5080506641fa11c8183f21c8199394232720740ee0d419420141320fc2840283721f8c9c891d3b21d113239928475040f32728458e847444c8e7498364744464e508c9c2840383841f991ca1323942079939423272840645c086aa0a11d11503a8280cc9ca11d39920322e04358062840303420fc2c40383c81f81e1f (by decide +kernel)
def c227 := cc 8 9 7 9 1 57 2 5 15 0x541c81a239032872248180206841f88180206c83f50720688e40cb1c81c239037272060f (by decide +kernel)
def c228 := cc 8 9 7 9 1 67 2 5 15 0x4c9ca150720688e40d91c818020640cb42f847206b4e40e11c81840c8180c82f8473061f (by decide +kernel)
def c229 := cc 8 9 7 9 1 77 2 5 15 0x1847 (by decide +kernel)
def c230 := cc 8 9 7 9 1 87 2 5 15 0x340e40e11c81a83962a0e50a2394232728481810d7c85c1a832840303420fc2840303841f911ca1193942029af90a034239928474440fc8720708e40d69c81a839032c71d3962447284c8e64991ca10a100c0e107e60e11d41010d75040435cb11438c9cb1327283941ca13939c9d40ea0a81cc90014390819117c830f83e0f (by decide +kernel)
def c231 := cc 8 9 7 9 1 97 2 5 15 0xe43b9240f21e11306b4e6488180206c83f32728396240d69c2840282e43f323a82021af08a827272840645e11a040435d818c9c64e508086bad264744508ea0b833271d38086bd0284750381ee0c3f90f089030322f08903647206c8e40cc9c89323969d08ea09c9ca101917c8721506e4ea080c8be42a0d90ee49922872839d264e50991cb4e5081630882805e6475040435d91643992284748a1162724a099119214200e90f9d23a40019143e048583e927d030f83e0f (by decide +kernel)
def c232 := cm 8 9 7 9 1 7 1 5 15 5 0 0 0x1 false (by decide +kernel) c222 c223 c224 c225 c226 c227 c228 c229 c230 c231
def c233 := cc 8 9 9 9 1 9 1 5 15 0xc23ad258e40d41c81ad390320600818c87ec8e589638e2a0e40d91c819d39036472060f84750611d41327206a0e40e81cc19030040cc83fa6764569327206b4e40f21c81b93903021aee490307c23ad258e40d69c8199391240c0103280fc40c0103641f9939035a720664e40d69c81b2390307e43a8390ea0a8390384720688e50ad39920435e1184569c81c23903507206c8e40cc9cb12d3a2240cc9c88e6486480707083f1d39425a72c464e50941cb1503a8303c1e0f (by decide +kernel)
def c234 := cc 16 1 2 1 1 2 1 5 15 0x220e38e68e508b38b38838e3a8394238e40e0f (by decide +kernel)
def c235 := cc 16 1 4 1 1 4 1 5 15 0x220e20e50e28e50e20e28e50e388a39439420f (by decide +kernel)
def c236 := cc 16 1 6 1 1 6 1 5 15 0x220e38e20e50e409438e228e38e20ea0e509439020f (by decide +kernel)
def c237 := cc 16 1 8 1 1 8 1 5 15 0x22ce28e20e28e40e38e28e20e28e50e0f (by decide +kernel)
def c238 := cc 16 2 2 2 1 2 1 5 15 0x1087 (by decide +kernel)
def c239 := cc 16 2 4 2 1 4 1 5 15 0x1087 (by decide +kernel)
def c240 := cc 16 2 6 2 1 6 1 5 15 0x10c7 (by decide +kernel)
def c241 := cc 16 2 8 2 1 8 1 5 15 0x10a7 (by decide +kernel)
def c242 := cc 16 3 2 3 1 2 1 5 15 0x1107 (by decide +kernel)
def c243 := cc 16 3 4 3 1 4 1 5 15 0x1087 (by decide +kernel)
def c244 := cc 16 3 6 3 1 6 1 5 15 0x1147 (by decide +kernel)
def c245 := cc 16 3 8 3 1 8 1 5 15 0x10c7 (by decide +kernel)
def c246 := cc 16 4 2 4 1 2 1 5 15 0x214e28e34e18e18e14e28e34e20e18e0f (by decide +kernel)
def c247 := cc 16 4 4 4 1 4 1 5 15 0x1327 (by decide +kernel)
def c248 := cc 16 4 6 4 1 6 1 5 15 0x210e14e14e18e18e20e28e50e2ce50e1f (by decide +kernel)
def c249 := cc 16 4 8 4 1 8 1 5 15 0x218e14e10e14e28e18e14e14e14e28e0f (by decide +kernel)
def c250 := cc 16 5 2 5 1 2 1 5 15 0x11c75c738451c71c71c91c318e39438631c71c4e1c419c38635c71061f5c74671c78c746451c71c71c91c318f39438831c70c670e18c0c620c03817ae39030fae39c2b8e0f (by decide +kernel)
def c251 := cc 16 5 4 5 1 4 1 5 15 0x8e38e3ae3923a338e38e3ae39c270eb8e0f (by decide +kernel)
def c252 := cc 16 5 6 5 1 6 1 5 15 0x4b9d19c71c51c51c31a838833871e491c711471c75c70c670e18c91c3183c51c51c318e38e38a23ce3ce18c79c3197392270e20d71c4187d19d71c71ce1c398e38631471c70630040d707e7ce18c79c318a38e3c63883078f38632470c638e28e0c60081a80fc91c319438631c71470c6b8e20c1e0f (by decide +kernel)
def c253 := cc 16 5 8 5 1 8 1 5 15 0x519c79c71c71d71ca15c73871c72e71471c71c71e71c72471c71c70c648e18d41c3e0f (by decide +kernel)
def c254 := cc 16 6 2 6 1 2 1 5 15 0x230e38e70e48e8ceb8e5cc639f230e70e1cce1c399238e38a387270e389c38e25ce38e0f1c700723c838179f394238e1cc71c51c393e714519c511c714471c1e38e8ce40dc1c819238e23ce388e3a83883707144a1c512471441e1f (by decide +kernel)
def c255 := cc 16 6 4 6 1 4 1 5 15 0x8e38e3ae39c39f38e3923ba39428ceb8e0f (by decide +kernel)
def c256 := cc 16 6 6 6 1 6 1 5 15 0x8c38e39c39c3ae3ae39c318e708e38e3893a338e27ce309238e38a3a839728ce5c83c91c71c49d71c39a338731e70e638e28f18e40d19c71078e38a238e28f18ea0ae20073206380bc91c398e38a3811975c4718c71c41e1f (by decide +kernel)
def c257 := cc 16 6 8 6 1 8 1 5 15 0x519c91c71c71e31d7146519ce13e72471e71471470c638e3ce38e3ce38e1cd19ce1c714671c43e0f (by decide +kernel)
def c258 := cc 16 7 2 7 1 2 2 5 15 0x1507 (by decide +kernel)
def c259 := cc 16 7 2 7 1 12 2 5 15 0x923da3ad220de1c81a4388348720648f2cecc90378720690e48a439220f (by decide +kernel)
def c260 := cc 16 7 2 7 1 22 2 5 15 0x1247b4778481da3b3240d21c41bc3903247b4778481da3bc240d21cb11030040e407e0f (by decide +kernel)
def c261 := cc 16 7 2 7 1 32 2 5 15 0x9238732c70e648e58e4896388348720690e20c010640c5a17ad39037872061f (by decide +kernel)
def c262 := cc 16 7 2 7 1 42 2 5 15 0x92392388350720678e20d69c8192394390350720690e48ad39620f (by decide +kernel)
def c263 := cc 16 7 2 7 1 52 2 5 15 0x15a7 (by decide +kernel)
def c264 := cc 16 7 2 7 1 62 2 5 15 0x290e20cd1c41923816975a481da3a8240d21c819e390324702d2ef0ad368ef0ad20f (by decide +kernel)
def c265 := cc 16 7 2 7 1 72 2 5 15 0x258e90e40c91c41a4390304190301205ef0e40d99c8181697f05e120768eb4ad248e2c724448e3c724458e68969cf12439229072c4c180185419985ef07b458183e1f (by decide +kernel)
def c266 := cc 16 7 2 7 1 82 2 5 15 0x248e1ccf1c912472c710668e20d41cb1507206b4e40d69c41da3ad21f (by decide +kernel)
def c267 := cc 16 7 2 7 1 92 2 5 15 0x9638833c710648e20cb1c41b339033c720690e40cb1cf1c911030040e407e0f (by decide +kernel)
def c268 := cm 16 7 2 7 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c258 c259 c260 c261 c262 c263 c264 c265 c266 c267
def c269 := cc 16 7 4 7 1 4 1 5 15 0xad3ad396248e1cd41c41ad39033c710690e40c91c41a839035a720690e4883980206a03f07da3a4258e48e20d69c819e388348720648e20c91c41ad390310600819407e2060081ad0fc1eb4f20e7896388348710648e20d99c81bc390334710690e40c3980106241f9030040d203f9075a5210792392388324710658e90e40c91c41963903287244a1c910830040d687e0f2c710690e20c91c4196390378720658e40d41c819438f21060081a40ffc1d995a41e0f (by decide +kernel)
def c270 := cc 16 7 6 7 1 6 2 5 15 0x1247487106a0e20cb1c419238831e710690e40d69c8194392258e0f (by decide +kernel)
def c271 := cc 16 7 6 7 1 16 2 5 15 0x12472c70e648e48e20cb1c419a38833c724541c819638835071061f (by decide +kernel)
def c272 := cc 16 7 6 7 1 26 2 5 15 0x12c7 (by decide +kernel)
def c273 := cc 16 7 6 7 1 36 2 5 15 0x248e1cc91c399239e1c81969c81921c911639222473c3a032d3a030c200b1240fc58e4890307da3ad240d99c8192388324710678e30891c611239e1ca13c396248724450e48891c3080506901f83c80507203f2060fb475a5210730040de07e0f (by decide +kernel)
def c274 := cc 16 7 6 7 1 46 2 5 15 0x491c399e39032870e690e58ad3903b4720768e40c91c48e5a74064872d3891c48e40d99c9120690e48941c9103ed1d9920648e2474839625a7244b4e48891c48eb475067870910080d987e40c1e1f (by decide +kernel)
def c275 := cc 16 7 6 7 1 56 2 5 15 0x12c70e648e1cc91d21c41ad39032c710648e20c91c39802065a1fad39420f (by decide +kernel)
def c276 := cc 16 7 6 7 1 66 2 5 15 0x9639a387324728710658e489e39033c7106b4e40cf1c915a72061f (by decide +kernel)
def c277 := cc 16 7 6 7 1 76 2 5 15 0x1487 (by decide +kernel)
def c278 := cc 16 7 6 7 1 86 2 5 15 0x6d1d69106b4e40c91c41923883287123bc1c912d392250724448e40c50ec87905018610080cb43f0690080d687e40c1fe0ef090366720658e4896392248e28720648e2c7206507333969cc1ad1cb15a394205a2fc4da280c3e0f (by decide +kernel)
def c279 := cc 16 7 6 7 1 96 2 5 15 0xbc388378720668e20ca1c419238c2247483942507244b4e488b1c48eb4750618402032d0fc2440203781f90307c83903b4720690e489e392248e2c7244819238b1c818f1c6908180406b43f2d3962b473c520e488791221a43c9211623c4488912444880a061f6060b449e80c3e0f (by decide +kernel)
def c280 := cm 16 7 6 7 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c270 c271 c272 c273 c274 c275 c276 c277 c278 c279
def c281 := cc 16 7 8 7 1 8 1 5 15 0x491c3996388348710658e20c91c4192388334720690e40cb1c912871841f20e90ad3ad39e248e20c91c41da39035a7206a0e40cb1c41963903b475a481b339620e60081b30fc1e58e1cc91c39923883487106b4e20cb1c819638832c71843980206481fbc39620f2472870e648e48e20cb1c913c720658e40d41c418010640c782f5072061f787346d1d2150710678e20cb1c419a388302d2ecc9035a720690e40d21c91507284f1c611439031238d22471e4cce68921c911a394234724458e489031220141da0fc8183c1e0f (by decide +kernel)
def c282 := cc 16 8 2 8 1 2 2 5 15 0x569cb1 (by decide +kernel)
def c283 := cc 16 8 2 8 1 12 2 5 15 0x92381c37785699675a56948718521c6124702d2ecc90396750481a839034872060f (by decide +kernel)
def c284 := cc 16 8 2 8 1 22 2 5 15 0x9439639638c290e40cd1c91507206f0e40ed1c819239239238a1c58e34724490e48969c910c290802d0bcf0e909030f923a41d413c3a4260cd1ca12d3891e41c913c392234724490e4881e1f (by decide +kernel)
def c285 := cc 16 8 2 8 1 32 2 5 15 0x12c72c72c720690e309a38c290e48ad39035a7206b4e30da3ad21f (by decide +kernel)
def c286 := cc 16 8 2 8 1 42 2 5 15 0x479c419239239238c258e78e489e390350720678e3087920601685e1f (by decide +kernel)
def c287 := cc 16 8 2 8 1 52 2 5 15 0x569c91 (by decide +kernel)
def c288 := cc 16 8 2 8 1 62 2 5 15 0x9239238b258e48a439034871e569c79002c9033c0bfc1d9920605a5de120678e48891c818d386100a0d683f06900a0bc0fc78e30891c34eb47244f0e5881e1f (by decide +kernel)
def c289 := cc 16 8 2 8 1 72 2 5 15 0x94394396392290e40cd1c7950720600612067817c83b3240c0b4bda2b49032c724478e489032470c20141ad07e0f20141da0fc58e30921c48eb47285e0e9081e1f (by decide +kernel)
def c290 := cc 16 8 2 8 1 82 2 5 15 0x491c419238c258e30a4392278e40d21c695a7206cce58ad3903b472061f (by decide +kernel)
def c291 := cc 16 8 2 8 1 92 2 5 15 0x491c91c91ca1c79247184f1c819e38c2b4e58a439035a72061f (by decide +kernel)
def c292 := cm 16 8 2 8 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c282 c283 c284 c285 c286 c287 c288 c289 c290 c291
def c293 := cc 16 8 4 8 1 4 1 5 15 0x178734599cb124718441802065a1fa4396290e30a438c248e2cad38f2a0e40d21c81a438f20fb47785412c72872471e4f1c61247287244d1c612c720678e3086920601685e1f787245e1cb1487244f1c91247185e1c81ad38c290e34a43903247185e1c81ad390307da3ad2589639639238b278e489439638c278e40cf1c913c7206cce40c3e0f (by decide +kernel)
def c294 := cc 16 8 6 8 1 6 2 5 15 0x9238830040cb43f0c20081b30fcd1c6124718491d69c81b338f258e3c9238c20f (by decide +kernel)
def c295 := cc 16 8 6 8 1 16 2 5 15 0x128724481802065a1f9e392258e30ad390328718599c613c720658e34ad38c20f (by decide +kernel)
def c296 := cc 16 8 6 8 1 26 2 5 15 0x15a7 (by decide +kernel)
def c297 := cc 16 8 6 8 1 36 2 5 15 0x4b1cb1c912471e45900c0d683f4061840303781f941c791638c22475a39627872c4a0e488b1c9103c79c792470610090b30fcb4e308f1c61123891ccce48969cb11e392207bc3a823c9238c258e2ca439a240ca1c91123bc1c915a392250724458e3c891de0e90ad1d2103c6100589687e40cd1c910f38c22473339225a724468e48879c61123999cf103de1d212060f (by decide +kernel)
def c298 := cc 16 8 6 8 1 46 2 5 15 0x9239639638f2b4e40d41c617874852102d2ef0903247123999c9124392250724448e1e7184cce90969c1840142a03f2060f1e71239238b1c819638c24872439226672c4b4e48830a8301682f07c91c791238d205a5e01504c18c201212d0fc1840283781f8b1c48e02d2f209225a7244f0e4881e1f (by decide +kernel)
def c299 := cc 16 8 6 8 1 56 2 5 15 0x278e48963923ad38c2cce309e38d248e30923ad39036672060f (by decide +kernel)
def c300 := cc 16 8 6 8 1 66 2 5 15 0x9238f290e589638c2cce30a438c250e30a438c258e30bc39034872060f (by decide +kernel)
def c301 := cc 16 8 6 8 1 76 2 5 15 0x15a7 (by decide +kernel)
def c302 := cc 16 8 6 8 1 86 2 5 15 0x248e348b200f12d0fc8186100a0de07e3471e448e2472d392278724468e48891c0f0c20081bc0fca1c612871a4a1c819438590c2308f2184588b112224418403321f2d2c0c0e197ccce34969c791238d228701c37784f1333a032d39620796394240c91c48e5a71a520e488b1c79123891cb4e50a41c9103de1c819438d258e308c3891c48e4871e39225a72d39220c20141c80fcc1f83b3290861c48e48e3471e3969d215a7333962907244079904005a45e0f83e0f (by decide +kernel)
def c303 := cc 16 8 6 8 1 96 2 5 15 0xda3ad290da3ad2b4a43903247184b1c8192383080607e03f2d38d266724450e30891d68ef0a032d39626672840f9675a481da3a8240d21c792471845900909687e40c3080505687e2c718448e02d2f689225a7244b4e488b1c9112380b4bbc2a081e0f (by decide +kernel)
def c304 := cm 16 8 6 8 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c294 c295 c296 c297 c298 c299 c300 c301 c302 c303
def c305 := cc 16 8 8 8 1 8 1 5 15 0x4d1c914872443080206f03f4871a4b1c6134716521c81bc38d290e309638f20f2472472c72c7184b1ca1c693c720658e30a43922b4e40c3eb4e48bc39a258e349438f205a5d695a5e1c61507184b1c692c71840b4bad240de1c81a8390307a4392250e3c9e38c2a0e30bc3ad240d21c612c718521c81a839039075a48183c91c91cb1cb1c61247184b1c613c7244f1c81a438c2b4e3087d69cf1b4748491c91c91c613c7244f1c79507206f0e30800c240ed05f68e909035a716392240ca1c48e0c20121901f941c611a38c22c7123a41c9103c3e0f (by decide +kernel)
def c306 := cc 16 9 2 9 1 2 2 5 15 0x1c87724e9 (by decide +kernel)
def c307 := cc 16 9 2 9 1 12 2 5 15 0x4b1c81943b21d41423a8260c7100749407e32728450ec8728508e50941ca119394207943a11d419c9d41306b4e5a7143a11ca1423962507284a0e5081e40c0103420fe11ce92c71c511ca119394240ca1c3880606c81f85080607403f22391232728450ec873a590e7481e50e28728450e50941c81ad3991cc8e509c9cb108900c0e107ec876060fc239038472060f (by decide +kernel)
def c308 := cc 16 9 2 9 1 22 2 5 15 0x1327206c8e40c0389030b42fc8772481c23b2240ca1cc8e50a11cc9283991cb1143991d41423a825070a100a0b90fc8183c086bb92c8943a81d41b21d81a836470a100a0b20fc50ea072840435d112839427273240f287643992847444a0e589035a732450ec876442240303841f941ca12d3942079438086be426480c8be42a0991cb1423a2240ca1c0435f216060322fbcb831420141320fc2840283a01f81e1f (by decide +kernel)
def c309 := cc 16 9 2 9 1 32 2 5 15 0x288e40ca1c8181f5784481c23b226488180207083f50720658e3881917c85c920790ec89038472060f (by decide +kernel)
def c310 := cc 16 9 2 9 1 42 2 5 15 0x4c9c81a83903c87724819030040ce43fc8764541327206a0e40f21dc920708e40f21d912060f (by decide +kernel)
def c311 := cc 16 9 2 9 1 52 2 5 15 0x1c8772511 (by decide +kernel)
def c312 := cc 16 9 2 9 1 62 2 5 15 0xc2390364720664e389938a1c81819178e541a031c40282841f84480505907e3271438086bc2264a11cb1323962079938a1ca12060435d81a031c40282641f85080505907e2c722450e508086b9926472c4c8e6481f08e40d91c819938e250e2c7193941ca128391240c7100a09907e7273a590e748086b942284508890e244a82e0d111922844485080a043e03ea4f07ca1c74e3a72839425a70a100a0b20fc81b239d2c874454ce5080c8be434083e0f (by decide +kernel)
def c313 := cc 16 9 2 9 1 72 2 5 15 0x2e4e40f21dc920664e509938a1c81e43b035064480506721f85080505907e2c71c458e021ae749c9cb1323992079939425072c481912284509411423241c402821f322e0ce928203ea5f5065080504e43f0a100c0f207e327284a0e5080fab810d5019c9cc9643c22a081ee4e40f21d9120664e40d91ce9283a2240cc9ca119380c8bd0390991ca12d394232728464e03eaf90a82079438e25a7223942647324c8e508588050604347e40e11d11029d70322fd2a0b21d9128450e447324c9cc8e5070285910420bcc8ec875051ce508a119228450991222504508c93246480029a87f41837b27c830f83e0f (by decide +kernel)
def c314 := cc 16 9 2 9 1 82 2 5 15 0x250e38a83942a0e40d91c81b23903c876456984720790ec89030322ec890350728488e508b1c50e40e11d11306a0e50941cb11938b1c2840303c81f81e1f (by decide +kernel)
def c315 := cc 16 9 2 9 1 92 2 5 15 0x2c8e40e11c81a23942c8e589438c9ca120708ea0cc1b2385080505907e2871939428473a4a0e50991cc903d91c81d03903447206c8e40ce9cb1283a2240cb1c88e5885080707903f1d394250728458e50728590ea081e0f (by decide +kernel)
def c316 := cm 16 9 2 9 1 2 1 5 15 5 0 0 0x1 false (by decide +kernel) c306 c307 c308 c309 c310 c311 c312 c313 c314 c315
def c317 := cc 16 9 4 9 1 4 2 5 15 0x250e389638e250e449939033271c511c8199394288e40cc9c713272061f (by decide +kernel)
def c318 := cc 16 9 4 9 1 14 2 5 15 0x12871c4c9c81a83903327224e9ca128720664e40d41c819939034472060f (by decide +kernel)
def c319 := cc 16 9 4 9 1 24 2 5 15 0x12c71c5c9c81e43b2240c8180206641f88180207083f2c71c5c9c81810d77c481b239038472060f (by decide +kernel)
def c320 := cc 16 9 4 9 1 34 2 5 15 0x132720664e40d91c81a83962c8e589938e288e40d91c81a839036472060f (by decide +kernel)
def c321 := cc 16 9 4 9 1 44 2 5 15 0x132720688e40e99d91206c8e5888180207083f327206a0e40f21d9120708e40e81d912060f (by decide +kernel)
def c322 := cc 16 9 4 9 1 54 2 5 15 0x1c8784541 (by decide +kernel)
def c323 := cc 16 9 4 9 1 64 2 5 15 0x96390344720650e38a239622060081b20fca1c7150720650e38a239036472060f (by decide +kernel)
def c324 := cc 16 9 4 9 1 74 2 5 15 0xa23942b4e40d11c81c239030040c819905f90ec89036472060435dc92061032060640bca1c64e588a1ca1283942507323a8250728508e649830050a826417b21d8183e1f (by decide +kernel)
def c325 := cc 16 9 4 9 1 84 2 5 15 0x264e40d11ca1327206a0e40d41c81b23992a0e40d91c81ad3903040c8181905e1f (by decide +kernel)
def c326 := cc 16 9 4 9 1 94 2 5 15 0x13271c410320605a17a83903647206c8e40c086bb22b4ad3903c8764481c239030322ee4ad21f (by decide +kernel)
def c327 := cm 16 9 4 9 1 4 1 5 15 5 0 0 0x1 false (by decide +kernel) c317 c318 c319 c320 c321 c322 c323 c324 c325 c326
def c328 := cc 16 9 6 9 1 6 2 5 15 0x9438e2e4e40f21d69206b4e58a2394250e38c23903c875a481ad39034472060f (by decide +kernel)
def c329 := cc 16 9 6 9 1 16 2 5 15 0x9d38e2e4e40d91c81a83942e4e509d38e2e4e40d91c81a839038472060f (by decide +kernel)
def c330 := cc 16 9 6 9 1 26 2 5 15 0x591cb1 (by decide +kernel)
def c331 := cc 16 9 6 9 1 36 3 5 15 0xa23903 (by decide +kernel)
def c332 := cc 16 9 6 9 1 136 3 5 15 0xa23903 (by decide +kernel)
def c333 := cc 16 9 6 9 1 236 3 5 15 0x963889c50e2871d3911ca12d394272760708ea0b21ce9014d72841f010d7a0581a831c40282841f84480505687e2c7029d70322810d4a1010d7c84c94239625a72c40f (by decide +kernel)
def c334 := cc 16 9 6 9 1 336 3 5 15 0x250e28720790ea09831c40282721f84480325407e287163b21ca13939425072840f (by decide +kernel)
def c335 := cc 16 9 6 9 1 436 3 5 15 0x8191764591 (by decide +kernel)
def c336 := cc 16 9 6 9 1 536 3 5 15 0xa23903 (by decide +kernel)
def c337 := cc 16 9 6 9 1 636 3 5 15 0x511c71 (by decide +kernel)
def c338 := cc 16 9 6 9 1 736 3 5 15 0x9438b1c64e50941ca12061c40282c83f423a83643a0301917c84c92d38c9ca1163e43ad300e11d692d3911c50ec872851ce5081e647223942287019175040435d41706b4e74911cc9143871019080c88fc2840583021a3f03c1f (by decide +kernel)
def c339 := cc 16 9 6 9 1 836 3 5 15 0x2e4e64941ce920650e2c70a100e0f207e727284a0e508a1c58ec873a40f (by decide +kernel)
def c340 := cc 16 9 6 9 1 936 3 5 15 0x103eaf08903 (by decide +kernel)
def c341 := cm 16 9 6 9 1 36 2 5 15 5 0 0 0x1 false (by decide +kernel) c331 c332 c333 c334 c335 c336 c337 c338 c339 c340
def c342 := cc 16 9 6 9 1 46 2 5 15 0x2b4e40d41c819438086be42a0df4f40b035063880504c83f0a10088b20fc50e023ef90962021af40992647284c8e5881e50e40ca1c64e3a72c4a0e50969ca13239421c40283420fd08e889838473241f3a728464e50903847504c18e200e9320fc2840282c83f22391232728508e58991cb132396207ad390350720650e3271939425072848187100a0a80fce4ea0a11cc9643c726480c8bd03908a1c50e3272239425a7323991cc95039d2e0c011340b205e03eaf60c1f07ca1c58e3271d394250728481b93991ce9423962a072844480606a01f83e50e3a7193942507284a0e5085080505c87e40d91cc95039d2a072842840303c81f83e0f (by decide +kernel)
def c343 := cc 16 9 6 9 1 56 2 5 15 0x4a1c892c720664e40d11c81801c4819405ec8e40e11c81c23ad240f21d9150611d912061f (by decide +kernel)
def c344 := cc 16 9 6 9 1 66 2 5 15 0x250e38993903327206a0e40c01032065017b9390350720708e40c1c48181082fc872061f (by decide +kernel)
def c345 := cc 16 9 6 9 1 76 2 5 15 0x591cc9 (by decide +kernel)
def c346 := cc 16 9 6 9 1 86 3 5 15 0x258e84750508e889035072c464e2871c508e50a81ca12839422872840f (by decide +kernel)
def c347 := cc 16 9 6 9 1 186 3 5 15 0x390ec8903 (by decide +kernel)
def c348 := cc 16 9 6 9 1 286 3 5 15 0x541cb1 (by decide +kernel)
def c349 := cc 16 9 6 9 1 386 3 5 15 0x511c89 (by decide +kernel)
def c350 := cc 16 9 6 9 1 486 3 5 15 0xa23942327284819439438c9c88e64941cb139394211201b9841f8086bb2300c08fbe42a087111228464a82588a108900c887cc894122206425f07dc18e201c1b207e1420181d00fc88e508c9c891439438c9c88e50a03647393a828474440435cc901917fa40c85c0a6b60c1f6439d2a073a40f (by decide +kernel)
def c351 := cc 16 9 6 9 1 586 3 5 15 0x150728464e40ca1c3880506a01f85080507207e50722464e2c7503992c873240f (by decide +kernel)
def c352 := cc 16 9 6 9 1 686 3 5 15 0x390ec8903 (by decide +kernel)
def c353 := cc 16 9 6 9 1 786 3 5 15 0xa83903 (by decide +kernel)
def c354 := cc 16 9 6 9 1 886 3 5 15 0xa83903 (by decide +kernel)
def c355 := cc 16 9 6 9 1 986 3 5 15 0x12871938e9ca1323991ca10a100a0f207e60f21d41323941ce9504c9c58e142032103223f323969c64e2872840645d4103c44e287193941cc95073239c9ca10285c90500bd90ec880faba820f889c50e50993941cb4e50a11d08eb4808fba820322f9099222714394264e5072d3a11ce4ea0b21d41010d73240050820160fa45e044587e8187c1f (by decide +kernel)
def c356 := cm 16 9 6 9 1 86 2 5 15 5 0 0 0x1 false (by decide +kernel) c346 c347 c348 c349 c350 c351 c352 c353 c354 c355
def c357 := cc 16 9 6 9 1 96 3 5 15 0x1287423a03323a2240d11cb11939422271c508e50991ca12239423272840f (by decide +kernel)
def c358 := cc 16 9 6 9 1 196 3 5 15 0x250e2c71938e9ca1223942507324c8e64750481c239627272c41f (by decide +kernel)
def c359 := cc 16 9 6 9 1 296 3 5 15 0x4710040cc83f (by decide +kernel)
def c360 := cc 16 9 6 9 1 396 3 5 15 0x541cc9 (by decide +kernel)
def c361 := cc 16 9 6 9 1 496 3 5 15 0x144728464e40c89c711438c9ca0e507284c8e1120191641fa81d9170790ea080c8ba220fb032240303640fc2840303021a3f2239122c728450e287193911ca1406b4e647323992a073a42240503903f01bd7b060fb21ce9010d75040f (by decide +kernel)
def c362 := cc 16 9 6 9 1 596 3 5 15 0x250e287193903327224a0e507324c8e509c9ca10e20141a107e8475041f (by decide +kernel)
def c363 := cc 16 9 6 9 1 696 3 5 15 0x12871938a1c891d394240d69cb4e64941ca13239421120141c20fd08ea0c1f (by decide +kernel)
def c364 := cc 16 9 6 9 1 796 3 5 15 0xb23903 (by decide +kernel)
def c365 := cc 16 9 6 9 1 896 3 5 15 0xa83903 (by decide +kernel)
def c366 := cc 16 9 6 9 1 996 3 5 15 0xc23a82847504818e200b1220fc64e508a1c64e58993969ca0e64a11d413939421420281810d1f8086bb2207d2e04356464187d1ce50a11cb128394232728450e327193941cb12839421420191841fb03847010d7504047dcb11422c4508a1285910202d412822c450850800382c3e0a6a4f07c0f (by decide +kernel)
def c367 := cm 16 9 6 9 1 96 2 5 15 5 0 0 0x1 false (by decide +kernel) c357 c358 c359 c360 c361 c362 c363 c364 c365 c366
def c368 := cm 16 9 6 9 1 6 1 5 15 5 0 0 0x1 false (by decide +kernel) c328 c329 c330 c341 c342 c343 c344 c345 c356 c367
def c369 := cc 16 9 8 9 1 8 2 5 15 0x12871c4b1c8196394288e40d41c81b239035a72c5c9c81c239037272061f (by decide +kernel)
def c370 := cc 16 9 8 9 1 18 2 5 15 0x13271c4b1c8199394288e40d11c81a8390350728591c81b239036472061f (by decide +kernel)
def c371 := cc 16 9 8 9 1 28 2 5 15 0x250e389438e250e3896394264e40cc9c819938e274e50a239033272061f (by decide +kernel)
def c372 := cc 16 9 8 9 1 38 2 5 15 0x721d11 (by decide +kernel)
def c373 := cc 16 9 8 9 1 48 2 5 15 0xa8390344720650e2871938c9ca12239425072841c40222b43f393a8240e11cc95039920f9030040d903f1030040f207ea0e38a239032871638a1ca1283903507324b4e80cb4e509c9ca108900a0e107ec876060fd03b2240f21d912060f (by decide +kernel)
def c374 := cc 16 9 8 9 1 58 2 5 15 0x1287224c9c819938e2a0e40c00e240ca02f647206b4e40e11c81840c8181082f8472061f (by decide +kernel)
def c375 := cc 16 9 8 9 1 68 2 5 15 0x1327284c9c81993903447206a0e50ad3903507206c8e40c1c48180c82f6472061f (by decide +kernel)
def c376 := cc 16 9 8 9 1 78 2 5 15 0x250e40cc9c8194391250e44a8394258e38a238e258e40ca1c715a72060f (by decide +kernel)
def c377 := cc 16 9 8 9 1 88 2 5 15 0x250e3899394250e38993903327206a0e589438e288e40ce9c819939421f (by decide +kernel)
def c378 := cc 16 9 8 9 1 98 2 5 15 0xc2390364720640c0103280fd41ca132728450e50903a0750680c8900a09907e1420141641f8c9c89163912a67324e4e58991cc903e81c81c239035a7206b4e40d91cc928399240ce9ca119394214201c1810d1f991ca12d394244728464e508086bd02a081e0f (by decide +kernel)
def c379 := cm 16 9 8 9 1 8 1 5 15 5 0 0 0x1 false (by decide +kernel) c369 c370 c371 c372 c373 c374 c375 c376 c377 c378
def c380 := cc 5 1 5 1 1 5 1 5 15 0x208e08e08e08e08e08e08e08e10e10e0f (by decide +kernel)
def c381 := cc 5 2 5 2 1 5 1 5 15 0x1047 (by decide +kernel)
def c382 := cc 5 3 5 3 1 5 1 5 15 0x1047 (by decide +kernel)
def c383 := cc 5 4 5 4 1 5 1 5 15 0x208e08e08e0ce0ce0ce14e18e28e50e1f (by decide +kernel)
def c384 := cc 5 5 5 5 1 5 1 5 15 0x208e08e0ce0ce0ce14e18e14e1ce28e0f (by decide +kernel)
def c385 := cc 5 6 5 6 1 5 1 5 15 0x411c11c11c19c19c21c29c39c71c11c11c11c19c19c29c31c31c51c71c1e1f (by decide +kernel)
def c386 := cc 5 7 5 7 1 5 1 5 15 0x419c21c31c39c39c91c91c19c21c29c29c29c31c39c61c61c61c1e10e10e14e18e18e18e48e30e48f20ea083c19c21c29c31c31c49c61c91de1d21064210a4290c4311244918481b30fc1e0f (by decide +kernel)
def c387 := cc 5 8 5 8 1 5 1 5 15 0x10870870e71271870a70a70a70c70c70a71270e70e70a421084290a4290e4310c481b30fc1e14e10e14e18e18e1ce24e24e48ea0e9087c19c29c29c29c31c31c49c91d99d69c1e14e14e14e1ce1ce1cef0ea0a83a42b4e9085385387387387386224e18a4390324712641c610a70a70c70e71271270c491c9118712569c61084210a4310c43124449185e1b417bc21f6061f07843843863863863a83a83ad3a4210e14e18e1ce24e24e189238c248e24ad38c21084214862188723089230ad3e03f5061f0870870a70c70e712718712491c6178750419084290a4311244918521506d07ea083c1e0f (by decide +kernel)
def c388 := cc 5 9 5 9 1 5 1 5 15 0x8538638838e38538538538638638638a38a38e38e387c29c29c29c31c31c41c41c51c71ca1c3e14e14e14e18e18e20e28e50e50e38a839421f0a70a70c70c71071471c7287284290a4290c4311044114471206c83f8475a41e14e18e18e20e28e38eb4e50ad3a82148521486218882288e240c81e40fc29c29c31c41c51c71c512871c591c818521485218862288e238942b4c20fd418521486218882288e250ad2c8d00fd4187c1e14e18e18e20e28e50e38a839421485214862188a2288e240c81e40fc29c29c31c41c41c411c7144a1c71727206148521486218882388e250ad3403f20790ee4a830f8538538638838a38e39438e2c8e40c290a4310c4411447128541646807ea0c290a4310c4411447150591a040c88fdc187c1e0f (by decide +kernel)
end
end
end LongRecords

namespace LongRecords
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
    · exact nine c36 c40 c44 c48 c52 c56 c60 c64 c68
    · exact nine c37 c41 c45 c49 c53 c57 c61 c65 c69
    · exact nine c38 c42 c46 c50 c54 c58 c62 c66 c70
    · exact nine c39 c43 c47 c51 c55 c59 c63 c67 c91
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c92 c96 c100 c104 c108 c112 c116 c120 c134
    · exact nine c93 c97 c101 c105 c109 c113 c117 c121 c135
    · exact nine c94 c98 c102 c106 c110 c114 c118 c132 c156
    · exact nine c95 c99 c103 c107 c111 c115 c119 c133 c177
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c178 c182 c186 c190 c194 c198 c202 c206 c220
    · exact nine c179 c183 c187 c191 c195 c199 c203 c207 c221
    · exact nine c180 c184 c188 c192 c196 c200 c204 c208 c232
    · exact nine c181 c185 c189 c193 c197 c201 c205 c209 c233
  · norm_num [Allowed] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact nine c234 c238 c242 c246 c250 c254 c268 c292 c316
    · exact nine c235 c239 c243 c247 c251 c255 c269 c293 c327
    · exact nine c236 c240 c244 c248 c252 c256 c280 c304 c368
    · exact nine c237 c241 c245 c249 c253 c257 c281 c305 c379
  · norm_num [Allowed] at h
    rcases h with rfl
    · exact nine c380 c381 c382 c383 c384 c385 c386 c387 c388
end LongRecords

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H2 := by
  intro K hk
  have positive : 2<10^K :=
    (by decide : 2<10^1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have lower : 108*9^K ≤ 81*OMA.S_oeis_a093811.digitProductSum (10^K-2) := by
    obtain ⟨t,e⟩ : ∃ t,K=t+1 := ⟨K-1,by omega⟩
    have h := Digit93811.two_main t
    rw [e,pow_succ 9]
    omega
  refine ⟨by omega,?_⟩
  intro n hn before
  have upper : 81*OMA.S_oeis_a093811.digitProductSum n < 108*9^K :=
    LongRecords.finish_upper LongRecords.evaluated (by omega) hn before
  omega
