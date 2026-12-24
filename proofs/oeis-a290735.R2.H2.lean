import OMAReductions.R_oeis_a290735_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, (1.5) and Theorem 2)

namespace OddSeries

open Finset
variable {R : Type*} [CommRing R]

def oddP (q : R) (n : ℕ) := ∏ i ∈ range n, (1 - q ^ (2*i+1))
def evenP (q : R) (n : ℕ) := ∏ i ∈ range n, (1 - q ^ (2*i+2))
def oddNode (q : R) (n : ℕ) := q ^ (2*n+1)
def evenNode (q : R) (n : ℕ) := q ^ (2*n+2)

lemma odd_step (q : R) (n : ℕ) : oddP q (n + 1) = oddP q n * (1 - oddNode q n) :=
  prod_range_succ _ _
lemma even_step (q : R) (n : ℕ) : evenP q (n + 1) = evenP q n * (1 - evenNode q n) :=
  prod_range_succ _ _

end OddSeries

noncomputable section
namespace OddSeries
open Finset PowerSeries
abbrev PS := PowerSeries ℚ
def ratio (N : ℕ) : PS := evenP X N * (oddP X N)⁻¹

lemma cc_odd (n : ℕ) : constantCoeff (oddP (X : PS) n) = 1 := by
  simp [oddP, map_prod]
lemma cc_even (n : ℕ) : constantCoeff (evenP (X : PS) n) = 1 := by
  simp [evenP, map_prod]
lemma ratio_cancel (N : ℕ) : ratio N * oddP X N = evenP X N :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_odd])).mp rfl

lemma dvd_cancel_unit {u f g : PS} (hu : constantCoeff u = 1) (h : f ∣ g*u) : f ∣ g := by
  have hh := dvd_mul_of_dvd_left h u⁻¹
  rwa [mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [hu];simp),mul_one] at hh
end OddSeries
end

/-! A finite q-binomial identity and Gauss's triangular series, using only
ratios of finite products with constant coefficient one. -/

noncomputable section
namespace OddSeries
open Finset PowerSeries

def allP (N : ℕ) : PS := ∏ i ∈ range N, (1-X^(i+1))
def plusP (N : ℕ) : PS := ∏ i ∈ range N, (1+X^(i+1))
def gaussian (n j : ℕ) : PS := if j ≤ n then allP n * (allP j * allP (n-j))⁻¹ else 0

lemma all_step (n : ℕ) : allP (n+1) = allP n * (1-X^(n+1)) := prod_range_succ _ _
lemma plus_step (n : ℕ) : plusP (n+1) = plusP n * (1+X^(n+1)) := prod_range_succ _ _
lemma cc_all (n : ℕ) : constantCoeff (allP n) = 1 := by simp [allP,map_prod]
lemma all_ne (n : ℕ) : allP n ≠ 0 := by
  intro h
  have hh := cc_all n
  rw [h,map_zero] at hh
  exact zero_ne_one hh

lemma gaussian_mul {j n : ℕ} (hj : j ≤ n) :
    gaussian n j * (allP j * allP (n-j)) = allP n := by
  rw [gaussian, if_pos hj, mul_assoc,
    PowerSeries.inv_mul_cancel _ (by simp [cc_all]),mul_one]

lemma gaussian_zero (n : ℕ) : gaussian n 0 = 1 := by
  apply mul_right_cancel₀ (mul_ne_zero (all_ne 0) (all_ne (n-0)))
  rw [gaussian_mul (Nat.zero_le _)]
  simp [allP]

lemma gaussian_symm {j n : ℕ} (h : j ≤ n) : gaussian n (n-j) = gaussian n j := by
  rw [gaussian, if_pos (by omega), gaussian,if_pos h, Nat.sub_sub_self h, mul_comm (allP (n-j))]

lemma gaussian_self (n : ℕ) : gaussian n n = 1 := by
  simpa only [Nat.sub_zero,gaussian_zero] using gaussian_symm (Nat.zero_le n)

lemma gaussian_step (n j : ℕ) (hj : j ≤ n) :
    gaussian (n+1) (j+1) = gaussian n (j+1) + X^(n-j) * gaussian n j := by
  rcases hj.eq_or_lt with rfl|hlt
  · rw [gaussian_self,gaussian_self,gaussian,if_neg (by omega)]
    simp
  apply mul_right_cancel₀ (mul_ne_zero (all_ne (j+1)) (all_ne ((n+1)-(j+1))))
  rw [gaussian_mul (by omega),Nat.add_sub_add_right,add_mul]
  have h1 : gaussian n (j+1) * (allP (j+1) * allP (n-j)) = allP n * (1-X^(n-j)) := by
    have hh : allP (n-j) = allP (n-(j+1)) * (1-X^(n-j)) := by
      simpa only [show n-(j+1)+1=n-j by omega] using all_step (n-(j+1))
    rw [hh,← mul_assoc (allP (j+1)),← mul_assoc,gaussian_mul (by omega)]
  have h2 : gaussian n j * (allP (j+1) * allP (n-j)) = allP n * (1-X^(j+1)) := by
    rw [all_step,mul_right_comm (allP j),← mul_assoc,gaussian_mul (by omega)]
  rw [h1,mul_assoc (X^(n-j) : PS),h2,all_step]
  have hq : (X : PS)^(n+1) = X^(n-j) * X^(j+1) := by
    rw [← pow_add,show n-j+(j+1)=n+1 by omega]
  rw [hq]
  ring

def weighted (w : ℕ → ℕ) (n : ℕ) : PS := ∑ j ∈ range (n+1), X^(w j) * gaussian n j

lemma weighted_step (w : ℕ → ℕ) (n k : ℕ)
    (hw : ∀ i ≤ n, w (i+1) + (n-i) = k + w i) :
    weighted w (n+1) = (1+X^k) * weighted w n := by
  have h (i : ℕ) (hi : i ∈ range (n+1)) :
      X^(w (i+1)) * gaussian (n+1) (i+1) =
        X^(w (i+1)) * gaussian n (i+1) + X^k * (X^(w i) * gaussian n i) := by
    have hle : i ≤ n := by simpa using hi
    rw [gaussian_step _ _ hle, mul_add,← mul_assoc,← pow_add,hw i hle,pow_add,mul_assoc]
  have h0 : (∑ i ∈ range (n+1), X^(w (i+1)) * gaussian n (i+1)) +
      X^(w 0) * gaussian (n+1) 0 = weighted w n := by
    rw [gaussian_zero,← gaussian_zero n,← sum_range_succ' (fun i => X^(w i) * gaussian n i)]
    rw [sum_range_succ _ (n+1), show gaussian n (n+1)=0 by simp [gaussian],mul_zero,add_zero]
    rfl
  unfold weighted
  rw [sum_range_succ' _ (n+1),sum_congr rfl h,sum_add_distrib,← mul_sum,
    add_right_comm, h0,add_mul,one_mul]
  rfl
end OddSeries
end

noncomputable section
namespace OddSeries
open Finset PowerSeries

def T (j : ℕ) := j*(j+1)/2
def wing (a j : ℕ) := T (a-j) + T (j-a-1)

lemma T_step (j : ℕ) : T (j+1) = T j + (j+1) := by
  unfold T
  rw [show (j+1)*(j+1+1) = j*(j+1)+2*(j+1) by ring]
  omega

lemma T_ge (j : ℕ) : j ≤ T j := by
  cases j with
  | zero => simp
  | succ i => rw [T_step];omega

lemma wing_diff (a b i : ℕ) (hi : i ≤ a+b) :
    wing a (i+1) + (a+b-i) = b + wing a i := by
  unfold wing
  rcases lt_trichotomy i a with h|rfl|h
  · have := T_step (a-(i+1))
    rw [show a-(i+1)+1 = a-i by omega] at this
    rw [show i+1-a-1=0 by omega, show i-a-1=0 by omega]
    omega
  · simp [T]
  · have := T_step (i-a-1)
    rw [show i-a-1+1 = i+1-a-1 by omega] at this
    rw [show a-(i+1)=0 by omega, show a-i=0 by omega]
    omega

lemma triangular_pascal (a : ℕ) : weighted T a = plusP a := by
  induction a with
  | zero => simp [weighted,T,gaussian_zero,plusP]
  | succ a ih =>
    rw [weighted_step T a (a+1) (by intro i hi;rw [T_step]; omega),ih,plus_step,mul_comm]

lemma wing_base (a : ℕ) : weighted (wing a) a = plusP a := by
  rw [← triangular_pascal]
  unfold weighted
  rw [← sum_range_reflect (fun j => X^(T j)*gaussian a j) (a+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ a := by simpa using hi
  simp only [wing, Nat.add_sub_cancel, show i-a-1=0 by omega,show T 0=0 by rfl,add_zero,
    gaussian_symm h]

lemma wing_product (a b : ℕ) :
    weighted (wing a) (a+b) = plusP a * ∏ i ∈ range b, (1+X^i) := by
  induction b with
  | zero => simp [wing_base]
  | succ b ih =>
    rw [← Nat.add_assoc,weighted_step _ _ b (wing_diff a b),ih,prod_range_succ]
    ring

lemma folded_half (a : ℕ) :
    weighted (wing a) (a+(a+1)) = 2 * ∑ j ∈ range (a+1), X^(T j)*gaussian (a+(a+1)) (a-j) := by
  let n := a+(a+1)
  let f (i : ℕ) := X^(wing a i) * gaussian n i
  have hL (i : ℕ) (hi : i ∈ range (a+1)) :
      f (a+1-1-i) = X^(T i)*gaussian n (a-i) := by
    have := mem_range.mp hi
    simp only [f,wing,show a+1-1-i=a-i by omega,show a-(a-i)=i by omega,
      show a-i-a-1=0 by omega, show T 0=0 by rfl,add_zero]
  have hR (i : ℕ) (hi : i ∈ range (a+1)) :
      f (a+1+i) = X^(T i)*gaussian n (a-i) := by
    have := mem_range.mp hi
    have h : gaussian n (a+1+i) = gaussian n (a-i) := by
      have hh := gaussian_symm (show a-i ≤ n by unfold n;omega)
      rwa [show n-(a-i)=a+1+i by unfold n;omega] at hh
    simp only [f,wing,show a-(a+1+i)=0 by omega,show a+1+i-a-1=i by omega,
      show T 0=0 by rfl,zero_add,h]
  change ∑ i ∈ range (n+1), f i = _
  rw [show n+1=a+1+(a+1) by unfold n;omega,sum_range_add,
    ← sum_range_reflect f (a+1),sum_congr rfl hL,sum_congr rfl hR,two_mul]

theorem finite_gauss (a : ℕ) :
    plusP a ^ 2 = ∑ j ∈ range (a+1), X^(T j)*gaussian (a+(a+1)) (a-j) := by
  have h := wing_product a (a+1)
  rw [folded_half,prod_range_succ',pow_zero,← one_add_one_eq_two] at h
  change _ = plusP a * (plusP a * (1+1)) at h
  apply mul_left_cancel₀ (show (2 : PS) ≠ 0 by intro he;have := congrArg (constantCoeff (R := ℚ)) he; rw [← one_add_one_eq_two,map_add,map_one,map_zero] at this; norm_num at this)
  rw [one_add_one_eq_two] at h
  rw [h]
  ring

lemma all_even (a : ℕ) : allP a * plusP a = evenP X a := by
  induction a with
  | zero => simp [allP,plusP,evenP]
  | succ a ih =>
    rw [all_step,plus_step,even_step,← ih,evenNode,
      show 2*a+2=2*(a+1) by omega,mul_comm 2 (a+1),pow_mul]
    ring

lemma all_double (a : ℕ) : allP (2*a) = oddP X a * evenP X a := by
  induction a with
  | zero => simp [allP,oddP,evenP]
  | succ a ih =>
    rw [show 2*(a+1)=2*a+1+1 by omega, all_step,all_step,ih,odd_step,even_step,oddNode,evenNode]
    ring

end OddSeries
end

noncomputable section
namespace OddSeries
open Finset PowerSeries

def triangular (N : ℕ) : PS := ∑ j ∈ range (N+1), X^(T j)
lemma all_shift {k m n : ℕ} (hm : k ≤ m+1) (hn : k ≤ n+1) :
    (X : PS)^k ∣ allP m - allP n := by
  have h (u v : ℕ) (hu : k ≤ u+1) (hle : u ≤ v) : (X : PS)^k ∣ allP v - allP u := by
    induction v, hle using Nat.le_induction with
    | base => simp
    | succ v h ih =>
      rw [all_step,show allP v * (1-X^(v+1)) - allP u = (allP v - allP u) - allP v * X^(v+1) by ring]
      exact dvd_sub ih (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rcases le_total m n with hmn | hnm
  · exact (dvd_sub_comm).mp (h m n hm hmn)
  · exact h n m hn hnm

lemma ratio_approx (N : ℕ) :
    (X : PS)^(N+1) ∣ ratio N - allP N * plusP N ^ 2 := by
  apply dvd_cancel_unit (cc_odd N)
  apply dvd_cancel_unit (cc_all N)
  have he : ((ratio N - allP N * plusP N ^ 2) * oddP X N) * allP N =
      evenP X N * (allP N - allP (2*N)) := by
    rw [sub_mul, ratio_cancel, all_double, ← all_even]
    ring
  rw [he]
  exact dvd_mul_of_dvd_right (all_shift le_rfl (by omega)) _

lemma gaussian_approx {j N : ℕ} (hj : j ≤ N) :
    (X : PS)^(N-j+1) ∣ allP N * gaussian (N+(N+1)) (N-j) - 1 := by
  have hu : constantCoeff (allP (N-j) * allP (N+(N+1)-(N-j))) = 1 := by simp [cc_all]
  apply dvd_cancel_unit hu
  rw [sub_mul,one_mul,mul_assoc,gaussian_mul (by omega)]
  exact dvd_mul_sub_mul (all_shift (by omega) le_rfl) (all_shift (by omega) (by omega))

lemma sum_approx (N : ℕ) : (X : PS)^(N+1) ∣ allP N * plusP N ^ 2 - triangular N := by
  rw [finite_gauss, triangular, mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  have h := mem_range.mp hj
  rw [mul_left_comm,← mul_sub_one]
  have hp := mul_dvd_mul (show (X : PS)^j ∣ X^(T j) by exact pow_dvd_pow _ (T_ge j))
    (gaussian_approx (show j ≤ N by omega))
  rwa [← pow_add,show j+(N-j+1)=N+1 by omega] at hp

theorem gauss (N : ℕ) : (X : PS)^(N+1) ∣ ratio N - triangular N := by
  have h := dvd_add (ratio_approx N) (sum_approx N)
  rwa [sub_add_sub_cancel] at h

end OddSeries
end
theorem OMA.solution : OMA.R_oeis_a290735_R2.H2 := by
  intro n
  exact OddSeries.gauss (n+1)
