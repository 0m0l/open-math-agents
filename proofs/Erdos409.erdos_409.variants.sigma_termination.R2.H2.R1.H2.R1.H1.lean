import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R1
import Mathlib.Analysis.Fourier.AddCircle

-- Proof of the finite inequality on integer labels.
-- Credit: @SeokhunEom

/-!
The weighted distribution of the phases -(7/2) log p is uniform on
the circle, with total weight log log N + O(1). The cutoff in the
class 7 mod 12 moves with Y and the estimates are uniform in Y ≥ N.

First control the logarithmic mass using elementary character sums.
Next work with log zeta to estimate the nonconstant Fourier modes and
pass to continuous tests by uniform approximation. Apply the result
to a periodic tent translated by 1/8. Its mean is (5/8-b)^2/2.
The correction to the pointwise inequality depends only on the prime
and is uniform in the choice of all integer labels.
-/

/- Bounding the logarithmic weight in residue classes by elementary character sums. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real

-- The dyadic correction estimate also appears in my visit-count reduction, PR #267677.
lemma layer (j : ℕ) :
    ∑ p ∈ Nat.primesLE (2^(j+1)), (log p/(p*((p:ℝ)-1))) ≤
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) + 2*log 4*(1/2:ℝ)^j := by
  let P := Nat.primesLE (2^(j+1))
  let Q := Nat.primesLE (2^j)
  have sub : Q ⊆ P := fun p h => by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨le.trans (by rw [pow_succ]; omega),pr⟩
  have D := sum_sdiff sub (f:=fun p : ℕ => log p/(p*((p:ℝ)-1)))
  have M : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1)))*(2:ℝ)^(2*j) ≤ ∑ p ∈ P, log p := by
    apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    · intro p h
      obtain ⟨hp,out⟩ := mem_sdiff.mp h
      have pr := (Nat.mem_primesLE.mp hp).2
      have lt : 2^j < p := by by_contra! no; exact out (Nat.mem_primesLE.mpr ⟨no,pr⟩)
      have a : (2:ℝ)^j+1 ≤ p := by exact_mod_cast lt
      have size : (2:ℝ)^(2*j)≤(p:ℝ)*(p-1) := by
        rw [two_mul,pow_add]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have lg : 0≤log p := log_nonneg (by exact_mod_cast pr.one_lt.le)
      have both : 0<(p:ℝ)*(p-1) := by
        have z : (1:ℝ) < p := by exact_mod_cast pr.one_lt
        positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ both]
      exact mul_le_mul_of_nonneg_left size lg
  rw [←sum_mul,←Chebyshev.theta_eq_sum_primesLE_log] at M
  have b := M.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  push_cast at b
  have g : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1))) ≤ 2*log 4*(1/2:ℝ)^j := by
    apply le_of_mul_le_mul_right (a:=(2:ℝ)^(2*j)) _ (by positivity)
    convert b using 1
    rw [two_mul,pow_add,one_div,inv_pow,pow_succ]
    field_simp
    rw [two_mul,pow_add]; ring
  linarith only [g,D]

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc

def tab (j : Fin 3) (n : ℕ) : ℤ :=
  if j=0 then (if n%3=1 then 1 else if n%3=2 then -1 else 0)
  else if j=1 then (if n%4=1 then 1 else if n%4=3 then -1 else 0)
  else if n=1 ∨ n=11 then 1 else if n=5 ∨ n=7 then -1 else 0

def pref (j : Fin 3) (n : ℕ) : ℤ :=
  if j=0 then (if n%3=1 then 1 else 0)
  else if j=1 then (if n%4=1 ∨ n%4=2 then 1 else 0)
  else if 1≤n ∧ n≤4 then 1 else if 7≤n ∧ n≤10 then -1 else 0

def ch (j : Fin 3) (n : ℕ) : ℝ := tab j (n%12)
def A (j : Fin 3) (n : ℕ) : ℝ := pref j (n%12)
def H (j : Fin 3) (n : ℕ) := ∑ k ∈ Icc 1 n, ch j k / k

lemma table_mul : ∀ j : Fin 3, ∀ a b : Fin 12,
    tab j (a.val*b.val%12) = tab j a.val * tab j b.val := by decide

lemma ch_mul (j : Fin 3) (m n : ℕ) : ch j (m*n) = ch j m * ch j n := by
  unfold ch
  rw [Nat.mul_mod]
  exact_mod_cast table_mul j ⟨_,Nat.mod_lt m (by decide)⟩ ⟨_,Nat.mod_lt n (by decide)⟩

lemma ch_abs (j : Fin 3) (n : ℕ) : |ch j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |tab k a.val|≤1 := by decide
  unfold ch
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma A_abs (j : Fin 3) (n : ℕ) : |A j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |pref k a.val|≤1 := by decide
  unfold A
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma A_succ (j : Fin 3) (n : ℕ) : A j (n+1) = A j n + ch j (n+1) := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12,
      pref k ((a.val+1)%12) = pref k a.val + tab k ((a.val+1)%12) := by decide
  unfold A ch
  rw [Nat.add_mod n 1 12]
  exact_mod_cast t j ⟨_,Nat.mod_lt n (by decide)⟩

lemma H_succ (j : Fin 3) (n : ℕ) :
    H j (n+1) = H j n + ch j (n+1)/((n:ℝ)+1) := by
  unfold H
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc

def V (j : Fin 3) (n : ℕ) := H j n - A j n / ((n:ℝ)+1)

lemma v_diff (j : Fin 3) (n : ℕ) :
    |V j (n+1)-V j n| ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  have g : V j (n+1)-V j n = A j (n+1) * (1/((n:ℝ)+1) - 1/((n:ℝ)+2)) := by
    unfold V
    rw [H_succ,A_succ,Nat.cast_add_one]
    ring
  have l : 0 ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+2) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [g,abs_mul,abs_of_nonneg l]
  exact mul_le_of_le_one_left l (A_abs j _)

lemma v_tail (j : Fin 3) {i n : ℕ} (h : i≤n) :
    |V j n - V j i| ≤ 1/((i:ℝ)+1)-1/((n:ℝ)+1) := by
  induction n,h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    apply (abs_sub_le (V j (n+1)) (V j n) (V j i)).trans
    rw [Nat.cast_add_one,show (n:ℝ)+1+1=n+2 by ring]
    linarith only [v_diff j n,ih]

lemma harmonic_tail (j : Fin 3) {i n : ℕ} (h : i≤n) :
    |H j n-H j i| ≤ 2/((i:ℝ)+1) := by
  have de (m : ℕ) : |H j m - V j m| ≤ 1/((m:ℝ)+1) := by
    rw [V,sub_sub_cancel,abs_div,abs_of_pos (by positivity : (0:ℝ) < m+1)]
    exact div_le_div_of_nonneg_right (A_abs j m) (by positivity)
  have u := abs_sub_le (H j n) (V j n) (H j i)
  have v := abs_sub_le (V j n) (V j i) (H j i)
  rw [abs_sub_comm (V j i)] at v
  rw [show 2/((i:ℝ)+1)=1/((i:ℝ)+1)+1/((i:ℝ)+1) by ring]
  linarith only [de i,de n,v_tail j h,u,v]

lemma harmonic_lower (j : Fin 3) {n : ℕ} (h : 1≤n) : 1/6 ≤ H j n := by
  by_cases lo : n<2
  · have e : n=1 := by omega
    subst n
    fin_cases j <;> norm_num [H,ch,tab]
  have b : 1/2 ≤ V j 2 := by
    fin_cases j <;> norm_num [V,H_succ,H,ch,A,pref,tab,show Icc 1 2 = ({1,2} : Finset ℕ) by decide]
  have d := (abs_le.mp (v_tail j (le_of_not_gt lo))).1
  have r := (abs_le.mp (A_abs j n)).1
  have w := div_le_div_of_nonneg_right r (by positivity : 0≤(n:ℝ)+1)
  unfold V at b d
  push_cast at b d
  norm_num only [neg_div,show (2:ℝ)+1=3 by norm_num] at b d w
  linarith only [b,d,w]

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real

def incr (n : ℕ) := log ((n:ℝ)+1)-log n

lemma integral_log (n : ℕ) : ∑ i ∈ Icc 1 n, incr i = log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,incr,Nat.cast_add_one]
    ring

lemma log_id (j : Fin 3) (n : ℕ) :
    ∑ i∈Icc 1 n, ch j i / i * log i =
      H j n*log ((n:ℝ)+1) - ∑ i∈Icc 1 n, H j i*incr i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),ih,incr,H_succ,Nat.cast_add_one]
    ring

lemma incr_bound {i : ℕ} (ip : 0 < i) :
    0 ≤ incr i ∧ incr i ≤ 1/(i:ℝ) := by
  have p : (0:ℝ) < i := by exact_mod_cast ip
  unfold incr
  refine ⟨sub_nonneg.mpr (log_le_log p (by linarith)),?_⟩
  rw [←log_div (by positivity) p.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma reciprocal_sum (n : ℕ) :
    ∑ i∈Icc 1 n, 2*(1/(i:ℝ)-1/((i:ℝ)+1)) = 2*(1-1/((n:ℝ)+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.cast_add_one]
    ring

theorem log_bound (j : Fin 3) (n : ℕ) :
    |∑ i∈Icc 1 n, ch j i / i * log i| ≤ 2 := by
  rw [log_id,←integral_log,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum (g:=fun i : ℕ => 2*(1/(i:ℝ)-1/((i:ℝ)+1))) ?_)
  · rw [reciprocal_sum]
    linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity]
  intro i hi
  obtain ⟨ip,il⟩ := mem_Icc.mp hi
  have gt : 0 < i := ip
  obtain ⟨a,b⟩ := incr_bound gt
  rw [←sub_mul,abs_mul,abs_of_nonneg a]
  apply (mul_le_mul (harmonic_tail j il) b a (by positivity)).trans
  have : (0:ℝ) < i := by exact_mod_cast gt
  exact le_of_eq (by field_simp; ring)

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

lemma multiples (f : ℕ → ℝ) {d N : ℕ} (dp : 0<d) :
    ∑ m∈Icc 1 (N/d), f (m*d) = ∑ n∈Icc 1 N with d∣n, f n := by
  apply sum_bij (fun m _ => m*d)
  · intro m hm
    obtain ⟨mp,le⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos mp dp,(Nat.le_div_iff_mul_le dp).mp le⟩,
      dvd_mul_left _ _⟩
  · intro m _ n _ eq
    exact Nat.eq_of_mul_eq_mul_right dp eq
  · intro n hn
    obtain ⟨hn,dv⟩ := mem_filter.mp hn
    obtain ⟨np,le⟩ := mem_Icc.mp hn
    have e := Nat.div_mul_cancel dv
    have pt : 0<n/d := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,zero_mul] at e
      omega
    exact ⟨n/d,mem_Icc.mpr ⟨pt,(Nat.le_div_iff_mul_le dp).mpr (e.le.trans le)⟩,e⟩
  · intro _ _; rfl

theorem convolution (f : ℕ → ℝ) (N : ℕ) :
    ∑ n∈Icc 1 N, f n * log n = ∑ d∈Icc 1 N, Λ d * ∑ m∈Icc 1 (N/d), f (m*d) := by
  have row (n : ℕ) (hn : n∈Icc 1 N) :
      f n*log n = ∑ d∈Icc 1 N, if d∣n then Λ d * f n else 0 := by
    obtain ⟨np,nl⟩ := mem_Icc.mp hn
    have v : (Icc 1 N).filter (·∣n) = n.divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 np,(Nat.le_of_dvd np h.1).trans nl⟩,h.1⟩⟩
    rw [←sum_filter,v,←sum_mul,ArithmeticFunction.vonMangoldt_sum,mul_comm]
  rw [sum_congr rfl row,sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter,←mul_sum,multiples f (mem_Icc.mp hd).1]

lemma psi_bound (N : ℕ) :
    ∑ d∈Icc 1 N, Λ d ≤ (log 4+4)*N := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

def tw (j : Fin 3) (d : ℕ) := Λ d * (ch j d / d)
def T (j : Fin 3) (N : ℕ) := ∑ d∈Icc 1 N, tw j d

lemma convolution_tw (j : Fin 3) (N : ℕ) :
    |∑ d∈Icc 1 N, tw j d * H j (N/d)| ≤ 2 := by
  apply le_trans _ (log_bound j N)
  rw [convolution (fun n => ch j n / n)]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro d _
  rw [tw,mul_assoc,H,mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [ch_mul,Nat.cast_mul]
  ring

lemma round_tw {N d : ℕ} (dp : 1≤d) :
    (N:ℝ) * (1/(d:ℝ)) * (2 / (((N/d:ℕ):ℝ)+1)) ≤ 2 := by
  have pd : (0:ℝ)<d := by exact_mod_cast (show 0<d from dp)
  have v : (N:ℝ) ≤ d*(((N/d:ℕ):ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N dp).le
  field_simp
  linarith

lemma round_error (j : Fin 3) {N d : ℕ} (dp : 1≤d) :
    (N:ℝ)*|tw j d * H j N - tw j d * H j (N/d)| ≤ Λ d * 2 := by
  have non : 0≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [←mul_sub,tw,abs_mul,abs_mul,abs_of_nonneg non,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  have u := harmonic_tail j (Nat.div_le_self N d)
  have l := div_le_div_of_nonneg_right (ch_abs j d) (Nat.cast_nonneg (α:=ℝ) d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (round_tw (N:=N) dp) non)
  calc
    _ ≤ (N:ℝ) * (Λ d * (1 / d) * (2 / (((N/d:ℕ):ℝ)+1))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left l non) u (abs_nonneg _) (by positivity))
        (Nat.cast_nonneg N)
    _ = _ := by ring

theorem twist (j : Fin 3) {N : ℕ} (np : 1≤N) :
    |T j N| ≤ 12*(log 4+5) := by
  have err : |T j N * H j N - ∑ d∈Icc 1 N, tw j d * H j (N/d)| ≤ (log 4+4)*2 := by
    rw [T,sum_mul,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0<N from np) : 0<(N:ℝ))
    rw [mul_sum]
    apply (sum_le_sum (fun d hd => round_error j (N:=N) (mem_Icc.mp hd).1)).trans
    rw [←sum_mul]
    linarith only [psi_bound N]
  have h := harmonic_lower j np
  have l := abs_sub_abs_le_abs_sub (T j N*H j N) (∑ d∈Icc 1 N, tw j d * H j (N/d))
  rw [abs_mul,abs_of_pos (by linarith : 0 < H j N)] at l
  nlinarith only [l,err,convolution_tw j N,mul_le_mul_of_nonneg_left h (abs_nonneg (T j N))]

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

def W (N : ℕ) := ∑ d∈Icc 1 N, Λ d / d

lemma total {N : ℕ} (np : 1≤N) : W N ≤ log N + (log 4+4) := by
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N from np)
  have floorSum : ∑ d∈Icc 1 N, Λ d * (↑(N/d:ℕ):ℝ) ≤ N*log N := by
    have id := convolution (fun _ => 1) N
    simp only [one_mul,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,Nat.add_sub_cancel] at id
    rw [←id]
    apply le_trans (sum_le_sum (g:=fun _ => log N) ?_)
    · simp
    intro i hi
    obtain ⟨ip,ile⟩ := mem_Icc.mp hi
    apply log_le_log (by exact_mod_cast (show 0 < i from ip))
    exact_mod_cast ile
  have h (d : ℕ) (hd : d∈Icc 1 N) :
      (N:ℝ)*(Λ d /d) - Λ d ≤ Λ d * (↑(N/d:ℕ):ℝ) := by
    have dp : 0<d := (mem_Icc.mp hd).1
    have r : (N:ℝ)/d-1 ≤ (↑(N/d:ℕ):ℝ) := by
      simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using
        (Nat.sub_one_lt_floor ((N:ℝ)/d)).le
    apply le_trans _ (mul_le_mul_of_nonneg_left r ArithmeticFunction.vonMangoldt_nonneg)
    exact le_of_eq (by ring)
  have u := sum_le_sum h
  rw [sum_sub_distrib,←mul_sum] at u
  apply le_of_mul_le_mul_left _ hN
  unfold W
  linarith only [u,psi_bound N,floorSum]

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace Arc
open Real
open scoped ArithmeticFunction.vonMangoldt

def flag (n : ℕ) := (1 + ch 0 n - ch 1 n - ch 2 n)/4
def yes (n : ℕ) := flag n * (Λ n / n)
def no (n : ℕ) := (1-flag n) * (Λ n / n)

lemma flag_bounds (n : ℕ) : 0≤flag n ∧ flag n≤1 := by
  have t : ∀ i : Fin 12,
      0 ≤ 1+tab 0 i.val-tab 1 i.val-tab 2 i.val ∧
        1+tab 0 i.val-tab 1 i.val-tab 2 i.val ≤ 4 := by decide
  let m := n%12
  have h : (0:ℝ) ≤ 1+ch 0 n-ch 1 n-ch 2 n ∧
      1+ch 0 n-ch 1 n-ch 2 n≤4 := by
    unfold ch
    exact_mod_cast t ⟨m,Nat.mod_lt n (by decide)⟩
  unfold flag
  constructor <;> linarith

lemma flag_yes {p : ℕ} (rp : p%12=7) : flag p=1 := by
  norm_num [flag,ch,rp,tab,show (2:Fin 3)≠0 by decide]

lemma flag_no {p : ℕ} (pp : p.Prime) (three : p≠3) (rp : p%12≠7) : flag p=0 := by
  have r : p%12=1 ∨ p%12=2 ∨ p%12=5 ∨ p%12=11 := by
    have nt : ¬3∣p := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
    have o := pp.eq_two_or_odd
    omega
  rcases r with r|r|r|r <;> norm_num [flag,ch,r,tab,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

lemma yes_nonneg (n : ℕ) : 0≤yes n := mul_nonneg (flag_bounds _).1
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma no_nonneg (n : ℕ) : 0≤no n := mul_nonneg (sub_nonneg.mpr (flag_bounds _).2)
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma yes_sum (N : ℕ) :
    4 * ∑ n∈Icc 1 N, yes n = W N + T 0 N - T 1 N - T 2 N := by
  unfold W T
  rw [mul_sum, ←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold yes flag tw; ring

lemma no_sum (N : ℕ) :
    4 * ∑ n∈Icc 1 N, no n = 3*W N - T 0 N + T 1 N + T 2 N := by
  unfold W T
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun n _ => by unfold no flag tw; ring

def residueC : ℝ := 10*(log 4+5)

theorem sums {N : ℕ} (np : 1≤N) :
    (∑ n∈Icc 1 N, yes n) ≤ (1/4:ℝ)*log N+residueC ∧
    (∑ n∈Icc 1 N, no n) ≤ (3/4:ℝ)*log N+residueC := by
  have h0 := abs_le.mp (twist 0 np)
  have h1 := abs_le.mp (twist 1 np)
  have h2 := abs_le.mp (twist 2 np)
  have ht := total np
  have lg : 0≤log 4 := by positivity
  unfold residueC
  constructor
  · linarith [yes_sum N]
  · linarith [no_sum N]

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real

def kept (N X : ℕ) := (Nat.primesLE N).filter fun p => p%12≠7 ∨ p^7≤X
def w (p : ℕ) := ((p:ℝ)-1)⁻¹

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

lemma kept_point {N X p : ℕ} (hp : p∈kept N X) :
    log p / p ≤ no p + (if p≤Nat.nthRoot 7 X then yes p else 0) +
        (if p=3 then log 3 / 3 else 0) := by
  obtain ⟨m,h⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primesLE.mp m).2
  have nn := no_nonneg p
  have yn := yes_nonneg p
  by_cases p3 : p=3
  · rw [if_pos p3,p3]
    push_cast
    subst p
    split <;> linarith
  rw [if_neg p3,add_zero]
  by_cases y : p≤Nat.nthRoot 7 X
  · rw [if_pos y,no,yes,ArithmeticFunction.vonMangoldt_apply_prime pr]
    exact le_of_eq (by ring)
  have ne := h.resolve_right fun l => y ((Nat.le_nthRoot_iff (by decide : 7≠0)).mpr l)
  rw [if_neg y,no,flag_no pr p3 ne,ArithmeticFunction.vonMangoldt_apply_prime pr]
  simp

lemma elementary_cap {N X : ℕ} (np : 0<N) (xp : 0<X) :
    (∑ p ∈ kept N X, log p / p) ≤ 3/4*log N+1/28*log X+2*residueC+log 3/3 := by
  let Y := Nat.nthRoot 7 X
  have yp : 1≤Y := (Nat.le_nthRoot_iff (by decide : 7≠0)).mpr (by rw [one_pow]; exact xp)
  have ys : Y^7≤X := (Nat.le_nthRoot_iff (by decide : 7≠0)).mp (le_refl Y)
  have ly := log_le_log (show 0<(Y:ℝ)^7 by positivity)
    (show (Y:ℝ)^7≤X by exact_mod_cast ys)
  rw [log_pow] at ly
  push_cast at ly
  have sub : kept N X ⊆ Icc 1 N := fun p hp => by
    obtain ⟨l,q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨q.one_le,l⟩
  have a := sum_le_sum (fun p (hp : p ∈ kept N X) => kept_point hp)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_ite_eq'] at a
  have sn : ∑ p∈kept N X, no p ≤ 3/4*log N+residueC :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => no_nonneg _)).trans (sums np).2
  have sb : (kept N X).filter (·≤Y) ⊆ Icc 1 Y := fun p hp =>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub (mem_filter.mp hp).1)).1,(mem_filter.mp hp).2⟩
  have sy : ∑ p∈kept N X with p≤Y, yes p ≤ 1/4*log Y+residueC :=
    (sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => yes_nonneg _)).trans (sums yp).1
  have e : (if 3∈kept N X then log 3/3 else 0) ≤ log 3/3 := by split <;> first | exact le_rfl | positivity
  dsimp only [Y] at sy ly
  linarith only [a,sn,sy,ly,e]

end Arc

end
end SigmaExcess

namespace SigmaExcess
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real

lemma wpos {p : ℕ} (pr : p.Prime) : 0<w p :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast pr.one_lt))

lemma correction (k : ℕ) :
    (∑ p ∈ Nat.primesLE (2^k), log p/(p*((p:ℝ)-1))) ≤ 4*log 4 := by
  have sum (j : ℕ) :
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) ≤ 2*log 4*∑ i ∈ range j, (1/2:ℝ)^i := by
    induction j with
    | zero =>
      have e : Nat.primesLE 1=∅ := by decide
      simp [e]
    | succ j ih => have b := layer j; rw [sum_range_succ]; linarith
  have b := (sum k).trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (show 0≤2*log 4 by positivity))
  linarith only [b]

def fixed : ℝ := 2*Arc.residueC+log 3/3+4*log 4

theorem mass {N X : ℕ} (np : 0<N) (xp : 0<X) :
    (∑ p ∈ kept N X, log p * w p) ≤ 3/4*log N+1/28*log X+fixed := by
  have sub : kept N X ⊆ Nat.primesLE (2^N) := fun p hp => by
    obtain ⟨l,q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨l.trans (Nat.lt_two_pow_self).le,q⟩
  have upper : (∑ p ∈ kept N X, log p/(p*((p:ℝ)-1))) ≤ 4*log 4 := by
    apply le_trans _ (correction N)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_nonneg (log_nonneg h.le) (by positivity)
  have eq : (∑ p ∈ kept N X, log p * w p)=
      (∑ p ∈ kept N X, log p/p) + ∑ p ∈ kept N X, log p/(p*((p:ℝ)-1)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have a : (p:ℝ)≠0 := by exact_mod_cast pr.ne_zero
    have z : (p:ℝ)-1≠0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast pr.one_lt))
    unfold w
    field_simp
    ring
  unfold fixed
  linarith only [eq,upper,Arc.elementary_cap np xp]

end
end SigmaExcess

end
end SigmaCeiling

/- Compare prime and integer sums at real part 1+1/log N. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace SigmaExcess.Phase
open Real Filter Topology

def r (a : ℝ) (p : ℕ) : ℝ := (p:ℝ)^(-a)
def A (a : ℝ) (p : ℕ) : ℝ := (1-r a p)⁻¹

lemma small {p : ℕ} (pr : p.Prime) {a : ℝ} (ha : 1≤a) :
    0<r a p ∧ r a p ≤ (p:ℝ)⁻¹ ∧ r a p < 1 := by
  have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  have v : r a p ≤ (p:ℝ)⁻¹ := by
    rw [r,Real.rpow_neg (by positivity)]
    exact (inv_anti₀ (by positivity)) ((Real.rpow_one (p:ℝ)).symm.le.trans
      (rpow_le_rpow_of_exponent_le pp.le ha))
  exact ⟨by unfold r; positivity,v,v.trans_lt (inv_lt_one_of_one_lt₀ pp)⟩

def powers (a : ℝ) : ℕ →* ℝ where
  toFun := r a
  map_one' := by simp [r]
  map_mul' x y := by simp only [r,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y)]

lemma partial_sum {S : Finset ℕ} {Y : ℕ} (h : ∀ p∈S, Nat.Prime p)
    (sub : Nat.primesLE Y ⊆ S) {a : ℝ} (ha : 1≤a) :
    (∑ m ∈ Icc 1 Y, r a m) ≤ ∏ p ∈ S, A a p := by
  classical
  have all : ∀ {p : ℕ}, p.Prime → ‖powers a p‖ < 1 := by
    intro p hp
    change ‖r a p‖ < 1
    rw [Real.norm_eq_abs,abs_of_pos (small hp ha).1]
    exact (small hp ha).2.2
  have ep := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric all S).2
  rw [filter_true_of_mem h] at ep
  let t := (Icc 1 Y).subtype (· ∈ Nat.factoredNumbers S)
  have e : (∑ m ∈ t, powers a m.val) = (∑ m ∈ Icc 1 Y, r a m) := by
    rw [show t = (Icc 1 Y).subtype (· ∈ Nat.factoredNumbers S) from rfl,
      sum_subtype_eq_sum_filter (powers a)]
    have ok : ∀ m ∈ Icc 1 Y, m ∈ Nat.factoredNumbers S := by
      intro m hm
      obtain ⟨mp,l⟩ := mem_Icc.mp hm
      apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
      intro p hp
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
      exact sub (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd mp d).trans l,pr⟩)
    rw [filter_true_of_mem ok]
    rfl
  rw [←e]
  apply (ep.summable.sum_le_tsum t ?_).trans ep.tsum_eq.le
  intro m _
  change 0≤r a m.val
  unfold r
  positivity

def s (N : ℕ) : ℝ := 1+1/log N

lemma shifted {N : ℕ} (ng : 1<N) : 1 < s N := by
  have g : 0<log N := log_pos (by exact_mod_cast ng)
  unfold s
  exact lt_add_of_pos_right _ (by positivity)

lemma large_r {m N : ℕ} (ng : 1<N) (mp : 0 < m) (le : m≤N) :
    (m:ℝ)⁻¹ ≤ 3*r (s N) m := by
  have g : 0<log N := log_pos (by exact_mod_cast ng)
  have mp' : 0<(m:ℝ) := by exact_mod_cast mp
  have e : (m:ℝ)^(1/log N) ≤ 3 := by
    rw [rpow_def_of_pos mp']
    apply le_trans _ exp_one_lt_three.le
    rw [exp_le_exp,mul_one_div,div_le_one g]
    exact log_le_log mp' (by exact_mod_cast le)
  rw [r,s,rpow_neg mp'.le,rpow_add mp',rpow_one,←div_eq_mul_inv,
    le_div_iff₀ (by positivity),←mul_assoc,inv_mul_cancel₀ mp'.ne',one_mul]
  exact e

def P (N X : ℕ) := ∏ p ∈ kept N X, A (s N) p

lemma kp {N X p : ℕ} (hp : p ∈ kept N X) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

lemma log_le_prod {N X : ℕ} (ng : 1<N) (le : N≤X) : log N ≤ 21 * P N X := by
  let Y := Nat.nthRoot 7 N
  have yn : Y^7≤N := (Nat.le_nthRoot_iff (by decide : 7≠0)).mp (le_refl Y)
  have yl := (Nat.le_self_pow (by decide : 7≠0) Y).trans yn
  have sub : Nat.primesLE Y ⊆ kept N X := by
    intro p hp
    obtain ⟨u,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨u.trans yl,pr⟩,
      Or.inr ((Nat.pow_le_pow_left u _).trans (yn.trans le))⟩
  have t : (∑ m ∈ Icc 1 Y, (m:ℝ)⁻¹) ≤ 3 * P N X := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (partial_sum (fun _ hp => kp hp) sub
      (shifted ng).le) (by norm_num : (0:ℝ)≤3))
    rw [mul_sum]
    exact sum_le_sum fun m hm => large_r ng (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans yl)
  have h := log_add_one_le_harmonic Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have g := log_le_log (show 0<(N:ℝ) by positivity)
    (show (N:ℝ)≤((Y+1:ℕ):ℝ)^7 by exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 7≠0) N).le)
  rw [log_pow] at g
  push_cast at g h
  linarith only [t,g,h]

lemma positive {N X : ℕ} (ng : 1<N) : 0<P N X :=
  prod_pos fun _ hp => inv_pos.mpr (sub_pos.mpr (small (kp hp) (shifted ng).le).2.2)

end SigmaExcess.Phase

end
end SigmaCeiling

/- Nonzero frequencies of the logarithmic phases have bounded weighted sums. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open ArithmeticFunction Real Filter Topology

def c (n : ℕ) : ℂ := (Λ n : ℂ) / Real.log n

def F := LSeries c
lemma abscissa {z : ℂ} (hz : 1 < z.re) :
    LSeries.abscissaOfAbsConv c < (z.re : EReal) := by
  have b : LSeries.abscissaOfAbsConv c ≤ 1 := by
    apply LSeries.abscissaOfAbsConv_le_of_le_const
    refine ⟨1, fun n _ => ?_⟩
    have a : 0 ≤ Λ n := vonMangoldt_nonneg
    have l := vonMangoldt_le_log (n:=n)
    have d : 0 ≤ Real.log n := a.trans l
    simp only [c,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg d]
    rcases d.eq_or_lt with t | t
    · simp [←t]
    exact (div_le_one t).mpr l
  exact b.trans_lt (by simpa using EReal.coe_lt_coe_iff.mpr hz)

lemma diff {z : ℂ} (hz : 1 < z.re) : DifferentiableAt ℂ F z :=
  (LSeries_hasDerivAt (abscissa hz)).differentiableAt

lemma slope {z : ℂ} (hz : 1 < z.re) :
    deriv F z = deriv riemannZeta z / riemannZeta z := by
  have e : riemannZeta =ᶠ[𝓝 z] fun a => Complex.exp (F a) := by
    filter_upwards [(Complex.continuous_re.tendsto z).eventually_const_lt hz] with a ha
    exact (riemannZeta_eq_exp_LSeries ha).symm
  have h := ((diff hz).hasDerivAt.cexp.congr_of_eventuallyEq e).deriv
  rw [h, ←e.eq_of_nhds,mul_comm,mul_div_cancel_right₀ _ (riemannZeta_ne_zero_of_one_le_re hz.le)]

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess.Phase Real Filter Topology

def point (u t : ℝ) := (u:ℂ) - Complex.I * (t:ℂ)

@[simp] lemma point_re (u t : ℝ) : (point u t).re = u := by simp [point]

lemma cast_limit : Tendsto (fun N => (s N:ℂ)) atTop (𝓝 1) := by
  have st : Tendsto s atTop (𝓝 1) := by
    have t := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    unfold s
    simpa [Function.comp_def,Pi.inv_def,one_div] using t.const_add 1
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp st

lemma along {t : ℝ} (ht : t≠0) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ‖F (point (s N) t)‖ ≤ B := by
  let z := point 1 t
  have ne : z ≠ 1 := by
    intro e
    have h := congrArg Complex.im e
    simp [z,point,ht] at h
  have an := analyticOn_riemannZeta z ne
  let G := fun w => deriv riemannZeta w / riemannZeta w
  have g : ContinuousAt G z :=
    an.deriv.continuousAt.div an.continuousAt
      (riemannZeta_ne_zero_of_one_le_re (by simp [z]))
  let M := ‖G z‖ + 1
  have mp : 0 ≤ M := by unfold M; positivity
  obtain ⟨δ,dp,bd⟩ := Metric.eventually_nhds_iff.mp
    (g.norm.eventually (gt_mem_nhds (show ‖G z‖ < M by unfold M; linarith)))
  let D := Metric.ball z δ ∩ {w : ℂ | 1 < w.re}
  have cv : Convex ℝ D := (convex_ball z δ).inter
    (convex_halfSpace_gt Complex.reLm.isLinear 1)
  have dm : ∀ᶠ N : ℕ in atTop, point (s N) t ∈ D := by
    have l : Tendsto (fun N => point (s N) t) atTop (𝓝 z) := by
      simpa [z,point] using cast_limit.sub_const (Complex.I * (t:ℂ))
    filter_upwards [l.eventually (Metric.ball_mem_nhds z dp),eventually_gt_atTop 1] with N h a
    exact ⟨h,by simpa only [Set.mem_ofPred_eq,point_re] using shifted a⟩
  obtain ⟨j,hj⟩ := dm.exists
  let v := point (s j) t
  refine ⟨M * (δ + δ) + ‖F v‖,?_⟩
  filter_upwards [dm] with N h
  have b : ∀ w ∈ D, ‖deriv F w‖ ≤ M := by
    intro w hw
    rw [slope hw.2]
    exact (bd (Metric.mem_ball.mp hw.1)).le
  have q := cv.norm_image_sub_le_of_norm_deriv_le (fun _ hw => diff hw.2) b hj h
  have l : ‖point (s N) t - v‖ ≤ δ + δ := by
    rw [←dist_eq_norm]
    exact (dist_triangle _ z _).trans
      (add_le_add (Metric.mem_ball.mp h.1).le (dist_comm z v ▸ (Metric.mem_ball.mp hj.1).le))
  exact (norm_le_norm_sub_add _ (F v)).trans
    (add_le_add_left (q.trans (mul_le_mul_of_nonneg_left l mp)) _)

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real Filter Topology SigmaExcess.Phase
open scoped ArithmeticFunction.vonMangoldt

lemma parts (u t : ℝ) (n : ℕ) :
    ‖LSeries.term c (point u t) n‖ = (LSeries.term c (u:ℂ) n).re := by
  have a : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have l : 0 ≤ log n := a.trans ArithmeticFunction.vonMangoldt_le_log
  have e : (n:ℂ)^(u:ℂ) = ((n:ℝ)^u:ℝ) := by
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  rw [LSeries.norm_term_eq,point_re,LSeries.term_def,e]
  split
  · simp
  simp only [c,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg l,
    ←Complex.ofReal_div,Complex.ofReal_re]

lemma summ {u : ℝ} (hu : 1 < u) (t : ℝ) :
    Summable (LSeries.term c (point u t)) :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa (by simpa using hu))

lemma total {u : ℝ} (hu : 1 < u) (t : ℝ) :
    (∑' n, ‖LSeries.term c (point u t) n‖) = log ‖riemannZeta (u:ℂ)‖ := by
  have h : (1:ℝ) < (u:ℂ).re := hu
  have sum : Summable (LSeries.term c (u:ℂ)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa h)
  simp only [parts,←Complex.re_tsum sum]
  change (F u).re = _
  rw [←riemannZeta_eq_exp_LSeries h,Complex.norm_exp,Real.log_exp]
  rfl

lemma top : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
    (∑' n, ‖LSeries.term c (point (s N) t) n‖) ≤ log (log N) + log 2 := by
  have nc : Tendsto (fun N => (s N:ℂ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cast_limit,?_⟩
    filter_upwards [eventually_gt_atTop 1] with N ng
    show (s N:ℂ)≠1
    exact_mod_cast (shifted ng).ne'
  have f := (riemannZeta_residue_one.comp nc).norm
  filter_upwards [f.eventually_lt_const (show ‖(1:ℂ)‖ < 2 by simp),
    eventually_gt_atTop 1] with N h ng
  intro t
  have l : 0<log N := log_pos (by exact_mod_cast ng)
  have e : ‖(s N:ℂ) - 1‖ = 1/log N := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (shifted ng)),s,add_sub_cancel_left]
  change ‖((s N:ℂ)-1)*riemannZeta (s N:ℂ)‖ < 2 at h
  rw [norm_mul,e,one_div,inv_mul_eq_div,div_lt_iff₀ l,mul_comm] at h
  rw [total (shifted ng),←log_mul l.ne' (by norm_num)]
  exact log_le_log (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re (shifted ng).le)) h.le

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real SigmaExcess Phase
open scoped ArithmeticFunction.vonMangoldt

def chi (t : ℝ) (p : ℕ) := Complex.exp (Complex.I * ((t * log p:ℝ):ℂ))

lemma chi_norm (t : ℝ) (p : ℕ) : ‖chi t p‖=1 := Complex.norm_exp_I_mul_ofReal _

lemma prime {p : ℕ} (pr : p.Prime) (u t : ℝ) :
    LSeries.term c (point u t) p=(r u p:ℂ)*chi t p := by
  have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have l : (log p:ℂ) ≠ 0 := by exact_mod_cast (log_pos (by exact_mod_cast pr.one_lt : (1:ℝ) < p)).ne'
  rw [LSeries.term_of_ne_zero pr.ne_zero,c,ArithmeticFunction.vonMangoldt_apply_prime pr,
    div_self l,one_div,←Complex.cpow_neg]
  unfold r chi point
  rw [Real.rpow_def_of_pos pp,Complex.ofReal_exp,←Complex.exp_add,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast pr.ne_zero : (p:ℂ)≠0)]
  congr 1
  push_cast
  ring

lemma inv_le {p : ℕ} (pr : p.Prime) : (p:ℝ)⁻¹ ≤ w p := by
  have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  exact inv_anti₀ (sub_pos.mpr pp) (by linarith)

lemma compare {p N : ℕ} (pr : p.Prime) (ng : 1<N) :
    w p - r (s N) p ≤ log p/(p*((p:ℝ)-1))/log 2 + log p * w p/log N := by
  have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  have po : 0<(p:ℝ) := by positivity
  have l : 0<log N := log_pos (by exact_mod_cast ng)
  have lp := log_pos pp
  have l2 : 0<log 2 := log_pos (by norm_num)
  have v : w p - (p:ℝ)⁻¹ ≤ log p/(p*((p:ℝ)-1))/log 2 := by
    have e : 0 < (p:ℝ)-1 := sub_pos.mpr pp
    unfold w
    field_simp
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast pr.two_le : (2:ℝ) ≤ p)]
  have rr : r (s N) p = (p:ℝ)⁻¹ * exp (-(log p/log N)) := by
    rw [r,rpow_def_of_pos po,←exp_log po,←exp_neg,exp_log po,←exp_add,s]
    congr 1
    ring
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-(log p/log N))) (inv_nonneg.mpr po.le)
  have a := mul_le_mul_of_nonneg_right (inv_le pr) (show 0≤log p/log N by positivity)
  rw [rr,show log p * w p/log N = w p * (log p/log N) by ring]
  linarith only [v,a,b]

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess Phase Real Filter

def W (N X : ℕ) := ∑ p ∈ kept N X, w p

def Rsum (N X : ℕ) := ∑ p ∈ kept N X, r (s N) p

def cost : ℝ := 4*log 4 / log 2 + 2

lemma lower {N X : ℕ} (ng : 1<N) (le : N≤X) : log (log N) - log 21 ≤ W N X := by
  have h := log_le_log (log_pos (by exact_mod_cast ng : (1:ℝ)<N)) (log_le_prod ng le)
  rw [log_mul (by positivity) (positive ng).ne'] at h
  apply le_trans (show log (log N) - log 21 ≤ log (P N X) by linarith only [h])
  unfold P W A
  rw [log_prod (fun _ hp => (inv_pos.mpr (sub_pos.mpr (small (kp hp) (shifted ng).le).2.2)).ne')]
  apply sum_le_sum
  intro p hp
  have pr := kp hp
  have pp : (1:ℝ) < p := by exact_mod_cast pr.one_lt
  obtain ⟨_,b,t⟩ := small pr (shifted ng).le
  apply (log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr t))).trans
  have e : (1-(p:ℝ)⁻¹)⁻¹-1 = w p := by
    have h₁ := sub_pos.mpr pp
    have h₂ : 0<(p:ℝ) := by positivity
    unfold w
    field_simp
    ring
  rw [←e]
  exact sub_le_sub (inv_anti₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ pp))
    (sub_le_sub_left b _)) (le_refl _)

lemma errors : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, W N X - Rsum N X ≤ cost := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop fixed] with N ng fb
  intro X
  have np := Nat.zero_lt_of_lt ng
  have l : 0 < log N := log_pos (by exact_mod_cast ng)
  have d : (∑ p ∈ kept N X, log p/(p*((p:ℝ)-1))) ≤ 4*log 4 := by
    apply le_trans _ (correction N)
    have sub : kept N X ⊆ Nat.primesLE (2^N) := fun p hp => by
      obtain ⟨u,q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
      exact Nat.mem_primesLE.mpr ⟨u.trans Nat.lt_two_pow_self.le,q⟩
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have h : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_nonneg (log_nonneg h.le) (by positivity)
  have b : (∑ p ∈ kept N X, log p * w p) ≤ 2*log N := by
    have sub : kept N X ⊆ kept N (N^7) := fun p hp => by
      have t := (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨t,Or.inr (Nat.pow_le_pow_left (Nat.mem_primesLE.mp t).1 _)⟩
    have m := mass np (pow_pos np 7)
    rw [Nat.cast_pow,log_pow] at m
    change fixed ≤ log N at fb
    norm_num at m
    apply le_trans _ (show (∑ p ∈ kept N (N^7), log p * w p) ≤ 2*log N by linarith)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    exact mul_nonneg (log_nonneg (by exact_mod_cast (kp hp).one_lt.le)) (wpos (kp hp)).le
  unfold W Rsum cost
  rw [←sum_sub_distrib]
  apply (sum_le_sum fun _ hp => compare (kp hp) ng).trans
  rw [sum_add_distrib,←sum_div,←sum_div]
  exact add_le_add (div_le_div_of_nonneg_right d (by positivity)) ((div_le_iff₀ l).mpr b)

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess Phase Real Filter

lemma tail {f : ℕ → ℂ} (h : Summable f) (K : Finset ℕ) :
    ‖∑ p ∈ K, f p‖ ≤ ‖∑' n, f n‖ + (∑' n, ‖f n‖) - ∑ p ∈ K, ‖f p‖ := by
  rw [←h.sum_add_tsum_compl (s:=K),←h.norm.sum_add_tsum_compl (s:=K)]
  have u := norm_tsum_le_tsum_norm (h.norm.subtype (fun n => n ∉ K))
  have a := norm_sub_le ((∑ p ∈ K, f p) + ∑' n : {n // n ∉ K}, f n) (∑' n : {n // n ∉ K}, f n)
  rw [add_sub_cancel_right] at a
  change ‖∑' n : {n // n ∉ K}, f n‖ ≤ ∑' n : {n // n ∉ K}, ‖f n‖ at u
  rw [add_left_comm _ (∑ p ∈ K, ‖f p‖) _,add_sub_cancel_left]
  exact a.trans (add_le_add_right u _)

lemma delta {N X : ℕ} (ng : 1<N) (t : ℝ) :
    ‖(∑ p ∈ kept N X, (w p:ℂ) * chi t p) -
      ∑ p ∈ kept N X, LSeries.term c (point (s N) t) p‖ ≤ W N X - Rsum N X := by
  unfold W Rsum
  rw [←sum_sub_distrib,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  have pr := kp hp
  have b := (small pr (shifted ng).le).2.1.trans (inv_le pr)
  rw [prime pr,←sub_mul,norm_mul,chi_norm,mul_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr b)]

theorem mode {t : ℝ} (ht : t≠0) : ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N≤X →
    ‖∑ p ∈ kept N X, (w p:ℂ) * chi t p‖ ≤ B := by
  obtain ⟨B,b⟩ := along ht
  refine ⟨B + 2*cost + log 21 + log 2,?_⟩
  filter_upwards [eventually_gt_atTop 1,b,top,errors] with N ng bd up en
  intro X le
  let f := LSeries.term c (point (s N) t)
  have e : (∑ p ∈ kept N X, ‖f p‖) = Rsum N X := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [prime (kp hp),norm_mul,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (small (kp hp) (shifted ng).le).1]
  have a := tail (summ (shifted ng) t) (kept N X)
  rw [e] at a
  change ‖∑' n, f n‖ ≤ B at bd
  have h := norm_le_norm_sub_add (∑ p ∈ kept N X, (w p:ℂ) * chi t p) (∑ p ∈ kept N X, f p)
  linarith only [a,h,bd,delta (X:=X) ng t,up t,lower ng le,en X]

end
end SigmaHarmonic

open SigmaExcess SigmaExcess.Phase SigmaHarmonic Real Filter

theorem weight_cap : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, W N X ≤ log (log N)+log 2+cost := by
  filter_upwards [eventually_gt_atTop 1,errors,SigmaHarmonic.top] with N ng e b
  intro X
  let f := LSeries.term c (point (s N) 0)
  have eq : (∑ p ∈ kept N X, ‖f p‖) = Rsum N X := by
    apply sum_congr rfl
    intro p hp
    unfold f
    rw [prime (kp hp),norm_mul,chi_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (small (kp hp) (shifted ng).le).1]
  have a := (summ (shifted ng) 0).norm.sum_le_tsum (kept N X) (fun _ _ => norm_nonneg _)
  rw [←show f = LSeries.term c (point (s N) 0) from rfl,eq] at a
  have r := a.trans (b 0)
  linarith only [e X,r]

end
end SigmaCeiling

/- Approximate the periodic correction by trigonometric polynomials and compute its integral. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess Phase Real Filter MeasureTheory

abbrev T := AddCircle (1:ℝ)
abbrev Tests := C(T,ℂ)

def arg (p : ℕ) : T := ((-(7/2)*log p : ℝ) : T)

def mean (g : Tests) := ∫ t, g t ∂AddCircle.haarAddCircle

lemma mean_le (g : Tests) : ‖mean g‖ ≤ ‖g‖ := by
  have h : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖g t‖ ≤ ‖g‖ :=
    ae_of_all _ g.norm_coe_le_norm
  simpa [mean] using norm_integral_le_of_norm_le_const h

lemma mean_add (g f : Tests) : mean (g+f) = mean g + mean f :=
  integral_add (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma mean_smul (a : ℂ) (g : Tests) : mean (a • g) = a * mean g :=
  integral_const_mul a _

def D (N X : ℕ) : Tests →ₗ[ℂ] ℂ where
  toFun g := ∑ p ∈ kept N X, (w p:ℂ) * (g (arg p) - mean g)
  map_add' g f := by
    simp only [mean_add,ContinuousMap.add_apply,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' a g := by
    simp only [mean_smul,ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma D_le (N X : ℕ) (g : Tests) : ‖D N X g‖ ≤ 2*‖g‖*W N X := by
  change ‖∑ p ∈ kept N X, (w p:ℂ) * (g (arg p) - mean g)‖ ≤ _
  apply (norm_sum_le _ _).trans
  rw [W,mul_sum]
  apply sum_le_sum
  intro p hp
  have a := wpos (kp hp)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,mul_comm]
  apply mul_le_mul_of_nonneg_right _ a.le
  exact (norm_sub_le _ _).trans (by linarith only [g.norm_coe_le_norm (arg p),mean_le g])

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess Phase Real Filter MeasureTheory

def bounded (g : Tests) : Prop :=
  ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N≤X → ‖D N X g‖ ≤ B

lemma mean_zero (g : Tests) : mean g = fourierCoeff g 0 := by
  simp only [mean,fourierCoeff,neg_zero,fourier_zero,one_smul]

lemma single (k : ℤ) : bounded (fourier k) := by
  by_cases h : k=0
  · subst k
    refine ⟨0,Eventually.of_forall fun N X _ => ?_⟩
    have m : mean (fourier 0) = 1 := by
      rw [mean_zero,fourierCoeff_fourier]
      simp
    simp only [D,LinearMap.coe_mk,AddHom.coe_mk,fourier_zero,m,sub_self,mul_zero,
      sum_const_zero,norm_zero,le_refl]
  have m : mean (fourier k) = 0 := by
    rw [mean_zero,fourierCoeff_fourier]
    simp [Ne.symm h]
  let t := -7 * π * (k : ℝ)
  have nt : t≠0 := by unfold t; exact mul_ne_zero (by positivity) (by exact_mod_cast h)
  obtain ⟨B,b⟩ := mode nt
  refine ⟨B,?_⟩
  filter_upwards [b] with N bd
  intro X le
  have e : D N X (fourier k) = ∑ p ∈ kept N X, (w p:ℂ) * chi t p := by
    simp only [D,LinearMap.coe_mk,AddHom.coe_mk]
    apply sum_congr rfl
    intro p _
    rw [m,sub_zero,arg,fourier_coe_apply,chi]
    unfold t
    congr 2
    push_cast
    ring
  rw [e]
  exact bd X le

-- Related criterion for unweighted rotations: submitted/9c337f8b7201010ec4c6.lean (via LTS Wiki).
lemma poly {g : Tests} (h : g ∈ Submodule.span ℂ (Set.range fourier)) : bounded g := by
  induction h using Submodule.span_induction with
  | mem g h => obtain ⟨k,rfl⟩ := h; exact single k
  | zero => exact ⟨0,Eventually.of_forall fun _ _ _ => by simp⟩
  | add g f _ _ a b =>
    obtain ⟨A,ha⟩ := a
    obtain ⟨B,hb⟩ := b
    refine ⟨A+B,?_⟩
    filter_upwards [ha,hb] with N u v
    intro X le
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (u X le) (v X le))
  | smul z g _ a =>
    obtain ⟨A,ha⟩ := a
    refine ⟨‖z‖ * A,?_⟩
    filter_upwards [ha] with N u
    intro X le
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (u X le) (norm_nonneg _)

theorem equi (g : Tests) {ε : ℝ} (ep : 0<ε) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N≤X → ‖D N X g‖ ≤ ε * W N X + B := by
  let L := Submodule.span ℂ (Set.range (fourier : ℤ → Tests))
  have h : g ∈ closure (L:Set Tests) := by
    rw [←Submodule.topologicalClosure_coe]
    unfold L Tests T
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,hf,d⟩ := Metric.mem_closure_iff.mp h (ε/2) (by positivity)
  rw [dist_eq_norm] at d
  obtain ⟨B,b⟩ := poly hf
  refine ⟨B,?_⟩
  filter_upwards [b] with N hN
  intro X le
  have w : 0≤W N X := sum_nonneg fun _ hp => (wpos (kp hp)).le
  apply (norm_le_norm_sub_add _ (D N X f)).trans
  rw [←map_sub]
  exact add_le_add ((D_le N X (g-f)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [d]) w)) (hN X le)

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real

def hinge (b y : ℝ) := max 0 (y-b) - (1/2-b)*y

lemma endpoints {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) :
    hinge b (-1/2) = hinge b (-1/2+1) := by
  unfold hinge
  rw [max_eq_left (by linarith : -1/2-b ≤ 0),max_eq_right (by linarith : 0 ≤ -1/2+1-b)]
  ring

def tent {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) : Tests where
  toFun := AddCircle.liftIco 1 (-1/2) (fun y => (hinge b y:ℂ))
  continuous_toFun := AddCircle.liftIco_continuous
    (congrArg Complex.ofReal (endpoints lo hi)) (by unfold hinge; fun_prop)

lemma on_segment {b y : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2)
    (hy : y ∈ Set.Icc (-1/2) (1/2:ℝ)) : tent lo hi y = hinge b y := by
  change AddCircle.liftIco 1 (-1/2) (fun u => (hinge b u:ℂ)) (y:T) = _
  have h : y ≤ -1/2+1 := by linarith only [hy.2]
  rcases h.eq_or_lt with h|h
  · rw [h,AddCircle.coe_add_period,←endpoints lo hi,
      AddCircle.liftIco_coe_apply (by constructor <;> norm_num :
        (-1/2:ℝ) ∈ Set.Ico (-1/2) (-1/2+1))]
  exact AddCircle.liftIco_coe_apply ⟨hy.1,h⟩

lemma peak {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) (z : T) :
    (tent lo hi z).re ≤ (1/2-b)/2 := by
  let y := (AddCircle.equivIco 1 (-1/2) z).val
  have a : y ∈ Set.Ico (-1/2) (-1/2+1) := (AddCircle.equivIco 1 (-1/2) z).property
  have hy : y ∈ Set.Icc (-1/2) (1/2:ℝ) := ⟨a.1,by linarith only [a.2]⟩
  have e : (y:T) = z := (AddCircle.equivIco 1 (-1/2)).symm_apply_apply z
  rw [←e]
  rw [on_segment lo hi hy,Complex.ofReal_re,hinge]
  obtain ⟨l,u⟩ := hy
  rcases le_total 0 (y-b) with h|h
  · rw [max_eq_right h]
    nlinarith only [mul_nonneg (show 0≤1/2+b by linarith) (sub_nonneg.mpr u)]
  rw [max_eq_left h]
  nlinarith only [mul_nonneg (show 0≤1/2+y by linarith) (sub_nonneg.mpr hi)]

lemma support {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) (y : ℝ) :
    (tent lo hi y).re ≤ hinge b y := by
  by_cases hy : y ∈ Set.Icc (-1/2) (1/2:ℝ)
  · rw [on_segment lo hi hy,Complex.ofReal_re]
  apply (peak lo hi _).trans
  unfold hinge
  rcases lt_or_ge y (-1/2) with l|l
  · nlinarith only [le_max_left 0 (y-b),mul_nonneg (sub_nonneg.mpr hi)
      (show 0≤-1/2-y by linarith)]
  have h : 1/2≤y := le_of_not_ge (fun u => hy ⟨l,u⟩)
  nlinarith only [le_max_right 0 (y-b),mul_nonneg (show 0≤1/2+b by linarith) (sub_nonneg.mpr h)]

end
end SigmaHarmonic

namespace SigmaHarmonic
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open Real MeasureTheory

lemma area {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) :
    (∫ y in (-1/2)..(1/2), hinge b y) = (1/2-b)^2/2 := by
  have h : Continuous (fun y : ℝ => max 0 (y-b)) := by fun_prop
  have a : (∫ y in (-1/2)..b, max 0 (y-b)) = 0 := by
    apply Eq.trans (b:=(∫ _y in (-1/2:ℝ)..b, (0:ℝ)))
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le lo]
      exact fun y hy => max_eq_left (sub_nonpos.mpr hy.2)
    simp
  have c : (∫ y in b..(1/2), max 0 (y-b)) = (1/2-b)^2/2 := by
    apply Eq.trans (b:=(∫ y in b..(1/2), y-b))
    · apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hi]
      exact fun y hy => max_eq_right (sub_nonneg.mpr hy.1)
    rw [intervalIntegral.integral_sub (f:=fun y : ℝ => y) (continuous_id.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
    ring
  unfold hinge
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
      ((show Continuous (fun y : ℝ => (1/2-b)*y) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_id,
    ←intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ b)
      (h.intervalIntegrable b _),a,c]
  ring

lemma average {b : ℝ} (lo : -1/2 ≤ b) (hi : b ≤ 1/2) :
    mean (tent lo hi) = (((1/2-b)^2/2:ℝ):ℂ) := by
  rw [mean_zero,fourierCoeff_eq_intervalIntegral _ _ (-1/2)]
  simp only [neg_zero,fourier_zero,one_smul,div_one,show (-1/2:ℝ)+1=1/2 by norm_num]
  rw [←area lo hi,←intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1/2:ℝ)≤1/2)]
  exact fun _ hy => on_segment lo hi hy

end
end SigmaHarmonic

end
end SigmaCeiling

/- Apply a translated tent to arbitrary integer labels, uniformly in all labels. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess SigmaHarmonic Real Filter
open MeasureTheory

def dev (m : ℕ → ℕ) (p : ℕ) : ℝ := m p - 7/2*log p

def net (m : ℕ → ℕ) (t Y : ℕ) : ℝ :=
  ∑ p∈kept t Y, dev m p * w p

def excess (m : ℕ → ℕ) (b : ℝ) (t Y : ℕ) : ℝ :=
  ∑ p∈kept t Y, max 0 (dev m p - b) * w p

lemma reduce_arg (m : ℕ → ℕ) (p : ℕ) : (dev m p : T) = arg p := by
  have e : ((m p:ℝ) : T) = 0 := by
    apply (AddCircle.coe_eq_zero_iff 1).mpr
    exact ⟨(m p:ℤ),by simp [zsmul_eq_mul]⟩
  rw [dev,sub_eq_add_neg,AddCircle.coe_add,e,zero_add,arg,neg_mul]

def rotate (g : Tests) (r : ℝ) : Tests where
  toFun := fun z => g (z-(r:T))
  continuous_toFun := g.continuous.comp (continuous_id.sub continuous_const)

lemma mean_rotate (g : Tests) (r : ℝ) : mean (rotate g r) = mean g :=
  integral_sub_right_eq_self g (r:T)

lemma moved {b r : ℝ} (lo : -1/2≤b-r) (hi : b-r≤1/2) (m : ℕ → ℕ) (p : ℕ) :
    (rotate (tent lo hi) r (arg p)).re ≤
      max 0 (dev m p-b) - (1/2-(b-r))*(dev m p-r) := by
  have a := support lo hi (dev m p-r)
  rw [AddCircle.coe_sub,reduce_arg,hinge,sub_sub_sub_cancel_right] at a
  exact a

lemma translated {b r : ℝ} (lo : -1/2≤b-r) (hi : b-r≤1/2) (m : ℕ → ℕ) (t Y : ℕ) :
    (1/2-(b-r))*(net m t Y - r*W t Y) + ((1/2-(b-r))^2/2)*W t Y +
      (D t Y (rotate (tent lo hi) r)).re ≤ excess m b t Y := by
  unfold net W excess
  simp only [D,LinearMap.coe_mk,AddHom.coe_mk,Complex.re_sum,Complex.mul_re,
    Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    mean_rotate,average lo hi,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  linarith only [mul_le_mul_of_nonneg_right (moved lo hi m p) (wpos (Phase.kp hp)).le]

theorem tent_gain {b a : ℝ} (lo : -3/8≤b) (hi : b < 5/8) (al : a<(5/8-b)^2/2)
    :
    ∃ C : ℝ, ∀ᶠ t : ℕ in atTop, ∀ Y : ℕ, t≤Y → ∀ m : ℕ → ℕ,
      (5/8-b)*(net m t Y - W t Y/8) + a*W t Y - C ≤ excess m b t Y := by
  have u : -1/2 ≤ b-1/8 := by linarith
  have v : b-1/8 ≤ 1/2 := by linarith
  obtain ⟨C,f⟩ := equi (rotate (tent u v) (1/8)) (sub_pos.mpr al)
  refine ⟨C,?_⟩
  filter_upwards [f] with t g
  intro Y le m
  have z := (abs_le.mp ((Complex.abs_re_le_norm _).trans (g Y le))).1
  linarith only [translated u v m t Y,z]

end
end SigmaCeiling

/- The static inequality with a strict saving in the logarithmic error. -/

namespace SigmaCeiling
open Finset
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaExcess SigmaHarmonic Real Filter
lemma net_lower (m : ℕ → ℕ) {t Y : ℕ} (tp : 0<t) (yp : 0<Y) :
    (∑ p∈kept t Y, (m p:ℝ)*w p) - (21/8*log t + 1/8*log Y) - 7/2*fixed ≤ net m t Y := by
  simp only [net,dev,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
  linarith only [mass tp yp]

lemma choose_slope {a r c : ℝ} (a0 : a<r) (cp : 0<c) :
    ∃ δ : ℝ, 0≤δ ∧ δ<1/8 ∧ 0<r-a+c*δ-c/8 := by
  have h : (a-r)/c+1/8 < 1/8 := by
    have u := (div_lt_iff₀ cp).mpr (by linarith : a-r < 0*c)
    linarith
  obtain ⟨δ,l,u⟩ := exists_between (max_lt (by norm_num : (0:ℝ)<1/8) h)
  obtain ⟨p,e⟩ := max_lt_iff.mp l
  refine ⟨δ,p.le,u,?_⟩
  have f := (div_lt_iff₀ cp).mp (by linarith : (a-r)/c < δ-1/8)
  linarith

lemma close_cap {a r c δ d l R X Z W₀ A : ℝ} (cp : 0<c) (rp : 0≤r)
    (m : 0<r-a+c*δ-c/8)
    (lg : (c*(7/2*fixed+(log 2+cost)/8)+r*log 21+d)/(r-a+c*δ-c/8) ≤ l)
    (wu : W₀≤l+log 2+cost) (wl : l-log 21 ≤ W₀)
    (n : X-Z-7/2*fixed ≤ R)
    (s : c*(R-W₀/8)+r*W₀-d ≤ A) (u : A≤a*l) : X ≤ Z+δ*l := by
  apply le_of_mul_le_mul_left _ cp
  linarith only [(div_le_iff₀ m).mp lg,mul_le_mul_of_nonneg_left wu cp.le,
    mul_le_mul_of_nonneg_left wl rp,mul_le_mul_of_nonneg_left n cp.le,s,u]

theorem price : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R1.H1 := by
  intro b a lo hi ap al
  obtain ⟨r,ar,rl⟩ := exists_between al
  obtain ⟨d,e⟩ := tent_gain lo hi rl
  let c := 5/8-b
  have cp : 0<c := sub_pos.mpr hi
  obtain ⟨δ,dp,dl,m⟩ := choose_slope ar cp
  have lim := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨δ,dp,dl,?_⟩
  filter_upwards [e,weight_cap,eventually_gt_atTop 1,
    lim.eventually_ge_atTop ((c*(7/2*fixed+(log 2+cost)/8)+r*log 21+d)/(r-a+c*δ-c/8))]
    with t g w tp lg
  intro Y ty v _ small
  have p := Nat.zero_lt_of_lt tp
  exact close_cap cp (ap.trans ar.le) m lg (w Y) (lower tp ty)
    (net_lower v p (p.trans_le ty)) (g Y ty v) small

end
end SigmaCeiling

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R1.H1 := by
  exact SigmaCeiling.price
