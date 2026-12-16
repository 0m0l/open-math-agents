import OMAStatements.S_oeis_a385431
import Mathlib

-- Proof of oeis-a385431, ported from the merged proof of mse-5079681 (PR #19335 by @Mapika).
-- Credit: @perturbedmuffin (port and bridge lemmas); the analytic argument is @Mapika's.

/-!
# Leading digit of the prime zeta function (A385431)

A385431 asks that, for n >= 10, the leading decimal digit of the prime zeta value q0(n) equals the
leading digit of 5^n (A111395). The same statement, with slightly different definitions, was proved
in this repository for mse-5079681 (PR #19335). That proof is reproduced below unchanged, over local
copies of its two definitions. Bridge lemmas then identify the A385431 definitions with them: the
tsum over `Nat.Primes`, the natural-number floor, and the last element of `Nat.digits 10 (5^n)`.
-/

namespace OMA.A385431Port

/-- The prime zeta function (as in mse-5079681). -/
noncomputable def q0 (n : ℕ) : ℝ := ∑' p : {p : ℕ // p.Prime}, ((p : ℕ) : ℝ)⁻¹ ^ n

/-- Leading decimal digit of `x > 0` (as in mse-5079681). -/
noncomputable def q1 (x : ℝ) : ℤ := ⌊x / 10 ^ ⌊Real.logb 10 x⌋⌋

end OMA.A385431Port

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace RipaProof

noncomputable def q2 (i j : ℕ) : ℝ := ∫ x in (0:ℝ)..1, x^i * (1-x)^j

lemma q3 (i j : ℕ) :
    (i+1:ℝ)*q2 i (j+1) = (j+1:ℝ)*q2 (i+1) j := by
  let f := fun x : ℝ => x^(i+1)*(1-x)^(j+1)
  have der (x : ℝ) : HasDerivAt f
      ((i+1:ℝ)*(x^i*(1-x)^(j+1))-(j+1:ℝ)*(x^(i+1)*(1-x)^j)) x := by
    dsimp [f]
    have H := ((hasDerivAt_id x).pow (i+1)).mul
      (((hasDerivAt_id x).const_sub 1).pow (j+1))
    convert H using 1 <;> first | rfl | (simp; ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
      (fun x _ => der x) (Continuous.intervalIntegrable (by fun_prop) ..)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      (Continuous.intervalIntegrable (by fun_prop) ..),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  simpa [f,q2,sub_eq_zero] using h

lemma q4 (i j : ℕ) : q2 i j =
    (i.factorial:ℝ)*j.factorial / (i+j+1).factorial := by
  induction j generalizing i with
  | zero =>
    simp [q2,integral_pow,Nat.factorial_succ]
    field_simp
  | succ j ih =>
    have h := q3 i j
    rw [ih, Nat.factorial_succ] at h
    rw [show i+(j+1)+1=(i+1)+j+1 by omega, Nat.factorial_succ j]
    push_cast at *
    have hpos : (0:ℝ) < (i+1+j+1).factorial := by positivity
    field_simp at h ⊢
    nlinarith only [h]

def q5 (m j : ℕ) : ℕ := (m+j).choose m * (2*m-j).choose m

def q6 (m : ℕ) (a b : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (m+1), (q5 m j : ℤ)*a^(m-j)*b^j

noncomputable def q7 (m : ℕ) : ℝ :=
  ((3*m+1).factorial : ℝ)/(m.factorial : ℝ)^3

lemma q8 (m j : ℕ) (hj : j ≤ m) :
    q7 m * m.choose j * q2 (m+j) (2*m-j) = q5 m j := by
  rw [q4, show m+j+(2*m-j)+1=3*m+1 by omega]
  unfold q7 q5
  push_cast
  have h1 := Nat.choose_mul_factorial_mul_factorial hj
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+j by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m-j by omega)
  rw [show m+j-m=j by omega] at h2
  rw [show 2*m-j-m=m-j by omega] at h3
  have eqn : m.choose j * ((m+j).factorial*(2*m-j).factorial) =
      (m+j).choose m * (2*m-j).choose m * m.factorial^3 := by
    rw [← h2, ← h3]
    calc _ = (m.choose j*j.factorial*(m-j).factorial) *
        ((m+j).choose m * (2*m-j).choose m * m.factorial^2) := by ring
      _ = _ := by rw [h1]; ring
  have hd : ((3*m+1).factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hr : (m.choose j : ℝ) * ((m+j).factorial*(2*m-j).factorial : ℝ) =
      (m+j).choose m * ((2*m-j).choose m : ℝ) * (m.factorial : ℝ)^3 := by exact_mod_cast eqn
  field_simp
  linear_combination hr

lemma q9 (m : ℕ) (a b : ℤ) :
    q7 m * (∫ x in (0:ℝ)..1,
      (x*(1-x)*((a:ℝ)*(1-x)+b*x))^m) = q6 m a b := by
  have expand (x : ℝ) :
      (x*(1-x)*((a:ℝ)*(1-x)+b*x))^m =
        ∑ j ∈ Finset.range (m+1),
          (((m.choose j:ℝ)*(a:ℝ)^(m-j)*b^j) * (x^(m+j)*(1-x)^(2*m-j))) := by
    rw [mul_pow, mul_pow, add_comm ((a:ℝ)*(1-x)), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show 2*m-j=m+(m-j) by omega, pow_add, pow_add, mul_pow, mul_pow]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) ..), Finset.mul_sum]
  unfold q6
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul]
  have h := q8 m j (by have := Finset.mem_range.mp hj; omega)
  unfold q2 at h
  linear_combination (a:ℝ)^(m-j) * (b:ℝ)^j * h

noncomputable def q10 (m : ℕ) (x : ℝ) := (x*(x-3)*(128-x))^m

lemma q11 (m : ℕ) (c v d : ℝ) (a b : ℤ)
    (h : ∀ x : ℝ, (d+c*x)*((d+c*x)-3)*(128-(d+c*x)) =
      v*(x*(1-x)*((a:ℝ)*(1-x)+b*x))) :
    q7 m * (∫ x in d..(d+c), q10 m x) = c*v^m*(q6 m a b : ℝ) := by
  have sc := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) (q10 m) c d
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at sc
  rw [← sc]
  simp only [q10, h, mul_pow v, intervalIntegral.integral_const_mul]
  rw [← q9]
  ring

lemma q12 (m : ℕ) (hm : Odd m) :
    (125:ℤ)^(2*m+1)*q6 m 3 128 - 128^(2*m+1)*q6 m (-3) 125 =
      3^(2*m+1)*q6 m 128 125 := by
  have h₁ := q11 m 3 (-(3^2)) 0 128 125 (by intro x; push_cast; ring)
  have h₂ := q11 m 125 (125^2) 3 3 128 (by intro x; push_cast; ring)
  have h₃ := q11 m 128 (128^2) 0 (-3) 125 (by intro x; push_cast; ring)
  norm_num only [zero_add, Nat.reduceAdd, show (3:ℝ)+125=128 by norm_num] at h₁ h₂ h₃
  have hc : Continuous (q10 m) := by unfold q10; fun_prop
  have had := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) 0 3) (hc.intervalIntegrable (μ:=volume) 3 128)
  have h := congrArg (fun v : ℝ => q7 m * v) had
  rw [mul_add, h₁, h₂, h₃, hm.neg_pow] at h
  exact_mod_cast (show (125:ℝ)^(2*m+1)*(q6 m 3 128 : ℝ) -
      (128:ℝ)^(2*m+1)*(q6 m (-3) 125 : ℝ) =
      (3:ℝ)^(2*m+1)*(q6 m 128 125 : ℝ) by
    simp only [pow_succ, pow_mul]
    norm_num
    linarith)

lemma q13 (m : ℕ) (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : 0 < q6 m a b := by
  apply Finset.sum_pos
  · intro j hj
    have h := Finset.mem_range.mp hj
    have h1 := Nat.choose_pos (show m ≤ m+j by omega)
    have h2 := Nat.choose_pos (show m ≤ 2*m-j by omega)
    unfold q5
    positivity
  · exact ⟨0, Finset.mem_range.mpr (by omega)⟩

lemma q14 (m : ℕ) (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 128)
    (hb : 0 ≤ b) (hb' : b ≤ 128) : q6 m a b ≤ (m+1:ℤ)*1024^m := by
  unfold q6
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), (1024:ℤ)^m := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hcoef : q5 m j ≤ 2^(3*m) := by
        unfold q5
        calc
          _ ≤ 2^(m+j)*2^(2*m-j) := Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)
          _ = _ := by rw [← pow_add]; congr 1; omega
      calc
        _ ≤ (2:ℤ)^(3*m)*128^(m-j)*128^j := by
          gcongr; exact_mod_cast hcoef
        _ = _ := by
          rw [mul_assoc, ← pow_add, show m-j+j=m by omega, pow_mul, ← mul_pow]
          norm_num
    _ = _ := by simp

lemma q15 (K u v : ℤ) (hK : 0 ≤ K) (hu : 0 < u) (hv : 3*u ≤ 2*v)
    (base : K * 101 * u^100 < v^100) (m : ℕ) (hm : 100 ≤ m) :
    K * (m+1:ℤ) * u^m < v^m := by
  induction m, hm using Nat.le_induction with
  | base => simpa using base
  | succ m hm ih =>
    push_cast
    rw [pow_succ, pow_succ]
    have hy : (1:ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have fac : ((m:ℤ)+1+1)*u ≤ (m+1:ℤ)*v := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hy) hu.le,
        mul_nonneg (show (0:ℤ) ≤ m+1 by positivity) (sub_nonneg.mpr hv)]
    calc
      _ = (K*u^m)*(((m:ℤ)+1+1)*u) := by ring
      _ ≤ (K*u^m)*((m+1:ℤ)*v) := mul_le_mul_of_nonneg_left fac (by positivity)
      _ = (K*((m:ℤ)+1)*u^m)*v := by ring
      _ < _ := mul_lt_mul_of_pos_right ih (by omega)

lemma q16 (m : ℕ) (hm : 100 ≤ m) (T : ℤ) (_hT : 0 < T) (hMax : T ≤ 2^31) :
    2*T*3^(2*m+1)*q6 m 128 125 < 125^(2*m+1) := by
  have hb := q14 m 128 125 (by decide) (by decide) (by decide) (by decide)
  have h := q15 (6*2^31) 9216 15625 (by norm_num) (by decide)
    (by decide) (by decide) m hm
  calc
    _ ≤ 2*(2^31)*3^(2*m+1)*((m+1:ℤ)*1024^m) := by gcongr; exact (q13 m 128 125 (by decide) (by decide)).le
    _ = (6*2^31)*((m:ℤ)+1)*(9216:ℤ)^m := by
      rw [pow_succ (3:ℤ) (2*m), pow_mul]
      norm_num
      rw [show (9216:ℤ)=9*1024 by norm_num, mul_pow]; ring
    _ < _ := by
      rw [pow_succ (125:ℤ) (2*m), pow_mul]; norm_num
      linarith only [h, show 0 < (15625:ℤ)^m by positivity]

lemma q17 (m n : ℕ) (hm : 100 ≤ m) (hn : 20*m ≤ n)
    (T : ℤ) (_hT : 0 < T) (hMax : T ≤ 2^31) :
    4*T*q6 m 3 128 * 2^n < 3^n := by
  have hb := q14 m 3 128 (by decide) (by decide) (by decide) (by decide)
  have h := q15 (4*2^31) (1024*2^20) (3^20)
    (by norm_num) (by norm_num) (by norm_num) (by decide) m hm
  have hbase : 4*T*q6 m 3 128 * 2^(20*m) < 3^(20*m) := by
    rw [pow_mul, pow_mul]
    rw [mul_pow] at h
    calc
      _ ≤ 4*(2^31)*((m+1:ℤ)*1024^m)*(2^20)^m := by gcongr; exact (q13 m 3 128 (by decide) (by decide)).le
      _ < _ := by linarith only [h]
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    linarith only [ih, show 0 < (3:ℤ)^n by positivity]

lemma q18 (m n : ℕ) (hm : Odd m) (hbig : 100 ≤ m) (hn : 20*m ≤ n)
    (T I : ℤ) (hT : 0 < T) (hMax : T ≤ 2^31) (hI : 0 < I)
    (hlt : I*125^(2*m+1) < T*128^(2*m+1)) :
    2*(I*125^(2*m+1))*2^n < (T*128^(2*m+1)-I*125^(2*m+1))*3^n := by
  let A : ℤ := 128^(2*m+1)
  let B : ℤ := 125^(2*m+1)
  let C : ℤ := 3^(2*m+1)*q6 m 128 125
  let q0 := q6 m (-3) 125
  let Q := q6 m 3 128
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hQ : 0 < Q := q13 m 3 128 (by decide) (by decide)
  have hC : 0 < C := mul_pos (by positivity) (q13 m 128 125 (by decide) (by decide))
  have hid : B*Q-A*q0=C := q12 m hm
  have err : 2*T*C < B := by dsimp [C,B]; linarith only [q16 m hbig T hT hMax]
  have size := q17 m n hbig hn T hT hMax
  change 4*T*Q*2^n < 3^n at size
  change I*B < T*A at hlt
  change 2*(I*B)*2^n < (T*A-I*B)*3^n
  have hpos : 0 < A*(T*Q-I*q0) := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) hQ, mul_pos hI hC, congrArg (I*·) hid]
  have hint : 1 ≤ T*Q-I*q0 := by have := pos_of_mul_pos_right hpos hA.le; omega
  have hsmall : 2*I*C < A := by
    apply lt_of_mul_lt_mul_left (a := T) _ hT.le
    nlinarith only [mul_lt_mul_of_pos_left err hI, hlt]
  have hgap : A < 2*(T*A-I*B)*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left hint hA.le, hsmall, congrArg (I*·) hid]
  calc
    _ < 2*(T*A)*2^n := by gcongr
    _ < 4*T*Q*2^n*(T*A-I*B) := by
      nlinarith only [mul_lt_mul_of_pos_left hgap (show 0 < 2*T*2^n by positivity)]
    _ < _ := by
      nlinarith only [mul_lt_mul_of_pos_right size (sub_pos.mpr hlt)]

end RipaProof

namespace RipaProof

def q19 (n : ℕ) := Nat.log 10 (5^n)
def q20 (n : ℕ) := 5^n / 10^(q19 n) + 1
def q21 (n : ℕ) := q20 n * 10^(q19 n)

lemma q22 (n : ℕ) : 10^(q19 n) ≤ 5^n := Nat.pow_log_le_self _ (by positivity)
lemma q23 (n : ℕ) : 5^n < 10^(q19 n+1) := Nat.lt_pow_succ_log_self (by decide) _
lemma q24 (n : ℕ) : 5^n < q21 n := by
  simpa only [q21,q20,Nat.mul_comm (10^q19 n)] using
    Nat.lt_mul_div_succ (5^n) (by positivity : 0<10^q19 n)
lemma q25 (n : ℕ) : q20 n ≤ 10 := by
  have h := q23 n
  rw [pow_succ, mul_comm] at h
  have := (Nat.div_lt_iff_lt_mul (show 0<10^q19 n by positivity)).mpr h
  unfold q20
  omega

lemma q26 (n : ℕ) (hn : 5000 ≤ n) :
    (3^(n+1)+4*2^n)*5^n < 3^(n+1)*q21 n := by
  let e := q19 n
  let k := n-e
  have h₀ : 10^e ≤ 5^n := q22 n
  have h₁ : 5^n < 10^(e+1) := q23 n
  have he : e ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    (h₀.trans (Nat.pow_le_pow_left (by decide : 5 ≤ 10) n))
  have hen : n < 2*(e+1) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    calc
      10^n ≤ (5^2)^n := Nat.pow_le_pow_left (by decide) _
      _ = (5^n)^2 := by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
      _ < (10^(e+1))^2 := Nat.pow_lt_pow_left h₁ (by decide)
      _ = _ := by rw [← pow_mul, Nat.mul_comm (e+1) 2]
  have hk : 2^e ≤ 5^k := by
    have h : 5^e * 2^e ≤ 5^e * 5^k := by
      rw [← mul_pow, ← pow_add, show e+k=n by dsimp [k]; omega]
      exact h₀
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  have hk' : 3*e ≤ 7*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.mul_comm 3 e, pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left hk 3).trans (by
      rw [← pow_mul, Nat.mul_comm k 3, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _)
  let m := 2*((e-21)/28)+1
  let h := 2*m+1
  let u := (e-21)%28
  have heq : e=7*h+u := by dsimp [u,h,m]; omega
  have hu : u ≤ 27 := by dsimp [u]; omega
  have hk3 : 3*h ≤ k := by omega
  have hbig : 100 ≤ m := by dsimp [m]; omega
  have hn20 : 20*m ≤ n := by dsimp [h,k] at *; omega
  let T := (q20 n : ℤ)*2^u
  let I := (5 : ℤ)^(k-3*h)
  have hT : 0 < T := by dsimp [T,q20]; positivity
  have hMax : T ≤ 2^31 := by
    have hD : (q20 n : ℤ) ≤ 10 := by exact_mod_cast q25 n
    calc
      _ ≤ 10*(2:ℤ)^27 := by
        exact mul_le_mul hD (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hu) (by positivity) (by decide)
      _ ≤ _ := by decide
  have hI : 0 < I := by dsimp [I]; positivity
  have hB : (5:ℤ)^n = 5^e*(I*125^h) := by
    dsimp [I]
    rw [show (125:ℤ)=5^3 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; dsimp [k] at *; omega
  have hA : (q21 n : ℤ) = 5^e*(T*128^h) := by
    dsimp [q21,T]
    rw [show (128:ℤ)=2^7 by norm_num, ← pow_mul, show (10:ℤ)=5*2 by norm_num, mul_pow]
    have hd : (2:ℤ)^e = 2^u*2^(7*h) := by rw [← pow_add]; congr 1; omega
    rw [hd]; ring
  have hlt : I*125^h<T*128^h := by
    have hl : (5:ℤ)^n < (q21 n:ℤ) := by exact_mod_cast q24 n
    rw [hB,hA] at hl
    exact lt_of_mul_lt_mul_left hl (by positivity)
  have large := q18 m n ⟨(e-21)/28, by rfl⟩ hbig hn20 T I hT hMax hI hlt
  change 2*(I*125^h)*2^n < (T*128^h-I*125^h)*3^n at large
  have target : ((3:ℤ)^(n+1)+4*2^n)*5^n < 3^(n+1)*(q21 n:ℤ) := by
    rw [hB,hA,pow_succ]
    nlinarith only [mul_lt_mul_of_pos_left large (show 0<(5:ℤ)^e by positivity),
      show 0 < (5:ℤ)^e*(I*125^h)*2^n by positivity]
  exact_mod_cast target

def q27 (n : ℕ) : Bool :=
  decide ((3^(n+1)+4*2^n)*5^n < 3^(n+1)*q21 n)

def q28 : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => q27 n && q28 k (n+1)

lemma q29 (k n i : ℕ) (hb : q28 k n = true) (hl : n ≤ i) (hu : i < n+k) :
    q27 i = true := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hb
    by_cases he : i=n
    · simpa [he] using h₁
    · exact ih (n+1) h₂ (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma q30 : q28 4990 10 = true := by decide +kernel

lemma q31 (n : ℕ) (hn : 10 ≤ n) :
    (3^(n+1)+4*2^n)*5^n < 3^(n+1)*q21 n := by
  by_cases h : 5000 ≤ n
  · exact q26 n h
  · exact of_decide_eq_true (q29 _ _ n q30 hn (by omega))

end RipaProof

namespace RipaProof
open OMA.A385431Port

lemma q32 (n : ℕ) (hn : 10 ≤ n) :
    ((2:ℝ)⁻¹)^n ≤ q0 n ∧ q0 n ≤ ((2:ℝ)⁻¹)^n + (4/3)*((3:ℝ)⁻¹)^n := by
  let a (j : ℕ) := ((j:ℝ)⁻¹)^n
  let f (x : ℝ) := x^(-(n:ℝ))
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hexp : -(n:ℝ) < -1 := by linarith
  have agree (j : ℕ) : a j = f j := by
    simp [a,f,inv_pow]
  have ha : Summable a := (Real.summable_nat_rpow.mpr hexp).congr fun j => (agree j).symm
  have hp : Summable (fun p : {p : ℕ // p.Prime} => a p.val) :=
    ha.comp_injective Subtype.val_injective
  have hshift : Summable (fun j : ℕ => a (j+2)) := (summable_nat_add_iff 2).mpr ha
  let e (p : {p : ℕ // p.Prime}) := p.val - 2
  have he (p : {p : ℕ // p.Prime}) : e p+2 = p.val := Nat.sub_add_cancel p.property.two_le
  have hi : Function.Injective e := by
    intro p q heq
    apply Subtype.ext
    rw [← he p, ← he q, heq]
  have upper : q0 n ≤ ∑' j : ℕ, a (j+2) := by
    apply hp.tsum_le_tsum_of_inj e hi (fun c _ => by dsimp [a]; positivity) _ hshift
    intro p; rw [he]
  constructor
  · exact hp.le_tsum ⟨2,by decide⟩ (fun j _ => by dsimp [a]; positivity)
  have anti : AntitoneOn f (Set.Ici (3:ℝ)) := by
    intro x hx y _ hxy
    apply Real.rpow_le_rpow_of_nonpos _ hxy (by linarith)
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hx
  have htail := anti.tsum_comp_add_le_integral 3
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num)) (fun t ht => Real.rpow_nonneg (by
      exact (lt_trans (by norm_num : (0:ℝ)<3) ht).le) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num)] at htail
  have hval : -((3:ℝ)^(-(n:ℝ)+1))/(-(n:ℝ)+1) ≤ (1/3)*a 3 := by
    rw [Real.rpow_add (by norm_num : (0:ℝ)<3), Real.rpow_one,
      Real.rpow_neg (by norm_num : (0:ℝ)≤3), Real.rpow_natCast]
    dsimp [a]
    rw [inv_pow]
    apply (div_le_iff_of_neg (by linarith : -(n:ℝ)+1<0)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (show 0≤((3:ℝ)^n)⁻¹ by positivity)]
  have ht : (∑' j : ℕ, a (j+2+2)) ≤ (1/3)*a 3 := by
    calc
      _ = ∑' j : ℕ, f ↑(j+3+1) := by
        apply tsum_congr; intro j; rw [agree]
      _ ≤ _ := htail.trans hval
  have split := hshift.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at split
  change a 2+a 3+(∑' j : ℕ, a (j+2+2)) = _ at split
  change q0 n ≤ a 2+ (4/3)*a 3
  linarith only [upper, ht, split]

end RipaProof

namespace RipaProof
open OMA.A385431Port

lemma q33 {x : ℝ} {k : ℤ} {a : ℕ} (ha : 1 ≤ a) (hb : a < 10)
    (hl : (a:ℝ)*10^k ≤ x) (hu : x < ((a:ℝ)+1)*10^k) : q1 x = (a:ℤ) := by
  have hp : 0 < (10:ℝ)^k := by positivity
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (a:ℝ)+1 ≤ 10 := by exact_mod_cast Nat.succ_le_of_lt hb
  have hl' : (10:ℝ)^k ≤ x := le_trans (by simpa using mul_le_mul_of_nonneg_right ha' hp.le) hl
  have hx := hp.trans_le hl'
  have hf : ⌊Real.logb 10 x⌋ = k := by
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (Real.le_logb_iff_rpow_le (by norm_num) hx).mpr
      simpa using hl'
    · apply (Real.logb_lt_iff_lt_rpow (by norm_num) hx).mpr
      rw [Real.rpow_add (by norm_num : (0:ℝ)<10), Real.rpow_intCast, Real.rpow_one]
      exact hu.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hb' hp.le)
  unfold q1
  rw [hf, Int.floor_eq_iff]
  push_cast
  exact ⟨(le_div_iff₀ hp).mpr hl, (div_lt_iff₀ hp).mpr hu⟩

lemma q34 (n : ℕ) (hn : 10 ≤ n) :
    (5:ℝ)^n ≤ 10^n*q0 n ∧ (10:ℝ)^n*q0 n < q21 n := by
  obtain ⟨lower,upper⟩ := q32 n hn
  have hp : 0 < (10:ℝ)^n := by positivity
  have eq₅ : (10:ℝ)^n*((2:ℝ)⁻¹)^n=5^n := by rw [← mul_pow]; norm_num
  constructor
  · rw [← eq₅]; exact mul_le_mul_of_nonneg_left lower hp.le
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper hp.le)
  rw [mul_add, eq₅, mul_left_comm, ← mul_pow]
  have h : ((3:ℝ)^(n+1)+4*2^n)*5^n < 3^(n+1)*(q21 n:ℝ) := by
    exact_mod_cast q31 n hn
  rw [pow_succ] at h
  rw [show (10:ℝ)*3⁻¹=5*2/3 by norm_num, div_pow, mul_pow]
  apply (lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (3:ℝ)^n))
  field_simp
  nlinarith only [h]

end RipaProof

namespace RipaProof
open OMA.A385431Port

/-- The conclusion of the mse-5079681 proof, with the common digit made explicit. -/
theorem q35 (n : ℕ) (hn : 10 ≤ n) :
    q1 (q0 n) = ((5 ^ n / 10 ^ (q19 n) : ℕ) : ℤ) ∧
      q1 ((5 : ℝ) ^ n) = ((5 ^ n / 10 ^ (q19 n) : ℕ) : ℤ) := by
  let e := q19 n
  let a := 5^n / 10^e
  have hpos : 0 < 10^e := by positivity
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hpos).mpr (by simpa [e] using q22 n)
  have hb : a < 10 := by
    have h := q25 n
    change a+1 ≤ 10 at h
    omega
  have h₁ : (a:ℝ)*10^e ≤ (5:ℝ)^n := by exact_mod_cast Nat.div_mul_le_self (5^n) (10^e)
  have h₂ : (q21 n:ℝ) = ((a:ℝ)+1)*10^e := by simp [q21,q20,a,e]
  obtain ⟨lower,upper⟩ := q34 n hn
  have hbnd : (5:ℝ)^n < (q21 n:ℝ) := by exact_mod_cast q24 n
  rw [h₂] at upper hbnd
  have right := q33 (k:=(e:ℤ)) ha hb (by simpa using h₁) (by simpa using hbnd)
  refine ⟨?_, right⟩
  apply q33 (k:=(e:ℤ)-(n:ℤ)) ha hb
  · rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h₁.trans lower)
  · rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, ← mul_div_assoc]
    exact (lt_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using upper)

end RipaProof

namespace OMA.A385431Port

lemma q36 (n : ℕ) : OMA.S_oeis_a385431.primeZeta n = q0 n := by
  unfold OMA.S_oeis_a385431.primeZeta q0
  simp only [one_div, inv_pow]
  rfl

/-- The last base-10 digit in `Nat.digits` order is the leading digit. -/
lemma q37 : ∀ m : ℕ, 0 < m → (Nat.digits 10 m).getLastD 0 = m / 10 ^ (Nat.log 10 m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h10 : m < 10
    · rw [Nat.digits_of_lt 10 m (by omega) h10, Nat.log_of_lt h10]
      simp
    · have hm10 : 0 < m / 10 := Nat.div_pos (by omega) (by norm_num)
      have hrec := ih (m / 10) (Nat.div_lt_self hm (by norm_num)) hm10
      rw [Nat.digits_eq_cons_digits_div (by norm_num) (by omega)]
      have hne : Nat.digits 10 (m / 10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      obtain ⟨b, l, hl⟩ := List.exists_cons_of_ne_nil hne
      have hlog : Nat.log 10 m = Nat.log 10 (m / 10) + 1 := by
        have h1 := Nat.log_div_base 10 m
        have h2 : 1 ≤ Nat.log 10 m := Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have key : ∀ (x y : ℕ) (t : List ℕ), (y :: t).getLastD x = (y :: t).getLastD 0 := by
        intro x y t
        induction t generalizing y with
        | nil => rfl
        | cons z t ih' => simp only [List.getLastD_cons]
      rw [hl, List.getLastD_cons, hlog, pow_succ, ← Nat.div_div_eq_div_mul, key, ← hl, hrec,
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]

theorem q38 : ∀ n : ℕ, 10 ≤ n → OMA.S_oeis_a385431.a n = OMA.S_oeis_a385431.leadDigit5 n := by
  intro n hn
  obtain ⟨h1, -⟩ := RipaProof.q35 n hn
  have hA : OMA.S_oeis_a385431.a n = (q1 (q0 n)).toNat := by
    unfold OMA.S_oeis_a385431.a q1
    rw [q36, Int.floor_toNat]
  rw [hA, h1, Int.toNat_natCast, OMA.S_oeis_a385431.leadDigit5, q37 _ (by positivity)]
  rfl

end OMA.A385431Port

theorem OMA.solution : type_of% @OMA.S_oeis_a385431.main := OMA.A385431Port.q38
