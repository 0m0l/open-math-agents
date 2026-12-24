import OMAReductions.R_oeis_a319906_R1
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A319906. A direct character argument in the ordinary order of the primes.
namespace EulerCharacter163
open Filter Finset ArithmeticFunction
open scoped Topology Classical
noncomputable section

def X (n : ℕ) : ℝ := jacobiSym n 163

lemma X_bound (n : ℕ) : |X n| ≤ 1 := by
  unfold X
  rcases jacobiSym.trichotomy n 163 with h|h|h <;> rw [h] <;> norm_num

lemma X_mul (n m : ℕ) : X (n*m) = X n * X m := by
  simp only [X,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]

lemma reciprocity (p : ℕ) (o : Odd p) : (jacobiSym (-163) p:ℝ) = X p := by
  have u := Nat.odd_iff.mp o
  unfold X
  congr 1
  rw [show (-163:ℤ) = -(↑(163:ℕ):ℤ) by norm_num, jacobiSym.neg _ o]
  rcases Nat.odd_mod_four_iff.mp u with h|h
  · rw [ZMod.χ₄_nat_one_mod_four h,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) h
  · rw [ZMod.χ₄_nat_three_mod_four h,neg_one_mul]
    exact (jacobiSym.quadratic_reciprocity_three_mod_four h (by decide)).symm

/-- The inclusive character sums in a single period, from residue 0 to 162. -/
def cert : List ℤ :=
  [0, 1, 0, -1, 0, -1, 0, -1, -2, -1, 0, -1, -2, -3, -2, -1, 0, -1, -2, -3, 
   -4, -3, -2, -3, -2, -1, 0, -1, -2, -3, -4, -5, -6, -5, -4, -3, -2, -3, -2, -1, 
   0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 5, 
   6, 7, 8, 7, 8, 9, 8, 7, 6, 7, 6, 7, 6, 5, 6, 5, 4, 5, 4, 3, 
   2, 3, 2, 3, 4, 5, 4, 5, 6, 5, 6, 7, 6, 7, 6, 7, 8, 9, 8, 7, 
   8, 7, 6, 5, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 1, 
   0, 1, 0, -1, -2, -3, -2, -3, -4, -5, -6, -5, -4, -3, -2, -1, 0, -1, -2, -3, 
   -2, -3, -4, -3, -2, -1, 0, -1, -2, -3, -2, -1, 0, -1, -2, -1, 0, -1, 0, -1, 
   0, 1, 0]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
lemma cert_diff (j : ℕ) (hj : j < 163) :
    jacobiSym j 163 = cert.getD j 0 - cert.getD ((j+162)%163) 0 := by
  interval_cases j <;> norm_num <;> decide +kernel

lemma X_prefix (n : ℕ) :
    ∑ i ∈ Icc 1 n, X i = (cert.getD (n%163) 0 : ℤ) := by
  induction n with
  | zero =>
    rw [show cert.getD (0%163) 0 = 0 by decide +kernel]
    simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,X]
    have e : jacobiSym ↑(n+1:ℕ) 163 = jacobiSym ↑((n+1)%163:ℕ) 163 := by
      rw [jacobiSym.mod_left]
      norm_cast
    rw [e,cert_diff _ (Nat.mod_lt _ (by decide)),
      show ((n+1)%163+162)%163 = n%163 by omega,Int.cast_sub]
    ring

set_option maxRecDepth 4000 in
lemma X_partial (n : ℕ) : |∑ i ∈ Icc 1 n, X i| ≤ 9 := by
  have b : ∀ j : Fin 163, |cert.getD j.val 0| ≤ 9 := by decide +kernel
  rw [X_prefix]
  exact_mod_cast b ⟨n%163,Nat.mod_lt _ (by decide)⟩

def L (n : ℕ) := ∑ i ∈ Icc 1 n, X i / i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma L_initial : 3/10 < L 64 := by
  norm_num [L,X,Finset.sum_Icc_succ_top]


/-- Finite Dirichlet estimate. It only uses differences of prefix sums. -/
lemma abel (a u : ℕ → ℝ) (m : ℕ) (C : ℝ) (_hc : 0 ≤ C)
    (bound : ∀ n ≥ m, |(∑ k ∈ Icc 1 n, a k) - ∑ k ∈ Icc 1 m, a k| ≤ C)
    (pos : ∀ n > m, 0 ≤ u n) (dec : ∀ n > m, u (n+1) ≤ u n)
    (n : ℕ) (hn : m ≤ n) :
    |(∑ k ∈ Icc 1 n, a k * u k) - ∑ k ∈ Icc 1 m, a k * u k| ≤ C * u (m+1) := by
  let S (j : ℕ) := (∑ k ∈ Icc 1 j, a k) - ∑ k ∈ Icc 1 m, a k
  let T (j : ℕ) := (∑ k ∈ Icc 1 j, a k * u k) - ∑ k ∈ Icc 1 m, a k * u k
  have b (j : ℕ) (hj : m ≤ j) : |T j - S j * u (j+1)| ≤ C*(u (m+1)-u (j+1)) := by
    induction j, hj using Nat.le_induction with
    | base => simp [S,T]
    | succ j hj ih =>
      have a1 : S (j+1) = S j + a (j+1) := by
        unfold S
        rw [sum_Icc_succ_top (by omega)]
        ring
      have a2 : T (j+1) = T j + a (j+1)*u (j+1) := by
        unfold T
        rw [sum_Icc_succ_top (by omega)]
        ring
      have d := sub_nonneg.mpr (dec (j+1) (by omega))
      have h : |S (j+1)| ≤ C := bound (j+1) (by omega)
      rw [show T (j+1) - S (j+1) * u (j+1+1) =
        (T j - S j * u (j+1)) + S (j+1) * (u (j+1) - u (j+1+1)) by rw [a1,a2];ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg d]
      linarith only [ih,mul_le_mul_of_nonneg_right h d]
  change |T n| ≤ _
  rw [← sub_add_cancel (T n) (S n * u (n+1))]
  apply (abs_add_le _ _).trans
  have p := pos (n+1) (by omega)
  rw [abs_mul,abs_of_nonneg p]
  have h : |S n| ≤ C := bound n hn
  linarith only [b n hn,mul_le_mul_of_nonneg_right h p]

lemma X_interval (m n : ℕ) (_ : m ≤ n) :
    |(∑ i ∈ Icc 1 n, X i) - ∑ i ∈ Icc 1 m, X i| ≤ 18 :=
  (abs_sub _ _).trans (by linarith [X_partial n,X_partial m])

lemma L_tail {m n : ℕ} (h : m ≤ n) : |L n - L m| ≤ 18 / ((m:ℝ)+1) := by
  have a := abel X (fun k => (k:ℝ)⁻¹) m 18 (by norm_num) (X_interval m)
    (fun k _ => by positivity)
    (fun k hk => by
      simpa only [one_div] using one_div_le_one_div_of_le (by exact_mod_cast (show 0 < k by omega) : (0:ℝ)<k)
        (by simp : (k:ℝ) ≤ ((k+1:ℕ):ℝ))) n h
  simpa only [L,div_eq_mul_inv,Nat.cast_succ] using a

lemma lower (n : ℕ) (hn : 64 ≤ n) : 1/50 ≤ L n := by
  have b := (abs_le.mp (L_tail hn)).1
  norm_num at b
  linarith [L_initial]

lemma log_sum_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≥ 3,
    |∑ k ∈ Icc 1 n, X k * (Real.log k / k)| ≤ B := by
  let f (k : ℕ) := Real.log k / k
  let A := ∑ k ∈ Icc 1 3, X k * f k
  have pos (k : ℕ) (hk : 3 < k) : 0 ≤ f k :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))) (by positivity)
  have dec (k : ℕ) (hk : 3 < k) : f (k+1) ≤ f k := by
    have z : Real.exp 1 ≤ (k:ℝ) :=
      Real.exp_one_lt_d9.le.trans (by
        have : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
        linarith)
    have l : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by simp
    exact Real.log_div_self_antitoneOn z (z.trans l) l
  refine ⟨18 * f (3+1) + |A|,add_nonneg (mul_nonneg (by norm_num) (pos _ (by decide))) (abs_nonneg _),?_⟩
  intro n hn
  change |∑ k ∈ Icc 1 n, X k * f k| ≤ _
  rw [← sub_add_cancel (∑ k ∈ Icc 1 n, X k * f k) A]
  exact (abs_add_le _ _).trans (add_le_add
    (abel X f 3 18 (by norm_num) (X_interval 3) pos dec n hn) le_rfl)


def W (d : ℕ) := X d * vonMangoldt d / d

/-- Increment the outer cutoff. Only divisors of the new index contribute. -/
lemma convolution (N : ℕ) :
    (∑ d ∈ Icc 1 N, W d * L (N/d)) =
      ∑ k ∈ Icc 1 N, X k * (Real.log k / k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have step (d : ℕ) :
        W d * L ((N+1)/d) = W d * L (N/d) +
          if d ∣ N+1 then X (N+1) / (N+1:ℕ) * vonMangoldt d else 0 := by
      by_cases h : d ∣ N+1
      · rw [if_pos h,Nat.succ_div_of_dvd h]
        have sl : L (N/d+1) = L (N/d) + X (N/d+1)/(↑(N/d+1:ℕ):ℝ) := by
          unfold L
          rw [sum_Icc_succ_top (Nat.succ_pos (N/d))]
        rw [sl,mul_add]
        congr 1
        have e : d * (N/d+1) = N+1 := by
          rw [← Nat.succ_div_of_dvd h,Nat.mul_div_cancel' h]
        rw [← show X d * X (N/d+1) = X (N+1) by rw [← X_mul,e],
          ← show (d:ℝ)*((N/d+1:ℕ):ℝ) = (↑(N+1:ℕ):ℝ) by exact_mod_cast e]
        unfold W
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      · rw [if_neg h,Nat.succ_div_of_not_dvd h,add_zero]
    simp_rw [step]
    rw [sum_add_distrib,sum_Icc_succ_top (by omega : 1 ≤ N+1)
      (fun d => W d * L (N/d)),ih,Nat.div_eq_of_lt (by omega : N < N+1),
      show L 0 = 0 by simp [L],mul_zero,add_zero,← sum_filter]
    have eq : (Icc 1 (N+1)).filter (fun d => d ∣ N+1) = (N+1).divisors := by
      ext d
      rw [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega),Nat.le_of_dvd (by omega) h.1⟩,h.1⟩⟩
    rw [eq,← mul_sum,vonMangoldt_sum,sum_Icc_succ_top (by omega)]
    ring

lemma approx (N d : ℕ) (hd : d ∈ Icc 1 N) :
    |W d * L N - W d * L (N/d)| ≤ 18 * vonMangoldt d / N := by
  have p : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have q : (0:ℝ) < N := by exact_mod_cast (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  have a : 0 ≤ vonMangoldt d := vonMangoldt_nonneg
  have b : |W d| ≤ vonMangoldt d / d := by
    unfold W
    rw [abs_div,abs_mul,abs_of_nonneg a,abs_of_pos p]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left a (X_bound d)) p.le
  have c : (N:ℝ) < d * (((N/d:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ N (show 0 < d from (mem_Icc.mp hd).1)
  rw [← mul_sub,abs_mul]
  apply (mul_le_mul b (L_tail (Nat.div_le_self N d)) (abs_nonneg _) (by positivity)).trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left c.le a]

lemma psi_Icc (n : ℕ) : (∑ d ∈ Icc 1 n, vonMangoldt d) = Chebyshev.psi n := by
  rw [Chebyshev.psi,Nat.floor_natCast]
  rfl

lemma W_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 64, |∑ d ∈ Icc 1 n, W d| ≤ C := by
  obtain ⟨B,b,Bb⟩ := log_sum_bound
  let K := 18*(Real.log 4 + 4)
  have k : 0 ≤ K := by unfold K; positivity
  refine ⟨50*(K+B),by positivity,?_⟩
  intro n hn
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let T := ∑ d ∈ Icc 1 n, W d * L (n/d)
  have h : |(∑ d ∈ Icc 1 n, W d) * L n - T| ≤ K := by
    unfold T
    rw [sum_mul,← sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ Icc 1 n, 18 * vonMangoldt d / n :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum (approx n))
      _ ≤ K := by
        rw [← sum_div, ← mul_sum,psi_Icc,div_le_iff₀ p]
        unfold K
        linarith [Chebyshev.psi_le_const_mul_self p.le]
  have y : |T| ≤ B := by unfold T;rw [convolution]; exact Bb n (by omega)
  have z := (abs_sub_abs_le_abs_sub ((∑ d ∈ Icc 1 n, W d) * L n) T).trans h
  have pl := lower n hn
  rw [abs_mul,abs_of_pos (by linarith : 0 < L n)] at z
  nlinarith [mul_le_mul_of_nonneg_left pl (abs_nonneg (∑ d ∈ Icc 1 n, W d))]


/-- A square-root bound on the total mass controls its harmonic weight.
The reserve 2C divided by the next square root pays for every increment. -/
lemma sqrt_step (a b C R : ℝ) (ha : 0 < a) (hb : a ≤ b) (hc : 0 ≤ C)
    (hr : R ≤ C*a) :
    R/a^2 - 2*C/a ≤ R/b^2 - 2*C/b := by
  have p : 0 < b := ha.trans_le hb
  have k := mul_le_mul_of_nonneg_right hr
    (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hb 2))
  have l := mul_nonneg (mul_nonneg hc ha.le) (sq_nonneg (b-a))
  field_simp
  nlinarith only [k,l]

lemma harmonic (r : ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (b : ∀ n : ℕ, (∑ k ∈ Icc 1 n, r k) ≤ C * Real.sqrt n) (n : ℕ) :
    (∑ k ∈ Icc 1 n, r k / k) ≤ 2*C := by
  let R (n : ℕ) := ∑ k ∈ Icc 1 n, r k
  have aux (m : ℕ) : (∑ k ∈ Icc 1 m, r k / k) ≤ 2*C +
      (R m / ((m:ℝ)+1) - 2*C / Real.sqrt (m+1)) := by
    induction m with
    | zero => simp [R]
    | succ m ih =>
      have j : R (m+1) = R m + r (m+1) := sum_Icc_succ_top (by omega) _
      have h := sqrt_step (Real.sqrt (↑(m+1:ℕ):ℝ)) (Real.sqrt ((↑(m+1:ℕ):ℝ)+1))
        C (R (m+1)) (by positivity) (Real.sqrt_le_sqrt (by linarith)) hc (b (m+1))
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
      rw [sum_Icc_succ_top (by omega)]
      rw [j,add_div,Nat.cast_succ] at h
      rw [j,Nat.cast_succ]
      linarith only [h,ih]
  apply (aux n).trans
  have a : 0 < Real.sqrt ((n:ℝ)+1) := by positivity
  have h : R n ≤ C * Real.sqrt ((n:ℝ)+1) :=
    (b n).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc)
  apply add_le_of_nonpos_right
  rw [sub_nonpos,div_le_div_iff₀ (by positivity) a]
  have v := mul_le_mul_of_nonneg_right h a.le
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)] at v
  nlinarith

def P (k : ℕ) := if k.Prime then W k else 0

lemma P_bound : ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≥ 64, |∑ k ∈ Icc 1 n, P k| ≤ D := by
  obtain ⟨C,hc,b⟩ := W_bound
  obtain ⟨K,h⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let r (k : ℕ) := if k.Prime then 0 else (vonMangoldt k : ℝ)
  have mass (n : ℕ) : (∑ k ∈ Icc 1 n, r k) ≤ |K| * Real.sqrt n := by
    have a := (h n).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter] at a
    have e : Ioc 0 n = Icc 1 n := by ext; simp [Nat.succ_le_iff]
    rw [e] at a
    simpa only [r,ite_not] using a
  refine ⟨C + 2*|K|,by positivity,?_⟩
  intro n hn
  have d : |(∑ k ∈ Icc 1 n, P k) - ∑ k ∈ Icc 1 n, W k| ≤ 2*|K| := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (harmonic r |K| (abs_nonneg _) mass n)
    apply sum_le_sum
    intro k hk
    have a : 0 ≤ vonMangoldt k := vonMangoldt_nonneg
    by_cases z : k.Prime
    · simp [P,z,r]
    simp only [P,z,ite_false,zero_sub,abs_neg,r,W,abs_div,abs_mul,abs_of_nonneg a,
      abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left a (X_bound k)) (by positivity)
  linarith [b n hn,(abs_sub_abs_le_abs_sub (∑ k ∈ Icc 1 n, P k) (∑ k ∈ Icc 1 n, W k)).trans d]


def u (k : ℕ) : ℝ :=
  if 3 ≤ k then ((k:ℝ)/((k:ℝ)-1)) / Real.log k else 0

lemma u_pos (k : ℕ) (hk : 3 ≤ k) : 0 ≤ u k := by
  have p : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  rw [u,if_pos hk]
  have := Real.log_pos p
  have := sub_pos.mpr p
  positivity

lemma u_dec (k : ℕ) (hk : 3 ≤ k) : u (k+1) ≤ u k := by
  have p : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have q : (1:ℝ) < k+1 := by linarith
  rw [u,u,if_pos hk,if_pos (by omega : 3 ≤ k+1),Nat.cast_succ]
  refine div_le_div₀ (div_nonneg (by positivity) (sub_pos.mpr p).le) ?_
    (Real.log_pos p) (Real.log_le_log (by positivity) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma u_bound (k : ℕ) (hk : 3 ≤ k) : u k ≤ 2 / Real.log k := by
  have a : (3:ℝ) ≤ k := by exact_mod_cast hk
  rw [u,if_pos hk]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by linarith : (1:ℝ) < k)).le
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma match_sum (n : ℕ) :
    (∑ k ∈ Icc 1 n, P k * u k) =
    ∑ p ∈ (Icc 3 n).filter Nat.Prime, (jacobiSym (-163) p:ℝ) / (p-1:ℝ) := by
  have e : (Icc 3 n).filter Nat.Prime = (Icc 1 n).filter (fun p => 3 ≤ p ∧ Nat.Prime p) := by
    ext p
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.le_trans (by decide : 1 ≤ 3) h.1.1,h.1.2⟩,h.1.1,h.2⟩,
      fun h => ⟨⟨h.2.1,h.1.2⟩,h.2.2⟩⟩
  rw [e,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : 3 ≤ p
  · by_cases hp : Nat.Prime p
    · have q := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
      have a : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      have l := Real.log_pos a
      have r := sub_pos.mpr a
      have b : (0:ℝ) < p := by linarith
      rw [if_pos ⟨h,hp⟩,reciprocity p q,P,if_pos hp,W,
        vonMangoldt_apply_prime hp,u,if_pos h]
      field_simp
    · simp [P,hp]
  · simp [u,h]

theorem convergence : ∃ B : ℝ, Tendsto (fun n => ∑ k ∈ Icc 1 n, P k * u k) atTop (𝓝 B) := by
  obtain ⟨D,hD,h⟩ := P_bound
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have van := (tendsto_const_nhds (x:=4*D)).div_atTop
    (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp
      (tendsto_add_atTop_nat 1)))
  obtain ⟨m,hm,p⟩ := ((eventually_ge_atTop 64).and (van.eventually (gt_mem_nhds he))).exists
  refine ⟨m,fun n hn => ?_⟩
  have bd (j : ℕ) (hj : m ≤ j) :
      |(∑ k ∈ Icc 1 j, P k) - ∑ k ∈ Icc 1 m, P k| ≤ 2*D :=
    (abs_sub _ _).trans (by linarith [h j (hm.trans hj), h m hm])
  rw [Real.dist_eq]
  apply (abel P u m (2*D) (by positivity) bd
    (fun k hk => u_pos k (by omega)) (fun k hk => u_dec k (by omega)) n hn).trans_lt
  apply lt_of_le_of_lt _ p
  apply (mul_le_mul_of_nonneg_left (u_bound (m+1) (by omega))
    (show 0 ≤ 2*D by positivity)).trans
  simp only [Function.comp_apply]
  exact le_of_eq (by ring)

end
end EulerCharacter163

theorem OMA.solution : OMA.R_oeis_a319906_R1.H1 := by
  obtain ⟨B,h⟩ := EulerCharacter163.convergence
  exact ⟨B,h.congr (fun n => EulerCharacter163.match_sum n)⟩
