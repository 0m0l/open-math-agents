import OMAReductions.R_oeis_a359337_R1_H1_R1
import Mathlib

-- Credit: @Pampasgras
-- Method after the notes of @qtyan0721 on this problem (two arcs, four-term test, inward lemma).

/-! ### Iface -/
section
/-! Shared interface of run a359337-2026-12-22. Do not change a statement here without telling the orchestrator. -/

namespace A359
open Finset Polynomial

/-- prime number `i`, counted from 0 -/
noncomputable def q (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- the row with `n` factors, of sizes 3, 4, ..., n+2 -/
noncomputable def B (n : ℕ) : ℕ[X] :=
  ∏ k ∈ range n, ∑ i ∈ range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i

/-- coefficients of `B n`, extended by zero to the integers -/
noncomputable def b (n : ℕ) (j : ℤ) : ℝ := if 0 ≤ j then ((B n).coeff j.toNat : ℝ) else 0

/-- mean and variance of a uniform choice among the first `k` primes -/
noncomputable def m (k : ℕ) : ℝ := (∑ i ∈ range k, (q i : ℝ)) / k
noncomputable def v (k : ℕ) : ℝ := (∑ i ∈ range k, (q i : ℝ) ^ 2) / k - m k ^ 2

noncomputable def mu (n : ℕ) : ℝ := ∑ k ∈ range n, m (k+3)
noncomputable def V (n : ℕ) : ℝ := ∑ k ∈ range n, v (k+3)
noncomputable def mass (n : ℕ) : ℝ := ∏ k ∈ range n, ((k : ℝ) + 3)

/-- exponential sum over the first `k` primes, and the transform of the row -/
noncomputable def S (k : ℕ) (t : ℝ) : ℂ := ∑ i ∈ range k, Complex.exp (Complex.I * t * q i)
noncomputable def F (n : ℕ) (t : ℝ) : ℂ := ∏ k ∈ range n, S (k+3) t

/-- normalised coefficient and coordinate -/
noncomputable def a (n : ℕ) (j : ℤ) : ℝ := b n j * Real.sqrt (2 * Real.pi * V n) / mass n
noncomputable def z (n : ℕ) (x : ℝ) : ℝ := (x - mu n) / Real.sqrt (V n)

/-- the analytic part covers `n ≥ n0`, the kernel computation `n < n0` -/
def n0 : ℕ := 1498

/-- number theory (worker num). `N` is the size of the largest factor. -/
structure Facts : Prop where
  F1 : ∀ n : ℕ, n0 ≤ n → (q (n+1) : ℝ) ^ 2 ≤ 0.0256 * V n
  F2 : ∀ n : ℕ, n0 ≤ n → V n ≤ 0.0375 ^ 2 * ((n : ℝ) + 2) ^ 4
  F3a : ∀ j : ℕ, 250 ≤ j → 20 * (q j : ℝ) ^ 2 ≤ j * v j
  F3b : ∀ n : ℕ, 250 ≤ n + 2 → n + 2 ≤ 900 → 0.0255 * ((n : ℝ) + 2) * (q (n+2) : ℝ) ^ 2 ≤ V n
  F3c : ∀ n : ℕ, 900 ≤ n + 2 → 3.3 * Real.log ((n : ℝ) + 3) * (q (n+2) : ℝ) ^ 2 ≤ V n
  F4 : ∀ n : ℕ, n0 ≤ n →
    ∑ k ∈ range n, ((k : ℝ) + 2) * (q (k+2) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ 0.02 * V n

/-- minor arcs (worker arc) -/
def Minor : Prop := ∀ n : ℕ, n0 ≤ n → ∀ t : ℝ,
  2.6 / (q (n+1) : ℝ) ≤ |t| → |t| ≤ Real.pi - 2.6 / (q (n+1) : ℝ) → ‖F n t‖ ≤ mass n / ((n : ℝ) + 2) ^ 6

/-- the local limit theorem with explicit errors (worker llt) -/
structure U (n : ℕ) : Prop where
  U1 : ∀ j : ℤ, |a n j - Real.exp (-(z n j) ^ 2 / 2)| ≤ 0.07
  U2 : ∀ j : ℤ, |V n * (a n j + a n (j+4) - 2 * a n (j+2)) +
    4 * (1 - (z n (j+2)) ^ 2) * Real.exp (-(z n (j+2)) ^ 2 / 2)| ≤ 1.1
  U3 : ∀ j : ℤ, |V n * (a n (j+1) + a n (j+2) - a n j - a n (j+3)) -
    2 * (1 - (z n (j+1.5)) ^ 2) * Real.exp (-(z n (j+1.5)) ^ 2 / 2)| ≤ 1

def Fin2 : Prop := ∀ m : ℕ, 4 ≤ m → m < n0 →
  let u : ℕ[X] := B m
  let c := u * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
  let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
  let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
  ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k → live j → live k →
    ∀ s : ℕ, f s j + f s k < f s (j+2) + f s (k-2)

/-! The split type-checks: the two targets follow from the finite rows and the same statements for `n ≥ n0`. -/

theorem target2 (fin : Fin2) (large : ∀ m, n0 ≤ m →
    let u : ℕ[X] := B m
    let c := u * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k → live j → live k →
      ∀ s : ℕ, f s j + f s k < f s (j+2) + f s (k-2)) :
    OMA.R_oeis_a359337_R1_H1_R1.H1 := by
  intro m hm
  rcases lt_or_ge m n0 with h | h
  · exact fin m hm h
  · exact large m h

end A359
end

/-! ### llt/Single -/
section
/-! Bounds for one factor `S k t`: near 0, near pi, and the second order Taylor bound. -/

namespace A359.Llt
open Finset Real

/-! ### cosine -/

/-- concavity form: a bound at `X` propagates to `|x| ≤ X` -/
theorem cos_le_of (a X : ℝ) (hX : 0 < X) (hX' : X ≤ 3) (h : cos X ≤ 1 - a * X^2) (x : ℝ) (hx : |x| ≤ X) :
    cos x ≤ 1 - a * x^2 := by
  wlog h0 : 0 ≤ x generalizing x with H
  · have := H (-x) (by rwa [abs_neg]) (by linarith)
    simpa using this
  rw [abs_of_nonneg h0] at hx
  have pi3 := Real.pi_gt_three
  have e1 : cos X = 1 - 2 * sin (X/2)^2 := by
    have := Real.cos_sq_add_sin_sq (X/2)
    have h2 := Real.cos_two_mul (X/2)
    rw [show 2 * (X/2) = X by ring] at h2
    linarith
  have e2 : cos x = 1 - 2 * sin (x/2)^2 := by
    have := Real.cos_sq_add_sin_sq (x/2)
    have h2 := Real.cos_two_mul (x/2)
    rw [show 2 * (x/2) = x by ring] at h2
    linarith
  have conc := (strictConcaveOn_sin_Icc.concaveOn).2
  have key : (x/X) * sin (X/2) ≤ sin (x/2) := by
    have h1 : x/X ≤ 1 := (div_le_one hX).2 hx
    have h2 : 0 ≤ x/X := div_nonneg h0 hX.le
    have := @conc 0 ⟨le_refl _, Real.pi_pos.le⟩ (X/2) ⟨by linarith, by linarith⟩
      (1 - x/X) (x/X) (by linarith) h2 (by ring)
    simp only [smul_eq_mul, mul_zero, sin_zero, zero_add] at this
    rwa [show x/X * (X/2) = x/2 by field_simp] at this
  have s0 : 0 ≤ sin (X/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have k2 : ((x/X) * sin (X/2))^2 ≤ sin (x/2)^2 :=
    pow_le_pow_left₀ (mul_nonneg (div_nonneg h0 hX.le) s0) key 2
  have k3 : a * X^2 ≤ 2 * sin (X/2)^2 := by linarith
  have k4 : a * x^2 = (x/X)^2 * (a * X^2) := by field_simp
  have k5 : (x/X)^2 * (a*X^2) ≤ (x/X)^2 * (2 * sin (X/2)^2) := mul_le_mul_of_nonneg_left k3 (sq_nonneg _)
  rw [e2, k4]
  nlinarith

theorem cos_one_num : cos 1 ≤ 1 - 0.459 * 1^2 := by
  have h := (abs_le.1 (Real.cos_bound (x := 1/4) (by norm_num [abs_of_pos]))).2
  have p := Real.cos_pos_of_mem_Ioo (x := 1/4) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h
  have a1 : cos (1/4) ≤ 0.96896 := by norm_num at h ⊢; linarith
  have e1 : cos (1/2) = 2 * cos (1/4)^2 - 1 := by rw [← Real.cos_two_mul]; norm_num
  have a2 : cos (1/2) ≤ 0.87777 := by rw [e1]; nlinarith
  have p2 := Real.cos_pos_of_mem_Ioo (x := 1/2) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e2 : cos 1 = 2 * cos (1/2)^2 - 1 := by rw [← Real.cos_two_mul]; norm_num
  rw [e2]; nlinarith

theorem cos_num : cos 2.6 ≤ 1 - 0.2746 * 2.6^2 := by
  have pi3 := Real.pi_gt_three
  have pos : ∀ x : ℝ, 0 ≤ x → x ≤ 1.4 → 0 < cos x := fun x h h' =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h := (abs_le.1 (Real.cos_bound (x := 0.040625) (by rw [abs_of_pos] <;> norm_num))).2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.040625)] at h
  have a0 : cos 0.040625 ≤ 0.9991749465516 := by norm_num at h ⊢; linarith
  have step : ∀ x A B : ℝ, 0 ≤ x → x ≤ 1.4 → cos x ≤ A → 2*A^2 - 1 ≤ B → cos (2*x) ≤ B := by
    intro x A B h1 h2 h3 h4
    have := pos x h1 h2
    rw [Real.cos_two_mul]
    nlinarith
  have a1 := step _ _ 0.9967011476328 (by norm_num) (by norm_num) a0 (by norm_num)
  have a2 := step _ _ 0.9868263553851 (by norm_num) (by norm_num) a1 (by norm_num)
  have a3 := step _ _ 0.9476525113653 (by norm_num) (by norm_num) a2 (by norm_num)
  have a4 := step _ _ 0.7960905645940 (by norm_num) (by norm_num) a3 (by norm_num)
  have a5 := step _ _ 0.2675203740712 (by norm_num) (by norm_num) a4 (by norm_num)
  have a6 := step _ _ (1 - 0.2746 * 2.6^2) (by norm_num) (by norm_num) a5 (by norm_num)
  norm_num at a6 ⊢
  linarith

theorem cos_le_one (x : ℝ) (hx : |x| ≤ 1) : cos x ≤ 1 - 0.459 * x^2 :=
  cos_le_of 0.459 1 one_pos (by norm_num) cos_one_num x hx

theorem cos_le_far (x : ℝ) (hx : |x| ≤ 2.6) : cos x ≤ 1 - 0.2746 * x^2 :=
  cos_le_of 0.2746 2.6 (by norm_num) (by norm_num) cos_num x hx

/-! ### the primes -/

theorem q_mono {i j : ℕ} (h : i ≤ j) : q i ≤ q j := Nat.nth_monotone Nat.infinite_setOfPred_prime h
theorem q_strictMono : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime
theorem q_prime (i : ℕ) : (q i).Prime := Nat.prime_nth_prime i
theorem q_zero : q 0 = 2 := Nat.nth_prime_zero_eq_two
theorem q_two_le (i : ℕ) : 2 ≤ q i := (q_prime i).two_le
theorem q_odd {i : ℕ} (h : 1 ≤ i) : Odd (q i) := by
  refine (q_prime i).odd_of_ne_two ?_
  have := q_strictMono (show 0 < i by omega)
  rw [q_zero] at this
  omega
theorem q_ge (i : ℕ) : i + 2 ≤ q i := by
  induction i with
  | zero => rw [q_zero]
  | succ i ih => have := q_strictMono (Nat.lt_succ_self i); simp only [Nat.succ_eq_add_one] at this; omega

theorem q_diff {k i j : ℕ} (hi : i < k) (hj : j < k) : |(q i : ℝ) - q j| ≤ q (k-1) := by
  have h1 : (q i : ℝ) ≤ q (k-1) := by exact_mod_cast q_mono (by omega)
  have h2 : (q j : ℝ) ≤ q (k-1) := by exact_mod_cast q_mono (by omega)
  have h3 : (0:ℝ) ≤ q i := Nat.cast_nonneg _
  have h4 : (0:ℝ) ≤ q j := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

/-! ### sums over pairs -/

theorem norm_sq_sum (s : Finset ℕ) (e θ : ℕ → ℝ) :
    ‖∑ i ∈ s, (e i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))‖^2
      = ∑ i ∈ s, ∑ j ∈ s, e i * e j * cos (θ i - θ j) := by
  have hz : ∑ i ∈ s, (e i : ℂ) * Complex.exp (Complex.I * (θ i : ℂ))
      = ((∑ i ∈ s, e i * cos (θ i) : ℝ) : ℂ) + ((∑ i ∈ s, e i * sin (θ i) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I]; ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.cos_sub]; ring

theorem pair_var (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k, ∑ j ∈ range k, ((q i : ℝ) - q j)^2 = 2 * (k:ℝ)^2 * v k := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have e : ∀ i j : ℕ, ((q i : ℝ) - q j)^2 = (q i : ℝ)^2 + (q j:ℝ)^2 - 2 * ((q i : ℝ) * q j) := by intros; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  unfold v m
  field_simp
  ring

theorem v_nonneg (k : ℕ) : 0 ≤ v k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [v, m]
  have h := pair_var k hk
  have h2 : 0 ≤ ∑ i ∈ range k, ∑ j ∈ range k, ((q i : ℝ) - q j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [h] at h2
  by_contra hneg
  push Not at hneg
  have : 2 * (k:ℝ)^2 * v k < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

theorem S_eq (k : ℕ) (t : ℝ) :
    S k t = ∑ i ∈ range k, ((1:ℝ) : ℂ) * Complex.exp (Complex.I * ((q i * t : ℝ) : ℂ)) := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; rw [one_mul]; congr 1; ring

theorem one_sub_le_exp_neg' (x : ℝ) : 1 - x ≤ exp (-x) := by
  have := Real.add_one_le_exp (-x); linarith

/-- general single-factor bound -/
theorem norm_S_le_of (a X : ℝ) (hc : ∀ x : ℝ, |x| ≤ X → cos x ≤ 1 - a * x^2) (k : ℕ) (hk : 0 < k) (t : ℝ)
    (ht : (q (k-1) : ℝ) * |t| ≤ X) : ‖S k t‖ ≤ k * exp (-(a * t^2 * v k)) := by
  have h1 : ‖S k t‖^2 ≤ (k * exp (-(a * t^2 * v k)))^2 := by
    rw [S_eq, norm_sq_sum]
    calc ∑ i ∈ range k, ∑ j ∈ range k, (1:ℝ) * 1 * cos ((q i : ℝ) * t - q j * t)
        ≤ ∑ i ∈ range k, ∑ j ∈ range k, (1 - a * t^2 * ((q i : ℝ) - q j)^2) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have := hc (((q i : ℝ) - q j) * t) (by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right (q_diff (mem_range.1 hi) (mem_range.1 hj)) (abs_nonneg _)).trans ht)
          rw [show (q i : ℝ) * t - q j * t = ((q i : ℝ) - q j) * t by ring]
          linarith [mul_pow ((q i : ℝ) - q j) t 2]
      _ = (k:ℝ)^2 * (1 - 2 * (a * t^2 * v k)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
          rw [pair_var k hk]; ring
      _ ≤ (k:ℝ)^2 * exp (-(2 * (a * t^2 * v k))) :=
          mul_le_mul_of_nonneg_left (one_sub_le_exp_neg' _) (by positivity)
      _ = (k * exp (-(a * t^2 * v k)))^2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  exact le_of_sq_le_sq h1 (by positivity)

/-- the bound for `q (k-1) |t| ≤ 2.6` (shared with worker arc) -/
theorem norm_S_le (k : ℕ) (hk : 0 < k) (t : ℝ) (ht : (q (k-1) : ℝ) * |t| ≤ 2.6) :
    ‖S k t‖ ≤ k * exp (-(0.2746 * t^2 * v k)) := norm_S_le_of 0.2746 2.6 cos_le_far k hk t ht

/-! ### near pi -/

theorem exp_pi_shift (m : ℕ) (u : ℝ) : Complex.exp (Complex.I * ((π + u : ℝ) : ℂ) * m)
    = (-1)^m * Complex.exp (Complex.I * ((m * u : ℝ) : ℂ)) := by
  have : Complex.I * ((π + u : ℝ) : ℂ) * m = m * (π * Complex.I) + Complex.I * ((m * u : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- signs at `pi`: the prime 2 against the odd primes -/
noncomputable def sg (i : ℕ) : ℝ := if i = 0 then 1 else -1

theorem S_pi_eq (k : ℕ) (u : ℝ) :
    S k (π + u) = ∑ i ∈ range k, (sg i : ℂ) * Complex.exp (Complex.I * ((q i * u : ℝ) : ℂ)) := by
  unfold S
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp_pi_shift]
  congr 1
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [sg, q_zero]
  · rw [(q_odd h).neg_one_pow]; simp [sg, show i ≠ 0 by omega]

theorem sum_sg (k : ℕ) (hk : 1 ≤ k) : ∑ i ∈ range k, sg i = -((k:ℝ) - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
  rw [Finset.sum_range_succ']
  simp [sg]; ring

theorem norm_S_pi_le_of (a X : ℝ) (ha : 0 ≤ a) (hc : ∀ x : ℝ, |x| ≤ X → cos x ≤ 1 - a * x^2) (k : ℕ) (hk : 3 ≤ k) (u : ℝ)
    (hu : (q (k-1) : ℝ) * |u| ≤ X) :
    ‖S k (π + u)‖ ≤ ((k:ℝ) - 2) * exp (-(a * u^2 * v k - ((k:ℝ) - 1) * (q (k-1) : ℝ)^2 / ((k:ℝ) - 2)^2 * u^2)) := by
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  set P : ℝ := ((q (k-1) : ℕ) : ℝ) with hP
  set E : ℝ := ((k:ℝ) - 1) * P^2 / ((k:ℝ) - 2)^2 * u^2 with hE
  have hvk := v_nonneg k
  have h1 : ‖S k (π + u)‖^2 ≤ (((k:ℝ) - 2) * exp (-(a * u^2 * v k - E)))^2 := by
    rw [S_pi_eq, norm_sq_sum]
    have hsq : ∀ i j : ℕ, sg i * sg j = 1 ∨ (sg i * sg j = -1 ∧ (i = 0 ∧ j ≠ 0 ∨ j = 0 ∧ i ≠ 0)) := by
      intro i j
      by_cases h : i = 0 <;> by_cases h' : j = 0 <;> simp [sg, h, h']
    calc ∑ i ∈ range k, ∑ j ∈ range k, sg i * sg j * cos ((q i : ℝ) * u - q j * u)
        ≤ ∑ i ∈ range k, ∑ j ∈ range k, (sg i * sg j - a * u^2 * ((q i : ℝ) - q j)^2
            + ((if i = 0 ∧ j ≠ 0 then P^2 * u^2 else 0) + (if j = 0 ∧ i ≠ 0 then P^2 * u^2 else 0))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          have hd := q_diff (mem_range.1 hi) (mem_range.1 hj)
          have := hc (((q i : ℝ) - q j) * u) (by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hu)
          rw [show (q i : ℝ) * u - q j * u = ((q i : ℝ) - q j) * u by ring]
          have h2 : a * (((q i : ℝ) - q j) * u)^2 = a * u^2 * ((q i : ℝ) - q j)^2 := by ring
          have h3 := Real.one_sub_sq_div_two_le_cos (x := ((q i : ℝ) - q j) * u)
          have h4 : ((q i : ℝ) - q j)^2 ≤ P^2 := sq_le_sq' (abs_le.1 hd).1 (abs_le.1 hd).2
          have h5 : (((q i : ℝ) - q j) * u)^2 ≤ P^2 * u^2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
          rcases hsq i j with h | ⟨h, h' | h'⟩
          · rw [h]
            have : 0 ≤ ((if i = 0 ∧ j ≠ 0 then P^2 * u^2 else 0) + (if j = 0 ∧ i ≠ 0 then P^2 * u^2 else 0) : ℝ) := by
              positivity
            linarith
          · rw [h, if_pos h', if_neg (by tauto)]; linarith
          · rw [h, if_pos h', if_neg (by tauto)]; linarith
      _ = ((k:ℝ) - 2)^2 - 2 * a * (k:ℝ)^2 * v k * u^2 + 2 * ((k:ℝ) - 1) * P^2 * u^2 := by
          have c1 : ∑ i ∈ range k, ∑ j ∈ range k, sg i * sg j = ((k:ℝ) - 2)^2 := by
            rw [← Finset.sum_mul_sum, sum_sg k (by omega)]; ring
          have c2 : ∑ i ∈ range k, ∑ j ∈ range k, (if i = 0 ∧ j ≠ 0 then P^2 * u^2 else 0)
              = ((k:ℝ) - 1) * (P^2 * u^2) := by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k-1, by omega⟩
            rw [Finset.sum_range_succ']
            simp [Finset.sum_range_succ']
          have c3 : ∑ i ∈ range k, ∑ j ∈ range k, (if j = 0 ∧ i ≠ 0 then P^2 * u^2 else 0)
              = ((k:ℝ) - 1) * (P^2 * u^2) := by rw [Finset.sum_comm, c2]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [c1, c2, c3]
          simp only [← Finset.mul_sum]
          rw [pair_var k (by omega)]; ring
      _ ≤ ((k:ℝ) - 2)^2 * (1 - 2 * (a * u^2 * v k - E)) := by
          have hpos : 0 < ((k:ℝ) - 2)^2 := by nlinarith
          have e1 : ((k:ℝ) - 2)^2 * E = ((k:ℝ) - 1) * P^2 * u^2 := by
            have : ((k:ℝ) - 2)^2 ≠ 0 := hpos.ne'
            rw [hE, ← mul_assoc, mul_div_cancel₀ _ this]
          have e2 : a * ((k:ℝ) - 2)^2 * v k * u^2 ≤ a * (k:ℝ)^2 * v k * u^2 := by
            have : ((k:ℝ) - 2)^2 ≤ (k:ℝ)^2 := by nlinarith
            gcongr
          nlinarith
      _ ≤ ((k:ℝ) - 2)^2 * exp (-(2 * (a * u^2 * v k - E))) :=
          mul_le_mul_of_nonneg_left (one_sub_le_exp_neg' _) (by positivity)
      _ = (((k:ℝ) - 2) * exp (-(a * u^2 * v k - E)))^2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  exact le_of_sq_le_sq h1 (mul_nonneg (by linarith) (exp_pos _).le)

end A359.Llt
end

/-! ### llt/Row -/
section
/-! Taylor bound for one factor, telescoping, and the pointwise bound for the normalised transform of a row. -/

namespace A359.Llt
open Finset Real

/-! ### Taylor -/

theorem taylor2 (x : ℝ) (hx : 0 ≤ x) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ x^2/2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y) - 1 - Complex.I * y)
      (Complex.I * (Complex.exp (Complex.I * y) - 1)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * (y:ℂ)) Complex.I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
    convert! (h1.cexp.sub_const 1).sub h1 using 1; ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun y : ℝ => Complex.exp (Complex.I * y) - 1 - Complex.I * y) (B := fun y => y^2/2) (B' := fun y => y)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) (by simp) ?_ ?_
    ⟨hx, le_refl _⟩
  · intro y
    have := (hasDerivAt_pow 2 y).div_const 2
    convert! this using 1; simp
  · intro y hy
    rw [norm_mul, Complex.norm_I, one_mul]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)
    rwa [Real.norm_of_nonneg hy.1] at this

theorem taylor3_nonneg (x : ℝ) (hx : 0 ≤ x) :
    ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x + x^2/2‖ ≤ x^3/6 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y) - 1 - Complex.I * y + y^2/2)
      (Complex.I * (Complex.exp (Complex.I * y) - 1 - Complex.I * y)) y := by
    intro y
    have h0 : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 y := by simpa using (hasDerivAt_id y).ofReal_comp
    have h1 : HasDerivAt (fun y : ℝ => Complex.I * (y:ℂ)) Complex.I y := by simpa using h0.const_mul Complex.I
    have h2 := (h0.pow 2).div_const 2
    convert! ((h1.cexp.sub_const 1).sub h1).add h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    linear_combination (-(y:ℂ)) * Complex.I_mul_I
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (f := fun y : ℝ => Complex.exp (Complex.I * y) - 1 - Complex.I * y + y^2/2) (B := fun y => y^3/6) (B' := fun y => y^2/2)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).hasDerivWithinAt) (by simp) ?_ ?_
    ⟨hx, le_refl _⟩
  · intro y
    have := (hasDerivAt_pow 3 y).div_const 6
    convert! this using 1; simp; ring
  · intro y hy
    rw [norm_mul, Complex.norm_I, one_mul]
    exact taylor2 y hy.1

theorem taylor3 (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x + x^2/2‖ ≤ |x|^3/6 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact taylor3_nonneg x h
  · have := taylor3_nonneg (-x) (by linarith)
    rw [abs_of_nonpos h, ← Complex.norm_conj]
    convert this using 2
    simp only [map_add, map_sub, map_mul, map_one, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_conj, map_ofNat]
    push_cast
    ring_nf

theorem exp_taylor (y : ℝ) (hy : 0 ≤ y) : |exp (-y) - (1 - y)| ≤ y^2/2 := by
  have h1 := one_sub_le_exp_neg' y
  rw [abs_of_nonneg (by linarith)]
  -- exp (-y) ≤ 1 - y + y^2/2
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x^2/2 - exp (-x)) (-1 + x + exp (-x)) x := by
    intro x
    have a1 := (hasDerivAt_pow 2 x).div_const 2
    have a2 := ((hasDerivAt_id x).neg).exp
    convert! (((hasDerivAt_id x).const_sub 1).add a1).sub a2 using 1
    simp
  have mono : MonotoneOn (fun x : ℝ => 1 - x + x^2/2 - exp (-x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv]
    linarith [one_sub_le_exp_neg' x]
  have := mono (Set.mem_Ici.2 (le_refl 0)) (Set.mem_Ici.2 hy) hy
  simp at this
  linarith

/-! ### one centred factor -/

noncomputable def phi (k : ℕ) (t : ℝ) : ℂ := S k t * Complex.exp (Complex.I * ((-(m k * t) : ℝ) : ℂ)) / k

theorem norm_phi (k : ℕ) (t : ℝ) : ‖phi k t‖ = ‖S k t‖ / k := by
  unfold phi
  rw [norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_natCast]

theorem sum_dev (k : ℕ) (hk : 0 < k) : ∑ i ∈ range k, ((q i : ℝ) - m k) = 0 := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
  unfold m; field_simp; ring

theorem sum_dev_sq (k : ℕ) (hk : 0 < k) (c : ℝ) :
    ∑ i ∈ range k, ((q i : ℝ) - c)^2 = k * v k + k * (m k - c)^2 := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  have e : ∀ i, ((q i : ℝ) - c)^2 = (q i : ℝ)^2 - 2 * c * q i + c^2 := by intro; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
  unfold v m; field_simp; ring

theorem v_le (k : ℕ) (hk : 0 < k) : v k ≤ (q (k-1) : ℝ)^2 / 4 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := sum_dev_sq k hk ((q (k-1) : ℝ)/2)
  have h2 : ∑ i ∈ range k, ((q i : ℝ) - (q (k-1) : ℝ)/2)^2 ≤ ∑ i ∈ range k, (q (k-1) : ℝ)^2/4 := by
    refine Finset.sum_le_sum fun i hi => ?_
    have h3 : (q i : ℝ) ≤ q (k-1) := by exact_mod_cast q_mono (by have := mem_range.1 hi; omega)
    have h4 : (0:ℝ) ≤ q i := Nat.cast_nonneg _
    nlinarith
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : 0 ≤ (k:ℝ) * (m k - (q (k-1) : ℝ)/2)^2 := by positivity
  have : (k:ℝ) * v k ≤ k * ((q (k-1) : ℝ)^2/4) := by linarith
  exact le_of_mul_le_mul_left this hk'

theorem dev_le (k i : ℕ) (hi : i < k) : |(q i : ℝ) - m k| ≤ q (k-1) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (q i : ℝ) ≤ q (k-1) := by exact_mod_cast q_mono (by omega)
  have h3 : (0:ℝ) ≤ q i := Nat.cast_nonneg _
  have m0 : 0 ≤ m k := by unfold m; positivity
  have m1 : m k ≤ q (k-1) := by
    unfold m
    rw [div_le_iff₀ hk']
    calc ∑ i ∈ range k, (q i : ℝ) ≤ ∑ i ∈ range k, (q (k-1) : ℝ) :=
          Finset.sum_le_sum fun j hj => by exact_mod_cast q_mono (by have := mem_range.1 hj; omega)
      _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; ring
  rw [abs_le]; constructor <;> linarith

theorem phi_taylor (k : ℕ) (hk : 0 < k) (t : ℝ) :
    ‖phi k t - ((1 - v k * t^2/2 : ℝ) : ℂ)‖ ≤ q (k-1) * v k * |t|^3/6 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set P : ℝ := ((q (k-1) : ℕ) : ℝ) with hP
  have e1 : phi k t - ((1 - v k * t^2/2 : ℝ) : ℂ) = (∑ i ∈ range k,
      (Complex.exp (Complex.I * ((((q i : ℝ) - m k) * t : ℝ) : ℂ)) - 1 - Complex.I * ((((q i : ℝ) - m k) * t : ℝ) : ℂ)
        + (((((q i : ℝ) - m k) * t : ℝ) : ℂ))^2/2)) / k := by
    rw [eq_div_iff hkc]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have a1 : ∑ i ∈ range k, Complex.exp (Complex.I * ((((q i : ℝ) - m k) * t : ℝ) : ℂ)) = phi k t * k := by
      unfold phi S
      rw [div_mul_cancel₀ _ hkc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have a2 : ∑ i ∈ range k, Complex.I * ((((q i : ℝ) - m k) * t : ℝ) : ℂ) = 0 := by
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.sum_mul, sum_dev k hk]; simp
    have a3 : ∑ i ∈ range k, (((((q i : ℝ) - m k) * t : ℝ) : ℂ))^2/2 = ((k * v k * t^2/2 : ℝ) : ℂ) := by
      have := sum_dev_sq k hk (m k)
      rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at this
      rw [← this, Finset.sum_mul, Finset.sum_div]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [a1, a2, a3]
    simp only [Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  rw [e1, norm_div, Complex.norm_natCast, div_le_iff₀ hk']
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range k, _ ≤ ∑ i ∈ range k, P * |t|^3/6 * ((q i : ℝ) - m k)^2 := by
        refine Finset.sum_le_sum fun i hi => (taylor3 _).trans ?_
        rw [abs_mul, mul_pow, pow_succ |(q i : ℝ) - m k| 2, sq_abs]
        have := dev_le k i (mem_range.1 hi)
        have h2 : ((q i : ℝ) - m k)^2 * |(q i : ℝ) - m k| ≤ ((q i : ℝ) - m k)^2 * P :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
        have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ |t|^3)
        linarith
    _ = P * v k * |t|^3/6 * k := by
        have := sum_dev_sq k hk (m k)
        rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at this
        rw [← Finset.mul_sum, this]; ring

/-- factor against its Gaussian, with a uniform upper bound `p` for the largest prime -/
theorem phi_gauss (k : ℕ) (hk : 0 < k) (t p : ℝ) (hp : (q (k-1) : ℝ) ≤ p) :
    ‖phi k t - ((exp (-(v k * t^2/2)) : ℝ) : ℂ)‖ ≤ v k * (p * |t|^3/6 + p^2 * t^4/32) := by
  have h1 := phi_taylor k hk t
  have hv := v_nonneg k
  have hq0 : (0:ℝ) ≤ q (k-1) := Nat.cast_nonneg _
  have h2 := exp_taylor (v k * t^2/2) (by positivity)
  have h3 : ‖((1 - v k * t^2/2 : ℝ) : ℂ) - ((exp (-(v k * t^2/2)) : ℝ) : ℂ)‖ ≤ (v k * t^2/2)^2/2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact h2
  have h4 : v k ≤ p^2/4 := (v_le k hk).trans (by gcongr)
  have h5 : (v k * t^2/2)^2/2 ≤ v k * (p^2 * t^4/32) := by
    have : v k * (v k * t^4/8) ≤ v k * (p^2/4 * t^4/8) := by gcongr
    linarith [this, show (v k * t^2/2)^2/2 = v k * (v k * t^4/8) by ring]
  have h6 : (q (k-1) : ℝ) * v k * |t|^3/6 ≤ p * v k * |t|^3/6 := by gcongr
  calc _ ≤ ‖phi k t - ((1 - v k * t^2/2 : ℝ) : ℂ)‖ + ‖((1 - v k * t^2/2 : ℝ) : ℂ) - ((exp (-(v k * t^2/2)) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ p * v k * |t|^3/6 + v k * (p^2 * t^4/32) := by linarith
    _ = _ := by ring

/-! ### telescoping -/

theorem prod_sub_prod_le (n : ℕ) (f g : ℕ → ℂ) (B : ℕ → ℝ) (hB : ∀ i < n, 0 < B i) (hf : ∀ i < n, ‖f i‖ ≤ B i)
    (hg : ∀ i < n, ‖g i‖ ≤ B i) :
    ‖∏ i ∈ range n, f i - ∏ i ∈ range n, g i‖ ≤ (∏ i ∈ range n, B i) * ∑ i ∈ range n, ‖f i - g i‖ / B i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i h => hB i (by omega)) (fun i h => hf i (by omega)) (fun i h => hg i (by omega))
    have pg : ‖∏ i ∈ range n, g i‖ ≤ ∏ i ∈ range n, B i := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => hg i (by have := mem_range.1 hi; omega)
    have hBn := hB n (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    set PB := ∏ i ∈ range n, B i
    set Pf := ∏ i ∈ range n, f i
    set Pg := ∏ i ∈ range n, g i
    set Q := ∑ i ∈ range n, ‖f i - g i‖ / B i
    calc ‖Pf * f n - Pg * g n‖ = ‖(Pf - Pg) * f n + Pg * (f n - g n)‖ := by congr 1; ring
      _ ≤ ‖Pf - Pg‖ * ‖f n‖ + ‖Pg‖ * ‖f n - g n‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ (PB * Q) * B n + PB * ‖f n - g n‖ := by
          have := hf n (by omega)
          have h0 := (norm_nonneg _).trans ih'
          gcongr
      _ = PB * B n * (Q + ‖f n - g n‖ / B n) := by field_simp

/-! ### the row -/

noncomputable def Phi (n : ℕ) (t : ℝ) : ℂ := ∏ k ∈ range n, phi (k+3) t

theorem mass_pos (n : ℕ) : 0 < mass n := Finset.prod_pos fun k _ => by positivity

theorem Phi_eq (n : ℕ) (t : ℝ) : Phi n t = F n t * Complex.exp (Complex.I * ((-(mu n * t) : ℝ) : ℂ)) / mass n := by
  unfold Phi phi F mass mu
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  push_cast; rfl

theorem norm_Phi (n : ℕ) (t : ℝ) : ‖Phi n t‖ = ‖F n t‖ / mass n := by
  rw [Phi_eq, norm_div, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (mass_pos n).le]

theorem gauss_prod (n : ℕ) (a t : ℝ) : ∏ k ∈ range n, exp (-(a * t^2 * v (k+3))) = exp (-(a * t^2 * V n)) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl

theorem q_le_last (n k : ℕ) (hk : k < n) : (q (k+3-1) : ℝ) ≤ q (n+1) := by
  exact_mod_cast q_mono (by omega)

theorem norm_phi_le_of (a X : ℝ) (hc : ∀ x : ℝ, |x| ≤ X → cos x ≤ 1 - a * x^2) (n k : ℕ) (hk : k < n) (t : ℝ)
    (ht : (q (n+1) : ℝ) * |t| ≤ X) : ‖phi (k+3) t‖ ≤ exp (-(a * t^2 * v (k+3))) := by
  rw [norm_phi, div_le_iff₀ (by positivity), mul_comm]
  exact norm_S_le_of a X hc (k+3) (by omega) t
    ((mul_le_mul_of_nonneg_right (q_le_last n k hk) (abs_nonneg _)).trans ht)

theorem Phi_le_of (a X : ℝ) (hc : ∀ x : ℝ, |x| ≤ X → cos x ≤ 1 - a * x^2) (n : ℕ) (t : ℝ)
    (ht : (q (n+1) : ℝ) * |t| ≤ X) : ‖Phi n t‖ ≤ exp (-(a * t^2 * V n)) := by
  rw [Phi, norm_prod, ← gauss_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => norm_phi_le_of a X hc n k (mem_range.1 hk) t ht

/-- telescoped bound for `p |t| ≤ 1` -/
theorem Phi_inner (n : ℕ) (t : ℝ) (ht : (q (n+1) : ℝ) * |t| ≤ 1) :
    ‖Phi n t - ((exp (-(V n * t^2/2)) : ℝ) : ℂ)‖ ≤
      V n * ((q (n+1) : ℝ) * |t|^3/6 + (q (n+1) : ℝ)^2 * t^4/32) * exp (0.459 * t^2 * ((q (n+1) : ℝ)^2/4))
        * exp (-(0.459 * t^2 * V n)) := by
  set p : ℝ := ((q (n+1) : ℕ) : ℝ) with hp
  have hp0 : 0 ≤ p := Nat.cast_nonneg _
  have eg : ((exp (-(V n * t^2/2)) : ℝ) : ℂ) = ∏ k ∈ range n, ((exp (-(v (k+3) * t^2/2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    unfold V
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [eg, Phi]
  refine (prod_sub_prod_le n _ _ (fun k => exp (-(0.459 * t^2 * v (k+3)))) (fun _ _ => exp_pos _)
    (fun k hk => norm_phi_le_of 0.459 1 cos_le_one n k hk t ht) (fun k _ => ?_)).trans ?_
  · rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_exp]
    have := mul_nonneg (v_nonneg (k+3)) (sq_nonneg t)
    linarith
  · rw [gauss_prod, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    calc ∑ k ∈ range n, ‖phi (k+3) t - ((exp (-(v (k+3) * t^2/2)) : ℝ) : ℂ)‖ / exp (-(0.459 * t^2 * v (k+3)))
        ≤ ∑ k ∈ range n, v (k+3) * ((p * |t|^3/6 + p^2 * t^4/32) * exp (0.459 * t^2 * (p^2/4))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk := mem_range.1 hk
          rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← mul_assoc]
          have h1 := phi_gauss (k+3) (by omega) t p (q_le_last n k hk)
          have h2 : v (k+3) ≤ p^2/4 := (v_le (k+3) (by omega)).trans (by have := q_le_last n k hk; gcongr)
          have h3 : 0 ≤ v (k+3) * (p * |t|^3/6 + p^2 * t^4/32) := mul_nonneg (v_nonneg _) (by positivity)
          gcongr
      _ = _ := by rw [← Finset.sum_mul]; unfold V; ring

theorem S_neg (k : ℕ) (t : ℝ) : ‖S k (-t)‖ = ‖S k t‖ := by
  rw [← Complex.norm_conj]
  congr 1
  unfold S
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.exp_conj]; congr 1
  simp

theorem F_neg (n : ℕ) (t : ℝ) : ‖F n (-t)‖ = ‖F n t‖ := by
  unfold F; rw [norm_prod, norm_prod]; exact Finset.prod_congr rfl fun k _ => S_neg _ _

theorem F_abs (n : ℕ) (t : ℝ) : ‖F n |t|‖ = ‖F n t‖ := by
  rcases abs_choice t with h | h <;> rw [h]
  exact F_neg n t

theorem mass_ratio (n : ℕ) : (∏ k ∈ range n, ((k:ℝ) + 1)) = 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * mass n := by
  unfold mass
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]; push_cast; field_simp; ring

/-- the arc around pi -/
theorem Phi_pi_of (a X : ℝ) (ha : 0 ≤ a) (hc : ∀ x : ℝ, |x| ≤ X → cos x ≤ 1 - a * x^2) (n : ℕ)
    (h4 : ∑ k ∈ range n, ((k : ℝ) + 2) * (q (k+2) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2 ≤ 0.02 * V n) (t : ℝ)
    (ht : (q (n+1) : ℝ) * |(|t| - π)| ≤ X) :
    ‖Phi n t‖ ≤ 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * exp (-((a - 0.02) * (|t| - π)^2 * V n)) := by
  set u := |t| - π with hu
  rw [norm_Phi, div_le_iff₀ (mass_pos n), ← F_abs, show |t| = π + u by rw [hu]; ring]
  unfold F
  rw [norm_prod]
  calc ∏ k ∈ range n, ‖S (k+3) (π + u)‖
      ≤ ∏ k ∈ range n, (((k:ℝ) + 1) * exp (-(a * u^2 * v (k+3) - ((k:ℝ) + 2) * (q (k+2) : ℝ)^2 / ((k:ℝ) + 1)^2 * u^2))) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => ?_
        have hk := mem_range.1 hk
        have := norm_S_pi_le_of a X ha hc (k+3) (by omega) u
          ((mul_le_mul_of_nonneg_right (q_le_last n k hk) (abs_nonneg _)).trans ht)
        have e1 : ((k+3 : ℕ) : ℝ) - 2 = (k:ℝ) + 1 := by push_cast; ring
        have e2 : ((k+3 : ℕ) : ℝ) - 1 = (k:ℝ) + 2 := by push_cast; ring
        rwa [e1, e2, show k + 3 - 1 = k + 2 by omega] at this
    _ = (∏ k ∈ range n, ((k:ℝ) + 1)) * exp (-(a * u^2 * V n
          - (∑ k ∈ range n, ((k : ℝ) + 2) * (q (k+2) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2) * u^2)) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul]; rfl
    _ ≤ (∏ k ∈ range n, ((k:ℝ) + 1)) * exp (-((a - 0.02) * u^2 * V n)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun _ _ => by positivity)
        have := mul_le_mul_of_nonneg_right h4 (sq_nonneg u)
        linarith
    _ = _ := by rw [mass_ratio]; ring

end A359.Llt
end

/-! ### llt/Bound -/
section
/-! The pointwise bound `|Phi - g| ≤ h0 (σ t) + N^-6 + 2/(N(N-1)) h1 (σ (|t| - π))` on `[-π, π]`. -/

namespace A359.Llt
open Finset Real

noncomputable def h0 (x : ℝ) : ℝ :=
  (0.16/6 * |x|^3 + 0.0008 * |x|^4) * exp (-(0.456 * x^2)) + 2.2e-4 * exp (-(0.04 * x^2))
noncomputable def h1 (y : ℝ) : ℝ := exp (-(0.439 * y^2)) + 2.5e-4 * exp (-(0.04 * y^2))

theorem h0_nonneg (x : ℝ) : 0 ≤ h0 x := by unfold h0; positivity
theorem h1_nonneg (x : ℝ) : 0 ≤ h1 x := by unfold h1; positivity

theorem exp_num1 : exp (-(0.2346 * 39.0625)) ≤ 1.1e-4 := by
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp (0.2346 * 39.0625) = exp 1 ^ 9 * exp (0.2346 * 39.0625 - 9) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h3 := Real.add_one_le_exp (0.2346 * 39.0625 - 9 : ℝ)
  have h4 : (2.718:ℝ)^9 ≤ exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
  rw [h2]
  calc (1.1e-4:ℝ)⁻¹ ≤ 2.718^9 * (0.2346 * 39.0625 - 9 + 1) := by norm_num
    _ ≤ _ := by gcongr

theorem exp_num2 : exp (-(0.2146 * 39.0625)) ≤ 2.5e-4 := by
  rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 : exp (0.2146 * 39.0625) = exp 1 ^ 8 * exp (0.2146 * 39.0625 - 8) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h3 := Real.add_one_le_exp (0.2146 * 39.0625 - 8 : ℝ)
  have h4 : (2.718:ℝ)^8 ≤ exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
  rw [h2]
  calc (2.5e-4:ℝ)⁻¹ ≤ 2.718^8 * (0.2146 * 39.0625 - 8 + 1) := by norm_num
    _ ≤ _ := by gcongr

theorem tail_far (w : ℝ) (hw : 39.0625 ≤ w) : exp (-(0.2746 * w)) ≤ 1.1e-4 * exp (-(0.04 * w)) := by
  have : exp (-(0.2746 * w)) = exp (-(0.2346 * w)) * exp (-(0.04 * w)) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (by linarith)).trans exp_num1) (exp_pos _).le

theorem tail_gauss (w : ℝ) (hw : 39.0625 ≤ w) : exp (-(w/2)) ≤ 1.1e-4 * exp (-(0.04 * w)) :=
  (Real.exp_le_exp.2 (by linarith)).trans (tail_far w hw)

theorem tail_pi (w : ℝ) (hw : 39.0625 ≤ w) : exp (-(0.2546 * w)) ≤ 2.5e-4 * exp (-(0.04 * w)) := by
  have : exp (-(0.2546 * w)) = exp (-(0.2146 * w)) * exp (-(0.04 * w)) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 (by linarith)).trans exp_num2) (exp_pos _).le

/-- the numbers of a row used below -/
structure RowNum (n : ℕ) (s : ℝ) : Prop where
  s_pos : 0 < s
  s_sq : s^2 = V n
  p_pos : (1000:ℝ) ≤ q (n+1)
  p_le : (q (n+1) : ℝ) ≤ 0.16 * s
  s_le : s ≤ 0.0375 * ((n:ℝ) + 2)^2
  big : (1500:ℝ) ≤ (n:ℝ) + 2

theorem rowNum (hF : Facts) (n : ℕ) (hn : n0 ≤ n) : RowNum n (√(V n)) := by
  have hn' : 1498 ≤ n := hn
  have hp : (1000:ℝ) ≤ q (n+1) := by
    have := q_ge (n+1); exact_mod_cast (by omega : 1000 ≤ q (n+1))
  have h1 := hF.F1 n hn
  have hV : 0 < V n := by nlinarith
  have hs : √(V n)^2 = V n := Real.sq_sqrt hV.le
  refine ⟨Real.sqrt_pos.2 hV, hs, hp, ?_, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hs]; linarith [show (0.16:ℝ)^2 = 0.0256 by norm_num]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hs, mul_pow, ← pow_mul]; exact hF.F2 n hn
  · have : (1498:ℝ) ≤ n := by exact_mod_cast hn'
    linarith

theorem far_sq {n : ℕ} {s : ℝ} (h : RowNum n s) (t : ℝ) (ht : 1 ≤ (q (n+1) : ℝ) * |t|) : 39.0625 ≤ (s*t)^2 := by
  have h1 : (q (n+1) : ℝ) * |t| ≤ 0.16 * s * |t| := mul_le_mul_of_nonneg_right h.p_le (abs_nonneg _)
  have h2 : 1 ≤ 0.16 * (s * |t|) := by linarith
  have h3 : (s*t)^2 = (s*|t|)^2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [h3]; nlinarith

theorem row_bound (hF : Facts) (hM : Minor) (n : ℕ) (hn : n0 ≤ n) (s : ℝ) (h : RowNum n s) (t : ℝ) (ht : |t| ≤ π) :
    ‖Phi n t - ((exp (-((s*t)^2/2)) : ℝ) : ℂ)‖ ≤
      h0 (s*t) + 1 / ((n:ℝ) + 2)^6 + 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * h1 (s * (|t| - π)) := by
  have hV : (s*t)^2 = V n * t^2 := by rw [mul_pow, h.s_sq]
  set p : ℝ := ((q (n+1) : ℕ) : ℝ) with hp
  have hp0 : 0 < p := by linarith [h.p_pos]
  have hs := h.s_pos
  have N1 : 0 ≤ 1 / ((n:ℝ) + 2)^6 := by positivity
  have N2 : 0 ≤ 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * h1 (s * (|t| - π)) := mul_nonneg (by positivity) (h1_nonneg _)
  rcases le_total (p * |t|) 1 with c1 | c1
  · -- inner
    have hb := Phi_inner n t c1
    rw [← hp, show V n * t^2/2 = (s*t)^2/2 by rw [hV]] at hb
    refine hb.trans ?_
    have e1 : V n * (p * |t|^3/6 + p^2 * t^4/32) ≤ 0.16/6 * |s*t|^3 + 0.0008 * |s*t|^4 := by
      rw [abs_mul, abs_of_pos hs, ← h.s_sq]
      have a4 : t^4 = |t|^4 := (Even.pow_abs (by decide) t).symm
      rw [a4]
      have a1 : s^2 * (p * |t|^3/6) ≤ s^2 * (0.16 * s * |t|^3/6) := by have := h.p_le; gcongr
      have a2 : s^2 * (p^2 * |t|^4/32) ≤ s^2 * ((0.16 * s)^2 * |t|^4/32) := by have := h.p_le; gcongr
      calc s^2 * (p * |t|^3/6 + p^2 * |t|^4/32) = s^2 * (p * |t|^3/6) + s^2 * (p^2 * |t|^4/32) := by ring
        _ ≤ s^2 * (0.16 * s * |t|^3/6) + s^2 * ((0.16 * s)^2 * |t|^4/32) := add_le_add a1 a2
        _ = _ := by ring
    have e2 : exp (0.459 * t^2 * (p^2/4)) * exp (-(0.459 * t^2 * V n)) ≤ exp (-(0.456 * (s*t)^2)) := by
      rw [← Real.exp_add, Real.exp_le_exp, hV]
      have a1 : p^2 ≤ (0.16 * s)^2 := by have := h.p_le; gcongr
      rw [mul_pow, h.s_sq] at a1
      have a2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg t)
      have a3 : 0 ≤ V n * t^2 := by rw [← hV]; positivity
      nlinarith
    have e3 : 0 ≤ 0.16/6 * |s*t|^3 + 0.0008 * |s*t|^4 := by positivity
    have : V n * (p * |t|^3/6 + p^2 * t^4/32) * exp (0.459 * t^2 * (p^2/4)) * exp (-(0.459 * t^2 * V n))
        ≤ (0.16/6 * |s*t|^3 + 0.0008 * |s*t|^4) * exp (-(0.456 * (s*t)^2)) := by
      rw [mul_assoc]
      exact mul_le_mul e1 e2 (by positivity) e3
    unfold h0
    have := exp_pos (-(0.04 * (s*t)^2))
    linarith
  · have far := far_sq h t c1
    have g1 := tail_gauss _ far
    have ng : ‖((exp (-((s*t)^2/2)) : ℝ) : ℂ)‖ = exp (-((s*t)^2/2)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    have tri := norm_sub_le (Phi n t) ((exp (-((s*t)^2/2)) : ℝ) : ℂ)
    rw [ng] at tri
    have h0ge : 2.2e-4 * exp (-(0.04 * (s*t)^2)) ≤ h0 (s*t) := by
      unfold h0
      have : 0 ≤ (0.16/6 * |s*t|^3 + 0.0008 * |s*t|^4) * exp (-(0.456 * (s*t)^2)) := by positivity
      linarith
    have ge0 := exp_pos (-(0.04 * (s*t)^2))
    rcases le_total (p * |t|) 2.6 with c2 | c2
    · have := Phi_le_of 0.2746 2.6 cos_le_far n t c2
      rw [show 0.2746 * t^2 * V n = 0.2746 * (s*t)^2 by rw [hV]; ring] at this
      have := this.trans (tail_far _ far)
      linarith
    · rcases le_total |t| (π - 2.6/p) with c3 | c3
      · have := hM n hn t ((div_le_iff₀ hp0).2 (by linarith)) c3
        have h5 : ‖Phi n t‖ ≤ 1 / ((n:ℝ) + 2)^6 := by
          rw [norm_Phi, div_le_iff₀ (mass_pos n)]; exact this.trans_eq (by ring)
        linarith
      · have hu : |(|t| - π)| = π - |t| := by rw [abs_of_nonpos (by linarith)]; ring
        have h26 : p * |(|t| - π)| ≤ 2.6 := by
          rw [hu]
          have : π - |t| ≤ 2.6/p := by linarith
          calc p * (π - |t|) ≤ p * (2.6/p) := by gcongr
            _ = 2.6 := by field_simp
        have hVu : (s * (|t| - π))^2 = V n * (|t| - π)^2 := by rw [mul_pow, h.s_sq]
        have key : ‖Phi n t‖ ≤ 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * h1 (s * (|t| - π)) := by
          rcases le_total (p * |(|t| - π)|) 1 with c4 | c4
          · refine (Phi_pi_of 0.459 1 (by norm_num) cos_le_one n (hF.F4 n hn) t c4).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold h1
            rw [show (0.459 - 0.02) * (|t| - π)^2 * V n = 0.439 * (s * (|t| - π))^2 by rw [hVu]; ring]
            have := exp_pos (-(0.04 * (s * (|t| - π))^2))
            linarith
          · refine (Phi_pi_of 0.2746 2.6 (by norm_num) cos_le_far n (hF.F4 n hn) t h26).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            unfold h1
            rw [show (0.2746 - 0.02) * (|t| - π)^2 * V n = 0.2546 * (s * (|t| - π))^2 by rw [hVu]; ring]
            have := tail_pi _ (far_sq h _ c4)
            have := exp_pos (-(0.439 * (s * (|t| - π))^2))
            linarith
        linarith

end A359.Llt
end

/-! ### llt/Gauss -/
section
/-! Gaussian moments on the line, and the three full-line main terms. -/

namespace A359.Llt
open Real MeasureTheory

theorem mom_int (k : ℕ) (c : ℝ) (hc : 0 < c) : Integrable fun x : ℝ => |x|^k * exp (-(c * x^2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hc (s := k) (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)).norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs, Real.abs_exp, neg_mul]

noncomputable def mom (k : ℕ) (c : ℝ) : ℝ := ∫ x : ℝ, |x|^k * exp (-(c * x^2))

theorem mom_eq (k : ℕ) (c : ℝ) (hc : 0 < c) : mom k c = c^(-((k:ℝ)+1)/2) * Gamma (((k:ℝ)+1)/2) := by
  unfold mom
  have h1 : ∫ x : ℝ, |x|^k * exp (-(c * x^2)) = 2 * ∫ x in Set.Ioi (0:ℝ), x^k * exp (-(c * x^2)) := by
    rw [← integral_comp_abs (f := fun x : ℝ => x^k * exp (-(c * x^2)))]
    simp only [sq_abs]
  have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := k) (b := c) two_pos
    (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith) hc
  have h3 : ∫ x in Set.Ioi (0:ℝ), x^k * exp (-(c * x^2)) = ∫ x in Set.Ioi (0:ℝ), x^(k:ℝ) * exp (-c * x^(2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_ofNat, neg_mul]
  rw [h1, h3, h2]; ring

theorem mom_zero (c : ℝ) : mom 0 c = √(π / c) := by
  unfold mom; rw [← integral_gaussian c]; simp

theorem mom_one (c : ℝ) (hc : 0 < c) : mom 1 c = 1 / c := by
  rw [mom_eq 1 c hc]
  norm_num [Real.rpow_neg_one]

theorem mom_add_two (k : ℕ) (c : ℝ) (hc : 0 < c) : mom (k+2) c = ((k:ℝ) + 1) / (2 * c) * mom k c := by
  rw [mom_eq _ c hc, mom_eq _ c hc]
  have e1 : (((k+2 : ℕ) : ℝ) + 1)/2 = ((k:ℝ)+1)/2 + 1 := by push_cast; ring
  have e2 : -(((k+2 : ℕ) : ℝ) + 1)/2 = -((k:ℝ)+1)/2 + (-1) := by push_cast; ring
  rw [e1, e2, Real.Gamma_add_one (by positivity), Real.rpow_add hc, Real.rpow_neg_one]
  field_simp

theorem mom_two (c : ℝ) (hc : 0 < c) : mom 2 c = 1 / (2*c) * √(π/c) := by
  rw [mom_add_two 0 c hc, mom_zero]; norm_num
theorem mom_three (c : ℝ) (hc : 0 < c) : mom 3 c = 1 / c^2 := by
  rw [mom_add_two 1 c hc, mom_one c hc]; field_simp; norm_num
theorem mom_four (c : ℝ) (hc : 0 < c) : mom 4 c = 3 / (4*c^2) * √(π/c) := by
  rw [mom_add_two 2 c hc, mom_two c hc]; field_simp; norm_num
theorem mom_five (c : ℝ) (hc : 0 < c) : mom 5 c = 2 / c^3 := by
  rw [mom_add_two 3 c hc, mom_three c hc]; field_simp; norm_num
theorem mom_six (c : ℝ) (hc : 0 < c) : mom 6 c = 15 / (8*c^3) * √(π/c) := by
  rw [mom_add_two 4 c hc, mom_four c hc]; field_simp; norm_num

/-! ### main terms, in the variable `t` with `s = σ` -/

/-- the Gaussian times the character -/
noncomputable def gc (s y t : ℝ) : ℂ := Complex.exp (-(s^2/2 : ℝ) * (t:ℂ)^2 + (-(Complex.I * y)) * t)

theorem gc_eq (s y t : ℝ) : gc s y t = ((exp (-((s*t)^2/2)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) := by
  unfold gc
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

theorem gc_int0 (s y : ℝ) (hs : 0 < s) : Integrable (gc s y) := by
  have h := integrable_cexp_quadratic (b := ((s^2/2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (-(Complex.I * y)) 0
  simp only [add_zero] at h
  exact h

theorem norm_gc (s y t : ℝ) : ‖gc s y t‖ = exp (-(s^2/2 * t^2)) := by
  rw [gc_eq, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  congr 1; ring

theorem gc_cont (s y : ℝ) : Continuous (gc s y) := by unfold gc; fun_prop

theorem gc_intk (k : ℕ) (s y : ℝ) (hs : 0 < s) : Integrable fun t : ℝ => (t:ℂ)^k * gc s y t := by
  have h := mom_int k (s^2/2) (by positivity)
  refine h.mono' (by have := gc_cont s y; exact (by fun_prop : Continuous fun t : ℝ => (t:ℂ)^k * gc s y t).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_gc, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem gc_deriv (s y t : ℝ) : HasDerivAt (gc s y) ((-(s^2 : ℝ) * (t:ℂ) - Complex.I * y) * gc s y t) t := by
  have h0 : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  have h1 : HasDerivAt (fun x : ℝ => (-(s^2/2 : ℝ) : ℂ) * (x:ℂ)^2 + (-(Complex.I * y)) * x)
      ((-(s^2/2 : ℝ) : ℂ) * (2 * t) + (-(Complex.I * y)) * 1) t := by
    refine HasDerivAt.add (HasDerivAt.const_mul _ ?_) (h0.const_mul _)
    have h3 := h0.pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one] at h3
    exact h3
  have h2 := h1.cexp
  have e : (-(s^2 : ℝ) * (t:ℂ) - Complex.I * y) * gc s y t
      = Complex.exp ((-(s^2/2 : ℝ) : ℂ) * (t:ℂ)^2 + (-(Complex.I * y)) * t) *
        ((-(s^2/2 : ℝ) : ℂ) * (2 * t) + (-(Complex.I * y)) * 1) := by
    unfold gc; push_cast; ring
  rw [e]
  exact h2

theorem gc_zero (s y : ℝ) (hs : 0 < s) :
    ∫ t, gc s y t = ((√(2*π) / s * exp (-((y/s)^2/2)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := ((s^2/2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) ((-y : ℝ) : ℂ)
  have e : ∀ t : ℝ, gc s y t = Complex.exp (Complex.I * ((-y : ℝ) : ℂ) * t) * Complex.exp (-((s^2/2 : ℝ) : ℂ) * (t:ℂ)^2) := by
    intro t; unfold gc; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [h]
  have e1 : (((π:ℝ):ℂ) / ((s^2/2 : ℝ) : ℂ)) ^ (1/2 : ℂ) = ((√(2*π) / s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show π / (s^2/2) = (2*π) / s^2 by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]
  rw [e1, Complex.ofReal_mul]
  congr 1
  rw [Complex.ofReal_exp]; congr 1
  push_cast
  have : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp; ring

theorem gc_two (s y : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, (t:ℂ)^2 * gc s y t = ((1/s^2 * (1 - (y/s)^2) * (√(2*π) / s * exp (-((y/s)^2/2))) : ℝ) : ℂ) := by
  have i0 := gc_int0 s y hs
  have i1 : Integrable fun t : ℝ => (t:ℂ) * gc s y t := by simpa using gc_intk 1 s y hs
  have i2 := gc_intk 2 s y hs
  have sc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have i12 : Integrable fun t : ℝ => (-(s^2 : ℝ) : ℂ) * ((t:ℂ)^2 * gc s y t) - Complex.I * y * ((t:ℂ) * gc s y t) :=
    (i2.const_mul _).sub (i1.const_mul _)
  have d0 : ∫ t : ℝ, (-(s^2 : ℝ) * ((t:ℂ) * gc s y t) - Complex.I * y * gc s y t) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := gc s y) (fun t => ?_) ?_ i0
    · convert! gc_deriv s y t using 1; ring
    · exact (i1.const_mul _).sub (i0.const_mul _)
  have d1 : ∫ t : ℝ, (gc s y t + (-(s^2 : ℝ) * ((t:ℂ)^2 * gc s y t) - Complex.I * y * ((t:ℂ) * gc s y t))) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t : ℝ => (t:ℂ) * gc s y t) (fun t => ?_) ?_ i1
    · have h0 : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
      convert! h0.mul (gc_deriv s y t) using 1; ring
    · exact i0.add i12
  rw [integral_sub (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul] at d0
  rw [integral_add i0 i12, integral_sub (i2.const_mul _) (i1.const_mul _),
    integral_const_mul, integral_const_mul] at d1
  have hz := gc_zero s y hs
  set J0 := ∫ t, gc s y t
  set J1 := ∫ t : ℝ, (t:ℂ) * gc s y t
  set J2 := ∫ t : ℝ, (t:ℂ)^2 * gc s y t
  have e1 : J1 = -(Complex.I * y) / s^2 * J0 := by
    push_cast at d0; field_simp; linear_combination (-1:ℂ) * d0
  have e2 : J2 = 1/s^2 * (1 - (y/s)^2) * J0 := by
    rw [e1] at d1; push_cast at d1
    have : (s:ℂ)^2 * J2 = J0 - Complex.I * y * (-(Complex.I * y) / s^2 * J0) := by linear_combination (-1:ℂ) * d1
    have h2 : J2 = (J0 - Complex.I * y * (-(Complex.I * y) / s^2 * J0)) / s^2 := by
      rw [← this]; field_simp
    rw [h2]
    field_simp
    linear_combination (y:ℂ)^2 * J0 * Complex.I_sq
  rw [e2, hz]; push_cast; ring

end A359.Llt
end

/-! ### llt/Fourier -/
section
/-! Fourier inversion for the coefficients `b n j`. -/

namespace A359.Llt
open Finset Real Polynomial MeasureTheory

theorem F_poly (n : ℕ) (t : ℝ) : F n t = ∑ l ∈ range ((B n).natDegree + 1),
    ((B n).coeff l : ℂ) * Complex.exp (Complex.I * t * l) := by
  have h : F n t = aeval (Complex.exp (Complex.I * t)) (B n) := by
    unfold F S B
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, aeval_X, ← Complex.exp_nat_mul]; congr 1; unfold q; ring
  rw [h, aeval_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [nsmul_eq_mul, ← Complex.exp_nat_mul]; congr 2; ring

theorem exp_orth (m : ℤ) : ∫ t in (-π)..π, Complex.exp (Complex.I * m * t) = if m = 0 then (2*π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : Complex.I * m ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (π:ℝ)) = Complex.exp (Complex.I * m * ((-π : ℝ))) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

theorem F_cont (n : ℕ) : Continuous (F n) := by unfold F S; fun_prop

theorem b_eq (n : ℕ) (j : ℤ) : (b n j : ℂ) = 1/(2*π) * ∫ t in (-π)..π, F n t * Complex.exp (-(Complex.I * j * t)) := by
  have pi0 : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ t : ℝ, F n t * Complex.exp (-(Complex.I * j * t)) = ∑ l ∈ range ((B n).natDegree + 1),
      ((B n).coeff l : ℂ) * Complex.exp (Complex.I * ((l - j : ℤ) : ℂ) * t) := by
    intro t
    rw [F_poly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum
    (fun l _ => (Continuous.intervalIntegrable (by fun_prop) _ _))]
  simp only [intervalIntegral.integral_const_mul, exp_orth]
  unfold b
  split_ifs with hj
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have : ∀ l : ℕ, ((l:ℤ) - (i:ℤ) = 0) ↔ l = i := by intro l; omega
    simp only [this, mul_ite, mul_zero, Int.toNat_natCast, Finset.sum_ite_eq', mem_range]
    split_ifs with h
    · push_cast; field_simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  · rw [Finset.sum_eq_zero]
    · simp
    · intro l _
      rw [if_neg (by omega), mul_zero]

end A359.Llt
end

/-! ### llt/Core -/
section
/-! From pointwise bounds to integrals, and the coefficients as integrals of `Phi`. -/

namespace A359.Llt
open Finset Real MeasureTheory

/-- the arcs near `±pi` fold into one full line -/
theorem pi_arc (f : ℝ → ℝ) (hf : Integrable f) (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x)
    (s : ℝ) (hs : 0 < s) : ∫ t in (-π)..π, f (s * (|t| - π)) ≤ (1/s) * ∫ x, f x := by
  have pi0 := Real.pi_pos
  have i1 : ∀ a b : ℝ, IntervalIntegrable (fun t => f (s * (|t| - π))) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : ∀ a b : ℝ, IntervalIntegrable (fun t => f (s * t)) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have l : ∫ t in (-π)..0, f (s * (|t| - π)) = ∫ t in (-π)..0, f (s * t) := by
    have := intervalIntegral.integral_comp_sub_left (a := -π) (b := 0) (fun v => f (s * v)) (-π)
    rw [show -π - 0 = -π by ring, show -π - -π = 0 by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [abs_of_nonpos ht.2]; congr 1; ring
  have r : ∫ t in (0:ℝ)..π, f (s * (|t| - π)) = ∫ t in (0:ℝ)..π, f (s * t) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun v => f (s * v)) π
    rw [show π - π = 0 by ring, show π - 0 = π by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [abs_of_nonneg ht.1]; rw [← he]; congr 1; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1 (-π) 0) (i1 0 π), l, r,
    intervalIntegral.integral_add_adjacent_intervals (i2 (-π) 0) (i2 0 π),
    intervalIntegral.integral_of_le (by linarith)]
  have hi : Integrable fun t => f (s * t) := hf.comp_mul_left' hs.ne'
  calc ∫ t in Set.Ioc (-π) π, f (s * t) ≤ ∫ t, f (s * t) :=
        setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => h0 _)
    _ = _ := by
        rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (by positivity), one_div]

theorem core (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (s y : ℝ) (hs : 0 < s) (w w0 : ℝ → ℝ) (hw : Continuous w)
    (hw0 : Integrable fun t => gc s y t * w0 t) (b0 f : ℝ → ℝ) (K : ℝ)
    (hb : Integrable b0) (hf : Integrable f) (hc : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (he : ∀ x, f (-x) = f x)
    (hin : ∀ t, |t| ≤ π →
      ‖Φ t * w t - ((exp (-((s*t)^2/2)) : ℝ) : ℂ) * w0 t‖ ≤ b0 (s*t) + (K + f (s * (|t| - π))))
    (hout : ∀ t, π < |t| → exp (-((s*t)^2/2)) * |w0 t| ≤ b0 (s*t)) :
    ‖(∫ t in (-π)..π, Φ t * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w t) - ∫ t, gc s y t * w0 t‖
      ≤ (1/s) * ((∫ x, b0 x) + ∫ x, f x) + 2 * π * K := by
  have pi0 := Real.pi_pos
  set I := Set.Ioc (-π) π with hI
  have mI : MeasurableSet I := measurableSet_Ioc
  have memI : ∀ t, t ∈ I → |t| ≤ π := fun t ht => abs_le.2 ⟨ht.1.le, ht.2⟩
  have nmemI : ∀ t, t ∉ I → π ≤ |t| := by
    intro t ht
    by_contra h
    push Not at h
    exact ht ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
  have c1 : Continuous fun t : ℝ => Φ t * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w t := by fun_prop
  have i1 : IntegrableOn (fun t : ℝ => Φ t * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w t) I :=
    (c1.integrableOn_Icc (a := -π) (b := π)).mono_set Set.Ioc_subset_Icc_self
  have c2 : Continuous fun t : ℝ => K + f (s * (|t| - π)) := by fun_prop
  have i2 : IntegrableOn (fun t : ℝ => K + f (s * (|t| - π))) I :=
    (c2.integrableOn_Icc (a := -π) (b := π)).mono_set Set.Ioc_subset_Icc_self
  have hbs : Integrable fun t => b0 (s * t) := hb.comp_mul_left' hs.ne'
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator mI, ← integral_sub (i1.integrable_indicator mI) hw0]
  have ne : ∀ᵐ t : ℝ, t ≠ -π := by simp [ae_iff, measure_singleton]
  have bound : ∀ᵐ t : ℝ, ‖I.indicator (fun t : ℝ => Φ t * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w t) t - gc s y t * w0 t‖
      ≤ b0 (s*t) + I.indicator (fun t : ℝ => K + f (s * (|t| - π))) t := by
    filter_upwards [ne] with t hne
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      refine le_trans (le_of_eq ?_) (hin t (memI t ht))
      rw [gc_eq, show Φ t * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w t
        - ((exp (-((s*t)^2/2)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * w0 t
        = Complex.exp (Complex.I * ((-(y*t) : ℝ) : ℂ)) * (Φ t * w t - ((exp (-((s*t)^2/2)) : ℝ) : ℂ) * w0 t) by ring,
        norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_sub, norm_neg, add_zero, norm_mul, gc_eq, norm_mul,
        Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_eq_abs]
      refine hout t (lt_of_le_of_ne (nmemI t ht) fun h => ?_)
      rcases (abs_eq pi0.le).1 h.symm with h' | h'
      · exact ht (by rw [h']; exact ⟨by linarith, le_refl _⟩)
      · exact hne h'
  refine (norm_integral_le_of_norm_le (hbs.add (i2.integrable_indicator mI)) bound).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hbs (i2.integrable_indicator mI), integral_indicator mI, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (by positivity : 0 < s⁻¹), intervalIntegral.integral_const, smul_eq_mul]
  have := pi_arc f hf hc hf0 he s hs
  rw [mul_add, ← one_div]
  linarith

/-! ### coefficients as integrals -/

theorem Phi_cont (n : ℕ) : Continuous (Phi n) := by
  have h : Phi n = fun t => F n t * Complex.exp (Complex.I * ((-(mu n * t) : ℝ) : ℂ)) / mass n := funext fun t => Phi_eq n t
  rw [h]
  have := F_cont n
  fun_prop

/-- the kernel of the inversion integral -/
noncomputable def ker (n : ℕ) (x t : ℝ) : ℂ := Phi n t * Complex.exp (Complex.I * ((-((x - mu n)*t) : ℝ) : ℂ))

theorem ker_cont (n : ℕ) (x : ℝ) : Continuous (ker n x) := by
  have := Phi_cont n
  unfold ker; fun_prop

theorem a_eq (n : ℕ) (s : ℝ) (hs : 0 < s) (hsV : s^2 = V n) (j : ℤ) :
    (a n j : ℂ) = ((s / √(2*π) : ℝ) : ℂ) * ∫ t in (-π)..π, ker n j t := by
  have e : ∀ t : ℝ, F n t * Complex.exp (-(Complex.I * j * t)) = (mass n : ℂ) * ker n j t := by
    intro t
    have hm : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos n).ne'
    unfold ker
    rw [Phi_eq, div_mul_eq_mul_div, mul_div_cancel₀ _ hm, mul_assoc (F n t), ← Complex.exp_add]
    congr 2; push_cast; ring
  have hq : √(2 * π * V n) = √(2*π) * s := by rw [← hsV, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have h2 : ((√(2*π) : ℝ) : ℂ) * ((√(2*π) : ℝ) : ℂ) = 2 * π := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have h3 : ((√(2*π) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0 < 2*π)).ne'
  have hm : (mass n : ℂ) ≠ 0 := by exact_mod_cast (mass_pos n).ne'
  unfold a
  rw [hq]
  push_cast
  rw [b_eq]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, ← h2]
  field_simp

end A359.Llt
end

/-! ### llt/Weighted -/
section
/-! The error of a weighted inversion integral in terms of Gaussian moments. -/

namespace A359.Llt
open Finset Real MeasureTheory

noncomputable def I0 (k : ℕ) : ℝ := 0.16/6 * mom (k+3) 0.456 + 0.0008 * mom (k+4) 0.456 + 2.2e-4 * mom k 0.04
noncomputable def I1 (k : ℕ) : ℝ := mom k 0.439 + 2.5e-4 * mom k 0.04

theorem int_h0 (k : ℕ) : Integrable (fun x => |x|^k * h0 x) ∧ ∫ x, |x|^k * h0 x = I0 k := by
  have i1 := (mom_int (k+3) 0.456 (by norm_num)).const_mul (0.16/6)
  have i2 := (mom_int (k+4) 0.456 (by norm_num)).const_mul 0.0008
  have i3 := (mom_int k 0.04 (by norm_num)).const_mul 2.2e-4
  have e : (fun x => |x|^k * h0 x) = fun x => 0.16/6 * (|x|^(k+3) * exp (-(0.456 * x^2)))
      + 0.0008 * (|x|^(k+4) * exp (-(0.456 * x^2))) + 2.2e-4 * (|x|^k * exp (-(0.04 * x^2))) := by
    funext x; unfold h0; ring
  rw [e]
  have i12 : Integrable fun x : ℝ => 0.16/6 * (|x|^(k+3) * exp (-(0.456 * x^2)))
      + 0.0008 * (|x|^(k+4) * exp (-(0.456 * x^2))) := i1.add i2
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

theorem int_h1 (k : ℕ) : Integrable (fun x => |x|^k * h1 x) ∧ ∫ x, |x|^k * h1 x = I1 k := by
  have i1 := mom_int k 0.439 (by norm_num)
  have i3 := (mom_int k 0.04 (by norm_num)).const_mul 2.5e-4
  have e : (fun x => |x|^k * h1 x) = fun x => |x|^k * exp (-(0.439 * x^2)) + 2.5e-4 * (|x|^k * exp (-(0.04 * x^2))) := by
    funext x; unfold h1; ring
  rw [e]
  refine ⟨i1.add i3, ?_⟩
  rw [integral_add i1 i3, integral_const_mul]
  rfl

theorem weighted (hF : Facts) (hM : Minor) (n : ℕ) (hn : n0 ≤ n) (s : ℝ) (h : RowNum n s) (x : ℝ)
    (w w0 : ℝ → ℝ) (hw : Continuous w) (hw0 : Integrable fun t => gc s (x - mu n) t * w0 t)
    (A A' D M : ℝ) (k k' : ℕ) (_hA : 0 ≤ A) (hA' : 0 ≤ A') (hD : 0 ≤ D) (_hM0 : 0 ≤ M)
    (W1 : ∀ t, |w t| ≤ A * |s*t|^k) (W2 : ∀ t, |w t| ≤ M) (W3 : ∀ t, |w t| ≤ A' * |s * (|t| - π)|^k')
    (W4 : ∀ t, |w t - w0 t| ≤ D * |s*t|^4) (W5 : ∀ t, |w0 t| ≤ A * |s*t|^k) :
    ‖((s / √(2*π) : ℝ) : ℂ) * (∫ t in (-π)..π, ker n x t * w t) - ((s / √(2*π) : ℝ) : ℂ) * ∫ t, gc s (x - mu n) t * w0 t‖
      ≤ (A * I0 k + D * mom 4 (1/2) + 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * A' * I1 k') / √(2*π)
        + s / √(2*π) * (2 * π * (M * (1 / ((n:ℝ) + 2)^6))) := by
  have hs := h.s_pos
  set ρ : ℝ := 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) with hρ
  have ρ0 : 0 ≤ ρ := by positivity
  obtain ⟨j1, j1e⟩ := int_h0 k
  obtain ⟨j2, j2e⟩ := int_h1 k'
  have j3 := mom_int 4 (1/2) (by norm_num)
  have hin : ∀ t, |t| ≤ π → ‖Phi n t * w t - ((exp (-((s*t)^2/2)) : ℝ) : ℂ) * w0 t‖
      ≤ (A * (|s*t|^k * h0 (s*t)) + D * (|s*t|^4 * exp (-(1/2 * (s*t)^2))))
        + (M * (1 / ((n:ℝ) + 2)^6) + ρ * A' * (|s * (|t| - π)|^k' * h1 (s * (|t| - π)))) := by
    intro t ht
    have rb := row_bound hF hM n hn s h t ht
    set g : ℝ := exp (-((s*t)^2/2)) with hg
    have g0 : 0 < g := exp_pos _
    have e1 : Phi n t * w t - (g:ℂ) * w0 t = (Phi n t - g) * w t + g * ((w t - w0 t : ℝ) : ℂ) := by push_cast; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg g0.le,
      Real.norm_eq_abs, Real.norm_eq_abs, show exp (-(1/2 * (s*t)^2)) = g by rw [hg]; congr 1; ring]
    have a0 := abs_nonneg (w t)
    have b1 : |w t| * h0 (s*t) ≤ A * |s*t|^k * h0 (s*t) := mul_le_mul_of_nonneg_right (W1 t) (h0_nonneg _)
    have b2 : |w t| * (1 / ((n:ℝ) + 2)^6) ≤ M * (1 / ((n:ℝ) + 2)^6) := mul_le_mul_of_nonneg_right (W2 t) (by positivity)
    have b3 : |w t| * (ρ * h1 (s * (|t| - π))) ≤ A' * |s * (|t| - π)|^k' * (ρ * h1 (s * (|t| - π))) :=
      mul_le_mul_of_nonneg_right (W3 t) (mul_nonneg ρ0 (h1_nonneg _))
    have b4 : g * |w t - w0 t| ≤ g * (D * |s*t|^4) := mul_le_mul_of_nonneg_left (W4 t) g0.le
    have b5 := mul_le_mul_of_nonneg_right rb a0
    nlinarith
  have hout : ∀ t, π < |t| → exp (-((s*t)^2/2)) * |w0 t|
      ≤ A * (|s*t|^k * h0 (s*t)) + D * (|s*t|^4 * exp (-(1/2 * (s*t)^2))) := by
    intro t ht
    have far := far_sq h t (by
      have := h.p_pos; have := Real.pi_gt_three
      nlinarith)
    have g1 := tail_gauss _ far
    have h0ge : 1.1e-4 * exp (-(0.04 * (s*t)^2)) ≤ h0 (s*t) := by
      unfold h0
      have : 0 ≤ (0.16/6 * |s*t|^3 + 0.0008 * |s*t|^4) * exp (-(0.456 * (s*t)^2)) := by positivity
      have := exp_pos (-(0.04 * (s*t)^2))
      linarith
    have b1 : exp (-((s*t)^2/2)) * |w0 t| ≤ h0 (s*t) * (A * |s*t|^k) :=
      mul_le_mul (g1.trans h0ge) (W5 t) (abs_nonneg _) (h0_nonneg _)
    have b2 : 0 ≤ D * (|s*t|^4 * exp (-(1/2 * (s*t)^2))) := by positivity
    linarith
  have c1 : Continuous h1 := by unfold h1; fun_prop
  have main := core (Phi n) (Phi_cont n) s (x - mu n) hs w w0 hw hw0
    (fun x => A * (|x|^k * h0 x) + D * (|x|^4 * exp (-(1/2 * x^2)))) (fun y => ρ * A' * (|y|^k' * h1 y))
    (M * (1 / ((n:ℝ) + 2)^6)) ((j1.const_mul A).add (j3.const_mul D)) (j2.const_mul _) (by fun_prop)
    (fun y => mul_nonneg (mul_nonneg ρ0 hA') (mul_nonneg (by positivity) (h1_nonneg _)))
    (fun y => by simp only [abs_neg, h1, neg_sq]) hin hout
  rw [integral_add (j1.const_mul A) (j3.const_mul D), integral_const_mul, integral_const_mul, integral_const_mul, j1e, j2e] at main
  have e2 : ∫ x : ℝ, |x|^4 * exp (-(1/2 * x^2)) = mom 4 (1/2) := rfl
  rw [e2] at main
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  calc s / √(2*π) * _ ≤ s / √(2*π) * _ := mul_le_mul_of_nonneg_left main (by positivity)
    _ = _ := by field_simp

/-! ### numbers -/

theorem inv_sqrt_le : 1 / √(2*π) ≤ 0.39895 := by
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hq]
  have h1 : (1/0.39895 : ℝ) ≤ √(2*π) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := Real.pi_gt_d4
    norm_num; linarith
  calc (1:ℝ) = 0.39895 * (1/0.39895) := by norm_num
    _ ≤ _ := by gcongr

theorem sqrt_le_num : √(2*π) ≤ 2.5067 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have := Real.pi_lt_d4
  norm_num; linarith

theorem root (c u : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (h : 1 / (2*c) ≤ u^2) : √(π/c) / √(2*π) ≤ u := by
  rw [← Real.sqrt_div (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨hu, ?_⟩
  have pi0 := Real.pi_pos
  calc π / c / (2*π) = 1 / (2*c) := by field_simp
    _ ≤ _ := h

theorem even_num (c u r : ℝ) (hc : 0 < c) (hu : 0 ≤ u) (h : 1 / (2*c) ≤ u^2) (hr : 0 ≤ r) :
    r * √(π/c) / √(2*π) ≤ r * u := by
  rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (root c u hc hu h) hr

theorem odd_num (r : ℝ) (hr : 0 ≤ r) : r / √(2*π) ≤ r * 0.39895 := by
  rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left inv_sqrt_le hr

theorem I0_zero : I0 0 / √(2*π) ≤ 0.056 := by
  unfold I0
  rw [show 0 + 3 = 3 from rfl, show 0 + 4 = 4 from rfl, mom_three _ (by norm_num), mom_four _ (by norm_num), mom_zero]
  have a1 := odd_num (0.16/6 * (1 / 0.456^2)) (by norm_num)
  have a2 := even_num 0.456 1.0472 (0.0008 * (3 / (4 * 0.456^2))) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := even_num 0.04 3.5356 2.2e-4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [add_div, add_div, ← mul_assoc (0.0008:ℝ)]
  refine (add_le_add (add_le_add a1 a2) a3).trans ?_
  norm_num

theorem I0_two : I0 2 / √(2*π) ≤ 0.2512 := by
  unfold I0
  rw [show 2 + 3 = 5 from rfl, show 2 + 4 = 6 from rfl, mom_five _ (by norm_num), mom_six _ (by norm_num), mom_two _ (by norm_num)]
  have a1 := odd_num (0.16/6 * (2 / 0.456^3)) (by norm_num)
  have a2 := even_num 0.456 1.0472 (0.0008 * (15 / (8 * 0.456^3))) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := even_num 0.04 3.5356 (2.2e-4 * (1 / (2 * 0.04))) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [add_div, add_div, ← mul_assoc (0.0008:ℝ), ← mul_assoc (2.2e-4:ℝ)]
  refine (add_le_add (add_le_add a1 a2) a3).trans ?_
  norm_num

theorem I1_zero : I1 0 / √(2*π) ≤ 1.1 := by
  unfold I1
  rw [mom_zero, mom_zero]
  have a1 := even_num 0.439 1.0673 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := even_num 0.04 3.5356 2.5e-4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_mul] at a1
  rw [add_div]
  refine (add_le_add a1 a3).trans ?_
  norm_num

theorem I1_one : I1 1 / √(2*π) ≤ 0.9113 := by
  unfold I1
  rw [mom_one _ (by norm_num), mom_one _ (by norm_num)]
  refine (odd_num _ (by norm_num)).trans ?_
  norm_num

theorem I1_two : I1 2 / √(2*π) ≤ 1.3 := by
  unfold I1
  rw [mom_two _ (by norm_num), mom_two _ (by norm_num)]
  have a1 := even_num 0.439 1.0673 (1 / (2 * 0.439)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := even_num 0.04 3.5356 (2.5e-4 * (1 / (2 * 0.04))) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [add_div, ← mul_assoc (2.5e-4:ℝ)]
  refine (add_le_add a1 a3).trans ?_
  norm_num

theorem mom_four_half : mom 4 (1/2) / √(2*π) ≤ 3 := by
  rw [mom_four _ (by norm_num)]
  refine (even_num (1/2) 1 (3 / (4 * (1/2)^2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num

end A359.Llt
end

/-! ### llt/Main -/
section
/-! U1, U2, U3 and the local limit theorem. -/

namespace A359.Llt
open Finset Real MeasureTheory

theorem ker_shift (n : ℕ) (x d t : ℝ) : ker n (x - d) t = ker n x t * Complex.exp (Complex.I * ((d*t : ℝ) : ℂ)) := by
  unfold ker
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem two_cos (θ : ℝ) : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = ((2 * cos θ : ℝ) : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

theorem ker_ii (n : ℕ) (x : ℝ) : IntervalIntegrable (ker n x) volume (-π) π := (ker_cont n x).intervalIntegrable _ _

theorem abs_sin_fold (t : ℝ) : |sin t| ≤ |(|t| - π)| := by
  have h : |sin t| = |sin (|t| - π)| := by
    rw [Real.sin_sub_pi, abs_neg]
    rcases abs_choice t with h | h <;> rw [h]
    rw [Real.sin_neg, abs_neg]
  rw [h]; exact Real.abs_sin_le_abs

theorem mass_num {N : ℝ} (hN : 1500 ≤ N) {s : ℝ} (hs : 0 < s) (h : s ≤ 0.0375 * N^2) :
    s / √(2*π) * (2 * π * (1 * (1 / N^6))) ≤ 0.001 ∧ s / √(2*π) * (2 * π * (4 * s^2 * (1 / N^6))) ≤ 0.001 := by
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  have N0 : 0 < N := by linarith
  have h1 : 2 * π / √(2*π) ≤ 2.5067 := by
    rw [Real.div_sqrt]; exact sqrt_le_num
  have h2 : 0 ≤ 2 * π / √(2*π) := by positivity
  have s3 : s^3 ≤ (0.0375 * N^2)^3 := pow_le_pow_left₀ hs.le h 3
  have e3 : s^3 / N^6 ≤ 0.0375^3 := by
    rw [div_le_iff₀ (by positivity)]; exact s3.trans_eq (by ring)
  have e1 : s / N^6 ≤ 0.0001 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1500:ℝ)^4 ≤ N^4 := pow_le_pow_left₀ (by norm_num) hN 4
    have h4 : (0:ℝ) < N^2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right this h4.le, show N^6 = N^4 * N^2 by ring]
  constructor
  · calc _ = 2 * π / √(2*π) * (s / N^6) := by field_simp
      _ ≤ 2.5067 * 0.0001 := by gcongr
      _ ≤ _ := by norm_num
  · calc _ = 4 * (2 * π / √(2*π) * (s^3 / N^6)) := by field_simp
      _ ≤ 4 * (2.5067 * 0.0375^3) := by gcongr
      _ ≤ _ := by norm_num

theorem rho_num {N : ℝ} (hN : 1500 ≤ N) : 2 / (N * (N - 1)) ≤ 1e-6 ∧ 2 / (N * (N - 1)) * (0.0375 * N^2) ≤ 0.0751 := by
  have h1 : 0 < N * (N - 1) := by nlinarith
  constructor
  · rw [div_le_iff₀ h1]; nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ h1]; nlinarith

theorem far_scale {n : ℕ} {s : ℝ} (h : RowNum n s) : 1000000 ≤ s^2 := by
  have h1 := h.p_pos
  have h2 := h.p_le
  nlinarith

section
variable {n : ℕ} {s : ℝ}

theorem u1 (hF : Facts) (hM : Minor) (hn : n0 ≤ n) (h : RowNum n s) (j : ℤ) :
    |a n j - exp (-(((j:ℝ) - mu n)/s)^2/2)| ≤ 0.07 := by
  have hs := h.s_pos
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  have N1 : (n:ℝ) + 1 = ((n:ℝ) + 2) - 1 := by ring
  have key := weighted hF hM n hn s h j (fun _ => 1) (fun _ => 1) continuous_const
    (by simpa using gc_int0 s (j - mu n) hs) 1 1 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp) (by simp) (by simp)
  simp only [Complex.ofReal_one, mul_one] at key
  rw [← a_eq n s hs h.s_sq j, gc_zero _ _ hs, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at key
  have e : s / √(2*π) * (√(2*π) / s * exp (-((((j:ℝ) - mu n)/s)^2/2))) = exp (-(((j:ℝ) - mu n)/s)^2/2) := by
    rw [← mul_assoc, show s / √(2*π) * (√(2*π) / s) = 1 by field_simp, one_mul, neg_div]
  rw [e] at key
  refine key.trans ?_
  have m1 := (mass_num h.big hs h.s_le).1
  have r1 := (rho_num h.big).1
  rw [← N1] at r1
  have b1 := I0_zero
  have b2 := I1_zero
  have b2' : 0 ≤ I1 0 / √(2*π) := by
    have : 0 ≤ I1 0 := by unfold I1; rw [mom_zero, mom_zero]; positivity
    positivity
  have r0 : 0 ≤ 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) := by positivity
  have b3 := mul_le_mul r1 b2 b2' (by norm_num)
  calc _ = I0 0 / √(2*π) + 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * (I1 0 / √(2*π))
        + s / √(2*π) * (2 * π * (1 * (1 / ((n:ℝ) + 2)^6))) := by ring
    _ ≤ 0.056 + 1e-6 * 1.1 + 0.001 := by linarith
    _ ≤ _ := by norm_num

theorem w2_eq (t : ℝ) : 2 * cos (2*t) - 2 = -(4 * sin t^2) := by
  have := Real.cos_sq_add_sin_sq t
  rw [Real.cos_two_mul]; linarith

theorem sin_sq_lower (t : ℝ) : t^2 - sin t^2 ≤ |t|^4/3 := by
  have h1 := Real.abs_sub_sin_le t
  have h2 : |t + sin t| ≤ 2 * |t| := (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := t)])
  calc t^2 - sin t^2 ≤ |t^2 - sin t^2| := le_abs_self _
    _ = |t - sin t| * |t + sin t| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (|t|^3/6) * (2 * |t|) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem gc_two_w (y c : ℝ) (hs : 0 < s) : (Integrable fun t => gc s y t * ((c * s^2 * t^2 : ℝ) : ℂ)) ∧
    ((s / √(2*π) : ℝ) : ℂ) * ∫ t, gc s y t * ((c * s^2 * t^2 : ℝ) : ℂ)
      = ((c * (1 - (y/s)^2) * exp (-(y/s)^2/2) : ℝ) : ℂ) := by
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  have e : (fun t : ℝ => gc s y t * ((c * s^2 * t^2 : ℝ) : ℂ)) = fun t : ℝ => ((c * s^2 : ℝ) : ℂ) * ((t:ℂ)^2 * gc s y t) := by
    funext t; push_cast; ring
  rw [e]
  refine ⟨(gc_intk 2 s y hs).const_mul _, ?_⟩
  rw [integral_const_mul, gc_two s y hs, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [neg_div]
  field_simp

theorem u2 (hF : Facts) (hM : Minor) (hn : n0 ≤ n) (h : RowNum n s) (j : ℤ) :
    |V n * (a n j + a n (j+4) - 2 * a n (j+2)) +
      4 * (1 - ((((j:ℝ)+2) - mu n)/s)^2) * exp (-((((j:ℝ)+2) - mu n)/s)^2/2)| ≤ 1.1 := by
  have hs := h.s_pos
  have s2 : 0 < s^2 := by positivity
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  have N1 : (n:ℝ) + 1 = ((n:ℝ) + 2) - 1 := by ring
  set x : ℝ := (j:ℝ) + 2 with hx
  obtain ⟨gi, ge⟩ := gc_two_w (s := s) (x - mu n) (-4) hs
  have key := weighted hF hM n hn s h x (fun t => s^2 * (2 * cos (2*t) - 2)) (fun t => -4 * s^2 * t^2) (by fun_prop)
    gi 4 4 (4/(3*s^2)) (4*s^2) 2 2 (by norm_num) (by norm_num) (by positivity) (by positivity)
    (fun t => by
      rw [w2_eq, abs_mul, abs_neg, abs_of_pos s2, abs_of_nonneg (by positivity), sq_abs, mul_pow]
      have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_sq (x := t)) s2.le
      linarith)
    (fun t => by
      rw [w2_eq, abs_mul, abs_neg, abs_of_pos s2, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one t) s2.le
      linarith)
    (fun t => by
      rw [w2_eq, abs_mul, abs_neg, abs_of_pos s2, abs_of_nonneg (by positivity), sq_abs, mul_pow]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_fold t) 2
      rw [sq_abs, sq_abs] at h1
      have := mul_le_mul_of_nonneg_left h1 s2.le
      linarith)
    (fun t => by
      have h1 := sin_sq_lower t
      have h2 := Real.sin_sq_le_sq (x := t)
      rw [w2_eq, show s^2 * -(4 * sin t^2) - -4 * s^2 * t^2 = 4 * s^2 * (t^2 - sin t^2) by ring,
        abs_of_nonneg (mul_nonneg (by positivity) (by linarith)), abs_mul, abs_of_pos hs]
      calc 4 * s^2 * (t^2 - sin t^2) ≤ 4 * s^2 * (|t|^4/3) := by gcongr
        _ = _ := by field_simp)
    (fun t => by
      rw [show -4 * s^2 * t^2 = -(4 * (s*t)^2) by ring, abs_neg, abs_of_nonneg (by positivity), sq_abs])
  rw [ge] at key
  have comb : ((V n * (a n j + a n (j+4) - 2 * a n (j+2)) : ℝ) : ℂ)
      = ((s / √(2*π) : ℝ) : ℂ) * ∫ t in (-π)..π, ker n x t * ((s^2 * (2 * cos (2*t) - 2) : ℝ) : ℂ) := by
    have e : ∀ t : ℝ, ker n x t * ((s^2 * (2 * cos (2*t) - 2) : ℝ) : ℂ)
        = ((s^2 : ℝ) : ℂ) * (ker n j t + ker n ((j+4 : ℤ) : ℝ) t - 2 * ker n ((j+2 : ℤ) : ℝ) t) := by
      intro t
      rw [show (j:ℝ) = x - 2 by rw [hx]; ring, show ((j+4 : ℤ) : ℝ) = x - (-2) by rw [hx]; push_cast; ring,
        show ((j+2 : ℤ) : ℝ) = x by rw [hx]; push_cast; ring, ker_shift, ker_shift]
      have := two_cos (2*t)
      rw [show ((-2 : ℝ) * t) = -(2*t) by ring]
      push_cast at this ⊢
      linear_combination (-(s:ℂ)^2 * ker n x t) * this
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((ker_ii n _).add (ker_ii n _)) ((ker_ii n _).const_mul _),
      intervalIntegral.integral_add (ker_ii n _) (ker_ii n _), intervalIntegral.integral_const_mul, ← h.s_sq]
    push_cast
    have a1 := a_eq n s hs h.s_sq j
    have a2 := a_eq n s hs h.s_sq (j+4)
    have a3 := a_eq n s hs h.s_sq (j+2)
    push_cast at a1 a2 a3
    rw [a1, a2, a3]; ring
  rw [← comb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show V n * (a n j + a n (j+4) - 2 * a n (j+2)) - -4 * (1 - ((x - mu n)/s)^2) * exp (-((x - mu n)/s)^2/2)
      = V n * (a n j + a n (j+4) - 2 * a n (j+2)) + 4 * (1 - ((x - mu n)/s)^2) * exp (-((x - mu n)/s)^2/2) by ring] at key
  refine key.trans ?_
  have m1 := (mass_num h.big hs h.s_le).2
  have r1 := (rho_num h.big).1
  rw [← N1] at r1
  have b1 := I0_two
  have b2 := I1_two
  have b2' : 0 ≤ I1 2 / √(2*π) := by
    have : 0 ≤ I1 2 := by unfold I1; rw [mom_two _ (by norm_num), mom_two _ (by norm_num)]; positivity
    positivity
  have b3 := mul_le_mul r1 b2 b2' (by norm_num)
  have big := far_scale h
  have b4 : 4/(3*s^2) * (mom 4 (1/2) / √(2*π)) ≤ 1e-4 * 3 := by
    refine mul_le_mul ?_ mom_four_half (by rw [mom_four _ (by norm_num)]; positivity) (by norm_num)
    rw [div_le_iff₀ (by positivity)]; linarith
  calc _ = 4 * (I0 2 / √(2*π)) + 4/(3*s^2) * (mom 4 (1/2) / √(2*π))
        + 4 * (2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * (I1 2 / √(2*π)))
        + s / √(2*π) * (2 * π * (4 * s^2 * (1 / ((n:ℝ) + 2)^6))) := by ring
    _ ≤ 4 * 0.2512 + 1e-4 * 3 + 4 * (1e-6 * 1.3) + 0.001 := by linarith
    _ ≤ _ := by norm_num

theorem w3_eq (t : ℝ) : 2 * cos (t/2) - 2 * cos (3/2*t) = 4 * (sin t * sin (t/2)) := by
  rw [show 3/2*t = t + t/2 by ring, show cos (t/2) = cos (t - t/2) by congr 1; ring, Real.cos_add, Real.cos_sub]; ring

theorem w3_taylor (t : ℝ) : |sin t * sin (t/2) - t^2/2| ≤ 5/48 * |t|^4 := by
  have h1 := Real.abs_sub_sin_le t
  have h2 := Real.abs_sub_sin_le (t/2)
  have h3 := Real.abs_sin_le_abs (x := t)
  have e2 : |t/2| = |t|/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [e2] at h2
  calc |sin t * sin (t/2) - t^2/2| = |-(sin t * (t/2 - sin (t/2))) + -((t/2) * (t - sin t))| := by congr 1; ring
    _ ≤ |sin t| * |t/2 - sin (t/2)| + |t/2| * |t - sin t| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg, abs_mul, abs_mul]
    _ ≤ |t| * ((|t|/2)^3/6) + (|t|/2) * (|t|^3/6) := by rw [e2]; gcongr
    _ = _ := by ring

theorem u3 (hF : Facts) (hM : Minor) (hn : n0 ≤ n) (h : RowNum n s) (j : ℤ) :
    |V n * (a n (j+1) + a n (j+2) - a n j - a n (j+3)) -
      2 * (1 - ((((j:ℝ)+1.5) - mu n)/s)^2) * exp (-((((j:ℝ)+1.5) - mu n)/s)^2/2)| ≤ 1 := by
  have hs := h.s_pos
  have s2 : 0 < s^2 := by positivity
  have hq : 0 < √(2*π) := Real.sqrt_pos.2 (by positivity)
  have N1 : (n:ℝ) + 1 = ((n:ℝ) + 2) - 1 := by ring
  set x : ℝ := (j:ℝ) + 1.5 with hx
  obtain ⟨gi, ge⟩ := gc_two_w (s := s) (x - mu n) 2 hs
  have absw : ∀ t : ℝ, |s^2 * (2 * cos (t/2) - 2 * cos (3/2*t))| = 4 * s^2 * (|sin t| * |sin (t/2)|) := by
    intro t; rw [w3_eq, abs_mul, abs_mul, abs_mul, abs_of_pos s2, abs_of_pos (by norm_num : (0:ℝ) < 4)]; ring
  have key := weighted hF hM n hn s h x (fun t => s^2 * (2 * cos (t/2) - 2 * cos (3/2*t))) (fun t => 2 * s^2 * t^2)
    (by fun_prop) gi 2 (4*s) (5/(12*s^2)) (4*s^2) 2 1 (by norm_num) (by positivity) (by positivity) (by positivity)
    (fun t => by
      rw [absw, sq_abs, mul_pow]
      have h1 : |sin t| * |sin (t/2)| ≤ |t| * |t/2| :=
        mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
      have e2 : |t| * |t/2| = t^2/2 := by rw [← abs_mul, abs_of_nonneg (by nlinarith [sq_nonneg t])]; ring
      rw [e2] at h1
      have := mul_le_mul_of_nonneg_left h1 s2.le
      linarith)
    (fun t => by
      rw [absw]
      have h1 : |sin t| * |sin (t/2)| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      have := mul_le_mul_of_nonneg_left h1 s2.le
      linarith)
    (fun t => by
      rw [absw, pow_one, abs_mul, abs_of_pos hs]
      have h1 : |sin t| * |sin (t/2)| ≤ |(|t| - π)| * 1 :=
        mul_le_mul (abs_sin_fold t) (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left h1 s2.le
      linarith)
    (fun t => by
      rw [w3_eq, show s^2 * (4 * (sin t * sin (t/2))) - 2 * s^2 * t^2 = 4 * s^2 * (sin t * sin (t/2) - t^2/2) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 4 * s^2), abs_mul, abs_of_pos hs]
      calc 4 * s^2 * |sin t * sin (t/2) - t^2/2| ≤ 4 * s^2 * (5/48 * |t|^4) := by
            have := w3_taylor t; gcongr
        _ = _ := by field_simp; ring)
    (fun t => by
      rw [show 2 * s^2 * t^2 = 2 * (s*t)^2 by ring, abs_of_nonneg (by positivity), sq_abs])
  rw [ge] at key
  have comb : ((V n * (a n (j+1) + a n (j+2) - a n j - a n (j+3)) : ℝ) : ℂ)
      = ((s / √(2*π) : ℝ) : ℂ) * ∫ t in (-π)..π, ker n x t * ((s^2 * (2 * cos (t/2) - 2 * cos (3/2*t)) : ℝ) : ℂ) := by
    have e : ∀ t : ℝ, ker n x t * ((s^2 * (2 * cos (t/2) - 2 * cos (3/2*t)) : ℝ) : ℂ)
        = ((s^2 : ℝ) : ℂ) * (ker n ((j+1 : ℤ) : ℝ) t + ker n ((j+2 : ℤ) : ℝ) t - (ker n j t + ker n ((j+3 : ℤ) : ℝ) t)) := by
      intro t
      rw [show (j:ℝ) = x - 3/2 by rw [hx]; ring, show ((j+1 : ℤ) : ℝ) = x - 1/2 by rw [hx]; push_cast; ring,
        show ((j+2 : ℤ) : ℝ) = x - (-(1/2)) by rw [hx]; push_cast; ring,
        show ((j+3 : ℤ) : ℝ) = x - (-(3/2)) by rw [hx]; push_cast; ring, ker_shift, ker_shift, ker_shift, ker_shift]
      have h1 := two_cos (t/2)
      have h3 := two_cos (3/2*t)
      rw [show (1/2 : ℝ) * t = t/2 by ring, show (-(1/2) : ℝ) * t = -(t/2) by ring, show (-(3/2) : ℝ) * t = -(3/2*t) by ring]
      push_cast at h1 h3 ⊢
      linear_combination (-(s:ℂ)^2 * ker n x t) * h1 + ((s:ℂ)^2 * ker n x t) * h3
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((ker_ii n _).add (ker_ii n _)) ((ker_ii n _).add (ker_ii n _)),
      intervalIntegral.integral_add (ker_ii n _) (ker_ii n _), intervalIntegral.integral_add (ker_ii n _) (ker_ii n _), ← h.s_sq]
    push_cast
    have a1 := a_eq n s hs h.s_sq j
    have a2 := a_eq n s hs h.s_sq (j+1)
    have a3 := a_eq n s hs h.s_sq (j+2)
    have a4 := a_eq n s hs h.s_sq (j+3)
    push_cast at a1 a2 a3 a4
    rw [a1, a2, a3, a4]; ring
  rw [← comb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  refine key.trans ?_
  have m1 := (mass_num h.big hs h.s_le).2
  have r1 := (rho_num h.big).2
  rw [← N1] at r1
  have b1 := I0_two
  have b2 := I1_one
  have b2' : 0 ≤ I1 1 / √(2*π) := by
    have : 0 ≤ I1 1 := by unfold I1; rw [mom_one _ (by norm_num), mom_one _ (by norm_num)]; positivity
    positivity
  have r2 : 2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * s ≤ 0.0751 :=
    (mul_le_mul_of_nonneg_left h.s_le (by positivity)).trans r1
  have b3 := mul_le_mul r2 b2 b2' (by norm_num)
  have big := far_scale h
  have b4 : 5/(12*s^2) * (mom 4 (1/2) / √(2*π)) ≤ 1e-4 * 3 := by
    refine mul_le_mul ?_ mom_four_half (by rw [mom_four _ (by norm_num)]; positivity) (by norm_num)
    rw [div_le_iff₀ (by positivity)]; linarith
  calc _ = 2 * (I0 2 / √(2*π)) + 5/(12*s^2) * (mom 4 (1/2) / √(2*π))
        + 4 * (2 / (((n:ℝ) + 2) * ((n:ℝ) + 1)) * s * (I1 1 / √(2*π)))
        + s / √(2*π) * (2 * π * (4 * s^2 * (1 / ((n:ℝ) + 2)^6))) := by ring
    _ ≤ 2 * 0.2512 + 1e-4 * 3 + 4 * (0.0751 * 0.9113) + 0.001 := by linarith
    _ ≤ _ := by norm_num

end

/-- the local limit theorem with explicit constants -/
theorem llt (hF : A359.Facts) (hM : A359.Minor) : ∀ n, A359.n0 ≤ n → A359.U n := by
  intro n hn
  have h := rowNum hF n hn
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · exact u1 hF hM hn h j
  · have := u2 hF hM hn h j
    unfold z
    exact this
  · have := u3 hF hM hn h j
    unfold z
    exact this

end A359.Llt
end

/-! ### arc/Basic -/
section
/-! Shared small facts for worker arc: positivity, casts, size of p against sqrt V. -/

namespace A359.Arc
open Finset Polynomial A359

lemma q_pos (i : ℕ) : 0 < q i := by
  have := Nat.add_two_le_nth_prime i
  unfold q; omega

lemma q_ge (i : ℕ) : i + 2 ≤ q i := Nat.add_two_le_nth_prime i

lemma q_mono {i j : ℕ} (h : i ≤ j) : q i ≤ q j :=
  (Nat.nth_monotone Nat.infinite_setOfPred_prime) h

lemma mass_pos (n : ℕ) : 0 < mass n := by
  unfold mass
  exact prod_pos fun k _ => by positivity

lemma V_pos (hF : Facts) {n : ℕ} (hn : n0 ≤ n) : 0 < V n := by
  have h := hF.F1 n hn
  have hq : (0:ℝ) < q (n+1) := by exact_mod_cast q_pos _
  have : 0 < (q (n+1) : ℝ)^2 := by positivity
  nlinarith

lemma mu_nonneg (n : ℕ) : 0 ≤ mu n := by
  unfold mu m
  exact sum_nonneg fun k _ => div_nonneg (sum_nonneg fun i _ => by positivity) (by positivity)

/-- `sqrt V` against the largest prime. -/
lemma q_le_sqrt (hF : Facts) {n : ℕ} (hn : n0 ≤ n) :
    (q (n+1) : ℝ) ≤ 0.16 * Real.sqrt (V n) := by
  have hV := (V_pos hF hn).le
  have h := hF.F1 n hn
  have hs := Real.sq_sqrt hV
  have hs0 := Real.sqrt_nonneg (V n)
  have hq : (0:ℝ) ≤ q (n+1) := by positivity
  nlinarith [abs_nonneg ((q (n+1) : ℝ) - 0.16 * Real.sqrt (V n))]

lemma sqrt_ge (hF : Facts) {n : ℕ} (hn : n0 ≤ n) : 9000 ≤ Real.sqrt (V n) := by
  have h := q_le_sqrt hF hn
  have h1 : (n : ℝ) + 3 ≤ q (n+1) := by
    have := q_ge (n+1)
    have h2 : n + 3 ≤ q (n+1) := by omega
    exact_mod_cast h2
  have h3 : (1498 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- the normalising factor of `a` -/
noncomputable def w (n : ℕ) : ℝ := Real.sqrt (2 * Real.pi * V n) / mass n

lemma w_pos (hF : Facts) {n : ℕ} (hn : n0 ≤ n) : 0 < w n := by
  have := V_pos hF hn
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (mass_pos n)

lemma a_eq (n : ℕ) (j : ℤ) : a n j = b n j * w n := by
  unfold a w; ring

lemma b_shift (n j s : ℕ) : b n ((j : ℤ) - s) = (((B n) * (X : ℕ[X]) ^ s).coeff j : ℝ) := by
  rw [Polynomial.coeff_mul_X_pow']
  unfold b
  by_cases h : s ≤ j
  · have h1 : (0:ℤ) ≤ (j:ℤ) - s := by omega
    have h2 : ((j:ℤ) - s).toNat = j - s := by omega
    rw [if_pos h1, if_pos h, h2]
  · have h1 : ¬ (0:ℤ) ≤ (j:ℤ) - s := by omega
    rw [if_neg h1, if_neg h]; simp

end A359.Arc
end

/-! ### arc/Primes -/
section
/-! Kernel part: the first 1499 primes (q 1498 = 12547), prefix sums, mean fact. -/

namespace A359.Arc
open Finset A359

def smallP : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]

/-- primality for `m < 127^2` by trial division -/
def isP (m : ℕ) : Bool := Nat.ble 2 m && smallP.all fun d => !(Nat.beq (m % d) 0) || Nat.beq m d

lemma smallP_complete : ∀ p < 127, p.Prime → p ∈ smallP := by decide +kernel

lemma isP_iff {m : ℕ} (hm : m < 16129) : isP m = true ↔ m.Prime := by
  unfold isP
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have h1 : m.minFac.Prime := Nat.minFac_prime (by omega)
    have h3 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have h4 : m.minFac < 127 := by nlinarith
    rcases h _ (smallP_complete _ h4 h1) with h5 | h5
    · have h6 : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
      rw [h6] at h5; simp at h5
    · rw [← h5] at h1
      exact hnp h1
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases h : m = d
    · right; exact h
    · left
      have hd2 : d ≠ 1 := by rintro rfl; revert hd; decide
      have : m % d ≠ 0 := fun h0 => ((Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0)).elim hd2 (fun h' => h h'.symm)
      exact Bool.eq_false_iff.mpr fun hb => this (Nat.eq_of_beq_eq_true hb)

/-- walk over `f` integers from `m`; `c` primes with sum `s` were seen before; checks the mean fact at every prime -/
def walk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, s, c', s' => Nat.beq c c' && Nat.beq s s'
  | f+1, m, c, s, c', s' => cond (isP m)
      (Nat.ble (208 * (s+m)) (100 * c * m + 416 * (c+1)) && walk f (m+1) (c+1) (s+m) c' s')
      (walk f (m+1) c s c' s')

def Inv (m c s : ℕ) : Prop := Nat.count Nat.Prime m = c ∧ ∑ i ∈ range c, q i = s

def Mean (K : ℕ) : Prop := 208 * ∑ i ∈ range K, q i ≤ 100 * (K-1) * q (K-1) + 416 * K

lemma walk_sound (c' s' : ℕ) : ∀ f m c s : ℕ, m + f ≤ 16129 → walk f m c s c' s' = true → Inv m c s →
    Inv (m+f) c' s' ∧ ∀ K, c < K → K ≤ c' → Mean K := by
  intro f
  induction f with
  | zero =>
    intro m c s _ h hI
    simp only [walk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hI, fun K h1 h2 => absurd h1 (by omega)⟩
  | succ f ih =>
    intro m c s hm h hI
    obtain ⟨h1, h2⟩ := hI
    unfold walk at h
    have e : m + (f+1) = (m+1) + f := by ring
    by_cases hp : m.Prime
    · rw [(isP_iff (by omega)).2 hp, cond_true, Bool.and_eq_true, Nat.ble_eq] at h
      have hq : q c = m := by unfold q; rw [← h1]; exact Nat.nth_count hp
      have hs : ∑ i ∈ range (c+1), q i = s + m := by rw [sum_range_succ, h2, hq]
      obtain ⟨g1, g2⟩ := ih (m+1) (c+1) (s+m) (by omega) h.2
        ⟨by rw [Nat.count_succ, h1, if_pos hp], hs⟩
      rw [e]
      refine ⟨g1, fun K hK hK' => ?_⟩
      by_cases h3 : K = c+1
      · subst h3
        unfold Mean
        rw [hs, Nat.add_sub_cancel, hq]
        exact h.1
      · exact g2 K (by omega) hK'
    · rw [show isP m = false from Bool.eq_false_iff.mpr fun h' => hp ((isP_iff (by omega)).1 h'), cond_false] at h
      rw [e]
      exact ih (m+1) c s (by omega) h ⟨by rw [Nat.count_succ, h1, if_neg hp, add_zero], h2⟩

lemma walk0 : walk 800 0 0 0 139 50078 = true := by decide +kernel
lemma walk1 : walk 784 800 139 50078 250 182109 = true := by decide +kernel
lemma walk2 : walk 1016 1584 250 182109 378 448869 = true := by decide +kernel
lemma walk3 : walk 1000 2600 378 448869 503 835450 = true := by decide +kernel
lemma walk4 : walk 1000 3600 503 835450 622 1322229 = true := by decide +kernel
lemma walk5 : walk 1000 4600 622 1322229 738 1914203 = true := by decide +kernel
lemma walk6 : walk 1000 5600 738 1914203 853 2615298 = true := by decide +kernel
lemma walk7 : walk 1000 6600 853 2615298 965 3411320 = true := by decide +kernel
lemma walk8 : walk 1000 7600 965 3411320 1071 4269516 = true := by decide +kernel
lemma walk9 : walk 1000 8600 1071 4269516 1184 5296125 = true := by decide +kernel
lemma walk10 : walk 1000 9600 1184 5296125 1292 6384471 = true := by decide +kernel
lemma walk11 : walk 1000 10600 1292 6384471 1396 7538041 = true := by decide +kernel
lemma walk12 : walk 948 11600 1396 7538041 1499 8784084 = true := by decide +kernel

lemma inv0 : Inv 0 0 0 := ⟨by simp, by simp⟩
lemma step1 : Inv 800 139 50078 ∧ ∀ K, 0 < K → K ≤ 139 → Mean K :=
  walk_sound _ _ 800 0 0 0 (by norm_num) walk0 inv0
lemma step2 : Inv 1584 250 182109 ∧ ∀ K, 139 < K → K ≤ 250 → Mean K :=
  walk_sound _ _ 784 800 139 50078 (by norm_num) walk1 step1.1
lemma step3 : Inv 2600 378 448869 ∧ ∀ K, 250 < K → K ≤ 378 → Mean K :=
  walk_sound _ _ 1016 1584 250 182109 (by norm_num) walk2 step2.1
lemma step4 : Inv 3600 503 835450 ∧ ∀ K, 378 < K → K ≤ 503 → Mean K :=
  walk_sound _ _ 1000 2600 378 448869 (by norm_num) walk3 step3.1
lemma step5 : Inv 4600 622 1322229 ∧ ∀ K, 503 < K → K ≤ 622 → Mean K :=
  walk_sound _ _ 1000 3600 503 835450 (by norm_num) walk4 step4.1
lemma step6 : Inv 5600 738 1914203 ∧ ∀ K, 622 < K → K ≤ 738 → Mean K :=
  walk_sound _ _ 1000 4600 622 1322229 (by norm_num) walk5 step5.1
lemma step7 : Inv 6600 853 2615298 ∧ ∀ K, 738 < K → K ≤ 853 → Mean K :=
  walk_sound _ _ 1000 5600 738 1914203 (by norm_num) walk6 step6.1
lemma step8 : Inv 7600 965 3411320 ∧ ∀ K, 853 < K → K ≤ 965 → Mean K :=
  walk_sound _ _ 1000 6600 853 2615298 (by norm_num) walk7 step7.1
lemma step9 : Inv 8600 1071 4269516 ∧ ∀ K, 965 < K → K ≤ 1071 → Mean K :=
  walk_sound _ _ 1000 7600 965 3411320 (by norm_num) walk8 step8.1
lemma step10 : Inv 9600 1184 5296125 ∧ ∀ K, 1071 < K → K ≤ 1184 → Mean K :=
  walk_sound _ _ 1000 8600 1071 4269516 (by norm_num) walk9 step9.1
lemma step11 : Inv 10600 1292 6384471 ∧ ∀ K, 1184 < K → K ≤ 1292 → Mean K :=
  walk_sound _ _ 1000 9600 1184 5296125 (by norm_num) walk10 step10.1
lemma step12 : Inv 11600 1396 7538041 ∧ ∀ K, 1292 < K → K ≤ 1396 → Mean K :=
  walk_sound _ _ 1000 10600 1292 6384471 (by norm_num) walk11 step11.1
lemma step13 : Inv 12548 1499 8784084 ∧ ∀ K, 1396 < K → K ≤ 1499 → Mean K :=
  walk_sound _ _ 948 11600 1396 7538041 (by norm_num) walk12 step12.1

lemma mean_fact {K : ℕ} (h0 : 0 < K) (h1 : K ≤ 1499) : Mean K := by
  rcases Nat.lt_or_ge 139 K with h | h
  swap
  · exact step1.2 K (by omega) h
  rcases Nat.lt_or_ge 250 K with h | h
  swap
  · exact step2.2 K (by omega) h
  rcases Nat.lt_or_ge 378 K with h | h
  swap
  · exact step3.2 K (by omega) h
  rcases Nat.lt_or_ge 503 K with h | h
  swap
  · exact step4.2 K (by omega) h
  rcases Nat.lt_or_ge 622 K with h | h
  swap
  · exact step5.2 K (by omega) h
  rcases Nat.lt_or_ge 738 K with h | h
  swap
  · exact step6.2 K (by omega) h
  rcases Nat.lt_or_ge 853 K with h | h
  swap
  · exact step7.2 K (by omega) h
  rcases Nat.lt_or_ge 965 K with h | h
  swap
  · exact step8.2 K (by omega) h
  rcases Nat.lt_or_ge 1071 K with h | h
  swap
  · exact step9.2 K (by omega) h
  rcases Nat.lt_or_ge 1184 K with h | h
  swap
  · exact step10.2 K (by omega) h
  rcases Nat.lt_or_ge 1292 K with h | h
  swap
  · exact step11.2 K (by omega) h
  rcases Nat.lt_or_ge 1396 K with h | h
  swap
  · exact step12.2 K (by omega) h
  exact step13.2 K (by omega) h1

lemma count_1584 : Nat.count Nat.Prime 1584 = 250 := step2.1.1

lemma q_249 : q 249 = 1583 := by
  have hp : Nat.Prime 1583 := by norm_num
  have h := count_1584
  rw [show (1584:ℕ) = 1583 + 1 from rfl, Nat.count_succ, if_pos hp] at h
  have h2 : Nat.count Nat.Prime 1583 = 249 := by omega
  unfold q; rw [← h2]; exact Nat.nth_count hp

/-- the first 250 primes as a filtered range -/
lemma sum_first (f : ℕ → ℂ) : ∑ i ∈ range 250, f (q i) = ∑ p ∈ (range 1584).filter Nat.Prime, f p := by
  refine sum_nbij q ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have h1 := q_mono (show i ≤ 249 by have := mem_range.mp hi; omega)
    rw [q_249] at h1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_nth_prime i⟩
  · exact (Nat.nth_injective Nat.infinite_setOfPred_prime).injOn
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem_coe.mp hp)
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count h2⟩
    have h3 := Nat.count_strict_mono h2 (mem_range.mp h1)
    rw [count_1584] at h3
    exact mem_coe.mpr (mem_range.mpr h3)

end A359.Arc
end

/-! ### arc/NearPi -/
section
/-! Near pi against near 0: the prime 2 costs at most 2, and nothing for the first 1499 primes. -/

namespace A359.Arc
open Finset A359

lemma one_sub_cos_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2.6) : 1 - 0.8 * y ≤ Real.cos y := by
  set h := y / 4 with hh
  have e : Real.cos y = 1 - 8 * (Real.sin h ^ 2 * (1 - Real.sin h ^ 2)) := by
    have e1 := Real.cos_two_mul (2 * h)
    have e2 := Real.cos_two_mul h
    have e3 := Real.sin_sq_add_cos_sq h
    rw [show 2 * (2 * h) = y by rw [hh]; ring] at e1
    rw [e1, e2, show Real.cos h ^ 2 = 1 - Real.sin h ^ 2 by linarith]; ring
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 0.65 := by rw [hh]; linarith
  have hs : Real.sin h ^ 2 ≤ h ^ 2 := by
    have := Real.abs_sin_le_abs (x := h)
    exact sq_le_sq.mpr this
  have s0 : 0 ≤ Real.sin h ^ 2 := sq_nonneg _
  have h2 : h ^ 2 ≤ 0.4225 := by nlinarith
  have m1 : Real.sin h ^ 2 * (1 - Real.sin h ^ 2) ≤ h ^ 2 * (1 - h ^ 2) := by nlinarith
  have m2 : h ^ 2 * (1 - h ^ 2) ≤ 0.4 * h := by
    have : h * (1 - h ^ 2) ≤ 0.4 := by nlinarith [sq_nonneg (h - 0.577), mul_nonneg hh0 (sq_nonneg (h - 0.577))]
    nlinarith
  have : y = 4 * h := by rw [hh]; ring
  rw [e]; linarith

/-- phases `q i * w` -/
noncomputable def G (w : ℝ) (i : ℕ) : ℂ := Complex.exp (((q i * w : ℝ) : ℂ) * Complex.I)

lemma norm_G (w : ℝ) (i : ℕ) : ‖G w i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma S_zero_eq (K : ℕ) (w : ℝ) : S (K+1) w = G w 0 + ∑ i ∈ range K, G w (i+1) := by
  unfold S G
  rw [sum_range_succ', add_comm]
  have e : ∀ i : ℕ, Complex.exp (Complex.I * w * q i) = Complex.exp (((q i * w : ℝ) : ℂ) * Complex.I) := by
    intro i; congr 1; push_cast; ring
  simp only [e]

lemma S_pi_eq' (K : ℕ) (w : ℝ) : S (K+1) (Real.pi + w) = G w 0 - ∑ i ∈ range K, G w (i+1) := by
  rw [Llt.S_pi_eq, sum_range_succ', add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  unfold G Llt.sg
  congr 1
  · rw [mul_comm Complex.I]; simp
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_comm Complex.I]; simp

lemma re_G (w : ℝ) (i j : ℕ) : (G w i * (starRingEnd ℂ) (G w j)).re = Real.cos ((q i - q j) * w) := by
  unfold G
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : ((q i * w : ℝ) : ℂ) * Complex.I + (starRingEnd ℂ) (((q j * w : ℝ) : ℂ) * Complex.I)
      = (((q i - q j) * w : ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

lemma S_neg (K : ℕ) (w : ℝ) : ‖S K (-w)‖ = ‖S K w‖ := by
  have : S K (-w) = (starRingEnd ℂ) (S K w) := by
    unfold S
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [this, Complex.norm_conj]

/-- the prime 2 costs at most 2 -/
lemma near_pi_two (K : ℕ) (u : ℝ) : ‖S (K+1) (Real.pi - u)‖ ≤ ‖S (K+1) u‖ + 2 := by
  rw [← S_neg _ u, sub_eq_add_neg, S_pi_eq', S_zero_eq]
  have e : G (-u) 0 - ∑ i ∈ range K, G (-u) (i+1) =
      G (-u) 0 + G (-u) 0 - (G (-u) 0 + ∑ i ∈ range K, G (-u) (i+1)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (G (-u) 0) (G (-u) 0)
  rw [norm_G] at this
  linarith

/-- for the first 1499 primes the point near pi is no worse than the point near 0 -/
lemma near_pi_le {K : ℕ} (h0 : 0 < K) (h1 : K ≤ 1499) {u : ℝ} (hu : 0 ≤ u) (h2 : (q (K-1) : ℝ) * u ≤ 2.6) :
    ‖S K (Real.pi - u)‖ ≤ ‖S K u‖ := by
  obtain ⟨M, rfl⟩ : ∃ M, K = M + 1 := ⟨K-1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  rw [← S_neg _ u, sub_eq_add_neg, S_pi_eq', S_zero_eq]
  set z0 := G (-u) 0
  set O := ∑ i ∈ range M, G (-u) (i+1) with hO
  have hre : 0 ≤ (z0 * (starRingEnd ℂ) O).re := by
    rw [hO, map_sum, mul_sum, Complex.re_sum]
    simp only [z0, re_G]
    have hq0 : (q 0 : ℝ) = 2 := by rw [Llt.q_zero]; norm_num
    have term : ∀ i ∈ range M, 1 - 0.8 * (((q (i+1) : ℝ) - 2) * u) ≤ Real.cos (((q 0 : ℝ) - q (i+1)) * -u) := by
      intro i hi
      have a1 : (q (i+1) : ℝ) ≤ q M := by exact_mod_cast q_mono (by have := mem_range.mp hi; omega)
      have a2 : (2:ℝ) ≤ q (i+1) := by exact_mod_cast Llt.q_two_le _
      have := one_sub_cos_le (y := ((q (i+1) : ℝ) - 2) * u) (mul_nonneg (by linarith) hu) (by nlinarith)
      rw [hq0, show ((2:ℝ) - q (i+1)) * -u = ((q (i+1) : ℝ) - 2) * u by ring]
      exact this
    refine le_trans ?_ (sum_le_sum term)
    have hm := mean_fact h0 h1
    unfold Mean at hm
    rw [sum_range_succ', Llt.q_zero, Nat.add_sub_cancel] at hm
    have hm' : (208:ℝ) * (∑ i ∈ range M, (q (i+1) : ℝ) + 2) ≤ 100 * M * q M + 416 * (M + 1) := by
      exact_mod_cast hm
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, sum_const, card_range]
    simp only [nsmul_eq_mul, mul_one]
    set A := ∑ i ∈ range M, (q (i+1) : ℝ)
    have b1 : 208 * (A - M * 2) ≤ 100 * M * q M := by linarith
    have b2 := mul_le_mul_of_nonneg_right b1 hu
    have b3 : (M:ℝ) * (q M * u) ≤ M * 2.6 := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  have hsq : ‖z0 - O‖ ^ 2 ≤ ‖z0 + O‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

end A359.Arc
end

/-! ### arc/Tail -/
section
/-! Deficits, the tail product, and the reduction of `‖F‖/mass` to one index. -/

namespace A359.Arc
open Finset A359

lemma norm_S_succ (k : ℕ) (t : ℝ) : ‖S (k+1) t‖ ≤ ‖S k t‖ + 1 := by
  unfold S
  rw [sum_range_succ]
  refine (norm_add_le _ _).trans ?_
  have : ‖Complex.exp (Complex.I * t * q k)‖ = 1 := by
    rw [show Complex.I * t * q k = ((t * q k : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this]

/-- the deficit is nondecreasing -/
lemma deficit_mono (t D : ℝ) (j : ℕ) (h : ‖S j t‖ ≤ j - D) (k : ℕ) (hk : j ≤ k) : ‖S k t‖ ≤ k - D := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => have := norm_S_succ k t; push_cast; linarith

lemma norm_F (n : ℕ) (t : ℝ) : ‖F n t‖ = ∏ k ∈ range n, ‖S (k+3) t‖ := by
  unfold F; rw [norm_prod]

lemma mass_succ (n : ℕ) : mass (n+1) = mass n * ((n:ℝ) + 3) := by
  unfold mass; rw [prod_range_succ]

lemma bern (N : ℝ) (hN : 0 < N) (D : ℕ) : N + 1 - D ≤ (N + 1) * (N / (N+1)) ^ D := by
  have h := one_add_mul_le_pow (a := -1/(N+1)) (by rw [le_div_iff₀ (by linarith)]; linarith) D
  have e : 1 + -1/(N+1) = N/(N+1) := by field_simp; ring
  rw [e] at h
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ N + 1)
  have e2 : (N+1) * (1 + (D:ℝ) * (-1/(N+1))) = N + 1 - D := by field_simp; ring
  linarith

/-- (T): a deficit `D` from index `i` on costs `((i+2)/(n+2))^D` -/
lemma tail (t C : ℝ) (hC : 0 ≤ C) (D i : ℕ) (h0 : ‖F i t‖ ≤ C * mass i)
    (hB : ‖S (i+3) t‖ ≤ ((i+3 : ℕ) : ℝ) - D) (n : ℕ) (hn : i ≤ n) :
    ‖F n t‖ ≤ C * (((i:ℝ)+2)/((n:ℝ)+2)) ^ D * mass n := by
  induction n, hn using Nat.le_induction with
  | base => rw [div_self (by positivity), one_pow, mul_one]; exact h0
  | succ n hn ih =>
    have h1 := deficit_mono t D (i+3) hB (n+3) (by omega)
    push_cast at h1
    have h2 := bern ((n:ℝ)+2) (by positivity) D
    have h3 : ‖S (n+3) t‖ ≤ ((n:ℝ)+3) * (((n:ℝ)+2)/((n:ℝ)+3)) ^ D := by
      have e : (n:ℝ) + 2 + 1 = n + 3 := by ring
      rw [e] at h2; linarith
    have hm := (mass_pos n).le
    rw [norm_F, prod_range_succ, ← norm_F, mass_succ]
    calc ‖F n t‖ * ‖S (n+3) t‖
        ≤ (C * (((i:ℝ)+2)/((n:ℝ)+2)) ^ D * mass n) * (((n:ℝ)+3) * (((n:ℝ)+2)/((n:ℝ)+3)) ^ D) :=
          mul_le_mul ih h3 (norm_nonneg _) (by positivity)
      _ = C * (((i:ℝ)+2)/((n:ℝ)+2) * (((n:ℝ)+2)/((n:ℝ)+3))) ^ D * (mass n * ((n:ℝ)+3)) := by
          rw [mul_pow]; ring
      _ = _ := by
          rw [div_mul_div_cancel₀ (by positivity)]; push_cast
          rw [show (n:ℝ) + 1 + 2 = n + 3 by ring]

lemma F_neg (n : ℕ) (t : ℝ) : ‖F n (-t)‖ = ‖F n t‖ := by
  rw [norm_F, norm_F]
  refine prod_congr rfl fun k _ => ?_
  have : S (k+3) (-t) = (starRingEnd ℂ) (S (k+3) t) := by
    unfold S
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [this, Complex.norm_conj]

end A359.Arc
end

/-! ### arc/CaseOne -/
section
/-! Case I: `q (i+1) u ≤ 2.6 ≤ q (i+2) u` with `248 ≤ i ≤ n`; `j = i+2` factors are controlled near 0. -/

namespace A359.Arc
open Finset A359

lemma head {i : ℕ} {u : ℝ} (hu : 0 ≤ u) (h1 : (q (i+1) : ℝ) * u ≤ 2.6) :
    ∀ k < i, ‖S (k+3) u‖ ≤ ((k:ℝ)+3) * Real.exp (-(0.2746 * u^2 * v (k+3))) := by
  intro k hk
  have a1 : (q (k+3-1) : ℝ) ≤ q (i+1) := by exact_mod_cast q_mono (by omega)
  have := Llt.norm_S_le (k+3) (by omega) u (by rw [abs_of_nonneg hu]; nlinarith)
  exact_mod_cast this

/-- product of the controlled factors -/
lemma head_prod {i : ℕ} {t u : ℝ}
    (h : ∀ k < i, ‖S (k+3) t‖ ≤ ((k:ℝ)+3) * Real.exp (-(0.2746 * u^2 * v (k+3)))) :
    ‖F i t‖ ≤ Real.exp (-(0.2746 * u^2 * V i)) * mass i := by
  rw [norm_F]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) fun k hk => h k (mem_range.mp hk)).trans (le_of_eq ?_)
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, ← mul_sum]
  unfold V mass; ring

/-- deficit at `j = i+2` -/
lemma deficit (hF : Facts) {i : ℕ} (hi : 248 ≤ i) {u : ℝ} (hu : 0 ≤ u) (h1 : (q (i+1) : ℝ) * u ≤ 2.6)
    (h2 : 2.6 ≤ (q (i+2) : ℝ) * u) : ‖S (i+2) u‖ ≤ ((i+2 : ℕ) : ℝ) - 32 := by
  have hs := Llt.norm_S_le (i+2) (by omega) u (by rw [abs_of_nonneg hu]; exact h1)
  have hj : (250:ℝ) ≤ ((i+2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 250 ≤ i+2)
  have h3 := hF.F3a (i+2) (by omega)
  set j : ℝ := ((i+2 : ℕ) : ℝ)
  have a1 : (6.76:ℝ) ≤ (q (i+2) : ℝ)^2 * u^2 := by rw [← mul_pow]; nlinarith
  have a2 : 135.2 ≤ j * (u^2 * v (i+2)) := by nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg u)]
  set x := 0.2746 * u^2 * v (i+2) with hx
  have a3 : 37.12 ≤ j * x := by rw [hx]; nlinarith
  have hx0 : 0 < x := by
    by_contra h; nlinarith
  have a4 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have b1 := Real.add_one_le_exp x
    have b2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-x)]
  refine hs.trans ?_
  have hj0 : 0 < j := by linarith
  -- j e^{-x} (j + 37.12) ≤ j e^{-x} (j + j x) ≤ j^2
  have a5 : j * Real.exp (-x) * (j + 37.12) ≤ j * j := by
    have c := mul_le_mul_of_nonneg_left a3 (mul_nonneg hj0.le (Real.exp_pos (-x)).le)
    have d := mul_le_mul_of_nonneg_left a4 (mul_nonneg hj0.le hj0.le)
    have e : j * Real.exp (-x) * j + j * Real.exp (-x) * (j * x) = j * j * (Real.exp (-x) * (1 + x)) := by ring
    linarith
  by_contra hc
  have hc' := not_le.mp hc
  nlinarith

lemma main_low {i : ℕ} {u : ℝ} (h2 : 2.6 ≤ (q (i+2) : ℝ) * u) :
    ∀ c : ℝ, 0 ≤ c → c * (q (i+2) : ℝ)^2 ≤ V i → 6.76 * c ≤ u^2 * V i := by
  intro c hc h
  have a1 : (6.76:ℝ) ≤ (q (i+2) : ℝ)^2 * u^2 := by rw [← mul_pow]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg u)]

lemma exp_log_pow (D : ℕ) {y E : ℝ} (hy : 0 < y) (h : (D:ℝ) * Real.log y ≤ E) : Real.exp (-E) ≤ (y ^ D)⁻¹ := by
  have h1 : Real.exp (-E) ≤ Real.exp (-((D:ℝ) * Real.log y)) := Real.exp_le_exp.mpr (by linarith)
  rwa [Real.exp_neg ((D:ℝ) * Real.log y), Real.exp_nat_mul, Real.exp_log hy] at h1

/-- `D = 6` finish -/
lemma finish6 {n i : ℕ} (hin : i ≤ n) {t C : ℝ} (hC0 : 0 ≤ C) (hC : C * ((i:ℝ)+2)^6 ≤ 1)
    (h0 : ‖F i t‖ ≤ C * mass i) (hS : ‖S (i+2) t‖ ≤ ((i+2 : ℕ) : ℝ) - 6) :
    ‖F n t‖ ≤ mass n / ((n:ℝ)+2)^6 := by
  have hS' := deficit_mono t 6 (i+2) hS (i+3) (by omega)
  have h := tail t C hC0 6 i h0 (by exact_mod_cast hS') n hin
  refine h.trans ?_
  have hN : 0 < ((n:ℝ)+2)^6 := by positivity
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have := mul_le_mul_of_nonneg_right hC (mass_pos n).le
  linarith

/-- small `j`: `exp (-0.0473 j) j^32 ≤ 1500^26` -/
lemma mid {x : ℝ} (hx : 0 ≤ x) : Real.exp (-(0.0473 * x)) * x ^ 32 ≤ 1500 ^ 26 := by
  have h1 := Real.two_mul_le_exp (x := 0.0473 * x / 32)
  have h2 : Real.exp (-(0.0473 * x)) = (Real.exp (0.0473 * x / 32) ^ 32)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hp := Real.exp_pos (0.0473 * x / 32)
  have h3 : x ≤ 338.3 * Real.exp (0.0473 * x / 32) := by linarith
  have h4 : x ^ 32 ≤ 338.3 ^ 32 * Real.exp (0.0473 * x / 32) ^ 32 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx h3 32
  have h5 : (338.3:ℝ) ^ 32 ≤ 1500 ^ 26 := by norm_num
  rw [h2, inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ _ := h4
    _ ≤ 1500 ^ 26 * Real.exp (0.0473 * x / 32) ^ 32 := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

/-- all controlled factors at `t` are at most those at `u` (true near 0, and near pi for `j ≤ 1499`) -/
lemma case_one_near (hF : Facts) {n i : ℕ} (hn : n0 ≤ n) (hi : 248 ≤ i) (hin : i ≤ n) {t u : ℝ} (hu : 0 ≤ u)
    (h1 : (q (i+1) : ℝ) * u ≤ 2.6) (h2 : 2.6 ≤ (q (i+2) : ℝ) * u)
    (hS : ∀ K, 0 < K → K ≤ i+2 → ‖S K t‖ ≤ ‖S K u‖) : ‖F n t‖ ≤ mass n / ((n:ℝ)+2)^6 := by
  have hd := (hS (i+2) (by omega) le_rfl).trans (deficit hF hi hu h1 h2)
  have hp := head_prod (i := i) (t := t) (u := u) fun k hk => (hS (k+3) (by omega) (by omega)).trans (head hu h1 k hk)
  have low := main_low h2
  have hi0 : (248:ℝ) ≤ i := by exact_mod_cast hi
  rcases le_or_gt (i+2) 900 with h | h
  · -- F3b, D = 32
    have f := low (0.0255 * ((i:ℝ)+2)) (by positivity) (hF.F3b i (by omega) h)
    have hC : Real.exp (-(0.2746 * u^2 * V i)) ≤ Real.exp (-(0.0473 * ((i:ℝ)+2))) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h0 := hp.trans (mul_le_mul_of_nonneg_right hC (mass_pos i).le)
    have hS' := deficit_mono t 32 (i+2) hd (i+3) (by omega)
    have g := tail t _ (Real.exp_pos _).le 32 i h0 (by exact_mod_cast hS') n hin
    refine g.trans ?_
    have hn' : (1498:ℝ) ≤ n := by exact_mod_cast hn
    set N : ℝ := (n:ℝ)+2 with hN
    have hN0 : 0 < N := by linarith
    have m := mid (x := (i:ℝ)+2) (by positivity)
    have m2 : (1500:ℝ)^26 ≤ N^26 := pow_le_pow_left₀ (by norm_num) (by linarith) 26
    have k : Real.exp (-(0.0473 * ((i:ℝ)+2))) * (((i:ℝ)+2)/N)^32 ≤ 1 / N^6 := by
      rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc _ ≤ N^26 * N^6 := mul_le_mul_of_nonneg_right (m.trans m2) (by positivity)
        _ = _ := by ring
    calc _ ≤ 1 / N^6 * mass n := mul_le_mul_of_nonneg_right k (mass_pos n).le
      _ = _ := by ring
  · -- F3c, D = 6
    have hlog : 0 ≤ Real.log ((i:ℝ)+3) := Real.log_nonneg (by linarith)
    have f := low (3.3 * Real.log ((i:ℝ)+3)) (by positivity) (hF.F3c i (by omega))
    refine finish6 hin (Real.exp_pos _).le ?_ hp (hd.trans (by linarith))
    have h6 : ((6:ℕ):ℝ) * Real.log ((i:ℝ)+3) ≤ 0.2746 * u^2 * V i := by
      have e : ((6:ℕ):ℝ) = 6 := by norm_num
      rw [e]; linarith
    have hC := exp_log_pow 6 (by linarith : (0:ℝ) < (i:ℝ)+3) h6
    calc _ ≤ (((i:ℝ)+3)^6)⁻¹ * ((i:ℝ)+2)^6 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ 1 := by
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 6

lemma prod_shift (i : ℕ) : ∏ k ∈ range i, ((k:ℝ)+1) = 2 / (((i:ℝ)+1) * ((i:ℝ)+2)) * mass i := by
  induction i with
  | zero => simp [mass]
  | succ i ih => rw [prod_range_succ, ih, mass_succ]; push_cast; field_simp; ring

/-- near pi for `j ≥ 1500` -/
lemma case_one_far (hF : Facts) {n i : ℕ} (hi : n0 ≤ i) (hin : i ≤ n) {u : ℝ} (hu : 0 ≤ u)
    (h1 : (q (i+1) : ℝ) * u ≤ 2.6) (h2 : 2.6 ≤ (q (i+2) : ℝ) * u) :
    ‖F n (Real.pi - u)‖ ≤ mass n / ((n:ℝ)+2)^6 := by
  have hi' : 1498 ≤ i := hi
  have hi0 : (1498:ℝ) ≤ i := by exact_mod_cast hi'
  have hd := (near_pi_two (i+1) u).trans (add_le_add_left (deficit hF (by omega) hu h1 h2) 2)
  have hlog : 0 ≤ Real.log ((i:ℝ)+3) := Real.log_nonneg (by linarith)
  have f := main_low h2 (3.3 * Real.log ((i:ℝ)+3)) (by positivity) (hF.F3c i (by omega))
  have f4 := hF.F4 i hi
  have hp : ‖F i (Real.pi - u)‖ ≤ 2 / (((i:ℝ)+1) * ((i:ℝ)+2)) * Real.exp (-((5:ℕ) * Real.log ((i:ℝ)+3))) * mass i := by
    rw [norm_F]
    have step : ∀ k ∈ range i, ‖S (k+3) (Real.pi - u)‖ ≤
        ((k:ℝ)+1) * Real.exp (-(0.2746 * u^2 * v (k+3) - ((k:ℝ)+2) * (q (k+2) : ℝ)^2 / ((k:ℝ)+1)^2 * u^2)) := by
      intro k hk
      have a1 : (q (k+3-1) : ℝ) ≤ q (i+1) := by exact_mod_cast q_mono (by have := mem_range.mp hk; omega)
      have := Llt.norm_S_pi_le_of 0.2746 2.6 (by norm_num) Llt.cos_le_far (k+3) (by omega) (-u)
        (by rw [abs_neg, abs_of_nonneg hu]; nlinarith)
      rw [← sub_eq_add_neg, neg_sq, show k + 3 - 1 = k + 2 by omega] at this
      push_cast at this
      rw [show (k:ℝ) + 3 - 2 = k + 1 by ring, show (k:ℝ) + 3 - 1 = k + 2 by ring] at this
      exact this
    refine (prod_le_prod (fun _ _ => norm_nonneg _) step).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, prod_shift]
    have e : Real.exp (-(0.2746 * u^2 * ∑ k ∈ range i, v (k+3) -
        (∑ k ∈ range i, ((k:ℝ)+2) * (q (k+2) : ℝ)^2 / ((k:ℝ)+1)^2) * u^2)) ≤
        Real.exp (-((5:ℕ) * Real.log ((i:ℝ)+3))) := by
      refine Real.exp_le_exp.mpr ?_
      have b := mul_le_mul_of_nonneg_right f4 (sq_nonneg u)
      change _ ≤ _
      rw [show ∑ k ∈ range i, v (k+3) = V i from rfl]
      push_cast
      nlinarith
    have hm := (mass_pos i).le
    calc _ ≤ 2 / (((i:ℝ)+1) * ((i:ℝ)+2)) * mass i * Real.exp (-((5:ℕ) * Real.log ((i:ℝ)+3))) :=
          mul_le_mul_of_nonneg_left e (by positivity)
      _ = _ := by ring
  refine finish6 hin (by positivity) ?_ hp (hd.trans (by linarith))
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have c1 : ((i:ℝ)+2)^5 ≤ ((i:ℝ)+3)^5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have e : 2 / (((i:ℝ)+1) * ((i:ℝ)+2)) * (((i:ℝ)+3)^5)⁻¹ * ((i:ℝ)+2)^6 =
      (2 / ((i:ℝ)+1)) * (((i:ℝ)+2)^5 / ((i:ℝ)+3)^5) := by field_simp
  rw [e]
  have c2 : 2 / ((i:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have c3 : ((i:ℝ)+2)^5 / ((i:ℝ)+3)^5 ≤ 1 := by rw [div_le_one (by positivity)]; exact c1
  exact mul_le_one₀ c2 (by positivity) c3

end A359.Arc
end

/-! ### arc/Pairs -/
section
/-! Deficit from pairs of primes with a fixed even difference. -/

namespace A359.Arc
open Finset A359

/-- a unit vector of phase `p t` -/
noncomputable def E (t : ℝ) (p : ℕ) : ℂ := Complex.exp (Complex.I * t * p)

lemma norm_E (t : ℝ) (p : ℕ) : ‖E t p‖ = 1 := by
  unfold E
  rw [show Complex.I * t * p = ((t * p : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_pair (t : ℝ) (p e : ℕ) : ‖E t p + E t (p + 2 * e)‖ = 2 * |Real.cos (e * t)| := by
  have h : E t p + E t (p + 2*e) = Complex.exp (((t * (p + e) : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (e * t) : ℝ) : ℂ) := by
    unfold E
    push_cast
    rw [Complex.cos, show (2:ℂ) * ((Complex.exp ((e:ℂ) * t * Complex.I) + Complex.exp (-((e:ℂ) * t) * Complex.I)) / 2)
      = Complex.exp ((e:ℂ) * t * Complex.I) + Complex.exp (-((e:ℂ) * t) * Complex.I) by ring,
      mul_add (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add, add_comm]
    congr 2 <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

lemma pair_deficit (P A : Finset ℕ) (e : ℕ) (hA : A ⊆ P) (hB : ∀ a ∈ A, a + 2*e ∈ P)
    (hd : ∀ a ∈ A, a + 2*e ∉ A) (t : ℝ) :
    ‖∑ p ∈ P, E t p‖ ≤ (#P : ℝ) - 2 * #A * (1 - |Real.cos (e * t)|) := by
  classical
  set A' := A.map (addRightEmbedding (2*e)) with hA'
  have mem' : ∀ x ∈ A', ∃ a ∈ A, a + 2*e = x := by
    intro x hx; simpa [hA'] using hx
  have sub' : A' ⊆ P := fun x hx => by obtain ⟨a, ha, rfl⟩ := mem' x hx; exact hB a ha
  have dis : Disjoint A A' := by
    rw [disjoint_right]; intro x hx
    obtain ⟨a, ha, rfl⟩ := mem' x hx; exact hd a ha
  have sub : A ∪ A' ⊆ P := union_subset hA sub'
  have card : #(P \ (A ∪ A')) + 2 * #A = #P := by
    have h1 := card_sdiff_add_card_eq_card sub
    have h2 : #A' = #A := card_map _
    rw [card_union_of_disjoint dis, h2] at h1
    omega
  have split : ∑ p ∈ P, E t p = ∑ p ∈ P \ (A ∪ A'), E t p + ∑ a ∈ A, (E t a + E t (a + 2*e)) := by
    rw [← sum_sdiff sub, sum_union dis, sum_add_distrib, hA', sum_map]; rfl
  rw [split]
  have n1 : ‖∑ p ∈ P \ (A ∪ A'), E t p‖ ≤ #(P \ (A ∪ A')) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_E]
  have n2 : ‖∑ a ∈ A, (E t a + E t (a + 2*e))‖ ≤ #A * (2 * |Real.cos (e*t)|) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pair]
  have c' : (#(P \ (A ∪ A')) : ℝ) + 2 * #A = #P := by exact_mod_cast card
  have := norm_add_le (∑ p ∈ P \ (A ∪ A'), E t p) (∑ a ∈ A, (E t a + E t (a + 2*e)))
  linarith

/-- the first 250 primes -/
def P250 : Finset ℕ := (range 1584).filter Nat.Prime

lemma S250 (t : ℝ) : S 250 t = ∑ p ∈ P250, E t p := by
  unfold S P250 E
  exact sum_first fun p => Complex.exp (Complex.I * t * p)

lemma card_P250 : #P250 = 250 := by
  unfold P250; rw [← Nat.count_eq_card_filter_range]; exact count_1584

/-- a list of lower members of disjoint pairs `(a, a + d)` among the primes up to 1583 -/
def okList (d R : ℕ) (L : List ℕ) : Bool :=
  Nat.beq L.length R && decide (L.Nodup) &&
    L.all fun a => isP a && isP (a + d) && Nat.blt (a + d) 1584 && !(L.contains (a + d))

lemma okList_deficit {e R : ℕ} {L : List ℕ} (h : okList (2*e) R L = true) (t : ℝ) :
    ‖S 250 t‖ ≤ 250 - 2 * R * (1 - |Real.cos (e * t)|) := by
  unfold okList at h
  simp only [Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, Nat.blt_eq,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hP : ∀ a ∈ L, a ∈ P250 ∧ a + 2*e ∈ P250 := by
    intro a ha
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, -⟩ := h3 a ha
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), (isP_iff (by omega)).1 g1⟩,
      mem_filter.mpr ⟨mem_range.mpr g3, (isP_iff (by omega)).1 g2⟩⟩
  have := pair_deficit P250 L.toFinset e (fun a ha => (hP a (List.mem_toFinset.mp ha)).1)
    (fun a ha => (hP a (List.mem_toFinset.mp ha)).2)
    (fun a ha h' => (h3 a (List.mem_toFinset.mp ha)).2 (List.mem_toFinset.mp h')) t
  rw [← S250, card_P250, List.toFinset_card_of_nodup h2, h1] at this
  exact_mod_cast this

lemma ok840 : okList (2*420) 78 [13,17,19,23,37,41,43,47,67,71,79,89,97,101,107,113,127,131,137,151,157,173,179,181,191,193,199,211,223,229,251,257,263,269,277,283,311,313,331,347,353,373,383,389,397,409,419,439,443,449,457,461,463,467,479,487,521,541,569,587,593,599,607,613,619,631,641,643,647,653,659,683,691,709,719,727,739,743] = true := by decide +kernel

lemma ok210 : okList (2*105) 86 [13,17,19,23,29,31,41,47,53,59,61,67,71,73,83,97,101,103,107,127,137,139,149,157,163,173,179,191,199,211,331,353,397,431,433,443,449,463,467,491,499,509,523,547,577,587,599,601,613,617,619,647,727,743,761,773,821,839,853,859,877,881,883,887,907,919,941,977,991,1013,1019,1021,1039,1109,1163,1171,1213,1217,1237,1277,1279,1283,1289,1301,1321,1361] = true := by decide +kernel

lemma ok60 : okList (2*30) 88 [7,11,13,19,23,29,37,41,43,47,53,131,137,139,151,163,167,173,179,181,251,257,271,277,293,307,313,349,359,379,383,389,397,401,431,463,487,503,509,541,557,571,587,593,599,613,641,683,691,709,727,761,797,823,827,859,877,881,907,911,953,991,1009,1031,1033,1049,1063,1103,1153,1171,1217,1223,1229,1237,1259,1301,1307,1321,1373,1399,1423,1427,1429,1439,1451,1471,1493,1523] = true := by decide +kernel

lemma ok18 : okList (2*9) 77 [5,11,13,19,41,43,53,79,83,89,109,113,139,149,163,173,179,193,223,233,239,263,293,313,349,379,383,421,431,443,491,503,523,569,599,601,613,641,643,673,683,709,733,739,743,769,809,811,821,859,863,911,919,953,991,1013,1021,1033,1069,1091,1153,1163,1213,1259,1279,1283,1289,1303,1381,1409,1429,1433,1453,1481,1493,1531,1553] = true := by decide +kernel

lemma ok6 : okList (2*3) 75 [5,7,17,31,41,53,61,73,83,97,101,131,151,167,191,193,223,227,251,263,271,307,311,331,347,367,383,433,443,457,461,503,541,557,571,587,601,613,641,653,677,727,751,821,823,853,857,877,881,941,971,991,1013,1033,1063,1087,1091,1103,1117,1181,1217,1231,1277,1291,1301,1321,1361,1423,1427,1447,1481,1483,1493,1543,1553] = true := by decide +kernel

lemma ok2 : okList (2*1) 49 [3,11,17,29,41,59,71,101,107,137,149,179,191,197,227,239,269,281,311,347,419,431,461,521,569,599,617,641,659,809,821,827,857,881,1019,1031,1049,1061,1091,1151,1229,1277,1289,1301,1319,1427,1451,1481,1487] = true := by decide +kernel

end A359.Arc
end

/-! ### arc/CaseTwo -/
section
/-! Case II: distance `u` to `pi Z` at least `2.6/1583`. -/

namespace A359.Arc
open Finset A359

lemma F_le (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ mass n := by
  rw [norm_F]; unfold mass
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
  have h := deficit_mono t 0 0 (by simp [S]) (k+3) (by omega)
  push_cast at h; linarith

lemma cos_range {α y : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (h2 : α ≤ y) (h3 : y ≤ Real.pi - α) :
    |Real.cos y| ≤ 1 - 0.459 * α ^ 2 := by
  have h := Llt.cos_le_one α (by rw [abs_of_nonneg h0]; exact h1)
  have a1 : Real.cos y ≤ Real.cos α := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h2
  have a2 : Real.cos (Real.pi - y) ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  rw [Real.cos_pi_sub] at a2
  rw [abs_le]; constructor <;> linarith

lemma rung {e R : ℕ} {L : List ℕ} (h : okList (2*e) R L = true) {t u α : ℝ}
    (ht : |Real.cos (e * t)| = |Real.cos (e * u)|) (h0 : 0 ≤ α) (h1 : α ≤ 1) (h2 : α ≤ e * u)
    (h3 : e * u ≤ Real.pi - α) (h4 : 25 ≤ 0.918 * R * α ^ 2) : ‖S 250 t‖ ≤ 225 := by
  have a := okList_deficit h t
  have b := cos_range h0 h1 h2 h3
  rw [ht] at a
  have c : (0:ℝ) ≤ 2 * R := by positivity
  nlinarith [mul_le_mul_of_nonneg_left b c]

lemma ladder {t u : ℝ} (h1 : 2.6 ≤ 1583 * u) (h2 : u ≤ Real.pi / 2)
    (ht : ∀ e : ℕ, |Real.cos (e * t)| = |Real.cos (e * u)|) : ‖S 250 t‖ ≤ 225 := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  rcases lt_or_ge u 0.006 with h | h
  · exact rung (α := 0.591) ok840 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rcases lt_or_ge u 0.0245 with h' | h'
  · exact rung (α := 0.563) ok210 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rcases lt_or_ge u 0.08 with h3 | h3
  · exact rung (α := 0.557) ok60 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rcases lt_or_ge u 0.25 with h4 | h4
  · exact rung (α := 0.595) ok18 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  rcases lt_or_ge u 0.8 with h5 | h5
  · exact rung (α := 0.603) ok6 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)
  · exact rung (α := 0.746) ok2 (ht _) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) (by norm_num)

lemma case_two {n : ℕ} (hn : n0 ≤ n) {t u : ℝ} (h1 : 2.6 ≤ 1583 * u) (h2 : u ≤ Real.pi / 2)
    (ht : ∀ e : ℕ, |Real.cos (e * t)| = |Real.cos (e * u)|) :
    ‖F n t‖ ≤ mass n / ((n:ℝ) + 2) ^ 6 := by
  have hn' : 1498 ≤ n := hn
  have hS := deficit_mono t 25 250 (by have := ladder h1 h2 ht; norm_num; linarith) 251 (by norm_num)
  have h := tail t 1 zero_le_one 25 248 (by rw [one_mul]; exact F_le _ _) (by exact_mod_cast hS) n (by omega)
  refine h.trans ?_
  have hN : (1500:ℝ) ≤ (n:ℝ) + 2 := by
    have : (1498:ℝ) ≤ n := by exact_mod_cast hn'
    linarith
  set N : ℝ := (n:ℝ) + 2
  have hN0 : 0 < N := by linarith
  have key : (((248:ℕ):ℝ) + 2) ^ 25 * N ^ 6 ≤ N ^ 25 := by
    have a : (1500:ℝ) ^ 19 ≤ N ^ 19 := pow_le_pow_left₀ (by norm_num) hN 19
    have b : (((248:ℕ):ℝ) + 2) ^ 25 ≤ 1500 ^ 19 := by norm_num
    calc _ ≤ N ^ 19 * N ^ 6 := mul_le_mul_of_nonneg_right (b.trans a) (by positivity)
      _ = N ^ 25 := by ring
  have k2 : ((((248:ℕ):ℝ) + 2) / N) ^ 25 ≤ 1 / N ^ 6 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact key
  have := mul_le_mul_of_nonneg_right k2 (mass_pos n).le
  rw [one_mul]
  calc _ ≤ 1 / N ^ 6 * mass n := this
    _ = _ := by ring

end A359.Arc
end

/-! ### arc/Minor -/
section
/-! The minor arcs. -/

namespace A359.Arc
open Finset A359

/-- the last controlled index for small `u` -/
lemma find_index {n : ℕ} {u : ℝ} (h1 : 2.6 ≤ (q (n+1) : ℝ) * u) (h2 : 1583 * u < 2.6) :
    ∃ i, 248 ≤ i ∧ i + 1 ≤ n ∧ (q (i+1) : ℝ) * u ≤ 2.6 ∧ 2.6 ≤ (q (i+2) : ℝ) * u := by
  classical
  have ex : ∃ j, 2.6 ≤ (q j : ℝ) * u := ⟨n+1, h1⟩
  have hu : 0 < u := by
    by_contra h
    have : (0:ℝ) ≤ q (n+1) := by positivity
    nlinarith
  have hj := Nat.find_spec ex
  have hle := Nat.find_min' ex h1
  have hmin := fun m => Nat.find_min ex (m := m)
  set j := Nat.find ex
  have h3 : 249 < j := by
    by_contra h
    have a : (q j : ℝ) ≤ 1583 := by
      have := q_mono (not_lt.mp h); rw [q_249] at this; exact_mod_cast this
    nlinarith
  refine ⟨j-2, by omega, by omega, ?_, ?_⟩
  · exact (not_le.mp (hmin (j-2+1) (by omega))).le
  · rw [show j-2+2 = j by omega]; exact hj

theorem minor (hF : Facts) : Minor := by
  intro n hn t ht1 ht2
  have hn' : 1498 ≤ n := hn
  have hq : (0:ℝ) < q (n+1) := by exact_mod_cast q_pos _
  have pi3 := Real.pi_gt_three
  -- reduce to t ≥ 0
  have habs : ‖F n t‖ = ‖F n |t|‖ := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [F_neg]
  rw [habs]
  set s := |t|
  rw [div_le_iff₀ hq] at ht1
  rcases le_or_gt s (Real.pi/2) with h | h
  · have hu : 0 ≤ s := abs_nonneg t
    rcases le_or_gt 2.6 (1583 * s) with g | g
    · exact case_two hn g h fun _ => rfl
    · obtain ⟨i, i1, i2, i3, i4⟩ := find_index (n := n) (by linarith) g
      exact case_one_near hF hn i1 (by omega) hu i3 i4 fun _ _ _ => le_rfl
  · obtain ⟨u, hu⟩ : ∃ u, u = Real.pi - s := ⟨_, rfl⟩
    have hs : s = Real.pi - u := by linarith
    have h5 : 2.6 ≤ (q (n+1) : ℝ) * u := by
      have : 2.6 / (q (n+1) : ℝ) ≤ u := by linarith
      rw [div_le_iff₀ hq] at this; linarith
    have hu0 : 0 ≤ u := by
      by_contra h; nlinarith
    rw [hs]
    rcases le_or_gt 2.6 (1583 * u) with g | g
    · refine case_two hn g (by linarith) fun e => ?_
      rw [show (e:ℝ) * (Real.pi - u) = e * Real.pi - e * u by ring, Real.cos_nat_mul_pi_sub, abs_mul]
      simp
    · obtain ⟨i, i1, i2, i3, i4⟩ := find_index h5 g
      rcases lt_or_ge i n0 with k | k
      · have k' : i < 1498 := k
        refine case_one_near hF hn i1 (by omega) hu0 i3 i4 fun K hK hK' => ?_
        have a : (q (K-1) : ℝ) ≤ q (i+1) := by exact_mod_cast q_mono (by omega)
        exact near_pi_le hK (by omega) hu0 (by nlinarith)
      · exact case_one_far hF k (by omega) hu0 i3 i4

end A359.Arc
end

/-! ### arc/Large2 -/
section
/-! `large2`: hypothesis `large` of `A359.target2` from the local limit theorem. -/

namespace A359.Arc
open Finset Polynomial A359

/-- lower bound of `exp(-x^2/2)` without the exponential -/
lemma exp_lower {x r : ℝ} (h : x ^ 2 ≤ r) : 1 - r / 2 ≤ Real.exp (-x ^ 2 / 2) := by
  have := Real.add_one_le_exp (-x ^ 2 / 2)
  linarith

/-- if the Gaussian is at least 0.8555 then |x| ≤ 0.56 -/
lemma exp_local {x : ℝ} (h : 0.8555 ≤ Real.exp (-x ^ 2 / 2)) : |x| ≤ 0.56 := by
  by_contra hc
  push Not at hc
  have h1 : (0.3136 : ℝ) ≤ x ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h2 : Real.exp (-x ^ 2 / 2) ≤ Real.exp (-0.1568) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (1.169 : ℝ) ≤ Real.exp 0.1568 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 0.1568) (by norm_num)
    norm_num at this ⊢
    linarith
  have h4 : Real.exp (-0.1568) * Real.exp 0.1568 = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (-0.1568)]

/-- curvature main term on |x| ≤ 0.72 -/
lemma curv_center {x : ℝ} (h : |x| ≤ 0.72) :
    1.4 ≤ 4 * (1 - x ^ 2) * Real.exp (-x ^ 2 / 2) := by
  have h1 : x ^ 2 ≤ 0.5184 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h2 := exp_lower h1
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

/-- curvature main term everywhere -/
lemma curv_all (x : ℝ) : -4 ≤ 4 * (1 - x ^ 2) * Real.exp (-x ^ 2 / 2) := by
  have h1 := Real.add_one_le_exp (x ^ 2 / 2 - 1)
  have h2 : Real.exp (x ^ 2 / 2 - 1) * Real.exp (-x ^ 2 / 2) = Real.exp (-1) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have h5 := Real.add_one_le_exp (1:ℝ)
    have h6 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1)]
  nlinarith [Real.exp_pos (-x ^ 2 / 2)]

/-- telescoping: negative step-2 second differences push two far points inward -/
lemma telescope (g : ℤ → ℝ) (j : ℤ) (r : ℕ)
    (h : ∀ t : ℕ, t ≤ r → g (j + 2 * t) + g (j + 2 * t + 4) - 2 * g (j + 2 * t + 2) < 0) :
    g j + g (j + 2 * r + 4) < g (j + 2) + g (j + 2 * r + 2) := by
  induction r with
  | zero =>
    have := h 0 le_rfl
    simp only [Nat.cast_zero, mul_zero, add_zero] at this ⊢
    linarith
  | succ r ih =>
    have h1 := ih fun t ht => h t (by omega)
    have h2 := h (r+1) le_rfl
    have e1 : j + 2 * ((r + 1 : ℕ) : ℤ) = j + 2 * r + 2 := by push_cast; ring
    rw [e1] at h2 ⊢
    have e2 : j + 2 * (r:ℤ) + 2 + 2 = j + 2 * r + 4 := by ring
    rw [e2] at h2 ⊢
    linarith

section
variable {n : ℕ}

lemma a_nonneg (n : ℕ) (j : ℤ) : 0 ≤ a n j := by
  unfold a b
  have := (mass_pos n).le
  split_ifs <;> positivity

lemma a_le (hU : U n) (j : ℤ) : a n j ≤ 1.07 := by
  have h := (abs_le.mp (hU.U1 j)).2
  have h2 : Real.exp (-(z n j) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z n j)])
  linarith

lemma dd_all (hU : U n) (j : ℤ) :
    V n * (a n j + a n (j+4) - 2 * a n (j+2)) ≤ 5.1 := by
  have h := (abs_le.mp (hU.U2 j)).2
  have := curv_all (z n (j+2))
  linarith

lemma dd_near (hU : U n) (j : ℤ) (hz : |z n (j+2)| ≤ 0.72) :
    V n * (a n j + a n (j+4) - 2 * a n (j+2)) ≤ -0.3 := by
  have h := (abs_le.mp (hU.U2 j)).2
  have := curv_center hz
  linarith

/-- the normalised coefficients of `c` -/
noncomputable def T (n : ℕ) (x : ℤ) : ℝ := ∑ i ∈ range (n+2), a n (x - q i)

lemma T_eq (n j : ℕ) :
    ((B n * ∑ i ∈ range (n+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i).coeff j : ℝ) * w n = T n j := by
  unfold T
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Nat.cast_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [a_eq, ← b_shift]; rfl

lemma ratio_bounds (hF : Facts) (hn : n0 ≤ n) {i : ℕ} (hi : i ∈ range (n+2)) :
    0 ≤ (q i : ℝ) / Real.sqrt (V n) ∧ (q i : ℝ) / Real.sqrt (V n) ≤ 0.16 := by
  have hs : 0 < Real.sqrt (V n) := by linarith [sqrt_ge hF hn]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs]
  have h1 : (q i : ℝ) ≤ q (n+1) := by
    exact_mod_cast q_mono (by have := mem_range.mp hi; omega)
  exact h1.trans (q_le_sqrt hF hn)

lemma z_sub (n : ℕ) (x : ℤ) (i : ℕ) :
    z n ((x - q i : ℤ) : ℝ) = z n x - (q i : ℝ) / Real.sqrt (V n) := by
  unfold z; push_cast; ring

/-- far from the centre `T` is small -/
lemma T_far (hF : Facts) (hU : U n) (hn : n0 ≤ n) (x : ℤ) (hx : 0.64 < |z n x - 0.08|) :
    T n x ≤ 0.9255 * ((n : ℝ) + 2) := by
  have : T n x ≤ ∑ i ∈ range (n+2), (0.9255 : ℝ) := by
    refine sum_le_sum fun i hi => ?_
    have h := (abs_le.mp (hU.U1 (x - q i))).2
    obtain ⟨r0, r1⟩ := ratio_bounds hF hn hi
    have h2 : Real.exp (-(z n ((x - q i : ℤ) : ℝ)) ^ 2 / 2) ≤ 0.8555 := by
      by_contra hc
      have h3 := exp_local (not_le.mp hc).le
      rw [z_sub] at h3
      rcases lt_abs.mp hx with h4 | h4
      · have := (abs_le.mp h3).2; linarith
      · have := (abs_le.mp h3).1; linarith
    linarith
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- near the centre `T` is large -/
lemma T_near (hF : Facts) (hU : U n) (hn : n0 ≤ n) (x : ℤ) (hx : |z n x - 0.08| ≤ 0.001) :
    0.9267 * ((n : ℝ) + 2) ≤ T n x := by
  have : ∑ i ∈ range (n+2), (0.9267 : ℝ) ≤ T n x := by
    refine sum_le_sum fun i hi => ?_
    have h := (abs_le.mp (hU.U1 (x - q i))).1
    obtain ⟨r0, r1⟩ := ratio_bounds hF hn hi
    have h2 : (z n ((x - q i : ℤ) : ℝ)) ^ 2 ≤ 0.0066 := by
      rw [z_sub]
      obtain ⟨h3, h4⟩ := abs_le.mp hx
      nlinarith
    have := exp_lower h2
    linarith
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- an integer point of given parity within 1 of the centre -/
lemma exists_center (hF : Facts) (hn : n0 ≤ n) (e : ℝ) (he : 0 ≤ e) (r : ℕ) :
    ∃ i : ℕ, i % 2 = r % 2 ∧ |z n (i : ℤ) - e| ≤ 0.001 := by
  have hs := sqrt_ge hF hn
  have hmu := mu_nonneg n
  set y : ℝ := mu n + e * Real.sqrt (V n) with hy
  have hy0 : 0 ≤ y := by positivity
  set k : ℕ := ⌊y / 2⌋₊
  have h1 : (k : ℝ) ≤ y / 2 := Nat.floor_le (by positivity)
  have h2 : y / 2 < k + 1 := Nat.lt_floor_add_one _
  refine ⟨2 * k + r % 2, by omega, ?_⟩
  have h4 : ((r % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : r % 2 ≤ 1)
  have h5 : (0:ℝ) ≤ ((r % 2 : ℕ) : ℝ) := by positivity
  generalize r % 2 = d at h4 h5 ⊢
  have h3 : z n ((2 * k + d : ℕ) : ℤ) - e =
      ((2 * k + d : ℝ) - y) / Real.sqrt (V n) := by
    unfold z; rw [hy]; field_simp; push_cast; ring
  rw [h3, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (V n)), div_le_iff₀ (by linarith)]
  rw [abs_le]; constructor <;> linarith

end

theorem large2 (hF : Facts) (hU : ∀ n, n0 ≤ n → U n) : ∀ m, n0 ≤ m →
    let u : ℕ[X] := B m
    let c := u * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)
    let f := fun (s j : ℕ) => c.coeff j + (u * X^s).coeff j
    let live := fun j => ∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, f s i ≤ f s j
    ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k → live j → live k →
      ∀ s : ℕ, f s j + f s k < f s (j+2) + f s (k-2) := by
  intro m hm u c f live j k hp hjk lj lk s
  have hw := w_pos hF hm
  have hV := V_pos hF hm
  have um := hU m hm
  have hN : (1498 : ℝ) ≤ m := by exact_mod_cast hm
  -- normalised f
  have hf : ∀ s x : ℕ, (f s x : ℝ) * w m = T m x + a m ((x : ℤ) - s) := by
    intro s x
    have e1 : (f s x : ℝ) = (c.coeff x : ℝ) + ((u * X^s).coeff x : ℝ) := by
      simp only [f]; push_cast; rfl
    rw [e1, add_mul, a_eq, b_shift]
    rw [show (c.coeff x : ℝ) * w m = T m x from T_eq m x]
  have loc : ∀ x : ℕ, live x → |z m (x : ℤ) - 0.08| ≤ 0.64 := by
    intro x lx
    by_contra hc
    have h1 := T_far hF um hm x (not_le.mp hc)
    obtain ⟨i, hi, hz⟩ := exists_center hF hm 0.08 (by norm_num) x
    have h2 := T_near hF um hm i hz
    obtain ⟨s, hs⟩ := lx i hi
    have h3 : (f s i : ℝ) * w m ≤ (f s x : ℝ) * w m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hw.le
    rw [hf, hf] at h3
    have h4 := a_nonneg m ((i:ℤ) - s)
    have h5 := a_le um ((x:ℤ) - s)
    linarith
  obtain ⟨j1, j2⟩ := abs_le.mp (loc j lj)
  obtain ⟨k1, k2⟩ := abs_le.mp (loc k lk)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = j + 2 * r + 4 := ⟨(k - j - 4) / 2, by omega⟩
  have hs : 0 < Real.sqrt (V m) := Real.sqrt_pos.mpr hV
  have key := telescope (fun x => T m x + a m (x - s)) j r (by
    intro t ht
    have near : ∀ i ∈ range (m+2),
        V m * (a m ((j:ℤ) + 2 * t - q i) + a m ((j:ℤ) + 2 * t + 4 - q i)
          - 2 * a m ((j:ℤ) + 2 * t + 2 - q i)) ≤ -0.3 := by
      intro i hi
      have h := dd_near um ((j:ℤ) + 2 * t - q i) (by
        obtain ⟨r0, r1⟩ := ratio_bounds hF hm hi
        have e : z m ((((j:ℤ) + 2 * t - q i : ℤ) : ℝ) + 2) =
            z m (j:ℤ) + (2 * t + 2) / Real.sqrt (V m) - (q i : ℝ) / Real.sqrt (V m) := by
          unfold z; push_cast; ring
        have e2 : z m ((j + 2 * r + 4 : ℕ) : ℤ) =
            z m (j:ℤ) + (2 * r + 4) / Real.sqrt (V m) := by
          unfold z; push_cast; ring
        have e3 : (2 * (t:ℝ) + 2) / Real.sqrt (V m) ≤ (2 * r + 4) / Real.sqrt (V m) := by
          have : (t:ℝ) ≤ r := by exact_mod_cast ht
          gcongr; linarith
        have e4 : 0 ≤ (2 * (t:ℝ) + 2) / Real.sqrt (V m) := by positivity
        rw [e2] at k2
        rw [e, abs_le]; constructor <;> linarith)
      have e1 : (j:ℤ) + 2 * t - q i + 4 = (j:ℤ) + 2 * t + 4 - q i := by ring
      have e2 : (j:ℤ) + 2 * t - q i + 2 = (j:ℤ) + 2 * t + 2 - q i := by ring
      rw [e1, e2] at h; exact h
    have h1 := sum_le_sum near
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul] at h1
    have h2 := dd_all um ((j:ℤ) + 2 * t - s)
    have e1 : (j:ℤ) + 2 * t - s + 4 = (j:ℤ) + 2 * t + 4 - s := by ring
    have e2 : (j:ℤ) + 2 * t - s + 2 = (j:ℤ) + 2 * t + 2 - s := by ring
    rw [e1, e2] at h2
    push_cast at h1
    have h3 : V m * ((T m ((j:ℤ) + 2 * t) + a m ((j:ℤ) + 2 * t - s))
        + (T m ((j:ℤ) + 2 * t + 4) + a m ((j:ℤ) + 2 * t + 4 - s))
        - 2 * (T m ((j:ℤ) + 2 * t + 2) + a m ((j:ℤ) + 2 * t + 2 - s))) < 0 := by
      unfold T
      nlinarith
    by_contra hc
    exact absurd h3 (not_lt.mpr (mul_nonneg hV.le (not_lt.mp hc))))
  have c1 : ((j + 2 * r + 4 : ℕ) : ℤ) = (j:ℤ) + 2 * r + 4 := by push_cast; ring
  have c2 : ((j + 2 * r + 4 - 2 : ℕ) : ℤ) = (j:ℤ) + 2 * r + 2 := by omega
  have c3 : ((j + 2 : ℕ) : ℤ) = (j:ℤ) + 2 := by push_cast; ring
  have fin : ((f s j : ℝ) + f s (j + 2 * r + 4)) * w m
      < ((f s (j+2) : ℝ) + f s (j + 2 * r + 4 - 2)) * w m := by
    rw [add_mul, add_mul, hf, hf, hf, hf, c1, c2, c3]
    exact key
  exact_mod_cast lt_of_mul_lt_mul_right fin hw.le

end A359.Arc
end

/-! ### fin/v2/All -/
section
/-! Packed-lane engine for the finite rows: definitions only. A row of coefficients is one number with 92 bits per lane. -/

namespace A359.Fin

/-- lane modulus `2^92` and guard bit `2^91` -/
def BB : ℕ := 4951760157141521099596496896
def HB : ℕ := 2475880078570760549798248448

/-- one row of the table: prime, lanes dropped, bits dropped, start of the window -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- packed sum of the first primes, one prime more -/
noncomputable def nS (S p : ℕ) : ℕ := Nat.add S (Nat.shiftLeft 1 (Nat.mul 92 p))

/-- multiply by the next factor, drop `t` lanes and `e` bits per lane (`M` has a one in every lane) -/
noncomputable def stp (M A S t e : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.mul A S) (Nat.add (Nat.mul 92 t) e))
    (Nat.mul M (Nat.sub (Nat.pow 2 (Nat.sub 92 e)) 1))

noncomputable def runA (M : ℕ) (l : List Row) : ℕ → ℕ → ℕ :=
  List.rec (fun A _ => A) (fun r _ ih A S => ih (stp M A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1)) l

noncomputable def runS (l : List Row) : ℕ → ℕ :=
  List.rec (fun S => S) (fun r _ ih S => ih (nS S r.1)) l

/-- `l` lanes equal to one, cut from `Rb` which has `2^21` -/
noncomputable def rp (Rb l : ℕ) : ℕ := Nat.shiftRight Rb (Nat.mul 92 (Nat.sub 2097152 l))

/-- all lanes of `Y` under `R` are at most `c` -/
noncomputable def cbd (Y R c : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add Y (Nat.mul (Nat.sub (Nat.sub HB 1) c) R)) (Nat.mul HB R)) 0

/-- the lanes of `Y` under `R'` are at most those of `X` -/
noncomputable def cmp (X Y R R' : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add X (Nat.mul HB R)) Y) (Nat.mul HB R')) (Nat.mul HB R')

/-- products of the primes up to 113 and up to 7 -/
def PP : ℕ := 31610054640417607788145206291543662493274686990

/-- for `7 ≤ p`: `q` is the first prime after `p` (gcd with the product of the small primes) -/
noncomputable def pch (P p q : ℕ) : Bool :=
  and (Nat.beq (Nat.gcd q P) 1)
    (Nat.rec true (fun i b => and b (Nat.ble 2 (Nat.gcd (Nat.succ (Nat.add p i)) P))) (Nat.sub (Nat.sub q p) 1))
noncomputable def pchk (p q : ℕ) : Bool :=
  and (Nat.ble (Nat.succ p) q) <|
  or (and (Nat.ble 7 p) (and (Nat.ble q 120) (pch 210 p q)))
    (and (Nat.ble 113 p) (and (Nat.ble q 16128) (pch PP p q)))

noncomputable def mid (w Lw : ℕ) : ℕ :=
  Nat.sub (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.div Lw 2))) BB)
    (Nat.sub (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.div Lw 2))) BB)
      (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.add (Nat.div Lw 2) 1))) BB))

noncomputable def nE (k E e : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul k E) (Nat.mul 2 (Nat.sub (Nat.pow 2 e) 1))) (Nat.pow 2 e)
noncomputable def nF (k F e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul k F) (Nat.pow 2 e)) 1
noncomputable def nm (a : ℕ) : ℕ := Nat.add a (Nat.div a 16)
noncomputable def win (A l Lw : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight A (Nat.mul 92 l)) (Nat.shiftLeft 1 (Nat.mul 92 Lw))
noncomputable def gapX (m E e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul 2 (Nat.add m E)) (Nat.pow 2 e)) 1
noncomputable def gapY (F e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul 2 F) (Nat.pow 2 e)) 1

/-- the product fits: nothing is lost by dropping lanes, no lane overflows -/
noncomputable def okT (T L t k m e : ℕ) : Bool :=
  and (Nat.beq (Nat.mod T (Nat.shiftLeft 1 (Nat.mul 92 t))) 0) <|
  and (Nat.beq (Nat.shiftRight T (Nat.mul 92 (Nat.add L t))) 0) <|
  and (Nat.ble (Nat.succ (Nat.mul k m)) BB) <|
  and (Nat.ble e 92) (Nat.ble L 2097152)

/-- `A` is the new row, `w` its window, `a` the smaller of the two middle lanes; `E'`, `X`, `Y` the error terms -/
noncomputable def okR (Rb L Lw Lh A w a l mb E' X Y : ℕ) : Bool :=
  and (Nat.ble (Nat.mul 4 mb) HB) <|
  and (Nat.ble (Nat.add (Nat.mul 2 mb) (Nat.add (Nat.mul 2 E') (Nat.add Y 1))) HB) <|
  and (Nat.ble (Nat.add E' (Nat.add X 1)) a) <|
  and (Nat.ble (Nat.succ (nm a)) HB) <|
  and (Nat.ble L (Nat.add l (Nat.add Lw Lh))) <|
  and (Nat.ble l 2097152) <| and (Nat.ble Lw 2097152) <| and (Nat.ble Lh 2097152) <| and (Nat.ble 4 Lw) <|
  and (cbd w (rp Rb Lw) (nm a)) <|
  and (cmp (Nat.add (Nat.shiftRight w 92) (Nat.shiftRight w 184))
    (Nat.add (Nat.add w (Nat.shiftRight w 276)) (Nat.mul (Nat.add (Nat.mul 2 E') (Nat.add Y 1)) (rp Rb Lw)))
    (rp Rb Lw) (rp Rb (Nat.sub Lw 3))) <|
  and (cbd A (rp Rb l) (Nat.sub a (Nat.add E' (Nat.add X 1))))
    (cbd (Nat.shiftRight A (Nat.mul 92 (Nat.add l Lw))) (rp Rb Lh) (Nat.sub a (Nat.add E' (Nat.add X 1))))

/-- one row with all its checks; the old row is number `n`, so the new factor has `k = n + 3` terms -/
noncomputable def okRow (Rb L Lw Lh A S p n E m F q t e l : ℕ) : Bool :=
  and (pchk p q) <|
  and (okT (Nat.mul A S) L t (Nat.add n 3) m e)
    (okR Rb L Lw Lh (stp (rp Rb L) A S t e) (win (stp (rp Rb L) A S t e) l Lw)
      (mid (win (stp (rp Rb L) A S t e) l Lw) Lw) l
      (Nat.div (Nat.mul (Nat.add n 3) m) (Nat.pow 2 e)) (nE (Nat.add n 3) E e) (gapX m E e) (gapY F e))

/-- the final test of a chunk: the stored numbers `Af`, `Sf` and the bounds for the next chunk -/
noncomputable def okEnd (Af Sf pf nf Ef mf Ff A S p n E m F : ℕ) : Bool :=
  and (Nat.beq A Af) <| and (Nat.beq S Sf) <| and (Nat.beq p pf) <| and (Nat.beq n nf) <|
  and (Nat.ble E Ef) <| and (Nat.ble m mf) (Nat.ble F Ff)

noncomputable def chk (Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (rows : List Row) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun A S p n E m F => okEnd Af Sf pf nf Ef mf Ff A S p n E m F)
    (fun r _ ih A S p n E m F =>
      and (okRow Rb L Lw Lh A (nS S r.1) p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2)
        (ih (stp (rp Rb L) A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1) r.1 (Nat.succ n)
          (nE (Nat.add n 3) E r.2.2.1)
          (nm (mid (win (stp (rp Rb L) A (nS S r.1) r.2.1 r.2.2.1) r.2.2.2 Lw) Lw))
          (nF (Nat.add n 3) F r.2.2.1))) rows

/-- a new bound `F` for the four-term differences of the whole row -/
noncomputable def phk (Rb L A E m f F : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight A (Nat.mul 92 (Nat.sub L 3))) 0) <|
  and (Nat.ble 3 L) <| and (Nat.ble L 2097152) <|
  and (Nat.ble (Nat.succ (Nat.add (Nat.mul 2 m) f)) HB) <|
  and (Nat.ble (Nat.add f (Nat.mul 2 E)) F) <|
  and (cmp (Nat.add (Nat.add (Nat.shiftLeft A 276) A) (Nat.mul f (rp Rb L)))
    (Nat.add (Nat.shiftRight (Nat.shiftLeft A 276) 92) (Nat.shiftRight (Nat.shiftLeft A 276) 184)) (rp Rb L) (rp Rb L))
    (cmp (Nat.add (Nat.add (Nat.shiftRight (Nat.shiftLeft A 276) 92) (Nat.shiftRight (Nat.shiftLeft A 276) 184))
      (Nat.mul f (rp Rb L))) (Nat.add (Nat.shiftLeft A 276) A) (rp Rb L) (rp Rb L))

/-! Blocks: several rows with one product. `D` holds the lanes of the exact product near the window. -/

/-- a block: its primes, lanes dropped, bits dropped, start of the window, sum of its primes, bounds for the
lanes inside and outside the window of the row it starts from -/
abbrev Block := List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def pS (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ P => P) (fun p _ ih S P => ih (nS S p) (Nat.mul P (nS S p))) l
noncomputable def lS (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun S => S) (fun p _ ih S => ih (nS S p)) l

/-- the row the block starts from: length, lanes inside the window at most `m1`, outside at most `th` -/
noncomputable def okS (Rb L Lw Lh A l m m1 th : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight A (Nat.mul 92 L)) 0) <|
  and (Nat.ble L (Nat.add l (Nat.add Lw Lh))) <|
  and (Nat.ble l 2097152) <| and (Nat.ble Lw 2097152) <| and (Nat.ble Lh 2097152) <|
  and (Nat.ble m HB) <| and (Nat.ble (Nat.succ m1) HB) <| and (Nat.ble th m1) <|
  and (cbd (win A l Lw) (rp Rb Lw) m1) <|
  and (cbd A (rp Rb l) th) (cbd (Nat.shiftRight A (Nat.mul 92 (Nat.add l Lw))) (rp Rb Lh) th)

/-- one window: `mb` bounds the lanes, four-term differences above `d`, middle lanes above `out` -/
noncomputable def okW (Rb Lx w mb d out : ℕ) : Bool :=
  and (Nat.ble (Nat.add (Nat.mul 2 mb) d) HB) <| and (Nat.ble 1 d) <|
  and (Nat.ble 4 Lx) <| and (Nat.ble Lx 2097152) <|
  and (Nat.ble (Nat.succ out) (mid w Lx))
    (cmp (Nat.add (Nat.shiftRight w 92) (Nat.shiftRight w 184))
      (Nat.add (Nat.add w (Nat.shiftRight w 276)) (Nat.mul d (rp Rb Lx))) (rp Rb Lx) (rp Rb (Nat.sub Lx 3)))

noncomputable def okB (Rb Lw Q E m1 th F : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ _ _ _ _ _ => true)
    (fun p' _ ih D S p n K q =>
      and (pchk p p') <| and (Nat.ble (Nat.add q p') Q) <|
      and (okW Rb (Nat.add Lw (Nat.add q p')) (win (Nat.mul D (nS S p')) Q (Nat.add Lw (Nat.add q p')))
          (Nat.mul (Nat.mul K (Nat.add n 3)) m1)
          (Nat.succ (Nat.add (Nat.mul 2 (Nat.mul (Nat.mul K (Nat.add n 3)) E)) (Nat.mul 2 (Nat.mul K F))))
          (Nat.add (Nat.mul (Nat.mul K (Nat.add n 3)) (Nat.add th E)) (Nat.mul 2 (Nat.mul K (Nat.add m1 E)))))
        (ih (Nat.mul D (nS S p')) (nS S p') p' (Nat.succ n) (Nat.mul K (Nat.add n 3)) (Nat.add q p'))) l

noncomputable def lp (l : List ℕ) (p : ℕ) : ℕ := List.rec (fun p => p) (fun p' _ ih _ => ih p') l p
noncomputable def lK (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ K => K) (fun _ _ ih n K => ih (Nat.succ n) (Nat.mul K (Nat.add n 3))) l
noncomputable def lN (l : List ℕ) : ℕ → ℕ := List.rec (fun n => n) (fun _ _ ih n => ih (Nat.succ n)) l

noncomputable def okBlock (Rb L Lw Lh A S p n E m F : ℕ) (b : List ℕ) (t e l Q m1 th : ℕ) : Bool :=
  and (okS Rb L Lw Lh A l m m1 th) <| and (Nat.ble Q l) <|
  and (okB Rb Lw Q E m1 th F b (win A (Nat.sub l Q) (Nat.add Q (Nat.add Lw Q))) S p n 1 0)
    (okT (Nat.mul A (pS b S 1)) L t (lK b n 1) m1 e)

/-- the stored rows of a chunk of blocks -/
noncomputable def runB (M : ℕ) (l : List Block) : ℕ → ℕ → ℕ :=
  List.rec (fun A _ => A) (fun b _ ih A S => ih (stp M A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S)) l
noncomputable def rlS (l : List Block) : ℕ → ℕ :=
  List.rec (fun S => S) (fun b _ ih S => ih (lS b.1 S)) l

noncomputable def chb (Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (bs : List Block) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun A S p n E m F => okEnd Af Sf pf nf Ef mf Ff A S p n E m F)
    (fun b _ ih A S p n E m F =>
      and (okBlock Rb L Lw Lh A S p n E m F b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2)
        (ih (stp (rp Rb L) A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S) (lp b.1 p) (lN b.1 n)
          (nE (lK b.1 n 1) E b.2.2.1)
          (Nat.div (Nat.mul (lK b.1 n 1) b.2.2.2.2.2.1) (Nat.pow 2 b.2.2.1))
          (nF (lK b.1 n 1) F b.2.2.1))) bs

/-- repunit by doubling -/
noncomputable def dbl (k : ℕ) : ℕ :=
  Nat.rec 1 (fun i r => Nat.add r (Nat.mul r (Nat.rec BB (fun _ q => Nat.mul q q) i))) k

end A359.Fin

/-! Lanes of a packed number: `ln A i` is lane `i`. Soundness of the packed operations. -/

namespace A359.Fin
open Finset

noncomputable def ln (A i : ℕ) : ℕ := A / BB ^ i % BB
def Rep (L : ℕ) : ℕ := ∑ i ∈ range L, BB ^ i

theorem BB_pos : 0 < BB := by decide
theorem BB_eq : BB = 2 ^ 92 := by decide
theorem HB_eq : HB = 2 ^ 91 := by decide
theorem BB_two : BB = HB + HB := by decide
theorem ln_zero_right (A : ℕ) : ln A 0 = A % BB := by simp [ln]
theorem ln_succ (A i : ℕ) : ln A (i+1) = ln (A / BB) i := by
  simp only [ln, pow_succ', Nat.div_div_eq_div_mul]
theorem ln_shr (A t i : ℕ) : ln (A / BB ^ t) i = ln A (t+i) := by
  simp only [ln, Nat.div_div_eq_div_mul, pow_add]
theorem ln_nil (i : ℕ) : ln 0 i = 0 := by simp [ln]

theorem ln_add (i : ℕ) : ∀ X Y : ℕ, (∀ j, ln X j + ln Y j < BB) → ln (X+Y) i = ln X i + ln Y i := by
  induction i with
  | zero =>
    intro X Y h
    have := h 0
    simp only [ln_zero_right] at *
    exact Nat.add_mod_of_add_mod_lt this
  | succ i ih =>
    intro X Y h
    have h0 := h 0
    simp only [ln_zero_right] at h0
    simp only [ln_succ]
    rw [Nat.add_div_eq_of_add_mod_lt h0]
    exact ih _ _ (fun j => by have := h (j+1); simpa only [ln_succ] using this)

theorem ln_mul_pow (X t i : ℕ) : ln (X * BB ^ t) i = if t ≤ i then ln X (i - t) else 0 := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← ln_shr, Nat.mul_div_cancel _ (pow_pos BB_pos t)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp h)
    have e : X * BB ^ (i+d+1) = (X * BB ^ d * BB) * BB ^ i := by ring
    rw [ln, e, Nat.mul_div_cancel _ (pow_pos BB_pos i), Nat.mul_mod_left]

theorem le_of_ln : ∀ Y X : ℕ, (∀ i, ln Y i ≤ ln X i) → Y ≤ X := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X h
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · omega
    have hd : Y / BB < Y := Nat.div_lt_self h0 (by decide)
    have h1 := ih _ hd (X / BB) (fun i => by simpa only [ln_succ] using h (i+1))
    have h2 := h 0
    simp only [ln_zero_right] at h2
    calc Y = BB * (Y / BB) + Y % BB := (Nat.div_add_mod _ _).symm
      _ ≤ BB * (X / BB) + X % BB := Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
      _ = X := Nat.div_add_mod _ _

theorem ln_sub (X Y : ℕ) (h : ∀ i, ln Y i ≤ ln X i) (i : ℕ) : ln (X - Y) i = ln X i - ln Y i := by
  induction i generalizing X Y with
  | zero =>
    have h2 := h 0
    simp only [ln_zero_right] at *
    have h1 : Y / BB ≤ X / BB := le_of_ln _ _ (fun i => by simpa only [ln_succ] using h (i+1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have eX := Nat.div_add_mod X BB
    have eY := Nat.div_add_mod Y BB
    have hlt := Nat.mod_lt X BB_pos
    have e : X - Y = (X % BB - Y % BB) + BB * d := by
      rw [hd, Nat.mul_add] at eX
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h2 := h 0
    simp only [ln_zero_right] at h2
    have h1 : Y / BB ≤ X / BB := le_of_ln _ _ (fun i => by simpa only [ln_succ] using h (i+1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have eX := Nat.div_add_mod X BB
    have eY := Nat.div_add_mod Y BB
    have hlt := Nat.mod_lt X BB_pos
    have e : X - Y = (X % BB - Y % BB) + BB * d := by
      rw [hd, Nat.mul_add] at eX
      omega
    have e2 : (X - Y) / BB = X / BB - Y / BB := by
      rw [e, Nat.add_mul_div_left _ _ BB_pos, Nat.div_eq_of_lt (by omega)]
      omega
    simp only [ln_succ]
    rw [e2]
    exact ih _ _ (fun j => by simpa only [ln_succ] using h (j+1))

theorem ln_const (c i : ℕ) (hc : c < BB) : ln c i = if i = 0 then c else 0 := by
  cases i with
  | zero => simp [ln_zero_right, Nat.mod_eq_of_lt hc]
  | succ i => rw [ln_succ, Nat.div_eq_of_lt hc, ln_nil]; simp

theorem ln_rep (c L i : ℕ) (hc : c < BB) : ln (c * Rep L) i = if i < L then c else 0 := by
  induction L generalizing i with
  | zero => simp [Rep, ln_nil]
  | succ L ih =>
    have e : c * Rep (L+1) = c * Rep L + c * BB ^ L := by
      rw [Rep, sum_range_succ, mul_add, Rep]
    have h2 : ∀ j, ln (c * BB ^ L) j = if j = L then c else 0 := by
      intro j
      rw [ln_mul_pow, ln_const _ _ hc]
      split_ifs <;> first | rfl | omega
    rw [e, ln_add _ _ _ (fun j => ?_), ih, h2]
    · split_ifs <;> omega
    · rw [ih, h2]; split_ifs <;> omega

theorem ln_land (X Y i : ℕ) : ln (X &&& Y) i = ln X i &&& ln Y i := by
  simp only [ln, BB_eq, ← pow_mul]
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem ln_mod (X L i : ℕ) : ln (X % BB ^ L) i = if i < L then ln X i else 0 := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : BB ^ (i+d+1) = BB ^ i * (BB * BB ^ d) := by ring
    rw [ln, e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ln]
  · rw [ln, Nat.div_eq_of_lt, Nat.zero_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (pow_pos BB_pos _)) (Nat.pow_le_pow_right BB_pos (not_lt.mp h))

theorem ln_round (X L e i : ℕ) (he : e ≤ 92) :
    ln ((X / 2 ^ e) &&& (Rep L * (2 ^ (92 - e) - 1))) i = if i < L then ln X i / 2 ^ e else 0 := by
  have hp : 2 ^ (92-e) ≤ 2 ^ 92 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 0 < 2 ^ (92-e) := by positivity
  have hB : (2:ℕ) ^ e * 2 ^ (92-e) = BB := by rw [← pow_add, BB_eq]; congr 1; omega
  rw [ln_land, mul_comm, ln_rep _ _ _ (by rw [BB_eq]; omega)]
  split_ifs with h
  · have r : ∀ y, y % BB / 2^e = y / 2^e % 2^(92-e) := by
      intro y; rw [← hB, Nat.mod_mul_right_div_self]
    rw [Nat.and_two_pow_sub_one_eq_mod, ln, ln, r, Nat.div_div_eq_div_mul, mul_comm (2^e) (BB^i),
      ← Nat.div_div_eq_div_mul]
    exact Nat.mod_mod_of_dvd _ (Dvd.intro _ (by rw [mul_comm]; exact hB))
  · simp

theorem guard (v : ℕ) (h : v < BB) : v &&& HB = if HB ≤ v then HB else 0 := by
  rw [HB_eq, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rw [BB_two, HB_eq] at h
  split_ifs with h1
  · have : v / 2 ^ 91 = 1 := by omega
    rw [this]; decide
  · have : v / 2 ^ 91 = 0 := by omega
    rw [this]; decide

theorem Rep_add (a l : ℕ) : Rep (a+l) = Rep a + BB ^ a * Rep l := by
  simp only [Rep, sum_range_add, mul_sum, pow_add]

theorem Rep_lt (a : ℕ) : Rep a < BB ^ a := by
  induction a with
  | zero => simp [Rep]
  | succ a ih =>
    have e : Rep (a+1) = Rep a + BB ^ a := by rw [Rep, sum_range_succ, Rep]
    have : 2 ≤ BB := by decide
    calc Rep (a+1) < BB ^ a * 2 := by omega
      _ ≤ BB ^ a * BB := Nat.mul_le_mul_left _ this
      _ = BB ^ (a+1) := (pow_succ _ _).symm

theorem two_pow_60 (t : ℕ) : 2 ^ (92 * t) = BB ^ t := by rw [BB_eq, pow_mul]

theorem shr_eq (A t : ℕ) : Nat.shiftRight A (Nat.mul 92 t) = A / BB ^ t := by
  rw [← two_pow_60]; exact Nat.shiftRight_eq_div_pow _ _
theorem shl_eq (A t : ℕ) : Nat.shiftLeft A (Nat.mul 92 t) = A * BB ^ t := by
  rw [← two_pow_60]; exact Nat.shiftLeft_eq _ _

theorem rp_eq (l : ℕ) (h : l ≤ 2097152) : rp (Rep 2097152) l = Rep l := by
  rw [rp, shr_eq]
  change Rep 2097152 / BB ^ (2097152 - l) = _
  generalize hN : 2097152 = N at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm l d, Rep_add, Nat.add_mul_div_left _ _ (pow_pos BB_pos _),
    Nat.div_eq_of_lt (Rep_lt _), Nat.zero_add]

theorem cbd_sound (Y L c : ℕ) (hY : ∀ i, ln Y i ≤ HB) (hc : c < HB) (h : cbd Y (Rep L) c = true) :
    ∀ i, i < L → ln Y i ≤ c := by
  intro i hi
  have h1 : (Y + (HB - 1 - c) * Rep L) &&& (HB * Rep L) = 0 := Nat.eq_of_beq_eq_true h
  have hH : HB < BB := by decide
  have h2 := congrArg (fun z => ln z i) h1
  simp only [ln_land, ln_nil] at h2
  rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ (by omega), ln_rep _ _ _ hH, if_pos hi, if_pos hi, guard] at h2
  · by_contra hlt
    rw [if_pos (by omega)] at h2
    exact absurd h2 (by decide)
  · have := hY i; have := BB_two; omega
  · rw [ln_rep _ _ _ (by omega)]
    have := hY j; have := BB_two
    split_ifs <;> omega

theorem cmp_sound (X Y L L' : ℕ) (hX : ∀ i, ln X i < HB) (hY : ∀ i, ln Y i ≤ HB)
    (hs : ∀ i, L ≤ i → ln Y i ≤ ln X i) (hL : L' ≤ L) (h : cmp X Y (Rep L) (Rep L') = true) :
    ∀ i, i < L' → ln Y i ≤ ln X i := by
  intro i hi
  have h1 : ((X + HB * Rep L) - Y) &&& (HB * Rep L') = HB * Rep L' := Nat.eq_of_beq_eq_true h
  have hH : HB < BB := by decide
  have ha : ∀ j, ln (X + HB * Rep L) j = ln X j + if j < L then HB else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ hH]
    rw [ln_rep _ _ _ hH]
    have := hX j; have := BB_two
    split_ifs <;> omega
  have hle : ∀ j, ln Y j ≤ ln (X + HB * Rep L) j := by
    intro j
    rw [ha]
    split_ifs with hj
    · have := hY j; omega
    · have := hs j (not_lt.mp hj); omega
  have h2 := congrArg (fun z => ln z i) h1
  have hH0 : 0 < HB := by decide
  simp only [ln_land] at h2
  rw [ln_sub _ _ hle, ha, ln_rep _ _ _ hH, if_pos hi, if_pos (lt_of_lt_of_le hi hL), guard] at h2
  · by_contra hlt
    rw [if_neg (by omega)] at h2
    exact absurd h2 (by decide)
  · have := hX i; have := BB_two; omega

theorem ln_mul_sum (A m : ℕ) (hA : ∀ i, ln A i ≤ m) (f : ℕ → ℕ) (k : ℕ) (hk : k * m < BB) :
    (∀ i, ln (A * ∑ j ∈ range k, BB ^ (f j)) i = ∑ j ∈ range k, if f j ≤ i then ln A (i - f j) else 0) ∧
    ∀ i, ln (A * ∑ j ∈ range k, BB ^ (f j)) i ≤ k * m := by
  induction k with
  | zero => simp [ln_nil]
  | succ k ih =>
    have e1 : (k+1) * m = k * m + m := by ring
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : ∀ i, ln (A * BB ^ (f k)) i ≤ m := by
      intro i; rw [ln_mul_pow]; split_ifs
      · exact hA _
      · exact Nat.zero_le _
    have h4 : ∀ i, ln (A * ∑ j ∈ range (k+1), BB ^ (f j)) i =
        ln (A * ∑ j ∈ range k, BB ^ (f j)) i + ln (A * BB ^ (f k)) i := by
      intro i
      rw [sum_range_succ, mul_add, ln_add _ _ _ (fun j => ?_)]
      have := h2 j; have := h3 j; omega
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [h4, h1, sum_range_succ, ln_mul_pow]
    · rw [h4]; have := h2 i; have := h3 i; omega

theorem ln_win (A l Lw i : ℕ) : ln (win A l Lw) i = if i < Lw then ln A (l+i) else 0 := by
  have : win A l Lw = (A / BB ^ l) % BB ^ Lw := by
    rw [win, shr_eq, shl_eq, one_mul]; rfl
  rw [this, ln_mod, ln_shr]

theorem ln_stp (L A S t e i : ℕ) (he : e ≤ 92) :
    ln (stp (Rep L) A S t e) i = if i < L then ln (A * S) (t+i) / 2 ^ e else 0 := by
  have : stp (Rep L) A S t e = ((A * S / BB ^ t) / 2 ^ e) &&& (Rep L * (2 ^ (92 - e) - 1)) := by
    rw [Nat.div_div_eq_div_mul, ← two_pow_60, ← pow_add, ← Nat.shiftRight_eq_div_pow]
    rfl
  rw [this, ln_round _ _ _ _ he, ln_shr]

end A359.Fin

/-! One row: the packed step encloses the true coefficients, and the checks give the shape of the row. -/

namespace A359.Fin
open Finset Polynomial

noncomputable def bz (n : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then ((B n).coeff j.toNat : ℤ) else 0
noncomputable def lz (A : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then (ln A j.toNat : ℤ) else 0
def FT (f : ℤ → ℤ) (j : ℤ) : ℤ := f (j+1) + f (j+2) - f j - f (j+3)

theorem bz_nat (n j : ℕ) : bz n j = (B n).coeff j := by simp [bz]
theorem bz_nonneg (n : ℕ) (j : ℤ) : 0 ≤ bz n j := by
  unfold bz; split_ifs
  · exact Int.natCast_nonneg _
  · exact le_refl _
theorem lz_nat (A i : ℕ) : lz A i = ln A i := by simp [lz]
theorem lz_neg (A : ℕ) (j : ℤ) (h : j < 0) : lz A j = 0 := if_neg (not_le.mpr h)

theorem B_succ (n : ℕ) : B (n+1) = B n * ∑ i ∈ range (n+3), (X : ℕ[X]) ^ q i := by
  rw [B, prod_range_succ]; rfl

theorem bz_succ (n : ℕ) (j : ℤ) : bz (n+1) j = ∑ i ∈ range (n+3), bz n (j - q i) := by
  rcases lt_or_ge j 0 with h | h
  · rw [bz, if_neg (not_le.mpr h)]
    symm; apply sum_eq_zero; intro i _
    rw [bz, if_neg (by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [bz_nat, B_succ, mul_sum, finsetSum_coeff]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_mul_X_pow']
    split_ifs with h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : ((q i + d : ℕ) : ℤ) - q i = (d : ℕ) := by push_cast; ring
      rw [this, bz_nat, Nat.add_sub_cancel_left]
    · rw [bz, if_neg (by omega)]; rfl

theorem lz_mul (A m k : ℕ) (hA : ∀ i, ln A i ≤ m) (hk : k * m < BB) (j : ℤ) :
    lz (A * ∑ i ∈ range k, BB ^ q i) j = ∑ i ∈ range k, lz A (j - q i) := by
  rcases lt_or_ge j 0 with h | h
  · rw [lz_neg _ _ h]
    symm; apply sum_eq_zero; intro i _
    exact lz_neg _ _ (by omega)
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [lz_nat, (ln_mul_sum A m hA q k hk).1]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : ((q i + d : ℕ) : ℤ) - q i = (d : ℕ) := by push_cast; ring
      rw [this, lz_nat, Nat.add_sub_cancel_left]
    · rw [lz_neg _ _ (by omega)]

theorem FT_succ (n : ℕ) (j : ℤ) : FT (bz (n+1)) j = ∑ i ∈ range (n+3), FT (bz n) (j - q i) := by
  simp only [FT, bz_succ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show j + 1 - (q i : ℤ) = j - q i + 1 by ring, show j + 2 - (q i : ℤ) = j - q i + 2 by ring,
    show j + 3 - (q i : ℤ) = j - q i + 3 by ring]

/-! primes -/

theorem q_prime (i : ℕ) : (q i).Prime := Nat.prime_nth_prime i
theorem q_mono : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem q_next (n p p' : ℕ) (h : q n = p) (hp : p'.Prime) (hlt : p < p')
    (hc : ∀ x, p < x → x < p' → ¬ x.Prime) : q (n+1) = p' := by
  have h1 : q n < q (n+1) := q_mono (Nat.lt_succ_self n)
  rcases lt_trichotomy (q (n+1)) p' with h2 | h2 | h2
  · exact absurd (q_prime (n+1)) (hc _ (h ▸ h1) h2)
  · exact h2
  · have := Nat.le_nth_of_lt_nth_succ (k := n) h2 hp
    change p' ≤ q n at this
    omega

theorem rec_and (f : ℕ → Bool) (n : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => and b (f i)) n = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h.1 i h1
    · exact h1 ▸ h.2

theorem pch_sound (P b p p' : ℕ) (hP : ∀ r, r.Prime → r < b → r ∣ P) (hP' : ∀ r, r.Prime → r ∣ P → r ≤ p)
    (hb : p' < b * b) (hp' : 1 < p') (h : pch P p p' = true) :
    p'.Prime ∧ ∀ x, p < x → x < p' → ¬ x.Prime := by
  simp only [pch, Bool.and_eq_true] at h
  have h1 : Nat.gcd p' P = 1 := Nat.eq_of_beq_eq_true h.1
  have h2 := rec_and _ _ h.2
  constructor
  · rw [Nat.prime_def_minFac]
    refine ⟨hp', ?_⟩
    by_contra hne
    have hm : (p'.minFac).Prime := Nat.minFac_prime (by omega)
    have hs : p'.minFac ^ 2 ≤ p' := Nat.minFac_sq_le_self (by omega) (fun hh => hne (Nat.prime_def_minFac.mp hh).2)
    have hlt : p'.minFac < b := by
      by_contra hge
      have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p') (hP _ hm hlt)
    rw [h1] at hd
    exact hm.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro x hx hx' hxp
    have h3 := h2 (x - p - 1) (by change _ < p' - p - 1; omega)
    have h4 : 2 ≤ Nat.gcd (p + (x - p - 1) + 1) P := Nat.le_of_ble_eq_true h3
    rw [show p + (x - p - 1) + 1 = x by omega] at h4
    rcases (Nat.dvd_prime hxp).mp (Nat.gcd_dvd_left x P) with h5 | h5
    · omega
    · have := hP' x hxp (h5 ▸ Nat.gcd_dvd_right x P)
      omega

theorem small_dvd : ∀ r < 127, r.Prime → r ∣ PP := by decide +kernel
theorem small_dvd' : ∀ r < 11, r.Prime → r ∣ 210 := by decide +kernel
theorem PP_fac : PP = ∏ r ∈ (range 114).filter Nat.Prime, r := by decide +kernel

theorem pchk_sound (p p' : ℕ) (h : pchk p p' = true) : p < p' ∧ p'.Prime ∧ ∀ x, p < x → x < p' → ¬ x.Prime := by
  simp only [pchk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h0, h⟩ := h
  have h0' : p + 1 ≤ p' := Nat.le_of_ble_eq_true h0
  refine ⟨h0', ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    refine pch_sound 210 11 p p' (fun r hr hb => small_dvd' r hb hr) ?_ (by omega) (by omega) h3
    intro r hr hd
    have e : 210 = 2 * 3 * 5 * 7 := by norm_num
    rw [e, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hd
    rcases hd with ((hd | hd) | hd) | hd <;> have := Nat.le_of_dvd (by norm_num) hd <;> omega
  · have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    refine pch_sound PP 127 p p' (fun r hr hb => small_dvd r hb hr) ?_ (by omega) (by omega) h3
    intro r hr hd
    rw [PP_fac, hr.prime.dvd_finsetProd_iff] at hd
    obtain ⟨x, hx, hx'⟩ := hd
    simp only [mem_filter, mem_range] at hx
    rw [(Nat.prime_dvd_prime_iff_eq hr hx.2).mp hx']
    omega

/-! the invariant -/

structure Inv (n p A S E m F : ℕ) : Prop where
  hS : S = ∑ i ∈ range (n+2), BB ^ q i
  hp : q (n+1) = p
  hm : ∀ i, ln A i ≤ m
  ex : ∃ (o : ℤ) (s : ℕ), (∀ j, lz A (j-o) * 2^s ≤ bz n j) ∧ (∀ j, bz n j ≤ (lz A (j-o) + E) * 2^s) ∧
    ∀ j, |FT (bz n) j| ≤ F * 2^s

/-- what a checked row gives: `n+1` has its parity maxima in a window with positive four-term differences -/
def Good (n : ℕ) : Prop := ∃ lo hi c U G : ℤ, lo ≤ c ∧ c + 1 < hi ∧
  (∀ j, bz n j ≤ U) ∧ (∀ j, |FT (bz n) j| ≤ G) ∧
  (∀ j, j < lo ∨ hi ≤ j → bz (n+1) j + 2*U < bz (n+1) c ∧ bz (n+1) j + 2*U < bz (n+1) (c+1)) ∧
  ∀ j, lo ≤ j → j+3 < hi → 2*G < FT (bz (n+1)) j

theorem nS_eq (S p : ℕ) : nS S p = S + BB ^ p := by
  rw [nS, shl_eq, one_mul]; rfl

theorem lz_stp (L A S t k m e : ℕ) (hT : ∀ i, ln (A*S) i ≤ k*m) (h : okT (Nat.mul A S) L t k m e = true) :
    (∀ j : ℤ, lz (stp (Rep L) A S t e) (j - t) = lz (A*S) j / 2^e) ∧
    (∀ i, ln (stp (Rep L) A S t e) i ≤ k*m / 2^e) ∧ (∀ i, L ≤ i → ln (stp (Rep L) A S t e) i = 0) ∧
    k * m < BB ∧ L ≤ 2097152 := by
  simp only [okT, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have he := Nat.le_of_ble_eq_true h4
  have h1' : (A*S) % BB ^ t = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shl_eq, one_mul] at this; exact this
  have h2' : (A*S) / BB ^ (L+t) = 0 := by
    have := Nat.eq_of_beq_eq_true h2
    rw [shr_eq] at this; exact this
  have z1 : ∀ i, i < t → ln (A*S) i = 0 := by
    intro i hi
    have := ln_mod (A*S) t i
    rw [h1', ln_nil, if_pos hi] at this
    exact this.symm
  have z2 : ∀ i, L + t ≤ i → ln (A*S) i = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← ln_shr, h2', ln_nil]
  refine ⟨?_, ?_, ?_, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h5⟩
  · intro j
    rcases lt_or_ge j t with hj | hj
    · rw [lz_neg _ _ (by omega)]
      rcases lt_or_ge j 0 with h0 | h0
      · rw [lz_neg _ _ h0]; simp
      · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        rw [lz_nat, z1 x (by omega)]; simp
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj)
      have : j = ((t + d : ℕ) : ℤ) := by push_cast; omega
      rw [hd, this]
      change lz _ ((d : ℕ) : ℤ) = _
      rw [lz_nat, lz_nat, ln_stp _ _ _ _ _ _ he]
      split_ifs with hL
      · push_cast; rfl
      · rw [z2 _ (by omega)]; simp
  · intro i
    rw [ln_stp _ _ _ _ _ _ he]
    split_ifs
    · exact Nat.div_le_div_right (hT _)
    · exact Nat.zero_le _
  · intro i hi
    rw [ln_stp _ _ _ _ _ _ he, if_neg (by omega)]

theorem nE_le (k E e : ℕ) : k * E + 2^e - 1 ≤ nE k E e * 2^e := by
  have hp : 0 < 2^e := by positivity
  change _ ≤ (k * E + 2 * (2^e - 1)) / 2^e * 2^e
  have := Nat.div_add_mod (k * E + 2 * (2^e - 1)) (2^e)
  have h2 := Nat.mod_lt (k * E + 2 * (2^e - 1)) hp
  rw [mul_comm] at this
  omega

theorem gap_lt (x e : ℕ) : x < (x / 2^e + 1) * 2^e := by
  have hp : 0 < 2^e := by positivity
  have := Nat.div_add_mod x (2^e)
  have h2 := Nat.mod_lt x hp
  rw [add_mul, mul_comm (x / 2^e)]; omega

/-- enclosure of the next row -/
theorem enclose (n p A S E m F p' L t e : ℕ) (I : Inv n p A S E m F) (hq : q (n+2) = p')
    (h : okT (Nat.mul A (nS S p')) L t (n+3) m e = true) :
    nS S p' = ∑ i ∈ range (n+3), BB ^ q i ∧
    (∀ i, ln (stp (Rep L) A (nS S p') t e) i ≤ (n+3)*m / 2^e) ∧
    (∀ i, L ≤ i → ln (stp (Rep L) A (nS S p') t e) i = 0) ∧ L ≤ 2097152 ∧
    ∃ (o : ℤ) (s : ℕ), (∀ j, bz n j ≤ (m + E : ℕ) * 2^s) ∧ (∀ j, |FT (bz n) j| ≤ F * 2^s) ∧
      (∀ j, lz (stp (Rep L) A (nS S p') t e) (j-o) * 2^(s+e) ≤ bz (n+1) j) ∧
      (∀ j, bz (n+1) j ≤ (lz (stp (Rep L) A (nS S p') t e) (j-o) + nE (n+3) E e) * 2^(s+e)) ∧
      ∀ j, |FT (bz (n+1)) j| ≤ nF (n+3) F e * 2^(s+e) := by
  have hS : nS S p' = ∑ i ∈ range (n+3), BB ^ q i := by
    rw [nS_eq, I.hS, sum_range_succ _ (n+2), hq]
  have hk : (n+3) * m < BB := by
    simp only [okT, Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.2.2.1
  have hT : ∀ i, ln (A * nS S p') i ≤ (n+3)*m := by
    rw [hS]; exact (ln_mul_sum A m I.hm q (n+3) hk).2
  obtain ⟨h1, h2, h3, -, h5⟩ := lz_stp L A (nS S p') t (n+3) m e hT h
  refine ⟨hS, h2, h3, h5, ?_⟩
  obtain ⟨o, s, lo, up, ft⟩ := I.ex
  refine ⟨o + t, s, ?_, ft, ?_, ?_, ?_⟩
  · intro j
    refine (up j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : lz A (j-o) ≤ m := by
      unfold lz; split_ifs
      · exact_mod_cast I.hm _
      · exact Int.natCast_nonneg _
    push_cast; omega
  · intro j
    rw [← sub_sub, h1, bz_succ, pow_add]
    have e1 : lz (A * nS S p') (j-o) = ∑ i ∈ range (n+3), lz A (j - q i - o) := by
      rw [hS, lz_mul A m _ I.hm hk]
      exact sum_congr rfl fun i _ => by congr 1; ring
    have e2 : lz (A * nS S p') (j-o) * 2^s ≤ ∑ i ∈ range (n+3), bz n (j - q i) := by
      rw [e1, sum_mul]; exact sum_le_sum fun i _ => lo _
    refine le_trans ?_ e2
    have e3 := Int.ediv_mul_le (lz (A * nS S p') (j-o)) (b := 2^e) (by positivity)
    calc _ = (lz (A * nS S p') (j-o) / 2^e * 2^e) * 2^s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
  · intro j
    rw [← sub_sub, h1, bz_succ, pow_add]
    have e1 : lz (A * nS S p') (j-o) = ∑ i ∈ range (n+3), lz A (j - q i - o) := by
      rw [hS, lz_mul A m _ I.hm hk]
      exact sum_congr rfl fun i _ => by congr 1; ring
    have e2 : ∑ i ∈ range (n+3), bz n (j - q i) ≤ (lz (A * nS S p') (j-o) + ((n+3)*E : ℕ)) * 2^s := by
      have : (lz (A * nS S p') (j-o) + ((n+3)*E : ℕ)) = ∑ i ∈ range (n+3), (lz A (j - q i - o) + E) := by
        rw [e1, sum_add_distrib]; simp
      rw [this, sum_mul]; exact sum_le_sum fun i _ => up _
    refine e2.trans ?_
    have hp : (0:ℤ) < 2^e := by positivity
    have e3 := Int.mul_ediv_add_emod (lz (A * nS S p') (j-o)) (2^e)
    have e4 := Int.emod_lt_of_pos (lz (A * nS S p') (j-o)) hp
    have e5 : (((n+3)*E : ℕ) : ℤ) + 2^e - 1 ≤ nE (n+3) E e * 2^e := by
      have h7 := nE_le (n+3) E e
      have h8 : 0 < 2^e := by positivity
      have h9 : ((n+3)*E + 2^e : ℕ) ≤ nE (n+3) E e * 2^e + 1 := by omega
      have := (Int.ofNat_le.mpr h9)
      push_cast at this ⊢; linarith
    have e6 : lz (A * nS S p') (j-o) + ((n+3)*E : ℕ) ≤ (lz (A * nS S p') (j-o) / 2^e + nE (n+3) E e) * 2^e := by
      have e7 : (lz (A * nS S p') (j-o) / 2^e + nE (n+3) E e) * 2^e =
        2^e * (lz (A * nS S p') (j-o) / 2^e) + nE (n+3) E e * 2^e := by ring
      rw [e7]; linarith
    refine (mul_le_mul_of_nonneg_right e6 (by positivity)).trans (le_of_eq ?_)
    ring
  · intro j
    rw [FT_succ, pow_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => ft (j - q i)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have h7 : ((n+3)*F : ℕ) ≤ nF (n+3) F e * 2^e := (gap_lt ((n+3)*F) e).le
    have h8 := Int.ofNat_le.mpr h7
    push_cast at h8 ⊢
    calc _ = ((n+3)*F : ℤ) * 2^s := by ring
      _ ≤ (nF (n+3) F e * 2^e) * 2^s := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring

end A359.Fin

/-! The checks of one row, of a chunk of rows, and the refresh of the four-term bound. -/

namespace A359.Fin
open Finset Polynomial

theorem shr60 (w : ℕ) : Nat.shiftRight w 92 = w / BB ^ 1 := shr_eq w 1
theorem shr120 (w : ℕ) : Nat.shiftRight w 184 = w / BB ^ 2 := shr_eq w 2
theorem shr180 (w : ℕ) : Nat.shiftRight w 276 = w / BB ^ 3 := shr_eq w 3
theorem shl180 (w : ℕ) : Nat.shiftLeft w 276 = w * BB ^ 3 := shl_eq w 3

theorem mid_le (w Lw : ℕ) : mid w Lw ≤ ln w (Lw/2) ∧ mid w Lw ≤ ln w (Lw/2+1) := by
  have : mid w Lw = ln w (Lw/2) - (ln w (Lw/2) - ln w (Lw/2+1)) := by
    unfold mid; rw [shr_eq, shr_eq]; rfl
  omega

/-- what `okR` says about the lanes of the new row -/
theorem okR_sound (L Lw Lh A l mb E' X Y : ℕ) (hmb : ∀ i, ln A i ≤ mb) (hL : ∀ i, L ≤ i → ln A i = 0)
    (h : okR (Rep 2097152) L Lw Lh A (win A l Lw) (mid (win A l Lw) Lw) l mb E' X Y = true) :
    4 ≤ Lw ∧ (∀ i, ln A i ≤ nm (mid (win A l Lw) Lw)) ∧
    (∀ i, i < l ∨ l + Lw ≤ i → ln A i + (E' + X + 1) ≤ ln A (l + Lw/2) ∧
      ln A i + (E' + X + 1) ≤ ln A (l + Lw/2 + 1)) ∧
    (∀ i, l ≤ i → i + 3 < l + Lw → ln A i + ln A (i+3) + (2*E' + (Y+1)) ≤ ln A (i+1) + ln A (i+2)) := by
  simp only [okR, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have h1 : 4 * mb ≤ HB := Nat.le_of_ble_eq_true h1
  have h2 : 2 * mb + (2 * E' + (Y + 1)) ≤ HB := Nat.le_of_ble_eq_true h2
  have h3 : E' + (X + 1) ≤ mid (win A l Lw) Lw := Nat.le_of_ble_eq_true h3
  have h4 : nm (mid (win A l Lw) Lw) + 1 ≤ HB := Nat.le_of_ble_eq_true h4
  have h5 : L ≤ l + (Lw + Lh) := Nat.le_of_ble_eq_true h5
  have h6 : l ≤ 2097152 := Nat.le_of_ble_eq_true h6
  have h7 : Lw ≤ 2097152 := Nat.le_of_ble_eq_true h7
  have h8 : Lh ≤ 2097152 := Nat.le_of_ble_eq_true h8
  have h9 : 4 ≤ Lw := Nat.le_of_ble_eq_true h9
  rw [rp_eq _ h7] at h10
  rw [rp_eq _ h7, rp_eq _ (by exact (Nat.sub_le _ _).trans h7), shr60, shr120, shr180] at h11
  rw [rp_eq _ h6] at h12
  rw [rp_eq _ h8, shr_eq] at h13
  have hHB : 0 < HB := by decide
  have hBB := BB_two
  generalize ha : mid (win A l Lw) Lw = a at *
  have hnm : a ≤ nm a := Nat.le_add_right _ _
  have w0 : ∀ i, ln (win A l Lw) i = if i < Lw then ln A (l+i) else 0 := ln_win A l Lw
  have wle : ∀ i, ln (win A l Lw) i ≤ mb := by
    intro i; rw [w0]; split_ifs
    · exact hmb _
    · exact Nat.zero_le _
  have c1 := cbd_sound _ _ _ (fun i => (wle i).trans (by omega)) (by omega) h10
  have c3 := cbd_sound A _ _ (fun i => (hmb i).trans (by omega))
    (show Nat.sub a (Nat.add E' (Nat.add X 1)) < HB from lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) h12
  have c4 := cbd_sound _ _ _ (fun i => by rw [ln_shr]; exact (hmb _).trans (by omega))
    (show Nat.sub a (Nat.add E' (Nat.add X 1)) < HB from lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) h13
  have hth : Nat.sub a (Nat.add E' (Nat.add X 1)) = a - (E' + (X + 1)) := rfl
  rw [hth] at c3 c4
  have hout : ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ a - (E' + (X + 1)) := by
    intro i hi
    rcases hi with hi | hi
    · exact c3 i hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases lt_or_ge d Lh with hd | hd
      · have := c4 d hd
        rw [ln_shr] at this; exact this
      · rw [hL _ (by omega)]; exact Nat.zero_le _
  have hmid := mid_le (win A l Lw) Lw
  rw [ha, w0, w0, if_pos (by omega), if_pos (by omega)] at hmid
  refine ⟨h9, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < l ∨ l + Lw ≤ i
    · have := hout i hi; omega
    · push Not at hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.1
      have := c1 d (by omega)
      rw [w0, if_pos (by omega)] at this; exact this
  · intro i hi
    have := hout i hi
    rw [show l + Lw/2 + 1 = l + (Lw/2+1) by ring]
    omega
  · have x1 : ∀ i, ln (win A l Lw / BB^1 + win A l Lw / BB^2) i =
        ln (win A l Lw) (1+i) + ln (win A l Lw) (2+i) := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
      rw [ln_shr, ln_shr]
      have := wle (1+j); have := wle (2+j); omega
    have y1 : ∀ i, ln (win A l Lw + win A l Lw / BB^3) i =
        ln (win A l Lw) i + ln (win A l Lw) (3+i) := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), ln_shr]
      rw [ln_shr]
      have := wle j; have := wle (3+j); omega
    have y2 : ∀ i, ln (win A l Lw + win A l Lw / BB^3 + (2 * E' + (Y + 1)) * Rep Lw) i =
        ln (win A l Lw) i + ln (win A l Lw) (3+i) + if i < Lw then 2 * E' + (Y+1) else 0 := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
      rw [y1, ln_rep _ _ _ (by omega)]
      have := wle j; have := wle (3+j)
      split_ifs <;> omega
    have c2 := cmp_sound (win A l Lw / BB^1 + win A l Lw / BB^2)
      (win A l Lw + win A l Lw / BB^3 + (2 * E' + (Y + 1)) * Rep Lw) Lw (Lw - 3)
      (fun i => by rw [x1]; have := wle (1+i); have := wle (2+i); omega)
      (fun i => by rw [y2]; have := wle i; have := wle (3+i); split_ifs <;> omega)
      (fun i hi => by rw [y2, x1, w0 i, w0 (3+i), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega)
      (Nat.sub_le _ _) h11
    intro i hi hi'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := c2 d (by omega)
    rw [y2, x1, w0, w0, w0, w0, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega)] at this
    rw [show l + d + 3 = l + (3+d) by ring, show l + d + 1 = l + (1+d) by ring, show l + d + 2 = l + (2+d) by ring]
    exact this

theorem row_sound (L Lw Lh A S p n E m F p' t e l : ℕ) (I : Inv n p A S E m F)
    (h : okRow (Rep 2097152) L Lw Lh A (nS S p') p n E m F p' t e l = true) :
    Good n ∧ Inv (n+1) p' (stp (rp (Rep 2097152) L) A (nS S p') t e) (nS S p') (nE (n+3) E e)
      (nm (mid (win (stp (rp (Rep 2097152) L) A (nS S p') t e) l Lw) Lw)) (nF (n+3) F e) := by
  simp only [okRow, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, p2, p3⟩ := pchk_sound _ _ h1
  have hq : q (n+2) = p' := q_next (n+1) p p' I.hp p2 p1 p3
  obtain ⟨hS, hmb, hL, hL2, o, s, hU, hG, lo, up, ft⟩ := enclose n p A S E m F p' L t e I hq h2
  rw [rp_eq _ hL2] at h3 ⊢
  obtain ⟨r1, r2, r3, r4⟩ := okR_sound L Lw Lh _ l _ _ _ _ hmb hL h3
  generalize stp (Rep L) A (nS S p') t e = A' at *
  refine ⟨?_, ⟨hS, hq, r2, o, s+e, lo, up, ft⟩⟩
  have hps : (0:ℤ) < 2^(s+e) := by positivity
  have hX : ((2 * (m+E) : ℕ) : ℤ) * 2^s < gapX m E e * 2^(s+e) := by
    have := Int.ofNat_lt.mpr (gap_lt (2*(m+E)) e)
    calc _ < (((2*(m+E)) / 2^e + 1) * 2^e : ℕ) * (2:ℤ)^s := mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by rw [pow_add, show gapX m E e = (2*(m+E)) / 2^e + 1 from rfl]; push_cast; ring
  have hY : ((2 * F : ℕ) : ℤ) * 2^s < gapY F e * 2^(s+e) := by
    have := Int.ofNat_lt.mpr (gap_lt (2*F) e)
    calc _ < (((2*F) / 2^e + 1) * 2^e : ℕ) * (2:ℤ)^s := mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by rw [pow_add, show gapY F e = (2*F) / 2^e + 1 from rfl]; push_cast; ring
  have hE : (0:ℤ) ≤ nE (n+3) E e := Int.natCast_nonneg _
  generalize nE (n+3) E e = E' at *
  generalize gapX m E e = X at *
  generalize gapY F e = Y at *
  have key : ∀ (x : ℕ) (j : ℤ), (∀ i, i < l ∨ l + Lw ≤ i → ln A' i + (E' + X + 1) ≤ ln A' x) →
      (j < o + l ∨ o + l + Lw ≤ j) → bz (n+1) j + 2 * (((m+E : ℕ) : ℤ) * 2^s) < bz (n+1) (o + x) := by
    intro x j hx hj
    have h7 := lo (o + x)
    rw [add_sub_cancel_left, lz_nat] at h7
    have h8 : lz A' (j-o) + (E' + X + 1) ≤ ln A' x := by
      rcases lt_or_ge (j-o) 0 with h0 | h0
      · rw [lz_neg _ _ h0]
        have := hx (l+Lw) (Or.inr le_rfl)
        omega
      · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
        rw [hy, lz_nat]
        have := hx y (by omega)
        exact_mod_cast this
    have h9 := up j
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    push_cast at hX ⊢
    nlinarith
  refine ⟨o + l, o + l + Lw, o + (l + Lw/2 : ℕ), ((m+E : ℕ) : ℤ) * 2^s, F * 2^s, ?_, ?_, hU, hG, ?_, ?_⟩
  · push_cast; omega
  · push_cast; omega
  · intro j hj
    refine ⟨key _ j (fun i hi => (r3 i hi).1) hj, ?_⟩
    have := key (l + Lw/2 + 1) j (fun i hi => (r3 i hi).2) hj
    rw [show o + ((l + Lw/2 : ℕ) : ℤ) + 1 = o + ((l + Lw/2 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact this
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o by omega)
    have ej : j = o + i := by omega
    subst ej
    have h7 := r4 i (by omega) (by omega)
    have a0 := up (o+i)
    have a3 := up (o+i+3)
    have a1 := lo (o+i+1)
    have a2 := lo (o+i+2)
    rw [show o + (i:ℤ) - o = (i:ℕ) by ring, lz_nat] at a0
    rw [show o + (i:ℤ) + 3 - o = ((i+3:ℕ):ℤ) by push_cast; ring, lz_nat] at a3
    rw [show o + (i:ℤ) + 1 - o = ((i+1:ℕ):ℤ) by push_cast; ring, lz_nat] at a1
    rw [show o + (i:ℤ) + 2 - o = ((i+2:ℕ):ℤ) by push_cast; ring, lz_nat] at a2
    have h8 : ((ln A' i : ℤ) + ln A' (i+3) + (2*E' + (Y+1))) ≤ ln A' (i+1) + ln A' (i+2) := by exact_mod_cast h7
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    push_cast at hY
    unfold FT
    nlinarith

theorem chk_sound (L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (rows : List Row) : ∀ A S p n E m F : ℕ,
    Inv n p A S E m F → chk (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F = true →
    (∀ i, n ≤ i → i < nf → Good i) ∧ n ≤ nf ∧ Inv nf pf Af Sf Ef mf Ff := by
  induction rows with
  | nil =>
    intro A S p n E m F I h
    change okEnd Af Sf pf nf Ef mf Ff A S p n E m F = true at h
    simp only [okEnd, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    obtain rfl := Nat.eq_of_beq_eq_true h2
    obtain rfl := Nat.eq_of_beq_eq_true h3
    obtain rfl := Nat.eq_of_beq_eq_true h4
    have h5 := Nat.le_of_ble_eq_true h5
    have h6 := Nat.le_of_ble_eq_true h6
    have h7 := Nat.le_of_ble_eq_true h7
    refine ⟨fun i hi hi' => by omega, le_rfl, I.hS, I.hp, fun i => (I.hm i).trans h6, ?_⟩
    obtain ⟨o, s, lo, up, ft⟩ := I.ex
    refine ⟨o, s, lo, fun j => (up j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),
      fun j => (ft j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    · have : (E:ℤ) ≤ Ef := by exact_mod_cast h5
      linarith
    · exact_mod_cast h7
  | cons r rows ih =>
    intro A S p n E m F I h
    change and (okRow (Rep 2097152) L Lw Lh A (nS S r.1) p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2)
      (chk (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff rows
        (stp (rp (Rep 2097152) L) A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1) r.1 (n+1) (nE (n+3) E r.2.2.1)
          (nm (mid (win (stp (rp (Rep 2097152) L) A (nS S r.1) r.2.1 r.2.2.1) r.2.2.2 Lw) Lw))
          (nF (n+3) F r.2.2.1)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨g, I'⟩ := row_sound L Lw Lh A S p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2 I h.1
    obtain ⟨g2, hn, I2⟩ := ih _ _ _ _ _ _ _ I' h.2
    refine ⟨fun i hi hi' => ?_, by omega, I2⟩
    rcases Nat.eq_or_lt_of_le hi with h0 | h0
    · exact h0 ▸ g
    · exact g2 i h0 hi'

theorem phk_sound (L n p A S E m F0 f F : ℕ) (I : Inv n p A S E m F0)
    (h : phk (Rep 2097152) L A E m f F = true) : Inv n p A S E m F := by
  simp only [phk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h2 : 3 ≤ L := Nat.le_of_ble_eq_true h2
  have h3 : L ≤ 2097152 := Nat.le_of_ble_eq_true h3
  have h4 : 2 * m + f + 1 ≤ HB := Nat.le_of_ble_eq_true h4
  have h5 : f + 2 * E ≤ F := Nat.le_of_ble_eq_true h5
  have h1' : A / BB ^ (L-3) = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shr_eq] at this; exact this
  have hz : ∀ i, L - 3 ≤ i → ln A i = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← ln_shr, h1', ln_nil]
  have hBB := BB_two
  have hm := I.hm
  rw [rp_eq _ h3, shr60, shr120, shl180] at h6 h7
  change cmp (A * BB^3 + A + f * Rep L) (A * BB^3 / BB^1 + A * BB^3 / BB^2) (Rep L) (Rep L) = true at h6
  change cmp (A * BB^3 / BB^1 + A * BB^3 / BB^2 + f * Rep L) (A * BB^3 + A) (Rep L) (Rep L) = true at h7
  have x1 : ∀ i, ln (A * BB^3 / BB^1 + A * BB^3 / BB^2) i = ln (A * BB^3) (1+i) + ln (A * BB^3) (2+i) := by
    intro i
    have b : ∀ j, ln (A * BB^3) j ≤ m := by
      intro j; rw [ln_mul_pow]; split_ifs
      · exact hm _
      · exact Nat.zero_le _
    rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
    rw [ln_shr, ln_shr]
    have := b (1+j); have := b (2+j); omega
  have b : ∀ j, ln (A * BB^3) j ≤ m := by
    intro j; rw [ln_mul_pow]; split_ifs
    · exact hm _
    · exact Nat.zero_le _
  have y1 : ∀ i, ln (A * BB^3 + A) i = ln (A * BB^3) i + ln A i := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_)]
    have := b j; have := hm j; omega
  have x2 : ∀ i, ln (A * BB^3 / BB^1 + A * BB^3 / BB^2 + f * Rep L) i =
      ln (A * BB^3) (1+i) + ln (A * BB^3) (2+i) + if i < L then f else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), x1, ln_rep _ _ _ (by omega)]
    rw [x1, ln_rep _ _ _ (by omega)]
    have := b (1+j); have := b (2+j); split_ifs <;> omega
  have y2 : ∀ i, ln (A * BB^3 + A + f * Rep L) i = ln (A * BB^3) i + ln A i + if i < L then f else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
    rw [y1, ln_rep _ _ _ (by omega)]
    have := b j; have := hm j; split_ifs <;> omega
  have z3 : ∀ i, L ≤ i → ln (A * BB^3) i = 0 := by
    intro i hi
    rw [ln_mul_pow, if_pos (by omega)]; exact hz _ (by omega)
  have c1 := cmp_sound _ _ L L (fun i => by rw [y2]; have := b i; have := hm i; split_ifs <;> omega)
    (fun i => by rw [x1]; have := b (1+i); have := b (2+i); omega)
    (fun i hi => by rw [x1, z3 _ (by omega), z3 _ (by omega)]; exact Nat.zero_le _) le_rfl h6
  have c2 := cmp_sound _ _ L L (fun i => by rw [x2]; have := b (1+i); have := b (2+i); split_ifs <;> omega)
    (fun i => by rw [y1]; have := b i; have := hm i; omega)
    (fun i hi => by rw [y1, z3 _ hi, hz _ (by omega)]; exact Nat.zero_le _) le_rfl h7
  refine ⟨I.hS, I.hp, I.hm, ?_⟩
  obtain ⟨o, s, lo, up, -⟩ := I.ex
  refine ⟨o, s, lo, up, fun j => ?_⟩
  have hl : ∀ (r : ℕ) (x : ℤ) , x = r - 3 → lz A x = ln (A * BB^3) r := by
    intro r x hx
    rw [ln_mul_pow]
    split_ifs with h0
    · rw [show x = ((r-3 : ℕ) : ℤ) by omega, lz_nat]
    · exact_mod_cast lz_neg _ _ (by omega)
  have main : |lz A (j-o+1) + lz A (j-o+2) - lz A (j-o) - lz A (j-o+3)| ≤ f := by
    rcases lt_or_ge (j-o+3) 0 with h0 | h0
    · rw [lz_neg _ _ (by omega), lz_neg _ _ (by omega), lz_neg _ _ (by omega), lz_neg _ _ (by omega)]
      simp
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hl r (j-o) (by omega), hl (1+r) (j-o+1) (by push_cast; omega), hl (2+r) (j-o+2) (by push_cast; omega),
        show j-o+3 = (r:ℕ) from hr, lz_nat]
      rcases lt_or_ge r L with hL | hL
      · have g1 := c1 r hL
        have g2 := c2 r hL
        rw [x1, y2, if_pos hL] at g1
        rw [x2, y1, if_pos hL] at g2
        rw [abs_le]; constructor <;> omega
      · rw [z3 _ (by omega), z3 _ (by omega), z3 _ (by omega), hz _ (by omega)]; simp
  have hp : (0:ℤ) < 2^s := by positivity
  have h5' : (f:ℤ) + 2*E ≤ F := by exact_mod_cast h5
  have h9 := mul_le_mul_of_nonneg_right h5' hp.le
  have l0 := lo j; have l1 := lo (j+1); have l2 := lo (j+2); have l3 := lo (j+3)
  have u0 := up j; have u1 := up (j+1); have u2 := up (j+2); have u3 := up (j+3)
  rw [show j + 1 - o = j - o + 1 by ring] at l1 u1
  rw [show j + 2 - o = j - o + 2 by ring] at l2 u2
  rw [show j + 3 - o = j - o + 3 by ring] at l3 u3
  obtain ⟨m1, m2⟩ := abs_le.mp main
  have m1' := mul_le_mul_of_nonneg_right m1 hp.le
  have m2' := mul_le_mul_of_nonneg_right m2 hp.le
  unfold FT
  rw [abs_le]
  constructor <;> nlinarith

end A359.Fin

/-! Blocks of rows: one exact product for several rows, checked near the window only. -/

namespace A359.Fin
open Finset Polynomial

theorem okS_sound (L Lw Lh A l m m1 th : ℕ) (hm : ∀ i, ln A i ≤ m)
    (h : okS (Rep 2097152) L Lw Lh A l m m1 th = true) :
    m1 < HB ∧ (∀ i, ln A i ≤ m1) ∧ ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ th := by
  simp only [okS, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have h2 : L ≤ l + (Lw + Lh) := Nat.le_of_ble_eq_true h2
  have h3 : l ≤ 2097152 := Nat.le_of_ble_eq_true h3
  have h4 : Lw ≤ 2097152 := Nat.le_of_ble_eq_true h4
  have h5 : Lh ≤ 2097152 := Nat.le_of_ble_eq_true h5
  have h6 : m ≤ HB := Nat.le_of_ble_eq_true h6
  have h7 : m1 + 1 ≤ HB := Nat.le_of_ble_eq_true h7
  have h8 : th ≤ m1 := Nat.le_of_ble_eq_true h8
  have h1' : A / BB ^ L = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shr_eq] at this; exact this
  rw [rp_eq _ h4] at h9
  rw [rp_eq _ h3] at h10
  rw [rp_eq _ h5, shr_eq] at h11
  have c1 := cbd_sound _ _ _ (fun i => by rw [ln_win]; split_ifs <;> [exact (hm _).trans h6; exact Nat.zero_le _]) h7 h9
  have c2 := cbd_sound _ _ _ (fun i => (hm i).trans h6) (by omega) h10
  have c3 := cbd_sound _ _ _ (fun i => by rw [ln_shr]; exact (hm _).trans h6) (by omega) h11
  have hout : ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ th := by
    intro i hi
    rcases hi with hi | hi
    · exact c2 i hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases lt_or_ge d Lh with hd | hd
      · have := c3 d hd
        rw [ln_shr] at this; exact this
      · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show L ≤ l + Lw + d by omega)
        rw [hx, ← ln_shr, h1', ln_nil]; exact Nat.zero_le _
  refine ⟨h7, fun i => ?_, hout⟩
  by_cases hi : i < l ∨ l + Lw ≤ i
  · exact (hout i hi).trans h8
  · push Not at hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have := c1 d (by omega)
    rw [ln_win, if_pos (by omega)] at this; exact this

theorem okW_sound (Lx w mb d out : ℕ) (hw : ∀ i, ln w i ≤ mb) (hz : ∀ i, Lx ≤ i → ln w i = 0)
    (h : okW (Rep 2097152) Lx w mb d out = true) :
    2 * mb + d ≤ HB ∧ 4 ≤ Lx ∧ out < ln w (Lx/2) ∧ out < ln w (Lx/2+1) ∧
    ∀ i, i + 3 < Lx → ln w i + ln w (i+3) + d ≤ ln w (i+1) + ln w (i+2) := by
  simp only [okW, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have h1 : 2 * mb + d ≤ HB := Nat.le_of_ble_eq_true h1
  have h2 : 1 ≤ d := Nat.le_of_ble_eq_true h2
  have h3 : 4 ≤ Lx := Nat.le_of_ble_eq_true h3
  have h4 : Lx ≤ 2097152 := Nat.le_of_ble_eq_true h4
  have h5 : out + 1 ≤ mid w Lx := Nat.le_of_ble_eq_true h5
  rw [rp_eq _ h4, rp_eq _ (by exact (Nat.sub_le _ _).trans h4), shr60, shr120, shr180] at h6
  change cmp (w / BB^1 + w / BB^2) (w + w / BB^3 + d * Rep Lx) (Rep Lx) (Rep (Lx - 3)) = true at h6
  have hBB := BB_two
  have hmid := mid_le w Lx
  have x1 : ∀ i, ln (w / BB^1 + w / BB^2) i = ln w (1+i) + ln w (2+i) := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
    rw [ln_shr, ln_shr]
    have := hw (1+j); have := hw (2+j); omega
  have y1 : ∀ i, ln (w + w / BB^3) i = ln w i + ln w (3+i) := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), ln_shr]
    rw [ln_shr]
    have := hw j; have := hw (3+j); omega
  have y2 : ∀ i, ln (w + w / BB^3 + d * Rep Lx) i = ln w i + ln w (3+i) + if i < Lx then d else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
    rw [y1, ln_rep _ _ _ (by omega)]
    have := hw j; have := hw (3+j)
    split_ifs <;> omega
  have c2 := cmp_sound _ _ Lx (Lx - 3)
    (fun i => by rw [x1]; have := hw (1+i); have := hw (2+i); omega)
    (fun i => by rw [y2]; have := hw i; have := hw (3+i); split_ifs <;> omega)
    (fun i hi => by rw [y2, x1, hz i hi, hz (3+i) (by omega), if_neg (by omega)]; omega)
    (Nat.sub_le _ _) h6
  refine ⟨h1, h3, by omega, by omega, fun i hi => ?_⟩
  have := c2 i (by omega)
  rw [y2, x1, if_pos (by omega)] at this
  rw [show i + 3 = 3 + i by ring, show i + 1 = 1 + i by ring, show i + 2 = 2 + i by ring]
  exact this

theorem sum_bound (k : ℕ) (f : ℤ → ℤ) (C j : ℤ) (h : ∀ i, i < k → f (j - q i) ≤ C) :
    ∑ i ∈ range k, f (j - q i) ≤ k * C := by
  refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- state inside a block: `A * P` is the exact product so far, `D` its part near the window -/
structure Run (o : ℤ) (s A m1 th E F l Lw x0 N0 n p K r D S P : ℕ) : Prop where
  hS : S = ∑ i ∈ range (n+2), BB ^ q i
  hp : q (n+1) = p
  hT : ∀ i, ln (A * P) i ≤ K * m1
  hD : ∀ i, ln D i ≤ K * m1
  lo : ∀ j, lz (A * P) (j-o) * 2^s ≤ bz n j
  up : ∀ j, bz n j ≤ (lz (A * P) (j-o) + (K * E : ℕ)) * 2^s
  ft : ∀ j, |FT (bz n) j| ≤ (K * F : ℕ) * 2^s
  out : ∀ j, j < o + l ∨ o + l + Lw + r ≤ j → bz n j ≤ (K * (th + E) : ℕ) * 2^s
  dd : ∀ x, r ≤ x → x < N0 → ln D x = ln (A * P) (x0 + x)

theorem run_step (o : ℤ) (s A m1 th E F l Lw Q n p K r D S P p' : ℕ) (hQ : Q ≤ l)
    (R : Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p K r D S P)
    (h1 : pchk p p' = true) (h2 : r + p' ≤ Q)
    (h3 : okW (Rep 2097152) (Lw + (r + p')) (win (D * nS S p') Q (Lw + (r + p'))) (K * (n+3) * m1)
      (2 * (K * (n+3) * E) + 2 * (K * F) + 1) (K * (n+3) * (th + E) + 2 * (K * (m1 + E))) = true) :
    Good n ∧ Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) (n+1) p' (K * (n+3)) (r + p') (D * nS S p')
      (nS S p') (P * nS S p') := by
  obtain ⟨p1, p2, p3⟩ := pchk_sound _ _ h1
  have hq : q (n+2) = p' := q_next (n+1) p p' R.hp p2 p1 p3
  have hS : nS S p' = ∑ i ∈ range (n+3), BB ^ q i := by
    rw [nS_eq, R.hS, sum_range_succ _ (n+2), hq]
  have hk0 : 2 * (K * (n+3) * m1) + (2 * (K * (n+3) * E) + 2 * (K * F) + 1) ≤ HB := by
    simp only [okW, Bool.and_eq_true] at h3
    exact Nat.le_of_ble_eq_true h3.1
  have ek : K * (n+3) * m1 = (n+3) * (K * m1) := by ring
  have hk : (n+3) * (K * m1) < BB := by have := BB_two; have : 0 < HB := by decide
                                        omega
  have eP : A * (P * nS S p') = (A * P) * nS S p' := (mul_assoc _ _ _).symm
  have m1T := ln_mul_sum (A * P) (K * m1) R.hT q (n+3) hk
  have m1D := ln_mul_sum D (K * m1) R.hD q (n+3) hk
  rw [← hS] at m1T m1D
  have hD' : ∀ i, ln (D * nS S p') i ≤ K * (n+3) * m1 := fun i => by rw [ek]; exact m1D.2 i
  have hT' : ∀ i, ln (A * (P * nS S p')) i ≤ K * (n+3) * m1 := fun i => by rw [ek, eP]; exact m1T.2 i
  have small : ∀ i, i < n+3 → q i ≤ p' := by
    intro i hi
    rw [← hq]; exact q_mono.monotone (by omega)
  have dd' : ∀ x, r + p' ≤ x → x < Q + (Lw + Q) → ln (D * nS S p') x = ln (A * (P * nS S p')) (l - Q + x) := by
    intro x h5 h6
    rw [eP, m1T.1, m1D.1]
    refine sum_congr rfl fun i hi => ?_
    have h7 := small i (mem_range.mp hi)
    rw [if_pos (by omega), if_pos (by omega), R.dd _ (by omega) (by omega)]
    congr 1; omega
  have hps : (0:ℤ) < 2^s := by positivity
  have esum : ∀ j, lz (A * (P * nS S p')) (j-o) = ∑ i ∈ range (n+3), lz (A * P) (j - q i - o) := by
    intro j
    rw [eP, hS, lz_mul _ (K * m1) _ R.hT hk]
    exact sum_congr rfl fun i _ => by congr 1; ring
  have lo' : ∀ j, lz (A * (P * nS S p')) (j-o) * 2^s ≤ bz (n+1) j := by
    intro j
    rw [bz_succ, esum, sum_mul]; exact sum_le_sum fun i _ => R.lo _
  have up' : ∀ j, bz (n+1) j ≤ (lz (A * (P * nS S p')) (j-o) + (K * (n+3) * E : ℕ)) * 2^s := by
    intro j
    have : (lz (A * (P * nS S p')) (j-o) + (K * (n+3) * E : ℕ)) =
        ∑ i ∈ range (n+3), (lz (A * P) (j - q i - o) + (K * E : ℕ)) := by
      rw [esum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [bz_succ, this, sum_mul]; exact sum_le_sum fun i _ => R.up _
  have ft' : ∀ j, |FT (bz (n+1)) j| ≤ (K * (n+3) * F : ℕ) * 2^s := by
    intro j
    rw [FT_succ]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_bound (n+3) (fun x => |FT (bz n) x|) _ j (fun i _ => R.ft _)).trans (le_of_eq ?_)
    push_cast; ring
  have out' : ∀ j, j < o + l ∨ o + l + Lw + (r + p' : ℕ) ≤ j → bz (n+1) j ≤ (K * (n+3) * (th + E) : ℕ) * 2^s := by
    intro j hj
    rw [bz_succ]
    refine (sum_bound (n+3) (bz n) _ j (fun i hi => R.out _ ?_)).trans (le_of_eq ?_)
    · have := small i hi
      push_cast at hj
      omega
    · push_cast; ring
  have wl : ∀ i, ln (win (D * nS S p') Q (Lw + (r + p'))) i = if i < Lw + (r + p') then ln (A * (P * nS S p')) (l + i) else 0 := by
    intro i
    rw [ln_win]
    split_ifs with h5
    · rw [dd' _ (by omega) (by omega)]; congr 1; omega
    · rfl
  obtain ⟨-, w2, w3, w4, w5⟩ := okW_sound _ _ _ _ _
    (fun i => by rw [ln_win]; split_ifs <;> [exact hD' _; exact Nat.zero_le _])
    (fun i hi => by rw [ln_win, if_neg (by omega)]) h3
  rw [wl, if_pos (by omega)] at w3 w4
  refine ⟨?_, ⟨hS, hq, hT', hD', lo', up', ft', out', dd'⟩⟩
  have hU : ∀ j, bz n j ≤ (K * (m1 + E) : ℕ) * 2^s := by
    intro j
    refine (R.up j).trans (mul_le_mul_of_nonneg_right ?_ hps.le)
    have : lz (A * P) (j-o) ≤ (K * m1 : ℕ) := by
      unfold lz; split_ifs
      · exact_mod_cast R.hT _
      · exact Int.natCast_nonneg _
    push_cast at this ⊢; linarith
  have key : ∀ (x : ℕ) (j : ℤ), K * (n+3) * (th + E) + 2 * (K * (m1 + E)) < ln (A * (P * nS S p')) x →
      (j < o + l ∨ o + l + Lw + (r + p' : ℕ) ≤ j) →
      bz (n+1) j + 2 * (((K * (m1 + E) : ℕ) : ℤ) * 2^s) < bz (n+1) (o + x) := by
    intro x j hx hj
    have h7 := lo' (o + x)
    rw [add_sub_cancel_left, lz_nat] at h7
    have h8 := out' j hj
    have h9 : ((K * (n+3) * (th + E) : ℕ) : ℤ) + 2 * (K * (m1 + E) : ℕ) < ln (A * (P * nS S p')) x := by exact_mod_cast hx
    have h10 := mul_lt_mul_of_pos_right h9 hps
    linarith
  refine ⟨o + l, o + l + Lw + (r + p' : ℕ), o + (l + (Lw + (r + p'))/2 : ℕ), ((K * (m1 + E) : ℕ) : ℤ) * 2^s,
    (K * F : ℕ) * 2^s, ?_, ?_, hU, R.ft, ?_, ?_⟩
  · push_cast; omega
  · push_cast; omega
  · intro j hj
    refine ⟨key _ j w3 hj, ?_⟩
    have := key _ j w4 hj
    rw [show o + ((l + (Lw + (r + p'))/2 : ℕ) : ℤ) + 1 = o + ((l + ((Lw + (r + p'))/2 + 1) : ℕ) : ℤ) by push_cast; ring]
    exact this
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o - l by omega)
    have ej : j = o + (l + i : ℕ) := by push_cast; omega
    have hi2 : i + 3 < Lw + (r + p') := by push_cast at hj'; omega
    subst ej
    have h7 := w5 i hi2
    rw [wl, wl, wl, wl, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)] at h7
    have a0 := up' (o+(l+i : ℕ))
    have a3 := up' (o+(l+i : ℕ)+3)
    have a1 := lo' (o+(l+i : ℕ)+1)
    have a2 := lo' (o+(l+i : ℕ)+2)
    rw [show o + ((l+i : ℕ):ℤ) - o = (l+i:ℕ) by ring, lz_nat] at a0
    rw [show o + ((l+i : ℕ):ℤ) + 3 - o = ((l+(i+3):ℕ):ℤ) by push_cast; ring, lz_nat] at a3
    rw [show o + ((l+i : ℕ):ℤ) + 1 - o = ((l+(i+1):ℕ):ℤ) by push_cast; ring, lz_nat] at a1
    rw [show o + ((l+i : ℕ):ℤ) + 2 - o = ((l+(i+2):ℕ):ℤ) by push_cast; ring, lz_nat] at a2
    have h8 : ((ln (A * (P * nS S p')) (l+i) : ℤ) + ln (A * (P * nS S p')) (l+(i+3)) +
      (2 * (K * (n+3) * E : ℕ) + 2 * (K * F : ℕ) + 1)) ≤
      ln (A * (P * nS S p')) (l+(i+1)) + ln (A * (P * nS S p')) (l+(i+2)) := by exact_mod_cast h7
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    unfold FT
    linarith

theorem okB_sound (o : ℤ) (s A m1 th E F l Lw Q : ℕ) (hQ : Q ≤ l) (b : List ℕ) : ∀ n p K r D S P : ℕ,
    Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p K r D S P →
    okB (Rep 2097152) Lw Q E m1 th F b D S p n K r = true →
    n ≤ lN b n ∧ (∀ i, n ≤ i → i < lN b n → Good i) ∧
    ∃ r' D', Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) (lN b n) (lp b p) (lK b n K) r' D' (lS b S) (pS b S P) := by
  induction b with
  | nil =>
    intro n p K r D S P R _
    exact ⟨le_rfl, fun i h1 h2 => absurd h2 (not_lt.mpr h1), r, D, R⟩
  | cons p' b ih =>
    intro n p K r D S P R h
    change and (pchk p p') (and (Nat.ble (Nat.add r p') Q) (and _
      (okB (Rep 2097152) Lw Q E m1 th F b (D * nS S p') (nS S p') p' (n+1) (K * (n+3)) (r + p')))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨g, R'⟩ := run_step o s A m1 th E F l Lw Q n p K r D S P p' hQ R h1 (Nat.le_of_ble_eq_true h2) h3
    obtain ⟨g1, g2, g3⟩ := ih _ _ _ _ _ _ _ R' h4
    change n ≤ lN b (n+1) ∧ (∀ i, n ≤ i → i < lN b (n+1) → Good i) ∧ _
    refine ⟨by omega, fun i a1 a2 => ?_, g3⟩
    rcases Nat.eq_or_lt_of_le a1 with h0 | h0
    · exact h0 ▸ g
    · exact g2 i h0 a2

theorem block_sound (L Lw Lh A S p n E m F t e l Q m1 th : ℕ) (b : List ℕ) (I : Inv n p A S E m F)
    (h : okBlock (Rep 2097152) L Lw Lh A S p n E m F b t e l Q m1 th = true) :
    n ≤ lN b n ∧ (∀ i, n ≤ i → i < lN b n → Good i) ∧
    Inv (lN b n) (lp b p) (stp (rp (Rep 2097152) L) A (pS b S 1) t e) (lS b S) (nE (lK b n 1) E e)
      (lK b n 1 * m1 / 2^e) (nF (lK b n 1) F e) := by
  simp only [okBlock, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2 : Q ≤ l := Nat.le_of_ble_eq_true h2
  obtain ⟨a1, a2, a3⟩ := okS_sound L Lw Lh A l m m1 th I.hm h1
  obtain ⟨o, s, lo, up, ft⟩ := I.ex
  have hps : (0:ℤ) < 2^s := by positivity
  have R0 : Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p 1 0 (win A (l - Q) (Q + (Lw + Q))) S 1 := by
    refine ⟨I.hS, I.hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using a2
    · intro i; rw [ln_win]; split_ifs
      · simpa using a2 _
      · exact Nat.zero_le _
    · simpa using lo
    · simpa using up
    · simpa using ft
    · intro j hj
      refine (up j).trans (mul_le_mul_of_nonneg_right ?_ hps.le)
      have : lz A (j-o) ≤ th := by
        rcases lt_or_ge (j-o) 0 with h0 | h0
        · rw [lz_neg _ _ h0]; exact Int.natCast_nonneg _
        · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
          rw [hy, lz_nat]
          exact_mod_cast a3 y (by push_cast at hj; omega)
      push_cast; linarith
    · intro x _ hx
      rw [ln_win, if_pos hx, mul_one]
  obtain ⟨g1, g2, r', D', R⟩ := okB_sound o s A m1 th E F l Lw Q h2 b n p 1 0 _ S 1 R0 h3
  refine ⟨g1, g2, ?_⟩
  obtain ⟨b1, b2, -, -, b5⟩ := lz_stp L A (pS b S 1) t (lK b n 1) m1 e R.hT h4
  rw [rp_eq _ b5]
  generalize lK b n 1 = K at *
  generalize pS b S 1 = P at *
  refine ⟨R.hS, R.hp, b2, o + t, s + e, ?_, ?_, ?_⟩
  · intro j
    rw [← sub_sub, b1, pow_add]
    refine le_trans ?_ (R.lo j)
    have e3 := Int.ediv_mul_le (lz (A * P) (j-o)) (b := 2^e) (by positivity)
    calc _ = (lz (A * P) (j-o) / 2^e * 2^e) * 2^s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
  · intro j
    rw [← sub_sub, b1, pow_add]
    refine (R.up j).trans ?_
    have hp : (0:ℤ) < 2^e := by positivity
    have e3 := Int.mul_ediv_add_emod (lz (A * P) (j-o)) (2^e)
    have e4 := Int.emod_lt_of_pos (lz (A * P) (j-o)) hp
    have e5 : ((K*E : ℕ) : ℤ) + 2^e - 1 ≤ nE K E e * 2^e := by
      have h7 := nE_le K E e
      have h8 : 0 < 2^e := by positivity
      have h9 : (K*E + 2^e : ℕ) ≤ nE K E e * 2^e + 1 := by omega
      have := (Int.ofNat_le.mpr h9)
      push_cast at this ⊢; linarith
    have e6 : lz (A * P) (j-o) + (K*E : ℕ) ≤ (lz (A * P) (j-o) / 2^e + nE K E e) * 2^e := by
      have e7 : (lz (A * P) (j-o) / 2^e + nE K E e) * 2^e =
        2^e * (lz (A * P) (j-o) / 2^e) + nE K E e * 2^e := by ring
      rw [e7]; linarith
    refine (mul_le_mul_of_nonneg_right e6 (by positivity)).trans (le_of_eq ?_)
    ring
  · intro j
    refine (R.ft j).trans ?_
    have h7 : (K*F : ℕ) ≤ nF K F e * 2^e := (gap_lt (K*F) e).le
    have h8 := Int.ofNat_le.mpr h7
    rw [pow_add]
    calc _ ≤ ((nF K F e * 2^e : ℕ) : ℤ) * 2^s := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by push_cast; ring

theorem chb_sound (L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (bs : List Block) : ∀ A S p n E m F : ℕ,
    Inv n p A S E m F → chb (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F = true →
    (∀ i, n ≤ i → i < nf → Good i) ∧ n ≤ nf ∧ Inv nf pf Af Sf Ef mf Ff := by
  induction bs with
  | nil =>
    intro A S p n E m F I h
    exact chk_sound L Lw Lh Af Sf pf nf Ef mf Ff [] A S p n E m F I h
  | cons b bs ih =>
    intro A S p n E m F I h
    change and _ (chb (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff bs
      (stp (rp (Rep 2097152) L) A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S) (lp b.1 p) (lN b.1 n)
      (nE (lK b.1 n 1) E b.2.2.1) (lK b.1 n 1 * b.2.2.2.2.2.1 / 2 ^ b.2.2.1) (nF (lK b.1 n 1) F b.2.2.1)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨g1, g2, I'⟩ := block_sound L Lw Lh A S p n E m F _ _ _ _ _ _ b.1 I h.1
    obtain ⟨g3, hn, I2⟩ := ih _ _ _ _ _ _ _ I' h.2
    refine ⟨fun i hi hi' => ?_, by omega, I2⟩
    rcases lt_or_ge i (lN b.1 n) with h0 | h0
    · exact g2 i hi h0
    · exact g3 i h0 hi'

end A359.Fin

/-! From the shape of a row to the two target statements. -/

namespace A359.Fin
open Finset Polynomial

/-- last factor with the free prime replaced by any shift `s`, and the statement of the second target for one `m` -/
noncomputable def ff (m s j : ℕ) : ℕ :=
  (B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j + (B m * X^s).coeff j
def Fin2At (m : ℕ) : Prop := ∀ j k : ℕ, j % 2 = k % 2 → j + 4 ≤ k →
  (∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, ff m s i ≤ ff m s j) →
  (∀ i : ℕ, i % 2 = k % 2 → ∃ s : ℕ, ff m s i ≤ ff m s k) →
    ∀ s : ℕ, ff m s j + ff m s k < ff m s (j+2) + ff m s (k-2)

theorem shift_coeff (m s j : ℕ) : (((B m) * X^s).coeff j : ℤ) = bz m (j - s) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((s + d : ℕ) : ℤ) - s = (d : ℕ) by push_cast; ring, bz_nat, Nat.add_sub_cancel_left]
  · rw [bz, if_neg (by omega)]; rfl

theorem fin2_core (m : ℕ) (lo hi V : ℤ) (c : ℤ → ℤ)
    (hc : ∀ j : ℕ, ((B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j : ℤ) = c j)
    (hout : ∀ j : ℕ, (j:ℤ) < lo ∨ hi < j → ∃ i : ℕ, i % 2 = j % 2 ∧ ∀ s : ℕ, c j + bz m (j - s) < c i + bz m (i - s))
    (hV : ∀ x, bz m x + bz m (x+4) - 2 * bz m (x+2) ≤ V)
    (hin : ∀ t, lo ≤ t → t+4 ≤ hi → V < 2 * c (t+2) - c t - c (t+4)) : Fin2At m := by
  intro j k hp hjk lj lk s
  have ef : ∀ s j : ℕ, ((ff m s j : ℕ) : ℤ) = c j + bz m (j - s) := by
    intro s j
    rw [ff, Nat.cast_add, shift_coeff, hc]
  have hull : ∀ j : ℕ, (∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, ff m s i ≤ ff m s j) → lo ≤ j ∧ (j:ℤ) ≤ hi := by
    intro j hj
    by_contra hh
    obtain ⟨i, hi1, hi2⟩ := hout j (by omega)
    obtain ⟨s, hs⟩ := hj i hi1
    have h1 := hi2 s
    have h2 : ((ff m s i : ℕ) : ℤ) ≤ (ff m s j : ℕ) := by exact_mod_cast hs
    rw [ef, ef] at h2
    omega
  have tel : ∀ (d : ℕ) (t : ℤ), lo ≤ t → t+4+2*d ≤ hi →
      (c t + bz m (t-s)) + (c (t+4+2*d) + bz m (t+4+2*d-s)) <
      (c (t+2) + bz m (t+2-s)) + (c (t+2+2*d) + bz m (t+2+2*d-s)) := by
    have base : ∀ t : ℤ, lo ≤ t → t+4 ≤ hi → (c t + bz m (t-s)) + (c (t+4) + bz m (t+4-s)) <
        2 * (c (t+2) + bz m (t+2-s)) := by
      intro t h1 h2
      have a1 := hin t h1 h2
      have a2 := hV (t-s)
      rw [show t - (s:ℤ) + 4 = t+4-s by ring, show t - (s:ℤ) + 2 = t+2-s by ring] at a2
      linarith
    intro d
    induction d with
    | zero =>
      intro t h1 h2
      have := base t h1 (by simpa using h2)
      simp only [Nat.cast_zero, mul_zero, add_zero]
      linarith
    | succ d ih =>
      intro t h1 h2
      push_cast at h2 ⊢
      have a1 := ih t h1 (by omega)
      have a2 := base (t+2+2*d) (by omega) (by omega)
      rw [show t+2+2*(d:ℤ)+4 = t+4+2*(d+1) by ring, show t+2+2*(d:ℤ)+2 = t+4+2*d by ring] at a2
      rw [show t+2+2*((d:ℤ)+1) = t+4+2*d by ring]
      linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + 4 + 2*d := ⟨(k-j-4)/2, by omega⟩
  have h1 := hull j lj
  have h2 := hull k lk
  have := tel d j h1.1 (by rw [hd] at h2; push_cast at h2; exact h2.2)
  have goal : ((ff m s j : ℕ) : ℤ) + (ff m s k : ℕ) < (ff m s (j+2) : ℕ) + (ff m s (k-2) : ℕ) := by
    rw [ef, ef, ef, ef]
    have e1 : ((k:ℕ):ℤ) = (j:ℤ)+4+2*d := by rw [hd]; push_cast; ring
    have e2 : ((k-2:ℕ):ℤ) = (j:ℤ)+2+2*d := by omega
    have e3 : ((j+2:ℕ):ℤ) = (j:ℤ)+2 := by push_cast; ring
    rw [e1, e2, e3]; exact this
  exact_mod_cast goal

theorem fin2_of (m : ℕ) (g : Good m) : Fin2At m := by
  obtain ⟨lo, hi, c, U, G, h1, h2, hU, hG, ho, hw⟩ := g
  have hK : ∀ x, |2 * bz m (x+2) - bz m x - bz m (x+4)| ≤ 2 * G := by
    intro x
    have a1 := hG x
    have a2 := hG (x+1)
    have e : 2 * bz m (x+2) - bz m x - bz m (x+4) = FT (bz m) x + FT (bz m) (x+1) := by
      unfold FT
      rw [show x+1+1 = x+2 by ring, show x+1+2 = x+3 by ring, show x+1+3 = x+4 by ring]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  refine fin2_core m lo (hi-1) (2*G) (fun j => bz (m+1) j - bz m (j - q (m+2))) ?_ ?_ ?_ ?_
  · intro j
    have e : B (m+1) = B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) + B m * X ^ q (m+2) := by
      rw [B_succ, sum_range_succ _ (m+2), mul_add]; rfl
    have e2 := congrArg (fun p => ((p.coeff j : ℕ) : ℤ)) e
    simp only [coeff_add, Nat.cast_add] at e2
    rw [shift_coeff, ← bz_nat] at e2
    linarith
  · intro j hj
    have hj' := ho j (by omega)
    have main : ∀ i : ℕ, bz (m+1) j + 2*U < bz (m+1) i → ∀ s : ℕ,
        (bz (m+1) j - bz m (j - q (m+2))) + bz m (j - s) < (bz (m+1) i - bz m (i - q (m+2))) + bz m (i - s) := by
      intro i hi s
      have b1 := bz_nonneg m (j - q (m+2)); have b2 := hU (j - s)
      have b3 := hU (i - q (m+2)); have b4 := bz_nonneg m (i - s)
      linarith
    have hU0 : 0 ≤ U := (bz_nonneg m 0).trans (hU 0)
    have nonneg : ∀ a, bz (m+1) j + 2*U < bz (m+1) a → 0 ≤ a := by
      intro a ha; by_contra hh
      have := bz_nonneg (m+1) j
      rw [bz, bz, if_neg hh] at ha
      rw [bz] at this; omega
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (nonneg c hj'.1)
    subst hx
    have e : (x:ℤ) + 1 = ((x+1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hj'
    by_cases hp : x % 2 = j % 2
    · exact ⟨x, hp, main x hj'.1⟩
    · exact ⟨x+1, by omega, main (x+1) hj'.2⟩
  · intro x
    have := (abs_le.mp (hK x)).1
    linarith
  · intro t ht1 ht2
    have a1 := hw t ht1 (by omega)
    have a2 := hw (t+1) (by omega) (by omega)
    have a3 := (abs_le.mp (hK (t - q (m+2)))).2
    unfold FT at a1 a2
    rw [show t+1+1 = t+2 by ring, show t+1+2 = t+3 by ring, show t+1+3 = t+4 by ring] at a2
    rw [show t - (q (m+2) : ℤ) + 2 = t + 2 - q (m+2) by ring, show t - (q (m+2) : ℤ) + 4 = t + 4 - q (m+2) by ring] at a3
    linarith

end A359.Fin

/-! Rows up to 17: exact packed products, checked directly. -/

namespace A359.Fin
open Finset Polynomial

def prl : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
def pr (i : ℕ) : ℕ := prl.getD i 0

theorem pr_ok : ∀ i < 20, (pr i).Prime ∧ Nat.count Nat.Prime (pr i) = i := by decide +kernel
theorem q_small (i : ℕ) (h : i < 20) : q i = pr i := by
  obtain ⟨h1, h2⟩ := pr_ok i h
  have := Nat.nth_count h1
  rw [h2] at this; exact this

/-- packed sum of the first `k` primes, exact packed rows, and a bound for their lanes -/
def sk (k : ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add r (Nat.pow BB (pr i))) k
def pk (n : ℕ) : ℕ := Nat.rec 1 (fun n r => Nat.mul r (sk (Nat.add n 3))) n
def fc (n : ℕ) : ℕ := Nat.rec 1 (fun n r => Nat.mul (Nat.add n 3) r) n

theorem sk_eq (k : ℕ) (h : k ≤ 20) : sk k = ∑ i ∈ range k, BB ^ q i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega), q_small k (by omega)]; rfl

theorem fc_ok' : ∀ n < 17, (n+3) * fc n < BB := by decide +kernel

theorem pk_ok (n : ℕ) (h : n ≤ 17) : (∀ j, bz n j = lz (pk n) j) ∧ ∀ i, ln (pk n) i ≤ fc n := by
  induction n with
  | zero =>
    have h1 : ∀ i, ln (pk 0) i = if i = 0 then 1 else 0 := fun i => ln_const 1 i (by decide)
    constructor
    · intro j
      rcases lt_or_ge j 0 with hj | hj
      · rw [lz_neg _ _ hj, bz, if_neg (by omega)]
      · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        rw [bz_nat, lz_nat, h1]
        simp [B, coeff_one]
    · intro i; rw [h1]; change _ ≤ 1; split_ifs <;> omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : pk (n+1) = pk n * ∑ i ∈ range (n+3), BB ^ q i := by
      rw [← sk_eq _ (by omega)]; rfl
    constructor
    · intro j
      rw [bz_succ, e, lz_mul _ (fc n) _ h2 (fc_ok' n (by omega))]
      exact sum_congr rfl fun i _ => h1 _
    · rw [e]; exact (ln_mul_sum _ _ h2 q _ (fc_ok' n (by omega))).2

theorem big_zero (A L i : ℕ) (h : A < BB ^ L) (hi : L ≤ i) : ln A i = 0 := by
  rw [ln, Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right BB_pos hi)), Nat.zero_mod]

/-! first target, rows 5 to 17 -/

def tab1 (n : ℕ) : ℕ := [27, 37, 48, 60, 74, 91, 109, 129, 150, 175, 200, 228, 258].getD (n - 5) 0

theorem small1 : ∀ n < 18, 5 ≤ n → pk n < BB ^ 600 ∧ 0 < ln (pk n) (tab1 n) ∧ 0 < ln (pk n) (tab1 n + 1) ∧
    ∀ i < 600, ln (pk n) i ≤ ln (pk n) (tab1 n + (i + tab1 n) % 2) := by decide +kernel

/-! second target, rows 4 to 16 -/

/-- centre, window, largest coefficient, largest second difference of the row -/
def tab2 (m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  [(25, 24, 28, 24, 5), (36, 33, 38, 127, 10), (46, 46, 49, 796, 26), (58, 52, 66, 5839, 115),
    (73, 65, 82, 47755, 499), (88, 80, 100, 440205, 3123), (107, 97, 119, 4475314, 21631),
    (126, 116, 140, 49932632, 173197), (149, 136, 163, 610330716, 1572441), (172, 159, 187, 8095193910, 15936485),
    (197, 184, 213, 115395036780, 177748749), (226, 211, 242, 1757214866847, 2158263498),
    (255, 239, 273, 28542878732204, 28336461993)].getD (m - 4) (0, 0, 0, 0, 0)

/-- the row times the sum over the first `m+2` primes, and the row moved up by 4 and by 60 lanes -/
def ck (m : ℕ) : ℕ := Nat.mul (pk m) (sk (m+2))
def p4 (m : ℕ) : ℕ := Nat.mul (pk m) (Nat.pow BB 4)
def p60 (m : ℕ) : ℕ := Nat.mul (pk m) (Nat.pow BB 60)

/-- outside position `j`: beaten by the centre of its parity, by more than any shifted term or for every shift -/
def beat (m i0 U j i : ℕ) : Prop := ln (ck m) j + U < ln (ck m) i ∨ (j < 59 ∧ i0 < 58 ∧
  ∀ s < 60, ln (ck m) j + ln (p60 m) (60 + j - s) < ln (ck m) i + ln (p60 m) (60 + i - s))
noncomputable instance (m i0 U j i : ℕ) : Decidable (beat m i0 U j i) := by unfold beat; infer_instance

theorem small2a : ∀ m < 17, 4 ≤ m → pk m < BB ^ 600 ∧ ck m < BB ^ 600 ∧ (m+2) * fc m < BB ∧
    (∀ i < 600, ln (pk m) i ≤ (tab2 m).2.2.2.1) ∧
    (∀ x < 604, ln (p4 m) x + ln (p4 m) (x+4) ≤ (tab2 m).2.2.2.2 + 2 * ln (p4 m) (x+2)) := by decide +kernel
theorem small2b : ∀ m < 17, 4 ≤ m →
    (∀ j < 600, (j < (tab2 m).2.1 ∨ (tab2 m).2.2.1 < j) →
      beat m (tab2 m).1 (tab2 m).2.2.2.1 j ((tab2 m).1 + (j + (tab2 m).1) % 2)) ∧
    (tab2 m).2.2.2.1 < ln (ck m) (tab2 m).1 ∧ (tab2 m).2.2.2.1 < ln (ck m) ((tab2 m).1 + 1) := by decide +kernel
theorem small2c : ∀ m < 17, 4 ≤ m → (tab2 m).2.2.1 < 600 ∧ ∀ t < 600, (tab2 m).2.1 ≤ t → t + 4 ≤ (tab2 m).2.2.1 →
      (tab2 m).2.2.2.2 + ln (ck m) t + ln (ck m) (t+4) < 2 * ln (ck m) (t+2) := by decide +kernel

theorem fin2_small (m : ℕ) (h4 : 4 ≤ m) (h : m < 17) : Fin2At m := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := small2a m h h4
  obtain ⟨b1, b2, b3⟩ := small2b m h h4
  obtain ⟨c1, c2⟩ := small2c m h h4
  obtain ⟨e1, e2⟩ := pk_ok m (by omega)
  generalize tab2 m = T at *
  obtain ⟨i0, lo, hi, U, V⟩ := T
  simp only at *
  have ec : ∀ j : ℤ, lz (ck m) j = ∑ i ∈ range (m+2), bz m (j - q i) := by
    intro j
    have : ck m = pk m * ∑ i ∈ range (m+2), BB ^ q i := by rw [← sk_eq _ (by omega)]; rfl
    rw [this, lz_mul _ (fc m) _ e2 a3]
    exact sum_congr rfl fun i _ => (e1 _).symm
  have hU : ∀ j, bz m j ≤ U := by
    intro j
    rw [e1]
    rcases lt_or_ge j 0 with hj | hj
    · rw [lz_neg _ _ hj]; exact Int.natCast_nonneg _
    · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [lz_nat]
      rcases lt_or_ge x 600 with hx | hx
      · exact_mod_cast a4 x hx
      · rw [big_zero _ _ _ a1 hx]; exact_mod_cast Nat.zero_le _
  have h60 : ∀ i s : ℕ, s < 60 → bz m (i - s) = ln (p60 m) (60 + i - s) := by
    intro i s hs
    change _ = ((ln (pk m * BB ^ 60) (60 + i - s) : ℕ) : ℤ)
    rw [e1, ln_mul_pow]
    split_ifs with h1
    · rw [show (i:ℤ) - s = ((60 + i - s - 60 : ℕ) : ℤ) by omega, lz_nat]
    · rw [lz_neg _ _ (by omega)]; rfl
  refine fin2_core m lo hi V (lz (ck m)) ?_ ?_ ?_ ?_
  · intro j
    rw [ec, mul_sum, finsetSum_coeff]
    push_cast
    exact sum_congr rfl fun i _ => shift_coeff m _ j
  · intro j hj
    refine ⟨i0 + (j + i0) % 2, by omega, ?_⟩
    have crude : ln (ck m) j + U < ln (ck m) (i0 + (j + i0) % 2) → ∀ s : ℕ,
        lz (ck m) j + bz m (j - s) < lz (ck m) (i0 + (j + i0) % 2 : ℕ) + bz m ((i0 + (j + i0) % 2 : ℕ) - s) := by
      intro hh s
      have h1 := hU (j - s)
      have h2 := bz_nonneg m ((i0 + (j + i0) % 2 : ℕ) - s)
      rw [lz_nat, lz_nat]
      have h3 : ((ln (ck m) j : ℕ) : ℤ) + U < (ln (ck m) (i0 + (j + i0) % 2) : ℕ) := by exact_mod_cast hh
      linarith
    rcases lt_or_ge j 600 with hx | hx
    · rcases b1 j hx (by omega) with hh | ⟨g1, g2, g3⟩
      · exact crude hh
      · intro s
        rcases lt_or_ge s 60 with hs | hs
        · rw [h60 _ _ hs, h60 _ _ hs, lz_nat, lz_nat]
          exact_mod_cast g3 s hs
        · have g4 := g3 59 (by norm_num)
          have z : ∀ i : ℕ, i < 59 → ln (p60 m) (60 + i - 59) = 0 := by
            intro i hi
            have := h60 i 59 (by norm_num)
            rw [bz, if_neg (by push_cast; omega)] at this
            exact_mod_cast this.symm
          rw [z j g1, z _ (by omega)] at g4
          rw [bz, if_neg (by omega), bz, if_neg (by omega), lz_nat, lz_nat]
          exact_mod_cast g4
    · apply crude
      rw [big_zero _ _ _ a2 hx]
      rcases Nat.mod_two_eq_zero_or_one (j + i0) with h2 | h2 <;> rw [h2]
      · simpa using b2
      · simpa using b3
  · intro x
    have s4 : ∀ (y : ℕ) (x : ℤ), x = y - 4 → bz m x = ln (p4 m) y := by
      intro y x hx
      change _ = ((ln (pk m * BB ^ 4) y : ℕ) : ℤ)
      rw [e1, ln_mul_pow]
      split_ifs with h1
      · rw [show x = ((y - 4 : ℕ) : ℤ) by omega, lz_nat]
      · rw [lz_neg _ _ (by omega)]; rfl
    rcases lt_or_ge (x+4) 0 with hx | hx
    · rw [bz, if_neg (by omega), bz, if_neg (by omega), bz, if_neg (by omega)]
      simp
    · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le hx
      rw [s4 y x (by omega), s4 (y+4) (x+4) (by push_cast; omega), s4 (y+2) (x+2) (by push_cast; omega)]
      rcases lt_or_ge y 604 with hz | hz
      · have := a5 y hz
        have h3 : ((ln (p4 m) y : ℕ) : ℤ) + (ln (p4 m) (y+4) : ℕ) ≤ V + 2 * (ln (p4 m) (y+2) : ℕ) := by exact_mod_cast this
        linarith
      · have z : ∀ i, 604 ≤ i → ln (p4 m) i = 0 := by
          intro i hi
          change ln (pk m * BB ^ 4) i = 0
          rw [ln_mul_pow, if_pos (by omega), big_zero _ _ _ a1 (by omega)]
        rw [z _ hz, z _ (by omega), z _ (by omega)]
        simp
  · intro t h1 h2
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
    have := c2 y (by omega) (by omega) (by omega)
    rw [show (y:ℤ) + 2 = ((y+2 : ℕ) : ℤ) by push_cast; ring, show (y:ℤ) + 4 = ((y+4 : ℕ) : ℤ) by push_cast; ring,
      lz_nat, lz_nat, lz_nat]
    have h3 : (V:ℤ) + (ln (ck m) y : ℕ) + (ln (ck m) (y+4) : ℕ) < 2 * (ln (ck m) (y+2) : ℕ) := by exact_mod_cast this
    linarith

end A359.Fin

/-! Linking the chunks: start from the exact row 17, follow the stored rows. -/

namespace A359.Fin
open Finset Polynomial

theorem sq_eq (i : ℕ) : (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) = BB ^ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    change (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) * (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) = _
    rw [ih, ← pow_add]; congr 1; ring

theorem dbl_eq (k : ℕ) : dbl k = Rep (2 ^ k) := by
  induction k with
  | zero => simp [dbl, Rep]
  | succ k ih =>
    have e : dbl (k+1) = dbl k + dbl k * (Nat.rec BB (fun _ q => Nat.mul q q) k : ℕ) := rfl
    rw [e, sq_eq, ih, pow_succ, mul_two, Rep_add, mul_comm]

theorem rep_eq (x : ℕ) (h : Nat.beq (dbl 21) x = true) : x = Rep 2097152 := by
  rw [← Nat.eq_of_beq_eq_true h, dbl_eq]; norm_num

/-- all rows from 18 to `n` have the right shape, and row `n` is enclosed by the stored number -/
def Upto (n p A S E m F : ℕ) : Prop := Inv n p A S E m F ∧ ∀ i, 17 ≤ i → i < n → Good i

theorem start_max : ∀ i < 600, ln (pk 17) i ≤ 492122031272157 := by decide +kernel

theorem start (x : ℕ × ℕ) (h : and (Nat.beq (pk 17) x.1) (Nat.beq (sk 19) x.2) = true) :
    Upto 17 67 x.1 x.2 0 492122031272157 984244062544314 := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true h1, ← Nat.eq_of_beq_eq_true h2]
  obtain ⟨e1, -⟩ := pk_ok 17 le_rfl
  have hm : ∀ i, ln (pk 17) i ≤ 492122031272157 := by
    intro i
    rcases lt_or_ge i 600 with hi | hi
    · exact start_max i hi
    · rw [big_zero _ _ _ (small1 17 (by norm_num) (by norm_num)).1 hi]; exact Nat.zero_le _
  have hb : ∀ j, bz 17 j ≤ 492122031272157 := by
    intro j
    rw [e1]; unfold lz; split_ifs
    · exact_mod_cast hm _
    · norm_num
  refine ⟨⟨sk_eq 19 (by norm_num), ?_, hm, 0, 0, fun j => ?_, fun j => ?_, fun j => ?_⟩, fun i h1 h2 => by omega⟩
  · rw [q_small 18 (by norm_num)]; decide
  · rw [e1]; simp
  · rw [e1]; simp
  · have a0 := hb j; have a1 := hb (j+1); have a2 := hb (j+2); have a3 := hb (j+3)
    have b0 := bz_nonneg 17 j; have b1 := bz_nonneg 17 (j+1)
    have b2 := bz_nonneg 17 (j+2); have b3 := bz_nonneg 17 (j+3)
    unfold FT
    rw [abs_le]; push_cast; constructor <;> linarith

theorem next {Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ} {rows : List Row} {A S p n E m F : ℕ}
    (hR : Rb = Rep 2097152) (I : Upto n p A S E m F)
    (h : chk Rb L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F = true) : Upto nf pf Af Sf Ef mf Ff := by
  rw [hR] at h
  obtain ⟨g, -, I2⟩ := chk_sound L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F I.1 h
  refine ⟨I2, fun i h1 h2 => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact I.2 i h1 hi
  · exact g i hi h2

theorem nextB {Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ} {bs : List Block} {A S p n E m F : ℕ}
    (hR : Rb = Rep 2097152) (I : Upto n p A S E m F)
    (h : chb Rb L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F = true) : Upto nf pf Af Sf Ef mf Ff := by
  rw [hR] at h
  obtain ⟨g, -, I2⟩ := chb_sound L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F I.1 h
  refine ⟨I2, fun i h1 h2 => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact I.2 i h1 hi
  · exact g i hi h2

theorem fresh {Rb L n p A S E m F0 f F : ℕ} (hR : Rb = Rep 2097152) (I : Upto n p A S E m F0)
    (h : phk Rb L A E m f F = true) : Upto n p A S E m F := by
  rw [hR] at h
  exact ⟨phk_sound L n p A S E m F0 f F I.1 h, I.2⟩

theorem fin2_all {p A S E m F : ℕ} (I : Upto 1498 p A S E m F) : Fin2 := by
  intro n h4 hn
  rcases lt_or_ge n 17 with h | h
  · exact fin2_small n h4 h
  · exact fin2_of n (I.2 n h (by unfold n0 at hn; omega))

end A359.Fin
end

/-! ### fin/v2/Data -/
section
/-! generated by emit.py: the rows in chunks; every chunk stores its last row as an evaluated number -/

namespace A359.Fin

noncomputable def R21 : {x : ℕ // Nat.beq (dbl 21) x = true} := by
  refine Subtype.mk ?a ?_
  rotate_left
  · have h : dbl 21 = ?a := by conv => lhs; whnf
    decide +kernel

theorem hR : R21.1 = Rep 2097152 := rep_eq _ R21.2

noncomputable def c0 : {x : ℕ × ℕ // and (Nat.beq (pk 17) x.1) (Nat.beq (sk 19) x.2) = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : pk 17 = ?a := by conv => lhs; whnf
    have h : sk 19 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k0 : Upto 17 67 c0.1.1 c0.1.2 0 492122031272157 984244062544314 := start c0.1 c0.2

theorem f1 : phk R21.1 747 c0.1.1 0 492122031272157 595711657935 595711657936 = true := by decide +kernel

def r1 : List Row := [(71,36,0,216), (73,2,0,248), (79,2,3,282)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c1 : {x : ℕ × ℕ // chk R21.1 747 74 457 x.1 x.2 79 20 1 463870421355758388 688046964916141 r1
    c0.1.1 c0.1.2 67 17 0 492122031272157 595711657936 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 747) r1 c0.1.1 c0.1.2 = ?a := by conv => lhs; whnf
    have h : runS r1 c0.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k1 : Upto 20 79 c1.1.1 c1.1.2 1 463870421355758388 688046964916141 :=
  next hR (fresh hR k0 f1) c1.2

theorem f2 : phk R21.1 1083 c1.1.1 1 463870421355758388 311821408635931 311821408635934 = true := by decide +kernel

def r2 : List Row := [(83,3,4,310), (89,3,5,347), (97,4,4,385), (101,4,5,426)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c2 : {x : ℕ × ℕ // chk R21.1 1083 88 685 x.1 x.2 101 24 8 475275366711996093 426794133829399 r2
    c1.1.1 c1.1.2 79 20 1 463870421355758388 311821408635934 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1083) r2 c1.1.1 c1.1.2 = ?a := by conv => lhs; whnf
    have h : runS r2 c1.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k2 : Upto 24 101 c2.1.1 c2.1.2 8 475275366711996093 426794133829399 :=
  next hR (fresh hR k1 f2) c2.2

theorem f3 : phk R21.1 1452 c2.1.1 8 475275366711996093 175019739483762 175019739483779 = true := by decide +kernel

def r3 : List Row := [(103,5,5,459), (107,5,5,503), (109,6,5,548), (113,7,5,594)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c3 : {x : ℕ × ℕ // chk R21.1 1452 104 889 x.1 x.2 113 28 10 233203001729098014 109781249097131 r3
    c2.1.1 c2.1.2 101 24 8 475275366711996093 175019739483779 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1452) r3 c2.1.1 c2.1.2 = ?a := by conv => lhs; whnf
    have h : runS r3 c2.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k3 : Upto 28 113 c3.1.1 c3.1.2 10 233203001729098014 109781249097131 :=
  next hR (fresh hR k2 f3) c3.2

theorem f4 : phk R21.1 1884 c3.1.1 10 233203001729098014 51511571630155 51511571630176 = true := by decide +kernel

def r4 : List Row := [(127,8,5,634), (131,8,5,683), (137,9,5,734), (139,11,5,786)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c4 : {x : ℕ × ℕ // chk R21.1 1884 120 1130 x.1 x.2 139 32 16 199495507038680682 54677596571072 r4
    c3.1.1 c3.1.2 113 28 10 233203001729098014 51511571630176 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1884) r4 c3.1.1 c3.1.2 = ?a := by conv => lhs; whnf
    have h : runS r4 c3.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k4 : Upto 32 139 c4.1.1 c4.1.2 16 199495507038680682 54677596571072 :=
  next hR (fresh hR k3 f4) c4.2

theorem f5 : phk R21.1 2369 c4.1.1 16 199495507038680682 28161970523430 28161970523463 = true := by decide +kernel

def r5 : List Row := [(149,10,5,833), (151,12,5,888), (157,12,5,946), (163,13,6,1005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c5 : {x : ℕ × ℕ // chk R21.1 2369 136 1400 x.1 x.2 163 36 18 138658123839393137 23789701700472 r5
    c4.1.1 c4.1.2 139 32 16 199495507038680682 28161970523463 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 2369) r5 c4.1.1 c4.1.2 = ?a := by conv => lhs; whnf
    have h : runS r5 c4.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k5 : Upto 36 163 c5.1.1 c5.1.2 18 138658123839393137 23789701700472 :=
  next hR (fresh hR k4 f5) c5.2

theorem f6 : phk R21.1 2877 c5.1.1 18 138658123839393137 13072416526499 13072416526536 = true := by decide +kernel

def r6 : List Row := [(167,18,5,1053), (173,15,5,1115), (179,16,6,1178), (181,21,5,1239)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c6 : {x : ℕ × ℕ // chk R21.1 2877 154 1670 x.1 x.2 181 40 29 149032896632464022 16744944555077 r6
    c5.1.1 c5.1.2 163 36 18 138658123839393137 13072416526536 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 2877) r6 c5.1.1 c5.1.2 = ?a := by conv => lhs; whnf
    have h : runS r6 c5.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k6 : Upto 40 181 c6.1.1 c6.1.2 29 149032896632464022 16744944555077 :=
  next hR (fresh hR k5 f6) c6.2

theorem f7 : phk R21.1 3585 c6.1.1 29 149032896632464022 9771418320408 9771418320467 = true := by decide +kernel

def r7 : List Row := [(191,18,5,1296), (193,19,6,1364), (197,24,5,1429), (199,21,6,1500), (211,27,5,1567)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c7 : {x : ℕ × ℕ // chk R21.1 3585 174 2115 x.1 x.2 211 45 48 168145052783127281 13400995415822 r7
    c6.1.1 c6.1.2 181 40 29 149032896632464022 9771418320467 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 3585) r7 c6.1.1 c6.1.2 = ?a := by conv => lhs; whnf
    have h : runS r7 c6.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k7 : Upto 45 211 c7.1.1 c7.1.2 48 168145052783127281 13400995415822 :=
  next hR (fresh hR k6 f7) c7.2

theorem f8 : phk R21.1 4351 c7.1.1 48 168145052783127281 7358149712256 7358149712353 = true := by decide +kernel

def r8 : List Row := [(223,23,6,1630), (227,30,6,1700), (229,32,5,1770), (233,26,6,1849), (239,34,6,1922)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c8 : {x : ℕ × ℕ // chk R21.1 4351 196 2525 x.1 x.2 239 50 34 81922122554218133 4274443561530 r8
    c7.1.1 c7.1.2 211 45 48 168145052783127281 7358149712353 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 4351) r8 c7.1.1 c7.1.2 = ?a := by conv => lhs; whnf
    have h : runS r8 c7.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k8 : Upto 50 239 c8.1.1 c8.1.2 34 81922122554218133 4274443561530 :=
  next hR (fresh hR k7 f8) c8.2

theorem f9 : phk R21.1 5166 c8.1.1 34 81922122554218133 2492160217581 2492160217650 = true := by decide +kernel

def r9 : List Row := [(241,36,5,1985), (251,28,6,2070), (257,38,6,2147), (263,39,6,2226), (269,41,6,2305)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c9 : {x : ℕ × ℕ // chk R21.1 5166 218 2963 x.1 x.2 269 55 37 65424502775547113 2332390621370 r9
    c8.1.1 c8.1.2 239 50 34 81922122554218133 2492160217650 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 5166) r9 c8.1.1 c8.1.2 = ?a := by conv => lhs; whnf
    have h : runS r9 c8.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k9 : Upto 55 269 c9.1.1 c9.1.2 37 65424502775547113 2332390621370 :=
  next hR (fresh hR k8 f9) c9.2

theorem f10 : phk R21.1 6042 c9.1.1 37 65424502775547113 1433968690109 1433968690184 = true := by decide +kernel

def r10 : List Row := [(271,43,6,2374), (277,45,5,2455), (281,35,6,2548), (283,45,6,2634), (293,47,6,2720)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c10 : {x : ℕ × ℕ // chk R21.1 6042 240 3428 x.1 x.2 293 60 62 81947279173940220 2074066012084 r10
    c9.1.1 c9.1.2 269 55 37 65424502775547113 1433968690184 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 6042) r10 c9.1.1 c9.1.2 = ?a := by conv => lhs; whnf
    have h : runS r10 c9.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k10 : Upto 60 293 c10.1.1 c10.1.2 62 81947279173940220 2074066012084 :=
  next hR (fresh hR k9 f10) c10.2

theorem f11 : phk R21.1 7165 c10.1.1 62 81947279173940220 1334103653319 1334103653444 = true := by decide +kernel

def r11 : List Row := [(307,49,6,2794), (311,51,6,2882), (313,52,6,2972), (317,53,6,3063), (331,55,6,3155), (337,55,7,3250)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c11 : {x : ℕ × ℕ // chk R21.1 7165 266 4105 x.1 x.2 337 66 41 40133465347474010 764964471462 r11
    c10.1.1 c10.1.2 293 60 62 81947279173940220 1334103653444 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 7165) r11 c10.1.1 c10.1.2 = ?a := by conv => lhs; whnf
    have h : runS r11 c10.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k11 : Upto 66 337 c11.1.1 c11.1.2 41 40133465347474010 764964471462 :=
  next hR (fresh hR k10 f11) c11.2

theorem f12 : phk R21.1 8354 c11.1.1 41 40133465347474010 471853536490 471853536573 = true := by decide +kernel

def r12 : List Row := [(347,74,6,3313), (349,61,6,3408), (353,61,6,3505), (359,61,6,3605), (367,62,6,3707), (373,64,6,3809)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c12 : {x : ℕ × ℕ // chk R21.1 8354 296 4745 x.1 x.2 373 72 93 67344120387806586 915840671802 r12
    c11.1.1 c11.1.2 337 66 41 40133465347474010 471853536573 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 8354) r12 c11.1.1 c11.1.2 = ?a := by conv => lhs; whnf
    have h : runS r12 c11.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k12 : Upto 72 373 c12.1.1 c12.1.2 93 67344120387806586 915840671802 :=
  next hR (fresh hR k11 f12) c12.2

theorem f13 : phk R21.1 9598 c12.1.1 93 67344120387806586 586653653883 586653654070 = true := by decide +kernel

def r13 : List Row := [(379,64,7,3901), (383,86,6,3987), (389,70,6,4092), (397,69,7,4201), (401,92,6,4290), (409,73,6,4400)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c13 : {x : ℕ × ℕ // chk R21.1 9598 324 5373 x.1 x.2 409 78 84 46344440121160218 461763080507 r13
    c12.1.1 c12.1.2 373 72 93 67344120387806586 586653654070 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 9598) r13 c12.1.1 c12.1.2 = ?a := by conv => lhs; whnf
    have h : runS r13 c12.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k13 : Upto 78 409 c13.1.1 c13.1.2 84 46344440121160218 461763080507 :=
  next hR (fresh hR k12 f13) c13.2

theorem f14 : phk R21.1 10941 c13.1.1 84 46344440121160218 306209738933 306209739102 = true := by decide +kernel

def r14 : List Row := [(419,73,7,4500), (421,99,6,4590), (431,77,6,4706), (433,77,7,4824), (439,102,6,4920), (443,82,7,5039)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c14 : {x : ℕ × ℕ // chk R21.1 10941 352 6089 x.1 x.2 443 84 59 25194286500062782 188548375621 r14
    c13.1.1 c13.1.2 409 78 84 46344440121160218 306209739102 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 10941) r14 c13.1.1 c13.1.2 = ?a := by conv => lhs; whnf
    have h : runS r14 c13.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k14 : Upto 84 443 c14.1.1 c14.1.2 59 25194286500062782 188548375621 :=
  next hR (fresh hR k13 f14) c14.2

theorem f15 : phk R21.1 12599 c14.1.1 59 25194286500062782 128846724106 128846724225 = true := by decide +kernel

def r15 : List Row := [(449,106,6,5119), (457,85,6,5241), (461,82,7,5368), (463,110,6,5471), (467,89,7,5597), (479,113,6,5702), (487,92,7,5830)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c15 : {x : ℕ × ℕ // chk R21.1 12599 386 7094 x.1 x.2 487 91 89 29911526944200728 174851831535 r15
    c14.1.1 c14.1.2 443 84 59 25194286500062782 128846724225 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 12599) r15 c14.1.1 c14.1.2 = ?a := by conv => lhs; whnf
    have h : runS r15 c14.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k15 : Upto 91 487 c15.1.1 c15.1.2 89 29911526944200728 174851831535 :=
  next hR (fresh hR k14 f15) c15.2

theorem f16 : phk R21.1 14247 c15.1.1 89 29911526944200728 116204442868 116204443047 = true := by decide +kernel

def r16 : List Row := [(491,117,7,5920), (499,125,6,6022), (503,95,7,6156), (509,124,6,6265), (521,97,7,6403), (523,126,7,6515), (541,134,6,6622)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c16 : {x : ℕ × ℕ // chk R21.1 14247 420 7907 x.1 x.2 541 98 116 30324837635458881 133228957455 r16
    c15.1.1 c15.1.2 487 91 89 29911526944200728 116204443047 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 14247) r16 c15.1.1 c15.1.2 = ?a := by conv => lhs; whnf
    have h : runS r16 c15.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k16 : Upto 98 541 c16.1.1 c16.1.2 116 30324837635458881 133228957455 :=
  next hR (fresh hR k15 f16) c16.2

theorem f17 : phk R21.1 16111 c16.1.1 116 30324837635458881 91493411355 91493411588 = true := by decide +kernel

def r17 : List Row := [(547,101,7,6652), (557,132,7,6767), (563,139,6,6952), (569,105,7,6952), (571,137,7,7222), (577,144,6,7222), (587,107,7,7496)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c17 : {x : ℕ × ℕ // chk R21.1 16111 648 8811 x.1 x.2 587 105 120 25151092529725588 85438000722 r17
    c16.1.1 c16.1.2 541 98 116 30324837635458881 91493411588 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 16111) r17 c16.1.1 c16.1.2 = ?a := by conv => lhs; whnf
    have h : runS r17 c16.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k17 : Upto 105 587 c17.1.1 c17.1.2 120 25151092529725588 85438000722 :=
  next hR (fresh hR k16 f17) c17.2

def r18 : List Row := [(593,141,7,7592), (599,149,7,7592), (601,151,6,7834), (607,112,7,7834), (613,149,7,8129), (617,153,7,8129), (619,158,7,8385), (631,161,7,8385)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c18 : {x : ℕ × ℕ // chk R21.1 18217 708 9917 x.1 x.2 631 113 89 14757615172731519 56554398917 r18
    c17.1.1 c17.1.2 587 105 120 25151092529725588 85438000722 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 18217) r18 c17.1.1 c17.1.2 = ?a := by conv => lhs; whnf
    have h : runS r18 c17.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k18 : Upto 113 631 c18.1.1 c18.1.2 89 14757615172731519 56554398917 :=
  next hR k17 c18.2

def r19 : List Row := [(641,164,6,8606), (643,119,7,8606), (647,157,7,8921), (653,163,7,8921), (659,168,7,9193), (661,171,7,9193), (673,173,7,9464), (677,176,7,9464)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c19 : {x : ℕ × ℕ // chk R21.1 20476 774 11096 x.1 x.2 677 121 113 15177371829785662 65180998269 r19
    c18.1.1 c18.1.2 631 113 89 14757615172731519 56554398917 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 20476) r19 c18.1.1 c18.1.2 = ?a := by conv => lhs; whnf
    have h : runS r19 c18.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k19 : Upto 121 677 c19.1.1 c19.1.2 113 15177371829785662 65180998269 :=
  next hR k18 c19.2

def r20 : List Row := [(683,176,7,9695), (691,179,7,9695), (701,180,7,9975), (709,181,7,9975), (719,181,7,10265), (727,186,7,10265), (733,186,7,10557), (739,188,7,10557), (743,190,7,10856)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c20 : {x : ℕ × ℕ // chk R21.1 23093 864 12534 x.1 x.2 743 130 126 13413787238773686 65061714580 r20
    c19.1.1 c19.1.2 677 121 113 15177371829785662 65180998269 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 23093) r20 c19.1.1 c19.1.2 = ?a := by conv => lhs; whnf
    have h : runS r20 c19.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k20 : Upto 130 743 c20.1.1 c20.1.2 126 13413787238773686 65061714580 :=
  next hR k19 c20.2

def r21 : List Row := [(751,189,7,10966), (757,191,7,10966), (761,193,7,11278), (769,193,7,11278), (773,194,7,11598), (787,197,7,11598), (797,198,8,11923), (809,268,7,11923), (811,214,7,11923)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c21 : {x : ℕ × ℕ // chk R21.1 25832 950 13916 x.1 x.2 811 139 128 11045249932454349 59868241240 r21
    c20.1.1 c20.1.2 743 130 126 13413787238773686 65061714580 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 25832) r21 c20.1.1 c20.1.2 = ?a := by conv => lhs; whnf
    have h : runS r21 c20.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k21 : Upto 139 811 c21.1.1 c21.1.2 128 11045249932454349 59868241240 :=
  next hR k20 c21.2

def r22 : List Row := [(821,209,7,12302), (823,206,7,12302), (827,206,7,12642), (829,207,7,12642), (839,208,8,12991), (853,279,7,12991), (857,225,7,12991), (859,218,7,13440), (863,216,8,13440)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c22 : {x : ℕ × ℕ // chk R21.1 28810 1020 15488 x.1 x.2 863 148 113 8142899299727500 48843985251 r22
    c21.1.1 c21.1.2 811 139 128 11045249932454349 59868241240 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 28810) r22 c21.1.1 c21.1.2 = ?a := by conv => lhs; whnf
    have h : runS r22 c21.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k22 : Upto 148 863 c22.1.1 c22.1.2 113 8142899299727500 48843985251 :=
  next hR k21 c22.2

def r23 : List Row := [(877,291,7,13680), (881,229,7,13680), (883,225,7,14035), (887,220,8,14035), (907,301,7,14035), (911,235,7,14517), (919,229,7,14517), (929,226,8,14903), (937,307,7,14903), (941,240,7,14903)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c23 : {x : ℕ × ℕ // chk R21.1 32111 1118 17313 x.1 x.2 941 158 218 12728461749497445 85352104414 r23
    c22.1.1 c22.1.2 863 148 113 8142899299727500 48843985251 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 32111) r23 c22.1.1 c22.1.2 = ?a := by conv => lhs; whnf
    have h : runS r23 c22.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k23 : Upto 158 941 c23.1.1 c23.1.2 218 12728461749497445 85352104414 :=
  next hR k22 c23.2

def r24 : List Row := [(947,233,8,15356), (953,315,7,15356), (967,246,7,15356), (971,238,8,15872), (977,321,7,15872), (983,249,7,15872), (991,241,8,16406), (997,328,7,16406), (1009,253,8,16406), (1013,336,7,16863)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c24 : {x : ℕ × ℕ // chk R21.1 35541 1224 18961 x.1 x.2 1013 168 194 9363433704069804 69553711314 r24
    c23.1.1 c23.1.2 941 158 218 12728461749497445 85352104414 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 35541) r24 c23.1.1 c23.1.2 = ?a := by conv => lhs; whnf
    have h : runS r24 c23.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k24 : Upto 168 1013 c24.1.1 c24.1.2 194 9363433704069804 69553711314 :=
  next hR k23 c24.2

theorem f25 : phk R21.1 39500 c24.1.1 194 9363433704069804 4509044324 4509044713 = true := by decide +kernel

def r25 : List Row := [(1019,260,7,17017), (1021,247,8,17017), (1031,336,7,17017), (1033,261,8,17587), (1039,345,7,17587), (1049,266,8,17587), (1051,350,7,18068), (1061,269,8,18068), (1063,354,7,18068), (1069,270,8,18647), (1087,360,7,18647)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c25 : {x : ℕ × ℕ // chk R21.1 39500 1324 21159 x.1 x.2 1087 179 219 8754870673212892 4671893165 r25
    c24.1.1 c24.1.2 1013 168 194 9363433704069804 4509044713 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 39500) r25 c24.1.1 c24.1.2 = ?a := by conv => lhs; whnf
    have h : runS r25 c24.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k25 : Upto 179 1087 c25.1.1 c25.1.2 219 8754870673212892 4671893165 :=
  next hR (fresh hR k24 f25) c25.2

def r26 : List Row := [(1091,272,8,18954), (1093,366,7,18954), (1097,274,8,18954), (1103,368,7,19467), (1109,277,8,19467), (1117,371,7,19467), (1123,277,8,20092), (1129,374,8,20092), (1151,391,7,20092), (1153,289,8,20617), (1163,385,7,20617)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c26 : {x : ℕ × ℕ // chk R21.1 43580 1440 23186 x.1 x.2 1163 190 241 8005279807135253 4716042319 r26
    c25.1.1 c25.1.2 1087 179 219 8754870673212892 4671893165 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 43580) r26 c25.1.1 c25.1.2 = ?a := by conv => lhs; whnf
    have h : runS r26 c25.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k26 : Upto 190 1163 c26.1.1 c26.1.2 241 8005279807135253 4716042319 :=
  next hR k25 c26.2

def r27 : List Row := [(1171,285,8,20959), (1181,385,7,20959), (1187,287,8,20959), (1193,385,8,21531), (1201,405,7,21531), (1213,298,8,21531), (1217,394,8,22093), (1223,413,7,22093), (1229,304,8,22093), (1231,399,8,22666), (1237,419,7,22666), (1249,308,8,22666)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c27 : {x : ℕ × ℕ // chk R21.1 48347 1554 25834 x.1 x.2 1249 202 198 5447064827475829 3557590327 r27
    c26.1.1 c26.1.2 1163 190 241 8005279807135253 4716042319 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 48347) r27 c26.1.1 c26.1.2 = ?a := by conv => lhs; whnf
    have h : runS r27 c26.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k27 : Upto 202 1249 c27.1.1 c27.1.2 198 5447064827475829 3557590327 :=
  next hR k26 c27.2

def r28 : List Row := [(1259,402,8,23174), (1277,428,7,23174), (1279,309,8,23174), (1283,407,8,23779), (1289,432,7,23779), (1291,313,8,23779), (1297,411,8,24403), (1301,433,7,24403), (1303,317,8,24403), (1307,417,8,25046), (1319,435,8,25046), (1321,448,7,25046), (1327,328,8,25675)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c28 : {x : ℕ × ℕ // chk R21.1 53704 1720 28810 x.1 x.2 1327 215 277 6346296592553777 4601933628 r28
    c27.1.1 c27.1.2 1249 202 198 5447064827475829 3557590327 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 53704) r28 c27.1.1 c27.1.2 = ?a := by conv => lhs; whnf
    have h : runS r28 c27.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k28 : Upto 215 1327 c28.1.1 c28.1.2 277 6346296592553777 4601933628 :=
  next hR k27 c28.2

def r29 : List Row := [(1361,423,8,25791), (1367,443,8,25791), (1373,457,8,25791), (1381,464,7,25791), (1399,336,8,26605), (1409,432,8,26605), (1423,454,8,26605), (1427,465,8,26605), (1429,473,7,27351), (1433,342,8,27351), (1439,439,8,27351), (1447,461,8,28074), (1451,472,8,28074)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c29 : {x : ℕ × ℕ // chk R21.1 59069 1882 31396 x.1 x.2 1451 228 212 4062429433132265 3238300840 r29
    c28.1.1 c28.1.2 1327 215 277 6346296592553777 4601933628 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 59069) r29 c28.1.1 c28.1.2 = ?a := by conv => lhs; whnf
    have h : runS r29 c28.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k29 : Upto 228 1451 c29.1.1 c29.1.2 212 4062429433132265 3238300840 :=
  next hR k28 c29.2

def r30 : List Row := [(1453,479,8,28388), (1459,487,7,28388), (1471,347,8,28388), (1481,448,8,29122), (1483,469,8,29122), (1487,482,8,29122), (1489,490,8,29122), (1493,494,8,29924), (1499,499,8,29924), (1511,501,8,29924), (1523,503,7,29924), (1531,353,8,30858), (1543,463,8,30858), (1549,483,8,30858)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c30 : {x : ℕ × ℕ // chk R21.1 65345 2004 34953 x.1 x.2 1549 242 322 5135960973981425 4523058793 r30
    c29.1.1 c29.1.2 1451 228 212 4062429433132265 3238300840 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 65345) r30 c29.1.1 c29.1.2 = ?a := by conv => lhs; whnf
    have h : runS r30 c29.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k30 : Upto 242 1549 c30.1.1 c30.1.2 322 5135960973981425 4523058793 :=
  next hR k29 c30.2

def r31 : List Row := [(1553,497,8,31455), (1559,502,8,31455), (1567,505,8,31455), (1571,509,8,31455), (1579,510,8,32317), (1583,513,8,32317), (1597,519,8,32317), (1601,520,8,32317), (1607,521,8,33187), (1609,521,8,33187), (1613,523,8,33187), (1619,526,8,33187), (1621,528,8,34086), (1627,529,8,34086), (1637,530,8,34086)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c31 : {x : ℕ × ℕ // chk R21.1 71941 2184 38302 x.1 x.2 1637 257 274 3663305607795893 3563552609 r31
    c30.1.1 c30.1.2 1549 242 322 5135960973981425 4523058793 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 71941) r31 c30.1.1 c30.1.2 = ?a := by conv => lhs; whnf
    have h : runS r31 c30.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k31 : Upto 257 1637 c31.1.1 c31.1.2 274 3663305607795893 3563552609 :=
  next hR k30 c31.2

def r32 : List Row := [(1657,531,8,34675), (1663,532,8,34675), (1667,534,8,34675), (1669,535,8,34675), (1693,536,8,35631), (1697,537,8,35631), (1699,539,8,35631), (1709,539,8,35631), (1721,541,8,36625), (1723,541,9,36625), (1733,740,8,36625), (1741,590,8,36625), (1747,570,8,36625), (1753,563,8,37636), (1759,559,8,37636)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c32 : {x : ℕ × ℕ // chk R21.1 78847 2396 41776 x.1 x.2 1759 272 280 3128225543741831 3342485541 r32
    c31.1.1 c31.1.2 1637 257 274 3663305607795893 3563552609 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 78847) r32 c31.1.1 c31.1.2 = ?a := by conv => lhs; whnf
    have h : runS r32 c31.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k32 : Upto 272 1759 c32.1.1 c32.1.2 280 3128225543741831 3342485541 :=
  next hR k31 c32.2

def r33 : List Row := [(1777,557,8,38043), (1783,557,8,38043), (1787,556,8,38043), (1789,555,8,38043), (1801,555,9,39123), (1811,760,8,39123), (1823,604,8,39123), (1831,583,8,39123), (1847,573,8,39123), (1861,571,8,40240), (1867,569,8,40240), (1871,567,9,40240), (1873,775,8,40240), (1877,617,8,41142), (1879,594,8,41142), (1889,583,8,41142)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c33 : {x : ℕ × ℕ // chk R21.1 86697 2610 46044 x.1 x.2 1889 288 365 3433529279257680 4032180823 r33
    c32.1.1 c32.1.2 1759 272 280 3128225543741831 3342485541 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 86697) r33 c32.1.1 c32.1.2 = ?a := by conv => lhs; whnf
    have h : runS r33 c32.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k33 : Upto 288 1889 c33.1.1 c33.1.2 365 3433529279257680 4032180823 :=
  next hR k32 c33.2

def r34 : List Row := [(1901,577,8,41859), (1907,574,9,41859), (1913,789,8,41859), (1931,620,8,41859), (1933,608,8,42798), (1949,591,8,42798), (1951,585,9,42798), (1973,797,8,42798), (1979,631,8,43782), (1987,613,8,43782), (1993,600,9,43782), (1997,811,8,43782), (1999,636,8,44767), (2003,619,8,44767), (2011,608,8,44767), (2017,599,9,44767), (2027,811,8,45833)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c34 : {x : ℕ × ℕ // chk R21.1 95241 2888 50494 x.1 x.2 2027 305 344 2719312535133334 3521758527 r34
    c33.1.1 c33.1.2 1889 288 365 3433529279257680 4032180823 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 95241) r34 c33.1.1 c33.1.2 = ?a := by conv => lhs; whnf
    have h : runS r34 c33.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k34 : Upto 305 2027 c34.1.1 c34.1.2 344 2719312535133334 3521758527 :=
  next hR k33 c34.2

def r35 : List Row := [(2029,638,8,46046), (2039,619,9,46046), (2053,842,8,46046), (2063,649,8,46046), (2069,631,8,47080), (2081,617,9,47080), (2083,838,8,47080), (2087,650,8,47080), (2089,631,9,48177), (2099,857,8,48177), (2111,659,8,48177), (2113,637,9,48177), (2129,866,8,48177), (2131,662,8,49368), (2137,643,9,49368), (2141,871,8,49368), (2143,672,8,49368), (2153,643,9,50501)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c35 : {x : ℕ × ℕ // chk R21.1 104733 3054 55633 x.1 x.2 2153 323 265 1755125133777922 2499980161 r35
    c34.1.1 c34.1.2 2027 305 344 2719312535133334 3521758527 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 104733) r35 c34.1.1 c34.1.2 = ?a := by conv => lhs; whnf
    have h : runS r35 c34.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k35 : Upto 323 2153 c35.1.1 c35.1.2 265 1755125133777922 2499980161 :=
  next hR k34 c35.2

theorem f36 : phk R21.1 114718 c35.1.1 265 1755125133777922 92998831 92999362 = true := by decide +kernel

def r36 : List Row := [(2161,879,8,50467), (2179,672,8,50467), (2203,646,9,50467), (2207,883,8,50467), (2213,676,8,51625), (2221,649,9,51625), (2237,887,8,51625), (2239,677,8,51625), (2243,652,9,52853), (2251,889,8,52853), (2267,682,9,52853), (2269,914,8,52853), (2273,697,8,52853), (2281,661,9,54209), (2287,905,8,54209), (2293,691,9,54209), (2297,925,8,54209), (2309,701,9,54209), (2311,937,8,54209)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c36 : {x : ℕ × ℕ // chk R21.1 114718 3362 60889 x.1 x.2 2311 342 368 2060669423732609 120076731 r36
    c35.1.1 c35.1.2 2153 323 265 1755125133777922 92999362 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 114718) r36 c35.1.1 c35.1.2 = ?a := by conv => lhs; whnf
    have h : runS r36 c35.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k36 : Upto 342 2311 c36.1.1 c36.1.2 368 2060669423732609 120076731 :=
  next hR (fresh hR k35 f36) c36.2

def r37 : List Row := [(2333,713,8,55607), (2339,673,9,55607), (2341,917,8,55607), (2347,702,9,55607), (2351,937,8,55607), (2357,716,9,57063), (2371,947,8,57063), (2377,720,9,57063), (2381,956,8,57063), (2383,726,8,57063), (2389,680,9,58526), (2393,929,8,58526), (2399,713,9,58526), (2411,949,8,58526), (2417,723,9,58526), (2423,959,8,59836), (2437,727,9,59836), (2441,967,8,59836), (2447,732,9,59836), (2459,971,8,59836)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c37 : {x : ℕ × ℕ // chk R21.1 126162 3540 67015 x.1 x.2 2459 362 519 2458105774008558 157240740 r37
    c36.1.1 c36.1.2 2311 342 368 2060669423732609 120076731 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 126162) r37 c36.1.1 c36.1.2 = ?a := by conv => lhs; whnf
    have h : runS r37 c36.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k37 : Upto 362 2459 c37.1.1 c37.1.2 519 2458105774008558 157240740 :=
  next hR k36 c37.2

def r38 : List Row := [(2467,733,9,61117), (2473,975,8,61117), (2477,736,9,61117), (2503,976,8,61117), (2521,740,9,61117), (2531,978,9,62477), (2539,1041,8,62477), (2543,771,9,62477), (2549,1003,8,62477), (2551,761,9,62477), (2557,996,8,62477), (2579,755,9,64191), (2591,994,8,64191), (2593,754,9,64191), (2609,993,9,64191), (2617,1055,8,64191), (2621,783,9,64191), (2633,1016,8,65771), (2647,769,9,65771), (2657,1004,8,65771), (2659,768,9,65771)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c38 : {x : ℕ × ℕ // chk R21.1 138520 4066 73337 x.1 x.2 2659 383 414 1653911537428863 116046817 r38
    c37.1.1 c37.1.2 2459 362 519 2458105774008558 157240740 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 138520) r38 c37.1.1 c37.1.2 = ?a := by conv => lhs; whnf
    have h : runS r38 c37.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k38 : Upto 383 2659 c38.1.1 c38.1.2 414 1653911537428863 116046817 :=
  next hR k37 c38.2

def r39 : List Row := [(2663,998,9,66894), (2671,1071,8,66894), (2677,786,9,66894), (2683,1025,8,66894), (2687,775,9,66894), (2689,1017,9,68379), (2693,1081,8,68379), (2699,791,9,68379), (2707,1034,8,68379), (2711,782,9,68379), (2713,1020,9,69922), (2719,1088,8,69922), (2729,797,9,69922), (2731,1039,9,69922), (2741,1104,8,69922), (2749,805,9,69922), (2753,1050,9,71663), (2767,1113,8,71663), (2777,809,9,71663), (2789,1057,9,71663), (2791,1118,8,71663), (2797,811,9,71663)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c39 : {x : ℕ × ℕ // chk R21.1 151540 4460 80186 x.1 x.2 2797 405 415 1385444986267039 106920492 r39
    c38.1.1 c38.1.2 2659 383 414 1653911537428863 116046817 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 151540) r39 c38.1.1 c38.1.2 = ?a := by conv => lhs; whnf
    have h : runS r39 c38.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k39 : Upto 405 2797 c39.1.1 c39.1.2 415 1385444986267039 106920492 :=
  next hR k38 c39.2

def r40 : List Row := [(2801,1063,9,73470), (2803,1123,8,73470), (2819,813,9,73470), (2833,1068,9,73470), (2837,1124,8,73470), (2843,820,9,75088), (2851,1068,9,75088), (2857,1128,8,75088), (2861,821,9,75088), (2879,1071,9,75088), (2887,1129,8,75088), (2897,821,9,77052), (2903,1075,9,77052), (2909,1134,9,77052), (2917,1168,8,77052)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c40 : {x : ℕ × ℕ // chk R21.1 160484 4416 82598 x.1 x.2 2917 420 598 1792845960922038 146396238 r40
    c39.1.1 c39.1.2 2797 405 415 1385444986267039 106920492 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 160484) r40 c39.1.1 c39.1.2 = ?a := by conv => lhs; whnf
    have h : runS r40 c39.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k40 : Upto 420 2917 c40.1.1 c40.1.2 598 1792845960922038 146396238 :=
  next hR k39 c40.2

def r41 : List Block := [([2927,2939],831,18,77292,5866,1687536401436491,1657764544329202), ([2953,2957],2093,17,79174,5910,1145544952103322,1125665768330571), ([2963,2969],1848,18,79809,5932,1570037203734993,1543207344438302), ([2971,2999],2268,17,80704,5970,1086094098484948,1067798522399111), ([3001,3011],1912,18,81194,6012,1516790396656557,1491628478585434), ([3019,3023],2316,17,82055,6042,1069066473720862,1051616277176231), ([3037,3041],1936,18,82527,6078,1521059243985299,1496602453169487), ([3049,3061],2341,17,83394,6110,1092122062492663,1074818468446328), ([3067,3079],1950,18,83871,6146,1582783210404481,1558086772141981), ([3083,3089],2357,17,84755,6172,1157493253757827,1139688925933209), ([3109,3119],1959,18,85246,6228,1708457650920648,1682580043366254), ([3121,3137],2367,18,86151,6258,1272331696718275,1253336382594120)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c41 : {x : ℕ × ℕ // chb R21.1 179636 3712 98632 x.1 x.2 3137 444 385 963286101713852 90914375 r41
    c40.1.1 c40.1.2 2917 420 598 1792845960922038 146396238 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 179636) r41 c40.1.1 c40.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r41 c40.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k41 : Upto 444 3137 c41.1.1 c41.1.2 385 963286101713852 90914375 :=
  nextB hR k40 c41.2

def r42 : List Block := [([3163,3167],2454,17,86545,6330,956134453573161,940255902207340), ([3169,3181],2006,18,86985,6350,1450011764365615,1426279124971541), ([3187,3191],2406,17,87888,6378,1109381051583940,1091483098193994), ([3203,3209],1990,18,88407,6412,1712732043850339,1685497943424420), ([3217,3221],2398,18,89357,6438,1333891548657826,1312983741562259), ([3229,3251],2484,17,89915,6480,1048062444237258,1031878975424715), ([3253,3257],2023,18,90402,6510,1661508219126709,1636198147815413), ([3259,3271],2427,18,91365,6530,1328585819531168,1308640041006394), ([3299,3301],2507,18,91939,6600,1071673297939870,1055813013654553), ([3307,3313],2553,17,92450,6620,871974412394653,859264779627420), ([3319,3323],2059,18,92929,6642,1431289451763677,1410711842032542), ([3329,3331],2463,18,93918,6660,1184834656001827,1168041476297397), ([3343,3347],2537,18,94518,6690,989256541241259,975424220120439)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c42 : {x : ℕ × ℕ // chb R21.1 196810 3948 106317 x.1 x.2 3347 470 383 838941956315714 87026700 r42
    c41.1.1 c41.1.2 3137 444 385 963286101713852 90914375 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 196810) r42 c41.1.1 c41.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r42 c41.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k42 : Upto 470 3347 c42.1.1 c42.1.2 383 838941956315714 87026700 :=
  nextB hR k41 c42.2

def r43 : List Block := [([3359,3361],2580,17,94930,6720,833038987264387,820010805291293), ([3371,3373],2073,18,95444,6744,1414950501489069,1393129296813834), ([3389,3391],2480,18,96480,6780,1211884647743445,1193438882147956), ([3407,3413],2553,18,97125,6820,1046742734962633,1031043205142609), ([3433,3449],2593,18,97712,6882,911720672946375,898233701009327), ([3457,3461],2620,17,98274,6918,800776139779047,789081359824212), ([3463,3467],2096,18,98825,6930,1418412424029630,1397989053306846), ([3469,3491],2503,18,99916,6960,1266664165319236,1248664908515809), ([3499,3511],2573,18,100615,7010,1140521375681888,1124534816705004), ([3517,3527],2612,18,101259,7044,1035412138012790,1021101887951704), ([3529,3533],2635,18,101880,7062,947711870394234,934777511282457), ([3539,3541],2652,18,102494,7080,874537404287047,862778131779948), ([3547,3557],2666,18,103105,7104,813589698281959,802778970677442)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c43 : {x : ℕ × ℕ // chb R21.1 214522 4208 115384 x.1 x.2 3557 496 401 768159224941156 87149727 r43
    c42.1.1 c42.1.2 3347 470 383 838941956315714 87026700 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 214522) r43 c42.1.1 c42.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r43 c42.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k43 : Upto 496 3557 c43.1.1 c43.1.2 401 768159224941156 87149727 :=
  nextB hR k42 c43.2

def r44 : List Block := [([3559,3571,3581],2678,27,103245,10711,763033298971380,748066325801065), ([3583,3593,3607],3881,26,105515,10783,703562964443575,690045240718934), ([3613,3617,3623],3347,27,106616,10853,1321032254937743,1296117348117362), ([3631,3637,3643],3847,27,108286,10911,1262606755579030,1239253816092643), ([3659,3671,3673],3939,27,109491,11003,1228432718862462,1206168285111593), ([3677,3691,3697],3985,27,110639,11065,1216514885488228,1194897085370885), ([3701,3709,3719],4015,27,111775,11129,1226087001051542,1204710719731773), ([3727,3733,3739],4033,28,112916,11199,1257530778842612,1236006780629543), ([3761,3767,3769],4769,27,114073,11297,656198927611623,645182491955100)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c44 : {x : ℕ × ℕ // chb R21.1 237537 5156 129136 x.1 x.2 3769 523 410 703425183651266 86877823 r44
    c43.1.1 c43.1.2 3557 496 401 768159224941156 87149727 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 237537) r44 c43.1.1 c43.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r44 c43.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k44 : Upto 523 3769 c44.1.1 c44.1.2 410 703425183651266 86877823 :=
  nextB hR k43 c44.2

def r45 : List Block := [([3779,3793,3797],4211,27,114371,11369,696767801242986,683848446395286), ([3803,3821,3823],4151,27,115420,11447,752667627124686,738959596545144), ([3833,3847,3851],4127,27,116564,11531,827062595863499,812277626964834), ([3853,3863,3877],4116,27,117767,11593,924381521545838,908172483013914), ([3881,3889,3907],4110,28,119016,11677,1050752656947588,1032665592885341), ([3911,3917,3919],4847,27,120306,11747,607316297170314,597045707494299), ([3923,3929,3931],4262,27,120893,11783,713861201876767,702007678437201), ([3943,3947,3967],4192,27,122101,11857,853154323394410,839234399071433), ([3989,4001,4003],4159,28,123414,11993,1036613872016427,1020007619363918), ([4007,4013,4019],4892,27,124794,12039,640194038826996,630115447849669)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c45 : {x : ℕ × ℕ // chb R21.1 259919 5474 140074 x.1 x.2 4019 553 535 811016373323868 109887966 r45
    c44.1.1 c44.1.2 3769 523 410 703425183651266 86877823 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 259919) r45 c44.1.1 c44.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r45 c44.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k45 : Upto 553 4019 c45.1.1 c45.1.2 535 811016373323868 109887966 :=
  nextB hR k44 c45.2

def r46 : List Block := [([4021,4027,4049],4292,27,125303,12097,803771467016498,789726344498948), ([4051,4057,4073],4213,28,126621,12181,1025680276336294,1008086449014456), ([4079,4091,4093],4937,27,128053,12263,665091903745850,653883538071802), ([4099,4111,4127],4317,28,128796,12337,876523840586035,861998925622534), ([4129,4133,4139],5010,27,130194,12401,586895937644584,577337575827611), ([4153,4157,4159],4356,28,130934,12469,798540340949261,785764592143757), ([4177,4201,4211],5043,27,132364,12589,551918316484872,543236597132941), ([4217,4219,4229],4376,28,133141,12665,775030032064137,763048706859042), ([4231,4241,4243],5062,27,134621,12715,552753834221898,544346969831553), ([4253,4259,4261],4387,28,135451,12773,800828734109361,788866702072852)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c46 : {x : ℕ × ℕ // chb R21.1 283453 5822 152328 x.1 x.2 4261 583 441 594206005500309 87876149 r46
    c45.1.1 c45.1.2 4019 553 535 811016373323868 109887966 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 283453) r46 c45.1.1 c45.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r46 c45.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k46 : Upto 583 4261 c46.1.1 c46.1.2 441 594206005500309 87876149 :=
  nextB hR k45 c46.2

def r47 : List Block := [([4271,4273,4283],5073,27,136804,12827,589179428809972,579383018507911), ([4289,4297,4327],4395,28,137693,12913,880402626323971,866018077107018), ([4337,4339,4349],5077,28,139295,13025,667954328263885,657221406900304), ([4357,4363,4373],5225,27,140250,13093,514563755645526,506424302239391), ([4391,4397,4409],4460,28,141093,13197,804924423501051,792409914997453), ([4421,4423,4441],5130,28,142736,13285,639147397961138,629370018257298), ([4447,4451,4457],5264,27,143745,13355,515197567972518,507444187876792), ([4463,4481,4483],4481,28,144656,13427,843084014668161,830603613905621), ([4493,4507,4513],5149,28,146385,13513,700164634009131,689957801693921), ([4517,4519,4523],5278,28,147482,13559,590146352965158,581686164470773), ([4547,4549,4561],5346,27,148486,13657,504798602528877,497673870200488)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c47 : {x : ℕ × ℕ // chb R21.1 308965 6194 165967 x.1 x.2 4561 616 740 883410612765696 143101240 r47
    c46.1.1 c46.1.2 4261 583 441 594206005500309 87876149 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 308965) r47 c46.1.1 c46.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r47 c46.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k47 : Upto 616 4561 c47.1.1 c47.1.2 740 883410612765696 143101240 :=
  nextB hR k46 c47.2

def r48 : List Block := [([4567,4583,4591],4523,28,149255,13741,876343136512034,862540689279549), ([4597,4603,4621],5183,28,151085,13821,771856793638056,759892200808814), ([4637,4639,4643],5302,28,152291,13919,689771083301386,679246079092128), ([4649,4651,4657],5364,28,153414,13957,625386179864953,615991865186914), ([4663,4673,4679],5401,28,154511,14015,575223903283961,566717832004981), ([4691,4703,4721],5428,28,155607,14115,536712255907527,528900474539164), ([4723,4729,4733],5447,28,156711,14185,507963395894823,500686604845712), ([4751,4759,4783],5460,28,157832,14293,487618533576487,480734938518635), ([4787,4789,4793],5470,28,158976,14369,474740034409250,468143549583748), ([4799,4801,4813],5478,28,160147,14413,468738210495220,462326681856903), ([4817,4831,4861],5484,28,161345,14509,469327223100152,462999841585752)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c48 : {x : ℕ × ℕ // chb R21.1 335790 6598 179937 x.1 x.2 4861 649 453 480147762526512 84786380 r48
    c47.1.1 c47.1.2 4561 616 740 883410612765696 143101240 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 335790) r48 c47.1.1 c47.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r48 c47.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k48 : Upto 649 4861 c48.1.1 c48.1.2 453 480147762526512 84786380 :=
  nextB hR k47 c48.2

def r49 : List Block := [([4871,4877,4889],5488,28,162378,14637,476501133941556,469408264553751), ([4903,4909,4919],5491,28,163639,14731,490530811681974,483340576938914), ([4931,4933,4937],5493,28,164932,14801,511982304611401,504590226673669), ([4943,4951,4957],5493,28,166261,14851,541754507425626,534047713321478), ([4967,4969,4973],5495,28,167625,14909,581142009022010,572994698941871), ([4987,4993,4999],5493,28,169024,14979,631927850631444,623205074847340), ([5003,5009,5011],5493,29,170461,15023,696517073857219,687038463967487), ([5021,5023,5039],6505,28,171934,15083,389062101555500,383847483751747), ([5051,5059,5077],5721,28,172431,15187,440517436939094,434695241255502), ([5081,5087,5099],5623,28,173748,15267,505484906721797,498903599959597), ([5101,5107,5113],5577,28,175200,15321,587798261326722,580257957720203), ([5119,5147,5153],5549,29,176733,15419,692624895395212,683859431836151)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c49 : {x : ℕ × ℕ // chb R21.1 367927 6988 198561 x.1 x.2 5153 685 443 416485271373535 80412951 r49
    c48.1.1 c48.1.2 4861 649 453 480147762526512 84786380 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 367927) r49 c48.1.1 c48.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r49 c48.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k49 : Upto 685 5153 c49.1.1 c49.1.2 443 416485271373535 80412951 :=
  nextB hR k48 c49.2

theorem f50 : phk R21.1 396880 c49.1.1 443 416485271373535 1878136 1879023 = true := by decide +kernel

def r50 : List Block := [([5167,5171,5179],6555,28,178110,15517,413487478939547,407664743542697), ([5189,5197,5209],5751,28,178738,15595,500213791082449,493269577830358), ([5227,5231,5233],5643,29,180206,15691,613088559691303,604695908698700), ([5237,5261,5273],6632,28,181819,15771,380636310073039,375496768643629), ([5279,5281,5297],5794,28,182479,15857,478798027961286,472426146326247), ([5303,5309,5323],5671,29,184014,15935,610091863696538,602086791180690), ([5333,5347,5351],6658,28,185709,16031,393717701785567,388622467961716), ([5381,5387,5393],5808,28,186453,16161,514704045431099,508138770656755), ([5399,5407,5413],5681,29,188083,16219,681489551793031,672908280173480), ([5417,5419,5431],6663,28,189878,16267,456916104245615,451245647338249), ([5437,5441,5443],5811,29,190728,16321,620478125611024,612885387682982)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c50 : {x : ℕ × ℕ // chb R21.1 396880 7430 211340 x.1 x.2 5443 718 508 429578396185513 2094889 r50
    c49.1.1 c49.1.2 5153 685 443 416485271373535 1879023 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 396880) r50 c49.1.1 c49.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r50 c49.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k50 : Upto 718 5443 c50.1.1 c50.1.2 508 429578396185513 2094889 :=
  nextB hR (fresh hR k49 f50) c50.2

def r51 : List Block := [([5449,5471,5477],6751,28,192267,16397,426625202138374,420909435663174), ([5479,5483,5501],5855,29,193102,16463,594064986784019,586218778542043), ([5503,5507,5519],6788,28,194869,16529,418799577855456,413339003534169), ([5521,5527,5531],5874,29,195740,16579,597862120247382,590171541393957), ([5557,5563,5569],6805,29,197562,16689,432052326880836,426573038481905), ([5573,5581,5591],7017,28,198489,16745,316096749113267,312139108848993), ([5623,5639,5641],5975,29,199241,16903,468231100066145,462447200526706), ([5647,5651,5653],6888,28,201071,16951,351054819603605,346774441033122), ([5657,5659,5669],5929,29,202026,16985,532846953637761,526437356757232), ([5683,5689,5693],6852,29,203976,17065,409319057627159,404459558595679)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c51 : {x : ℕ × ℕ // chb R21.1 422548 7828 222453 x.1 x.2 5693 748 418 320358882668052 1671712 r51
    c50.1.1 c50.1.2 5443 718 508 429578396185513 2094889 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 422548) r51 c50.1.1 c50.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r51 c50.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k51 : Upto 748 5693 c51.1.1 c51.1.2 418 320358882668052 1671712 :=
  nextB hR k50 c51.2

def r52 : List Block := [([5701,5711,5717],7051,28,204852,17129,318245516034615,314154317874007), ([5737,5741,5743],5994,29,205754,17221,500855628798879,494502128575621), ([5749,5779,5783],6901,29,207749,17311,398870444654786,393875635037528), ([5791,5801,5807],7084,28,208874,17399,321461908500820,317486505994812), ([5813,5821,5827],6011,29,209853,17461,524342231185418,517941754754589), ([5839,5843,5849],6913,29,211941,17531,432720619177030,427504510671682), ([5851,5857,5861],7089,29,213165,17569,361341357180810,357042348813009), ([5867,5869,5879],7187,28,214249,17615,305298936328657,301712544392999), ([5881,5897,5903],6059,29,215272,17681,521964335347131,515913995666838), ([5923,5927,5939],6951,29,217459,17789,451424075717438,446254153124917)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c52 : {x : ℕ × ℕ // chb R21.1 450561 8204 237505 x.1 x.2 5939 778 569 397490268532969 2213485 r52
    c51.1.1 c51.1.2 5693 748 418 320358882668052 1671712 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 450561) r52 c51.1.1 c51.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r52 c51.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k52 : Upto 778 5939 c52.1.1 c52.1.2 569 397490268532969 2213485 :=
  nextB hR k51 c52.2

def r53 : List Block := [([5953,5981,5987],7113,29,218615,17921,394972823120836,390117174066994), ([6007,6011,6029],7199,29,219822,18047,349597746653046,345356235548214), ([6037,6043,6047],7256,29,220980,18127,313017965079086,309268054292035), ([6053,6067,6073],7293,28,222117,18193,283497943902888,280142538328152), ([6079,6089,6091],6113,29,223255,18259,519423653653716,513352209351303), ([6101,6113,6121],6990,29,225610,18335,481288996221622,475730139762518), ([6131,6133,6143],7139,29,227125,18407,451038840128973,445893336733350), ([6151,6163,6173],7214,29,228528,18487,427491235470904,422676149811184), ([6197,6199,6203],7259,29,229893,18599,409757964531323,405198672467966)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c53 : {x : ℕ × ℕ // chb R21.1 476086 8556 248915 x.1 x.2 6203 805 619 399633591850054 2354332 r53
    c52.1.1 c52.1.2 5939 778 569 397490268532969 2213485 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 476086) r53 c52.1.1 c52.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r53 c52.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k53 : Upto 805 6203 c53.1.1 c53.1.2 619 399633591850054 2354332 :=
  nextB hR k52 c53.2

def r54 : List Block := [([6211,6217,6221],7289,29,231073,18649,397187931572613,392454856962586), ([6229,6247,6257],7308,29,232437,18733,389327530083049,384743404714672), ([6263,6269,6271],7322,29,233820,18803,385892818397374,381404851076695), ([6277,6287,6299],7332,29,235225,18863,386752277679135,382306968606183), ([6301,6311,6317],7339,29,236658,18929,391918810251645,387468477905191), ([6323,6329,6337],7342,29,238121,18989,401549260423513,397042245371364), ([6343,6353,6359],7344,29,239618,19055,415952446626066,411339513584505), ([6361,6367,6373],7344,29,241149,19101,435605557535205,430830049045615), ([6379,6389,6397],7343,30,242718,19165,461180494442461,456184772036556)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c54 : {x : ℕ × ℕ // chb R21.1 502616 8912 262631 x.1 x.2 6397 832 415 248259249984068 1544355 r54
    c53.1.1 c53.1.2 6203 805 619 399633591850054 2354332 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 502616) r54 c53.1.1 c53.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r54 c53.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k54 : Upto 832 6397 c54.1.1 c54.1.2 415 248259249984068 1544355 :=
  nextB hR k53 c54.2

def r55 : List Block := [([6421,6427,6449,6451],8731,38,243611,25748,246790975238506,243242627637789), ([6469,6473,6481,6491],8989,39,246870,25914,436146130844583,429971883270731), ([6521,6529,6547,6551],10102,39,249937,26148,392833748120438,387357951517555), ([6553,6563,6569,6571],10294,39,251958,26256,360619837149838,355669240213689), ([6577,6581,6599,6607],10390,39,253853,26364,337376780491466,332817810630700), ([6619,6637,6653,6659],10446,39,255718,26568,321637812061638,317355522447994), ([6661,6673,6679,6689],10480,39,257594,26702,312440074960074,308343624876855)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c55 : {x : ℕ × ℕ // chb R21.1 535153 10340 281202 x.1 x.2 6689 860 558 311601066031895 2043100 r55
    c54.1.1 c54.1.2 6397 832 415 248259249984068 1544355 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 535153) r55 c54.1.1 c54.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r55 c54.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k55 : Upto 860 6689 c55.1.1 c55.1.2 558 311601066031895 2043100 :=
  nextB hR k54 c55.2

def r56 : List Block := [([6691,6701,6703,6709],10500,39,259302,26804,309225901543854,304919250358522), ([6719,6733,6737,6761],10514,39,261257,26950,311786297623514,307510802461783), ([6763,6779,6781,6791],10520,39,263265,27114,320238141712995,315913289472235), ([6793,6803,6823,6827],10521,39,265333,27246,335032363801324,330574915801020), ([6829,6833,6841,6857],10518,39,267467,27360,356994514727606,352313981354491), ([6863,6869,6871,6883],10514,39,269670,27486,387401386176031,382398304544742), ([6899,6907,6911,6917],10508,40,271944,27634,428104491005396,422657077775038)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c56 : {x : ℕ × ℕ // chb R21.1 565275 10740 295233 x.1 x.2 6917 888 465 242648890835038 1677292 r56
    c55.1.1 c55.1.2 6689 860 558 311601066031895 2043100 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 565275) r56 c55.1.1 c55.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r56 c55.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k56 : Upto 888 6917 c56.1.1 c56.1.2 465 242648890835038 1677292 :=
  nextB hR k55 c56.2

def r57 : List Block := [([6947,6949,6959,6961],12135,39,274074,27816,240858374521712,237591468110443), ([6967,6971,6977,6983],10864,39,274861,27898,275944371928765,272256975653563), ([6991,6997,7001,7013],10698,39,276984,28002,321857976864912,317616381715044), ([7019,7027,7039,7043],10614,40,279341,28128,382169065210325,377207977267082), ([7057,7069,7079,7103],12214,39,281848,28308,230956942045305,228000864811938), ([7109,7121,7127,7129],10901,39,282821,28486,284129642991657,280545652653034), ([7151,7159,7177,7187],10713,40,285174,28674,355752506693188,351328487056066)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c57 : {x : ℕ × ℕ // chb R21.1 592889 11172 307643 x.1 x.2 7187 916 469 228284658769025 1660794 r57
    c56.1.1 c56.1.2 6917 888 465 242648890835038 1677292 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 592889) r57 c56.1.1 c56.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r57 c56.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k57 : Upto 916 7187 c57.1.1 c57.1.2 469 228284658769025 1660794 :=
  nextB hR k56 c57.2

def r58 : List Block := [([7193,7207,7211,7213],12281,39,287606,28824,226653090887942,223696409315408), ([7219,7229,7237,7243],10930,39,288713,28928,293889552848449,290109336903968), ([7247,7253,7283,7297],10724,40,291238,29080,387750833884829,382834293053496), ([7307,7309,7321,7331],12275,39,294037,29268,260258484065984,257004135431682), ([7333,7349,7351,7369],10919,40,295351,29402,355441341135776,351059081948496), ([7393,7411,7417,7433],12397,39,298089,29654,246916340104541,243913224829087)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c58 : {x : ℕ × ℕ // chb R21.1 616755 11526 317623 x.1 x.2 7433 940 763 351409883709501 2667731 r58
    c57.1.1 c57.1.2 7187 916 469 228284658769025 1660794 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 616755) r58 c57.1.1 c57.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r58 c57.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k58 : Upto 940 7433 c58.1.1 c58.1.2 763 351409883709501 2667731 :=
  nextB hR k57 c58.2

def r59 : List Block := [([7451,7457,7459,7477],10974,40,299241,29844,348962224105478,344520611063137), ([7481,7487,7489,7499],12433,39,302060,29956,250819781746060,247670558307269), ([7507,7517,7523,7529],10989,40,303487,30076,366715048139506,362172789524643), ([7537,7541,7547,7549],12438,40,306427,30174,272639301326205,269310023236665), ([7559,7561,7573,7577],12754,39,307985,30270,206129625039626,203646462330582), ([7583,7589,7591,7603],11120,40,309295,30366,316945352531908,313179014468961)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c59 : {x : ℕ × ℕ // chb R21.1 642902 11878 331783 x.1 x.2 7603 964 573 249455062584884 1974022 r59
    c58.1.1 c58.1.2 7433 940 763 351409883709501 2667731 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 642902) r59 c58.1.1 c58.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r59 c58.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k59 : Upto 964 7603 c59.1.1 c59.1.2 573 249455062584884 1974022 :=
  nextB hR k58 c59.2

def r60 : List Block := [([7607,7621,7639,7643],12531,40,312128,30510,247759538856222,244677951635000), ([7649,7669,7673,7681],12809,39,313796,30672,196914881389118,194499520915262), ([7687,7691,7699,7703],11145,40,315253,30780,318221116804207,314369613703847), ([7717,7723,7727,7741],12538,40,318442,30908,261392025827295,258270657840658), ([7753,7757,7759,7789],12803,40,320305,31058,218257633457026,215684888551110), ([7793,7817,7823,7829],12942,39,321971,31262,185238524410796,183084778594527)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c60 : {x : ℕ × ℕ // chb R21.1 665916 12234 341554 x.1 x.2 7829 988 781 321711855380368 2651018 r60
    c59.1.1 c59.1.2 7603 964 573 249455062584884 1974022 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 665916) r60 c59.1.1 c59.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r60 c59.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k60 : Upto 988 7829 c60.1.1 c60.1.2 781 321711855380368 2651018 :=
  nextB hR k59 c60.2

def r61 : List Block := [([7841,7853,7867,7873],11198,40,323395,31434,319579534464040,315706836331972), ([7877,7879,7883,7901],12564,40,326801,31540,280171312592012,276820490854470), ([7907,7919,7927,7933],12803,40,328909,31686,249612977216762,246666601943396), ([7937,7949,7951,7963],12923,40,330846,31800,225985953963451,223353320754861), ([7993,8009,8011,8017],12996,40,332730,32030,207892457686717,205500788259768), ([8039,8053,8059,8069],13040,40,334610,32220,194317180132384,192110852707000)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c61 : {x : ℕ × ℕ // chb R21.1 692398 12574 356429 x.1 x.2 8069 1012 477 185733584957096 1592176 r61
    c60.1.1 c60.1.2 7829 988 781 321711855380368 2651018 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 692398) r61 c60.1.1 c60.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r61 c60.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k61 : Upto 1012 8069 c61.1.1 c61.1.2 477 185733584957096 1592176 :=
  nextB hR k60 c61.2

def r62 : List Block := [([8081,8087,8089,8093],13069,40,336333,32350,184531788504886,182344199391916), ([8101,8111,8117,8123],13086,40,338276,32452,178029284515302,175945741437925), ([8147,8161,8167,8171],13094,40,340270,32646,174479807934299,172463674506075), ([8179,8191,8209,8219],13098,40,342324,32798,173702285568908,171720289616191), ([8221,8231,8233,8237],13096,40,344443,32922,175649088718264,173669665383639), ([8243,8263,8269,8273],13090,40,346633,33048,180401398525645,178394424743026)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c62 : {x : ℕ × ℕ // chb R21.1 717622 12936 368353 x.1 x.2 8273 1036 515 189372227905622 1687217 r62
    c61.1.1 c61.1.2 8069 1012 477 185733584957096 1592176 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 717622) r62 c61.1.1 c61.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r62 c61.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k62 : Upto 1036 8273 c62.1.1 c62.1.2 515 189372227905622 1687217 :=
  nextB hR k61 c62.2

def r63 : List Block := [([8287,8291,8293,8297],13082,40,348738,33168,188174829126914,186006160523532), ([8311,8317,8329,8353],13072,40,351078,33310,199335605634847,197066998290532), ([8363,8369,8377,8387],13058,40,353497,33496,214429396567504,212019187913292), ([8389,8419,8423,8429],13044,40,355997,33660,234225478010345,231624843676003), ([8431,8443,8447,8461],13030,40,358581,33782,259781908409696,256933790479265)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c63 : {x : ℕ × ℕ // chb R21.1 742819 13252 380829 x.1 x.2 8461 1056 837 294364958010272 2706510 r63
    c62.1.1 c62.1.2 8273 1036 515 189372227905622 1687217 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 742819) r63 c62.1.1 c62.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r63 c62.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k63 : Upto 1056 8461 c63.1.1 c63.1.2 837 294364958010272 2706510 :=
  nextB hR k62 c63.2

def r64 : List Block := [([8467,8501,8513,8521],13012,41,361104,34002,292538791716083,289234674521034), ([8527,8537,8539,8543],15052,40,363857,34146,167225599166464,165359720846790), ([8563,8573,8581,8597],13466,40,364638,34314,194089400667489,191950590725626), ([8599,8609,8623,8627],13253,40,367075,34458,228678898463284,226189341685775), ([8629,8641,8647,8663],13141,41,369793,34580,273496087472760,270555296001760)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c64 : {x : ℕ × ℕ // chb R21.1 766203 13536 391563 x.1 x.2 8663 1076 496 167023082814205 1583854 r64
    c63.1.1 c63.1.2 8461 1056 837 294364958010272 2706510 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 766203) r64 c63.1.1 c63.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r64 c63.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k64 : Upto 1076 8663 c64.1.1 c64.1.2 496 167023082814205 1583854 :=
  nextB hR k63 c64.2

def r65 : List Block := [([8669,8677,8681,8689],15148,40,372550,34716,166005603079280,164167621549581), ([8693,8699,8707,8713],13508,40,373511,34812,204539389480804,202301212203031), ([8719,8731,8737,8741],13266,41,376181,34928,255776134938509,253010778220488), ([8747,8753,8761,8779],15234,40,379162,35040,162299945875472,160566762627521), ([8783,8803,8807,8819],13545,40,380243,35212,209020364544612,206813889710817)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c65 : {x : ℕ × ℕ // chb R21.1 787276 13822 400904 x.1 x.2 8819 1096 849 274803598416286 2686169 r65
    c64.1.1 c64.1.2 8663 1076 496 167023082814205 1583854 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 787276) r65 c64.1.1 c64.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r65 c64.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k65 : Upto 1096 8819 c65.1.1 c65.1.2 849 274803598416286 2686169 :=
  nextB hR k64 c65.2

def r66 : List Block := [([8821,8831,8837,8839],13279,41,382939,35328,273160135918246,270192945229344), ([8849,8861,8863,8867],15226,40,386113,35440,181113720758263,179169133920315), ([8887,8893,8923,8929],13529,41,387408,35632,243684435813240,241099196585951), ([8933,8941,8951,8963],15387,40,390469,35788,166327391467672,164583446261863), ([8969,8971,8999,9001],13602,41,391742,35940,230354378382590,227968007686296)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c66 : {x : ℕ × ℕ // chb R21.1 811277 14110 414228 x.1 x.2 9001 1116 524 162779866436770 1639235 r66
    c65.1.1 c65.1.2 8819 1096 849 274803598416286 2686169 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 811277) r66 c65.1.1 c65.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r66 c65.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k66 : Upto 1116 9001 c66.1.1 c66.1.2 524 162779866436770 1639235 :=
  nextB hR k65 c66.2

def r67 : List Block := [([9007,9011,9013,9029],15439,40,394735,36060,161824162562338,160104078362337), ([9041,9043,9049,9059],13624,41,396093,36192,230643971269841,228221665316318), ([9067,9091,9103,9109],15447,40,399335,36370,166728777739263,164998185490340), ([9127,9133,9137,9151],13623,41,400822,36548,244504398483685,241995459765877), ([9157,9161,9173,9181],15431,41,404203,36672,181839574745114,179995340074275)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c67 : {x : ℕ × ℕ // chb R21.1 833609 14374 424500 x.1 x.2 9181 1136 463 137954383421603 1430443 r67
    c66.1.1 c66.1.2 9001 1116 524 162779866436770 1639235 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 833609) r67 c66.1.1 c66.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r67 c66.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k67 : Upto 1136 9181 c67.1.1 c67.1.2 463 137954383421603 1430443 :=
  nextB hR k66 c67.2

def r68 : List Block := [([9187,9199,9203,9209],15837,40,405698,36798,137158919153432,135727359900288), ([9221,9227,9239,9241],13781,41,407003,36928,209846671483199,207681668954006), ([9257,9277,9281,9283],15544,40,410433,37098,162795026799385,161134285950964), ([9293,9311,9319,9323],13658,41,412168,37246,256141462856477,253558316904958), ([9337,9341,9343,9349],15431,41,415859,37370,204332378111683,202294579512611)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c68 : {x : ℕ × ℕ // chb R21.1 858010 14666 437646 x.1 x.2 9349 1156 581 166222229834464 1773751 r68
    c67.1.1 c67.1.2 9181 1136 463 137954383421603 1430443 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 858010) r68 c67.1.1 c67.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r68 c67.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k68 : Upto 1156 9349 c68.1.1 c68.1.2 581 166222229834464 1773751 :=
  nextB hR k67 c68.2

def r69 : List Block := [([9371,9377,9391,9397],15806,41,417710,37536,165280670188550,163590216680341), ([9403,9413,9419,9421],16015,40,419391,37656,135554424813210,134183930589271), ([9431,9433,9437,9439],13846,41,420932,37740,225435019842594,223181216361072), ([9461,9463,9467,9473],15560,41,424711,37864,190048609679630,188169191162882), ([9479,9491,9497,9511],15876,41,426845,37978,162425170316479,160836754153695)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c69 : {x : ℕ × ℕ // chb R21.1 880030 14938 447382 x.1 x.2 9511 1176 516 141511081556292 1553255 r69
    c68.1.1 c68.1.2 9349 1156 581 166222229834464 1773751 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 880030) r69 c68.1.1 c68.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r69 c68.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k69 : Upto 1176 9511 c69.1.1 c69.1.2 516 141511081556292 1553255 :=
  nextB hR k68 c69.2

def r70 : List Block := [([9521,9533,9539,9547],16044,41,428579,38140,140723649095408,139306682902927), ([9551,9587,9601,9613],16149,40,430366,38352,123590701733425,122360076717601), ([9619,9623,9629,9631],13898,41,432118,38502,220048982828329,217881603522721), ([9643,9649,9661,9677],15578,41,436190,38630,198558173839199,196623953063096), ([9679,9689,9697,9719],15861,41,438651,38784,181593947412592,179844753878006)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c70 : {x : ℕ × ℕ // chb R21.1 904876 15244 461053 x.1 x.2 9719 1196 643 169247242050623 1909879 r70
    c69.1.1 c69.1.2 9511 1176 516 141511081556292 1553255 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 904876) r70 c69.1.1 c69.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r70 c69.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k70 : Upto 1196 9719 c70.1.1 c70.1.2 643 169247242050623 1909879 :=
  nextB hR k69 c70.2

def r71 : List Block := [([9721,9733,9739,9743],16004,41,440760,38936,168321868841561,166659745656039), ([9749,9767,9769,9781],16087,41,442933,39066,158119627947494,156574629320601), ([9787,9791,9803,9811],16139,41,445092,39192,150528172393930,149073027038341), ([9817,9829,9833,9839],16170,41,447269,39318,145216971815755,143828373333926)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c71 : {x : ℕ × ℕ // chb R21.1 922339 15520 466059 x.1 x.2 9839 1212 560 142729519784285 1646166 r71
    c70.1.1 c70.1.2 9719 1196 643 169247242050623 1909879 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 922339) r71 c70.1.1 c70.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r71 c70.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k71 : Upto 1212 9839 c71.1.1 c71.1.2 560 142729519784285 1646166 :=
  nextB hR k70 c71.2

def r72 : List Block := [([9851,9857,9859,9871],16188,41,449364,39438,141959841000682,140575672054259), ([9883,9887,9901,9907],16198,41,451630,39578,140618760338234,139262337279729), ([9923,9929,9931,9941],16198,41,453955,39724,141134067014064,139786831535334), ([9949,9967,9973,10007],16194,41,456349,39896,143520040704125,142164538694959)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c72 : {x : ℕ × ℕ // chb R21.1 941323 15760 476199 x.1 x.2 10007 1228 602 148656071119595 1751810 r72
    c71.1.1 c71.1.2 9839 1212 560 142729519784285 1646166 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 941323) r72 c71.1.1 c71.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r72 c71.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k72 : Upto 1228 10007 c72.1.1 c72.1.2 602 148656071119595 1751810 :=
  nextB hR k71 c72.2

def r73 : List Block := [([10009,10037,10039,10061],16184,41,458694,40146,147865464295694,146441044042772), ([10067,10069,10079,10091],16172,41,461240,40306,154339034466355,152867694252500), ([10093,10099,10103,10111],16158,41,463868,40406,163200378921600,161660809299203), ([10133,10139,10141,10151],16140,41,466580,40564,174817435184977,173185621010584)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c73 : {x : ℕ × ℕ // chb R21.1 962890 16004 488192 x.1 x.2 10151 1244 795 190692593233877 2295389 r73
    c72.1.1 c72.1.2 10007 1228 602 148656071119595 1751810 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 962890) r73 c72.1.1 c72.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r73 c72.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k73 : Upto 1244 10151 c73.1.1 c73.1.2 795 190692593233877 2295389 :=
  nextB hR k72 c73.2

def r74 : List Block := [([10159,10163,10169,10177],16120,41,469251,40668,189691749033223,187882707848060), ([10181,10193,10211,10223],16099,42,472140,40808,208494358044075,206527243983472), ([10243,10247,10253,10259],18673,41,475119,41002,116057852335871,114974148136485), ([10267,10271,10273,10289],16695,41,475594,41100,130867325163248,129658008082896)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c74 : {x : ℕ × ℕ // chb R21.1 980627 16260 495116 x.1 x.2 10289 1260 646 150235345578714 1846678 r74
    c73.1.1 c73.1.2 10151 1244 795 190692593233877 2295389 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 980627) r74 c73.1.1 c73.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r74 c73.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k74 : Upto 1260 10289 c74.1.1 c74.1.2 646 150235345578714 1846678 :=
  nextB hR k73 c74.2

def r75 : List Block := [([10301,10303,10313,10321],16424,41,478002,41238,149457185930534,148051395236454), ([10331,10333,10337,10343],16281,41,480865,41344,172867661717750,171258798197187), ([10357,10369,10391,10399],16185,42,483940,41516,202490528049906,200625103878876), ([10427,10429,10433,10453],18718,41,487181,41742,120099826366092,119004771720576)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c75 : {x : ℕ × ℕ // chb R21.1 1000684 16488 506194 x.1 x.2 10453 1276 643 145009070095928 1819664 r75
    c74.1.1 c74.1.2 10289 1260 646 150235345578714 1846678 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1000684) r75 c74.1.1 c74.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r75 c74.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k75 : Upto 1276 10453 c75.1.1 c75.1.2 643 145009070095928 1819664 :=
  nextB hR k74 c75.2

def r76 : List Block := [([10457,10459,10463,10477],16697,41,487841,41856,144267786551389,142928540215665), ([10487,10499,10501,10513],16400,42,490709,42000,175484424004943,173871456636456), ([10529,10531,10559,10567],18878,41,493944,42186,108069474849399,107086458077128), ([10589,10597,10601,10607],16774,41,494771,42394,134773911468924,133560155835658)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c76 : {x : ℕ × ℕ // chb R21.1 1020691 16722 516128 x.1 x.2 10607 1292 781 171039952696888 2190556 r76
    c75.1.1 c75.1.2 10453 1276 643 145009070095928 1819664 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1020691) r76 c75.1.1 c75.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r76 c75.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k76 : Upto 1292 10607 c76.1.1 c76.1.2 781 171039952696888 2190556 :=
  nextB hR k75 c76.2

def r77 : List Block := [([10613,10627,10631,10639],16438,42,497651,42510,170176673537735,168615562606661), ([10651,10657,10663,10667],18892,41,501058,42638,108777476498357,107789916068946), ([10687,10691,10709,10711],16769,41,502080,42798,140788158805097,139522560001126), ([10723,10729,10733,10739],16419,42,505296,42924,184473939657568,182831912199268)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c77 : {x : ℕ × ℕ // chb R21.1 1043314 16962 528701 x.1 x.2 10739 1308 578 122961592346494 1606852 r77
    c76.1.1 c76.1.2 10607 1292 781 171039952696888 2190556 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1043314) r77 c76.1.1 c76.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r77 c76.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k77 : Upto 1308 10739 c77.1.1 c77.1.2 578 122961592346494 1606852 :=
  nextB hR k76 c77.2

def r78 : List Block := [([10753,10771,10781,10789],18847,41,508806,43094,122348680021955,121238665204962), ([10799,10831,10837,10847],16726,42,510083,43314,164286794346471,162810839986820), ([10853,10859,10861,10867],19048,41,513552,43440,111652602652503,110659229782135), ([10883,10889,10891,10903],16819,42,514769,43566,153617868947571,152264858827719)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c78 : {x : ℕ × ℕ // chb R21.1 1062388 17212 536370 x.1 x.2 10903 1324 521 107495219251709 1432969 r78
    c77.1.1 c77.1.2 10739 1308 578 122961592346494 1606852 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1062388) r78 c77.1.1 c77.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r78 c77.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k78 : Upto 1324 10903 c78.1.1 c78.1.2 521 107495219251709 1432969 :=
  nextB hR k77 c78.2

def r79 : List Block := [([10909,10937,10939,10949],19114,41,518151,43734,106965915244490,106003590693252), ([10957,10973,10979,10987],16847,42,519443,43896,150773143258106,149430103385695), ([10993,11003,11027,11047],19126,41,523071,44070,107547827920882,106599187414533), ([11057,11059,11069,11071],16844,42,524491,44256,155282553941673,153926089918701)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c79 : {x : ℕ × ℕ // chb R21.1 1082797 17480 547166 x.1 x.2 11071 1340 568 114006474653628 1549936 r79
    c78.1.1 c78.1.2 10903 1324 521 107495219251709 1432969 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1082797) r79 c78.1.1 c78.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r79 c78.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k79 : Upto 1340 11071 c79.1.1 c79.1.2 568 114006474653628 1549936 :=
  nextB hR k78 c79.2

def r80 : List Block := [([11083,11087,11093,11113],19108,41,528146,44376,113451792180263,112443575211253), ([11117,11119,11131,11149],16825,42,529725,44516,167769212818005,166292896798539), ([11159,11161,11171,11173],19072,42,533658,44664,125530715415497,124436747843495), ([11177,11197,11213,11239],19588,41,535414,44826,95047181146814,94226739778506)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c80 : {x : ℕ × ℕ // chb R21.1 1099974 17716 554112 x.1 x.2 11239 1356 751 146348414399502 2028653 r80
    c79.1.1 c79.1.2 11071 1340 568 114006474653628 1549936 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1099974) r80 c79.1.1 c79.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r80 c79.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k80 : Upto 1356 11239 c80.1.1 c80.1.2 751 146348414399502 2028653 :=
  nextB hR k79 c80.2

def r81 : List Block := [([11243,11251,11257,11261],17020,42,536618,45012,145644730620941,144369434533052), ([11273,11279,11287,11299],19212,41,540568,45138,112912330732028,111933146030917), ([11311,11317,11321,11329],16858,42,542396,45278,177143005194637,175621289563806), ([11351,11353,11369,11383],19061,42,546649,45456,140594310270384,139397727481374)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c81 : {x : ℕ × ℕ // chb R21.1 1124450 17930 569902 x.1 x.2 11383 1372 599 113437530569772 1602927 r81
    c80.1.1 c80.1.2 11239 1356 751 146348414399502 2028653 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1124450) r81 c80.1.1 c80.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r81 c80.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k81 : Upto 1372 11383 c81.1.1 c81.1.2 599 113437530569772 1602927 :=
  nextB hR k80 c81.2

def r82 : List Block := [([11393,11399,11411,11423],19540,42,548651,45626,112898377343228,111921520781400), ([11437,11443,11447,11467],19816,41,550364,45794,91721053518943,90934803996278), ([11471,11483,11489,11491],17102,42,551871,45934,150774193889138,149493999922756), ([11497,11503,11519,11527],19236,42,556164,46046,125368096688011,124313477076556)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c82 : {x : ℕ × ℕ // chb R21.1 1144000 18168 577181 x.1 x.2 11527 1388 575 105952250982818 1525839 r82
    c81.1.1 c81.1.2 11383 1372 599 113437530569772 1602927 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1144000) r82 c81.1.1 c81.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r82 c81.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k82 : Upto 1388 11527 c82.1.1 c82.1.2 575 105952250982818 1525839 :=
  nextB hR k81 c82.2

def r83 : List Block := [([11549,11551,11579,11587],19643,42,558273,46266,105454376644546,104552403370996), ([11593,11597,11617,11621],19866,41,560166,46428,89731566653551,88971162674757), ([11633,11657,11677,11681],17114,42,561908,46648,154470134156185,153173422751104), ([11689,11699,11701,11717],19218,42,566472,46806,134489414958428,133370709553076)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c83 : {x : ℕ × ℕ // chb R21.1 1165726 18408 589045 x.1 x.2 11717 1404 664 118991163262993 1746071 r83
    c82.1.1 c82.1.2 11527 1388 575 105952250982818 1525839 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1165726) r83 c82.1.1 c82.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r83 c82.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k83 : Upto 1404 11717 c83.1.1 c83.1.2 664 118991163262993 1746071 :=
  nextB hR k82 c83.2

def r84 : List Block := [([11719,11731,11743,11777],19598,42,568882,46970,118438178457862,117436109304464), ([11779,11783,11789,11801],19802,42,571105,47152,105497282407613,104612628463966), ([11807,11813,11821,11827],19926,42,573196,47268,95043550864132,94254024895689), ([11831,11833,11839,11863],20010,41,575235,47366,86600808205584,85887906414982)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c84 : {x : ℕ × ℕ // chb R21.1 1182480 18654 594944 x.1 x.2 11863 1420 922 160345411693939 2396975 r84
    c83.1.1 c83.1.2 11717 1404 664 118991163262993 1746071 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1182480) r84 c83.1.1 c83.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r84 c83.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k84 : Upto 1420 11863 c84.1.1 c84.1.2 922 160345411693939 2396975 :=
  nextB hR k83 c84.2

def r85 : List Block := [([11867,11887,11897,11903],17162,42,577151,47554,159608252549501,158275566686647), ([11909,11923,11927,11933],19217,42,582097,47692,148747285049126,147516728612837), ([11939,11941,11953,11959],19553,42,585059,47792,140190735762474,139041743614888)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c85 : {x : ℕ × ℕ // chb R21.1 1203809 18874 607784 x.1 x.2 11959 1432 787 134226260369088 2034380 r85
    c84.1.1 c84.1.2 11863 1420 922 160345411693939 2396975 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1203809) r85 c84.1.1 c84.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r85 c84.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k85 : Upto 1432 11959 c85.1.1 c85.1.2 787 134226260369088 2034380 :=
  nextB hR k84 c85.2

def r86 : List Block := [([11969,11971,11981,11987],19722,42,587677,47908,133614182662384,132510508489778), ([12007,12011,12037,12041],19819,42,590277,48096,128776099673609,127722056943719), ([12043,12049,12071,12073],19880,42,592851,48236,125502951801070,124485150419986)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c86 : {x : ℕ × ℕ // chb R21.1 1219382 19032 612673 x.1 x.2 12073 1444 742 124240670619045 1908962 r86
    c85.1.1 c85.1.2 11959 1432 787 134226260369088 2034380 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1219382) r86 c85.1.1 c85.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r86 c85.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k86 : Upto 1444 12073 c86.1.1 c86.1.2 742 124240670619045 1908962 :=
  nextB hR k85 c86.2

def r87 : List Block := [([12097,12101,12107,12109],19917,42,595340,48414,123678763358712,122664580204884), ([12113,12119,12143,12149],19938,42,597959,48524,123238236491387,122236721575272), ([12157,12161,12163,12197],19946,42,600628,48678,124162868987790,123162977849643)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c87 : {x : ℕ × ℕ // chb R21.1 1235489 19224 620925 x.1 x.2 12197 1456 773 127049618493903 1978778 r87
    c86.1.1 c86.1.2 12073 1444 742 124240670619045 1908962 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1235489) r87 c86.1.1 c86.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r87 c86.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k87 : Upto 1456 12197 c87.1.1 c87.1.2 773 127049618493903 1978778 :=
  nextB hR k86 c87.2

def r88 : List Block := [([12203,12211,12227,12239],19948,42,603277,48880,126479670978420,125452363240762), ([12241,12251,12253,12263],19941,42,606080,49008,130262458020495,129214173038063), ([12269,12277,12281,12289],19930,42,608961,49116,135635787651868,134553935452451)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c88 : {x : ℕ × ℕ // chb R21.1 1252860 19392 630191 x.1 x.2 12289 1468 889 143420019033815 2263998 r88
    c87.1.1 c87.1.2 12197 1456 773 127049618493903 1978778 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1252860) r88 c87.1.1 c87.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r88 c87.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k88 : Upto 1468 12289 c88.1.1 c88.1.2 889 143420019033815 2263998 :=
  nextB hR k87 c88.2

def r89 : List Block := [([12301,12323,12329,12343],19914,42,611839,49296,142781806776062,141633097375477), ([12347,12373,12377,12379],19895,43,614890,49476,151950489070274,150738540098580), ([12391,12401,12409,12413],23146,42,618032,49614,81737074045768,81091050840158)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c89 : {x : ℕ × ℕ // chb R21.1 1265374 19562 633973 x.1 x.2 12413 1480 565 89287861367035 1428415 r89
    c88.1.1 c88.1.2 12289 1468 889 143420019033815 2263998 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1265374) r89 c88.1.1 c88.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r89 c88.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k89 : Upto 1480 12413 c89.1.1 c89.1.2 565 89287861367035 1428415 :=
  nextB hR k88 c89.2

def r90 : List Block := [([12421,12433,12437,12451],20686,42,617899,49742,88893712368159,88183548739691), ([12457,12473,12479,12487],20348,42,620394,49896,97727165616779,96953577789728), ([12491,12497,12503,12511],20170,42,623297,50002,108602352946119,107749902496839)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c90 : {x : ℕ × ℕ // chb R21.1 1282366 19752 644715 x.1 x.2 12511 1492 790 122528266300618 1986312 r90
    c89.1.1 c89.1.2 12413 1480 565 89287861367035 1428415 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1282366) r90 c89.1.1 c89.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r90 c89.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k90 : Upto 1492 12511 c90.1.1 c90.1.2 790 122528266300618 1986312 :=
  nextB hR k89 c90.2

def r91 : List Block := [([12517,12527,12539],20048,32,627421,37583,121991704005097,121219423866027), ([12541,12547,12553],16966,31,624912,37641,94784846303730,94188671097477)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c91 : {x : ℕ × ℕ // chb R21.1 1277704 17812 634980 x.1 x.2 12553 1498 969 148666716607789 2428607 r91
    c90.1.1 c90.1.2 12511 1492 790 122528266300618 1986312 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1277704) r91 c90.1.1 c90.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r91 c90.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k91 : Upto 1498 12553 c91.1.1 c91.1.2 969 148666716607789 2428607 :=
  nextB hR k90 c91.2

theorem fin2 : A359.Fin2 := fin2_all k91

end A359.Fin
end

/-! ### num/Primes -/
section
/-! Link between `Nat.nth Nat.Prime i` and concrete primes.
`nth_step` is the one-step lemma, `ps`/`ps_eq` the table of the first 1510 primes. -/

namespace A359.Num
open Finset

theorem nth_of_count {p i : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
    Nat.nth Nat.Prime i = p := by rw [← hc]; exact Nat.nth_count hp

theorem count_of_nth {p i : ℕ} (h : Nat.nth Nat.Prime i = p) : Nat.count Nat.Prime p = i := by
  rw [← h]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

theorem count_gap {a b : ℕ} (hab : a ≤ b) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [Nat.count_succ, if_neg (h b hb (by omega)), ih fun x h1 h2 => h x h1 (by omega)]
    rfl

/-- one gcd with `B!` decides primality of `m` in `(B, (B+1)^2)` -/
theorem prime_iff_gcd {B m : ℕ} (h1 : B < m) (h2 : m < (B+1)^2) (hm : 2 ≤ m) :
    m.Prime ↔ Nat.gcd m B.factorial = 1 := by
  constructor
  · intro hp
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => absurd ((hp.dvd_factorial).1 h) (by omega)
  · intro hg
    by_contra hp
    have h3 := Nat.minFac_sq_le_self (by omega : 0 < m) hp
    have h4 : m.minFac ≤ B := by
      by_contra h5
      have : (B+1)^2 ≤ m.minFac^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h5 := Nat.minFac_prime (by omega : m ≠ 1)
    have h6 : m.minFac ∣ Nat.gcd m B.factorial :=
      Nat.dvd_gcd (Nat.minFac_dvd m) ((h5.dvd_factorial).2 h4)
    rw [hg] at h6
    exact h5.one_lt.ne' (Nat.dvd_one.1 h6)

/-- no number `x+1, ..., x+k` is coprime to `P` -/
def noneIn (P x k : ℕ) : Bool := Nat.rec true (fun j r => and (Nat.ble 2 (Nat.gcd (Nat.add x (Nat.succ j)) P)) r) k

/-- walk along a list of consecutive primes that follow `p` -/
def walk (B P : ℕ) : List ℕ → ℕ → Bool := fun l => List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
  (fun p' _ ih p => and (and (and (Nat.ble (Nat.succ p) p') (Nat.ble (Nat.succ p') (Nat.mul (Nat.succ B) (Nat.succ B))))
    (and (noneIn P p (Nat.sub p' (Nat.succ p))) (Nat.beq (Nat.gcd p' P) 1))) (ih p')) l

theorem nth_one : Nat.nth Nat.Prime 1 = 3 :=
  nth_of_count Nat.prime_three (by decide +kernel)

theorem nth_zero : Nat.nth Nat.Prime 0 = 2 :=
  nth_of_count Nat.prime_two (by decide +kernel)

end A359.Num
end

/-! ### num/Sieve -/
section
/-! Kernel sieve with running sums, and its soundness.
State after the primes below `m`: `i+2` primes, `S1`, `S2` their sum and square sum, `D = (i+2) S2 - S1^2`,
`V` = floor sum for `V i`, `T` = ceiling sum for F4. -/

namespace A359.Num
open Finset

noncomputable def s1 (k : ℕ) : ℕ := ∑ i ∈ range k, q i
noncomputable def s2 (k : ℕ) : ℕ := ∑ i ∈ range k, q i ^ 2
noncomputable def dd (k : ℕ) : ℕ := k * s2 k - s1 k ^ 2
noncomputable def vl (n : ℕ) : ℕ := ∑ k ∈ range n, dd (k+3) / (k+3)^2
noncomputable def th (n : ℕ) : ℕ := ∑ k ∈ range n, ((k+2) * q (k+2)^2 / (k+1)^2 + 1)

structure Inv (m i S1 S2 D V T : ℕ) : Prop where
  c : Nat.count Nat.Prime m = i+2
  h1 : S1 = s1 (i+2)
  h2 : S2 = s2 (i+2)
  h3 : D = dd (i+2)
  h4 : V = vl i
  h5 : T = th i

/-- the four checks at row `n` (factor sizes up to `N = n+2`) -/
structure Chk (u w c1 c2 c3 c4 n : ℕ) : Prop where
  k1 : c1 * ((n+2) * q (n+2)^2) ≤ u * vl n
  k2 : c2 * ((n+2) * q (n+2)^2) ≤ dd (n+2)
  k3 : c3 * th n ≤ vl n
  k4 : c4 * (vl n + n) ≤ w * (n+2)^4

/-- evaluate `x` before it is passed on -/
def frc (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x

theorem frc_eq (x : ℕ) (f : ℕ → Bool) : frc x f = f x := by cases x <;> rfl

/-- total violation of the four checks -/
def viol (u w c1 c2 c3 c4 m i D V T : ℕ) : ℕ :=
  Nat.add
    (Nat.add (Nat.sub (Nat.mul c1 (Nat.mul (Nat.add i 2) (Nat.mul m m))) (Nat.mul u V))
             (Nat.sub (Nat.mul c2 (Nat.mul (Nat.add i 2) (Nat.mul m m))) D))
    (Nat.add (Nat.sub (Nat.mul c3 T) V)
             (Nat.sub (Nat.mul c4 (Nat.add V i)) (Nat.mul w (Nat.pow (Nat.add i 2) 4))))

theorem viol_zero {u w c1 c2 c3 c4 m i D V T : ℕ} (h : viol u w c1 c2 c3 c4 m i D V T = 0) :
    (c1 * ((i+2) * (m*m)) ≤ u * V ∧ c2 * ((i+2) * (m*m)) ≤ D) ∧ c3 * T ≤ V ∧ c4 * (V+i) ≤ w * (i+2)^4 := by
  have h' : (c1 * ((i+2) * (m*m)) - u * V + (c2 * ((i+2) * (m*m)) - D)) +
      ((c3 * T - V) + (c4 * (V+i) - w * (i+2)^4)) = 0 := h
  omega

/-- step at a prime `m`: checks, then the new sums -/
def hv (u w c1 c2 c3 c4 m i S1 S2 D V T : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (frc (Nat.add S1 m) fun S1' => frc (Nat.add S2 (Nat.mul m m)) fun S2' =>
     frc (Nat.sub (Nat.mul (Nat.add i 3) S2') (Nat.mul S1' S1')) fun D' =>
     frc (Nat.add V (Nat.div D' (Nat.mul (Nat.add i 3) (Nat.add i 3)))) fun V' =>
     frc (Nat.add T (Nat.succ (Nat.div (Nat.mul (Nat.add i 2) (Nat.mul m m)) (Nat.mul (Nat.succ i) (Nat.succ i))))) fun T' =>
     frc (Nat.succ i) fun i' => k i' S1' S2' D' V' T')
    (Nat.beq (viol u w c1 c2 c3 c4 m i D V T) 0)

def upd (P u w c1 c2 c3 c4 m i S1 S2 D V T : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (k i S1 S2 D V T) (hv u w c1 c2 c3 c4 m i S1 S2 D V T k)
    (Nat.beq (Nat.gcd m P) 1)

def stEq (m i S1 S2 D V T m' i' S1' S2' D' V' T' : ℕ) : Bool :=
  and (Nat.beq m m') (and (Nat.beq i i') (and (Nat.beq S1 S1') (and (Nat.beq S2 S2')
    (and (Nat.beq D D') (and (Nat.beq V V') (Nat.beq T T'))))))

/-- candidates `m, m+2` with `m = 5 mod 6`, then `m+6` -/
def loop (P u w c1 c2 c3 c4 m' i' S1' S2' D' V' T' fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun m i S1 S2 D V T => stEq m i S1 S2 D V T m' i' S1' S2' D' V' T')
    (fun _ ih m i S1 S2 D V T =>
      upd P u w c1 c2 c3 c4 m i S1 S2 D V T fun i S1 S2 D V T =>
      upd P u w c1 c2 c3 c4 (Nat.add m 2) i S1 S2 D V T fun i S1 S2 D V T =>
      frc (Nat.add m 6) fun m => ih m i S1 S2 D V T) fuel

def sieve (B fuel u w c1 c2 c3 c4 m i S1 S2 D V T m' i' S1' S2' D' V' T' : ℕ) : Bool :=
  and (and (Nat.beq (Nat.mod m 6) 5) (and (Nat.ble (Nat.succ B) m)
      (Nat.ble (Nat.add m (Nat.mul 6 fuel)) (Nat.mul (Nat.succ B) (Nat.succ B)))))
    (frc B.factorial fun P => loop P u w c1 c2 c3 c4 m' i' S1' S2' D' V' T' fuel m i S1 S2 D V T)

theorem Inv.skip {m m' i S1 S2 D V T : ℕ} (h : Inv m i S1 S2 D V T) (hm : m ≤ m')
    (hn : ∀ x, m ≤ x → x < m' → ¬ x.Prime) : Inv m' i S1 S2 D V T :=
  ⟨(count_gap hm hn).trans h.c, h.h1, h.h2, h.h3, h.h4, h.h5⟩

theorem Inv.step {m i S1 S2 D V T : ℕ} (h : Inv m i S1 S2 D V T) (hp : m.Prime) :
    Inv (m+1) (i+1) (S1+m) (S2+m*m) ((i+3)*(S2+m*m)-(S1+m)*(S1+m))
      (V + ((i+3)*(S2+m*m)-(S1+m)*(S1+m))/((i+3)*(i+3))) (T + ((i+2)*(m*m)/((i+1)*(i+1))+1)) := by
  have hq : q (i+2) = m := nth_of_count hp h.c
  have e1 : S1 + m = s1 (i+3) := by
    rw [s1, sum_range_succ, hq, h.h1]; rfl
  have e2 : S2 + m*m = s2 (i+3) := by
    rw [s2, sum_range_succ, hq, h.h2, sq m]; rfl
  have e3 : (i+3)*(S2+m*m)-(S1+m)*(S1+m) = dd (i+3) := by
    rw [e1, e2, dd, sq]
  refine ⟨?_, e1, e2, e3, ?_, ?_⟩
  · rw [Nat.count_succ, if_pos hp, h.c]
  · rw [e3, vl, sum_range_succ, h.h4, ← sq]; rfl
  · rw [th, sum_range_succ, h.h5, hq, ← sq, ← sq]; rfl

theorem hv_sound {u w c1 c2 c3 c4 m i S1 S2 D V T : ℕ} {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : hv u w c1 c2 c3 c4 m i S1 S2 D V T k = true) (hI : Inv m i S1 S2 D V T) (hp : m.Prime) :
    ∃ i' S1' S2' D' V' T', Inv (m+1) i' S1' S2' D' V' T' ∧ i ≤ i' ∧
      (∀ n, i ≤ n → n < i' → Chk u w c1 c2 c3 c4 n) ∧ k i' S1' S2' D' V' T' = true := by
  unfold hv at h
  generalize hc : Nat.beq (viol u w c1 c2 c3 c4 m i D V T) 0 = c at h
  cases c with
  | false => exact absurd (show false = true from h) (by decide)
  | true =>
  have hk := h
  dsimp only at hk
  simp only [frc_eq] at hk
  refine ⟨_, _, _, _, _, _, hI.step hp, by omega, ?_, hk⟩
  intro n hn1 hn2
  obtain rfl : n = i := by omega
  have hq : q (n+2) = m := nth_of_count hp hI.c
  have hc := Nat.eq_of_beq_eq_true hc
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := viol_zero hc
  constructor
  · rw [hq, sq, ← hI.h4]; exact a1
  · rw [hq, sq, ← hI.h3]; exact a2
  · rw [← hI.h4, ← hI.h5]; exact a3
  · rw [← hI.h4]; exact a4

theorem upd_sound {B u w c1 c2 c3 c4 m i S1 S2 D V T : ℕ} {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : upd B.factorial u w c1 c2 c3 c4 m i S1 S2 D V T k = true) (hI : Inv m i S1 S2 D V T)
    (h1 : B < m) (h2 : m < (B+1)^2) (hm : 2 ≤ m) :
    ∃ i' S1' S2' D' V' T', Inv (m+1) i' S1' S2' D' V' T' ∧ i ≤ i' ∧
      (∀ n, i ≤ n → n < i' → Chk u w c1 c2 c3 c4 n) ∧ k i' S1' S2' D' V' T' = true := by
  unfold upd at h
  generalize hc : Nat.beq (Nat.gcd m B.factorial) 1 = c at h
  cases c with
  | false =>
    have hk : k i S1 S2 D V T = true := h
    refine ⟨i, S1, S2, D, V, T, hI.skip (by omega) ?_, le_rfl, fun n a b => by omega, hk⟩
    intro x hx1 hx2 hx
    obtain rfl : x = m := by omega
    rw [(prime_iff_gcd h1 h2 hm).1 hx] at hc
    exact absurd hc (by decide)
  | true => exact hv_sound h hI ((prime_iff_gcd h1 h2 hm).2 (Nat.eq_of_beq_eq_true hc))

theorem not_prime_mod {x : ℕ} (h3 : 3 < x) (h : x % 2 = 0 ∨ x % 3 = 0) : ¬ x.Prime := by
  intro hp
  rcases h with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.dvd_of_mod_eq_zero h); omega
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h); omega

theorem stEq_sound {m i S1 S2 D V T m' i' S1' S2' D' V' T' : ℕ}
    (h : stEq m i S1 S2 D V T m' i' S1' S2' D' V' T' = true) :
    m = m' ∧ i = i' ∧ S1 = S1' ∧ S2 = S2' ∧ D = D' ∧ V = V' ∧ T = T' := by
  unfold stEq at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c,
    Nat.eq_of_beq_eq_true d, Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true f, Nat.eq_of_beq_eq_true g⟩

theorem loop_sound {B u w c1 c2 c3 c4 m' i' S1' S2' D' V' T' fuel : ℕ} :
    ∀ {m i S1 S2 D V T : ℕ}, loop B.factorial u w c1 c2 c3 c4 m' i' S1' S2' D' V' T' fuel m i S1 S2 D V T = true →
      Inv m i S1 S2 D V T → m % 6 = 5 → B < m → m + 6 * fuel ≤ (B+1)^2 →
      Inv m' i' S1' S2' D' V' T' ∧ i ≤ i' ∧ ∀ n, i ≤ n → n < i' → Chk u w c1 c2 c3 c4 n := by
  induction fuel with
  | zero =>
    intro m i S1 S2 D V T h hI _ _ _
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := stEq_sound h
    exact ⟨hI, le_rfl, fun n a b => by omega⟩
  | succ fuel ih =>
    intro m i S1 S2 D V T h hI hm hB hB2
    have h' : upd B.factorial u w c1 c2 c3 c4 m i S1 S2 D V T (fun i S1 S2 D V T =>
      upd B.factorial u w c1 c2 c3 c4 (m+2) i S1 S2 D V T fun i S1 S2 D V T =>
      frc (m+6) fun m => loop B.factorial u w c1 c2 c3 c4 m' i' S1' S2' D' V' T' fuel m i S1 S2 D V T) = true := h
    obtain ⟨i1, a1, a2, a3, a4, a5, I1, l1, C1, h1⟩ := upd_sound h' hI hB (by omega) (by omega)
    have I1' : Inv (m+2) i1 a1 a2 a3 a4 a5 := I1.skip (by omega) fun x x1 x2 =>
      not_prime_mod (by omega) (by omega)
    obtain ⟨i2, b1, b2, b3, b4, b5, I2, l2, C2, h2⟩ := upd_sound h1 I1' (by omega) (by omega) (by omega)
    have I2' : Inv (m+6) i2 b1 b2 b3 b4 b5 := I2.skip (by omega) fun x x1 x2 =>
      not_prime_mod (by omega) (by omega)
    rw [frc_eq] at h2
    obtain ⟨I3, l3, C3⟩ := ih h2 I2' (by omega) (by omega) (by omega)
    refine ⟨I3, by omega, fun n n1 n2 => ?_⟩
    rcases lt_or_ge n i1 with h | h
    · exact C1 n n1 h
    rcases lt_or_ge n i2 with h' | h'
    · exact C2 n h h'
    · exact C3 n h' n2

theorem sieve_sound {B fuel u w c1 c2 c3 c4 m i S1 S2 D V T m' i' S1' S2' D' V' T' : ℕ}
    (h : sieve B fuel u w c1 c2 c3 c4 m i S1 S2 D V T m' i' S1' S2' D' V' T' = true)
    (hI : Inv m i S1 S2 D V T) :
    Inv m' i' S1' S2' D' V' T' ∧ i ≤ i' ∧ ∀ n, i ≤ n → n < i' → Chk u w c1 c2 c3 c4 n := by
  unfold sieve at h
  simp only [Bool.and_eq_true, frc_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  exact loop_sound h4 hI (Nat.eq_of_beq_eq_true h1) (Nat.le_of_ble_eq_true h2)
    (by rw [sq]; exact Nat.le_of_ble_eq_true h3)

end A359.Num
end

/-! ### num/Real -/
section
/-! Real-number side: variances from integer sums, spacing of primes, Chebyshev upper bound, logarithm estimates. -/

namespace A359.Num
open Finset

theorem q_mono {i j : ℕ} (h : i ≤ j) : q i ≤ q j := Nat.nth_monotone Nat.infinite_setOfPred_prime h
theorem q_strict {i j : ℕ} (h : i < j) : q i < q j := Nat.nth_strictMono Nat.infinite_setOfPred_prime h
theorem q_prime (i : ℕ) : (q i).Prime := Nat.prime_nth_prime i
theorem q_zero : q 0 = 2 := nth_zero
theorem q_one : q 1 = 3 := nth_one

/-! ### variances -/

/-- `k * sum q^2 - (sum q)^2` over the first `k` primes -/
noncomputable def W (k : ℕ) : ℝ := k * ∑ i ∈ range k, (q i : ℝ)^2 - (∑ i ∈ range k, (q i : ℝ))^2

theorem W_eq_dd (k : ℕ) : W k = dd k := by
  have h : s1 k ^ 2 ≤ k * s2 k := by
    have := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => q i)
    simpa [s1, s2] using this
  rw [dd, Nat.cast_sub h, W, s1, s2]; push_cast; ring

theorem v_eq {k : ℕ} (hk : 0 < k) : v k = W k / (k:ℝ)^2 := by
  have : (k:ℝ) ≠ 0 := by positivity
  rw [v, m, W]; field_simp

theorem W_nonneg (k : ℕ) : 0 ≤ W k := by rw [W_eq_dd]; positivity

theorem v_nonneg (k : ℕ) : 0 ≤ v k := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [v, m]
  · rw [v_eq h]; exact div_nonneg (W_nonneg k) (by positivity)

theorem W_succ (k : ℕ) : W (k+1) = W k + ∑ i ∈ range k, ((q k : ℝ) - q i)^2 := by
  have : ∑ i ∈ range k, ((q k : ℝ) - q i)^2
      = k * (q k : ℝ)^2 - 2 * q k * ∑ i ∈ range k, (q i : ℝ) + ∑ i ∈ range k, (q i : ℝ)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
  rw [this, W, W, sum_range_succ, sum_range_succ]; push_cast; ring

theorem v_le (k : ℕ) : v (k+1) ≤ (q k : ℝ)^2 / 4 := by
  have hk : (0:ℝ) < ((k+1 : ℕ):ℝ) := by positivity
  have h : (∑ i ∈ range (k+1), (q i : ℝ)^2) ≤ q k * ∑ i ∈ range (k+1), (q i : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have : (q i : ℝ) ≤ q k := by exact_mod_cast q_mono (by have := mem_range.1 hi; omega)
    rw [sq]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : (∑ i ∈ range (k+1), (q i : ℝ)^2) / ((k+1 : ℕ):ℝ) ≤ q k * m (k+1) := by
    rw [m, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h hk.le
  rw [v]
  nlinarith [sq_nonneg ((q k : ℝ) / 2 - m (k+1))]

theorem V_succ (n : ℕ) : V (n+1) = V n + v (n+3) := by rw [V, V, sum_range_succ]

theorem vl_le (n : ℕ) : (vl n : ℝ) ≤ V n := by
  rw [vl, V, Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [v_eq (by omega), W_eq_dd]
  exact (Nat.cast_div_le).trans (by push_cast; exact le_rfl)

theorem le_div_succ_mul (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add hb).le

theorem V_le (n : ℕ) : V n ≤ vl n + n := by
  induction n with
  | zero => simp [V, vl]
  | succ n ih =>
    have h : v (n+3) ≤ (dd (n+3) / (n+3)^2 : ℕ) + 1 := by
      rw [v_eq (by omega), W_eq_dd, div_le_iff₀ (by positivity)]
      have h2 := le_div_succ_mul (dd (n+3)) (show 0 < (n+3)^2 by positivity)
      exact_mod_cast h2
    have e : vl (n+1) = vl n + dd (n+3) / (n+3)^2 := by rw [vl, vl, sum_range_succ]
    rw [V_succ, e]; push_cast at h ⊢; linarith

/-- the sum of F4 -/
noncomputable def tt (n : ℕ) : ℝ := ∑ k ∈ range n, ((k : ℝ) + 2) * (q (k+2) : ℝ) ^ 2 / ((k : ℝ) + 1) ^ 2

theorem tt_le (n : ℕ) : tt n ≤ th n := by
  rw [tt, th, Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 := le_div_succ_mul ((k+2) * q (k+2)^2) (show 0 < (k+1)^2 by positivity)
  exact_mod_cast h2

/-! ### spacing modulo 6 -/

theorem q_odd {i : ℕ} (h : 1 ≤ i) : q i % 2 = 1 := by
  have h1 := q_strict (show 0 < i by omega)
  rw [q_zero] at h1
  rcases (q_prime i).eq_two_or_odd with h2 | h2 <;> omega

theorem q_add_two {i : ℕ} (h : 1 ≤ i) : q i + 2 ≤ q (i+1) := by
  have := q_odd h; have := q_odd (show 1 ≤ i+1 by omega); have := q_strict (Nat.lt_succ_self i)
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem q_add_six {i : ℕ} (h : 2 ≤ i) : q i + 6 ≤ q (i+2) := by
  have a := q_add_two (show 1 ≤ i by omega)
  have b := q_add_two (show 1 ≤ i+1 by omega)
  have c := q_odd (show 1 ≤ i by omega)
  have d := q_odd (show 1 ≤ i+2 by omega)
  have e := q_strict (show 1 < i by omega)
  rw [q_one] at e
  rw [show i+1+1 = i+2 by omega] at b
  by_contra hc
  have h3 : ∀ j, 3 < q j → q j % 3 ≠ 0 := fun j hj h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (q_prime j)).1 (Nat.dvd_of_mod_eq_zero h0); omega
  have h1 := h3 i e
  have h2 := h3 (i+1) (by omega)
  have h4 := h3 (i+2) (by omega)
  have e1 : q (i+1) = q i + 2 := by omega
  have e2 : q (i+2) = q i + 4 := by omega
  rw [e1] at h2; rw [e2] at h4
  have h5 : q i % 3 = 0 ∨ q i % 3 = 1 ∨ q i % 3 = 2 := by omega
  rcases h5 with h5 | h5 | h5 <;> omega

theorem q_space {i : ℕ} (h : 2 ≤ i) (d : ℕ) : q i + 6*d ≤ q (i+2*d) ∧ q i + 6*d+2 ≤ q (i+2*d+1) := by
  induction d with
  | zero => exact ⟨le_rfl, q_add_two (by omega)⟩
  | succ d ih =>
    have h1 := q_add_six (show 2 ≤ i+2*d by omega)
    have h2 := q_add_six (show 2 ≤ i+2*d+1 by omega)
    rw [show i+2*(d+1) = i+2*d+2 by ring, show i+2*d+2+1 = i+2*d+1+2 by ring]
    omega

theorem q_space' {i : ℕ} (h : 2 ≤ i) (d : ℕ) : q i + 3*d ≤ q (i+d) + 1 := by
  have h1 := q_space h (d/2)
  rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
  · have := h1.1; rw [show i+2*(d/2) = i+d by omega] at this; omega
  · have := h1.2; rw [show i+2*(d/2)+1 = i+d by omega] at this; omega

theorem sum_sq_aux (n : ℕ) : ∑ i ∈ range n, (3*((i:ℝ)+1)-1)^2 = 3*(n:ℝ)^3 + 1.5*(n:ℝ)^2 - 0.5*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem W_step (n : ℕ) : W (n+2) + (3*(n:ℝ)^3 + 1.5*(n:ℝ)^2 - 0.5*n) ≤ W (n+3) := by
  rw [W_succ (n+2), ← sum_sq_aux, sum_range_succ', sum_range_succ', ← sum_range_reflect]
  have : ∑ j ∈ range n, (3*(((n-1-j : ℕ):ℝ)+1)-1)^2 ≤ ∑ j ∈ range n, ((q (n+2) : ℝ) - q (j+1+1))^2 := by
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    have h1 := q_space' (show 2 ≤ j+1+1 by omega) (n-j)
    rw [show j+1+1+(n-j) = n+2 by omega] at h1
    have h2 : ((n-1-j : ℕ):ℝ) + 1 = ((n-j : ℕ):ℝ) := by
      rw [show n-j = n-1-j+1 by omega]; push_cast; ring
    have h3 : (1:ℝ) ≤ ((n-j : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-j by omega)
    have h4 : (q (j+1+1) : ℝ) + 3*((n-j : ℕ):ℝ) ≤ q (n+2) + 1 := by exact_mod_cast h1
    rw [h2]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a := sq_nonneg ((q (n+2) : ℝ) - q (0+1))
  have b := sq_nonneg ((q (n+2) : ℝ) - q 0)
  linarith

/-! ### logarithms, for `x ≥ 32768` -/

theorem log_pow_two : Real.log 32768 = 15 * Real.log 2 := by
  rw [show (32768:ℝ) = 2^(15:ℕ) by norm_num, Real.log_pow]; norm_num

theorem log_lower {x : ℝ} (hx : 32768 ≤ x) : 10.397 ≤ Real.log x := by
  have h1 := Real.log_le_log (by norm_num) hx
  rw [log_pow_two] at h1
  linarith [Real.log_two_gt_d9]

/-- tangent of the logarithm at `2^k` -/
theorem log_tangent (k : ℕ) {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2^k - 1 + k * Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2^k by positivity)
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow] at h
  linarith

theorem log_sq {x : ℝ} (hx : 32768 ≤ x) : 290 * Real.log x ^ 2 ≤ x := by
  have h0 := log_lower hx
  set L := Real.log x with hL
  have hy : Real.exp (L/2) ^ 2 = x := by
    rw [← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(L/2) = L by push_cast; ring, hL, Real.exp_log (by linarith)]
  have hy0 := Real.exp_pos (L/2)
  set y := Real.exp (L/2) with hydef
  have hy1 : 181 ≤ y := by nlinarith
  have h1 := log_tangent 7 hy0
  rw [hydef, Real.log_exp, ← hydef] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h1
  have h3 : L ≤ 0.0584 * y := by linarith
  have h4 : L^2 ≤ (0.0584*y)^2 := pow_le_pow_left₀ (by linarith) h3 2
  nlinarith

theorem log_cube {x : ℝ} (hx : 32768 ≤ x) (h : 12.5 ≤ Real.log x) : 75 * Real.log x ^ 3 ≤ x := by
  set L := Real.log x with hL
  have hw : Real.exp (L/4) ^ 4 = x := by
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(L/4) = L by push_cast; ring, hL, Real.exp_log (by linarith)]
  have hw0 := Real.exp_pos (L/4)
  have hw1 : 20 ≤ Real.exp (L/4) := by
    have a : Real.exp 1 ^ 3 ≤ Real.exp (L/4) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    have b := Real.exp_one_gt_d9
    have c : (2.7182818283:ℝ)^3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) b.le 3
    have d : (20:ℝ) ≤ 2.7182818283^3 := by norm_num
    exact d.trans (c.trans a)
  set w := Real.exp (L/4) with hwdef
  have h1 := log_tangent 5 hw0
  rw [hwdef, Real.log_exp, ← hwdef] at h1
  have h2 := Real.log_two_lt_d9
  norm_num at h1
  have h3 : L ≤ 0.62 * w := by linarith
  have h4 : L^3 ≤ (0.62*w)^3 := pow_le_pow_left₀ (by linarith) h3 3
  have h5 : 0 ≤ w^3 * (w - 20) := mul_nonneg (by positivity) (by linarith)
  rw [← hw]; nlinarith [pow_pos hw0 3]

/-! ### upper bound for the primes -/

theorem q_le {N : ℕ} (hN : 32768 ≤ N) : (q N : ℝ) ≤ 1.9 * N * Real.log N := by
  have hN' : (32768:ℝ) ≤ N := by exact_mod_cast hN
  have hL := log_lower hN'
  set L := Real.log N with hLdef
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  by_contra hc
  push Not at hc
  have hx0 : 0 < 1.9 * (N:ℝ) * L := by positivity
  have hpi : Nat.primeCounting (q N) = N+1 := by
    have a : Nat.count Nat.Prime (q N) = N := count_of_nth rfl
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (q_prime N), a]
  have hp0 : (0:ℝ) < q N := hx0.trans hc
  have hp1 : (1:ℝ) < q N := by exact_mod_cast (q_prime N).one_lt
  have hch := Chebyshev.pi_ge (q N)
  rw [hpi, div_le_iff₀ (Real.log_pos hp1)] at hch
  push_cast at hch
  have hl1 : Real.log ((q N : ℝ)+1) ≤ Real.log (q N) + 1 := by
    have : Real.log ((q N : ℝ)+1) ≤ Real.log (q N * Real.exp 1) :=
      Real.log_le_log (by positivity) (by nlinarith [Real.exp_one_gt_d9])
    rwa [Real.log_mul hp0.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
  -- logarithm of the claimed bound
  have hlx : Real.log (1.9 * (N:ℝ) * L) ≤ 1.7227 + 1.125 * L := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), ← hLdef]
    have a := log_tangent 1 (show (0:ℝ) < 1.9 by norm_num)
    have b := log_tangent 3 (show (0:ℝ) < L by linarith)
    norm_num at a b; linarith
  have hlp : Real.log (q N) ≤ Real.log (1.9 * (N:ℝ) * L) + (q N - 1.9 * (N:ℝ) * L) / (1.9 * (N:ℝ) * L) := by
    have a := Real.log_le_sub_one_of_pos (show 0 < (q N : ℝ) / (1.9 * (N:ℝ) * L) by positivity)
    rw [Real.log_div hp0.ne' hx0.ne'] at a
    rw [sub_div, div_self hx0.ne']; linarith
  set x := 1.9 * (N:ℝ) * L with hxdef
  set e := (q N : ℝ) - x with hedef
  have he : 0 < e := by linarith
  have hs : ((N:ℝ)+2) * (e / x) ≤ 0.1 * e := by
    rw [← mul_div_assoc, div_le_iff₀ hx0]
    have : (N:ℝ)+2 ≤ 0.1 * x := by rw [hxdef]; nlinarith
    nlinarith
  have hm : ((N:ℝ)+2) * Real.log (q N) ≤ ((N:ℝ)+2) * (1.7227 + 1.125 * L) + 0.1 * e := by
    have := mul_le_mul_of_nonneg_left (hlp.trans (add_le_add_left hlx _)) (show (0:ℝ) ≤ (N:ℝ)+2 by positivity)
    rw [mul_add] at this; linarith
  have hqe : (q N : ℝ) = x + e := by rw [hedef]; ring
  have hmain : (x + e) * Real.log 2 ≤ ((N:ℝ)+2) * Real.log (q N) + 1 := by
    rw [← hqe]; linarith
  have h5 : 0.693147 * (x+e) ≤ (x+e) * Real.log 2 := by nlinarith
  have h6 : 0.693147 * x ≤ ((N:ℝ)+2) * (1.7227 + 1.125 * L) + 1 := by linarith
  rw [hxdef] at h6
  nlinarith

end A359.Num
end

/-! ### num/Run -/
section
/-! Kernel run of the sieve (written by genrun.py). -/

namespace A359.Num

set_option maxHeartbeats 0 in
def run0 : PLift (sieve 4 3 100000 140625 0 0 0 0
    5 0 5 13 1 0 0
    23 6 77 1027 2287 91 336 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run1 : PLift (sieve 22 84 100000 140625 0 0 0 0
    23 6 77 1027 2287 91 336
    527 97 23592 8092046 244530090 737236 120094 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run2 : PLift (sieve 500 178 100000 140625 0 0 0 0
    527 97 23592 8092046 244530090 737236 120094
    1595 248 182109 188822445 14041923369 16822559 1089315 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run3 : PLift (sieve 500 1829 100000 140625 2550 20 0 0
    1595 248 182109 188822445 14041923369 16822559 1089315
    12569 1498 8796637 72258361751 31006720116731 6318249333 69337775 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run4 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    12569 1498 8796637 72258361751 31006720116731 6318249333 69337775
    60569 6102 174680949 6940334417059 11850367338187535 602283600857 1644852909 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run5 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    60569 6102 174680949 6940334417059 11850367338187535 602283600857 1644852909
    108569 10324 530935241 37808406410945 108517374463689989 3271960010052 5306138379 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run6 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    108569 10324 530935241 37808406410945 108517374463689989 3271960010052 5306138379
    156569 14395 1070128986 110001832841312 438520340738980668 9507010523050 11085018091 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run7 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    156569 14395 1070128986 110001832841312 438520340738980668 9507010523050 11085018091
    204569 18347 1783436532 239502653288256 1213988321514022320 20673781067577 18949957881 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run8 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    204569 18347 1783436532 239502653288256 1213988321514022320 20673781067577 18949957881
    252569 22245 2674049004 443742801495298 2721408029072502590 38278967692788 28976446299 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run9 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    252569 22245 2674049004 443742801495298 2721408029072502590 38278967692788 28976446299
    300569 26038 3722419257 734229044859419 5262919203254838711 63292744194108 40979735653 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run10 : PLift (sieve 622 8000 100000 140625 2605 20 50 100000000
    300569 26038 3722419257 734229044859419 5262919203254838711 63292744194108 40979735653
    348569 29862 4963040659 1137460426793059 9337345602860759695 98020095143183 55380692495 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def run11 : PLift (sieve 622 6255 100000 140625 2605 20 50 100000000
    348569 29862 4963040659 1137460426793059 9337345602860759695 98020095143183 55380692495
    386099 32766 6029676711 1529578004981731 13764210828065583887 131770383085353 67892148262 = true) := ⟨by decide +kernel⟩

theorem inv0 : Inv 5 0 5 13 1 0 0 := by
  have h0 : q 0 = 2 := nth_zero
  have h1 : q 1 = 3 := nth_one
  have a1 : s1 2 = 5 := by simp [s1, Finset.sum_range_succ, h0, h1]
  have a2 : s2 2 = 13 := by simp [s2, Finset.sum_range_succ, h0, h1]
  exact ⟨by decide +kernel, a1.symm, a2.symm, by simp [dd, a1, a2], by simp [vl], by simp [th]⟩

theorem out0 : Inv 23 6 77 1027 2287 91 336 ∧ 0 ≤ 6 ∧
    ∀ n, 0 ≤ n → n < 6 → Chk 100000 140625 0 0 0 0 n :=
  sieve_sound run0.down inv0

theorem out1 : Inv 527 97 23592 8092046 244530090 737236 120094 ∧ 6 ≤ 97 ∧
    ∀ n, 6 ≤ n → n < 97 → Chk 100000 140625 0 0 0 0 n :=
  sieve_sound run1.down out0.1

theorem out2 : Inv 1595 248 182109 188822445 14041923369 16822559 1089315 ∧ 97 ≤ 248 ∧
    ∀ n, 97 ≤ n → n < 248 → Chk 100000 140625 0 0 0 0 n :=
  sieve_sound run2.down out1.1

theorem out3 : Inv 12569 1498 8796637 72258361751 31006720116731 6318249333 69337775 ∧ 248 ≤ 1498 ∧
    ∀ n, 248 ≤ n → n < 1498 → Chk 100000 140625 2550 20 0 0 n :=
  sieve_sound run3.down out2.1

theorem out4 : Inv 60569 6102 174680949 6940334417059 11850367338187535 602283600857 1644852909 ∧ 1498 ≤ 6102 ∧
    ∀ n, 1498 ≤ n → n < 6102 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run4.down out3.1

theorem out5 : Inv 108569 10324 530935241 37808406410945 108517374463689989 3271960010052 5306138379 ∧ 6102 ≤ 10324 ∧
    ∀ n, 6102 ≤ n → n < 10324 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run5.down out4.1

theorem out6 : Inv 156569 14395 1070128986 110001832841312 438520340738980668 9507010523050 11085018091 ∧ 10324 ≤ 14395 ∧
    ∀ n, 10324 ≤ n → n < 14395 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run6.down out5.1

theorem out7 : Inv 204569 18347 1783436532 239502653288256 1213988321514022320 20673781067577 18949957881 ∧ 14395 ≤ 18347 ∧
    ∀ n, 14395 ≤ n → n < 18347 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run7.down out6.1

theorem out8 : Inv 252569 22245 2674049004 443742801495298 2721408029072502590 38278967692788 28976446299 ∧ 18347 ≤ 22245 ∧
    ∀ n, 18347 ≤ n → n < 22245 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run8.down out7.1

theorem out9 : Inv 300569 26038 3722419257 734229044859419 5262919203254838711 63292744194108 40979735653 ∧ 22245 ≤ 26038 ∧
    ∀ n, 22245 ≤ n → n < 26038 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run9.down out8.1

theorem out10 : Inv 348569 29862 4963040659 1137460426793059 9337345602860759695 98020095143183 55380692495 ∧ 26038 ≤ 29862 ∧
    ∀ n, 26038 ≤ n → n < 29862 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run10.down out9.1

theorem out11 : Inv 386099 32766 6029676711 1529578004981731 13764210828065583887 131770383085353 67892148262 ∧ 29862 ≤ 32766 ∧
    ∀ n, 29862 ≤ n → n < 32766 → Chk 100000 140625 2605 20 50 100000000 n :=
  sieve_sound run11.down out10.1

/-- rows with `250 ≤ n+2 < 1500` -/
theorem mid : ∀ n, 248 ≤ n → n < 1498 → Chk 100000 140625 2550 20 0 0 n := out3.2.2

/-- rows with `1500 ≤ n+2 < 32768` -/
theorem high : ∀ n, 1498 ≤ n → n < 32766 → Chk 100000 140625 2605 20 50 100000000 n := by
  intro n h1 h2
  rcases lt_or_ge n 6102 with h | h1
  · exact out4.2.2 n h1 h
  rcases lt_or_ge n 10324 with h | h1
  · exact out5.2.2 n h1 h
  rcases lt_or_ge n 14395 with h | h1
  · exact out6.2.2 n h1 h
  rcases lt_or_ge n 18347 with h | h1
  · exact out7.2.2 n h1 h
  rcases lt_or_ge n 22245 with h | h1
  · exact out8.2.2 n h1 h
  rcases lt_or_ge n 26038 with h | h1
  · exact out9.2.2 n h1 h
  rcases lt_or_ge n 29862 with h | h1
  · exact out10.2.2 n h1 h
  exact out11.2.2 n h1 h2

theorem last : Inv 386099 32766 6029676711 1529578004981731 13764210828065583887 131770383085353 67892148262 := out11.1

end A359.Num
end

/-! ### num/Large -/
section
/-! The range `n + 2 ≥ 32768`. -/

namespace A359.Num
open Finset

theorem W_ge : ∀ n : ℕ, 32766 ≤ n → 0.74 * ((n:ℝ)+2)^4 ≤ W (n+2) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [W_eq_dd, ← last.h3]; norm_num
  | succ n hn ih =>
    have h := W_step n
    have hn' : (32766:ℝ) ≤ n := by exact_mod_cast hn
    rw [show n+1+2 = n+3 by ring]
    push_cast
    have a : (0:ℝ) ≤ (n:ℝ)^2 * (n - 32766) := mul_nonneg (by positivity) (by linarith)
    have b : (0:ℝ) ≤ (n:ℝ) * (n - 32766) := mul_nonneg (by positivity) (by linarith)
    nlinarith

theorem v_ge {k : ℕ} (hk : 32768 ≤ k) : 0.74 * (k:ℝ)^2 ≤ v k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  have h := W_ge n (by omega)
  rw [v_eq (by omega), le_div_iff₀ (by positivity)]
  push_cast
  calc 0.74 * ((n:ℝ)+2)^2 * ((n:ℝ)+2)^2 = 0.74 * ((n:ℝ)+2)^4 := by ring
    _ ≤ _ := h

theorem V_ge : ∀ n : ℕ, 32766 ≤ n → 0.2466 * ((n:ℝ)+2)^3 + 3.3 * 32768^3 ≤ V n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine le_trans ?_ (vl_le _)
    rw [← last.h4]; norm_num
  | succ n hn ih =>
    have h := v_ge (show 32768 ≤ n+3 by omega)
    have hn' : (32766:ℝ) ≤ n := by exact_mod_cast hn
    rw [V_succ]
    push_cast at h ⊢
    nlinarith

theorem q_sq_le {N : ℕ} (hN : 32768 ≤ N) : (q N : ℝ)^2 ≤ 3.61 * (N:ℝ)^2 * Real.log N ^ 2 := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (q N)) (q_le hN) 2
  calc (q N : ℝ)^2 ≤ _ := h
    _ = _ := by ring

theorem log_q_sq_le {n : ℕ} (hn : 32766 ≤ n) : 5 * Real.log ((n:ℝ)+3) * (q (n+2) : ℝ)^2 ≤ V n := by
  have hN : (32768:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast (show 32768 ≤ n+2 by omega)
  have h1 := q_sq_le (show 32768 ≤ n+2 by omega)
  have h2 := V_ge n hn
  push_cast at h1
  have hL := log_lower hN
  have h3 := log_cube hN
  have h4 : Real.log ((n:ℝ)+3) ≤ 1.0001 * Real.log ((n:ℝ)+2) := by
    have a := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+3) / ((n:ℝ)+2) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at a
    have b : ((n:ℝ)+3) / ((n:ℝ)+2) - 1 ≤ 0.001 := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    linarith
  have h5 : 0 ≤ Real.log ((n:ℝ)+3) := Real.log_nonneg (by linarith)
  set N := (n:ℝ)+2 with hNdef
  set L := Real.log N with hLdef
  have h6 : 5 * Real.log ((n:ℝ)+3) * (q (n+2) : ℝ)^2 ≤ 18.06 * N^2 * L^3 := by
    calc 5 * Real.log ((n:ℝ)+3) * (q (n+2) : ℝ)^2 ≤ 5 * (1.0001 * L) * (3.61 * N^2 * L^2) := by
          apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = 18.051805 * (N^2 * L^3) := by ring
      _ ≤ 18.06 * (N^2 * L^3) := by
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  refine h6.trans (le_trans ?_ h2)
  rcases le_total L 12.5 with h | h
  · have a : L^3 ≤ 12.5^3 := pow_le_pow_left₀ (by linarith) h 3
    have b : 18.06 * N^2 * L^3 ≤ 18.06 * N^2 * 12.5^3 := mul_le_mul_of_nonneg_left a (by positivity)
    have c : 0 ≤ (N - 2.92*32768)^2 * (N + 1.46*32768) := by positivity
    nlinarith [sq_nonneg N]
  · have a := h3 h
    have b : 0 ≤ N^2 * (N - 75 * L^3) := mul_nonneg (by positivity) (by linarith)
    have c : 0 ≤ N^2 * L^3 := by positivity
    nlinarith

theorem V_upper : ∀ n : ℕ, 32766 ≤ n → V n ≤ 0.00140625 * ((n:ℝ)+2)^4 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine (V_le _).trans ?_
    rw [← last.h4]; norm_num
  | succ n hn ih =>
    have hN : (32768:ℝ) ≤ ((n+2 : ℕ):ℝ) := by exact_mod_cast (show 32768 ≤ n+2 by omega)
    have h1 := q_sq_le (show 32768 ≤ n+2 by omega)
    have h2 := log_sq hN
    have h3 := v_le (n+2)
    rw [V_succ, show n+3 = n+2+1 by ring]
    push_cast at h1 h2 hN ⊢
    set N := (n:ℝ)+2 with hNdef
    have a : N^2 * (290 * Real.log N ^ 2) ≤ N^2 * N := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [show (n:ℝ)+1+2 = N+1 by rw [hNdef]; ring]
    have b : 0 ≤ N^3 := by positivity
    nlinarith [sq_nonneg N]

theorem tt_upper : ∀ n : ℕ, 32766 ≤ n → tt n ≤ 0.02 * V n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have a := tt_le 32766
    have b := vl_le 32766
    rw [← last.h5] at a
    rw [← last.h4] at b
    norm_num at a b; linarith
  | succ n hn ih =>
    have hN : (32768:ℝ) ≤ ((n+2 : ℕ):ℝ) := by exact_mod_cast (show 32768 ≤ n+2 by omega)
    have h1 := q_sq_le (show 32768 ≤ n+2 by omega)
    have h2 := log_sq hN
    have h3 := v_ge (show 32768 ≤ n+3 by omega)
    have e : tt (n+1) = tt n + ((n:ℝ)+2) * (q (n+2) : ℝ)^2 / ((n:ℝ)+1)^2 := by rw [tt, tt, sum_range_succ]
    rw [V_succ, e]
    have key : ((n:ℝ)+2) * (q (n+2) : ℝ)^2 / ((n:ℝ)+1)^2 ≤ 0.02 * v (n+3) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num))
      rw [div_le_iff₀ (by positivity)]
      push_cast at h1 h2 hN ⊢
      set N := (n:ℝ)+2 with hNdef
      rw [show (n:ℝ)+1 = N-1 by rw [hNdef]; ring, show (n:ℝ)+3 = N+1 by rw [hNdef]; ring]
      have hN0 : 0 < N := by linarith
      have a : N^3 * (290 * Real.log N ^ 2) ≤ N^3 * N := mul_le_mul_of_nonneg_left h2 (by positivity)
      have b : N * (q (n+2) : ℝ)^2 ≤ N * (3.61 * N^2 * Real.log N ^ 2) := mul_le_mul_of_nonneg_left h1 hN0.le
      have c : 0 ≤ N^2 * (N^2 - 32768^2) := mul_nonneg (by positivity) (by nlinarith)
      nlinarith
    linarith

theorem F3a_large {j : ℕ} (hj : 32768 ≤ j) : 20 * (q j : ℝ)^2 ≤ j * v j := by
  have hN : (32768:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have h1 := q_sq_le hj
  have h2 := log_sq hN
  have h3 := mul_le_mul_of_nonneg_left (v_ge hj) (show (0:ℝ) ≤ j by positivity)
  have a : (j:ℝ)^2 * (290 * Real.log j ^ 2) ≤ (j:ℝ)^2 * j := mul_le_mul_of_nonneg_left h2 (by positivity)
  have b : (0:ℝ) ≤ (j:ℝ)^3 := by positivity
  nlinarith

/-! ### all facts -/

theorem k1_real {c1 c2 c3 c4 n : ℕ} (h : Chk 100000 140625 c1 c2 c3 c4 n) :
    (c1:ℝ) * (((n:ℝ)+2) * (q (n+2) : ℝ)^2) ≤ 100000 * V n := by
  have a : ((c1 * ((n+2) * q (n+2)^2) : ℕ):ℝ) ≤ ((100000 * vl n : ℕ):ℝ) := by exact_mod_cast h.k1
  push_cast at a
  linarith [vl_le n]

theorem k2_real {c1 c3 c4 n : ℕ} (h : Chk 100000 140625 c1 20 c3 c4 n) :
    20 * (q (n+2) : ℝ)^2 ≤ ((n+2 : ℕ):ℝ) * v (n+2) := by
  have a : ((20 * ((n+2) * q (n+2)^2) : ℕ):ℝ) ≤ dd (n+2) := by exact_mod_cast h.k2
  rw [v_eq (by omega), W_eq_dd]
  have hp : (0:ℝ) < ((n+2 : ℕ):ℝ) := by positivity
  rw [show ((n+2 : ℕ):ℝ) * ((dd (n+2) : ℝ) / ((n+2 : ℕ):ℝ)^2) = dd (n+2) / ((n+2 : ℕ):ℝ) by field_simp,
    le_div_iff₀ hp]
  push_cast at a ⊢; linarith

theorem q_sq_mono {i j : ℕ} (h : i ≤ j) : (q i : ℝ)^2 ≤ (q j : ℝ)^2 :=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast q_mono h) 2

theorem log_small {x : ℝ} (hx : 900 ≤ x) : 3.3 * Real.log (x+1) ≤ 0.0255 * x := by
  have h := log_tangent 10 (show 0 < x+1 by linarith)
  have h2 := Real.log_two_lt_d9
  norm_num at h
  linarith

end A359.Num
end

/-! ### num/Facts -/
section
/-! All facts of the interface, from the two ranges. -/

namespace A359.Num
open Finset

/-- the checks of the kernel run for `250 ≤ n+2 < 32768`, over the reals -/
theorem low : ∀ n : ℕ, 248 ≤ n → n < 32766 → 0.0255 * (((n:ℝ)+2) * (q (n+2) : ℝ)^2) ≤ V n ∧
    20 * (q (n+2) : ℝ)^2 ≤ ((n+2 : ℕ):ℝ) * v (n+2) := by
  intro n h1 h2
  have hp : (0:ℝ) ≤ ((n:ℝ)+2) * (q (n+2) : ℝ)^2 := by positivity
  rcases lt_or_ge n 1498 with h | h
  · have a := k1_real (mid n h1 h)
    push_cast at a
    exact ⟨by linarith, k2_real (mid n h1 h)⟩
  · have a := k1_real (high n h h2)
    push_cast at a
    exact ⟨by linarith, k2_real (high n h h2)⟩

theorem facts : Facts := by
  constructor
  · intro n hn
    have hn : 1498 ≤ n := hn
    have hq := q_sq_mono (show n+1 ≤ n+2 by omega)
    rcases lt_or_ge n 32766 with h | h
    · have a := k1_real (high n hn h)
      push_cast at a
      have hn' : (1498:ℝ) ≤ n := by exact_mod_cast hn
      have b : 0 ≤ ((n:ℝ) - 1498) * (q (n+2) : ℝ)^2 := mul_nonneg (by linarith) (by positivity)
      nlinarith
    · have a := log_q_sq_le h
      have hN : (32768:ℝ) ≤ (n:ℝ)+3 := by
        have : (32766:ℝ) ≤ n := by exact_mod_cast h
        linarith
      have b := mul_le_mul_of_nonneg_right (log_lower hN) (sq_nonneg (q (n+2) : ℝ))
      nlinarith [sq_nonneg (q (n+2) : ℝ)]
  · intro n hn
    have hn : 1498 ≤ n := hn
    rw [show (0.0375:ℝ)^2 = 0.00140625 by norm_num]
    rcases lt_or_ge n 32766 with h | h
    · have a : ((100000000 * (vl n + n) : ℕ):ℝ) ≤ ((140625 * (n+2)^4 : ℕ):ℝ) := by
        exact_mod_cast (high n hn h).k4
      push_cast at a
      linarith [V_le n]
    · exact V_upper n h
  · intro j hj
    rcases lt_or_ge j 32768 with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, j = n+2 := ⟨j-2, by omega⟩
      exact (low n (by omega) (by omega)).2
    · exact F3a_large h
  · intro n h1 h2
    have := (low n (by omega) (by omega)).1
    linarith
  · intro n hn
    rcases lt_or_ge n 32766 with h | h
    · have a := (low n (by omega) h).1
      have hx : (900:ℝ) ≤ (n:ℝ)+2 := by exact_mod_cast hn
      have b := mul_le_mul_of_nonneg_right (log_small hx) (sq_nonneg (q (n+2) : ℝ))
      rw [show (n:ℝ)+2+1 = (n:ℝ)+3 by ring] at b
      linarith
    · have a := log_q_sq_le h
      have b : 0 ≤ Real.log ((n:ℝ)+3) * (q (n+2) : ℝ)^2 :=
        mul_nonneg (Real.log_nonneg (by have : (0:ℝ) ≤ n := by positivity
                                        linarith)) (by positivity)
      linarith
  · intro n hn
    have hn : 1498 ≤ n := hn
    change tt n ≤ 0.02 * V n
    rcases lt_or_ge n 32766 with h | h
    · have a : ((50 * th n : ℕ):ℝ) ≤ (vl n : ℝ) := by exact_mod_cast (high n hn h).k3
      push_cast at a
      linarith [tt_le n, vl_le n]
    · exact tt_upper n h

end A359.Num
end

theorem OMA.solution : OMA.R_oeis_a359337_R1_H1_R1.H1 :=
  A359.target2 A359.Fin.fin2 (A359.Arc.large2 A359.Num.facts (A359.Llt.llt A359.Num.facts (A359.Arc.minor A359.Num.facts)))
