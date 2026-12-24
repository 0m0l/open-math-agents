import OMAStatements.S_mo_490916
import Mathlib

open OMA.S_mo_490916
open Finset Polynomial

namespace OMA.P_mo_490916

/-! ## Finite sums and triangular numbers -/

lemma sumInt_eq (n : ℕ) (f : ℕ → ℤ) : sumInt n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumInt, ih, sum_range_succ]

lemma prodInt_eq (n : ℕ) (f : ℕ → ℤ) : prodInt n f = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodInt, ih, prod_range_succ]

lemma tri0 : tri 0 = 0 := rfl
lemma tri1 : tri 1 = 0 := rfl
lemma tri2 : tri 2 = 1 := rfl

lemma tri_eq_sum (n : ℕ) : tri n = ∑ i ∈ range n, i := (sum_range_id n).symm

lemma tri_succ (k : ℕ) : tri (k + 1) = tri k + k := by
  rw [tri_eq_sum, tri_eq_sum, sum_range_succ]

lemma tri_add (m p : ℕ) : tri (m + p) = tri m + tri p + m * p := by
  induction p with
  | zero => simp [tri0]
  | succ p ih => rw [← Nat.add_assoc, tri_succ, ih, tri_succ]; ring

lemma sq_tri (n : ℕ) : 2 * tri n + n = n * n := by
  induction n with
  | zero => simp [tri0]
  | succ n ih => rw [tri_succ]; nlinarith [ih]

lemma tri_mono (a b : ℕ) (h : a ≤ b) : tri a ≤ tri b := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tri_add]; omega

lemma expo (n m : ℕ) (h : m ≤ n) : m * (n - 1) + tri (n - m) = tri n + tri m := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, tri_add]
  rcases m with _ | m
  · simp [tri0]
  · have h2 := sq_tri (m + 1)
    rw [show m + 1 + p - 1 = m + p by omega]
    nlinarith [h2]

lemma neg_one_pow_sub (s m : ℕ) (h : m ≤ s) : (-1 : ℤ) ^ (s - m) = (-1) ^ s * (-1) ^ m := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
  have hm : ((-1 : ℤ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [Nat.add_sub_cancel_left]
  calc (-1 : ℤ) ^ p = (-1) ^ p * ((-1) ^ m * (-1) ^ m) := by rw [hm, mul_one]
    _ = (-1) ^ (m + p) * (-1) ^ m := by ring

/-! ## Gaussian binomials over `ℤ` -/

lemma qBinom_zero_right (q : ℤ) (n : ℕ) : qBinom q n 0 = 1 := by cases n <;> rfl

lemma qBinom_succ_succ (q : ℤ) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) = q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k := rfl

lemma qBinom_eq_zero (q : ℤ) : ∀ n k : ℕ, n < k → qBinom q n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qBinom_succ_succ, qBinom_eq_zero q n (k + 1) (by omega), qBinom_eq_zero q n k (by omega)]
    ring

lemma qBinom_self (q : ℤ) : ∀ n : ℕ, qBinom q n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [qBinom_succ_succ, qBinom_eq_zero q n (n + 1) (by omega), qBinom_self q n]; ring

lemma qB21 (q : ℤ) : qBinom q 2 1 = q + 1 := by
  rw [show qBinom q 2 1 = q ^ 1 * qBinom q 1 1 + qBinom q 1 0 from rfl, qBinom_self,
    qBinom_zero_right]; ring

/-- Cauchy `q`-binomial theorem. -/
lemma qbin_thm (q : ℤ) : ∀ (n : ℕ) (t : ℤ),
    ∏ i ∈ range n, (1 + q ^ i * t) = ∑ k ∈ range (n + 1), q ^ (tri k) * qBinom q n k * t ^ k
  | 0, t => by simp [qBinom_zero_right, tri0]
  | n + 1, t => by
    rw [prod_range_succ']
    have h1 : ∏ i ∈ range n, (1 + q ^ (i + 1) * t) = ∏ i ∈ range n, (1 + q ^ i * (q * t)) := by
      apply prod_congr rfl; intro i _; ring
    rw [h1, qbin_thm q n (q * t)]
    have h3 : ∑ k ∈ range (n + 1), q ^ (tri k) * qBinom q n k * (q * t) ^ k
        = ∑ k ∈ range (n + 1), q ^ (tri (k + 1)) * qBinom q n (k + 1) * (q * t) ^ (k + 1) + 1 := by
      rw [sum_range_succ' _ n, sum_range_succ _ n, qBinom_eq_zero q n (n + 1) (by omega),
        qBinom_zero_right, tri0]
      ring
    have key : ∑ k ∈ range (n + 1), q ^ (tri (k + 1)) * qBinom q (n + 1) (k + 1) * t ^ (k + 1)
        = ∑ k ∈ range (n + 1), q ^ (tri (k + 1)) * qBinom q n (k + 1) * (q * t) ^ (k + 1)
          + t * ∑ k ∈ range (n + 1), q ^ (tri k) * qBinom q n k * (q * t) ^ k := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro k _
      rw [qBinom_succ_succ, tri_succ]; ring
    rw [sum_range_succ' _ (n + 1), key, h3, qBinom_zero_right, tri0]
    ring

lemma qcancel (q : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    ∑ m ∈ range (r + 1), (-1 : ℤ) ^ m * q ^ (tri m) * qBinom q r m = 0 := by
  have h := qbin_thm q r (-1)
  have h0 : ∏ i ∈ range r, (1 + q ^ i * (-1)) = 0 :=
    prod_eq_zero (i := 0) (mem_range.mpr (by omega)) (by simp)
  calc ∑ m ∈ range (r + 1), (-1 : ℤ) ^ m * q ^ (tri m) * qBinom q r m
      = ∑ m ∈ range (r + 1), q ^ (tri m) * qBinom q r m * (-1) ^ m := by
        apply sum_congr rfl; intro m _; ring
    _ = 0 := by rw [← h, h0]

/-! ## Polynomial Gaussian binomials and `q`-factorials -/

noncomputable def qBP : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => X ^ (k + 1) * qBP n (k + 1) + qBP n k

lemma qBP_zero_right (n : ℕ) : qBP n 0 = 1 := by cases n <;> rfl

lemma qBP_succ_succ (n k : ℕ) : qBP (n + 1) (k + 1) = X ^ (k + 1) * qBP n (k + 1) + qBP n k := rfl

lemma qBP_eq_zero : ∀ n k : ℕ, n < k → qBP n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    rw [qBP_succ_succ, qBP_eq_zero n (k + 1) (by omega), qBP_eq_zero n k (by omega)]; ring

lemma qBP_self : ∀ n : ℕ, qBP n n = 1
  | 0 => rfl
  | n + 1 => by rw [qBP_succ_succ, qBP_eq_zero n (n + 1) (by omega), qBP_self n]; ring

lemma qBP_eval (q : ℤ) : ∀ n k : ℕ, (qBP n k).eval q = qBinom q n k
  | n, 0 => by rw [qBP_zero_right, qBinom_zero_right, eval_one]
  | 0, k + 1 => by
    rw [show qBP 0 (k + 1) = 0 from rfl, show qBinom q 0 (k + 1) = 0 from rfl, eval_zero]
  | n + 1, k + 1 => by
    rw [qBP_succ_succ, qBinom_succ_succ, eval_add, eval_mul, eval_pow, eval_X,
      qBP_eval q n (k + 1), qBP_eval q n k]

noncomputable def qint (i : ℕ) : ℤ[X] := ∑ j ∈ range i, X ^ j

noncomputable def qfact (n : ℕ) : ℤ[X] := ∏ i ∈ range n, qint (i + 1)

lemma qint_add (a b : ℕ) : qint (a + b) = qint a + X ^ a * qint b := by
  unfold qint
  rw [sum_range_add, mul_sum]
  congr 1
  apply sum_congr rfl; intro x _; ring

lemma qfact_succ (m : ℕ) : qfact (m + 1) = qfact m * qint (m + 1) := prod_range_succ _ _

lemma qint_ne (i : ℕ) : qint (i + 1) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 1) h
  simp [qint, Polynomial.eval_finset_sum] at this <;> omega

lemma qfact_ne (n : ℕ) : qfact n ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => qint_ne i)

lemma fact_id : ∀ n k : ℕ, k ≤ n → qBP n k * qfact k * qfact (n - k) = qfact n
  | 0, k, h => by
    obtain rfl : k = 0 := by omega
    simp [qBP_zero_right, qfact]
  | n + 1, 0, _ => by simp [qBP_zero_right, qfact]
  | n + 1, k + 1, h => by
    rw [qBP_succ_succ, show n + 1 - (k + 1) = n - k by omega]
    rcases Nat.lt_or_ge k n with hk | hk
    · have IH1 := fact_id n (k + 1) hk
      have IH2 := fact_id n k (by omega)
      have e1 : qfact (n - k) = qfact (n - (k + 1)) * qint (n - k) := by
        have := qfact_succ (n - (k + 1))
        rwa [show n - (k + 1) + 1 = n - k by omega] at this
      have e2 := qfact_succ k
      have e3 := qfact_succ n
      have e4 : qint (n + 1) = qint (k + 1) + X ^ (k + 1) * qint (n - k) := by
        have := qint_add (k + 1) (n - k)
        rwa [show k + 1 + (n - k) = n + 1 by omega] at this
      linear_combination (X ^ (k + 1) * qint (n - k)) * IH1
        + (X ^ (k + 1) * qBP n (k + 1) * qfact (k + 1)) * e1 + qint (k + 1) * IH2
        + (qBP n k * qfact (n - k)) * e2 - e3 - qfact n * e4
    · obtain rfl : k = n := by omega
      rw [qBP_eq_zero k (k + 1) (by omega), qBP_self, Nat.sub_self]
      simp [qfact]

lemma qBP_mul (n m r : ℕ) (h : m + r ≤ n) :
    qBP n m * qBP (n - m) r = qBP n (m + r) * qBP (m + r) m := by
  have F1 := fact_id n m (by omega)
  have F2 := fact_id (n - m) r (by omega)
  have F3 := fact_id n (m + r) h
  have F4 := fact_id (m + r) m (by omega)
  rw [Nat.add_sub_cancel_left] at F4
  rw [show n - (m + r) = n - m - r by omega] at F3
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (qfact_ne m) (qfact_ne r)) (qfact_ne (n - m - r)))
  linear_combination (qBP n m * qfact m) * F2 + F1 - (qBP n (m + r) * qfact (n - m - r)) * F4 - F3

lemma qBP_symm (n k : ℕ) (h : k ≤ n) : qBP n k = qBP n (n - k) := by
  have F1 := fact_id n k h
  have F2 := fact_id n (n - k) (by omega)
  rw [show n - (n - k) = k by omega] at F2
  apply mul_right_cancel₀ (mul_ne_zero (qfact_ne k) (qfact_ne (n - k)))
  linear_combination F1 - F2

lemma qB_mul (q : ℤ) (n m r : ℕ) (h : m + r ≤ n) :
    qBinom q n m * qBinom q (n - m) r = qBinom q n (m + r) * qBinom q (m + r) m := by
  simp only [← qBP_eval q]
  rw [← eval_mul, ← eval_mul, qBP_mul n m r h]

lemma qB_symm (q : ℤ) (n k : ℕ) (h : k ≤ n) : qBinom q n k = qBinom q n (n - k) := by
  simp only [← qBP_eval q]
  rw [qBP_symm n k h]

/-! ## The recurrence for `matAvoidPoly` -/

lemma Psucc (q : ℤ) (k x : ℕ) : matAvoidPoly q (k + 1) x =
    ∑ j ∈ range (x + 1), (-1 : ℤ) ^ j * q ^ (tri x - tri (x - j)) * qBinom q x j *
      matAvoidPoly q k (x - j) := by
  rw [← sumInt_eq]; rfl

lemma term_eq (q : ℤ) (n s m : ℕ) (hs : s ≤ n) (hm : m ≤ s) :
    q ^ (m * (n - 1)) * qBinom q n m *
      ((-1 : ℤ) ^ (s - m) * q ^ (tri (n - m) - tri (n - m - (s - m))) * qBinom q (n - m) (s - m))
    = (-1) ^ s * q ^ (tri n - tri (n - s)) * qBinom q n s *
      ((-1) ^ m * q ^ (tri m) * qBinom q s m) := by
  have h1 : n - m - (s - m) = n - s := by omega
  have h2 : qBinom q n m * qBinom q (n - m) (s - m) = qBinom q n s * qBinom q s m := by
    have := qB_mul q n m (s - m) (by omega)
    rwa [show m + (s - m) = s by omega] at this
  have h3 : (-1 : ℤ) ^ (s - m) = (-1) ^ s * (-1) ^ m := neg_one_pow_sub s m hm
  have E := expo n m (by omega)
  have M1 : tri (n - s) ≤ tri (n - m) := tri_mono _ _ (by omega)
  have M2 : tri (n - s) ≤ tri n := tri_mono _ _ (by omega)
  have h4 : q ^ (m * (n - 1)) * q ^ (tri (n - m) - tri (n - s))
      = q ^ (tri n - tri (n - s)) * q ^ (tri m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h1, h3]
  calc _ = (q ^ (m * (n - 1)) * q ^ (tri (n - m) - tri (n - s))) *
        (qBinom q n m * qBinom q (n - m) (s - m)) * ((-1) ^ s * (-1) ^ m) := by ring
    _ = _ := by rw [h4, h2]; ring

lemma part5 (q : ℤ) (k n : ℕ) :
    sumInt (n + 1) (fun m => q ^ (m * (n - 1)) * qBinom q n m * matAvoidPoly q (k + 1) (n - m))
      = matAvoidPoly q k n := by
  rw [sumInt_eq]
  simp_rw [Psucc]
  have step1 : ∑ m ∈ range (n + 1), q ^ (m * (n - 1)) * qBinom q n m *
      ∑ j ∈ range (n - m + 1), (-1 : ℤ) ^ j * q ^ (tri (n - m) - tri (n - m - j)) *
        qBinom q (n - m) j * matAvoidPoly q k (n - m - j)
      = ∑ m ∈ range (n + 1), ∑ j ∈ range (n + 1 - m),
        (q ^ (m * (n - 1)) * qBinom q n m *
          ((-1 : ℤ) ^ j * q ^ (tri (n - m) - tri (n - m - j)) * qBinom q (n - m) j)) *
          matAvoidPoly q k (n - m - j) := by
    apply sum_congr rfl; intro m hm
    rw [mem_range] at hm
    rw [show n + 1 - m = n - m + 1 by omega, mul_sum]
    apply sum_congr rfl; intro j _; ring
  rw [step1, ← sum_range_diag_flip]
  rw [sum_eq_single 0]
  · simp [qBinom_zero_right]
  · intro s hs hs0
    rw [mem_range] at hs
    have hinner : ∑ m ∈ range (s + 1), q ^ (m * (n - 1)) * qBinom q n m *
        ((-1 : ℤ) ^ (s - m) * q ^ (tri (n - m) - tri (n - m - (s - m))) * qBinom q (n - m) (s - m))
        = 0 := by
      rw [sum_congr rfl (fun m hm => term_eq q n s m (by omega)
        (by rw [mem_range] at hm; omega)), ← mul_sum, qcancel q s (by omega), mul_zero]
    calc _ = ∑ m ∈ range (s + 1), (q ^ (m * (n - 1)) * qBinom q n m *
          ((-1 : ℤ) ^ (s - m) * q ^ (tri (n - m) - tri (n - m - (s - m))) *
            qBinom q (n - m) (s - m))) * matAvoidPoly q k (n - s) := by
          apply sum_congr rfl; intro m hm
          rw [mem_range] at hm
          rw [show n - m - (s - m) = n - s by omega]
      _ = 0 := by rw [← sum_mul, hinner, zero_mul]
  · intro h; simp at h

lemma part6 (q : ℤ) (G : ℕ → ℕ → ℤ) (h0 : ∀ n : ℕ, G 0 n = q ^ (n * n))
    (hrec : ∀ k n : ℕ, sumInt (n + 1) (fun m =>
      q ^ (m * (n - 1)) * qBinom q n m * G (k + 1) (n - m)) = G k n) :
    ∀ k n : ℕ, G k n = matAvoidPoly q k n := by
  intro k
  induction k with
  | zero => intro n; rw [h0]; rfl
  | succ k ih =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      have e1 := hrec k n
      have e2 := part5 q k n
      rw [sumInt_eq, sum_range_succ'] at e1 e2
      have hs : ∑ m ∈ range n, q ^ ((m + 1) * (n - 1)) * qBinom q n (m + 1) * G (k + 1) (n - (m + 1))
          = ∑ m ∈ range n, q ^ ((m + 1) * (n - 1)) * qBinom q n (m + 1) *
            matAvoidPoly q (k + 1) (n - (m + 1)) := by
        apply sum_congr rfl; intro m hm
        rw [mem_range] at hm
        rw [ihn (n - (m + 1)) (by omega)]
      simp only [qBinom_zero_right, zero_mul, pow_zero, one_mul, Nat.sub_zero] at e1 e2
      linarith [ih n]

/-! ## Closed forms -/

lemma P0 (q : ℤ) : ∀ k : ℕ, matAvoidPoly q k 0 = 1
  | 0 => by show q ^ (0 * 0) = 1; simp
  | k + 1 => by rw [Psucc, sum_range_one]; simp [qBinom_zero_right, P0 q k]

lemma P1k (q : ℤ) : ∀ k : ℕ, matAvoidPoly q k 1 = q - (k : ℤ)
  | 0 => by show q ^ (1 * 1) = q - ((0 : ℕ) : ℤ); simp
  | k + 1 => by
    rw [Psucc, sum_range_succ, sum_range_one]
    simp [tri0, tri1, qBinom_zero_right, qBinom_self, P0, P1k q k] <;> push_cast <;> ring

lemma P2k (q : ℤ) : ∀ k : ℕ, 2 * matAvoidPoly q k 2 =
    2 * q ^ 4 - 2 * (k : ℤ) * q ^ 3 + ((k : ℤ) ^ 2 - 3 * (k : ℤ)) * q ^ 2 + ((k : ℤ) ^ 2 + (k : ℤ)) * q
  | 0 => by show 2 * q ^ (2 * 2) = _; simp <;> ring
  | k + 1 => by
    have e : matAvoidPoly q (k + 1) 2 = matAvoidPoly q k 2 - q * (q + 1) * (q - k) + q := by
      rw [Psucc, sum_range_succ, sum_range_succ, sum_range_one]
      simp [tri0, tri1, tri2, qBinom_zero_right, qBinom_self, qB21, P0, P1k] <;> ring
    rw [e]; push_cast
    linear_combination P2k q k

lemma glOrder_eq (q : ℤ) (n : ℕ) : glOrder q n = q ^ (tri n) * ∏ i ∈ range n, (q ^ (i + 1) - 1) := by
  unfold glOrder
  rw [prodInt_eq]
  conv_lhs => rw [← prod_range_reflect]
  have : ∀ j ∈ range n, q ^ n - q ^ (n - 1 - j) = q ^ (n - 1 - j) * (q ^ (j + 1) - 1) := by
    intro j hj
    rw [mem_range] at hj
    rw [mul_sub, ← pow_add, show n - 1 - j + (j + 1) = n by omega, mul_one]
  have hr : ∑ j ∈ range n, (n - 1 - j) = ∑ j ∈ range n, j := sum_range_reflect (fun i => i) n
  rw [prod_congr rfl this, prod_mul_distrib, prod_pow_eq_pow_sum, hr, ← tri_eq_sum]

lemma P1_gl (q : ℤ) (n : ℕ) : matAvoidPoly q 1 n = glOrder q n := by
  rw [glOrder_eq]
  have hP : matAvoidPoly q 1 n = ∑ m ∈ range (n + 1),
      (-1 : ℤ) ^ m * q ^ (tri n - tri (n - m)) * qBinom q n m * q ^ ((n - m) * (n - m)) := by
    rw [← sumInt_eq]; rfl
  have hth := qbin_thm q n (-q)
  have hprod : ∏ i ∈ range n, (1 + q ^ i * (-q)) = (-1) ^ n * ∏ i ∈ range n, (q ^ (i + 1) - 1) := by
    rw [prod_congr rfl (fun i _ => show 1 + q ^ i * (-q) = (-1) * (q ^ (i + 1) - 1) by ring),
      prod_mul_distrib, prod_const, card_range]
  have hm : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  rw [hP, ← sum_range_reflect]
  calc _ = ∑ j ∈ range (n + 1), (-1) ^ n * q ^ (tri n) * (q ^ (tri j) * qBinom q n j * (-q) ^ j) := by
        apply sum_congr rfl; intro j hj
        rw [mem_range] at hj
        rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega,
          ← qB_symm q n j (by omega), neg_one_pow_sub n j (by omega)]
        have e1 : q ^ (tri n - tri j) * q ^ (j * j) = q ^ (tri n) * q ^ (tri j) * q ^ j := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1
          have := sq_tri j; have := tri_mono j n (by omega); omega
        calc _ = (-1) ^ n * (-1) ^ j * (q ^ (tri n - tri j) * q ^ (j * j)) * qBinom q n j := by ring
          _ = _ := by rw [e1, neg_pow]; ring
    _ = (-1) ^ n * q ^ (tri n) * ∏ i ∈ range n, (1 + q ^ i * (-q)) := by rw [← mul_sum, hth]
    _ = _ := by
      rw [hprod]
      linear_combination (q ^ (tri n) * ∏ i ∈ range n, (q ^ (i + 1) - 1)) * hm

lemma P2_eq (q : ℤ) (n : ℕ) : matAvoidPoly q 2 n = sumInt (n + 1) (fun m =>
    (-1 : ℤ) ^ m * q ^ (tri n - tri (n - m)) * qBinom q n m * glOrder q (n - m)) := by
  show sumInt (n + 1) (fun m => (-1 : ℤ) ^ m * q ^ (tri n - tri (n - m)) * qBinom q n m *
    matAvoidPoly q 1 (n - m)) = _
  simp only [P1_gl]

lemma qB_one : ∀ n m : ℕ, qBinom 1 n m = (n.choose m : ℤ)
  | n, 0 => by rw [qBinom_zero_right]; simp
  | 0, m + 1 => by rw [show qBinom 1 0 (m + 1) = 0 from rfl]; simp
  | n + 1, m + 1 => by
    rw [qBinom_succ_succ, qB_one n (m + 1), qB_one n m, Nat.choose_succ_succ']
    push_cast; ring

lemma P_one : ∀ k n : ℕ, matAvoidPoly 1 k n = (1 - (k : ℤ)) ^ n
  | 0, n => by show (1 : ℤ) ^ (n * n) = _; simp
  | k + 1, n => by
    rw [Psucc]
    simp only [one_pow, mul_one, qB_one, P_one k]
    rw [show (1 - ((k + 1 : ℕ) : ℤ)) = (-1) + (1 - (k : ℤ)) by push_cast; ring, add_pow]
    apply sum_congr rfl; intro m _; ring

/-! ## Counting over a concrete finite field -/

lemma foldl_add0 (l : List ℕ) : l.foldl (· + ·) 0 = l.sum := by
  have : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; rw [List.foldl_cons, ih, List.sum_cons]; omega
  rw [this]; simp

lemma countBool_eq' {α : Type} (p : α → Bool) (l : List α) :
    countBool p l = (l.map fun x => if p x = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [countBool, ih, List.map_cons, List.sum_cons]

lemma sum_finList : ∀ (n : ℕ) (f : Fin n → ℕ), ((finList n).map f).sum = ∑ i, f i
  | 0, f => by simp [finList]
  | n + 1, f => by
    rw [finList, List.map_cons, List.sum_cons, List.map_map, sum_finList n (f ∘ Fin.succ),
      Fin.sum_univ_succ]
    rfl

lemma countMat2_nat {q : ℕ} (p : Mat2 q → Bool) : countMat2 p =
    ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q, (if p (a, b, c, d) = true then 1 else 0) := by
  unfold countMat2
  simp only [foldl_add0, countBool_eq', sum_finList]

lemma avoid1 {q : ℕ} (S : List (Fin q)) (hS : NoDup S) :
    ((countAvoid1 S : ℕ) : ℤ) = (q : ℤ) - S.length := by
  unfold countAvoid1
  rw [countBool_eq', sum_finList]
  push_cast
  induction S with
  | nil => simp
  | cons lam S ih =>
    obtain ⟨h1, h2⟩ := hS
    have pt : ∀ a : Fin q, (if (!((lam :: S).any fun l => a == l)) = true then (1 : ℤ) else 0)
        = (if (!(S.any fun l => a == l)) = true then (1 : ℤ) else 0)
          - (if a = lam then (1 : ℤ) else 0) := by
      intro a
      by_cases h : a = lam
      · subst h
        have : (S.any fun l => a == l) = false := by
          rw [List.any_eq_false]; intro y hy hy'
          exact h1 y hy (beq_iff_eq.mp hy')
        simp [this]
      · simp [h]
    rw [sum_congr rfl (fun a _ => pt a), sum_sub_distrib, ih h2, sum_ite_eq']
    simp; ring

section Field

variable {q : ℕ} (F : ConcreteFinField q)

def T (_F : ConcreteFinField q) : Type := Fin q

instance instDecEqT : DecidableEq (T F) := inferInstanceAs (DecidableEq (Fin q))
instance instFintypeT : Fintype (T F) := inferInstanceAs (Fintype (Fin q))
instance instAddT : Add (T F) := ⟨F.add⟩
instance instMulT : Mul (T F) := ⟨F.mul⟩
instance instNegT : Neg (T F) := ⟨F.neg⟩
instance instZeroT : Zero (T F) := ⟨F.zero⟩
instance instOneT : One (T F) := ⟨F.one⟩

instance instCRT : CommRing (T F) :=
  CommRing.ofMinimalAxioms (fun a b c => F.add_assoc a b c)
    (fun a => (F.add_comm F.zero a).trans (F.add_zero a))
    (fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a))
    (fun a b c => F.mul_assoc a b c) (fun a b => F.mul_comm a b)
    (fun a => (F.mul_comm F.one a).trans (F.mul_one a))
    (fun a b c => F.left_distrib a b c)

def tinv (x : T F) : T F := F.inv x

lemma mul_tinv (x : T F) (hx : x ≠ 0) : x * tinv F x = 1 := F.mul_inv x hx

lemma tinv_mul (x : T F) (hx : x ≠ 0) : tinv F x * x = 1 := by
  rw [mul_comm]; exact mul_tinv F x hx

lemma mul_eq_zero' {x y : T F} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    calc y = tinv F x * x * y := by rw [tinv_mul F x hx, one_mul]
      _ = tinv F x * (x * y) := mul_assoc _ _ _
      _ = 0 := by rw [h, mul_zero]

lemma cardT : Fintype.card (T F) = q := by
  show Fintype.card (Fin q) = q
  exact Fintype.card_fin q

lemma row (x t : T F) : (∑ y : T F, if x * y = t then (1 : ℤ) else 0)
    = if x = 0 then (if t = 0 then (q : ℤ) else 0) else 1 := by
  by_cases hx : x = 0
  · rw [if_pos hx]; subst hx
    by_cases ht : t = 0
    · rw [if_pos ht]; subst ht; simp [cardT]
    · rw [if_neg ht]; apply sum_eq_zero; intro y _
      rw [if_neg]; rw [zero_mul]; exact Ne.symm ht
  · rw [if_neg hx]
    have key : ∀ y, x * y = t ↔ y = tinv F x * t := by
      intro y; constructor
      · intro h; rw [← h, ← mul_assoc, tinv_mul F x hx, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_tinv F x hx, one_mul]
    rw [sum_congr rfl (fun y _ => if_congr (key y) rfl rfl), sum_ite_eq']
    simp

lemma rowV (x t : T F) (v : ℤ) : (∑ y : T F, if x * y = t then v else 0)
    = (if x = 0 then (if t = 0 then (q : ℤ) else 0) else 1) * v := by
  rw [← row F x t, sum_mul]
  apply sum_congr rfl; intro y _
  split_ifs <;> simp

lemma rowS (x t lam : T F) : (∑ d : T F, if x * (d - lam) = t then (1 : ℤ) else 0)
    = if x = 0 then (if t = 0 then (q : ℤ) else 0) else 1 := by
  rw [← row F x t]
  exact (Equiv.subRight lam).sum_comp (fun d => if x * d = t then (1 : ℤ) else 0)

lemma sum_ite_pt (z : T F) (u v : ℤ) : (∑ b : T F, if b = z then u else v) = u + (q - 1) * v := by
  have : ∀ b : T F, (if b = z then u else v) = v + (if b = z then u - v else 0) := by
    intro b; split_ifs <;> ring
  rw [sum_congr rfl (fun b _ => this b), sum_add_distrib, sum_ite_eq']
  simp only [sum_const, card_univ, cardT, nsmul_eq_mul, mem_univ, if_true]
  ring

lemma eig_iff' (a b c d lam : T F) :
    isEigenvalue2 F (a, b, c, d) lam = true ↔ (a - lam) * (d - lam) = b * c := by
  have h : isEigenvalue2 F (a, b, c, d) lam = true ↔ (a - lam) * (d - lam) - b * c = 0 := by
    show (ffSub F (F.mul (ffSub F a lam) (ffSub F d lam)) (F.mul b c) == F.zero) = true ↔ _
    rw [beq_iff_eq]
    exact Iff.rfl
  rw [h, sub_eq_zero]

lemma pair_iff {lam mu : T F} (hne : lam ≠ mu) (a b c d : T F) :
    (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu) = true ↔
      (d = lam + mu - a ∧ b * c = (a - lam) * (mu - a)) := by
  rw [Bool.and_eq_true, eig_iff', eig_iff']
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (mu - lam) * (a + d - lam - mu) = 0 := by linear_combination h1 - h2
    have h4 : a + d - lam - mu = 0 := by
      rcases mul_eq_zero' F h3 with h | h
      · exact absurd (sub_eq_zero.mp h) (Ne.symm hne)
      · exact h
    have hd : d = lam + mu - a := by linear_combination h4
    refine ⟨hd, ?_⟩
    rw [← h1, hd]; ring
  · rintro ⟨hd, hbc⟩
    subst hd
    constructor
    · rw [hbc]; ring
    · rw [hbc]; ring

lemma uniq (A : T F × T F × T F × T F) (lam mu nu : T F)
    (h1 : isEigenvalue2 F A lam = true) (h2 : isEigenvalue2 F A mu = true)
    (h3 : isEigenvalue2 F A nu = true) (hm : lam ≠ mu) (hn : lam ≠ nu) : mu = nu := by
  obtain ⟨a, b, c, d⟩ := A
  have e1 := ((pair_iff F hm a b c d).mp (by rw [Bool.and_eq_true]; exact ⟨h1, h2⟩)).1
  have e2 := ((pair_iff F hn a b c d).mp (by rw [Bool.and_eq_true]; exact ⟨h1, h3⟩)).1
  have := e1.symm.trans e2
  linear_combination this

lemma E1 (lam : T F) : (∑ A : T F × T F × T F × T F,
    if isEigenvalue2 F A lam = true then (1 : ℤ) else 0) = (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - q := by
  have hc : ∀ a b : T F, (∑ c : T F, if a - lam = 0 then (if b * c = 0 then (q : ℤ) else 0) else 1)
      = if a = lam then (if b = 0 then (q : ℤ) * q else q) else q := by
    intro a b
    rw [sum_ite_irrel]
    by_cases ha : a = lam
    · rw [if_pos (sub_eq_zero.mpr ha), if_pos ha, rowV F b 0 q]
      by_cases hb : b = 0 <;> simp [hb]
    · rw [if_neg (fun h => ha (sub_eq_zero.mp h)), if_neg ha]
      simp [cardT]
  have hb : ∀ a : T F, (∑ b : T F, if a = lam then (if b = 0 then (q : ℤ) * q else q) else q)
      = if a = lam then (q : ℤ) * q + (q - 1) * q else q * q := by
    intro a
    rw [sum_ite_irrel, sum_ite_pt F 0]
    by_cases h : a = lam
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; simp [cardT]
  calc (∑ A : T F × T F × T F × T F, if isEigenvalue2 F A lam = true then (1 : ℤ) else 0)
      = ∑ a : T F, ∑ b : T F, ∑ c : T F, ∑ d : T F,
          (if isEigenvalue2 F (a, b, c, d) lam = true then (1 : ℤ) else 0) := by
        simp only [Fintype.sum_prod_type] <;> rfl
    _ = ∑ a : T F, ∑ b : T F, ∑ c : T F, ∑ d : T F,
          (if (a - lam) * (d - lam) = b * c then (1 : ℤ) else 0) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_congr rfl fun d _ => if_congr (eig_iff' F a b c d lam) rfl rfl
    _ = ∑ a : T F, ∑ b : T F, ∑ c : T F,
          (if a - lam = 0 then (if b * c = 0 then (q : ℤ) else 0) else 1) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          rowS F (a - lam) (b * c) lam
    _ = ∑ a : T F, ∑ b : T F, (if a = lam then (if b = 0 then (q : ℤ) * q else q) else q) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => hc a b
    _ = ∑ a : T F, (if a = lam then (q : ℤ) * q + (q - 1) * q else q * q) := by
        refine sum_congr rfl fun a _ => hb a
    _ = (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - q := by rw [sum_ite_pt F lam]; ring

lemma sum_and_eq (z : T F) (Q : Prop) [Decidable Q] :
    (∑ d : T F, if d = z ∧ Q then (1 : ℤ) else 0) = if Q then 1 else 0 := by
  rw [sum_eq_single z]
  · simp
  · intro d _ hd; simp [hd]
  · simp

lemma E2 (lam mu : T F) (hne : lam ≠ mu) : (∑ A : T F × T F × T F × T F,
    if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0)
      = (q : ℤ) ^ 2 + q := by
  have ptw : ∀ a : T F, (if (a - lam) * (mu - a) = 0 then (q : ℤ) else 0)
      = (if a = lam then (q : ℤ) else 0) + (if a = mu then (q : ℤ) else 0) := by
    intro a
    by_cases h1 : a = lam
    · subst h1; simp [hne]
    · by_cases h2 : a = mu
      · subst h2; simp [h1]
      · have : (a - lam) * (mu - a) ≠ 0 := by
          intro h
          rcases mul_eq_zero' F h with h | h
          · exact h1 (sub_eq_zero.mp h)
          · exact h2 (sub_eq_zero.mp h).symm
        simp [this, h1, h2]
  calc (∑ A : T F × T F × T F × T F,
        if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0)
      = ∑ a : T F, ∑ b : T F, ∑ c : T F, ∑ d : T F,
          (if (isEigenvalue2 F (a, b, c, d) lam && isEigenvalue2 F (a, b, c, d) mu) = true
            then (1 : ℤ) else 0) := by
        simp only [Fintype.sum_prod_type] <;> rfl
    _ = ∑ a : T F, ∑ b : T F, ∑ c : T F, ∑ d : T F,
          (if d = lam + mu - a ∧ b * c = (a - lam) * (mu - a) then (1 : ℤ) else 0) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_congr rfl fun d _ => if_congr (pair_iff F hne a b c d) rfl rfl
    _ = ∑ a : T F, ∑ b : T F, ∑ c : T F,
          (if b * c = (a - lam) * (mu - a) then (1 : ℤ) else 0) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
          sum_and_eq F (lam + mu - a) _
    _ = ∑ a : T F, ∑ b : T F,
          (if b = 0 then (if (a - lam) * (mu - a) = 0 then (q : ℤ) else 0) else 1) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => row F b _
    _ = ∑ a : T F, ((if (a - lam) * (mu - a) = 0 then (q : ℤ) else 0) + (q - 1) * 1) := by
        refine sum_congr rfl fun a _ => sum_ite_pt F 0 _ _
    _ = ∑ a : T F, ((if a = lam then (q : ℤ) else 0) + (if a = mu then (q : ℤ) else 0)
          + (q - 1) * 1) := by
        refine sum_congr rfl fun a _ => by rw [ptw a]
    _ = (q : ℤ) ^ 2 + q := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
        simp only [sum_const, card_univ, cardT, nsmul_eq_mul, mem_univ, if_true]
        ring

lemma cnt (A : T F × T F × T F × T F) (lam : Fin q) (hl : isEigenvalue2 F A lam = true)
    (S : List (Fin q)) (hS : NoDup S) (hl' : ∀ y ∈ S, lam ≠ y) :
    (S.map fun mu => if isEigenvalue2 F A mu = true then (1 : ℤ) else 0).sum
      = if (S.any fun mu => isEigenvalue2 F A mu) = true then 1 else 0 := by
  induction S with
  | nil => simp
  | cons mu S ih =>
    obtain ⟨h1, h2⟩ := hS
    have ih' := ih h2 (fun y hy => hl' y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.any_cons, ih']
    by_cases hm : isEigenvalue2 F A mu = true
    · have hS' : (S.any fun nu => isEigenvalue2 F A nu) = false := by
        rw [List.any_eq_false]; intro nu hnu hnu'
        exact h1 nu hnu (uniq F A lam mu nu hl hm hnu' (hl' mu (by simp))
          (hl' nu (List.mem_cons_of_mem _ hnu)))
      simp [hm, hS']
    · simp [hm]

lemma pt (A : T F × T F × T F × T F) (lam : Fin q) (S : List (Fin q)) (hS : NoDup S)
    (hl : ∀ y ∈ S, lam ≠ y) :
    (if (!((lam :: S).any fun mu => isEigenvalue2 F A mu)) = true then (1 : ℤ) else 0)
      = (if (!(S.any fun mu => isEigenvalue2 F A mu)) = true then (1 : ℤ) else 0)
        - (if isEigenvalue2 F A lam = true then (1 : ℤ) else 0)
        + (S.map fun mu =>
            if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0).sum := by
  by_cases hl2 : isEigenvalue2 F A lam = true
  · have hmap : (S.map fun mu =>
        if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0)
        = S.map fun mu => if isEigenvalue2 F A mu = true then (1 : ℤ) else 0 := by
      simp [hl2]
    rw [hmap, cnt F A lam hl2 S hS hl]
    rcases Bool.eq_false_or_eq_true (S.any fun mu => isEigenvalue2 F A mu) with h | h <;>
      simp [hl2, h]
  · simp [hl2]

lemma sum_list_swap {α β : Type} [Fintype α] (S : List β) (g : α → β → ℤ) :
    ∑ A, (S.map (g A)).sum = (S.map fun mu => ∑ A, g A mu).sum := by
  induction S with
  | nil => simp
  | cons x xs ih => simp [sum_add_distrib, ih]

lemma list_const {β : Type} (S : List β) (f : β → ℤ) (c : ℤ) (h : ∀ x ∈ S, f x = c) :
    (S.map f).sum = S.length * c := by
  induction S with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons]
    push_cast; ring

lemma sumE2 (lam : Fin q) (S : List (Fin q)) (h : ∀ y ∈ S, lam ≠ y) :
    (∑ A : T F × T F × T F × T F, (S.map fun mu =>
      if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0).sum)
      = S.length * ((q : ℤ) ^ 2 + q) := by
  induction S with
  | nil => simp
  | cons mu S ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [E2 F lam mu (h mu (by simp)), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.length_cons]
    push_cast; ring

lemma avoid2 (S : List (Fin q)) (hS : NoDup S) :
    2 * (∑ A : T F × T F × T F × T F,
      if (!(S.any fun lam => isEigenvalue2 F A lam)) = true then (1 : ℤ) else 0)
      = 2 * (q : ℤ) ^ 4 - 2 * (S.length : ℤ) * q ^ 3 + ((S.length : ℤ) ^ 2 - 3 * S.length) * q ^ 2
        + ((S.length : ℤ) ^ 2 + S.length) * q := by
  induction S with
  | nil => simp [Fintype.card_prod, cardT] <;> ring
  | cons lam S ih =>
    obtain ⟨h1, h2⟩ := hS
    have ih' := ih h2
    rw [sum_congr rfl (fun A _ => pt F A lam S h2 h1), sum_add_distrib, sum_sub_distrib,
      sumE2 F lam S h1, E1 F lam, List.length_cons]
    push_cast
    linear_combination ih'

lemma countMat2_T (p : Mat2 q → Bool) : ((countMat2 p : ℕ) : ℤ) =
    ∑ A : T F × T F × T F × T F, (if p A = true then (1 : ℤ) else 0) := by
  rw [countMat2_nat]
  push_cast
  simp only [Fintype.sum_prod_type]
  rfl

end Field

def cff2 : ConcreteFinField 2 where
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv := by decide

def cff3 : ConcreteFinField 3 where
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  zero_ne_one := by decide
  add_comm := by decide
  add_assoc := by decide
  add_zero := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv := by decide

end OMA.P_mo_490916

open OMA.P_mo_490916 in
theorem OMA.solution : type_of% @OMA.S_mo_490916.main := by
  simp only [Int.ofNat_eq_coe]
  refine ⟨⟨⟨cff2⟩, ⟨cff3⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q F S hS
    refine ⟨?_, ?_⟩
    · rw [avoid1 S hS, P1k]
    · have h1 := avoid2 F S hS
      have h2 := P2k (q : ℤ) S.length
      have h3 : ((countAvoid2 F S : ℕ) : ℤ) = ∑ A : T F × T F × T F × T F,
          (if (!(S.any fun lam => isEigenvalue2 F A lam)) = true then (1 : ℤ) else 0) :=
        countMat2_T F _
      rw [h3]
      linarith
  · intro q F lam mu
    refine ⟨?_, fun h => ?_⟩
    · have h3 : ((countEig2 F lam : ℕ) : ℤ) = ∑ A : T F × T F × T F × T F,
          (if isEigenvalue2 F A lam = true then (1 : ℤ) else 0) := countMat2_T F _
      rw [h3]; exact E1 F lam
    · have h3 : ((countEigPair2 F lam mu : ℕ) : ℤ) = ∑ A : T F × T F × T F × T F,
          (if (isEigenvalue2 F A lam && isEigenvalue2 F A mu) = true then (1 : ℤ) else 0) :=
        countMat2_T F _
      rw [h3]; exact E2 F lam mu h
  · intro q r hr; rw [sumInt_eq]; exact qcancel q r hr
  · exact part5
  · exact part6
  · intro q n; exact ⟨P1_gl q n, P2_eq q n⟩
  · intro q k; exact ⟨P1k q k, P2k q k⟩
  · intro q
    refine ⟨by rw [P1k]; norm_num, ?_⟩
    have := P2k q 2
    push_cast at this
    linarith
  · intro k n
    refine ⟨P_one k n, fun hn => ?_, ?_⟩
    · rw [P_one]; simp [show n ≠ 0 by omega]
    · rw [P_one]; norm_num
