import OMAReductions.R_oeis_a372529_R1
import Mathlib

-- Step oeis-a372529.R1.H1: the solution of A(x)A(x^2) = A(x^3+x^4) has radius of convergence
-- at least the positive root r of r^3+r^2=1. A(x) = x * prod over words w in {phi, square} of
-- (1+w(x))^(+-1), truncated; coefficient bound by a majorant with nonnegative coefficients.

open Polynomial Finset OMA.S_oeis_a372529

namespace A372

noncomputable def φp : ℤ[X] := X ^ 3 + X ^ 4

noncomputable def J (N : ℕ) (f : Bool) (p : ℤ[X]) : ℤ[X] :=
  if f then 1 + p else ∑ k ∈ range N, (-p) ^ k

noncomputable def T (N : ℕ) : ℕ → Bool → ℤ[X] → ℤ[X]
  | 0, f, q => J N f q
  | K + 1, f, q => J N f q * T N K f (φp.comp q) * T N K (!f) (q ^ 2)

lemma φp_comp (q : ℤ[X]) : φp.comp q = q ^ 3 + q ^ 4 := by
  simp [φp]

lemma J_comp (N : ℕ) (f : Bool) (p q : ℤ[X]) : (J N f p).comp q = J N f (p.comp q) := by
  unfold J
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Polynomial.coe_compRingHom_apply, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_pow, map_neg, Polynomial.coe_compRingHom_apply]
  · simp

lemma T_comp (N K : ℕ) : ∀ (f : Bool) (q : ℤ[X]), T N K f q = (T N K f X).comp q := by
  induction K with
  | zero =>
    intro f q
    simp only [T]
    rw [J_comp, X_comp]
  | succ K ih =>
    intro f q
    simp only [T]
    rw [mul_comp, mul_comp, J_comp, X_comp, comp_X]
    congr 1
    · congr 1
      rw [ih f φp, comp_assoc, ← ih f]
    · rw [ih (!f) (X ^ 2), comp_assoc, ← ih (!f)]
      simp

lemma dvd_φp_comp {v : ℕ} {q : ℤ[X]} (h : X ^ v ∣ q) : X ^ (3 * v) ∣ φp.comp q := by
  rw [φp_comp]
  have h3 : X ^ (3 * v) ∣ q ^ 3 := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h 3
  have h4 : X ^ (3 * v) ∣ q ^ 4 := by
    have : X ^ (3 * v) ∣ q ^ 3 * q := dvd_mul_of_dvd_left h3 q
    simpa [pow_succ] using this
  exact dvd_add h3 h4

lemma dvd_sq {v : ℕ} {q : ℤ[X]} (h : X ^ v ∣ q) : X ^ (2 * v) ∣ q ^ 2 := by
  rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd h 2

lemma J_pair (N : ℕ) (p : ℤ[X]) : J N false p * J N true p = 1 - (-p) ^ N := by
  unfold J
  simp only [Bool.false_eq_true, ↓reduceIte]
  have := geom_sum_mul (-p) N
  linear_combination (-1 : ℤ[X]) * this

lemma dvd_one_mul {M a b : ℤ[X]} (ha : M ∣ a - 1) (hb : M ∣ b - 1) : M ∣ a * b - 1 := by
  have : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left ha b) hb

lemma pair (N K : ℕ) : ∀ q : ℤ[X], X ∣ q → X ^ N ∣ T N K false q * T N K true q - 1 := by
  induction K with
  | zero =>
    intro q hq
    simp only [T]
    rw [J_pair]
    have : X ^ N ∣ (-q) ^ N := by
      rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq N) _
    have e : 1 - (-q) ^ N - 1 = -((-q) ^ N) := by ring
    rw [e]
    exact (dvd_neg).2 this
  | succ K ih =>
    intro q hq
    simp only [T, Bool.not_false, Bool.not_true]
    have h1 : X ^ N ∣ J N false q * J N true q - 1 := by
      rw [J_pair]
      have : X ^ N ∣ (-q) ^ N := by
        rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq N) _
      have e : 1 - (-q) ^ N - 1 = -((-q) ^ N) := by ring
      rw [e]
      exact (dvd_neg).2 this
    have hφ : X ∣ φp.comp q := by
      have := dvd_φp_comp (v := 1) (by simpa using hq); simpa using (dvd_trans (dvd_pow_self X (by norm_num)) this)
    have hs : X ∣ q ^ 2 := dvd_pow hq (by norm_num)
    have h2 := ih (φp.comp q) hφ
    have h3 := ih (q ^ 2) hs
    have e : J N false q * T N K false (φp.comp q) * T N K true (q ^ 2) *
        (J N true q * T N K true (φp.comp q) * T N K false (q ^ 2)) - 1 =
        (J N false q * J N true q) * (T N K false (φp.comp q) * T N K true (φp.comp q)) *
          (T N K false (q ^ 2) * T N K true (q ^ 2)) - 1 := by ring
    rw [e]
    exact dvd_one_mul (dvd_one_mul h1 h2) h3

lemma C1 (N K : ℕ) : X ^ N ∣ T N (K + 1) true X * T N K true (X ^ 2) - (1 + X) * T N K true φp := by
  simp only [T, Bool.not_true]
  rw [comp_X]
  have hp := pair N K (X ^ 2) (dvd_pow_self X (by norm_num))
  unfold J
  simp only [↓reduceIte]
  have e : (1 + X) * T N K true φp * T N K false (X ^ 2) * T N K true (X ^ 2) -
      (1 + X) * T N K true φp = (1 + X) * T N K true φp *
        (T N K false (X ^ 2) * T N K true (X ^ 2) - 1) := by ring
  rw [e]
  exact dvd_mul_of_dvd_right hp _

lemma J_sub_one (N : ℕ) (hN : 1 ≤ N) (f : Bool) (p : ℤ[X]) : p ∣ J N f p - 1 := by
  unfold J
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    apply Finset.dvd_sum
    intro k _
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (by simp) _
  · simp

lemma C2 (N : ℕ) (hN : 1 ≤ N) (K : ℕ) : ∀ (f : Bool) (q : ℤ[X]) (v : ℕ), X ^ v ∣ q →
    X ^ (v * (K + 2)) ∣ T N (K + 1) f q - T N K f q := by
  induction K with
  | zero =>
    intro f q v hq
    simp only [T]
    have h1 : X ^ (2 * v) ∣ J N f (φp.comp q) - 1 :=
      dvd_trans (pow_dvd_pow X (by omega)) (dvd_trans (dvd_φp_comp hq) (J_sub_one N hN f _))
    have h2 : X ^ (2 * v) ∣ J N (!f) (q ^ 2) - 1 :=
      dvd_trans (dvd_sq hq) (J_sub_one N hN _ _)
    have e : J N f q * J N f (φp.comp q) * J N (!f) (q ^ 2) - J N f q =
        J N f q * ((J N f (φp.comp q) - 1) * J N (!f) (q ^ 2) + (J N (!f) (q ^ 2) - 1)) := by ring
    rw [e, show v * (0 + 2) = 2 * v by ring]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h1 _) h2) _
  | succ K ih =>
    intro f q v hq
    have h1 := ih f (φp.comp q) (3 * v) (dvd_φp_comp hq)
    have h2 := ih (!f) (q ^ 2) (2 * v) (dvd_sq hq)
    have e : T N (K + 1 + 1) f q - T N (K + 1) f q =
        J N f q * ((T N (K + 1) f (φp.comp q) - T N K f (φp.comp q)) * T N (K + 1) (!f) (q ^ 2) +
          T N K f (φp.comp q) * (T N (K + 1) (!f) (q ^ 2) - T N K (!f) (q ^ 2))) := by
      simp only [T]
      ring
    rw [e]
    apply dvd_mul_of_dvd_right
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow X (by nlinarith)) h1) _
    · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow X (by nlinarith)) h2) _

lemma J_N (N N' : ℕ) (hNN : N ≤ N') (f : Bool) (p : ℤ[X]) (hp : X ∣ p) :
    X ^ N ∣ J N f p - J N' f p := by
  unfold J
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← Finset.sum_range_add_sum_Ico _ hNN]
    have : X ^ N ∣ ∑ k ∈ Ico N N', (-p) ^ k := by
      apply Finset.dvd_sum
      intro k hk
      have hk' : N ≤ k := (Finset.mem_Ico.1 hk).1
      have : X ^ k ∣ (-p) ^ k := by
        rw [neg_pow]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp k) _
      exact dvd_trans (pow_dvd_pow X hk') this
    have e : ∑ k ∈ range N, (-p) ^ k - (∑ k ∈ range N, (-p) ^ k + ∑ k ∈ Ico N N', (-p) ^ k) =
      -(∑ k ∈ Ico N N', (-p) ^ k) := by ring
    rw [e]
    exact (dvd_neg).2 this
  · simp

lemma dvd_sub_mul {M a b a' b' : ℤ[X]} (ha : M ∣ a - a') (hb : M ∣ b - b') : M ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

lemma C3 (N N' : ℕ) (hNN : N ≤ N') (K : ℕ) : ∀ (f : Bool) (q : ℤ[X]), X ∣ q →
    X ^ N ∣ T N K f q - T N' K f q := by
  induction K with
  | zero =>
    intro f q hq
    simp only [T]
    exact J_N N N' hNN f q hq
  | succ K ih =>
    intro f q hq
    simp only [T]
    have hφ : X ∣ φp.comp q := by
      have := dvd_φp_comp (v := 1) (by simpa using hq)
      exact dvd_trans (dvd_pow_self X (by norm_num)) this
    have hs : X ∣ q ^ 2 := dvd_pow hq (by norm_num)
    exact dvd_sub_mul (dvd_sub_mul (J_N N N' hNN f q hq) (ih f _ hφ)) (ih (!f) _ hs)


noncomputable def P (M : ℕ) : ℤ[X] := X * T M M true X

lemma T_stab (M d : ℕ) (hM : 1 ≤ M) : X ^ (M + 2) ∣ T M (M + d) true X - T M M true X := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := C2 M hM (M + d) true X 1 (by simp)
    have h' : X ^ (M + 2) ∣ T M (M + d + 1) true X - T M (M + d) true X :=
      dvd_trans (pow_dvd_pow X (show M + 2 ≤ 1 * (M + d + 2) by omega)) h
    have e : T M (M + (d + 1)) true X - T M M true X =
        (T M (M + d + 1) true X - T M (M + d) true X) + (T M (M + d) true X - T M M true X) := by
      rw [show M + (d + 1) = M + d + 1 by ring]; ring
    rw [e]
    exact dvd_add h' ih

lemma P_stab (n M L : ℕ) (hn : n < M) (hML : M ≤ L) : (P L).coeff n = (P M).coeff n := by
  have h1 : X ^ M ∣ T M L true X - T L L true X := C3 M L hML L true X dvd_rfl
  have h2 : X ^ (M + 2) ∣ T M L true X - T M M true X := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hML
    exact T_stab M d (by omega)
  have h3 : X ^ M ∣ T L L true X - T M M true X := by
    have e : T L L true X - T M M true X =
        -(T M L true X - T L L true X) + (T M L true X - T M M true X) := by ring
    rw [e]
    exact dvd_add ((dvd_neg).2 h1) (dvd_trans (pow_dvd_pow X (by omega)) h2)
  have h4 : X ^ (M + 1) ∣ P L - P M := by
    unfold P
    rw [← mul_sub, pow_succ, mul_comm (X ^ M) X]
    exact mul_dvd_mul_left X h3
  rw [X_pow_dvd_iff] at h4
  have := h4 n (by omega)
  rw [coeff_sub, sub_eq_zero] at this
  exact this

lemma F1 (Q : ℤ[X]) (m : ℕ) : (Q * Q.comp (X ^ 2)).coeff m =
    ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m), Q.coeff (m - 2 * j) * Q.coeff j := by
  rw [show Q.comp (X ^ 2) = expand ℤ 2 Q from rfl, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * (expand ℤ 2 Q).coeff j)]
  simp_rw [coeff_expand (by norm_num : 0 < 2), mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun k => (m - k) / 2) (fun j => m - 2 * j)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at hk ⊢
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at hk
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at hj
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have : m - 2 * ((m - k) / 2) = k := by omega
    rw [this]

lemma F2 (Q : ℤ[X]) (m : ℕ) : (Q.comp φp).coeff m =
    ∑ k ∈ (range (m + 1)).filter (fun k => 3 * k ≤ m), Q.coeff k * (Nat.choose k (m - 3 * k) : ℤ) := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [← coe_compRingHom_apply, map_sum, finsetSum_coeff]
  simp_rw [coe_compRingHom_apply, mul_comp, C_comp, X_pow_comp, coeff_C_mul]
  have hφk : ∀ k, (φp ^ k).coeff m = if 3 * k ≤ m then (Nat.choose k (m - 3 * k) : ℤ) else 0 := by
    intro k
    rw [show φp ^ k = X ^ (3 * k) * (1 + X) ^ k by
      unfold φp
      rw [show (X : ℤ[X]) ^ 3 + X ^ 4 = X ^ 3 * (1 + X) by ring, mul_pow, ← pow_mul]]
    rw [coeff_X_pow_mul']
    split_ifs
    · rw [coeff_one_add_X_pow]
    · rfl
  simp_rw [hφk, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  set D := Q.natDegree
  have hU1 : (range (D + 1)).filter (fun k => 3 * k ≤ m) ⊆
      (range (D + m + 2)).filter (fun k => 3 * k ≤ m) := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  have hU2 : (range (m + 1)).filter (fun k => 3 * k ≤ m) ⊆
      (range (D + m + 2)).filter (fun k => 3 * k ≤ m) := by
    intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  rw [Finset.sum_subset hU1, Finset.sum_subset hU2]
  · intro k hk hk'
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    omega
  · intro k hk hk'
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    have : Q.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [this, zero_mul]

lemma func (L : ℕ) (hL : 1 ≤ L) : X ^ L ∣ P L * (P L).comp (X ^ 2) - (P L).comp φp := by
  have hc2 : (P L).comp (X ^ 2) = X ^ 2 * T L L true (X ^ 2) := by
    unfold P; rw [mul_comp, X_comp, ← T_comp]
  have hcφ : (P L).comp φp = φp * T L L true φp := by
    unfold P; rw [mul_comp, X_comp, ← T_comp]
  have h1 := C1 L L
  have h2 := C2 L hL L true X 1 (by simp)
  rw [hc2, hcφ]
  unfold P
  have e : X * T L L true X * (X ^ 2 * T L L true (X ^ 2)) - φp * T L L true φp =
      X ^ 3 * ((T L (L + 1) true X * T L L true (X ^ 2) - (1 + X) * T L L true φp) -
        (T L (L + 1) true X - T L L true X) * T L L true (X ^ 2)) := by
    unfold φp; ring
  rw [e]
  apply dvd_mul_of_dvd_right
  exact dvd_sub h1 (dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow X (show L ≤ 1 * (L + 2) by omega)) h2) _)

noncomputable def b (n : ℕ) : ℤ := (P (n + 1)).coeff n

lemma b_eq (n L : ℕ) (h : n < L) : b n = (P L).coeff n :=
  (P_stab n (n + 1) L (by omega) (by omega)).symm

lemma b_sat : SatisfiesEq b := by
  intro m
  have hf := func (m + 3) (by omega)
  rw [X_pow_dvd_iff] at hf
  have hm := hf m (by omega)
  rw [coeff_sub, sub_eq_zero, F1, F2] at hm
  have h1 : ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m), b (m - 2 * j) * b j =
      ∑ j ∈ (range (m + 1)).filter (fun j => 2 * j ≤ m),
        (P (m + 3)).coeff (m - 2 * j) * (P (m + 3)).coeff j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [b_eq _ (m + 3) (by omega), b_eq j (m + 3) (by omega)]
  have h2 : ∑ k ∈ (range (m + 1)).filter (fun k => 3 * k ≤ m), b k * (Nat.choose k (m - 3 * k) : ℤ) =
      ∑ k ∈ (range (m + 1)).filter (fun k => 3 * k ≤ m),
        (P (m + 3)).coeff k * (Nat.choose k (m - 3 * k) : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [b_eq k (m + 3) (by omega)]
  rw [h1, h2]
  exact hm

lemma eval0_J (N : ℕ) (hN : 1 ≤ N) (f : Bool) (q : ℤ[X]) (hq : q.eval 0 = 0) :
    (J N f q).eval 0 = 1 := by
  unfold J
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_finsetSum, eval_pow, eval_neg, hq, neg_zero]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp
  · simp [hq]

lemma eval0_T (N : ℕ) (hN : 1 ≤ N) (K : ℕ) : ∀ (f : Bool) (q : ℤ[X]), q.eval 0 = 0 →
    (T N K f q).eval 0 = 1 := by
  induction K with
  | zero => intro f q hq; simp only [T]; exact eval0_J N hN f q hq
  | succ K ih =>
    intro f q hq
    simp only [T, eval_mul]
    rw [eval0_J N hN f q hq, ih f _ (by rw [eval_comp, hq]; simp [φp]),
      ih (!f) _ (by rw [eval_pow, hq]; simp)]
    simp

lemma b0 : b 0 = 0 := by
  unfold b P; simp

lemma b1 : b 1 = 1 := by
  unfold b P
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero]
  exact eval0_T 2 (by norm_num) 2 true X (by simp)


noncomputable def Jt (N : ℕ) (f : Bool) (p : ℤ[X]) : ℤ[X] :=
  if f then 1 + p else ∑ k ∈ range N, p ^ k

noncomputable def Tt (N : ℕ) : ℕ → Bool → ℤ[X] → ℤ[X]
  | 0, f, q => Jt N f q
  | K + 1, f, q => Jt N f q * Tt N K f (φp.comp q) * Tt N K (!f) (q ^ 2)

def NN (p : ℤ[X]) : Prop := ∀ n, 0 ≤ p.coeff n

def Dom (p P : ℤ[X]) : Prop := ∀ n, |p.coeff n| ≤ P.coeff n

lemma NN_mul {p q : ℤ[X]} (hp : NN p) (hq : NN q) : NN (p * q) := fun n => by
  rw [coeff_mul]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hp _) (hq _))

lemma NN_add {p q : ℤ[X]} (hp : NN p) (hq : NN q) : NN (p + q) := fun n => by
  rw [coeff_add]; exact add_nonneg (hp n) (hq n)

lemma NN_one : NN (1 : ℤ[X]) := fun n => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma NN_X : NN (X : ℤ[X]) := fun n => by
  rw [coeff_X]; split_ifs <;> norm_num

lemma NN_pow {p : ℤ[X]} (hp : NN p) (k : ℕ) : NN (p ^ k) := by
  induction k with
  | zero => simpa using NN_one
  | succ k ih => rw [pow_succ]; exact NN_mul ih hp

lemma NN_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, NN (f i)) : NN (∑ i ∈ s, f i) :=
  fun n => by rw [finsetSum_coeff]; exact Finset.sum_nonneg (fun i hi => h i hi n)

lemma Dom_mul {p q P Q : ℤ[X]} (h1 : Dom p P) (h2 : Dom q Q) : Dom (p * q) (P * Q) := fun n => by
  rw [coeff_mul, coeff_mul]
  calc |∑ x ∈ antidiagonal n, p.coeff x.1 * q.coeff x.2|
      ≤ ∑ x ∈ antidiagonal n, |p.coeff x.1 * q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ antidiagonal n, P.coeff x.1 * Q.coeff x.2 := Finset.sum_le_sum (fun x _ => by
        rw [abs_mul]
        exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) (le_trans (abs_nonneg _) (h1 _)))

lemma Dom_add {p q P Q : ℤ[X]} (h1 : Dom p P) (h2 : Dom q Q) : Dom (p + q) (P + Q) := fun n => by
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (h1 n) (h2 n))

lemma Dom_one : Dom (1 : ℤ[X]) 1 := fun n => by
  rw [coeff_one]; split_ifs <;> norm_num

lemma Dom_self {p : ℤ[X]} (h : NN p) : Dom p p := fun n => by rw [abs_of_nonneg (h n)]

lemma Dom_pow {p P : ℤ[X]} (h : Dom p P) (k : ℕ) : Dom (p ^ k) (P ^ k) := by
  induction k with
  | zero => simpa using Dom_one
  | succ k ih => rw [pow_succ, pow_succ]; exact Dom_mul ih h

lemma Dom_neg {p P : ℤ[X]} (h : Dom p P) : Dom (-p) P := fun n => by
  rw [coeff_neg, abs_neg]; exact h n

lemma Dom_sum {ι : Type*} (s : Finset ι) (f F : ι → ℤ[X]) (h : ∀ i ∈ s, Dom (f i) (F i)) :
    Dom (∑ i ∈ s, f i) (∑ i ∈ s, F i) := fun n => by
  rw [finsetSum_coeff, finsetSum_coeff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => h i hi n))

lemma NN_Jt (N : ℕ) (f : Bool) {q : ℤ[X]} (hq : NN q) : NN (Jt N f q) := by
  unfold Jt
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact NN_sum _ _ (fun k _ => NN_pow hq k)
  · simp only [↓reduceIte]
    exact NN_add NN_one hq

lemma Dom_J (N : ℕ) (f : Bool) {q : ℤ[X]} (hq : NN q) : Dom (J N f q) (Jt N f q) := by
  unfold J Jt
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Dom_sum _ _ _ (fun k _ => Dom_pow (Dom_neg (Dom_self hq)) k)
  · simp only [↓reduceIte]
    exact Dom_add Dom_one (Dom_self hq)

lemma NN_φcomp {q : ℤ[X]} (hq : NN q) : NN (φp.comp q) := by
  rw [φp_comp]; exact NN_add (NN_pow hq 3) (NN_pow hq 4)

lemma Dom_T (N K : ℕ) : ∀ (f : Bool) (q : ℤ[X]), NN q →
    Dom (T N K f q) (Tt N K f q) ∧ NN (Tt N K f q) := by
  induction K with
  | zero =>
    intro f q hq
    simp only [T, Tt]
    exact ⟨Dom_J N f hq, NN_Jt N f hq⟩
  | succ K ih =>
    intro f q hq
    simp only [T, Tt]
    obtain ⟨a1, a2⟩ := ih f (φp.comp q) (NN_φcomp hq)
    obtain ⟨b1, b2⟩ := ih (!f) (q ^ 2) (NN_pow hq 2)
    exact ⟨Dom_mul (Dom_mul (Dom_J N f hq) a1) b1, NN_mul (NN_mul (NN_Jt N f hq) a2) b2⟩

lemma coeff_le_eval (Q : ℤ[X]) (hQ : NN Q) (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    (Q.coeff n : ℝ) * ρ ^ n ≤ aeval ρ Q := by
  rw [aeval_eq_sum_range]
  simp_rw [zsmul_eq_mul]
  have hnn : ∀ i ∈ range (Q.natDegree + 1), (0 : ℝ) ≤ (Q.coeff i : ℝ) * ρ ^ i :=
    fun i _ => mul_nonneg (by exact_mod_cast hQ i) (pow_nonneg hρ i)
  by_cases hn : n ≤ Q.natDegree
  · exact Finset.single_le_sum hnn (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [Int.cast_zero, zero_mul]
    exact Finset.sum_nonneg hnn

noncomputable def Sf : ℕ → ℝ → ℝ
  | 0, x => x
  | K + 1, x => x + Sf K (x ^ 3 + x ^ 4) + Sf K (x ^ 2)

lemma Jt_eval (N : ℕ) (f : Bool) (q : ℤ[X]) (ρ : ℝ) (hρ1 : ρ < 1)
    (hx0 : 0 ≤ aeval ρ q) (hxρ : aeval ρ q ≤ ρ) :
    0 ≤ aeval ρ (Jt N f q) ∧ aeval ρ (Jt N f q) ≤ Real.exp (aeval ρ q / (1 - ρ)) := by
  set x := aeval ρ q with hx
  have hx1 : x < 1 := lt_of_le_of_lt hxρ hρ1
  have hy : 1 + x / (1 - x) ≤ Real.exp (x / (1 - ρ)) := by
    have h1 : x / (1 - x) ≤ x / (1 - ρ) :=
      div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
    have h2 := Real.add_one_le_exp (x / (1 - x))
    have h3 := Real.exp_le_exp.2 h1
    linarith
  unfold Jt
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte, map_sum, map_pow]
    rw [← hx]
    have hg := geom_sum_mul x N
    have hs0 : 0 ≤ ∑ i ∈ range N, x ^ i := Finset.sum_nonneg (fun i _ => pow_nonneg hx0 i)
    refine ⟨hs0, ?_⟩
    have hle : ∑ i ∈ range N, x ^ i ≤ 1 + x / (1 - x) := by
      have hne : (1 - x) ≠ 0 := by linarith
      have e : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
      rw [e, le_div_iff₀ (by linarith)]
      have : (∑ i ∈ range N, x ^ i) * (1 - x) = 1 - x ^ N := by linarith
      rw [this]
      have := pow_nonneg hx0 N
      linarith
    linarith
  · simp only [↓reduceIte, map_add, map_one]
    rw [← hx]
    refine ⟨by linarith, ?_⟩
    have : x ≤ x / (1 - x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith

lemma eval_Tt (N : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hρ2 : ρ ^ 2 + ρ ^ 3 ≤ 1) (K : ℕ) :
    ∀ (f : Bool) (q : ℤ[X]), 0 ≤ aeval ρ q → aeval ρ q ≤ ρ →
      0 ≤ aeval ρ (Tt N K f q) ∧ aeval ρ (Tt N K f q) ≤ Real.exp (Sf K (aeval ρ q) / (1 - ρ)) := by
  induction K with
  | zero =>
    intro f q h0 h1
    simp only [Tt, Sf]
    exact Jt_eval N f q ρ hρ1 h0 h1
  | succ K ih =>
    intro f q h0 h1
    set x := aeval ρ q with hx
    have hφ : aeval ρ (φp.comp q) = x ^ 3 + x ^ 4 := by
      rw [aeval_comp, φp]; simp [hx]
    have hsq : aeval ρ (q ^ 2) = x ^ 2 := by simp [hx]
    have hx1 : x ≤ 1 := by linarith
    have a0 : 0 ≤ x ^ 3 + x ^ 4 := by positivity
    have a1 : x ^ 3 + x ^ 4 ≤ ρ := by
      have : x ^ 2 + x ^ 3 ≤ 1 := by
        have := pow_le_pow_left₀ h0 h1 2
        have := pow_le_pow_left₀ h0 h1 3
        linarith
      nlinarith
    have b0 : 0 ≤ x ^ 2 := by positivity
    have b1 : x ^ 2 ≤ ρ := by nlinarith
    obtain ⟨c0, c1⟩ := Jt_eval N f q ρ hρ1 h0 h1
    obtain ⟨d0, d1⟩ := ih f (φp.comp q) (by rw [hφ]; exact a0) (by rw [hφ]; exact a1)
    obtain ⟨e0, e1⟩ := ih (!f) (q ^ 2) (by rw [hsq]; exact b0) (by rw [hsq]; exact b1)
    rw [hφ] at d1
    rw [hsq] at e1
    simp only [Tt, map_mul, Sf]
    refine ⟨by positivity, ?_⟩
    rw [← hx] at c1
    calc aeval ρ (Jt N f q) * aeval ρ (Tt N K f (φp.comp q)) * aeval ρ (Tt N K (!f) (q ^ 2))
        ≤ Real.exp (x / (1 - ρ)) * Real.exp (Sf K (x ^ 3 + x ^ 4) / (1 - ρ)) *
            Real.exp (Sf K (x ^ 2) / (1 - ρ)) := by
          apply mul_le_mul (mul_le_mul c1 d1 d0 (by positivity)) e1 e0 (by positivity)
      _ = Real.exp ((x + Sf K (x ^ 3 + x ^ 4) + Sf K (x ^ 2)) / (1 - ρ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring

lemma Sf_small (K : ℕ) : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 → Sf K x ≤ 2 * x := by
  induction K with
  | zero => intro x h0 _; simp only [Sf]; linarith
  | succ K ih =>
    intro x h0 h1
    simp only [Sf]
    have hx2 : x ^ 2 ≤ x / 4 := by nlinarith
    have hx3 : x ^ 3 ≤ x / 16 := by nlinarith
    have hx4 : x ^ 4 ≤ x / 64 := by nlinarith
    have a := ih (x ^ 3 + x ^ 4) (by positivity) (by linarith)
    have b := ih (x ^ 2) (by positivity) (by linarith)
    linarith

noncomputable def Cb (ρ : ℝ) : ℕ → ℝ
  | 0 => 1 / 2
  | j + 1 => ρ + 2 * Cb ρ j

lemma Cb_nonneg (ρ : ℝ) (hρ : 0 ≤ ρ) (j : ℕ) : 0 ≤ Cb ρ j := by
  induction j with
  | zero => simp only [Cb]; norm_num
  | succ j ih => simp only [Cb]; positivity

lemma Sf_level (ρ l : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hl : ρ ^ 2 + ρ ^ 3 ≤ l) (hlρ : ρ ≤ l) (hl1 : l ≤ 1)
    (j : ℕ) : ∀ (K : ℕ) (x : ℝ), 0 ≤ x → x ≤ ρ → x * l ^ j ≤ 1 / 4 → Sf K x ≤ Cb ρ j := by
  induction j with
  | zero =>
    intro K x h0 h1 h2
    simp only [pow_zero, mul_one] at h2
    have := Sf_small K x h0 h2
    simp only [Cb]
    linarith
  | succ j ih =>
    intro K x h0 h1 h2
    have hC := Cb_nonneg ρ hρ0 j
    cases K with
    | zero => simp only [Sf, Cb]; linarith
    | succ K =>
      simp only [Sf, Cb]
      have hl0 : 0 ≤ l := le_trans hρ0 hlρ
      have p1 : x ^ 3 + x ^ 4 ≤ l * x := by
        have : x ^ 2 + x ^ 3 ≤ l := by
          have := pow_le_pow_left₀ h0 h1 2
          have := pow_le_pow_left₀ h0 h1 3
          linarith
        nlinarith
      have p2 : x ^ 2 ≤ l * x := by nlinarith
      have hlj : 0 ≤ l ^ j := pow_nonneg hl0 j
      have q1 : (x ^ 3 + x ^ 4) * l ^ j ≤ 1 / 4 := by
        calc (x ^ 3 + x ^ 4) * l ^ j ≤ l * x * l ^ j := mul_le_mul_of_nonneg_right p1 hlj
          _ = x * l ^ (j + 1) := by ring
          _ ≤ 1 / 4 := h2
      have q2 : x ^ 2 * l ^ j ≤ 1 / 4 := by
        calc x ^ 2 * l ^ j ≤ l * x * l ^ j := mul_le_mul_of_nonneg_right p2 hlj
          _ = x * l ^ (j + 1) := by ring
          _ ≤ 1 / 4 := h2
      have lx : l * x ≤ x := by nlinarith
      have r1 : x ^ 3 + x ^ 4 ≤ ρ := by linarith
      have r2 : x ^ 2 ≤ ρ := by linarith
      have a := ih K (x ^ 3 + x ^ 4) (by positivity) r1 q1
      have b := ih K (x ^ 2) (by positivity) r2 q2
      linarith

lemma Sf_bound (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ2 : ρ ^ 2 + ρ ^ 3 < 1) :
    ∃ B : ℝ, ∀ (K : ℕ) (x : ℝ), 0 ≤ x → x ≤ ρ → Sf K x ≤ B := by
  set l := max (ρ ^ 2 + ρ ^ 3) ρ with hl
  have hl1 : l < 1 := max_lt hρ2 hρ1
  have hl0 : 0 < l := lt_of_lt_of_le hρ0 (le_max_right _ _)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hl1
  refine ⟨Cb ρ j, fun K x h0 h1 => Sf_level ρ l hρ0.le hρ1.le (le_max_left _ _) (le_max_right _ _) hl1.le
    j K x h0 h1 ?_⟩
  have : x * l ^ j ≤ 1 * l ^ j := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hl0.le j)
  linarith

theorem mainH1 : ∀ r : ℝ, 0 < r → r ^ 3 + r ^ 2 - 1 = 0 →
    ∃ b : ℕ → ℤ, b 0 = 0 ∧ b 1 = 1 ∧ SatisfiesEq b ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < r → Summable (fun n : ℕ => |(b n : ℝ)| * ρ ^ n) := by
  intro r hr hroot
  refine ⟨b, b0, b1, b_sat, ?_⟩
  intro ρ0 hρ0 hρ0r
  have hr1 : r < 1 := by nlinarith
  set ρ := (ρ0 + r) / 2 with hρdef
  have hρr : ρ < r := by linarith
  have hρ0ρ : ρ0 < ρ := by linarith
  have hρpos : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hρ2 : ρ ^ 2 + ρ ^ 3 < 1 := by
    have a := pow_lt_pow_left₀ hρr hρpos.le (by norm_num : (2 : ℕ) ≠ 0)
    have b := pow_lt_pow_left₀ hρr hρpos.le (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  obtain ⟨B, hB⟩ := Sf_bound ρ hρpos hρ1 hρ2
  set C0 := ρ * Real.exp (B / (1 - ρ)) with hC0
  have hcoef : ∀ n, |(b n : ℝ)| * ρ ^ n ≤ C0 := by
    intro n
    obtain ⟨hD, hN⟩ := Dom_T (n + 1) (n + 1) true X NN_X
    have hDP : Dom (P (n + 1)) (X * Tt (n + 1) (n + 1) true X) := Dom_mul (Dom_self NN_X) hD
    have hNN : NN (X * Tt (n + 1) (n + 1) true X) := NN_mul NN_X hN
    have h1 : |(b n : ℝ)| ≤ ((X * Tt (n + 1) (n + 1) true X).coeff n : ℝ) := by
      unfold b
      have := hDP n
      exact_mod_cast this
    have h2 := coeff_le_eval _ hNN ρ hρpos.le n
    have h3 : aeval ρ (X * Tt (n + 1) (n + 1) true X) = ρ * aeval ρ (Tt (n + 1) (n + 1) true X) := by
      simp
    obtain ⟨h4a, h4⟩ := eval_Tt (n + 1) ρ hρpos.le hρ1 hρ2.le (n + 1) true X (by simp; linarith)
      (by simp)
    have h5 : Sf (n + 1) (aeval ρ (X : ℤ[X])) ≤ B := hB (n + 1) _ (by simp; linarith) (by simp)
    have h6 : Real.exp (Sf (n + 1) (aeval ρ (X : ℤ[X])) / (1 - ρ)) ≤ Real.exp (B / (1 - ρ)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right h5 (by linarith))
    calc |(b n : ℝ)| * ρ ^ n ≤ ((X * Tt (n + 1) (n + 1) true X).coeff n : ℝ) * ρ ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ aeval ρ (X * Tt (n + 1) (n + 1) true X) := h2
      _ = ρ * aeval ρ (Tt (n + 1) (n + 1) true X) := h3
      _ ≤ C0 := mul_le_mul_of_nonneg_left (h4.trans h6) hρpos.le
  have hq0 : 0 ≤ ρ0 / ρ := by positivity
  have hq1 : ρ0 / ρ < 1 := (div_lt_one hρpos).2 hρ0ρ
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C0)
  have hρn : 0 < ρ ^ n := pow_pos hρpos n
  rw [div_pow]
  calc |(b n : ℝ)| * ρ0 ^ n = (|(b n : ℝ)| * ρ ^ n) * (ρ0 ^ n / ρ ^ n) := by
        field_simp
    _ ≤ C0 * (ρ0 ^ n / ρ ^ n) := mul_le_mul_of_nonneg_right (hcoef n) (by positivity)

end A372

theorem OMA.solution : OMA.R_oeis_a372529_R1.H1 := by
  exact A372.mainH1
