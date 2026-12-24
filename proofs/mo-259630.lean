import OMAStatements.S_mo_259630
import Mathlib

namespace Cert259630

open Finset (range)
open Polynomial

def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n + 1 with
  | 0 => k 0
  | m + 1 => k m

def force {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | Int.ofNat n => forceN n fun m => k (Int.ofNat m)
  | Int.negSucc n => forceN n fun m => k (Int.negSucc m)

def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

def src (S R j : ℤ) : ℕ → ℤ
  | 0 => S * R * j
  | 1 => S * R
  | _ => 0

def taylor (S R j : ℤ) : ℕ → ℕ → List ℤ → ℤ → List ℤ
  | 0, _, l, b => b :: l
  | n + 1, k, l, b =>
    force ((dot l l.reverse - src S R j k) / (S * (16 * ((k + 1) * (k + 2) : ℕ)))) fun c =>
      forceN (k + 1) fun k' => taylor S R j n k' (b :: l) c

def horner {α : Type} (β : ℤ) (f : ℤ → ℤ → ℤ → ℤ → α) : List ℤ → ℤ → ℤ → ℤ → ℤ → α
  | [], s, d, t, u => f s d t u
  | a :: l, s, d, t, u =>
    force (a + s) fun s' => force (s + d) fun d' => force (a.natAbs + t) fun t' =>
      force (a.natAbs + β * u) fun u' => horner β f l s' d' t' u'

def tube (S R : ℤ) (up : Bool) (j a t e : ℤ) : Bool :=
  match up with
  | true => force (2 * a - t - e + 2 * R) fun L =>
      decide (0 < L) && decide ((j + 1) * (S * S) < 4 * (L * L))
  | false => force (t + e - 2 * R) fun U => decide (4 * (U * U) < j * (S * S))

def aboveEnd (S R j y e : ℤ) : Bool :=
  force (y - e - 2 * R) fun L => decide (0 < L) && decide (j * (S * S) < 4 * (L * L))

def belowEnd (S R j y e : ℤ) : Bool :=
  force (y + e + 2 * R) fun U => decide (4 * (U * U) < j * (S * S))

def midEnd (S R j y e : ℤ) : Bool :=
  belowEnd S (-R) j y e && aboveEnd S (-R) j y e

def err (S : ℤ) (n β : ℕ) (u e : ℤ) : ℤ :=
  (e + (((16 * (n * (n + 1) * (n + 2)) : ℕ) : ℤ) + u * u / (S * ((β ^ n : ℕ) : ℤ)) + 1)) *
    2644427 / 1048576 + 1

def run (S R : ℤ) (up : Bool) (fin : ℤ → ℤ → ℤ → Bool) :
    List (ℕ × ℕ) → ℤ → ℤ → ℤ → ℤ → Bool
  | [], j, y, _, e => fin j y e
  | (n, β) :: l, j, y, w, e =>
    horner β (fun s d t u => force (err S n β u e) fun e' =>
      decide (2 ≤ n) && decide (1 ≤ β) && decide (32 * (t + e') < (112 + j) * S) &&
        (decide (j < 36) || tube S R up j y t e') &&
        force (j + 1) fun j' => run S R up fin l j' s d e')
      (taylor S R j n 0 [y] w) 0 0 0 0

def cert (up : Bool) (fin : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (l : List (ℕ × ℕ)) (w e : ℤ) : Bool :=
  force ((2 ^ 176 : ℕ) : ℤ) fun S => force ((2 ^ 174 : ℕ) : ℤ) fun R =>
    run S R up (fin S R) l 0 0 w e

lemma forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := rfl

lemma force_eq {α : Type} (z : ℤ) (k : ℤ → α) : force z k = k z := by
  cases z <;> rfl

lemma dot_eq : ∀ l m : List ℤ, l.length ≤ m.length →
    dot l m = ∑ i ∈ range l.length, l.getD i 0 * m.getD i 0
  | [], m, _ => by simp [dot]
  | a :: l, [], h => by simp at h
  | a :: l, b :: m, h => by
    have ih := dot_eq l m (by simpa using h)
    simp only [dot, ih, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero]
    ring

lemma dot_reverse (l : List ℤ) (k : ℕ) (hl : l.length = k + 1) :
    dot l l.reverse = ∑ i ∈ range (k + 1), l.reverse.getD (k - i) 0 * l.reverse.getD i 0 := by
  rw [dot_eq _ _ (by simp), hl]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [List.getD_reverse (k - i) (by omega)]
  congr 2
  omega

lemma taylor_spec (S R j : ℤ) : ∀ (n k : ℕ) (l : List ℤ) (b : ℤ), l.length = k + 1 →
    ∀ L, L = (taylor S R j n k l b).reverse →
      L.length = n + k + 2 ∧ (∀ i ≤ k, L.getD i 0 = l.reverse.getD i 0) ∧ L.getD (k + 1) 0 = b ∧
      ∀ m, k ≤ m → m < k + n → L.getD (m + 2) 0 =
        (∑ i ∈ range (m + 1), L.getD (m - i) 0 * L.getD i 0 - src S R j m) /
          (S * (16 * ((m + 1) * (m + 2) : ℕ)))
  | 0, k, l, b, hl, L, hL => by
    simp only [taylor, List.reverse_cons] at hL
    subst hL
    refine ⟨by simp [hl], fun i hi => ?_, ?_, fun m h1 h2 => by omega⟩
    · rw [List.getD_append _ _ _ _ (by simp [hl]; omega)]
    · rw [List.getD_append_right _ _ _ _ (by simp [hl])]
      simp [hl]
  | n + 1, k, l, b, hl, L, hL => by
    simp only [taylor, force_eq, forceN_eq] at hL
    obtain ⟨h1, h2, h3, h4⟩ := taylor_spec S R j n (k + 1) (b :: l) _ (by simp [hl]) L hL
    have h5 : ∀ i ≤ k, L.getD i 0 = l.reverse.getD i 0 := fun i hi => by
      rw [h2 i (by omega), List.reverse_cons, List.getD_append _ _ _ _ (by simp [hl]; omega)]
    refine ⟨by omega, h5, ?_, fun m hm1 hm2 => ?_⟩
    · rw [h2 (k + 1) le_rfl, List.reverse_cons, List.getD_append_right _ _ _ _ (by simp [hl])]
      simp [hl]
    · rcases hm1.eq_or_lt with rfl | hm
      · rw [show k + 2 = k + 1 + 1 from rfl, h3, dot_reverse l k hl]
        congr 2
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.1 hi
        rw [h5 i (by omega), h5 (k - i) (by omega)]
      · exact h4 m hm (by omega)

def sm (g : ℕ → ℤ → ℤ) (m : List ℤ) : ℤ := ∑ i ∈ range m.length, g i (m.getD i 0)

lemma sm_cons (g : ℕ → ℤ → ℤ) (a : ℤ) (m : List ℤ) :
    sm g (a :: m) = g 0 a + sm (fun i => g (i + 1)) m := by
  simp only [sm, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero]
  ring

lemma horner_eq {α : Type} (β : ℤ) (f : ℤ → ℤ → ℤ → ℤ → α) : ∀ l m : List ℤ,
    horner β f l (sm (fun _ a => a) m) (sm (fun i a => i * a) m) (sm (fun _ a => |a|) m)
      (sm (fun i a => |a| * β ^ i) m) =
    f (sm (fun _ a => a) (l.reverse ++ m)) (sm (fun i a => i * a) (l.reverse ++ m))
      (sm (fun _ a => |a|) (l.reverse ++ m)) (sm (fun i a => |a| * β ^ i) (l.reverse ++ m))
  | [], m => by simp [horner]
  | a :: l, m => by
    have ih := horner_eq β f l (a :: m)
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, ← ih]
    simp only [horner, force_eq, sm_cons, Int.natCast_natAbs]
    congr 1
    · simp only [sm, ← Finset.sum_add_distrib]
      push_cast
      rw [zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [sm, Finset.mul_sum, pow_zero, mul_one]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

lemma pol_coeff (a : ℕ → ℤ) (N : ℕ) (h : ∀ i, N ≤ i → a i = 0) (m : ℕ) :
    (∑ i ∈ range N, C (a i : ℝ) * X ^ i : ℝ[X]).coeff m = a m := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hm
  · rfl
  · simp [h m (by omega)]

lemma pol_eval (a : ℕ → ℤ) (N : ℕ) (x : ℝ) :
    (∑ i ∈ range N, C (a i : ℝ) * X ^ i : ℝ[X]).eval x = ∑ i ∈ range N, (a i : ℝ) * x ^ i := by
  simp [eval_finsetSum]

lemma pol_sq_coeff (a : ℕ → ℤ) (N : ℕ) (h : ∀ i, N ≤ i → a i = 0) (m : ℕ) :
    ((∑ i ∈ range N, C (a i : ℝ) * X ^ i) * ∑ i ∈ range N, C (a i : ℝ) * X ^ i).coeff m =
      ∑ i ∈ range (m + 1), (a (m - i) : ℝ) * a i := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun i _ => by
    rw [pol_coeff a N h, pol_coeff a N h, mul_comm]

lemma conv_zero (a : ℕ → ℤ) (N : ℕ) (h : ∀ i, N ≤ i → a i = 0) (m : ℕ) (hm : 2 * N ≤ m) :
    ∑ i ∈ range (m + 1), (a (m - i) : ℝ) * a i = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases le_total N i with h1 | h1
  · simp [h i h1]
  · simp [h (m - i) (by omega)]

lemma defect (a : ℕ → ℤ) (S R j β : ℤ) (n : ℕ) (hR : 0 < R) (hSR : S = 4 * R) (hn : 2 ≤ n)
    (hβ : 1 ≤ β) (h0 : ∀ i, n + 2 ≤ i → a i = 0)
    (hrec : ∀ m < n, a (m + 2) = (∑ i ∈ range (m + 1), a (m - i) * a i - src S R j m) /
      (S * (16 * ((m + 1) * (m + 2) : ℕ)))) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |16 * S * (derivative (derivative (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i))).eval τ -
      (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i).eval τ ^ 2 + (S * R * j + S * R * τ)| ≤
    S * (16 * (n * (n + 1) * (n + 2))) +
      ((∑ i ∈ range (n + 2), |a i| * β ^ i : ℤ) : ℝ) ^ 2 / (β : ℝ) ^ n := by
  have hS : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hβ' : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  have hβ0 : (0 : ℝ) < (β : ℝ) ^ n := by positivity
  set p := (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X]) with hp
  set Q : ℝ[X] := C (16 * S : ℝ) * derivative (derivative p) - p * p + C (S * R * j : ℝ) +
    C (S * R : ℝ) * X with hQ
  set c : ℕ → ℝ := fun m => ∑ i ∈ range (m + 1), |(a (m - i) : ℝ)| * |(a i : ℝ)| with hc
  have hc0 : ∀ m, 0 ≤ c m := fun m => Finset.sum_nonneg fun i _ => by positivity
  have hQc : ∀ m, Q.coeff m = 16 * S * (a (m + 2) * (m + 2) * (m + 1)) -
      ∑ i ∈ range (m + 1), (a (m - i) : ℝ) * a i + src S R j m := by
    intro m
    simp only [hQ, coeff_add, coeff_sub, coeff_C_mul, coeff_derivative, hp, pol_coeff a _ h0,
      pol_sq_coeff a _ h0, coeff_C, coeff_X]
    have h1 : (if m = 0 then (S * R * j : ℝ) else 0) + S * R * (if 1 = m then 1 else 0) =
        src S R j m := by
      rcases m with _ | _ | m <;> simp [src]
    rw [← h1]
    push_cast
    ring
  have hQz : ∀ m, 2 * n + 4 ≤ m → Q.coeff m = 0 := by
    intro m hm
    rw [hQc, conv_zero a (n + 2) h0 m (by omega), h0 (m + 2) (by omega)]
    obtain ⟨m, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    simp [src]
  have hQd : Q.natDegree < 2 * n + 4 := by
    refine Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
      (show 2 * n + 3 < 2 * n + 4 by omega)
    exact hQz m (by omega)
  have hb : ∀ m, |Q.coeff m| ≤ (if m < n then 16 * (S : ℝ) * ((n + 1) * (n + 2)) else 0) +
      c m * (β : ℝ) ^ m / (β : ℝ) ^ n := by
    intro m
    split_ifs with hm
    · refine le_add_of_le_of_nonneg ?_ (by have := hc0 m; positivity)
      have h1 := hrec m hm
      set Y := ∑ i ∈ range (m + 1), a (m - i) * a i - src S R j m with hY
      set E : ℤ := S * (16 * ((m + 1) * (m + 2) : ℕ)) with hE
      have hE0 : 0 < E := by
        have : 0 < S := by omega
        positivity
      have h2 := Int.mul_ediv_add_emod Y E
      have h3 := Int.emod_nonneg Y hE0.ne'
      have h4 := Int.emod_lt_of_pos Y hE0
      rw [← h1] at h2
      have h5 : Q.coeff m = -((Y % E : ℤ) : ℝ) := by
        have h6 : ((Y % E : ℤ) : ℝ) = (Y : ℝ) - E * a (m + 2) := by
          rw [eq_sub_iff_add_eq, add_comm]
          exact_mod_cast h2
        rw [h6, hQc, hY, hE]
        push_cast
        ring
      have h7 : ((Y % E : ℤ) : ℝ) ≤ E := by exact_mod_cast h4.le
      have h8 : (0 : ℝ) ≤ ((Y % E : ℤ) : ℝ) := by exact_mod_cast h3
      rw [h5, abs_neg, abs_of_nonneg h8]
      refine h7.trans ?_
      rw [hE]
      push_cast
      have h9 : (m : ℝ) ≤ n := by exact_mod_cast hm.le
      have : ((m : ℝ) + 1) * (m + 2) ≤ (n + 1) * (n + 2) := by gcongr
      nlinarith
    · have hm : n ≤ m := by omega
      have h1 : a (m + 2) = 0 := h0 _ (by omega)
      have h2 : src S R j m = 0 := by
        obtain ⟨m, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
        rfl
      rw [hQc, h1, h2, zero_add, le_div_iff₀ hβ0]
      have h3 : |∑ i ∈ range (m + 1), (a (m - i) : ℝ) * a i| ≤ c m := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        simp only [hc, abs_mul]
      have h4 : (β : ℝ) ^ n ≤ (β : ℝ) ^ m := pow_le_pow_right₀ hβ' hm
      simp only [Int.cast_zero, zero_mul, mul_zero, zero_sub, abs_neg, add_zero]
      exact mul_le_mul h3 h4 hβ0.le (hc0 m)
  have hcs : ∑ m ∈ range (2 * n + 4), c m * (β : ℝ) ^ m =
      ((∑ i ∈ range (n + 2), |a i| * β ^ i : ℤ) : ℝ) ^ 2 := by
    obtain ⟨b, hba⟩ : ∃ b : ℕ → ℤ, ∀ i, b i = |a i| := ⟨_, fun _ => rfl⟩
    have h1 : ∀ i, n + 2 ≤ i → b i = 0 := fun i hi => by simp [hba, h0 i hi]
    set q : ℝ[X] := (∑ i ∈ range (n + 2), C (b i : ℝ) * X ^ i : ℝ[X]) with hq
    have h2 : ∀ m, (q * q).coeff m = c m :=
      fun m => by
      rw [hq, pol_sq_coeff _ _ h1]
      simp only [hc, hba, Int.cast_abs]
    have h3 := eval_eq_sum_range' (p := q * q)
      (n := 2 * n + 4) (by
        refine Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
          (show 2 * n + 3 < 2 * n + 4 by omega)
        rw [hq, pol_sq_coeff _ _ h1, conv_zero _ _ h1 m (by omega)]) (β : ℝ)
    simp only [h2] at h3
    rw [← h3, eval_mul, hq, pol_eval]
    simp only [hba]
    push_cast
    ring
  have he : 16 * S * (derivative (derivative p)).eval τ - p.eval τ ^ 2 +
      (S * R * j + S * R * τ) = Q.eval τ := by
    simp only [hQ, eval_add, eval_sub, eval_mul, eval_C, eval_X]
    ring
  rw [he, eval_eq_sum_range' hQd]
  calc |∑ i ∈ range (2 * n + 4), Q.coeff i * τ ^ i|
      ≤ ∑ i ∈ range (2 * n + 4), ((if i < n then 16 * (S : ℝ) * ((n + 1) * (n + 2)) else 0) +
        c i * (β : ℝ) ^ i / (β : ℝ) ^ n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 i)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hτ.1 hτ.2)).trans (hb i)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, hcs,
          show 2 * n + 4 = n + (n + 4) by omega, Finset.sum_range_add]
        simp only [add_lt_iff_neg_left, not_lt_zero, if_false, Finset.sum_const_zero, add_zero]
        have h1 : ∑ i ∈ range n, (if i < n then 16 * (S : ℝ) * ((n + 1) * (n + 2)) else 0) =
            ∑ _i ∈ range n, 16 * (S : ℝ) * ((n + 1) * (n + 2)) :=
          Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.1 hi)
        rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

structure IsTruncated (s : ℝ) (y v : ℝ → ℝ) : Prop where
  y0 : y 0 = 0
  v0 : v 0 = s
  hy : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (v x) (Set.Ici 0) x
  hv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt v
    ((max (-(7 / 2 + x / 8)) (min (7 / 2 + x / 8) (y x))) ^ 2 - x) (Set.Ici 0) x

lemma clamp_abs (M z : ℝ) (hM : 0 ≤ M) : |max (-M) (min M z)| ≤ M :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clamp_sub (M z w : ℝ) : |max (-M) (min M z) - max (-M) (min M w)| ≤ |z - w| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

lemma clamp_eq (M z : ℝ) (hz : |z| ≤ M) : max (-M) (min M z) = z := by
  rw [min_eq_right (abs_le.1 hz).2, max_eq_right (abs_le.1 hz).1]

lemma exp_le : Real.exp (37 / 40) ≤ 2644427 / 1048576 := by
  refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 11) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma gron {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (g : ℝ[X]) (x₀ δ D : ℝ) (hx₀ : 0 ≤ x₀)
    (hx₁ : x₀ ≤ 53 / 2) (hD : 0 ≤ D)
    (hg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |g.eval τ| ≤ 7 / 2 + x₀ / 8)
    (hq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |16 * (derivative (derivative g)).eval τ - g.eval τ ^ 2 +
      (x₀ + τ / 4)| ≤ D)
    (h0 : |y x₀ - g.eval 0| ≤ δ) (h1 : |v x₀ - 4 * (derivative g).eval 0| ≤ 37 / 10 * δ) :
    ∀ t ∈ Set.Icc x₀ (x₀ + 1 / 4),
      |y t - g.eval (4 * (t - x₀))| ≤ (δ + D) * (2644427 / 1048576) ∧
      |v t - 4 * (derivative g).eval (4 * (t - x₀))| ≤
        37 / 10 * ((δ + D) * (2644427 / 1048576)) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h0
  have hsub : ∀ t ∈ Set.Ico x₀ (x₀ + 1 / 4), 4 * (t - x₀) ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hin : ∀ (q : ℝ[X]) (t : ℝ), HasDerivAt (fun t => q.eval (4 * (t - x₀)))
      ((derivative q).eval (4 * (t - x₀)) * 4) t := fun q t => by
    have h2 : HasDerivAt (fun t : ℝ => 4 * (t - x₀)) 4 t := by
      simpa using ((hasDerivAt_id t).sub_const x₀).const_mul 4
    exact (q.hasDerivAt _).comp t h2
  have key := dist_le_of_approx_trajectories_ODE_of_mem (E := ℝ × ℝ) (K := 37 / 10)
    (v := fun t z => (37 / 10 * z.2,
      ((max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1)) ^ 2 - t) / (37 / 10)))
    (s := fun _ => Set.univ) (f := fun t => (y t, v t / (37 / 10)))
    (g := fun t => (g.eval (4 * (t - x₀)), 4 * (derivative g).eval (4 * (t - x₀)) / (37 / 10)))
    (f' := fun t => (v t,
      ((max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) (y t))) ^ 2 - t) / (37 / 10)))
    (g' := fun t => ((derivative g).eval (4 * (t - x₀)) * 4,
      4 * ((derivative (derivative g)).eval (4 * (t - x₀)) * 4) / (37 / 10)))
    (a := x₀) (b := x₀ + 1 / 4) (εf := 0) (εg := D / (37 / 10)) (δ := δ)
    (fun t ht => by
      refine LipschitzOnWith.of_dist_le_mul fun z _ w _ => ?_
      have hK : ((37 / 10 : NNReal) : ℝ) = 37 / 10 := by norm_num
      have h3 : |z.1 - w.1| ≤ dist z w := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have h4 : |z.2 - w.2| ≤ dist z w := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
      have hM : (0 : ℝ) ≤ 7 / 2 + t / 8 := by linarith [ht.1]
      rw [hK, Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 37 / 10)]
        gcongr
      · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 37 / 10),
          div_le_iff₀ (by norm_num), sub_sub_sub_cancel_right, sq_sub_sq, abs_mul]
        have h5 := clamp_abs (7 / 2 + t / 8) z.1 hM
        have h6 := clamp_abs (7 / 2 + t / 8) w.1 hM
        have h7 := (clamp_sub (7 / 2 + t / 8) z.1 w.1).trans h3
        have h8 := (abs_add_le (max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1))
          (max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) w.1))).trans (add_le_add h5 h6)
        have h9 : (7 / 2 + t / 8) + (7 / 2 + t / 8) ≤ 37 / 10 * (37 / 10) := by linarith [ht.2]
        calc _ ≤ (37 / 10 * (37 / 10)) * dist z w :=
              mul_le_mul (h8.trans h9) h7 (abs_nonneg _) (by norm_num)
          _ = _ := by ring)
    (fun t ht => by
      have ht0 : t ∈ Set.Ici (0 : ℝ) := hx₀.trans ht.1
      have hs : Set.Icc x₀ (x₀ + 1 / 4) ⊆ Set.Ici 0 := fun r hr => hx₀.trans hr.1
      exact ((h.hy t ht0).continuousWithinAt.mono hs).prodMk
        (((h.hv t ht0).continuousWithinAt.mono hs).div_const _))
    (fun t ht => by
      have ht0 : t ∈ Set.Ici (0 : ℝ) := hx₀.trans ht.1
      have hs : Set.Ici t ⊆ Set.Ici 0 := Set.Ici_subset_Ici.2 ht0
      exact ((h.hy t ht0).mono hs).prodMk (((h.hv t ht0).mono hs).div_const _))
    (fun t ht => by
      rw [show (37 / 10 : ℝ) * (v t / (37 / 10)) = v t by ring, dist_self])
    (fun _ _ => trivial)
    (fun t _ => ((hin g t).continuousAt.prodMk
      (((hin (derivative g) t).continuousAt.const_mul 4).div_const _)).continuousWithinAt)
    (fun t _ => ((hin g t).prodMk
      (((hin (derivative g) t).const_mul 4).div_const _)).hasDerivWithinAt)
    (fun t ht => by
      have h3 := hsub t ht
      rw [clamp_eq _ _ ((hg _ h3).trans (by linarith [ht.1])), Prod.dist_eq]
      refine max_le ?_ ?_
      · rw [show (37 / 10 : ℝ) * (4 * (derivative g).eval (4 * (t - x₀)) / (37 / 10)) =
          (derivative g).eval (4 * (t - x₀)) * 4 by ring, dist_self]
        positivity
      · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 37 / 10)]
        gcongr
        refine (le_of_eq ?_).trans (hq _ h3)
        congr 1
        ring)
    (fun _ _ => trivial)
    (by
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · simpa [Real.dist_eq] using h0
      · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 37 / 10),
          div_le_iff₀ (by norm_num), mul_comm δ]
        simpa using h1)
  intro t ht
  have h3 := key t ht
  have hB : gronwallBound δ ((37 / 10 : NNReal) : ℝ) (0 + D / (37 / 10)) (t - x₀) ≤
      (δ + D) * (2644427 / 1048576) := by
    have hK : ((37 / 10 : NNReal) : ℝ) = 37 / 10 := by norm_num
    rw [hK, gronwallBound_of_K_ne_0 (by norm_num)]
    have h4 : Real.exp (37 / 10 * (t - x₀)) ≤ 2644427 / 1048576 :=
      (Real.exp_le_exp.2 (by linarith [ht.2])).trans exp_le
    have h5 : 1 ≤ Real.exp (37 / 10 * (t - x₀)) := Real.one_le_exp (by linarith [ht.1])
    have h6 := mul_le_mul_of_nonneg_left h4 hδ
    have h7 := mul_le_mul_of_nonneg_left h4 hD
    have h8 : D * 1 ≤ D * Real.exp (37 / 10 * (t - x₀)) := mul_le_mul_of_nonneg_left h5 hD
    simp only []
    linarith
  have h4 := h3.trans hB
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 37 / 10), div_le_iff₀ (by norm_num)] at h4
  exact ⟨h4.1, by linarith [h4.2]⟩

lemma pol_near (a : ℕ → ℤ) (N : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ i ∈ range (N + 1), C (a i : ℝ) * X ^ i : ℝ[X]).eval τ - a 0| ≤
      ((∑ i ∈ range (N + 1), |a i| : ℤ) : ℝ) - |(a 0 : ℝ)| := by
  rw [pol_eval, Finset.sum_range_succ', Finset.sum_range_succ']
  push_cast
  rw [pow_zero, mul_one, add_sub_cancel_right, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hτ.1 hτ.2)

lemma pol_deriv_one (a : ℕ → ℤ) (N : ℕ) :
    (derivative (∑ i ∈ range N, C (a i : ℝ) * X ^ i : ℝ[X])).eval 1 =
      ((∑ i ∈ range N, (i : ℤ) * a i : ℤ) : ℝ) := by
  simp only [derivative_sum, derivative_C_mul_X_pow, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, one_pow, mul_one]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma err_le (S : ℤ) (n β : ℕ) (u e : ℤ) (hS : 0 < S) (hβ : 1 ≤ β) :
    (e + (16 * (n * (n + 1) * (n + 2)) + (u : ℝ) ^ 2 / (S * (β : ℝ) ^ n))) *
      (2644427 / 1048576) ≤ err S n β u e := by
  have hd : (0 : ℤ) < S * ((β ^ n : ℕ) : ℤ) := by positivity
  have h1 := Int.lt_ediv_add_one_mul_self (u * u) hd
  have h2 : (u : ℝ) ^ 2 / (S * (β : ℝ) ^ n) ≤ ((u * u / (S * ((β ^ n : ℕ) : ℤ)) : ℤ) : ℝ) + 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hd)]
    have h3 : ((u * u : ℤ) : ℝ) ≤ (((u * u / (S * ((β ^ n : ℕ) : ℤ)) + 1) *
      (S * ((β ^ n : ℕ) : ℤ)) : ℤ) : ℝ) := by exact_mod_cast h1.le
    push_cast at h3 ⊢
    nlinarith
  set F := e + (((16 * (n * (n + 1) * (n + 2)) : ℕ) : ℤ) + u * u / (S * ((β ^ n : ℕ) : ℤ)) + 1)
    with hF
  have h4 := Int.lt_ediv_add_one_mul_self (F * 2644427) (by norm_num : (0 : ℤ) < 1048576)
  have h5 : (F * 2644427 : ℝ) ≤ (err S n β u e : ℝ) * 1048576 := by
    have : ((F * 2644427 : ℤ) : ℝ) ≤ ((err S n β u e * 1048576 : ℤ) : ℝ) := by
      exact_mod_cast h4.le
    exact_mod_cast this
  have h6 : (e + (16 * (n * (n + 1) * (n + 2)) + (u : ℝ) ^ 2 / (S * (β : ℝ) ^ n))) ≤ (F : ℝ) := by
    rw [hF]
    push_cast at h2 ⊢
    linarith
  linarith

lemma step {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (S R : ℤ) (hR : 0 < R)
    (hSR : S = 4 * R) (n β : ℕ) (hn : 2 ≤ n) (hβ : 1 ≤ β) (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ 106)
    (y₀ w e : ℤ) (h0 : |y (j / 4) - y₀ / S| ≤ e / S)
    (h1 : |v (j / 4) - 4 * (w / S)| ≤ 37 / 10 * (e / S))
    (a : ℕ → ℤ) (ha0 : a 0 = y₀) (ha1 : a 1 = w) (haz : ∀ i, n + 2 ≤ i → a i = 0)
    (hrec : ∀ m < n, a (m + 2) = (∑ i ∈ range (m + 1), a (m - i) * a i - src S R j m) /
      (S * (16 * ((m + 1) * (m + 2) : ℕ))))
    (e' : ℤ) (he' : e' = err S n β (∑ i ∈ range (n + 2), |a i| * (β : ℤ) ^ i) e)
    (hT : 32 * (∑ i ∈ range (n + 2), |a i| + e') < (112 + j) * S) :
    0 ≤ (e' : ℝ) ∧ ∀ t ∈ Set.Icc (j / 4 : ℝ) (j / 4 + 1 / 4),
      |y t - (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X]).eval (4 * (t - j / 4)) / S| ≤
        e' / S ∧
      |v t - 4 * ((derivative (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X])).eval
        (4 * (t - j / 4)) / S)| ≤
        37 / 10 * (e' / S) := by
  have hS : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hSR' : (S : ℝ) = 4 * R := by exact_mod_cast hSR
  have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hj1 : (j : ℝ) ≤ 106 := by exact_mod_cast hj'
  have hβ0 : (0 : ℝ) < (β : ℝ) ^ n := by positivity
  set u : ℤ := ∑ i ∈ range (n + 2), |a i| * (β : ℤ) ^ i with hu
  set T : ℤ := ∑ i ∈ range (n + 2), |a i| with hTd
  set D : ℝ := 16 * (n * (n + 1) * (n + 2)) + (u : ℝ) ^ 2 / (S * (β : ℝ) ^ n) with hD
  have hD0 : 0 ≤ D := by positivity
  have he0 : 0 ≤ (e : ℝ) := by
    have := (abs_nonneg _).trans h0
    rwa [le_div_iff₀ hS, zero_mul] at this
  have hE : (e + D) * (2644427 / 1048576) ≤ (e' : ℝ) := by
    rw [he']
    exact err_le S n β u e (by omega) hβ
  have hE0 : 0 ≤ (e' : ℝ) := le_trans (by positivity) hE
  refine ⟨hE0, ?_⟩
  set p := (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X]) with hp
  have hpT : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |p.eval τ| ≤ T := fun τ hτ => by
    have h2 := pol_near a (n + 1) τ hτ
    have h3 := abs_sub_abs_le_abs_sub (p.eval τ) (a 0)
    have h4 : |p.eval τ| - |(a 0 : ℝ)| ≤ (T : ℝ) - |(a 0 : ℝ)| := h3.trans h2
    linarith
  have hT' : 32 * ((T : ℝ) + e') < (112 + j) * S := by exact_mod_cast hT
  have hg1 : ∀ τ, (C (1 / S : ℝ) * p).eval τ = p.eval τ / S := fun τ => by
    rw [eval_mul, eval_C]; ring
  have hg2 : ∀ τ, (derivative (C (1 / S : ℝ) * p)).eval τ = (derivative p).eval τ / S := fun τ => by
    rw [derivative_C_mul, eval_mul, eval_C]; ring
  have hg3 : ∀ τ, (derivative (derivative (C (1 / S : ℝ) * p))).eval τ =
      (derivative (derivative p)).eval τ / S := fun τ => by
    rw [derivative_C_mul, derivative_C_mul, eval_mul, eval_C]; ring
  have hp0 : p.eval 0 = y₀ := by
    rw [← coeff_zero_eq_eval_zero, hp, pol_coeff a _ haz, ha0]
  have hp1 : (derivative p).eval 0 = w := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hp, pol_coeff a _ haz, ha1]
    simp
  have key := gron h (C (1 / S : ℝ) * p) (j / 4) (e / S) (D / S) (by positivity) (by linarith)
    (by positivity)
    (fun τ hτ => by
      rw [hg1, abs_div, abs_of_pos hS, div_le_iff₀ hS]
      have := hpT τ hτ
      linarith)
    (fun τ hτ => by
      have h2 := defect a S R j β n hR hSR hn (by exact_mod_cast hβ) haz hrec τ hτ
      rw [hg1, hg3]
      have h3 : 16 * ((derivative (derivative p)).eval τ / S) - (p.eval τ / S) ^ 2 +
          ((j : ℝ) / 4 + τ / 4) = (16 * S * (derivative (derivative p)).eval τ - p.eval τ ^ 2 +
          (S * R * j + S * R * τ)) / (S * S) := by
        rw [eq_div_iff (by positivity)]
        field_simp
        rw [hSR']
        ring
      rw [h3, abs_div, abs_of_pos (by positivity : (0 : ℝ) < S * S),
        div_le_div_iff₀ (by positivity) hS]
      have h4 : (S : ℝ) * (16 * (n * (n + 1) * (n + 2))) + (u : ℝ) ^ 2 / (β : ℝ) ^ n = S * D := by
        rw [hD]
        field_simp
      have h5 : |16 * S * (derivative (derivative p)).eval τ - p.eval τ ^ 2 +
          (S * R * j + S * R * τ)| ≤ S * D := by
        rw [← h4]
        exact_mod_cast h2
      calc _ ≤ S * D * S := mul_le_mul_of_nonneg_right h5 hS.le
        _ = _ := by ring)
    (by rw [hg1, hp0]; exact h0) (by rw [hg2, hp1]; exact h1)
  have hE' : ((e : ℝ) / S + D / S) * (2644427 / 1048576) ≤ e' / S := by
    rw [← add_div, div_mul_eq_mul_div]
    gcongr
  intro t ht
  obtain ⟨h2, h3⟩ := key t ht
  rw [hg1] at h2
  rw [hg2] at h3
  exact ⟨h2.trans hE', h3.trans (by linarith)⟩

lemma run_sound {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (S R : ℤ) (hR : 0 < R)
    (hSR : S = 4 * R) (up : Bool) (fin : ℤ → ℤ → ℤ → Bool) :
    ∀ (l : List (ℕ × ℕ)) (j y₀ w e : ℤ), 0 ≤ j → j + l.length ≤ 107 →
      |y (j / 4) - y₀ / S| ≤ e / S → |v (j / 4) - 4 * (w / S)| ≤ 37 / 10 * (e / S) →
      run S R up fin l j y₀ w e = true →
      (∀ t ∈ Set.Ico (j / 4 : ℝ) ((j + l.length) / 4), |y t| < 7 / 2 + t / 8 ∧
        (9 ≤ t → (up = true → √t - 1 / 2 < y t) ∧ (up = false → y t < √t + 1 / 2))) ∧
      ∃ Y E : ℤ, fin (j + l.length) Y E = true ∧ |y ((j + l.length) / 4) - Y / S| ≤ E / S
  | [], j, y₀, w, e, hj, hl, h0, h1, hrun => by
    refine ⟨fun t ht => ?_, y₀, e, ?_, ?_⟩
    · simp only [List.length_nil, Nat.cast_zero, add_zero] at ht
      exact absurd ht.1 (not_le.2 ht.2)
    · simpa [run] using hrun
    · simpa using h0
  | (n, β) :: l, j, y₀, w, e, hj, hl, h0, h1, hrun => by
    have hS : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    have hSR' : (S : ℝ) = 4 * R := by exact_mod_cast hSR
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl ⊢
    obtain ⟨a1, a2, a3, a4⟩ := taylor_spec S R j n 0 [y₀] w rfl _ rfl
    have hh := horner_eq (β : ℤ) (fun s d t u => force (err S n β u e) fun e' =>
      decide (2 ≤ n) && decide (1 ≤ β) && decide (32 * (t + e') < (112 + j) * S) &&
        (decide (j < 36) || tube S R up j y₀ t e') &&
        force (j + 1) fun j' => run S R up fin l j' s d e') (taylor S R j n 0 [y₀] w) []
    simp only [sm, List.length_nil, Finset.range_zero, Finset.sum_empty, List.append_nil, a1,
      add_zero] at hh
    rw [run, hh] at hrun
    set A := (taylor S R j n 0 [y₀] w).reverse with hA
    set a : ℕ → ℤ := fun i => A.getD i 0 with ha
    have haz : ∀ i, n + 2 ≤ i → a i = 0 := fun i hi =>
      List.getD_eq_default _ _ (by rw [a1]; omega)
    have ha0 : a 0 = y₀ := a2 0 le_rfl
    simp only [force_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨⟨⟨⟨hn, hβ⟩, hT⟩, htube⟩, hrest⟩ := hrun
    set e' := err S n β (∑ i ∈ range (n + 2), |A.getD i 0| * (β : ℤ) ^ i) e with he'
    set T := ∑ i ∈ range (n + 2), |A.getD i 0| with hTd
    obtain ⟨hE0, hst⟩ := step h S R hR hSR n β hn hβ j hj (by omega) y₀ w e h0 h1 a ha0 a3 haz
      (fun m hm => a4 m (Nat.zero_le _) (by omega)) e' he' hT
    have hone := hst (j / 4 + 1 / 4) ⟨by linarith, le_rfl⟩
    rw [show 4 * ((j : ℝ) / 4 + 1 / 4 - j / 4) = 1 by ring, pol_deriv_one, pol_eval] at hone
    simp only [one_pow, mul_one] at hone
    have hnext : (((j + 1 : ℤ) : ℝ) / 4) = j / 4 + 1 / 4 := by push_cast; ring
    obtain ⟨b1, b2⟩ := run_sound h S R hR hSR up fin l (j + 1) _ _ e' (by omega) (by omega)
      (by rw [hnext]; push_cast; exact hone.1) (by rw [hnext]; exact hone.2) hrest
    have hlen : ((j : ℝ) + (l.length + 1)) / 4 = (((j + 1 : ℤ) : ℝ) + l.length) / 4 := by
      push_cast; ring
    have hlen' : j + ((l.length : ℤ) + 1) = j + 1 + l.length := by ring
    rw [hlen, hlen']
    refine ⟨fun t ht => ?_, b2⟩
    rcases le_or_gt (((j + 1 : ℤ) : ℝ) / 4) t with h2 | h2
    · exact b1 t ⟨h2, ht.2⟩
    rw [hnext] at h2
    have hτ : 4 * (t - j / 4) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have h3 := (hst t ⟨ht.1, h2.le⟩).1
    have h4 : |(∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X]).eval (4 * (t - j / 4)) -
        (a 0 : ℝ)| ≤ (T : ℝ) - |(a 0 : ℝ)| :=
      pol_near a (n + 1) _ hτ
    set P := (∑ i ∈ range (n + 2), C (a i : ℝ) * X ^ i : ℝ[X]).eval (4 * (t - j / 4)) with hP
    have hT' : 32 * ((T : ℝ) + e') < (112 + j) * S := by exact_mod_cast hT
    have h5 := abs_le.1 h4
    have h6 := abs_le.1 h3
    have h7 : P / S * S = P := div_mul_cancel₀ _ hS.ne'
    have h8 : (e' : ℝ) / S * S = e' := div_mul_cancel₀ _ hS.ne'
    have h9 : (y t) * S ≤ P + e' := by nlinarith
    have h10 : P - e' ≤ (y t) * S := by nlinarith
    have h11 := le_abs_self (a 0 : ℝ)
    have h12 := neg_abs_le (a 0 : ℝ)
    have ht1 := ht.1
    refine ⟨?_, fun h9t => ?_⟩
    · rw [← mul_lt_mul_iff_of_pos_right hS, ← abs_of_pos hS, ← abs_mul, abs_of_pos hS]
      have h13 : (112 + (j : ℝ)) * S ≤ 32 * ((7 / 2 + t / 8) * S) := by nlinarith
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have hj36 : ¬ j < 36 := fun hj36 => by
        have : (j : ℝ) + 1 ≤ 36 := by exact_mod_cast hj36
        linarith
      have htube := htube.resolve_left hj36
      constructor
      · rintro rfl
        simp only [tube, force_eq, Bool.and_eq_true, decide_eq_true_eq] at htube
        obtain ⟨c1, c2⟩ := htube
        rw [← ha0] at c1 c2
        set L := 2 * a 0 - T - e' + 2 * R with hL
        have c1' : (0 : ℝ) < L := by exact_mod_cast c1
        have c2' : ((j : ℝ) + 1) * (S * S) < 4 * (L * L) := by exact_mod_cast c2
        have c3 : √t < L / S := by
          rw [Real.sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity)]
          nlinarith [mul_pos hS hS]
        have c4 : (L : ℝ) / S ≤ y t + 1 / 2 := by
          rw [div_le_iff₀ hS, hL]
          push_cast
          linarith
        linarith
      · rintro rfl
        simp only [tube, force_eq, decide_eq_true_eq] at htube
        set U := T + e' - 2 * R with hU
        have c2' : 4 * ((U : ℝ) * U) < j * (S * S) := by exact_mod_cast htube
        have c3 : U / S < √t := by
          refine Real.lt_sqrt_of_sq_lt ?_
          rw [div_pow, div_lt_iff₀ (by positivity)]
          nlinarith [mul_pos hS hS]
        have c4 : y t - 1 / 2 ≤ (U : ℝ) / S := by
          rw [le_div_iff₀ hS, hU]
          push_cast
          linarith
        linarith

lemma aboveEnd_sound (S R j Y E : ℤ) (hS : 0 < S) (h : aboveEnd S R j Y E = true) (z : ℝ)
    (hz : |z - Y / S| ≤ E / S) : √(j / 4) + 2 * R / S < z := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [aboveEnd, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c1, c2⟩ := h
  set L := Y - E - 2 * R with hL
  have c1' : (0 : ℝ) < L := by exact_mod_cast c1
  have c2' : (j : ℝ) * (S * S) < 4 * (L * L) := by exact_mod_cast c2
  have c3 : √(j / 4) < L / S := by
    rw [Real.sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity)]
    linarith
  have c4 : (L : ℝ) / S = Y / S - E / S - 2 * R / S := by
    rw [hL]
    push_cast
    ring
  linarith [(abs_le.1 hz).1]

lemma belowEnd_sound (S R j Y E : ℤ) (hS : 0 < S) (h : belowEnd S R j Y E = true) (z : ℝ)
    (hz : |z - Y / S| ≤ E / S) : z < √(j / 4) - 2 * R / S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  simp only [belowEnd, force_eq, decide_eq_true_eq] at h
  set U := Y + E + 2 * R with hU
  have c2' : 4 * ((U : ℝ) * U) < j * (S * S) := by exact_mod_cast h
  have c3 : U / S < √(j / 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, div_lt_iff₀ (by positivity)]
    linarith
  have c4 : (U : ℝ) / S = Y / S + E / S + 2 * R / S := by
    rw [hU]
    push_cast
    ring
  linarith [(abs_le.1 hz).2]

lemma cert_sound {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (up : Bool)
    (fin : ℤ → ℤ → ℤ → ℤ → ℤ → Bool) (l : List (ℕ × ℕ)) (hl : l.length ≤ 107) (w e : ℤ)
    (hs : |s - 4 * ((w : ℝ) / 2 ^ 176)| ≤ 37 / 10 * ((e : ℝ) / 2 ^ 176))
    (hc : cert up fin l w e = true) :
    (∀ t ∈ Set.Ico (0 : ℝ) (l.length / 4), |y t| < 7 / 2 + t / 8 ∧
      (9 ≤ t → (up = true → √t - 1 / 2 < y t) ∧ (up = false → y t < √t + 1 / 2))) ∧
    ∃ Y E : ℤ, fin (2 ^ 176) (2 ^ 174) l.length Y E = true ∧
      |y (l.length / 4) - Y / ((2 ^ 176 : ℤ) : ℝ)| ≤ E / ((2 ^ 176 : ℤ) : ℝ) := by
  have hc' : run (2 ^ 176) (2 ^ 174) up (fin (2 ^ 176) (2 ^ 174)) l 0 0 w e = true := by
    simpa only [cert, force_eq, Nat.cast_pow, Nat.cast_ofNat] using hc
  have he : (0 : ℝ) ≤ (e : ℝ) / 2 ^ 176 := by linarith [(abs_nonneg _).trans hs]
  have hS : (((2 : ℤ) ^ 176 : ℤ) : ℝ) = 2 ^ 176 := by norm_num
  have := run_sound h (2 ^ 176) (2 ^ 174) (by positivity) (by norm_num) up _ l 0 0 w e le_rfl
    (by omega) (by rw [hS, Int.cast_zero, zero_div, zero_div, h.y0, sub_zero, abs_zero]; exact he)
    (by rw [hS, Int.cast_zero, zero_div, h.v0]; exact hs) hc'
  simpa only [Int.cast_zero, zero_div, zero_add] using this

lemma half_eq : 2 * (((2 : ℤ) ^ 174 : ℤ) : ℝ) / (((2 : ℤ) ^ 176 : ℤ) : ℝ) = 1 / 2 := by
  push_cast
  norm_num

lemma above_of_cert {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (l : List (ℕ × ℕ))
    (hl : l.length ≤ 107) (w e : ℤ)
    (hs : |s - 4 * ((w : ℝ) / 2 ^ 176)| ≤ 37 / 10 * ((e : ℝ) / 2 ^ 176))
    (hc : cert true aboveEnd l w e = true) (X : ℝ) (hX : (l.length : ℝ) / 4 = X) :
    (∀ t ∈ Set.Icc 9 X, √t - 1 / 2 < y t) ∧ √X + 1 / 2 < y X := by
  obtain ⟨h1, Y, E, h2, h3⟩ := cert_sound h true aboveEnd l hl w e hs hc
  have h4 := aboveEnd_sound _ _ _ Y E (by positivity) h2 _ h3
  rw [half_eq, Int.cast_natCast, hX] at h4
  refine ⟨fun t ht => ?_, h4⟩
  rcases ht.2.eq_or_lt with rfl | h5
  · linarith
  · refine ((h1 t ⟨by linarith [ht.1], ?_⟩).2 ht.1).1 rfl
    rwa [hX]

lemma below_of_cert {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (l : List (ℕ × ℕ))
    (hl : l.length ≤ 107) (w e : ℤ)
    (hs : |s - 4 * ((w : ℝ) / 2 ^ 176)| ≤ 37 / 10 * ((e : ℝ) / 2 ^ 176))
    (hc : cert false belowEnd l w e = true) (X : ℝ) (hX : (l.length : ℝ) / 4 = X) :
    (∀ t ∈ Set.Icc 9 X, y t < √t + 1 / 2) ∧ y X < √X - 1 / 2 := by
  obtain ⟨h1, Y, E, h2, h3⟩ := cert_sound h false belowEnd l hl w e hs hc
  have h4 := belowEnd_sound _ _ _ Y E (by positivity) h2 _ h3
  rw [half_eq, Int.cast_natCast, hX] at h4
  refine ⟨fun t ht => ?_, h4⟩
  rcases ht.2.eq_or_lt with rfl | h5
  · linarith
  · refine ((h1 t ⟨by linarith [ht.1], ?_⟩).2 ht.1).2 rfl
    rwa [hX]

lemma mid_of_cert {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (l : List (ℕ × ℕ))
    (hl : l.length = 36) (w e : ℤ)
    (hs : |s - 4 * ((w : ℝ) / 2 ^ 176)| ≤ 37 / 10 * ((e : ℝ) / 2 ^ 176))
    (hc : cert true midEnd l w e = true) :
    (∀ t ∈ Set.Icc 0 9, |y t| < 7 / 2 + t / 8) ∧ |y 9 - √9| < 1 / 2 := by
  obtain ⟨h1, Y, E, h2, h3⟩ := cert_sound h true midEnd l (by omega) w e hs hc
  simp only [midEnd, Bool.and_eq_true] at h2
  have h4 := belowEnd_sound _ _ _ Y E (by positivity) h2.1 _ h3
  have h5 := aboveEnd_sound _ _ _ Y E (by positivity) h2.2 _ h3
  have h6 : (l.length : ℝ) / 4 = 9 := by rw [hl]; norm_num
  rw [Int.cast_neg, mul_neg, neg_div, half_eq, Int.cast_natCast, h6] at h4 h5
  have h7 : |y 9 - √9| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨fun t ht => ?_, h7⟩
  rcases ht.2.eq_or_lt with rfl | h8
  · have h9 : √(9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h9] at h7
    have h10 := abs_lt.1 h7
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine (h1 t ⟨ht.1, ?_⟩).1
    rwa [h6]

def schedUp : List (ℕ × ℕ) :=
  [(46, 11), (45, 12), (44, 12), (43, 13), (42, 13), (41, 14), (40, 15), (38, 15), (37, 16), (36,
  17), (36, 18), (35, 18), (34, 19), (33, 20), (32, 21), (31, 21), (31, 22), (30, 23), (29, 24),
  (29, 25), (28, 26), (27, 27), (27, 28), (26, 28), (26, 29), (25, 30), (25, 31), (24, 33), (24,
  34), (23, 34), (23, 35), (22, 36), (22, 37), (22, 38), (21, 38), (21, 39), (20, 39), (20, 39),
  (20, 39), (19, 39), (19, 39), (19, 39), (19, 39), (18, 39), (18, 39), (18, 39), (17, 39), (17,
  39), (17, 39), (17, 39), (16, 39), (16, 39), (16, 39), (16, 39), (15, 39), (15, 39), (15, 39),
  (15, 39), (14, 39), (14, 39), (14, 39), (14, 39), (13, 39), (13, 39), (13, 39), (13, 39), (12,
  39), (12, 39), (12, 39), (12, 39), (11, 39), (11, 39), (11, 39), (11, 39), (10, 39), (10, 39),
  (10, 39), (10, 39), (10, 37), (10, 34), (10, 32), (9, 32), (9, 30), (9, 27), (9, 25), (9, 23),
  (9, 21), (9, 19), (9, 18), (9, 16), (9, 15), (9, 14), (9, 13), (9, 11), (9, 10), (9, 10), (9,
  9), (9, 8), (9, 8), (10, 6), (10, 5)]

def schedDown : List (ℕ × ℕ) :=
  [(58, 8), (59, 7), (60, 7), (60, 7), (60, 7), (60, 7), (58, 7), (57, 7), (55, 8), (53, 8), (50,
  9), (48, 9), (46, 10), (44, 11), (43, 11), (41, 12), (40, 13), (38, 14), (37, 14), (36, 15),
  (35, 16), (34, 17), (33, 18), (32, 19), (31, 20), (30, 20), (29, 21), (29, 22), (28, 23), (27,
  24), (26, 25), (26, 26), (25, 27), (25, 27), (24, 29), (24, 30), (23, 31), (23, 32), (22, 33),
  (22, 34), (21, 35), (21, 36), (20, 36), (20, 37), (20, 38), (19, 39), (19, 39), (18, 39), (18,
  39), (18, 39), (17, 39), (17, 39), (17, 39), (17, 39), (16, 39), (16, 39), (16, 39), (16, 39),
  (15, 39), (15, 39), (15, 39), (15, 39), (14, 39), (14, 39), (14, 39), (14, 39), (13, 39), (13,
  39), (13, 39), (13, 39), (12, 39), (12, 39), (12, 39), (12, 39), (11, 39), (11, 39), (11, 39),
  (11, 39), (10, 39), (10, 39), (10, 39), (10, 39), (10, 37), (10, 34), (10, 32), (9, 32), (9,
  29), (9, 27), (9, 25), (9, 23), (9, 21), (9, 19), (9, 18), (9, 16), (9, 15), (9, 14), (9, 12),
  (9, 11), (9, 10), (9, 10), (9, 9), (9, 8), (10, 7), (10, 6), (11, 5)]

lemma up_left_cert : cert false belowEnd schedUp
    (22134395509121890748294497332514521565909859549772210) 2 = true := by
  decide +kernel

lemma up_left {y v : ℝ → ℝ}
    (h : IsTruncated (9243754874375651183814172893 / (10 : ℝ) ^ 28) y v) :
    (∀ t ∈ Set.Icc (9 : ℝ) (101 / 4), y t < √t + 1 / 2) ∧ y (101 / 4) < √(101 / 4) - 1 / 2 :=
  below_of_cert h schedUp (by decide) _ _ (by rw [abs_le]; constructor <;> norm_num)
    up_left_cert _ (by rw [show schedUp.length = 101 from rfl]; norm_num)

lemma up_right_cert : cert true aboveEnd schedUp
    (22134395509121890748294497356459764391939372961621382) 2 = true := by
  decide +kernel

lemma up_right {y v : ℝ → ℝ}
    (h : IsTruncated (9243754874375651183814172903 / (10 : ℝ) ^ 28) y v) :
    (∀ t ∈ Set.Icc (9 : ℝ) (101 / 4), √t - 1 / 2 < y t) ∧ √(101 / 4) + 1 / 2 < y (101 / 4) :=
  above_of_cert h schedUp (by decide) _ _ (by rw [abs_le]; constructor <;> norm_num)
    up_right_cert _ (by rw [show schedUp.length = 101 from rfl]; norm_num)

lemma down_left_cert : cert true aboveEnd schedDown
    (-90800135698040115643202854399735955620497284495109829) 2 = true := by
  decide +kernel

lemma down_left {y v : ℝ → ℝ}
    (h : IsTruncated (-37919905994578783505593865671 / (10 : ℝ) ^ 28) y v) :
    (∀ t ∈ Set.Icc (9 : ℝ) (105 / 4), √t - 1 / 2 < y t) ∧ √(105 / 4) + 1 / 2 < y (105 / 4) :=
  above_of_cert h schedDown (by decide) _ _ (by rw [abs_le]; constructor <;> norm_num)
    down_left_cert _ (by rw [show schedDown.length = 105 from rfl]; norm_num)

lemma down_right_cert : cert false belowEnd schedDown
    (-90800135698040115643202854375790712794467771083260657) 2 = true := by
  decide +kernel

lemma down_right {y v : ℝ → ℝ}
    (h : IsTruncated (-37919905994578783505593865661 / (10 : ℝ) ^ 28) y v) :
    (∀ t ∈ Set.Icc (9 : ℝ) (105 / 4), y t < √t + 1 / 2) ∧ y (105 / 4) < √(105 / 4) - 1 / 2 :=
  below_of_cert h schedDown (by decide) _ _ (by rw [abs_le]; constructor <;> norm_num)
    down_right_cert _ (by rw [show schedDown.length = 105 from rfl]; norm_num)

lemma up_mid_cert : cert true midEnd (List.replicate 36 (20, 11))
    (22134395509121890748294497332514521565909859549772210) 25886749001112987472269380 = true := by
  decide +kernel

lemma up_mid {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v)
    (h1 : 9243754874375651183814172893 / (10 : ℝ) ^ 28 ≤ s)
    (h2 : s ≤ 9243754874375651183814172903 / (10 : ℝ) ^ 28) :
    (∀ t ∈ Set.Icc (0 : ℝ) 9, |y t| < 7 / 2 + t / 8) ∧ |y 9 - √9| < 1 / 2 :=
  mid_of_cert h _ (List.length_replicate ..) _ _
    (by rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith) up_mid_cert

lemma down_mid_cert : cert true midEnd (List.replicate 36 (26, 7))
    (-90800135698040115643202854399735955620497284495109829) 25886749001112987472269380 = true := by
  decide +kernel

lemma down_mid {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v)
    (h1 : -37919905994578783505593865671 / (10 : ℝ) ^ 28 ≤ s)
    (h2 : s ≤ -37919905994578783505593865661 / (10 : ℝ) ^ 28) :
    (∀ t ∈ Set.Icc (0 : ℝ) 9, |y t| < 7 / 2 + t / 8) ∧ |y 9 - √9| < 1 / 2 :=
  mid_of_cert h _ (List.length_replicate ..) _ _
    (by rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith) down_mid_cert

end Cert259630

namespace Shoot259630

open Set Filter Cert259630 OMA.S_mo_259630
open scoped Topology NNReal

noncomputable section

def fld (c t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 / c, c * ((max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1)) ^ 2 - t))

structure SolOn (T s : ℝ) (y v : ℝ → ℝ) : Prop where
  y0 : y 0 = 0
  v0 : v 0 = s
  hy : ∀ x ∈ Icc 0 T, HasDerivWithinAt y (v x) (Icc 0 T) x
  hv : ∀ x ∈ Icc 0 T, HasDerivWithinAt v
    ((max (-(7 / 2 + x / 8)) (min (7 / 2 + x / 8) (y x))) ^ 2 - x) (Icc 0 T) x

def Cross (σ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∃ x, 9 ≤ x ∧ 1 / 2 < σ * (y x - √x) ∧ ∀ t ∈ Icc 9 x, -(1 / 2) < σ * (y t - √t)

lemma fld_lip (c T t : ℝ) (hc : 0 < c) (ht : t ∈ Icc 0 T) (K : ℝ≥0)
    (hK : 1 / c + c * (7 + T / 4) ≤ K) : LipschitzWith K (fld c t) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  have hd := dist_nonneg (x := z) (y := w)
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : 0 < 1 / c := by positivity
  have h2 : 0 ≤ c * (7 + T / 4) := by positivity
  have h3 : |z.1 - w.1| ≤ dist z w := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h4 : |z.2 - w.2| ≤ dist z w := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hM : (0 : ℝ) ≤ 7 / 2 + t / 8 := by linarith [ht.1]
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [Real.dist_eq, fld, fld, ← sub_div, abs_div, abs_of_pos hc, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul (by linarith) h4 (abs_nonneg _) (by linarith)
  · rw [Real.dist_eq, fld, fld, ← mul_sub, abs_mul, abs_of_pos hc, sub_sub_sub_cancel_right,
      sq_sub_sq, abs_mul, ← mul_assoc]
    have h5 := clamp_abs (7 / 2 + t / 8) z.1 hM
    have h6 := clamp_abs (7 / 2 + t / 8) w.1 hM
    have h7 := (clamp_sub (7 / 2 + t / 8) z.1 w.1).trans h3
    have h8 := (abs_add_le (max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1))
      (max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) w.1))).trans (add_le_add h5 h6)
    have h9 := mul_le_mul_of_nonneg_left (h8.trans (by linarith [ht.2] : _ ≤ 7 + T / 4)) hc.le
    exact mul_le_mul (by linarith) h7 (abs_nonneg _) K.2

lemma exists_solOn (s T : ℝ) (hT : 0 < T) : ∃ y v, SolOn T s y v := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (7 / 2 + T / 8) ^ 2 + T := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ≥0, (T' : ℝ) = T := ⟨⟨T, hT.le⟩, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, (L : ℝ) = 2 * (|s| + T * B) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = 1 / (2 * T) + 2 * T * (7 + T / 4) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  have hs := abs_nonneg s
  have hP : IsPicardLindelof (fld (2 * T)) (⟨0, left_mem_Icc.2 hT.le⟩ : Icc (0 : ℝ) T)
      ((0 : ℝ), 2 * T * s) (L * T') 0 L K := by
    refine ⟨fun t ht => (fld_lip _ T t (by positivity) ht K hK.ge).lipschitzOnWith,
      fun z _ => ?_, fun t ht z hz => ?_, ?_⟩
    · refine Continuous.continuousOn ?_
      unfold fld
      fun_prop
    · rw [mem_closedBall_iff_norm, Prod.norm_def, max_le_iff, NNReal.coe_mul, hT', hL] at hz
      have h1 : |z.2 - 2 * T * s| ≤ 2 * (|s| + T * B) * T := hz.2
      have h2 : |2 * T * s| = 2 * T * |s| := by rw [abs_mul, abs_of_pos (by positivity)]
      have h3 := abs_sub_abs_le_abs_sub z.2 (2 * T * s)
      have hM : (0 : ℝ) ≤ 7 / 2 + t / 8 := by linarith [ht.1]
      have h4 := clamp_abs (7 / 2 + t / 8) z.1 hM
      rw [Prod.norm_def, hL]
      refine max_le ?_ ?_
      · rw [Real.norm_eq_abs, fld, abs_div, abs_of_pos (by positivity : 0 < 2 * T),
          div_le_iff₀ (by positivity)]
        nlinarith [mul_pos (mul_pos hT hT) hB0]
      · rw [Real.norm_eq_abs, fld, abs_mul, abs_of_pos (by positivity : 0 < 2 * T)]
        have h5 : |(max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1)) ^ 2 - t| ≤ B := by
          have h6 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
          have h7 : (7 / 2 + t / 8) ^ 2 ≤ (7 / 2 + T / 8) ^ 2 := by
            gcongr
            exact ht.2
          have h8 := sq_nonneg (max (-(7 / 2 + t / 8)) (min (7 / 2 + t / 8) z.1))
          have h9 := sq_nonneg (7 / 2 + T / 8)
          rw [abs_le, hB]
          constructor <;> linarith [ht.1, ht.2]
        nlinarith [mul_le_mul_of_nonneg_left h5 hT.le]
    · simp [hT', hT.le]
  obtain ⟨α, h0, hα⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hT2 : 2 * T ≠ 0 := by positivity
  refine ⟨fun t => (α t).1, fun t => (α t).2 / (2 * T), ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact congrArg Prod.fst h0
  · rw [show (α 0).2 = 2 * T * s from congrArg Prod.snd h0, mul_div_cancel_left₀ _ hT2]
  · exact hasFDerivAt_fst.comp_hasDerivWithinAt x (hα x hx)
  · exact ((hasFDerivAt_snd.comp_hasDerivWithinAt x (hα x hx)).div_const (2 * T)).congr_deriv
      (mul_div_cancel_left₀ _ hT2)

lemma SolOn.mono {T T' s : ℝ} {y v : ℝ → ℝ} (h : SolOn T s y v) (hT : T' ≤ T) :
    SolOn T' s y v :=
  ⟨h.y0, h.v0, fun x hx => (h.hy x ⟨hx.1, hx.2.trans hT⟩).mono (Icc_subset_Icc_right hT),
    fun x hx => (h.hv x ⟨hx.1, hx.2.trans hT⟩).mono (Icc_subset_Icc_right hT)⟩

lemma SolOn.dist_le {T s s' : ℝ} {y v y' v' : ℝ → ℝ} (h : SolOn T s y v) (h' : SolOn T s' y' v')
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (y t, v t) (y' t, v' t) ≤ |s - s'| * Real.exp ((8 + T / 4) * T) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = 8 + T / 4 := ⟨⟨_, by positivity⟩, rfl⟩
  have hc : ∀ {s y v}, SolOn T s y v → ContinuousOn (fun t => (y t, v t)) (Icc 0 T) :=
    fun h t ht => (h.hy t ht).continuousWithinAt.prodMk (h.hv t ht).continuousWithinAt
  have hd : ∀ {s y v}, SolOn T s y v → ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun t => (y t, v t)) (fld 1 t (y t, v t)) (Ici t) t := fun h t ht => by
    have h1 : Icc 0 T ∈ 𝓝[Ici t] t := Icc_mem_nhdsGE_of_mem ht
    have h2 := ((h.hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h1).prodMk
      ((h.hv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin h1)
    simpa only [fld, div_one, one_mul] using h2
  have key := dist_le_of_trajectories_ODE_of_mem (K := K) (v := fld 1) (s := fun _ => univ)
    (δ := |s - s'|) (fun t ht => (fld_lip 1 T t one_pos (Ico_subset_Icc_self ht) K
      (by rw [hK]; linarith)).lipschitzOnWith) (hc h) (hd h) (fun _ _ => trivial) (hc h') (hd h')
    (fun _ _ => trivial) (by simp [h.y0, h'.y0, h.v0, h'.v0, Prod.dist_eq, Real.dist_eq]) t ht
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _))
  rw [hK, sub_zero]
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

lemma exists_truncated (s : ℝ) : ∃ y v, IsTruncated s y v := by
  choose Y V h using fun n : ℕ => exists_solOn s (n + 1) (by positivity)
  have key : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n, Y ⌈t⌉₊ t = Y n t ∧ V ⌈t⌉₊ t = V n t := fun n t ht => by
    have h1 : ((⌈t⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.ceil_le.2 ht.2
    have h2 := (h ⌈t⌉₊).dist_le ((h n).mono (by linarith))
      ⟨ht.1, (Nat.le_ceil t).trans (by linarith)⟩
    rw [sub_self, abs_zero, zero_mul] at h2
    exact Prod.mk.inj (dist_le_zero.1 h2)
  have hx : ∀ x ∈ Ici (0 : ℝ), ∃ n : ℕ, x ∈ Icc (0 : ℝ) n ∧ Icc (0 : ℝ) n ∈ 𝓝[Ici 0] x :=
    fun x hx => by
    refine ⟨⌈x⌉₊ + 1, ⟨hx, ?_⟩, ?_⟩
    · push_cast
      linarith [Nat.le_ceil x]
    · rw [← Ici_inter_Iic]
      refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ?_))
      push_cast
      linarith [Nat.le_ceil x]
  refine ⟨fun t => Y ⌈t⌉₊ t, fun t => V ⌈t⌉₊ t, (h _).y0, (h _).v0, fun x h0 => ?_,
    fun x h0 => ?_⟩
  · obtain ⟨n, h1, h2⟩ := hx x h0
    simp only [(key n x h1).2]
    exact ((((h n).mono (by linarith)).hy x h1).congr (fun t ht => (key n t ht).1)
      (key n x h1).1).mono_of_mem_nhdsWithin h2
  · obtain ⟨n, h1, h2⟩ := hx x h0
    simp only [(key n x h1).1]
    exact ((((h n).mono (by linarith)).hv x h1).congr (fun t ht => (key n t ht).2)
      (key n x h1).2).mono_of_mem_nhdsWithin h2

lemma toSolOn {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (T : ℝ) : SolOn T s y v :=
  ⟨h.y0, h.v0, fun x hx => (h.hy x hx.1).mono Icc_subset_Ici_self,
    fun x hx => (h.hv x hx.1).mono Icc_subset_Ici_self⟩

lemma contOn {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) :
    ContinuousOn (fun t => y t - √t) (Ici 0) :=
  ContinuousOn.sub (fun x hx => (h.hy x hx).continuousWithinAt) Real.continuous_sqrt.continuousOn

lemma isOpen_cross {σ : ℝ} (hσ : |σ| = 1) {y v : ℝ → ℝ → ℝ}
    (h : ∀ s, IsTruncated s (y s) (v s)) : IsOpen {s | Cross σ (y s)} := by
  rw [Metric.isOpen_iff]
  rintro s ⟨x, hx, h1, h2⟩
  have h3 : ContinuousOn (fun t => σ * (y s t - √t)) (Icc 9 x) :=
    ((contOn (h s)).mono fun t ht => (by norm_num : (0 : ℝ) ≤ 9).trans ht.1).const_mul σ
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨9, le_rfl, hx⟩ h3
  have h4 := h2 t₀ ht₀
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (σ * (y s x - √x) - 1 / 2) (σ * (y s t₀ - √t₀) + 1 / 2) :=
    ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ σ * (y s x - √x) - 1 / 2 := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ σ * (y s t₀ - √t₀) + 1 / 2 := hδ ▸ min_le_right _ _
  have hE := Real.exp_pos ((8 + x / 4) * x)
  refine ⟨δ / Real.exp ((8 + x / 4) * x), by positivity, fun r hr => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hE] at hr
  have h5 : ∀ t ∈ Icc 0 x, |σ * (y r t - √t) - σ * (y s t - √t)| < δ := fun t ht => by
    rw [← mul_sub, abs_mul, hσ, one_mul, sub_sub_sub_cancel_right, ← Real.dist_eq]
    have h6 := (toSolOn (h r) x).dist_le (toSolOn (h s) x) ht
    rw [Prod.dist_eq] at h6
    exact ((le_max_left _ _).trans h6).trans_lt hr
  refine ⟨x, hx, ?_, fun t ht => ?_⟩
  · linarith [(abs_lt.1 (h5 x ⟨by linarith, le_rfl⟩)).1]
  · have h6 : σ * (y s t₀ - √t₀) ≤ σ * (y s t - √t) := hmin ht
    linarith [(abs_lt.1 (h5 t ⟨by linarith [ht.1], ht.2⟩)).1]

lemma cross_disjoint {σ : ℝ} {y : ℝ → ℝ} (h : Cross σ y) (h' : Cross (-σ) y) : False := by
  obtain ⟨x, hx, h1, h2⟩ := h
  obtain ⟨x', hx', h1', h2'⟩ := h'
  rcases le_total x x' with h3 | h3
  · linarith [h2' x ⟨hx, h3⟩]
  · linarith [h2 x' ⟨hx', h3⟩]

lemma cross_of_touch {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v)
    {t₀ : ℝ} (ht₀ : 9 < t₀) (h1 : σ * (y t₀ - √t₀) = 1 / 2)
    (h2 : ∀ t ∈ Ico 9 t₀, |y t - √t| < 1 / 2) : Cross σ y := by
  have hle : ∀ t ∈ Ico 9 t₀, |σ * (y t - √t)| < 1 / 2 := fun t ht => by
    rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
    exact h2 t ht
  have hg : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => σ * (y t - √t)) (σ * (v t - (2 * √t)⁻¹)) t :=
    fun t ht => by
    simpa only [one_div] using (((h.hy t ht.le).hasDerivAt (Ici_mem_nhds ht)).fun_sub
      (Real.hasDerivAt_sqrt ht.ne')).const_mul σ
  have hpos : 0 < t₀ := by linarith
  have hq : 3 < √t₀ := Real.lt_sqrt_of_sq_lt (by linarith)
  have hqq : √t₀ ^ 2 = t₀ := Real.sq_sqrt hpos.le
  have hV : HasDerivAt (fun t => σ * (v t - (2 * √t)⁻¹)) _ t₀ :=
    (((h.hv t₀ hpos.le).hasDerivAt (Ici_mem_nhds hpos)).sub
      (((Real.hasDerivAt_sqrt hpos.ne').const_mul 2).fun_inv (by positivity))).const_mul σ
  have hc : |y t₀| ≤ 7 / 2 + t₀ / 8 := by
    rw [abs_le]
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [sq_nonneg (√t₀ - 4)]
  rw [clamp_eq _ _ hc] at hV
  obtain ⟨p, hp⟩ : ∃ p, p = 2 * (1 / (2 * √t₀)) / (2 * √t₀) ^ 2 := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one (by positivity), mul_one_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos (by linarith : 0 < √t₀) (by linarith : 0 < √t₀))
      (by linarith : 0 < √t₀ - 3)]
  have hD : 0 < σ * (y t₀ ^ 2 - t₀ - -(2 * (1 / (2 * √t₀))) / (2 * √t₀) ^ 2) := by
    rw [neg_div, ← hp]
    rcases hσ with rfl | rfl
    · have h3 : y t₀ = √t₀ + 1 / 2 := by linarith
      rw [h3]
      nlinarith
    · have h3 : y t₀ = √t₀ - 1 / 2 := by linarith
      rw [h3]
      nlinarith
  have hV0 : 0 ≤ σ * (v t₀ - (2 * √t₀)⁻¹) := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hg t₀ hpos)).mono_left
      (nhdsLT_le_nhdsNE t₀)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
    rw [slope_def_field, h1]
    exact div_nonneg_of_nonpos (by linarith [(abs_lt.1 (hle t ⟨ht.1.le, ht.2⟩)).2])
      (by linarith [ht.2])
  have hev : ∀ᶠ t in 𝓝[>] t₀, 0 < σ * (v t - (2 * √t)⁻¹) := by
    filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hV).mono_left
      (nhdsGT_le_nhdsNE t₀)).eventually (lt_mem_nhds hD),
      self_mem_nhdsWithin] with t ht ht'
    rw [slope_def_field] at ht
    linarith [(div_pos_iff_of_pos_right (sub_pos.2 ht')).1 ht]
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨x, hx, hxb⟩ := exists_between (show t₀ < b from hb)
  have hmono : StrictMonoOn (fun t => σ * (y t - √t)) (Icc t₀ x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hg t (hpos.trans_le ht.1)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hg t (hpos.trans ht.1)).deriv]
    exact hb' ⟨ht.1, ht.2.trans hxb⟩
  refine ⟨x, by linarith, ?_, fun t ht => ?_⟩
  · rw [← h1]
    exact hmono (left_mem_Icc.2 hx.le) (right_mem_Icc.2 hx.le) hx
  · rcases lt_or_ge t t₀ with h3 | h3
    · exact (abs_lt.1 (hle t ⟨ht.1, h3⟩)).1
    · have h4 := hmono.monotoneOn (left_mem_Icc.2 hx.le) ⟨h3, ht.2⟩ h3
      simp only [h1] at h4
      linarith

lemma in_tube {s : ℝ} {y v : ℝ → ℝ} (h : IsTruncated s y v) (h9 : |y 9 - √9| < 1 / 2)
    (h1 : ¬ Cross 1 y) (h2 : ¬ Cross (-1) y) (t : ℝ) (ht : 9 ≤ t) : |y t - √t| < 1 / 2 := by
  by_contra hcon
  have hcont : ContinuousOn (fun t => |y t - √t|) (Icc 9 t) :=
    ((contOn h).mono fun r hr => (by norm_num : (0 : ℝ) ≤ 9).trans hr.1).abs
  obtain ⟨t₀, ⟨ht₀, h3⟩, hmin⟩ := (isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (1 / 2 : ℝ))))
    inter_subset_left).exists_isLeast ⟨t, ⟨ht, le_rfl⟩, not_lt.1 hcon⟩
  have h3 : 1 / 2 ≤ |y t₀ - √t₀| := h3
  have h4 : ∀ r ∈ Ico 9 t₀, |y r - √r| < 1 / 2 := fun r hr => by
    by_contra h5
    exact absurd (hmin ⟨⟨hr.1, hr.2.le.trans ht₀.2⟩, not_lt.1 h5⟩) (not_le.2 hr.2)
  have h5 : 9 < t₀ := ht₀.1.lt_of_ne fun h6 => by
    rw [← h6] at h3
    exact absurd h9 (not_lt.2 h3)
  have h6 : |y t₀ - √t₀| ≤ 1 / 2 := by
    refine le_of_tendsto (Tendsto.mono_left (hcont t₀ ht₀) (nhdsWithin_le_iff.2
      (mem_of_superset (Ioo_mem_nhdsLT h5) fun r hr => ⟨hr.1.le, hr.2.le.trans ht₀.2⟩))) ?_
    filter_upwards [Ioo_mem_nhdsLT h5] with r hr
    exact (h4 r ⟨hr.1.le, hr.2⟩).le
  rcases abs_choice (y t₀ - √t₀) with h7 | h7
  · exact h1 (cross_of_touch (Or.inl rfl) h h5 (by linarith) h4)
  · exact h2 (cross_of_touch (Or.inr rfl) h h5 (by linarith) h4)

lemma exists_sol {a b σ : ℝ} (hab : a ≤ b) (hσ : σ = 1 ∨ σ = -1)
    (ha : ∀ y v, IsTruncated a y v → Cross σ y) (hb : ∀ y v, IsTruncated b y v → Cross (-σ) y)
    (hm : ∀ s y v, IsTruncated s y v → a ≤ s → s ≤ b →
      (∀ t ∈ Icc (0 : ℝ) 9, |y t| < 7 / 2 + t / 8) ∧ |y 9 - √9| < 1 / 2) :
    ∃ slope y v, a < slope ∧ slope < b ∧ IsPainleveSolution slope y v := by
  choose y v h using exists_truncated
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨s, hs, h1, h2⟩ : ∃ s ∈ Icc a b, ¬ Cross σ (y s) ∧ ¬ Cross (-σ) (y s) := by
    by_contra! hcon
    obtain ⟨s, -, h1, h2⟩ := isPreconnected_Icc _ _ (isOpen_cross hσ1 h)
      (isOpen_cross (by rwa [abs_neg]) h) (fun s hs => or_iff_not_imp_left.2 (hcon s hs))
      ⟨a, left_mem_Icc.2 hab, ha _ _ (h a)⟩ ⟨b, right_mem_Icc.2 hab, hb _ _ (h b)⟩
    exact cross_disjoint h1 h2
  obtain ⟨hm1, hm2⟩ := hm s _ _ (h s) hs.1 hs.2
  have htube : ∀ t, 9 ≤ t → |y s t - √t| < 1 / 2 := by
    rcases hσ with rfl | rfl
    · exact in_tube (h s) hm2 h1 h2
    · exact in_tube (h s) hm2 (by rwa [neg_neg] at h2) h1
  have hc : ∀ t ∈ Ici (0 : ℝ), |y s t| ≤ 7 / 2 + t / 8 := fun t ht => by
    rcases le_total t 9 with h3 | h3
    · exact (hm1 t ⟨ht, h3⟩).le
    · have h4 := abs_lt.1 (htube t h3)
      have h5 := Real.sq_sqrt ht
      have h6 := Real.sqrt_nonneg t
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (√t - 4)]
  refine ⟨s, y s, v s, hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_, (h s).y0, (h s).v0,
    fun x hx => ⟨(h s).hy x hx, ?_⟩, ?_⟩
  · rintro rfl
    exact h1 (ha _ _ (h _))
  · rintro rfl
    exact h2 (hb _ _ (h _))
  · have h3 := (h s).hv x hx
    rwa [clamp_eq _ _ (hc x hx)] at h3
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop)
    filter_upwards [eventually_ge_atTop 9] with x hx
    have h3 : 0 < √x := Real.sqrt_pos.2 (by linarith)
    rw [div_sub_one h3.ne', Real.norm_eq_abs, abs_div, abs_of_pos h3]
    gcongr
    exact (htube x hx).le

lemma cross_pos {y : ℝ → ℝ} {X : ℝ} (hX : 9 ≤ X)
    (h : (∀ t ∈ Icc 9 X, √t - 1 / 2 < y t) ∧ √X + 1 / 2 < y X) : Cross 1 y :=
  ⟨X, hX, by linarith [h.2], fun t ht => by linarith [h.1 t ht]⟩

lemma cross_neg {y : ℝ → ℝ} {X : ℝ} (hX : 9 ≤ X)
    (h : (∀ t ∈ Icc 9 X, y t < √t + 1 / 2) ∧ y X < √X - 1 / 2) : Cross (-1) y :=
  ⟨X, hX, by linarith [h.2], fun t ht => by linarith [h.1 t ht]⟩

end

end Shoot259630

theorem OMA.solution : type_of% @OMA.S_mo_259630.main := by
  exact ⟨Shoot259630.exists_sol (σ := -1) (by gcongr; norm_num) (Or.inr rfl)
      (fun _ _ h => Shoot259630.cross_neg (by norm_num) (Cert259630.up_left h))
      (fun _ _ h => (neg_neg (1 : ℝ)).symm ▸
        Shoot259630.cross_pos (by norm_num) (Cert259630.up_right h))
      (fun _ _ _ h => Cert259630.up_mid h),
    Shoot259630.exists_sol (σ := 1) (by gcongr; norm_num) (Or.inl rfl)
      (fun _ _ h => Shoot259630.cross_pos (by norm_num) (Cert259630.down_left h))
      (fun _ _ h => Shoot259630.cross_neg (by norm_num) (Cert259630.down_right h))
      (fun _ _ _ h => Cert259630.down_mid h)⟩
