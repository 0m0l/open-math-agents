import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1
import Mathlib

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R3 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1
-- Credit: @chunter18

/-!
# Odd-order Cesàro Chowla from the dilation law and a prime/semiprime comparison at one size

Write `A_c(N) = (1/N) ∑_{n ≤ N} λ(n) ∏_{i<k} λ(n + c g_i)` (`k` even: an odd number of points,
any shifts). Two earlier routes need a statement linking different scales: window smoothing
(`R1.H3.R1.H1.R1`) or "no bumps" (`R1.H3.R1.H1.R2`). The merged `R1.H3.R2` avoids them, but needs
the correlations to be nearly equal for steps in the same residue class, pointwise. Here that
pointwise hypothesis is replaced by an averaged comparison between primes and products of two
primes **of the same size**, the kind of statement the Green–Tao–Ziegler uniformity of the
W-tricked von Mangoldt function and Turán–Kubilius give at each scale.

* `H1` (the dilation law at every scale): word for word `H2` of the merged `R1.H3.R2`. For every
  prime `p`, the correlation with shifts `p g` restricted to multiples of `p` carries a `1/p`
  share. With the exact identity this is `A_{ap}(pM) + A_a(M) → 0`.
* `H2` (prime/semiprime comparison at one size): for a window `Q` of small primes and the prime
  windows `P(Y) = (Y, Y + Y/T]`,
  `avg_{p ∈ P(X)} A_p(N) ≈ avg_{q ∈ Q} avg_{r ∈ P(X/q)} A_{qr}(N)` for large `X` and all large `N`.
  The steps `p` and `qr` have the same size, and `λ(p) = -1`, `λ(qr) = +1`.
* `H3` (prime number theorem in short intervals): `(Y, Y + Y/T]` contains a prime for large `Y`.

`main` proves:
1. from `H1` and the exact dilation identity, `A_a(⌊N/p⌋) + A_{ap}(N) → 0` for all `a`, `p`;
2. with `N = M X`: `avg_p A_p(N) ≈ -avg_p A_1(⌊N/p⌋)` and
   `avg_{q,r} A_{qr}(N) ≈ -avg_{q,r} A_q(⌊N/r⌋) ≈ avg_{q,r} A_1(⌊⌊N/r⌋/q⌋)`;
3. every scale here lies in `[M/(1 + 1/T) - 2, M]`, so by the Lipschitz bound each of these is
   within `4η` of `A_1(M)`. `H2` then gives `-A_1(M) ≈ A_1(M)`, so `|A_1(M)| ≤ 6η`.

So for an odd number of points the only hypothesis that is not standard machinery is the dilation
law `H1` at every scale. A correlation concentrated on sparse windows of scales must break exactly
this law, along the diagonal `N/p ≈` the bump.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R3

open Filter Topology

/-- Dilation input at every scale: for an odd number of points and every prime `p`, the
correlation with shifts `p g` restricted to `n ≡ 0 (mod p)` carries a `1/p` share. -/
def H1 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ p : ℕ, p.Prime →
    Tendsto
      (fun M : ℕ ↦
        (∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / ((p * M : ℕ) : ℝ) -
        (∑ n ∈ Finset.Icc 1 (p * M),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) /
          ((p : ℝ) * ((p * M : ℕ) : ℝ)))
      atTop (𝓝 0)


/-- Prime/semiprime comparison at one size: for a window `Q` of small primes and the prime windows
`P(Y) = (Y, Y + Y/T]`, the `1/p`-weighted average of `A_p(N)` over `p ∈ P(X)` is close to the
average of `A_{qr}(N)` over `q ∈ Q`, `r ∈ P(X/q)`. -/
def H2 : Prop := ∀ k : ℕ, Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 1 ≤ T → ∃ L₁ : ℕ, ∀ H₁ : ℕ, L₁ ≤ H₁ → ∃ L₂ : ℕ, ∀ H₂ : ℕ, L₂ ≤ H₂ →
      ∃ L₃ : ℕ, ∀ X : ℕ, L₃ ≤ X → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        |(∑ p ∈ (Finset.Ioc X (X + X / T)).filter Nat.Prime,
            ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * g i) : ℝ)) / (N : ℝ)) / p) /
            (∑ p ∈ (Finset.Ioc X (X + X / T)).filter Nat.Prime, 1 / (p : ℝ)) -
          (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime,
            ((∑ r ∈ (Finset.Ioc (X / q) (X / q + X / q / T)).filter Nat.Prime,
              ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) *
                ∏ i : Fin k, (ArithmeticFunction.liouville (n + (q * r) * g i) : ℝ)) / (N : ℝ)) / r) /
              (∑ r ∈ (Finset.Ioc (X / q) (X / q + X / q / T)).filter Nat.Prime, 1 / (r : ℝ))) / q) /
            (∑ q ∈ (Finset.Ioc H₁ H₂).filter Nat.Prime, 1 / (q : ℝ))| ≤ ε

/-- The prime number theorem in short intervals: `(Y, Y + Y/T]` contains a prime for large `Y`. -/
def H3 : Prop := ∀ T : ℕ, 1 ≤ T → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    ∃ p : ℕ, p.Prime ∧ Y < p ∧ p ≤ Y + Y / T

/-- Finitely many eventual thresholds can be taken uniform. -/
lemma finset_uniform {α : Type*} (S : Finset α) (Q : α → ℕ → Prop)
    (h : ∀ a ∈ S, ∃ L : ℕ, ∀ H : ℕ, L ≤ H → Q a H) :
    ∃ L : ℕ, ∀ a ∈ S, ∀ H : ℕ, L ≤ H → Q a H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨L1, h1⟩ := h a (Finset.mem_insert_self a S)
    obtain ⟨L2, h2⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨max L1 L2, fun b hb H hH => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h1 H (le_trans (le_max_left _ _) hH)
    · exact h2 b hb H (le_trans (le_max_right _ _) hH)

/-- Weighted averages split over sums. -/
lemma wavg_add (S : Finset ℕ) (F G : ℕ → ℝ) (W : ℝ) :
    (∑ p ∈ S, (F p + G p) / p) / W = (∑ p ∈ S, F p / p) / W + (∑ p ∈ S, G p / p) / W := by
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun p _ => add_div _ _ _)

/-- The weighted average of a constant. -/
lemma wavg_const (S : Finset ℕ) (c : ℝ) (hW : (∑ p ∈ S, 1 / (p : ℝ)) ≠ 0) :
    (∑ p ∈ S, c / p) / (∑ p ∈ S, 1 / (p : ℝ)) = c := by
  have : ∑ p ∈ S, c / (p : ℝ) = c * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  rw [this, mul_div_assoc, div_self hW, mul_one]

/-- `|avg F| ≤ avg |F|`. -/
lemma abs_wavg_le (S : Finset ℕ) (F : ℕ → ℝ) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤
      (∑ p ∈ S, |F p| / p) / (∑ p ∈ S, 1 / (p : ℝ)) := by
  have hW : 0 ≤ ∑ p ∈ S, 1 / (p : ℝ) := Finset.sum_nonneg (fun p _ => by positivity)
  rw [abs_div, abs_of_nonneg hW]
  apply div_le_div_of_nonneg_right _ hW
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl (fun p _ => by rw [abs_div, Nat.abs_cast])

/-- A pointwise bound passes to the weighted average. -/
lemma wavg_le (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, F p ≤ c) :
    (∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) ≤ c := by
  rw [div_le_iff₀ hW, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have h1 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_right (hF p hp) h1
  calc F p / p = F p * (1 / p) := by ring
    _ ≤ c * (1 / p) := this

/-- A prime window `(H, 2H]` is nonempty (Bertrand). -/
lemma primes_nonempty {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    ((Finset.Ioc H H').filter Nat.Prime).Nonempty := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul H (by omega)
  exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_trans hle hH'⟩, hp⟩⟩

lemma wsum_pos {H H' : ℕ} (hH : 1 ≤ H) (hH' : 2 * H ≤ H') :
    0 < ∑ p ∈ (Finset.Ioc H H').filter Nat.Prime, 1 / (p : ℝ) := by
  apply Finset.sum_pos _ (primes_nonempty hH hH')
  intro p hp
  have := (Finset.mem_filter.mp hp).2.pos
  positivity

/-- `λ(p m) = -λ(m)` for a prime `p`. -/
lemma liouville_prime_mul {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (ArithmeticFunction.liouville (p * m) : ℝ) = -(ArithmeticFunction.liouville m : ℝ) := by
  rw [ArithmeticFunction.liouville_apply_mul,
    ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
  push_cast
  ring

/-- `|λ(n)| ≤ 1`. -/
lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ArithmeticFunction.liouville_apply hn.ne']
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]

/-- Each term of a correlation sum has absolute value at most `1`. -/
lemma abs_term_le_one {k : ℕ} (s : Fin k → ℕ) (n : ℕ) :
    |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 := by
  rw [abs_mul, Finset.abs_prod]
  have h1 := abs_liouville_le_one n
  have h2 : ∏ i : Fin k, |(ArithmeticFunction.liouville (n + s i) : ℝ)| ≤ 1 :=
    Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_liouville_le_one _)
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
    _ = 1 := one_mul 1

/-- Partial sums of a sequence bounded by `1` grow by at most `1` per step. -/
lemma abs_sum_Icc_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (N d : ℕ) :
    |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
    calc |∑ n ∈ Finset.Icc 1 (N + d), f n + f (N + d + 1) - ∑ n ∈ Finset.Icc 1 N, f n|
        = |(∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n) + f (N + d + 1)| := by
          ring_nf
      _ ≤ |∑ n ∈ Finset.Icc 1 (N + d), f n - ∑ n ∈ Finset.Icc 1 N, f n| + |f (N + d + 1)| :=
          abs_add_le _ _
      _ ≤ d + 1 := add_le_add ih (hf _)
      _ = ((d + 1 : ℕ) : ℝ) := by push_cast; ring

/-- Lipschitz bound for Cesàro averages of a sequence bounded by `1`. -/
lemma abs_avg_sub_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {N N' : ℕ} (hNN : N ≤ N') (hN : 0 < N) :
    |(∑ n ∈ Finset.Icc 1 N', f n) / (N' : ℝ) - (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)| ≤
      2 * ((N' : ℝ) - N) / N' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN'r : (0 : ℝ) < ((N + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + d by omega)
  set S := ∑ n ∈ Finset.Icc 1 N, f n with hS
  set S' := ∑ n ∈ Finset.Icc 1 (N + d), f n with hS'
  have hdiff : |S' - S| ≤ d := abs_sum_Icc_sub_le f hf N d
  have hSN : |S| ≤ N := by
    have := abs_sum_Icc_sub_le f hf 0 N
    simpa using this
  have hcast : ((N + d : ℕ) : ℝ) = (N : ℝ) + d := by push_cast; ring
  rw [div_sub_div _ _ hN'r.ne' hNr.ne', abs_div, abs_of_pos (mul_pos hN'r hNr),
    div_le_div_iff₀ (mul_pos hN'r hNr) hN'r, hcast]
  have key : S' * N - ((N : ℝ) + d) * S = (S' - S) * N - d * S := by ring
  rw [key]
  have h1 : |(S' - S) * N| ≤ d * N := by
    rw [abs_mul, abs_of_pos hNr]
    exact mul_le_mul_of_nonneg_right hdiff hNr.le
  have h2 : |(d : ℝ) * S| ≤ d * N := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    exact mul_le_mul_of_nonneg_left hSN (Nat.cast_nonneg d)
  have h3 := abs_sub _ _ |>.trans (add_le_add h1 h2)
  have hpos : (0 : ℝ) ≤ (N : ℝ) + d := by positivity
  calc |(S' - S) * N - d * S| * ((N : ℝ) + d) ≤ (d * N + d * N) * ((N : ℝ) + d) :=
        mul_le_mul_of_nonneg_right h3 hpos
    _ = 2 * ((N : ℝ) + d - N) * (((N : ℝ) + d) * N) := by ring

/-- The exact dilation identity for an odd number of points. -/
lemma dilation_identity {k : ℕ} (hk : Even k) (s : Fin k → ℕ) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * s i) : ℝ) =
      -∑ m ∈ Finset.Icc 1 M,
        (ArithmeticFunction.liouville m : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
  have hset : (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n) =
      (Finset.Icc 1 M).map ⟨(p * ·), mul_right_injective₀ hp.ne_zero⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at h1
        · exact hm
      · exact Nat.le_of_mul_le_mul_left h2 hp.pos
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.ne_zero (by omega)),
        Nat.mul_le_mul_left p h2⟩, dvd_mul_right p m⟩
  rw [hset, Finset.sum_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Function.Embedding.coeFn_mk]
  have hprod : ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * s i) : ℝ) =
      ∏ i : Fin k, (ArithmeticFunction.liouville (m + s i) : ℝ) := by
    simp_rw [← mul_add, liouville_prime_mul hp]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hk.neg_one_pow, one_mul]
  rw [hprod, liouville_prime_mul hp]
  ring



/-- Partial sums of a sequence bounded by `1` are at most `M` in absolute value. -/
lemma abs_sum_Icc_le (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (M : ℕ) :
    |∑ n ∈ Finset.Icc 1 M, f n| ≤ M := by
  have h := abs_sum_Icc_sub_le f hf 0 M
  simpa using h


/-- The two orders of a weighted double average agree. -/
lemma wavg_swap (P Q : Finset ℕ) (f : ℕ → ℕ → ℝ) (WP WQ : ℝ) :
    (∑ q ∈ Q, ((∑ p ∈ P, f q p / p) / WP) / q) / WQ =
      (∑ p ∈ P, ((∑ q ∈ Q, f q p / q) / WQ) / p) / WP := by
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- A pointwise bound on `|F|` bounds the absolute value of the weighted average. -/
lemma abs_wavg_le_of (S : Finset ℕ) (F : ℕ → ℝ) (c : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, |F p| ≤ c) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ))| ≤ c :=
  (abs_wavg_le S F).trans (wavg_le S (fun p => |F p|) c hW hF)


lemma wsum_pos_of_nonempty (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (hne : S.Nonempty) :
    0 < ∑ p ∈ S, 1 / (p : ℝ) := by
  apply Finset.sum_pos _ hne
  intro p hp
  have := (hS p hp).pos
  positivity

/-- A pointwise bound `|F p - c| ≤ e` passes to the weighted average. -/
lemma wavg_near (S : Finset ℕ) (F : ℕ → ℝ) (c e : ℝ) (hW : 0 < ∑ p ∈ S, 1 / (p : ℝ))
    (hF : ∀ p ∈ S, |F p - c| ≤ e) :
    |(∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) - c| ≤ e := by
  have h := abs_wavg_le_of S (fun p => F p - c) e hW hF
  have e1 : ∑ p ∈ S, (F p - c) / p = ∑ p ∈ S, F p / p - c * ∑ p ∈ S, 1 / (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have e2 : (∑ p ∈ S, (F p - c) / p) / (∑ p ∈ S, 1 / (p : ℝ)) =
      (∑ p ∈ S, F p / p) / (∑ p ∈ S, 1 / (p : ℝ)) - c := by
    rw [e1, sub_div, mul_div_assoc, div_self hW.ne', mul_one]
  rw [e2] at h
  exact h

/-- Averages at two close scales are close. -/
lemma scale_close (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    (θ : ℝ) (hθ : (M : ℝ) - m ≤ θ * M) :
    |(∑ n ∈ Finset.Icc 1 m, f n) / (m : ℝ) - (∑ n ∈ Finset.Icc 1 M, f n) / (M : ℝ)| ≤ 2 * θ := by
  have h := abs_avg_sub_le f hf hmM (by omega)
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [abs_sub_comm]
  calc _ ≤ 2 * ((M : ℝ) - m) / M := h
    _ ≤ 2 * θ := by rw [div_le_iff₀ hM]; nlinarith

/-- If `M X < (m + 1) d` with `d ≤ X (1 + 1/T)`, then `M - m ≤ 1 + (M + 1) η`. -/
lemma size_bound {M X m d T η : ℝ} (hX : 0 < X) (hT : 0 < T) (hTη : 1 / T ≤ η)
    (hlt : M * X < (m + 1) * d) (hd : d ≤ X + X / T) (hmM : m ≤ M) (hm0 : 0 ≤ m) :
    M - m ≤ 1 + (M + 1) * η := by
  have h1 : M * X < (m + 1) * (X + X / T) :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hd (by linarith))
  have h2 : M < (m + 1) * (1 + 1 / T) := by
    have e : (m + 1) * (X + X / T) = ((m + 1) * (1 + 1 / T)) * X := by field_simp
    rw [e] at h1
    exact lt_of_mul_lt_mul_right h1 hX.le
  have h3 : (m + 1) * (1 / T) ≤ (M + 1) * η :=
    mul_le_mul (by linarith) hTη (by positivity) (by linarith)
  have e2 : (m + 1) * (1 + 1 / T) = (m + 1) + (m + 1) * (1 / T) := by ring
  linarith

lemma tendsto_div_nat {r : ℕ} (hr : 0 < r) : Tendsto (fun N : ℕ => N / r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b * r, fun a ha => (Nat.le_div_iff_mul_le hr).mpr ha⟩

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1.H1 := by
  intro hdil hcmp hpnt k _hk hke g hg hpos
  set S : ℕ → ℕ → ℝ := fun c M => ∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ) with hS
  set A : ℕ → ℕ → ℝ := fun c N => S c N / N with hA
  have hterm : ∀ c n, |(ArithmeticFunction.liouville n : ℝ) *
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)| ≤ 1 :=
    fun c n => abs_term_le_one (fun i => c * g i) n
  -- step 1: the dilation law at multiples of `p`, then at every scale
  have hdil1 : ∀ a : ℕ, 1 ≤ a → ∀ p : ℕ, p.Prime →
      Tendsto (fun M : ℕ => A a M + A (a * p) (p * M)) atTop (𝓝 0) := by
    intro a ha p hp
    have hga : StrictMono (fun i => a * g i) := fun i j hij =>
      Nat.mul_lt_mul_of_pos_left (hg hij) (by omega)
    have hposa : ∀ i, 0 < a * g i := fun i => Nat.mul_pos (by omega) (hpos i)
    have h0 := hdil k hke (fun i => a * g i) hga hposa p hp
    beta_reduce at h0
    have h := h0.const_mul (-(p : ℝ))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have e1 : ∑ n ∈ (Finset.Icc 1 (p * M)).filter (fun n => p ∣ n),
        (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (a * g i)) : ℝ) = -S a M :=
      dilation_identity hke (fun i => a * g i) hp M
    have e2 : ∑ n ∈ Finset.Icc 1 (p * M), (ArithmeticFunction.liouville n : ℝ) *
          ∏ i : Fin k, (ArithmeticFunction.liouville (n + p * (a * g i)) : ℝ) =
        S (a * p) (p * M) := by
      simp only [hS]
      apply Finset.sum_congr rfl
      intro n _
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [show p * (a * g i) = a * p * g i by ring]
    rw [e1, e2]
    simp only [hA]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    push_cast
    field_simp
    ring
  have hdilN : ∀ a : ℕ, 1 ≤ a → ∀ p : ℕ, p.Prime →
      Tendsto (fun N : ℕ => A a (N / p) + A (a * p) N) atTop (𝓝 0) := by
    intro a ha p hp
    have h1 := (hdil1 a ha p hp).comp (tendsto_div_nat hp.pos)
    have h2 : Tendsto (fun N : ℕ => A (a * p) N - A (a * p) (p * (N / p))) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ (tendsto_const_div_atTop_nhds_zero_nat (2 * (p : ℝ)))
      filter_upwards [eventually_ge_atTop p] with N hN
      have hle : p * (N / p) ≤ N := Nat.mul_div_le N p
      have hpos' : 0 < p * (N / p) := Nat.mul_pos hp.pos (Nat.div_pos hN hp.pos)
      have hb := abs_avg_sub_le _ (hterm (a * p)) hle hpos'
      have hNr : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hp.pos hN)
      have hlt : (N : ℝ) - ((p * (N / p) : ℕ) : ℝ) ≤ p := by
        have h3 := Nat.lt_div_mul_add (a := N) hp.pos
        have h' : N ≤ p * (N / p) + p := by rw [mul_comm]; omega
        have : (N : ℝ) ≤ ((p * (N / p) : ℕ) : ℝ) + p := by exact_mod_cast h'
        linarith
      rw [Real.norm_eq_abs]
      calc |A (a * p) N - A (a * p) (p * (N / p))|
          ≤ 2 * ((N : ℝ) - ((p * (N / p) : ℕ) : ℝ)) / N := hb
        _ ≤ 2 * p / N := by
            apply div_le_div_of_nonneg_right _ hNr.le
            linarith
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr (fun N => ?_)
    simp only [Function.comp_apply]
    ring
  -- the target, in terms of `A 1`
  have hA1 : ∀ M : ℕ, (∑ n ∈ Finset.Icc 1 M,
      (ArithmeticFunction.liouville n : ℝ) *
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (M : ℝ) = A 1 M := by
    intro M
    show _ = S 1 M / (M : ℝ)
    simp only [hS, one_mul]
  simp_rw [hA1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (ε / 10) (1 / 10) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hηε : η ≤ ε / 10 := min_le_left _ _
  have hη1 : η ≤ 1 / 10 := min_le_right _ _
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / η)
  have hT0 : (0 : ℝ) < T := lt_trans (by positivity) hT
  have hT1 : 1 ≤ T := by
    have : 0 < T := by exact_mod_cast hT0
    omega
  have hTη : 1 / (T : ℝ) ≤ η := by
    rw [div_le_iff₀ hT0]
    rw [div_lt_iff₀ hη0] at hT
    linarith
  -- step 2: windows
  obtain ⟨L₁, hL₁⟩ := hcmp k hke g hg hpos η hη0 T hT1
  set H₁ := max L₁ 1 with hH₁
  have hH₁1 : 1 ≤ H₁ := le_max_right _ _
  obtain ⟨L₂, hL₂⟩ := hL₁ H₁ (le_max_left _ _)
  set H₂ := max L₂ (2 * H₁) with hH₂
  have hH₂H₁ : 2 * H₁ ≤ H₂ := le_max_right _ _
  have hH₂1 : 1 ≤ H₂ := by omega
  obtain ⟨L₃, hL₃⟩ := hL₂ H₂ (le_max_left _ _)
  obtain ⟨Y₀, hY₀⟩ := hpnt T hT1
  set X := max L₃ (H₂ * (Y₀ + 1)) with hX
  have hXY : H₂ * (Y₀ + 1) ≤ X := le_max_right _ _
  have hY1 : Y₀ + 1 ≤ H₂ * (Y₀ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hX1 : 1 ≤ X := by omega
  obtain ⟨N₀, hN₀⟩ := hL₃ X (le_max_left _ _)
  set Q := (Finset.Ioc H₁ H₂).filter Nat.Prime with hQ
  set P := (Finset.Ioc X (X + X / T)).filter Nat.Prime with hP
  set Rw : ℕ → Finset ℕ := fun q => (Finset.Ioc (X / q) (X / q + X / q / T)).filter Nat.Prime
    with hRw
  have hWne : ∀ Y : ℕ, Y₀ ≤ Y → ((Finset.Ioc Y (Y + Y / T)).filter Nat.Prime).Nonempty := by
    intro Y hY
    obtain ⟨p, hp, h1, h2⟩ := hY₀ Y hY
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp⟩⟩
  have hWP : 0 < ∑ p ∈ P, 1 / (p : ℝ) :=
    wsum_pos_of_nonempty P (fun p hp => (Finset.mem_filter.mp hp).2) (hWne X (by omega))
  have hWR : ∀ q ∈ Q, 0 < ∑ r ∈ Rw q, 1 / (r : ℝ) := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_filter.mp hq).2.pos
    have hqH : q ≤ H₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).2
    have hYq : Y₀ ≤ X / q := by
      rw [Nat.le_div_iff_mul_le hq0]
      calc Y₀ * q ≤ Y₀ * H₂ := Nat.mul_le_mul_left Y₀ hqH
        _ ≤ H₂ * Y₀ + H₂ := by rw [mul_comm]; exact Nat.le_add_right _ _
        _ = H₂ * (Y₀ + 1) := by ring
        _ ≤ X := hXY
    exact wsum_pos_of_nonempty (Rw q) (fun r hr => (Finset.mem_filter.mp hr).2) (hWne _ hYq)
  have hWQ : 0 < ∑ q ∈ Q, 1 / (q : ℝ) := wsum_pos hH₁1 hH₂H₁
  -- the finitely many dilation laws used, at one large scale
  have hev1 : ∀ᶠ N in atTop, ∀ p ∈ P, |A 1 (N / p) + A (1 * p) N| < η := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have := Metric.tendsto_nhds.mp (hdilN 1 le_rfl p (Finset.mem_filter.mp hp).2) η hη0
    filter_upwards [this] with N hN
    rwa [Real.dist_eq, sub_zero] at hN
  have hev2 : ∀ᶠ N in atTop, ∀ q ∈ Q, ∀ r ∈ Rw q, |A q (N / r) + A (q * r) N| < η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    rw [Filter.eventually_all_finset]
    intro r hr
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.one_lt.le
    have := Metric.tendsto_nhds.mp (hdilN q hq1 r (Finset.mem_filter.mp hr).2) η hη0
    filter_upwards [this] with N hN
    rwa [Real.dist_eq, sub_zero] at hN
  have hev3 : ∀ᶠ N in atTop, ∀ q ∈ Q, ∀ r ∈ Rw q,
      |A 1 (N / r / q) + A (1 * q) (N / r)| < η := by
    rw [Filter.eventually_all_finset]
    intro q hq
    rw [Filter.eventually_all_finset]
    intro r hr
    have hr0 : 0 < r := (Finset.mem_filter.mp hr).2.pos
    have := Metric.tendsto_nhds.mp ((hdilN 1 le_rfl q (Finset.mem_filter.mp hq).2).comp
      (tendsto_div_nat hr0)) η hη0
    filter_upwards [this] with N hN
    rwa [Function.comp_apply, Real.dist_eq, sub_zero] at hN
  obtain ⟨Ne, hNe⟩ := eventually_atTop.mp ((hev1.and hev2).and hev3)
  obtain ⟨Mη, hMη⟩ := exists_nat_gt (2 / η)
  refine ⟨max (max N₀ Ne) Mη, fun M hM => ?_⟩
  have hMN₀ : N₀ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMNe : Ne ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMMη : Mη ≤ M := le_trans (le_max_right _ _) hM
  have hMr : 2 / η < (M : ℝ) := lt_of_lt_of_le hMη (by exact_mod_cast hMMη)
  have hMη2 : 2 < (M : ℝ) * η := by
    rw [div_lt_iff₀ hη0] at hMr
    linarith
  have hM20 : (20 : ℝ) ≤ M := by
    have : (20 : ℝ) ≤ 2 / η := by rw [le_div_iff₀ hη0]; linarith
    linarith
  -- the scale `N = M X`
  set N := M * X with hNdef
  have hNr : (N : ℝ) = M * X := by rw [hNdef]; push_cast; ring
  have hMleN : M ≤ N := Nat.le_mul_of_pos_right M hX1
  obtain ⟨⟨e1, e2⟩, e3⟩ := hNe N (le_trans hMNe hMleN)
  have hc : |(∑ p ∈ P, A p N / p) / (∑ p ∈ P, 1 / (p : ℝ)) -
      (∑ q ∈ Q, ((∑ r ∈ Rw q, A (q * r) N / r) / (∑ r ∈ Rw q, 1 / (r : ℝ))) / q) /
        (∑ q ∈ Q, 1 / (q : ℝ))| ≤ η := hN₀ N (le_trans hMN₀ hMleN)
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX1
  -- step 3: all scales used are close to `M`
  have hclose : ∀ m : ℕ, m ≤ M → (M : ℝ) - m ≤ 1 + (M + 1) * η → |A 1 m - A 1 M| ≤ 4 * η := by
    intro m hmM hsz
    have hm1 : 1 ≤ m := by
      have h' : (1 : ℝ) ≤ m := by nlinarith
      exact_mod_cast h'
    have hθ : (M : ℝ) - m ≤ (2 * η) * M := by nlinarith
    have := scale_close _ (hterm 1) hm1 hmM (2 * η) hθ
    calc |A 1 m - A 1 M| ≤ 2 * (2 * η) := this
      _ = 4 * η := by ring
  have hP_size : ∀ p ∈ P, N / p ≤ M ∧ (M : ℝ) - ((N / p : ℕ) : ℝ) ≤ 1 + (M + 1) * η := by
    intro p hp
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp0 : 0 < p := (Finset.mem_filter.mp hp).2.pos
    have hmM : N / p ≤ M := by
      apply Nat.div_le_of_le_mul
      calc N = M * X := rfl
        _ ≤ M * p := Nat.mul_le_mul_left M hpI.1.le
        _ = p * M := mul_comm _ _
    refine ⟨hmM, ?_⟩
    have hlt : N < (N / p + 1) * p := by
      have := Nat.lt_div_mul_add (a := N) hp0
      rw [add_mul, one_mul]
      exact this
    have hltr : (M : ℝ) * X < (((N / p : ℕ) : ℝ) + 1) * p := by
      have : (N : ℝ) < (((N / p + 1) * p : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at this
      rw [hNr] at this
      exact this
    have hpd : (p : ℝ) ≤ X + X / T := by
      have h1 : (p : ℝ) ≤ ((X + X / T : ℕ) : ℝ) := by exact_mod_cast hpI.2
      have h2 : ((X / T : ℕ) : ℝ) ≤ (X : ℝ) / T := Nat.cast_div_le
      push_cast at h1
      linarith
    have hmMr : ((N / p : ℕ) : ℝ) ≤ M := by exact_mod_cast hmM
    exact size_bound hXr hT0 hTη hltr hpd hmMr (Nat.cast_nonneg _)
  have hQR_size : ∀ q ∈ Q, ∀ r ∈ Rw q, N / r / q ≤ M ∧
      (M : ℝ) - ((N / r / q : ℕ) : ℝ) ≤ 1 + (M + 1) * η := by
    intro q hq r hr
    have hq0 : 0 < q := (Finset.mem_filter.mp hq).2.pos
    have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
    have hr0 : 0 < r := (Finset.mem_filter.mp hr).2.pos
    have hXqr : X ≤ q * r := by
      have h1 := Nat.lt_div_mul_add (a := X) hq0
      have h2 : X / q + 1 ≤ r := hrI.1
      have h3 : (X / q + 1) * q ≤ r * q := Nat.mul_le_mul_right q h2
      nlinarith
    have hqrd : ((q * r : ℕ) : ℝ) ≤ X + X / T := by
      have h1 : (r : ℝ) ≤ ((X / q : ℕ) : ℝ) + ((X / q / T : ℕ) : ℝ) := by exact_mod_cast hrI.2
      have h2 : ((X / q / T : ℕ) : ℝ) ≤ ((X / q : ℕ) : ℝ) / T := Nat.cast_div_le
      have h3 : (q : ℝ) * ((X / q : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X q
      have hq0r : (0 : ℝ) < q := by exact_mod_cast hq0
      push_cast
      calc (q : ℝ) * r ≤ q * (((X / q : ℕ) : ℝ) + ((X / q : ℕ) : ℝ) / T) :=
            mul_le_mul_of_nonneg_left (by linarith) hq0r.le
        _ = q * ((X / q : ℕ) : ℝ) + q * ((X / q : ℕ) : ℝ) / T := by ring
        _ ≤ X + X / T := by
            have : (q : ℝ) * ((X / q : ℕ) : ℝ) / T ≤ X / T :=
              div_le_div_of_nonneg_right h3 hT0.le
            linarith
    have hle : N / r / q * (q * r) ≤ N := by
      have a1 := Nat.div_mul_le_self (N / r) q
      have a2 := Nat.div_mul_le_self N r
      calc N / r / q * (q * r) = (N / r / q * q) * r := by ring
        _ ≤ (N / r) * r := Nat.mul_le_mul_right r a1
        _ ≤ N := a2
    have hmM : N / r / q ≤ M := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq0 hr0)
      calc N / r / q * (q * r) ≤ N := hle
        _ = M * X := rfl
        _ ≤ M * (q * r) := Nat.mul_le_mul_left M hXqr
    refine ⟨hmM, ?_⟩
    have hlt : N < (N / r / q + 1) * (q * r) := by
      have hA' : N < (N / r + 1) * r := by
        have := Nat.lt_div_mul_add (a := N) hr0
        rw [add_mul, one_mul]
        exact this
      have hB : N / r + 1 ≤ (N / r / q + 1) * q := by
        have := Nat.lt_div_mul_add (a := N / r) hq0
        rw [add_mul, one_mul]
        omega
      calc N < (N / r + 1) * r := hA'
        _ ≤ ((N / r / q + 1) * q) * r := Nat.mul_le_mul_right r hB
        _ = (N / r / q + 1) * (q * r) := by ring
    have hltr : (M : ℝ) * X < (((N / r / q : ℕ) : ℝ) + 1) * ((q * r : ℕ) : ℝ) := by
      have : (N : ℝ) < (((N / r / q + 1) * (q * r) : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [hNr] at this
      push_cast at this ⊢
      exact this
    have hmMr : ((N / r / q : ℕ) : ℝ) ≤ M := by exact_mod_cast hmM
    exact size_bound hXr hT0 hTη hltr hqrd hmMr (Nat.cast_nonneg _)
  -- the two chains
  have hAp : ∀ p ∈ P, |A p N - (-A 1 M)| ≤ 5 * η := by
    intro p hp
    obtain ⟨hm, hsz⟩ := hP_size p hp
    have h1 := e1 p hp
    rw [one_mul] at h1
    have h2 := hclose _ hm hsz
    have hsplit : A p N - (-A 1 M) = (A 1 (N / p) + A p N) - (A 1 (N / p) - A 1 M) := by ring
    rw [hsplit]
    have t := abs_sub (A 1 (N / p) + A p N) (A 1 (N / p) - A 1 M)
    linarith
  have hAqr : ∀ q ∈ Q, ∀ r ∈ Rw q, |A (q * r) N - A 1 M| ≤ 6 * η := by
    intro q hq r hr
    obtain ⟨hm, hsz⟩ := hQR_size q hq r hr
    have h1 := e2 q hq r hr
    have h2 := e3 q hq r hr
    rw [one_mul] at h2
    have h3 := hclose _ hm hsz
    have hsplit : A (q * r) N - A 1 M = ((A q (N / r) + A (q * r) N) -
        (A 1 (N / r / q) + A q (N / r))) + (A 1 (N / r / q) - A 1 M) := by ring
    rw [hsplit]
    have t1 := abs_add_le ((A q (N / r) + A (q * r) N) - (A 1 (N / r / q) + A q (N / r)))
      (A 1 (N / r / q) - A 1 M)
    have t2 := abs_sub (A q (N / r) + A (q * r) N) (A 1 (N / r / q) + A q (N / r))
    linarith
  have hGP : |(∑ p ∈ P, A p N / p) / (∑ p ∈ P, 1 / (p : ℝ)) - (-A 1 M)| ≤ 5 * η :=
    wavg_near P (fun p => A p N) _ _ hWP hAp
  have hGQ : |(∑ q ∈ Q, ((∑ r ∈ Rw q, A (q * r) N / r) / (∑ r ∈ Rw q, 1 / (r : ℝ))) / q) /
      (∑ q ∈ Q, 1 / (q : ℝ)) - A 1 M| ≤ 6 * η :=
    wavg_near Q _ _ _ hWQ (fun q hq =>
      wavg_near (Rw q) (fun r => A (q * r) N) _ _ (hWR q hq) (hAqr q hq))
  -- combine: `|2 A_1(M)| ≤ 12 η`
  set GP := (∑ p ∈ P, A p N / p) / (∑ p ∈ P, 1 / (p : ℝ)) with hGPdef
  set GQ := (∑ q ∈ Q, ((∑ r ∈ Rw q, A (q * r) N / r) / (∑ r ∈ Rw q, 1 / (r : ℝ))) / q) /
      (∑ q ∈ Q, 1 / (q : ℝ)) with hGQdef
  have hfin : |2 * A 1 M| ≤ 12 * η := by
    have hsplit : 2 * A 1 M = (GP - (-A 1 M)) - (GQ - A 1 M) - (GP - GQ) := by ring
    rw [hsplit]
    have t1 := abs_sub ((GP - (-A 1 M)) - (GQ - A 1 M)) (GP - GQ)
    have t2 := abs_sub (GP - (-A 1 M)) (GQ - A 1 M)
    linarith
  rw [abs_mul, abs_two] at hfin
  rw [Real.dist_eq, sub_zero]
  linarith

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R3
