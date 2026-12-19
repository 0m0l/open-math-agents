import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2
import Mathlib

-- Step CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture.R2.H2
-- Credit: @longvvy

/-!
# Finite Surjection-Moment Approximation for Cohen–Lenstra Sylow Weights

We prove `OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2`:
for every odd prime `p`, every finite abelian `p`-group `G`, and every `ε > 0`, there exist
finitely many finite abelian `p`-groups `B_1, ..., B_n` and real weights `l_i, u_i` such that:
1. `cohenLenstraWeight p 0 G - ε < ∑ i, l i` and `∑ i, u i < cohenLenstraWeight p 0 G + ε`;
2. for every finite abelian group `A`,
   `∑ i, l i * |Surj(A, B_i)| ≤ 1_{Syl_p(A) ≃ G} ≤ ∑ i, u i * |Surj(A, B_i)|`.

## Proof Outline (Self-Contained, Elementary)
1. **Gaussian Binomial Bonferroni Identity**:
   Using the recursive Gaussian binomial coefficient `qBinom p r k`, we prove the exact
   telescoping identity
     `∑_{k=0}^N (-1)^k p^{k(k-1)/2} qBinom p r k = (-1)^N p^{N(N+1)/2} qBinom p (r - 1) N`
   for `r ≥ 1`, giving upper bounds for even `N` and lower bounds for odd `N`, and exact `1`
   when `r = 0`.
2. **Euler's `q`-Series Identity**:
   Via the finite `q`-binomial theorem at `x = p^{-M}` and dominated convergence on `ℕ`,
     `∑_{k=0}^N (-1)^k / ∏_{j=1}^k (p^j - 1) → ∏'_{j=0}^∞ (1 - p^{-(j+1)})`.
3. **Elementary Abelian Quotients & Sylow Reduction**:
   For any finite abelian `p`-group `K`, the subgroups `M ≤ K` with `K ⧸ M ≃* (ℤ/pℤ)^k` are
   counted by `qBinom p r k` where `p^r = |K / K^p| = |K[p]|`. For any finite abelian `A`
   with `p`-Sylow subgroup `P`, `Surj(A, B) ≃ Surj(P, B)` for every `p`-group `B`.
4. **Double Counting & Hall–Cohen–Lenstra Extension Identity**:
   Counting pairs `(φ : P ↠ G, M ≤ ker φ with ker φ / M ≃ (ℤ/pℤ)^k)` in two ways expresses
   `∑_{φ : P ↠ G} qBinom p (rank (ker φ)) k` as `∑_{[B]} (|ExtSurj(B)| / |Aut(B)|) |Surj(P, B)|`
   over isomorphism classes `[B]` of abelian groups of order `|G| * p^k`. Evaluating this
   identity on `P = (ℤ/p^M ℤ)^m` (where `p^{M-1}` kills `G`, forcing `rank(ker φ) = m` for
   every surjection `φ`) and letting `m → ∞` yields the exact extension identity
     `∑_{[B]} |ExtSurj(B)| / |Aut(B)| = 1 / |Aut((ℤ/pℤ)^k)|`
   without any homological algebra or `Ext¹`.
5. **Final Assembly**:
   Choosing odd `N_lo` and even `N_hi = N_lo + 1` sufficiently large gives the finite list
   of representatives `B_i` and weights `l_i, u_i` approximating `cohenLenstraWeight p 0 G`
   within `ε`.
-/

namespace OMA.Proof_CohenLenstra_R2_H2

open scoped BigOperators Classical
open Filter Topology CohenLenstraHeuristics

noncomputable section

private instance instFiniteMonoidHom {A B : Type*} [MulOneClass A] [MulOneClass B]
    [Finite A] [Finite B] : Finite (A →* B) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private lemma tri_succ (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  rcases k with _ | k
  · simp
  · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (k + 1)).two_dvd
    have h1 : (k + 1) * k = 2 * t := ht
    have h2 : (k + 2) * (k + 1) = 2 * (t + (k + 1)) := by
      linarith [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring]
    change (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2
    rw [h1, h2]
    omega

/- ### Section 1: Gaussian Binomial Coefficients and Bonferroni Telescoping -/

private def qBinom (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, k + 1 => qBinom p r k + p ^ (k + 1) * qBinom p r (k + 1)

private def qFall (p r k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, (p ^ r - p ^ j)

private lemma qFall_zero_right (p r : ℕ) : qFall p r 0 = 1 := by
  simp [qFall]

private lemma qFall_succ_right (p r k : ℕ) :
    qFall p r (k + 1) = qFall p r k * (p ^ r - p ^ k) := by
  simp [qFall, Finset.prod_range_succ]

private lemma qFall_zero_left (p k : ℕ) : qFall p 0 (k + 1) = 0 := by
  rw [qFall]
  apply Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (Nat.succ_pos k))
  simp

private lemma qFall_succ_left (p r k : ℕ) (_hp : 1 ≤ p) :
    qFall p (r + 1) (k + 1) = (p ^ (r + 1) - 1) * p ^ k * qFall p r k := by
  induction k with
  | zero =>
    simp [qFall]
  | succ k ih =>
    rw [qFall_succ_right, ih, qFall_succ_right]
    have hsub : p ^ (r + 1) - p ^ (k + 1) = p * (p ^ r - p ^ k) := by
      rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
    rw [hsub, pow_succ]
    ring

private lemma qFall_pos_diag {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : 0 < qFall p k k := by
  rw [qFall]
  apply Finset.prod_pos
  intro j hj
  rw [Finset.mem_range] at hj
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hp hj)

private lemma qBinom_mul_qFall (p : ℕ) (hp : 1 ≤ p) :
    ∀ r k : ℕ, qBinom p r k * qFall p k k = qFall p r k
  | _, 0 => by simp [qBinom, qFall]
  | 0, k + 1 => by simp [qBinom, qFall_zero_left]
  | r + 1, k + 1 => by
    rw [qBinom, add_mul, mul_assoc]
    have ih1 := qBinom_mul_qFall p hp r k
    have ih2 := qBinom_mul_qFall p hp r (k + 1)
    rw [ih2]
    rw [qFall_succ_left p k k hp]
    have hleft : qBinom p r k * ((p ^ (k + 1) - 1) * p ^ k * qFall p k k) =
        (p ^ (k + 1) - 1) * p ^ k * (qBinom p r k * qFall p k k) := by ring
    rw [hleft, ih1, qFall_succ_right p r k, qFall_succ_left p r k hp]
    by_cases hkr : k ≤ r
    · have hpk_le : p ^ k ≤ p ^ r := Nat.pow_le_pow_right hp hkr
      have h1_le_pk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp
      have h1_le_pr : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp
      zify [hpk_le, h1_le_pk, h1_le_pr]
      rw [pow_succ, pow_succ]
      ring
    · have hzero : qFall p r k = 0 := by
        rw [qFall]
        apply Finset.prod_eq_zero (i := r) (Finset.mem_range.mpr (by omega))
        simp
      rw [hzero]
      simp

private lemma qBinom_pascal_alt {p : ℕ} (hp : 2 ≤ p) (r k : ℕ) :
    qBinom p (r + 1) (k + 1) = qBinom p r (k + 1) + p ^ (r - k) * qBinom p r k := by
  have hp1 : 1 ≤ p := by omega
  by_cases hkr : k ≤ r
  · apply Nat.eq_of_mul_eq_mul_right (qFall_pos_diag hp (k + 1))
    rw [qBinom_mul_qFall p hp1 (r + 1) (k + 1), add_mul, qBinom_mul_qFall p hp1 r (k + 1)]
    rw [qFall_succ_left p k k hp1, qFall_succ_left p r k hp1, qFall_succ_right p r k]
    have hmul : p ^ (r - k) * qBinom p r k * ((p ^ (k + 1) - 1) * p ^ k * qFall p k k) =
        p ^ (r - k) * p ^ k * (p ^ (k + 1) - 1) * (qBinom p r k * qFall p k k) := by ring
    rw [hmul, qBinom_mul_qFall p hp1 r k, ← pow_add, Nat.sub_add_cancel hkr]
    have hpk_le : p ^ k ≤ p ^ r := Nat.pow_le_pow_right hp1 hkr
    have h1_le_pk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp1
    have h1_le_pr : 1 ≤ p ^ (r + 1) := Nat.one_le_pow _ _ hp1
    zify [hpk_le, h1_le_pk, h1_le_pr]
    push_cast
    rw [pow_succ, pow_succ]
    ring
  · have hzero : ∀ m j, m < j → qBinom p m j = 0 := by
      intro m j hlt
      have hmul0 : qBinom p m j * qFall p j j = 0 := by
        rw [qBinom_mul_qFall p hp1 m j, qFall]
        exact Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr hlt) (by simp)
      exact (mul_eq_zero.mp hmul0).resolve_right (qFall_pos_diag hp j).ne'
    rw [hzero (r + 1) (k + 1) (by omega), hzero r (k + 1) (by omega), hzero r k (by omega)]
    simp

private lemma qFall_diag_eq (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    qFall p k k = p ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.range k, (p ^ (j + 1) - 1) := by
  induction k with
  | zero => simp [qFall]
  | succ k ih =>
    rw [qFall_succ_left p k k hp, ih, Finset.prod_range_succ]
    have hexp : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      rw [add_comm]
      exact tri_succ k
    calc
      (p ^ (k + 1) - 1) * p ^ k * (p ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.range k, (p ^ (j + 1) - 1))
          = (p ^ k * p ^ (k * (k - 1) / 2)) * ((∏ j ∈ Finset.range k, (p ^ (j + 1) - 1)) * (p ^ (k + 1) - 1)) := by
            ring
      _ = p ^ ((k + 1) * k / 2) * ((∏ j ∈ Finset.range k, (p ^ (j + 1) - 1)) * (p ^ (k + 1) - 1)) := by
            rw [← pow_add, hexp]
      _ = _ := by simp

private lemma qBinom_alt_sum (p : ℕ) (r : ℕ) (hr : 1 ≤ r) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p r k : ℝ)) =
    (-1 : ℝ) ^ N * (p : ℝ) ^ (N * (N + 1) / 2) * (qBinom p (r - 1) N : ℝ) := by
  induction N with
  | zero =>
    simp [qBinom]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs =>
      arg 2
      rw [hr', qBinom]
    have hexp1 : (N + 1) * N / 2 = N * (N + 1) / 2 := by rw [mul_comm]
    have hexp2 : N * (N + 1) / 2 + (N + 1) = (N + 1) * (N + 1 + 1) / 2 := by
      have ht := tri_succ (N + 1)
      simpa [mul_comm] using ht
    push_cast
    simp only [hexp1]
    have hpow : (p : ℝ) ^ (N * (N + 1) / 2) * (p : ℝ) ^ (N + 1) =
        (p : ℝ) ^ ((N + 1) * (N + 1 + 1) / 2) := by
      rw [← pow_add, hexp2]
    rw [pow_succ (-1 : ℝ) N, ← hpow]
    ring

private lemma qBinom_alt_sum_zero (p N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p 0 k : ℝ)) = 1 := by
  rw [Finset.sum_range_succ']
  have hrest : ∀ k ∈ Finset.range N,
      (-1 : ℝ) ^ (k + 1) * (p : ℝ) ^ ((k + 1) * (k + 1 - 1) / 2) * (qBinom p 0 (k + 1) : ℝ) = 0 := by
    intro k _
    simp [qBinom]
  rw [Finset.sum_eq_zero hrest]
  simp [qBinom]

private lemma qBinom_alt_sum_nonneg_of_even (p r : ℕ) (hr : 1 ≤ r) {N : ℕ} (hN : Even N) :
    0 ≤ ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p r k : ℝ)) := by
  rw [qBinom_alt_sum p r hr N, hN.neg_one_pow, one_mul]
  positivity

private lemma qBinom_alt_sum_nonpos_of_odd (p r : ℕ) (hr : 1 ≤ r) {N : ℕ} (hN : Odd N) :
    ∑ k ∈ Finset.range (N + 1),
      ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p r k : ℝ)) ≤ 0 := by
  rw [qBinom_alt_sum p r hr N, hN.neg_one_pow]
  have hnonneg : 0 ≤ (p : ℝ) ^ (N * (N + 1) / 2) * (qBinom p (r - 1) N : ℝ) := by positivity
  linarith

/- ### Section 2: Finite q-Binomial Theorem and Euler's q-Series Identity -/

private lemma qBinom_poly_prod {p : ℕ} (hp : 2 ≤ p) (M : ℕ) (x : ℝ) :
    ∏ j ∈ Finset.range M, (1 - (p : ℝ) ^ j * x) =
    ∑ k ∈ Finset.range (M + 1),
      (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p M k : ℝ) * x ^ k := by
  induction M with
  | zero =>
    simp [qBinom]
  | succ M ih =>
    rw [Finset.prod_range_succ, ih]
    let f (k : ℕ) : ℝ := (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p M k : ℝ) * x ^ k
    have hsplit : (∑ k ∈ Finset.range (M + 1), f k) * (1 - (p : ℝ) ^ M * x) =
        (∑ k ∈ Finset.range (M + 1), f k) - (∑ k ∈ Finset.range (M + 1), f k * ((p : ℝ) ^ M * x)) := by
      rw [mul_sub, mul_one, Finset.sum_mul]
    rw [hsplit]
    have h1 : ∑ k ∈ Finset.range (M + 1), f k =
        f 0 + ∑ k ∈ Finset.range M, f (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    have h2 : ∑ k ∈ Finset.range (M + 1), f k * ((p : ℝ) ^ M * x) =
        (∑ k ∈ Finset.range M, f k * ((p : ℝ) ^ M * x)) + f M * ((p : ℝ) ^ M * x) :=
      Finset.sum_range_succ _ M
    rw [h1, h2]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : f 0 = (-1 : ℝ) ^ 0 * (p : ℝ) ^ (0 * (0 - 1) / 2) * (qBinom p (M + 1) 0 : ℝ) * x ^ 0 := by
      simp [f, qBinom]
    have htop : -(f M * ((p : ℝ) ^ M * x)) =
        (-1 : ℝ) ^ (M + 1) * (p : ℝ) ^ ((M + 1) * M / 2) * (qBinom p (M + 1) (M + 1) : ℝ) * x ^ (M + 1) := by
      have hqM : qBinom p M M = 1 := by
        apply Nat.eq_of_mul_eq_mul_right (qFall_pos_diag hp M)
        rw [qBinom_mul_qFall p (by omega) M M, one_mul]
      have hqM1 : qBinom p (M + 1) (M + 1) = 1 := by
        apply Nat.eq_of_mul_eq_mul_right (qFall_pos_diag hp (M + 1))
        rw [qBinom_mul_qFall p (by omega) (M + 1) (M + 1), one_mul]
      have hexp : M * (M - 1) / 2 + M = (M + 1) * M / 2 := tri_succ M
      dsimp only [f]
      rw [hqM, hqM1, pow_succ (-1 : ℝ) M, pow_succ x M]
      have hpow : (p : ℝ) ^ (M * (M - 1) / 2) * (p : ℝ) ^ M = (p : ℝ) ^ ((M + 1) * M / 2) := by
        rw [← pow_add, hexp]
      calc
        -((-1 : ℝ) ^ M * (p : ℝ) ^ (M * (M - 1) / 2) * (1 : ℕ) * x ^ M * ((p : ℝ) ^ M * x))
            = (-1 : ℝ) ^ M * (-1) * ((p : ℝ) ^ (M * (M - 1) / 2) * (p : ℝ) ^ M) * (1 : ℕ) * (x ^ M * x) := by
              ring
        _ = (-1 : ℝ) ^ M * (-1) * (p : ℝ) ^ ((M + 1) * M / 2) * (1 : ℕ) * (x ^ M * x) := by
              rw [hpow]
    have hmid : (∑ k ∈ Finset.range M, f (k + 1)) - (∑ k ∈ Finset.range M, f k * ((p : ℝ) ^ M * x)) =
        ∑ k ∈ Finset.range M,
          (-1 : ℝ) ^ (k + 1) * (p : ℝ) ^ ((k + 1) * k / 2) * (qBinom p (M + 1) (k + 1) : ℝ) * x ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp hk
      dsimp only [f]
      rw [qBinom_pascal_alt hp M k]
      push_cast
      have hexp : k * (k - 1) / 2 + M = (k + 1) * k / 2 + (M - k) := by
        have ht := tri_succ k
        omega
      have hpow : (p : ℝ) ^ (k * (k - 1) / 2) * (p : ℝ) ^ M =
          (p : ℝ) ^ ((k + 1) * k / 2) * (p : ℝ) ^ (M - k) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [pow_succ (-1 : ℝ) k, pow_succ x k]
      calc
        (-1 : ℝ) ^ k * -1 * (p : ℝ) ^ ((k + 1) * k / 2) * (qBinom p M (k + 1) : ℝ) * (x ^ k * x) -
            (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p M k : ℝ) * x ^ k * ((p : ℝ) ^ M * x)
            = (-1 : ℝ) ^ k * -1 * (p : ℝ) ^ ((k + 1) * k / 2) * (qBinom p M (k + 1) : ℝ) * (x ^ k * x) +
              (-1 : ℝ) ^ k * -1 * ((p : ℝ) ^ (k * (k - 1) / 2) * (p : ℝ) ^ M) * (qBinom p M k : ℝ) * (x ^ k * x) := by
                ring
        _ = (-1 : ℝ) ^ k * -1 * (p : ℝ) ^ ((k + 1) * k / 2) * (qBinom p M (k + 1) : ℝ) * (x ^ k * x) +
              (-1 : ℝ) ^ k * -1 * ((p : ℝ) ^ ((k + 1) * k / 2) * (p : ℝ) ^ (M - k)) * (qBinom p M k : ℝ) * (x ^ k * x) := by
                rw [hpow]
        _ = (-1 : ℝ) ^ k * -1 * (p : ℝ) ^ ((k + 1) * k / 2) *
              ((qBinom p M (k + 1) : ℝ) + (p : ℝ) ^ (M - k) * (qBinom p M k : ℝ)) * (x ^ k * x) := by
                ring
    simp only [Nat.add_sub_cancel] at htop hmid ⊢
    linarith [h0, htop, hmid]

private lemma euler_denom_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 < (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1)) := by
  apply Finset.prod_pos
  intro j _
  have h1 : (1 : ℝ) < (p : ℝ) ^ (j + 1) := by
    have : 1 < p ^ (j + 1) := one_lt_pow₀ (by omega) (Nat.succ_ne_zero j)
    exact_mod_cast this
  linarith

private lemma euler_term_bound {p : ℕ} (hp : 3 ≤ p) (k : ℕ) :
    (1 : ℝ) / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1)) ≤ ((2 : ℝ)⁻¹) ^ k := by
  have hge : (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1) := by
    calc
      (2 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (2 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1) := by
        refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j _ => ?_
        have hpj : 3 ≤ p ^ (j + 1) := le_trans hp (Nat.le_self_pow (Nat.succ_ne_zero j) p)
        have : (3 : ℝ) ≤ (p : ℝ) ^ (j + 1) := by exact_mod_cast hpj
        linarith
  rw [inv_pow, one_div]
  exact inv_anti₀ (by positivity) hge

private lemma tendsto_euler_q_series {p : ℕ} (hp : 3 ≤ p) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1)))
      atTop
      (𝓝 (∏' j : ℕ, (1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))))) := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < p := by positivity
  let P (M : ℕ) : ℝ := ∏ j ∈ Finset.range M, (1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
  have hsumm_q : Summable (fun j : ℕ => -(p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    have hgeom : Summable (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p)))
    have heq : (fun j : ℕ => -(p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) =
        fun j : ℕ => (-(p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j := by
      funext j
      rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
      ring
    rw [heq]
    exact hgeom.mul_left _
  have hmult : Multipliable (fun j : ℕ => 1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) := by
    have h := Real.multipliable_one_add_of_summable hsumm_q
    simpa [sub_eq_add_neg] using h
  have hP_tend : Tendsto P atTop (𝓝 (∏' j : ℕ, (1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))))) :=
    hmult.hasProd.tendsto_prod_nat
  let a (M k : ℕ) : ℝ :=
    if k ≤ M then
      (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p M k : ℝ) * ((p : ℝ) ^ M)⁻¹ ^ k
    else 0
  have hP_eq : ∀ M : ℕ, P M = ∑ k ∈ Finset.range (M + 1), a M k := by
    intro M
    have hprod_rev : P M = ∏ j ∈ Finset.range M, (1 - (p : ℝ) ^ j * ((p : ℝ) ^ M)⁻¹) := by
      dsimp only [P]
      rw [← Finset.prod_range_reflect (fun j => 1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) M]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      congr 1
      have hexp : M - 1 - j + 1 = M - j := by omega
      rw [hexp, zpow_neg, zpow_natCast]
      have hpow : (p : ℝ) ^ M = (p : ℝ) ^ j * (p : ℝ) ^ (M - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjM.le]
      rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hprod_rev, qBinom_poly_prod hp2 M ((p : ℝ) ^ M)⁻¹]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [a, hkM]
  let L (k : ℕ) : ℝ := (-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))
  have ha_eq : ∀ M k : ℕ, k ≤ M →
      a M k = L k * ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M) := by
    intro M k hkM
    dsimp only [a, L]
    rw [if_pos hkM]
    have hqF : (qBinom p M k : ℝ) * (qFall p k k : ℝ) = (qFall p M k : ℝ) := by
      exact_mod_cast qBinom_mul_qFall p (by omega) M k
    have hdiag : (qFall p k k : ℝ) =
        (p : ℝ) ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1) := by
      have hnat := qFall_diag_eq p (by omega) k
      have hcast : (qFall p k k : ℝ) = ((p ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.range k, (p ^ (j + 1) - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [hcast, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    have hnum : (qFall p M k : ℝ) * ((p : ℝ) ^ M)⁻¹ ^ k =
        ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M) := by
      have hcast : (qFall p M k : ℝ) = ∏ j ∈ Finset.range k, ((p : ℝ) ^ M - (p : ℝ) ^ j) := by
        rw [qFall, Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjM : j < M := lt_of_lt_of_le (Finset.mem_range.mp hj) hkM
        have hle : p ^ j ≤ p ^ M := Nat.pow_le_pow_right (by omega) hjM.le
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
      rw [hcast]
      have hinv : ((p : ℝ) ^ M)⁻¹ ^ k = ∏ _j ∈ Finset.range k, ((p : ℝ) ^ M)⁻¹ := by simp
      rw [hinv, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sub_mul, mul_inv_cancel₀ (by positivity), div_eq_mul_inv]
    have hden_ne : (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1)) ≠ 0 :=
      (euler_denom_pos hp2 k).ne'
    have hqF_ne : (qFall p k k : ℝ) ≠ 0 := by exact_mod_cast (qFall_pos_diag hp2 k).ne'
    have hqB : (qBinom p M k : ℝ) = (qFall p M k : ℝ) / (qFall p k k : ℝ) :=
      eq_div_of_mul_eq hqF_ne hqF
    rw [hqB, hdiag]
    have hp_pow_ne : (p : ℝ) ^ (k * (k - 1) / 2) ≠ 0 := by positivity
    calc
      (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) *
          ((qFall p M k : ℝ) / ((p : ℝ) ^ (k * (k - 1) / 2) * ∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) *
          ((p : ℝ) ^ M)⁻¹ ^ k
          = ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) *
            ((qFall p M k : ℝ) * ((p : ℝ) ^ M)⁻¹ ^ k) := by
            field_simp [hp_pow_ne, hden_ne]
      _ = ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) *
            ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M) := by
            rw [hnum]
  have ha_le : ∀ M k : ℕ, ‖a M k‖ ≤ ((2 : ℝ)⁻¹) ^ k := by
    intro M k
    by_cases hkM : k ≤ M
    · rw [ha_eq M k hkM, norm_mul]
      have hL_le : ‖L k‖ ≤ ((2 : ℝ)⁻¹) ^ k := by
        dsimp only [L]
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
          Real.norm_of_nonneg (euler_denom_pos hp2 k).le]
        exact euler_term_bound hp k
      have hprod_le : ‖∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg]
        · refine Finset.prod_le_one (fun j hj => ?_) (fun j _ => ?_)
          · have hjM : j ≤ M := le_trans (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) hkM
            have hle : (p : ℝ) ^ j ≤ (p : ℝ) ^ M := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hjM
            have hdiv : (p : ℝ) ^ j / (p : ℝ) ^ M ≤ 1 := (div_le_one (by positivity)).mpr hle
            linarith
          · have : 0 ≤ (p : ℝ) ^ j / (p : ℝ) ^ M := by positivity
            linarith
        · refine Finset.prod_nonneg fun j hj => ?_
          have hjM : j ≤ M := le_trans (Nat.lt_succ_iff.mp (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) hkM
          have hle : (p : ℝ) ^ j ≤ (p : ℝ) ^ M := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) hjM
          have hdiv : (p : ℝ) ^ j / (p : ℝ) ^ M ≤ 1 := (div_le_one (by positivity)).mpr hle
          linarith
      calc
        ‖L k‖ * ‖∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M)‖
            ≤ ((2 : ℝ)⁻¹) ^ k * 1 := mul_le_mul hL_le hprod_le (norm_nonneg _) (by positivity)
        _ = ((2 : ℝ)⁻¹) ^ k := mul_one _
    · simp [a, hkM]
  have ha_tend : ∀ k : ℕ, Tendsto (fun M => a M k) atTop (𝓝 (L k)) := by
    intro k
    have hprod_tend : Tendsto (fun M : ℕ => ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ M))
        atTop (𝓝 1) := by
      have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range k, (1 : ℝ) := by simp
      rw [h1]
      refine tendsto_finsetProd _ fun j _ => ?_
      have hpow0 : Tendsto (fun M : ℕ => ((p : ℝ)⁻¹) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p)))
      have hdiv0 : Tendsto (fun M : ℕ => (p : ℝ) ^ j / (p : ℝ) ^ M) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, inv_pow] using hpow0.const_mul ((p : ℝ) ^ j)
      simpa using tendsto_const_nhds.sub hdiv0
    have hmul := hprod_tend.const_mul (L k)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop k] with M hM
    exact (ha_eq M k hM).symm
  have hsum_dom : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hP_tsum : ∀ M : ℕ, P M = ∑' k : ℕ, a M k := by
    intro M
    rw [hP_eq M, tsum_eq_sum (s := Finset.range (M + 1))]
    intro k hk
    have : ¬ k ≤ M := by
      rw [Finset.mem_range] at hk
      omega
    dsimp only [a]
    rw [if_neg this]
  have htsum_tend : Tendsto P atTop (𝓝 (∑' k : ℕ, L k)) := by
    rw [show P = fun M => ∑' k : ℕ, a M k from funext hP_tsum]
    exact tendsto_tsum_of_dominated_convergence hsum_dom ha_tend (Eventually.of_forall ha_le)
  have heq_lim : ∑' k : ℕ, L k = ∏' j : ℕ, (1 - (p : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) :=
    tendsto_nhds_unique htsum_tend hP_tend
  have hL_summ : Summable L := by
    refine Summable.of_norm_bounded hsum_dom fun k => ?_
    dsimp only [L]
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (euler_denom_pos hp2 k).le]
    exact euler_term_bound hp k
  rw [← heq_lim]
  exact (hL_summ.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/- ### Section 3: Counting Linear Surjections and Elementary Abelian Quotients -/

private def addHomToZModLinearMap {p : ℕ} [NeZero p] {V W : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    (f : V →+ W) : V →ₗ[ZMod p] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun c v => by
    dsimp only [RingHom.id_apply]
    have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← hc, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul f c.val v

private def zmodModuleOfExpP {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    (hexp : ∀ v : V, p • v = 0) : Module (ZMod p) V :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hmod : ∀ (n : ℕ) (v : V), (n % p) • v = n • v := fun n v => by
    symm
    calc
      n • v = (p * (n / p) + n % p) • v := by rw [Nat.div_add_mod]
      _ = (p * (n / p)) • v + (n % p) • v := by rw [add_nsmul]
      _ = (n / p) • (p • v) + (n % p) • v := by rw [mul_nsmul]
      _ = (n % p) • v := by rw [hexp, smul_zero, zero_add]
  { smul := fun c v => c.val • v
    one_smul := fun v => by
      have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
      change (1 : ZMod p).val • v = v
      rw [ZMod.val_one, one_nsmul]
    mul_smul := fun a b v => by
      change (a * b).val • v = a.val • (b.val • v)
      rw [ZMod.val_mul, hmod, mul_comm a.val b.val, mul_nsmul]
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a x y => nsmul_add x y a.val
    add_smul := fun a b v => by
      change (a + b).val • v = a.val • v + b.val • v
      rw [ZMod.val_add, hmod, add_nsmul]
    zero_smul := fun v => by
      change (0 : ZMod p).val • v = 0
      rw [ZMod.val_zero, zero_nsmul] }

private lemma card_linearIndependent_fin {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (k : ℕ) :
    Nat.card {f : Fin k → V // LinearIndependent K f} =
      ∏ j ∈ Finset.range k, (Fintype.card V - Fintype.card K ^ j) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero]
    haveI : Unique {f : Fin 0 → V // LinearIndependent K f} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Nat.card_unique
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let proj : {f : Fin (k + 1) → V // LinearIndependent K f} →
        {g : Fin k → V // LinearIndependent K g} :=
      fun ⟨f, hf⟩ => ⟨f ∘ Fin.castSucc, hf.comp Fin.castSucc (Fin.castSucc_injective k)⟩
    have hcard_fiber : ∀ g : {g : Fin k → V // LinearIndependent K g},
        Nat.card {x : {f : Fin (k + 1) → V // LinearIndependent K f} // proj x = g} =
          Fintype.card V - Fintype.card K ^ k := by
      intro ⟨g, hg⟩
      let S : Submodule K V := Submodule.span K (Set.range g)
      have hS_card : Fintype.card S = Fintype.card K ^ k := by
        have hfin : Module.finrank K S = k := by
          rw [finrank_span_eq_card hg, Fintype.card_fin]
        rw [Module.card_eq_pow_finrank (K := K) (V := S), hfin]
      let e : {x : {f : Fin (k + 1) → V // LinearIndependent K f} // proj x = ⟨g, hg⟩} ≃
          {v : V // v ∉ S} :=
        { toFun := fun ⟨⟨f, hf⟩, hproj⟩ =>
            ⟨f (Fin.last k), by
              intro hmem
              have hcomp : f ∘ Fin.castSucc = g := congrArg Subtype.val hproj
              have hmem' : f (Fin.last k) ∈ Submodule.span K (f '' (Set.range Fin.castSucc)) := by
                rw [← Set.range_comp, hcomp]
                exact hmem
              have hdisj := linearIndependent_iff_notMem_span.mp hf (Fin.last k)
              apply hdisj
              refine Submodule.span_mono ?_ hmem'
              rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
              exact ⟨Fin.castSucc i, Set.mem_sdiff_singleton.mpr ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩, rfl⟩⟩
          invFun := fun ⟨v, hv⟩ =>
            ⟨⟨Fin.snoc g v, by
              rw [linearIndependent_finSnoc]
              exact ⟨hg, hv⟩⟩,
             Subtype.ext (by
               funext i
               simp [proj, Fin.snoc_castSucc])⟩
          left_inv := by
            rintro ⟨⟨f, hf⟩, hproj⟩
            have hcomp : f ∘ Fin.castSucc = g := congrArg Subtype.val hproj
            apply Subtype.ext
            apply Subtype.ext
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp
            · dsimp only
              rw [Fin.snoc_castSucc]
              exact (congrFun hcomp j).symm
          right_inv := by
            rintro ⟨v, hv⟩
            apply Subtype.ext
            simp }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]
      have hcompl : Fintype.card {v : V // v ∉ S} + Fintype.card S = Fintype.card V := by
        simpa [Fintype.card_subtype_compl] using
          Nat.sub_add_cancel (Fintype.card_subtype_le (fun v : V => v ∈ S))
      omega
    let esig : {f : Fin (k + 1) → V // LinearIndependent K f} ≃
        Σ g : {g : Fin k → V // LinearIndependent K g},
          {x : {f : Fin (k + 1) → V // LinearIndependent K f} // proj x = g} :=
      (Equiv.sigmaFiberEquiv proj).symm
    rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hcard_fiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [Nat.card_eq_fintype_card]

private lemma card_surj_linearMap {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] (k : ℕ) :
    Nat.card {f : V →ₗ[K] (Fin k → K) // Function.Surjective f} =
      ∏ j ∈ Finset.range k, (Fintype.card V - Fintype.card K ^ j) := by
  let toCoord : (V →ₗ[K] (Fin k → K)) ≃ (Fin k → Module.Dual K V) :=
    { toFun := fun f i => (LinearMap.proj i).comp f
      invFun := fun g => LinearMap.pi g
      left_inv := fun f => by ext v i; rfl
      right_inv := fun g => by ext i v; rfl }
  have hsurj_iff : ∀ f : V →ₗ[K] (Fin k → K),
      Function.Surjective f ↔ LinearIndependent K (toCoord f) := by
    intro f
    constructor
    · intro hsurj
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      obtain ⟨v, hv⟩ := hsurj (Pi.single i (1 : K))
      have h0 : (∑ j : Fin k, c j • toCoord f j) v = 0 := by rw [hc]; rfl
      have h0' : ∑ j : Fin k, c j * (f v j) = 0 := by
        simpa [toCoord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0
      simpa [hv, Pi.single_apply, mul_ite] using h0'
    · intro hind
      rw [← LinearMap.range_eq_top]
      by_contra hne
      let Q := (Fin k → K) ⧸ LinearMap.range f
      have hQ_nt : Nontrivial Q := by
        obtain ⟨y, hy⟩ : ∃ y, y ∉ LinearMap.range f := by
          by_contra h
          push Not at h
          exact hne (eq_top_iff.mpr fun y _ => h y)
        exact ⟨⟨Submodule.Quotient.mk y, 0, fun h => hy ((Submodule.Quotient.mk_eq_zero _).mp h)⟩⟩
      obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
      let b := Module.Basis.ofVectorSpace K Q
      have hne_repr : b.repr q₀ ≠ 0 := fun h => hq₀ (b.repr.injective (by simpa using h))
      obtain ⟨idx, hidx⟩ := Finsupp.ne_iff.mp hne_repr
      let φ : (Fin k → K) →ₗ[K] K := (b.coord idx).comp (LinearMap.range f).mkQ
      have hφ0 : φ ≠ 0 := by
        intro h0
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
        have hx0 : φ x = 0 := by rw [h0]; rfl
        exact hidx hx0
      have hφ_ker : ∀ y ∈ LinearMap.range f, φ y = 0 := fun y hy => by
        dsimp only [φ, LinearMap.comp_apply]
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hy, map_zero]
      have hcomb : ∑ i : Fin k, φ (Pi.single i 1) • toCoord f i = 0 := by
        ext v
        have hfv : f v = ∑ i : Fin k, (f v i) • Pi.single i (1 : K) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        have hzero : φ (f v) = 0 := hφ_ker (f v) ⟨v, rfl⟩
        rw [hfv, map_sum] at hzero
        simp only [map_smul, smul_eq_mul] at hzero
        simpa [toCoord, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using hzero
      have hall := Fintype.linearIndependent_iff.mp hind _ hcomb
      apply hφ0
      apply LinearMap.ext
      intro x
      have hx : x = ∑ i : Fin k, (x i) • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      simp [map_smul, hall]
  let e : {f : V →ₗ[K] (Fin k → K) // Function.Surjective f} ≃
      {g : Fin k → Module.Dual K V // LinearIndependent K g} :=
    { toFun := fun ⟨f, hf⟩ => ⟨toCoord f, (hsurj_iff f).mp hf⟩
      invFun := fun ⟨g, hg⟩ => ⟨toCoord.symm g, (hsurj_iff _).mpr (by simpa using hg)⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (toCoord.left_inv f)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (toCoord.right_inv g) }
  have : Finite (Module.Dual K V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  haveI : Fintype (Module.Dual K V) := Fintype.ofFinite _
  rw [Nat.card_congr e, card_linearIndependent_fin]
  have hdual_card : Fintype.card (Module.Dual K V) = Fintype.card V := by
    rw [Module.card_eq_pow_finrank (K := K) (V := Module.Dual K V),
      Module.card_eq_pow_finrank (K := K) (V := V), Subspace.dual_finrank_eq]
  rw [hdual_card]

private abbrev ElemAb (p k : ℕ) : Type := Fin k → Multiplicative (ZMod p)

private lemma elemAb_pow_p (p : ℕ) [NeZero p] (k : ℕ) (x : ElemAb p k) : x ^ p = 1 := by
  ext i
  apply Multiplicative.toAdd.injective
  show Multiplicative.toAdd ((x i) ^ p) = Multiplicative.toAdd (1 : Multiplicative (ZMod p))
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma card_aut_elemAb (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Nat.card (ElemAb p k ≃* ElemAb p k) = qFall p k k := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : (ElemAb p k ≃* ElemAb p k) ≃
      {f : (Fin k → ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) // Function.Surjective f} :=
    { toFun := fun φ =>
        let fAdd : (Fin k → ZMod p) →+ (Fin k → ZMod p) :=
          { toFun := fun x i => Multiplicative.toAdd (φ (fun j => Multiplicative.ofAdd (x j)) i)
            map_zero' := by
              ext i
              change Multiplicative.toAdd (φ 1 i) = 0
              rw [map_one]; rfl
            map_add' := fun x y => by
              ext i
              have hxy : (fun j : Fin k => Multiplicative.ofAdd ((x + y) j)) =
                  (fun j => Multiplicative.ofAdd (x j)) * (fun j => Multiplicative.ofAdd (y j)) := by
                ext j; simp [ofAdd_add]
              change Multiplicative.toAdd (φ (fun j => Multiplicative.ofAdd ((x + y) j)) i) = _
              rw [hxy, map_mul]; rfl }
        ⟨addHomToZModLinearMap fAdd, by
          intro y
          obtain ⟨x, hx⟩ := φ.surjective (fun j => Multiplicative.ofAdd (y j))
          refine ⟨fun j => Multiplicative.toAdd (x j), ?_⟩
          ext i
          show Multiplicative.toAdd (φ (fun j => Multiplicative.ofAdd (Multiplicative.toAdd (x j))) i) = y i
          have hxe : (fun j => Multiplicative.ofAdd (Multiplicative.toAdd (x j))) = x := rfl
          rw [hxe, hx]; rfl⟩
      invFun := fun ⟨f, hf⟩ =>
        let g : ElemAb p k →* ElemAb p k :=
          { toFun := fun x i => Multiplicative.ofAdd (f (fun j => Multiplicative.toAdd (x j)) i)
            map_one' := by
              ext i
              change Multiplicative.ofAdd (f 0 i) = Multiplicative.ofAdd 0
              rw [map_zero]; rfl
            map_mul' := fun x y => by
              ext i
              have hxy : (fun j : Fin k => Multiplicative.toAdd ((x * y) j)) =
                  (fun j => Multiplicative.toAdd (x j)) + (fun j => Multiplicative.toAdd (y j)) := by
                ext j; simp [toAdd_mul]
              change Multiplicative.ofAdd (f (fun j => Multiplicative.toAdd ((x * y) j)) i) = _
              rw [hxy, map_add]; rfl }
        have hsurj : Function.Surjective g := by
          intro y
          obtain ⟨x, hx⟩ := hf (fun j => Multiplicative.toAdd (y j))
          refine ⟨fun j => Multiplicative.ofAdd (x j), ?_⟩
          ext i
          show Multiplicative.ofAdd (f x i) = y i
          rw [hx]; rfl
        MulEquiv.ofBijective g ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
      left_inv := fun φ => by ext x i; rfl
      right_inv := fun ⟨f, _⟩ => by ext x i; rfl }
  rw [Nat.card_congr e, card_surj_linearMap, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

private def powPHom (p : ℕ) (K : Type*) [CommGroup K] : K →* K where
  toFun := fun x => x ^ p
  map_one' := one_pow p
  map_mul' := fun x y => mul_pow x y p

private lemma card_quot_powP_eq_card_ker (p : ℕ) (K : Type*) [CommGroup K] [Finite K] :
    Nat.card (K ⧸ (powPHom p K).range) = Nat.card (powPHom p K).ker := by
  haveI : Fintype K := Fintype.ofFinite K
  have h1 : Nat.card (K ⧸ (powPHom p K).ker) * Nat.card (powPHom p K).ker = Nat.card K := by
    rw [mul_comm]
    exact Subgroup.card_mul_index (powPHom p K).ker
  have h2 : Nat.card (K ⧸ (powPHom p K).range) * Nat.card (powPHom p K).range = Nat.card K := by
    rw [mul_comm]
    exact Subgroup.card_mul_index (powPHom p K).range
  have hiso : Nat.card (K ⧸ (powPHom p K).ker) = Nat.card (powPHom p K).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (powPHom p K)).toEquiv
  rw [hiso] at h1
  have hpos : 0 < Nat.card (powPHom p K).range := Nat.card_pos
  have heq : Nat.card (K ⧸ (powPHom p K).range) * Nat.card (powPHom p K).range =
      Nat.card (powPHom p K).ker * Nat.card (powPHom p K).range := by
    rw [h2, ← h1, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private def pRank (p : ℕ) [Fact p.Prime] (K : Type*) [CommGroup K] [Finite K] : ℕ :=
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hexp : ∀ v : Additive (K ⧸ (powPHom p K).range), p • v = 0 := fun v => by
    induction v using Additive.rec with | ofMul q =>
    induction q using QuotientGroup.induction_on with | H x =>
    change Additive.ofMul ((QuotientGroup.mk x : K ⧸ (powPHom p K).range) ^ p) = Additive.ofMul 1
    congr 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  letI : Module (ZMod p) (Additive (K ⧸ (powPHom p K).range)) := zmodModuleOfExpP hexp
  Module.finrank (ZMod p) (Additive (K ⧸ (powPHom p K).range))

private lemma pow_pRank_eq_card_ker (p : ℕ) [Fact p.Prime] (K : Type*) [CommGroup K] [Finite K] :
    p ^ pRank p K = Nat.card (powPHom p K).ker := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hexp : ∀ v : Additive (K ⧸ (powPHom p K).range), p • v = 0 := fun v => by
    induction v using Additive.rec with | ofMul q =>
    induction q using QuotientGroup.induction_on with | H x =>
    change Additive.ofMul ((QuotientGroup.mk x : K ⧸ (powPHom p K).range) ^ p) = Additive.ofMul 1
    congr 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  letI : Module (ZMod p) (Additive (K ⧸ (powPHom p K).range)) := zmodModuleOfExpP hexp
  haveI : Fintype (K ⧸ (powPHom p K).range) := Fintype.ofFinite _
  haveI : Fintype (Additive (K ⧸ (powPHom p K).range)) := Fintype.ofFinite _
  have hcard := Module.card_eq_pow_finrank (K := ZMod p) (V := Additive (K ⧸ (powPHom p K).range))
  rw [ZMod.card] at hcard
  rw [← card_quot_powP_eq_card_ker p K]
  change p ^ Module.finrank (ZMod p) (Additive (K ⧸ (powPHom p K).range)) = _
  rw [← hcard, Nat.card_eq_fintype_card]
  exact Fintype.card_congr Additive.toMul

private lemma pRank_eq_zero_iff (p : ℕ) [Fact p.Prime] (K : Type*) [CommGroup K] [Finite K]
    (hK : IsPGroup p K) : pRank p K = 0 ↔ Nat.card K = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · intro hr
    have hker1 : Nat.card (powPHom p K).ker = 1 := by
      rw [← pow_pRank_eq_card_ker p K, hr, pow_zero]
    by_contra hne
    have hgt1 : 1 < Nat.card K := lt_of_le_of_ne Nat.card_pos (Ne.symm hne)
    have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hgt1
    obtain ⟨x, hx1⟩ := exists_ne (1 : K)
    let a : ℕ := Nat.find (hK x)
    have ha : x ^ (p ^ a) = 1 := Nat.find_spec (hK x)
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, pow_one] at ha
      exact hx1 ha
    let y : K := x ^ (p ^ (a - 1))
    have hy1 : y ≠ 1 := Nat.find_min (hK x) (by omega : a - 1 < a)
    have hyp : y ∈ (powPHom p K).ker := by
      change (x ^ (p ^ (a - 1))) ^ p = 1
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ha_pos]
      exact ha
    have : Nontrivial (powPHom p K).ker := ⟨⟨⟨y, hyp⟩, 1, fun h => hy1 (congrArg Subtype.val h)⟩⟩
    have hlt : 1 < Nat.card (powPHom p K).ker := Finite.one_lt_card
    omega
  · intro h1
    have hker1 : Nat.card (powPHom p K).ker = 1 := by
      have hle : Nat.card (powPHom p K).ker ≤ Nat.card K :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hpos : 0 < Nat.card (powPHom p K).ker := Nat.card_pos
      omega
    have hpow : p ^ pRank p K = 1 := (pow_pRank_eq_card_ker p K).trans hker1
    by_contra hr
    have hgt : 1 < p ^ pRank p K := one_lt_pow₀ hp.one_lt hr
    omega

private lemma card_surj_elemAb_eq_qFall (p : ℕ) [Fact p.Prime] (K : Type*) [CommGroup K] [Finite K]
    (k : ℕ) :
    Nat.card {f : K →* ElemAb p k // Function.Surjective f} = qFall p (pRank p K) k := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let Q := K ⧸ (powPHom p K).range
  have hexp : ∀ v : Additive Q, p • v = 0 := fun v => by
    induction v using Additive.rec with | ofMul q =>
    induction q using QuotientGroup.induction_on with | H x =>
    change Additive.ofMul ((QuotientGroup.mk x : Q) ^ p) = Additive.ofMul 1
    congr 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨x, rfl⟩
  letI : Module (ZMod p) (Additive Q) := zmodModuleOfExpP hexp
  haveI : Fintype (Additive Q) := Fintype.ofFinite _
  -- Bijection between surjective homs K →* ElemAb p k and surjective ZMod p-linear maps Additive Q →ₗ (Fin k → ZMod p)
  let e : {f : K →* ElemAb p k // Function.Surjective f} ≃
      {g : Additive Q →ₗ[ZMod p] (Fin k → ZMod p) // Function.Surjective g} :=
    { toFun := fun ⟨f, hf⟩ =>
        have hkill : (powPHom p K).range ≤ f.ker := by
          rintro _ ⟨x, rfl⟩
          change f (x ^ p) = 1
          rw [map_pow, elemAb_pow_p]
        let fQ : Q →* ElemAb p k := QuotientGroup.lift (powPHom p K).range f hkill
        let fAdd : Additive Q →+ (Fin k → ZMod p) :=
          { toFun := fun v i => Multiplicative.toAdd (fQ (Additive.toMul v) i)
            map_zero' := by
              ext i
              have : Additive.toMul (0 : Additive Q) = 1 := rfl
              rw [this, map_one]; rfl
            map_add' := fun x y => by
              ext i
              have : Additive.toMul (x + y) = Additive.toMul x * Additive.toMul y := rfl
              rw [this, map_mul]; rfl }
        ⟨addHomToZModLinearMap fAdd, by
          intro y
          obtain ⟨x, hx⟩ := hf (fun j => Multiplicative.ofAdd (y j))
          refine ⟨Additive.ofMul (QuotientGroup.mk x), ?_⟩
          ext i
          show Multiplicative.toAdd (f x i) = y i
          rw [hx]; rfl⟩
      invFun := fun ⟨g, hg⟩ =>
        let f : K →* ElemAb p k :=
          { toFun := fun x i => Multiplicative.ofAdd (g (Additive.ofMul (QuotientGroup.mk x)) i)
            map_one' := by
              ext i
              have : Additive.ofMul (QuotientGroup.mk (1 : K) : Q) = 0 := by
                rw [QuotientGroup.mk_one]; rfl
              rw [this, map_zero]; rfl
            map_mul' := fun x y => by
              ext i
              have : Additive.ofMul (QuotientGroup.mk (x * y) : Q) =
                  Additive.ofMul (QuotientGroup.mk x : Q) + Additive.ofMul (QuotientGroup.mk y : Q) := by
                rw [QuotientGroup.mk_mul]; rfl
              rw [this, map_add]; rfl }
        ⟨f, by
          intro y
          obtain ⟨v, hv⟩ := hg (fun j => Multiplicative.toAdd (y j))
          induction v using Additive.rec with | ofMul q =>
          induction q using QuotientGroup.induction_on with | H x =>
          refine ⟨x, ?_⟩
          ext i
          show Multiplicative.ofAdd (g (Additive.ofMul (QuotientGroup.mk x)) i) = y i
          rw [hv]; rfl⟩
      left_inv := fun ⟨f, _⟩ => by ext x i; rfl
      right_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        ext v i
        induction v using Additive.rec with | ofMul q =>
        induction q using QuotientGroup.induction_on with | H x =>
        rfl }
  rw [Nat.card_congr e, card_surj_linearMap, ZMod.card]
  have hcard : Fintype.card (Additive Q) = p ^ pRank p K := by
    haveI : Fintype Q := Fintype.ofFinite _
    rw [pow_pRank_eq_card_ker p K, ← card_quot_powP_eq_card_ker p K, Nat.card_eq_fintype_card]
    exact Fintype.card_congr Additive.toMul
  rw [hcard]
  rfl

private lemma card_elemQuot_eq_qBinom (p : ℕ) [Fact p.Prime] (K : Type*) [CommGroup K] [Finite K]
    (k : ℕ) :
    Nat.card {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)} = qBinom p (pRank p K) k := by
  have hp : p.Prime := Fact.out
  apply Nat.eq_of_mul_eq_mul_right (qFall_pos_diag hp.two_le k)
  rw [qBinom_mul_qFall p hp.one_lt.le (pRank p K) k, ← card_surj_elemAb_eq_qFall p K k]
  -- Fiber {f : K →* ElemAb p k // Surjective f} over M = f.ker; each fiber has size |Aut(ElemAb p k)| = qFall p k k.
  let kerMap : {f : K →* ElemAb p k // Function.Surjective f} →
      {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)} :=
    fun ⟨f, hf⟩ => ⟨f.ker, ⟨QuotientGroup.quotientKerEquivOfSurjective f hf⟩⟩
  have hfiber : ∀ M : {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)},
      Nat.card {x : {f : K →* ElemAb p k // Function.Surjective f} // kerMap x = M} = qFall p k k := by
    rintro ⟨M, ⟨e0⟩⟩
    rw [← card_aut_elemAb p k]
    let f0 : K →* ElemAb p k := e0.toMonoidHom.comp (QuotientGroup.mk' M)
    have hf0_surj : Function.Surjective f0 := e0.surjective.comp (QuotientGroup.mk'_surjective M)
    have hf0_ker : f0.ker = M := by
      ext x
      simp only [MonoidHom.mem_ker, f0, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    let eqv : {x : {f : K →* ElemAb p k // Function.Surjective f} // kerMap x = ⟨M, ⟨e0⟩⟩} ≃
        (ElemAb p k ≃* ElemAb p k) :=
      { toFun := fun ⟨⟨f, hf⟩, hker⟩ =>
          have hM : f.ker = M := congrArg Subtype.val hker
          let eM : (K ⧸ M) ≃* ElemAb p k :=
            (QuotientGroup.quotientMulEquivOfEq hM.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective f hf)
          e0.symm.trans eM
        invFun := fun α =>
          ⟨⟨α.toMonoidHom.comp f0, α.surjective.comp hf0_surj⟩,
           Subtype.ext (by
             ext x
             simp only [kerMap, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
               EmbeddingLike.map_eq_one_iff]
             rw [← MonoidHom.mem_ker, hf0_ker])⟩
        left_inv := by
          rintro ⟨⟨f, hf⟩, hker⟩
          have hM : f.ker = M := congrArg Subtype.val hker
          apply Subtype.ext
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          change (QuotientGroup.quotientKerEquivOfSurjective f hf)
            ((QuotientGroup.quotientMulEquivOfEq hM.symm)
              (e0.symm (e0 (QuotientGroup.mk x)))) = f x
          rw [e0.symm_apply_apply]
          rfl
        right_inv := fun α => by
          apply MulEquiv.ext
          intro y
          obtain ⟨q, rfl⟩ := e0.surjective y
          induction q using QuotientGroup.induction_on with | H x =>
          change (QuotientGroup.quotientKerEquivOfSurjective (α.toMonoidHom.comp f0) (α.surjective.comp hf0_surj))
            ((QuotientGroup.quotientMulEquivOfEq _) (e0.symm (e0 (QuotientGroup.mk x)))) = α (e0 (QuotientGroup.mk x))
          rw [e0.symm_apply_apply]
          rfl }
    exact Nat.card_congr eqv
  let esig : {f : K →* ElemAb p k // Function.Surjective f} ≃
      Σ M : {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)},
        {x : {f : K →* ElemAb p k // Function.Surjective f} // kerMap x = M} :=
    (Equiv.sigmaFiberEquiv kerMap).symm
  haveI : Fintype {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)} := Fintype.ofFinite _
  haveI : ∀ M, Fintype {x : {f : K →* ElemAb p k // Function.Surjective f} // kerMap x = M} :=
    fun _ => Fintype.ofFinite _
  have hrhs : Nat.card {f : K →* ElemAb p k // Function.Surjective f} =
      Nat.card {M : Subgroup K // Nonempty ((K ⧸ M) ≃* ElemAb p k)} * qFall p k k := by
    rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact hrhs.symm

/- ### Section 4: Sylow Reduction and Free `(ℤ/p^M ℤ)^m` Asymptotics -/

private lemma card_surj_eq_sylow {p : ℕ} [Fact p.Prime]
    {A B : Type*} [CommGroup A] [Finite A] [CommGroup B] [Finite B]
    (hB : IsPGroup p B) (P : Sylow p A) :
    Nat.card {f : A →* B // Function.Surjective f} =
      Nat.card {f : P →* B // Function.Surjective f} := by
  have hp : p.Prime := Fact.out
  haveI : Fintype A := Fintype.ofFinite A
  haveI : Fintype B := Fintype.ofFinite B
  have hP_card : Nat.card P = p ^ (Nat.card A).factorization p := P.card_eq_multiplicity
  have hP_dvd : Nat.card P ∣ Nat.card A := Subgroup.card_subgroup_dvd_card P.toSubgroup
  let m : ℕ := Nat.card A / Nat.card P
  have hm_mul : Nat.card P * m = Nat.card A := Nat.mul_div_cancel' hP_dvd
  have hm_coprime : Nat.Coprime m (Nat.card P) := by
    rw [hP_card]
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hpow : p ^ ((Nat.card A).factorization p + 1) ∣ Nat.card A := by
      nth_rw 2 [← hm_mul]
      rw [hP_card, pow_succ]
      exact mul_dvd_mul_left _ hdvd
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.card_pos (α := A)).ne').mp hpow
    omega
  -- Bézout: u * m + v * |P| = 1
  let u : ℤ := Nat.gcdA m (Nat.card P)
  let v : ℤ := Nat.gcdB m (Nat.card P)
  have hbez : (m : ℤ) * u + (Nat.card P : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (Nat.card P)
    rw [hm_coprime.gcd_eq_one] at h
    simpa [u, v] using h.symm
  -- Every element of p-power order in commutative A belongs to P
  have hmemP : ∀ x : A, x ^ (Nat.card P) = 1 → x ∈ P := by
    intro x hx
    let Q := A ⧸ P.toSubgroup
    haveI : Fintype Q := Fintype.ofFinite Q
    have hQ_card : Nat.card Q = m := by
      have hlag := Subgroup.card_mul_index P.toSubgroup
      rw [Subgroup.index_eq_card, ← hm_mul] at hlag
      exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) hlag
    have h1 : (QuotientGroup.mk x : Q) ^ (Nat.card P) = 1 := by
      rw [← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one]
    have h2 : (QuotientGroup.mk x : Q) ^ m = 1 := by
      rw [← hQ_card, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    have hord1 : orderOf (QuotientGroup.mk x : Q) ∣ Nat.card P := orderOf_dvd_of_pow_eq_one h1
    have hord2 : orderOf (QuotientGroup.mk x : Q) ∣ m := orderOf_dvd_of_pow_eq_one h2
    have hord_dvd1 : orderOf (QuotientGroup.mk x : Q) ∣ 1 := by
      rw [← hm_coprime.gcd_eq_one]
      exact Nat.dvd_gcd hord2 hord1
    have hq1 : (QuotientGroup.mk x : Q) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd1)
    exact (QuotientGroup.eq_one_iff x).mp hq1
  -- Define projection π : A →* P via a ↦ (a ^ m) ^ u
  let π : A →* P :=
    { toFun := fun a =>
        ⟨(a ^ (m : ℤ)) ^ u, hmemP _ (by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]
          have heq : (m : ℤ) * (u * (Nat.card P : ℤ)) = (Nat.card A : ℤ) * u := by
            rw [← hm_mul]; push_cast; ring
          rw [heq, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow])⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change (((a * b) ^ (m : ℤ)) ^ u : A) = ((a ^ (m : ℤ)) ^ u) * ((b ^ (m : ℤ)) ^ u)
        rw [mul_zpow, mul_zpow]) }
  have hπ_comp : ∀ x : P, π (P.toSubgroup.subtype x) = x := by
    intro x
    apply Subtype.ext
    change ((x.1 : A) ^ (m : ℤ)) ^ u = x.1
    rw [← zpow_mul]
    have hxP : (x.1 : A) ^ (Nat.card P : ℤ) = 1 := by
      rw [zpow_natCast, Nat.card_eq_fintype_card]
      have h := pow_card_eq_one (x := x)
      exact_mod_cast congrArg Subtype.val h
    calc
      (x.1 : A) ^ ((m : ℤ) * u) = (x.1 : A) ^ (1 - (Nat.card P : ℤ) * v) := by
        congr 1; linarith [hbez]
      _ = (x.1 : A) ^ (1 : ℤ) * ((x.1 : A) ^ (Nat.card P : ℤ)) ^ (-v) := by
        rw [sub_eq_add_neg, zpow_add, ← mul_neg, zpow_mul]
      _ = x.1 := by rw [hxP, one_zpow, zpow_one, mul_one]
  -- Every hom g : A →* B kills elements of order dividing m
  have hkill_m : ∀ (g : A →* B) (a : A), a ^ m = 1 → g a = 1 := by
    intro g a ha
    have h1 : (g a) ^ m = 1 := by rw [← map_pow, ha, map_one]
    obtain ⟨k, hk⟩ := hB (g a)
    have hcop : Nat.Coprime m (p ^ k) := by
      refine Nat.Coprime.pow_right k ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hd1 : p ∣ Nat.card P := by
        by_contra hnd
        have hfac0 : (Nat.card A).factorization p = 0 := by
          rw [hP_card] at hnd
          by_contra hne
          exact hnd (dvd_pow_self p hne)
        have hP1 : Nat.card P = 1 := by rw [hP_card, hfac0, pow_zero]
        have hmA : m = Nat.card A := by rw [← hm_mul, hP1, one_mul]
        rw [hmA] at hdvd
        have hpos : 1 ≤ (Nat.card A).factorization p :=
          (hp.dvd_iff_one_le_factorization (Nat.card_pos (α := A)).ne').mp hdvd
        omega
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp (hm_coprime.symm.coprime_dvd_left hd1) hdvd
    have hd1 : orderOf (g a) ∣ m := orderOf_dvd_of_pow_eq_one h1
    have hd2 : orderOf (g a) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
    have hord1 : orderOf (g a) ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hd1 hd2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord1)
  have hπ_surj : Function.Surjective π := fun x => ⟨P.toSubgroup.subtype x, hπ_comp x⟩
  let eqv : {f : A →* B // Function.Surjective f} ≃ {f : P →* B // Function.Surjective f} :=
    { toFun := fun ⟨g, hg⟩ =>
        ⟨g.comp P.toSubgroup.subtype, by
          intro b
          obtain ⟨a, rfl⟩ := hg b
          refine ⟨π a, ?_⟩
          show g (P.toSubgroup.subtype (π a)) = g a
          have hfactor : a * ((P.toSubgroup.subtype (π a))⁻¹) = (a ^ (Nat.card P : ℤ)) ^ v := by
            change a * (((a ^ (m : ℤ)) ^ u)⁻¹) = _
            rw [← zpow_mul, ← zpow_neg, ← zpow_one_add, ← zpow_mul]
            congr 1
            linarith [hbez]
          have hpowm : (a * (P.toSubgroup.subtype (π a))⁻¹) ^ m = 1 := by
            rw [hfactor, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
            have heq : (Nat.card P : ℤ) * (v * (m : ℤ)) = (Nat.card A : ℤ) * v := by
              rw [← hm_mul]; push_cast; ring
            rw [heq, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
          have hkg := hkill_m g _ hpowm
          rw [map_mul, map_inv, mul_inv_eq_one] at hkg
          exact hkg.symm⟩
      invFun := fun ⟨f, hf⟩ => ⟨f.comp π, hf.comp hπ_surj⟩
      left_inv := fun ⟨g, _⟩ => by
        apply Subtype.ext
        ext a
        change g (P.toSubgroup.subtype (π a)) = g a
        have hfactor : a * ((P.toSubgroup.subtype (π a))⁻¹) = (a ^ (Nat.card P : ℤ)) ^ v := by
          change a * (((a ^ (m : ℤ)) ^ u)⁻¹) = _
          rw [← zpow_mul, ← zpow_neg, ← zpow_one_add, ← zpow_mul]
          congr 1
          linarith [hbez]
        have hpowm : (a * (P.toSubgroup.subtype (π a))⁻¹) ^ m = 1 := by
          rw [hfactor, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
          have heq : (Nat.card P : ℤ) * (v * (m : ℤ)) = (Nat.card A : ℤ) * v := by
            rw [← hm_mul]; push_cast; ring
          rw [heq, zpow_mul, zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one, one_zpow]
        have hkg := hkill_m g _ hpowm
        rw [map_mul, map_inv, mul_inv_eq_one] at hkg
        exact hkg.symm
      right_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext
        ext x
        change f (π (P.toSubgroup.subtype x)) = f x
        rw [hπ_comp] }
  exact Nat.card_congr eqv

private lemma sylow_iso_iff_fixed {p : ℕ} [Fact p.Prime]
    {A G : Type*} [CommGroup A] [Finite A] [CommGroup G]
    (P : Sylow p A) :
    (∃ P' : Sylow p A, Nonempty (P' ≃* G)) ↔ Nonempty (P ≃* G) := by
  constructor
  · rintro ⟨P', ⟨e⟩⟩
    exact ⟨(P.equiv P').trans e⟩
  · exact fun h => ⟨P, h⟩

private abbrev FreeMod (p M m : ℕ) : Type := Fin m → Multiplicative (ZMod (p ^ M))

private lemma card_hom_freeMod {p M m : ℕ} [Fact p.Prime] {B : Type*} [CommGroup B] [Finite B]
    (hkill : ∀ b : B, b ^ (p ^ M) = 1) :
    Nat.card (FreeMod p M m →* B) = Nat.card B ^ m := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  have hmod_pow : ∀ (b : B) (n : ℕ), b ^ (n % p ^ M) = b ^ n := fun b n => by
    have hdiv : n = p ^ M * (n / p ^ M) + n % p ^ M := (Nat.div_add_mod n (p ^ M)).symm
    conv_rhs => rw [hdiv, pow_add, pow_mul, hkill b, one_pow, one_mul]
  let gen (i : Fin m) : FreeMod p M m := Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (p ^ M)))
  have hgen_decomp : ∀ x : FreeMod p M m,
      x = ∏ i : Fin m, (gen i) ^ (Multiplicative.toAdd (x i)).val := by
    intro x
    ext j
    rw [Finset.prod_apply]
    have hterm : ∀ i : Fin m, ((gen i) ^ (Multiplicative.toAdd (x i)).val) j =
        if j = i then x j else 1 := by
      intro i
      rw [Pi.pow_apply]
      dsimp only [gen]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl, Pi.mulSingle_eq_same]
        change Multiplicative.ofAdd ((Multiplicative.toAdd (x j)).val • (1 : ZMod (p ^ M))) = x j
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rfl
      · rw [if_neg hji, Pi.mulSingle_eq_of_ne hji, one_pow]
    simp_rw [hterm]
    simp
  let eqv : (FreeMod p M m →* B) ≃ (Fin m → B) :=
    { toFun := fun f i => f (gen i)
      invFun := fun v =>
        { toFun := fun x => ∏ i : Fin m, (v i) ^ (Multiplicative.toAdd (x i)).val
          map_one' := by
            refine Finset.prod_eq_one fun i _ => ?_
            have : (Multiplicative.toAdd ((1 : FreeMod p M m) i)).val = 0 := by
              change (0 : ZMod (p ^ M)).val = 0
              exact ZMod.val_zero
            rw [this, pow_zero]
          map_mul' := fun x y => by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hadd : (Multiplicative.toAdd ((x * y) i)).val =
                ((Multiplicative.toAdd (x i)).val + (Multiplicative.toAdd (y i)).val) % p ^ M := by
              change (Multiplicative.toAdd (x i * y i)).val = _
              rw [toAdd_mul, ZMod.val_add]
            rw [hadd, hmod_pow, pow_add] }
      left_inv := fun f => by
        apply MonoidHom.ext
        intro x
        change (∏ i : Fin m, (f (gen i)) ^ (Multiplicative.toAdd (x i)).val) = f x
        conv_rhs => rw [hgen_decomp x]
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow]
      right_inv := fun v => by
        funext j
        change (∏ i : Fin m, (v i) ^ (Multiplicative.toAdd ((gen j) i)).val) = v j
        by_cases hM : M = 0
        · subst hM
          have h1 : ∀ b : B, b = 1 := fun b => by simpa using hkill b
          rw [h1 (v j)]
          exact Finset.prod_eq_one fun i _ => by rw [h1 (v i), one_pow]
        · have hgt1 : 1 < p ^ M := one_lt_pow₀ hp.one_lt hM
          haveI : Fact (1 < p ^ M) := ⟨hgt1⟩
          have hterm : ∀ i : Fin m, (v i) ^ (Multiplicative.toAdd ((gen j) i)).val =
              if i = j then v j else 1 := by
            intro i
            dsimp only [gen]
            by_cases hij : i = j
            · subst hij
              rw [if_pos rfl, Pi.mulSingle_eq_same]
              change (v i) ^ (1 : ZMod (p ^ M)).val = v i
              rw [ZMod.val_one, pow_one]
            · rw [if_neg hij, Pi.mulSingle_eq_of_ne hij]
              change (v i) ^ (0 : ZMod (p ^ M)).val = 1
              rw [ZMod.val_zero, pow_zero]
          simp_rw [hterm]
          simp }
  rw [Nat.card_congr eqv, Nat.card_fun, Nat.card_fin]

private lemma tendsto_card_surj_freeMod {p M : ℕ} [Fact p.Prime] {B : Type*}
    [CommGroup B] [Finite B] (hkill : ∀ b : B, b ^ (p ^ M) = 1) :
    Tendsto
      (fun m : ℕ => (Nat.card {f : FreeMod p M m →* B // Function.Surjective f} : ℝ) /
        (Nat.card B : ℝ) ^ m)
      atTop (𝓝 1) := by
  haveI : Fintype B := Fintype.ofFinite B
  have hBpos : (0 : ℝ) < Nat.card B := by exact_mod_cast (Nat.card_pos (α := B))
  let PropSub : Finset (Subgroup B) := Finset.univ.filter (fun H : Subgroup B => H ≠ ⊤)
  have hH_le : ∀ H ∈ PropSub, (Nat.card H : ℝ) / (Nat.card B : ℝ) ≤ (2 : ℝ)⁻¹ := by
    intro H hH
    have hne : H ≠ ⊤ := (Finset.mem_filter.mp hH).2
    have hind : 2 ≤ H.index := by
      have h1 : H.index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
      have hpos : 0 < H.index := by
        by_contra h0
        have h0' : H.index = 0 := by omega
        have hmul0 := Subgroup.card_mul_index H
        rw [h0', mul_zero] at hmul0
        exact (Nat.card_pos (α := B)).ne' hmul0.symm
      omega
    have hmul : Nat.card H * H.index = Nat.card B := Subgroup.card_mul_index H
    have h2 : 2 * Nat.card H ≤ Nat.card B := by nlinarith
    have h2r : (2 : ℝ) * (Nat.card H : ℝ) ≤ (Nat.card B : ℝ) := by exact_mod_cast h2
    rw [div_le_iff₀ hBpos]
    linarith
  have hbound : ∀ m : ℕ,
      1 - ∑ H ∈ PropSub, ((Nat.card H : ℝ) / (Nat.card B : ℝ)) ^ m ≤
        (Nat.card {f : FreeMod p M m →* B // Function.Surjective f} : ℝ) / (Nat.card B : ℝ) ^ m ∧
      (Nat.card {f : FreeMod p M m →* B // Function.Surjective f} : ℝ) / (Nat.card B : ℝ) ^ m ≤ 1 := by
    intro m
    haveI : Fintype (FreeMod p M m →* B) := Fintype.ofFinite _
    have htot : Nat.card (FreeMod p M m →* B) = Nat.card B ^ m := card_hom_freeMod hkill
    have hle1 : Nat.card {f : FreeMod p M m →* B // Function.Surjective f} ≤ Nat.card B ^ m := by
      rw [← htot]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hnonsurj : Nat.card {f : FreeMod p M m →* B // ¬ Function.Surjective f} ≤
        ∑ H ∈ PropSub, Nat.card H ^ m := by
      let S_bad : Finset (FreeMod p M m →* B) :=
        Finset.univ.filter (fun f => ¬ Function.Surjective f)
      let S_H (H : Subgroup B) : Finset (FreeMod p M m →* B) :=
        Finset.univ.filter (fun f => f.range ≤ H)
      have hsub : S_bad ⊆ PropSub.biUnion S_H := by
        intro f hf
        have hns : ¬ Function.Surjective f := (Finset.mem_filter.mp hf).2
        have hne : f.range ≠ ⊤ := fun h => hns (MonoidHom.range_eq_top.mp h)
        exact Finset.mem_biUnion.mpr
          ⟨f.range, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      have hcard_H : ∀ H : Subgroup B, (S_H H).card ≤ Nat.card H ^ m := by
        intro H
        have hkillH : ∀ h : H, h ^ (p ^ M) = 1 := fun h => Subtype.ext (by simpa using hkill h.1)
        have hhomH : Nat.card (FreeMod p M m →* H) = Nat.card H ^ m := card_hom_freeMod hkillH
        rw [← hhomH]
        let liftH : S_H H → (FreeMod p M m →* H) := fun ⟨f, hf⟩ =>
          f.codRestrict H (fun x => (Finset.mem_filter.mp hf).2 ⟨x, rfl⟩)
        have hinj : Function.Injective liftH := by
          rintro ⟨f₁, _⟩ ⟨f₂, _⟩ heq
          apply Subtype.ext
          apply MonoidHom.ext
          intro x
          exact congrArg (fun g : FreeMod p M m →* H => (g x).1) heq
        have := Nat.card_le_card_of_injective liftH hinj
        simpa [Nat.card_coe_set_eq] using this
      calc
        Nat.card {f : FreeMod p M m →* B // ¬ Function.Surjective f} = S_bad.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        _ ≤ (PropSub.biUnion S_H).card := Finset.card_le_card hsub
        _ ≤ ∑ H ∈ PropSub, (S_H H).card := Finset.card_biUnion_le
        _ ≤ ∑ H ∈ PropSub, Nat.card H ^ m := Finset.sum_le_sum fun H _ => hcard_H H
    have hsplit : Nat.card {f : FreeMod p M m →* B // Function.Surjective f} +
        Nat.card {f : FreeMod p M m →* B // ¬ Function.Surjective f} = Nat.card B ^ m := by
      rw [← htot, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hcompl := Fintype.card_subtype_compl (fun f : FreeMod p M m →* B => Function.Surjective f)
      have hle := Fintype.card_subtype_le (fun f : FreeMod p M m →* B => Function.Surjective f)
      omega
    have hlo_real : (Nat.card B : ℝ) ^ m - ∑ H ∈ PropSub, (Nat.card H : ℝ) ^ m ≤
        (Nat.card {f : FreeMod p M m →* B // Function.Surjective f} : ℝ) := by
      have h1 : (Nat.card {f : FreeMod p M m →* B // Function.Surjective f} : ℝ) +
          (Nat.card {f : FreeMod p M m →* B // ¬ Function.Surjective f} : ℝ) = (Nat.card B : ℝ) ^ m := by
        exact_mod_cast hsplit
      have h2 : (Nat.card {f : FreeMod p M m →* B // ¬ Function.Surjective f} : ℝ) ≤
          ∑ H ∈ PropSub, (Nat.card H : ℝ) ^ m := by
        exact_mod_cast hnonsurj
      linarith
    have hpow_pos : (0 : ℝ) < (Nat.card B : ℝ) ^ m := pow_pos hBpos m
    constructor
    · rw [le_div_iff₀ hpow_pos, sub_mul, one_mul, Finset.sum_mul]
      have hsum_eq : ∑ H ∈ PropSub, ((Nat.card H : ℝ) / (Nat.card B : ℝ)) ^ m * (Nat.card B : ℝ) ^ m =
          ∑ H ∈ PropSub, (Nat.card H : ℝ) ^ m := by
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [div_pow, div_mul_cancel₀ _ hpow_pos.ne']
      rw [hsum_eq]
      exact hlo_real
    · rw [div_le_one hpow_pos]
      exact_mod_cast hle1
  have hlo_tend : Tendsto (fun m : ℕ => 1 - ∑ H ∈ PropSub, ((Nat.card H : ℝ) / (Nat.card B : ℝ)) ^ m)
      atTop (𝓝 1) := by
    have hsum0 : Tendsto (fun m : ℕ => ∑ H ∈ PropSub, ((Nat.card H : ℝ) / (Nat.card B : ℝ)) ^ m)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _H ∈ PropSub, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum PropSub fun H hH => ?_
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      linarith [hH_le H hH]
    simpa using tendsto_const_nhds.sub hsum0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend tendsto_const_nhds
    (fun m => (hbound m).1) (fun m => (hbound m).2)

private lemma pRank_ker_freeMod {p e m : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    (hkill : ∀ g : G, g ^ (p ^ e) = 1) (φ : FreeMod p (e + 1) m →* G) :
    pRank p φ.ker = m := by
  have hp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero (e + 1) hp.ne_zero⟩
  apply Nat.pow_right_injective hp.one_lt
  dsimp only
  rw [pow_pRank_eq_card_ker p φ.ker]
  -- Show (powPHom p φ.ker).ker ≃ (Fin m → ZMod p)
  let eqv : (powPHom p φ.ker).ker ≃ (Fin m → ZMod p) :=
    { toFun := fun ⟨⟨x, _⟩, _⟩ i => ((Multiplicative.toAdd (x i)).val / p ^ e : ℕ)
      invFun := fun c =>
        let y : FreeMod p (e + 1) m := fun i => Multiplicative.ofAdd ((c i).val : ZMod (p ^ (e + 1)))
        let x : FreeMod p (e + 1) m := y ^ (p ^ e)
        ⟨⟨x, by
          change φ (y ^ (p ^ e)) = 1
          rw [map_pow, hkill]⟩,
         by
          apply Subtype.ext
          change (y ^ (p ^ e)) ^ p = 1
          rw [← pow_mul, ← pow_succ]
          ext i
          show (y i) ^ (p ^ (e + 1)) = 1
          have h1 : (y i) ^ (p ^ (e + 1)) =
              Multiplicative.ofAdd ((p ^ (e + 1)) • Multiplicative.toAdd (y i)) := by
            rw [← ofAdd_nsmul]; rfl
          rw [h1, nsmul_eq_mul, ZMod.natCast_self, zero_mul]; rfl⟩
      left_inv := by
        rintro ⟨⟨x, hxK⟩, hxp⟩
        apply Subtype.ext
        apply Subtype.ext
        ext i
        have hxpi : (x i) ^ p = 1 := congrFun (congrArg Subtype.val hxp) i
        have hpa0 : (p : ZMod (p ^ (e + 1))) * Multiplicative.toAdd (x i) = 0 := by
          have h1 : Multiplicative.toAdd ((x i) ^ p) = p • Multiplicative.toAdd (x i) := toAdd_pow (x i) p
          have h2 : p • Multiplicative.toAdd (x i) = 0 := by
            rw [← h1, hxpi]; rfl
          simpa [nsmul_eq_mul] using h2
        let v : ℕ := (Multiplicative.toAdd (x i)).val
        have hdvd1 : p ^ (e + 1) ∣ p * v := by
          have : ((p * v : ℕ) : ZMod (p ^ (e + 1))) = 0 := by
            push_cast
            dsimp only [v]
            rwa [ZMod.natCast_zmod_val]
          exact (ZMod.natCast_eq_zero_iff _ _).mp this
        have hdvd2 : p ^ e ∣ v := by
          rw [pow_succ'] at hdvd1
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd1
        have hlt_p : v / p ^ e < p := by
          have hval_lt : v < p ^ (e + 1) := ZMod.val_lt _
          rw [pow_succ] at hval_lt
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hq_val : ((v / p ^ e : ℕ) : ZMod p).val = v / p ^ e := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_p]
        change (Multiplicative.ofAdd ((((v / p ^ e : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ (e + 1)))) ^ (p ^ e) = x i
        rw [hq_val]
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
        have hmul : ((p ^ e : ℕ) : ZMod (p ^ (e + 1))) * ((v / p ^ e : ℕ) : ZMod (p ^ (e + 1))) =
            ((p ^ e * (v / p ^ e) : ℕ) : ZMod (p ^ (e + 1))) := (Nat.cast_mul _ _).symm
        rw [hmul, Nat.mul_div_cancel' hdvd2]
        exact ZMod.natCast_zmod_val (Multiplicative.toAdd (x i))
      right_inv := fun c => by
        funext i
        have hc_lt : (c i).val < p := ZMod.val_lt _
        have hprod_lt : p ^ e * (c i).val < p ^ (e + 1) := by
          rw [pow_succ]
          exact Nat.mul_lt_mul_of_pos_left hc_lt (pow_pos hp.pos e)
        have hval : (Multiplicative.toAdd
            ((Multiplicative.ofAdd (((c i).val : ℕ) : ZMod (p ^ (e + 1)))) ^ (p ^ e))).val =
            p ^ e * (c i).val := by
          rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
          have hmul : ((p ^ e : ℕ) : ZMod (p ^ (e + 1))) * (((c i).val : ℕ) : ZMod (p ^ (e + 1))) =
              ((p ^ e * (c i).val : ℕ) : ZMod (p ^ (e + 1))) := (Nat.cast_mul _ _).symm
          rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt]
        change ((((Multiplicative.toAdd
            ((Multiplicative.ofAdd (((c i).val : ℕ) : ZMod (p ^ (e + 1)))) ^ (p ^ e))).val / p ^ e : ℕ)) : ZMod p) = c i
        rw [hval, Nat.mul_div_right _ (pow_pos hp.pos e), ZMod.natCast_zmod_val] }
  rw [Nat.card_congr eqv, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ZMod.card]

/- ### Section 5: Finite Representatives of Abelian Groups of Order `N` and Double Counting -/

private structure AbTable (N : ℕ) where
  mul : Fin N → Fin N → Fin N
  one : Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_comm : ∀ a b, mul a b = mul b a

private instance instFiniteAbTable (N : ℕ) : Finite (AbTable N) := by
  let f : AbTable N → (Fin N → Fin N → Fin N) × Fin N × (Fin N → Fin N) :=
    fun T => (T.mul, T.one, T.inv)
  have hinj : Function.Injective f := by
    intro T₁ T₂ h
    cases T₁; cases T₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  exact Finite.of_injective f hinj

private def AbTable.toCommGroup {N : ℕ} (T : AbTable N) : CommGroup (Fin N) :=
  { mul := T.mul
    one := T.one
    inv := T.inv
    div := fun a b => T.mul a (T.inv b)
    div_eq_mul_inv := fun _ _ => rfl
    mul_assoc := T.mul_assoc
    one_mul := T.one_mul
    mul_one := fun a => by
      change T.mul a T.one = a
      rw [T.mul_comm, T.one_mul]
    inv_mul_cancel := T.inv_mul_cancel
    mul_comm := T.mul_comm }

private def AbTable.toObj {N : ℕ} (T : AbTable N) : CommGrpCat.{0} :=
  letI : CommGroup (Fin N) := T.toCommGroup
  CommGrpCat.of (Fin N)

private def abTableSetoid (N : ℕ) : Setoid (AbTable N) where
  r T₁ T₂ := Nonempty (T₁.toObj ≃* T₂.toObj)
  iseqv :=
    { refl := fun _ => ⟨MulEquiv.refl _⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

private abbrev IsoClass (N : ℕ) : Type := Quotient (abTableSetoid N)

private instance instFiniteIsoClass (N : ℕ) : Finite (IsoClass N) :=
  Quotient.finite (abTableSetoid N)

private instance instFintypeIsoClass (N : ℕ) : Fintype (IsoClass N) :=
  Fintype.ofFinite _

private def repObj {N : ℕ} (c : IsoClass N) : CommGrpCat.{0} :=
  (Quotient.out c).toObj

private lemma card_repObj {N : ℕ} (c : IsoClass N) : Nat.card (repObj c) = N := by
  change Nat.card (Fin N) = N
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma finite_repObj {N : ℕ} (c : IsoClass N) : Finite (repObj c) := by
  change Finite (Fin N)
  infer_instance

private lemma existsUnique_isoClass {N : ℕ} {Q : Type*} [CommGroup Q] [Finite Q]
    (hcard : Nat.card Q = N) : ∃! c : IsoClass N, Nonempty (Q ≃* repObj c) := by
  haveI : Fintype Q := Fintype.ofFinite Q
  have hfc : Fintype.card Q = N := by rwa [← Nat.card_eq_fintype_card]
  let e : Q ≃ Fin N := Fintype.equivFinOfCardEq hfc
  let T : AbTable N :=
    { mul := fun a b => e (e.symm a * e.symm b)
      one := e 1
      inv := fun a => e ((e.symm a)⁻¹)
      mul_assoc := fun a b c => by simp [mul_assoc]
      one_mul := fun a => by simp
      inv_mul_cancel := fun a => by simp
      mul_comm := fun a b => by simp [mul_comm] }
  let eQ : Q ≃* T.toObj :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := fun x y => by
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  let c₀ : IsoClass N := Quotient.mk (abTableSetoid N) T
  have hc₀ : Nonempty (Q ≃* repObj c₀) := by
    have hrel : (abTableSetoid N).r (Quotient.out c₀) T := Quotient.exact (Quotient.out_eq c₀)
    obtain ⟨eOut⟩ := hrel
    exact ⟨eQ.trans eOut.symm⟩
  refine ⟨c₀, hc₀, ?_⟩
  rintro c ⟨ec⟩
  obtain ⟨ec₀⟩ := hc₀
  have h1 : (abTableSetoid N).r (Quotient.out c) (Quotient.out c₀) := ⟨ec.symm.trans ec₀⟩
  have heq : Quotient.mk (abTableSetoid N) (Quotient.out c) =
      Quotient.mk (abTableSetoid N) (Quotient.out c₀) := Quotient.sound h1
  rwa [Quotient.out_eq, Quotient.out_eq] at heq

private lemma double_count_surj (p : ℕ) [Fact p.Prime]
    {G : Type} [CommGroup G] [Fintype G]
    (P : Type*) [CommGroup P] [Finite P]
    [Fintype {φ : P →* G // Function.Surjective φ}] (k : ℕ) :
    let N := Nat.card G * p ^ k
    (∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ)) =
      ∑ c : IsoClass N,
        ((Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
          (Nat.card (repObj c ≃* repObj c) : ℝ)) *
        (Nat.card {π : P →* repObj c // Function.Surjective π} : ℝ) := by
  intro N
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Fintype P := Fintype.ofFinite P
  -- Define Pairs: (φ : Surj(P, G), M : Subgroup P) with M ≤ φ.ker and (φ.ker ⧸ M.subgroupOf φ.ker) ≃* ElemAb p k
  let Pairs := {pm : {φ : P →* G // Function.Surjective φ} × Subgroup P //
    pm.2 ≤ pm.1.1.ker ∧ Nonempty ((pm.1.1.ker ⧸ pm.2.subgroupOf pm.1.1.ker) ≃* ElemAb p k)}
  haveI : Fintype Pairs := Fintype.ofFinite _
  -- Way 1: Fiber Pairs by φ
  have hLHS : (Nat.card Pairs : ℝ) =
      ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ) := by
    let proj1 : Pairs → {φ : P →* G // Function.Surjective φ} := fun x => x.1.1
    have hfib : ∀ φ : {φ : P →* G // Function.Surjective φ},
        Nat.card {x : Pairs // proj1 x = φ} = qBinom p (pRank p φ.1.ker) k := by
      intro φ
      rw [← card_elemQuot_eq_qBinom p φ.1.ker k]
      let eqv : {x : Pairs // proj1 x = φ} ≃
          {M' : Subgroup φ.1.ker // Nonempty ((φ.1.ker ⧸ M') ≃* ElemAb p k)} :=
        { toFun := fun ⟨⟨⟨φ', M⟩, hle, hiso⟩, hEq⟩ =>
            have hφ : φ' = φ := hEq
            ⟨(M.subgroupOf φ'.1.ker).map (MulEquiv.subgroupCongr (by rw [hφ])).toMonoidHom, by
              rcases hiso with ⟨e⟩
              subst hφ
              refine ⟨?_⟩
              have hmap : (M.subgroupOf φ'.1.ker).map (MulEquiv.subgroupCongr rfl).toMonoidHom =
                  M.subgroupOf φ'.1.ker := by
                ext x
                simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
                constructor
                · rintro ⟨y, hy, rfl⟩; exact hy
                · intro hx; exact ⟨x, hx, rfl⟩
              exact (QuotientGroup.quotientMulEquivOfEq hmap).trans e⟩
          invFun := fun ⟨M', hiso⟩ =>
            ⟨⟨⟨φ, M'.map φ.1.ker.subtype⟩,
              by
                rintro x ⟨y, _, rfl⟩
                exact y.2,
              by
                rcases hiso with ⟨e⟩
                have hsub : (M'.map φ.1.ker.subtype).subgroupOf φ.1.ker = M' := by
                  ext ⟨y, hy⟩
                  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype]
                  constructor
                  · rintro ⟨⟨z, hz⟩, hzM, heq⟩
                    have hzy : (⟨z, hz⟩ : φ.1.ker) = ⟨y, hy⟩ := Subtype.ext heq
                    rwa [← hzy]
                  · intro hyM
                    exact ⟨⟨y, hy⟩, hyM, rfl⟩
                exact ⟨(QuotientGroup.quotientMulEquivOfEq hsub).trans e⟩⟩,
             rfl⟩
          left_inv := by
            rintro ⟨⟨⟨φ', M⟩, hle, hiso⟩, hEq⟩
            dsimp only [proj1] at hEq
            subst hEq
            apply Subtype.ext
            apply Subtype.ext
            dsimp only
            refine Prod.ext rfl ?_
            ext x
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            constructor
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
              exact hz
            · intro hx
              exact ⟨⟨x, hle hx⟩, ⟨⟨x, hle hx⟩, hx, rfl⟩, rfl⟩
          right_inv := by
            rintro ⟨M', hiso⟩
            apply Subtype.ext
            ext ⟨y, hy⟩
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype,
              MulEquiv.coe_toMonoidHom]
            constructor
            · rintro ⟨⟨z, hz⟩, ⟨⟨w, hw⟩, hwM, hzw⟩, hzy⟩
              have hwy : (⟨w, hw⟩ : φ.1.ker) = ⟨y, hy⟩ := Subtype.ext (hzw.trans (congrArg Subtype.val hzy))
              rwa [← hwy]
            · intro hyM
              exact ⟨⟨y, hy⟩, ⟨⟨y, hy⟩, hyM, rfl⟩, rfl⟩ }
      exact Nat.card_congr eqv
    let esig : Pairs ≃ Σ φ : {φ : P →* G // Function.Surjective φ}, {x : Pairs // proj1 x = φ} :=
      (Equiv.sigmaFiberEquiv proj1).symm
    have hnat : Nat.card Pairs = ∑ φ : {φ : P →* G // Function.Surjective φ},
        qBinom p (pRank p φ.1.ker) k := by
      haveI : ∀ φ, Fintype {x : Pairs // proj1 x = φ} := fun _ => Fintype.ofFinite _
      rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hfib]
    exact_mod_cast hnat
  -- Way 2: Fiber Pairs by the unique isomorphism class c : IsoClass N of P ⧸ M
  have hcard_quot : ∀ x : Pairs, Nat.card (P ⧸ x.1.2) = N := by
    rintro ⟨⟨⟨φ, hφ⟩, M⟩, hle, ⟨eK⟩⟩
    have h1 : Nat.card (P ⧸ φ.ker) = Nat.card G :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
    have h2 : Nat.card (φ.ker ⧸ M.subgroupOf φ.ker) = p ^ k := by
      rw [Nat.card_congr eK.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin, Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    -- Lagrange on P ⧸ M: |(P ⧸ M)| * |M| = |P| = |P ⧸ φ.ker| * |φ.ker| = |G| * |φ.ker ⧸ M'| * |M'|
    have hlagP : Nat.card M * Nat.card (P ⧸ M) = Nat.card P := Subgroup.card_mul_index M
    have hlagK : Nat.card φ.ker * Nat.card (P ⧸ φ.ker) = Nat.card P := Subgroup.card_mul_index φ.ker
    have hlagM : Nat.card (M.subgroupOf φ.ker) * Nat.card (φ.ker ⧸ M.subgroupOf φ.ker) = Nat.card φ.ker :=
      Subgroup.card_mul_index (M.subgroupOf φ.ker)
    have hM_eq : Nat.card (M.subgroupOf φ.ker) = Nat.card M := by
      let eM : M.subgroupOf φ.ker ≃ M :=
        { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨⟨x, hle hx⟩, hx⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Nat.card_congr eM
    rw [hM_eq, h2] at hlagM
    rw [← hlagM, h1] at hlagK
    have hMpos : 0 < Nat.card M := Nat.card_pos
    have heq : Nat.card M * Nat.card (P ⧸ M) = Nat.card M * (Nat.card G * p ^ k) := by
      rw [hlagP, ← hlagK]; ring
    exact Nat.eq_of_mul_eq_mul_left hMpos heq
  let cls (x : Pairs) : IsoClass N := Classical.choose (existsUnique_isoClass (hcard_quot x))
  have hcls_iso (x : Pairs) : Nonempty ((P ⧸ x.1.2) ≃* repObj (cls x)) :=
    (Classical.choose_spec (existsUnique_isoClass (hcard_quot x))).1
  have hcls_uniq (x : Pairs) (c : IsoClass N) (hc : Nonempty ((P ⧸ x.1.2) ≃* repObj c)) :
      cls x = c :=
    ((Classical.choose_spec (existsUnique_isoClass (hcard_quot x))).2 c hc).symm
  -- For each c : IsoClass N, relate fiber {x : Pairs // cls x = c} to Surj(P, repObj c) × ExtSurj(repObj c)
  have hRHS_c : ∀ c : IsoClass N,
      (Nat.card {x : Pairs // cls x = c} : ℝ) =
        ((Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
          (Nat.card (repObj c ≃* repObj c) : ℝ)) *
        (Nat.card {π : P →* repObj c // Function.Surjective π} : ℝ) := by
    intro c
    haveI : Finite (repObj c) := finite_repObj c
    haveI : Fintype (repObj c) := Fintype.ofFinite _
    let B := repObj c
    let SurjPB := {π : P →* B // Function.Surjective π}
    let ExtB := {ψ : B →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)}
    haveI : Fintype SurjPB := Fintype.ofFinite _
    haveI : Fintype ExtB := Fintype.ofFinite _
    haveI : Fintype {x : Pairs // cls x = c} := Fintype.ofFinite _
    let combine : SurjPB × ExtB → {x : Pairs // cls x = c} := fun ⟨⟨π, hπ⟩, ⟨ψ, hψ, hK⟩⟩ =>
      have hle : π.ker ≤ (ψ.comp π).ker := fun x hx => by
        change ψ (π x) = 1
        rw [hx, map_one]
      have hisoK : Nonempty (((ψ.comp π).ker ⧸ π.ker.subgroupOf (ψ.comp π).ker) ≃* ElemAb p k) := by
        rcases hK with ⟨eK⟩
        let res : (ψ.comp π).ker →* ψ.ker :=
          { toFun := fun ⟨x, hx⟩ => ⟨π x, hx⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
        have hres_surj : Function.Surjective res := by
          rintro ⟨b, hb⟩
          obtain ⟨x, rfl⟩ := hπ b
          exact ⟨⟨x, hb⟩, rfl⟩
        have hres_ker : res.ker = π.ker.subgroupOf (ψ.comp π).ker := by
          ext ⟨x, hx⟩
          simp [res, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
        exact ⟨(QuotientGroup.quotientMulEquivOfEq hres_ker.symm).trans
          ((QuotientGroup.quotientKerEquivOfSurjective res hres_surj).trans eK)⟩
      let x : Pairs := ⟨⟨⟨ψ.comp π, hψ.comp hπ⟩, π.ker⟩, hle, hisoK⟩
      ⟨x, hcls_uniq x c ⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩
    have hfib_aut : ∀ y : {x : Pairs // cls x = c},
        Nat.card {z : SurjPB × ExtB // combine z = y} = Nat.card (B ≃* B) := by
      rintro ⟨⟨⟨⟨φ, hφ⟩, M⟩, hle, ⟨eK⟩⟩, hc_eq⟩
      have he0_ne : Nonempty ((P ⧸ M) ≃* B) := by
        have h0 := hcls_iso ⟨⟨⟨φ, hφ⟩, M⟩, hle, ⟨eK⟩⟩
        rw [hc_eq] at h0
        exact h0
      obtain ⟨e0⟩ := he0_ne
      let π0 : P →* B := e0.toMonoidHom.comp (QuotientGroup.mk' M)
      have hπ0_surj : Function.Surjective π0 := e0.surjective.comp (QuotientGroup.mk'_surjective M)
      have hπ0_ker : π0.ker = M := by
        ext x
        simp [π0, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
      let ψ0 : B →* G := (QuotientGroup.lift M φ hle).comp e0.symm.toMonoidHom
      have hψ0_comp : ψ0.comp π0 = φ := by
        ext x
        change QuotientGroup.lift M φ hle (e0.symm (e0 (QuotientGroup.mk x))) = φ x
        rw [e0.symm_apply_apply]
        rfl
      have hψ0_surj : Function.Surjective ψ0 := by
        intro g
        obtain ⟨x, rfl⟩ := hφ g
        exact ⟨π0 x, congrFun (congrArg DFunLike.coe hψ0_comp) x⟩
      have hψ0_ker : Nonempty (ψ0.ker ≃* ElemAb p k) := by
        let res : φ.ker →* ψ0.ker :=
          { toFun := fun ⟨x, hx⟩ => ⟨π0 x, by
              change ψ0 (π0 x) = 1
              rw [← MonoidHom.comp_apply, hψ0_comp]
              exact hx⟩
            map_one' := Subtype.ext (map_one π0)
            map_mul' := fun x y => Subtype.ext (map_mul π0 x.1 y.1) }
        have hres_surj : Function.Surjective res := by
          rintro ⟨b, hb⟩
          obtain ⟨x, rfl⟩ := hπ0_surj b
          have hx : x ∈ φ.ker := by
            change φ x = 1
            rw [← hψ0_comp]
            exact hb
          exact ⟨⟨x, hx⟩, rfl⟩
        have hres_ker : res.ker = M.subgroupOf φ.ker := by
          ext ⟨x, hx⟩
          change (⟨π0 x, _⟩ : ψ0.ker) = 1 ↔ x ∈ M
          rw [Subtype.ext_iff]
          change π0 x = 1 ↔ x ∈ M
          rw [← MonoidHom.mem_ker, hπ0_ker]
        exact ⟨(QuotientGroup.quotientKerEquivOfSurjective res hres_surj).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq hres_ker).trans eK)⟩
      -- Bijection between fiber over y and B ≃* B
      let eqv : {z : SurjPB × ExtB // combine z = ⟨⟨⟨⟨φ, hφ⟩, M⟩, hle, ⟨eK⟩⟩, hc_eq⟩} ≃ (B ≃* B) :=
        { toFun := fun ⟨⟨⟨π, hπ⟩, ⟨ψ, hψ, _⟩⟩, hcomb⟩ =>
            have hM : π.ker = M := congrArg (fun u : {x : Pairs // cls x = c} => u.1.1.2) hcomb
            e0.symm.trans ((QuotientGroup.quotientMulEquivOfEq hM.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective π hπ))
          invFun := fun α =>
            ⟨⟨⟨α.toMonoidHom.comp π0, α.surjective.comp hπ0_surj⟩,
              ⟨ψ0.comp α.symm.toMonoidHom, hψ0_surj.comp α.symm.surjective, by
                rcases hψ0_ker with ⟨eψ0⟩
                let eker : (ψ0.comp α.symm.toMonoidHom).ker ≃* ψ0.ker :=
                  { toFun := fun ⟨b, hb⟩ => ⟨α.symm b, hb⟩
                    invFun := fun ⟨b, hb⟩ => ⟨α b, by
                      change ψ0 (α.symm (α b)) = 1
                      rw [α.symm_apply_apply]
                      exact hb⟩
                    left_inv := fun ⟨b, _⟩ => Subtype.ext (α.apply_symm_apply b)
                    right_inv := fun ⟨b, _⟩ => Subtype.ext (α.symm_apply_apply b)
                    map_mul' := fun x y => Subtype.ext (map_mul α.symm x.1 y.1) }
                exact ⟨eker.trans eψ0⟩⟩⟩,
             by
              apply Subtype.ext
              apply Subtype.ext
              apply Prod.ext
              · apply Subtype.ext
                ext x
                change ψ0 (α.symm (α (π0 x))) = φ x
                rw [α.symm_apply_apply]
                exact congrFun (congrArg DFunLike.coe hψ0_comp) x
              · ext x
                dsimp only [combine]
                simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
                  EmbeddingLike.map_eq_one_iff]
                rw [← MonoidHom.mem_ker, hπ0_ker]⟩
          left_inv := by
            rintro ⟨⟨⟨π, hπ⟩, ⟨ψ, hψ, _⟩⟩, hcomb⟩
            have hM : π.ker = M := congrArg (fun u : {x : Pairs // cls x = c} => u.1.1.2) hcomb
            have hcomp : ψ.comp π = φ :=
              congrArg (fun u : {x : Pairs // cls x = c} => u.1.1.1.1) hcomb
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext
              ext x
              change (QuotientGroup.quotientKerEquivOfSurjective π hπ)
                ((QuotientGroup.quotientMulEquivOfEq hM.symm) (e0.symm (e0 (QuotientGroup.mk x)))) = π x
              rw [e0.symm_apply_apply]
              rfl
            · apply Subtype.ext
              ext b
              obtain ⟨x, rfl⟩ := hπ b
              have hinv_b : (e0.symm.trans ((QuotientGroup.quotientMulEquivOfEq hM.symm).trans
                  (QuotientGroup.quotientKerEquivOfSurjective π hπ))).symm (π x) = π0 x := by
                apply (e0.symm.trans ((QuotientGroup.quotientMulEquivOfEq hM.symm).trans
                  (QuotientGroup.quotientKerEquivOfSurjective π hπ))).injective
                rw [MulEquiv.apply_symm_apply]
                change π x = (QuotientGroup.quotientKerEquivOfSurjective π hπ)
                  ((QuotientGroup.quotientMulEquivOfEq hM.symm) (e0.symm (e0 (QuotientGroup.mk x))))
                rw [e0.symm_apply_apply]
                rfl
              change ψ0 ((e0.symm.trans ((QuotientGroup.quotientMulEquivOfEq hM.symm).trans
                  (QuotientGroup.quotientKerEquivOfSurjective π hπ))).symm (π x)) = ψ (π x)
              rw [hinv_b]
              have h1 := congrFun (congrArg DFunLike.coe hψ0_comp) x
              have h2 := congrFun (congrArg DFunLike.coe hcomp) x
              exact h1.trans h2.symm
          right_inv := fun α => by
            apply MulEquiv.ext
            intro b
            obtain ⟨q, rfl⟩ := e0.surjective b
            induction q using QuotientGroup.induction_on with | H x =>
            change (QuotientGroup.quotientKerEquivOfSurjective (α.toMonoidHom.comp π0) (α.surjective.comp hπ0_surj))
              ((QuotientGroup.quotientMulEquivOfEq _) (e0.symm (e0 (QuotientGroup.mk x)))) = α (e0 (QuotientGroup.mk x))
            rw [e0.symm_apply_apply]
            rfl }
      exact Nat.card_congr eqv
    have hnat_c : Nat.card (SurjPB × ExtB) = Nat.card {x : Pairs // cls x = c} * Nat.card (B ≃* B) := by
      let esig : (SurjPB × ExtB) ≃
          Σ y : {x : Pairs // cls x = c}, {z : SurjPB × ExtB // combine z = y} :=
        (Equiv.sigmaFiberEquiv combine).symm
      haveI : ∀ y, Fintype {z : SurjPB × ExtB // combine z = y} := fun _ => Fintype.ofFinite _
      rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hfib_aut]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [Nat.card_prod] at hnat_c
    have haut_pos : (0 : ℝ) < Nat.card (B ≃* B) := by
      haveI : Nonempty (B ≃* B) := ⟨MulEquiv.refl B⟩
      exact_mod_cast (Nat.card_pos (α := B ≃* B))
    have hreal_c : (Nat.card SurjPB : ℝ) * (Nat.card ExtB : ℝ) =
        (Nat.card {x : Pairs // cls x = c} : ℝ) * (Nat.card (B ≃* B) : ℝ) := by
      exact_mod_cast hnat_c
    field_simp [haut_pos.ne']
    linarith
  have hRHS : (Nat.card Pairs : ℝ) = ∑ c : IsoClass N, (Nat.card {x : Pairs // cls x = c} : ℝ) := by
    let esig : Pairs ≃ Σ c : IsoClass N, {x : Pairs // cls x = c} := (Equiv.sigmaFiberEquiv cls).symm
    haveI : ∀ c, Fintype {x : Pairs // cls x = c} := fun _ => Fintype.ofFinite _
    have hnat : Nat.card Pairs = ∑ c : IsoClass N, Nat.card {x : Pairs // cls x = c} := by
      rw [Nat.card_congr esig, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hnat
  rw [← hLHS, hRHS]
  refine Finset.sum_congr rfl fun c _ => hRHS_c c

/- ### Section 6: Hall–Cohen–Lenstra Extension Weight Identity (via `FreeMod` Limit) -/

private lemma sum_extSurj_div_aut_eq (p : ℕ) [Fact p.Prime]
    {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p G) (k : ℕ) :
    let N := Nat.card G * p ^ k
    (∑ c : IsoClass N,
      (Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
        (Nat.card (repObj c ≃* repObj c) : ℝ)) =
      (1 : ℝ) / (qFall p k k : ℝ) := by
  intro N
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hG
  have hGcard : Nat.card G = p ^ e := he
  have hkillG : ∀ g : G, g ^ (p ^ e) = 1 := fun g => by
    rw [← hGcard, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hkillG1 : ∀ g : G, g ^ (p ^ (e + 1)) = 1 := fun g => by
    rw [pow_succ, pow_mul, hkillG g, one_pow]
  -- Define LHS(m) and RHS(m) from double_count_surj at P = FreeMod p (e + 1) m, divided by N ^ m
  have hNpos : (0 : ℝ) < N := by
    have : 0 < Nat.card G * p ^ k := mul_pos Nat.card_pos (pow_pos hp.pos k)
    exact_mod_cast this
  let ratio (m : ℕ) : ℝ :=
    (∑ c : IsoClass N,
      ((Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
        (Nat.card (repObj c ≃* repObj c) : ℝ)) *
      (Nat.card {π : FreeMod p (e + 1) m →* repObj c // Function.Surjective π} : ℝ)) / (N : ℝ) ^ m
  -- Limit of RHS(m) / N^m
  have hRHS_tend : Tendsto ratio atTop (𝓝 (∑ c : IsoClass N,
      (Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
        (Nat.card (repObj c ≃* repObj c) : ℝ))) := by
    have hrew : ratio = fun m => ∑ c : IsoClass N,
        ((Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
          (Nat.card (repObj c ≃* repObj c) : ℝ)) *
        ((Nat.card {π : FreeMod p (e + 1) m →* repObj c // Function.Surjective π} : ℝ) / (N : ℝ) ^ m) := by
      funext m
      dsimp only [ratio]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => by ring
    rw [hrew]
    refine tendsto_finsetSum Finset.univ fun c _ => ?_
    by_cases hne : Nonempty {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)}
    · obtain ⟨⟨ψ, _, ⟨eK⟩⟩⟩ := hne
      haveI : Finite (repObj c) := finite_repObj c
      have hkillB : ∀ b : repObj c, b ^ (p ^ (e + 1)) = 1 := fun b => by
        have hmem : b ^ (p ^ e) ∈ ψ.ker := by
          change ψ (b ^ (p ^ e)) = 1
          rw [map_pow, hkillG]
        have hpowp : (⟨b ^ (p ^ e), hmem⟩ : ψ.ker) ^ p = 1 := by
          apply eK.injective
          rw [map_pow, map_one, elemAb_pow_p]
        have hval := congrArg Subtype.val hpowp
        simpa [← pow_mul, ← pow_succ] using hval
      have ht := tendsto_card_surj_freeMod (p := p) (M := e + 1) (B := repObj c) hkillB
      rw [card_repObj c] at ht
      simpa using ht.const_mul
        ((Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} : ℝ) /
          (Nat.card (repObj c ≃* repObj c) : ℝ))
    · have h0 : Nat.card {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} = 0 := by
        haveI : IsEmpty {ψ : repObj c →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p k)} :=
          not_nonempty_iff.mp hne
        exact Nat.card_of_isEmpty
      simp [h0]
  -- Limit of LHS(m) / N^m
  have hLHS_eq : ∀ m : ℕ, ratio m =
      ((Nat.card {φ : FreeMod p (e + 1) m →* G // Function.Surjective φ} : ℝ) / (Nat.card G : ℝ) ^ m) *
      ((qBinom p m k : ℝ) / ((p : ℝ) ^ k) ^ m) := by
    intro m
    letI : Fintype {φ : FreeMod p (e + 1) m →* G // Function.Surjective φ} := Fintype.ofFinite _
    dsimp only [ratio]
    rw [← double_count_surj p (FreeMod p (e + 1) m) k]
    have hconst : ∀ φ : {φ : FreeMod p (e + 1) m →* G // Function.Surjective φ},
        (qBinom p (pRank p φ.1.ker) k : ℝ) = (qBinom p m k : ℝ) := fun φ => by
      rw [pRank_ker_freeMod hkillG φ.1]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    have hNmul : (N : ℝ) ^ m = (Nat.card G : ℝ) ^ m * ((p : ℝ) ^ k) ^ m := by
      dsimp only [N]
      push_cast
      rw [mul_pow]
    rw [hNmul]
    ring
  have hLHS_tend : Tendsto ratio atTop (𝓝 ((1 : ℝ) / (qFall p k k : ℝ))) := by
    rw [show ratio = fun m =>
      ((Nat.card {φ : FreeMod p (e + 1) m →* G // Function.Surjective φ} : ℝ) / (Nat.card G : ℝ) ^ m) *
      ((qBinom p m k : ℝ) / ((p : ℝ) ^ k) ^ m) from funext hLHS_eq]
    have ht1 := tendsto_card_surj_freeMod (p := p) (M := e + 1) (B := G) hkillG1
    have ht2 : Tendsto (fun m : ℕ => (qBinom p m k : ℝ) / ((p : ℝ) ^ k) ^ m)
        atTop (𝓝 ((1 : ℝ) / (qFall p k k : ℝ))) := by
      have hqF_ne : (qFall p k k : ℝ) ≠ 0 := by exact_mod_cast (qFall_pos_diag hp.two_le k).ne'
      have hprod_tend : Tendsto (fun m : ℕ => ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m))
          atTop (𝓝 1) := by
        have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range k, (1 : ℝ) := by simp
        rw [h1]
        refine tendsto_finsetProd _ fun j _ => ?_
        have hpow0 : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
        have hdiv0 : Tendsto (fun m : ℕ => (p : ℝ) ^ j / (p : ℝ) ^ m) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv, inv_pow] using hpow0.const_mul ((p : ℝ) ^ j)
        simpa using tendsto_const_nhds.sub hdiv0
      have hdiv_tend : Tendsto
          (fun m : ℕ => (∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m)) / (qFall p k k : ℝ))
          atTop (𝓝 (1 / (qFall p k k : ℝ))) := hprod_tend.div_const _
      refine hdiv_tend.congr' ?_
      filter_upwards [eventually_ge_atTop k] with m hmk
      have hqB : (qBinom p m k : ℝ) * (qFall p k k : ℝ) = (qFall p m k : ℝ) := by
        exact_mod_cast qBinom_mul_qFall p hp.one_lt.le m k
      have hqF_cast : (qFall p m k : ℝ) = ∏ j ∈ Finset.range k, ((p : ℝ) ^ m - (p : ℝ) ^ j) := by
        rw [qFall, Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjm : j ≤ m := le_trans (Finset.mem_range.mp hj).le hmk
        have hle : p ^ j ≤ p ^ m := Nat.pow_le_pow_right hp.one_lt.le hjm
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
      have hpow_eq : ((p : ℝ) ^ k) ^ m = ((p : ℝ) ^ m) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hprod_div : (qFall p m k : ℝ) / ((p : ℝ) ^ k) ^ m =
          ∏ j ∈ Finset.range k, (1 - (p : ℝ) ^ j / (p : ℝ) ^ m) := by
        rw [hqF_cast, hpow_eq]
        have hpm_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m (by exact_mod_cast hp.ne_zero)
        have hden : ((p : ℝ) ^ m) ^ k = ∏ _j ∈ Finset.range k, (p : ℝ) ^ m := by simp
        rw [hden, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [sub_div, div_self hpm_ne]
      rw [← hprod_div]
      have hB_eq : (qBinom p m k : ℝ) = (qFall p m k : ℝ) / (qFall p k k : ℝ) :=
        eq_div_of_mul_eq hqF_ne hqB
      rw [hB_eq, div_div, div_div, mul_comm]
    simpa using ht1.mul ht2
  exact tendsto_nhds_unique hRHS_tend hLHS_tend

/- ### Section 7: Final Proof of `H2` -/

private lemma main_proof :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2 := by
  intro p _ hp2 G _ _ hG ε hε
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hautG_pos : (0 : ℝ) < Nat.card (G ≃* G) := by
    haveI : Nonempty (G ≃* G) := ⟨MulEquiv.refl G⟩
    exact_mod_cast (Nat.card_pos (α := G ≃* G))
  -- Rewrite cohenLenstraWeight p 0 G
  have hweight : cohenLenstraWeight p 0 G =
      (∏' k : ℕ, (1 - (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))) / (Nat.card (G ≃* G) : ℝ) := by
    simp [cohenLenstraWeight]
  -- Convergence of S N = (1 / |Aut G|) * ∑_{k=0}^N (-1)^k / ∏_{j=0}^{k-1} (p^{j+1} - 1)
  let S (N : ℕ) : ℝ :=
    (∑ k ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ)
  have hS_tend : Tendsto S atTop (𝓝 (cohenLenstraWeight p 0 G)) := by
    rw [hweight]
    exact (tendsto_euler_q_series hp3).div_const _
  -- Choose M so that N_lo = 2 * M + 1 (odd) and N_hi = 2 * M + 2 (even) are within ε of weight
  have hev_lo : ∀ᶠ N in atTop, cohenLenstraWeight p 0 G - ε < S N :=
    (tendsto_order.1 hS_tend).1 (cohenLenstraWeight p 0 G - ε) (by linarith)
  have hev_hi : ∀ᶠ N in atTop, S N < cohenLenstraWeight p 0 G + ε :=
    (tendsto_order.1 hS_tend).2 (cohenLenstraWeight p 0 G + ε) (by linarith)
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hev_lo.and hev_hi)
  let N_lo : ℕ := 2 * M₀ + 1
  let N_hi : ℕ := 2 * M₀ + 2
  have hN_lo_odd : Odd N_lo := ⟨M₀, rfl⟩
  have hN_hi_even : Even N_hi := ⟨M₀ + 1, by omega⟩
  have hS_lo : cohenLenstraWeight p 0 G - ε < S N_lo := (hM₀ N_lo (by omega)).1
  have hS_hi : S N_hi < cohenLenstraWeight p 0 G + ε := (hM₀ N_hi (by omega)).2
  -- Build finite index type Σ k : Fin (N_hi + 1), IsoClass (Nat.card G * p ^ k.1)
  let Idx := Σ k : Fin (N_hi + 1), IsoClass (Nat.card G * p ^ k.1)
  let n : ℕ := Fintype.card Idx
  let eIdx : Idx ≃ Fin n := Fintype.equivFin Idx
  let B_idx (x : Idx) : CommGrpCat.{0} := repObj x.2
  let coeff (x : Idx) : ℝ :=
    ((-1 : ℝ) ^ x.1.1 * (p : ℝ) ^ (x.1.1 * (x.1.1 - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
      ((Nat.card {ψ : repObj x.2 →* G // Function.Surjective ψ ∧ Nonempty (ψ.ker ≃* ElemAb p x.1.1)} : ℝ) /
        (Nat.card (repObj x.2 ≃* repObj x.2) : ℝ))
  let l_idx (x : Idx) : ℝ := if x.1.1 ≤ N_lo then coeff x else 0
  let u_idx (x : Idx) : ℝ := coeff x
  refine ⟨n, fun i => B_idx (eIdx.symm i), fun i => l_idx (eIdx.symm i), fun i => u_idx (eIdx.symm i),
    ?_, ?_, ?_, ?_⟩
  · -- Each B i is a finite abelian p-group
    intro i
    let x := eIdx.symm i
    have hfinB : Finite (repObj x.2) := finite_repObj x.2
    refine ⟨hfinB, ?_⟩
    obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hG
    rw [IsPGroup.iff_card]
    refine ⟨e + x.1.1, ?_⟩
    change Nat.card (repObj x.2) = p ^ (e + x.1.1)
    have hcard_x : Nat.card (repObj x.2) = Nat.card G * p ^ x.1.1 := card_repObj x.2
    rw [hcard_x]
    generalize x.1.1 = k
    rw [he, pow_add]
  · -- ∑ i, l i = S N_lo > weight - ε
    have hsum_l : ∑ i : Fin n, l_idx (eIdx.symm i) = S N_lo := by
      rw [Equiv.sum_comp eIdx.symm l_idx]
      dsimp only [Idx]
      rw [Fintype.sum_sigma]
      have hlevel : ∀ k : Fin (N_hi + 1),
          ∑ c : IsoClass (Nat.card G * p ^ k.1), l_idx ⟨k, c⟩ =
            if k.1 ≤ N_lo then
              ((-1 : ℝ) ^ k.1 / (∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ)
            else 0 := by
        intro k
        by_cases hk : k.1 ≤ N_lo
        · simp only [l_idx, if_pos hk, coeff, ← Finset.mul_sum]
          rw [sum_extSurj_div_aut_eq p hG k.1]
          have hdiag : (qFall p k.1 k.1 : ℝ) =
              (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) * ∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1) := by
            have hnat := qFall_diag_eq p hp.one_lt.le k.1
            have hcast : (qFall p k.1 k.1 : ℝ) =
                ((p ^ (k.1 * (k.1 - 1) / 2) * ∏ j ∈ Finset.range k.1, (p ^ (j + 1) - 1) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            rw [hcast, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
            congr 1
            refine Finset.prod_congr rfl fun j _ => ?_
            have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow _ _ hp.one_lt.le
            rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
          rw [hdiag]
          have hp_pow_ne : (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) ≠ 0 := by positivity
          have hden_ne : (∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1)) ≠ 0 :=
            (euler_denom_pos hp.two_le k.1).ne'
          field_simp [hp_pow_ne, hden_ne, hautG_pos.ne']
        · simp [l_idx, hk]
      simp_rw [hlevel]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ N_lo then
        ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ)
        else 0) (N_hi + 1)]
      have hrange : ∑ k ∈ Finset.range (N_hi + 1),
          (if k ≤ N_lo then
            ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ)
          else 0) =
          ∑ k ∈ Finset.range (N_lo + 1),
            ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ) := by
        rw [show N_hi + 1 = (N_lo + 1) + 1 by omega, Finset.sum_range_succ]
        have hlast : ¬ (N_lo + 1 ≤ N_lo) := by omega
        rw [if_neg hlast, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [hrange, ← Finset.sum_div]
    rw [hsum_l]
    exact hS_lo
  · -- ∑ i, u i = S N_hi < weight + ε
    have hsum_u : ∑ i : Fin n, u_idx (eIdx.symm i) = S N_hi := by
      rw [Equiv.sum_comp eIdx.symm u_idx]
      dsimp only [Idx]
      rw [Fintype.sum_sigma]
      have hlevel : ∀ k : Fin (N_hi + 1),
          ∑ c : IsoClass (Nat.card G * p ^ k.1), u_idx ⟨k, c⟩ =
            ((-1 : ℝ) ^ k.1 / (∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ) := by
        intro k
        simp only [u_idx, coeff, ← Finset.mul_sum]
        rw [sum_extSurj_div_aut_eq p hG k.1]
        have hdiag : (qFall p k.1 k.1 : ℝ) =
            (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) * ∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1) := by
          have hnat := qFall_diag_eq p hp.one_lt.le k.1
          have hcast : (qFall p k.1 k.1 : ℝ) =
              ((p ^ (k.1 * (k.1 - 1) / 2) * ∏ j ∈ Finset.range k.1, (p ^ (j + 1) - 1) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          rw [hcast, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          have h1 : 1 ≤ p ^ (j + 1) := Nat.one_le_pow _ _ hp.one_lt.le
          rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
        rw [hdiag]
        have hp_pow_ne : (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) ≠ 0 := by positivity
        have hden_ne : (∏ j ∈ Finset.range k.1, ((p : ℝ) ^ (j + 1) - 1)) ≠ 0 :=
          (euler_denom_pos hp.two_le k.1).ne'
        field_simp [hp_pow_ne, hden_ne, hautG_pos.ne']
      simp_rw [hlevel]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ((-1 : ℝ) ^ k / (∏ j ∈ Finset.range k, ((p : ℝ) ^ (j + 1) - 1))) / (Nat.card (G ≃* G) : ℝ)) (N_hi + 1),
        ← Finset.sum_div]
    rw [hsum_u]
    exact hS_hi
  · -- Pointwise lower and upper bounds for every finite abelian group A
    intro A _ _
    obtain ⟨P⟩ : Nonempty (Sylow p A) := inferInstance
    have hP_pg : IsPGroup p P := P.isPGroup'
    haveI : Fintype {φ : P →* G // Function.Surjective φ} := Fintype.ofFinite _
    -- Rewrite ∑ i, coeff * |Surj(A, B_i)| in terms of P and qBinom
    have hsurj_eq : ∀ x : Idx,
        (Nat.card {f : A →* B_idx x // Function.Surjective f} : ℝ) =
          (Nat.card {f : P →* B_idx x // Function.Surjective f} : ℝ) := by
      intro x
      haveI : Finite (repObj x.2) := finite_repObj x.2
      have hBx_pg : IsPGroup p (B_idx x) := by
        obtain ⟨e, he⟩ := IsPGroup.iff_card.mp hG
        rw [IsPGroup.iff_card]
        refine ⟨e + x.1.1, ?_⟩
        change Nat.card (repObj x.2) = p ^ (e + x.1.1)
        have hcard_x : Nat.card (repObj x.2) = Nat.card G * p ^ x.1.1 := card_repObj x.2
        rw [hcard_x]
        generalize x.1.1 = k
        rw [he, pow_add]
      exact_mod_cast card_surj_eq_sylow hBx_pg P
    have hlevel_eval : ∀ k : Fin (N_hi + 1),
        ∑ c : IsoClass (Nat.card G * p ^ k.1),
          coeff ⟨k, c⟩ * (Nat.card {f : A →* B_idx ⟨k, c⟩ // Function.Surjective f} : ℝ) =
        ((-1 : ℝ) ^ k.1 * (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
          ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k.1 : ℝ) := by
      intro k
      simp_rw [hsurj_eq]
      dsimp only [coeff, B_idx]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [← double_count_surj p P k.1]
    have hlo_eval :
        ∑ i : Fin n, l_idx (eIdx.symm i) *
            (Nat.card {f : A →* B_idx (eIdx.symm i) // Function.Surjective f} : ℝ) =
        (∑ φ : {φ : P →* G // Function.Surjective φ},
          ∑ k ∈ Finset.range (N_lo + 1),
            (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p (pRank p φ.1.ker) k : ℝ)) /
          (Nat.card (G ≃* G) : ℝ) := by
      rw [Equiv.sum_comp eIdx.symm (fun x => l_idx x * (Nat.card {f : A →* B_idx x // Function.Surjective f} : ℝ))]
      dsimp only [Idx]
      rw [Fintype.sum_sigma]
      have hterm : ∀ k : Fin (N_hi + 1),
          ∑ c : IsoClass (Nat.card G * p ^ k.1),
            l_idx ⟨k, c⟩ * (Nat.card {f : A →* B_idx ⟨k, c⟩ // Function.Surjective f} : ℝ) =
          if k.1 ≤ N_lo then
            ((-1 : ℝ) ^ k.1 * (p : ℝ) ^ (k.1 * (k.1 - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
              ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k.1 : ℝ)
          else 0 := by
        intro k
        by_cases hk : k.1 ≤ N_lo
        · simp only [l_idx, if_pos hk]
          exact hlevel_eval k
        · simp [l_idx, hk]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ N_lo then
        ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
          ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ)
        else 0) (N_hi + 1)]
      rw [show N_hi + 1 = (N_lo + 1) + 1 by omega, Finset.sum_range_succ,
        if_neg (by omega : ¬ (N_lo + 1 ≤ N_lo)), add_zero]
      have hcongr : ∑ k ∈ Finset.range (N_lo + 1),
          (if k ≤ N_lo then
            ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
              ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ)
          else 0) =
          (∑ k ∈ Finset.range (N_lo + 1),
            ∑ φ : {φ : P →* G // Function.Surjective φ},
              (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p (pRank p φ.1.ker) k : ℝ)) /
            (Nat.card (G ≃* G) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), div_mul_eq_mul_div, Finset.mul_sum]
      rw [hcongr, Finset.sum_comm]
    have hhi_eval :
        ∑ i : Fin n, u_idx (eIdx.symm i) *
            (Nat.card {f : A →* B_idx (eIdx.symm i) // Function.Surjective f} : ℝ) =
        (∑ φ : {φ : P →* G // Function.Surjective φ},
          ∑ k ∈ Finset.range (N_hi + 1),
            (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p (pRank p φ.1.ker) k : ℝ)) /
          (Nat.card (G ≃* G) : ℝ) := by
      rw [Equiv.sum_comp eIdx.symm (fun x => u_idx x * (Nat.card {f : A →* B_idx x // Function.Surjective f} : ℝ))]
      dsimp only [Idx]
      rw [Fintype.sum_sigma]
      simp_rw [show ∀ k : Fin (N_hi + 1), ∀ c : IsoClass (Nat.card G * p ^ k.1), u_idx ⟨k, c⟩ = coeff ⟨k, c⟩ from fun _ _ => rfl]
      simp_rw [hlevel_eval]
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
          ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ)) (N_hi + 1)]
      have hcongr : ∑ k ∈ Finset.range (N_hi + 1),
          ((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) / (Nat.card (G ≃* G) : ℝ)) *
            ∑ φ : {φ : P →* G // Function.Surjective φ}, (qBinom p (pRank p φ.1.ker) k : ℝ) =
          (∑ k ∈ Finset.range (N_hi + 1),
            ∑ φ : {φ : P →* G // Function.Surjective φ},
              (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p (pRank p φ.1.ker) k : ℝ)) /
            (Nat.card (G ≃* G) : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_mul_eq_mul_div, Finset.mul_sum]
      rw [hcongr, Finset.sum_comm]
    -- Now split on whether P ≃* G
    dsimp only
    rw [sylow_iso_iff_fixed P, hlo_eval, hhi_eval]
    by_cases hiso : Nonempty (P ≃* G)
    · rw [if_pos hiso]
      obtain ⟨ePG⟩ := hiso
      have hcardPG : Nat.card P = Nat.card G := Nat.card_congr ePG.toEquiv
      have hrank0 : ∀ φ : {φ : P →* G // Function.Surjective φ}, pRank p φ.1.ker = 0 := by
        intro ⟨φ, hφ⟩
        rw [pRank_eq_zero_iff p φ.ker (hP_pg.to_subgroup φ.ker)]
        have hlag := Subgroup.card_mul_index φ.ker
        have hq : Nat.card (P ⧸ φ.ker) = Nat.card G :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
        rw [Subgroup.index_eq_card, hq, hcardPG] at hlag
        have hGpos : 0 < Nat.card G := Nat.card_pos
        nlinarith
      have hsurj_card : Fintype.card {φ : P →* G // Function.Surjective φ} = Nat.card (G ≃* G) := by
        rw [← Nat.card_eq_fintype_card]
        let eqv : {φ : P →* G // Function.Surjective φ} ≃ (G ≃* G) :=
          { toFun := fun ⟨φ, hφ⟩ =>
              have hbij : Function.Bijective (φ.comp ePG.symm.toMonoidHom) :=
                ⟨(Finite.injective_iff_surjective).mpr (hφ.comp ePG.symm.surjective),
                  hφ.comp ePG.symm.surjective⟩
              MulEquiv.ofBijective _ hbij
            invFun := fun α => ⟨α.toMonoidHom.comp ePG.toMonoidHom, α.surjective.comp ePG.surjective⟩
            left_inv := fun ⟨φ, _⟩ => by
              apply Subtype.ext
              ext x
              change φ (ePG.symm (ePG x)) = φ x
              rw [ePG.symm_apply_apply]
            right_inv := fun α => by
              ext g
              change α (ePG (ePG.symm g)) = α g
              rw [ePG.apply_symm_apply] }
        exact Nat.card_congr eqv
      have heval_both : ∀ N : ℕ,
          (∑ φ : {φ : P →* G // Function.Surjective φ},
            ∑ k ∈ Finset.range (N + 1),
              (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1) / 2) * (qBinom p (pRank p φ.1.ker) k : ℝ)) /
            (Nat.card (G ≃* G) : ℝ) = 1 := by
        intro N
        simp_rw [hrank0, qBinom_alt_sum_zero]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hsurj_card,
          div_self hautG_pos.ne']
      rw [heval_both N_lo, heval_both N_hi]
      exact ⟨le_rfl, le_rfl⟩
    · rw [if_neg hiso]
      have hrank_pos : ∀ φ : {φ : P →* G // Function.Surjective φ}, 1 ≤ pRank p φ.1.ker := by
        intro ⟨φ, hφ⟩
        by_contra h0
        dsimp only at h0
        have hr0 : pRank p φ.ker = 0 := by omega
        have hker1 : Nat.card φ.ker = 1 :=
          (pRank_eq_zero_iff p φ.ker (hP_pg.to_subgroup φ.ker)).mp hr0
        have hinj : Function.Injective φ := by
          rw [← MonoidHom.ker_eq_bot_iff]
          ext x
          simp only [Subgroup.mem_bot]
          constructor
          · intro hx
            have : Subsingleton φ.ker := (Nat.card_eq_one_iff_unique.mp hker1).1
            exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ 1)
          · rintro rfl; exact map_one φ
        exact hiso ⟨MulEquiv.ofBijective φ ⟨hinj, hφ⟩⟩
      constructor
      · exact div_nonpos_of_nonpos_of_nonneg
          (Finset.sum_nonpos fun φ _ => qBinom_alt_sum_nonpos_of_odd p _ (hrank_pos φ) hN_lo_odd)
          hautG_pos.le
      · exact div_nonneg
          (Finset.sum_nonneg fun φ _ => qBinom_alt_sum_nonneg_of_even p _ (hrank_pos φ) hN_hi_even)
          hautG_pos.le

end

end OMA.Proof_CohenLenstra_R2_H2

theorem OMA.solution :
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_imaginary_quadratic_p_sylow_conjecture_R2.H2 :=
  OMA.Proof_CohenLenstra_R2_H2.main_proof

