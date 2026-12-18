import OMAReductions.R_mo_368072_R1

/-!
# Proof of `mo-368072.R1.H1`: Truncated weighted Domb sum modulo `p²`

We prove Mao and Liu's modulo `p²` evaluation of the truncated weighted Domb sum
`S = ∑_{k < p} domb k * a^k` for primes `p > 3` and `4 * a ≡ 1 (mod p²)`:
- if `p = x² + 3 y²`, then `S ≡ 4 x² - 2 p (mod p²)`,
- if `p % 3 = 2`, then `S ≡ 0 (mod p²)`.

Our proof is completely self-contained and elementary:
1. Creative telescoping establishes the Chan-Tanigawa-Yang-Zudilin identity
   `domb n = ∑_{2k ≤ n} C(2k,k)² C(3k,k) C(n+k,3k) 4^{n-2k}`.
2. Summing over `n < p` via hockey-stick and Lagrange interpolation reduces `S` modulo `p²`
   to `p * ∏_{j=1}^{(p-1)/2} (3j - 1) / (3j + 1)`, immediately proving `S ≡ 0 (mod p²)` when
   `p % 3 = 2`.
3. For `p = 6r + 1 = x² + 3y²`, the Jacobi sum `J = J(χ₂, χ₃²)` in the Eisenstein integers
   satisfies `J² + conj(J)² = 4x² - 2p`. Mapping `ℤ[ω] → ZMod (p²)` via a Teichmüller cube
   root of unity shows `SJ² ≡ 4x² - 2p (mod p²)`.
4. Expanding `SJ` via Babbage's theorem, Lucas's theorem, and finite harmonic identities
   matches `SJ²` with `p * F(3r)` modulo `p²`.
-/

namespace OMA.P_mo_368072_R1_H1

open Finset BigOperators OMA.S_mo_368072
open scoped Nat

private lemma prod_Icc_id (n : ℕ) : ∏ i ∈ Icc 1 n, i = n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [h, prod_insert (by simp), ih, Nat.factorial_succ]

private lemma prod_Icc_id_cast {R : Type*} [CommSemiring R] (n : ℕ) :
    (∏ i ∈ Icc 1 n, (i : R)) = (n ! : R) := by
  rw [← Nat.cast_prod, prod_Icc_id]

private lemma zmod_p_sq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 2)

private lemma zmod_castHom_val {p : ℕ} [NeZero p] (u : ZMod (p ^ 2)) :
    (u.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) u := by
  have h := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) u.val
  rw [ZMod.natCast_zmod_val] at h
  exact h.symm

private lemma nat_ne_zero_zmod {p n : ℕ} (_hp : p.Prime) (h0 : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have hle : p ≤ n := Nat.le_of_dvd h0 hd
  omega

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  exact_mod_cast nat_ne_zero_zmod hp (by decide) hp2

private lemma three_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  exact_mod_cast nat_ne_zero_zmod hp (by decide) hp3

private lemma six_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (6 : ZMod p) ≠ 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne_zero_zmod hp (by omega)
  have h3 := three_ne_zero_zmod hp hp3
  rw [show (6 : ZMod p) = 2 * 3 by norm_num]
  exact mul_ne_zero h2 h3

/- Section 1: Chan-Tanigawa-Yang-Zudilin identity via creative telescoping -/

private def F1 (n k : ℕ) : ℚ :=
  ((n.choose k : ℚ) ^ 2) * ((2 * k).choose k : ℚ) * ((2 * (n - k)).choose (n - k) : ℚ)

private def F2 (n k : ℕ) : ℚ :=
  (((2 * k).choose k : ℚ) ^ 2) * ((3 * k).choose k : ℚ) * ((n + k).choose (3 * k) : ℚ) *
    ((4 : ℚ) ^ n / (16 : ℚ) ^ k)

private def P1 (n k : ℚ) : ℚ :=
  -4 + 22 * k - 32 * n - 24 * k ^ 2 + 74 * n * k - 52 * n ^ 2 +
    8 * k ^ 3 - 36 * n * k ^ 2 + 52 * n ^ 2 * k - 24 * n ^ 3

private def G1 (n k : ℕ) : ℚ :=
  if k = 0 ∨ n + 1 < k then 0
  else if k = n + 1 then -((n + 1 : ℚ) ^ 3) * ((2 * n + 2).choose (n + 1) : ℚ)
  else P1 (n : ℚ) (k : ℚ) * ((k : ℚ) ^ 3 / ((n + 1 - k : ℕ) : ℚ) ^ 3) * F1 n k

private def G2 (n k : ℕ) : ℚ :=
  if k = 0 ∨ n + 1 < 2 * k then 0
  else if 2 * k = n + 1 then -((n + 1 : ℚ) ^ 3) * F2 (n + 1) k
  else (-48 * (3 * (n : ℚ) + 1) * (k : ℚ) ^ 4 /
    (((n + k : ℕ) : ℚ) * ((n + 1 - 2 * k : ℕ) : ℚ))) * F2 n k

private def Lop (F : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  ((n + 1 : ℚ) ^ 3) * F (n + 1) k -
    2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * F n k +
    64 * ((n : ℚ) ^ 3) * F (n - 1) k

private lemma central_succ_q (m : ℕ) :
    (((2 * (m + 1)).choose (m + 1) : ℚ)) =
      2 * (2 * (m : ℚ) + 1) / ((m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by
  have h1 : (2 * (m + 1)).choose (m + 1) * (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
    have := Nat.add_one_mul_choose_eq (2 * m + 1) m
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at this
    linarith
  have h2 : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
    have := Nat.choose_succ_right_eq (2 * m + 1) m
    have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
      congr 1; omega
    have h3 := Nat.add_one_mul_choose_eq (2 * m) m
    rw [hsym] at h3
    linarith
  have h3 : (2 * (m + 1)).choose (m + 1) * (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
    have := congrArg (· * (m + 1)) h1
    have hmul : (2 * m + 2) * (2 * m + 1).choose m * (m + 1) =
        (2 * m + 2) * ((2 * m + 1).choose m * (m + 1)) := by ring
    rw [hmul, h2] at this
    have h4 : (2 * (m + 1)).choose (m + 1) * (m + 1) * (m + 1) =
        (2 * (2 * m + 1) * (2 * m).choose m) * (m + 1) := by linarith
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h4
  have hq : (((2 * (m + 1)).choose (m + 1) : ℚ)) * ((m : ℚ) + 1) =
      2 * (2 * (m : ℚ) + 1) * ((2 * m).choose m : ℚ) := by exact_mod_cast h3
  have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hm0]
  linarith

private lemma choose_succ_left_q (n k : ℕ) (hk : k ≤ n) :
    (((n + 1).choose k : ℚ)) = ((n : ℚ) + 1) / (((n + 1 - k : ℕ) : ℚ)) * (n.choose k : ℚ) := by
  have h : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
    have := Nat.add_one_mul_choose_eq n k
    have h2 : (n + 1).choose k * (n + 1 - k) = (n + 1).choose (k + 1) * (k + 1) := by
      have := Nat.choose_succ_right_eq (n + 1) k
      linarith
    have h3 := Nat.add_one_mul_choose_eq n k
    have h4 : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
      linarith
    linarith
  have hq : (((n + 1).choose k : ℚ)) * ((n + 1 - k : ℕ) : ℚ) = ((n : ℚ) + 1) * (n.choose k : ℚ) := by
    exact_mod_cast h
  have hd : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := by
    have : 0 < n + 1 - k := by omega
    positivity
  field_simp [hd]
  linarith

private lemma choose_succ_right_q (n k : ℕ) (hk : k ≤ n) :
    ((n.choose (k + 1) : ℚ)) = (((n - k : ℕ) : ℚ)) / ((k : ℚ) + 1) * (n.choose k : ℚ) := by
  have h := Nat.choose_succ_right_eq n k
  have hq : ((n.choose (k + 1) : ℚ)) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast h
  have hd : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hd]
  linarith

private lemma F1_zero_of_gt {n k : ℕ} (hk : n < k) : F1 n k = 0 := by
  simp [F1, Nat.choose_eq_zero_of_lt hk]

private lemma F2_zero_of_gt {n k : ℕ} (hk : n < 2 * k) : F2 n k = 0 := by
  have hlt : n + k < 3 * k := by omega
  simp [F2, Nat.choose_eq_zero_of_lt hlt]

private lemma F1_step_n (n k : ℕ) (hk : k ≤ n) :
    F1 (n + 1) k =
      2 * ((n : ℚ) + 1) ^ 2 * (2 * ((n - k : ℕ) : ℚ) + 1) / (((n + 1 - k : ℕ) : ℚ) ^ 3) *
        F1 n k := by
  have h1 := choose_succ_left_q n k hk
  have h2 : n + 1 - k = (n - k) + 1 := by omega
  have h3 := central_succ_q (n - k)
  have h4 : ((n + 1 - k : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) + 1 := by exact_mod_cast h2
  have hd : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := by
    have : 0 < n + 1 - k := by omega
    positivity
  simp only [F1, h1]
  rw [h2, h3]
  have hd' : ((n - k : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hd']

private lemma F1_step_k (n k : ℕ) (hk : k < n) :
    F1 n (k + 1) =
      (((n - k : ℕ) : ℚ) ^ 3) * (2 * (k : ℚ) + 1) /
        (((k : ℚ) + 1) ^ 3 * (2 * ((n - k - 1 : ℕ) : ℚ) + 1)) * F1 n k := by
  have h1 := choose_succ_right_q n k hk.le
  have h2 := central_succ_q k
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have h3 := central_succ_q (n - (k + 1))
  have h4 : ((n - k : ℕ) : ℚ) = ((n - (k + 1) : ℕ) : ℚ) + 1 := by exact_mod_cast hsub
  have h5 : n - k - 1 = n - (k + 1) := by omega
  have hd1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((n - (k + 1) : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hd3 : ((n - (k + 1) : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  simp only [F1, h1, h2]
  rw [h5, hsub, h3]
  push_cast
  field_simp [hd1, hd2, hd3]

private lemma Lop_F1_eq_diff (n k : ℕ) (hn : 1 ≤ n) :
    Lop F1 n k = G1 n (k + 1) - G1 n k := by
  by_cases hgt : n + 1 < k
  · have h1 : n < k := by omega
    have h2 : n - 1 < k := by omega
    simp [Lop, G1, F1_zero_of_gt hgt, F1_zero_of_gt h1, F1_zero_of_gt h2,
      show n + 1 < k + 1 by omega, hgt]
  · by_cases heq1 : k = n + 1
    · subst heq1
      have h1 : n < n + 1 := by omega
      have h2 : n - 1 < n + 1 := by omega
      rw [Lop, F1_zero_of_gt h1, F1_zero_of_gt h2]
      simp [G1, F1, show 2 * (n + 1) = 2 * n + 2 by omega]
    · have hkn : k ≤ n := by omega
      by_cases heqn : k = n
      · rcases heqn with rfl
        have hF1 : F1 k k = ((2 * k).choose k : ℚ) := by simp [F1]
        have hF1_prev : F1 (k - 1) k = 0 := F1_zero_of_gt (by omega)
        have hF1_next : F1 (k + 1) k =
            2 * ((k : ℚ) + 1) ^ 2 * ((2 * k).choose k : ℚ) := by
          have := F1_step_n k k le_rfl
          simpa [hF1] using this
        have hcent : ((2 * k + 2).choose (k + 1) : ℚ) =
            2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
          simpa [Nat.mul_add] using central_succ_q k
        have hGnext : G1 k (k + 1) = -((k + 1 : ℚ) ^ 3) * ((2 * k + 2).choose (k + 1) : ℚ) := by
          simp [G1]
        have hGcur : G1 k k = P1 (k : ℚ) (k : ℚ) * ((k : ℚ) ^ 3) * ((2 * k).choose k : ℚ) := by
          have hne0 : k ≠ 0 := by omega
          have hne1 : k ≠ k + 1 := by omega
          have hnotlt : ¬ k + 1 < k := by omega
          simp [G1, hne0, hne1, hnotlt, hF1]
        have hd : ((k : ℚ) + 1) ≠ 0 := by positivity
        rw [Lop, hF1_next, hF1, hF1_prev, hGnext, hGcur, hcent]
        simp only [P1]
        field_simp [hd]
        ring
      · have hklt : k < n := by omega
        have hstep_n := F1_step_n n k hkn
        have hstep_k := F1_step_k n k hklt
        have hstep_prev : F1 n k =
            2 * ((n : ℚ)) ^ 2 * (2 * ((n - 1 - k : ℕ) : ℚ) + 1) /
              (((n - k : ℕ) : ℚ) ^ 3) * F1 (n - 1) k := by
          have h := F1_step_n (n - 1) k (by omega)
          rw [show n - 1 + 1 = n by omega] at h
          have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
            have : (n - 1) + 1 = n := by omega
            exact_mod_cast this
          rw [hcast] at h
          exact h
        have hprev : F1 (n - 1) k =
            (((n - k : ℕ) : ℚ) ^ 3) /
              (2 * ((n : ℚ)) ^ 2 * (2 * ((n - 1 - k : ℕ) : ℚ) + 1)) * F1 n k := by
          have hd1 : (2 * ((n : ℚ)) ^ 2 * (2 * ((n - 1 - k : ℕ) : ℚ) + 1)) ≠ 0 := by
            have : (0 : ℚ) < n := by exact_mod_cast hn
            positivity
          have hd2 : ((n - k : ℕ) : ℚ) ≠ 0 := by
            have : 0 < n - k := by omega
            positivity
          rw [hstep_prev]
          field_simp [hd1, hd2]
        have hGnext : G1 n (k + 1) =
            P1 (n : ℚ) ((k : ℚ) + 1) * (((k : ℚ) + 1) ^ 3 / ((n - k : ℕ) : ℚ) ^ 3) *
              F1 n (k + 1) := by
          have h1 : ¬ (k + 1 = 0 ∨ n + 1 < k + 1) := by omega
          have h2 : ¬ k + 1 = n + 1 := by omega
          simp only [G1, if_neg h1, if_neg h2, show n + 1 - (k + 1) = n - k by omega]
          push_cast; rfl
        have hGcur : G1 n k =
            P1 (n : ℚ) (k : ℚ) * ((k : ℚ) ^ 3 / ((n + 1 - k : ℕ) : ℚ) ^ 3) * F1 n k := by
          by_cases hk0 : k = 0
          · subst hk0; simp [G1]
          · have h1 : ¬ (k = 0 ∨ n + 1 < k) := by omega
            have h2 : ¬ k = n + 1 := by omega
            simp [G1, if_neg h1, if_neg h2]
        rw [Lop, hstep_n, hprev, hGnext, hGcur, hstep_k]
        have hsub1 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
          exact_mod_cast Nat.cast_sub (R := ℚ) hklt.le
        have hsub2 : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
          have : ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) - (k : ℚ) :=
            Nat.cast_sub (by omega)
          simpa using this
        have hsub3 : ((n - 1 - k : ℕ) : ℚ) = (n : ℚ) - 1 - (k : ℚ) := by
          have h1 : n - 1 - k = n - (k + 1) := by omega
          rw [h1, Nat.cast_sub (by omega)]
          push_cast; ring
        have hsub4 : ((n - k - 1 : ℕ) : ℚ) = (n : ℚ) - 1 - (k : ℚ) := by
          rw [show n - k - 1 = n - 1 - k by omega, hsub3]
        have hd_nk : (n : ℚ) - (k : ℚ) ≠ 0 := by
          rw [← hsub1]
          have : 0 < n - k := by omega
          positivity
        have hd_n1k : (n : ℚ) + 1 - (k : ℚ) ≠ 0 := by
          rw [← hsub2]
          have : 0 < n + 1 - k := by omega
          positivity
        have hd_odd : 2 * ((n : ℚ) - 1 - (k : ℚ)) + 1 ≠ 0 := by
          rw [← hsub3]; positivity
        have hd_n : (n : ℚ) ≠ 0 := by
          have : 0 < n := by omega
          positivity
        have hd_k1 : (k : ℚ) + 1 ≠ 0 := by positivity
        rw [hsub1, hsub2, hsub3, hsub4]
        simp only [P1]
        field_simp [hd_nk, hd_n1k, hd_odd, hd_n, hd_k1]
        ring

private lemma F2_step_n (n k : ℕ) (hk : 2 * k ≤ n) :
    F2 (n + 1) k = 4 * ((n + k : ℚ) + 1) / ((n + 1 - 2 * k : ℕ) : ℚ) * F2 n k := by
  have h1 := choose_succ_left_q (n + k) (3 * k) (by omega)
  have hsub : n + k + 1 - 3 * k = n + 1 - 2 * k := by omega
  have hd : ((n + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := by
    have : 0 < n + 1 - 2 * k := by omega
    positivity
  have hadd : n + 1 + k = n + k + 1 := by omega
  simp only [F2, hadd, h1, hsub, pow_succ]
  push_cast
  field_simp [hd]

private lemma F2_step_k (n k : ℕ) (hk : 2 * (k + 1) ≤ n) :
    F2 n (k + 1) =
      (2 * (k : ℚ) + 1) * ((n + k : ℚ) + 1) * ((n - 2 * k : ℕ) : ℚ) *
        ((n - 2 * k - 1 : ℕ) : ℚ) / (8 * ((k : ℚ) + 1) ^ 4) * F2 n k := by
  have hc1 := central_succ_q k
  have h3k : ((3 * (k + 1)).choose (k + 1) : ℚ) =
      3 * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) /
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2)) * ((3 * k).choose k : ℚ) := by
    have hnat : (3 * (k + 1)).choose (k + 1) * ((k + 1) * (2 * k + 1) * (2 * k + 2)) =
        (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (3 * k).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 3 * (k + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
      have hf1 : (3 * (k + 1))! = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)! := by
        rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ]; ring
      have hf2 : (3 * (k + 1) - (k + 1))! = (2 * k + 2) * (2 * k + 1) * (3 * k - k)! := by
        rw [show 3 * (k + 1) - (k + 1) = (2 * k + 1) + 1 by omega,
          show 3 * k - k = 2 * k by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hf3 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
      rw [hf1, hf2, hf3] at h1
      have h3 : (3 * (k + 1)).choose (k + 1) * ((k + 1) * (2 * k + 1) * (2 * k + 2)) *
          (k ! * (3 * k - k)!) =
          (3 * k + 1) * (3 * k + 2) * (3 * k + 3) * (3 * k).choose k * (k ! * (3 * k - k)!) := by
        calc _ = (3 * (k + 1)).choose (k + 1) * ((k + 1) * k !) *
                ((2 * k + 2) * (2 * k + 1) * (3 * k - k)!) := by ring
          _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)! := h1
          _ = (3 * k + 1) * (3 * k + 2) * (3 * k + 3) *
                ((3 * k).choose k * k ! * (3 * k - k)!) := by rw [h2]; ring
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
    have hq : ((3 * (k + 1)).choose (k + 1) : ℚ) *
        (((k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 2)) =
        (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 3) * ((3 * k).choose k : ℚ) := by
      exact_mod_cast hnat
    have hd1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hd2 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    have hd3 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hd2 hd3)]
    apply mul_right_cancel₀ hd1
    linear_combination hq
  have hnk : ((n + (k + 1)).choose (3 * (k + 1)) : ℚ) =
      ((n + k : ℚ) + 1) * ((n - 2 * k : ℕ) : ℚ) * ((n - 2 * k - 1 : ℕ) : ℚ) /
        ((3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 3)) *
        ((n + k).choose (3 * k) : ℚ) := by
    have hnat : (n + (k + 1)).choose (3 * (k + 1)) *
        ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) =
        (n + k + 1) * (n - 2 * k) * (n - 2 * k - 1) * (n + k).choose (3 * k) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * (k + 1) ≤ n + (k + 1))
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * k ≤ n + k)
      have hf1 : (n + (k + 1))! = (n + k + 1) * (n + k)! := by
        rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ]
      have hf2 : (3 * (k + 1))! = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)! := by
        rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ, Nat.factorial_succ]; ring
      have hf3 : (n + k - 3 * k)! =
          (n - 2 * k) * (n - 2 * k - 1) * (n + (k + 1) - 3 * (k + 1))! := by
        rw [show n + k - 3 * k = (n - 2 * k - 1) + 1 by omega, Nat.factorial_succ,
          show n - 2 * k - 1 = (n + (k + 1) - 3 * (k + 1)) + 1 by omega, Nat.factorial_succ]
        have : n + (k + 1) - 3 * (k + 1) + 1 + 1 = n - 2 * k := by omega
        rw [this]
        have : n + (k + 1) - 3 * (k + 1) + 1 = n - 2 * k - 1 := by omega
        rw [this]
        ring
      rw [hf1, hf2] at h1
      rw [hf3] at h2
      have h3 : (n + (k + 1)).choose (3 * (k + 1)) * ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) *
          ((3 * k)! * (n + (k + 1) - 3 * (k + 1))!) =
          (n + k + 1) * (n - 2 * k) * (n - 2 * k - 1) * (n + k).choose (3 * k) *
            ((3 * k)! * (n + (k + 1) - 3 * (k + 1))!) := by
        calc _ = (n + (k + 1)).choose (3 * (k + 1)) *
                ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)!) *
                (n + (k + 1) - 3 * (k + 1))! := by ring
          _ = (n + k + 1) * (n + k)! := h1
          _ = (n + k + 1) * ((n + k).choose (3 * k) * (3 * k)! *
                ((n - 2 * k) * (n - 2 * k - 1) * (n + (k + 1) - 3 * (k + 1))!)) := by rw [h2]
          _ = _ := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h3
    have hq : ((n + (k + 1)).choose (3 * (k + 1)) : ℚ) *
        ((3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 2) * (3 * (k : ℚ) + 3)) =
        ((n + k : ℚ) + 1) * ((n - 2 * k : ℕ) : ℚ) * ((n - 2 * k - 1 : ℕ) : ℚ) *
          ((n + k).choose (3 * k) : ℚ) := by
      exact_mod_cast hnat
    have hd1 : (3 * (k : ℚ) + 1) ≠ 0 := by positivity
    have hd2 : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
    have hd3 : (3 * (k : ℚ) + 3) ≠ 0 := by positivity
    field_simp [hd1, hd2, hd3]
    linarith
  have hd_k1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hd_2k1 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hd_2k2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
  have hd_3k1 : (3 * (k : ℚ) + 1) ≠ 0 := by positivity
  have hd_3k2 : (3 * (k : ℚ) + 2) ≠ 0 := by positivity
  have hd_3k3 : (3 * (k : ℚ) + 3) ≠ 0 := by positivity
  have hd_16 : ((16 : ℚ) ^ k) ≠ 0 := by positivity
  simp only [F2, hc1, h3k, hnk, pow_succ]
  field_simp [hd_k1, hd_2k1, hd_2k2, hd_3k1, hd_3k2, hd_3k3, hd_16]
  ring

private lemma Lop_F2_eq_diff (n k : ℕ) (hn : 1 ≤ n) :
    Lop F2 n k = G2 n (k + 1) - G2 n k := by
  by_cases hgt : n + 1 < 2 * k
  · have h1 : n < 2 * k := by omega
    have h2 : n - 1 < 2 * k := by omega
    simp [Lop, G2, F2_zero_of_gt hgt, F2_zero_of_gt h1, F2_zero_of_gt h2,
      show n + 1 < 2 * (k + 1) by omega, hgt]
  · by_cases heq1 : 2 * k = n + 1
    · have h1 : n < 2 * k := by omega
      have h2 : n - 1 < 2 * k := by omega
      have hk0 : k ≠ 0 := by omega
      have hgt2 : n + 1 < 2 * (k + 1) := by omega
      simp [Lop, G2, F2_zero_of_gt h1, F2_zero_of_gt h2, hk0, hgt, heq1, hgt2]
    · have h2kn : 2 * k ≤ n := by omega
      have hstep_n := F2_step_n n k h2kn
      have hprev : F2 (n - 1) k =
          ((n - 2 * k : ℕ) : ℚ) / (4 * ((n + k : ℕ) : ℚ)) * F2 n k := by
        by_cases h2kn1 : 2 * k ≤ n - 1
        · have h := F2_step_n (n - 1) k h2kn1
          rw [show n - 1 + 1 = n by omega] at h
          have hadd : ((n - 1 : ℕ) : ℚ) + (k : ℚ) + 1 = ((n + k : ℕ) : ℚ) := by
            have : (n - 1) + k + 1 = n + k := by omega
            exact_mod_cast this
          rw [hadd] at h
          have hd1 : (4 * ((n + k : ℕ) : ℚ)) ≠ 0 := by
            have : 0 < n + k := by omega
            positivity
          have hd2 : ((n - 2 * k : ℕ) : ℚ) ≠ 0 := by
            have : 0 < n - 2 * k := by omega
            positivity
          rw [h]
          field_simp [hd1, hd2]
        · have heq : 2 * k = n := by omega
          rw [F2_zero_of_gt (by omega)]
          simp [heq]
      have hGcur : G2 n k =
          (-48 * (3 * (n : ℚ) + 1) * (k : ℚ) ^ 4 /
            (((n + k : ℕ) : ℚ) * ((n + 1 - 2 * k : ℕ) : ℚ))) * F2 n k := by
        by_cases hk0 : k = 0
        · subst hk0; simp [G2]
        · have h1 : ¬ (k = 0 ∨ n + 1 < 2 * k) := by omega
          have h2 : ¬ 2 * k = n + 1 := by omega
          simp [G2, if_neg h1, if_neg h2]
      by_cases h2k_next : 2 * (k + 1) ≤ n
      · have hstep_k := F2_step_k n k h2k_next
        have hGnext : G2 n (k + 1) =
            (-48 * (3 * (n : ℚ) + 1) * ((k : ℚ) + 1) ^ 4 /
              (((n + (k + 1) : ℕ) : ℚ) * ((n + 1 - 2 * (k + 1) : ℕ) : ℚ))) *
              F2 n (k + 1) := by
          have h1 : ¬ (k + 1 = 0 ∨ n + 1 < 2 * (k + 1)) := by omega
          have h2 : ¬ 2 * (k + 1) = n + 1 := by omega
          simp only [G2, if_neg h1, if_neg h2]
          push_cast; rfl
        rw [Lop, hstep_n, hprev, hGnext, hGcur, hstep_k]
        have hs1 : ((n + 1 - 2 * k : ℕ) : ℚ) = (n : ℚ) + 1 - 2 * (k : ℚ) := by
          have := Nat.cast_sub (R := ℚ) (by omega : 2 * k ≤ n + 1)
          push_cast at this; exact this
        have hs2 : ((n - 2 * k : ℕ) : ℚ) = (n : ℚ) - 2 * (k : ℚ) := by
          have := Nat.cast_sub (R := ℚ) h2kn
          push_cast at this; exact this
        have hs3 : ((n - 2 * k - 1 : ℕ) : ℚ) = (n : ℚ) - 2 * (k : ℚ) - 1 := by
          have := Nat.cast_sub (R := ℚ) (by omega : 2 * k + 1 ≤ n)
          rw [show n - 2 * k - 1 = n - (2 * k + 1) by omega, this]
          push_cast; ring
        have hs4 : ((n + 1 - 2 * (k + 1) : ℕ) : ℚ) = (n : ℚ) - 2 * (k : ℚ) - 1 := by
          rw [show n + 1 - 2 * (k + 1) = n - 2 * k - 1 by omega, hs3]
        have hs5 : ((n + (k + 1) : ℕ) : ℚ) = (n : ℚ) + (k : ℚ) + 1 := by push_cast; ring
        have hs6 : ((n + k : ℕ) : ℚ) = (n : ℚ) + (k : ℚ) := by push_cast; ring
        have hd1 : ((n + 1 - 2 * k : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n + 1 - 2 * k := by omega
          positivity
        have hd2 : ((n + k : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n + k := by omega
          positivity
        have hd3 : ((n + (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
        have hd4 : ((n + 1 - 2 * (k + 1) : ℕ) : ℚ) ≠ 0 := by
          have : 0 < n + 1 - 2 * (k + 1) := by omega
          positivity
        have hd5 : (k : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hd1, hd2, hd3, hd4, hd5]
        rw [hs1, hs2, hs3, hs4, hs5, hs6]
        ring
      · by_cases heq2 : 2 * (k + 1) = n + 1
        · have hGnext : G2 n (k + 1) = -((n + 1 : ℚ) ^ 3) * F2 (n + 1) (k + 1) := by
            simp [G2, heq2]
          have hstep_k := F2_step_k (n + 1) k (by omega)
          rw [Lop, hGnext, hGcur, hstep_k, hstep_n, hprev]
          have hnk : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast (by omega : n = 2 * k + 1)
          have hs1 : ((n + 1 - 2 * k : ℕ) : ℚ) = 2 := by
            have : n + 1 - 2 * k = 2 := by omega
            exact_mod_cast this
          have hs2 : ((n - 2 * k : ℕ) : ℚ) = 1 := by
            have : n - 2 * k = 1 := by omega
            exact_mod_cast this
          have hs3 : ((n + 1 - 2 * k - 1 : ℕ) : ℚ) = 1 := by
            have : n + 1 - 2 * k - 1 = 1 := by omega
            exact_mod_cast this
          have hs4 : ((n + k : ℕ) : ℚ) = 3 * (k : ℚ) + 1 := by
            have : n + k = 3 * k + 1 := by omega
            exact_mod_cast this
          have hd1 : (k : ℚ) + 1 ≠ 0 := by positivity
          have hd2 : 3 * (k : ℚ) + 1 ≠ 0 := by positivity
          rw [hs1, hs2, hs3, hs4]
          push_cast
          rw [hnk]
          field_simp [hd1, hd2]
          ring
        · have heq3 : 2 * k = n := by omega
          have hGnext : G2 n (k + 1) = 0 := by
            have h1 : n + 1 < 2 * (k + 1) := by omega
            simp [G2, h1]
          rw [Lop, hGnext, hGcur, hstep_n, hprev]
          have hnk : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast heq3.symm
          have hs1 : ((n + 1 - 2 * k : ℕ) : ℚ) = 1 := by
            have : n + 1 - 2 * k = 1 := by omega
            exact_mod_cast this
          have hs2 : ((n - 2 * k : ℕ) : ℚ) = 0 := by
            have : n - 2 * k = 0 := by omega
            exact_mod_cast this
          have hs3 : ((n + k : ℕ) : ℚ) = 3 * (k : ℚ) := by
            have : n + k = 3 * k := by omega
            exact_mod_cast this
          have hd : (k : ℚ) ≠ 0 := by
            have : 0 < k := by omega
            positivity
          rw [hs1, hs2, hs3, hnk]
          field_simp [hd]
          ring

private lemma domb_recurrence_sum (F G : ℕ → ℕ → ℚ)
    (hstep : ∀ n k, 1 ≤ n → Lop F n k = G n (k + 1) - G n k)
    (hG0 : ∀ n, G n 0 = 0)
    (hGhi : ∀ n, G n (n + 2) = 0)
    (hFhi : ∀ n k, n < k → F n k = 0)
    (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℚ) ^ 3) * (∑ k ∈ range (n + 2), F (n + 1) k) -
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) *
        (∑ k ∈ range (n + 1), F n k) +
      64 * ((n : ℚ) ^ 3) * (∑ k ∈ range n, F (n - 1) k) = 0 := by
  have hpad1 : ∑ k ∈ range (n + 2), F n k = ∑ k ∈ range (n + 1), F n k := by
    rw [sum_range_succ, hFhi n (n + 1) (by omega), add_zero]
  have hpad2 : ∑ k ∈ range (n + 2), F (n - 1) k = ∑ k ∈ range n, F (n - 1) k := by
    rw [sum_range_succ, sum_range_succ, hFhi (n - 1) (n + 1) (by omega),
      hFhi (n - 1) n (by omega), add_zero, add_zero]
  rw [← hpad1, ← hpad2]
  have hsum : ∑ k ∈ range (n + 2), Lop F n k = 0 := by
    calc ∑ k ∈ range (n + 2), Lop F n k
        = ∑ k ∈ range (n + 2), (G n (k + 1) - G n k) :=
          sum_congr rfl fun k _ => hstep n k hn
      _ = G n (n + 2) - G n 0 := sum_range_sub (G n) (n + 2)
      _ = 0 := by rw [hGhi n, hG0 n, sub_self]
  simpa only [Lop, sum_add_distrib, sum_sub_distrib, ← mul_sum] using hsum

private lemma domb_eq_ctyz (n : ℕ) :
    domb n = ∑ k ∈ range (n / 2 + 1),
      (((2 * k).choose k : ℤ) ^ 2 * ((3 * k).choose k : ℤ) *
        ((n + k).choose (3 * k) : ℤ) * (4 : ℤ) ^ (n - 2 * k)) := by
  have hq : ∀ m : ℕ, ∑ k ∈ range (m + 1), F1 m k = ∑ k ∈ range (m + 1), F2 m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      match m with
      | 0 => norm_num [F1, F2]
      | 1 => norm_num [F1, F2, sum_range_succ]
      | n + 2 =>
        have hr1 := domb_recurrence_sum F1 G1 Lop_F1_eq_diff
          (fun _ => by simp [G1]) (fun _ => by simp [G1]) (fun _ _ h => F1_zero_of_gt h)
          (n + 1) (by omega)
        have hr2 := domb_recurrence_sum F2 G2 Lop_F2_eq_diff
          (fun _ => by simp [G2]) (fun m => by simp [G2]; omega)
          (fun m k h => F2_zero_of_gt (by omega)) (n + 1) (by omega)
        have hih1 := ih (n + 1) (by omega)
        have hih0 := ih n (by omega)
        have hpos : ((n + 1 + 1 : ℚ) ^ 3) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel] at hr1 hr2
        rw [hih1, hih0] at hr1
        have heq : ((n + 1 + 1 : ℚ) ^ 3) * (∑ k ∈ range (n + 3), F1 (n + 2) k) =
            ((n + 1 + 1 : ℚ) ^ 3) * (∑ k ∈ range (n + 3), F2 (n + 2) k) := by
          have h1 : ((n + 1 + 1 : ℚ) ^ 3) * (∑ k ∈ range (n + 3), F1 (n + 2) k) =
              2 * (2 * ((n + 1 : ℕ) : ℚ) + 1) *
                (5 * ((n + 1 : ℕ) : ℚ) ^ 2 + 5 * ((n + 1 : ℕ) : ℚ) + 2) *
                (∑ k ∈ range (n + 2), F2 (n + 1) k) -
              64 * (((n + 1 : ℕ) : ℚ) ^ 3) * (∑ k ∈ range (n + 1), F2 n k) := by
            push_cast at hr1 ⊢; linarith
          have h2 : ((n + 1 + 1 : ℚ) ^ 3) * (∑ k ∈ range (n + 3), F2 (n + 2) k) =
              2 * (2 * ((n + 1 : ℕ) : ℚ) + 1) *
                (5 * ((n + 1 : ℕ) : ℚ) ^ 2 + 5 * ((n + 1 : ℕ) : ℚ) + 2) *
                (∑ k ∈ range (n + 2), F2 (n + 1) k) -
              64 * (((n + 1 : ℕ) : ℚ) ^ 3) * (∑ k ∈ range (n + 1), F2 n k) := by
            push_cast at hr2 ⊢; linarith
          exact h1.trans h2.symm
        exact mul_left_cancel₀ hpos heq
  apply Int.cast_injective (α := ℚ)
  have h1 : (domb n : ℚ) = ∑ k ∈ range (n + 1), F1 n k := by
    simp [domb, F1]
  rw [h1, hq n]
  have htrunc : ∑ k ∈ range (n + 1), F2 n k = ∑ k ∈ range (n / 2 + 1), F2 n k := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range] at hk
    exact F2_zero_of_gt (by omega)
  rw [htrunc]
  push_cast
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  have h2k : 2 * k ≤ n := by omega
  simp only [F2]
  have hpow : (4 : ℚ) ^ n / (16 : ℚ) ^ k = (4 : ℚ) ^ (n - 2 * k) := by
    have h16 : (16 : ℚ) ^ k = (4 : ℚ) ^ (2 * k) := by
      rw [show (16 : ℚ) = 4 ^ 2 by norm_num, ← pow_mul, mul_comm]
    rw [h16, div_eq_iff (by positivity), ← pow_add, Nat.sub_add_cancel h2k]
  rw [hpow]

/- Section 2: Partial fraction identity and reduction of S modulo p² -/

private lemma partial_fraction_rat (m : ℕ) (x : ℚ) (hx : ∀ k ≤ m, x + (k : ℚ) ≠ 0) :
    (∑ k ∈ range (m + 1),
        (-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ) / (x + (k : ℚ))) *
      (∏ j ∈ range (m + 1), (x + (j : ℚ))) =
    ∏ j ∈ Icc 1 m, ((j : ℚ) - x) := by
  open Polynomial in
  let Q1 : ℚ[X] := ∑ k ∈ range (m + 1),
    C ((-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ)) *
      ∏ j ∈ (range (m + 1)).erase k, (X + C (j : ℚ))
  let Q2 : ℚ[X] := ∏ j ∈ Icc 1 m, (C (j : ℚ) - X)
  have hdeg1 : Q1.natDegree ≤ m := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun k hk => ?_⟩
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add]
    refine (natDegree_prod_le _ _).trans ?_
    have hsum : ∑ j ∈ (range (m + 1)).erase k, (X + C (j : ℚ)).natDegree ≤
        ∑ _j ∈ (range (m + 1)).erase k, 1 := by
      apply sum_le_sum; intro j _
      exact (natDegree_add_le _ _).trans (by simp)
    refine hsum.trans ?_
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hk, card_range]
    omega
  have hdeg2 : Q2.natDegree ≤ m := by
    refine (natDegree_prod_le _ _).trans ?_
    have hsum : ∑ j ∈ Icc 1 m, (C (j : ℚ) - X).natDegree ≤ ∑ _j ∈ Icc 1 m, 1 := by
      apply sum_le_sum; intro j _
      exact (natDegree_sub_le _ _).trans (by simp)
    refine hsum.trans ?_
    rw [sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
    omega
  have heval : ∀ r ∈ range (m + 1), Q1.eval (-(r : ℚ)) = Q2.eval (-(r : ℚ)) := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hQ1 : Q1.eval (-(r : ℚ)) =
        ((-1 : ℚ) ^ r * (m.choose r : ℚ) * ((m + r).choose r : ℚ)) *
          ∏ j ∈ (range (m + 1)).erase r, (-(r : ℚ) + (j : ℚ)) := by
      simp only [Q1, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X]
      rw [sum_eq_single r]
      · intro k hk hkr
        have hmem : r ∈ (range (m + 1)).erase k := mem_erase.mpr ⟨Ne.symm hkr, hr⟩
        have hzero : ∏ j ∈ (range (m + 1)).erase k, (-(r : ℚ) + (j : ℚ)) = 0 :=
          prod_eq_zero hmem (by ring)
        rw [hzero, mul_zero]
      · intro h; exact absurd hr h
    have hprod1 : ∏ j ∈ (range (m + 1)).erase r, (-(r : ℚ) + (j : ℚ)) =
        (-1 : ℚ) ^ r * ((r ! : ℚ) * ((m - r)! : ℚ)) := by
      have hsplit : (range (m + 1)).erase r = range r ∪ Icc (r + 1) m := by
        ext j; simp only [mem_erase, mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range r) (Icc (r + 1) m) := by
        rw [disjoint_left]; intro j hj1 hj2
        rw [mem_range] at hj1; rw [mem_Icc] at hj2; omega
      rw [hsplit, prod_union hdisj]
      have hL : ∏ j ∈ range r, (-(r : ℚ) + (j : ℚ)) = (-1 : ℚ) ^ r * (r ! : ℚ) := by
        have h1 : ∏ j ∈ range r, (-(r : ℚ) + (j : ℚ)) =
            ∏ j ∈ range r, (-1 : ℚ) * ((r - j : ℕ) : ℚ) := by
          apply prod_congr rfl; intro j hj
          rw [mem_range] at hj
          rw [Nat.cast_sub hj.le]; ring
        rw [h1, prod_mul_distrib, prod_const, card_range]
        congr 1
        have hbij : ∏ j ∈ range r, ((r - j : ℕ) : ℚ) = ∏ i ∈ Icc 1 r, (i : ℚ) := by
          refine prod_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
          · intro a ha b hb h; rw [mem_range] at ha hb; omega
          · intro i hi; rw [mem_Icc] at hi; exact ⟨r - i, mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hbij]
        exact prod_Icc_id_cast r
      have hR : ∏ j ∈ Icc (r + 1) m, (-(r : ℚ) + (j : ℚ)) = ((m - r)! : ℚ) := by
        have hbij : ∏ j ∈ Icc (r + 1) m, (-(r : ℚ) + (j : ℚ)) =
            ∏ i ∈ Icc 1 (m - r), (i : ℚ) := by
          refine prod_bij (fun j _ => j - r) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Icc] at hj ⊢; omega
          · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
          · intro i hi; rw [mem_Icc] at hi
            exact ⟨r + i, mem_Icc.mpr (by omega), by omega⟩
          · intro j hj; rw [mem_Icc] at hj
            rw [Nat.cast_sub (by omega : r ≤ j)]; ring
        rw [hbij]
        exact prod_Icc_id_cast (m - r)
      rw [hL, hR]; ring
    have hQ2 : Q2.eval (-(r : ℚ)) = ((m + r)! : ℚ) / (r ! : ℚ) := by
      simp only [Q2, eval_prod, eval_sub, eval_C, eval_X]
      have hbij : ∏ j ∈ Icc 1 m, ((j : ℚ) - -(r : ℚ)) =
          ∏ i ∈ Icc (r + 1) (m + r), (i : ℚ) := by
        refine prod_bij (fun j _ => j + r) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro a _ b _ h; omega
        · intro i hi; rw [mem_Icc] at hi
          exact ⟨i - r, mem_Icc.mpr (by omega), by omega⟩
        · intro j _; push_cast; ring
      rw [hbij]
      have hsplit : Icc 1 (m + r) = Icc 1 r ∪ Icc (r + 1) (m + r) := by
        ext i; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) (m + r)) := by
        rw [disjoint_left]; intro i h1 h2; rw [mem_Icc] at h1 h2; omega
      have hfac : ((m + r)! : ℚ) = (r ! : ℚ) * ∏ i ∈ Icc (r + 1) (m + r), (i : ℚ) := by
        have h1 : (∏ i ∈ Icc 1 (m + r), (i : ℚ)) = ((m + r)! : ℚ) := prod_Icc_id_cast (m + r)
        have h2 : (∏ i ∈ Icc 1 r, (i : ℚ)) = (r ! : ℚ) := prod_Icc_id_cast r
        rw [← h1, hsplit, prod_union hdisj, h2]
      have hr0 : (r ! : ℚ) ≠ 0 := by positivity
      rw [hfac, mul_div_cancel_left₀ _ hr0]
    rw [hQ1, hprod1, hQ2]
    have hc1 : (m.choose r : ℚ) * (r ! : ℚ) * ((m - r)! : ℚ) = (m ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
    have hc2 : ((m + r).choose r : ℚ) * (r ! : ℚ) * (m ! : ℚ) = ((m + r)! : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ m + r)
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    have hr0 : (r ! : ℚ) ≠ 0 := by positivity
    have hsign : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by
      rw [← mul_pow]; norm_num
    rw [eq_div_iff hr0]
    calc (-1 : ℚ) ^ r * (m.choose r : ℚ) * ((m + r).choose r : ℚ) *
          ((-1 : ℚ) ^ r * ((r ! : ℚ) * ((m - r)! : ℚ))) * (r ! : ℚ)
        = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) *
          (((m.choose r : ℚ) * (r ! : ℚ) * ((m - r)! : ℚ)) *
            (((m + r).choose r : ℚ) * (r ! : ℚ))) := by ring
      _ = 1 * ((m ! : ℚ) * (((m + r).choose r : ℚ) * (r ! : ℚ))) := by rw [hsign, hc1]
      _ = ((m + r).choose r : ℚ) * (r ! : ℚ) * (m ! : ℚ) := by ring
      _ = ((m + r)! : ℚ) := hc2
  have hpoly : Q1 = Q2 := by
    by_contra hne
    have hsub : Q1 - Q2 ≠ 0 := sub_ne_zero.mpr hne
    have hdeg : (Q1 - Q2).natDegree ≤ m := (natDegree_sub_le Q1 Q2).trans (max_le hdeg1 hdeg2)
    let S : Finset ℚ := (range (m + 1)).image (fun r : ℕ => -(r : ℚ))
    have hScard : S.card = m + 1 := by
      rw [card_image_of_injective _ (fun a b h => by
        have : (a : ℚ) = (b : ℚ) := neg_inj.mp h
        exact Nat.cast_injective this), card_range]
    have hroots : ∀ z ∈ S, z ∈ (Q1 - Q2).roots := by
      intro z hz
      rw [mem_roots hsub]
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      simp [heval r hr]
    have hle : S.card ≤ (Q1 - Q2).roots.card := by
      calc S.card = S.val.card := rfl
        _ ≤ (Q1 - Q2).roots.card := Multiset.card_le_card
            ((Multiset.le_iff_subset S.nodup).mpr fun z hz => hroots z hz)
    have hbd := Polynomial.card_roots' (Q1 - Q2)
    omega
  have hx_eval := congrArg (Polynomial.eval x) hpoly
  have hQ2x : Q2.eval x = ∏ j ∈ Icc 1 m, ((j : ℚ) - x) := by
    simp [Q2, Polynomial.eval_prod]
  rw [hQ2x] at hx_eval
  rw [← hx_eval]
  simp only [Q1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, sum_mul]
  apply sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hxk : x + (k : ℚ) ≠ 0 := hx k hkm
  rw [← mul_prod_erase (range (m + 1)) (fun j => x + (j : ℚ)) hk]
  field_simp [hxk]

private lemma partial_fraction_third (m : ℕ) :
    (∑ k ∈ range (m + 1),
        (-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ) / (3 * (k : ℚ) + 1)) *
      (∏ j ∈ Icc 1 m, (3 * (j : ℚ) + 1)) =
    ∏ j ∈ Icc 1 m, (3 * (j : ℚ) - 1) := by
  have h := partial_fraction_rat m (1 / 3 : ℚ) (fun k _ => by positivity)
  have hsum : ∑ k ∈ range (m + 1),
      (-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ) / (1 / 3 + (k : ℚ)) =
      3 * ∑ k ∈ range (m + 1),
        (-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ) / (3 * (k : ℚ) + 1) := by
    rw [mul_sum]
    apply sum_congr rfl; intro k _
    have hd1 : (3 * (k : ℚ) + 1) ≠ 0 := by positivity
    have hd2 : (1 / 3 + (k : ℚ)) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  have hprod1 : ∏ j ∈ range (m + 1), ((1 / 3 : ℚ) + (j : ℚ)) =
      (1 / 3 : ℚ) * ((1 / 3 : ℚ) ^ m * ∏ j ∈ Icc 1 m, (3 * (j : ℚ) + 1)) := by
    have hsplit : range (m + 1) = insert 0 (Icc 1 m) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, prod_insert (by simp)]
    simp only [Nat.cast_zero, add_zero]
    congr 1
    have h1 : ∏ j ∈ Icc 1 m, ((1 / 3 : ℚ) + (j : ℚ)) =
        ∏ j ∈ Icc 1 m, (1 / 3 : ℚ) * (3 * (j : ℚ) + 1) := by
      apply prod_congr rfl; intro j _; ring
    rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hprod2 : ∏ j ∈ Icc 1 m, ((j : ℚ) - (1 / 3 : ℚ)) =
      (1 / 3 : ℚ) ^ m * ∏ j ∈ Icc 1 m, (3 * (j : ℚ) - 1) := by
    have h1 : ∏ j ∈ Icc 1 m, ((j : ℚ) - (1 / 3 : ℚ)) =
        ∏ j ∈ Icc 1 m, (1 / 3 : ℚ) * (3 * (j : ℚ) - 1) := by
      apply prod_congr rfl; intro j _; ring
    rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hsum, hprod1, hprod2] at h
  have hpos : (1 / 3 : ℚ) ^ m ≠ 0 := by positivity
  have h3 : (3 : ℚ) * (1 / 3 : ℚ) = 1 := by norm_num
  have h' : (1 / 3 : ℚ) ^ m *
      ((∑ k ∈ range (m + 1),
          (-1 : ℚ) ^ k * (m.choose k : ℚ) * ((m + k).choose k : ℚ) / (3 * (k : ℚ) + 1)) *
        ∏ j ∈ Icc 1 m, (3 * (j : ℚ) + 1)) =
      (1 / 3 : ℚ) ^ m * ∏ j ∈ Icc 1 m, (3 * (j : ℚ) - 1) := by
    linarith
  exact mul_left_cancel₀ hpos h'

private lemma hockey_stick_Ico (p k : ℕ) (hk : 2 * k < p) :
    ∑ n ∈ Ico (2 * k) p, (n + k).choose (3 * k) = (p + k).choose (3 * k + 1) := by
  have h1 : ∑ n ∈ Ico (2 * k) p, (n + k).choose (3 * k) =
      ∑ i ∈ range (p - 2 * k), (i + 3 * k).choose (3 * k) := by
    refine sum_bij (fun n _ => n - 2 * k) ?_ ?_ ?_ ?_
    · intro n hn; rw [mem_Ico] at hn; rw [mem_range]; omega
    · intro a ha b hb h; rw [mem_Ico] at ha hb; omega
    · intro i hi; rw [mem_range] at hi; exact ⟨i + 2 * k, mem_Ico.mpr (by omega), by omega⟩
    · intro n hn; rw [mem_Ico] at hn; congr 1; omega
  rw [h1]
  have h2 : ∀ t : ℕ, ∑ i ∈ range t, (i + 3 * k).choose (3 * k) = (t + 3 * k).choose (3 * k + 1) := by
    intro t
    induction t with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 3 * k < 3 * k + 1)]
    | succ t ih =>
      rw [sum_range_succ, ih, show t + 1 + 3 * k = (t + 3 * k) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
  rw [h2 (p - 2 * k), show p - 2 * k + 3 * k = p + k by omega]

private lemma choose_3k_mul_pk (p k : ℕ) (hk : 2 * k < p) :
    (3 * k + 1) * (3 * k).choose k * (p + k).choose (3 * k + 1) =
      p * (p + k).choose k * (p - 1).choose (2 * k) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3 * k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * k + 1 ≤ p + k)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ p + k)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * k ≤ p - 1)
  have hf1 : (3 * k + 1)! = (3 * k + 1) * (3 * k)! := Nat.factorial_succ (3 * k)
  have hf2 : p ! = p * (p - 1)! := by
    rw [show p = (p - 1) + 1 by omega, Nat.factorial_succ]; simp
  have hsub1 : 3 * k - k = 2 * k := by omega
  have hsub2 : p + k - (3 * k + 1) = p - 1 - 2 * k := by omega
  have hsub3 : p + k - k = p := by omega
  rw [hsub1] at h1
  rw [hf1, hsub2] at h2
  rw [hsub3, hf2] at h3
  have hmul : (3 * k + 1) * (3 * k).choose k * (p + k).choose (3 * k + 1) *
      (k ! * (2 * k)! * (p - 1 - 2 * k)! * (3 * k)!) =
      p * (p + k).choose k * (p - 1).choose (2 * k) *
      (k ! * (2 * k)! * (p - 1 - 2 * k)! * (3 * k)!) := by
    calc _ = ((3 * k).choose k * k ! * (2 * k)!) *
            ((p + k).choose (3 * k + 1) * ((3 * k + 1) * (3 * k)!) * (p - 1 - 2 * k)!) := by ring
      _ = (3 * k)! * (p + k)! := by rw [h1, h2]
      _ = (3 * k)! * ((p + k).choose k * k ! * (p * (p - 1)!)) := by rw [h3]
      _ = (3 * k)! * ((p + k).choose k * k ! *
            (p * ((p - 1).choose (2 * k) * (2 * k)! * (p - 1 - 2 * k)!))) := by rw [h4]
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma isUnit_of_not_dvd_zmod_sq {p : ℕ} (hp : p.Prime) {n : ℕ} (hnd : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ 2)) := by
  have hcop : Nat.Coprime n (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
  exact (ZMod.isUnit_iff_coprime n (p ^ 2)).mpr hcop

private lemma isUnit_factorial_zmod_sq {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) :
    IsUnit ((k ! : ℕ) : ZMod (p ^ 2)) :=
  isUnit_of_not_dvd_zmod_sq hp (fun h => by
    have := hp.dvd_factorial.mp h; omega)

private lemma legendre_central_mod_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a : ℤ} (ha : 4 * a ≡ 1 [ZMOD (p : ℤ) ^ 2]) {k : ℕ} (hk : k ≤ (p - 1) / 2) :
    ((-1 : ZMod (p ^ 2)) ^ k * (((p - 1) / 2).choose k : ZMod (p ^ 2)) *
        ((((p - 1) / 2) + k).choose k : ZMod (p ^ 2))) =
      (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) := by
  set m := (p - 1) / 2 with hm_def
  have h2m : 2 * m + 1 = p := by
    have hodd := hp.odd_of_ne_two (by omega)
    obtain ⟨t, ht⟩ := hodd
    omega
  have h4a : (4 : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr ha
    push_cast at h
    exact h
  have h16a2 : (16 : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ 2) = 1 := by
    calc (16 : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ 2)
        = ((4 : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) ^ 2 := by ring
      _ = 1 := by rw [h4a, one_pow]
  have hfac_u : IsUnit (((k ! : ℕ) : ZMod (p ^ 2)) ^ 2) :=
    (isUnit_factorial_zmod_sq hp (by omega)).pow 2
  have h4_u : IsUnit ((4 : ZMod (p ^ 2)) ^ (2 * k)) := by
    have h4 : IsUnit (4 : ZMod (p ^ 2)) := isUnit_of_not_dvd_zmod_sq hp (by
      intro hd; have := Nat.le_of_dvd (by decide : 0 < 4) hd; omega)
    exact h4.pow (2 * k)
  apply (hfac_u.mul h4_u).mul_right_cancel
  have hprod_id : ∀ j : ℕ, j ≤ m →
      ((m.choose j : ℤ) * (j ! : ℤ)) * (((m + j).choose j : ℤ) * (j ! : ℤ)) *
        ((-1 : ℤ) ^ j * (4 : ℤ) ^ j) =
      ∏ i ∈ range j, ((2 * (i : ℤ) + 1) ^ 2 - (p : ℤ) ^ 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (m.choose (j + 1) : ℤ) * ((j + 1)! : ℤ) =
          ((m : ℤ) - (j : ℤ)) * ((m.choose j : ℤ) * (j ! : ℤ)) := by
        have hnat := Nat.choose_succ_right_eq m j
        have hsub : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := Nat.cast_sub (by omega)
        have hq : (m.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
            (m.choose j : ℤ) * ((m : ℤ) - (j : ℤ)) := by
          rw [← hsub]; exact_mod_cast hnat
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc (m.choose (j + 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (j ! : ℤ))
            = ((m.choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) * (j ! : ℤ) := by ring
          _ = (m.choose j : ℤ) * ((m : ℤ) - (j : ℤ)) * (j ! : ℤ) := by rw [hq]
          _ = _ := by ring
      have h2 : ((m + (j + 1)).choose (j + 1) : ℤ) * ((j + 1)! : ℤ) =
          ((m : ℤ) + (j : ℤ) + 1) * (((m + j).choose j : ℤ) * (j ! : ℤ)) := by
        have hnat := Nat.add_one_mul_choose_eq (m + j) j
        have hq : (((m + j + 1 : ℕ) : ℤ)) * ((m + j).choose j : ℤ) =
            ((m + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.factorial_succ, Nat.cast_mul, show m + (j + 1) = m + j + 1 by omega]
        calc ((m + j + 1).choose (j + 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (j ! : ℤ))
            = (((m + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) * (j ! : ℤ) := by ring
          _ = (((m + j + 1 : ℕ) : ℤ) * ((m + j).choose j : ℤ)) * (j ! : ℤ) := by rw [← hq]
          _ = _ := by push_cast; ring
      rw [prod_range_succ, ← ih (by omega), h1, h2, pow_succ, pow_succ]
      have hpz : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast h2m.symm
      rw [hpz]; ring
  have hodd_prod : ∀ j : ℕ, ((2 * j).choose j : ℤ) * (j ! : ℤ) =
      (2 : ℤ) ^ j * ∏ i ∈ range j, (2 * (i : ℤ) + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hnat : (2 * (j + 1)).choose (j + 1) * (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j := by
        have h1 : (2 * (j + 1)).choose (j + 1) * (j + 1) =
            (2 * j + 2) * (2 * j + 1).choose j := by
          have := Nat.add_one_mul_choose_eq (2 * j + 1) j
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega] at this; linarith
        have h2 : (2 * j + 1).choose j * (j + 1) = (2 * j + 1) * (2 * j).choose j := by
          have hsym : (2 * j + 1).choose (j + 1) = (2 * j + 1).choose j := by
            rw [← Nat.choose_symm (by omega : j ≤ 2 * j + 1)]; congr 1; omega
          have := Nat.add_one_mul_choose_eq (2 * j) j
          rw [hsym] at this; linarith
        have := congrArg (· * (j + 1)) h1
        have hmul : (2 * j + 2) * (2 * j + 1).choose j * (j + 1) =
            (2 * j + 2) * ((2 * j + 1).choose j * (j + 1)) := by ring
        rw [hmul, h2] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) (by linarith)
      have hz : ((2 * (j + 1)).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
          2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by exact_mod_cast hnat
      rw [Nat.factorial_succ, Nat.cast_mul, prod_range_succ, pow_succ]
      calc ((2 * (j + 1)).choose (j + 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (j ! : ℤ))
          = (((2 * (j + 1)).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) * (j ! : ℤ) := by ring
        _ = 2 * (2 * (j : ℤ) + 1) * (((2 * j).choose j : ℤ) * (j ! : ℤ)) := by rw [hz]; ring
        _ = 2 * (2 * (j : ℤ) + 1) * ((2 : ℤ) ^ j * ∏ i ∈ range j, (2 * (i : ℤ) + 1)) := by rw [ih]
        _ = _ := by ring
  have h1 := congrArg (Int.cast (R := ZMod (p ^ 2))) (hprod_id k hk)
  have h2 := congrArg (Int.cast (R := ZMod (p ^ 2))) (hodd_prod k)
  push_cast at h1 h2
  have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := zmod_p_sq_zero p
  have hprod_eq : ∏ i ∈ range k, ((2 * (i : ZMod (p ^ 2)) + 1) ^ 2 - (p : ZMod (p ^ 2)) ^ 2) =
      (∏ i ∈ range k, (2 * (i : ZMod (p ^ 2)) + 1)) ^ 2 := by
    rw [hp2_zero]
    simp only [sub_zero, prod_pow]
  rw [hprod_eq] at h1
  have h4a_pow : (a : ZMod (p ^ 2)) ^ (2 * k) * (4 : ZMod (p ^ 2)) ^ (2 * k) = 1 := by
    rw [← mul_pow, mul_comm, h4a, one_pow]
  have h4_eq : (4 : ZMod (p ^ 2)) ^ (2 * k) = (4 : ZMod (p ^ 2)) ^ k * ((2 : ZMod (p ^ 2)) ^ k) ^ 2 := by
    rw [← pow_mul, show (2 : ZMod (p ^ 2)) ^ (k * 2) = ((2 : ZMod (p ^ 2)) ^ 2) ^ k by
      rw [← pow_mul, mul_comm]]
    norm_num
    rw [← pow_add, two_mul]
  calc ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2))) *
        (((k ! : ℕ) : ZMod (p ^ 2)) ^ 2 * (4 : ZMod (p ^ 2)) ^ (2 * k))
      = (((m.choose k : ZMod (p ^ 2)) * (k ! : ZMod (p ^ 2))) *
          (((m + k).choose k : ZMod (p ^ 2)) * (k ! : ZMod (p ^ 2))) *
          ((-1 : ZMod (p ^ 2)) ^ k * (4 : ZMod (p ^ 2)) ^ k)) *
          ((2 : ZMod (p ^ 2)) ^ k) ^ 2 := by rw [h4_eq]; ring
    _ = (∏ i ∈ range k, (2 * (i : ZMod (p ^ 2)) + 1)) ^ 2 * ((2 : ZMod (p ^ 2)) ^ k) ^ 2 := by
        rw [h1]
    _ = ((2 : ZMod (p ^ 2)) ^ k * ∏ i ∈ range k, (2 * (i : ZMod (p ^ 2)) + 1)) ^ 2 := by ring
    _ = (((2 * k).choose k : ZMod (p ^ 2)) * (k ! : ZMod (p ^ 2))) ^ 2 := by rw [← h2]
    _ = (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * ((k ! : ℕ) : ZMod (p ^ 2)) ^ 2) *
          ((a : ZMod (p ^ 2)) ^ (2 * k) * (4 : ZMod (p ^ 2)) ^ (2 * k)) := by
        rw [h4a_pow, mul_one]; ring
    _ = (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * (a : ZMod (p ^ 2)) ^ (2 * k)) *
          (((k ! : ℕ) : ZMod (p ^ 2)) ^ 2 * (4 : ZMod (p ^ 2)) ^ (2 * k)) := by ring

private lemma choose_p_add_mul_p_sub_mod_p {p k : ℕ} (hp : p.Prime) (h2k : 2 * k < p) :
    (((p + k).choose k : ZMod p) * ((p - 1).choose (2 * k) : ZMod p)) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ((p + k).choose k : ZMod p) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div (n := 1 * p + k) (k := 0 * p + k) (p := p))
    have hkp : k < p := by omega
    rw [one_mul, zero_mul, zero_add] at h
    have hd1 : (p + k) / p = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hp.pos, Nat.div_eq_of_lt hkp]
    have hm1 : (p + k) % p = k := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hkp]
    rw [hm1, hd1, Nat.mod_eq_of_lt hkp, Nat.div_eq_of_lt hkp] at h
    push_cast at h
    simpa using h
  have h2 : ((p - 1).choose (2 * k) : ZMod p) = 1 := by
    have hfac : (((2 * k)! : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := hp.dvd_factorial.mp hd; omega
    apply mul_right_cancel₀ hfac
    have hprod : ∀ j : ℕ, j < p → ((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hnat := Nat.choose_succ_right_eq (p - 1) j
        have hq : ((p - 1).choose (j + 1) : ZMod p) * ((j + 1 : ℕ) : ZMod p) =
            ((p - 1).choose j : ZMod p) * ((p - 1 - j : ℕ) : ZMod p) := by
          have := congrArg (Nat.cast (R := ZMod p)) hnat
          simpa only [Nat.cast_mul] using this
        have hsub : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
          have hsum : (p - 1 - j) + (j + 1) = p := by omega
          have hz : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
            rw [← Nat.cast_add, hsum]; exact ZMod.natCast_self p
          linear_combination hz
        rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, hq, hsub]
        calc ((p - 1).choose j : ZMod p) * -((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)
            = -((j + 1 : ℕ) : ZMod p) * (((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p)) := by ring
          _ = -((j + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p)) := by
              rw [ih (by omega)]
          _ = (-1 : ZMod p) ^ (j + 1) * (((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)) := by
              rw [pow_succ]; ring
    have := hprod (2 * k) h2k
    have hsign : (-1 : ZMod p) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hsign, one_mul] at this
    simpa using this
  rw [h1, h2, mul_one]

private lemma choose_p_add_mul_p_sub_even_mod_sq {p k : ℕ} (hp : p.Prime)
    (heven : Even k) (h3k : 3 * k + 1 = p) :
    (((p + k).choose k : ZMod (p ^ 2)) * ((p - 1).choose (2 * k) : ZMod (p ^ 2))) = 1 := by
  have hsym : (p - 1).choose (2 * k) = (p - 1).choose k := by
    rw [← Nat.choose_symm (by omega : k ≤ p - 1)]
    congr 1; omega
  rw [hsym]
  have hu : IsUnit (((k ! : ℕ) : ZMod (p ^ 2)) ^ 2) :=
    (isUnit_factorial_zmod_sq hp (by omega)).pow 2
  apply hu.mul_right_cancel
  have hprod : ∀ j : ℕ, j < p →
      (((p + j).choose j : ℤ) * (j ! : ℤ)) * (((p - 1).choose j : ℤ) * (j ! : ℤ)) =
        ∏ i ∈ Icc 1 j, ((p : ℤ) ^ 2 - (i : ℤ) ^ 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : ((p + (j + 1)).choose (j + 1) : ℤ) * ((j + 1)! : ℤ) =
          ((p : ℤ) + ((j : ℤ) + 1)) * (((p + j).choose j : ℤ) * (j ! : ℤ)) := by
        have hnat := Nat.add_one_mul_choose_eq (p + j) j
        have hq : ((p + j + 1 : ℕ) : ℤ) * ((p + j).choose j : ℤ) =
            ((p + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
        rw [Nat.factorial_succ, Nat.cast_mul, show p + (j + 1) = p + j + 1 by omega]
        calc ((p + j + 1).choose (j + 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (j ! : ℤ))
            = (((p + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) * (j ! : ℤ) := by ring
          _ = (((p + j + 1 : ℕ) : ℤ) * ((p + j).choose j : ℤ)) * (j ! : ℤ) := by rw [← hq]
          _ = _ := by push_cast; ring
      have h2 : ((p - 1).choose (j + 1) : ℤ) * ((j + 1)! : ℤ) =
          ((p : ℤ) - ((j : ℤ) + 1)) * (((p - 1).choose j : ℤ) * (j ! : ℤ)) := by
        have hnat := Nat.choose_succ_right_eq (p - 1) j
        have hsub : ((p - 1 - j : ℕ) : ℤ) = (p : ℤ) - ((j : ℤ) + 1) := by
          have := Nat.cast_sub (R := ℤ) (by omega : j + 1 ≤ p)
          rw [show p - 1 - j = p - (j + 1) by omega, this]; push_cast; ring
        have hq : ((p - 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) =
            ((p - 1).choose j : ℤ) * ((p : ℤ) - ((j : ℤ) + 1)) := by
          rw [← hsub]; exact_mod_cast hnat
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc ((p - 1).choose (j + 1) : ℤ) * (((j + 1 : ℕ) : ℤ) * (j ! : ℤ))
            = (((p - 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) * (j ! : ℤ) := by ring
          _ = (((p - 1).choose j : ℤ) * ((p : ℤ) - ((j : ℤ) + 1))) * (j ! : ℤ) := by rw [hq]
          _ = _ := by ring
      have hIcc : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, prod_insert (by simp), ← ih (by omega), h1, h2]
      push_cast; ring
  have hc := congrArg (Int.cast (R := ZMod (p ^ 2))) (hprod k (by omega))
  push_cast at hc
  have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := zmod_p_sq_zero p
  have hprod_eq : ∏ i ∈ Icc 1 k, ((p : ZMod (p ^ 2)) ^ 2 - (i : ZMod (p ^ 2)) ^ 2) =
      (-1 : ZMod (p ^ 2)) ^ k * (((k ! : ℕ) : ZMod (p ^ 2)) ^ 2) := by
    rw [hp2]
    have h1 : ∏ i ∈ Icc 1 k, (0 - (i : ZMod (p ^ 2)) ^ 2) =
        ∏ i ∈ Icc 1 k, (-1 : ZMod (p ^ 2)) * (i : ZMod (p ^ 2)) ^ 2 := by
      apply prod_congr rfl; intro i _; ring
    rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, prod_pow]
    congr 1
    have hfac := congrArg (Nat.cast (R := ZMod (p ^ 2))) (prod_Icc_id k)
    push_cast at hfac
    rw [hfac]
  obtain ⟨t, rfl⟩ := heven
  have hsign : (-1 : ZMod (p ^ 2)) ^ (t + t) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [hprod_eq, hsign, one_mul] at hc
  calc (((p + (t + t)).choose (t + t) : ZMod (p ^ 2)) *
          ((p - 1).choose (t + t) : ZMod (p ^ 2))) * (((t + t)! : ℕ) : ZMod (p ^ 2)) ^ 2
      = (((p + (t + t)).choose (t + t) : ZMod (p ^ 2)) * ((t + t)! : ZMod (p ^ 2))) *
          (((p - 1).choose (t + t) : ZMod (p ^ 2)) * ((t + t)! : ZMod (p ^ 2))) := by ring
    _ = (((t + t)! : ℕ) : ZMod (p ^ 2)) ^ 2 := hc
    _ = 1 * (((t + t)! : ℕ) : ZMod (p ^ 2)) ^ 2 := (one_mul _).symm

private lemma p_mul_eq_of_mod_p {p : ℕ} [NeZero p] {x y : ZMod (p ^ 2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
         ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y) :
    (p : ZMod (p ^ 2)) * x = (p : ZMod (p ^ 2)) * y := by
  have hdvd : (p : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [sub_eq_zero]
    have hx : (x.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x := by
      have := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) x.val
      simpa [ZMod.natCast_zmod_val] using this.symm
    have hy : (y.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y := by
      have := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) y.val
      simpa [ZMod.natCast_zmod_val] using this.symm
    rw [hx, hy, h]
  obtain ⟨c, hc⟩ := hdvd
  have hxy : (p : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) = ((p : ℤ) ^ 2) * c := by
    rw [hc]; ring
  have hz : (((p : ℤ) * ((x.val : ℤ) - (y.val : ℤ)) : ℤ) : ZMod (p ^ 2)) = 0 := by
    rw [hxy]
    push_cast
    have hp2 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := zmod_p_sq_zero p
    rw [hp2, zero_mul]
  push_cast at hz
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
  linear_combination hz

private lemma sum_domb_reduce_mod_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a : ℤ} (ha : 4 * a ≡ 1 [ZMOD (p : ℤ) ^ 2]) :
    let m := (p - 1) / 2
    let S : ZMod (p ^ 2) := ∑ n ∈ range p, (domb n : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ n
    (p % 3 = 2 → S = 0) ∧
    (∀ r : ℕ, p = 6 * r + 1 →
      S * (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) =
        ∏ j ∈ Icc 1 (3 * r), (3 * (j : ZMod (p ^ 2)) - 1)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  intro m S
  have h2m : 2 * m + 1 = p := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have h4a : (4 : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr ha
    push_cast at h; exact h
  have hS_swap : S = ∑ k ∈ range (m + 1),
      (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
        (((3 * k).choose k : ZMod (p ^ 2)) * ((p + k).choose (3 * k + 1) : ZMod (p ^ 2))) := by
    have hterm : ∀ n ∈ range p,
        (domb n : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ n =
        ∑ k ∈ range (m + 1),
          if 2 * k ≤ n then
            (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
              (((3 * k).choose k : ZMod (p ^ 2)) * ((n + k).choose (3 * k) : ZMod (p ^ 2)))
          else 0 := by
      intro n hn
      rw [mem_range] at hn
      rw [domb_eq_ctyz n]
      push_cast
      rw [sum_mul]
      have hsub : range (n / 2 + 1) ⊆ range (m + 1) := range_mono (by omega)
      rw [← sum_filter]
      have hfilt : (range (m + 1)).filter (fun k => 2 * k ≤ n) = range (n / 2 + 1) := by
        ext k; simp only [mem_filter, mem_range]; omega
      rw [hfilt]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      have h2kn : 2 * k ≤ n := by omega
      have hpow : (4 : ZMod (p ^ 2)) ^ (n - 2 * k) * (a : ZMod (p ^ 2)) ^ n =
          (a : ZMod (p ^ 2)) ^ (2 * k) := by
        have hn_eq : n = (n - 2 * k) + 2 * k := by omega
        calc (4 : ZMod (p ^ 2)) ^ (n - 2 * k) * (a : ZMod (p ^ 2)) ^ n
            = (4 : ZMod (p ^ 2)) ^ (n - 2 * k) * ((a : ZMod (p ^ 2)) ^ (n - 2 * k) * (a : ZMod (p ^ 2)) ^ (2 * k)) := by
              rw [← pow_add, ← hn_eq]
          _ = ((4 : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) ^ (n - 2 * k) * (a : ZMod (p ^ 2)) ^ (2 * k) := by
              rw [mul_pow]; ring
          _ = (a : ZMod (p ^ 2)) ^ (2 * k) := by rw [h4a, one_pow, one_mul]
      calc (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * ((3 * k).choose k : ZMod (p ^ 2)) *
            ((n + k).choose (3 * k) : ZMod (p ^ 2)) * (4 : ZMod (p ^ 2)) ^ (n - 2 * k)) *
            (a : ZMod (p ^ 2)) ^ n
          = (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * ((3 * k).choose k : ZMod (p ^ 2)) *
            ((n + k).choose (3 * k) : ZMod (p ^ 2))) *
            ((4 : ZMod (p ^ 2)) ^ (n - 2 * k) * (a : ZMod (p ^ 2)) ^ n) := by ring
        _ = (((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * ((3 * k).choose k : ZMod (p ^ 2)) *
            ((n + k).choose (3 * k) : ZMod (p ^ 2))) * (a : ZMod (p ^ 2)) ^ (2 * k) := by
            rw [hpow]
        _ = _ := by ring
    calc S = ∑ n ∈ range p, ∑ k ∈ range (m + 1),
              if 2 * k ≤ n then
                (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
                  (((3 * k).choose k : ZMod (p ^ 2)) * ((n + k).choose (3 * k) : ZMod (p ^ 2)))
              else 0 := sum_congr rfl hterm
      _ = ∑ k ∈ range (m + 1), ∑ n ∈ range p,
              if 2 * k ≤ n then
                (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
                  (((3 * k).choose k : ZMod (p ^ 2)) * ((n + k).choose (3 * k) : ZMod (p ^ 2)))
              else 0 := sum_comm
      _ = ∑ k ∈ range (m + 1),
            (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
              (((3 * k).choose k : ZMod (p ^ 2)) * ((p + k).choose (3 * k + 1) : ZMod (p ^ 2))) := by
          apply sum_congr rfl
          intro k hk
          rw [mem_range] at hk
          rw [← sum_filter]
          have hfilt : (range p).filter (fun n => 2 * k ≤ n) = Ico (2 * k) p := by
            ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
          rw [hfilt, ← mul_sum, ← mul_sum]
          have hh := congrArg (Nat.cast (R := ZMod (p ^ 2))) (hockey_stick_Ico p k (by omega))
          push_cast at hh
          rw [hh]
  -- Now clear denominators in partial_fraction_third m into ZMod (p ^ 2)
  have hpf_int : ∀ k ∈ range (m + 1),
      ((-1 : ℤ) ^ k * (m.choose k : ℤ) * ((m + k).choose k : ℤ)) *
        (∏ j ∈ (Icc 1 m).erase k, (3 * (j : ℤ) + 1)) =
      ((-1 : ℤ) ^ k * (m.choose k : ℤ) * ((m + k).choose k : ℤ)) *
        (∏ j ∈ (Icc 1 m).erase k, (3 * (j : ℤ) + 1)) := fun _ _ => rfl
  have hpf_z :
      ∑ k ∈ range (m + 1),
        ((-1 : ℤ) ^ k * (m.choose k : ℤ) * ((m + k).choose k : ℤ)) *
          (∏ j ∈ (Icc 1 m).erase k, (3 * (j : ℤ) + 1)) =
      ∏ j ∈ Icc 1 m, (3 * (j : ℤ) - 1) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← partial_fraction_third m, sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      have hnot : (0 : ℕ) ∉ Icc 1 m := by simp
      simp [erase_eq_of_notMem hnot]
    · have hkmem : k ∈ Icc 1 m := mem_Icc.mpr (by omega)
      rw [← mul_prod_erase (Icc 1 m) (fun j => 3 * (j : ℚ) + 1) hkmem]
      have hd : (3 * (k : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hd]
  have hpf_mod := congrArg (Int.cast (R := ZMod (p ^ 2))) hpf_z
  push_cast at hpf_mod
  constructor
  · -- Case p % 3 = 2
    intro hmod3
    have hndvd_3j1 : ∀ j ∈ Icc 1 m, ¬ p ∣ (3 * j + 1) := by
      intro j hj hdvd
      rw [mem_Icc] at hj
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by nlinarith
      subst hq1; omega
    have hu_prod : IsUnit (∏ j ∈ Icc 1 m, (3 * (j : ZMod (p ^ 2)) + 1)) := by
      refine IsUnit.prod_iff.mpr fun j hj => ?_
      have := isUnit_of_not_dvd_zmod_sq hp (hndvd_3j1 j hj)
      simpa using this
    apply hu_prod.mul_right_cancel
    rw [zero_mul, hS_swap, sum_mul]
    have hterm_eq : ∀ k ∈ range (m + 1),
        ((((2 * k).choose k : ZMod (p ^ 2)) ^ 2) * (a : ZMod (p ^ 2)) ^ (2 * k) *
          (((3 * k).choose k : ZMod (p ^ 2)) * ((p + k).choose (3 * k + 1) : ZMod (p ^ 2)))) *
          (∏ j ∈ Icc 1 m, (3 * (j : ZMod (p ^ 2)) + 1)) =
        (p : ZMod (p ^ 2)) *
          (((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2))) *
            (∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1))) := by
      intro k hk
      rw [mem_range] at hk
      have hleg := legendre_central_mod_sq hp hp3 ha (by omega : k ≤ m)
      rw [← hleg]
      have hid := congrArg (Nat.cast (R := ZMod (p ^ 2))) (choose_3k_mul_pk p k (by omega))
      push_cast at hid
      have hprod_k : (3 * (k : ZMod (p ^ 2)) + 1) *
          (∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) =
          ∏ j ∈ Icc 1 m, (3 * (j : ZMod (p ^ 2)) + 1) := by
        by_cases hk0 : k = 0
        · subst hk0; simp [erase_eq_of_notMem (by simp : (0 : ℕ) ∉ Icc 1 m)]
        · exact mul_prod_erase (Icc 1 m) (fun j => 3 * (j : ZMod (p ^ 2)) + 1)
            (mem_Icc.mpr (by omega))
      rw [← hprod_k]
      have hrearr :
          ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
            (((3 * k).choose k : ZMod (p ^ 2)) * ((p + k).choose (3 * k + 1) : ZMod (p ^ 2)))) *
            ((3 * (k : ZMod (p ^ 2)) + 1) * ∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) =
          (p : ZMod (p ^ 2)) *
            ((((p + k).choose k : ZMod (p ^ 2)) * ((p - 1).choose (2 * k) : ZMod (p ^ 2))) *
              ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1))) := by
        calc _ = ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) *
                ((3 * (k : ZMod (p ^ 2)) + 1) * ((3 * k).choose k : ZMod (p ^ 2)) *
                  ((p + k).choose (3 * k + 1) : ZMod (p ^ 2))) := by ring
          _ = ((-1 : ZMod (p ^ 2)) ^ k * (m.choose k : ZMod (p ^ 2)) * ((m + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ (Icc 1 m).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) *
                ((p : ZMod (p ^ 2)) * ((p + k).choose k : ZMod (p ^ 2)) *
                  ((p - 1).choose (2 * k) : ZMod (p ^ 2))) := by rw [hid]
          _ = _ := by ring
      rw [hrearr]
      apply p_mul_eq_of_mod_p
      simp only [map_mul, map_natCast, map_intCast]
      have h1 := choose_p_add_mul_p_sub_mod_p hp (by omega : 2 * k < p)
      rw [← mul_assoc, h1, one_mul]
    rw [sum_congr rfl hterm_eq, ← mul_sum, hpf_mod]
    have hj0_mem : (p + 1) / 3 ∈ Icc 1 m := mem_Icc.mpr (by omega)
    have hj0_eq : 3 * ((p + 1) / 3) - 1 = p := by omega
    rw [← mul_prod_erase (Icc 1 m) (fun j => 3 * (j : ZMod (p ^ 2)) - 1) hj0_mem]
    have hfac_p : 3 * (((p + 1) / 3 : ℕ) : ZMod (p ^ 2)) - 1 = (p : ZMod (p ^ 2)) := by
      have hnat : 3 * ((p + 1) / 3) = p + 1 := by omega
      have hq : 3 * (((p + 1) / 3 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) + 1 := by
        have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
        simpa [Nat.cast_mul, Nat.cast_add] using this
      rw [hq]; ring
    rw [hfac_p, ← mul_assoc]
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq]; exact zmod_p_sq_zero p
    rw [hp2, zero_mul]
  · -- Case p = 6 * r + 1
    intro r hr
    have hm_eq : m = 3 * r := by omega
    rw [hm_eq] at hS_swap hpf_mod
    rw [hS_swap, sum_mul, ← hpf_mod]
    apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have hleg := legendre_central_mod_sq hp hp3 ha (by omega : k ≤ (p - 1) / 2)
    have hm_eq' : (p - 1) / 2 = 3 * r := by omega
    rw [hm_eq'] at hleg
    rw [← hleg]
    have hid := congrArg (Nat.cast (R := ZMod (p ^ 2))) (choose_3k_mul_pk p k (by omega))
    push_cast at hid
    by_cases hk2r : k = 2 * r
    · subst hk2r
      have h1 : (((3 * (2 * r)).choose (2 * r) : ZMod (p ^ 2)) *
            ((p + 2 * r).choose (3 * (2 * r) + 1) : ZMod (p ^ 2))) =
          (((p + 2 * r).choose (2 * r) : ZMod (p ^ 2)) *
            ((p - 1).choose (2 * (2 * r)) : ZMod (p ^ 2))) := by
        have hnat := choose_3k_mul_pk p (2 * r) (by omega)
        rw [show 3 * (2 * r) + 1 = p by omega] at hnat
        have hcancel : (3 * (2 * r)).choose (2 * r) * (p + 2 * r).choose p =
            (p + 2 * r).choose (2 * r) * (p - 1).choose (2 * (2 * r)) := by
          have : p * ((3 * (2 * r)).choose (2 * r) * (p + 2 * r).choose p) =
              p * ((p + 2 * r).choose (2 * r) * (p - 1).choose (2 * (2 * r))) := by
            linarith
          exact Nat.eq_of_mul_eq_mul_left hp.pos this
        have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hcancel
        push_cast at hcast
        rw [show 3 * (2 * r) + 1 = p by omega]
        exact hcast
      have h2 := choose_p_add_mul_p_sub_even_mod_sq hp ⟨r, by omega⟩ (by omega : 3 * (2 * r) + 1 = p)
      rw [h1, h2, mul_one]
    · have h2rmem : 2 * r ∈ (Icc 1 (3 * r)).erase k :=
        mem_erase.mpr ⟨Ne.symm hk2r, mem_Icc.mpr (by omega)⟩
      have h3k1_2r : (3 * ((2 * r : ℕ) : ZMod (p ^ 2)) + 1) = (p : ZMod (p ^ 2)) := by
        have hnat : 3 * (2 * r) + 1 = p := by omega
        have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
        simpa [Nat.cast_mul, Nat.cast_add] using this
      have hprod_swap :
          (3 * (k : ZMod (p ^ 2)) + 1) *
            ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1) =
          ∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hnot : (0 : ℕ) ∉ (Icc 1 (3 * r)).erase (2 * r) := by simp
          simp [erase_eq_of_notMem hnot]
        · exact mul_prod_erase ((Icc 1 (3 * r)).erase (2 * r)) (fun j : ℕ => 3 * (j : ZMod (p ^ 2)) + 1)
            (mem_erase.mpr ⟨hk2r, mem_Icc.mpr (by omega)⟩)
      have hprod_rhs :
          (p : ZMod (p ^ 2)) *
            ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1) =
          ∏ j ∈ (Icc 1 (3 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1) := by
        rw [← h3k1_2r, erase_right_comm]
        exact mul_prod_erase ((Icc 1 (3 * r)).erase k) (fun j : ℕ => 3 * (j : ZMod (p ^ 2)) + 1) h2rmem
      rw [← hprod_swap, ← hprod_rhs]
      have hrearr :
          ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
            ((3 * r + k).choose k : ZMod (p ^ 2)) *
            (((3 * k).choose k : ZMod (p ^ 2)) * ((p + k).choose (3 * k + 1) : ZMod (p ^ 2)))) *
            ((3 * (k : ZMod (p ^ 2)) + 1) *
              ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) =
          (p : ZMod (p ^ 2)) *
            ((((p + k).choose k : ZMod (p ^ 2)) * ((p - 1).choose (2 * k) : ZMod (p ^ 2))) *
              ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
                ((3 * r + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1))) := by
        calc _ = ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
                ((3 * r + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) *
                ((3 * (k : ZMod (p ^ 2)) + 1) * ((3 * k).choose k : ZMod (p ^ 2)) *
                  ((p + k).choose (3 * k + 1) : ZMod (p ^ 2))) := by ring
          _ = ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
                ((3 * r + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) *
                ((p : ZMod (p ^ 2)) * ((p + k).choose k : ZMod (p ^ 2)) *
                  ((p - 1).choose (2 * k) : ZMod (p ^ 2))) := by rw [hid]
          _ = _ := by ring
      rw [hrearr]
      calc (p : ZMod (p ^ 2)) *
            ((((p + k).choose k : ZMod (p ^ 2)) * ((p - 1).choose (2 * k) : ZMod (p ^ 2))) *
              ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
                ((3 * r + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1)))
          = (p : ZMod (p ^ 2)) *
              ((-1 : ZMod (p ^ 2)) ^ k * ((3 * r).choose k : ZMod (p ^ 2)) *
                ((3 * r + k).choose k : ZMod (p ^ 2)) *
                ∏ j ∈ ((Icc 1 (3 * r)).erase (2 * r)).erase k, (3 * (j : ZMod (p ^ 2)) + 1)) := by
            apply p_mul_eq_of_mod_p
            simp only [map_mul, map_natCast, map_intCast]
            have h1 := choose_p_add_mul_p_sub_mod_p hp (by omega : 2 * k < p)
            rw [← mul_assoc, h1, one_mul]
        _ = _ := by ring

/- Section 3: Eisenstein integers and the Jacobi sum J(χ₂, χ₃²) -/

private structure Eis where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace Eis

private lemma eq_iff (a b : Eis) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

private def zero : Eis := ⟨0, 0⟩
private def one : Eis := ⟨1, 0⟩
private def omega : Eis := ⟨0, 1⟩
private def add (a b : Eis) : Eis := ⟨a.re + b.re, a.im + b.im⟩
private def neg (a : Eis) : Eis := ⟨-a.re, -a.im⟩
private def mul (a b : Eis) : Eis :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re - a.im * b.im⟩
private def conj (a : Eis) : Eis := ⟨a.re - a.im, -a.im⟩

private instance : Zero Eis := ⟨zero⟩
private instance : One Eis := ⟨one⟩
private instance : Add Eis := ⟨add⟩
private instance : Neg Eis := ⟨neg⟩
private instance : Mul Eis := ⟨mul⟩

private instance : CommRing Eis where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  zero_add a := by cases a; exact (eq_iff _ _).mpr ⟨by change 0 + _ = _; ring, by change 0 + _ = _; ring⟩
  add_zero a := by cases a; exact (eq_iff _ _).mpr ⟨by change _ + 0 = _; ring, by change _ + 0 = _; ring⟩
  add_assoc a b c := by
    cases a; cases b; cases c
    exact (eq_iff _ _).mpr ⟨by change _ + _ + _ = _ + (_ + _); ring,
      by change _ + _ + _ = _ + (_ + _); ring⟩
  add_comm a b := by
    cases a; cases b
    exact (eq_iff _ _).mpr ⟨by change _ + _ = _ + _; ring, by change _ + _ = _ + _; ring⟩
  neg_add_cancel a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change -_ + _ = 0; ring, by change -_ + _ = 0; ring⟩
  nsmul := fun n a => ⟨(n : ℤ) * a.re, (n : ℤ) * a.im⟩
  nsmul_zero a := by cases a; exact (eq_iff _ _).mpr ⟨by change (0 : ℤ) * _ = 0; ring, by change (0 : ℤ) * _ = 0; ring⟩
  nsmul_succ n a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring,
      by change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring⟩
  zsmul := fun n a => ⟨n * a.re, n * a.im⟩
  zsmul_zero' a := by cases a; exact (eq_iff _ _).mpr ⟨by change (0 : ℤ) * _ = 0; ring, by change (0 : ℤ) * _ = 0; ring⟩
  zsmul_succ' n a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring,
      by change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring⟩
  zsmul_neg' n a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by
      change (Int.negSucc n) * _ = -(((n + 1 : ℕ) : ℤ) * _)
      rw [Int.negSucc_eq]; push_cast; ring,
      by change (Int.negSucc n) * _ = -(((n + 1 : ℕ) : ℤ) * _)
         rw [Int.negSucc_eq]; push_cast; ring⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    exact (eq_iff _ _).mpr ⟨by change (_ * _ - _ * _) * _ - (_ * _ + _ * _ - _ * _) * _ = _ * (_ * _ - _ * _) - _ * (_ * _ + _ * _ - _ * _); ring,
      by change (_ * _ - _ * _) * _ + (_ * _ + _ * _ - _ * _) * _ - (_ * _ + _ * _ - _ * _) * _ = _ * (_ * _ + _ * _ - _ * _) + _ * (_ * _ - _ * _) - _ * (_ * _ + _ * _ - _ * _); ring⟩
  one_mul a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change 1 * _ - 0 * _ = _; ring, by change 1 * _ + 0 * _ - 0 * _ = _; ring⟩
  mul_one a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change _ * 1 - _ * 0 = _; ring, by change _ * 0 + _ * 1 - _ * 0 = _; ring⟩
  left_distrib a b c := by
    cases a; cases b; cases c
    exact (eq_iff _ _).mpr ⟨by change _ * (_ + _) - _ * (_ + _) = (_ * _ - _ * _) + (_ * _ - _ * _); ring,
      by change _ * (_ + _) + _ * (_ + _) - _ * (_ + _) = (_ * _ + _ * _ - _ * _) + (_ * _ + _ * _ - _ * _); ring⟩
  right_distrib a b c := by
    cases a; cases b; cases c
    exact (eq_iff _ _).mpr ⟨by change (_ + _) * _ - (_ + _) * _ = (_ * _ - _ * _) + (_ * _ - _ * _); ring,
      by change (_ + _) * _ + (_ + _) * _ - (_ + _) * _ = (_ * _ + _ * _ - _ * _) + (_ * _ + _ * _ - _ * _); ring⟩
  zero_mul a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change 0 * _ - 0 * _ = 0; ring, by change 0 * _ + 0 * _ - 0 * _ = 0; ring⟩
  mul_zero a := by
    cases a
    exact (eq_iff _ _).mpr ⟨by change _ * 0 - _ * 0 = 0; ring, by change _ * 0 + _ * 0 - _ * 0 = 0; ring⟩
  mul_comm a b := by
    cases a; cases b
    exact (eq_iff _ _).mpr ⟨by change _ * _ - _ * _ = _ * _ - _ * _; ring,
      by change _ * _ + _ * _ - _ * _ = _ * _ + _ * _ - _ * _; ring⟩

private lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  change add (add (mul omega omega) omega) one = zero
  simp [omega, add, mul, one, zero]

private lemma omega_cube : omega ^ 3 = 1 := by
  have h := omega_sq_add_omega_add_one
  linear_combination (omega - 1) * h

private lemma conj_add (a b : Eis) : conj (a + b) = conj a + conj b := by
  cases a; cases b; change conj ⟨_, _⟩ = add _ _; simp [conj, add]; omega

private lemma conj_mul (a b : Eis) : conj (a * b) = conj a * conj b := by
  cases a; cases b; change conj ⟨_, _⟩ = mul _ _; simp [conj, mul]; constructor <;> ring

private lemma conj_zero : conj 0 = 0 := rfl
private lemma conj_one : conj 1 = 1 := rfl
private lemma conj_neg (a : Eis) : conj (-a) = -conj a := by
  cases a; change conj ⟨_, _⟩ = neg _; simp [conj, neg]; omega

private lemma conj_omega : conj omega = omega ^ 2 := by
  change conj omega = mul omega omega
  simp [conj, omega, mul]

private lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → Eis) :
    conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conj_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, conj_add, ih]

private lemma intCast_eq (n : ℤ) : (n : Eis) = ⟨n, 0⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ih]
    change add ⟨(k : ℤ), 0⟩ ⟨1, 0⟩ = ⟨(k : ℤ) + 1, 0⟩
    simp [add]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, ih]
    change add ⟨-(k : ℤ), 0⟩ (neg ⟨1, 0⟩) = ⟨-(k : ℤ) - 1, 0⟩
    simp [add, neg]; omega

private lemma natCast_eq (n : ℕ) : (n : Eis) = ⟨(n : ℤ), 0⟩ := by
  simpa using intCast_eq (n : ℤ)

private lemma mul_conj_eq (a : Eis) : a * conj a = ((a.re ^ 2 - a.re * a.im + a.im ^ 2 : ℤ) : Eis) := by
  rw [intCast_eq]
  cases a
  change mul _ (conj _) = _
  simp [mul, conj]
  constructor <;> ring

private lemma add_conj_eq (a : Eis) : a + conj a = ((2 * a.re - a.im : ℤ) : Eis) := by
  rw [intCast_eq]
  cases a
  change add _ (conj _) = _
  simp [add, conj]
  ring

private def toRingHom {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 + z + 1 = 0) : Eis →+* R where
  toFun a := (a.re : R) + (a.im : R) * z
  map_one' := by
    have hre : (1 : Eis).re = 1 := rfl
    have him : (1 : Eis).im = 0 := rfl
    simp [hre, him]
  map_mul' a b := by
    have hre : (a * b).re = a.re * b.re - a.im * b.im := rfl
    have him : (a * b).im = a.re * b.im + a.im * b.re - a.im * b.im := rfl
    rw [hre, him]
    push_cast
    linear_combination -(a.im : R) * (b.im : R) * hz
  map_zero' := by
    have hre : (0 : Eis).re = 0 := rfl
    have him : (0 : Eis).im = 0 := rfl
    simp [hre, him]
  map_add' a b := by
    have hre : (a + b).re = a.re + b.re := rfl
    have him : (a + b).im = a.im + b.im := rfl
    rw [hre, him]
    push_cast; ring

private lemma toRingHom_omega {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 + z + 1 = 0) :
    toRingHom z hz omega = z := by
  show ((0 : ℤ) : R) + ((1 : ℤ) : R) * z = z
  simp

end Eis

private lemma unique_x_sq_of_eq_x_sq_add_three_y_sq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {x y x' y' : ℤ} (h1 : (p : ℤ) = x ^ 2 + 3 * y ^ 2) (h2 : (p : ℤ) = x' ^ 2 + 3 * y' ^ 2) :
    x' ^ 2 = x ^ 2 := by
  have hprod : (x * y' - x' * y) * (x * y' + x' * y) = (p : ℤ) * (y' ^ 2 - y ^ 2) := by
    have : (p : ℤ) * (y' ^ 2 - y ^ 2) = (x ^ 2 + 3 * y ^ 2) * y' ^ 2 - (x' ^ 2 + 3 * y' ^ 2) * y ^ 2 := by
      rw [← h1, ← h2]; ring
    linarith
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ (x * y' - x' * y) ∨ (p : ℤ) ∣ (x * y' + x' * y) :=
    hp_prime.dvd_or_dvd ⟨y' ^ 2 - y ^ 2, hprod⟩
  have hnorm1 : (x * x' + 3 * y * y') ^ 2 + 3 * (x * y' - x' * y) ^ 2 = (p : ℤ) ^ 2 := by
    have : (x ^ 2 + 3 * y ^ 2) * (x' ^ 2 + 3 * y' ^ 2) = (p : ℤ) ^ 2 := by rw [← h1, ← h2]; ring
    linarith
  have hnorm2 : (x * x' - 3 * y * y') ^ 2 + 3 * (x * y' + x' * y) ^ 2 = (p : ℤ) ^ 2 := by
    have : (x ^ 2 + 3 * y ^ 2) * (x' ^ 2 + 3 * y' ^ 2) = (p : ℤ) ^ 2 := by rw [← h1, ← h2]; ring
    linarith
  rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hkne with h | h <;> nlinarith
      have hppos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hge : 3 * (p : ℤ) ^ 2 ≤ 3 * (x * y' - x' * y) ^ 2 := by
        rw [hk]; nlinarith
      nlinarith [sq_nonneg (x * x' + 3 * y * y')]
    have h0 : x * y' - x' * y = 0 := by rw [hk, hk0, mul_zero]
    rw [h0] at hnorm1
    have h3 : (p : ℤ) * (y' ^ 2 - y ^ 2) = 0 := by rw [← hprod, h0, zero_mul]
    have hy : y' ^ 2 = y ^ 2 := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      have := (mul_eq_zero.mp h3).resolve_left hp0
      linarith
    linarith
  · have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hkne with h | h <;> nlinarith
      have hppos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hge : 3 * (p : ℤ) ^ 2 ≤ 3 * (x * y' + x' * y) ^ 2 := by
        rw [hk]; nlinarith
      nlinarith [sq_nonneg (x * x' - 3 * y * y')]
    have h0 : x * y' + x' * y = 0 := by rw [hk, hk0, mul_zero]
    have h3 : (p : ℤ) * (y' ^ 2 - y ^ 2) = 0 := by rw [← hprod, h0, mul_zero]
    have hy : y' ^ 2 = y ^ 2 := by
      have hp0 : (p : ℤ) ≠ 0 := by positivity
      have := (mul_eq_zero.mp h3).resolve_left hp0
      linarith
    linarith

private lemma teichmuller_pow_p_sub_one {p : ℕ} (hp : p.Prime) {t : ℕ} (ht : ¬ p ∣ t) :
    ((t : ZMod (p ^ 2)) ^ p) ^ (p - 1) = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : ((t : ZMod p) ^ (p - 1)) = 1 := by
    apply ZMod.pow_card_sub_one_eq_one
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hdvd : (p : ℤ) ∣ ((t : ℤ) ^ (p - 1) - 1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast; rw [h1, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have heq : (t : ℤ) ^ (p - 1) = 1 + (p : ℤ) * k := by linarith
  have hpow : ((t : ZMod (p ^ 2)) ^ (p - 1)) ^ p = 1 := by
    have hz : (1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ p = 1 := by
      rw [add_pow, sum_range_succ, add_comm]
      have hzero : ∑ i ∈ range p, (1 : ZMod (p ^ 2)) ^ i *
          ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ (p - i) * (p.choose i : ZMod (p ^ 2)) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        rw [mul_pow]
        have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
        by_cases hi0 : i = 0
        · subst hi0
          have hge2 : 2 ≤ p := hp.two_le
          rw [Nat.sub_zero]
          have hpp : (p : ZMod (p ^ 2)) ^ p = (p : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) ^ (p - 2) := by
            rw [← pow_add, show 2 + (p - 2) = p by omega]
          rw [hpp, hp2]; ring
        · have hpc : p ∣ p.choose i := hp.dvd_choose_self hi0 hi
          obtain ⟨c, hc⟩ := hpc
          have hge1 : 1 ≤ p - i := by omega
          rw [show p - i = 1 + (p - i - 1) by omega, pow_add, pow_one, hc, Nat.cast_mul]
          calc (1 : ZMod (p ^ 2)) ^ i * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ (p - i - 1) *
                (k : ZMod (p ^ 2)) ^ (1 + (p - i - 1))) * ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)))
              = (p : ZMod (p ^ 2)) ^ 2 * ((1 : ZMod (p ^ 2)) ^ i * (p : ZMod (p ^ 2)) ^ (p - i - 1) *
                (k : ZMod (p ^ 2)) ^ (1 + (p - i - 1)) * (c : ZMod (p ^ 2))) := by ring
            _ = 0 := by rw [hp2, zero_mul]
      rw [hzero, add_zero]
      simp
    have hcast : ((t : ZMod (p ^ 2)) ^ (p - 1)) = 1 + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have := congrArg (Int.cast (R := ZMod (p ^ 2))) heq
      push_cast at this; exact this
    rw [hcast]
    exact hz
  rw [← pow_mul, mul_comm, pow_mul]
  exact hpow

private lemma pow_p_congr_mod_sq {p : ℕ} (hp : p.Prime) {x y : ZMod (p ^ 2)}
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x =
         ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y) :
    x ^ p = y ^ p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : (p : ℤ) ∣ (x.val : ℤ) - (y.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast; rw [sub_eq_zero]
    have hx : (x.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x := by
      have := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) x.val
      rw [ZMod.natCast_zmod_val] at this; exact this.symm
    have hy : (y.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) y := by
      have := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) y.val
      rw [ZMod.natCast_zmod_val] at this; exact this.symm
    rw [hx, hy, h]
  obtain ⟨k, hk⟩ := hdvd
  have hxy : x = y + (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
    have h1 := congrArg (Int.cast (R := ZMod (p ^ 2))) hk
    push_cast at h1
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h1
    linear_combination h1
  rw [hxy, add_pow]
  rw [sum_range_succ, add_comm]
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
  have hzero : ∑ i ∈ range p, y ^ i * ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) ^ (p - i) *
      (p.choose i : ZMod (p ^ 2)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    rw [mul_pow]
    by_cases hi0 : i = 0
    · subst hi0
      have hge2 : 2 ≤ p := hp.two_le
      rw [Nat.sub_zero]
      have hpp : (p : ZMod (p ^ 2)) ^ p = (p : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) ^ (p - 2) := by
        rw [← pow_add, show 2 + (p - 2) = p by omega]
      rw [hpp, hp2]; ring
    · obtain ⟨c, hc⟩ := hp.dvd_choose_self hi0 hi
      have hge1 : 1 ≤ p - i := by omega
      rw [show p - i = 1 + (p - i - 1) by omega, pow_add, pow_one, hc, Nat.cast_mul]
      calc y ^ i * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ (p - i - 1) *
            (k : ZMod (p ^ 2)) ^ (1 + (p - i - 1))) * ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)))
          = (p : ZMod (p ^ 2)) ^ 2 * (y ^ i * (p : ZMod (p ^ 2)) ^ (p - i - 1) *
            (k : ZMod (p ^ 2)) ^ (1 + (p - i - 1)) * (c : ZMod (p ^ 2))) := by ring
        _ = 0 := by rw [hp2, zero_mul]
  rw [hzero, add_zero]
  simp

private lemma exists_primitive_root_and_zeta3 {p r : ℕ} (hp : p.Prime) (hr : p = 6 * r + 1) :
    ∃ (g : (ZMod p)ˣ) (ζ₃ : ZMod (p ^ 2)),
      (∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u) ∧
      ζ₃ = (((g : ZMod p).val : ZMod (p ^ 2)) ^ (2 * r * p)) ∧
      ζ₃ ^ 2 + ζ₃ + 1 = 0 ∧
      ζ₃ ^ 3 = 1 ∧
      (∀ u : (ZMod p)ˣ, ∃ k < p - 1, g ^ k = u) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hr_pos : 1 ≤ r := by have := hp.two_le; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgen_nat : ∀ u : (ZMod p)ˣ, ∃ k < p - 1, g ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := hg u
    let k := (z % ((p - 1 : ℕ) : ℤ)).toNat
    have hpos : (0 : ℤ) < (p - 1 : ℕ) := by have := hp.two_le; omega
    have hmod_nn : 0 ≤ z % ((p - 1 : ℕ) : ℤ) := Int.emod_nonneg z hpos.ne'
    have hmod_lt : z % ((p - 1 : ℕ) : ℤ) < (p - 1 : ℕ) := Int.emod_lt_of_pos z hpos
    have hk_lt : k < p - 1 := by omega
    have hzk : (k : ℤ) = z % ((p - 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hmod_nn
    refine ⟨k, hk_lt, ?_⟩
    rw [← hz, ← zpow_natCast, hzk]
    have hdiv : z = ((p - 1 : ℕ) : ℤ) * (z / ((p - 1 : ℕ) : ℤ)) + z % ((p - 1 : ℕ) : ℤ) :=
      (Int.mul_ediv_add_emod z _).symm
    have hstep : g ^ z = g ^ (((p - 1 : ℕ) : ℤ) * (z / ((p - 1 : ℕ) : ℤ)) + z % ((p - 1 : ℕ) : ℤ)) :=
      congrArg (g ^ ·) hdiv
    change g ^ (z % ((p - 1 : ℕ) : ℤ)) = g ^ z
    rw [hstep, zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, one_mul]
  let g0 : ℕ := (g : ZMod p).val
  have hg0_nd : ¬ p ∣ g0 := by
    intro hd
    have h0 : (g0 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff g0 p).mpr hd
    rw [ZMod.natCast_zmod_val] at h0
    exact g.ne_zero h0
  let ζ₃ : ZMod (p ^ 2) := (g0 : ZMod (p ^ 2)) ^ (2 * r * p)
  have hζ3 : ζ₃ ^ 3 = 1 := by
    dsimp only [ζ₃]
    have hexp : 2 * r * p * 3 = p * (p - 1) := by
      have : p - 1 = 6 * r := by omega
      rw [this]; ring
    rw [← pow_mul, hexp, pow_mul]
    exact teichmuller_pow_p_sub_one hp hg0_nd
  have hζ_ne1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (ζ₃ - 1) ≠ 0 := by
    intro h0
    have h1 : ((g : ZMod p) ^ (2 * r)) = 1 := by
      have hc : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ζ₃ = 1 := by
        rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
      dsimp only [ζ₃] at hc
      rw [map_pow, map_natCast, ZMod.natCast_zmod_val, mul_comm (2 * r) p, pow_mul,
        ZMod.pow_card] at hc
      exact hc
    have h2 : g ^ (2 * r) = 1 := Units.ext (by simpa using h1)
    have h3 : orderOf g ∣ 2 * r := orderOf_dvd_of_pow_eq_one h2
    rw [hord] at h3
    have hle := Nat.le_of_dvd (by omega : 0 < 2 * r) h3
    omega
  have hunit : IsUnit (ζ₃ - 1) := by
    have hnd : ¬ p ∣ (ζ₃ - 1).val := by
      intro hd
      apply hζ_ne1
      have hcast : ((ζ₃ - 1).val : ZMod p) =
          ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (ζ₃ - 1) := by
        have := map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) (ζ₃ - 1).val
        simpa [ZMod.natCast_zmod_val] using this.symm
      rw [← hcast]
      exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have := isUnit_of_not_dvd_zmod_sq hp hnd
    simpa [ZMod.natCast_zmod_val] using this
  have hquad : ζ₃ ^ 2 + ζ₃ + 1 = 0 := by
    apply hunit.mul_left_cancel
    rw [mul_zero]
    calc (ζ₃ - 1) * (ζ₃ ^ 2 + ζ₃ + 1) = ζ₃ ^ 3 - 1 := by ring
      _ = 0 := by rw [hζ3, sub_self]
  exact ⟨g, ζ₃, fun u => let ⟨k, _, hk⟩ := hgen_nat u; ⟨k, hk⟩, rfl, hquad, hζ3, hgen_nat⟩

private lemma jacobi_teichmuller_sq {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : p = 6 * r + 1)
    {x y : ℤ} (hxy : (p : ℤ) = x ^ 2 + 3 * y ^ 2) :
    (∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ (3 * r * p)) *
      (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p))) ^ 2 =
    ((4 * x ^ 2 - 2 * (p : ℤ) : ℤ) : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, ζ₃, _, hζ_def, hζ_quad, _, hgen⟩ := exists_primitive_root_and_zeta3 hp hr
  have hord : orderOf g = 6 * r := by
    have hcyc : ∀ u : (ZMod p)ˣ, u ∈ Subgroup.zpowers g := fun u => by
      obtain ⟨k, _, hk⟩ := hgen u
      exact ⟨(k : ℤ), by simpa using hk⟩
    rw [orderOf_eq_card_of_forall_mem_zpowers hcyc, Nat.card_eq_fintype_card, ZMod.card_units]; omega
  -- Define multiplicative characters χ₂, χ₃ : ZMod p → Eis via discrete log
  let dlog (u : (ZMod p)ˣ) : ℕ := Classical.choose (hgen u)
  have hdlog_spec (u : (ZMod p)ˣ) : g ^ (dlog u) = u := (Classical.choose_spec (hgen u)).2
  let χ₂ (t : ZMod p) : Eis :=
    if h : t = 0 then 0 else (-1 : Eis) ^ (dlog (Units.mk0 t h))
  let χ₃ (t : ZMod p) : Eis :=
    if h : t = 0 then 0 else Eis.omega ^ (dlog (Units.mk0 t h))
  have hχ₂_mul (a b : ZMod p) : χ₂ (a * b) = χ₂ a * χ₂ b := by
    by_cases ha : a = 0
    · simp [χ₂, ha]
    · by_cases hb : b = 0
      · simp [χ₂, hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [χ₂, dif_neg ha, dif_neg hb, dif_neg hab]
        set ka := dlog (Units.mk0 a ha)
        set kb := dlog (Units.mk0 b hb)
        set kab := dlog (Units.mk0 (a * b) hab)
        have hpow : g ^ kab = g ^ (ka + kb) := by
          rw [pow_add, hdlog_spec, hdlog_spec, hdlog_spec]
          ext; simp
        have hdvd : 6 * r ∣ Int.natAbs ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) := by
          rw [← hord]
          have h1 : g ^ ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) = 1 := by
            rw [zpow_sub, zpow_natCast, zpow_natCast, hpow, mul_inv_cancel]
          exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr h1)
        have h2dvd : 2 ∣ Int.natAbs ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) :=
          dvd_trans ⟨3 * r, by ring⟩ hdvd
        have hpar : kab % 2 = (ka + kb) % 2 := by omega
        rw [← pow_add, ← Nat.div_add_mod kab 2, ← Nat.div_add_mod (ka + kb) 2, hpar]
        simp [pow_add, pow_mul]
  have hχ₃_mul (a b : ZMod p) : χ₃ (a * b) = χ₃ a * χ₃ b := by
    by_cases ha : a = 0
    · simp [χ₃, ha]
    · by_cases hb : b = 0
      · simp [χ₃, hb]
      · have hab : a * b ≠ 0 := mul_ne_zero ha hb
        simp only [χ₃, dif_neg ha, dif_neg hb, dif_neg hab]
        set ka := dlog (Units.mk0 a ha)
        set kb := dlog (Units.mk0 b hb)
        set kab := dlog (Units.mk0 (a * b) hab)
        have hpow : g ^ kab = g ^ (ka + kb) := by
          rw [pow_add, hdlog_spec, hdlog_spec, hdlog_spec]
          ext; simp
        have hdvd : 6 * r ∣ Int.natAbs ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) := by
          rw [← hord]
          have h1 : g ^ ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) = 1 := by
            rw [zpow_sub, zpow_natCast, zpow_natCast, hpow, mul_inv_cancel]
          exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr h1)
        have h3dvd : 3 ∣ Int.natAbs ((kab : ℤ) - ((ka + kb : ℕ) : ℤ)) :=
          dvd_trans ⟨2 * r, by ring⟩ hdvd
        have hmod3 : kab % 3 = (ka + kb) % 3 := by omega
        rw [← pow_add, ← Nat.div_add_mod kab 3, ← Nat.div_add_mod (ka + kb) 3, hmod3]
        simp [pow_add, pow_mul, Eis.omega_cube]
  have hχ₂_one : χ₂ 1 = 1 := by
    have h := hχ₂_mul 1 1
    rw [one_mul] at h
    have hne : χ₂ 1 = 1 ∨ χ₂ 1 = -1 := by
      simp only [χ₂, dif_neg one_ne_zero]
      rcases Nat.even_or_odd (dlog (Units.mk0 1 one_ne_zero)) with ⟨k, hk⟩ | ⟨k, hk⟩
      · left; rw [hk, ← two_mul, pow_mul]; norm_num
      · right; rw [hk, pow_add, pow_mul]; norm_num
    rcases hne with h1 | h1
    · exact h1
    · rw [h1] at h; exfalso
      have hre := congrArg Eis.re h
      have hL : ((-1 : Eis) * (-1 : Eis)).re = 1 := rfl
      have hR : (-1 : Eis).re = -1 := rfl
      rw [hL, hR] at hre; omega
  have hχ₃_one : χ₃ 1 = 1 := by
    have h := hχ₃_mul 1 1
    rw [one_mul] at h
    have h3 : (χ₃ 1) ^ 3 = 1 := by
      simp only [χ₃, dif_neg one_ne_zero]
      rw [← pow_mul, mul_comm, pow_mul, Eis.omega_cube, one_pow]
    calc χ₃ 1 = χ₃ 1 * 1 := (mul_one _).symm
      _ = χ₃ 1 * (χ₃ 1) ^ 3 := by rw [h3]
      _ = (χ₃ 1 * χ₃ 1) * (χ₃ 1) ^ 2 := by ring
      _ = χ₃ 1 * (χ₃ 1) ^ 2 := by rw [← h]
      _ = (χ₃ 1) ^ 3 := by ring
      _ = 1 := h3
  have hχ₂_g : χ₂ (g : ZMod p) = -1 := by
    simp only [χ₂, dif_neg g.ne_zero]
    set k := dlog (Units.mk0 (g : ZMod p) g.ne_zero)
    have h1 : g ^ k = g ^ 1 := by
      have hspec := hdlog_spec (Units.mk0 (g : ZMod p) g.ne_zero)
      rw [pow_one]
      exact hspec.trans (Units.ext rfl)
    have hdvd : 6 * r ∣ Int.natAbs ((k : ℤ) - 1) := by
      rw [← hord]
      have h2 : g ^ ((k : ℤ) - 1) = 1 := by rw [zpow_sub, zpow_natCast, zpow_one, h1, pow_one, mul_inv_cancel]
      exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr h2)
    have h2dvd : 2 ∣ Int.natAbs ((k : ℤ) - 1) := dvd_trans ⟨3 * r, by ring⟩ hdvd
    have hodd : k % 2 = 1 := by omega
    rw [← Nat.div_add_mod k 2, hodd, pow_add, pow_mul]; norm_num
  have hχ₃_g : χ₃ (g : ZMod p) = Eis.omega := by
    simp only [χ₃, dif_neg g.ne_zero]
    set k := dlog (Units.mk0 (g : ZMod p) g.ne_zero)
    have h1 : g ^ k = g ^ 1 := by
      have hspec := hdlog_spec (Units.mk0 (g : ZMod p) g.ne_zero)
      rw [pow_one]
      exact hspec.trans (Units.ext rfl)
    have hdvd : 6 * r ∣ Int.natAbs ((k : ℤ) - 1) := by
      rw [← hord]
      have h2 : g ^ ((k : ℤ) - 1) = 1 := by rw [zpow_sub, zpow_natCast, zpow_one, h1, pow_one, mul_inv_cancel]
      exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr h2)
    have h3dvd : 3 ∣ Int.natAbs ((k : ℤ) - 1) := dvd_trans ⟨2 * r, by ring⟩ hdvd
    have hmod3 : k % 3 = 1 := by omega
    rw [← Nat.div_add_mod k 3, hmod3, pow_add, pow_mul, Eis.omega_cube]; simp
  have hχ₂_conj (t : ZMod p) : Eis.conj (χ₂ t) = χ₂ t := by
    by_cases ht : t = 0
    · simp [χ₂, ht, Eis.conj_zero]
    · simp only [χ₂, dif_neg ht]
      rcases Nat.even_or_odd (dlog (Units.mk0 t ht)) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; simp [Eis.conj_one]
      · rw [hk, pow_add, pow_mul]; simp [Eis.conj_neg, Eis.conj_one]
  have hχ₃_conj (t : ZMod p) : Eis.conj (χ₃ t) = (χ₃ t) ^ 2 := by
    by_cases ht : t = 0
    · simp [χ₃, ht, Eis.conj_zero]
    · simp only [χ₃, dif_neg ht]
      induction (dlog (Units.mk0 t ht)) with
      | zero => simp [Eis.conj_one]
      | succ k ih => rw [pow_succ, Eis.conj_mul, ih, Eis.conj_omega]; ring
  have hχ₂_inv (t : ZMod p) (ht : t ≠ 0) : χ₂ t⁻¹ = χ₂ t := by
    have h := hχ₂_mul t t⁻¹
    rw [mul_inv_cancel₀ ht, hχ₂_one] at h
    have hsq : (χ₂ t) ^ 2 = 1 := by
      simp only [χ₂, dif_neg ht]
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    calc χ₂ t⁻¹ = 1 * χ₂ t⁻¹ := (one_mul _).symm
      _ = (χ₂ t) ^ 2 * χ₂ t⁻¹ := by rw [hsq]
      _ = χ₂ t * (χ₂ t * χ₂ t⁻¹) := by ring
      _ = χ₂ t := by rw [← h, mul_one]
  have hχ₃_inv (t : ZMod p) (ht : t ≠ 0) : χ₃ t⁻¹ = (χ₃ t) ^ 2 := by
    have h := hχ₃_mul t t⁻¹
    rw [mul_inv_cancel₀ ht, hχ₃_one] at h
    have hcube : (χ₃ t) ^ 3 = 1 := by
      simp only [χ₃, dif_neg ht]
      rw [← pow_mul, mul_comm _ 3, pow_mul, Eis.omega_cube, one_pow]
    calc χ₃ t⁻¹ = 1 * χ₃ t⁻¹ := (one_mul _).symm
      _ = (χ₃ t) ^ 3 * χ₃ t⁻¹ := by rw [hcube]
      _ = (χ₃ t) ^ 2 * (χ₃ t * χ₃ t⁻¹) := by ring
      _ = (χ₃ t) ^ 2 := by rw [← h, mul_one]
  -- Character orthogonality sums
  have hsum_char : ∀ (χ : ZMod p → Eis),
      (∀ a b, χ (a * b) = χ a * χ b) → (χ 0 = 0) →
      (∃ c : ZMod p, c ≠ 0 ∧ ∀ z : Eis, (χ c - 1) * z = 0 → z = 0) →
      ∑ t : ZMod p, χ t = 0 := by
    intro χ hmul h0 ⟨c, hc0, hcan⟩
    apply hcan
    have hshift : χ c * ∑ t : ZMod p, χ t = ∑ t : ZMod p, χ t := by
      rw [mul_sum]
      calc ∑ t : ZMod p, χ c * χ t = ∑ t : ZMod p, χ (c * t) :=
            sum_congr rfl fun t _ => (hmul c t).symm
        _ = ∑ t : ZMod p, χ t :=
            Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ fun _ => rfl
    linear_combination hshift
  have hcan_norm : ∀ a : Eis, a.re ^ 2 - a.re * a.im + a.im ^ 2 ≠ 0 →
      ∀ z : Eis, a * z = 0 → z = 0 := by
    intro a ha z hz
    have hnz : ((a.re ^ 2 - a.re * a.im + a.im ^ 2 : ℤ) : Eis) * z = 0 := by
      rw [← Eis.mul_conj_eq, mul_comm a, mul_assoc, hz, mul_zero]
    rw [Eis.intCast_eq] at hnz
    have h1 := congrArg Eis.re hnz
    have h2 := congrArg Eis.im hnz
    have hre : (⟨a.re ^ 2 - a.re * a.im + a.im ^ 2, 0⟩ * z).re =
        (a.re ^ 2 - a.re * a.im + a.im ^ 2) * z.re := by
      change (a.re ^ 2 - a.re * a.im + a.im ^ 2) * z.re - 0 * z.im = _; ring
    have him : (⟨a.re ^ 2 - a.re * a.im + a.im ^ 2, 0⟩ * z).im =
        (a.re ^ 2 - a.re * a.im + a.im ^ 2) * z.im := by
      change (a.re ^ 2 - a.re * a.im + a.im ^ 2) * z.im + 0 * z.re - 0 * z.im = _; ring
    have hzre : (0 : Eis).re = 0 := rfl
    have hzim : (0 : Eis).im = 0 := rfl
    rw [hre, hzre] at h1
    rw [him, hzim] at h2
    exact (Eis.eq_iff z 0).mpr ⟨(mul_eq_zero.mp h1).resolve_left ha, (mul_eq_zero.mp h2).resolve_left ha⟩
  have hcan_neg2 : ∀ z : Eis, ((-1 : Eis) - 1) * z = 0 → z = 0 :=
    hcan_norm ((-1 : Eis) - 1) (by decide)
  have hcan_om2 : ∀ z : Eis, (Eis.omega ^ 2 - 1) * z = 0 → z = 0 :=
    hcan_norm (Eis.omega ^ 2 - 1) (by decide)
  have hcan_neg_om2 : ∀ z : Eis, ((-1 : Eis) * Eis.omega ^ 2 - 1) * z = 0 → z = 0 :=
    hcan_norm ((-1 : Eis) * Eis.omega ^ 2 - 1) (by decide)
  have hsum_χ₂ : ∑ t : ZMod p, χ₂ t = 0 :=
    hsum_char χ₂ hχ₂_mul (by simp [χ₂]) ⟨(g : ZMod p), g.ne_zero, by rw [hχ₂_g]; exact hcan_neg2⟩
  have hsum_χ₃sq : ∑ t : ZMod p, (χ₃ t) ^ 2 = 0 :=
    hsum_char (fun t => (χ₃ t) ^ 2) (fun a b => by rw [hχ₃_mul]; ring) (by simp [χ₃])
      ⟨(g : ZMod p), g.ne_zero, by rw [hχ₃_g]; exact hcan_om2⟩
  have hsum_prod : ∑ t : ZMod p, χ₂ t * (χ₃ t) ^ 2 = 0 :=
    hsum_char (fun t => χ₂ t * (χ₃ t) ^ 2)
      (fun a b => by rw [hχ₂_mul, hχ₃_mul]; ring) (by simp [χ₂, χ₃])
      ⟨(g : ZMod p), g.ne_zero, by rw [hχ₂_g, hχ₃_g]; exact hcan_neg_om2⟩
  -- Define J and compute J * conj(J) = p
  let J : Eis := ∑ t : ZMod p, χ₂ t * (χ₃ (1 - t)) ^ 2
  let S01 : Finset (ZMod p) := Finset.univ.filter fun t => t ≠ 0 ∧ t ≠ 1
  have hJ_filt : J = ∑ t ∈ S01, χ₂ t * (χ₃ (1 - t)) ^ 2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro t _ ht
    simp only [S01, mem_filter, mem_univ, true_and, not_and_or, not_not] at ht
    rcases ht with rfl | rfl
    · simp [χ₂]
    · simp [χ₃]
  have hJ_conj : Eis.conj J = ∑ t ∈ S01, χ₂ t * χ₃ (1 - t) := by
    rw [hJ_filt, Eis.conj_sum]
    apply sum_congr rfl
    intro t _
    rw [Eis.conj_mul, hχ₂_conj, sq, Eis.conj_mul, hχ₃_conj]
    have hcube : (χ₃ (1 - t)) ^ 4 = χ₃ (1 - t) := by
      by_cases h1 : 1 - t = 0
      · simp [χ₃, h1]
      · simp only [χ₃, dif_neg h1]
        have : (Eis.omega ^ dlog (Units.mk0 (1 - t) h1)) ^ 3 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, Eis.omega_cube, one_pow]
        calc (Eis.omega ^ dlog (Units.mk0 (1 - t) h1)) ^ 4
            = (Eis.omega ^ dlog (Units.mk0 (1 - t) h1)) ^ 3 *
              (Eis.omega ^ dlog (Units.mk0 (1 - t) h1)) := by ring
          _ = _ := by rw [this, one_mul]
    calc χ₂ t * ((χ₃ (1 - t)) ^ 2 * (χ₃ (1 - t)) ^ 2)
        = χ₂ t * (χ₃ (1 - t)) ^ 4 := by ring
      _ = χ₂ t * χ₃ (1 - t) := by rw [hcube]
  have hJ_norm : J * Eis.conj J = (p : Eis) := by
    rw [hJ_conj, hJ_filt, sum_mul_sum]
    have hdiag_split :
        ∑ a ∈ S01, ∑ b ∈ S01, (χ₂ a * (χ₃ (1 - a)) ^ 2) * (χ₂ b * χ₃ (1 - b)) =
        (∑ a ∈ S01, (χ₂ a * (χ₃ (1 - a)) ^ 2) * (χ₂ a * χ₃ (1 - a))) +
        ∑ p' ∈ (S01 ×ˢ S01).filter (fun q => q.1 ≠ q.2),
          (χ₂ p'.1 * (χ₃ (1 - p'.1)) ^ 2) * (χ₂ p'.2 * χ₃ (1 - p'.2)) := by
      rw [← sum_product', ← sum_filter_add_sum_filter_not (S01 ×ˢ S01) (fun q => q.1 = q.2)]
      congr 1
      refine sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
      · intro q hq; exact (mem_product.mp (mem_filter.mp hq).1).1
      · intro q1 hq1 q2 hq2 h
        have e1 := (mem_filter.mp hq1).2; have e2 := (mem_filter.mp hq2).2
        ext; exact h; exact e1.symm.trans (h.trans e2)
      · intro a ha; exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
      · intro q hq; rw [(mem_filter.mp hq).2]
    rw [hdiag_split]
    have hdiag : ∑ a ∈ S01, (χ₂ a * (χ₃ (1 - a)) ^ 2) * (χ₂ a * χ₃ (1 - a)) = ((p - 2 : ℕ) : Eis) := by
      have h1 : ∀ a ∈ S01, (χ₂ a * (χ₃ (1 - a)) ^ 2) * (χ₂ a * χ₃ (1 - a)) = 1 := by
        intro a ha
        have ⟨ha0, ha1⟩ := (mem_filter.mp ha).2
        have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        have hsq : (χ₂ a) ^ 2 = 1 := by
          simp only [χ₂, dif_neg ha0]
          rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
        have hcube : (χ₃ (1 - a)) ^ 3 = 1 := by
          simp only [χ₃, dif_neg h1a]
          rw [← pow_mul, mul_comm _ 3, pow_mul, Eis.omega_cube, one_pow]
        calc (χ₂ a * (χ₃ (1 - a)) ^ 2) * (χ₂ a * χ₃ (1 - a))
            = (χ₂ a) ^ 2 * (χ₃ (1 - a)) ^ 3 := by ring
          _ = 1 := by rw [hsq, hcube, one_mul]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
      have hcard : S01.card = p - 2 := by
        have hsub : S01 = (Finset.univ.erase (0 : ZMod p)).erase 1 := by
          ext t; simp [S01, and_comm]
        rw [hsub, card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
        omega
      rw [hcard]
    have hoff :
        ∑ q ∈ (S01 ×ˢ S01).filter (fun q => q.1 ≠ q.2),
          (χ₂ q.1 * (χ₃ (1 - q.1)) ^ 2) * (χ₂ q.2 * χ₃ (1 - q.2)) =
        ∑ uv ∈ (S01 ×ˢ S01).filter (fun q => q.1 ≠ q.2), χ₂ uv.1 * (χ₃ uv.2) ^ 2 := by
      refine sum_bij (fun q _ => (q.1 * q.2⁻¹, (1 - q.1) * (1 - q.2)⁻¹)) ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hmem, hne⟩ := mem_filter.mp hq
        obtain ⟨h1, h2⟩ := mem_product.mp hmem
        have ⟨ha0, ha1⟩ := (mem_filter.mp h1).2
        have ⟨hb0, hb1⟩ := (mem_filter.mp h2).2
        have h1a : 1 - q.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
        have h1b : 1 - q.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
          mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩, ?_⟩
        · exact mul_ne_zero ha0 (inv_ne_zero hb0)
        · intro heq; apply hne; exact (mul_inv_eq_one₀ hb0).mp heq
        · exact mul_ne_zero h1a (inv_ne_zero h1b)
        · intro heq; apply hne
          have := (mul_inv_eq_one₀ h1b).mp heq
          linear_combination -this
        · intro heq
          have hcross : q.1 * (1 - q.2) = (1 - q.1) * q.2 := by
            have := congrArg (· * (q.2 * (1 - q.2))) heq
            dsimp only at this
            field_simp [hb0, h1b] at this
            linear_combination this
          exact hne (by linear_combination hcross)
      · intro q1 hq1 q2 hq2 heq
        obtain ⟨hmem1, hne1⟩ := mem_filter.mp hq1
        obtain ⟨hmem2, hne2⟩ := mem_filter.mp hq2
        have ⟨ha1_0, ha1_1⟩ := (mem_filter.mp (mem_product.mp hmem1).1).2
        have ⟨hb1_0, hb1_1⟩ := (mem_filter.mp (mem_product.mp hmem1).2).2
        have ⟨ha2_0, ha2_1⟩ := (mem_filter.mp (mem_product.mp hmem2).1).2
        have ⟨hb2_0, hb2_1⟩ := (mem_filter.mp (mem_product.mp hmem2).2).2
        have h1b1 : 1 - q1.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1_1)
        have h1b2 : 1 - q2.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb2_1)
        have he1 := congrArg Prod.fst heq
        have he2 := congrArg Prod.snd heq
        dsimp only at he1 he2
        have hu1 : q1.1 * q2.2 = q2.1 * q1.2 := by
          have := congrArg (· * (q1.2 * q2.2)) he1
          field_simp [hb1_0, hb2_0] at this; linear_combination this
        have hv1 : (1 - q1.1) * (1 - q2.2) = (1 - q2.1) * (1 - q1.2) := by
          have := congrArg (· * ((1 - q1.2) * (1 - q2.2))) he2
          field_simp [h1b1, h1b2] at this; linear_combination this
        have hsub : (q1.1 - q1.2) * (q2.2 - q1.2) = 0 := by
          have hlin : (q1.1 - q2.1) + (q2.2 - q1.2) = q1.1 * q2.2 - q2.1 * q1.2 := by
            linear_combination -hv1
          have hlin2 : q1.1 - q2.1 = q1.2 - q2.2 := by linear_combination hlin + hu1
          linear_combination hu1 - q1.2 * hlin2
        have hq2_eq : q1.2 = q2.2 := by
          have := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
          linear_combination -this
        have hq1_eq : q1.1 = q2.1 := by
          rw [hq2_eq] at hu1
          exact mul_right_cancel₀ hb2_0 hu1
        exact Prod.ext hq1_eq hq2_eq
      · intro uv huv
        obtain ⟨hmem, hne⟩ := mem_filter.mp huv
        have ⟨hu0, hu1⟩ := (mem_filter.mp (mem_product.mp hmem).1).2
        have ⟨hv0, hv1⟩ := (mem_filter.mp (mem_product.mp hmem).2).2
        have huv_ne : uv.1 - uv.2 ≠ 0 := sub_ne_zero.mpr hne
        let b : ZMod p := (1 - uv.2) * (uv.1 - uv.2)⁻¹
        let a : ZMod p := uv.1 * b
        have hb0 : b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hv1)) (inv_ne_zero huv_ne)
        have hb1 : b ≠ 1 := by
          intro h1
          have := congrArg (· * (uv.1 - uv.2)) h1
          dsimp only [b] at this
          rw [mul_assoc, inv_mul_cancel₀ huv_ne, mul_one, one_mul] at this
          exact hu1 (by linear_combination -this)
        have ha0 : a ≠ 0 := mul_ne_zero hu0 hb0
        have ha1 : a ≠ 1 := by
          intro h1
          have := congrArg (· * (uv.1 - uv.2)) h1
          dsimp only [a, b] at this
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ huv_ne, mul_one, one_mul] at this
          have : uv.2 * (1 - uv.1) = 0 := by linear_combination this
          exact sub_ne_zero.mpr (Ne.symm hu1) ((mul_eq_zero.mp this).resolve_left hv0)
        have hab : a ≠ b := by
          intro h1
          have : (uv.1 - 1) * b = 0 := by dsimp only [a] at h1; linear_combination h1
          exact (sub_ne_zero.mpr hu1) ((mul_eq_zero.mp this).resolve_right hb0)
        refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha0, ha1⟩,
          mem_filter.mpr ⟨mem_univ _, hb0, hb1⟩⟩, hab⟩, ?_⟩
        ext
        · dsimp only [a]; field_simp [hb0]
        · have h1b : 1 - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
          have h1a : 1 - a = uv.2 * (1 - b) := by
            dsimp only [a, b]; field_simp [huv_ne]; ring
          dsimp only; rw [h1a]; field_simp [h1b]
      · intro q hq
        obtain ⟨hmem, _⟩ := mem_filter.mp hq
        have ⟨_, _⟩ := (mem_filter.mp (mem_product.mp hmem).1).2
        have ⟨hb0, hb1⟩ := (mem_filter.mp (mem_product.mp hmem).2).2
        have h1b : 1 - q.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
        rw [hχ₂_mul, hχ₂_inv q.2 hb0, hχ₃_mul, hχ₃_inv (1 - q.2) h1b]
        have h4 : ((χ₃ (1 - q.2)) ^ 2) ^ 2 = χ₃ (1 - q.2) := by
          simp only [χ₃, dif_neg h1b]
          have hcube : (Eis.omega ^ dlog (Units.mk0 (1 - q.2) h1b)) ^ 3 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, Eis.omega_cube, one_pow]
          calc ((Eis.omega ^ dlog (Units.mk0 (1 - q.2) h1b)) ^ 2) ^ 2
              = (Eis.omega ^ dlog (Units.mk0 (1 - q.2) h1b)) ^ 3 *
                (Eis.omega ^ dlog (Units.mk0 (1 - q.2) h1b)) := by ring
            _ = _ := by rw [hcube, one_mul]
        rw [mul_pow, h4]; ring
    have hoff_val : ∑ uv ∈ (S01 ×ˢ S01).filter (fun q => q.1 ≠ q.2), χ₂ uv.1 * (χ₃ uv.2) ^ 2 = 2 := by
      have hsplit : ∑ uv ∈ S01 ×ˢ S01, χ₂ uv.1 * (χ₃ uv.2) ^ 2 =
          (∑ u ∈ S01, χ₂ u * (χ₃ u) ^ 2) +
          ∑ uv ∈ (S01 ×ˢ S01).filter (fun q => q.1 ≠ q.2), χ₂ uv.1 * (χ₃ uv.2) ^ 2 := by
        rw [← sum_filter_add_sum_filter_not (S01 ×ˢ S01) (fun q => q.1 = q.2)]
        congr 1
        refine sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
        · intro q hq; exact (mem_product.mp (mem_filter.mp hq).1).1
        · intro q1 hq1 q2 hq2 h
          have e1 := (mem_filter.mp hq1).2; have e2 := (mem_filter.mp hq2).2
          ext; exact h; exact e1.symm.trans (h.trans e2)
        · intro a ha; exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
        · intro q hq; rw [(mem_filter.mp hq).2]
      have hS01_eq (f : ZMod p → Eis) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hsum : ∑ t : ZMod p, f t = 0) :
          ∑ t ∈ S01, f t = -1 := by
        have hsub : Finset.univ = insert (0 : ZMod p) (insert 1 S01) := by
          ext t; simp [S01]; tauto
        rw [hsub, sum_insert (by simp [S01]), sum_insert (by simp [S01]), hf0, hf1, zero_add] at hsum
        linear_combination hsum
      have hs1 : ∑ u ∈ S01, χ₂ u = -1 := hS01_eq χ₂ (by simp [χ₂]) hχ₂_one hsum_χ₂
      have hs2 : ∑ v ∈ S01, (χ₃ v) ^ 2 = -1 :=
        hS01_eq (fun v => (χ₃ v) ^ 2) (by simp [χ₃]) (by rw [hχ₃_one, one_pow]) hsum_χ₃sq
      have hs3 : ∑ u ∈ S01, χ₂ u * (χ₃ u) ^ 2 = -1 :=
        hS01_eq (fun u => χ₂ u * (χ₃ u) ^ 2) (by simp [χ₂])
          (by rw [hχ₂_one, hχ₃_one]; ring) hsum_prod
      rw [sum_product] at hsplit
      dsimp only at hsplit
      rw [← sum_mul_sum, hs1, hs2, hs3] at hsplit
      linear_combination -hsplit
    rw [hdiag, hoff, hoff_val]
    have hadd : (p - 2) + 2 = p := by omega
    have h2e : (2 : Eis) = ((2 : ℕ) : Eis) := rfl
    rw [h2e, ← Nat.cast_add, hadd]
  -- Show 2 ∣ J.im so J = x' + y' √(-3)
  have hJ_im_even : 2 ∣ J.im := by
    have him : J.im = ∑ t ∈ S01, (χ₂ t * (χ₃ (1 - t)) ^ 2).im := by
      rw [hJ_filt]
      induction S01 using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        change (Eis.add _ _).im = _
        simp [Eis.add, ih]
    have hmod2 : ∀ t ∈ S01, (χ₂ t * (χ₃ (1 - t)) ^ 2).im ≡ ((χ₃ (1 - t)) ^ 2).im [ZMOD 2] := by
      intro t ht
      have ⟨ht0, _⟩ := (mem_filter.mp ht).2
      have hpm : χ₂ t = 1 ∨ χ₂ t = -1 := by
        simp only [χ₂, dif_neg ht0]
        rcases Nat.even_or_odd (dlog (Units.mk0 t ht0)) with ⟨k, hk⟩ | ⟨k, hk⟩
        · left; rw [hk, ← two_mul, pow_mul]; norm_num
        · right; rw [hk, pow_add, pow_mul]; norm_num
      rcases hpm with h1 | h1
      · rw [h1, one_mul]
      · rw [h1, neg_one_mul]
        change -((χ₃ (1 - t)) ^ 2).im ≡ ((χ₃ (1 - t)) ^ 2).im [ZMOD 2]
        rw [Int.modEq_iff_dvd]
        exact ⟨((χ₃ (1 - t)) ^ 2).im, by ring⟩
    have hsum_im : ∑ t ∈ S01, ((χ₃ (1 - t)) ^ 2).im = 0 := by
      have hsum_s : ∑ t ∈ S01, (χ₃ (1 - t)) ^ 2 = -1 := by
        have hbij : ∑ t ∈ S01, (χ₃ (1 - t)) ^ 2 = ∑ u ∈ S01, (χ₃ u) ^ 2 := by
          refine sum_bij (fun t _ => 1 - t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [S01, mem_filter, mem_univ, true_and] at ht ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm ht.2), fun h => ht.1 (by linear_combination -h)⟩
          · intro a _ b _ h; linear_combination -h
          · intro u hu; simp only [S01, mem_filter, mem_univ, true_and] at hu
            exact ⟨1 - u, mem_filter.mpr ⟨mem_univ _, sub_ne_zero.mpr (Ne.symm hu.2),
              fun h => hu.1 (by linear_combination -h)⟩, by ring⟩
          · intro _ _; rfl
        rw [hbij]
        have hsub : Finset.univ = insert (0 : ZMod p) (insert 1 S01) := by
          ext t; simp [S01]; tauto
        have h := hsum_χ₃sq
        rw [hsub, sum_insert (by simp [S01]), sum_insert (by simp [S01]),
          show (χ₃ 0) ^ 2 = 0 by simp [χ₃], hχ₃_one, one_pow, zero_add] at h
        linear_combination h
      have h1 : (∑ t ∈ S01, (χ₃ (1 - t)) ^ 2).im = ∑ t ∈ S01, ((χ₃ (1 - t)) ^ 2).im := by
        induction S01 using Finset.induction_on with
        | empty => rfl
        | @insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha]
          change (Eis.add _ _).im = _
          simp [Eis.add, ih]
      rw [← h1, hsum_s]; rfl
    have hcong : J.im ≡ 0 [ZMOD 2] := by
      rw [him, ← hsum_im]
      exact Int.ModEq.sum fun t ht => hmod2 t ht
    simpa [Int.modEq_zero_iff_dvd] using hcong
  obtain ⟨y', hy'⟩ := hJ_im_even
  let x' : ℤ := J.re - y'
  have hx'y' : (p : ℤ) = x' ^ 2 + 3 * y' ^ 2 := by
    have h1 := congrArg Eis.re hJ_norm
    rw [Eis.mul_conj_eq, Eis.intCast_eq, Eis.natCast_eq] at h1
    dsimp only at h1
    rw [hy'] at h1
    dsimp only [x']
    linarith
  have hxsq : x' ^ 2 = x ^ 2 := unique_x_sq_of_eq_x_sq_add_three_y_sq hp hp3 hxy hx'y'
  have hJ_sum : J + Eis.conj J = ((2 * x' : ℤ) : Eis) := by
    rw [Eis.add_conj_eq, hy']
    congr 1; dsimp only [x']; ring
  have hJ_sq_sum : J ^ 2 + (Eis.conj J) ^ 2 = ((4 * x ^ 2 - 2 * (p : ℤ) : ℤ) : Eis) := by
    have h1 : J ^ 2 + (Eis.conj J) ^ 2 = (J + Eis.conj J) ^ 2 - 2 * (J * Eis.conj J) := by ring
    rw [h1, hJ_sum, hJ_norm]
    have h2 : ((2 * x' : ℤ) : Eis) ^ 2 - 2 * (p : Eis) = ((4 * x' ^ 2 - 2 * (p : ℤ) : ℤ) : Eis) := by
      push_cast; ring
    rw [h2, hxsq]
  -- Map Eis → ZMod (p ^ 2) via ζ₃
  let psi : Eis →+* ZMod (p ^ 2) := Eis.toRingHom ζ₃ hζ_quad
  have hpsi_χ₂ (t : ZMod p) (ht : t ≠ 0) :
      psi (χ₂ t) = (t.val : ZMod (p ^ 2)) ^ (3 * r * p) := by
    set k := dlog (Units.mk0 t ht)
    have hgk : (g : ZMod p) ^ k = t := by
      have := congrArg Units.val (hdlog_spec (Units.mk0 t ht))
      simpa using this
    have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (((g : ZMod p).val : ZMod (p ^ 2)) ^ k) =
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t.val : ZMod (p ^ 2)) := by
      simp [map_pow, map_natCast, ZMod.natCast_zmod_val, hgk]
    have hp_eq := pow_p_congr_mod_sq hp hcast
    have hg3r : (((g : ZMod p).val : ZMod (p ^ 2)) ^ p) ^ (3 * r) = -1 := by
      set u := (((g : ZMod p).val : ZMod (p ^ 2)) ^ p) ^ (3 * r)
      have hu2 : u ^ 2 = 1 := by
        dsimp only [u]
        rw [← pow_mul, show 3 * r * 2 = p - 1 by omega]
        exact teichmuller_pow_p_sub_one hp (fun hd => by
          have : ((g : ZMod p).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
          rw [ZMod.natCast_zmod_val] at this; exact g.ne_zero this)
      have hu_ne1 : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (u - 1) ≠ 0 := by
        intro h0
        have h1 : (g : ZMod p) ^ (3 * r) = 1 := by
          have hc : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) u = 1 := by
            rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
          dsimp only [u] at hc
          rw [map_pow, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card] at hc
          exact hc
        have h2 : g ^ (3 * r) = 1 := Units.ext (by simpa using h1)
        have h3 := orderOf_dvd_of_pow_eq_one h2
        rw [hord] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      have hunit : IsUnit (u - 1) := by
        have hnd : ¬ p ∣ (u - 1).val := by
          intro hd; apply hu_ne1
          rw [← zmod_castHom_val]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
        simpa [ZMod.natCast_zmod_val] using isUnit_of_not_dvd_zmod_sq hp hnd
      have hadd : u + 1 = 0 := by
        apply hunit.mul_left_cancel
        rw [mul_zero]; linear_combination hu2
      linear_combination hadd
    simp only [χ₂, dif_neg ht, map_pow, map_neg, map_one]
    rw [← hg3r]
    calc ((((g : ZMod p).val : ZMod (p ^ 2)) ^ p) ^ (3 * r)) ^ k
        = ((((g : ZMod p).val : ZMod (p ^ 2)) ^ k) ^ p) ^ (3 * r) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = ((t.val : ZMod (p ^ 2)) ^ p) ^ (3 * r) := by rw [hp_eq]
      _ = (t.val : ZMod (p ^ 2)) ^ (3 * r * p) := by rw [← pow_mul, mul_comm]
  have hpsi_χ₃ (t : ZMod p) (ht : t ≠ 0) :
      psi (χ₃ t) = (t.val : ZMod (p ^ 2)) ^ (2 * r * p) := by
    set k := dlog (Units.mk0 t ht)
    have hgk : (g : ZMod p) ^ k = t := by
      have := congrArg Units.val (hdlog_spec (Units.mk0 t ht))
      simpa using this
    have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (((g : ZMod p).val : ZMod (p ^ 2)) ^ k) =
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t.val : ZMod (p ^ 2)) := by
      simp [map_pow, map_natCast, ZMod.natCast_zmod_val, hgk]
    have hp_eq := pow_p_congr_mod_sq hp hcast
    simp only [χ₃, dif_neg ht, map_pow]
    have hpsiom : psi Eis.omega = ζ₃ := Eis.toRingHom_omega ζ₃ hζ_quad
    rw [hpsiom, hζ_def]
    calc (((g : ZMod p).val : ZMod (p ^ 2)) ^ (2 * r * p)) ^ k
        = ((((g : ZMod p).val : ZMod (p ^ 2)) ^ k) ^ p) ^ (2 * r) := by
          rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ = ((t.val : ZMod (p ^ 2)) ^ p) ^ (2 * r) := by rw [hp_eq]
      _ = (t.val : ZMod (p ^ 2)) ^ (2 * r * p) := by rw [← pow_mul, mul_comm]
  have hpsi_J : psi J = ∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ (3 * r * p)) *
      (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p)) := by
    rw [hJ_filt, map_sum]
    have hbij : ∑ t ∈ S01, psi (χ₂ t * (χ₃ (1 - t)) ^ 2) =
        ∑ n ∈ Ico 2 p, ((n : ZMod (p ^ 2)) ^ (3 * r * p)) *
          (((1 - (n : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p)) := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · intro t ht
        have ⟨ht0, ht1⟩ := (mem_filter.mp ht).2
        have hlt := ZMod.val_lt t
        have hne0 : t.val ≠ 0 := fun h => ht0 (by rw [← ZMod.natCast_zmod_val t, h]; simp)
        have hne1 : t.val ≠ 1 := fun h => ht1 (by rw [← ZMod.natCast_zmod_val t, h]; simp)
        exact mem_Ico.mpr (by omega)
      · intro a _ b _ h; exact ZMod.val_injective p h
      · intro n hn
        rw [mem_Ico] at hn
        refine ⟨(n : ZMod p), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ZMod.val_natCast_of_lt hn.2⟩
        · rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        · intro h1
          have := congrArg ZMod.val h1
          rw [ZMod.val_natCast_of_lt hn.2, ZMod.val_one] at this; omega
      · intro t ht
        have ⟨ht0, ht1⟩ := (mem_filter.mp ht).2
        have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        rw [map_mul, map_pow, hpsi_χ₂ t ht0, hpsi_χ₃ (1 - t) h1t, ← pow_mul]
        congr 1
        have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
            ((1 - t).val : ZMod (p ^ 2)) =
            ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
              (((1 - (t.val : ℤ) : ℤ) : ZMod (p ^ 2))) := by
          rw [map_natCast, map_intCast, ZMod.natCast_zmod_val, Int.cast_sub, Int.cast_one,
            Int.cast_natCast, ZMod.natCast_zmod_val]
        have hp_eq := pow_p_congr_mod_sq hp hcast
        calc ((1 - t).val : ZMod (p ^ 2)) ^ (2 * r * p * 2)
            = (((1 - t).val : ZMod (p ^ 2)) ^ p) ^ (4 * r) := by
              rw [← pow_mul]; congr 1; ring
          _ = ((((1 - (t.val : ℤ) : ℤ) : ZMod (p ^ 2))) ^ p) ^ (4 * r) := by rw [hp_eq]
          _ = (((1 - (t.val : ℤ) : ℤ) : ZMod (p ^ 2))) ^ (4 * r * p) := by
              rw [← pow_mul]; congr 1; ring
    rw [hbij]
    have hsplit : Ico 1 p = insert 1 (Ico 2 p) := by
      ext n; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hzero : ((1 : ℕ) : ZMod (p ^ 2)) ^ (3 * r * p) *
        (((1 - ((1 : ℕ) : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p)) = 0 := by
      have hr_pos : 1 ≤ r := by omega
      have hp_pos := hp.pos
      have hpos : 4 * r * p ≠ 0 := by positivity
      simp [zero_pow hpos]
    rw [hzero, zero_add]
  -- Show psi (conj J) is 0 mod p, hence (psi (conj J)) ^ 2 = 0 in ZMod (p ^ 2)
  have hpsi_conj_mod_p :
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (psi (Eis.conj J)) = 0 := by
    rw [hJ_conj, map_sum, map_sum]
    have hterm : ∀ t ∈ S01,
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (psi (χ₂ t * χ₃ (1 - t))) =
        t ^ (3 * r) * (1 - t) ^ (2 * r) := by
      intro t ht
      have ⟨ht0, ht1⟩ := (mem_filter.mp ht).2
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      rw [map_mul, map_mul, hpsi_χ₂ t ht0, hpsi_χ₃ (1 - t) h1t, map_pow, map_pow,
        map_natCast, map_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        show 3 * r * p = p * (3 * r) by ring, show 2 * r * p = p * (2 * r) by ring,
        pow_mul t p (3 * r), pow_mul (1 - t) p (2 * r), ZMod.pow_card, ZMod.pow_card]
    rw [sum_congr rfl hterm]
    have hpad : ∑ t ∈ S01, t ^ (3 * r) * (1 - t) ^ (2 * r) =
        ∑ t : ZMod p, t ^ (3 * r) * (1 - t) ^ (2 * r) := by
      apply sum_subset (filter_subset _ _)
      intro t _ ht
      simp only [S01, mem_filter, mem_univ, true_and, not_and_or, not_not] at ht
      rcases ht with rfl | rfl
      · simp [zero_pow (by omega : 3 * r ≠ 0)]
      · simp [zero_pow (by omega : 2 * r ≠ 0)]
    rw [hpad]
    have hexp : ∀ t : ZMod p, t ^ (3 * r) * (1 - t) ^ (2 * r) =
        ∑ k ∈ range (2 * r + 1), (-1 : ZMod p) ^ k * ((2 * r).choose k : ZMod p) * t ^ (3 * r + k) := by
      intro t
      rw [sub_eq_add_neg, add_pow, mul_sum]
      rw [show range (2 * r + 1) = range (2 * r + 1) from rfl]
      refine sum_bij (fun i _ => 2 * r - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [mem_range] at hi ⊢; omega
      · intro a ha b hb h; rw [mem_range] at ha hb; omega
      · intro k hk; rw [mem_range] at hk; exact ⟨2 * r - k, mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [mem_range] at hi
        rw [one_pow, one_mul, show (-t) = (-1 : ZMod p) * t by ring, mul_pow,
          Nat.choose_symm (by omega : i ≤ 2 * r), pow_add]
        ring
    rw [sum_congr rfl fun t _ => hexp t, sum_comm]
    apply sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    rw [← mul_sum]
    have hpow_sum : ∑ t : ZMod p, t ^ (3 * r + k) = 0 := by
      have hne1 : (g : ZMod p) ^ (3 * r + k) ≠ 1 := by
        intro h1
        have h2 : g ^ (3 * r + k) = 1 := Units.ext (by simpa using h1)
        have h3 := orderOf_dvd_of_pow_eq_one h2
        rw [hord] at h3
        have := Nat.le_of_dvd (by omega) h3
        omega
      have hshift : (g : ZMod p) ^ (3 * r + k) * ∑ t : ZMod p, t ^ (3 * r + k) =
          ∑ t : ZMod p, t ^ (3 * r + k) := by
        rw [mul_sum]
        calc ∑ t : ZMod p, (g : ZMod p) ^ (3 * r + k) * t ^ (3 * r + k)
            = ∑ t : ZMod p, ((g : ZMod p) * t) ^ (3 * r + k) :=
              sum_congr rfl fun t _ => (mul_pow _ _ _).symm
          _ = ∑ t : ZMod p, t ^ (3 * r + k) :=
              Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun _ => rfl
      have hmul0 : ((g : ZMod p) ^ (3 * r + k) - 1) * ∑ t : ZMod p, t ^ (3 * r + k) = 0 := by
        linear_combination hshift
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)
    rw [hpow_sum, mul_zero]
  have hpsi_conj_sq : (psi (Eis.conj J)) ^ 2 = 0 := by
    have hdvd : p ∣ (psi (Eis.conj J)).val := by
      rw [← ZMod.natCast_eq_zero_iff, zmod_castHom_val, hpsi_conj_mod_p]
    obtain ⟨c, hc⟩ := hdvd
    have h1 : psi (Eis.conj J) = (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast (R := ZMod (p ^ 2))) hc
      simpa [ZMod.natCast_zmod_val] using this
    rw [h1, mul_pow]
    have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
    rw [hp2, zero_mul]
  have hmap := congrArg psi hJ_sq_sum
  simp only [map_add, map_pow, map_intCast] at hmap
  rw [hpsi_J, hpsi_conj_sq, add_zero] at hmap
  exact hmap

/- Section 4: Harmonic number identities (exact and mod p) -/

private def HQ (n : ℕ) : ℚ := ∑ j ∈ Icc 1 n, (1 : ℚ) / (j : ℚ)

private def Hmod (p n : ℕ) : ZMod p := ∑ j ∈ Icc 1 n, ((j : ZMod p)⁻¹)

private lemma HQ_succ (n : ℕ) : HQ (n + 1) = HQ n + 1 / ((n : ℚ) + 1) := by
  have h : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot : n + 1 ∉ Icc 1 n := by simp
  simp only [HQ, h, sum_insert hnot]
  push_cast; ring

private lemma binom_harm_B (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Icc 1 m, (-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) / (j : ℚ) =
      (n.choose m : ℚ) * (HQ n - HQ (n - m)) := by
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp [HQ]
  | succ n ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hmn : m = n + 1
      · subst hmn
        have h1 : ∀ t : ℕ, ∑ j ∈ Icc 1 t, (-1 : ℚ) ^ (j - 1) * (t.choose j : ℚ) / (j : ℚ) =
            HQ t := by
          intro t
          induction t with
          | zero => simp [HQ]
          | succ t iht =>
            rw [HQ_succ, ← iht]
            have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
              ext j; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, sum_insert (by simp)]
            have hpascal : ∀ j ∈ Icc 1 t,
                (-1 : ℚ) ^ (j - 1) * ((t + 1).choose j : ℚ) / (j : ℚ) =
                (-1 : ℚ) ^ (j - 1) * (t.choose j : ℚ) / (j : ℚ) +
                (-1 : ℚ) ^ (j - 1) * (t.choose (j - 1) : ℚ) / (j : ℚ) := by
              intro j hj
              rw [mem_Icc] at hj
              have hc : (t + 1).choose j = t.choose (j - 1) + t.choose j := by
                have := Nat.choose_succ_succ t (j - 1)
                simpa [Nat.succ_eq_add_one, show j - 1 + 1 = j by omega] using this
              rw [hc]; push_cast; ring
            rw [sum_congr rfl hpascal, sum_add_distrib]
            have hbinom : ∑ j ∈ Icc 1 t, (-1 : ℚ) ^ (j - 1) * (t.choose (j - 1) : ℚ) / (j : ℚ) +
                (-1 : ℚ) ^ t * ((t + 1).choose (t + 1) : ℚ) / ((t + 1 : ℕ) : ℚ) =
                1 / ((t : ℚ) + 1) := by
              have hterm : ∀ j ∈ Icc 1 t,
                  (-1 : ℚ) ^ (j - 1) * (t.choose (j - 1) : ℚ) / (j : ℚ) =
                  (-1 : ℚ) ^ (j - 1) * ((t + 1).choose j : ℚ) / ((t : ℚ) + 1) := by
                intro j hj
                rw [mem_Icc] at hj
                have hnat : (t + 1) * t.choose (j - 1) = (t + 1).choose j * j := by
                  have := Nat.add_one_mul_choose_eq t (j - 1)
                  rw [show j - 1 + 1 = j by omega] at this; exact this
                have hq : ((t : ℚ) + 1) * (t.choose (j - 1) : ℚ) =
                    ((t + 1).choose j : ℚ) * (j : ℚ) := by exact_mod_cast hnat
                have hj0 : (j : ℚ) ≠ 0 := by
                  have : 0 < j := by omega
                  positivity
                have ht0 : ((t : ℚ) + 1) ≠ 0 := by positivity
                field_simp [hj0, ht0]; linarith
              rw [sum_congr rfl hterm]
              have h11 : (-1 : ℚ) ^ t * ((t + 1).choose (t + 1) : ℚ) / ((t + 1 : ℕ) : ℚ) =
                  (-1 : ℚ) ^ ((t + 1) - 1) * ((t + 1).choose (t + 1) : ℚ) / ((t : ℚ) + 1) := by
                push_cast; simp
              have hnot : t + 1 ∉ Icc 1 t := by simp
              rw [h11, add_comm, ← sum_insert (f := fun x => (-1 : ℚ) ^ (x - 1) * ((t + 1).choose x : ℚ) / ((t : ℚ) + 1)) hnot, ← hIcc]
              have hzero : (0 : ℚ) = (1 + (-1 : ℚ)) ^ (t + 1) := by norm_num
              rw [add_pow] at hzero
              have hsplit : range (t + 2) = insert 0 (Icc 1 (t + 1)) := by
                ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
              rw [hsplit, sum_insert (by simp)] at hzero
              simp only [one_pow, one_mul, pow_zero, Nat.choose_zero_right, Nat.cast_one] at hzero
              have hneg : ∑ j ∈ Icc 1 (t + 1), (-1 : ℚ) ^ (j - 1) * ((t + 1).choose j : ℚ) = 1 := by
                have h2 : ∑ j ∈ Icc 1 (t + 1), (-1 : ℚ) ^ j * ((t + 1).choose j : ℚ) = -1 := by
                  have hdirect : (0 : ℚ) = ((-1 : ℚ) + 1) ^ (t + 1) := by norm_num
                  rw [add_pow, hsplit, sum_insert (by simp)] at hdirect
                  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hdirect
                  linarith
                have h5 : ∑ j ∈ Icc 1 (t + 1), (-1 : ℚ) ^ (j - 1) * ((t + 1).choose j : ℚ) =
                    -(∑ j ∈ Icc 1 (t + 1), (-1 : ℚ) ^ j * ((t + 1).choose j : ℚ)) := by
                  rw [← sum_neg_distrib]
                  apply sum_congr rfl; intro j hj
                  rw [mem_Icc] at hj
                  have hj1 : (-1 : ℚ) ^ j = -((-1 : ℚ) ^ (j - 1)) := by
                    conv_lhs => rw [show j = (j - 1) + 1 by omega]
                    rw [pow_succ]; ring
                  rw [hj1]; ring
                rw [h5, h2]; ring
              rw [← sum_div, hneg]
            push_cast at hbinom ⊢
            linarith
        have hsym : ∑ j ∈ Icc 1 (n + 1),
            (-1 : ℚ) ^ (j - 1) * ((n + 1).choose (n + 1 - j) : ℚ) / (j : ℚ) =
            ∑ j ∈ Icc 1 (n + 1), (-1 : ℚ) ^ (j - 1) * ((n + 1).choose j : ℚ) / (j : ℚ) := by
          apply sum_congr rfl; intro j hj
          rw [mem_Icc] at hj
          rw [Nat.choose_symm hj.2]
        rw [hsym, h1 (n + 1)]
        simp [HQ]
      · have hmn' : m ≤ n := by omega
        have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hnotm : m ∉ Icc 1 (m - 1) := by simp only [mem_Icc]; omega
        have hsplit : ∑ j ∈ Icc 1 m,
            (-1 : ℚ) ^ (j - 1) * ((n + 1).choose (m - j) : ℚ) / (j : ℚ) =
            (∑ j ∈ Icc 1 m, (-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) / (j : ℚ)) +
            (∑ j ∈ Icc 1 (m - 1), (-1 : ℚ) ^ (j - 1) * (n.choose (m - 1 - j) : ℚ) / (j : ℚ)) := by
          rw [hIcc, sum_insert hnotm, sum_insert hnotm]
          have hterm : ∀ j ∈ Icc 1 (m - 1),
              (-1 : ℚ) ^ (j - 1) * ((n + 1).choose (m - j) : ℚ) / (j : ℚ) =
              (-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) / (j : ℚ) +
              (-1 : ℚ) ^ (j - 1) * (n.choose (m - 1 - j) : ℚ) / (j : ℚ) := by
            intro j hj
            rw [mem_Icc] at hj
            have hc : (n + 1).choose (m - j) = n.choose (m - 1 - j) + n.choose (m - j) := by
              have := Nat.choose_succ_succ n (m - 1 - j)
              simpa [Nat.succ_eq_add_one, show m - 1 - j + 1 = m - j by omega] using this
            rw [hc]; push_cast; ring
          rw [sum_congr rfl hterm, sum_add_distrib]
          simp only [Nat.sub_self, Nat.choose_zero_right]
          ring
        rw [hsplit, ih m hmn', ih (m - 1) (by omega)]
        have hsub1 : n + 1 - m = (n - m) + 1 := by omega
        have hsub2 : n - (m - 1) = (n - m) + 1 := by omega
        rw [hsub1, hsub2, HQ_succ n, HQ_succ (n - m)]
        have hpascal : ((n + 1).choose m : ℚ) = (n.choose (m - 1) : ℚ) + (n.choose m : ℚ) := by
          have := Nat.choose_succ_succ n (m - 1)
          have hnat : (n + 1).choose m = n.choose (m - 1) + n.choose m := by
            simpa [Nat.succ_eq_add_one, show m - 1 + 1 = m by omega] using this
          exact_mod_cast hnat
        have hrat : (n.choose m : ℚ) / (((n - m : ℕ) : ℚ) + 1) =
            ((n + 1).choose m : ℚ) / ((n : ℚ) + 1) := by
          have hnat : (n + 1) * n.choose m = (n + 1).choose m * (n - m + 1) := by
            have h1 := Nat.choose_succ_right_eq (n + 1) m
            have h2 := Nat.add_one_mul_choose_eq n m
            have h3 : n + 1 - m = n - m + 1 := by omega
            rw [h3] at h1
            linarith
          have hq : ((n : ℚ) + 1) * (n.choose m : ℚ) =
              ((n + 1).choose m : ℚ) * (((n - m : ℕ) : ℚ) + 1) := by exact_mod_cast hnat
          have hd1 : (((n - m : ℕ) : ℚ) + 1) ≠ 0 := by positivity
          have hd2 : ((n : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hd1, hd2]; linarith
        rw [hpascal] at hrat ⊢
        linear_combination hrat

private lemma Hmod_refl {p k : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hk : k < p) :
    Hmod p (p - 1 - k) = Hmod p k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hfull : Hmod p (p - 1) = 0 := by
    have h2 : (2 : ZMod p) * Hmod p (p - 1) = 0 := by
      rw [two_mul]
      have hrev : Hmod p (p - 1) = ∑ j ∈ Icc 1 (p - 1), ((p - j : ℕ) : ZMod p)⁻¹ := by
        dsimp only [Hmod]
        refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro j hj; rw [mem_Icc] at hj; exact ⟨p - j, mem_Icc.mpr (by omega), by omega⟩
        · intro j hj; rw [mem_Icc] at hj; congr 2; omega
      conv_lhs => rhs; rw [hrev]
      dsimp only [Hmod]
      rw [← sum_add_distrib]
      apply sum_eq_zero
      intro j hj
      rw [mem_Icc] at hj
      have hneg : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        have hsum : (p - j) + j = p := by omega
        have hz : ((p - j : ℕ) : ZMod p) + (j : ZMod p) = 0 := by
          rw [← Nat.cast_add, hsum]; exact ZMod.natCast_self p
        linear_combination hz
      rw [hneg, inv_neg, add_neg_cancel]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      have hnd : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr hnd
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hsplit : Icc 1 (p - 1) = Icc 1 (p - 1 - k) ∪ Icc (p - k) (p - 1) := by
    ext j; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (p - 1 - k)) (Icc (p - k) (p - 1)) := by
    rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
  have htail : ∑ j ∈ Icc (p - k) (p - 1), ((j : ZMod p)⁻¹) = -Hmod p k := by
    dsimp only [Hmod]
    rw [← sum_neg_distrib]
    refine sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj ⊢; omega
    · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
    · intro i hi; rw [mem_Icc] at hi; exact ⟨p - i, mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      have hneg : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
        have hsum : (p - j) + j = p := by omega
        have hz : ((p - j : ℕ) : ZMod p) + (j : ZMod p) = 0 := by
          rw [← Nat.cast_add, hsum]; exact ZMod.natCast_self p
        linear_combination hz
      rw [hneg, inv_neg, neg_neg]
  have heq : Hmod p (p - 1) = Hmod p (p - 1 - k) + ∑ j ∈ Icc (p - k) (p - 1), ((j : ZMod p)⁻¹) := by
    dsimp only [Hmod]
    rw [hsplit, sum_union hdisj]
  rw [hfull, htail] at heq
  linear_combination -heq

private lemma binom_harm_B_mod_p {p n m : ℕ} (hp : p.Prime) (hm : m ≤ n) (hn : n < p) :
    ∑ j ∈ Icc 1 m, (-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * ((j : ZMod p)⁻¹) =
      (n.choose m : ZMod p) * (Hmod p n - Hmod p (n - m)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let D : ℤ := (n ! : ℤ)
  have hDne : (D : ZMod p) ≠ 0 := by
    dsimp only [D]
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := hp.dvd_factorial.mp hd; omega
  apply mul_left_cancel₀ hDne
  have hdiv : ∀ j ∈ Icc 1 n, (j : ℤ) ∣ D := fun j hj => by
    rw [mem_Icc] at hj
    dsimp only [D]
    exact_mod_cast Nat.dvd_factorial hj.1 hj.2
  have hq := congrArg (fun u : ℚ => (D : ℚ) * u) (binom_harm_B n m hm)
  have hL : (D : ℚ) * ∑ j ∈ Icc 1 m, (-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) / (j : ℚ) =
      ((∑ j ∈ Icc 1 m, (-1 : ℤ) ^ (j - 1) * (n.choose (m - j) : ℤ) * (D / (j : ℤ)) : ℤ) : ℚ) := by
    rw [mul_sum]; push_cast
    apply sum_congr rfl; intro j hj
    rw [mem_Icc] at hj
    have hd : (j : ℚ) ≠ 0 := by
      have : 0 < j := by omega
      positivity
    have hmul : ((D / (j : ℤ) : ℤ) : ℚ) * (j : ℚ) = (D : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (hdiv j (mem_Icc.mpr (by omega)))
    have hdivq : (D : ℚ) / (j : ℚ) = ((D / (j : ℤ) : ℤ) : ℚ) := (div_eq_iff hd).mpr hmul.symm
    calc (D : ℚ) * ((-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) / (j : ℚ))
        = (-1 : ℚ) ^ (j - 1) * (n.choose (m - j) : ℚ) * ((D : ℚ) / (j : ℚ)) := by ring
      _ = _ := by rw [hdivq]
  have hR : (D : ℚ) * ((n.choose m : ℚ) * (HQ n - HQ (n - m))) =
      (((n.choose m : ℤ) * ((∑ j ∈ Icc 1 n, (D / (j : ℤ))) -
        (∑ j ∈ Icc 1 (n - m), (D / (j : ℤ)))) : ℤ) : ℚ) := by
    have hHQ (k : ℕ) (hk : k ≤ n) :
        (D : ℚ) * HQ k = ((∑ j ∈ Icc 1 k, (D / (j : ℤ)) : ℤ) : ℚ) := by
      dsimp only [HQ]; rw [mul_sum]; push_cast
      apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      have hd : (j : ℚ) ≠ 0 := by
        have : 0 < j := by omega
        positivity
      have hmul : ((D / (j : ℤ) : ℤ) : ℚ) * (j : ℚ) = (D : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel (hdiv j (mem_Icc.mpr (by omega)))
      field_simp [hd]; linarith
    push_cast
    rw [mul_left_comm, mul_sub, hHQ n le_rfl, hHQ (n - m) (by omega)]
    push_cast; rfl
  rw [hL, hR] at hq
  have hz : ∑ j ∈ Icc 1 m, (-1 : ℤ) ^ (j - 1) * (n.choose (m - j) : ℤ) * (D / (j : ℤ)) =
      (n.choose m : ℤ) * ((∑ j ∈ Icc 1 n, (D / (j : ℤ))) - (∑ j ∈ Icc 1 (n - m), (D / (j : ℤ)))) :=
    Int.cast_injective (α := ℚ) hq
  have hmod := congrArg (Int.cast (R := ZMod p)) hz
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast] at hmod
  have hLmod : (D : ZMod p) *
      ∑ j ∈ Icc 1 m, (-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * ((j : ZMod p)⁻¹) =
      ∑ j ∈ Icc 1 m, (-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * (((D / (j : ℤ)) : ℤ) : ZMod p) := by
    rw [mul_sum]
    apply sum_congr rfl; intro j hj
    rw [mem_Icc] at hj
    have hjne : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hm1 : ((D / (j : ℤ) : ℤ) : ZMod p) * (j : ZMod p) = (D : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) (Int.ediv_mul_cancel (hdiv j (mem_Icc.mpr (by omega))))
      simpa using this
    calc (D : ZMod p) * ((-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * (j : ZMod p)⁻¹)
        = (-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * ((D : ZMod p) * (j : ZMod p)⁻¹) := by ring
      _ = (-1 : ZMod p) ^ (j - 1) * (n.choose (m - j) : ZMod p) * ((D / (j : ℤ) : ℤ) : ZMod p) := by
          rw [← hm1, mul_assoc ((D / (j : ℤ) : ℤ) : ZMod p), mul_inv_cancel₀ hjne, mul_one]
  have hRmod (k : ℕ) (hk : k ≤ n) :
      (D : ZMod p) * Hmod p k = ∑ j ∈ Icc 1 k, ((D / (j : ℤ) : ℤ) : ZMod p) := by
    dsimp only [Hmod]; rw [mul_sum]
    apply sum_congr rfl; intro j hj
    rw [mem_Icc] at hj
    have hjne : (j : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hm1 : ((D / (j : ℤ) : ℤ) : ZMod p) * (j : ZMod p) = (D : ZMod p) := by
      have := congrArg (Int.cast (R := ZMod p)) (Int.ediv_mul_cancel (hdiv j (mem_Icc.mpr (by omega))))
      simpa using this
    rw [← hm1, mul_assoc, mul_inv_cancel₀ hjne, mul_one]
  rw [hLmod, hmod]
  calc (n.choose m : ZMod p) *
        (∑ j ∈ Icc 1 n, ((D / (j : ℤ) : ℤ) : ZMod p) -
          ∑ j ∈ Icc 1 (n - m), ((D / (j : ℤ) : ℤ) : ZMod p))
      = (n.choose m : ZMod p) * ((D : ZMod p) * Hmod p n - (D : ZMod p) * Hmod p (n - m)) := by
        rw [← hRmod n le_rfl, ← hRmod (n - m) (by omega)]
    _ = _ := by ring

private lemma p_choose_k_mod_sq {p k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (k - 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnat : p.choose k * k = p * (p - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    rw [show p - 1 + 1 = p by omega, show k - 1 + 1 = k by omega] at this
    exact this.symm
  have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
  push_cast at hcast
  rw [hcast]
  apply p_mul_eq_of_mod_p
  simp only [map_natCast, map_pow, map_neg, map_one]
  have hfac : (((k - 1)! : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd; have := hp.dvd_factorial.mp hd; omega
  apply mul_right_cancel₀ hfac
  have hprod : ∀ j : ℕ, j < p → ((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hnat2 := Nat.choose_succ_right_eq (p - 1) j
      have hq : ((p - 1).choose (j + 1) : ZMod p) * ((j + 1 : ℕ) : ZMod p) =
          ((p - 1).choose j : ZMod p) * ((p - 1 - j : ℕ) : ZMod p) := by
        have hc := congrArg (Nat.cast (R := ZMod p)) hnat2
        simpa [Nat.cast_mul] using hc
      have hsub : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
        have : (p - 1 - j) + (j + 1) = p := by omega
        have hz : (((p - 1 - j) + (j + 1) : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
        rw [Nat.cast_add] at hz; linear_combination hz
      rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, hq, hsub]
      calc ((p - 1).choose j : ZMod p) * -((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)
          = -((j + 1 : ℕ) : ZMod p) * (((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p)) := by ring
        _ = -((j + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p)) := by
            rw [ih (by omega)]
        _ = (-1 : ZMod p) ^ (j + 1) * (((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)) := by
            rw [pow_succ]; ring
  exact hprod (k - 1) (by omega)

private lemma one_add_pow_p_zmod_sq {p : ℕ} (hp : p.Prime) (z : ZMod (p ^ 2)) :
    (1 + z) ^ p = 1 + z ^ p +
      (p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p - 1),
        (-1 : ZMod (p ^ 2)) ^ (k - 1) * z ^ k *
          (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [add_comm 1 z, add_pow]
  have hsplit : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; have := hp.two_le; omega
  have hnot0 : 0 ∉ insert p (Icc 1 (p - 1)) := by
    simp only [mem_insert, mem_Icc]; have := hp.two_le; omega
  have hnotp : p ∉ Icc 1 (p - 1) := by
    simp only [mem_Icc]; omega
  rw [hsplit, sum_insert hnot0, sum_insert hnotp]
  simp only [one_pow, mul_one, one_mul, pow_zero, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  rw [← add_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have hu : IsUnit (k : ZMod (p ^ 2)) := isUnit_of_not_dvd_zmod_sq hp (fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega)
  apply hu.mul_right_cancel
  have hpk := p_choose_k_mod_sq hp hk.1 (by omega)
  have hinv_mod : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      ((((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) = 1 := by
    simp only [map_mul, map_natCast, ZMod.natCast_zmod_val]
    have hkne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    exact inv_mul_cancel₀ hkne
  calc z ^ k * (p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))
      = z ^ k * ((p.choose k : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) := by ring
    _ = z ^ k * ((p : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (k - 1)) := by rw [hpk]
    _ = (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1) * z ^ k * 1) := by ring
    _ = (p : ZMod (p ^ 2)) * ((-1 : ZMod (p ^ 2)) ^ (k - 1) * z ^ k *
          ((((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) := by
        apply p_mul_eq_of_mod_p
        simp only [map_mul, map_one, hinv_mod]
    _ = _ := by ring

private lemma p_mul_eq_zero_iff_mod_p {p : ℕ} (hp : p.Prime) {x : ZMod (p ^ 2)} :
    (p : ZMod (p ^ 2)) * x = 0 ↔
      ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    have hnat : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by
      push_cast; rwa [ZMod.natCast_zmod_val]
    have hdvd : p ^ 2 ∣ p * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    have hdvd' : p ∣ x.val := by
      have hdvd2 : p * p ∣ p * x.val := by simpa only [sq] using hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd2
    rw [← zmod_castHom_val]
    exact (ZMod.natCast_eq_zero_iff _ p).mpr hdvd'
  · intro h
    simpa [mul_zero] using p_mul_eq_of_mod_p (x := x) (y := 0) (by simpa using h)

private lemma harm_r_and_q3_identities {p r : ℕ} (hp : p.Prime) (hr : p = 6 * r + 1) :
    Hmod p r = Hmod p (2 * r) + Hmod p (3 * r) ∧
    (3 : ZMod (p ^ 2)) ^ (p - 1) =
      1 + (p : ZMod (p ^ 2)) * ((-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, ζ₃, _, _, hζ_quad, hζ3, _⟩ := exists_primitive_root_and_zeta3 hp hr
  have hζ_p : ζ₃ ^ p = ζ₃ := by
    have hp_eq : p = 3 * (2 * r) + 1 := by omega
    conv_lhs => arg 2; rw [hp_eq]
    rw [pow_add, pow_mul, hζ3, one_pow, one_mul, pow_one]
  have hζ2_p : (ζ₃ ^ 2) ^ p = ζ₃ ^ 2 := by
    rw [← pow_mul, mul_comm 2 p, pow_mul, hζ_p]
  -- Part 1: Hmod p r = Hmod p (2 * r) + Hmod p (3 * r) via (1 + ζ₃)^p = 1 + ζ₃
  have h1p1 : (1 + ζ₃) ^ p = 1 + ζ₃ := by
    have heq : 1 + ζ₃ = -(ζ₃ ^ 2) := by linear_combination hζ_quad
    rw [heq]
    have hodd : Odd p := by rw [hr]; exact ⟨3 * r, by ring⟩
    rw [neg_pow, Odd.neg_one_pow hodd, hζ2_p]; ring
  have h1p2 : (1 + ζ₃ ^ 2) ^ p = 1 + ζ₃ ^ 2 := by
    have heq : 1 + ζ₃ ^ 2 = -ζ₃ := by linear_combination hζ_quad
    rw [heq]
    have hodd : Odd p := by rw [hr]; exact ⟨3 * r, by ring⟩
    rw [neg_pow, Odd.neg_one_pow hodd, hζ_p]; ring
  have hsum1 := one_add_pow_p_zmod_sq hp ζ₃
  have hsum2 := one_add_pow_p_zmod_sq hp (ζ₃ ^ 2)
  rw [h1p1, hζ_p] at hsum1
  rw [h1p2, hζ2_p] at hsum2
  have hz1 : (p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p - 1),
      (-1 : ZMod (p ^ 2)) ^ (k - 1) * ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) = 0 := by
    linear_combination -hsum1
  have hz2 : (p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p - 1),
      (-1 : ZMod (p ^ 2)) ^ (k - 1) * (ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) = 0 := by
    linear_combination -hsum2
  let ωp : ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ζ₃
  have hωp_quad : ωp ^ 2 + ωp + 1 = 0 := by
    have := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hζ_quad
    simpa [ωp] using this
  have hωp_cube : ωp ^ 3 = 1 := by linear_combination (ωp - 1) * hωp_quad
  have hz1' := (p_mul_eq_zero_iff_mod_p hp).mp hz1
  have hz2' := (p_mul_eq_zero_iff_mod_p hp).mp hz2
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast, ZMod.natCast_zmod_val] at hz1' hz2'
  have hadd_z : ∑ k ∈ Icc 1 (p - 1),
      (-1 : ZMod p) ^ (k - 1) * (ωp ^ k + (ωp ^ 2) ^ k) * (k : ZMod p)⁻¹ = 0 := by
    calc _ = (∑ k ∈ Icc 1 (p - 1), (-1 : ZMod p) ^ (k - 1) * ωp ^ k * (k : ZMod p)⁻¹) +
            (∑ k ∈ Icc 1 (p - 1), (-1 : ZMod p) ^ (k - 1) * (ωp ^ 2) ^ k * (k : ZMod p)⁻¹) := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro k _; ring
      _ = 0 := by rw [hz1', hz2', add_zero]
  have hω_sum (k : ℕ) : ωp ^ k + (ωp ^ 2) ^ k = if 3 ∣ k then 2 else -1 := by
    have hpow_mod (a : ℕ) : ωp ^ a = ωp ^ (a % 3) := by
      conv_lhs => rw [← Nat.div_add_mod a 3]
      rw [pow_add, pow_mul, hωp_cube, one_pow, one_mul]
    rw [← pow_mul, hpow_mod k, hpow_mod (2 * k)]
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with h0 | h1 | h2
    · have h3 : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
      have h2k : (2 * k) % 3 = 0 := by omega
      simp [h3, h0, h2k]; ring
    · have h3 : ¬ 3 ∣ k := by omega
      have h2k : (2 * k) % 3 = 2 := by omega
      simp only [if_neg h3, h1, h2k, pow_one]
      linear_combination hωp_quad
    · have h3 : ¬ 3 ∣ k := by omega
      have h2k : (2 * k) % 3 = 1 := by omega
      simp only [if_neg h3, h2, h2k, pow_one]
      linear_combination hωp_quad
  have hsplit_alt (N : ℕ) :
      ∑ k ∈ Icc 1 (2 * N), (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ = Hmod p (2 * N) - Hmod p N := by
    have h1 : ∀ k ∈ Icc 1 (2 * N),
        (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ =
        (k : ZMod p)⁻¹ - if 2 ∣ k then 2 * (k : ZMod p)⁻¹ else 0 := by
      intro k hk
      rw [mem_Icc] at hk
      by_cases h2 : 2 ∣ k
      · obtain ⟨t, rfl⟩ := h2
        have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
        rw [if_pos ⟨t, rfl⟩, Odd.neg_one_pow hodd]; ring
      · have hev : Even (k - 1) := ⟨(k - 1) / 2, by omega⟩
        rw [if_neg h2, Even.neg_one_pow hev]; ring
    rw [sum_congr rfl h1, sum_sub_distrib]
    change Hmod p (2 * N) - ∑ k ∈ Icc 1 (2 * N), (if 2 ∣ k then 2 * (k : ZMod p)⁻¹ else 0) =
      Hmod p (2 * N) - Hmod p N
    congr 1
    rw [← sum_filter]
    refine sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega
    · intro a ha b hb h; rw [mem_filter] at ha hb; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨2 * j, mem_filter.mpr ⟨mem_Icc.mpr (by omega), ⟨j, rfl⟩⟩, by omega⟩
    · intro k hk
      rw [mem_filter] at hk
      obtain ⟨t, ht⟩ := hk.2
      subst ht
      rw [Nat.mul_div_cancel_left t (by decide)]
      rw [Nat.cast_mul, mul_inv]
      have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp (by have := hp.two_le; omega)
      simp [mul_inv_cancel_left₀ h2ne]
  have hharm_r : Hmod p r = Hmod p (2 * r) + Hmod p (3 * r) := by
    have h1 : ∀ k ∈ Icc 1 (p - 1),
        (-1 : ZMod p) ^ (k - 1) * (ωp ^ k + (ωp ^ 2) ^ k) * (k : ZMod p)⁻¹ =
        (if 3 ∣ k then 3 * (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ else 0) -
          (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ := by
      intro k _
      rw [hω_sum k]
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter] at hadd_z
    have hmult3 : ∑ k ∈ (Icc 1 (p - 1)).filter (fun k => 3 ∣ k),
        3 * (-1 : ZMod p) ^ (k - 1) * (k : ZMod p)⁻¹ =
        ∑ j ∈ Icc 1 (2 * r), (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by
      refine sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega
      · intro a ha b hb h; rw [mem_filter] at ha hb; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨3 * j, mem_filter.mpr ⟨mem_Icc.mpr (by omega), ⟨j, rfl⟩⟩, by omega⟩
      · intro k hk
        rw [mem_filter, mem_Icc] at hk
        obtain ⟨j, hj⟩ := hk.2
        subst hj
        rw [Nat.mul_div_cancel_left j (by decide)]
        have hpar : (3 * j - 1) % 2 = (j - 1) % 2 := by omega
        have hsign : (-1 : ZMod p) ^ (3 * j - 1) = (-1 : ZMod p) ^ (j - 1) := by
          rw [← Nat.div_add_mod (3 * j - 1) 2, ← Nat.div_add_mod (j - 1) 2, hpar]
          simp [pow_add, pow_mul]
        have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp (by have := hp.two_le; omega)
        rw [hsign, Nat.cast_mul, mul_inv]
        calc (3 : ZMod p) * (-1 : ZMod p) ^ (j - 1) * ((3 : ZMod p)⁻¹ * (j : ZMod p)⁻¹)
            = ((3 : ZMod p) * (3 : ZMod p)⁻¹) * ((-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹) := by ring
          _ = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by rw [mul_inv_cancel₀ h3ne, one_mul]
    rw [hmult3, show p - 1 = 2 * (3 * r) by omega, hsplit_alt r, hsplit_alt (3 * r)] at hadd_z
    have h6r : Hmod p (2 * (3 * r)) = 0 := by
      have := Hmod_refl hp (by have := hp.two_le; omega) (k := 0) (by omega)
      rw [show p - 1 - 0 = 2 * (3 * r) by omega] at this
      simpa [Hmod] using this
    rw [h6r, zero_sub] at hadd_z
    linear_combination -hadd_z
  -- Part 2: 3^(p-1) = 1 + p * (-2/3 * Hmod p (2*r))
  have h3_prod : (1 - ζ₃) * (1 - ζ₃ ^ 2) = (3 : ZMod (p ^ 2)) := by
    calc (1 - ζ₃) * (1 - ζ₃ ^ 2) = 1 - ζ₃ - ζ₃ ^ 2 + ζ₃ ^ 3 := by ring
      _ = 1 - ζ₃ - ζ₃ ^ 2 + 1 := by rw [hζ3]
      _ = 3 - (ζ₃ ^ 2 + ζ₃ + 1) := by ring
      _ = 3 := by rw [hζ_quad, sub_zero]
  have hu3 : IsUnit (3 : ZMod (p ^ 2)) := by
    have hnd : ¬ p ∣ 3 := by
      intro hd; have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd; have := hp.two_le; omega
    simpa using isUnit_of_not_dvd_zmod_sq hp hnd
  have h1m1 := one_add_pow_p_zmod_sq hp (-ζ₃)
  have h1m2 := one_add_pow_p_zmod_sq hp (-(ζ₃ ^ 2))
  have hodd_p : Odd p := by rw [hr]; exact ⟨3 * r, by ring⟩
  have hm1_eq : (1 - ζ₃) ^ p = (1 - ζ₃) -
      (p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p - 1), ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) := by
    rw [show 1 - ζ₃ = 1 + (-ζ₃) by ring, h1m1, neg_pow, Odd.neg_one_pow hodd_p, hζ_p]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (-1 : ZMod (p ^ 2)) ^ (k - 1) * (-ζ₃) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) =
        -(ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
      intro k hk; rw [mem_Icc] at hk
      rw [neg_eq_neg_one_mul ζ₃, mul_pow]
      have hs : (-1 : ZMod (p ^ 2)) ^ (k - 1) * (-1 : ZMod (p ^ 2)) ^ k = -1 := by
        rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      calc (-1 : ZMod (p ^ 2)) ^ (k - 1) * ((-1 : ZMod (p ^ 2)) ^ k * ζ₃ ^ k) *
            (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))
          = ((-1 : ZMod (p ^ 2)) ^ (k - 1) * (-1 : ZMod (p ^ 2)) ^ k) *
            (ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by ring
        _ = -(ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by rw [hs]; ring
    rw [sum_congr rfl hterm, sum_neg_distrib]; ring
  have hm2_eq : (1 - ζ₃ ^ 2) ^ p = (1 - ζ₃ ^ 2) -
      (p : ZMod (p ^ 2)) * ∑ k ∈ Icc 1 (p - 1), (ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) := by
    rw [show 1 - ζ₃ ^ 2 = 1 + -(ζ₃ ^ 2) by ring, h1m2, neg_pow, Odd.neg_one_pow hodd_p, hζ2_p]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        (-1 : ZMod (p ^ 2)) ^ (k - 1) * (-(ζ₃ ^ 2)) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) =
        -((ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
      intro k hk; rw [mem_Icc] at hk
      rw [neg_eq_neg_one_mul (ζ₃ ^ 2), mul_pow]
      have hs : (-1 : ZMod (p ^ 2)) ^ (k - 1) * (-1 : ZMod (p ^ 2)) ^ k = -1 := by
        rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      calc (-1 : ZMod (p ^ 2)) ^ (k - 1) * ((-1 : ZMod (p ^ 2)) ^ k * (ζ₃ ^ 2) ^ k) *
            (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))
          = ((-1 : ZMod (p ^ 2)) ^ (k - 1) * (-1 : ZMod (p ^ 2)) ^ k) *
            ((ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by ring
        _ = -((ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by rw [hs]; ring
    rw [sum_congr rfl hterm, sum_neg_distrib]; ring
  have h3p : (3 : ZMod (p ^ 2)) ^ p = 3 - (p : ZMod (p ^ 2)) *
      ((1 - ζ₃ ^ 2) * ∑ k ∈ Icc 1 (p - 1), ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2)) +
       (1 - ζ₃) * ∑ k ∈ Icc 1 (p - 1), (ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
    conv_lhs => rw [← h3_prod]
    rw [mul_pow, hm1_eq, hm2_eq]
    have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
    set A1 := ∑ k ∈ Icc 1 (p - 1), ζ₃ ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))
    set A2 := ∑ k ∈ Icc 1 (p - 1), (ζ₃ ^ 2) ^ k * (((k : ZMod p)⁻¹).val : ZMod (p ^ 2))
    calc ((1 - ζ₃) - (p : ZMod (p ^ 2)) * A1) * ((1 - ζ₃ ^ 2) - (p : ZMod (p ^ 2)) * A2)
        = (1 - ζ₃) * (1 - ζ₃ ^ 2) - (p : ZMod (p ^ 2)) * ((1 - ζ₃ ^ 2) * A1 + (1 - ζ₃) * A2) +
          (p : ZMod (p ^ 2)) ^ 2 * (A1 * A2) := by ring
      _ = 3 - (p : ZMod (p ^ 2)) * ((1 - ζ₃ ^ 2) * A1 + (1 - ζ₃) * A2) := by
          rw [h3_prod, hp2, zero_mul, add_zero]
  have hq3_sum :
      (1 - ωp ^ 2) * (∑ k ∈ Icc 1 (p - 1), ωp ^ k * (k : ZMod p)⁻¹) +
      (1 - ωp) * (∑ k ∈ Icc 1 (p - 1), (ωp ^ 2) ^ k * (k : ZMod p)⁻¹) =
      2 * Hmod p (2 * r) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    have hcoeff (k : ℕ) : (1 - ωp ^ 2) * ωp ^ k + (1 - ωp) * (ωp ^ 2) ^ k =
        if k % 3 = 0 then 3 else if k % 3 = 1 then -3 else 0 := by
      have hpow_mod (a : ℕ) : ωp ^ a = ωp ^ (a % 3) := by
        conv_lhs => rw [← Nat.div_add_mod a 3]
        rw [pow_add, pow_mul, hωp_cube, one_pow, one_mul]
      rw [← pow_mul, hpow_mod k, hpow_mod (2 * k)]
      have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hrem with h0 | h1 | h2
      · have h2k : (2 * k) % 3 = 0 := by omega
        simp only [h0, h2k, pow_zero, mul_one, ite_true]
        linear_combination -hωp_quad
      · have h2k : (2 * k) % 3 = 2 := by omega
        simp only [h1, h2k, pow_one, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true]
        linear_combination hωp_quad - 2 * hωp_cube
      · have h2k : (2 * k) % 3 = 1 := by omega
        simp only [h2, h2k, pow_one, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false]
        linear_combination -ωp * hωp_cube
    have h1 : ∀ k ∈ Icc 1 (p - 1),
        (1 - ωp ^ 2) * (ωp ^ k * (k : ZMod p)⁻¹) + (1 - ωp) * ((ωp ^ 2) ^ k * (k : ZMod p)⁻¹) =
        (if k % 3 = 0 then 3 * (k : ZMod p)⁻¹ else 0) -
        (if k % 3 = 1 then 3 * (k : ZMod p)⁻¹ else 0) := by
      intro k _
      have := hcoeff k
      have h2 : (1 - ωp ^ 2) * (ωp ^ k * (k : ZMod p)⁻¹) +
          (1 - ωp) * ((ωp ^ 2) ^ k * (k : ZMod p)⁻¹) =
          ((1 - ωp ^ 2) * ωp ^ k + (1 - ωp) * (ωp ^ 2) ^ k) * (k : ZMod p)⁻¹ := by ring
      rw [h2, this]
      split_ifs <;> first | omega | ring
    rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, ← sum_filter]
    have hT0 : ∑ k ∈ (Icc 1 (p - 1)).filter (fun k => k % 3 = 0), 3 * (k : ZMod p)⁻¹ =
        Hmod p (2 * r) := by
      dsimp only [Hmod]
      refine sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega
      · intro a ha b hb h; rw [mem_filter] at ha hb; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨3 * j, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, by omega⟩
      · intro k hk
        rw [mem_filter] at hk
        have hdvd : 3 ∣ k := Nat.dvd_of_mod_eq_zero hk.2
        obtain ⟨j, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left j (by decide), Nat.cast_mul, mul_inv]
        have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp (by have := hp.two_le; omega)
        simp [mul_inv_cancel_left₀ h3ne]
    have hT1 : ∑ k ∈ (Icc 1 (p - 1)).filter (fun k => k % 3 = 1), 3 * (k : ZMod p)⁻¹ =
        -Hmod p (2 * r) := by
      rw [← hT0, ← sum_neg_distrib]
      refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_filter, mem_Icc] at hk ⊢; omega
      · intro a ha b hb h; rw [mem_filter, mem_Icc] at ha hb; omega
      · intro j hj; rw [mem_filter, mem_Icc] at hj
        exact ⟨p - j, mem_filter.mpr ⟨mem_Icc.mpr (by omega), by omega⟩, by omega⟩
      · intro k hk
        rw [mem_filter, mem_Icc] at hk
        have hneg : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
          have : (p - k) + k = p := by omega
          have hz : (((p - k) + k : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
          push_cast at hz; linear_combination hz
        rw [hneg, inv_neg]; ring
    rw [hT0, hT1]; ring
  refine ⟨hharm_r, ?_⟩
  apply hu3.mul_left_cancel
  rw [← pow_succ', Nat.sub_add_cancel hp.pos, h3p]
  have hmul : (3 : ZMod (p ^ 2)) *
      (1 + (p : ZMod (p ^ 2)) * ((-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) =
      3 + (p : ZMod (p ^ 2)) *
        ((3 : ZMod (p ^ 2)) * ((-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
    ring
  rw [hmul, sub_eq_add_neg, ← mul_neg]
  congr 1
  apply p_mul_eq_of_mod_p
  simp only [map_neg, map_add, map_mul, map_sub, map_one, map_pow, map_sum, map_natCast,
    ZMod.natCast_zmod_val, map_ofNat]
  change -( (1 - ωp ^ 2) * ∑ k ∈ Icc 1 (p - 1), ωp ^ k * (k : ZMod p)⁻¹ +
            (1 - ωp) * ∑ k ∈ Icc 1 (p - 1), (ωp ^ 2) ^ k * (k : ZMod p)⁻¹ ) =
    3 * (-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r))
  rw [hq3_sum]
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp (by have := hp.two_le; omega)
  calc -(2 * Hmod p (2 * r)) = -2 * ((3 : ZMod p) * (3 : ZMod p)⁻¹) * Hmod p (2 * r) := by
        rw [mul_inv_cancel₀ h3ne, mul_one]; ring
    _ = 3 * (-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)) := by ring

/- Section 5: Babbage, Lucas, and matching SJ² with p * F(3r) mod p² -/

private lemma prod_Icc_p_add_mul {p n : ℕ} (hp : p.Prime) (hn : n < p) (c : ℤ) :
    ∏ i ∈ Icc 1 n, ((i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) =
      ((n ! : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((c : ZMod p) * Hmod p n).val) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
  induction n with
  | zero => simp [Hmod]
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, prod_insert (by simp), ih (by omega), Nat.factorial_succ, Nat.cast_mul]
    have h1 : (((n + 1 : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) *
        (((n ! : ℕ) : ZMod (p ^ 2)) * (1 + (p : ZMod (p ^ 2)) * ((c : ZMod p) * Hmod p n).val)) =
        (((n + 1 : ℕ) : ZMod (p ^ 2)) * ((n ! : ℕ) : ZMod (p ^ 2))) +
        (p : ZMod (p ^ 2)) *
          ((((n + 1 : ℕ) : ZMod (p ^ 2)) * ((n ! : ℕ) : ZMod (p ^ 2))) *
            ((c : ZMod p) * Hmod p n).val +
            ((n ! : ℕ) : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) := by
      set u := (((n + 1 : ℕ) : ZMod (p ^ 2)))
      set f := ((n ! : ℕ) : ZMod (p ^ 2))
      set h := (((c : ZMod p) * Hmod p n).val : ZMod (p ^ 2))
      calc (u + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) * (f * (1 + (p : ZMod (p ^ 2)) * h))
          = u * f + (p : ZMod (p ^ 2)) * ((u * f) * h + f * (c : ZMod (p ^ 2))) +
            (p : ZMod (p ^ 2)) ^ 2 * ((c : ZMod (p ^ 2)) * f * h) := by ring
        _ = u * f + (p : ZMod (p ^ 2)) * ((u * f) * h + f * (c : ZMod (p ^ 2))) := by
            rw [hp2, zero_mul, add_zero]
    rw [h1]
    conv_rhs => rw [mul_add, mul_one]
    congr 1
    rw [mul_left_comm]
    apply p_mul_eq_of_mod_p
    simp only [map_add, map_mul, map_natCast, map_intCast, ZMod.natCast_zmod_val]
    have hH : Hmod p (n + 1) = Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹ := by
      have hnot : n + 1 ∉ Icc 1 n := by simp
      rw [Hmod, Hmod, hIcc, sum_insert hnot, add_comm]
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    rw [hH]
    calc ((n + 1 : ℕ) : ZMod p) * (n ! : ZMod p) * ((c : ZMod p) * Hmod p n) +
          (n ! : ZMod p) * (c : ZMod p)
        = ((n + 1 : ℕ) : ZMod p) * (n ! : ZMod p) * ((c : ZMod p) * Hmod p n) +
          (((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹) * ((n ! : ZMod p) * (c : ZMod p)) := by
          rw [mul_inv_cancel₀ hn1_ne, one_mul]
      _ = ((n + 1 : ℕ) : ZMod p) * (n ! : ZMod p) *
          ((c : ZMod p) * (Hmod p n + ((n + 1 : ℕ) : ZMod p)⁻¹)) := by ring

private lemma babbage_mod_sq {p n k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hkn : k ≤ n) (hn : n < p) :
    ((n * p).choose (k * p) : ZMod (p ^ 2)) = (n.choose k : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  -- For any m < p, (m * p)! = p^m * m! * ∏_{a < m} ∏_{b=1}^{p-1} (a*p + b),
  -- and each inner product is ≡ (p - 1)! (mod p^2) since Hmod p (p - 1) = 0!
  have hblock (a : ℕ) :
      ∏ b ∈ Icc 1 (p - 1), ((a * p + b : ℕ) : ZMod (p ^ 2)) = (((p - 1)! : ℕ) : ZMod (p ^ 2)) := by
    have h1 : ∏ b ∈ Icc 1 (p - 1), ((a * p + b : ℕ) : ZMod (p ^ 2)) =
        ∏ b ∈ Icc 1 (p - 1), ((b : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((a : ℤ) : ZMod (p ^ 2))) := by
      apply prod_congr rfl; intro b _; push_cast; ring
    rw [h1, prod_Icc_p_add_mul hp (by omega) (a : ℤ)]
    have hH0 : Hmod p (p - 1) = 0 := by
      have := Hmod_refl hp (by omega) (k := 0) hp.pos
      simpa [Hmod] using this
    rw [hH0, mul_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero, mul_one]
  have hfac_split (m : ℕ) :
      ∃ Q : ℕ, (m * p)! = p ^ m * Q ∧
        (Q : ZMod (p ^ 2)) = ((m ! : ℕ) : ZMod (p ^ 2)) * (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ m := by
    induction m with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨Q, hQ, hQmod⟩ := ih
      refine ⟨Q * ((m + 1) * ∏ b ∈ Icc 1 (p - 1), (m * p + b)), ?_, ?_⟩
      · have hsplit : ((m + 1) * p)! =
            (m * p)! * ((m + 1) * p) * ∏ b ∈ Icc 1 (p - 1), (m * p + b) := by
          have hmp : (m + 1) * p = m * p + p := by ring
          have hp_pos := hp.pos
          have hIcc1 : Icc 1 ((m + 1) * p) =
              Icc 1 (m * p) ∪ insert ((m + 1) * p) (Icc (m * p + 1) ((m + 1) * p - 1)) := by
            ext i; simp only [mem_Icc, mem_union, mem_insert]; omega
          have hdisj : Disjoint (Icc 1 (m * p))
              (insert ((m + 1) * p) (Icc (m * p + 1) ((m + 1) * p - 1))) := by
            rw [disjoint_left]; intro i h1 h2
            rw [mem_Icc] at h1; simp only [mem_insert, mem_Icc] at h2; omega
          have hnot : (m + 1) * p ∉ Icc (m * p + 1) ((m + 1) * p - 1) := by
            simp only [mem_Icc]; omega
          rw [← prod_Icc_id ((m + 1) * p), hIcc1, prod_union hdisj,
            prod_insert hnot, prod_Icc_id (m * p)]
          have hbij : ∏ i ∈ Icc (m * p + 1) ((m + 1) * p - 1), i =
              ∏ b ∈ Icc 1 (p - 1), (m * p + b) := by
            refine prod_bij (fun i _ => i - m * p) ?_ ?_ ?_ ?_
            · intro i hi; rw [mem_Icc] at hi ⊢; omega
            · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
            · intro b hb; rw [mem_Icc] at hb
              exact ⟨m * p + b, mem_Icc.mpr (by omega), by omega⟩
            · intro i hi; rw [mem_Icc] at hi; omega
          rw [hbij]; ring
        rw [hsplit, hQ, pow_succ]; ring
      · simp only [Nat.cast_mul, Nat.cast_prod]
        rw [hQmod, hblock m, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
  obtain ⟨Qn, hQn, hQn_mod⟩ := hfac_split n
  obtain ⟨Qk, hQk, hQk_mod⟩ := hfac_split k
  obtain ⟨Qnk, hQnk, hQnk_mod⟩ := hfac_split (n - k)
  have hcho := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p hkn)
  rw [← Nat.sub_mul, hQn, hQk, hQnk] at hcho
  have hpow_eq : p ^ k * p ^ (n - k) = p ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  have hQ_eq : (n * p).choose (k * p) * Qk * Qnk = Qn := by
    have hmul : p ^ n * ((n * p).choose (k * p) * Qk * Qnk) = p ^ n * Qn := by
      calc p ^ n * ((n * p).choose (k * p) * Qk * Qnk)
          = (n * p).choose (k * p) * (p ^ k * Qk) * (p ^ (n - k) * Qnk) := by
            rw [← hpow_eq]; ring
        _ = p ^ n * Qn := hcho
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) hmul
  have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hQ_eq
  push_cast at hcast
  rw [hQn_mod, hQk_mod, hQnk_mod] at hcast
  have hcho_small := congrArg (Nat.cast (R := ZMod (p ^ 2)))
    (Nat.choose_mul_factorial_mul_factorial hkn)
  push_cast at hcho_small
  have hu1 : IsUnit (((k ! : ℕ) : ZMod (p ^ 2)) * (((n - k)! : ℕ) : ZMod (p ^ 2))) :=
    (isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_factorial_zmod_sq hp (by omega))
  have hu2 : IsUnit ((((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ n) :=
    (isUnit_factorial_zmod_sq hp (by omega)).pow n
  apply (hu1.mul hu2).mul_right_cancel
  have hpow_f : ((((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ k) *
      ((((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ (n - k)) =
      ((((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  calc ((n * p).choose (k * p) : ZMod (p ^ 2)) *
        ((((k ! : ℕ) : ZMod (p ^ 2)) * (((n - k)! : ℕ) : ZMod (p ^ 2))) *
          (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ n)
      = ((n * p).choose (k * p) : ZMod (p ^ 2)) *
        (((k ! : ℕ) : ZMod (p ^ 2)) * (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ k) *
        ((((n - k)! : ℕ) : ZMod (p ^ 2)) * (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ (n - k)) := by
          rw [← hpow_f]; ring
    _ = ((n ! : ℕ) : ZMod (p ^ 2)) * (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ n := hcast
    _ = ((n.choose k : ZMod (p ^ 2)) * ((k ! : ℕ) : ZMod (p ^ 2)) *
          (((n - k)! : ℕ) : ZMod (p ^ 2))) * (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ n := by
          rw [← hcho_small]
    _ = _ := by ring

private lemma choose_np_ap_add_b_mod_sq {p n a b : ℕ} (hp : p.Prime)
    (hn : n < p) (ha : a < n) (hb1 : 1 ≤ b) (hbp : b < p) :
    ((n * p).choose (a * p + b) : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (b - 1) *
        ((n - 1).choose a : ZMod (p ^ 2))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnat : (n * p).choose (a * p + b) * (a * p + b) =
      (n * p) * (n * p - 1).choose (a * p + b - 1) := by
    have := Nat.add_one_mul_choose_eq (n * p - 1) (a * p + b - 1)
    rw [show n * p - 1 + 1 = n * p by
        have := Nat.mul_pos (by omega : 0 < n) hp.pos; omega,
      show a * p + b - 1 + 1 = a * p + b by omega] at this
    exact this.symm
  have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
  push_cast at hcast
  -- Note p divides (n * p).choose (a * p + b), so a * p * choose = 0 in ZMod (p ^ 2)!
  have hp_dvd : p ∣ (n * p).choose (a * p + b) := by
    have h0 : ((n * p).choose (a * p + b) : ZMod p) = 0 := by
      have hluc := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (Choose.choose_modEq_choose_mod_mul_choose_div (n := n * p) (k := a * p + b) (p := p))
      rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hbp,
        Nat.choose_eq_zero_of_lt hb1] at hluc
      simpa using hluc
    exact (ZMod.natCast_eq_zero_iff _ p).mp h0
  obtain ⟨c, hc⟩ := hp_dvd
  have hkill : ((n * p).choose (a * p + b) : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
    rw [hc, Nat.cast_mul]
    have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
    calc ((p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) * ((a : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
        = (p : ZMod (p ^ 2)) ^ 2 * ((c : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) := by ring
      _ = 0 := by rw [hp2, zero_mul]
  have hsimp : ((n * p).choose (a * p + b) : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ((n : ZMod (p ^ 2)) * ((n * p - 1).choose (a * p + b - 1) : ZMod (p ^ 2))) := by
    linear_combination hcast - hkill
  rw [hsimp]
  apply p_mul_eq_of_mod_p
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
  -- Apply Lucas to C(n*p - 1, a*p + b - 1) mod p
  have hluc := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div (n := (n - 1) * p + (p - 1))
      (k := a * p + (b - 1)) (p := p))
  have heq1 : (n - 1) * p + (p - 1) = n * p - 1 := by
    have : (n - 1 + 1) * p = n * p := by congr 1; omega
    have hpos := hp.pos
    rw [Nat.add_mul, one_mul] at this
    omega
  have heq2 : a * p + (b - 1) = a * p + b - 1 := by omega
  rw [heq1, heq2] at hluc
  have hdiv1 : (n * p - 1) / p = n - 1 := by
    rw [← heq1, Nat.mul_comm (n - 1) p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod1 : (n * p - 1) % p = p - 1 := by
    rw [← heq1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (a * p + b - 1) / p = a := by
    rw [← heq2, Nat.mul_comm a p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod2 : (a * p + b - 1) % p = b - 1 := by
    rw [← heq2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hdiv1, hmod1, hdiv2, hmod2] at hluc
  simp only [Int.cast_mul, Int.cast_natCast] at hluc
  have hpm1 : ((p - 1).choose (b - 1) : ZMod p) = (-1 : ZMod p) ^ (b - 1) := by
    have hfac : (((b - 1)! : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd; have := hp.dvd_factorial.mp hd; omega
    apply mul_right_cancel₀ hfac
    have hprod : ∀ j : ℕ, j < p → ((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p) =
        (-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hnat2 := Nat.choose_succ_right_eq (p - 1) j
        have hq : ((p - 1).choose (j + 1) : ZMod p) * ((j + 1 : ℕ) : ZMod p) =
            ((p - 1).choose j : ZMod p) * ((p - 1 - j : ℕ) : ZMod p) := by
          have hc := congrArg (Nat.cast (R := ZMod p)) hnat2
          simpa [Nat.cast_mul] using hc
        have hsub : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
          have : (p - 1 - j) + (j + 1) = p := by omega
          have hz : (((p - 1 - j) + (j + 1) : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
          rw [Nat.cast_add] at hz; linear_combination hz
        rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, hq, hsub]
        calc ((p - 1).choose j : ZMod p) * -((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)
            = -((j + 1 : ℕ) : ZMod p) * (((p - 1).choose j : ZMod p) * ((j ! : ℕ) : ZMod p)) := by ring
          _ = -((j + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ j * ((j ! : ℕ) : ZMod p)) := by
              rw [ih (by omega)]
          _ = (-1 : ZMod p) ^ (j + 1) * (((j + 1 : ℕ) : ZMod p) * ((j ! : ℕ) : ZMod p)) := by
              rw [pow_succ]; ring
    exact hprod (b - 1) (by omega)
  rw [hluc, hpm1]; ring

private lemma teichmuller_power_sum {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ p) ^ M =
      if (p - 1) ∣ M then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases hdvd : (p - 1) ∣ M
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have h1 : ∀ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ p) ^ ((p - 1) * q) = 1 := by
      intro t ht; rw [mem_Ico] at ht
      have hnd : ¬ p ∣ t := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      rw [pow_mul, teichmuller_pow_p_sub_one hp hnd, one_pow]
    rw [sum_congr rfl h1, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    let g0 : ℕ := (g : ZMod p).val
    let γ : ZMod (p ^ 2) := (g0 : ZMod (p ^ 2)) ^ p
    have hγM_ne : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (γ ^ M - 1) ≠ 0 := by
      intro h0
      have h1 : (g : ZMod p) ^ M = 1 := by
        have hc : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (γ ^ M) = 1 := by
          rw [map_sub, map_one, sub_eq_zero] at h0; exact h0
        dsimp only [γ, g0] at hc
        rw [map_pow, map_pow, map_natCast, ZMod.natCast_zmod_val, ZMod.pow_card] at hc
        exact hc
      have h2 : g ^ M = 1 := Units.ext (by simpa using h1)
      have h3 := orderOf_dvd_of_pow_eq_one h2
      rw [hord] at h3
      exact hdvd h3
    have hunit : IsUnit (γ ^ M - 1) := by
      have hnd : ¬ p ∣ (γ ^ M - 1).val := by
        intro hd; apply hγM_ne
        rw [← zmod_castHom_val]; exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
      simpa [ZMod.natCast_zmod_val] using isUnit_of_not_dvd_zmod_sq hp hnd
    apply hunit.mul_left_cancel
    rw [mul_zero]
    have hshift : γ ^ M * ∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ p) ^ M =
        ∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ p) ^ M := by
      rw [mul_sum]
      refine sum_bij (fun t _ => ((g : ZMod p) * (t : ZMod p)).val) ?_ ?_ ?_ ?_
      · intro t ht
        rw [mem_Ico] at ht ⊢
        have htne : (t : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        have hne : (g : ZMod p) * (t : ZMod p) ≠ 0 := mul_ne_zero g.ne_zero htne
        have hval0 : ((g : ZMod p) * (t : ZMod p)).val ≠ 0 := fun h =>
          hne (by rw [← ZMod.natCast_zmod_val ((g : ZMod p) * (t : ZMod p)), h]; simp)
        have hlt := ZMod.val_lt ((g : ZMod p) * (t : ZMod p))
        omega
      · intro a ha b hb h
        rw [mem_Ico] at ha hb
        have heq := ZMod.val_injective p h
        have hab : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ g.ne_zero heq
        have := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] at this
      · intro u hu
        rw [mem_Ico] at hu
        let v := ((g : ZMod p)⁻¹ * (u : ZMod p)).val
        have hune : (u : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        have hvne : (g : ZMod p)⁻¹ * (u : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero g.ne_zero) hune
        have hv0 : v ≠ 0 := fun h =>
          hvne (by dsimp only [v] at h; rw [← ZMod.natCast_zmod_val ((g : ZMod p)⁻¹ * (u : ZMod p)), h]; simp)
        have hvlt := ZMod.val_lt ((g : ZMod p)⁻¹ * (u : ZMod p))
        refine ⟨v, mem_Ico.mpr (by omega), ?_⟩
        dsimp only [v]
        rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ g.ne_zero, one_mul,
          ZMod.val_natCast_of_lt hu.2]
      · intro t _
        rw [← mul_pow]
        congr 1
        dsimp only [γ, g0]
        rw [← mul_pow]
        apply pow_p_congr_mod_sq hp
        simp [map_mul, map_natCast, ZMod.natCast_zmod_val]
    linear_combination hshift

private lemma SJ_eval_mod_sq {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : p = 6 * r + 1) :
    let SJ : ZMod (p ^ 2) := ∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ (3 * r * p)) *
      (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p))
    let dJ : ZMod p := (6 : ZMod p)⁻¹ * (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r))
    SJ = (-1 : ZMod (p ^ 2)) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod (p ^ 2)) *
      (1 + (p : ZMod (p ^ 2)) * (dJ.val : ZMod (p ^ 2))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro SJ dJ
  have hr_pos : 1 ≤ r := by omega
  -- Replace (1 - t)^(4rp) by (1 - t^p)^(4rp)
  have hSJ_u : SJ = ∑ t ∈ Ico 1 p,
      ((t : ZMod (p ^ 2)) ^ p) ^ (3 * r) * (1 - (t : ZMod (p ^ 2)) ^ p) ^ (4 * r * p) := by
    apply sum_congr rfl
    intro t _
    congr 1
    · rw [← pow_mul, mul_comm]
    · have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2))) =
          ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
            (1 - (t : ZMod (p ^ 2)) ^ p) := by
        simp [map_sub, map_one, map_pow, map_natCast, map_intCast, ZMod.pow_card]
      have hp_eq := pow_p_congr_mod_sq hp hcast
      calc (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2))) ^ (4 * r * p)
          = ((((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2))) ^ p) ^ (4 * r) := by
            rw [← pow_mul, mul_comm]
        _ = ((1 - (t : ZMod (p ^ 2)) ^ p) ^ p) ^ (4 * r) := by rw [hp_eq]
        _ = (1 - (t : ZMod (p ^ 2)) ^ p) ^ (4 * r * p) := by rw [← pow_mul, mul_comm]
  -- Binomial expansion of (1 - u)^(4rp)
  have hexp : SJ = ∑ k ∈ range (4 * r * p + 1),
      (-1 : ZMod (p ^ 2)) ^ k * ((4 * r * p).choose k : ZMod (p ^ 2)) *
        (if (p - 1) ∣ (3 * r + k) then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0) := by
    rw [hSJ_u]
    have hinner : ∀ t ∈ Ico 1 p,
        ((t : ZMod (p ^ 2)) ^ p) ^ (3 * r) * (1 - (t : ZMod (p ^ 2)) ^ p) ^ (4 * r * p) =
        ∑ k ∈ range (4 * r * p + 1),
          (-1 : ZMod (p ^ 2)) ^ k * ((4 * r * p).choose k : ZMod (p ^ 2)) *
            ((t : ZMod (p ^ 2)) ^ p) ^ (3 * r + k) := by
      intro t _
      set u := (t : ZMod (p ^ 2)) ^ p
      rw [sub_eq_add_neg, add_comm 1 (-u), add_pow, mul_sum]
      apply sum_congr rfl
      intro k _
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
      ring
    rw [sum_congr rfl hinner, sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum, teichmuller_power_sum hp (3 * r + k)]
  -- Identify the exact k ∈ [0, 4rp] with 6r ∣ (3r + k)
  let Kset : Finset ℕ := (range (4 * r * p + 1)).filter (fun k => (p - 1) ∣ (3 * r + k))
  have hKset : Kset = insert (3 * r * p)
      (((range (3 * r)).image (fun a => a * p + (3 * r - a))) ∪
       ((Ico (3 * r) (4 * r)).image (fun a => a * p + (9 * r - a)))) := by
    ext k
    simp only [Kset, mem_filter, mem_range, mem_insert, mem_union, mem_image, mem_Ico]
    constructor
    · rintro ⟨hk, hdvd⟩
      have h6r : 6 * r = p - 1 := by omega
      rw [← h6r] at hdvd
      by_cases htop : k = 4 * r * p
      · subst htop
        exfalso
        obtain ⟨q, hq⟩ := hdvd
        rw [hr] at hq
        have hq_cases : q ≤ 4 * r + 1 ∨ 4 * r + 2 ≤ q := by omega
        rcases hq_cases with h | h <;> nlinarith
      · let a := k / p
        let b := k % p
        have hka : k = a * p + b := by
          have := Nat.div_add_mod k p; rw [mul_comm] at this; exact this.symm
        have ha_lt : a < 4 * r := by
          have hk_lt : k < p * (4 * r) := by rw [mul_comm]; omega
          exact Nat.div_lt_of_lt_mul hk_lt
        have hb_lt : b < p := Nat.mod_lt k hp.pos
        have hdiv_ab : 6 * r ∣ (3 * r + a + b) := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hka, hr] at hq
          have hle : a ≤ q := by
            by_contra hlt; push Not at hlt; nlinarith
          refine ⟨q - a, ?_⟩
          zify [hle] at hq ⊢; linarith
        by_cases hb0 : b = 0
        · left
          obtain ⟨q, hq⟩ := hdiv_ab
          have hq1 : q = 1 := by
            have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
            rcases this with rfl | rfl | h2
            · exfalso; nlinarith
            · rfl
            · exfalso; nlinarith
          have ha3 : a = 3 * r := by rw [hq1, hb0] at hq; omega
          rw [hka, ha3, hb0, add_zero]
        · right
          obtain ⟨q, hq⟩ := hdiv_ab
          have hq12 : q = 1 ∨ q = 2 := by
            have : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
            rcases this with rfl | rfl | rfl | h3
            · exfalso; nlinarith
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exfalso; nlinarith
          rcases hq12 with rfl | rfl
          · left; exact ⟨a, by omega, by omega⟩
          · right; exact ⟨a, by omega, by omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · refine ⟨by nlinarith, ⟨3 * r + 1, ?_⟩⟩
        rw [show p - 1 = 6 * r by omega, hr]; ring
      · have hle_sub : 3 * r - a ≤ 3 * r := Nat.sub_le _ _
        refine ⟨by nlinarith, ⟨a + 1, ?_⟩⟩
        rw [show p - 1 = 6 * r by omega, hr]
        have hle : a ≤ 3 * r := by omega
        zify [hle]; ring
      · have hle_sub : 9 * r - a ≤ 6 * r := by omega
        refine ⟨by nlinarith, ⟨a + 2, ?_⟩⟩
        rw [show p - 1 = 6 * r by omega, hr]
        have hle : a ≤ 9 * r := by omega
        zify [hle]; ring
  have hexp_ite : ∑ k ∈ range (4 * r * p + 1),
      (-1 : ZMod (p ^ 2)) ^ k * ((4 * r * p).choose k : ZMod (p ^ 2)) *
        (if (p - 1) ∣ (3 * r + k) then ((p - 1 : ℕ) : ZMod (p ^ 2)) else 0) =
      ∑ k ∈ range (4 * r * p + 1),
        if (p - 1) ∣ (3 * r + k) then
          (-1 : ZMod (p ^ 2)) ^ k * ((4 * r * p).choose k : ZMod (p ^ 2)) *
            ((p - 1 : ℕ) : ZMod (p ^ 2))
        else 0 := by
    apply sum_congr rfl; intro k _; split_ifs <;> ring
  rw [hexp, hexp_ite, ← sum_filter]
  have hdisj1 : 3 * r * p ∉
      ((range (3 * r)).image (fun a => a * p + (3 * r - a))) ∪
      ((Ico (3 * r) (4 * r)).image (fun a => a * p + (9 * r - a))) := by
    simp only [mem_union, mem_image, mem_range, mem_Ico, not_or, not_exists, not_and]
    constructor
    · intro a ha heq
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · intro a ha heq
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  have hdisj2 : Disjoint ((range (3 * r)).image (fun a => a * p + (3 * r - a)))
      ((Ico (3 * r) (4 * r)).image (fun a => a * p + (9 * r - a))) := by
    rw [disjoint_left]
    intro k h1 h2
    obtain ⟨a1, ha1, rfl⟩ := mem_image.mp h1
    obtain ⟨a2, ha2, heq⟩ := mem_image.mp h2
    rw [mem_range] at ha1; rw [mem_Ico] at ha2
    have hmod1 : (a1 * p + (3 * r - a1)) / p = a1 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod2 : (a2 * p + (9 * r - a2)) / p = a2 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have := congrArg (· / p) heq
    rw [hmod1, hmod2] at this; omega
  have hinj1 : Set.InjOn (fun a => a * p + (3 * r - a)) (range (3 * r) : Set ℕ) := by
    intro a1 ha1 a2 ha2 heq
    simp only [mem_coe, mem_range] at ha1 ha2
    have h1 : (a1 * p + (3 * r - a1)) / p = a1 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : (a2 * p + (3 * r - a2)) / p = a2 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have := congrArg (· / p) heq; rwa [h1, h2] at this
  have hinj2 : Set.InjOn (fun a => a * p + (9 * r - a)) (Ico (3 * r) (4 * r) : Set ℕ) := by
    intro a1 ha1 a2 ha2 heq
    simp only [mem_coe, mem_Ico] at ha1 ha2
    have h1 : (a1 * p + (9 * r - a1)) / p = a1 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have h2 : (a2 * p + (9 * r - a2)) / p = a2 := by
      rw [mul_comm, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero]
    have := congrArg (· / p) heq; rwa [h1, h2] at this
  have hKeq : ∑ k ∈ Kset,
      (-1 : ZMod (p ^ 2)) ^ k * ((4 * r * p).choose k : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ (3 * r * p) * ((4 * r * p).choose (3 * r * p) : ZMod (p ^ 2)) *
        ((p - 1 : ℕ) : ZMod (p ^ 2)) +
      (∑ a ∈ range (3 * r),
        (-1 : ZMod (p ^ 2)) ^ (a * p + (3 * r - a)) *
          ((4 * r * p).choose (a * p + (3 * r - a)) : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2))) +
      (∑ a ∈ Ico (3 * r) (4 * r),
        (-1 : ZMod (p ^ 2)) ^ (a * p + (9 * r - a)) *
          ((4 * r * p).choose (a * p + (9 * r - a)) : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2))) := by
    rw [hKset, sum_insert hdisj1, sum_union hdisj2, sum_image hinj1, sum_image hinj2, add_assoc]
  rw [show (range (4 * r * p + 1)).filter (fun k => (p - 1) ∣ (3 * r + k)) = Kset from rfl, hKeq]
  -- Simplify main term via Babbage
  have hmain : (-1 : ZMod (p ^ 2)) ^ (3 * r * p) *
      ((4 * r * p).choose (3 * r * p) : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) =
      (-1 : ZMod (p ^ 2)) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod (p ^ 2)) *
        (1 - (p : ZMod (p ^ 2))) := by
    rw [babbage_mod_sq hp hp3 (by omega : 3 * r ≤ 4 * r) (by omega : 4 * r < p)]
    have hsign : (-1 : ZMod (p ^ 2)) ^ (3 * r * p) = (-1 : ZMod (p ^ 2)) ^ (3 * r) := by
      have hodd : Odd p := by rw [hr]; exact ⟨3 * r, by ring⟩
      rw [mul_comm (3 * r) p, pow_mul, Odd.neg_one_pow hodd]
    have hpm1 : ((p - 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) - 1 := by
      have := Nat.cast_sub (R := ZMod (p ^ 2)) hp.pos
      simpa using this
    rw [hsign, hpm1, pow_succ]; ring
  -- Helper to rewrite each b-term as p * (...)
  have hterm_p (a b : ℕ) (ha : a < 4 * r) (hb1 : 1 ≤ b) (hbp : b < p) :
      (-1 : ZMod (p ^ 2)) ^ (a * p + b) * ((4 * r * p).choose (a * p + b) : ZMod (p ^ 2)) *
        ((p - 1 : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) *
        ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
          (b : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
    have hub : IsUnit (b : ZMod (p ^ 2)) := isUnit_of_not_dvd_zmod_sq hp (fun hd => by
      have := Nat.le_of_dvd (by omega) hd; omega)
    apply hub.mul_right_cancel
    have hcb := choose_np_ap_add_b_mod_sq hp (by omega : 4 * r < p) ha hb1 hbp
    have hrearr :
        ((-1 : ZMod (p ^ 2)) ^ (a * p + b) * ((4 * r * p).choose (a * p + b) : ZMod (p ^ 2)) *
          ((p - 1 : ℕ) : ZMod (p ^ 2))) * (b : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) *
          ((-1 : ZMod (p ^ 2)) ^ (a * p + b) * ((p - 1 : ℕ) : ZMod (p ^ 2)) *
            ((4 * r : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (b - 1) *
              ((4 * r - 1).choose a : ZMod (p ^ 2)))) := by
      calc _ = (-1 : ZMod (p ^ 2)) ^ (a * p + b) * ((p - 1 : ℕ) : ZMod (p ^ 2)) *
              (((4 * r * p).choose (a * p + b) : ZMod (p ^ 2)) * (b : ZMod (p ^ 2))) := by ring
        _ = (-1 : ZMod (p ^ 2)) ^ (a * p + b) * ((p - 1 : ℕ) : ZMod (p ^ 2)) *
              ((p : ZMod (p ^ 2)) * ((4 * r : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ (b - 1) *
                ((4 * r - 1).choose a : ZMod (p ^ 2)))) := by rw [hcb]; push_cast; ring
        _ = _ := by ring
    rw [hrearr, mul_assoc (p : ZMod (p ^ 2))]
    apply p_mul_eq_of_mod_p
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat, ZMod.natCast_zmod_val]
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have : (p - 1) + 1 = p := by omega
      have hz : (((p - 1) + 1 : ℕ) : ZMod p) = 0 := by rw [this]; exact ZMod.natCast_self p
      push_cast at hz; linear_combination hz
    have hodd : Odd p := by rw [hr]; exact ⟨3 * r, by ring⟩
    have hsign : (-1 : ZMod p) ^ (a * p + b) * (-1) * (-1 : ZMod p) ^ (b - 1) = (-1 : ZMod p) ^ a := by
      rw [pow_add, mul_comm a p, pow_mul, Odd.neg_one_pow hodd]
      have hb2 : (-1 : ZMod p) ^ b * (-1) * (-1 : ZMod p) ^ (b - 1) = 1 := by
        calc (-1 : ZMod p) ^ b * (-1) * (-1 : ZMod p) ^ (b - 1)
            = (-1 : ZMod p) ^ (b + 1 + (b - 1)) := by rw [pow_add, pow_add, pow_one]
          _ = (-1 : ZMod p) ^ (2 * b) := by congr 1; omega
          _ = 1 := by rw [pow_mul]; norm_num
      calc (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ b * (-1) * (-1 : ZMod p) ^ (b - 1)
          = (-1 : ZMod p) ^ a * ((-1 : ZMod p) ^ b * (-1) * (-1 : ZMod p) ^ (b - 1)) := by ring
        _ = (-1 : ZMod p) ^ a := by rw [hb2, mul_one]
    have hbne : (b : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    rw [hpm1]
    calc (-1 : ZMod p) ^ (a * p + b) * (-1) *
          (4 * (r : ZMod p) * (-1 : ZMod p) ^ (b - 1) * ((4 * r - 1).choose a : ZMod p))
        = ((-1 : ZMod p) ^ (a * p + b) * (-1) * (-1 : ZMod p) ^ (b - 1)) *
          (4 * (r : ZMod p) * ((4 * r - 1).choose a : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ a * (4 * (r : ZMod p) * ((4 * r - 1).choose a : ZMod p)) := by rw [hsign]
      _ = (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
          ((b : ZMod p)⁻¹ * (b : ZMod p)) := by rw [inv_mul_cancel₀ hbne, mul_one]; ring
      _ = _ := by ring
  rw [hmain]
  have hs1 : ∑ a ∈ range (3 * r),
      (-1 : ZMod (p ^ 2)) ^ (a * p + (3 * r - a)) *
        ((4 * r * p).choose (a * p + (3 * r - a)) : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ∑ a ∈ range (3 * r),
        ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
          ((3 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
    rw [mul_sum]
    apply sum_congr rfl; intro a ha; rw [mem_range] at ha
    exact hterm_p a (3 * r - a) (by omega) (by omega) (by omega)
  have hs2 : ∑ a ∈ Ico (3 * r) (4 * r),
      (-1 : ZMod (p ^ 2)) ^ (a * p + (9 * r - a)) *
        ((4 * r * p).choose (a * p + (9 * r - a)) : ZMod (p ^ 2)) * ((p - 1 : ℕ) : ZMod (p ^ 2)) =
      (p : ZMod (p ^ 2)) * ∑ a ∈ Ico (3 * r) (4 * r),
        ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
          ((9 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2))) := by
    rw [mul_sum]
    apply sum_congr rfl; intro a ha; rw [mem_Ico] at ha
    exact hterm_p a (9 * r - a) (by omega) (by omega) (by omega)
  rw [hs1, hs2]
  set base : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod (p ^ 2))
  have hgoal_rearr :
      base * (1 - (p : ZMod (p ^ 2))) +
        (p : ZMod (p ^ 2)) *
          ∑ a ∈ range (3 * r),
            ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
              ((3 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2))) +
        (p : ZMod (p ^ 2)) *
          ∑ a ∈ Ico (3 * r) (4 * r),
            ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
              ((9 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2))) =
      base + (p : ZMod (p ^ 2)) *
        (-base +
          (∑ a ∈ range (3 * r),
            ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
              ((3 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2)))) +
          (∑ a ∈ Ico (3 * r) (4 * r),
            ((((-1 : ZMod p) ^ a * (4 * r : ZMod p) * ((4 * r - 1).choose a : ZMod p) *
              ((9 * r - a : ℕ) : ZMod p)⁻¹).val : ZMod (p ^ 2))))) := by
    ring
  rw [hgoal_rearr]
  conv_rhs => rw [mul_add, mul_one, mul_left_comm]
  congr 1
  apply p_mul_eq_of_mod_p
  simp only [map_add, map_neg, map_mul, map_sum, map_pow, map_one, map_natCast,
    ZMod.natCast_zmod_val, base]
  -- Now everything is in ZMod p!
  -- Compute sum1 + sum2 in ZMod p using binom_harm_B_mod_p!
  have h1_mod : ∑ a ∈ range (3 * r),
      (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
        ((3 * r - a : ℕ) : ZMod p)⁻¹ =
      (∑ a ∈ range (3 * r), (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p)) +
      (r : ZMod p) * ∑ a ∈ range (3 * r),
        (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹ := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a ha; rw [mem_range] at ha
    have hnat : 4 * r * (4 * r - 1).choose a = (4 * r - a) * (4 * r).choose a := by
      have h1 := Nat.choose_succ_right_eq (4 * r) a
      have h2 := Nat.add_one_mul_choose_eq (4 * r - 1) a
      rw [show 4 * r - 1 + 1 = 4 * r by omega] at h2
      linarith
    have hq : (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) =
        ((4 * r - a : ℕ) : ZMod p) * ((4 * r).choose a : ZMod p) := by
      have hc := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_mul] using hc
    have h4ra : ((4 * r - a : ℕ) : ZMod p) = ((3 * r - a : ℕ) : ZMod p) + (r : ZMod p) := by
      have h : 4 * r - a = (3 * r - a) + r := by omega
      have hc := congrArg (Nat.cast (R := ZMod p)) h
      simpa [Nat.cast_add] using hc
    have hne : ((3 * r - a : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    calc (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
          ((3 * r - a : ℕ) : ZMod p)⁻¹
        = (-1 : ZMod p) ^ a * ((4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p)) *
          ((3 * r - a : ℕ) : ZMod p)⁻¹ := by ring
      _ = (-1 : ZMod p) ^ a * ((((3 * r - a : ℕ) : ZMod p) + (r : ZMod p)) *
            ((4 * r).choose a : ZMod p)) * ((3 * r - a : ℕ) : ZMod p)⁻¹ := by rw [hq, h4ra]
      _ = (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) *
            (((3 * r - a : ℕ) : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹) +
          (r : ZMod p) * ((-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) *
            ((3 * r - a : ℕ) : ZMod p)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]
  have h2_mod : ∑ a ∈ Ico (3 * r) (4 * r),
      (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
        ((9 * r - a : ℕ) : ZMod p)⁻¹ =
      (∑ c ∈ Icc (3 * r + 1) (4 * r), (-1 : ZMod p) ^ c * ((4 * r).choose c : ZMod p)) +
      (3 * (r : ZMod p)) * ∑ j ∈ Icc 1 r,
        (-1 : ZMod p) ^ (3 * r + j) * ((4 * r).choose (3 * r + j) : ZMod p) * (j : ZMod p)⁻¹ := by
    have hshift : ∑ a ∈ Ico (3 * r) (4 * r),
        (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
          ((9 * r - a : ℕ) : ZMod p)⁻¹ =
        ∑ c ∈ Icc (3 * r + 1) (4 * r),
          ((-1 : ZMod p) ^ c * ((4 * r).choose c : ZMod p) +
          (3 * (r : ZMod p)) * ((-1 : ZMod p) ^ c * ((4 * r).choose c : ZMod p) *
            ((c - 3 * r : ℕ) : ZMod p)⁻¹)) := by
      refine sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_Ico] at ha; rw [mem_Icc]; omega
      · intro a1 _ a2 _ h; omega
      · intro c hc; rw [mem_Icc] at hc; exact ⟨c - 1, mem_Ico.mpr (by omega), by omega⟩
      · intro a ha
        rw [mem_Ico] at ha
        have hnat : 4 * r * (4 * r - 1).choose a = (a + 1) * (4 * r).choose (a + 1) := by
          have := Nat.add_one_mul_choose_eq (4 * r - 1) a
          rw [show 4 * r - 1 + 1 = 4 * r by omega] at this
          linarith
        have hq : (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) =
            ((a + 1 : ℕ) : ZMod p) * ((4 * r).choose (a + 1) : ZMod p) := by
          have hc := congrArg (Nat.cast (R := ZMod p)) hnat
          simpa [Nat.cast_mul] using hc
        have h9r : ((9 * r - a : ℕ) : ZMod p) = -(((a + 1 - 3 * r : ℕ) : ZMod p)) := by
          have : (9 * r - a) + (a + 1 - 3 * r) = p := by omega
          have hz : (((9 * r - a) + (a + 1 - 3 * r) : ℕ) : ZMod p) = 0 := by
            rw [this]; exact ZMod.natCast_self p
          rw [Nat.cast_add] at hz; linear_combination hz
        have hca : ((a + 1 : ℕ) : ZMod p) = ((a + 1 - 3 * r : ℕ) : ZMod p) + 3 * (r : ZMod p) := by
          have h : a + 1 = (a + 1 - 3 * r) + 3 * r := by omega
          have hc := congrArg (Nat.cast (R := ZMod p)) h
          simpa [Nat.cast_add, Nat.cast_mul] using hc
        have hne : ((a + 1 - 3 * r : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        rw [h9r, inv_neg, pow_succ]
        calc (-1 : ZMod p) ^ a * (4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p) *
              -(((a + 1 - 3 * r : ℕ) : ZMod p)⁻¹)
            = (-1 : ZMod p) ^ a * (-1) *
              ((4 * (r : ZMod p)) * ((4 * r - 1).choose a : ZMod p)) *
              ((a + 1 - 3 * r : ℕ) : ZMod p)⁻¹ := by ring
          _ = (-1 : ZMod p) ^ a * (-1) *
              ((((a + 1 - 3 * r : ℕ) : ZMod p) + 3 * (r : ZMod p)) *
                ((4 * r).choose (a + 1) : ZMod p)) *
              ((a + 1 - 3 * r : ℕ) : ZMod p)⁻¹ := by rw [hq, hca]
          _ = (-1 : ZMod p) ^ a * (-1) * ((4 * r).choose (a + 1) : ZMod p) *
                (((a + 1 - 3 * r : ℕ) : ZMod p) * ((a + 1 - 3 * r : ℕ) : ZMod p)⁻¹) +
              (3 * (r : ZMod p)) *
                ((-1 : ZMod p) ^ a * (-1) * ((4 * r).choose (a + 1) : ZMod p) *
                  ((a + 1 - 3 * r : ℕ) : ZMod p)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]
    rw [hshift, sum_add_distrib, ← mul_sum]
    congr 2
    refine sum_bij (fun c _ => c - 3 * r) ?_ ?_ ?_ ?_
    · intro c hc; rw [mem_Icc] at hc ⊢; omega
    · intro c1 hc1 c2 hc2 h; rw [mem_Icc] at hc1 hc2; omega
    · intro j hj; rw [mem_Icc] at hj; exact ⟨3 * r + j, mem_Icc.mpr (by omega), by omega⟩
    · intro c hc; rw [mem_Icc] at hc; rw [show 3 * r + (c - 3 * r) = c by omega]
  have hbinom_zero :
      (∑ a ∈ range (3 * r), (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p)) +
      (∑ c ∈ Icc (3 * r + 1) (4 * r), (-1 : ZMod p) ^ c * ((4 * r).choose c : ZMod p)) =
      (-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) := by
    have h0 : (0 : ZMod p) = ((-1 : ZMod p) + 1) ^ (4 * r) := by
      rw [neg_add_cancel, zero_pow (by omega)]
    rw [add_pow] at h0
    have hsplit : range (4 * r + 1) =
        insert (3 * r) (range (3 * r) ∪ Icc (3 * r + 1) (4 * r)) := by
      ext k; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (range (3 * r)) (Icc (3 * r + 1) (4 * r)) := by
      rw [disjoint_left]; intro k h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
    have hnot : 3 * r ∉ range (3 * r) ∪ Icc (3 * r + 1) (4 * r) := by simp
    rw [hsplit, sum_insert hnot, sum_union hdisj] at h0
    have hclean (S : Finset ℕ) :
        ∑ k ∈ S, (-1 : ZMod p) ^ k * (1 : ZMod p) ^ (4 * r - k) * ((4 * r).choose k : ZMod p) =
        ∑ k ∈ S, (-1 : ZMod p) ^ k * ((4 * r).choose k : ZMod p) := by
      apply sum_congr rfl; intro k _; simp
    rw [one_pow, mul_one, hclean, hclean] at h0
    rw [pow_succ]; linear_combination -h0
  -- Evaluate the two harmonic sums via binom_harm_B_mod_p!
  have hA : ∑ a ∈ range (3 * r),
      (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹ =
      (-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) *
        (Hmod p (4 * r) - Hmod p r) := by
    have hbij : ∑ a ∈ range (3 * r),
        (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹ =
        (-1 : ZMod p) ^ (3 * r + 1) *
          ∑ j ∈ Icc 1 (3 * r),
            (-1 : ZMod p) ^ (j - 1) * ((4 * r).choose (3 * r - j) : ZMod p) * (j : ZMod p)⁻¹ := by
      rw [mul_sum]
      refine sum_bij (fun a _ => 3 * r - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [mem_range] at ha; rw [mem_Icc]; omega
      · intro a1 ha1 a2 ha2 h; rw [mem_range] at ha1 ha2; omega
      · intro j hj; rw [mem_Icc] at hj; exact ⟨3 * r - j, mem_range.mpr (by omega), by omega⟩
      · intro a ha
        rw [mem_range] at ha
        rw [show 3 * r - (3 * r - a) = a by omega]
        have hs : (-1 : ZMod p) ^ (3 * r + 1) * (-1 : ZMod p) ^ (3 * r - a - 1) =
            (-1 : ZMod p) ^ a := by
          rw [← pow_add, show 3 * r + 1 + (3 * r - a - 1) = 2 * (3 * r - a) + a by omega,
            pow_add, pow_mul]; norm_num
        calc (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹
            = ((-1 : ZMod p) ^ (3 * r + 1) * (-1 : ZMod p) ^ (3 * r - a - 1)) *
              ((4 * r).choose a : ZMod p) * ((3 * r - a : ℕ) : ZMod p)⁻¹ := by rw [hs]
          _ = _ := by ring
    rw [hbij, binom_harm_B_mod_p hp (by omega : 3 * r ≤ 4 * r) (by omega : 4 * r < p)]
    rw [show 4 * r - 3 * r = r by omega]; ring
  have hB : ∑ j ∈ Icc 1 r,
      (-1 : ZMod p) ^ (3 * r + j) * ((4 * r).choose (3 * r + j) : ZMod p) * (j : ZMod p)⁻¹ =
      (-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) *
        (Hmod p (4 * r) - Hmod p (3 * r)) := by
    have hbij : ∑ j ∈ Icc 1 r,
        (-1 : ZMod p) ^ (3 * r + j) * ((4 * r).choose (3 * r + j) : ZMod p) * (j : ZMod p)⁻¹ =
        (-1 : ZMod p) ^ (3 * r + 1) *
          ∑ j ∈ Icc 1 r,
            (-1 : ZMod p) ^ (j - 1) * ((4 * r).choose (r - j) : ZMod p) * (j : ZMod p)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl; intro j hj; rw [mem_Icc] at hj
      rw [← Nat.choose_symm (by omega : 3 * r + j ≤ 4 * r), show 4 * r - (3 * r + j) = r - j by omega]
      have hs : (-1 : ZMod p) ^ (3 * r + 1) * (-1 : ZMod p) ^ (j - 1) = (-1 : ZMod p) ^ (3 * r + j) := by
        rw [← pow_add]; congr 1; omega
      calc (-1 : ZMod p) ^ (3 * r + j) * ((4 * r).choose (r - j) : ZMod p) * (j : ZMod p)⁻¹
          = ((-1 : ZMod p) ^ (3 * r + 1) * (-1 : ZMod p) ^ (j - 1)) *
            ((4 * r).choose (r - j) : ZMod p) * (j : ZMod p)⁻¹ := by rw [hs]
        _ = _ := by ring
    rw [hbij, binom_harm_B_mod_p hp (by omega : r ≤ 4 * r) (by omega : 4 * r < p)]
    rw [← Nat.choose_symm (by omega : r ≤ 4 * r), show 4 * r - r = 3 * r by omega]; ring
  have hH4r : Hmod p (4 * r) = Hmod p (2 * r) := by
    have := Hmod_refl hp (by omega) (k := 2 * r) (by omega)
    rw [show p - 1 - 2 * r = 4 * r by omega] at this
    exact this
  have h6r : (6 : ZMod p) * (r : ZMod p) = -1 := by
    have hz : ((6 * r + 1 : ℕ) : ZMod p) = 0 := by rw [← hr]; exact ZMod.natCast_self p
    push_cast at hz; linear_combination hz
  have h6ne : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp hp3
  have hr_eq : (r : ZMod p) = -(6 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h6ne
    rw [h6r, mul_neg, mul_inv_cancel₀ h6ne]
  rw [h1_mod, h2_mod, hA, hB, hH4r]
  have hcomb :
      -(((-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p))) +
        ((∑ a ∈ range (3 * r), (-1 : ZMod p) ^ a * ((4 * r).choose a : ZMod p)) +
          (r : ZMod p) * ((-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) *
            (Hmod p (2 * r) - Hmod p r))) +
        ((∑ c ∈ Icc (3 * r + 1) (4 * r), (-1 : ZMod p) ^ c * ((4 * r).choose c : ZMod p)) +
          3 * (r : ZMod p) * ((-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) *
            (Hmod p (2 * r) - Hmod p (3 * r)))) =
      (-1 : ZMod p) ^ (3 * r + 1) * ((4 * r).choose (3 * r) : ZMod p) *
        ((r : ZMod p) * (4 * Hmod p (2 * r) - Hmod p r - 3 * Hmod p (3 * r))) := by
    linear_combination hbinom_zero
  rw [hcomb, hr_eq]
  dsimp only [dJ]
  ring

private lemma pow_three_9r_mod_sq {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : p = 6 * r + 1) :
    (3 : ZMod (p ^ 2)) ^ (9 * r) =
      (-1 : ZMod (p ^ 2)) ^ r *
        (1 + (p : ZMod (p ^ 2)) * ((-Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
  have h3_3r_modp : (3 : ZMod p) ^ (3 * r) = (-1 : ZMod p) ^ r := by
    obtain ⟨_, ζ₃, _, _, hζ_quad, _, _⟩ := exists_primitive_root_and_zeta3 hp hr
    let ωp : ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ζ₃
    have hωq : ωp ^ 2 + ωp + 1 = 0 := by
      have := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hζ_quad
      simpa [ωp] using this
    have hsq : (2 * ωp + 1) ^ 2 = -3 := by linear_combination 4 * hωq
    have hne0 : 2 * ωp + 1 ≠ 0 := by
      intro h0
      have : (-3 : ZMod p) = 0 := by rw [← hsq, h0]; norm_num
      have h30 : (3 : ZMod p) = 0 := by linear_combination -this
      exact three_ne_zero_zmod hp hp3 h30
    have hflt : (2 * ωp + 1) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
    have hm3 : (-3 : ZMod p) ^ (3 * r) = 1 := by
      rw [← hsq, ← pow_mul, show 2 * (3 * r) = p - 1 by omega, hflt]
    have hsign : (-1 : ZMod p) ^ (3 * r) = (-1 : ZMod p) ^ r := by
      rw [show 3 * r = 2 * r + r by ring, pow_add, pow_mul]; norm_num
    have hm3' : (-1 : ZMod p) ^ r * (3 : ZMod p) ^ (3 * r) = 1 := by
      rw [← hsign, ← mul_pow]; simpa using hm3
    have hsq1 : (-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r = 1 := by
      rw [← mul_pow]; norm_num
    calc (3 : ZMod p) ^ (3 * r)
        = ((-1 : ZMod p) ^ r * (-1 : ZMod p) ^ r) * (3 : ZMod p) ^ (3 * r) := by rw [hsq1, one_mul]
      _ = (-1 : ZMod p) ^ r * ((-1 : ZMod p) ^ r * (3 : ZMod p) ^ (3 * r)) := by ring
      _ = (-1 : ZMod p) ^ r := by rw [hm3', mul_one]
  have hq3 := (harm_r_and_q3_identities hp hr).2
  set y : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ r * (3 : ZMod (p ^ 2)) ^ (3 * r)
  have hy_modp : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (y - 1) = 0 := by
    simp only [y, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat]
    rw [h3_3r_modp, ← mul_pow]; norm_num
  have hdvd_y : p ∣ (y - 1).val := by
    rw [← ZMod.natCast_eq_zero_iff, zmod_castHom_val, hy_modp]
  obtain ⟨c, hc⟩ := hdvd_y
  have hy_eq : y = 1 + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) := by
    have h1 := congrArg (Nat.cast (R := ZMod (p ^ 2))) hc
    rw [ZMod.natCast_zmod_val, Nat.cast_mul] at h1
    linear_combination h1
  have hy2 : y ^ 2 = (3 : ZMod (p ^ 2)) ^ (p - 1) := by
    dsimp only [y]
    rw [mul_pow, ← pow_mul, ← pow_mul, show r * 2 = 2 * r by ring, pow_mul]
    norm_num
    congr 1; omega
  have hy2_exp : y ^ 2 = 1 + (p : ZMod (p ^ 2)) * (2 * (c : ZMod (p ^ 2))) := by
    rw [hy_eq]
    calc (1 + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) ^ 2
        = 1 + (p : ZMod (p ^ 2)) * (2 * (c : ZMod (p ^ 2))) +
          (p : ZMod (p ^ 2)) ^ 2 * (c : ZMod (p ^ 2)) ^ 2 := by ring
      _ = 1 + (p : ZMod (p ^ 2)) * (2 * (c : ZMod (p ^ 2))) := by rw [hp2, zero_mul, add_zero]
  have h2c : (2 : ZMod p) * (c : ZMod p) = -2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r) := by
    have hdiff : (p : ZMod (p ^ 2)) * (2 * (c : ZMod (p ^ 2)) -
        ((-2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) = 0 := by
      linear_combination -hy2_exp + hy2 + hq3
    have hz := (p_mul_eq_zero_iff_mod_p hp).mp hdiff
    simp only [map_sub, map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val] at hz
    linear_combination hz
  have h3c : (3 : ZMod p) * (c : ZMod p) = -Hmod p (2 * r) := by
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp (by omega)
    have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp hp3
    have hc_eq : (c : ZMod p) = -(3 : ZMod p)⁻¹ * Hmod p (2 * r) := by
      apply mul_left_cancel₀ h2ne; rw [h2c]; ring
    rw [hc_eq]
    calc (3 : ZMod p) * (-(3 : ZMod p)⁻¹ * Hmod p (2 * r))
        = -((3 : ZMod p) * (3 : ZMod p)⁻¹) * Hmod p (2 * r) := by ring
      _ = -Hmod p (2 * r) := by rw [mul_inv_cancel₀ h3ne, neg_one_mul]
  have hy3 : y ^ 3 = 1 + (p : ZMod (p ^ 2)) * ((-Hmod p (2 * r)).val : ZMod (p ^ 2)) := by
    have h1 : y ^ 3 = 1 + (p : ZMod (p ^ 2)) * (3 * (c : ZMod (p ^ 2))) := by
      rw [hy_eq]
      calc (1 + (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2))) ^ 3
          = 1 + (p : ZMod (p ^ 2)) * (3 * (c : ZMod (p ^ 2))) +
            (p : ZMod (p ^ 2)) ^ 2 * (3 * (c : ZMod (p ^ 2)) ^ 2 +
              (p : ZMod (p ^ 2)) * (c : ZMod (p ^ 2)) ^ 3) := by ring
        _ = 1 + (p : ZMod (p ^ 2)) * (3 * (c : ZMod (p ^ 2))) := by rw [hp2, zero_mul, add_zero]
    rw [h1]
    congr 1
    apply p_mul_eq_of_mod_p
    simp only [map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val, h3c]
  have hy3_eq : y ^ 3 = (-1 : ZMod (p ^ 2)) ^ r * (3 : ZMod (p ^ 2)) ^ (9 * r) := by
    dsimp only [y]
    rw [mul_pow, ← pow_mul, ← pow_mul, show r * 3 = 2 * r + r by ring, pow_add, pow_mul]
    norm_num; congr 1; ring
  have hsign2 : (-1 : ZMod (p ^ 2)) ^ r * (-1 : ZMod (p ^ 2)) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  calc (3 : ZMod (p ^ 2)) ^ (9 * r)
      = ((-1 : ZMod (p ^ 2)) ^ r * (-1 : ZMod (p ^ 2)) ^ r) * (3 : ZMod (p ^ 2)) ^ (9 * r) := by
        rw [hsign2, one_mul]
    _ = (-1 : ZMod (p ^ 2)) ^ r * y ^ 3 := by rw [hy3_eq]; ring
    _ = _ := by rw [hy3]

private lemma fac_refl_mod_sq {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ((k ! : ℕ) : ZMod (p ^ 2)) * (((p - 1 - k)! : ℕ) : ZMod (p ^ 2)) *
      (-1 : ZMod (p ^ 2)) ^ k *
      (1 + (p : ZMod (p ^ 2)) * ((-Hmod p k).val : ZMod (p ^ 2))) =
    (((p - 1)! : ℕ) : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h1 : (((p - 1)! : ℕ) : ZMod (p ^ 2)) =
      (((p - 1 - k)! : ℕ) : ZMod (p ^ 2)) *
        ∏ i ∈ Icc 1 k, ((p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) := by
    have hnat : (p - 1)! = (p - 1 - k)! * ∏ i ∈ Icc 1 k, (p - i) := by
      have hsplit : Icc 1 (p - 1) = Icc 1 (p - 1 - k) ∪ Icc (p - k) (p - 1) := by
        ext j; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (p - 1 - k)) (Icc (p - k) (p - 1)) := by
        rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [← prod_Icc_id (p - 1), hsplit, prod_union hdisj,
        prod_Icc_id (p - 1 - k)]
      congr 1
      refine prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro i hi; rw [mem_Icc] at hi; exact ⟨p - i, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [mem_Icc] at hj; omega
    have hcast := congrArg (Nat.cast (R := ZMod (p ^ 2))) hnat
    push_cast at hcast
    rw [hcast]
    congr 1
    apply prod_congr rfl; intro i hi; rw [mem_Icc] at hi
    exact Nat.cast_sub (by omega)
  have h2 : ∏ i ∈ Icc 1 k, ((p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) =
      (-1 : ZMod (p ^ 2)) ^ k * ((k ! : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((-Hmod p k).val : ZMod (p ^ 2))) := by
    have hfact : ∏ i ∈ Icc 1 k, ((p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) =
        (-1 : ZMod (p ^ 2)) ^ k *
          ∏ i ∈ Icc 1 k, ((i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((-1 : ℤ) : ZMod (p ^ 2))) := by
      have h3 : ∏ i ∈ Icc 1 k, ((p : ZMod (p ^ 2)) - (i : ZMod (p ^ 2))) =
          ∏ i ∈ Icc 1 k, (-1 : ZMod (p ^ 2)) *
            ((i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((-1 : ℤ) : ZMod (p ^ 2))) := by
        apply prod_congr rfl; intro i _; push_cast; ring
      rw [h3, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hfact, prod_Icc_p_add_mul hp hk (-1)]
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul]; ring
  rw [h1, h2]; ring

private lemma p_F_eval_mod_sq {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : p = 6 * r + 1) :
    let dF : ZMod p := (3 : ZMod p)⁻¹ * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r))
    (∏ j ∈ Icc 1 (3 * r), (3 * (j : ZMod (p ^ 2)) - 1)) =
      (((4 * r).choose (3 * r) : ZMod (p ^ 2)) ^ 2) *
        (1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) *
        (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro dF
  have hr_pos : 1 ≤ r := by omega
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
  -- Exact natural-number product identity:
  -- (9r + 1)! = (3^(3r) * (3r)!) * (∏_{j=1}^{3r} (3j - 1)) * (∏_{j=1}^{3r} (3j + 1))
  have hnat_9r : (9 * r + 1)! =
      (3 ^ (3 * r) * (3 * r)!) * (∏ j ∈ Icc 1 (3 * r), (3 * j - 1)) *
        (∏ j ∈ Icc 1 (3 * r), (3 * j + 1)) := by
    have hgen : ∀ n : ℕ, (3 * n + 1)! =
        (3 ^ n * n !) * (∏ j ∈ Icc 1 n, (3 * j - 1)) * (∏ j ∈ Icc 1 n, (3 * j + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        have hf : (3 * (n + 1) + 1)! =
            (3 * (n + 1) + 1) * (3 * (n + 1)) * (3 * (n + 1) - 1) * (3 * n + 1)! := by
          have h3a : 3 * (n + 1) = 3 * n + 3 := by omega
          have h3b : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
          rw [show 3 * (n + 1) + 1 = (3 * n + 3) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ, Nat.factorial_succ, h3b, h3a]
          ring
        rw [hf, ih, hIcc, prod_insert (by simp), prod_insert (by simp), pow_succ, Nat.factorial_succ]
        ring
    simpa [show 3 * (3 * r) = 9 * r by ring] using hgen (3 * r)
  -- Divide both sides of hnat_9r by p = 6*r + 1!
  have h2rmem : 2 * r ∈ Icc 1 (3 * r) := mem_Icc.mpr (by omega)
  have h9r_div : (p - 1)! * (∏ i ∈ Icc 1 (3 * r), (p + i)) =
      (3 ^ (3 * r) * (3 * r)!) * (∏ j ∈ Icc 1 (3 * r), (3 * j - 1)) *
        (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * j + 1)) := by
    have hL : (9 * r + 1)! = p * ((p - 1)! * (∏ i ∈ Icc 1 (3 * r), (p + i))) := by
      have hsplit : Icc 1 (9 * r + 1) =
          Icc 1 (p - 1) ∪ insert p (Icc (p + 1) (9 * r + 1)) := by
        ext i; simp only [mem_Icc, mem_union, mem_insert]; omega
      have hdisj : Disjoint (Icc 1 (p - 1)) (insert p (Icc (p + 1) (9 * r + 1))) := by
        rw [disjoint_left]; intro i h1 h2; rw [mem_Icc] at h1
        simp only [mem_insert, mem_Icc] at h2; omega
      have hnot : p ∉ Icc (p + 1) (9 * r + 1) := by simp
      rw [← prod_Icc_id (9 * r + 1), hsplit, prod_union hdisj,
        prod_insert hnot, prod_Icc_id (p - 1)]
      have hbij : ∏ i ∈ Icc (p + 1) (9 * r + 1), i = ∏ i ∈ Icc 1 (3 * r), (p + i) := by
        refine prod_bij (fun i _ => i - p) ?_ ?_ ?_ ?_
        · intro i hi; rw [mem_Icc] at hi ⊢; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro i hi; rw [mem_Icc] at hi; exact ⟨p + i, mem_Icc.mpr (by omega), by omega⟩
        · intro i hi; rw [mem_Icc] at hi; omega
      rw [hbij]; ring
    have hR : ∏ j ∈ Icc 1 (3 * r), (3 * j + 1) =
        p * ∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * j + 1) := by
      rw [← mul_prod_erase (Icc 1 (3 * r)) (fun j => 3 * j + 1) h2rmem]
      congr 1; omega
    rw [hL, hR] at hnat_9r
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
  -- Express ∏_{j ≠ 2r} (3j + 1) = (∏_{j=1}^{2r} (p - 3j)) * (∏_{i=1}^r (p + 3i))
  have hden_split :
      ∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1) =
      (∏ j ∈ Icc 1 (2 * r), ((p : ZMod (p ^ 2)) - 3 * (j : ZMod (p ^ 2)))) *
      (∏ i ∈ Icc 1 r, ((p : ZMod (p ^ 2)) + 3 * (i : ZMod (p ^ 2)))) := by
    have hset : (Icc 1 (3 * r)).erase (2 * r) = Icc 1 (2 * r - 1) ∪ Icc (2 * r + 1) (3 * r) := by
      ext j; simp only [mem_erase, mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 (2 * r - 1)) (Icc (2 * r + 1) (3 * r)) := by
      rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hset, prod_union hdisj]
    congr 1
    · have h2r_one : (p : ZMod (p ^ 2)) - 3 * ((2 * r : ℕ) : ZMod (p ^ 2)) = 1 := by
        have hnat : (p : ℤ) - 3 * (2 * r : ℤ) = 1 := by omega
        have := congrArg (Int.cast (R := ZMod (p ^ 2))) hnat
        simpa using this
      have hIcc2 : Icc 1 (2 * r) = insert (2 * r) (Icc 1 (2 * r - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnot2r : 2 * r ∉ Icc 1 (2 * r - 1) := by simp only [mem_Icc]; omega
      rw [hIcc2, prod_insert hnot2r, h2r_one, one_mul]
      refine prod_bij (fun j _ => 2 * r - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro j hj; rw [mem_Icc] at hj; exact ⟨2 * r - j, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [mem_Icc] at hj
        have hnat : (3 * (j : ℤ) + 1) = (p : ℤ) - 3 * ((2 * r - j : ℕ) : ℤ) := by omega
        have := congrArg (Int.cast (R := ZMod (p ^ 2))) hnat
        simpa using this
    · refine prod_bij (fun j _ => j - 2 * r) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro i hi; rw [mem_Icc] at hi; exact ⟨2 * r + i, mem_Icc.mpr (by omega), by omega⟩
      · intro j hj
        rw [mem_Icc] at hj
        have hnat : (3 * (j : ℤ) + 1) = (p : ℤ) + 3 * ((j - 2 * r : ℕ) : ℤ) := by omega
        have := congrArg (Int.cast (R := ZMod (p ^ 2))) hnat
        simpa using this
  -- Evaluate the three shifted products mod p^2 using prod_Icc_p_add_mul!
  have hP1 : ∏ i ∈ Icc 1 (3 * r), ((p : ZMod (p ^ 2)) + (i : ZMod (p ^ 2))) =
      ((3 * r)! : ZMod (p ^ 2)) * (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val) := by
    have h1 := prod_Icc_p_add_mul hp (n := 3 * r) (by omega) 1
    simpa [add_comm] using h1
  have hu3 : IsUnit (3 : ZMod (p ^ 2)) := by
    have hnd : ¬ p ∣ 3 := by
      intro hd; have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hd; omega
    simpa using isUnit_of_not_dvd_zmod_sq hp hnd
  have h3inv : ∃ t3 : ℤ, (3 : ZMod (p ^ 2)) * (t3 : ZMod (p ^ 2)) = 1 := by
    obtain ⟨u, hu⟩ := hu3
    exact ⟨((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val, by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← hu]; exact u.mul_inv⟩
  obtain ⟨t3, ht3⟩ := h3inv
  have ht3_modp : (t3 : ZMod p) = (3 : ZMod p)⁻¹ := by
    have h := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) ht3
    simp only [map_mul, map_ofNat, map_intCast, map_one] at h
    have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp hp3
    exact mul_left_cancel₀ h3ne (by rw [h, mul_inv_cancel₀ h3ne])
  have hP2 : ∏ j ∈ Icc 1 (2 * r), ((p : ZMod (p ^ 2)) - 3 * (j : ZMod (p ^ 2))) =
      (3 : ZMod (p ^ 2)) ^ (2 * r) * ((2 * r)! : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((-(3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
    have hfact : ∏ j ∈ Icc 1 (2 * r), ((p : ZMod (p ^ 2)) - 3 * (j : ZMod (p ^ 2))) =
        (-3 : ZMod (p ^ 2)) ^ (2 * r) *
          ∏ j ∈ Icc 1 (2 * r), ((j : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((-t3 : ℤ) : ZMod (p ^ 2))) := by
      have h1 : ∏ j ∈ Icc 1 (2 * r), ((p : ZMod (p ^ 2)) - 3 * (j : ZMod (p ^ 2))) =
          ∏ j ∈ Icc 1 (2 * r), (-3 : ZMod (p ^ 2)) *
            ((j : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((-t3 : ℤ) : ZMod (p ^ 2))) := by
        apply prod_congr rfl; intro j _
        push_cast
        linear_combination (p : ZMod (p ^ 2)) * (-ht3)
      rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hsign : (-3 : ZMod (p ^ 2)) ^ (2 * r) = (3 : ZMod (p ^ 2)) ^ (2 * r) := by
      rw [pow_mul, pow_mul]; norm_num
    rw [hfact, hsign, prod_Icc_p_add_mul hp (n := 2 * r) (by omega) (-t3)]
    simp only [Int.cast_neg, ht3_modp]; ring
  have hP3 : ∏ i ∈ Icc 1 r, ((p : ZMod (p ^ 2)) + 3 * (i : ZMod (p ^ 2))) =
      (3 : ZMod (p ^ 2)) ^ r * (r ! : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * (((3 : ZMod p)⁻¹ * Hmod p r).val : ZMod (p ^ 2))) := by
    have hfact : ∏ i ∈ Icc 1 r, ((p : ZMod (p ^ 2)) + 3 * (i : ZMod (p ^ 2))) =
        (3 : ZMod (p ^ 2)) ^ r *
          ∏ i ∈ Icc 1 r, ((i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t3 : ZMod (p ^ 2))) := by
      have h1 : ∏ i ∈ Icc 1 r, ((p : ZMod (p ^ 2)) + 3 * (i : ZMod (p ^ 2))) =
          ∏ i ∈ Icc 1 r, (3 : ZMod (p ^ 2)) *
            ((i : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (t3 : ZMod (p ^ 2))) := by
        apply prod_congr rfl; intro i _
        linear_combination (p : ZMod (p ^ 2)) * (-ht3)
      rw [h1, prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hfact, prod_Icc_p_add_mul hp (n := r) (by omega) t3, ht3_modp]; ring
  have h3_9r := pow_three_9r_mod_sq hp hp3 hr
  have hfac_refl (k : ℕ) (hk : k < p) := fac_refl_mod_sq hp hk
  -- Helper: multiplying (1 + p * u) * (1 + p * v) = 1 + p * (u + v) in ZMod (p^2)
  have h1p_mul (u v : ZMod p) :
      (1 + (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) *
      (1 + (p : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2))) =
      1 + (p : ZMod (p ^ 2)) * ((u + v).val : ZMod (p ^ 2)) := by
    have h1 : (1 + (p : ZMod (p ^ 2)) * (u.val : ZMod (p ^ 2))) *
        (1 + (p : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2))) =
        1 + (p : ZMod (p ^ 2)) * ((u.val : ZMod (p ^ 2)) + (v.val : ZMod (p ^ 2))) := by
      calc _ = 1 + (p : ZMod (p ^ 2)) * ((u.val : ZMod (p ^ 2)) + (v.val : ZMod (p ^ 2))) +
              (p : ZMod (p ^ 2)) ^ 2 * ((u.val : ZMod (p ^ 2)) * (v.val : ZMod (p ^ 2))) := by ring
        _ = _ := by rw [hp2, zero_mul, add_zero]
    rw [h1]; congr 1
    apply p_mul_eq_of_mod_p
    simp [map_add, map_natCast, ZMod.natCast_zmod_val]
  -- Now assemble everything cleanly by multiplying both sides by the units
  -- (3^(3r) * (3r)!) * (∏_{j ≠ 2r} (3j + 1))!
  have hu_33r : IsUnit ((3 : ZMod (p ^ 2)) ^ (3 * r)) := hu3.pow (3 * r)
  have hu_fac3r : IsUnit (((3 * r)! : ℕ) : ZMod (p ^ 2)) :=
    isUnit_factorial_zmod_sq hp (by omega)
  have hu_den : IsUnit (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) := by
    refine IsUnit.prod_iff.mpr fun j hj => ?_
    rw [mem_erase, mem_Icc] at hj
    have hnd : ¬ p ∣ (3 * j + 1) := by
      intro hd; obtain ⟨q, hq⟩ := hd
      have hq1 : q = 1 := by
        have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
        rcases this with rfl | rfl | h2 <;> nlinarith
      subst hq1; omega
    simpa using isUnit_of_not_dvd_zmod_sq hp hnd
  apply (hu_33r.mul hu_fac3r).mul_left_cancel
  apply hu_den.mul_right_cancel
  -- Cast h9r_div to ZMod (p^2)
  have h9r_mod := congrArg (Nat.cast (R := ZMod (p ^ 2))) h9r_div
  push_cast at h9r_mod
  -- LHS becomes ((p - 1)! * ∏ (p + i))!
  have hLHS :
      ((3 : ZMod (p ^ 2)) ^ (3 * r) * ((3 * r)! : ZMod (p ^ 2))) *
        (∏ j ∈ Icc 1 (3 * r), (3 * (j : ZMod (p ^ 2)) - 1)) *
        (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) =
      (((p - 1)! : ℕ) : ZMod (p ^ 2)) * ((3 * r)! : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val) := by
    have hprod_eq : ∏ j ∈ Icc 1 (3 * r), (((3 * j - 1 : ℕ) : ZMod (p ^ 2))) =
        ∏ j ∈ Icc 1 (3 * r), (3 * (j : ZMod (p ^ 2)) - 1) := by
      apply prod_congr rfl; intro j hj; rw [mem_Icc] at hj
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← hprod_eq, ← h9r_mod, hP1]; ring
  rw [hLHS]
  -- Expand RHS using hden_split, hP2, hP3, h3_9r, and factorial reflection!
  have hden_sq :
      (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) ^ 2 =
      (3 : ZMod (p ^ 2)) ^ (6 * r) * (((2 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2 *
        ((r ! : ℕ) : ZMod (p ^ 2)) ^ 2 *
        (1 + (p : ZMod (p ^ 2)) *
          ((2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
    rw [hden_split, hP2, hP3]
    have h1 := h1p_mul (-(3 : ZMod p)⁻¹ * Hmod p (2 * r)) ((3 : ZMod p)⁻¹ * Hmod p r)
    have h2 := h1p_mul (-(3 : ZMod p)⁻¹ * Hmod p (2 * r) + (3 : ZMod p)⁻¹ * Hmod p r)
      (-(3 : ZMod p)⁻¹ * Hmod p (2 * r) + (3 : ZMod p)⁻¹ * Hmod p r)
    have hsum_eq : (-(3 : ZMod p)⁻¹ * Hmod p (2 * r) + (3 : ZMod p)⁻¹ * Hmod p r) +
        (-(3 : ZMod p)⁻¹ * Hmod p (2 * r) + (3 : ZMod p)⁻¹ * Hmod p r) =
        2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r) := by ring
    rw [hsum_eq] at h2
    calc (((3 : ZMod (p ^ 2)) ^ (2 * r) * ((2 * r)! : ZMod (p ^ 2)) *
            (1 + (p : ZMod (p ^ 2)) * ((-(3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2)))) *
          ((3 : ZMod (p ^ 2)) ^ r * (r ! : ZMod (p ^ 2)) *
            (1 + (p : ZMod (p ^ 2)) * (((3 : ZMod p)⁻¹ * Hmod p r).val : ZMod (p ^ 2))))) ^ 2
        = ((3 : ZMod (p ^ 2)) ^ (2 * r) * (3 : ZMod (p ^ 2)) ^ r) ^ 2 *
          (((2 * r)! : ZMod (p ^ 2)) ^ 2 * (r ! : ZMod (p ^ 2)) ^ 2) *
          (((1 + (p : ZMod (p ^ 2)) * ((-(3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) *
            (1 + (p : ZMod (p ^ 2)) * (((3 : ZMod p)⁻¹ * Hmod p r).val : ZMod (p ^ 2)))) *
           ((1 + (p : ZMod (p ^ 2)) * ((-(3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) *
            (1 + (p : ZMod (p ^ 2)) * (((3 : ZMod p)⁻¹ * Hmod p r).val : ZMod (p ^ 2))))) := by ring
      _ = (3 : ZMod (p ^ 2)) ^ (6 * r) * (((2 * r)! : ZMod (p ^ 2)) ^ 2 * (r ! : ZMod (p ^ 2)) ^ 2) *
          (1 + (p : ZMod (p ^ 2)) *
            ((2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
          rw [h1, h2, ← pow_add, ← pow_mul, show (2 * r + r) * 2 = 6 * r by ring]
      _ = _ := by ring
  -- Also express C(4r, 3r)^2 * ((2r)!)^2 * (r!)^2 * (1 - 2 p H_{2r}) in terms of (p - 1)! * ((3r)!)^2!
  have hcho43 : ((4 * r).choose (3 * r) : ZMod (p ^ 2)) *
      (((3 * r)! : ℕ) : ZMod (p ^ 2)) * ((r ! : ℕ) : ZMod (p ^ 2)) =
      (((4 * r)! : ℕ) : ZMod (p ^ 2)) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 3 * r ≤ 4 * r)
    rw [show 4 * r - 3 * r = r by omega] at h
    have hc := congrArg (Nat.cast (R := ZMod (p ^ 2))) h
    simpa [Nat.cast_mul] using hc
  have hrefl2 := hfac_refl (2 * r) (by omega)
  have hrefl3 := hfac_refl (3 * r) (by omega)
  rw [show p - 1 - 2 * r = 4 * r by omega] at hrefl2
  rw [show p - 1 - 3 * r = 3 * r by omega] at hrefl3
  have hsign2r : (-1 : ZMod (p ^ 2)) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
  have hsign3r : (-1 : ZMod (p ^ 2)) ^ (3 * r) = (-1 : ZMod (p ^ 2)) ^ r := by
    rw [show 3 * r = 2 * r + r by ring, pow_add, pow_mul]; norm_num
  rw [hsign2r, mul_one] at hrefl2
  rw [hsign3r] at hrefl3
  -- Combine all factors!
  have hu_pm1 : IsUnit (((p - 1)! : ℕ) : ZMod (p ^ 2)) :=
    isUnit_factorial_zmod_sq hp (by omega)
  apply (hu_pm1.mul hu_fac3r).mul_left_cancel
  -- Note: (((p-1)! * (3r)!) * LHS) = ((p-1)!)^2 * ((3r)!)^2 * (1 + p * H_{3r})
  -- And substitute (p-1)! = ((2r)!*(4r)!)*(1 - p*H_{2r}) and ((3r)!)^2 * (-1)^r * (1 - p*H_{3r}) = (p-1)!
  -- First simplify the RHS multiplied by (p-1)! * (3r)!:
  have hRHS_simp :
      ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
        (((3 : ZMod (p ^ 2)) ^ (3 * r) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
          (((4 * r).choose (3 * r) : ZMod (p ^ 2)) ^ 2 *
            (1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) *
            (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1))) *
          (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1))) =
      ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
        ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2)) *
          (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) := by
    have hpow9 : (3 : ZMod (p ^ 2)) ^ (3 * r) * (3 : ZMod (p ^ 2)) ^ (6 * r) =
        (3 : ZMod (p ^ 2)) ^ (9 * r) := by rw [← pow_add]; congr 1; omega
    have hstep1 :
        ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
          (((3 : ZMod (p ^ 2)) ^ (3 * r) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
            (((4 * r).choose (3 * r) : ZMod (p ^ 2)) ^ 2 *
              (1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) *
              (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1))) *
            (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1))) =
        (((p - 1)! : ℕ) : ZMod (p ^ 2)) *
          ((3 : ZMod (p ^ 2)) ^ (9 * r)) *
          ((((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2 *
          ((1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) *
           (1 + (p : ZMod (p ^ 2)) *
             ((2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2)))) := by
      have hsq : (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) *
          (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) =
          (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) ^ 2 := (sq _).symm
      calc _ = (((p - 1)! : ℕ) : ZMod (p ^ 2)) *
              ((3 : ZMod (p ^ 2)) ^ (3 * r) *
                ((∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) ^ 2)) *
              ((((4 * r).choose (3 * r) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2) *
              (1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) := by ring
        _ = (((p - 1)! : ℕ) : ZMod (p ^ 2)) *
              (((3 : ZMod (p ^ 2)) ^ (3 * r) * (3 : ZMod (p ^ 2)) ^ (6 * r)) *
                ((((2 * r)! : ℕ) : ZMod (p ^ 2)) *
                  (((4 * r).choose (3 * r) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2)) *
                    ((r ! : ℕ) : ZMod (p ^ 2)))) ^ 2) *
              ((1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2))) *
               (1 + (p : ZMod (p ^ 2)) *
                 ((2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)).val : ZMod (p ^ 2)))) := by
              rw [hden_sq]; ring
        _ = _ := by rw [hpow9, hcho43]; ring
    rw [hstep1, h3_9r]
    -- Also rewrite (p-1)!^2 * ((3r)!)^2 * (1 + p*H_{3r}) using hrefl2 and hrefl3!
    have hLHS2 :
        ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
          ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2)) *
            (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) =
        (((p - 1)! : ℕ) : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ r *
          ((((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2 *
          (1 + (p : ZMod (p ^ 2)) * ((-2 * Hmod p (2 * r) + 2 * Hmod p (3 * r)).val : ZMod (p ^ 2))) := by
      have hsq2 : (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ 2 =
          ((((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2 *
            (1 + (p : ZMod (p ^ 2)) * ((-2 * Hmod p (2 * r)).val : ZMod (p ^ 2))) := by
        rw [← hrefl2, mul_pow, sq (1 + (p : ZMod (p ^ 2)) * ((-Hmod p (2 * r)).val : ZMod (p ^ 2))),
          h1p_mul (-Hmod p (2 * r)) (-Hmod p (2 * r))]
        congr 2; congr 1; ring
      have h3r_sq : (((3 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2 =
          (((p - 1)! : ℕ) : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ r *
            (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val) := by
        have hinv := h1p_mul (-Hmod p (3 * r)) (Hmod p (3 * r))
        rw [neg_add_cancel, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at hinv
        have hsign2 : (-1 : ZMod (p ^ 2)) ^ r * (-1 : ZMod (p ^ 2)) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        calc (((3 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2
            = ((((3 * r)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2)) *
                (-1 : ZMod (p ^ 2)) ^ r *
                (1 + (p : ZMod (p ^ 2)) * ((-Hmod p (3 * r)).val : ZMod (p ^ 2)))) *
              ((-1 : ZMod (p ^ 2)) ^ r *
                (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) := by
              calc (((3 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2
                  = (((3 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2 *
                    ((-1 : ZMod (p ^ 2)) ^ r * (-1 : ZMod (p ^ 2)) ^ r) *
                    ((1 + (p : ZMod (p ^ 2)) * ((-Hmod p (3 * r)).val : ZMod (p ^ 2))) *
                     (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) := by
                    rw [hsign2, hinv, mul_one, mul_one]
                _ = _ := by ring
          _ = _ := by rw [hrefl3]; ring
      calc ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2))) *
            ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (((3 * r)! : ℕ) : ZMod (p ^ 2)) *
              (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val))
          = (((p - 1)! : ℕ) : ZMod (p ^ 2)) ^ 2 * (((3 * r)! : ℕ) : ZMod (p ^ 2)) ^ 2 *
            (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val) := by ring
        _ = ((((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2 *
            (1 + (p : ZMod (p ^ 2)) * ((-2 * Hmod p (2 * r)).val : ZMod (p ^ 2))) *
            ((((p - 1)! : ℕ) : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ r *
              (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) *
            (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val) := by rw [hsq2, h3r_sq]
        _ = (((p - 1)! : ℕ) : ZMod (p ^ 2)) * (-1 : ZMod (p ^ 2)) ^ r *
            ((((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))) ^ 2 *
            (((1 + (p : ZMod (p ^ 2)) * ((-2 * Hmod p (2 * r)).val : ZMod (p ^ 2))) *
              (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) *
             (1 + (p : ZMod (p ^ 2)) * (Hmod p (3 * r)).val)) := by ring
        _ = _ := by
            rw [h1p_mul, h1p_mul]
            congr 2; congr 1; ring
    rw [hLHS2]
    have hmul_rhs := h1p_mul (-Hmod p (2 * r))
      (dF + (2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r)))
    have hmul_rhs0 := h1p_mul dF
      (2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r))
    have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp hp3
    have hcoeff_eq : -Hmod p (2 * r) +
        (dF + (2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r))) =
        -2 * Hmod p (2 * r) + 2 * Hmod p (3 * r) := by
      dsimp only [dF]
      apply mul_left_cancel₀ h3ne
      calc (3 : ZMod p) * (-Hmod p (2 * r) +
              ((3 : ZMod p)⁻¹ * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) +
               (2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r))))
          = -3 * Hmod p (2 * r) +
            ((3 : ZMod p) * (3 : ZMod p)⁻¹) * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) +
            ((3 : ZMod p) * (3 : ZMod p)⁻¹) * (2 * Hmod p r - 2 * Hmod p (2 * r)) := by ring
        _ = -3 * Hmod p (2 * r) + (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) +
            (2 * Hmod p r - 2 * Hmod p (2 * r)) := by rw [mul_inv_cancel₀ h3ne, one_mul, one_mul]
        _ = (3 : ZMod p) * (-2 * Hmod p (2 * r) + 2 * Hmod p (3 * r)) := by ring
    rw [hmul_rhs0]
    set F0 : ZMod (p ^ 2) := (((p - 1)! : ℕ) : ZMod (p ^ 2))
    set F1 : ZMod (p ^ 2) := (((2 * r)! : ℕ) : ZMod (p ^ 2)) * (((4 * r)! : ℕ) : ZMod (p ^ 2))
    set S1 : ZMod (p ^ 2) := (-1 : ZMod (p ^ 2)) ^ r
    set X1 : ZMod (p ^ 2) := 1 + (p : ZMod (p ^ 2)) * ((-Hmod p (2 * r)).val : ZMod (p ^ 2))
    set X2 : ZMod (p ^ 2) := 1 + (p : ZMod (p ^ 2)) *
      ((dF + (2 * (3 : ZMod p)⁻¹ * Hmod p r - 2 * (3 : ZMod p)⁻¹ * Hmod p (2 * r))).val : ZMod (p ^ 2))
    have hrearr : F0 * (S1 * X1) * F1 ^ 2 * X2 = F0 * S1 * F1 ^ 2 * (X1 * X2) := by ring
    rw [hrearr, hmul_rhs, hcoeff_eq]
  exact hRHS_simp.symm

end OMA.P_mo_368072_R1_H1

open Finset BigOperators OMA.S_mo_368072 OMA.P_mo_368072_R1_H1

theorem OMA.solution : OMA.R_mo_368072_R1.H1 := by
  intro p hp hp3 a ha
  have hred := sum_domb_reduce_mod_sq hp hp3 ha
  constructor
  · intro x y hxy
    have hmod3 : p % 3 = 1 := by
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      have hsq : (p : ℤ) % 3 = (x ^ 2) % 3 := by
        rw [hxy, Int.add_mul_emod_self_left]
      have hx_cases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hxsq : (x ^ 2) % 3 = 0 ∨ (x ^ 2) % 3 = 1 := by
        rcases hx_cases with h | h | h <;>
          [left; right; right] <;>
          rw [sq, Int.mul_emod, h] <;> norm_num
      omega
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    let r := (p - 1) / 6
    have hr : p = 6 * r + 1 := by omega
    haveI : Fact p.Prime := ⟨hp⟩
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    set S : ZMod (p ^ 2) := ∑ k ∈ range p, (domb k : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) ^ k
    have hS_prod := hred.2 r hr
    have hF_eval := p_F_eval_mod_sq hp hp3 hr
    have hSJ_eval := SJ_eval_mod_sq hp hp3 hr
    have hSJ_sq := jacobi_teichmuller_sq hp hp3 hr hxy
    have hu_den : IsUnit (∏ j ∈ (Icc 1 (3 * r)).erase (2 * r), (3 * (j : ZMod (p ^ 2)) + 1)) := by
      refine IsUnit.prod_iff.mpr fun j hj => ?_
      rw [mem_erase, mem_Icc] at hj
      have hnd : ¬ p ∣ (3 * j + 1) := by
        intro hd; obtain ⟨q, hq⟩ := hd
        have hq1 : q = 1 := by
          have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
          rcases this with rfl | rfl | h2 <;> nlinarith
        subst hq1; omega
      simpa using isUnit_of_not_dvd_zmod_sq hp hnd
    have hS_eq : S = (((4 * r).choose (3 * r) : ZMod (p ^ 2)) ^ 2) *
        (1 + (p : ZMod (p ^ 2)) *
          ((((3 : ZMod p)⁻¹ * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r))).val : ℕ) : ZMod (p ^ 2))) := by
      apply hu_den.mul_right_cancel
      rw [hS_prod, hF_eval]
    have h2dJ_eq_dF :
        (2 : ZMod p) * ((6 : ZMod p)⁻¹ * (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r))) =
        (3 : ZMod p)⁻¹ * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) := by
      have h6ne : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp hp3
      have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp hp3
      have hHr := (harm_r_and_q3_identities hp hr).1
      apply mul_left_cancel₀ h6ne
      have h6_3 : (6 : ZMod p) * (3 : ZMod p)⁻¹ = 2 := by
        calc (6 : ZMod p) * (3 : ZMod p)⁻¹ = 2 * ((3 : ZMod p) * (3 : ZMod p)⁻¹) := by ring
          _ = 2 := by rw [mul_inv_cancel₀ h3ne, mul_one]
      calc (6 : ZMod p) * ((2 : ZMod p) *
            ((6 : ZMod p)⁻¹ * (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r))))
          = 2 * ((6 : ZMod p) * (6 : ZMod p)⁻¹) *
            (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r)) := by ring
        _ = 2 * (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r)) := by
            rw [mul_inv_cancel₀ h6ne, mul_one]
        _ = 2 * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) := by
            linear_combination 6 * hHr
        _ = ((6 : ZMod p) * (3 : ZMod p)⁻¹) *
            (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r)) := by rw [h6_3]
        _ = _ := by ring
    have hSJ2_eq :
        (∑ t ∈ Ico 1 p, ((t : ZMod (p ^ 2)) ^ (3 * r * p)) *
          (((1 - (t : ℤ) : ℤ) : ZMod (p ^ 2)) ^ (4 * r * p))) ^ 2 = S := by
      rw [hSJ_eval, hS_eq]
      have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_p_sq_zero p
      set dJ : ZMod p := (6 : ZMod p)⁻¹ * (Hmod p r - 4 * Hmod p (2 * r) + 3 * Hmod p (3 * r))
      set dF : ZMod p := (3 : ZMod p)⁻¹ * (-2 * Hmod p r - Hmod p (2 * r) + 6 * Hmod p (3 * r))
      have hsign : ((-1 : ZMod (p ^ 2)) ^ (3 * r + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, mul_pow, hsign, one_mul]
      congr 1
      calc (1 + (p : ZMod (p ^ 2)) * (dJ.val : ZMod (p ^ 2))) ^ 2
          = 1 + (p : ZMod (p ^ 2)) * (2 * (dJ.val : ZMod (p ^ 2))) +
            (p : ZMod (p ^ 2)) ^ 2 * (dJ.val : ZMod (p ^ 2)) ^ 2 := by ring
        _ = 1 + (p : ZMod (p ^ 2)) * (2 * (dJ.val : ZMod (p ^ 2))) := by rw [hp2, zero_mul, add_zero]
        _ = 1 + (p : ZMod (p ^ 2)) * (dF.val : ZMod (p ^ 2)) := by
            congr 1
            apply p_mul_eq_of_mod_p
            simp only [map_mul, map_ofNat, map_natCast, ZMod.natCast_zmod_val]
            exact h2dJ_eq_dF
    rw [← hSJ2_eq, hSJ_sq]
    push_cast; rfl
  · intro hmod3
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) by push_cast; rfl, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact hred.1 hmod3
