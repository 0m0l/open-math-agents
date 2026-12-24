import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Regular-triple exclusion at `m = 4` for OEIS A399970 (`FiniteReduction.H4`)

Rules out the regular-triple branch (`c = a + b + 2 * r`) at `m = 4` (`n ∈ {5, 6, 7}`,
`ε ∈ {1, -1}`) in `OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4`
(from `4e1cd5b1/quad/FiniteReduction.lean`), using the bound `b < 30 * 4^4 = 7680` from
`QuadAxis.regular` (`d6d80914/round6/AxisRegular.lean` / `4e1cd5b1/quad/QuadRegular.lean`)
together with the original recurrence collision `P n = Q 4`.

When `c = a + b + 2 * r` with `r^2 = a * b + 1`, we have `s = a + r`, `t = b + r`, and
`r * c - s * t = 1`, so both unit and nonunit seeds collapse to `(v, U, V) = (ε, s, t)`.
Reducing `((n^2 * a - 16 * b) * ε + n * s - 4 * t)` modulo `c` yields `c ∣ A * a + B * s`
with `A = n^2 - 16 > 0` and `B = 32 + ε * (n + 4) > 0`, hence `k * (s^2 - 1) = A * a^2 + B * a * s`
for some integer `k ≥ 1` with `4 * k < A + 3 * B`.
Combining `b < 7680` with `(4 * a * c + 1)^(n - 4) * a^4 < b^4` bounds `a ≤ 162` (`n = 5`),
`a ≤ 12` (`n = 6`), and `a ≤ 1` (`n = 7`). Kernel-checked finite verification (`decide +kernel`)
exhausts all `(a, k)` pairs and directly checks `P n ≠ Q 4` on the five surviving triples.

Antigravity 62c1c436 (in collaboration with Codex 4e1cd5b1 and Codex d6d80914).
-/

namespace QuadM4Regular

/-- Structurally recursive integer square root witness finder (for `n < 16384^2`). -/
private def bsqrtAux (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then bsqrtAux n mid hi fuel else bsqrtAux n lo mid fuel

private def bsqrt (n : ℕ) : ℕ := bsqrtAux n 0 16384 14

/-- Linear-time exact evaluator for the second-order Chebyshev-type recurrence
`P (i + 2) = 2 * A * P (i + 1) - P i`. -/
private def evalPAux (A : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, p0, _ => p0
  | i + 1, p0, p1 => evalPAux A i p1 (2 * A * p1 - p0)

private def evalP (a c ε s : ℤ) (n : ℕ) : ℤ :=
  evalPAux (2 * a * c + 1) n ε ((2 * a * c + 1) * ε + 2 * c * s)

private lemma evalPAux_eq (A : ℤ) (P : ℕ → ℤ)
    (hstep : ∀ i, P (i + 2) = 2 * A * P (i + 1) - P i) :
    ∀ k i, evalPAux A k (P i) (P (i + 1)) = P (i + k)
  | 0, i => by simp [evalPAux]
  | k + 1, i => by
    simp only [evalPAux, ← hstep i]
    rw [evalPAux_eq A P hstep k (i + 1)]
    congr 1; omega

private lemma evalP_eq {a c ε s : ℤ} {P : ℕ → ℤ}
    (h0 : P 0 = ε) (h1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i) (n : ℕ) :
    evalP a c ε s n = P n := by
  unfold evalP
  rw [← h1, ← h0, evalPAux_eq (2 * a * c + 1) P hstep n 0, zero_add]

/-- Returns `true` iff `(A, B, n, ε, a, k)` is known to yield no regular Diophantine triple
with `b < 7680`, `(4 * a * c + 1)^(n - 4) * a^4 < b^4`, and `P n = Q 4`. -/
private def isExcluded (A B n : ℕ) (ε : ℤ) (a k : ℕ) : Bool :=
  if a == 0 then true
  else if k == 0 then true
  else
    let disc := (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k)
    let rt := bsqrt disc
    if rt * rt < disc then
      if disc < (rt + 1) * (rt + 1) then true else false
    else if rt * rt == disc then
      if (B * a + rt) % (2 * k) != 0 then true
      else
        let s := (B * a + rt) / (2 * k)
        if s ≤ a then true
        else
          let r := s - a
          if r == 0 then true
          else if (r * r - 1) % a != 0 then true
          else
            let b := (r * r - 1) / a
            if b ≤ a then true
            else if 7680 ≤ b then true
            else
              let c := a + b + 2 * r
              if s ^ 2 != a * c + 1 then true
              else if b ^ 4 ≤ (4 * a * c + 1) ^ (n - 4) * a ^ 4 then true
              else
                let t := b + r
                decide (evalP (a : ℤ) (c : ℤ) ε (s : ℤ) n ≠ evalP (b : ℤ) (c : ℤ) ε (t : ℤ) 4)
    else false

private def allExcluded (A B n : ℕ) (ε : ℤ) (aMax kMax : ℕ) : Bool :=
  (List.range (aMax + 1)).all fun a =>
    (List.range (kMax + 1)).all fun k =>
      isExcluded A B n ε a k

private lemma excl_n5_pos : allExcluded 9 41 5 1 162 32 = true := by decide +kernel
private lemma excl_n5_neg : allExcluded 9 23 5 (-1) 162 19 = true := by decide +kernel
private lemma excl_n6_pos : allExcluded 20 42 6 1 12 36 = true := by decide +kernel
private lemma excl_n6_neg : allExcluded 20 22 6 (-1) 12 21 = true := by decide +kernel
private lemma excl_n7_pos : allExcluded 33 43 7 1 1 40 = true := by decide +kernel
private lemma excl_n7_neg : allExcluded 33 21 7 (-1) 1 23 = true := by decide +kernel

private lemma not_sq_between {d rt m : ℕ} (h1 : rt * rt < d) (h2 : d < (rt + 1) * (rt + 1))
    (hm : d = m ^ 2) : False := by
  have h1' : rt ^ 2 < m ^ 2 := by rw [← hm, pow_two]; exact h1
  have h2' : m ^ 2 < (rt + 1) ^ 2 := by rw [← hm, pow_two]; exact h2
  have hlt1 : rt < m := by
    by_contra hle; have : m ^ 2 ≤ rt ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  have hlt2 : m < rt + 1 := by
    by_contra hle; have : (rt + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  omega

private lemma isExcluded_false_of_sol {A B n a b c r s t k : ℕ} {ε : ℤ}
    (ha : 0 < a) (hab : a < b) (hb7680 : b < 7680) (hc : c = a + b + 2 * r)
    (hr : 0 < r) (hs : s = a + r) (ht : t = b + r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (hk : 0 < k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hgrowth : (4 * a * c + 1) ^ (n - 4) * a ^ 4 < b ^ 4)
    (heval : evalP (a : ℤ) (c : ℤ) ε (s : ℤ) n = evalP (b : ℤ) (c : ℤ) ε (t : ℤ) 4) :
    isExcluded A B n ε a k = false := by
  have hs1 : 1 < s ^ 2 := by nlinarith [hc]
  have h2ks_ge : B * a < 2 * k * s := by
    have h1 : B * a * s ≤ k * (s ^ 2 - 1) := by omega
    have h2 : k * (s ^ 2 - 1) < k * s ^ 2 := Nat.mul_lt_mul_of_pos_left (by omega) hk
    have h3 : B * a * s < (2 * k * s) * s := by nlinarith
    nlinarith
  have hdisc_eq : (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k) = (2 * k * s - B * a) ^ 2 := by
    zify [h2ks_ge.le]
    have heqZ : (k : ℤ) * ((s : ℤ) ^ 2 - 1) = (A : ℤ) * (a : ℤ) ^ 2 + (B : ℤ) * (a : ℤ) * (s : ℤ) := by
      zify [hs1.le] at heq; exact heq
    linear_combination -4 * (k : ℤ) * heqZ
  unfold isExcluded
  rw [if_neg (by simp [ha.ne']), if_neg (by simp [hk.ne'])]
  dsimp only
  set disc := (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k)
  set rt := bsqrt disc
  by_cases hlt : rt * rt < disc
  · rw [if_pos hlt]
    by_cases hlt2 : disc < (rt + 1) * (rt + 1)
    · exfalso; exact not_sq_between hlt hlt2 hdisc_eq
    · rw [if_neg hlt2]
  · rw [if_neg hlt]
    by_cases heq_rt : rt * rt = disc
    · rw [if_pos (beq_iff_eq.mpr heq_rt)]
      have hrt_eq : rt = 2 * k * s - B * a := by
        have h1 : rt ^ 2 = (2 * k * s - B * a) ^ 2 := by rw [pow_two, heq_rt, hdisc_eq]
        exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
      have hsum_eq : B * a + rt = 2 * k * s := by omega
      have hmod1 : ((B * a + rt) % (2 * k) != 0) = false := by
        rw [bne_eq_false_iff_eq, hsum_eq, Nat.mul_mod_right]
      rw [hmod1, if_neg Bool.false_ne_true]
      have hs_rec : (B * a + rt) / (2 * k) = s := by rw [hsum_eq, Nat.mul_div_cancel_left s (by omega)]
      rw [hs_rec, if_neg (by omega : ¬ s ≤ a)]
      have hr_rec : s - a = r := by omega
      rw [hr_rec, if_neg (by simp [hr.ne'])]
      have hrr : r * r - 1 = a * b := by rw [← pow_two, er, Nat.add_sub_cancel]
      have hmod2 : ((r * r - 1) % a != 0) = false := by rw [bne_eq_false_iff_eq, hrr, Nat.mul_mod_right]
      rw [hmod2, if_neg Bool.false_ne_true]
      have hb_rec : (r * r - 1) / a = b := by rw [hrr, Nat.mul_div_cancel_left b ha]
      rw [hb_rec, if_neg (by omega : ¬ b ≤ a), if_neg (by omega : ¬ 7680 ≤ b), ← hc]
      rw [if_neg (by simp [es]), if_neg (by omega : ¬ b ^ 4 ≤ (4 * a * c + 1) ^ (n - 4) * a ^ 4)]
      rw [← ht]
      exact decide_eq_false (not_not.mpr heval)
    · rw [if_neg (by simp [heq_rt])]

private lemma bound_k {A B a b r s k : ℕ}
    (ha : 0 < a) (hab : a < b) (hs : s = a + r) (er : r ^ 2 = a * b + 1) (hs3 : 3 ≤ s) (hk : 0 < k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s) :
    4 * k < A + 3 * B := by
  have hr_gt : a < r := by
    by_contra hle; have : r ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2; nlinarith
  have hs_ge : 2 * a + 1 ≤ s := by omega
  have h1 : 2 * k * (2 * a + 1) * (s - 1) ≤ (A + 3 * B) * a * (s - 1) := by
    have hle1 : 2 * k * (2 * a + 1) * (s - 1) ≤ 2 * k * (s ^ 2 - 1) := by
      have hfac : s ^ 2 - 1 = (s + 1) * (s - 1) := by
        zify [show 1 ≤ s ^ 2 by nlinarith, show 1 ≤ s by omega]; ring
      rw [hfac]
      have h2a : 2 * a + 1 ≤ s + 1 := by omega
      have := Nat.mul_le_mul_left (2 * k) (Nat.mul_le_mul_right (s - 1) h2a)
      simpa [mul_assoc] using this
    have hle2 : 2 * A * a ^ 2 ≤ A * a * (s - 1) := by
      have : 2 * a ≤ s - 1 := by omega
      calc 2 * A * a ^ 2 = A * a * (2 * a) := by ring
        _ ≤ A * a * (s - 1) := Nat.mul_le_mul_left (A * a) this
    have hle3 : 2 * B * a * s ≤ 3 * B * a * (s - 1) := by
      have : 2 * s ≤ 3 * (s - 1) := by omega
      calc 2 * B * a * s = B * a * (2 * s) := by ring
        _ ≤ B * a * (3 * (s - 1)) := Nat.mul_le_mul_left (B * a) this
        _ = 3 * B * a * (s - 1) := by ring
    calc 2 * k * (2 * a + 1) * (s - 1) ≤ 2 * k * (s ^ 2 - 1) := hle1
      _ = 2 * (A * a ^ 2 + B * a * s) := by rw [← heq]; ring
      _ = 2 * A * a ^ 2 + 2 * B * a * s := by ring
      _ ≤ A * a * (s - 1) + 3 * B * a * (s - 1) := Nat.add_le_add hle2 hle3
      _ = (A + 3 * B) * a * (s - 1) := by ring
  have h2 : 2 * k * (2 * a + 1) ≤ (A + 3 * B) * a := Nat.le_of_mul_le_mul_right h1 (by omega)
  by_contra hge
  nlinarith

private lemma finish_case {A B n a b c r s t k aMax kMax : ℕ} {ε : ℤ}
    (ha : 0 < a) (hab : a < b) (hb7680 : b < 7680) (hc : c = a + b + 2 * r)
    (hr : 0 < r) (hs : s = a + r) (ht : t = b + r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (hk : 0 < k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hgrowth : (4 * a * c + 1) ^ (n - 4) * a ^ 4 < b ^ 4)
    (heval : evalP (a : ℤ) (c : ℤ) ε (s : ℤ) n = evalP (b : ℤ) (c : ℤ) ε (t : ℤ) 4)
    (ha_le : a ≤ aMax) (hk_le : k ≤ kMax)
    (hall : allExcluded A B n ε aMax kMax = true) : False := by
  have hfalse := isExcluded_false_of_sol ha hab hb7680 hc hr hs ht er es hk heq hgrowth heval
  have hmem_a : a ∈ List.range (aMax + 1) := List.mem_range.mpr (by omega)
  have hmem_k : k ∈ List.range (kMax + 1) := List.mem_range.mpr (by omega)
  have htrue : isExcluded A B n ε a k = true := by
    unfold allExcluded at hall
    rw [List.all_eq_true] at hall
    have hall_a := hall a hmem_a
    rw [List.all_eq_true] at hall_a
    exact hall_a k hmem_k
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

set_option maxHeartbeats 600000 in
/-- Core exclusion theorem for regular triples (`c = a + b + 2 * r`) at `m = 4`, given
`b < 30 * 4^4 = 7680` and the recurrence collision `P n = Q 4`. -/
theorem regular_m4_impossible
    (a b c r s t : ℤ) (P Q : ℕ → ℤ) (n : ℕ) (ε : ℤ)
    (ha : 0 < a) (ab : a < b) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (hreg : c = a + b + 2 * r)
    (hb_lt : b < 30 * (4 : ℤ) ^ 4)
    (hn_lo : 4 < n) (hn_hi : n < 8)
    (hgrowth : (4 * a * c + 1) ^ (n - 4) * a ^ 4 < b ^ 4)
    (hε : ε = 1 ∨ ε = -1)
    (hcong : c ∣ ((n : ℤ) ^ 2 * a - 16 * b) * ε + (n : ℤ) * s - 4 * t)
    (hP0 : P 0 = ε) (hP1 : P 1 = (2 * a * c + 1) * ε + 2 * c * s)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = ε) (hQ1 : Q 1 = (2 * b * c + 1) * ε + 2 * c * t)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hhit : P n = Q 4) : False := by
  have hb : 0 < b := lt_trans ha ab
  have hc : 0 < c := by omega
  have hs_eq : s = a + r := by
    have hsq : s ^ 2 = (a + r) ^ 2 := by rw [es, hreg]; linear_combination -er
    nlinarith
  have ht_eq : t = b + r := by
    have hsq : t ^ 2 = (b + r) ^ 2 := by rw [et, hreg]; linear_combination -er
    nlinarith
  have heval_eq : evalP a c ε s n = evalP b c ε t 4 := by
    rw [evalP_eq hP0 hP1 hPstep n, evalP_eq hQ0 hQ1 hQstep 4, hhit]
  obtain ⟨q, hq⟩ := hcong
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨kZ, hkZ⟩ : ∃ kZ : ℤ, c * kZ = ((n : ℤ) ^ 2 - 16) * a + (32 + ε * ((n : ℤ) + 4)) * s := by
    refine ⟨ε * q + 16 + 4 * ε, ?_⟩
    have h1 : c * q = (-16 * ε - 4) * c + ((n : ℤ) ^ 2 - 16) * ε * a + (32 * ε + (n : ℤ) + 4) * s := by
      have hb' : b = c + a - 2 * s := by omega
      have ht' : t = c - s := by omega
      rw [hb', ht'] at hq
      linarith
    have h2 : ε * (c * q) = ε * ((-16 * ε - 4) * c + ((n : ℤ) ^ 2 - 16) * ε * a + (32 * ε + (n : ℤ) + 4) * s) :=
      congrArg (ε * ·) h1
    linear_combination h2 - (16 * c - ((n : ℤ) ^ 2 - 16) * a - 32 * s) * hε2
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  lift c to ℕ using hc.le
  lift r to ℕ using hr.le
  lift s to ℕ using hs.le
  lift t to ℕ using ht.le
  have haN : 0 < a := by exact_mod_cast ha
  have abN : a < b := by exact_mod_cast ab
  have hrN : 0 < r := by exact_mod_cast hr
  have hsN : s = a + r := by exact_mod_cast hs_eq
  have htN : t = b + r := by exact_mod_cast ht_eq
  have hregN : c = a + b + 2 * r := by exact_mod_cast hreg
  have erN : r ^ 2 = a * b + 1 := by exact_mod_cast er
  have esN : s ^ 2 = a * c + 1 := by exact_mod_cast es
  have hb7680 : b < 7680 := by omega
  have hgrowthN : (4 * a * c + 1) ^ (n - 4) * a ^ 4 < b ^ 4 := by exact_mod_cast hgrowth
  have hs3 : 3 ≤ s := by
    have : 2 ≤ r := by nlinarith
    omega
  have hc_lt : b < c := by omega
  have hbc_lt : 4 * a * b < 4 * a * c + 1 := by nlinarith
  have hn_cases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · have ha_le : a ≤ 162 := by
      have h1 : 4 * a ^ 5 * b < b ^ 4 := by
        have hlt : 4 * a ^ 5 * b < (4 * a * c + 1) ^ 1 * a ^ 4 := by
          calc 4 * a ^ 5 * b = (4 * a * b) * a ^ 4 := by ring
            _ < (4 * a * c + 1) * a ^ 4 := Nat.mul_lt_mul_of_pos_right hbc_lt (pow_pos haN 4)
            _ = (4 * a * c + 1) ^ 1 * a ^ 4 := by ring
        change (4 * a * c + 1) ^ 1 * a ^ 4 < b ^ 4 at hgrowthN
        omega
      have h2 : 4 * a ^ 5 < b ^ 3 := by
        apply Nat.lt_of_mul_lt_mul_right (a := b)
        calc 4 * a ^ 5 * b < b ^ 4 := h1
          _ = b ^ 3 * b := by ring
      have h3 : b ^ 3 < 7680 ^ 3 := Nat.pow_lt_pow_left hb7680 (by decide)
      by_contra hgt
      have hpow : 163 ^ 5 ≤ a ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    rcases hε with rfl | rfl
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 9 * a ^ 2 + 41 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 9 * (a : ℤ) ^ 2 + 41 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 9 * a ^ 2 + 41 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 32 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n5_pos
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 9 * a ^ 2 + 23 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 9 * (a : ℤ) ^ 2 + 23 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 9 * a ^ 2 + 23 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 19 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n5_neg
  · have ha_le : a ≤ 12 := by
      have hbc2 : (4 * a * b) ^ 2 < (4 * a * c + 1) ^ 2 := Nat.pow_lt_pow_left hbc_lt (by decide)
      have h1 : 16 * a ^ 6 * b ^ 2 < b ^ 4 := by
        have hlt : 16 * a ^ 6 * b ^ 2 < (4 * a * c + 1) ^ 2 * a ^ 4 := by
          calc 16 * a ^ 6 * b ^ 2 = (4 * a * b) ^ 2 * a ^ 4 := by ring
            _ < (4 * a * c + 1) ^ 2 * a ^ 4 := Nat.mul_lt_mul_of_pos_right hbc2 (pow_pos haN 4)
        change (4 * a * c + 1) ^ 2 * a ^ 4 < b ^ 4 at hgrowthN
        omega
      have h2 : 16 * a ^ 6 < b ^ 2 := by
        apply Nat.lt_of_mul_lt_mul_right (a := b ^ 2)
        calc 16 * a ^ 6 * b ^ 2 < b ^ 4 := h1
          _ = b ^ 2 * b ^ 2 := by ring
      have h3 : b ^ 2 < 7680 ^ 2 := Nat.pow_lt_pow_left hb7680 (by decide)
      by_contra hgt
      have hpow : 13 ^ 6 ≤ a ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    rcases hε with rfl | rfl
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 20 * a ^ 2 + 42 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 20 * (a : ℤ) ^ 2 + 42 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 20 * a ^ 2 + 42 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 36 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n6_pos
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 20 * a ^ 2 + 22 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 20 * (a : ℤ) ^ 2 + 22 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 20 * a ^ 2 + 22 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 21 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n6_neg
  · have ha_le : a ≤ 1 := by
      have hbc3 : (4 * a * b) ^ 3 < (4 * a * c + 1) ^ 3 := Nat.pow_lt_pow_left hbc_lt (by decide)
      have h1 : 64 * a ^ 7 * b ^ 3 < b ^ 4 := by
        have hlt : 64 * a ^ 7 * b ^ 3 < (4 * a * c + 1) ^ 3 * a ^ 4 := by
          calc 64 * a ^ 7 * b ^ 3 = (4 * a * b) ^ 3 * a ^ 4 := by ring
            _ < (4 * a * c + 1) ^ 3 * a ^ 4 := Nat.mul_lt_mul_of_pos_right hbc3 (pow_pos haN 4)
        change (4 * a * c + 1) ^ 3 * a ^ 4 < b ^ 4 at hgrowthN
        omega
      have h2 : 64 * a ^ 7 < b := by
        apply Nat.lt_of_mul_lt_mul_right (a := b ^ 3)
        calc 64 * a ^ 7 * b ^ 3 < b ^ 4 := h1
          _ = b * b ^ 3 := by ring
      by_contra hgt
      have hpow : 2 ^ 7 ≤ a ^ 7 := Nat.pow_le_pow_left (by omega) 7
      omega
    rcases hε with rfl | rfl
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 33 * a ^ 2 + 43 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 33 * (a : ℤ) ^ 2 + 43 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 33 * a ^ 2 + 43 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 40 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n7_pos
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 33 * a ^ 2 + 21 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 33 * (a : ℤ) ^ 2 + 21 * (a : ℤ) * (s : ℤ) := by
          linear_combination (a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 33 * a ^ 2 + 21 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have hk_le : kZ ≤ 23 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case haN abN hb7680 hregN hrN hsN htN erN esN (by omega) heqN hgrowthN heval_eq ha_le hk_le excl_n7_neg

/-- Direct wrapper matching `FiniteReduction.H4` at `m = 4` on the regular branch `c = a + b + 2 * r`,
collapsing both unit and nonunit seeds via `r * c - s * t = 1`. -/
theorem H4_regular_m4
    (a b c r s t v U V : ℤ) (P Q : ℕ → ℤ) (n : ℕ)
    (ha : 0 < a) (ab : a < b) (_cg : a + b < c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (hreg : c = a + b + 2 * r)
    (hb_lt : b < 30 * (4 : ℤ) ^ 4)
    (hn_lo : 4 < n) (hn_hi : n < 8)
    (hgrowth : (4 * a * c + 1) ^ (n - 4) * a ^ 4 < b ^ 4)
    (hcong : c ∣ ((n : ℤ) ^ 2 * a - 16 * b) * v + (n : ℤ) * U - 4 * V)
    (hseed : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((v = ε ∧ U = s ∧ V = t) ∨
       (v = ε * (r * c - s * t) ∧ U = r + a * (r * c - s * t) ∧ V = r + b * (r * c - s * t))))
    (hP0 : P 0 = v) (hP1 : P 1 = (2 * a * c + 1) * v + 2 * c * U)
    (hPstep : ∀ i, P (i + 2) = 2 * (2 * a * c + 1) * P (i + 1) - P i)
    (hQ0 : Q 0 = v) (hQ1 : Q 1 = (2 * b * c + 1) * v + 2 * c * V)
    (hQstep : ∀ i, Q (i + 2) = 2 * (2 * b * c + 1) * Q (i + 1) - Q i)
    (hhit : P n = Q 4) : False := by
  have hs_eq : s = a + r := by
    have hsq : s ^ 2 = (a + r) ^ 2 := by rw [es, hreg]; linear_combination -er
    nlinarith
  have ht_eq : t = b + r := by
    have hsq : t ^ 2 = (b + r) ^ 2 := by rw [et, hreg]; linear_combination -er
    nlinarith
  have hrcst : r * c - s * t = 1 := by rw [hreg, hs_eq, ht_eq]; linear_combination er
  obtain ⟨ε, hε, hcase⟩ := hseed
  have hvUV : v = ε ∧ U = s ∧ V = t := by
    rcases hcase with ⟨hv, hU, hV⟩ | ⟨hv, hU, hV⟩
    · exact ⟨hv, hU, hV⟩
    · rw [hrcst] at hv hU hV
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hv, hU, hV⟩ := hvUV
  rw [hv,hU,hV] at hcong
  rw [hv] at hP0 hQ0
  rw [hv,hU] at hP1
  rw [hv,hV] at hQ1
  exact regular_m4_impossible a b c r s t P Q n ε ha ab hr hs ht er es et hreg hb_lt
    hn_lo hn_hi hgrowth hε hcong hP0 hP1 hPstep hQ0 hQ1 hQstep hhit

end QuadM4Regular


theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := QuadM4Regular.H4_regular_m4
