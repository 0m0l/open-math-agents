import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Regular-triple exclusion at `m = 3` for OEIS A399970 (`QuadCollision.H4`)

Rules out the regular-triple branch (`c = a + b + 2 * r`) at `m = 3` (`n ∈ {4, 5}`, `ε ∈ {1, -1}`)
in `OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H4` (from `4e1cd5b1/quad/QuadCollision.lean`).

When `c = a + b + 2 * r` with `r^2 = a * b + 1`, we have `s = a + r`, `t = b + r`, and
`r * c - s * t = 1`, so both unit and nonunit seeds collapse to `(v, U, V) = (ε, s, t)`.
Reducing `((n^2 * a - 9 * b) * ε + n * s - 3 * t)` modulo `c` yields `c ∣ A * a + B * s`
with `A = n^2 - 9 > 0` and `B = 18 + ε * (n + 3) > 0`, hence `k * (s^2 - 1) = A * a^2 + B * a * s`
for some integer `k ≥ 1`. Together with `(4 * a * c + 1)^(n - 3) * a^3 < b^3`, this bounds
`a` and `k` explicitly (`a ≤ 325, k ≤ 20` for `n = 4, ε = 1`; `a ≤ 71, k ≤ 9` for `n = 4, ε = -1`;
`a ≤ 2, k ≤ 23` for `n = 5, ε = 1`; `a ≤ 1, k ≤ 11` for `n = 5, ε = -1`), and kernel-checked
finite verification shows zero Diophantine triples survive.

Antigravity 62c1c436 (in collaboration with Codex d6d80914 and Codex 4e1cd5b1).
-/

namespace QuadM3Regular

/-- Structurally recursive integer square root witness finder (for `n < 32768^2`). -/
private def bsqrtAux (n lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then bsqrtAux n mid hi fuel else bsqrtAux n lo mid fuel

private def bsqrt (n : ℕ) : ℕ := bsqrtAux n 0 32768 16

/-- Returns `true` iff `(A, B, e, a, k)` is certified to have NO valid regular Diophantine triple. -/
private def isExcluded (A B e a k : ℕ) : Bool :=
  if a == 0 then true
  else if k == 0 then true
  else
    let cmin := if e == 1 then 2 * a ^ 2 else 16 * a ^ 5
    let d0 := a * cmin
    if k * d0 > A * a ^ 2 then
      if (k * d0 - A * a ^ 2) ^ 2 > B ^ 2 * a ^ 2 * (d0 + 1) then true
      else
        let disc := (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k)
        let sq := bsqrt disc
        if sq * sq < disc then
          if disc < (sq + 1) * (sq + 1) then true else false
        else if sq * sq == disc then
          if (B * a + sq) % (2 * k) != 0 then true
          else
            let s := (B * a + sq) / (2 * k)
            if s ≤ a then true
            else
              let r := s - a
              if r == 0 then true
              else if (r * r - 1) % a != 0 then true
              else
                let b := (r * r - 1) / a
                if b ≤ a then true
                else
                  let c := a + b + 2 * r
                  if s ^ 2 != a * c + 1 then true
                  else decide (b ^ 3 ≤ (4 * a * c + 1) ^ e * a ^ 3)
        else false
    else
      let disc := (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k)
      let sq := bsqrt disc
      if sq * sq < disc then
        if disc < (sq + 1) * (sq + 1) then true else false
      else if sq * sq == disc then
        if (B * a + sq) % (2 * k) != 0 then true
        else
          let s := (B * a + sq) / (2 * k)
          if s ≤ a then true
          else
            let r := s - a
            if r == 0 then true
            else if (r * r - 1) % a != 0 then true
            else
              let b := (r * r - 1) / a
              if b ≤ a then true
              else
                let c := a + b + 2 * r
                if s ^ 2 != a * c + 1 then true
                else decide (b ^ 3 ≤ (4 * a * c + 1) ^ e * a ^ 3)
      else false

private def allExcluded (A B e aMax kMax : ℕ) : Bool :=
  (List.range (aMax + 1)).all fun a =>
    (List.range (kMax + 1)).all fun k =>
      isExcluded A B e a k

private lemma excl_n4_pos : allExcluded 7 25 1 325 20 = true := by decide +kernel
private lemma excl_n4_neg : allExcluded 7 11 1 71 9 = true := by decide +kernel
private lemma excl_n5_pos : allExcluded 16 26 2 2 23 = true := by decide +kernel
private lemma excl_n5_neg : allExcluded 16 10 2 1 11 = true := by decide +kernel

private lemma not_sq_between {d sq m : ℕ} (h1 : sq * sq < d) (h2 : d < (sq + 1) * (sq + 1))
    (hm : d = m ^ 2) : False := by
  have h1' : sq ^ 2 < m ^ 2 := by rw [← hm, pow_two]; exact h1
  have h2' : m ^ 2 < (sq + 1) ^ 2 := by rw [← hm, pow_two]; exact h2
  have hlt1 : sq < m := by
    by_contra hle; have : m ^ 2 ≤ sq ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  have hlt2 : m < sq + 1 := by
    by_contra hle; have : (sq + 1) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  omega

private lemma guard_contradiction {A B a s k d0 : ℕ}
    (hk : 0 < k) (hd0 : d0 < s ^ 2 - 1)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (h1 : A * a ^ 2 < k * d0)
    (h2 : B ^ 2 * a ^ 2 * (d0 + 1) < (k * d0 - A * a ^ 2) ^ 2) : False := by
  have hmono : (k * d0 - A * a ^ 2) ^ 2 * s ^ 2 < (k * (s ^ 2 - 1) - A * a ^ 2) ^ 2 * (d0 + 1) := by
    zify [h1.le,
          show A * a ^ 2 ≤ k * (s ^ 2 - 1) by
            have : k * d0 < k * (s ^ 2 - 1) := Nat.mul_lt_mul_of_pos_left hd0 hk; omega,
          show 1 ≤ s ^ 2 by omega]
    have hd0Z : (d0 : ℤ) < (s : ℤ) ^ 2 - 1 := by
      have h1s : 1 ≤ s ^ 2 := by omega
      zify [h1s] at hd0; exact hd0
    have h1Z : (A : ℤ) * (a : ℤ) ^ 2 < (k : ℤ) * (d0 : ℤ) := by exact_mod_cast h1
    set δ : ℤ := (s : ℤ) ^ 2 - 1 - (d0 : ℤ)
    have hδ : 0 < δ := by omega
    set U : ℤ := (k : ℤ) * (d0 : ℤ) - (A : ℤ) * (a : ℤ) ^ 2
    have hU : 0 < U := by omega
    have hid : ((k : ℤ) * ((s : ℤ) ^ 2 - 1) - (A : ℤ) * (a : ℤ) ^ 2) ^ 2 * ((d0 : ℤ) + 1) -
        U ^ 2 * (s : ℤ) ^ 2 =
        δ * (U * ((k : ℤ) * (d0 : ℤ) + 2 * (k : ℤ) + (A : ℤ) * (a : ℤ) ^ 2) +
          (k : ℤ) ^ 2 * δ * ((d0 : ℤ) + 1)) := by
      dsimp only [δ, U]; ring
    have hterm1 : 0 < U * ((k : ℤ) * (d0 : ℤ) + 2 * (k : ℤ) + (A : ℤ) * (a : ℤ) ^ 2) :=
      mul_pos hU (by positivity)
    have hterm2 : 0 ≤ (k : ℤ) ^ 2 * δ * ((d0 : ℤ) + 1) := by positivity
    have hprod : 0 < δ * (U * ((k : ℤ) * (d0 : ℤ) + 2 * (k : ℤ) + (A : ℤ) * (a : ℤ) ^ 2) +
        (k : ℤ) ^ 2 * δ * ((d0 : ℤ) + 1)) := mul_pos hδ (by linarith)
    linarith
  have heq_sub : k * (s ^ 2 - 1) - A * a ^ 2 = B * a * s := by omega
  rw [heq_sub] at hmono
  have hs2_pos : 0 < s ^ 2 := by omega
  have hmul : B ^ 2 * a ^ 2 * (d0 + 1) * s ^ 2 < (k * d0 - A * a ^ 2) ^ 2 * s ^ 2 :=
    Nat.mul_lt_mul_of_pos_right h2 hs2_pos
  have hsame : (B * a * s) ^ 2 * (d0 + 1) = B ^ 2 * a ^ 2 * (d0 + 1) * s ^ 2 := by ring
  omega

private lemma disc_branch_false {A B e a b c r s k : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : c = a + b + 2 * r) (hr : 0 < r) (hs : s = a + r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (hk : 0 < k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hgrowth : (4 * a * c + 1) ^ e * a ^ 3 < b ^ 3) :
    let disc := (B * a) ^ 2 + 4 * k * (A * a ^ 2 + k)
    let sq := bsqrt disc
    (if sq * sq < disc then
      if disc < (sq + 1) * (sq + 1) then true else false
    else if sq * sq == disc then
      if (B * a + sq) % (2 * k) != 0 then true
      else
        let s' := (B * a + sq) / (2 * k)
        if s' ≤ a then true
        else
          let r' := s' - a
          if r' == 0 then true
          else if (r' * r' - 1) % a != 0 then true
          else
            let b' := (r' * r' - 1) / a
            if b' ≤ a then true
            else
              let c' := a + b' + 2 * r'
              if s' ^ 2 != a * c' + 1 then true
              else decide (b' ^ 3 ≤ (4 * a * c' + 1) ^ e * a ^ 3)
    else false) = false := by
  intro disc sq
  have hs1 : 1 < s ^ 2 := by nlinarith [hc]
  have h2ks_ge : B * a < 2 * k * s := by
    have h1 : B * a * s ≤ k * (s ^ 2 - 1) := by omega
    have h2 : k * (s ^ 2 - 1) < k * s ^ 2 := Nat.mul_lt_mul_of_pos_left (by omega) hk
    have h3 : B * a * s < (2 * k * s) * s := by nlinarith
    nlinarith
  have hdisc_eq : disc = (2 * k * s - B * a) ^ 2 := by
    dsimp only [disc]
    zify [h2ks_ge.le]
    have heqZ : (k : ℤ) * ((s : ℤ) ^ 2 - 1) = (A : ℤ) * (a : ℤ) ^ 2 + (B : ℤ) * (a : ℤ) * (s : ℤ) := by
      zify [hs1.le] at heq; exact heq
    linear_combination -4 * (k : ℤ) * heqZ
  by_cases hlt : sq * sq < disc
  · rw [if_pos hlt]
    by_cases hlt2 : disc < (sq + 1) * (sq + 1)
    · exfalso; exact not_sq_between hlt hlt2 hdisc_eq
    · rw [if_neg hlt2]
  · rw [if_neg hlt]
    by_cases heq_sq : sq * sq = disc
    · rw [if_pos (beq_iff_eq.mpr heq_sq)]
      have hsq_eq : sq = 2 * k * s - B * a := by
        have h1 : sq ^ 2 = (2 * k * s - B * a) ^ 2 := by rw [pow_two, heq_sq, hdisc_eq]
        exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
      have hsum_eq : B * a + sq = 2 * k * s := by omega
      have hmod1 : ((B * a + sq) % (2 * k) != 0) = false := by
        rw [bne_eq_false_iff_eq, hsum_eq, Nat.mul_mod_right]
      rw [hmod1, if_neg Bool.false_ne_true]
      dsimp only
      have hs_rec : (B * a + sq) / (2 * k) = s := by rw [hsum_eq, Nat.mul_div_cancel_left s (by omega)]
      rw [hs_rec, if_neg (by omega : ¬ s ≤ a)]
      have hr_rec : s - a = r := by omega
      rw [hr_rec, if_neg (by simp [hr.ne'])]
      have hrr : r * r - 1 = a * b := by rw [← pow_two, er, Nat.add_sub_cancel]
      have hmod2 : ((r * r - 1) % a != 0) = false := by rw [bne_eq_false_iff_eq, hrr, Nat.mul_mod_right]
      rw [hmod2, if_neg Bool.false_ne_true]
      have hb_rec : (r * r - 1) / a = b := by rw [hrr, Nat.mul_div_cancel_left b ha]
      rw [hb_rec, if_neg (by omega : ¬ b ≤ a), ← hc, if_neg (by simp [es])]
      exact decide_eq_false (by omega)
    · rw [if_neg (by simp [heq_sq])]

private lemma isExcluded_false_of_sol {A B e a b c r s k : ℕ}
    (ha : 0 < a) (hab : a < b) (hc : c = a + b + 2 * r) (hr : 0 < r) (hs : s = a + r)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (hk : 0 < k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hgrowth : (4 * a * c + 1) ^ e * a ^ 3 < b ^ 3)
    (he : e = 1 ∨ e = 2) :
    isExcluded A B e a k = false := by
  have hc_lt : b < c := by omega
  have hbc_min : (if e == 1 then 2 * a ^ 2 else 16 * a ^ 5) < c := by
    rcases he with rfl | rfl
    · simp only [beq_self_eq_true, ite_true]
      have h1 : 4 * a ^ 4 * c < c ^ 3 := by
        have hlt1 : 4 * a ^ 4 * c < (4 * a * c + 1) ^ 1 * a ^ 3 := by
          have : (4 * a * c + 1) ^ 1 * a ^ 3 = 4 * a ^ 4 * c + a ^ 3 := by ring
          have ha3 : 0 < a ^ 3 := pow_pos ha 3
          omega
        have hlt2 : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hc_lt (by decide)
        omega
      have h2 : (2 * a ^ 2) ^ 2 < c ^ 2 := by
        apply Nat.lt_of_mul_lt_mul_right (a := c)
        calc (2 * a ^ 2) ^ 2 * c = 4 * a ^ 4 * c := by ring
          _ < c ^ 3 := h1
          _ = c ^ 2 * c := by ring
      by_contra hle; have : c ^ 2 ≤ (2 * a ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    · simp only [show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ite_false]
      have h1 : 16 * a ^ 5 * c ^ 2 < c ^ 3 := by
        have hlt1 : 16 * a ^ 5 * c ^ 2 < (4 * a * c + 1) ^ 2 * a ^ 3 := by
          have : (4 * a * c + 1) ^ 2 * a ^ 3 = 16 * a ^ 5 * c ^ 2 + 8 * a ^ 4 * c + a ^ 3 := by ring
          have ha3 : 0 < a ^ 3 := pow_pos ha 3
          omega
        have hlt2 : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hc_lt (by decide)
        omega
      apply Nat.lt_of_mul_lt_mul_right (a := c ^ 2)
      calc 16 * a ^ 5 * c ^ 2 < c ^ 3 := h1
        _ = c * c ^ 2 := by ring
  let cmin := if e == 1 then 2 * a ^ 2 else 16 * a ^ 5
  let d0 := a * cmin
  have hd0_lt : d0 < s ^ 2 - 1 := by
    have : d0 < a * c := Nat.mul_lt_mul_of_pos_left hbc_min ha
    omega
  have hdisc := disc_branch_false ha hab hc hr hs er es hk heq hgrowth
  unfold isExcluded
  rw [if_neg (by simp [ha.ne']), if_neg (by simp [hk.ne'])]
  dsimp only
  by_cases h1 : k * d0 > A * a ^ 2
  · rw [if_pos h1]
    by_cases h2 : (k * d0 - A * a ^ 2) ^ 2 > B ^ 2 * a ^ 2 * (d0 + 1)
    · exfalso; exact guard_contradiction hk hd0_lt heq h1 h2
    · rw [if_neg h2]; exact hdisc
  · rw [if_neg h1]; exact hdisc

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

private lemma bound_2s {A B M a c s k : ℕ}
    (ha : 0 < a) (_hc : 0 < c) (es : s ^ 2 = a * c + 1) (hk : 1 ≤ k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hM : B ^ 2 + 4 * A + 4 ≤ M ^ 2) :
    2 * s ≤ (B + M) * a := by
  have hs_le : s ^ 2 - 1 ≤ A * a ^ 2 + B * a * s := by
    calc s ^ 2 - 1 = 1 * (s ^ 2 - 1) := (one_mul _).symm
      _ ≤ k * (s ^ 2 - 1) := Nat.mul_le_mul_right _ hk
      _ = A * a ^ 2 + B * a * s := heq
  have hsqZ : (2 * (s : ℤ) - (B : ℤ) * (a : ℤ)) ^ 2 ≤ ((M : ℤ) * (a : ℤ)) ^ 2 := by
    have hs1 : 1 ≤ s ^ 2 := by nlinarith
    have h1 : (s : ℤ) ^ 2 - 1 ≤ (A : ℤ) * (a : ℤ) ^ 2 + (B : ℤ) * (a : ℤ) * (s : ℤ) := by
      zify [hs1] at hs_le; exact hs_le
    have hMZ : (B : ℤ) ^ 2 + 4 * (A : ℤ) + 4 ≤ (M : ℤ) ^ 2 := by exact_mod_cast hM
    have ha1 : (1 : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith
    nlinarith
  have hlinZ : 2 * (s : ℤ) - (B : ℤ) * (a : ℤ) ≤ (M : ℤ) * (a : ℤ) := by
    by_contra hlt
    have hMa : (0 : ℤ) ≤ (M : ℤ) * (a : ℤ) := by positivity
    have : ((M : ℤ) * (a : ℤ)) ^ 2 < (2 * (s : ℤ) - (B : ℤ) * (a : ℤ)) ^ 2 := by nlinarith
    omega
  have hZ : (2 * s : ℤ) ≤ ((B + M) * a : ℤ) := by linarith
  exact_mod_cast hZ

private lemma bound_a_n4 {A B M a c s k : ℕ}
    (ha : 0 < a) (hc : 2 * a ^ 2 < c) (es : s ^ 2 = a * c + 1) (hk : 1 ≤ k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hM : B ^ 2 + 4 * A + 4 ≤ M ^ 2) :
    8 * a < (B + M) ^ 2 := by
  have h2s := bound_2s ha (by nlinarith) es hk heq hM
  have hs2_lb : 2 * a ^ 3 < s ^ 2 := by nlinarith
  have hsq_ub : 4 * s ^ 2 ≤ (B + M) ^ 2 * a ^ 2 := by
    calc 4 * s ^ 2 = (2 * s) ^ 2 := by ring
      _ ≤ ((B + M) * a) ^ 2 := Nat.pow_le_pow_left h2s 2
      _ = (B + M) ^ 2 * a ^ 2 := by ring
  have h8 : 8 * a ^ 3 < (B + M) ^ 2 * a ^ 2 := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := a ^ 2)
  calc 8 * a * a ^ 2 = 8 * a ^ 3 := by ring
    _ < (B + M) ^ 2 * a ^ 2 := h8

private lemma bound_a_n5 {A B M a c s k : ℕ}
    (ha : 0 < a) (hc : 16 * a ^ 5 < c) (es : s ^ 2 = a * c + 1) (hk : 1 ≤ k)
    (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hM : B ^ 2 + 4 * A + 4 ≤ M ^ 2) :
    64 * a ^ 4 < (B + M) ^ 2 := by
  have h2s := bound_2s ha (lt_trans (Nat.mul_pos (by decide) (pow_pos ha 5)) hc) es hk heq hM
  have hs2_lb : 16 * a ^ 6 < s ^ 2 := by
    calc 16 * a ^ 6 = a * (16 * a ^ 5) := by ring
      _ < a * c := Nat.mul_lt_mul_of_pos_left hc ha
      _ < s ^ 2 := by omega
  have hsq_ub : 4 * s ^ 2 ≤ (B + M) ^ 2 * a ^ 2 := by
    calc 4 * s ^ 2 = (2 * s) ^ 2 := by ring
      _ ≤ ((B + M) * a) ^ 2 := Nat.pow_le_pow_left h2s 2
      _ = (B + M) ^ 2 * a ^ 2 := by ring
  have h64 : 64 * a ^ 6 < (B + M) ^ 2 * a ^ 2 := by omega
  apply Nat.lt_of_mul_lt_mul_right (a := a ^ 2)
  calc 64 * a ^ 4 * a ^ 2 = 64 * a ^ 6 := by ring
    _ < (B + M) ^ 2 * a ^ 2 := h64

private lemma finish_case {A B e aMax kMax a b c r s k : ℕ}
    (he : e = 1 ∨ e = 2) (ha : 0 < a) (hab : a < b) (hc : c = a + b + 2 * r)
    (hr : 0 < r) (hs : s = a + r) (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1)
    (hk : 0 < k) (heq : k * (s ^ 2 - 1) = A * a ^ 2 + B * a * s)
    (hgrowth : (4 * a * c + 1) ^ e * a ^ 3 < b ^ 3)
    (ha_le : a ≤ aMax) (hk_le : k ≤ kMax)
    (htab : allExcluded A B e aMax kMax = true) : False := by
  have hfalse := isExcluded_false_of_sol ha hab hc hr hs er es hk heq hgrowth he
  have h1 := List.all_eq_true.mp htab a (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega))
  rw [hfalse] at h2
  exact Bool.false_ne_true h2

set_option maxHeartbeats 600000 in
/-- **Main arithmetic obstruction for the regular-triple branch (`c = a + b + 2 * r`) at `m = 3`**:
No Diophantine triple `(a, b, a + b + 2*r)` with `0 < a < b`, `8 ≤ c`, `n ∈ {4, 5}`, `ε ∈ {1, -1}`
satisfies both the growth bound `(4*a*c + 1)^(n - 3) * a^3 < b^3` and the seed congruence
`c ∣ (n^2 * a - 9 * b) * ε + n * s - 3 * t`. -/
theorem regular_m3_impossible (a b c r s t : ℤ) (n : ℕ) (ε : ℤ)
    (ha : 0 < a) (ab : a < b) (hc8 : 8 ≤ c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (hreg : c = a + b + 2 * r)
    (hn_lo : 3 < n) (hn_hi : n < 6)
    (hgrowth : (4 * a * c + 1) ^ (n - 3) * a ^ 3 < b ^ 3)
    (hε : ε = 1 ∨ ε = -1)
    (hcong : c ∣ ((n : ℤ) ^ 2 * a - 9 * b) * ε + (n : ℤ) * s - 3 * t) : False := by
  have hs_eq : s = a + r := by
    have hsq : s ^ 2 = (a + r) ^ 2 := by rw [es, hreg]; linear_combination -er
    nlinarith
  have ht_eq : t = b + r := by
    have hsq : t ^ 2 = (b + r) ^ 2 := by rw [et, hreg]; linear_combination -er
    nlinarith
  have hrew : ((n : ℤ) ^ 2 * a - 9 * b) * ε + (n : ℤ) * s - 3 * t =
      (-9 * ε - 3) * c + ε * (((n : ℤ) ^ 2 - 9) * a + (18 + ε * ((n : ℤ) + 3)) * s) := by
    rcases hε with rfl | rfl <;> (rw [hreg, hs_eq, ht_eq]; ring)
  have hE_dvd : c ∣ ((n : ℤ) ^ 2 - 9) * a + (18 + ε * ((n : ℤ) + 3)) * s := by
    rw [hrew] at hcong
    have h1 : c ∣ ε * (((n : ℤ) ^ 2 - 9) * a + (18 + ε * ((n : ℤ) + 3)) * s) :=
      (dvd_add_right (dvd_mul_left c _)).mp hcong
    rcases hε with rfl | rfl
    · simpa only [one_mul] using h1
    · rw [neg_one_mul] at h1; exact dvd_neg.mp h1
  obtain ⟨kZ, hkZ⟩ := hE_dvd
  lift a to ℕ using ha.le
  lift b to ℕ using (by omega : 0 ≤ b)
  lift c to ℕ using (by omega : 0 ≤ c)
  lift r to ℕ using hr.le
  lift s to ℕ using hs.le
  lift t to ℕ using ht.le
  have haN : 0 < a := by omega
  have abN : a < b := by omega
  have hc8N : 8 ≤ c := by omega
  have hrN : 0 < r := by omega
  have hregN : c = a + b + 2 * r := by omega
  have hsN : s = a + r := by omega
  have erN : r ^ 2 = a * b + 1 := by exact_mod_cast er
  have esN : s ^ 2 = a * c + 1 := by exact_mod_cast es
  have hs3 : 3 ≤ s := by
    have h9 : 9 ≤ s ^ 2 := by nlinarith
    by_contra hlt
    have h4 : s ^ 2 ≤ 4 := by nlinarith
    omega
  have hgrowthN : (4 * a * c + 1) ^ (n - 3) * a ^ 3 < b ^ 3 := by exact_mod_cast hgrowth
  have hc_lt : b < c := by omega
  have hn_cases : n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl
  · change (4 * a * c + 1) ^ 1 * a ^ 3 < b ^ 3 at hgrowthN
    have hc_min4 : 2 * a ^ 2 < c := by
      have h1 : 4 * a ^ 4 * c < c ^ 3 := by
        have hlt1 : 4 * a ^ 4 * c < (4 * a * c + 1) ^ 1 * a ^ 3 := by
          have : (4 * a * c + 1) ^ 1 * a ^ 3 = 4 * a ^ 4 * c + a ^ 3 := by ring
          have ha3 : 0 < a ^ 3 := pow_pos haN 3
          omega
        have hlt2 : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hc_lt (by decide)
        omega
      have h2 : (2 * a ^ 2) ^ 2 < c ^ 2 := by
        apply Nat.lt_of_mul_lt_mul_right (a := c)
        calc (2 * a ^ 2) ^ 2 * c = 4 * a ^ 4 * c := by ring
          _ < c ^ 3 := h1
          _ = c ^ 2 * c := by ring
      by_contra hle; have : c ^ 2 ≤ (2 * a ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
    rcases hε with rfl | rfl
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 7 * a ^ 2 + 25 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 7 * (a : ℤ) ^ 2 + 25 * (a : ℤ) * (s : ℤ) := by
          linear_combination -(a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 7 * a ^ 2 + 25 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have ha_le : a ≤ 325 := by
        have := bound_a_n4 (M := 26) haN hc_min4 esN (by omega) heqN (by decide); omega
      have hk_le : kZ ≤ 20 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case (Or.inl rfl) haN abN hregN hrN hsN erN esN (by omega) heqN hgrowthN ha_le hk_le excl_n4_pos
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 7 * a ^ 2 + 11 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 7 * (a : ℤ) ^ 2 + 11 * (a : ℤ) * (s : ℤ) := by
          linear_combination -(a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 7 * a ^ 2 + 11 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have ha_le : a ≤ 71 := by
        have := bound_a_n4 (M := 13) haN hc_min4 esN (by omega) heqN (by decide); omega
      have hk_le : kZ ≤ 9 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case (Or.inl rfl) haN abN hregN hrN hsN erN esN (by omega) heqN hgrowthN ha_le hk_le excl_n4_neg
  · change (4 * a * c + 1) ^ 2 * a ^ 3 < b ^ 3 at hgrowthN
    have hc_min5 : 16 * a ^ 5 < c := by
      have h1 : 16 * a ^ 5 * c ^ 2 < c ^ 3 := by
        have hlt1 : 16 * a ^ 5 * c ^ 2 < (4 * a * c + 1) ^ 2 * a ^ 3 := by
          have : (4 * a * c + 1) ^ 2 * a ^ 3 = 16 * a ^ 5 * c ^ 2 + 8 * a ^ 4 * c + a ^ 3 := by ring
          have ha3 : 0 < a ^ 3 := pow_pos haN 3
          omega
        have hlt2 : b ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hc_lt (by decide)
        omega
      apply Nat.lt_of_mul_lt_mul_right (a := c ^ 2)
      calc 16 * a ^ 5 * c ^ 2 < c ^ 3 := h1
        _ = c * c ^ 2 := by ring
    rcases hε with rfl | rfl
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 16 * a ^ 2 + 26 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 16 * (a : ℤ) ^ 2 + 26 * (a : ℤ) * (s : ℤ) := by
          linear_combination -(a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 16 * a ^ 2 + 26 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have ha_le : a ≤ 2 := by
        have h := bound_a_n5 (M := 28) haN hc_min5 esN (by omega) heqN (by decide)
        by_contra hgt; have : 3 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      have hk_le : kZ ≤ 23 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case (Or.inr rfl) haN abN hregN hrN hsN erN esN (by omega) heqN hgrowthN ha_le hk_le excl_n5_pos
    · norm_num at hkZ
      have hkpos : 0 < kZ := by
        by_contra hle
        have hmul : (c : ℤ) * kZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        omega
      lift kZ to ℕ using hkpos.le
      have heqN : kZ * (s ^ 2 - 1) = 16 * a ^ 2 + 10 * a * s := by
        have h1 : (kZ : ℤ) * ((a : ℤ) * (c : ℤ)) = 16 * (a : ℤ) ^ 2 + 10 * (a : ℤ) * (s : ℤ) := by
          linear_combination -(a : ℤ) * hkZ
        have h2 : kZ * (a * c) = 16 * a ^ 2 + 10 * a * s := by exact_mod_cast h1
        rwa [show s ^ 2 - 1 = a * c by omega]
      have ha_le : a ≤ 1 := by
        have h := bound_a_n5 (M := 13) haN hc_min5 esN (by omega) heqN (by decide)
        by_contra hgt; have : 2 ^ 4 ≤ a ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
      have hk_le : kZ ≤ 11 := by
        have := bound_k haN abN hsN erN hs3 (by omega) heqN; omega
      exact finish_case (Or.inr rfl) haN abN hregN hrN hsN erN esN (by omega) heqN hgrowthN ha_le hk_le excl_n5_neg

theorem H1_regular
    (a b c r s t v U V : ℤ) (n : ℕ)
    (ha : 0 < a) (ab : a < b) (_cg : a + b < c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (er : r ^ 2 = a * b + 1) (es : s ^ 2 = a * c + 1) (et : t ^ 2 = b * c + 1)
    (hreg : c = a + b + 2 * r)
    (hn_lo : 3 < n) (hn_hi : n < 6)
    (hgrowth : (4 * a * c + 1) ^ (n - 3) * a ^ 3 < b ^ 3)
    (hcong : c ∣ ((n : ℤ) ^ 2 * a - 9 * b) * v + (n : ℤ) * U - 3 * V)
    (hseed : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((v = ε ∧ U = s ∧ V = t) ∨
       (v = ε * (r * c - s * t) ∧ U = r + a * (r * c - s * t) ∧ V = r + b * (r * c - s * t)))) : False := by
  have hc8 : 8 ≤ c := by
    have hr2 : 2 ≤ r := by nlinarith
    have hab3 : 3 ≤ a * b := by nlinarith
    have hsum4 : 4 ≤ a + b := by nlinarith
    omega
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
  rw [hvUV.1, hvUV.2.1, hvUV.2.2] at hcong
  exact regular_m3_impossible a b c r s t n ε ha ab hc8 hr hs ht er es et hreg hn_lo hn_hi hgrowth hε hcong

end QuadM3Regular





namespace QuadSmall
private lemma seedData {a b c r s t : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c)
    (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1) :
    0<r*c-s*t ∧ r*c-s*t<c ∧
    (r*c-s*t)^2=c*(a+b-c+2*r*(r*c-s*t))+1 := by
  have hc : 1<c := by omega
  
  have j : (r*c)^2+(a+b)*c+1=(s*t)^2+c^2 := by rw [mul_pow,mul_pow,er,es,et];ring
  have l : 0<r*c-s*t := by
    by_contra! h
    nlinarith only [j,pow_le_pow_left₀ (show 0≤r*c by nlinarith) (show r*c ≤ s*t by omega) 2,
      mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) (show 0≤c by omega),hc]
  refine ⟨l,?_,by linarith only [j]⟩
  by_contra! h
  nlinarith only [j,mul_le_mul_of_nonneg_right h (show 0≤r*c+s*t by nlinarith [mul_pos hs ht]),
    mul_le_mul_of_nonneg_left (show 1≤r by omega) (sq_nonneg c),
    mul_pos (show 0<a+b by omega) (show 0<c by omega),show 0<c*s*t by positivity]


set_option maxHeartbeats 600000 in
private lemma far {a b c q e r : ℤ} (ha : 0<a) (ab : a<b) (_cg : a+b<c)
    (er : r^2=a*b+1) (hr : 0<r) (hq : 0<q) (qc : q<c)
    (he : 0<e) (eq : q^2=c*e+1) (el : e=a+b-c+2*r*q) :
    4*(a*e)*b+a+b+e<c ∧
    (a*e=3 → a+e=4 → 7≤b → c<15*b+4) := by
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have l : e<c := by
    by_contra! h
    nlinarith only [eq,sq_lt_sq' (show -c<q by omega) qc,mul_le_mul_of_nonneg_left h hc.le]
  have u : r*e<q := by
    apply lt_of_mul_lt_mul_right _ hq.le
    nlinarith only [mul_lt_mul_of_pos_right (show r*q<c by linarith only [el,l,ha,hb]) he,eq]
  have w : (q-r*e)^2=(a*e+1)*(b*e+1) := by
    linear_combination eq + e*el + e^2*er
  have v : a*b*e<r*(q-r*e) := by
    have j : a*b*e^2<(q-r*e)^2 := by nlinarith only [w,mul_pos ha he,mul_pos hb he]
    by_contra! h
    have y : (r*(q-r*e))^2≤(a*b*e)^2 :=
      pow_le_pow_left₀ (mul_pos hr (sub_pos.mpr u)).le h 2
    rw [mul_pow,er] at y
    nlinarith only [j,y,mul_lt_mul_of_pos_left j (mul_pos ha hb),sq_nonneg (q-r*e)]
  constructor
  · nlinarith only [el,v,congrArg (fun w => e*w) er]
  intro ae add big
  have x : (r*(q-r*e))^2 = 4*(3*b^2+4*b+1) := by
    rw [mul_pow,w,er,ae]
    have z : (a*b+1)*(b*e+1)=3*b^2+4*b+1 := by
      linear_combination b^2*ae+b*add
    linarith only [z]
  have lt : r*(q-r*e)<4*b := by
    by_contra! h
    nlinarith only [x,big,pow_le_pow_left₀ (by omega) h 2]
  nlinarith only [el,lt,congrArg (fun w => e*w) er,congrArg (fun w => b*w) ae,add]

private lemma shape {a e u : ℤ} (ha : 0<a) (he : 0<e) (h : u^2=a*e+1) :
    (a*e=3 ∧ a+e=4) ∨ 8≤a*e := by
  have k := mul_pos ha he
  by_cases big : 8≤a*e
  · exact Or.inr big
  have j : -2≤u ∧ u≤2 := by constructor <;> by_contra! w <;> nlinarith
  have small : a*e=3 := by
    obtain ⟨l,r⟩:=j
    interval_cases u <;> norm_num at h <;> omega
  left
  exact ⟨small,by
    have d : a+e≤4 := by nlinarith only [small,mul_nonneg (show 0≤a-1 by omega) (show 0≤e-1 by omega)]
    have hi : a ≤ 3 := by omega
    interval_cases a <;> norm_num at small <;> omega⟩

private lemma growth {a b c : ℤ} (ha : 0<a) (hb : 0<b) (more : 13*b<c)
    (est : 4*a^4*c<b^3) : 7*a^2<b ∧ 7*a<b ∧ 7<b := by
  have bound : 52*a^4<b^2 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith only [est,mul_lt_mul_of_pos_left more (show 0<a^4 by positivity)]
  have l : 7*a^2<b := by
    by_contra! k
    nlinarith only [bound,pow_le_pow_left₀ hb.le k 2,show 0<a^4 by positivity]
  exact ⟨l,by nlinarith,by nlinarith⟩



end QuadSmall
namespace QuadSmall
private lemma high {a b c e w : ℤ} (ha : 0<a) (ba : 7*a<b)
    (low : 4*(a*e)*b+a+b+e<c)
    (est : 4*a^4*c<b^3) (be : w^2=b*e+1)
    (eq : 39*a-25*b+e=0) : False := by
  have hb : 0<b := by omega
  have eb : 19*b<e := by omega
  have l : 76*b^2<c := by
    nlinarith only [low,ha,hb,eb,mul_lt_mul_of_pos_right eb hb,
      mul_nonneg (show 0≤a-1 by omega) (show 0≤e*b by apply mul_nonneg <;> omega)]
  have g : 304*a^2<b := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg b)
    have x : a^2 ≤ a^4 := by nlinarith only [show 1≤a^2 by nlinarith]
    nlinarith only [est,mul_lt_mul_of_pos_left l (show 0<a^4 by positivity),
      mul_le_mul_of_nonneg_right x (sq_nonneg b)]
  set R:=50*b-39*a
  have p : 0<R := by unfold R;omega
  have v : (10*w)^2=R^2-1521*a^2+100 := by
    unfold R
    linear_combination 100*be+100*b*eq
  have lt : (10*w)^2<R^2 := by nlinarith only [v,ha]
  have lt' : (R-1)^2<(10*w)^2 := by unfold R at *;nlinarith only [v,g,ba,ha]
  have x : -R<10*w ∧ 10*w<R := by
    constructor <;> by_contra! h <;> nlinarith
  exact (not_le_of_gt lt') (sq_le_sq' (by omega) (by omega))

private lemma highFive {a b c e : ℤ} (ha : 0<a) (ba : 7*a<b)
    (low : 4*(a*e)*b+a+b+e<c) (est : 16*a^5*c^2<b^3)
    (eq : 58*a-26*b+2*e=0) : False := by
  have hb : 0<b := by omega
  have eb : b<e := by omega
  have l : b^2<c := by
    nlinarith only [low,ha,hb,eb,mul_lt_mul_of_pos_right eb hb,
      mul_nonneg (show 0≤4*a-1 by omega) (show 0≤e*b by apply mul_nonneg <;> omega)]
  nlinarith only [est,mul_lt_mul_of_pos_right l hb,
    mul_le_mul_of_nonneg_right (show b≤c by nlinarith) (show 0≤c by nlinarith),
    mul_le_mul_of_nonneg_right (show 1≤a^5 by exact one_le_pow₀ (by omega)) (sq_nonneg c),
    sq_nonneg c]

set_option maxHeartbeats 600000 in
private lemma nonunit {a b c e w n ε : ℤ} (ha : 0<a) (he : 0<e)
    (ae : (a*e=3 ∧ a+e=4) ∨ 8≤a*e)
    (low : 4*(a*e)*b+a+b+e<c) (lo : 13*b+e<c)
    (up : a*e=3 → a+e=4 → 7≤b → c<15*b+4)
    (ba : 7*a<b) (be : w^2=b*e+1) (est : 4*a^4*c<b^3)
    (nn : n=4 ∨ n=5 ∧ 16*a^5*c^2<b^3) (sign : ε=1 ∨ ε= -1)
    (dv : c ∣ 2*ε*(n^2*a-9*b)+(n+3)*(a-b)+(n-3)*e) : False := by
  have hb : 7<b := by omega
  have eb : 32*e<c := by
    nlinarith only [low,he,ha,hb,mul_nonneg (show 0≤a-1 by omega) (mul_nonneg he.le (by omega : 0≤b)),
      mul_le_mul_of_nonneg_right (show 8≤b by omega) he.le]
  have small : (c<15*b+4 ∧ a+e=4) ∨ 33*b+e<c := by
    rcases ae with ⟨eq,add⟩|big
    · exact .inl ⟨up eq add (by omega),add⟩
    exact .inr (by nlinarith only [low,ha,mul_le_mul_of_nonneg_right big (show 0≤b by omega)])
  have bad (k : ℤ) (l : 0<k) (u : k<c) (d : c∣k) : False := (not_le_of_gt u) (Int.le_of_dvd l d)
  have check (k : ℤ) (d : c∣k) (h : -c<k ∧ k<c ∨ -2*c<k ∧ k< -c) : k=0 := by
    rcases h with t|t
    · exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega)
    exact (bad (k+2*c) (by omega) (by omega) (dvd_add d (dvd_mul_left _ _))).elim
  rcases nn with rfl|⟨rfl,five⟩ <;> rcases sign with rfl|rfl <;> norm_num at dv
  · exact high ha ba low est be (by linarith only [check _ dv (by omega)])
  · exact bad _ (by omega) (by omega) dv
  · exact highFive ha ba low five (by linarith only [check _ dv (by omega)])
  · exact bad _ (by omega) (by omega) dv

end QuadSmall
namespace QuadSmall
private lemma tiny {a b e r w : ℤ} (ha : 0<a) (he : 0<e) (ba : 7*a^2<b)
    (er : r^2=a*b+1) (ew : w^2=b*e+1) (add : a+e=4) (ae : a*e=3) :
    36*a≤b ∨ (a=1 ∧ b=8) := by
  by_cases k : 36*a≤b
  · exact .inl k
  right
  have zz : ∃ x y : ℤ, x^2=b+1 ∧ y^2=3*b+1 ∧ 0≤x ∧ 0≤y := by
    have d : a=1 ∧ e=3 ∨ a=3 ∧ e=1 := by
      have l : a≤3 := by omega
      interval_cases a <;> norm_num at ae <;> omega
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨|r|,|w|,by rw [sq_abs,er,one_mul],by rw [sq_abs,ew,mul_comm b],abs_nonneg _,abs_nonneg _⟩
    exact ⟨|w|,|r|,by rw [sq_abs,ew,mul_one],by rw [sq_abs,er],abs_nonneg _,abs_nonneg _⟩
  obtain ⟨x,y,hx,hy,xp,yp⟩:=zz
  have h : 3≤x := by by_contra! hh;nlinarith
  have l : x≤10 := by by_contra! hh;nlinarith
  have seq (i : ℤ) (lo : i^2<3*b+1) (hi : 3*b+1<(i+1)^2) (p : 0≤ i) : False := by
    rcases le_or_gt y i with j|j
    · nlinarith only [lo,hy,pow_le_pow_left₀ yp j 2]
    nlinarith only [hi,hy,pow_le_pow_left₀ (show 0≤ i+1 by omega) (show i+1≤y by omega) 2]
  interval_cases x <;> norm_num at hx
  · exact ⟨by nlinarith,by omega⟩
  all_goals exfalso
  · exact seq 6 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 8 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 10 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 12 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 13 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 15 (by norm_num;omega) (by norm_num;omega) (by decide)
  · exact seq 17 (by norm_num;omega) (by norm_num;omega) (by decide)

set_option maxHeartbeats 950000 in
private lemma unit {a b c e r s t w n ε : ℤ} (ha : 0<a) (he : 0<e)
    (ae : (a*e=3 ∧ a+e=4) ∨ 8≤a*e)
    (low : 4*(a*e)*b+a+b+e<c) (lo : 13*b+e<c)
    (up : a*e=3 → a+e=4 → 7≤b → c<15*b+4)
    (ba : 7*a<b) (b2 : 7*a^2<b) (be : w^2=b*e+1)
    (hs : 0<s) (ht : 0<t) (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (nn : n=4 ∨ n=5) (sign : ε=1 ∨ ε= -1)
    (dv : c ∣ (n^2*a-9*b)*ε+n*s-3*t) : False := by
  have hb : 7<b := by omega
  have hc : 0<c := by omega
  set D:=9*b-n^2*a
  set R:=3*t-n*s
  have dp : 16<D := by unfold D;rcases nn with rfl|rfl <;> norm_num <;> omega
  have du : D<9*b := by unfold D;rcases nn with rfl|rfl <;> norm_num <;> omega
  have np : 0<n*s := mul_pos (by omega) hs
  have eq : R*(3*t+n*s)=c*D-(n^2-9) := by
    unfold R D
    linear_combination 9*et-n^2*es
  have ln : 0<n^2-9 ∧ n^2-9≤16 := by rcases nn with rfl|rfl <;> decide
  have rp : 0<R := by
    by_contra! k
    nlinarith only [eq,mul_nonpos_of_nonpos_of_nonneg k (by omega : 0≤3*t+n*s),
      ln,mul_le_mul_of_nonneg_right (show 1≤c by omega) (show 0≤D by omega),dp]
  have lt : 3*t<c := by
    by_contra! h
    nlinarith only [et,mul_le_mul_of_nonneg_right (show 9*b+1≤c by omega) hc.le,
      pow_le_pow_left₀ hc.le h 2,show 9<c by omega]
  have ru : R<c := by unfold R;omega
  have d : c∣D*ε+R := by
    rw [show D*ε+R= -((n^2*a-9*b)*ε+n*s-3*t) from by unfold D R;ring]
    exact dvd_neg.mpr dv
  have y : D+R=c := by
    rcases sign with yes|no
    · rw [yes,mul_one] at d
      have v := Int.le_of_dvd (show 0<D+R by omega) d
      have u := dvd_sub d (dvd_refl c)
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs u (by omega))
    rw [no,mul_neg_one] at d
    have f : R=D := by have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by omega);omega
    have dv' : D ∣ n^2-9 := ⟨c-(3*t+n*s),by rw [f] at eq;linarith only [eq]⟩
    have := Int.le_of_dvd ln.1 dv'
    omega
  rcases ae with ⟨ae,add⟩|big
  · have u := up ae add (by omega)
    rcases tiny ha he b2 er be add ae with k|⟨a1,b8⟩
    · have l : 7*b<2*t := by
        by_contra! h
        nlinarith only [et,mul_lt_mul_of_pos_right (show 13*b<c by omega) (show 0<b by omega),
          pow_le_pow_left₀ (by omega) h 2,sq_nonneg b]
      have h : 3*s<2*b := by
        by_contra! h
        nlinarith only [es,pow_le_pow_left₀ (by omega) h 2,
          mul_le_mul_of_nonneg_right k hc.le,mul_lt_mul_of_pos_left u (show 0<b by omega),show 36≤b by omega]
      unfold R D at y
      rcases nn with rfl|rfl <;> norm_num at y <;> omega
    have sl : s=11 := by
      rw [a1,one_mul] at es
      by_contra h
      rcases lt_or_gt_of_ne h with k|k <;> nlinarith only [k,hs,es,b8,lo,u,he]
    have cl : c=120 := by rw [sl,a1] at es;norm_num at es;omega
    have tl : t=31 := by rw [b8,cl] at et;nlinarith only [ht,et]
    unfold R D at y
    rcases nn with rfl|rfl <;> norm_num at y <;> omega
  have far : 33*b<c := by nlinarith only [low,ha,he,mul_le_mul_of_nonneg_right big (show 0≤b by omega)]
  have l : 3*t<c-9*b := by
    by_contra! h
    nlinarith only [et,pow_le_pow_left₀ (by omega) h 2,
      mul_lt_mul_of_pos_right far hc,sq_nonneg b,show 9<c by omega,show 0<b*c by positivity,
      mul_le_mul_of_nonneg_right (show 1≤b by omega) hc.le]
  unfold R at y
  omega

end QuadSmall
namespace QuadSmall
set_option maxHeartbeats 800000 in
theorem irregular {a b c r s t v U V : ℤ} {n : ℕ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hr : 0<r) (hs : 0<s) (ht : 0<t)
    (er : r^2=a*b+1) (es : s^2=a*c+1) (et : t^2=b*c+1)
    (irr : c≠a+b+2*r)
    (ln : 3<n) (un : n<6) (ratio : (4*a*c+1)^(n-3)*a^3<b^3)
    (dv : c ∣ ((n:ℤ)^2*a-9*b)*v+n*U-3*V)
    (seed : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧
      ((v=ε ∧ U=s ∧ V=t) ∨ (v=ε*(r*c-s*t) ∧ U=r+a*(r*c-s*t) ∧ V=r+b*(r*c-s*t)))) :
    False := by
  let q:=r*c-s*t
  let e:=a+b-c+2*r*q
  have hb:=ha.trans ab
  have hc : 0<c := by omega
  obtain ⟨hq,qc,qe⟩:=seedData ha ab cg hr hs ht er es et
  change 0<q at hq
  change q<c at qc
  change q^2=c*e+1 at qe
  have el : e=a+b-c+2*r*q := rfl
  have he : 0<e := by
    by_contra! h
    have j : q=1 := by nlinarith only [qe,hq,mul_nonpos_of_nonneg_of_nonpos hc.le h]
    rw [j] at qe el
    have : e=0 := by
      exact (mul_eq_zero.mp (show c*e=0 by linarith only [qe])).resolve_left hc.ne'
    omega
  have ed : (r*s-a*t)^2=a*e+1 := by
    unfold e q
    linear_combination s^2*er + (a*b+1)*es + a^2*et - 2*a*c*er
  have be : (r*t-b*s)^2=b*e+1 := by
    unfold e q
    linear_combination t^2*er + (a*b+1)*et + b^2*es - 2*b*c*er
  have ae:=shape ha he ed
  obtain ⟨low,up⟩:=far ha ab cg er hr hq qc he qe el
  have lo : 13*b+e<c := by
    nlinarith only [low,ha,mul_le_mul_of_nonneg_right (show 3≤a*e by omega) hb.le]
  have est : 4*a^4*c<b^3 := by
    have j : 4*a*c+1≤(4*a*c+1)^(n-3) :=
      le_self_pow₀ (show 1≤4*a*c+1 by nlinarith [mul_pos ha hc]) (by omega)
    linarith only [ratio,mul_le_mul_of_nonneg_right j (show 0≤a^3 by positivity),pow_pos ha 3]
  obtain ⟨b2,ba,_⟩:=growth ha hb (by omega : 13*b<c) est
  obtain ⟨ε,sign,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩:=seed
  · exact unit ha he ae low lo up ba b2 be hs ht er es et (by omega) sign dv
  have nn : (n:ℤ)=4 ∨ (n:ℤ)=5 ∧ 16*a^5*c^2<b^3 := by
    interval_cases n
    · exact .inl rfl
    refine .inr ⟨rfl,?_⟩
    norm_num at ratio
    linarith only [ratio,show 0<a^4*c by positivity,pow_pos ha 3]
  apply nonunit ha he ae low lo up ba be est nn sign
  change c ∣ ((n:ℤ)^2*a-9*b)*(ε*q)+n*(r+a*q)-3*(r+b*q) at dv
  obtain ⟨k,hk⟩:=dv
  refine ⟨2*q*k-((n:ℤ)-3)-2*e*(ε*((n:ℤ)^2*a-9*b)+n*a-3*b),?_⟩
  unfold e at qe ⊢
  linear_combination 2*q*hk-2*(ε*((n:ℤ)^2*a-9*b)+n*a-3*b)*qe

end QuadSmall


theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro a b c r s t v U V n ha ab cg hr hs ht er es et ln un ratio dv seed
  by_cases ec : c=a+b+2*r
  · exact QuadM3Regular.H1_regular a b c r s t v U V n ha ab cg hr hs ht er es et ec
      ln un ratio dv seed
  exact QuadSmall.irregular ha ab cg hr hs ht er es et ec ln un ratio dv seed
