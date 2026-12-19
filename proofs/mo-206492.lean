/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 8fd71f7e20d1eaf1b606d92ff1d05247f9daeb7f).
Proof from @csjune (PR #215387, commit 78c082369d36a39ea9d1665b17423a57bb3c76fd).
Source: https://github.com/csjune/open-math-agents/blob/78c082369d36a39ea9d1665b17423a57bb3c76fd/proofs/mo-206492.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_206492

-- Problem: Low height integer points on a rank variety
-- Upstream: formal-conjectures statements/mo-206492.lean:0 (declaration OMA.S_mo_206492.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO206492Disproof

open scoped BigOperators
open scoped NumberTheorySymbols

private abbrev idx (a b : Fin 13) : Fin 169 :=
  finProdFinEquiv (m := 13) (n := 13) (a, b)

private abbrev unidx (s : Fin 169) : Fin 13 × Fin 13 :=
  (finProdFinEquiv (m := 13) (n := 13)).symm s

private def isPivot (a b : Fin 13) : Bool :=
  match a.val, b.val with
  | 3, 2 | 2, 3 | 3, 0 | 0, 3 | 4, 4 | 7, 7 | 10, 10 => true
  | _, _ => false

private def symUnit (a b : Fin 13) : Matrix (Fin 13) (Fin 13) ℤ :=
  fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

private def projectMat (L : ℤ) (E : Matrix (Fin 13) (Fin 13) ℤ) : Matrix (Fin 13) (Fin 13) ℤ :=
  fun i j =>
    match i.val, j.val with
    | 3, 2 | 2, 3 => E 0 0
    | 3, 0 | 0, 3 => E 1 1 + 2 * E 0 2
    | 4, 4 => -E 5 5 - E 6 6 + 2 * E 2 2 + 7 * L ^ 2 * E 0 0
    | 7, 7 => -E 8 8 - E 9 9 + 2 * L ^ 2 * E 0 0 + 7 * E 2 2
    | 10, 10 => -E 11 11 - E 12 12 + 2 * E 0 0 + 7 * L ^ 2 * E 3 3
    | _, _ => E i j

private def basisMat (L : ℤ) (a b : Fin 13) : Matrix (Fin 13) (Fin 13) ℤ :=
  if a ≤ b ∧ isPivot a b = false then projectMat L (symUnit a b) else 0

private def mats (k : ℕ) : Fin 169 → Matrix (Fin 13) (Fin 13) ℤ :=
  fun s =>
    let p := unidx s
    basisMat (2 ^ (2 * k)) p.1 p.2

private def ellStep (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let A := t.1
  let D := t.2.1
  let Y := t.2.2
  let u := A ^ 2 + 2 * D ^ 4
  let A' := u ^ 2
  let D' := 2 * D * Y
  let Y' := u * Int.natAbs ((A : ℤ) ^ 4 - 12 * (A : ℤ) ^ 2 * (D : ℤ) ^ 4 + 4 * (D : ℤ) ^ 8)
  (A', D', Y')

private def ellSeq : ℕ → ℕ × ℕ × ℕ
  | 0 => (9, 2, 21)
  | n + 1 => ellStep (ellSeq n)

-- Section 1: Rational three-square theorem for n ≡ 1 (mod 4)

private lemma exists_sq_add_sq_add_sq_eq_mul_sq {n : ℕ} (hn1 : n % 4 = 1) :
    ∃ u₁ u₂ u₃ w : ℤ, w ≠ 0 ∧ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = (n : ℤ) * w ^ 2 := by
  by_cases hn_eq : n = 1
  · subst hn_eq
    exact ⟨1, 0, 0, 1, by norm_num, by norm_num⟩
  have hn_pos : 0 < n := by omega
  have hq0 : 4 * n ≠ 0 := by omega
  have hcop_a : (2 * n - 1).Coprime (4 * n) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨?_, ?_⟩
    · have h2 : Nat.Coprime (2 * n - 1) 2 :=
        Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      simpa using h2.pow_right 2
    · apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd (2 * n - 1) n ∣ 2 * n - 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 * n - 1) n ∣ 2 * n := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
      have hd3 := Nat.dvd_sub hd2 hd1
      simpa [show 2 * n - (2 * n - 1) = 1 by omega] using hd3
  obtain ⟨p, hpn, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_modEq n hq0 hcop_a
  have hp_mod4 : p % 4 = 1 := by
    have h4 : p ≡ 2 * n - 1 [MOD 4] := hpm.of_dvd ⟨n, by ring⟩
    change p % 4 = (2 * n - 1) % 4 at h4
    omega
  have hn_dvd_p1 : n ∣ p + 1 := by
    have hmn : p ≡ 2 * n - 1 [MOD n] := hpm.of_dvd ⟨4, by ring⟩
    have hmn' : p + 1 ≡ (2 * n - 1) + 1 [MOD n] := hmn.add_right 1
    rw [show (2 * n - 1) + 1 = 2 * n by omega] at hmn'
    exact Nat.modEq_zero_iff_dvd.mp (hmn'.trans (Nat.modEq_zero_iff_dvd.mpr ⟨2, by ring⟩))
  have hp_not_dvd_n : ¬ p ∣ n := fun hd => by have := Nat.le_of_dvd hn_pos hd; omega
  have hp_cop_n : p.Coprime n := hp.coprime_iff_not_dvd.mpr hp_not_dvd_n
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hjac : J((n : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hn1 hp_odd]
    have hpz : (p : ℤ) ≡ (-1 : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      obtain ⟨k, hk⟩ := hn_dvd_p1
      have hk' : (p : ℤ) + 1 = (n : ℤ) * (k : ℤ) := by exact_mod_cast hk
      exact ⟨-(k : ℤ), by linarith⟩
    rw [jacobiSym.mod_left' hpz, jacobiSym.at_neg_one hn_odd, ZMod.χ₄_nat_one_mod_four hn1]
  have hleg : legendreSym p (n : ℤ) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hjac
  have hn_ne0_zmod : ((n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    exact hp_not_dvd_n (Int.ofNat_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
  obtain ⟨r0, hr0⟩ := (legendreSym.eq_one_iff p hn_ne0_zmod).mp hleg
  let r : ℤ := (r0.val : ℤ)
  have hr_sq : (p : ℤ) ∣ r ^ 2 - (n : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (r : ZMod p) = r0 := by simp [r]
    push_cast
    rw [h1, sq, ← hr0]
    simp
  have : NeZero n := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let A := Nat.sqrt (n * p)
  let B := Nat.sqrt n
  let C := Nat.sqrt p
  have hcard : Fintype.card (ZMod n × ZMod p) <
      Fintype.card (Fin (A + 1) × Fin (B + 1) × Fin (C + 1)) := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    have hA : n * p < (A + 1) ^ 2 := by simpa [A, sq] using Nat.lt_succ_sqrt (n * p)
    have hB : n < (B + 1) ^ 2 := by simpa [B, sq] using Nat.lt_succ_sqrt n
    have hC : p < (C + 1) ^ 2 := by simpa [C, sq] using Nat.lt_succ_sqrt p
    have h1 : (n * p) * (n * p) < (A + 1) ^ 2 * ((B + 1) ^ 2 * (C + 1) ^ 2) :=
      Nat.mul_lt_mul'' hA (Nat.mul_lt_mul'' hB hC)
    have h3 : (A + 1) ^ 2 * ((B + 1) ^ 2 * (C + 1) ^ 2) =
        ((A + 1) * ((B + 1) * (C + 1))) ^ 2 := by ring
    rw [h3, ← sq] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  let f : Fin (A + 1) × Fin (B + 1) × Fin (C + 1) → ZMod n × ZMod p :=
    fun t => (((t.1.val : ZMod n) - (t.2.1.val : ZMod n)),
              ((t.1.val : ZMod p) - (r : ZMod p) * (t.2.2.val : ZMod p)))
  obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let x : ℤ := (t₁.1.val : ℤ) - (t₂.1.val : ℤ)
  let y : ℤ := (t₁.2.1.val : ℤ) - (t₂.2.1.val : ℤ)
  let z : ℤ := (t₁.2.2.val : ℤ) - (t₂.2.2.val : ℤ)
  have hxyz_ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext <;> omega
  have h_n_dvd : (n : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (t₁.1.val : ZMod n) - (t₁.2.1.val : ZMod n) =
        (t₂.1.val : ZMod n) - (t₂.2.1.val : ZMod n) := congrArg Prod.fst hfeq
    simp only [x, y, Int.cast_sub, Int.cast_natCast]
    linear_combination h1
  have h_p_dvd : (p : ℤ) ∣ x - r * z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2 : (t₁.1.val : ZMod p) - (r : ZMod p) * (t₁.2.2.val : ZMod p) =
        (t₂.1.val : ZMod p) - (r : ZMod p) * (t₂.2.2.val : ZMod p) := congrArg Prod.snd hfeq
    simp only [x, z, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    linear_combination h2
  have hQ_n : (n : ℤ) ∣ x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 := by
    have h1 : (n : ℤ) ∣ (x - y) * (x + y) := dvd_mul_of_dvd_left h_n_dvd _
    have h2 : (n : ℤ) ∣ ((p : ℤ) + 1) * y ^ 2 :=
      dvd_mul_of_dvd_left (by exact_mod_cast hn_dvd_p1) _
    have h3 : (n : ℤ) ∣ (n : ℤ) * z ^ 2 := dvd_mul_right _ _
    have hid : x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 =
        (x - y) * (x + y) + ((p : ℤ) + 1) * y ^ 2 - (n : ℤ) * z ^ 2 := by ring
    rw [hid]
    exact dvd_sub (dvd_add h1 h2) h3
  have hQ_p : (p : ℤ) ∣ x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 := by
    have h1 : (p : ℤ) ∣ (x - r * z) * (x + r * z) := dvd_mul_of_dvd_left h_p_dvd _
    have h2 : (p : ℤ) ∣ (r ^ 2 - (n : ℤ)) * z ^ 2 := dvd_mul_of_dvd_left hr_sq _
    have h3 : (p : ℤ) ∣ (p : ℤ) * y ^ 2 := dvd_mul_right _ _
    have hid : x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 =
        (x - r * z) * (x + r * z) + (r ^ 2 - (n : ℤ)) * z ^ 2 + (p : ℤ) * y ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_add h1 h2) h3
  have hQ_np : (n : ℤ) * (p : ℤ) ∣ x ^ 2 + (p : ℤ) * y ^ 2 - (n : ℤ) * z ^ 2 := by
    have hcop_z : IsCoprime (n : ℤ) (p : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp_cop_n.symm)
    exact hcop_z.mul_dvd hQ_n hQ_p
  have hx_le : x.natAbs ≤ A := by omega
  have hy_le : y.natAbs ≤ B := by omega
  have hz_le : z.natAbs ≤ C := by omega
  have hx_sq_lt : x ^ 2 < (n : ℤ) * (p : ℤ) := by
    have hle : x.natAbs * x.natAbs ≤ n * p :=
      le_trans (Nat.mul_le_mul hx_le hx_le) (Nat.sqrt_le (n * p))
    have hne_eq : x.natAbs * x.natAbs ≠ n * p := by
      intro heq
      have hpx : p ∣ x.natAbs := hp.dvd_of_dvd_pow (by rw [sq, heq]; exact dvd_mul_left p n)
      obtain ⟨k, hk⟩ := hpx
      have : p * (p * k * k) = p * n := by
        calc p * (p * k * k) = (p * k) * (p * k) := by ring
          _ = x.natAbs * x.natAbs := by rw [hk]
          _ = n * p := heq
          _ = p * n := Nat.mul_comm _ _
      have hk2 : p * k * k = n := Nat.eq_of_mul_eq_mul_left hp.pos this
      exact hp_not_dvd_n ⟨k * k, by linarith⟩
    have hlt_nat : x.natAbs ^ 2 < n * p := by rw [sq]; exact lt_of_le_of_ne hle hne_eq
    have : (x.natAbs : ℤ) ^ 2 < (n : ℤ) * (p : ℤ) := by exact_mod_cast hlt_nat
    simpa [Int.natAbs_sq] using this
  have hy_sq_le : (p : ℤ) * y ^ 2 ≤ (n : ℤ) * (p : ℤ) := by
    have hle : y.natAbs ^ 2 ≤ n := by
      rw [sq]; exact le_trans (Nat.mul_le_mul hy_le hy_le) (Nat.sqrt_le n)
    have hle_z : y ^ 2 ≤ (n : ℤ) := by
      have : (y.natAbs : ℤ) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hle
      simpa [Int.natAbs_sq] using this
    nlinarith
  have hz_sq_lt : (n : ℤ) * z ^ 2 < (n : ℤ) * (p : ℤ) := by
    have hle : z.natAbs * z.natAbs ≤ p :=
      le_trans (Nat.mul_le_mul hz_le hz_le) (Nat.sqrt_le p)
    have hne_eq : z.natAbs * z.natAbs ≠ p := by
      intro heq
      have hpd : p ∣ z.natAbs := hp.dvd_of_dvd_pow (by rw [sq, heq])
      have hz0 : z.natAbs ≠ 0 := fun h0 => by rw [h0] at heq; exact hp.ne_zero heq.symm
      have hple : p ≤ z.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hz0) hpd
      nlinarith [hp.two_le]
    have hlt_nat : z.natAbs ^ 2 < p := by rw [sq]; exact lt_of_le_of_ne hle hne_eq
    have hlt_z : z ^ 2 < (p : ℤ) := by
      have : (z.natAbs : ℤ) ^ 2 < (p : ℤ) := by exact_mod_cast hlt_nat
      simpa [Int.natAbs_sq] using this
    nlinarith
  obtain ⟨m, hm⟩ := hQ_np
  have hm_range : m = 0 ∨ m = 1 := by
    have hnp_pos : (0 : ℤ) < (n : ℤ) * (p : ℤ) :=
      mul_pos (by exact_mod_cast hn_pos) (by exact_mod_cast hp.pos)
    have hx_nonneg : (0 : ℤ) ≤ x ^ 2 := sq_nonneg x
    have hy_nonneg : (0 : ℤ) ≤ (p : ℤ) * y ^ 2 := mul_nonneg (by exact_mod_cast hp.pos.le) (sq_nonneg y)
    have hz_nonneg : (0 : ℤ) ≤ (n : ℤ) * z ^ 2 := mul_nonneg (by exact_mod_cast hn_pos.le) (sq_nonneg z)
    have hm_gt : -1 < m := by nlinarith only [hnp_pos, hm, hx_nonneg, hy_nonneg, hz_sq_lt]
    have hm_lt : m < 2 := by nlinarith only [hnp_pos, hm, hx_sq_lt, hy_sq_le, hz_nonneg]
    omega
  have hab_z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
  rcases hm_range with rfl | rfl
  · have hzeq : x ^ 2 + (p : ℤ) * y ^ 2 = (n : ℤ) * z ^ 2 := by linarith only [hm]
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0] at hzeq
      have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
      have hx0 : x = 0 := by nlinarith only [hzeq, hp_pos_z, sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith only [hzeq, hp_pos_z, sq_nonneg x, sq_nonneg y]
      rcases hxyz_ne with h | h | h <;> contradiction
    refine ⟨x, (a : ℤ) * y, (b : ℤ) * y, z, hz_ne, ?_⟩
    linear_combination hzeq + y ^ 2 * hab_z
  · have hzeq : x ^ 2 + (p : ℤ) * y ^ 2 = (n : ℤ) * (z ^ 2 + (p : ℤ)) := by linarith only [hm]
    have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    have hw_ne : z ^ 2 + (p : ℤ) ≠ 0 := by nlinarith only [hp_pos_z, sq_nonneg z]
    refine ⟨x * z + (p : ℤ) * y, (a : ℤ) * (y * z - x), (b : ℤ) * (y * z - x),
            z ^ 2 + (p : ℤ), hw_ne, ?_⟩
    linear_combination (z ^ 2 + (p : ℤ)) * hzeq + (y * z - x) ^ 2 * hab_z

-- Section 2: Elementary 2-adic valuation detector

private lemma int_sq_mod4 (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have h1 : x ^ 2 = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + (x % 2) ^ 2 := by
    linear_combination (x + 2 * (x / 2) + x % 2) * hx
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with h | h
  · left; rw [h] at h1; omega
  · right; rw [h] at h1; omega

private lemma int_sq_mod8 (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hx : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 - (x % 8) ^ 2 = 8 * (x / 8 * (x + x % 8)) := by
    linear_combination (x + x % 8) * hx
  have hlo : 0 ≤ x % 8 := by omega
  have hhi : x % 8 < 8 := by omega
  have hrem : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by omega
  rw [hrem]
  interval_cases (x % 8) <;> norm_num

private lemma int_odd_sq_mod8 {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hdiv : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 - (x % 8) ^ 2 = 8 * (x / 8 * (x + x % 8)) := by
    linear_combination (x + x % 8) * hdiv
  have hrem : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by omega
  rw [hrem]
  have hlo : 0 ≤ x % 8 := by omega
  have hhi : x % 8 < 8 := by omega
  have hodd : (x % 8) % 2 = 1 := by omega
  interval_cases (x % 8) <;> omega

private lemma three_sq_mod4_even {a b c : ℤ} (h : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have ha := int_sq_mod4 a
  have hb := int_sq_mod4 b
  have hc := int_sq_mod4 c
  have h0 : a ^ 2 % 4 = 0 ∧ b ^ 2 % 4 = 0 ∧ c ^ 2 % 4 = 0 := by omega
  have hev : ∀ x : ℤ, x ^ 2 % 4 = 0 → 2 ∣ x := by
    intro x hx2
    have hdiv : x = 2 * (x / 2) + x % 2 := by omega
    have h1 : x ^ 2 = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + (x % 2) ^ 2 := by
      linear_combination (x + 2 * (x / 2) + x % 2) * hdiv
    have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hm with h0' | h1'
    · exact Int.dvd_of_emod_eq_zero h0'
    · rw [h1'] at h1; omega
  exact ⟨hev a h0.1, hev b h0.2.1, hev c h0.2.2⟩

private lemma three_sq_ne_seven_mod8 (a b c : ℤ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  rcases int_sq_mod8 a with ha | ha | ha <;>
    rcases int_sq_mod8 b with hb | hb | hb <;>
    rcases int_sq_mod8 c with hc | hc | hc <;>
    omega

private lemma detector_dvd :
    ∀ k : ℕ, ∀ u₁ u₂ u₃ B C : ℤ,
      u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 2 * B ^ 2 + 7 * C ^ 2 →
      (2 : ℤ) ^ k ∣ B → (2 : ℤ) ^ k ∣ C := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact one_dvd _
  | succ k ih =>
    intro u₁ u₂ u₃ B C h hB
    have h2B : (2 : ℤ) ∣ B := dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero k)) hB
    obtain ⟨B', rfl⟩ := h2B
    have h2C : (2 : ℤ) ∣ C := by
      by_contra hCodd
      have hCm : C % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one C with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) hCodd
        · exact h1
      have hCsq := int_odd_sq_mod8 hCm
      have hmod8 : (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) % 8 = 7 := by
        rw [h, show 2 * (2 * B') ^ 2 = 8 * B' ^ 2 by ring]
        omega
      exact three_sq_ne_seven_mod8 u₁ u₂ u₃ hmod8
    obtain ⟨C', rfl⟩ := h2C
    have h4 : (4 : ℤ) ∣ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
      rw [h]; exact ⟨2 * B' ^ 2 + 7 * C' ^ 2, by ring⟩
    obtain ⟨⟨u₁', rfl⟩, ⟨u₂', rfl⟩, ⟨u₃', rfl⟩⟩ := three_sq_mod4_even h4
    have h' : u₁' ^ 2 + u₂' ^ 2 + u₃' ^ 2 = 2 * B' ^ 2 + 7 * C' ^ 2 := by linarith
    have hB' : (2 : ℤ) ^ k ∣ B' := by
      rw [pow_succ'] at hB
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hB
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih u₁' u₂' u₃' B' C' h' hB')

private lemma detector_zero {u₁ u₂ u₃ C : ℤ}
    (h : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 7 * C ^ 2) :
    u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ C = 0 := by
  have hC0 : C = 0 := by
    by_contra hne
    have hpos : 0 < C.natAbs := Int.natAbs_pos.mpr hne
    have hd := detector_dvd C.natAbs u₁ u₂ u₃ 0 C (by simpa using h) (dvd_zero _)
    have hnat : 2 ^ C.natAbs ∣ C.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    have hle := Nat.le_of_dvd hpos hnat
    have hlt := Nat.lt_two_pow_self (n := C.natAbs)
    omega
  subst hC0
  have : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 0 := by simpa using h
  refine ⟨?_, ?_, ?_, rfl⟩ <;> nlinarith

-- Section 3: Elliptic curve sequence and elementary 2-adic halving lower bound

private lemma ellSeq_spec :
    ∀ n : ℕ,
      let (A, D, Y) := ellSeq n
      0 < A ∧ 0 < D ∧ 0 < Y ∧ A % 2 = 1 ∧ Y % 2 = 1 ∧
      Nat.Coprime A D ∧ 2 ^ (n + 1) ∣ D ∧ ¬ (2 ^ (n + 2) ∣ D) ∧
      (A : ℤ) * ((A : ℤ) ^ 2 - 2 * (D : ℤ) ^ 4) = (Y : ℤ) ^ 2 := by
  intro n
  induction n with
  | zero =>
    simp only [ellSeq]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
            by decide, by decide, by decide, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨hA, hD, hY, hAodd, hYodd, hcop, h2d, h2nd, heq⟩
    simp only [ellSeq, ellStep]
    set A := (ellSeq n).1
    set D := (ellSeq n).2.1
    set Y := (ellSeq n).2.2
    set u := A ^ 2 + 2 * D ^ 4
    set zint : ℤ := (A : ℤ) ^ 4 - 12 * (A : ℤ) ^ 2 * (D : ℤ) ^ 4 + 4 * (D : ℤ) ^ 8
    have hu_pos : 0 < u := by positivity
    have hA2_odd : A ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hAodd]
    have hu_odd : u % 2 = 1 := by
      have : u = A ^ 2 + 2 * D ^ 4 := rfl
      omega
    have hz_odd : zint % 2 = 1 := by
      have hA4 : (A : ℤ) ^ 4 % 2 = 1 := by
        have h1 : A ^ 4 % 2 = 1 := by
          rw [show A ^ 4 = A ^ 2 * A ^ 2 by ring, Nat.mul_mod, hA2_odd]
        exact_mod_cast h1
      have hdef : zint = (A : ℤ) ^ 4 - 2 * (6 * (A : ℤ) ^ 2 * (D : ℤ) ^ 4 - 2 * (D : ℤ) ^ 8) := by
        simp only [zint]; ring
      rw [hdef]
      omega
    have hz_ne0 : zint ≠ 0 := by omega
    have hY'_pos : 0 < u * zint.natAbs := Nat.mul_pos hu_pos (Int.natAbs_pos.mpr hz_ne0)
    have hY'_odd : (u * zint.natAbs) % 2 = 1 := by
      have hz_nat_odd : zint.natAbs % 2 = 1 := by omega
      rw [Nat.mul_mod, hu_odd, hz_nat_odd]
    have hA'_odd : u ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hu_odd]
    have hcop_uD : Nat.Coprime u D := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqu : q ∣ u := dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hqD : q ∣ D := dvd_trans hqd (Nat.gcd_dvd_right _ _)
      have hqA2 : q ∣ A ^ 2 :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hqD (by norm_num)) 2)).mp hqu
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd (hq.dvd_of_dvd_pow hqA2) hqD)
    have hcop_uY : Nat.Coprime u Y := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have hqu : q ∣ u := dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hqY : q ∣ Y := dvd_trans hqd (Nat.gcd_dvd_right _ _)
      have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; omega
      have hqY2 : (q : ℤ) ∣ (A : ℤ) * ((A : ℤ) ^ 2 - 2 * (D : ℤ) ^ 4) := by
        rw [heq]; exact dvd_pow (Int.ofNat_dvd.mpr hqY) (by norm_num)
      rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hqY2 with hqA | hqsub
      · have hqA_nat : q ∣ A := Int.ofNat_dvd.mp hqA
        have hq2D4 : q ∣ 2 * D ^ 4 := (Nat.dvd_add_right (dvd_pow hqA_nat (by norm_num))).mp hqu
        rcases hq.dvd_mul.mp hq2D4 with hq2 | hqD4
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
        · exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqA_nat (hq.dvd_of_dvd_pow hqD4))
      · have hqu_z : (q : ℤ) ∣ (A : ℤ) ^ 2 + 2 * (D : ℤ) ^ 4 := by exact_mod_cast hqu
        have hsum_id : (A : ℤ) ^ 2 + 2 * (D : ℤ) ^ 4 + ((A : ℤ) ^ 2 - 2 * (D : ℤ) ^ 4) =
            2 * (A : ℤ) ^ 2 := by ring
        have hq2A2 : (q : ℤ) ∣ 2 * (A : ℤ) ^ 2 := hsum_id ▸ dvd_add hqu_z hqsub
        rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp hq2A2) with hq2 | hqA2
        · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
        · have hqA_nat : q ∣ A := hq.dvd_of_dvd_pow hqA2
          have hq2D4 : q ∣ 2 * D ^ 4 := (Nat.dvd_add_right (dvd_pow hqA_nat (by norm_num))).mp hqu
          rcases hq.dvd_mul.mp hq2D4 with hq2 | hqD4
          · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
          · exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqA_nat (hq.dvd_of_dvd_pow hqD4))
    have hcop_u2 : Nat.Coprime u 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hu_odd)
    have hcop' : Nat.Coprime (u ^ 2) (2 * D * Y) :=
      ((hcop_u2.mul_right hcop_uD).mul_right hcop_uY).pow_left 2
    have h2d' : 2 ^ (n + 2) ∣ 2 * D * Y := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
      exact dvd_mul_of_dvd_left (mul_dvd_mul_left 2 h2d) Y
    have h2nd' : ¬ (2 ^ (n + 3) ∣ 2 * D * Y) := by
      intro hd
      have hcopY : Nat.Coprime (2 ^ (n + 3)) Y :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hYodd)).pow_left _
      have hd2 : 2 ^ (n + 3) ∣ 2 * D := hcopY.dvd_of_dvd_mul_right hd
      rw [show n + 3 = (n + 2) + 1 by omega, pow_succ'] at hd2
      exact h2nd ((mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hd2)
    have heq' : ((u ^ 2 : ℕ) : ℤ) * (((u ^ 2 : ℕ) : ℤ) ^ 2 - 2 * ((2 * D * Y : ℕ) : ℤ) ^ 4) =
        ((u * zint.natAbs : ℕ) : ℤ) ^ 2 := by
      push_cast
      rw [mul_pow (u : ℤ) |zint| 2, sq_abs]
      have hY4 : (Y : ℤ) ^ 4 = ((A : ℤ) * ((A : ℤ) ^ 2 - 2 * (D : ℤ) ^ 4)) ^ 2 := by
        rw [show (Y : ℤ) ^ 4 = ((Y : ℤ) ^ 2) ^ 2 by ring, heq]
      have hu_z : (u : ℤ) = (A : ℤ) ^ 2 + 2 * (D : ℤ) ^ 4 := by exact_mod_cast rfl
      have hmain : ((u : ℤ) ^ 2) ^ 2 - 2 * (2 * (D : ℤ) * (Y : ℤ)) ^ 4 = zint ^ 2 := by
        rw [show (2 * (D : ℤ) * (Y : ℤ)) ^ 4 = 16 * (D : ℤ) ^ 4 * (Y : ℤ) ^ 4 by ring, hY4, hu_z]
        simp only [zint]
        ring
      rw [hmain]
    refine ⟨by positivity, by positivity, hY'_pos, hA'_odd, hY'_odd, hcop', h2d', h2nd', heq'⟩

private lemma exists_pow_of_coprime_mul_eq_pow {m n c k : ℕ}
    (hcop : Nat.Coprime m n) (h : m * n = c ^ k) :
    ∃ a b : ℕ, m = a ^ k ∧ n = b ^ k := by
  have hm : ∃ a, m = a ^ k := exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop) h
  have hn : ∃ b, n = b ^ k :=
    exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop.symm) (by rw [mul_comm, h])
  rcases hm with ⟨a, ha⟩
  rcases hn with ⟨b, hb⟩
  exact ⟨a, b, ha, hb⟩

-- Helper 1 for halving: from A (A^2 - 2 D^4) = Y^2 with 2 ∣ D, gcd(A, D) = 1, deduce A = u^2 and u^4 - 2 D^4 = v^2
private lemma halving_step1 {A : ℤ} {D Y : ℕ} (hD : 0 < D) (hcop : Nat.Coprime A.natAbs D)
    (h2D : 2 ∣ D) (heq : A * (A ^ 2 - 2 * (D : ℤ) ^ 4) = (Y : ℤ) ^ 2) :
    ∃ u v : ℕ, A.natAbs = u ^ 2 ∧ u % 2 = 1 ∧ v % 2 = 1 ∧
      Nat.Coprime u D ∧ v < u ^ 2 ∧ u ^ 4 = v ^ 2 + 2 * D ^ 4 := by
  have hAodd : A.natAbs % 2 = 1 := by
    have hnot2 : ¬ 2 ∣ A.natAbs := fun h2A =>
      Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2A h2D)
    omega
  have hA_ne0 : A ≠ 0 := by omega
  have hB_ne0 : A ^ 2 - 2 * (D : ℤ) ^ 4 ≠ 0 := by
    intro h0
    have h1 : (A.natAbs : ℤ) ^ 2 = 2 * (D : ℤ) ^ 4 := by rw [Int.natAbs_sq]; linarith
    have h2 : A.natAbs ^ 2 = 2 * D ^ 4 := by exact_mod_cast h1
    have : 2 ∣ A.natAbs := Nat.prime_two.dvd_of_dvd_pow ⟨D ^ 4, h2⟩
    omega
  have hcop_fac : Nat.Coprime A.natAbs (A ^ 2 - 2 * (D : ℤ) ^ 4).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ A.natAbs := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqB : q ∣ (A ^ 2 - 2 * (D : ℤ) ^ 4).natAbs := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; omega
    have hqA_z : (q : ℤ) ∣ A := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hqA)
    have hqB_z : (q : ℤ) ∣ A ^ 2 - 2 * (D : ℤ) ^ 4 := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hqB)
    have hsub_id : A ^ 2 - (A ^ 2 - 2 * (D : ℤ) ^ 4) = 2 * (D : ℤ) ^ 4 := by ring
    have hq2D4 : (q : ℤ) ∣ 2 * (D : ℤ) ^ 4 :=
      hsub_id ▸ dvd_sub (dvd_pow hqA_z (by norm_num : 2 ≠ 0)) hqB_z
    rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp hq2D4) with hq2 | hqD4
    · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    · exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqA (hq.dvd_of_dvd_pow hqD4))
  have hmul_nat : A.natAbs * (A ^ 2 - 2 * (D : ℤ) ^ 4).natAbs = Y ^ 2 := by
    have : (A * (A ^ 2 - 2 * (D : ℤ) ^ 4)).natAbs = (Y ^ 2 : ℕ) := by rw [heq]; simp
    simpa [Int.natAbs_mul] using this
  obtain ⟨u, v, hu, hv⟩ := exists_pow_of_coprime_mul_eq_pow hcop_fac hmul_nat
  have hu_odd : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
    · have : u ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
      omega
    · exact h1
  have hA2_eq : A ^ 2 = (u : ℤ) ^ 4 := by
    rw [← Int.natAbs_sq, hu]; push_cast; ring
  have hA_pos : 0 < A := by
    by_contra hle
    have hAneg : A < 0 := lt_of_le_of_ne (not_lt.mp hle) hA_ne0
    have hBneg : A ^ 2 - 2 * (D : ℤ) ^ 4 < 0 := by
      have hnonneg : 0 ≤ A * (A ^ 2 - 2 * (D : ℤ) ^ 4) := by rw [heq]; positivity
      rcases lt_or_gt_of_ne hB_ne0 with h | h
      · exact h
      · exfalso; nlinarith only [hAneg, h, hnonneg]
    have hv_eq : 2 * (D : ℤ) ^ 4 - A ^ 2 = (v : ℤ) ^ 2 := by
      have h1 : (2 * (D : ℤ) ^ 4 - A ^ 2).natAbs = v ^ 2 := by
        rw [show 2 * (D : ℤ) ^ 4 - A ^ 2 = -(A ^ 2 - 2 * (D : ℤ) ^ 4) by ring, Int.natAbs_neg]
        exact hv
      have h2 : 0 ≤ 2 * (D : ℤ) ^ 4 - A ^ 2 := by linarith
      have h3 : ((2 * (D : ℤ) ^ 4 - A ^ 2).natAbs : ℤ) = 2 * (D : ℤ) ^ 4 - A ^ 2 :=
        Int.natAbs_of_nonneg h2
      rw [← h3, h1]; push_cast; rfl
    have hsum : u ^ 4 + v ^ 2 = 2 * D ^ 4 := by
      have : (u : ℤ) ^ 4 + (v : ℤ) ^ 2 = 2 * (D : ℤ) ^ 4 := by linarith only [hA2_eq, hv_eq]
      exact_mod_cast this
    obtain ⟨D', rfl⟩ := h2D
    have hu4m : u ^ 4 % 4 = 1 := by
      have h1 : u % 4 = 1 ∨ u % 4 = 3 := by omega
      rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    have hv2m : v ^ 2 % 4 = 0 ∨ v ^ 2 % 4 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · left; obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0; rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
      · right; have : v % 4 = 1 ∨ v % 4 = 3 := by omega
        rcases this with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    have h4r : (2 * (2 * D') ^ 4) % 4 = 0 := by
      rw [show 2 * (2 * D') ^ 4 = 4 * (8 * D' ^ 4) by ring]; omega
    omega
  have hB_pos : 0 < A ^ 2 - 2 * (D : ℤ) ^ 4 := by
    have hnonneg : 0 ≤ A * (A ^ 2 - 2 * (D : ℤ) ^ 4) := by rw [heq]; positivity
    rcases lt_or_gt_of_ne hB_ne0 with h | h
    · exfalso; nlinarith only [hA_pos, h, hnonneg]
    · exact h
  have hv_z : A ^ 2 - 2 * (D : ℤ) ^ 4 = (v : ℤ) ^ 2 := by
    have h1 : ((A ^ 2 - 2 * (D : ℤ) ^ 4).natAbs : ℤ) = A ^ 2 - 2 * (D : ℤ) ^ 4 :=
      Int.natAbs_of_nonneg (le_of_lt hB_pos)
    rw [← h1, hv]; push_cast; rfl
  have hu4_eq : u ^ 4 = v ^ 2 + 2 * D ^ 4 := by
    have : (u : ℤ) ^ 4 = (v : ℤ) ^ 2 + 2 * (D : ℤ) ^ 4 := by linarith only [hA2_eq, hv_z]
    exact_mod_cast this
  have hv_lt : v < u ^ 2 := by
    have : v ^ 2 < (u ^ 2) ^ 2 := by nlinarith [hu4_eq, pow_pos hD 4]
    nlinarith
  have hv_odd : v % 2 = 1 := by
    have hu4 : u ^ 4 % 2 = 1 := by
      have hu2 : u ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hu_odd]
      rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring, Nat.mul_mod, hu2]
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · have : v ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
      omega
    · exact h1
  have hcop_uD : Nat.Coprime u D :=
    (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) u D).mp (hu ▸ hcop)
  exact ⟨u, v, hu, hu_odd, hv_odd, hcop_uD, hv_lt, hu4_eq⟩

-- Helper 2 for halving: from u^4 = v^2 + 2 (2 D1)^4, get r, s with D1 = r * s and u^2 = r^4 + 8 s^4
private lemma halving_step2 {u v D1 : ℕ} (hD1 : 0 < D1) (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1)
    (hcop_uD : Nat.Coprime u (2 * D1)) (hv_lt : v < u ^ 2)
    (hu4 : u ^ 4 = v ^ 2 + 2 * (2 * D1) ^ 4) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r % 2 = 1 ∧ Nat.Coprime r s ∧
      D1 = r * s ∧ u ^ 2 = r ^ 4 + 8 * s ^ 4 := by
  have hu2_odd : u ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hu_odd]
  obtain ⟨m, hm⟩ : 2 ∣ u ^ 2 - v := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨n, hn⟩ : 2 ∣ u ^ 2 + v := Nat.dvd_of_mod_eq_zero (by omega)
  have hmn_sum : m + n = u ^ 2 := by omega
  have hmn_mul : m * n = 8 * D1 ^ 4 := by
    have hdiff : (u ^ 2 - v) * (u ^ 2 + v) = 2 * (2 * D1) ^ 4 := by
      have h1 : ((u ^ 2 - v : ℕ) : ℤ) * ((u ^ 2 + v : ℕ) : ℤ) = (2 * (2 * D1) ^ 4 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hv_lt)]; push_cast
        have h2 : (u : ℤ) ^ 4 = (v : ℤ) ^ 2 + 2 * (2 * (D1 : ℤ)) ^ 4 := by exact_mod_cast hu4
        linarith
      exact_mod_cast h1
    rw [hm, hn] at hdiff
    have h4 : 4 * (m * n) = 4 * (8 * D1 ^ 4) := by linarith [show 2 * (2 * D1) ^ 4 = 4 * (8 * D1 ^ 4) by ring]
    omega
  have hcop_mn : Nat.Coprime m n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqm : q ∣ m := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqn : q ∣ n := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqu : q ∣ u := hq.dvd_of_dvd_pow (hmn_sum ▸ dvd_add hqm hqn)
    have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; omega
    rcases hq.dvd_mul.mp (hmn_mul ▸ dvd_mul_of_dvd_left hqm n) with hq8 | hqD14
    · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hq8)))
    · exact hq.not_dvd_one (hcop_uD ▸ Nat.dvd_gcd hqu (dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow hqD14) 2))
  have haux : ∀ c1 c2 : ℕ, c1 + c2 = u ^ 2 → c1 * c2 = 8 * D1 ^ 4 →
      Nat.Coprime c1 c2 → c1 % 2 = 1 →
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r % 2 = 1 ∧ Nat.Coprime r s ∧
        D1 = r * s ∧ u ^ 2 = r ^ 4 + 8 * s ^ 4 := by
    intro c1 c2 hsum hmul hcop12 hc1odd
    have hc1_cop8 : Nat.Coprime c1 8 :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hc1odd)).pow_right 3
    obtain ⟨c2', rfl⟩ : 8 ∣ c2 := hc1_cop8.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_right 8 _)
    have hmul' : c1 * c2' = D1 ^ 4 := by linarith
    have hcop' : Nat.Coprime c1 c2' := (Nat.coprime_mul_iff_right.mp hcop12).2
    obtain ⟨r, s, hr, hs⟩ := exists_pow_of_coprime_mul_eq_pow hcop' hmul'
    have hr_pos : 0 < r := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hr; omega
    have hs_pos : 0 < s := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hs
      rw [hs] at hmul'; simp at hmul'; nlinarith [pow_pos hD1 4]
    have hr_odd : r % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        have : (2 * k) ^ 4 % 2 = 0 := by rw [show (2 * k) ^ 4 = 2 * (8 * k ^ 4) by ring]; omega
        omega
      · exact h1
    have hcop_rs : Nat.Coprime r s :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) r s).mp
        ((Nat.coprime_pow_left_iff (by norm_num : 0 < 4) r (s ^ 4)).mp (by rwa [← hr, ← hs]))
    have hD1_eq : D1 = r * s := by
      have h4 : (r * s) ^ 4 = D1 ^ 4 := by rw [mul_pow, ← hr, ← hs, hmul']
      exact (Nat.pow_left_injective (by norm_num : 4 ≠ 0) h4).symm
    exact ⟨r, s, hr_pos, hs_pos, hr_odd, hcop_rs, hD1_eq, by rw [← hsum, hr, hs]⟩
  rcases (show m % 2 = 1 ∨ n % 2 = 1 by omega) with hm1 | hn1
  · exact haux m n hmn_sum hmn_mul hcop_mn hm1
  · exact haux n m (by omega) (by linarith) hcop_mn.symm hn1

-- Helper 3 for halving: from u^2 = r^4 + 8 s^4, get a, b with s = a * b, u = a^4 + 2 b^4, r^2 = ±(a^4 - 2 b^4)
private lemma halving_step3 {u r s : ℕ} (hs : 0 < s) (hu_odd : u % 2 = 1) (hr_odd : r % 2 = 1)
    (hcop_rs : Nat.Coprime r s) (hu2 : u ^ 2 = r ^ 4 + 8 * s ^ 4) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ Nat.Coprime a b ∧
      s = a * b ∧ u = a ^ 4 + 2 * b ^ 4 ∧
      ((r : ℤ) ^ 2 = (a : ℤ) ^ 4 - 2 * (b : ℤ) ^ 4 ∨
       (r : ℤ) ^ 2 = 2 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4) := by
  have hr2_odd : r ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hr_odd]
  have hr2_lt : r ^ 2 < u := by
    have : (r ^ 2) ^ 2 < u ^ 2 := by nlinarith [hu2, pow_pos hs 4]
    nlinarith
  obtain ⟨e1, he1⟩ : 2 ∣ u - r ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨e2, he2⟩ : 2 ∣ u + r ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have he_sum : e1 + e2 = u := by omega
  have he_diff : e2 - e1 = r ^ 2 := by omega
  have he_lt : e1 < e2 := by omega
  have he_mul : e1 * e2 = 2 * s ^ 4 := by
    have hdiff : (u - r ^ 2) * (u + r ^ 2) = 8 * s ^ 4 := by
      have h1 : ((u - r ^ 2 : ℕ) : ℤ) * ((u + r ^ 2 : ℕ) : ℤ) = (8 * s ^ 4 : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hr2_lt)]; push_cast
        have h2 : (u : ℤ) ^ 2 = (r : ℤ) ^ 4 + 8 * (s : ℤ) ^ 4 := by exact_mod_cast hu2
        linarith
      exact_mod_cast h1
    rw [he1, he2] at hdiff
    have h4 : 4 * (e1 * e2) = 4 * (2 * s ^ 4) := by linarith
    omega
  have hcop_e : Nat.Coprime e1 e2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqe1 : q ∣ e1 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hqe2 : q ∣ e2 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hqr : q ∣ r := hq.dvd_of_dvd_pow (he_diff ▸ Nat.dvd_sub hqe2 hqe1)
    have hq_ne2 : q ≠ 2 := fun h2 => by subst h2; omega
    rcases hq.dvd_mul.mp (he_mul ▸ dvd_mul_of_dvd_left hqe1 e2) with hq2 | hqs4
    · exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
    · exact hq.not_dvd_one (hcop_rs ▸ Nat.dvd_gcd hqr (hq.dvd_of_dvd_pow hqs4))
  have haux : ∀ f1 f2 : ℕ, f1 + f2 = u → f1 * f2 = 2 * s ^ 4 →
      Nat.Coprime f1 f2 → f1 % 2 = 1 →
      ((r : ℤ) ^ 2 = (f1 : ℤ) - (f2 : ℤ) ∨ (r : ℤ) ^ 2 = (f2 : ℤ) - (f1 : ℤ)) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = 1 ∧ Nat.Coprime a b ∧
        s = a * b ∧ u = a ^ 4 + 2 * b ^ 4 ∧
        ((r : ℤ) ^ 2 = (a : ℤ) ^ 4 - 2 * (b : ℤ) ^ 4 ∨
         (r : ℤ) ^ 2 = 2 * (b : ℤ) ^ 4 - (a : ℤ) ^ 4) := by
    intro f1 f2 hsum hmul hcop12 hf1odd hdiff
    have hf1_cop2 : Nat.Coprime f1 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hf1odd)
    obtain ⟨f2', rfl⟩ : 2 ∣ f2 := hf1_cop2.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_right 2 _)
    have hmul' : f1 * f2' = s ^ 4 := by linarith
    have hcop' : Nat.Coprime f1 f2' := (Nat.coprime_mul_iff_right.mp hcop12).2
    obtain ⟨a, b, ha, hb⟩ := exists_pow_of_coprime_mul_eq_pow hcop' hmul'
    have ha_pos : 0 < a := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at ha; omega
    have hb_pos : 0 < b := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hb
      rw [hb] at hmul'; simp at hmul'; nlinarith [pow_pos hs 4]
    have ha_odd : a % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
        have : (2 * k) ^ 4 % 2 = 0 := by rw [show (2 * k) ^ 4 = 2 * (8 * k ^ 4) by ring]; omega
        omega
      · exact h1
    have hcop_ab : Nat.Coprime a b :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 4) a b).mp
        ((Nat.coprime_pow_left_iff (by norm_num : 0 < 4) a (b ^ 4)).mp (by rwa [← ha, ← hb]))
    have hs_eq : s = a * b := by
      have h4 : (a * b) ^ 4 = s ^ 4 := by rw [mul_pow, ← ha, ← hb, hmul']
      exact (Nat.pow_left_injective (by norm_num : 4 ≠ 0) h4).symm
    refine ⟨a, b, ha_pos, hb_pos, ha_odd, hcop_ab, hs_eq, by rw [← hsum, ha, hb], ?_⟩
    rcases hdiff with hd | hd
    · left; rw [hd, ha, hb]; push_cast; ring
    · right; rw [hd, ha, hb]; push_cast; ring
  have hdiff_z : (r : ℤ) ^ 2 = (e2 : ℤ) - (e1 : ℤ) := by
    have : (r ^ 2 : ℕ) + e1 = e2 := by omega
    have h1 : ((r ^ 2 : ℕ) : ℤ) + (e1 : ℤ) = (e2 : ℤ) := by exact_mod_cast this
    push_cast at h1; linarith
  rcases (show e1 % 2 = 1 ∨ e2 % 2 = 1 by omega) with he1o | he2o
  · exact haux e1 e2 he_sum he_mul hcop_e he1o (Or.inr hdiff_z)
  · exact haux e2 e1 (by omega) (by linarith) hcop_e.symm he2o (Or.inl hdiff_z)

private lemma halving_lower_bound :
    ∀ k : ℕ, 1 ≤ k → ∀ A : ℤ, ∀ D Y : ℕ,
      0 < D → Int.gcd A D = 1 →
      2 ^ k ∣ D → ¬ (2 ^ (k + 1) ∣ D) →
      A * (A ^ 2 - 2 * (D : ℤ) ^ 4) = (Y : ℤ) ^ 2 →
      9 ^ (4 ^ (k - 1)) ≤ A.natAbs := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ A D Y hD hgcd h2d h2nd heq
    have h2D : 2 ∣ D := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) h2d
    have hcop_AD : Nat.Coprime A.natAbs D := by simpa [Int.gcd] using hgcd
    obtain ⟨u, v, hu, hu_odd, hv_odd, hcop_uD, hv_lt, hu4⟩ :=
      halving_step1 hD hcop_AD h2D heq
    obtain ⟨D1, hD1⟩ := h2D
    have hD1_pos : 0 < D1 := by omega
    obtain ⟨r, s, hr_pos, hs_pos, hr_odd, hcop_rs, hD1_eq, hu2_eq⟩ :=
      halving_step2 hD1_pos hu_odd hv_odd (hD1 ▸ hcop_uD) hv_lt (hD1 ▸ hu4)
    obtain ⟨a, b, ha_pos, hb_pos, ha_odd, hcop_ab, hs_eq, hu_eq_ab, hr_cases⟩ :=
      halving_step3 hs_pos hu_odd hr_odd hcop_rs hu2_eq
    cases k with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, pow_one]
      have hu3 : 3 ≤ u := by
        have h1 : 1 ≤ a ^ 4 := Nat.one_le_pow 4 a ha_pos
        have h2 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b hb_pos
        omega
      rw [hu]
      nlinarith
    | succ k' =>
      have h2d_D1 : 2 ^ (k' + 1) ∣ D1 := by
        rw [hD1, pow_succ'] at h2d
        exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp h2d
      have h2nd_D1 : ¬ (2 ^ (k' + 2) ∣ D1) := by
        intro hd
        apply h2nd
        rw [hD1, show k' + 2 + 1 = (k' + 2) + 1 by omega, pow_succ']
        exact mul_dvd_mul_left 2 hd
      have hcop_ra1 : Nat.Coprime (2 ^ (k' + 1)) (r * a) :=
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by rw [Nat.mul_mod, hr_odd, ha_odd]))).pow_left _
      have hD1_rab : D1 = (r * a) * b := by rw [hD1_eq, hs_eq]; ring
      have h2d_b : 2 ^ (k' + 1) ∣ b := hcop_ra1.dvd_of_dvd_mul_left (hD1_rab ▸ h2d_D1)
      have h2nd_b : ¬ (2 ^ (k' + 2) ∣ b) := fun hd => h2nd_D1 (hD1_rab ▸ dvd_mul_of_dvd_right hd _)
      have h2b : 2 ∣ b := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k')) h2d_b
      have hr_eq : (r : ℤ) ^ 2 = (a : ℤ) ^ 4 - 2 * (b : ℤ) ^ 4 := by
        rcases hr_cases with hgood | hbad
        · exact hgood
        · exfalso
          obtain ⟨b', rfl⟩ := h2b
          have hr2m : (r : ℤ) ^ 2 % 4 = 1 := by
            have h2 : r ^ 2 % 4 = 1 := by
              have h1 : r % 4 = 1 ∨ r % 4 = 3 := by omega
              rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
            exact_mod_cast h2
          have ha4m : (a : ℤ) ^ 4 % 4 = 1 := by
            have h2 : a ^ 4 % 4 = 1 := by
              have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
              rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
            exact_mod_cast h2
          have hb4m : (2 * ((2 * b' : ℕ) : ℤ) ^ 4) % 4 = 0 := by
            push_cast
            rw [show 2 * (2 * (b' : ℤ)) ^ 4 = 4 * (8 * (b' : ℤ) ^ 4) by ring]
            omega
          omega
      have hgcd' : Int.gcd ((a : ℤ) ^ 2) b = 1 := by
        have h1 : Nat.Coprime (a ^ 2) b := hcop_ab.pow_left 2
        have h2 : ((a : ℤ) ^ 2).natAbs = a ^ 2 := by norm_cast
        simpa [Int.gcd, h2] using h1
      have heq' : ((a : ℤ) ^ 2) * (((a : ℤ) ^ 2) ^ 2 - 2 * (b : ℤ) ^ 4) = ((a * r : ℕ) : ℤ) ^ 2 := by
        push_cast
        linear_combination -(a : ℤ) ^ 2 * hr_eq
      have hih_a2 : 9 ^ (4 ^ k') ≤ a ^ 2 := by
        simpa using ih (by omega) ((a : ℤ) ^ 2) b (a * r) hb_pos hgcd' h2d_b h2nd_b heq'
      have hu_ge : (a ^ 2) ^ 2 ≤ u := by
        rw [hu_eq_ab, show (a ^ 2) ^ 2 = a ^ 4 by ring]
        omega
      have hA_ge : (a ^ 2) ^ 4 ≤ A.natAbs := by
        rw [hu]
        calc (a ^ 2) ^ 4 = ((a ^ 2) ^ 2) ^ 2 := by ring
          _ ≤ u ^ 2 := Nat.pow_le_pow_left hu_ge 2
      calc 9 ^ (4 ^ (k' + 1 + 1 - 1))
          = 9 ^ (4 ^ k' * 4) := by simp [pow_succ]
        _ = (9 ^ (4 ^ k')) ^ 4 := by rw [pow_mul]
        _ ≤ (a ^ 2) ^ 4 := Nat.pow_le_pow_left hih_a2 4
        _ ≤ A.natAbs := hA_ge

-- Section 4: Symmetric rank-1 matrix bridge

private lemma rank_vecMulVec_eq_one {n : ℕ} (v : Fin n → ℚ) (hv : ∃ i, v i ≠ 0) :
    (Matrix.vecMulVec v v).rank = 1 := by
  have hle : (Matrix.vecMulVec v v).rank ≤ 1 := Matrix.rank_vecMulVec_le v v
  have hne0 : (Matrix.vecMulVec v v).rank ≠ 0 := by
    intro h0
    obtain ⟨i0, hi0⟩ := hv
    have hbot : LinearMap.range (Matrix.vecMulVec v v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h0
    have hmem : (Matrix.vecMulVec v v).mulVecLin (Pi.single i0 1) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by
      rw [← hbot]
      exact LinearMap.mem_range_self _ _
    rw [Submodule.mem_bot] at hmem
    have hval := congrFun hmem i0
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply] at hval
    exact hi0 hval
  omega

private lemma symm_rank_one_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hrank : A.rank = 1) (hsymm : ∀ i j, A i j = A j i) :
    ∃ (α : ℚ) (v : Fin n → ℚ), α ≠ 0 ∧ (∃ i, v i ≠ 0) ∧ ∀ i j, A i j = α * v i * v j := by
  obtain ⟨⟨u, hu_mem⟩, hu_ne, hspan⟩ := finrank_eq_one_iff'.mp hrank
  have hu_ne0 : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_ex : ∃ i0, u i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_ne0 (funext h)
  obtain ⟨i0, hi0⟩ := hu_ex
  have hcol : ∀ j : Fin n, ∃ r : ℚ, ∀ i : Fin n, A i j = r * u i := by
    intro j
    have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
      LinearMap.mem_range_self _ _
    obtain ⟨r, hr⟩ := hspan ⟨A.mulVecLin (Pi.single j 1), hmem⟩
    refine ⟨r, fun i => ?_⟩
    have hval := congrFun (congrArg Subtype.val hr) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, smul_eq_mul] using hval.symm
  choose r hr using hcol
  have hri0_ne : r i0 ≠ 0 := by
    intro hr0
    have hA0 : A = 0 := by
      ext i j
      have h1 : r j * u i0 = r i0 * u j := by
        rw [← hr j i0, hsymm i0 j, hr i0 j]
      rw [hr0, zero_mul] at h1
      have hrj : r j = 0 := (mul_eq_zero.mp h1).resolve_right hi0
      rw [hr j i, hrj, zero_mul]
      rfl
    rw [hA0, Matrix.rank_zero] at hrank
    omega
  refine ⟨r i0 / u i0, u, div_ne_zero hri0_ne hi0, ⟨i0, hi0⟩, fun i j => ?_⟩
  have h1 : r j * u i0 = r i0 * u j := by
    rw [← hr j i0, hsymm i0 j, hr i0 j]
  have hrj : r j = (r i0 / u i0) * u j := by
    field_simp [hi0]
    linarith
  rw [hr j i, hrj]
  ring

-- Section 5: Properties of the matrix basis `mats k`

private lemma symUnit_symm (a b i j : Fin 13) : symUnit a b i j = symUnit a b j i := by
  simp only [symUnit]
  by_cases h : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
  · have h' : (j = a ∧ i = b) ∨ (j = b ∧ i = a) := by tauto
    simp [h, h']
  · have h' : ¬ ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
    simp [h, h']

private lemma isPivot_symm (i j : Fin 13) : isPivot i j = isPivot j i := by
  revert i j
  decide

private lemma isPivot_cases {i j : Fin 13} (h : isPivot i j = true) :
    (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 3) ∨
    (i = 4 ∧ j = 4) ∨ (i = 7 ∧ j = 7) ∨ (i = 10 ∧ j = 10) := by
  revert i j
  decide

private lemma projectMat_nonpivot (L : ℤ) (E : Matrix (Fin 13) (Fin 13) ℤ)
    (i j : Fin 13) (hnp : isPivot i j = false) :
    projectMat L E i j = E i j := by
  unfold projectMat
  split
  all_goals first | rfl | (exfalso; unfold isPivot at hnp; simp_all)

private lemma projectMat_symm (L : ℤ) (E : Matrix (Fin 13) (Fin 13) ℤ)
    (hE : ∀ i j, E i j = E j i) (i j : Fin 13) :
    projectMat L E i j = projectMat L E j i := by
  by_cases hnp : isPivot i j = false
  · have hnp' : isPivot j i = false := by rw [isPivot_symm]; exact hnp
    rw [projectMat_nonpivot L E i j hnp, projectMat_nonpivot L E j i hnp']
    exact hE i j
  · have hp : isPivot i j = true := Bool.eq_true_of_not_eq_false hnp
    rcases isPivot_cases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma basisMat_symm (L : ℤ) (a b i j : Fin 13) :
    basisMat L a b i j = basisMat L a b j i := by
  simp only [basisMat]
  split_ifs
  · exact projectMat_symm L (symUnit a b) (symUnit_symm a b) i j
  · rfl

private lemma projectMat_eqs (L : ℤ) (E : Matrix (Fin 13) (Fin 13) ℤ) :
    let P := projectMat L E
    P 3 2 = P 0 0 ∧
    P 3 0 = P 1 1 + 2 * P 0 2 ∧
    P 4 4 + P 5 5 + P 6 6 = 2 * P 2 2 + 7 * L ^ 2 * P 0 0 ∧
    P 7 7 + P 8 8 + P 9 9 = 2 * L ^ 2 * P 0 0 + 7 * P 2 2 ∧
    P 10 10 + P 11 11 + P 12 12 = 2 * P 0 0 + 7 * L ^ 2 * P 3 3 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · change (-E 5 5 - E 6 6 + 2 * E 2 2 + 7 * L ^ 2 * E 0 0) + E 5 5 + E 6 6 =
        2 * E 2 2 + 7 * L ^ 2 * E 0 0; ring
  · change (-E 8 8 - E 9 9 + 2 * L ^ 2 * E 0 0 + 7 * E 2 2) + E 8 8 + E 9 9 =
        2 * L ^ 2 * E 0 0 + 7 * E 2 2; ring
  · change (-E 11 11 - E 12 12 + 2 * E 0 0 + 7 * L ^ 2 * E 3 3) + E 11 11 + E 12 12 =
        2 * E 0 0 + 7 * L ^ 2 * E 3 3; ring

private lemma basisMat_eqs (L : ℤ) (a b : Fin 13) :
    let P := basisMat L a b
    P 3 2 = P 0 0 ∧
    P 3 0 = P 1 1 + 2 * P 0 2 ∧
    P 4 4 + P 5 5 + P 6 6 = 2 * P 2 2 + 7 * L ^ 2 * P 0 0 ∧
    P 7 7 + P 8 8 + P 9 9 = 2 * L ^ 2 * P 0 0 + 7 * P 2 2 ∧
    P 10 10 + P 11 11 + P 12 12 = 2 * P 0 0 + 7 * L ^ 2 * P 3 3 := by
  simp only [basisMat]
  split_ifs
  · exact projectMat_eqs L (symUnit a b)
  · simp

private lemma basisMat_nonpivot (L : ℤ) (a b i j : Fin 13)
    (hij_le : i ≤ j) (hij_np : isPivot i j = false) :
    basisMat L a b i j = if a = i ∧ b = j then 1 else 0 := by
  simp only [basisMat]
  by_cases hab : a ≤ b ∧ isPivot a b = false
  · rw [if_pos hab, projectMat_nonpivot L (symUnit a b) i j hij_np]
    simp only [symUnit]
    have hiff : ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) ↔ (a = i ∧ b = j) := by
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.symm, h2.symm⟩
        · have heq : a = b := le_antisymm hab.1 (h1 ▸ h2 ▸ hij_le)
          subst heq; exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
    by_cases h1 : a = i ∧ b = j
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (mt hiff.mp h1), if_neg h1]
  · rw [if_neg hab]
    by_cases heq : a = i ∧ b = j
    · rcases heq with ⟨rfl, rfl⟩
      exact absurd ⟨hij_le, hij_np⟩ hab
    · rw [if_neg heq]; rfl

private lemma symUnit_zero_or_one (a b i j : Fin 13) :
    symUnit a b i j = 0 ∨ symUnit a b i j = 1 := by
  simp only [symUnit]; split_ifs <;> simp

private lemma symUnit_diag_disjoint (a b x y : Fin 13) (hxy : x ≠ y) :
    symUnit a b x x = 0 ∨ symUnit a b y y = 0 := by
  simp only [symUnit]
  by_cases hx : (x = a ∧ x = b) ∨ (x = b ∧ x = a)
  · right
    have hy : ¬ ((y = a ∧ y = b) ∨ (y = b ∧ y = a)) := by
      intro hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hxy h1.symm
    simp [hy]
  · left; simp [hx]

private lemma basisMat_entry_bound {L : ℤ} (hL : 1 ≤ L) (a b i j : Fin 13) :
    (basisMat L a b i j).natAbs < (8 * L ^ 2).natAbs := by
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have h8L2_pos : 0 < 8 * L ^ 2 := by nlinarith
  have h8L2_abs : (8 * L ^ 2).natAbs = (8 * L ^ 2).toNat := by omega
  simp only [basisMat]
  split_ifs with h
  · by_cases hnp : isPivot i j = false
    · rw [projectMat_nonpivot L (symUnit a b) i j hnp]
      rcases symUnit_zero_or_one a b i j with h0 | h0 <;> (rw [h0]; omega)
    · have hpiv : isPivot i j = true := Bool.eq_true_of_not_eq_false hnp
      have h32 : (symUnit a b 0 0).natAbs < (8 * L ^ 2).natAbs := by
        rcases symUnit_zero_or_one a b 0 0 with h0 | h0 <;> (rw [h0]; omega)
      have h30 : (symUnit a b 1 1 + 2 * symUnit a b 0 2).natAbs < (8 * L ^ 2).natAbs := by
        rcases symUnit_zero_or_one a b 1 1 with h1 | h1 <;>
          rcases symUnit_zero_or_one a b 0 2 with h2 | h2 <;> (rw [h1, h2]; omega)
      have h44 : (-symUnit a b 5 5 - symUnit a b 6 6 + 2 * symUnit a b 2 2 +
          7 * L ^ 2 * symUnit a b 0 0).natAbs < (8 * L ^ 2).natAbs := by
        rcases symUnit_zero_or_one a b 0 0 with h0 | h0
        · rcases symUnit_zero_or_one a b 5 5 with h5 | h5 <;>
            rcases symUnit_zero_or_one a b 6 6 with h6 | h6 <;>
            rcases symUnit_zero_or_one a b 2 2 with h2 | h2 <;> (rw [h0, h5, h6, h2]; omega)
        · have h5 : symUnit a b 5 5 = 0 := (symUnit_diag_disjoint a b 0 5 (by decide)).resolve_left (by omega)
          have h6 : symUnit a b 6 6 = 0 := (symUnit_diag_disjoint a b 0 6 (by decide)).resolve_left (by omega)
          have h2 : symUnit a b 2 2 = 0 := (symUnit_diag_disjoint a b 0 2 (by decide)).resolve_left (by omega)
          rw [h0, h5, h6, h2]; omega
      have h77 : (-symUnit a b 8 8 - symUnit a b 9 9 + 2 * L ^ 2 * symUnit a b 0 0 +
          7 * symUnit a b 2 2).natAbs < (8 * L ^ 2).natAbs := by
        rcases symUnit_zero_or_one a b 0 0 with h0 | h0
        · rcases symUnit_zero_or_one a b 8 8 with h8 | h8 <;>
            rcases symUnit_zero_or_one a b 9 9 with h9 | h9 <;>
            rcases symUnit_zero_or_one a b 2 2 with h2 | h2 <;> (rw [h0, h8, h9, h2]; omega)
        · have h8 : symUnit a b 8 8 = 0 := (symUnit_diag_disjoint a b 0 8 (by decide)).resolve_left (by omega)
          have h9 : symUnit a b 9 9 = 0 := (symUnit_diag_disjoint a b 0 9 (by decide)).resolve_left (by omega)
          have h2 : symUnit a b 2 2 = 0 := (symUnit_diag_disjoint a b 0 2 (by decide)).resolve_left (by omega)
          rw [h0, h8, h9, h2]; omega
      have h10 : (-symUnit a b 11 11 - symUnit a b 12 12 + 2 * symUnit a b 0 0 +
          7 * L ^ 2 * symUnit a b 3 3).natAbs < (8 * L ^ 2).natAbs := by
        rcases symUnit_zero_or_one a b 3 3 with h3 | h3
        · rcases symUnit_zero_or_one a b 11 11 with h11 | h11 <;>
            rcases symUnit_zero_or_one a b 12 12 with h12 | h12 <;>
            rcases symUnit_zero_or_one a b 0 0 with h0 | h0 <;> (rw [h3, h11, h12, h0]; omega)
        · have h11 : symUnit a b 11 11 = 0 := (symUnit_diag_disjoint a b 3 11 (by decide)).resolve_left (by omega)
          have h12 : symUnit a b 12 12 = 0 := (symUnit_diag_disjoint a b 3 12 (by decide)).resolve_left (by omega)
          have h0 : symUnit a b 0 0 = 0 := (symUnit_diag_disjoint a b 3 0 (by decide)).resolve_left (by omega)
          rw [h3, h11, h12, h0]; omega
      rcases isPivot_cases hpiv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h32
      · exact h32
      · exact h30
      · exact h30
      · exact h44
      · exact h77
      · exact h10
  · change 0 < (8 * L ^ 2).natAbs
    omega

private lemma mats_entry_bound (k : ℕ) (s : Fin 169) (i j : Fin 13) :
    (mats k s i j).natAbs < 2 ^ (4 * k + 3) := by
  have hL : (1 : ℤ) ≤ 2 ^ (2 * k) := one_le_pow₀ (by norm_num)
  have hb := basisMat_entry_bound hL (unidx s).1 (unidx s).2 i j
  have hpow : (8 * ((2 : ℤ) ^ (2 * k)) ^ 2).natAbs = 2 ^ (4 * k + 3) := by
    have : (8 * ((2 : ℤ) ^ (2 * k)) ^ 2) = ((2 ^ (4 * k + 3) : ℕ) : ℤ) := by
      push_cast
      rw [← pow_mul, show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]
      congr 1; omega
    rw [this]; simp
  rw [hpow] at hb
  exact hb

private lemma combination_mats_symm (k : ℕ) (coeff : Fin 169 → ℤ) (i j : Fin 13) :
    OMA.S_mo_206492.combination (mats k) coeff i j =
    OMA.S_mo_206492.combination (mats k) coeff j i := by
  simp only [OMA.S_mo_206492.combination, mats]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [basisMat_symm]

private lemma combination_mats_nonpivot (k : ℕ) (coeff : Fin 169 → ℤ)
    (i j : Fin 13) (hij_le : i ≤ j) (hij_np : isPivot i j = false) :
    OMA.S_mo_206492.combination (mats k) coeff i j = (coeff (idx i j) : ℚ) := by
  simp only [OMA.S_mo_206492.combination, mats]
  have hterm : ∀ s : Fin 169,
      (coeff s : ℚ) * (basisMat (2 ^ (2 * k)) (unidx s).1 (unidx s).2 i j : ℚ) =
      if s = idx i j then (coeff s : ℚ) else 0 := by
    intro s
    rw [basisMat_nonpivot _ _ _ i j hij_le hij_np]
    have hiff : ((unidx s).1 = i ∧ (unidx s).2 = j) ↔ s = idx i j := by
      constructor
      · rintro ⟨h1, h2⟩
        have heq : unidx s = (i, j) := Prod.ext h1 h2
        dsimp only [idx]
        rw [← heq]
        simp [unidx]
      · rintro rfl; simp [idx, unidx]
    by_cases hs : s = idx i j
    · rw [if_pos (hiff.mpr hs), if_pos hs]; simp
    · rw [if_neg (mt hiff.mp hs), if_neg hs]; simp
  simp_rw [hterm]
  simp

private lemma combination_mats_eqs (k : ℕ) (coeff : Fin 169 → ℤ) :
    let P := OMA.S_mo_206492.combination (mats k) coeff
    let L : ℚ := (2 : ℚ) ^ (2 * k)
    P 3 2 = P 0 0 ∧
    P 3 0 = P 1 1 + 2 * P 0 2 ∧
    P 4 4 + P 5 5 + P 6 6 = 2 * P 2 2 + 7 * L ^ 2 * P 0 0 ∧
    P 7 7 + P 8 8 + P 9 9 = 2 * L ^ 2 * P 0 0 + 7 * P 2 2 ∧
    P 10 10 + P 11 11 + P 12 12 = 2 * P 0 0 + 7 * L ^ 2 * P 3 3 := by
  have heq : ∀ s : Fin 169,
      let B := mats k s
      let L : ℚ := (2 : ℚ) ^ (2 * k)
      (B 3 2 : ℚ) = (B 0 0 : ℚ) ∧
      (B 3 0 : ℚ) = (B 1 1 : ℚ) + 2 * (B 0 2 : ℚ) ∧
      (B 4 4 : ℚ) + (B 5 5 : ℚ) + (B 6 6 : ℚ) = 2 * (B 2 2 : ℚ) + 7 * L ^ 2 * (B 0 0 : ℚ) ∧
      (B 7 7 : ℚ) + (B 8 8 : ℚ) + (B 9 9 : ℚ) = 2 * L ^ 2 * (B 0 0 : ℚ) + 7 * (B 2 2 : ℚ) ∧
      (B 10 10 : ℚ) + (B 11 11 : ℚ) + (B 12 12 : ℚ) = 2 * (B 0 0 : ℚ) + 7 * L ^ 2 * (B 3 3 : ℚ) := by
    intro s
    have h := basisMat_eqs ((2 : ℤ) ^ (2 * k)) (unidx s).1 (unidx s).2
    rcases h with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by assumption)
  simp only [OMA.S_mo_206492.combination]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun s _ => by rw [(heq s).1]
  · calc ∑ s, (coeff s : ℚ) * (mats k s 3 0 : ℚ)
        = ∑ s, ((coeff s : ℚ) * (mats k s 1 1 : ℚ) + 2 * ((coeff s : ℚ) * (mats k s 0 2 : ℚ))) := by
            refine Finset.sum_congr rfl fun s _ => by rw [(heq s).2.1]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  · calc (∑ s, (coeff s : ℚ) * (mats k s 4 4 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 5 5 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 6 6 : ℚ))
        = ∑ s, (coeff s : ℚ) * ((mats k s 4 4 : ℚ) + (mats k s 5 5 : ℚ) + (mats k s 6 6 : ℚ)) := by
            simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, (2 * ((coeff s : ℚ) * (mats k s 2 2 : ℚ)) +
            7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * ((coeff s : ℚ) * (mats k s 0 0 : ℚ))) := by
            refine Finset.sum_congr rfl fun s _ => by rw [(heq s).2.2.1]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · calc (∑ s, (coeff s : ℚ) * (mats k s 7 7 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 8 8 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 9 9 : ℚ))
        = ∑ s, (coeff s : ℚ) * ((mats k s 7 7 : ℚ) + (mats k s 8 8 : ℚ) + (mats k s 9 9 : ℚ)) := by
            simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, (2 * ((2 : ℚ) ^ (2 * k)) ^ 2 * ((coeff s : ℚ) * (mats k s 0 0 : ℚ)) +
            7 * ((coeff s : ℚ) * (mats k s 2 2 : ℚ))) := by
            refine Finset.sum_congr rfl fun s _ => by rw [(heq s).2.2.2.1]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · calc (∑ s, (coeff s : ℚ) * (mats k s 10 10 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 11 11 : ℚ)) +
          (∑ s, (coeff s : ℚ) * (mats k s 12 12 : ℚ))
        = ∑ s, (coeff s : ℚ) * ((mats k s 10 10 : ℚ) + (mats k s 11 11 : ℚ) + (mats k s 12 12 : ℚ)) := by
            simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ s, (2 * ((coeff s : ℚ) * (mats k s 0 0 : ℚ)) +
            7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * ((coeff s : ℚ) * (mats k s 3 3 : ℚ))) := by
            refine Finset.sum_congr rfl fun s _ => by rw [(heq s).2.2.2.2]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma combination_eq_vecMulVec (k : ℕ) (vec : Fin 13 → ℤ)
    (hQ1 : vec 3 * vec 2 = vec 0 * vec 0)
    (hQ2 : vec 3 * vec 0 = vec 1 * vec 1 + 2 * (vec 0 * vec 2))
    (hQ3 : vec 4 ^ 2 + vec 5 ^ 2 + vec 6 ^ 2 =
        2 * vec 2 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 0 ^ 2)
    (hQ4 : vec 7 ^ 2 + vec 8 ^ 2 + vec 9 ^ 2 =
        2 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 0 ^ 2 + 7 * vec 2 ^ 2)
    (hQ5 : vec 10 ^ 2 + vec 11 ^ 2 + vec 12 ^ 2 =
        2 * vec 0 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 3 ^ 2) :
    let coeff : Fin 169 → ℤ := fun s =>
      let p := unidx s
      if p.1 ≤ p.2 ∧ isPivot p.1 p.2 = false then vec p.1 * vec p.2 else 0
    OMA.S_mo_206492.combination (mats k) coeff =
      Matrix.vecMulVec (fun i => (vec i : ℚ)) (fun i => (vec i : ℚ)) := by
  intro coeff
  have heqs := combination_mats_eqs k coeff
  have hnp : ∀ i j : Fin 13, isPivot i j = false →
      OMA.S_mo_206492.combination (mats k) coeff i j = (vec i : ℚ) * (vec j : ℚ) := by
    intro i j hij_np
    rcases le_total i j with hij | hji
    · rw [combination_mats_nonpivot k coeff i j hij hij_np]
      simp [coeff, idx, unidx, hij, hij_np]
    · rw [combination_mats_symm k coeff i j]
      have hji_np : isPivot j i = false := by rw [isPivot_symm]; exact hij_np
      rw [combination_mats_nonpivot k coeff j i hji hji_np]
      simp [coeff, idx, unidx, hji, hji_np, mul_comm]
  have h00 := hnp 0 0 (by decide)
  have h11 := hnp 1 1 (by decide)
  have h22 := hnp 2 2 (by decide)
  have h33 := hnp 3 3 (by decide)
  have h02 := hnp 0 2 (by decide)
  have h55 := hnp 5 5 (by decide)
  have h66 := hnp 6 6 (by decide)
  have h88 := hnp 8 8 (by decide)
  have h99 := hnp 9 9 (by decide)
  have h11_11 := hnp 11 11 (by decide)
  have h12_12 := hnp 12 12 (by decide)
  have h32 : OMA.S_mo_206492.combination (mats k) coeff 3 2 = (vec 3 : ℚ) * (vec 2 : ℚ) := by
    rw [heqs.1, h00]; exact_mod_cast hQ1.symm
  have h23 : OMA.S_mo_206492.combination (mats k) coeff 2 3 = (vec 2 : ℚ) * (vec 3 : ℚ) := by
    rw [combination_mats_symm, h32, mul_comm]
  have h30 : OMA.S_mo_206492.combination (mats k) coeff 3 0 = (vec 3 : ℚ) * (vec 0 : ℚ) := by
    rw [heqs.2.1, h11, h02]; exact_mod_cast hQ2.symm
  have h03 : OMA.S_mo_206492.combination (mats k) coeff 0 3 = (vec 0 : ℚ) * (vec 3 : ℚ) := by
    rw [combination_mats_symm, h30, mul_comm]
  have h44 : OMA.S_mo_206492.combination (mats k) coeff 4 4 = (vec 4 : ℚ) * (vec 4 : ℚ) := by
    have hq : (vec 4 : ℚ) ^ 2 + (vec 5 : ℚ) ^ 2 + (vec 6 : ℚ) ^ 2 =
        2 * (vec 2 : ℚ) ^ 2 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * (vec 0 : ℚ) ^ 2 := by exact_mod_cast hQ3
    have hlin := heqs.2.2.1
    rw [h55, h66, h22, h00] at hlin
    linear_combination hlin - hq
  have h77 : OMA.S_mo_206492.combination (mats k) coeff 7 7 = (vec 7 : ℚ) * (vec 7 : ℚ) := by
    have hq : (vec 7 : ℚ) ^ 2 + (vec 8 : ℚ) ^ 2 + (vec 9 : ℚ) ^ 2 =
        2 * ((2 : ℚ) ^ (2 * k)) ^ 2 * (vec 0 : ℚ) ^ 2 + 7 * (vec 2 : ℚ) ^ 2 := by exact_mod_cast hQ4
    have hlin := heqs.2.2.2.1
    rw [h88, h99, h00, h22] at hlin
    linear_combination hlin - hq
  have h10 : OMA.S_mo_206492.combination (mats k) coeff 10 10 = (vec 10 : ℚ) * (vec 10 : ℚ) := by
    have hq : (vec 10 : ℚ) ^ 2 + (vec 11 : ℚ) ^ 2 + (vec 12 : ℚ) ^ 2 =
        2 * (vec 0 : ℚ) ^ 2 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * (vec 3 : ℚ) ^ 2 := by exact_mod_cast hQ5
    have hlin := heqs.2.2.2.2
    rw [h11_11, h12_12, h00, h33] at hlin
    linear_combination hlin - hq
  ext i j
  simp only [Matrix.vecMulVec_apply]
  by_cases hpiv : isPivot i j = false
  · exact hnp i j hpiv
  · have hpiv_t : isPivot i j = true := Bool.eq_true_of_not_eq_false hpiv
    rcases isPivot_cases hpiv_t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h32
    · exact h23
    · exact h30
    · exact h03
    · exact h44
    · exact h77
    · exact h10

-- Section 6: Existence of a rank-1 combination for every k ≥ 1

private lemma exists_rank_one_mats (k : ℕ) (hk : 1 ≤ k) :
    ∃ coeff : Fin 169 → ℤ, (OMA.S_mo_206492.combination (mats k) coeff).rank = 1 := by
  obtain ⟨hA, hD, hY, hAodd, hYodd, hcop, h2d, h2nd, heq⟩ := ellSeq_spec (k - 1)
  set A := (ellSeq (k - 1)).1
  set D := (ellSeq (k - 1)).2.1
  set Y := (ellSeq (k - 1)).2.2
  have hk1 : k - 1 + 1 = k := by omega
  rw [hk1] at h2d
  obtain ⟨d0, hd0⟩ := h2d
  have hd0_odd : d0 % 2 = 1 := by
    have hk2 : k - 1 + 2 = k + 1 := by omega
    rw [hk2] at h2nd
    rcases Nat.mod_two_eq_zero_or_one d0 with h0 | h1
    · exfalso
      obtain ⟨d1, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
      exact h2nd (by rw [hd0, pow_succ]; exact ⟨d1, by ring⟩)
    · exact h1
  have hM1_mod4 : (2 * d0 ^ 4 + 7 * A ^ 2) % 4 = 1 := by
    have hd4 : d0 ^ 4 % 4 = 1 := by
      have h1 : d0 % 4 = 1 ∨ d0 % 4 = 3 := by omega
      rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    have hA2 : A ^ 2 % 4 = 1 := by
      have h1 : A % 4 = 1 ∨ A % 4 = 3 := by omega
      rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    omega
  have hM2_mod4 : (2 * A ^ 2 + 7 * d0 ^ 4) % 4 = 1 := by
    have hd4 : d0 ^ 4 % 4 = 1 := by
      have h1 : d0 % 4 = 1 ∨ d0 % 4 = 3 := by omega
      rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    have hA2 : A ^ 2 % 4 = 1 := by
      have h1 : A % 4 = 1 ∨ A % 4 = 3 := by omega
      rcases h1 with h | h <;> simp [pow_succ, Nat.mul_mod, h]
    omega
  obtain ⟨u₁, u₂, u₃, w₁, hw₁, hu_eq⟩ := exists_sq_add_sq_add_sq_eq_mul_sq hM1_mod4
  obtain ⟨v₁, v₂, v₃, w₂, hw₂, hv_eq⟩ := exists_sq_add_sq_add_sq_eq_mul_sq hM2_mod4
  let Wc : ℤ := w₁ * w₂
  let Xv : ℤ := Wc * (A : ℤ) * (D : ℤ) ^ 2
  let Yv : ℤ := Wc * (Y : ℤ) * (D : ℤ)
  let Zv : ℤ := Wc * (D : ℤ) ^ 4
  let Wv : ℤ := Wc * (A : ℤ) ^ 2
  let U1v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₁
  let U2v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₂
  let U3v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₃
  let V1v : ℤ := w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₁
  let V2v : ℤ := w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₂
  let V3v : ℤ := w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₃
  let T1v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₁
  let T2v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₂
  let T3v : ℤ := w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₃
  let vec : Fin 13 → ℤ :=
    ![Xv, Yv, Zv, Wv, U1v, U2v, U3v, V1v, V2v, V3v, T1v, T2v, T3v]
  have hD_z : (D : ℤ) = (2 : ℤ) ^ k * (d0 : ℤ) := by exact_mod_cast hd0
  have hD2_z : (D : ℤ) ^ 2 = (2 : ℤ) ^ (2 * k) * (d0 : ℤ) ^ 2 := by
    rw [hD_z, mul_pow, ← pow_mul, mul_comm k 2]
  have hL2_D4 : ((2 : ℤ) ^ (2 * k)) ^ 2 * (d0 : ℤ) ^ 4 = (D : ℤ) ^ 4 := by
    rw [show (D : ℤ) ^ 4 = ((D : ℤ) ^ 2) ^ 2 by ring, hD2_z]; ring
  have hQ1 : vec 3 * vec 2 = vec 0 * vec 0 := by
    change Wv * Zv = Xv * Xv; simp only [Wv, Zv, Xv]; ring
  have hQ2 : vec 3 * vec 0 = vec 1 * vec 1 + 2 * (vec 0 * vec 2) := by
    change Wv * Xv = Yv * Yv + 2 * (Xv * Zv)
    simp only [Wv, Xv, Yv, Zv]
    linear_combination Wc ^ 2 * (D : ℤ) ^ 2 * heq
  have hQ3 : vec 4 ^ 2 + vec 5 ^ 2 + vec 6 ^ 2 =
      2 * vec 2 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 0 ^ 2 := by
    change U1v ^ 2 + U2v ^ 2 + U3v ^ 2 = 2 * Zv ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * Xv ^ 2
    simp only [U1v, U2v, U3v, Zv, Xv, Wc]
    have hu' : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = (2 * (d0 : ℤ) ^ 4 + 7 * (A : ℤ) ^ 2) * w₁ ^ 2 := by
      push_cast at hu_eq; exact hu_eq
    calc (w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₁) ^ 2 +
          (w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₂) ^ 2 +
          (w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * u₃) ^ 2
        = (w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by ring
      _ = (w₂ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2) ^ 2 * ((2 * (d0 : ℤ) ^ 4 + 7 * (A : ℤ) ^ 2) * w₁ ^ 2) := by
          rw [hu']
      _ = 2 * (w₁ * w₂) ^ 2 * (D : ℤ) ^ 4 * (((2 : ℤ) ^ (2 * k)) ^ 2 * (d0 : ℤ) ^ 4) +
          7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) * (D : ℤ) ^ 2) ^ 2 := by ring
      _ = 2 * (w₁ * w₂ * (D : ℤ) ^ 4) ^ 2 +
          7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) * (D : ℤ) ^ 2) ^ 2 := by
          rw [hL2_D4]; ring
  have hQ4 : vec 7 ^ 2 + vec 8 ^ 2 + vec 9 ^ 2 =
      2 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 0 ^ 2 + 7 * vec 2 ^ 2 := by
    change V1v ^ 2 + V2v ^ 2 + V3v ^ 2 = 2 * ((2 : ℤ) ^ (2 * k)) ^ 2 * Xv ^ 2 + 7 * Zv ^ 2
    simp only [V1v, V2v, V3v, Zv, Xv, Wc]
    have hv' : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = (2 * (A : ℤ) ^ 2 + 7 * (d0 : ℤ) ^ 4) * w₂ ^ 2 := by
      push_cast at hv_eq; exact hv_eq
    calc (w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₁) ^ 2 +
          (w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₂) ^ 2 +
          (w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2 * v₃) ^ 2
        = (w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2) ^ 2 * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) := by ring
      _ = (w₁ * (2 : ℤ) ^ (2 * k) * (D : ℤ) ^ 2) ^ 2 * ((2 * (A : ℤ) ^ 2 + 7 * (d0 : ℤ) ^ 4) * w₂ ^ 2) := by
          rw [hv']
      _ = 2 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) * (D : ℤ) ^ 2) ^ 2 +
          7 * (w₁ * w₂) ^ 2 * (D : ℤ) ^ 4 * (((2 : ℤ) ^ (2 * k)) ^ 2 * (d0 : ℤ) ^ 4) := by ring
      _ = 2 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) * (D : ℤ) ^ 2) ^ 2 +
          7 * (w₁ * w₂ * (D : ℤ) ^ 4) ^ 2 := by
          rw [hL2_D4]; ring
  have hQ5 : vec 10 ^ 2 + vec 11 ^ 2 + vec 12 ^ 2 =
      2 * vec 0 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * vec 3 ^ 2 := by
    change T1v ^ 2 + T2v ^ 2 + T3v ^ 2 = 2 * Xv ^ 2 + 7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * Wv ^ 2
    simp only [T1v, T2v, T3v, Xv, Wv, Wc]
    have hu' : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = (2 * (d0 : ℤ) ^ 4 + 7 * (A : ℤ) ^ 2) * w₁ ^ 2 := by
      push_cast at hu_eq; exact hu_eq
    calc (w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₁) ^ 2 +
          (w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₂) ^ 2 +
          (w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ) * u₃) ^ 2
        = (w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ)) ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by ring
      _ = (w₂ * (2 : ℤ) ^ (2 * k) * (A : ℤ)) ^ 2 * ((2 * (d0 : ℤ) ^ 4 + 7 * (A : ℤ) ^ 2) * w₁ ^ 2) := by
          rw [hu']
      _ = 2 * (w₁ * w₂ * (A : ℤ)) ^ 2 * (((2 : ℤ) ^ (2 * k)) ^ 2 * (d0 : ℤ) ^ 4) +
          7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) ^ 2) ^ 2 := by ring
      _ = 2 * (w₁ * w₂ * (A : ℤ) * (D : ℤ) ^ 2) ^ 2 +
          7 * ((2 : ℤ) ^ (2 * k)) ^ 2 * (w₁ * w₂ * (A : ℤ) ^ 2) ^ 2 := by
          rw [hL2_D4]; ring
  refine ⟨fun s => let p := unidx s; if p.1 ≤ p.2 ∧ isPivot p.1 p.2 = false then vec p.1 * vec p.2 else 0, ?_⟩
  rw [combination_eq_vecMulVec k vec hQ1 hQ2 hQ3 hQ4 hQ5]
  apply rank_vecMulVec_eq_one
  refine ⟨2, ?_⟩
  change (Zv : ℚ) ≠ 0
  simp only [Zv, Wc]
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hw1_ne : (w₁ : ℚ) ≠ 0 := by exact_mod_cast hw₁
  have hw2_ne : (w₂ : ℚ) ≠ 0 := by exact_mod_cast hw₂
  push_cast
  exact mul_ne_zero (mul_ne_zero hw1_ne hw2_ne) (pow_ne_zero 4 hD_ne)

-- Section 7: Height lower bound for EVERY rank-1 combination of `mats k`

private lemma v2_ne_zero {k : ℕ} {den : ℕ} (hden_ne : (den : ℚ) ≠ 0)
    (v : Fin 13 → ℚ) (w : Fin 13 → ℤ)
    (hv_ne : ∃ i, v i ≠ 0)
    (hw : ∀ i, (w i : ℚ) = (den : ℚ) * v i)
    (hq1 : v 3 * v 2 = v 0 * v 0)
    (hq2 : v 3 * v 0 = v 1 * v 1 + 2 * (v 0 * v 2))
    (hw_q3 : w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 = 2 * w 2 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2)
    (hw_q4 : w 7 ^ 2 + w 8 ^ 2 + w 9 ^ 2 = 2 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2 + 7 * w 2 ^ 2)
    (hw_q5 : w 10 ^ 2 + w 11 ^ 2 + w 12 ^ 2 = 2 * w 0 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 3) ^ 2) :
    v 2 ≠ 0 := by
  intro hv2
  have hw2 : w 2 = 0 := by exact_mod_cast (by rw [hw 2, hv2, mul_zero] : (w 2 : ℚ) = 0)
  have hv0 : v 0 = 0 := by rw [hv2, mul_zero] at hq1; nlinarith only [hq1]
  have hw0 : w 0 = 0 := by exact_mod_cast (by rw [hw 0, hv0, mul_zero] : (w 0 : ℚ) = 0)
  have hv1 : v 1 = 0 := by rw [hv0, mul_zero, zero_mul, mul_zero, add_zero] at hq2; nlinarith only [hq2]
  have hw456 : w 4 = 0 ∧ w 5 = 0 ∧ w 6 = 0 := by
    rw [hw2, hw0] at hw_q3
    have h0 : w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 = 0 := by simpa using hw_q3
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [h0, sq_nonneg (w 4), sq_nonneg (w 5), sq_nonneg (w 6)]
  have hw789 : w 7 = 0 ∧ w 8 = 0 ∧ w 9 = 0 := by
    rw [hw2, hw0] at hw_q4
    have h0 : w 7 ^ 2 + w 8 ^ 2 + w 9 ^ 2 = 0 := by simpa using hw_q4
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [h0, sq_nonneg (w 7), sq_nonneg (w 8), sq_nonneg (w 9)]
  have hdet5 := detector_zero (by simpa [hw0] using hw_q5)
  have hw3 : w 3 = 0 :=
    (mul_eq_zero.mp hdet5.2.2.2).resolve_left (by positivity : (2 : ℤ) ^ (2 * k) ≠ 0)
  have hw_to_v : ∀ i : Fin 13, w i = 0 → v i = 0 := fun i hi =>
    (mul_eq_zero.mp (by rw [← hw i, hi]; simp : (den : ℚ) * v i = 0)).resolve_left hden_ne
  obtain ⟨i, hi⟩ := hv_ne
  fin_cases i
  · exact hi hv0
  · exact hi hv1
  · exact hi hv2
  · exact hi (hw_to_v 3 hw3)
  · exact hi (hw_to_v 4 hw456.1)
  · exact hi (hw_to_v 5 hw456.2.1)
  · exact hi (hw_to_v 6 hw456.2.2)
  · exact hi (hw_to_v 7 hw789.1)
  · exact hi (hw_to_v 8 hw789.2.1)
  · exact hi (hw_to_v 9 hw789.2.2)
  · exact hi (hw_to_v 10 hdet5.1)
  · exact hi (hw_to_v 11 hdet5.2.1)
  · exact hi (hw_to_v 12 hdet5.2.2.1)

private lemma curve_height_lower_bound (k : ℕ) (hk : 1 ≤ k) (x y : ℚ)
    (hy_eq : y ^ 2 = x ^ 3 - 2 * x)
    (h2k_dvd_B : 2 ^ (2 * k) ∣ x.den)
    (h2k1_ndvd_B : ¬ (2 ^ (2 * k + 1) ∣ x.den)) :
    9 ^ (4 ^ (k - 1)) ≤ x.num.natAbs := by
  let A : ℤ := x.num
  let B : ℕ := x.den
  have hB_pos : 0 < B := x.pos
  have hcop_AB : Nat.Coprime A.natAbs B := x.reduced
  let Ynum : ℤ := y.num
  let Yden : ℕ := y.den
  have hYden_pos : 0 < Yden := y.pos
  have hcop_Y : Nat.Coprime Ynum.natAbs Yden := y.reduced
  have hcurve_z : Ynum ^ 2 * (B : ℤ) ^ 3 = (Yden : ℤ) ^ 2 * (A * (A ^ 2 - 2 * (B : ℤ) ^ 2)) := by
    have hx_eq : x = (A : ℚ) / (B : ℚ) := (Rat.num_div_den x).symm
    have hy_eq' : y = (Ynum : ℚ) / (Yden : ℚ) := (Rat.num_div_den y).symm
    have hB_q : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hY_q : (Yden : ℚ) ≠ 0 := by exact_mod_cast hYden_pos.ne'
    have hq : ((Ynum : ℚ) / (Yden : ℚ)) ^ 2 = ((A : ℚ) / (B : ℚ)) ^ 3 - 2 * ((A : ℚ) / (B : ℚ)) := by
      rw [← hx_eq, ← hy_eq']; exact hy_eq
    field_simp [hB_q, hY_q] at hq
    have hq' : (Ynum : ℚ) ^ 2 * (B : ℚ) ^ 3 =
        (Yden : ℚ) ^ 2 * ((A : ℚ) * ((A : ℚ) ^ 2 - 2 * (B : ℚ) ^ 2)) := by linear_combination hq
    exact_mod_cast hq'
  have hcop_B3 : IsCoprime ((B : ℤ) ^ 3) (A * (A ^ 2 - 2 * (B : ℤ) ^ 2)) := by
    have hcop_BA : IsCoprime (B : ℤ) A := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_AB.symm)
    have hcop_Bsub : IsCoprime (B : ℤ) (A ^ 2 - 2 * (B : ℤ) ^ 2) := by
      have h1 : IsCoprime (B : ℤ) (A ^ 2) := hcop_BA.pow_right
      have h2 := h1.add_mul_right_right (-2 * (B : ℤ))
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, sq] using h2
    exact (hcop_BA.mul_right hcop_Bsub).pow_left
  have hB3_eq : B ^ 3 = Yden ^ 2 := by
    have hcop_Y_z : IsCoprime Ynum (Yden : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop_Y)
    have hcop_Y2 : IsCoprime (Ynum ^ 2) ((Yden : ℤ) ^ 2) := hcop_Y_z.pow_left.pow_right
    have h1 : B ^ 3 ∣ Yden ^ 2 := Int.ofNat_dvd.mp
      (hcop_B3.dvd_of_dvd_mul_right (hcurve_z ▸ dvd_mul_left _ _))
    have h2 : Yden ^ 2 ∣ B ^ 3 := Int.ofNat_dvd.mp
      (hcop_Y2.symm.dvd_of_dvd_mul_left (hcurve_z.symm ▸ dvd_mul_right _ _))
    exact Nat.dvd_antisymm h1 h2
  have hsq : B ^ 2 ∣ Yden ^ 2 := by rw [← hB3_eq]; exact ⟨B, by ring⟩
  obtain ⟨D, hYden_eq⟩ : B ∣ Yden := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
  have hB_eq_D2 : B = D ^ 2 := by
    have h1 : B ^ 3 = B ^ 2 * D ^ 2 := by rw [hB3_eq, hYden_eq, mul_pow]
    have hB2_pos : 0 < B ^ 2 := pow_pos hB_pos 2
    nlinarith only [h1, hB2_pos]
  have hD_pos : 0 < D := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hB_eq_D2; omega
  have hcop_AD : Int.gcd A D = 1 :=
    (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) A.natAbs D).mp (hB_eq_D2 ▸ hcop_AB)
  have h2k_D : 2 ^ k ∣ D := by
    have h1 : (2 ^ k) ^ 2 ∣ D ^ 2 := by
      rw [← hB_eq_D2, ← pow_mul, mul_comm k 2]; exact h2k_dvd_B
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp h1
  have h2k1_D : ¬ (2 ^ (k + 1) ∣ D) := fun hd => by
    apply h2k1_ndvd_B
    change 2 ^ (2 * k + 1) ∣ B
    rw [hB_eq_D2]
    have hsq2 := pow_dvd_pow_of_dvd hd 2
    rw [← pow_mul] at hsq2
    exact dvd_trans (pow_dvd_pow 2 (by omega : 2 * k + 1 ≤ (k + 1) * 2)) hsq2
  have heq_D : A * (A ^ 2 - 2 * (D : ℤ) ^ 4) = (Ynum.natAbs : ℤ) ^ 2 := by
    rw [Int.natAbs_sq]
    have hB3_z : (B : ℤ) ^ 3 = (Yden : ℤ) ^ 2 := by exact_mod_cast hB3_eq
    have h1 : Ynum ^ 2 * (B : ℤ) ^ 3 = (B : ℤ) ^ 3 * (A * (A ^ 2 - 2 * (B : ℤ) ^ 2)) := by
      rw [← hB3_z] at hcurve_z; exact hcurve_z
    have hB3_pos : (0 : ℤ) < (B : ℤ) ^ 3 := by exact_mod_cast pow_pos hB_pos 3
    have h2 : A * (A ^ 2 - 2 * (B : ℤ) ^ 2) = Ynum ^ 2 :=
      mul_left_cancel₀ hB3_pos.ne' (by linarith only [h1])
    rw [hB_eq_D2] at h2
    push_cast at h2
    simpa [show ((D : ℤ) ^ 2) ^ 2 = (D : ℤ) ^ 4 by ring] using h2
  exact halving_lower_bound k hk A D Ynum.natAbs hD_pos hcop_AD h2k_D h2k1_D heq_D

private lemma rank_one_mats_lower_bound (k : ℕ) (hk : 1 ≤ k) (coeff : Fin 169 → ℤ)
    (hrank : (OMA.S_mo_206492.combination (mats k) coeff).rank = 1) :
    9 ^ (4 ^ (k - 1)) ≤ (coeff (idx 0 2)).natAbs := by
  let P := OMA.S_mo_206492.combination (mats k) coeff
  obtain ⟨α, v, hα, hv_ne, hP⟩ := symm_rank_one_decomp P hrank (combination_mats_symm k coeff)
  have heqs := combination_mats_eqs k coeff
  have hq1 : v 3 * v 2 = v 0 * v 0 := by
    have h : P 3 2 = P 0 0 := heqs.1
    rw [hP 3 2, hP 0 0] at h
    exact mul_left_cancel₀ hα (by linear_combination h)
  have hq2 : v 3 * v 0 = v 1 * v 1 + 2 * (v 0 * v 2) := by
    have h : P 3 0 = P 1 1 + 2 * P 0 2 := heqs.2.1
    rw [hP 3 0, hP 1 1, hP 0 2] at h
    exact mul_left_cancel₀ hα (by linear_combination h)
  have hq3 : v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 =
      2 * v 2 ^ 2 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * v 0 ^ 2 := by
    have h : P 4 4 + P 5 5 + P 6 6 = 2 * P 2 2 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * P 0 0 := heqs.2.2.1
    rw [hP 4 4, hP 5 5, hP 6 6, hP 2 2, hP 0 0] at h
    exact mul_left_cancel₀ hα (by linear_combination h)
  have hq4 : v 7 ^ 2 + v 8 ^ 2 + v 9 ^ 2 =
      2 * ((2 : ℚ) ^ (2 * k)) ^ 2 * v 0 ^ 2 + 7 * v 2 ^ 2 := by
    have h : P 7 7 + P 8 8 + P 9 9 = 2 * ((2 : ℚ) ^ (2 * k)) ^ 2 * P 0 0 + 7 * P 2 2 := heqs.2.2.2.1
    rw [hP 7 7, hP 8 8, hP 9 9, hP 0 0, hP 2 2] at h
    exact mul_left_cancel₀ hα (by linear_combination h)
  have hq5 : v 10 ^ 2 + v 11 ^ 2 + v 12 ^ 2 =
      2 * v 0 ^ 2 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * v 3 ^ 2 := by
    have h : P 10 10 + P 11 11 + P 12 12 = 2 * P 0 0 + 7 * ((2 : ℚ) ^ (2 * k)) ^ 2 * P 3 3 := heqs.2.2.2.2
    rw [hP 10 10, hP 11 11, hP 12 12, hP 0 0, hP 3 3] at h
    exact mul_left_cancel₀ hα (by linear_combination h)
  let den : ℕ := ∏ i : Fin 13, (v i).den
  have hden_pos : 0 < den := Finset.prod_pos fun i _ => (v i).pos
  have hden_ne : (den : ℚ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hmul_int : ∀ i : Fin 13, ∃ wi : ℤ, (wi : ℚ) = (den : ℚ) * v i := by
    intro i
    obtain ⟨m, hm⟩ : (v i).den ∣ den := Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)
    refine ⟨(v i).num * (m : ℤ), ?_⟩
    have hvi : v i = ((v i).num : ℚ) / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
    have hden_eq : (den : ℚ) = ((v i).den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hvi_den : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).pos.ne'
    conv_rhs => rw [hvi, hden_eq]
    push_cast
    field_simp [hvi_den]
  choose w hw using hmul_int
  have hw_q3 : w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 =
      2 * w 2 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2 := by
    have : ((w 4 ^ 2 + w 5 ^ 2 + w 6 ^ 2 : ℤ) : ℚ) =
        ((2 * w 2 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2 : ℤ) : ℚ) := by
      push_cast; simp only [hw]; linear_combination (den : ℚ) ^ 2 * hq3
    exact_mod_cast this
  have hw_q4 : w 7 ^ 2 + w 8 ^ 2 + w 9 ^ 2 =
      2 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2 + 7 * w 2 ^ 2 := by
    have : ((w 7 ^ 2 + w 8 ^ 2 + w 9 ^ 2 : ℤ) : ℚ) =
        ((2 * ((2 : ℤ) ^ (2 * k) * w 0) ^ 2 + 7 * w 2 ^ 2 : ℤ) : ℚ) := by
      push_cast; simp only [hw]; linear_combination (den : ℚ) ^ 2 * hq4
    exact_mod_cast this
  have hw_q5 : w 10 ^ 2 + w 11 ^ 2 + w 12 ^ 2 =
      2 * w 0 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 3) ^ 2 := by
    have : ((w 10 ^ 2 + w 11 ^ 2 + w 12 ^ 2 : ℤ) : ℚ) =
        ((2 * w 0 ^ 2 + 7 * ((2 : ℤ) ^ (2 * k) * w 3) ^ 2 : ℤ) : ℚ) := by
      push_cast; simp only [hw]; linear_combination (den : ℚ) ^ 2 * hq5
    exact_mod_cast this
  have hv2_ne : v 2 ≠ 0 := v2_ne_zero hden_ne v w hv_ne hw hq1 hq2 hw_q3 hw_q4 hw_q5
  let x : ℚ := v 0 / v 2
  let y : ℚ := v 1 / v 2
  have hy_eq : y ^ 2 = x ^ 3 - 2 * x := by
    have h1 : v 3 = v 0 ^ 2 / v 2 := by field_simp [hv2_ne]; linarith
    simp only [x, y]
    field_simp [hv2_ne]
    rw [h1] at hq2
    field_simp [hv2_ne] at hq2
    linarith
  let A : ℤ := x.num
  let B : ℕ := x.den
  have hB_pos : 0 < B := x.pos
  have hcop_AB : Nat.Coprime A.natAbs B := x.reduced
  have hxw : x = (w 0 : ℚ) / (w 2 : ℚ) := by
    simp only [x, hw 0, hw 2]; field_simp [hden_ne, hv2_ne]
  have hw2_ne : w 2 ≠ 0 := fun h0 =>
    hv2_ne ((mul_eq_zero.mp (by rw [← hw 2, h0]; simp : (den : ℚ) * v 2 = 0)).resolve_left hden_ne)
  have hcross : A * w 2 = (B : ℤ) * w 0 := by
    have hx_num : x = (A : ℚ) / (B : ℚ) := (Rat.num_div_den x).symm
    have hB_q : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hw2_q : (w 2 : ℚ) ≠ 0 := by exact_mod_cast hw2_ne
    have h := hx_num.symm.trans hxw
    field_simp [hB_q, hw2_q] at h
    exact_mod_cast h
  have h_dvd_iff : ∀ m : ℕ, (2 : ℤ) ^ m ∣ w 2 ↔ (2 : ℤ) ^ m ∣ (2 : ℤ) ^ (2 * k) * w 0 := fun m =>
    ⟨detector_dvd m (w 4) (w 5) (w 6) (w 2) ((2 : ℤ) ^ (2 * k) * w 0) hw_q3,
     detector_dvd m (w 7) (w 8) (w 9) ((2 : ℤ) ^ (2 * k) * w 0) (w 2) hw_q4⟩
  have hw0_ne : w 0 ≠ 0 := fun hw0 => by
    rw [hw0, mul_zero] at hw_q4
    exact hw2_ne (detector_zero (by simpa using hw_q4)).2.2.2
  have h2k_dvd_B : 2 ^ (2 * k) ∣ B := by
    let m := (w 0).natAbs.factorization 2
    have hm_dvd : (2 : ℤ) ^ m ∣ w 0 :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ 2))
    have hm_ndvd : ¬ ((2 : ℤ) ^ (m + 1) ∣ w 0) := by
      intro hd
      have h1 : 2 ^ (m + 1) ∣ (w 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (Int.natAbs_pos.mpr hw0_ne).ne').mp h1
      omega
    have h2km_w2 : (2 : ℤ) ^ (2 * k + m) ∣ w 2 := by
      rw [h_dvd_iff, pow_add]; exact mul_dvd_mul_left _ hm_dvd
    have h2km_Bw0 : (2 : ℤ) ^ (2 * k + m) ∣ (B : ℤ) * w 0 :=
      hcross ▸ dvd_mul_of_dvd_right h2km_w2 A
    obtain ⟨w0', hw0'⟩ := hm_dvd
    have hw0'_odd : ¬ (2 : ℤ) ∣ w0' := fun h2 =>
      hm_ndvd (by rw [hw0', pow_succ]; exact mul_dvd_mul_left _ h2)
    have h2k_Bw0' : (2 : ℤ) ^ (2 * k) ∣ (B : ℤ) * w0' := by
      rw [hw0', pow_add] at h2km_Bw0
      have : (2 : ℤ) ^ m * (2 : ℤ) ^ (2 * k) ∣ (2 : ℤ) ^ m * ((B : ℤ) * w0') := by
        convert h2km_Bw0 using 1 <;> ring
      exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ m ≠ 0)).mp this
    have hcop_w0' : IsCoprime ((2 : ℤ) ^ (2 * k)) w0' := by
      refine IsCoprime.pow_left ?_
      rw [Int.isCoprime_iff_nat_coprime]
      change Nat.Coprime 2 w0'.natAbs
      rw [Nat.coprime_two_left]
      have : ¬ 2 ∣ w0'.natAbs := fun h => hw0'_odd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h))
      exact Nat.odd_iff.mpr (by omega)
    exact Int.ofNat_dvd.mp (hcop_w0'.dvd_of_dvd_mul_right h2k_Bw0')
  have h2k1_ndvd_B : ¬ (2 ^ (2 * k + 1) ∣ B) := by
    intro hB2k1
    let m := (w 0).natAbs.factorization 2
    have hm_dvd : (2 : ℤ) ^ m ∣ w 0 :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.ordProj_dvd _ 2))
    have hm_ndvd : ¬ ((2 : ℤ) ^ (m + 1) ∣ w 0) := by
      intro hd
      have h1 : 2 ^ (m + 1) ∣ (w 0).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
        (Int.natAbs_pos.mpr hw0_ne).ne').mp h1
      omega
    have h2k1m_Aw2 : (2 : ℤ) ^ (2 * k + 1 + m) ∣ A * w 2 := by
      rw [hcross, pow_add]; exact mul_dvd_mul (Int.ofNat_dvd.mpr hB2k1) hm_dvd
    have hA_odd : ¬ (2 : ℤ) ∣ A := fun h2A =>
      Nat.prime_two.not_dvd_one (hcop_AB ▸ Nat.dvd_gcd
        (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h2A))
        (dvd_trans (dvd_pow_self 2 (by omega)) h2k_dvd_B))
    have hcop_A : IsCoprime ((2 : ℤ) ^ (2 * k + 1 + m)) A := by
      refine IsCoprime.pow_left ?_
      rw [Int.isCoprime_iff_nat_coprime]
      change Nat.Coprime 2 A.natAbs
      rw [Nat.coprime_two_left]
      have : ¬ 2 ∣ A.natAbs := fun h => hA_odd (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h))
      exact Nat.odd_iff.mpr (by omega)
    have h2k1m_rhs : (2 : ℤ) ^ (2 * k + 1 + m) ∣ (2 : ℤ) ^ (2 * k) * w 0 :=
      (h_dvd_iff _).mp (hcop_A.dvd_of_dvd_mul_left h2k1m_Aw2)
    have : (2 : ℤ) ^ (2 * k) * (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ (2 * k) * w 0 := by
      convert h2k1m_rhs using 1; rw [← pow_add]; congr 1; omega
    exact hm_ndvd ((mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ (2 * k) ≠ 0)).mp this)
  have hlb := curve_height_lower_bound k hk x y hy_eq h2k_dvd_B h2k1_ndvd_B
  have hP02 : P 0 2 = (coeff (idx 0 2) : ℚ) :=
    combination_mats_nonpivot k coeff 0 2 (by decide) (by decide)
  have hP22 : P 2 2 = (coeff (idx 2 2) : ℚ) :=
    combination_mats_nonpivot k coeff 2 2 (by decide) (by decide)
  have hP22_ne : P 2 2 ≠ 0 := by
    rw [hP 2 2]; exact mul_ne_zero (mul_ne_zero hα hv2_ne) hv2_ne
  have hx_coeff : x = (coeff (idx 0 2) : ℚ) / (coeff (idx 2 2) : ℚ) := by
    rw [← hP02, ← hP22, hP 0 2, hP 2 2]; simp only [x]; field_simp [hα, hv2_ne]
  have hc22_ne : coeff (idx 2 2) ≠ 0 := fun h0 => by
    rw [h0] at hP22; simp at hP22; exact hP22_ne hP22
  have hcross_c : A * coeff (idx 2 2) = (B : ℤ) * coeff (idx 0 2) := by
    have hx_num : x = (A : ℚ) / (B : ℚ) := (Rat.num_div_den x).symm
    have hB_q : (B : ℚ) ≠ 0 := by exact_mod_cast hB_pos.ne'
    have hc22_q : (coeff (idx 2 2) : ℚ) ≠ 0 := by exact_mod_cast hc22_ne
    have h := hx_num.symm.trans hx_coeff
    field_simp [hB_q, hc22_q] at h
    exact_mod_cast h
  have hA_dvd_c02 : A.natAbs ∣ (coeff (idx 0 2)).natAbs := by
    have hmul : A.natAbs * (coeff (idx 2 2)).natAbs = B * (coeff (idx 0 2)).natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross_c
    exact hcop_AB.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_right _ _)
  have hc02_ne : coeff (idx 0 2) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hcross_c
    have hA_ne : A ≠ 0 := by
      intro hA0
      have hpos : 0 < 9 ^ (4 ^ (k - 1)) := by positivity
      have hle0 : 9 ^ (4 ^ (k - 1)) ≤ 0 := by
        have hx0 : x.num = 0 := hA0
        rw [hx0] at hlb
        rw [Int.natAbs_zero] at hlb
        exact hlb
      omega
    exact (mul_eq_zero.mp hcross_c).elim hA_ne hc22_ne
  exact le_trans hlb (Nat.le_of_dvd (Int.natAbs_pos.mpr hc02_ne) hA_dvd_c02)

private lemma exp_beats_poly (C d : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ C * (2 ^ (4 * k + 3)) ^ d < 9 ^ (4 ^ (k - 1)) := by
  have h4_ge : ∀ n : ℕ, n * n ≤ 4 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases n with _ | _ | n'
      · norm_num
      · norm_num
      · rw [pow_succ]; nlinarith
  let k := C + 4 * d + 10
  have hk1 : k - 1 = C + 4 * d + 9 := by omega
  refine ⟨k, by omega, ?_⟩
  have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
  have hpow_lt : C * (2 ^ (4 * k + 3)) ^ d < 2 ^ (C + (4 * k + 3) * d) := by
    rw [← pow_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hC_lt (by positivity)
  have hexp_le : C + (4 * k + 3) * d ≤ 4 ^ (k - 1) := by
    have h1 := h4_ge (k - 1)
    have h2 : C + (4 * k + 3) * d ≤ (k - 1) * (k - 1) := by
      rw [hk1]
      dsimp only [k]
      nlinarith
    exact le_trans h2 h1
  calc C * (2 ^ (4 * k + 3)) ^ d
      < 2 ^ (C + (4 * k + 3) * d) := hpow_lt
    _ ≤ 2 ^ (4 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) hexp_le
    _ ≤ 9 ^ (4 ^ (k - 1)) := Nat.pow_le_pow_left (by norm_num) _

end MO206492Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206492.main) := by
  intro hmain
  obtain ⟨C, d, _, hC⟩ := hmain 169 13 13
  obtain ⟨k, hk, hbig⟩ := MO206492Disproof.exp_beats_poly C d
  have hN : 1 ≤ 2 ^ (4 * k + 3) := Nat.one_le_pow _ 2 (by norm_num)
  have hex := MO206492Disproof.exists_rank_one_mats k hk
  obtain ⟨coeff, hrank, hbound⟩ :=
    hC (2 ^ (4 * k + 3)) hN (MO206492Disproof.mats k) (MO206492Disproof.mats_entry_bound k) hex
  have hlb := MO206492Disproof.rank_one_mats_lower_bound k hk coeff hrank
  have hub := hbound (MO206492Disproof.idx 0 2)
  omega
