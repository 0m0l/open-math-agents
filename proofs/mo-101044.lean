/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Toolbloxindex (upstream commit e1e49924bab71b1855a14b0787be78b4d07d6cf8).
Proof from @csjune (PR #207050, commit 51271509d46dfce94689c6b3583cd1a59403bdbb).
Source: https://github.com/csjune/open-math-agents/blob/51271509d46dfce94689c6b3583cd1a59403bdbb/proofs/mo-101044.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_101044

-- Problem: Computing the measure of the projection on the torus of a semialgebraic set
-- Upstream: statements/mo-101044.lean (declaration OMA.S_mo_101044.main)
-- Disproof via Hilbert's tenth problem (from Mathlib's Dioph.pow_dioph) and
-- a fixed-dimension two-sheet semialgebraic torus-projection reduction.

namespace OMA.P_mo_101044

open Dioph Fin2 Function Nat Sum MeasureTheory
open OMA.S_mo_101044


/-! ### Hoisted definitions -/

private def risingProd (t u : ℕ) : ℕ :=
  ∏ k ∈ Finset.range t, (1 + (k + 1) * u)

private def code7 (e : ℕ) : PolynomialCode :=
  [(1, [1]), (Int.negSucc (e + 2), [])]

private def code8 (k e : ℕ) : PolynomialCode :=
  [(Int.ofNat (3 * e + 6), []),
   (-3, [1]),
   (Int.negSucc (2 * e + 3), List.replicate (k + 1) 0 ++ [1]),
   (2, 1 :: (List.replicate k 0 ++ [1]))]

private def openSimplex (n : ℕ) (s : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i < s}

private def baseSet (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {w | w ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 ∧ w (Fin.last d) ≤ ∑ i : Fin d, w i.castSucc}

private def gapSet (d : ℕ) : Set (Fin (d + 1) → ℝ) :=
  {w | w ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 ∧ ∑ i : Fin d, w i.castSucc < w (Fin.last d)}

private def sysProp (k : ℕ) (F : MvPolynomial (Fin (k + 1)) ℤ) (D C e : ℕ)
    (v : Fin (k + 2) → ℝ) : Prop :=
  let t : ℝ := v (Fin.last (k + 1))
  let Fv : ℝ := MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i : Fin (k + 1) => v i.castSucc) F
  let Bv : ℝ := (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D
  v (0 : Fin (k + 1)).castSucc - ((e + 3 : ℕ) : ℝ) < 0 ∧
  (3 - 2 * t) * (((e + 2 : ℕ) : ℝ) - v (0 : Fin (k + 1)).castSucc) ≤ 0 ∧
  t * (4 * t - 1) * (t - 2) * (t - 3) ≤ 0 ∧
  t - 2 - ∑ i : Fin (k + 1), v i.castSucc ≤ 0 ∧
  4 * (C : ℝ) * t * (2 - t) * Bv - 1 ≤ 0 ∧
  16 * (2 - t) * Fv ^ 2 - 1 ≤ 0 ∧
  (∀ i : Fin (k + 1), (3 - 2 * t) * v i.castSucc * (1 - v i.castSucc) ≤ 0) ∧
  (∀ i : Fin (k + 1), (3 - 2 * t) * (2 - v i.castSucc) ≤ 0)

/-! ### Part 1: Undecidability of Diophantine sets from Mathlib's Dioph.pow_dioph -/

private lemma sum_digits_lt_pow {b : ℕ} :
    ∀ {m : ℕ} {c : ℕ → ℕ}, (∀ j < m, c j < b) →
      ∑ j ∈ Finset.range m, c j * b ^ j < b ^ m := by
  intro m
  induction m with
  | zero => intro _ _; simp
  | succ r ihr =>
    intro c hc
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range r, c j * b ^ j < b ^ r :=
      ihr (fun j hj => hc j (Nat.lt_succ_of_lt hj))
    have h2 : c r + 1 ≤ b := hc r (Nat.lt_succ_self r)
    calc
      ∑ j ∈ Finset.range r, c j * b ^ j + c r * b ^ r
          < b ^ r + c r * b ^ r := by omega
      _ = (c r + 1) * b ^ r := by ring
      _ ≤ b * b ^ r := Nat.mul_le_mul_right _ h2
      _ = b ^ (r + 1) := by ring

private lemma div_pow_mod_sum_digits {b : ℕ} (hb : 1 < b) :
    ∀ {m : ℕ} {c : ℕ → ℕ}, (∀ j < m, c j < b) →
      ∀ k : ℕ, (∑ j ∈ Finset.range m, c j * b ^ j) / b ^ k % b =
        if k < m then c k else 0 := by
  intro m
  induction m with
  | zero =>
    intro c _ k
    simp
  | succ m ih =>
    intro c hc k
    rw [Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range m, c j * b ^ j < b ^ m :=
      sum_digits_lt_pow (fun j hj => hc j (Nat.lt_succ_of_lt hj))
    by_cases hkm : k < m
    · have hk1 : k + 1 ≤ m := hkm
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow b hk1
      have hsplit : c m * b ^ m = (c m * q * b) * b ^ k := by
        rw [hq]; ring
      rw [hsplit, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < b)),
        Nat.add_mul_mod_self_right]
      have hres := ih (fun j hj => hc j (Nat.lt_succ_of_lt hj)) k
      simp only [hkm, ↓reduceIte] at hres
      simp [Nat.lt_succ_of_lt hkm, hres]
    · by_cases hkeq : k = m
      · subst hkeq
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < b)),
          Nat.div_eq_of_lt hlow, zero_add, Nat.mod_eq_of_lt (hc k (Nat.lt_succ_self k))]
        simp
      · have hgt : m + 1 ≤ k := by omega
        have hsum_lt : ∑ j ∈ Finset.range m, c j * b ^ j + c m * b ^ m < b ^ k := by
          have hcm : c m + 1 ≤ b := hc m (Nat.lt_succ_self m)
          have hlt1 : ∑ j ∈ Finset.range m, c j * b ^ j + c m * b ^ m < b ^ (m + 1) := by
            calc
              ∑ j ∈ Finset.range m, c j * b ^ j + c m * b ^ m
                  < b ^ m + c m * b ^ m := by omega
              _ = (c m + 1) * b ^ m := by ring
              _ ≤ b * b ^ m := Nat.mul_le_mul_right _ hcm
              _ = b ^ (m + 1) := by ring
          exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by omega) hgt)
        rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod]
        have hnot : ¬ k < m + 1 := by omega
        simp [hnot]

private lemma choose_eq_div_mod (n k : ℕ) :
    Nat.choose n k = (2 ^ (n + 1) + 1) ^ n / (2 ^ (n + 1)) ^ k % 2 ^ (n + 1) := by
  have hb : 1 < 2 ^ (n + 1) := by
    calc 1 < 2 := by omega
      _ = 2 ^ 1 := by ring
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hexp : (2 ^ (n + 1) + 1) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * (2 ^ (n + 1)) ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  rw [hexp]
  have hc : ∀ j < n + 1, n.choose j < 2 ^ (n + 1) := by
    intro j hj
    have hsum : ∑ i ∈ Finset.range (n + 1), n.choose i = 2 ^ n := Nat.sum_range_choose n
    have hle : n.choose j ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n)
    omega
  rw [div_pow_mod_sum_digits hb hc k]
  split_ifs with hk
  · rfl
  · exact Nat.choose_eq_zero_of_lt (by omega : n < k)

private lemma choose_dioph {α : Type} {f g : (α → ℕ) → ℕ} (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.choose (f v) (g v) := by
  have hb : DiophFn fun v => 2 ^ (f v + 1) :=
    pow_dioph (const_dioph 2) (add_dioph df (const_dioph 1))
  have h1 : DiophFn fun v =>
      ((2 ^ (f v + 1) + 1) ^ f v / (2 ^ (f v + 1)) ^ g v) % 2 ^ (f v + 1) :=
    mod_dioph (div_dioph (pow_dioph (add_dioph hb (const_dioph 1)) df) (pow_dioph hb dg)) hb
  exact Dioph.ext h1 fun v => by simp [choose_eq_div_mod]

private lemma pow_sub_le_mul (r n : ℕ) (hn : n ≤ r) :
    ∀ k : ℕ, r ^ k ≤ (r - n) ^ k + k * n * r ^ (k - 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, pow_one, pow_zero, one_mul, mul_one, Nat.sub_self]
      omega
    | succ k =>
      have h1 : (r - n) ^ (k + 1) ≤ r ^ (k + 1) := Nat.pow_le_pow_left (Nat.sub_le r n) _
      have hmul : r * (r - n) ^ (k + 1) = (r - n) ^ (k + 2) + n * (r - n) ^ (k + 1) := by
        calc
          r * (r - n) ^ (k + 1) = ((r - n) + n) * (r - n) ^ (k + 1) := by rw [Nat.sub_add_cancel hn]
          _ = (r - n) ^ (k + 2) + n * (r - n) ^ (k + 1) := by ring
      calc
        r ^ (k + 2) = r * r ^ (k + 1) := by ring
        _ ≤ r * ((r - n) ^ (k + 1) + (k + 1) * n * r ^ k) := Nat.mul_le_mul_left r ih
        _ = r * (r - n) ^ (k + 1) + (k + 1) * n * (r * r ^ k) := by ring
        _ = (r - n) ^ (k + 2) + n * (r - n) ^ (k + 1) + (k + 1) * n * r ^ (k + 1) := by
          rw [hmul]; ring
        _ ≤ (r - n) ^ (k + 2) + n * r ^ (k + 1) + (k + 1) * n * r ^ (k + 1) := by gcongr
        _ = (r - n) ^ (k + 2) + (k + 2) * n * r ^ (k + 1) := by ring

private lemma two_pow_mul_factorial_le : ∀ n : ℕ, 2 ^ n * n.factorial ≤ (2 * n + 2) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (2 * n + 2) ^ n ≤ (2 * (n + 1) + 2) ^ n :=
      Nat.pow_le_pow_left (by omega) n
    calc
      2 ^ (n + 1) * (n + 1).factorial = (2 * (n + 1)) * (2 ^ n * n.factorial) := by
        rw [Nat.factorial_succ]; ring
      _ ≤ (2 * (n + 1) + 2) * (2 * n + 2) ^ n := Nat.mul_le_mul (by omega) ih
      _ ≤ (2 * (n + 1) + 2) * (2 * (n + 1) + 2) ^ n := Nat.mul_le_mul_left _ hstep
      _ = (2 * (n + 1) + 2) ^ (n + 1) := by ring

private lemma factorial_eq_div (n : ℕ) :
    n.factorial = ((2 * n + 2) ^ (n + 2)) ^ n / ((2 * n + 2) ^ (n + 2)).choose n := by
  set r := (2 * n + 2) ^ (n + 2)
  have hr_ge : 2 * n ≤ r := by
    calc 2 * n ≤ 2 * n + 2 := by omega
      _ = (2 * n + 2) ^ 1 := by ring
      _ ≤ (2 * n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdesc_eq : n.factorial * r.choose n = r.descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hch_pos : 0 < r.choose n := Nat.choose_pos (by omega)
  symm
  rw [Nat.div_eq_iff hch_pos]
  constructor
  · have hdesc_le : r.descFactorial n ≤ r ^ n := by
      rw [Nat.descFactorial_eq_prod_range]
      calc ∏ i ∈ Finset.range n, (r - i) ≤ ∏ _i ∈ Finset.range n, r :=
            Finset.prod_le_prod' (fun i _ => Nat.sub_le r i)
        _ = r ^ n := by simp
    omega
  · cases n with
    | zero => simp [r]
    | succ n =>
      set m := n + 1
      have hdesc_ge : (r - m) ^ m ≤ r.descFactorial m := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (r - m) ^ m = ∏ _i ∈ Finset.range m, (r - m) := by simp
          _ ≤ ∏ i ∈ Finset.range m, (r - i) :=
            Finset.prod_le_prod' (fun i hi => Nat.sub_le_sub_left (le_of_lt (Finset.mem_range.mp hi)) r)
      have hpow_sub : r ^ m ≤ (r - m) ^ m + m * m * r ^ n := by
        simpa [m] using pow_sub_le_mul r m (by omega) m
      have h2rm : r ≤ 2 * (r - m) := by omega
      have h2pow : r ^ m ≤ 2 ^ m * (r - m) ^ m := by
        calc r ^ m ≤ (2 * (r - m)) ^ m := Nat.pow_le_pow_left h2rm m
          _ = 2 ^ m * (r - m) ^ m := mul_pow 2 (r - m) m
      have hstrict : m.factorial * 2 ^ m * (m * m) < r := by
        have h1 : 2 ^ m * m.factorial ≤ (2 * m + 2) ^ m := two_pow_mul_factorial_le m
        have h2 : m * m < (2 * m + 2) ^ 2 := by nlinarith
        calc
          m.factorial * 2 ^ m * (m * m) = (2 ^ m * m.factorial) * (m * m) := by ring
          _ < (2 * m + 2) ^ m * (2 * m + 2) ^ 2 :=
            Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
          _ = (2 * m + 2) ^ (m + 2) := by ring
      have hmul_lt : m.factorial * (m * m * r ^ n) < (r - m) ^ m := by
        have h0 : 0 < r ^ n := Nat.pow_pos (by positivity)
        have hstep : 2 ^ m * (m.factorial * (m * m * r ^ n)) < 2 ^ m * (r - m) ^ m := by
          calc
            2 ^ m * (m.factorial * (m * m * r ^ n))
                = (m.factorial * 2 ^ m * (m * m)) * r ^ n := by ring
            _ < r * r ^ n := Nat.mul_lt_mul_of_pos_right hstrict h0
            _ = r ^ m := by simp [m, pow_succ, mul_comm]
            _ ≤ 2 ^ m * (r - m) ^ m := h2pow
        exact Nat.lt_of_mul_lt_mul_left hstep
      have hkey : m.factorial * r ^ m < (m.factorial + 1) * r.descFactorial m := by
        calc
          m.factorial * r ^ m
              ≤ m.factorial * ((r - m) ^ m + m * m * r ^ n) := Nat.mul_le_mul_left _ hpow_sub
          _ = m.factorial * (r - m) ^ m + m.factorial * (m * m * r ^ n) := by ring
          _ < m.factorial * (r - m) ^ m + (r - m) ^ m := by omega
          _ = (m.factorial + 1) * (r - m) ^ m := by ring
          _ ≤ (m.factorial + 1) * r.descFactorial m := Nat.mul_le_mul_left _ hdesc_ge
      have hkey2 : m.factorial * r ^ m < m.factorial * ((m.factorial + 1) * r.choose m) := by
        calc
          m.factorial * r ^ m < (m.factorial + 1) * r.descFactorial m := hkey
          _ = (m.factorial + 1) * (m.factorial * r.choose m) := by rw [hdesc_eq]
          _ = m.factorial * ((m.factorial + 1) * r.choose m) := by ring
      have hres : r ^ m < m.factorial * r.choose m + r.choose m := by
        have := Nat.lt_of_mul_lt_mul_left hkey2
        simpa [add_mul, one_mul] using this
      omega

private lemma factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (df : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have hr : DiophFn fun v => (2 * f v + 2) ^ (f v + 2) :=
    pow_dioph (add_dioph (mul_dioph (const_dioph 2) df) (const_dioph 2))
      (add_dioph df (const_dioph 2))
  have h1 : DiophFn fun v =>
      ((2 * f v + 2) ^ (f v + 2)) ^ f v / ((2 * f v + 2) ^ (f v + 2)).choose (f v) :=
    div_dioph (pow_dioph hr df) (choose_dioph hr df)
  exact Dioph.ext h1 fun v => by simp [factorial_eq_div]

private lemma descFactorial_add_eq_prod (w t : ℕ) :
    (w + t).descFactorial t = ∏ k ∈ Finset.range t, (w + k + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih]
    have h1 : (w + (t + 1)).descFactorial (t + 1) = (w + t + 1) * (w + t).descFactorial t := by
      simpa [Nat.add_assoc] using Nat.succ_descFactorial_succ (w + t) t
    rw [h1, mul_comm]

private lemma modEq_finset_prod {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) :
    (∏ i ∈ s, f i) ≡ (∏ i ∈ s, g i) [MOD M] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma coprime_one_add_mul (u c : ℕ) : Nat.Coprime u (1 + u * c) := by
  rw [Nat.coprime_iff_gcd_eq_one, add_comm, Nat.gcd_mul_left_add_right]
  exact Nat.gcd_one_right u

private lemma risingProd_iff (t u r : ℕ) :
    risingProd t u = r ↔
      (u = 0 ∧ r = 1) ∨
      (0 < u ∧ ∃ w : ℕ,
        u * w ≡ 1 [MOD 1 + u * (1 + t * u) ^ t] ∧
        r = (u ^ t * t.factorial * (w + t).choose t) % (1 + u * (1 + t * u) ^ t)) := by
  by_cases hu : u = 0
  · subst hu
    simp [risingProd, eq_comm]
  · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu
    set M := 1 + u * (1 + t * u) ^ t
    have hcop : Nat.Coprime u M := coprime_one_add_mul u ((1 + t * u) ^ t)
    have hrp_lt : risingProd t u < M := by
      have hle : risingProd t u ≤ (1 + t * u) ^ t := by
        unfold risingProd
        calc
          ∏ k ∈ Finset.range t, (1 + (k + 1) * u)
              ≤ ∏ _k ∈ Finset.range t, (1 + t * u) :=
            Finset.prod_le_prod' fun k hk => by
              have hkt : k + 1 ≤ t := Finset.mem_range.mp hk
              have := Nat.mul_le_mul_right u hkt
              omega
          _ = (1 + t * u) ^ t := by simp
      have hpos : 0 < (1 + t * u) ^ t := Nat.pow_pos (by omega)
      have hmul : (1 + t * u) ^ t ≤ u * (1 + t * u) ^ t := Nat.le_mul_of_pos_left _ hu_pos
      omega
    have hmod_eq : ∀ w : ℕ, u * w ≡ 1 [MOD M] →
        (u ^ t * t.factorial * (w + t).choose t) % M = risingProd t u := by
      intro w hw
      have hprod : u ^ t * t.factorial * (w + t).choose t =
          ∏ k ∈ Finset.range t, (u * w + (k + 1) * u) := by
        rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_add_eq_prod]
        have hu_pow : u ^ t = ∏ _k ∈ Finset.range t, u := by simp
        rw [hu_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => by ring
      rw [hprod]
      have hcong : (∏ k ∈ Finset.range t, (u * w + (k + 1) * u)) ≡ risingProd t u [MOD M] := by
        unfold risingProd
        exact modEq_finset_prod (Finset.range t) fun k _ => hw.add_right ((k + 1) * u)
      calc
        (∏ k ∈ Finset.range t, (u * w + (k + 1) * u)) % M = risingProd t u % M := hcong
        _ = risingProd t u := Nat.mod_eq_of_lt hrp_lt
    constructor
    · intro h
      right
      refine ⟨hu_pos, ?_⟩
      have hM_pos : 0 < M := by omega
      have : NeZero M := ⟨hM_pos.ne'⟩
      let w : ℕ := ((u : ZMod M)⁻¹).val
      have hwz : ((u * w : ℕ) : ZMod M) = (1 : ZMod M) := by
        push_cast [w]
        rw [ZMod.natCast_zmod_val]
        exact ZMod.coe_mul_inv_eq_one u hcop
      have hw : u * w ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff (u * w) 1 M).mp (by simpa using hwz)
      exact ⟨w, hw, by rw [hmod_eq w hw, h]⟩
    · rintro (⟨h0, _⟩ | ⟨_, w, hw, hr⟩)
      · exact absurd h0 hu
      · rw [hr, hmod_eq w hw]

private lemma risingProd_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => risingProd (f v) (g v) := by
  have df' : DiophFn fun v : Option α → ℕ => f (v ∘ some) := reindex_diophFn some df
  have dg' : DiophFn fun v : Option α → ℕ => g (v ∘ some) := reindex_diophFn some dg
  have dnone : DiophFn fun v : Option α → ℕ => v none := proj_dioph none
  have df'' : DiophFn fun v : Option (Option α) → ℕ => f ((v ∘ some) ∘ some) :=
    reindex_diophFn some df'
  have dg'' : DiophFn fun v : Option (Option α) → ℕ => g ((v ∘ some) ∘ some) :=
    reindex_diophFn some dg'
  have dr'' : DiophFn fun v : Option (Option α) → ℕ => (v ∘ some) none :=
    reindex_diophFn some dnone
  have dw : DiophFn fun v : Option (Option α) → ℕ => v none := proj_dioph none
  have dM : DiophFn fun v : Option (Option α) → ℕ =>
      1 + g ((v ∘ some) ∘ some) * (1 + f ((v ∘ some) ∘ some) * g ((v ∘ some) ∘ some)) ^ f ((v ∘ some) ∘ some) :=
    add_dioph (const_dioph 1)
      (mul_dioph dg'' (pow_dioph (add_dioph (const_dioph 1) (mul_dioph df'' dg'')) df''))
  have d1 : Dioph {v : Option (Option α) → ℕ |
      g ((v ∘ some) ∘ some) * v none ≡ 1 [MOD
        1 + g ((v ∘ some) ∘ some) * (1 + f ((v ∘ some) ∘ some) * g ((v ∘ some) ∘ some)) ^ f ((v ∘ some) ∘ some)]} :=
    modEq_dioph (mul_dioph dg'' dw) (const_dioph 1) dM
  have d2 : Dioph {v : Option (Option α) → ℕ |
      (v ∘ some) none =
        (g ((v ∘ some) ∘ some) ^ f ((v ∘ some) ∘ some) * (f ((v ∘ some) ∘ some)).factorial *
          (v none + f ((v ∘ some) ∘ some)).choose (f ((v ∘ some) ∘ some))) %
          (1 + g ((v ∘ some) ∘ some) * (1 + f ((v ∘ some) ∘ some) * g ((v ∘ some) ∘ some)) ^ f ((v ∘ some) ∘ some))} :=
    eq_dioph dr'' (mod_dioph
      (mul_dioph (mul_dioph (pow_dioph dg'' df'') (factorial_dioph df''))
        (choose_dioph (add_dioph dw df'') df'')) dM)
  have dbody : Dioph {v : Option α → ℕ | ∃ w : ℕ, Option.elim' w v ∈
      ({u | g ((u ∘ some) ∘ some) * u none ≡ 1 [MOD
        1 + g ((u ∘ some) ∘ some) * (1 + f ((u ∘ some) ∘ some) * g ((u ∘ some) ∘ some)) ^ f ((u ∘ some) ∘ some)]} ∩
      {u | (u ∘ some) none =
        (g ((u ∘ some) ∘ some) ^ f ((u ∘ some) ∘ some) * (f ((u ∘ some) ∘ some)).factorial *
          (u none + f ((u ∘ some) ∘ some)).choose (f ((u ∘ some) ∘ some))) %
          (1 + g ((u ∘ some) ∘ some) * (1 + f ((u ∘ some) ∘ some) * g ((u ∘ some) ∘ some)) ^ f ((u ∘ some) ∘ some))})} :=
    ex1_dioph (Dioph.inter d1 d2)
  have h1 := Dioph.union
    (Dioph.inter (eq_dioph dg' (const_dioph 0)) (eq_dioph dnone (const_dioph 1)))
    (Dioph.inter (lt_dioph (const_dioph 0) dg') dbody)
  refine Dioph.ext h1 fun v => ?_
  have helim : ∀ w : ℕ, (Option.elim' w v) ∘ some = v := fun _ => rfl
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Function.const_apply, helim,
    Option.elim'_none]
  exact (risingProd_iff (f (v ∘ some)) (g (v ∘ some)) (v none)).symm

private lemma pairwise_coprime_one_add_mul {t u : ℕ}
    (hu : ∀ d : ℕ, 1 ≤ d → d ≤ t → d ∣ u) :
    ∀ i < t, ∀ j < t, i ≠ j → Nat.Coprime (1 + (i + 1) * u) (1 + (j + 1) * u) := by
  have hlt_case : ∀ i j : ℕ, i < j → j < t → Nat.Coprime (1 + (i + 1) * u) (1 + (j + 1) * u) := by
    intro i j hij hj
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpi : p ∣ 1 + (i + 1) * u := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpj : p ∣ 1 + (j + 1) * u := hpdvd.trans (Nat.gcd_dvd_right _ _)
    have hdiff : (1 + (j + 1) * u) - (1 + (i + 1) * u) = (j - i) * u := by
      have h1 : (i + 1) * u ≤ (j + 1) * u := Nat.mul_le_mul_right u (by omega)
      have h2 : (j - i) * u + (i + 1) * u = (j + 1) * u := by
        rw [← add_mul]; congr 1; omega
      omega
    have hpd : p ∣ (j - i) * u := by
      rw [← hdiff]; exact Nat.dvd_sub hpj hpi
    have hpu : p ∣ u := by
      rcases hp.dvd_mul.mp hpd with h1 | h2
      · exact h1.trans (hu (j - i) (by omega) (by omega))
      · exact h2
    have hp1 : p ∣ 1 := by
      have := Nat.dvd_sub hpi (hpu.mul_left (i + 1))
      simpa using this
    exact hp.not_dvd_one hp1
  intro i hi j hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact hlt_case i j h hj
  · exact (hlt_case j i h hi).symm

private lemma exists_modEq_range {t : ℕ} {m a : ℕ → ℕ}
    (hcop : ∀ i < t, ∀ j < t, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ X : ℕ, ∀ k < t, X ≡ a k [MOD m k] := by
  induction t with
  | zero => exact ⟨0, fun k hk => by omega⟩
  | succ t ih =>
    obtain ⟨X₀, hX₀⟩ := ih (fun i hi j hj hij =>
      hcop i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
    set P := ∏ k ∈ Finset.range t, m k
    have hPcop : Nat.Coprime P (m t) := by
      refine Nat.Coprime.prod_left fun k hk => ?_
      have hkt : k < t := Finset.mem_range.mp hk
      exact hcop k (Nat.lt_succ_of_lt hkt) t (Nat.lt_succ_self t) (by omega)
    let cr := Nat.chineseRemainder hPcop X₀ (a t)
    refine ⟨cr.1, fun k hk => ?_⟩
    by_cases hkt : k < t
    · have hdvd : m k ∣ P := Finset.dvd_prod_of_mem m (Finset.mem_range.mpr hkt)
      exact (cr.2.1.of_dvd hdvd).trans (hX₀ k hkt)
    · have hkeq : k = t := by omega
      subst hkeq
      exact cr.2.2

private lemma prod_dvd_of_pairwise_coprime {t N : ℕ} {m : ℕ → ℕ}
    (hcop : ∀ i < t, ∀ j < t, i ≠ j → Nat.Coprime (m i) (m j))
    (hdvd : ∀ k < t, m k ∣ N) :
    (∏ k ∈ Finset.range t, m k) ∣ N := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ]
    have h1 : (∏ k ∈ Finset.range t, m k) ∣ N :=
      ih (fun i hi j hj hij => hcop i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
        (fun k hk => hdvd k (Nat.lt_succ_of_lt hk))
    have h2 : m t ∣ N := hdvd t (Nat.lt_succ_self t)
    have hPcop : Nat.Coprime (∏ k ∈ Finset.range t, m k) (m t) :=
      Nat.Coprime.prod_left fun k hk =>
        hcop k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)) t (Nat.lt_succ_self t)
          (by have := Finset.mem_range.mp hk; omega)
    exact hPcop.mul_dvd_of_dvd_of_dvd h1 h2

private lemma isPoly_depends_on_finset {α β : Type} :
    ∀ {f : (α ⊕ β → ℕ) → ℤ}, IsPoly f →
      ∃ s : Finset β, ∀ v (t₁ t₂ : β → ℕ), (∀ b ∈ s, t₁ b = t₂ b) → f (Sum.elim v t₁) = f (Sum.elim v t₂) := by
  classical
  intro f hf
  induction hf with
  | proj i =>
    cases i with
    | inl a => exact ⟨∅, fun _ _ _ _ => rfl⟩
    | inr b => exact ⟨{b}, fun _ _ _ h => by simp [h b (Finset.mem_singleton_self b)]⟩
  | const n => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨s₁ ∪ s₂, fun v t₁ t₂ h => by
      dsimp only
      rw [h₁ v t₁ t₂ (fun b hb => h b (Finset.mem_union_left _ hb)),
          h₂ v t₁ t₂ (fun b hb => h b (Finset.mem_union_right _ hb))]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨s₁, h₁⟩ := ih₁
    obtain ⟨s₂, h₂⟩ := ih₂
    exact ⟨s₁ ∪ s₂, fun v t₁ t₂ h => by
      dsimp only
      rw [h₁ v t₁ t₂ (fun b hb => h b (Finset.mem_union_left _ hb)),
          h₂ v t₁ t₂ (fun b hb => h b (Finset.mem_union_right _ hb))]⟩

private lemma poly_exists_fin_dummies {α β : Type} (p : Poly (α ⊕ β)) :
    ∃ (m : ℕ) (q : Poly (α ⊕ Fin m)),
      ∀ v : α → ℕ, (∃ t : β → ℕ, p (Sum.elim v t) = 0) ↔ (∃ x : Fin m → ℕ, q (Sum.elim v x) = 0) := by
  classical
  obtain ⟨s, hs⟩ := isPoly_depends_on_finset p.2
  let e : s ≃ Fin s.card := s.equivFin
  let fidx : α ⊕ β → α ⊕ Fin (s.card + 1) :=
    Sum.elim Sum.inl fun b =>
      if h : b ∈ s then Sum.inr (e ⟨b, h⟩).castSucc else Sum.inr (Fin.last s.card)
  refine ⟨s.card + 1, p.map fidx, fun v => ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    let x : Fin (s.card + 1) → ℕ := fun i =>
      if h : i.val < s.card then t (e.symm ⟨i.val, h⟩).1 else 0
    refine ⟨x, ?_⟩
    have heq : p.map fidx (Sum.elim v x) = p (Sum.elim v (fun b => (Sum.elim v x) (fidx (inr b)))) := by
      rw [Poly.map_apply]
      congr 1
      funext u
      cases u <;> rfl
    rw [heq, ← ht]
    apply hs v
    intro b hb
    simp only [fidx, x, Sum.elim_inr, dif_pos hb, Fin.val_castSucc, Fin.is_lt, dif_pos]
    have hidx : (⟨(e ⟨b, hb⟩).val, (e ⟨b, hb⟩).is_lt⟩ : Fin s.card) = e ⟨b, hb⟩ := rfl
    rw [hidx, Equiv.symm_apply_apply]
  · rintro ⟨x, hx⟩
    refine ⟨fun b => (Sum.elim v x) (fidx (inr b)), ?_⟩
    rw [Poly.map_apply] at hx
    convert hx using 2
    funext u
    cases u <;> rfl

private lemma poly_zmod_congr {γ : Type} (p : Poly γ) {M : ℕ}
    {x y : γ → ℕ} (h : ∀ i, (x i : ZMod M) = (y i : ZMod M)) :
    (p x : ZMod M) = (p y : ZMod M) := by
  induction p using Poly.induction with
  | H1 i => simpa [Poly.proj_apply] using h i
  | H2 n => simp [Poly.const_apply]
  | H3 _ _ ih₁ ih₂ => simp [Poly.sub_apply, ih₁, ih₂]
  | H4 _ _ ih₁ ih₂ => simp [Poly.mul_apply, ih₁, ih₂]

private lemma poly_exists_bound {α : Type} {m : ℕ} (q : Poly ((α ⊕ Fin 1) ⊕ Fin m)) :
    ∃ Q : (α ⊕ Fin 2 → ℕ) → ℕ, DiophFn Q ∧
      ∀ (v : α → ℕ) (t y k : ℕ) (x : Fin m → ℕ),
        k ≤ t → (∀ i, x i ≤ y) →
        (q (Sum.elim (Sum.elim v fun _ => k) x)).natAbs ≤ Q (Sum.elim v ![t, y]) := by
  induction q using Poly.induction with
  | H1 idx =>
    rcases idx with (a | j) | i
    · exact ⟨fun w => w (inl a), proj_dioph (inl a), fun v t y k x _ _ => by simp [Poly.proj_apply]⟩
    · exact ⟨fun w => w (inr 0), proj_dioph (inr 0), fun v t y k x hkt _ => by simpa [Poly.proj_apply] using hkt⟩
    · exact ⟨fun w => w (inr 1), proj_dioph (inr 1), fun v t y k x _ hxy => by simpa [Poly.proj_apply] using hxy i⟩
  | H2 c =>
    exact ⟨fun _ => c.natAbs, const_dioph c.natAbs, fun _ _ _ _ _ _ _ => by simp [Poly.const_apply]⟩
  | H3 f g ihf ihg =>
    obtain ⟨Qf, dQf, hQf⟩ := ihf
    obtain ⟨Qg, dQg, hQg⟩ := ihg
    refine ⟨fun w => Qf w + Qg w, add_dioph dQf dQg, fun v t y k x hkt hxy => ?_⟩
    rw [Poly.sub_apply]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hQf v t y k x hkt hxy) (hQg v t y k x hkt hxy))
  | H4 f g ihf ihg =>
    obtain ⟨Qf, dQf, hQf⟩ := ihf
    obtain ⟨Qg, dQg, hQg⟩ := ihg
    refine ⟨fun w => Qf w * Qg w, mul_dioph dQf dQg, fun v t y k x hkt hxy => ?_⟩
    rw [Poly.mul_apply, Int.natAbs_mul]
    exact Nat.mul_le_mul (hQf v t y k x hkt hxy) (hQg v t y k x hkt hxy)

private lemma int_prod_sub_eq_factorial_mul_choose (X y : ℕ) :
    ∏ j ∈ Finset.range (y + 1), ((X : ℤ) - (j : ℤ)) =
      (((y + 1).factorial * X.choose (y + 1) : ℕ) : ℤ) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  by_cases h : y < X
  · push_cast
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjx : j ≤ X := by have := Finset.mem_range.mp hj; omega
    omega
  · have hmem : X ∈ Finset.range (y + 1) := Finset.mem_range.mpr (by omega)
    have hL : ∏ j ∈ Finset.range (y + 1), ((X : ℤ) - (j : ℤ)) = 0 :=
      Finset.prod_eq_zero hmem (sub_self _)
    have hR : ∏ j ∈ Finset.range (y + 1), (X - j) = 0 :=
      Finset.prod_eq_zero hmem (Nat.sub_self X)
    rw [hL, hR]
    simp

private lemma dioph_forall_lt {α : Type} {S : Set (α ⊕ Fin 1 → ℕ)} (hS : Dioph S)
    {t : (α → ℕ) → ℕ} (ht : DiophFn t) :
    Dioph {v : α → ℕ | ∀ k < t v, (Sum.elim v fun _ => k) ∈ S} := by
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨m, q, hq⟩ := poly_exists_fin_dummies p
  obtain ⟨Q, dQ, hQ⟩ := poly_exists_bound q
  have hS_iff : ∀ (v : α → ℕ) (k : ℕ), (Sum.elim v fun _ => k) ∈ S ↔ ∃ x : Fin m → ℕ, q (Sum.elim (Sum.elim v fun _ => k) x) = 0 :=
    fun v k => (hp _).trans (hq _)
  have hchar : ∀ v : α → ℕ,
      (∀ k < t v, (Sum.elim v fun _ => k) ∈ S) ↔
        t v = 0 ∨
        ∃ (w : Fin 4 → ℕ) (X : Fin m → ℕ),
          w 1 = (t v + w 0 + Q (Sum.elim v ![t v, w 0]) + 1).factorial ∧
          w 2 = risingProd (t v) (w 1) ∧
          w 2 ∣ w 1 * (w 3 + 1) + 1 ∧
          (∀ i : Fin m, w 2 ∣ (w 0 + 1).factorial * (X i).choose (w 0 + 1)) ∧
          w 2 ∣ (q (Sum.elim (Sum.elim v fun _ => w 3) X)).natAbs := by
    intro v
    constructor
    · intro hall
      by_cases ht0 : t v = 0
      · exact Or.inl ht0
      · right
        have hex : ∀ k : ℕ, ∃ x : Fin m → ℕ, k < t v → q (Sum.elim (Sum.elim v fun _ => k) x) = 0 := by
          intro k
          by_cases hk : k < t v
          · obtain ⟨x, hx⟩ := (hS_iff v k).mp (hall k hk)
            exact ⟨x, fun _ => hx⟩
          · exact ⟨fun _ => 0, fun h => absurd h hk⟩
        choose xs hxs using hex
        let y : ℕ := (Finset.range (t v)).sup fun k => Finset.univ.sup fun i : Fin m => xs k i
        have hxs_le : ∀ k < t v, ∀ i : Fin m, xs k i ≤ y := fun k hk i =>
          le_trans (Finset.le_sup (f := fun i => xs k i) (Finset.mem_univ i))
            (Finset.le_sup (f := fun k => Finset.univ.sup fun i => xs k i) (Finset.mem_range.mpr hk))
        let B : ℕ := t v + y + Q (Sum.elim v ![t v, y]) + 1
        let u : ℕ := B.factorial
        let R : ℕ := risingProd (t v) u
        have hu_dvd : ∀ d : ℕ, 1 ≤ d → d ≤ t v → d ∣ u := fun d hd1 hdt =>
          Nat.dvd_factorial hd1 (by omega)
        have hcop : ∀ i < t v, ∀ j < t v, i ≠ j →
            Nat.Coprime (1 + (i + 1) * u) (1 + (j + 1) * u) :=
          pairwise_coprime_one_add_mul hu_dvd
        obtain ⟨K, hK⟩ := exists_modEq_range (m := fun k => 1 + (k + 1) * u) (a := id) hcop
        have hXex : ∀ i : Fin m, ∃ Xi : ℕ, ∀ k < t v, Xi ≡ xs k i [MOD 1 + (k + 1) * u] :=
          fun i => exists_modEq_range (m := fun k => 1 + (k + 1) * u) (a := fun k => xs k i) hcop
        choose X hX using hXex
        refine ⟨![y, u, R, K], X, rfl, rfl, ?_, ?_, ?_⟩
        · refine prod_dvd_of_pairwise_coprime hcop fun k hk => ?_
          have h1 : u * (K + 1) + 1 ≡ u * (k + 1) + 1 [MOD 1 + (k + 1) * u] :=
            ((hK k hk).add_right 1).mul_left u |>.add_right 1
          have h2 : u * (k + 1) + 1 = 1 + (k + 1) * u := by ring
          rw [h2] at h1
          exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1)
        · intro i
          refine prod_dvd_of_pairwise_coprime hcop fun k hk => ?_
          set mk := 1 + (k + 1) * u
          have hcong : ((X i : ZMod mk)) = ((xs k i : ZMod mk)) :=
            (ZMod.natCast_eq_natCast_iff _ _ mk).mpr (hX i k hk)
          have hz : (((y + 1).factorial * (X i).choose (y + 1) : ℕ) : ZMod mk) = 0 := by
            have hcast : (((y + 1).factorial * (X i).choose (y + 1) : ℕ) : ZMod mk) =
                ∏ j ∈ Finset.range (y + 1), ((X i : ZMod mk) - (j : ZMod mk)) := by
              have hi := congrArg (Int.cast : ℤ → ZMod mk) (int_prod_sub_eq_factorial_mul_choose (X i) y)
              simpa using hi.symm
            rw [hcast, hcong]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le (hxs_le k hk i))) (sub_self _)
          exact (ZMod.natCast_eq_zero_iff _ mk).mp hz
        · refine prod_dvd_of_pairwise_coprime hcop fun k hk => ?_
          set mk := 1 + (k + 1) * u
          have hz : ((q (Sum.elim (Sum.elim v fun _ => K) X) : ℤ) : ZMod mk) = 0 := by
            have h1 := poly_zmod_congr q (M := mk)
              (x := Sum.elim (Sum.elim v fun _ => K) X) (y := Sum.elim (Sum.elim v fun _ => k) (xs k)) (by
                rintro ((a | j) | i)
                · rfl
                · exact (ZMod.natCast_eq_natCast_iff K k mk).mpr (hK k hk)
                · exact (ZMod.natCast_eq_natCast_iff (X i) (xs k i) mk).mpr (hX i k hk))
            rw [h1, hxs k hk]
            simp
          have hd : (mk : ℤ) ∣ q (Sum.elim (Sum.elim v fun _ => K) X) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ mk).mp hz
          exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    · rintro (ht0 | ⟨w, X, hu, hR, hK, hX, hqR⟩)
      · intro k hk; omega
      · intro k hk
        set y := w 0
        set u := w 1
        set R := w 2
        set K := w 3
        set B := t v + y + Q (Sum.elim v ![t v, y]) + 1
        set mk := 1 + (k + 1) * u
        have hu_pos : 0 < u := by rw [hu]; exact Nat.factorial_pos B
        have hmk_ge : 2 ≤ mk := by
          have : 1 ≤ (k + 1) * u := Nat.mul_pos (Nat.succ_pos k) hu_pos
          omega
        obtain ⟨p, hp, hpmk⟩ := Nat.exists_prime_and_dvd (by omega : mk ≠ 1)
        have : Fact p.Prime := ⟨hp⟩
        have hmk_dvd_R : mk ∣ R := by
          rw [hR]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
        have hpR : p ∣ R := hpmk.trans hmk_dvd_R
        have hp_not_dvd_u : ¬ p ∣ u := by
          intro hpu
          have hp1 : p ∣ 1 := by
            have := Nat.dvd_sub hpmk (hpu.mul_left (k + 1))
            simpa [mk] using this
          exact hp.not_dvd_one hp1
        have hp_gt_B : B < p := by
          by_contra hle
          have hle' : p ≤ B := Nat.le_of_not_lt hle
          exact hp_not_dvd_u (by rw [hu]; exact Nat.dvd_factorial hp.pos hle')
        have hKp : (K : ZMod p) = (k : ZMod p) := by
          have hu_ne : (u : ZMod p) ≠ 0 := by
            intro h0
            exact hp_not_dvd_u ((ZMod.natCast_eq_zero_iff u p).mp h0)
          have h1 : ((u * (K + 1) + 1 : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr (hpR.trans hK)
          have h2 : ((1 + (k + 1) * u : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr hpmk
          push_cast at h1 h2
          have h3 : (u : ZMod p) * ((K : ZMod p) - (k : ZMod p)) = 0 := by linear_combination h1 - h2
          have h4 : (K : ZMod p) - (k : ZMod p) = 0 := (mul_eq_zero.mp h3).resolve_left hu_ne
          exact sub_eq_zero.mp h4
        have hXp : ∀ i : Fin m, ∃ j ≤ y, (X i : ZMod p) = (j : ZMod p) := by
          intro i
          have hd := hpR.trans (hX i)
          have hz : (((y + 1).factorial * (X i).choose (y + 1) : ℕ) : ZMod p) = 0 :=
            (ZMod.natCast_eq_zero_iff _ p).mpr hd
          have hprod : ∏ j ∈ Finset.range (y + 1), ((X i : ZMod p) - (j : ZMod p)) = 0 := by
            have hi := congrArg (Int.cast : ℤ → ZMod p) (int_prod_sub_eq_factorial_mul_choose (X i) y)
            rw [Nat.cast_mul] at hz
            simpa [hz] using hi
          obtain ⟨j, hj, hjeq⟩ := Finset.prod_eq_zero_iff.mp hprod
          exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), sub_eq_zero.mp hjeq⟩
        choose x hx_le hx_mod using hXp
        rw [hS_iff]
        refine ⟨x, ?_⟩
        have hqp : (q (Sum.elim (Sum.elim v fun _ => K) X) : ZMod p) = 0 := by
          have hd : p ∣ (q (Sum.elim (Sum.elim v fun _ => K) X)).natAbs := hpR.trans hqR
          have hdz : (p : ℤ) ∣ q (Sum.elim (Sum.elim v fun _ => K) X) :=
            Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdz
        have hcong := poly_zmod_congr q (M := p)
          (x := Sum.elim (Sum.elim v fun _ => K) X) (y := Sum.elim (Sum.elim v fun _ => k) x) (by
            rintro ((a | j) | i)
            · rfl
            · exact hKp
            · exact hx_mod i)
        have hqp' : (q (Sum.elim (Sum.elim v fun _ => k) x) : ZMod p) = 0 := hcong.symm.trans hqp
        have hd_nat : p ∣ (q (Sum.elim (Sum.elim v fun _ => k) x)).natAbs :=
          Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hqp'))
        have hlt_p : (q (Sum.elim (Sum.elim v fun _ => k) x)).natAbs < p := by
          have hleQ := hQ v (t v) y k x (le_of_lt hk) hx_le
          omega
        exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hd_nat hlt_p)
  let dt : ((α ⊕ Fin 4) ⊕ Fin m → ℕ) → ℕ := fun z => t (z ∘ inl ∘ inl)
  have ddt : DiophFn dt := reindex_diophFn (inl ∘ inl) ht
  let dy : ((α ⊕ Fin 4) ⊕ Fin m → ℕ) → ℕ := fun z => z (inl (inr 0))
  have ddy : DiophFn dy := proj_dioph (inl (inr 0))
  let du : ((α ⊕ Fin 4) ⊕ Fin m → ℕ) → ℕ := fun z => z (inl (inr 1))
  have ddu : DiophFn du := proj_dioph (inl (inr 1))
  let dR : ((α ⊕ Fin 4) ⊕ Fin m → ℕ) → ℕ := fun z => z (inl (inr 2))
  have ddR : DiophFn dR := proj_dioph (inl (inr 2))
  let dK : ((α ⊕ Fin 4) ⊕ Fin m → ℕ) → ℕ := fun z => z (inl (inr 3))
  have ddK : DiophFn dK := proj_dioph (inl (inr 3))
  have ddQ : DiophFn fun z : (α ⊕ Fin 4) ⊕ Fin m → ℕ =>
      Q (Sum.elim (z ∘ inl ∘ inl) ![dt z, dy z]) := by
    let fQ : Option (α ⊕ Fin 2) → Option (Option ((α ⊕ Fin 4) ⊕ Fin m)) :=
      Option.elim' (some none) (Sum.elim (fun a => some (some (inl (inl a))))
        (Fin.cases none (fun _ => some (some (inl (inr 0))))))
    have d1 : Dioph {s : Option (Option ((α ⊕ Fin 4) ⊕ Fin m)) → ℕ |
        s none = dt ((s ∘ some) ∘ some)} :=
      eq_dioph (proj_dioph none) (reindex_diophFn (some ∘ some) ddt)
    have d2 : Dioph {s : Option (Option ((α ⊕ Fin 4) ⊕ Fin m)) → ℕ | s ∘ fQ ∈
        {u : Option (α ⊕ Fin 2) → ℕ | Q (u ∘ some) = u none}} :=
      reindex_dioph _ fQ dQ
    have hG := ex1_dioph (Dioph.inter d1 d2)
    refine Dioph.ext hG fun s => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨T, hT, hQeq⟩
      have heq : ((Option.elim' T s) ∘ fQ) ∘ some = Sum.elim (s ∘ some ∘ inl ∘ inl) ![T, dy (s ∘ some)] := by
        funext u
        rcases u with a | j
        · rfl
        · fin_cases j <;> rfl
      rw [heq] at hQeq
      have hT' : T = dt (s ∘ some) := hT
      rw [hT'] at hQeq
      exact hQeq
    · intro h
      refine ⟨dt (s ∘ some), rfl, ?_⟩
      have heq : ((Option.elim' (dt (s ∘ some)) s) ∘ fQ) ∘ some = Sum.elim (s ∘ some ∘ inl ∘ inl) ![dt (s ∘ some), dy (s ∘ some)] := by
        funext u
        rcases u with a | j
        · rfl
        · fin_cases j <;> rfl
      rw [heq]
      exact h
  have c1 : Dioph {z : (α ⊕ Fin 4) ⊕ Fin m → ℕ |
      du z = (dt z + dy z + Q (Sum.elim (z ∘ inl ∘ inl) ![dt z, dy z]) + 1).factorial} :=
    eq_dioph ddu (factorial_dioph (add_dioph (add_dioph (add_dioph ddt ddy) ddQ) (const_dioph 1)))
  have c2 : Dioph {z : (α ⊕ Fin 4) ⊕ Fin m → ℕ | dR z = risingProd (dt z) (du z)} :=
    eq_dioph ddR (risingProd_dioph ddt ddu)
  have c3 : Dioph {z : (α ⊕ Fin 4) ⊕ Fin m → ℕ | dR z ∣ du z * (dK z + 1) + 1} :=
    dvd_dioph ddR (add_dioph (mul_dioph ddu (add_dioph ddK (const_dioph 1))) (const_dioph 1))
  have c4 : Dioph {z : (α ⊕ Fin 4) ⊕ Fin m → ℕ |
      ∀ i : Fin m, dR z ∣ (dy z + 1).factorial * (z (inr i)).choose (dy z + 1)} := by
    let L : List (Set ((α ⊕ Fin 4) ⊕ Fin m → ℕ)) :=
      (List.finRange m).map fun i => {z | dR z ∣ (dy z + 1).factorial * (z (inr i)).choose (dy z + 1)}
    have hL : L.Forall Dioph := by
      rw [List.forall_iff_forall_mem]
      intro T hT
      rcases List.mem_map.mp hT with ⟨i, _, rfl⟩
      exact dvd_dioph ddR (mul_dioph (factorial_dioph (add_dioph ddy (const_dioph 1)))
        (choose_dioph (proj_dioph (inr i)) (add_dioph ddy (const_dioph 1))))
    refine Dioph.ext (DiophList.forall L hL) fun z => ?_
    simp [L, List.forall_iff_forall_mem]
  have c5 : Dioph {z : (α ⊕ Fin 4) ⊕ Fin m → ℕ |
      dR z ∣ (q (Sum.elim (Sum.elim (z ∘ inl ∘ inl) fun _ => dK z) (z ∘ inr))).natAbs} := by
    let ψ : ((α ⊕ Fin 1) ⊕ Fin m) → ((α ⊕ Fin 4) ⊕ Fin m) :=
      Sum.elim (Sum.elim (fun a => inl (inl a)) (fun _ => inl (inr 3))) (fun i => inr i)
    have dq : DiophFn fun z : (α ⊕ Fin 4) ⊕ Fin m → ℕ => (q.map ψ z).natAbs :=
      abs_poly_dioph (q.map ψ)
    have h5 := dvd_dioph ddR dq
    refine Dioph.ext h5 fun z => ?_
    simp only [Set.mem_ofPred_eq, Poly.map_apply]
    have heq : z ∘ ψ = Sum.elim (Sum.elim (z ∘ inl ∘ inl) fun _ => dK z) (z ∘ inr) := by
      funext u
      rcases u with (a | j) | i <;> rfl
    rw [heq]
  have hinner := ex_dioph (ex_dioph (Dioph.inter c1 (Dioph.inter c2 (Dioph.inter c3 (Dioph.inter c4 c5)))))
  have hd_rhs := Dioph.union (eq_dioph ht (const_dioph 0)) hinner
  refine Dioph.ext hd_rhs fun v => ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.const_apply,
    dt, dy, du, dR, dK]
  have hconv : (t v = 0 ∨
      ∃ (w : Fin 4 → ℕ) (X : Fin m → ℕ),
        w 1 = (t v + w 0 + Q (Sum.elim v ![t v, w 0]) + 1).factorial ∧
        w 2 = risingProd (t v) (w 1) ∧
        w 2 ∣ w 1 * (w 3 + 1) + 1 ∧
        (∀ i : Fin m, w 2 ∣ (w 0 + 1).factorial * (X i).choose (w 0 + 1)) ∧
        w 2 ∣ (q (Sum.elim (Sum.elim v fun _ => w 3) X)).natAbs) ↔
      (∀ k < t v, (Sum.elim v fun _ => k) ∈ S) := (hchar v).symm
  exact hconv

private lemma natPair_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (df : DiophFn f) (dg : DiophFn g) :
    DiophFn fun v => Nat.pair (f v) (g v) := by
  have df' : DiophFn fun v : Option α → ℕ => f (v ∘ some) := reindex_diophFn some df
  have dg' : DiophFn fun v : Option α → ℕ => g (v ∘ some) := reindex_diophFn some dg
  have dnone : DiophFn fun v : Option α → ℕ => v none := proj_dioph none
  have h1 := Dioph.union
    (Dioph.inter (lt_dioph df' dg') (eq_dioph dnone (add_dioph (mul_dioph dg' dg') df')))
    (Dioph.inter (le_dioph dg' df') (eq_dioph dnone (add_dioph (add_dioph (mul_dioph df' df') df') dg')))
  refine Dioph.ext h1 fun v => ?_
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.pair]
  split_ifs with h
  · constructor
    · rintro (⟨_, heq⟩ | ⟨hle, _⟩)
      · exact heq.symm
      · omega
    · intro heq; exact Or.inl ⟨h, heq.symm⟩
  · constructor
    · rintro (⟨hlt, _⟩ | ⟨_, heq⟩)
      · exact absurd hlt h
      · exact heq.symm
    · intro heq; exact Or.inr ⟨Nat.le_of_not_lt h, heq.symm⟩

private lemma diophFn_comp_unary {α : Type} {f : ℕ → ℕ} {g : (α → ℕ) → ℕ}
    (df : DiophFn fun v : Fin 1 → ℕ => f (v 0)) (dg : DiophFn g) :
    DiophFn fun v => f (g v) := by
  have d1 : Dioph {s : Option (Option α) → ℕ | g ((s ∘ some) ∘ some) = s none} :=
    eq_dioph (reindex_diophFn (some ∘ some) dg) (proj_dioph none)
  let hmap : Option (Fin 1) → Option (Option α) := Option.elim' (some none) (fun _ => none)
  have d2 : Dioph {s : Option (Option α) → ℕ | s ∘ hmap ∈ {u : Option (Fin 1) → ℕ | f (u (some 0)) = u none}} :=
    reindex_dioph _ hmap df
  refine Dioph.ext (ex1_dioph (Dioph.inter d1 d2)) fun v => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hmap]
  constructor
  · rintro ⟨z, hz, hf⟩
    have hz' : g (v ∘ some) = z := hz
    have hf' : f z = v none := hf
    rw [hz']
    exact hf'
  · intro hf
    exact ⟨g (v ∘ some), rfl, hf⟩

private lemma exists_godel_beta (n : ℕ) (a : ℕ → ℕ) :
    ∃ c d : ℕ, ∀ k ≤ n, c % (1 + (k + 1) * d) = a k := by
  let B : ℕ := n + 1 + (Finset.range (n + 1)).sup a
  let d : ℕ := B.factorial
  have hd_dvd : ∀ j : ℕ, 1 ≤ j → j ≤ n + 1 → j ∣ d := fun j hj1 hjn =>
    Nat.dvd_factorial hj1 (by omega)
  have hcop : ∀ i < n + 1, ∀ j < n + 1, i ≠ j →
      Nat.Coprime (1 + (i + 1) * d) (1 + (j + 1) * d) :=
    pairwise_coprime_one_add_mul hd_dvd
  obtain ⟨c, hc⟩ := exists_modEq_range (m := fun k => 1 + (k + 1) * d) (a := a) hcop
  refine ⟨c, d, fun k hk => ?_⟩
  have hak_le : a k ≤ B := by
    have hsup : a k ≤ (Finset.range (n + 1)).sup a :=
      Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    omega
  have hB_le_d : B ≤ d := Nat.self_le_factorial B
  have hlt : a k < 1 + (k + 1) * d := by
    have : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos k)
    omega
  calc
    c % (1 + (k + 1) * d) = a k % (1 + (k + 1) * d) := hc k (Nat.lt_succ_of_le hk)
    _ = a k := Nat.mod_eq_of_lt hlt

private lemma natPrimrec_diophFn :
    ∀ {f : ℕ → ℕ}, Nat.Primrec f → DiophFn fun v : Fin 1 → ℕ => f (v 0) := by
  intro f hf
  induction hf with
  | zero => exact const_dioph 0
  | succ => exact add_dioph (proj_dioph 0) (const_dioph 1)
  | left =>
    have h1 : Dioph {s : Option (Option (Fin 1)) → ℕ |
        Nat.pair (s (some none)) (s none) = s (some (some 0))} :=
      eq_dioph (natPair_dioph (proj_dioph (some none)) (proj_dioph none)) (proj_dioph (some (some 0)))
    refine Dioph.ext (ex1_dioph h1) fun v => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      have := congrArg Prod.fst (congrArg Nat.unpair hz)
      simpa [Nat.unpair_pair] using this.symm
    · intro h
      refine ⟨(v (some 0)).unpair.2, ?_⟩
      change Nat.pair (v none) (v (some 0)).unpair.2 = v (some 0)
      rw [← h]
      exact Nat.pair_unpair (v (some 0))
  | right =>
    have h1 : Dioph {s : Option (Option (Fin 1)) → ℕ |
        Nat.pair (s none) (s (some none)) = s (some (some 0))} :=
      eq_dioph (natPair_dioph (proj_dioph none) (proj_dioph (some none))) (proj_dioph (some (some 0)))
    refine Dioph.ext (ex1_dioph h1) fun v => ?_
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      have := congrArg Prod.snd (congrArg Nat.unpair hy)
      simpa [Nat.unpair_pair] using this.symm
    · intro h
      refine ⟨(v (some 0)).unpair.1, ?_⟩
      change Nat.pair (v (some 0)).unpair.1 (v none) = v (some 0)
      rw [← h]
      exact Nat.pair_unpair (v (some 0))
  | pair _ _ ihf ihg => exact natPair_dioph ihf ihg
  | comp _ _ ihf ihg => exact diophFn_comp_unary ihf ihg
  | @prec f g _ _ ihf ihg =>
    let xof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inl (some 0))
    let yof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inl none)
    let aof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inr 0)
    let nof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inr 1)
    let cof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inr 2)
    let dof : (Option (Fin 1) ⊕ Fin 4 → ℕ) → ℕ := fun z => z (inr 3)
    have c1 : Dioph {z : Option (Fin 1) ⊕ Fin 4 → ℕ | Nat.pair (aof z) (nof z) = xof z} :=
      eq_dioph (natPair_dioph (proj_dioph (inr 0)) (proj_dioph (inr 1))) (proj_dioph (inl (some 0)))
    have c2 : Dioph {z : Option (Fin 1) ⊕ Fin 4 → ℕ | cof z % (1 + dof z) = f (aof z)} :=
      eq_dioph (mod_dioph (proj_dioph (inr 2)) (add_dioph (const_dioph 1) (proj_dioph (inr 3))))
        (diophFn_comp_unary ihf (proj_dioph (inr 0)))
    have c3 : Dioph {z : Option (Fin 1) ⊕ Fin 4 → ℕ | cof z % (1 + (nof z + 1) * dof z) = yof z} :=
      eq_dioph
        (mod_dioph (proj_dioph (inr 2))
          (add_dioph (const_dioph 1) (mul_dioph (add_dioph (proj_dioph (inr 1)) (const_dioph 1)) (proj_dioph (inr 3)))))
        (proj_dioph (inl none))
    have hstep_set : Dioph {u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ |
        cof (u ∘ inl) % (1 + (u (inr 0) + 2) * dof (u ∘ inl)) =
          g (Nat.pair (aof (u ∘ inl)) (Nat.pair (u (inr 0)) (cof (u ∘ inl) % (1 + (u (inr 0) + 1) * dof (u ∘ inl)))))} := by
      have dA : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ => aof (u ∘ inl) := proj_dioph (inl (inr 0))
      have dC : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ => cof (u ∘ inl) := proj_dioph (inl (inr 2))
      have dD : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ => dof (u ∘ inl) := proj_dioph (inl (inr 3))
      have dK : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ => u (inr 0) := proj_dioph (inr 0)
      have dcur : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ =>
          cof (u ∘ inl) % (1 + (u (inr 0) + 1) * dof (u ∘ inl)) :=
        mod_dioph dC (add_dioph (const_dioph 1) (mul_dioph (add_dioph dK (const_dioph 1)) dD))
      have dnxt : DiophFn fun u : (Option (Fin 1) ⊕ Fin 4) ⊕ Fin 1 → ℕ =>
          cof (u ∘ inl) % (1 + (u (inr 0) + 2) * dof (u ∘ inl)) :=
        mod_dioph dC (add_dioph (const_dioph 1) (mul_dioph (add_dioph dK (const_dioph 2)) dD))
      exact eq_dioph dnxt (diophFn_comp_unary ihg (natPair_dioph dA (natPair_dioph dK dcur)))
    have c4 : Dioph {z : Option (Fin 1) ⊕ Fin 4 → ℕ |
        ∀ k < nof z, cof z % (1 + (k + 2) * dof z) =
          g (Nat.pair (aof z) (Nat.pair k (cof z % (1 + (k + 1) * dof z))))} :=
      dioph_forall_lt hstep_set (proj_dioph (inr 1))
    have hall := ex_dioph (Dioph.inter c1 (Dioph.inter c2 (Dioph.inter c3 c4)))
    refine Dioph.ext hall fun v => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, xof, yof, aof, nof, cof, dof, Sum.elim_inl,
      Sum.elim_inr]
    constructor
    · rintro ⟨w, hpair, h0, hn, hstep⟩
      let a := w 0
      let n := w 1
      let c := w 2
      let d := w 3
      let seq : ℕ → ℕ := fun k => k.rec (f a) fun y IH => g (Nat.pair a (Nat.pair y IH))
      have hseq : ∀ k ≤ n, c % (1 + (k + 1) * d) = seq k := by
        intro k
        induction k with
        | zero => intro _; simpa [seq, a, c, d] using h0
        | succ k ihk =>
          intro hk
          have hklt : k < n := hk
          have hprev := ihk (Nat.le_of_lt hklt)
          have hs := hstep k hklt
          simpa [seq, a, c, d, hprev] using hs
      have hrec : Nat.unpaired (fun z n => n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))) ((v ∘ some) 0) = seq n := by
        change Nat.unpaired (fun z n => n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))) (v (some 0)) = seq n
        rw [← hpair, Nat.unpaired, Nat.unpair_pair]
      rw [hrec, ← hseq n le_rfl]
      exact hn
    · intro hval
      let a := (v (some 0)).unpair.1
      let n := (v (some 0)).unpair.2
      let seq : ℕ → ℕ := fun k => k.rec (f a) fun y IH => g (Nat.pair a (Nat.pair y IH))
      obtain ⟨c, d, hbeta⟩ := exists_godel_beta n seq
      refine ⟨![a, n, c, d], ?_, ?_, ?_, ?_⟩
      · exact Nat.pair_unpair (v (some 0))
      · simpa [seq] using hbeta 0 (Nat.zero_le n)
      · have : seq n = v none := by simpa [seq, a, n, Nat.unpaired] using hval
        simpa [this] using hbeta n le_rfl
      · intro k hk
        change c % (1 + (k + 2) * d) = g (Nat.pair a (Nat.pair k (c % (1 + (k + 1) * d))))
        have h1 : c % (1 + (k + 2) * d) = seq (k + 1) := by simpa [Nat.add_assoc] using hbeta (k + 1) hk
        have h2 : c % (1 + (k + 1) * d) = seq k := hbeta k (Nat.le_of_lt hk)
        rw [h1, h2]

private lemma poly_to_mvPolynomial {n : ℕ} (p : Poly (Fin n)) :
    ∃ P : MvPolynomial (Fin n) ℤ,
      ∀ x : Fin n → ℕ, p x = MvPolynomial.eval (fun i => (x i : ℤ)) P := by
  induction p using Poly.induction with
  | H1 i => exact ⟨MvPolynomial.X i, fun x => by simp [Poly.proj_apply]⟩
  | H2 c => exact ⟨MvPolynomial.C c, fun x => by simp [Poly.const_apply]⟩
  | H3 _ _ ih₁ ih₂ =>
    obtain ⟨P₁, h₁⟩ := ih₁
    obtain ⟨P₂, h₂⟩ := ih₂
    exact ⟨P₁ - P₂, fun x => by simp [Poly.sub_apply, h₁ x, h₂ x]⟩
  | H4 _ _ ih₁ ih₂ =>
    obtain ⟨P₁, h₁⟩ := ih₁
    obtain ⟨P₂, h₂⟩ := ih₂
    exact ⟨P₁ * P₂, fun x => by simp [Poly.mul_apply, h₁ x, h₂ x]⟩

private lemma exists_undecidable_dioph :
    ∃ (k : ℕ) (P : MvPolynomial (Fin (k + 1)) ℤ),
      ¬ ComputablePred (fun e : ℕ =>
        ∃ x : Fin k → ℕ,
          MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0) := by
  let evalnEnc : ℕ → ℕ := fun p =>
    Encodable.encode (Nat.Partrec.Code.evaln p.unpair.1
      (Denumerable.ofNat Nat.Partrec.Code p.unpair.2) 0)
  have hprim : Nat.Primrec evalnEnc := by
    have h1 : Primrec fun p : ℕ =>
        Nat.Partrec.Code.evaln p.unpair.1 (Denumerable.ofNat Nat.Partrec.Code p.unpair.2) 0 := by
      have hp := Nat.Partrec.Code.primrec_evaln
      have harg : Primrec fun p : ℕ =>
          ((p.unpair.1, Denumerable.ofNat Nat.Partrec.Code p.unpair.2), 0) :=
        Primrec.pair
          (Primrec.pair (Primrec.nat_iff.mpr Nat.Primrec.left)
            ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.nat_iff.mpr Nat.Primrec.right)))
          (Primrec.const 0)
      exact hp.comp harg
    exact Primrec.nat_iff.mp (Primrec.encode.comp h1)
  have hdioph_evaln : DiophFn fun v : Fin 1 → ℕ => evalnEnc (v 0) :=
    natPrimrec_diophFn hprim
  have hdioph_halt : Dioph {v : Fin 1 → ℕ | ∃ k : ℕ, 0 < evalnEnc (Nat.pair k (v 0))} := by
    have hinner : Dioph {u : Option (Fin 1) → ℕ | 0 < evalnEnc (Nat.pair (u none) (u (some 0)))} :=
      lt_dioph (const_dioph 0)
        (diophFn_comp_unary hdioph_evaln (natPair_dioph (proj_dioph none) (proj_dioph (some 0))))
    exact Dioph.ext (ex1_dioph hinner) fun v => by simp
  obtain ⟨β, p, hp⟩ := hdioph_halt
  obtain ⟨k, q, hq⟩ := poly_exists_fin_dummies p
  let efin : Fin 1 ⊕ Fin k ≃ Fin (k + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (inl 0) inr
      left_inv := fun u => by
        rcases u with i | j
        · fin_cases i; rfl
        · rfl
      right_inv := fun i => Fin.cases rfl (fun _ => rfl) i }
  obtain ⟨P, hP⟩ := poly_to_mvPolynomial (q.map efin)
  refine ⟨k, P, fun hcomp => ?_⟩
  have hhalt : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom := by
    have hcomp' : ComputablePred fun c : Nat.Partrec.Code =>
        ∃ x : Fin k → ℕ,
          MvPolynomial.eval (Fin.cons (Encodable.encode c : ℤ) (fun i => (x i : ℤ))) P = 0 := by
      rcases hcomp with ⟨inst, hc⟩
      exact ⟨fun c => inst (Encodable.encode c), hc.comp Computable.encode⟩
    refine hcomp'.of_eq fun c => ?_
    have hdom : (c.eval 0).Dom ↔ ∃ s : ℕ, 0 < evalnEnc (Nat.pair s (Encodable.encode c)) := by
      constructor
      · intro h
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp h
        obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
        refine ⟨s, ?_⟩
        simp only [evalnEnc, Nat.unpair_pair, Denumerable.ofNat_encode]
        have hsome : Nat.Partrec.Code.evaln s c 0 = some y := Option.mem_def.mp hs
        rw [hsome]
        simp [Encodable.encode]
      · rintro ⟨s, hs⟩
        simp only [evalnEnc, Nat.unpair_pair, Denumerable.ofNat_encode] at hs
        cases hopt : Nat.Partrec.Code.evaln s c 0 with
        | none =>
          rw [hopt] at hs
          simp [Encodable.encode] at hs
        | some y =>
          exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hopt)⟩
    have hpoly : (∃ s : ℕ, 0 < evalnEnc (Nat.pair s (Encodable.encode c))) ↔
        ∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (Encodable.encode c : ℤ) (fun i => (x i : ℤ))) P = 0 := by
      have h1 := (hp (fun _ => Encodable.encode c)).trans (hq (fun _ => Encodable.encode c))
      refine h1.trans (exists_congr fun x => ?_)
      have hval : q (Sum.elim (fun _ => Encodable.encode c) x) =
          MvPolynomial.eval (Fin.cons (Encodable.encode c : ℤ) (fun i => (x i : ℤ))) P := by
        have h2 := hP (Fin.cons (Encodable.encode c) x)
        have h3 : (q.map efin) (Fin.cons (Encodable.encode c) x) = q (Sum.elim (fun _ => Encodable.encode c) x) := by
          rw [Poly.map_apply]
          congr 1
          funext u
          rcases u with i | j
          · fin_cases i; rfl
          · rfl
        rw [← h3, h2]
        congr 2
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [hval]
    exact (hdom.trans hpoly).symm
  exact ComputablePred.halting_problem 0 hhalt

/-! ### Part 2A: Polynomial encoding and explicit constraints -/

private lemma eval_bind₁_int {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℤ)
    (P : MvPolynomial (Fin n) ℤ) (z : Fin n → ℤ) :
    MvPolynomial.eval z (MvPolynomial.bind₁ f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp => simp [ihp]

private lemma eval₂_cast_eq_eval {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (z : Fin n → ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (z i : ℝ)) F =
      ((MvPolynomial.eval z F : ℤ) : ℝ) := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]; rfl
  | add p q ihp ihq => simp [MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p i ihp => simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ihp]

private lemma exists_polyCode (n : ℕ) (Q : MvPolynomial (Fin n) ℤ) :
    ∃ code : PolynomialCode, decodePolynomial n code = Q := by
  let s : List (Fin n →₀ ℕ) := Q.support.toList
  refine ⟨s.map fun m => (MvPolynomial.coeff m Q, List.ofFn fun i : Fin n => m i), ?_⟩
  unfold decodePolynomial
  rw [List.map_map]
  have hterm : ∀ m : Fin n →₀ ℕ,
      (fun p : ℤ × List ℕ =>
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i : Fin n => p.2.getD i.val 0) p.1)
        (MvPolynomial.coeff m Q, List.ofFn fun i : Fin n => m i) =
      MvPolynomial.monomial m (MvPolynomial.coeff m Q) := by
    intro m
    refine congrArg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff m Q)) ?_
    ext i
    change (List.ofFn fun j : Fin n => m j).getD i.val 0 = m i
    simp [List.getD_eq_getElem?_getD]
  have hmap : List.map ((fun p : ℤ × List ℕ =>
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun i : Fin n => p.2.getD i.val 0) p.1) ∘
      fun m : Fin n →₀ ℕ => (MvPolynomial.coeff m Q, List.ofFn fun i : Fin n => m i)) s =
      s.map (fun m => MvPolynomial.monomial m (MvPolynomial.coeff m Q)) :=
    List.map_congr_left fun m _ => hterm m
  rw [hmap]
  calc
    (s.map fun m => MvPolynomial.monomial m (MvPolynomial.coeff m Q)).sum
        = (Multiset.ofList (s.map fun m => MvPolynomial.monomial m (MvPolynomial.coeff m Q))).sum := rfl
    _ = (Q.support.val.map fun m => MvPolynomial.monomial m (MvPolynomial.coeff m Q)).sum := by
          rw [← Multiset.map_coe, Finset.coe_toList]
    _ = ∑ m ∈ Q.support, MvPolynomial.monomial m (MvPolynomial.coeff m Q) := rfl
    _ = Q := (MvPolynomial.as_sum Q).symm

private lemma eval_decode_code7 (k e : ℕ) (v : Fin (k + 2) → ℝ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) v (decodePolynomial (k + 2) (code7 e)) =
      v 0 - ((e + 3 : ℕ) : ℝ) := by
  unfold code7 decodePolynomial
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_monomial, Int.coe_castRingHom]
  have h1 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) => ([1] : List ℕ).getD i.val 0) =
      Finsupp.single (0 : Fin (k + 2)) 1 := by
    ext i
    change ([1] : List ℕ).getD i.val 0 = Finsupp.single (0 : Fin (k + 2)) 1 i
    cases h : i.val with
    | zero =>
      have hi : i = 0 := Fin.ext h
      subst hi
      simp
    | succ m =>
      have hi : i ≠ 0 := by intro h0; subst h0; simp at h
      simp [Finsupp.single_eq_of_ne hi]
  have h2 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) => ([] : List ℕ).getD i.val 0) = 0 := by
    ext i
    change ([] : List ℕ).getD i.val 0 = 0
    rfl
  rw [h1, h2]
  simp only [Finsupp.prod_single_index, pow_zero, pow_one, Finsupp.prod_zero_index,
    Int.cast_one, one_mul, mul_one, Int.cast_negSucc]
  push_cast
  ring

private lemma eval_decode_code8 (k e : ℕ) (v : Fin (k + 2) → ℝ) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) v (decodePolynomial (k + 2) (code8 k e)) =
      (3 - 2 * v (Fin.last (k + 1))) * (((e + 2 : ℕ) : ℝ) - v 0) := by
  unfold code8 decodePolynomial
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_monomial, Int.coe_castRingHom]
  have h0 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) => ([] : List ℕ).getD i.val 0) = 0 := by
    ext i; change ([] : List ℕ).getD i.val 0 = 0; rfl
  have h1 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) => ([1] : List ℕ).getD i.val 0) =
      Finsupp.single (0 : Fin (k + 2)) 1 := by
    ext i
    change ([1] : List ℕ).getD i.val 0 = Finsupp.single (0 : Fin (k + 2)) 1 i
    cases h : i.val with
    | zero =>
      have hi : i = 0 := Fin.ext h
      subst hi; simp
    | succ m =>
      have hi : i ≠ 0 := by intro h0; subst h0; simp at h
      simp [Finsupp.single_eq_of_ne hi]
  have h2 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) =>
      (List.replicate (k + 1) 0 ++ [1]).getD i.val 0) =
      Finsupp.single (Fin.last (k + 1)) 1 := by
    ext i
    change (List.replicate (k + 1) 0 ++ [1]).getD i.val 0 =
      Finsupp.single (Fin.last (k + 1)) 1 i
    by_cases hi : i = Fin.last (k + 1)
    · subst hi
      simp [List.getD_eq_getElem?_getD]
    · have hlt : i.val < k + 1 := by
        have := i.is_lt
        have hne : i.val ≠ k + 1 := fun h => hi (Fin.ext h)
        omega
      rw [Finsupp.single_eq_of_ne hi, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
      simp [hlt]
  have h3 : (Finsupp.equivFunOnFinite.symm fun i : Fin (k + 2) =>
      (1 :: (List.replicate k 0 ++ [1])).getD i.val 0) =
      (Finsupp.single (0 : Fin (k + 2)) 1 : Fin (k + 2) →₀ ℕ) + Finsupp.single (Fin.last (k + 1)) 1 := by
    let f3 : Fin (k + 2) →₀ ℕ :=
      Finsupp.single (0 : Fin (k + 2)) 1 + Finsupp.single (Fin.last (k + 1)) 1
    change _ = f3
    ext i
    change (1 :: (List.replicate k 0 ++ [1])).getD i.val 0 = f3 i
    by_cases hiz : i = 0
    · subst hiz
      have hne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [f3, Finsupp.single_eq_of_ne hne]
    · by_cases hil : i = Fin.last (k + 1)
      · subst hil
        have hne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [f3, Finsupp.single_eq_of_ne hne, List.getD_eq_getElem?_getD]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hiz (Fin.ext h))
        have hlt : i.val < k + 1 := by
          have := i.is_lt
          have hne : i.val ≠ k + 1 := fun h => hil (Fin.ext h)
          omega
        simp only [f3, Finsupp.add_apply, Finsupp.single_eq_of_ne hiz, Finsupp.single_eq_of_ne hil,
          add_zero, List.getD_eq_getElem?_getD]
        cases hv : i.val with
        | zero => omega
        | succ m =>
          have hmk : m < k := by omega
          simp only [List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by simp [hmk]), List.getElem?_replicate]
          simp [hmk]
  rw [h0, h1, h2, h3]
  have hprod : ((Finsupp.single (0 : Fin (k + 2)) 1 : Fin (k + 2) →₀ ℕ) +
      Finsupp.single (Fin.last (k + 1)) 1).prod (fun i m => v i ^ m) =
      v 0 * v (Fin.last (k + 1)) := by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  rw [hprod]
  simp only [Finsupp.prod_zero_index, Finsupp.prod_single_index, pow_zero, pow_one, mul_one,
    Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat, Int.cast_neg, Int.cast_negSucc]
  push_cast
  ring

/-! ### Part 2B: Algebraic Lipschitz bound for multivariate integer polynomials -/

private lemma pow_sub_le_real {a b S δ : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (haS : a ≤ S)
    (hS1 : 1 ≤ S) (hδ : a - b ≤ δ) :
    ∀ m : ℕ, 0 ≤ a ^ m - b ^ m ∧ a ^ m - b ^ m ≤ (m : ℝ) * δ * S ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hδ0 : 0 ≤ δ := by linarith
    have ha0 : 0 ≤ a := le_trans hb hba
    have hbm : 0 ≤ b ^ m := pow_nonneg hb m
    have hamS : a ^ m ≤ S ^ m := pow_le_pow_left₀ ha0 haS m
    have hSm_le : S ^ m ≤ S ^ (m + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg (by linarith : 0 ≤ S) m]
    have hid : a ^ (m + 1) - b ^ (m + 1) = (a - b) * a ^ m + b * (a ^ m - b ^ m) := by ring
    constructor
    · rw [hid]
      nlinarith [pow_nonneg ha0 m, ih.1]
    · rw [hid]
      have t1 : (a - b) * a ^ m ≤ δ * S ^ (m + 1) := by
        calc (a - b) * a ^ m ≤ δ * S ^ m := by nlinarith [pow_nonneg ha0 m]
          _ ≤ δ * S ^ (m + 1) := by nlinarith
      have t2 : b * (a ^ m - b ^ m) ≤ (m : ℝ) * δ * S ^ (m + 1) := by
        calc b * (a ^ m - b ^ m) ≤ S * ((m : ℝ) * δ * S ^ m) := by nlinarith [ih.1, ih.2]
          _ = (m : ℝ) * δ * S ^ (m + 1) := by rw [pow_succ]; ring
      push_cast
      linarith

private lemma finset_prod_pow_sub_le {d : ℕ} {z x : Fin d → ℝ} {S δ : ℝ}
    (hz : ∀ i, 0 ≤ z i) (hzx : ∀ i, z i ≤ x i) (hxS : ∀ i, x i ≤ S)
    (hS1 : 1 ≤ S) (hδ : ∀ i, x i - z i ≤ δ)
    (m : Fin d → ℕ) (s : Finset (Fin d)) :
    0 ≤ (∏ i ∈ s, x i ^ m i) - (∏ i ∈ s, z i ^ m i) ∧
    (∏ i ∈ s, x i ^ m i) - (∏ i ∈ s, z i ^ m i) ≤
      ((∑ i ∈ s, m i : ℕ) : ℝ) * δ * S ^ (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hpow := pow_sub_le_real (hz a) (hzx a) (hxS a) hS1 (hδ a) (m a)
    have hx_le : ∀ i, 0 ≤ x i := fun i => le_trans (hz i) (hzx i)
    have hU0 : 0 ≤ ∏ i ∈ s, x i ^ m i := Finset.prod_nonneg fun i _ => pow_nonneg (hx_le i) _
    have hUle : ∏ i ∈ s, x i ^ m i ≤ S ^ (∑ i ∈ s, m i) := by
      calc ∏ i ∈ s, x i ^ m i ≤ ∏ i ∈ s, S ^ m i :=
            Finset.prod_le_prod (fun i _ => pow_nonneg (hx_le i) _)
              (fun i _ => pow_le_pow_left₀ (hx_le i) (hxS i) (m i))
        _ = S ^ (∑ i ∈ s, m i) := Finset.prod_pow_eq_pow_sum s m S
    have hB0 : 0 ≤ z a ^ m a := pow_nonneg (hz a) (m a)
    have hBle : z a ^ m a ≤ S ^ m a := pow_le_pow_left₀ (hz a) (le_trans (hzx a) (hxS a)) (m a)
    have hid : x a ^ m a * (∏ i ∈ s, x i ^ m i) - z a ^ m a * (∏ i ∈ s, z i ^ m i) =
        (x a ^ m a - z a ^ m a) * (∏ i ∈ s, x i ^ m i) +
        z a ^ m a * ((∏ i ∈ s, x i ^ m i) - (∏ i ∈ s, z i ^ m i)) := by ring
    constructor
    · rw [hid]; nlinarith [hpow.1, ih.1]
    · rw [hid]
      have t1 : (x a ^ m a - z a ^ m a) * (∏ i ∈ s, x i ^ m i) ≤
          (m a : ℝ) * δ * S ^ (m a + ∑ i ∈ s, m i) := by
        calc (x a ^ m a - z a ^ m a) * (∏ i ∈ s, x i ^ m i)
            ≤ ((m a : ℝ) * δ * S ^ m a) * S ^ (∑ i ∈ s, m i) := by
              nlinarith [hpow.1, hpow.2, hU0, hUle]
          _ = (m a : ℝ) * δ * S ^ (m a + ∑ i ∈ s, m i) := by rw [pow_add]; ring
      have t2 : z a ^ m a * ((∏ i ∈ s, x i ^ m i) - (∏ i ∈ s, z i ^ m i)) ≤
          ((∑ i ∈ s, m i : ℕ) : ℝ) * δ * S ^ (m a + ∑ i ∈ s, m i) := by
        calc z a ^ m a * ((∏ i ∈ s, x i ^ m i) - (∏ i ∈ s, z i ^ m i))
            ≤ S ^ m a * (((∑ i ∈ s, m i : ℕ) : ℝ) * δ * S ^ (∑ i ∈ s, m i)) := by
              nlinarith [ih.1, ih.2, hB0, hBle]
          _ = ((∑ i ∈ s, m i : ℕ) : ℝ) * δ * S ^ (m a + ∑ i ∈ s, m i) := by rw [pow_add]; ring
      rw [Nat.cast_add]
      linarith

private lemma mvPoly_lipschitz {d : ℕ} (F : MvPolynomial (Fin d) ℤ) (z x : Fin d → ℝ) (δ : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hzx : ∀ i, z i ≤ x i) (hδ : ∀ i, x i - z i ≤ δ) (hδ0 : 0 ≤ δ) :
    let D := max 1 F.totalDegree
    let C := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
    |MvPolynomial.eval₂ (Int.castRingHom ℝ) x F - MvPolynomial.eval₂ (Int.castRingHom ℝ) z F| ≤
      (C : ℝ) * δ * (1 + ∑ i : Fin d, x i) ^ D := by
  intro D C
  set S : ℝ := 1 + ∑ i : Fin d, x i
  have hx0 : ∀ i, 0 ≤ x i := fun i => le_trans (hz i) (hzx i)
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ i : Fin d, x i := Finset.sum_nonneg fun i _ => hx0 i
    linarith
  have hxS : ∀ i, x i ≤ S := fun i => by
    have hle : x i ≤ ∑ j : Fin d, x j :=
      Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
    linarith
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  let cR : (Fin d →₀ ℕ) → ℝ := fun m => ((MvPolynomial.coeff m F : ℤ) : ℝ)
  have htri : |∑ m ∈ F.support,
      ((Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, x i ^ m i) -
       (Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, z i ^ m i))| ≤
      ∑ m ∈ F.support, |cR m * ((∏ i : Fin d, x i ^ m i) - (∏ i : Fin d, z i ^ m i))| := by
    calc
      |∑ m ∈ F.support,
          ((Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, x i ^ m i) -
           (Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, z i ^ m i))|
          ≤ ∑ m ∈ F.support,
              |(Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, x i ^ m i) -
               (Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, z i ^ m i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ F.support, |cR m * ((∏ i : Fin d, x i ^ m i) - (∏ i : Fin d, z i ^ m i))| := by
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [cR, mul_sub]
  have hterm : ∀ m ∈ F.support,
      |cR m * ((∏ i : Fin d, x i ^ m i) - (∏ i : Fin d, z i ^ m i))| ≤
        ((MvPolynomial.coeff m F).natAbs : ℝ) * ((D : ℝ) * δ * S ^ D) := by
    intro m hm
    rw [abs_mul]
    have hcoeff : |cR m| = ((MvPolynomial.coeff m F).natAbs : ℝ) := by
      dsimp only [cR]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hp := finset_prod_pow_sub_le hz hzx hxS hS1 hδ (fun i => m i) Finset.univ
    have hdeg : ∑ i : Fin d, m i ≤ D := by
      have h1 : m.sum (fun _ k => k) ≤ F.totalDegree := MvPolynomial.le_totalDegree hm
      have h2 : ∑ i : Fin d, m i = m.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      have h3 : F.totalDegree ≤ D := le_max_right 1 F.totalDegree
      omega
    have hpowS : S ^ (∑ i : Fin d, m i) ≤ S ^ D := pow_le_pow_right₀ hS1 hdeg
    have hdegR : ((∑ i : Fin d, m i : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hdeg
    have habs : |(∏ i : Fin d, x i ^ m i) - (∏ i : Fin d, z i ^ m i)| ≤ (D : ℝ) * δ * S ^ D := by
      rw [abs_of_nonneg hp.1]
      have h1 : ((∑ i : Fin d, m i : ℕ) : ℝ) * δ ≤ (D : ℝ) * δ :=
        mul_le_mul_of_nonneg_right hdegR hδ0
      have h2 : ((∑ i : Fin d, m i : ℕ) : ℝ) * δ * S ^ (∑ i : Fin d, m i) ≤ (D : ℝ) * δ * S ^ D :=
        mul_le_mul h1 hpowS (pow_nonneg (by linarith) _) (mul_nonneg (Nat.cast_nonneg D) hδ0)
      exact le_trans hp.2 h2
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
  have hsum_le : ∑ m ∈ F.support, |cR m * ((∏ i : Fin d, x i ^ m i) - (∏ i : Fin d, z i ^ m i))| ≤
      (∑ m ∈ F.support, ((MvPolynomial.coeff m F).natAbs : ℝ)) * ((D : ℝ) * δ * S ^ D) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hC : (∑ m ∈ F.support, ((MvPolynomial.coeff m F).natAbs : ℝ)) * (D : ℝ) ≤ (C : ℝ) := by
    have : (C : ℝ) = 1 + (D : ℝ) * ∑ m ∈ F.support, ((MvPolynomial.coeff m F).natAbs : ℝ) := by
      simp [C]
    linarith
  have hSD0 : 0 ≤ δ * S ^ D := mul_nonneg hδ0 (pow_nonneg (by linarith) D)
  calc
    |∑ m ∈ F.support,
        ((Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, x i ^ m i) -
         (Int.castRingHom ℝ (MvPolynomial.coeff m F)) * (∏ i : Fin d, z i ^ m i))|
        ≤ (∑ m ∈ F.support, ((MvPolynomial.coeff m F).natAbs : ℝ)) * ((D : ℝ) * δ * S ^ D) :=
      le_trans htri hsum_le
    _ = ((∑ m ∈ F.support, ((MvPolynomial.coeff m F).natAbs : ℝ)) * (D : ℝ)) * (δ * S ^ D) := by ring
    _ ≤ (C : ℝ) * (δ * S ^ D) := mul_le_mul_of_nonneg_right hC hSD0
    _ = (C : ℝ) * δ * S ^ D := by ring

/-! ### Part 2C: Volume of the simplex and the base set -/

private lemma volume_openSimplex :
    ∀ (n : ℕ) (s : ℝ), 0 < s →
      volume (openSimplex n s) = ENNReal.ofReal (s ^ n / (n.factorial : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have huniv : openSimplex 0 s = Set.univ := by
      ext x
      simp [openSimplex, hs]
    rw [huniv, MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    intro s hs
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let T : Set (ℝ × (Fin n → ℝ)) :=
      {p | 0 ≤ p.1 ∧ p.1 < s ∧ p.2 ∈ openSimplex n (s - p.1)}
    have he_fst : ∀ x : Fin (n + 1) → ℝ, (e x).1 = x 0 := fun _ => rfl
    have he_snd : ∀ (x : Fin (n + 1) → ℝ) (i : Fin n), (e x).2 i = x i.succ := fun _ _ => rfl
    have hpre : openSimplex (n + 1) s = e ⁻¹' T := by
      ext x
      simp only [openSimplex, T, Set.mem_preimage, Set.mem_ofPred_eq, he_fst, he_snd,
        Fin.sum_univ_succ]
      constructor
      · rintro ⟨h0, hsum⟩
        have hrest0 : ∀ i : Fin n, 0 ≤ x i.succ := fun i => h0 i.succ
        have hsum0 : 0 ≤ ∑ i : Fin n, x i.succ := Finset.sum_nonneg fun i _ => hrest0 i
        exact ⟨h0 0, by linarith, hrest0, by linarith⟩
      · rintro ⟨hx0, _, hrest0, hsum⟩
        exact ⟨Fin.cases hx0 hrest0, by linarith⟩
    have hTm : MeasurableSet T := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} :=
        measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 < s} :=
        measurableSet_lt measurable_fst measurable_const
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i} := by
        have heq : {p : ℝ × (Fin n → ℝ) | ∀ i : Fin n, 0 ≤ p.2 i} =
            ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i} := by ext p; simp
        rw [heq]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      have h4 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ i : Fin n, p.2 i < s - p.1} :=
        measurableSet_lt
          (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      have hTeq : T = {p | 0 ≤ p.1} ∩ ({p | p.1 < s} ∩ ({p | ∀ i, 0 ≤ p.2 i} ∩ {p | ∑ i, p.2 i < s - p.1})) := by
        ext p; simp [T, openSimplex]
      rw [hTeq]
      exact h1.inter (h2.inter (h3.inter h4))
    rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
    have hslice : ∀ y : ℝ, volume (Prod.mk y ⁻¹' T) =
        (Set.Ico (0 : ℝ) s).indicator (fun y => ENNReal.ofReal ((s - y) ^ n / (n.factorial : ℝ))) y := by
      intro y
      by_cases hy : y ∈ Set.Ico (0 : ℝ) s
      · rw [Set.indicator_of_mem hy]
        have heq : Prod.mk y ⁻¹' T = openSimplex n (s - y) := by
          ext z; simp [T, hy.1, hy.2]
        rw [heq]
        exact ih (s - y) (by linarith [hy.2])
      · rw [Set.indicator_of_notMem hy]
        have heq : Prod.mk y ⁻¹' T = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
          intro h
          exact hy ⟨h.1, h.2.1⟩
        rw [heq, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ico]
    have hcont : Continuous fun y : ℝ => (s - y) ^ n / (n.factorial : ℝ) := by fun_prop
    have hintg : IntegrableOn (fun y : ℝ => (s - y) ^ n / (n.factorial : ℝ)) (Set.Ico 0 s) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hnn : ∀ y ∈ Set.Ico (0 : ℝ) s, 0 ≤ (s - y) ^ n / (n.factorial : ℝ) := fun y hy =>
      div_nonneg (pow_nonneg (by linarith [hy.2]) n) (Nat.cast_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hintg
      ((ae_restrict_iff' measurableSet_Ico).mpr (Filter.Eventually.of_forall hnn))]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.le]
    have hint : ∫ y in (0 : ℝ)..s, (s - y) ^ n / (n.factorial : ℝ) = s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u => u ^ n) s]
      simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm ((n + 1 : ℕ) : ℝ)]
      push_cast
      ring
    rw [hint]

private lemma volume_gapSet (d : ℕ) :
    volume (gapSet d) = ENNReal.ofReal ((1 : ℝ) / ((d + 1).factorial : ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
  let T : Set (ℝ × (Fin d → ℝ)) :=
    {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 ∈ openSimplex d p.1}
  have he_fst : ∀ w : Fin (d + 1) → ℝ, (e w).1 = w (Fin.last d) := fun _ => rfl
  have he_snd : ∀ (w : Fin (d + 1) → ℝ) (i : Fin d), (e w).2 i = w i.castSucc := fun w i => by
    change w ((Fin.last d).succAbove i) = w i.castSucc
    rw [Fin.succAbove_last]
  have hpre : gapSet d = e ⁻¹' T := by
    ext w
    simp only [gapSet, T, openSimplex, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc,
      Pi.le_def, Pi.zero_apply, Pi.one_apply, he_fst, he_snd]
    constructor
    · rintro ⟨⟨h0, h1⟩, hsum⟩
      have h0d : ∀ i : Fin d, 0 ≤ w i.castSucc := fun i => h0 i.castSucc
      have hsum0 : 0 ≤ ∑ i : Fin d, w i.castSucc := Finset.sum_nonneg fun i _ => h0d i
      exact ⟨by linarith, h1 (Fin.last d), h0d, hsum⟩
    · rintro ⟨ht0, ht1, hx0, hsum⟩
      refine ⟨⟨Fin.lastCases ht0.le hx0, Fin.lastCases ht1 fun i => ?_⟩, hsum⟩
      have hle : w i.castSucc ≤ ∑ j : Fin d, w j.castSucc :=
        Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
      linarith
  have hTm : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × (Fin d → ℝ) | 0 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.1 ≤ 1} :=
      measurableSet_le measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} := by
      have heq : {p : ℝ × (Fin d → ℝ) | ∀ i : Fin d, 0 ≤ p.2 i} =
          ⋂ i : Fin d, {p : ℝ × (Fin d → ℝ) | 0 ≤ p.2 i} := by ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
    have h4 : MeasurableSet {p : ℝ × (Fin d → ℝ) | ∑ i : Fin d, p.2 i < p.1} :=
      measurableSet_lt
        (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd)
        measurable_fst
    have hTeq : T = {p | 0 < p.1} ∩ ({p | p.1 ≤ 1} ∩ ({p | ∀ i, 0 ≤ p.2 i} ∩ {p | ∑ i, p.2 i < p.1})) := by
      ext p; simp [T, openSimplex]
    rw [hTeq]
    exact h1.inter (h2.inter (h3.inter h4))
  rw [hpre, hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ d / (d.factorial : ℝ))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have heq : Prod.mk t ⁻¹' T = openSimplex d t := by
        ext z; simp [T, ht.1, ht.2]
      rw [heq]
      exact volume_openSimplex d t ht.1
    · rw [Set.indicator_of_notMem ht]
      have heq : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
        intro h
        exact ht ⟨h.1, h.2.1⟩
      rw [heq, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous fun t : ℝ => t ^ d / (d.factorial : ℝ) := by fun_prop
  have hintg : IntegrableOn (fun t : ℝ => t ^ d / (d.factorial : ℝ)) (Set.Ioc 0 1) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ t ^ d / (d.factorial : ℝ) := fun t ht =>
    div_nonneg (pow_nonneg ht.1.le d) (Nat.cast_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hintg
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hnn))]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : ∫ t in (0 : ℝ)..1, t ^ d / (d.factorial : ℝ) = (1 : ℝ) / ((d + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, div_div, mul_comm ((d + 1 : ℕ) : ℝ)]
    push_cast
    ring
  rw [hint]

private lemma measurableSet_gapSet (d : ℕ) : MeasurableSet (gapSet d) := by
  have h1 : MeasurableSet (Set.Icc (0 : Fin (d + 1) → ℝ) 1) := isClosed_Icc.measurableSet
  have h2 : MeasurableSet {w : Fin (d + 1) → ℝ | ∑ i : Fin d, w i.castSucc < w (Fin.last d)} :=
    measurableSet_lt
      (Finset.measurable_sum _ fun i _ => measurable_pi_apply i.castSucc)
      (measurable_pi_apply (Fin.last d))
  exact h1.inter h2

private lemma volume_unitCube (n : ℕ) :
    volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
  have heq : Set.Icc (0 : Fin n → ℝ) 1 = Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    ext w; simp [Set.mem_Icc, Pi.le_def]
  rw [heq, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma volume_baseSet (d : ℕ) :
    volume (baseSet d) = ENNReal.ofReal (1 - (1 : ℝ) / ((d + 1).factorial : ℝ)) := by
  have hunion : baseSet d ∪ gapSet d = Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
    ext w
    simp only [Set.mem_union, baseSet, gapSet, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt (w (Fin.last d)) (∑ i : Fin d, w i.castSucc) with hle | hlt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hlt⟩
  have hdisj : Disjoint (baseSet d) (gapSet d) := by
    rw [Set.disjoint_left]
    intro w hb hg
    linarith [hb.2, hg.2]
  have hsum : volume (baseSet d) + volume (gapSet d) = 1 := by
    rw [← measure_union hdisj (measurableSet_gapSet d), hunion, volume_unitCube]
  have hfac_ge : (1 : ℝ) ≤ ((d + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (d + 1)
  have hfrac_le : (1 : ℝ) / ((d + 1).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac_ge (by linarith)
  have hfrac_nn : 0 ≤ (1 : ℝ) / ((d + 1).factorial : ℝ) := by positivity
  have hgap := volume_gapSet d
  have hadd : ENNReal.ofReal (1 - (1 : ℝ) / ((d + 1).factorial : ℝ)) +
      ENNReal.ofReal ((1 : ℝ) / ((d + 1).factorial : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hfrac_nn]
    simp
  rw [hgap, ← hadd] at hsum
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsum

/-! ### Part 2D: Computability of the system builder -/

private lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) := by
  apply Primrec.encode_iff.mp
  have h : (fun n : ℕ => Encodable.encode (Int.ofNat n)) = fun n => 2 * n := by
    funext n; rfl
  rw [h]
  exact Primrec.nat_mul.comp (Primrec.const 2) Primrec.id

private lemma primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) := by
  apply Primrec.encode_iff.mp
  have h : (fun n : ℕ => Encodable.encode (Int.negSucc n)) = fun n => 2 * n + 1 := by
    funext n; rfl
  rw [h]
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)

private lemma computable_encodeSystem (k : ℕ) (baseSys : SystemCode) (q : ℚ) :
    Computable fun e : ℕ =>
      (k + 2, ((true, true), code7 e) :: ((true, false), code8 k e) :: baseSys, q) := by
  have hcode7 : Primrec code7 := by
    unfold code7
    have hterm2 : Primrec fun e : ℕ => (Int.negSucc (e + 2), ([] : List ℕ)) :=
      Primrec.pair
        (primrec_int_negSucc.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)))
        (Primrec.const [])
    exact Primrec.list_cons.comp (Primrec.const (1, [1]))
      (Primrec.list_cons.comp hterm2 (Primrec.const []))
  have hcode8 : Primrec (code8 k) := by
    unfold code8
    have ht1 : Primrec fun e : ℕ => (Int.ofNat (3 * e + 6), ([] : List ℕ)) :=
      Primrec.pair
        (primrec_int_ofNat.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id) (Primrec.const 6)))
        (Primrec.const [])
    have ht3 : Primrec fun e : ℕ => (Int.negSucc (2 * e + 3), List.replicate (k + 1) 0 ++ [1]) :=
      Primrec.pair
        (primrec_int_negSucc.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 3)))
        (Primrec.const (List.replicate (k + 1) 0 ++ [1]))
    exact Primrec.list_cons.comp ht1
      (Primrec.list_cons.comp (Primrec.const (-3, [1]))
        (Primrec.list_cons.comp ht3
          (Primrec.const [(2, 1 :: (List.replicate k 0 ++ [1]))])))
  have hsys : Primrec fun e : ℕ =>
      ((true, true), code7 e) :: ((true, false), code8 k e) :: baseSys :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const (true, true)) hcode7)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const (true, false)) hcode8)
        (Primrec.const baseSys))
  exact (Primrec.pair (Primrec.const (k + 2)) (Primrec.pair hsys (Primrec.const q))).to_comp

/-! ### Part 2E: Modularized sheet analysis and main disproof -/

private lemma t_in_two_intervals {t : ℝ} (h : t * (4 * t - 1) * (t - 2) * (t - 3) ≤ 0) :
    (0 ≤ t ∧ t ≤ 1 / 4) ∨ (2 ≤ t ∧ t ≤ 3) := by
  by_contra hnot
  push Not at hnot
  have hmul : t * (4 * t - 1) * (t - 2) * (t - 3) = (t * (4 * t - 1)) * ((t - 2) * (t - 3)) := by ring
  rw [hmul] at h
  rcases lt_or_ge t 0 with h1 | h1
  · have a : 0 < t * (4 * t - 1) := mul_pos_of_neg_of_neg h1 (by linarith)
    have b : 0 < (t - 2) * (t - 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith [mul_pos a b]
  · have h2 : 1 / 4 < t := hnot.1 h1
    rcases lt_or_ge t 2 with h3 | h3
    · have a : 0 < t * (4 * t - 1) := mul_pos (by linarith) (by linarith)
      have b : 0 < (t - 2) * (t - 3) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith [mul_pos a b]
    · have h4 : 3 < t := hnot.2 h3
      have a : 0 < t * (4 * t - 1) := mul_pos (by linarith) (by linarith)
      have b : 0 < (t - 2) * (t - 3) := mul_pos (by linarith) (by linarith)
      linarith [mul_pos a b]

private lemma baseSet_subset_proj {k D C e : ℕ} {F : MvPolynomial (Fin (k + 1)) ℤ}
    {sys : SystemCode}
    (hsat : ∀ v : Fin (k + 2) → ℝ, (∀ c ∈ sys, satisfies (k + 2) v c) ↔ sysProp k F D C e v) :
    baseSet (k + 1) ⊆ projectedSet (k + 2) sys := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  let v : Fin (k + 2) → ℝ := Fin.lastCases (w (Fin.last (k + 1)) + 2) (fun i => w i.castSucc)
  let z : Fin (k + 2) → ℤ := Fin.lastCases 2 (fun _ => 0)
  have hv_last : v (Fin.last (k + 1)) = w (Fin.last (k + 1)) + 2 := by simp [v]
  have hv_cast : ∀ i : Fin (k + 1), v i.castSucc = w i.castSucc := fun i => by simp [v]
  refine ⟨v, (hsat v).mpr ?_, z, ?_⟩
  · have hw0 : ∀ i : Fin (k + 2), 0 ≤ w i := hw.1.1
    have hw1 : ∀ i : Fin (k + 2), w i ≤ 1 := hw.1.2
    have ht2 : 2 ≤ v (Fin.last (k + 1)) := by linarith [hw0 (Fin.last (k + 1))]
    have ht3 : v (Fin.last (k + 1)) ≤ 3 := by linarith [hw1 (Fin.last (k + 1))]
    have hBpos : 0 ≤ (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D := by
      refine pow_nonneg ?_ D
      have : 0 ≤ ∑ i : Fin (k + 1), v i.castSucc :=
        Finset.sum_nonneg fun i _ => by rw [hv_cast]; exact hw0 i.castSucc
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv_cast]
      have : (1 : ℝ) < ((e + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < e + 3)
      linarith [hw1 (0 : Fin (k + 1)).castSucc]
    · rw [hv_cast]
      have : (1 : ℝ) ≤ ((e + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e + 2)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw1 (0 : Fin (k + 1)).castSucc])
    · have hmul : v (Fin.last (k + 1)) * (4 * v (Fin.last (k + 1)) - 1) *
          (v (Fin.last (k + 1)) - 2) * (v (Fin.last (k + 1)) - 3) =
          (v (Fin.last (k + 1)) * (4 * v (Fin.last (k + 1)) - 1)) *
          ((v (Fin.last (k + 1)) - 2) * (v (Fin.last (k + 1)) - 3)) := by ring
      rw [hmul]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith) (by linarith))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · simp_rw [hv_cast, hv_last]
      linarith [hw.2]
    · have hnonneg1 : 0 ≤ 4 * (C : ℝ) * v (Fin.last (k + 1)) :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg C)) (by linarith)
      have hnonpos : 4 * (C : ℝ) * v (Fin.last (k + 1)) * (2 - v (Fin.last (k + 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnonneg1 (by linarith)
      linarith [mul_nonpos_of_nonpos_of_nonneg hnonpos hBpos]
    · have h1 : 16 * (2 - v (Fin.last (k + 1))) *
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    · intro i
      rw [hv_cast, mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (mul_nonneg (hw0 i.castSucc) (by linarith [hw1 i.castSucc]))
    · intro i
      rw [hv_cast]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw1 i.castSucc])
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [v, z]
    · simp [v, z]

private lemma root_implies_vol_gt {k e : ℕ} {P : MvPolynomial (Fin (k + 1)) ℤ}
    {sys : SystemCode}
    (hsat : ∀ v : Fin (k + 2) → ℝ, (∀ c ∈ sys, satisfies (k + 2) v c) ↔
      let F := MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
      let D := max 1 F.totalDegree
      let C := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
      sysProp k F D C e v)
    (hroot : ∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0) :
    1 - (1 : ℝ) / ((k + 2).factorial : ℝ) < (volume (projectedSet (k + 2) sys)).toReal := by
  let F : MvPolynomial (Fin (k + 1)) ℤ :=
    MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
  let D : ℕ := max 1 F.totalDegree
  let C : ℕ := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
  have hbase_sub : baseSet (k + 1) ⊆ projectedSet (k + 2) sys :=
    baseSet_subset_proj (D := D) (C := C) (e := e) (F := F) hsat
  obtain ⟨xnat, hxroot⟩ := hroot
  let znat : Fin (k + 1) → ℕ := Fin.cons (e + 2) (fun i => xnat i + 2)
  have hz_ge2 : ∀ i : Fin (k + 1), 2 ≤ znat i := fun i =>
    Fin.cases (by simp [znat]) (fun j => by simp [znat]) i
  have hFz0 : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (znat i : ℝ)) F = 0 := by
    have hFint : MvPolynomial.eval (fun i : Fin (k + 1) => (znat i : ℤ)) F = 0 := by
      dsimp only [F]
      rw [eval_bind₁_int]
      have hsub : (fun i : Fin (k + 1) =>
          MvPolynomial.eval (fun j => (znat j : ℤ)) (MvPolynomial.X i - MvPolynomial.C 2)) =
          Fin.cons (e : ℤ) (fun i => (xnat i : ℤ)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [znat]
        · simp [znat]
      rw [hsub]
      exact hxroot
    have hcast : MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (znat i : ℝ)) F =
        ((MvPolynomial.eval (fun i : Fin (k + 1) => (znat i : ℤ)) F : ℤ) : ℝ) := by
      simpa using eval₂_cast_eq_eval F (fun i => (znat i : ℤ))
    rw [hcast, hFint, Int.cast_zero]
  let Mz : ℝ := (1 + ∑ i : Fin (k + 1), ((znat i : ℝ) + 1)) ^ D
  have hMz_ge1 : 1 ≤ Mz := by
    refine one_le_pow₀ ?_
    have : 0 ≤ ∑ i : Fin (k + 1), ((znat i : ℝ) + 1) :=
      Finset.sum_nonneg fun i _ => add_nonneg (Nat.cast_nonneg _) zero_le_one
    linarith
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have h8CMz_pos : 0 < 8 * (C : ℝ) * Mz :=
    mul_pos (mul_pos (by norm_num) hC_pos) (by linarith)
  let η : ℝ := min (1 / 4) (1 / (8 * (C : ℝ) * Mz))
  have hη_pos : 0 < η := lt_min (by norm_num) (one_div_pos.mpr h8CMz_pos)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_bound : η ≤ 1 / (8 * (C : ℝ) * Mz) := min_le_right _ _
  have hd_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
  let Qbox : Set (Fin (k + 2) → ℝ) :=
    Set.pi Set.univ (Fin.lastCases (Set.Ioo (η / 2) η)
      (fun _ => Set.Ioo 0 (η / (2 * ((k + 1 : ℕ) : ℝ)))))
  have hQ_sub_W : Qbox ⊆ projectedSet (k + 2) sys := by
    intro w hw
    have hw_last : η / 2 < w (Fin.last (k + 1)) ∧ w (Fin.last (k + 1)) < η := by
      simpa [Qbox] using hw (Fin.last (k + 1)) (Set.mem_univ _)
    have hw_cast : ∀ i : Fin (k + 1),
        0 < w i.castSucc ∧ w i.castSucc < η / (2 * ((k + 1 : ℕ) : ℝ)) := fun i => by
      simpa [Qbox] using hw i.castSucc (Set.mem_univ _)
    have hη_div_le : η / (2 * ((k + 1 : ℕ) : ℝ)) ≤ η := by
      have h1 : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        linarith
      exact div_le_self hη_pos.le h1
    have hw_Icc : w ∈ Set.Icc (0 : Fin (k + 2) → ℝ) 1 := by
      constructor
      · intro i
        change (0 : ℝ) ≤ w i
        refine Fin.lastCases (by linarith [hw_last.1]) (fun j => (hw_cast j).1.le) i
      · intro i
        change w i ≤ (1 : ℝ)
        refine Fin.lastCases (by linarith [hw_last.2]) (fun j => by linarith [(hw_cast j).2]) i
    refine ⟨hw_Icc, ?_⟩
    let v : Fin (k + 2) → ℝ :=
      Fin.lastCases (w (Fin.last (k + 1))) (fun i => (znat i : ℝ) + w i.castSucc)
    let zint : Fin (k + 2) → ℤ := Fin.lastCases 0 (fun i => (znat i : ℤ))
    have hv_last : v (Fin.last (k + 1)) = w (Fin.last (k + 1)) := by simp [v]
    have hv_cast : ∀ i : Fin (k + 1), v i.castSucc = (znat i : ℝ) + w i.castSucc :=
      fun i => by simp [v]
    refine ⟨v, (hsat v).mpr ?_, zint, ?_⟩
    · have hB_le_Mz : (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D ≤ Mz := by
        refine pow_le_pow_left₀ ?_ ?_ D
        · have : 0 ≤ ∑ i : Fin (k + 1), v i.castSucc := Finset.sum_nonneg fun i _ => by
            rw [hv_cast]; linarith [Nat.cast_nonneg (α := ℝ) (znat i), (hw_cast i).1]
          linarith
        · gcongr with i _
          rw [hv_cast]
          linarith [(hw_cast i).2]
      have hB_nonneg : 0 ≤ (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D := by
        refine pow_nonneg ?_ D
        have : 0 ≤ ∑ i : Fin (k + 1), v i.castSucc := Finset.sum_nonneg fun i _ => by
          rw [hv_cast]; linarith [Nat.cast_nonneg (α := ℝ) (znat i), (hw_cast i).1]
        linarith
      have hCηMz : (C : ℝ) * η * Mz ≤ 1 / 8 := by
        have h2 := (le_div_iff₀ h8CMz_pos).mp hη_le_bound
        linarith
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hv_cast]
        simp only [znat, Fin.cons_zero]
        push_cast
        linarith [(hw_cast 0).2]
      · rw [hv_cast, hv_last]
        simp only [znat, Fin.cons_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hw_last.2]) (by linarith [(hw_cast 0).1])
      · rw [hv_last]
        have hmul : w (Fin.last (k + 1)) * (4 * w (Fin.last (k + 1)) - 1) *
            (w (Fin.last (k + 1)) - 2) * (w (Fin.last (k + 1)) - 3) =
            (w (Fin.last (k + 1)) * (4 * w (Fin.last (k + 1)) - 1)) *
            ((w (Fin.last (k + 1)) - 2) * (w (Fin.last (k + 1)) - 3)) := by ring
        rw [hmul]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith [hw_last.1]) (by linarith [hw_last.2]))
          (mul_nonneg_of_nonpos_of_nonpos (by linarith [hw_last.2]) (by linarith [hw_last.2]))
      · rw [hv_last]
        have : 0 ≤ ∑ i : Fin (k + 1), v i.castSucc := Finset.sum_nonneg fun i _ => by
          rw [hv_cast]; linarith [Nat.cast_nonneg (α := ℝ) (znat i), (hw_cast i).1]
        linarith [hw_last.2]
      · rw [hv_last]
        have h4C0 : 0 ≤ 4 * (C : ℝ) := mul_nonneg (by norm_num) hC_pos.le
        have hstep1 : 4 * (C : ℝ) * w (Fin.last (k + 1)) * (2 - w (Fin.last (k + 1))) ≤
            4 * (C : ℝ) * η * 2 := by
          have ha : 4 * (C : ℝ) * w (Fin.last (k + 1)) ≤ 4 * (C : ℝ) * η :=
            mul_le_mul_of_nonneg_left hw_last.2.le h4C0
          have hb : 2 - w (Fin.last (k + 1)) ≤ 2 := by linarith [hw_last.1]
          exact mul_le_mul ha hb (by linarith [hw_last.2]) (mul_nonneg h4C0 hη_pos.le)
        have hstep2 : 4 * (C : ℝ) * w (Fin.last (k + 1)) * (2 - w (Fin.last (k + 1))) *
            (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D ≤ (4 * (C : ℝ) * η * 2) * Mz :=
          mul_le_mul hstep1 hB_le_Mz hB_nonneg (mul_nonneg (mul_nonneg h4C0 hη_pos.le) (by norm_num))
        linarith
      · have hlip := mvPoly_lipschitz F (fun i => (znat i : ℝ)) (fun i => v i.castSucc) η
          (fun i => Nat.cast_nonneg _)
          (fun i => by rw [hv_cast]; linarith [(hw_cast i).1])
          (fun i => by rw [hv_cast]; linarith [(hw_cast i).2])
          hη_pos.le
        rw [hFz0, sub_zero] at hlip
        have hFabs : |MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F| ≤ 1 / 8 := by
          have h1 : (C : ℝ) * η * (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D ≤ (C : ℝ) * η * Mz :=
            mul_le_mul_of_nonneg_left hB_le_Mz (mul_nonneg hC_pos.le hη_pos.le)
          exact le_trans (le_trans hlip h1) hCηMz
        have hFsq : (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) ^ 2 ≤ 1 / 64 := by
          rw [← sq_abs]
          have h := mul_le_mul hFabs hFabs (abs_nonneg _) (by norm_num)
          linarith [sq (|MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F|)]
        rw [hv_last]
        have hprod := mul_le_mul (show 16 * (2 - w (Fin.last (k + 1))) ≤ 32 by linarith [hw_last.1])
          hFsq (sq_nonneg _) (by norm_num)
        linarith
      · intro i
        rw [hv_cast, hv_last, mul_assoc]
        have hz2 : (2 : ℝ) ≤ (znat i : ℝ) := by exact_mod_cast hz_ge2 i
        have h1 : ((znat i : ℝ) + w i.castSucc) * (1 - ((znat i : ℝ) + w i.castSucc)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [(hw_cast i).1]) (by linarith [(hw_cast i).1])
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hw_last.2]) h1
      · intro i
        rw [hv_cast, hv_last]
        have hz2 : (2 : ℝ) ≤ (znat i : ℝ) := by exact_mod_cast hz_ge2 i
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hw_last.2]) (by linarith [(hw_cast i).1])
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [v, zint]
      · simp [v, zint]
  have hQ_disj : Disjoint (baseSet (k + 1)) Qbox := by
    rw [Set.disjoint_left]
    intro w hb hqbox
    have hw_last : η / 2 < w (Fin.last (k + 1)) :=
      (show w (Fin.last (k + 1)) ∈ Set.Ioo (η / 2) η by
        simpa [Qbox] using hqbox (Fin.last (k + 1)) (Set.mem_univ _)).1
    have hsum_lt : ∑ i : Fin (k + 1), w i.castSucc < η / 2 := by
      have hlt : ∀ i : Fin (k + 1), w i.castSucc < η / (2 * ((k + 1 : ℕ) : ℝ)) := fun i =>
        (show w i.castSucc ∈ Set.Ioo 0 (η / (2 * ((k + 1 : ℕ) : ℝ))) by
          simpa [Qbox] using hqbox i.castSucc (Set.mem_univ _)).2
      have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      calc ∑ i : Fin (k + 1), w i.castSucc
          < ∑ _i : Fin (k + 1), (η / (2 * ((k + 1 : ℕ) : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
        _ = ((k + 1 : ℕ) : ℝ) * (η / (2 * ((k + 1 : ℕ) : ℝ))) := by simp
        _ = η / 2 := by field_simp
    linarith [hb.2]
  have hQ_meas : MeasurableSet Qbox := by
    refine MeasurableSet.univ_pi fun i => ?_
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Fin.lastCases_last]; exact measurableSet_Ioo
    · simp only [Fin.lastCases_castSucc]; exact measurableSet_Ioo
  have hQ_ne_zero : volume Qbox ≠ 0 := by
    rw [MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Fin.lastCases_last, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · simp only [Fin.lastCases_castSucc, Real.volume_Ioo, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (div_pos hη_pos (mul_pos (by norm_num) hd_pos))).ne'
  have hbase_ne_top : volume (baseSet (k + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← volume_unitCube (k + 2)]; exact measure_mono (fun w hw => hw.1))
  have hW_ne_top : volume (projectedSet (k + 2) sys) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← volume_unitCube (k + 2)]; exact measure_mono (fun w hw => hw.1))
  have hvol_gt : volume (baseSet (k + 1)) < volume (projectedSet (k + 2) sys) := by
    calc volume (baseSet (k + 1))
        < volume (baseSet (k + 1)) + volume Qbox :=
          ENNReal.lt_add_right hbase_ne_top hQ_ne_zero
      _ = volume (baseSet (k + 1) ∪ Qbox) := (measure_union hQ_disj hQ_meas).symm
      _ ≤ volume (projectedSet (k + 2) sys) :=
          measure_mono (Set.union_subset hbase_sub hQ_sub_W)
  have hbase_toReal : (volume (baseSet (k + 1))).toReal = 1 - (1 : ℝ) / ((k + 2).factorial : ℝ) := by
    rw [volume_baseSet (k + 1), ENNReal.toReal_ofReal]
    have hfac_ge : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
    have hfrac_le : (1 : ℝ) / ((k + 2).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac_ge (by linarith)
    linarith
  rw [← hbase_toReal]
  exact (ENNReal.toReal_lt_toReal hbase_ne_top hW_ne_top).mpr hvol_gt

private lemma open_witness_implies_root {k e : ℕ} {P : MvPolynomial (Fin (k + 1)) ℤ}
    {w v : Fin (k + 2) → ℝ} {z : Fin (k + 2) → ℤ}
    (hw_open : ∀ i : Fin (k + 2), 0 < w i ∧ w i < 1)
    (hgap : ∑ i : Fin (k + 1), w i.castSucc < w (Fin.last (k + 1)))
    (hvz : ∀ i : Fin (k + 2), v i - w i = (z i : ℝ))
    (hv : let F := MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
          let D := max 1 F.totalDegree
          let C := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
          sysProp k F D C e v) :
    ∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0 := by
  let F : MvPolynomial (Fin (k + 1)) ℤ :=
    MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
  let D : ℕ := max 1 F.totalDegree
  let C : ℕ := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
  rcases t_in_two_intervals hv.2.2.1 with ⟨ht0, ht14⟩ | ⟨ht2, ht3⟩
  · -- Low sheet: t ∈ [0, 1/4]
    have hzd : z (Fin.last (k + 1)) = 0 := by
      have hdiff : (z (Fin.last (k + 1)) : ℝ) = v (Fin.last (k + 1)) - w (Fin.last (k + 1)) :=
        (hvz (Fin.last (k + 1))).symm
      have hlt1 : (z (Fin.last (k + 1)) : ℝ) < 1 := by linarith [(hw_open (Fin.last (k + 1))).1]
      have hgt1 : (-1 : ℝ) < (z (Fin.last (k + 1)) : ℝ) := by linarith [(hw_open (Fin.last (k + 1))).2]
      have h1 : z (Fin.last (k + 1)) < 1 := by exact_mod_cast hlt1
      have h2 : -1 < z (Fin.last (k + 1)) := by exact_mod_cast hgt1
      omega
    have ht_eq : v (Fin.last (k + 1)) = w (Fin.last (k + 1)) := by
      have := hvz (Fin.last (k + 1))
      rw [hzd, Int.cast_zero] at this
      linarith
    have hx_ge2 : ∀ i : Fin (k + 1), 2 ≤ v i.castSucc := fun i => by
      have h3 := hv.2.2.2.2.2.2.2 i
      have hpos : 0 < 3 - 2 * v (Fin.last (k + 1)) := by linarith
      have hle0 : 2 - v i.castSucc ≤ 0 := nonpos_of_mul_nonpos_right h3 hpos
      linarith
    have hz_ge2 : ∀ i : Fin (k + 1), (2 : ℤ) ≤ z i.castSucc := fun i => by
      have hdiff : (z i.castSucc : ℝ) = v i.castSucc - w i.castSucc := (hvz i.castSucc).symm
      have hgt : (1 : ℝ) < (z i.castSucc : ℝ) := by linarith [hx_ge2 i, (hw_open i.castSucc).2]
      have h1 : (1 : ℤ) < z i.castSucc := by exact_mod_cast hgt
      omega
    have hz0_eq : z (0 : Fin (k + 1)).castSucc = (e + 2 : ℤ) := by
      have hx0_lt : v (0 : Fin (k + 1)).castSucc < ((e + 3 : ℕ) : ℝ) := by linarith [hv.1]
      have hx0_ge : ((e + 2 : ℕ) : ℝ) ≤ v (0 : Fin (k + 1)).castSucc := by
        have hpos : 0 < 3 - 2 * v (Fin.last (k + 1)) := by linarith
        have hle0 := nonpos_of_mul_nonpos_right hv.2.1 hpos
        linarith
      have hdiff : (z (0 : Fin (k + 1)).castSucc : ℝ) =
          v (0 : Fin (k + 1)).castSucc - w (0 : Fin (k + 1)).castSucc :=
        (hvz (0 : Fin (k + 1)).castSucc).symm
      have hgt : ((e + 1 : ℕ) : ℝ) < (z (0 : Fin (k + 1)).castSucc : ℝ) := by
        push_cast at hx0_ge ⊢
        linarith [(hw_open (0 : Fin (k + 1)).castSucc).2]
      have hlt : (z (0 : Fin (k + 1)).castSucc : ℝ) < ((e + 3 : ℕ) : ℝ) := by
        push_cast at hx0_lt ⊢
        linarith [(hw_open (0 : Fin (k + 1)).castSucc).1]
      have h1 : (e + 1 : ℤ) < z (0 : Fin (k + 1)).castSucc := by exact_mod_cast hgt
      have h2 : z (0 : Fin (k + 1)).castSucc < (e + 3 : ℤ) := by exact_mod_cast hlt
      omega
    have hlip := mvPoly_lipschitz F (fun i : Fin (k + 1) => (z i.castSucc : ℝ))
      (fun i : Fin (k + 1) => v i.castSucc) (v (Fin.last (k + 1)))
      (fun i => le_trans (by norm_num : (0 : ℝ) ≤ 2) (by exact_mod_cast hz_ge2 i))
      (fun i => by linarith [hvz i.castSucc, (hw_open i.castSucc).1])
      (fun i => by
        have hwi_le : w i.castSucc ≤ ∑ j : Fin (k + 1), w j.castSucc :=
          Finset.single_le_sum (fun j _ => (hw_open j.castSucc).1.le) (Finset.mem_univ i)
        linarith [hvz i.castSucc, ht_eq, hgap])
      ht0
    have hB_nonneg : 0 ≤ (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D := by
      refine pow_nonneg ?_ D
      have : 0 ≤ ∑ i : Fin (k + 1), v i.castSucc :=
        Finset.sum_nonneg fun i _ => by linarith [hx_ge2 i]
      linarith
    have hlip_le : (C : ℝ) * v (Fin.last (k + 1)) * (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D ≤ 1 / 4 := by
      have h5 := hv.2.2.2.2.1
      have hCt0 : 0 ≤ (C : ℝ) * v (Fin.last (k + 1)) * (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg C) ht0) hB_nonneg
      have hmul : 4 * (C : ℝ) * v (Fin.last (k + 1)) * (2 - v (Fin.last (k + 1))) *
          (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D =
          4 * (2 - v (Fin.last (k + 1))) *
          ((C : ℝ) * v (Fin.last (k + 1)) * (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D) := by ring
      rw [hmul] at h5
      have hge := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * (2 - v (Fin.last (k + 1))) by linarith) hCt0
      linarith
    have hFv_le : |MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F| ≤ 1 / 4 := by
      have h6 := hv.2.2.2.2.2.1
      have hsq : (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) ^ 2 ≤ 1 / 16 := by
        have hge := mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ 16 * (2 - v (Fin.last (k + 1))) by linarith)
          (sq_nonneg (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F))
        linarith
      by_contra hgt
      push Not at hgt
      have h1 := mul_lt_mul'' hgt hgt (by norm_num) (by norm_num)
      rw [← sq, ← sq, sq_abs] at h1
      linarith
    have hFz_lt1 : |MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (z i.castSucc : ℝ)) F| < 1 := by
      have htri := abs_sub_le (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => (z i.castSucc : ℝ)) F)
        (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) 0
      simp only [sub_zero] at htri
      rw [abs_sub_comm] at htri
      linarith
    have hFz_int : MvPolynomial.eval (fun i : Fin (k + 1) => z i.castSucc) F = 0 := by
      rw [eval₂_cast_eq_eval] at hFz_lt1
      have habs_lt : |(MvPolynomial.eval (fun i : Fin (k + 1) => z i.castSucc) F)| < 1 := by
        exact_mod_cast hFz_lt1
      exact Int.abs_lt_one_iff.mp habs_lt
    refine ⟨fun i : Fin k => (z i.succ.castSucc - 2).toNat, ?_⟩
    dsimp only [F] at hFz_int
    rw [eval_bind₁_int] at hFz_int
    have heq_arg : (fun i : Fin (k + 1) =>
        MvPolynomial.eval (fun j => z j.castSucc) (MvPolynomial.X i - MvPolynomial.C 2)) =
        Fin.cons (e : ℤ) (fun i => ((z i.succ.castSucc - 2).toNat : ℤ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        rw [hz0_eq]
        ring
      · simp only [Fin.cons_succ, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
        have hj2 : 0 ≤ z j.succ.castSucc - 2 := by linarith [hz_ge2 j.succ]
        exact (Int.toNat_of_nonneg hj2).symm
    rw [heq_arg] at hFz_int
    exact hFz_int
  · -- High sheet: t ∈ [2, 3], contradicts hgap
    exfalso
    have hzd : z (Fin.last (k + 1)) = 2 := by
      have hdiff : (z (Fin.last (k + 1)) : ℝ) = v (Fin.last (k + 1)) - w (Fin.last (k + 1)) :=
        (hvz (Fin.last (k + 1))).symm
      have hgt : (1 : ℝ) < (z (Fin.last (k + 1)) : ℝ) := by linarith [(hw_open (Fin.last (k + 1))).2]
      have hlt : (z (Fin.last (k + 1)) : ℝ) < 3 := by linarith [(hw_open (Fin.last (k + 1))).1]
      have h1 : (1 : ℤ) < z (Fin.last (k + 1)) := by exact_mod_cast hgt
      have h2 : z (Fin.last (k + 1)) < 3 := by exact_mod_cast hlt
      omega
    have ht_eq : v (Fin.last (k + 1)) - 2 = w (Fin.last (k + 1)) := by
      have := hvz (Fin.last (k + 1))
      rw [hzd] at this
      push_cast at this
      linarith
    have hx_eq : ∀ i : Fin (k + 1), v i.castSucc = w i.castSucc := fun i => by
      have h2 := hv.2.2.2.2.2.2.1 i
      rw [mul_assoc] at h2
      have hprod : 0 ≤ v i.castSucc * (1 - v i.castSucc) :=
        nonneg_of_mul_nonpos_right h2 (by linarith)
      have hx0 : 0 ≤ v i.castSucc := by
        by_contra hlt
        push Not at hlt
        linarith [mul_neg_of_neg_of_pos hlt (by linarith : 0 < 1 - v i.castSucc)]
      have hx1 : v i.castSucc ≤ 1 := by
        by_contra hgt
        push Not at hgt
        linarith [mul_neg_of_pos_of_neg (by linarith : 0 < v i.castSucc) (by linarith : 1 - v i.castSucc < 0)]
      have hdiff : (z i.castSucc : ℝ) = v i.castSucc - w i.castSucc := (hvz i.castSucc).symm
      have hgt : (-1 : ℝ) < (z i.castSucc : ℝ) := by linarith [(hw_open i.castSucc).2]
      have hlt : (z i.castSucc : ℝ) < 1 := by linarith [(hw_open i.castSucc).1]
      have h1 : -1 < z i.castSucc := by exact_mod_cast hgt
      have h2' : z i.castSucc < 1 := by exact_mod_cast hlt
      have hzi : z i.castSucc = 0 := by omega
      have := hvz i.castSucc
      rw [hzi, Int.cast_zero] at this
      linarith
    have h4 := hv.2.2.2.1
    simp_rw [hx_eq] at h4
    linarith

private lemma vol_gt_implies_root {k e : ℕ} {P : MvPolynomial (Fin (k + 1)) ℤ}
    {sys : SystemCode}
    (hsat : ∀ v : Fin (k + 2) → ℝ, (∀ c ∈ sys, satisfies (k + 2) v c) ↔
      let F := MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
      let D := max 1 F.totalDegree
      let C := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
      sysProp k F D C e v)
    (hgt : 1 - (1 : ℝ) / ((k + 2).factorial : ℝ) < (volume (projectedSet (k + 2) sys)).toReal) :
    ∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0 := by
  by_contra hno_root
  let openCube : Set (Fin (k + 2) → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1
  have hW_sub : projectedSet (k + 2) sys ⊆
      baseSet (k + 1) ∪ (Set.Icc (0 : Fin (k + 2) → ℝ) 1 \ openCube) := by
    intro w hw
    by_cases hO : w ∈ openCube
    · left
      refine ⟨hw.1, ?_⟩
      by_contra hgap_not
      push Not at hgap_not
      obtain ⟨v, hvsat, z, hvz⟩ := hw.2
      exact hno_root (open_witness_implies_root (fun i => hO i (Set.mem_univ i))
        hgap_not hvz ((hsat v).mp hvsat))
    · exact Or.inr ⟨hw.1, hO⟩
  have hnull : volume (Set.Icc (0 : Fin (k + 2) → ℝ) 1 \ openCube) = 0 := by
    have hsub : openCube ⊆ Set.Icc (0 : Fin (k + 2) → ℝ) 1 := by
      intro w hw
      exact ⟨fun i => (hw i (Set.mem_univ i)).1.le, fun i => (hw i (Set.mem_univ i)).2.le⟩
    have hOmeas : MeasurableSet openCube := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have hOvol : volume openCube = 1 := by
      rw [MeasureTheory.volume_pi_pi]
      simp [Real.volume_Ioo]
    rw [measure_sdiff hsub hOmeas.nullMeasurableSet (by rw [hOvol]; exact ENNReal.one_ne_top),
      volume_unitCube, hOvol, tsub_self]
  have hvol_le : volume (projectedSet (k + 2) sys) ≤ volume (baseSet (k + 1)) := by
    calc volume (projectedSet (k + 2) sys)
        ≤ volume (baseSet (k + 1) ∪ (Set.Icc (0 : Fin (k + 2) → ℝ) 1 \ openCube)) := measure_mono hW_sub
      _ ≤ volume (baseSet (k + 1)) + volume (Set.Icc (0 : Fin (k + 2) → ℝ) 1 \ openCube) :=
          measure_union_le _ _
      _ = volume (baseSet (k + 1)) := by rw [hnull, add_zero]
  have hbase_ne_top : volume (baseSet (k + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [← volume_unitCube (k + 2)]; exact measure_mono (fun w hw => hw.1))
  have hbase_toReal : (volume (baseSet (k + 1))).toReal = 1 - (1 : ℝ) / ((k + 2).factorial : ℝ) := by
    rw [volume_baseSet (k + 1), ENNReal.toReal_ofReal]
    have hfac_ge : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 2)
    have hfrac_le : (1 : ℝ) / ((k + 2).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hfac_ge (by linarith)
    linarith
  have hle_real : (volume (projectedSet (k + 2) sys)).toReal ≤ 1 - (1 : ℝ) / ((k + 2).factorial : ℝ) := by
    rw [← hbase_toReal]
    exact ENNReal.toReal_mono hbase_ne_top hvol_le
  linarith

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_101044.main) := by
  rintro ⟨algorithm, halg, hspec⟩
  obtain ⟨k, P, hP_undec⟩ := exists_undecidable_dioph
  let F : MvPolynomial (Fin (k + 1)) ℤ :=
    MvPolynomial.bind₁ (fun i : Fin (k + 1) => MvPolynomial.X i - MvPolynomial.C 2) P
  let D : ℕ := max 1 F.totalDegree
  let C : ℕ := 1 + D * ∑ m ∈ F.support, (MvPolynomial.coeff m F).natAbs
  let Xt : MvPolynomial (Fin (k + 2)) ℤ := MvPolynomial.X (Fin.last (k + 1))
  let Xi : Fin (k + 1) → MvPolynomial (Fin (k + 2)) ℤ := fun i => MvPolynomial.X i.castSucc
  let F_ext : MvPolynomial (Fin (k + 2)) ℤ := MvPolynomial.rename Fin.castSucc F
  let B_poly : MvPolynomial (Fin (k + 2)) ℤ := (1 + ∑ i : Fin (k + 1), Xi i) ^ D
  let p1 : MvPolynomial (Fin (k + 2)) ℤ := Xt * (4 * Xt - 1) * (Xt - 2) * (Xt - 3)
  let p2 : Fin (k + 1) → MvPolynomial (Fin (k + 2)) ℤ := fun i => (3 - 2 * Xt) * Xi i * (1 - Xi i)
  let p3 : Fin (k + 1) → MvPolynomial (Fin (k + 2)) ℤ := fun i => (3 - 2 * Xt) * (2 - Xi i)
  let p4 : MvPolynomial (Fin (k + 2)) ℤ := Xt - 2 - ∑ i : Fin (k + 1), Xi i
  let p5 : MvPolynomial (Fin (k + 2)) ℤ := 4 * MvPolynomial.C (C : ℤ) * Xt * (2 - Xt) * B_poly - 1
  let p6 : MvPolynomial (Fin (k + 2)) ℤ := 16 * (2 - Xt) * F_ext ^ 2 - 1
  obtain ⟨c1, hc1⟩ := exists_polyCode (k + 2) p1
  have hc2ex : ∀ i : Fin (k + 1), ∃ c : PolynomialCode, decodePolynomial (k + 2) c = p2 i :=
    fun i => exists_polyCode (k + 2) (p2 i)
  choose c2 hc2 using hc2ex
  have hc3ex : ∀ i : Fin (k + 1), ∃ c : PolynomialCode, decodePolynomial (k + 2) c = p3 i :=
    fun i => exists_polyCode (k + 2) (p3 i)
  choose c3 hc3 using hc3ex
  obtain ⟨c4, hc4⟩ := exists_polyCode (k + 2) p4
  obtain ⟨c5, hc5⟩ := exists_polyCode (k + 2) p5
  obtain ⟨c6, hc6⟩ := exists_polyCode (k + 2) p6
  let baseSys : SystemCode :=
    [((true, false), c1), ((true, false), c4), ((true, false), c5), ((true, false), c6)] ++
    (List.finRange (k + 1)).map (fun i => ((true, false), c2 i)) ++
    (List.finRange (k + 1)).map (fun i => ((true, false), c3 i))
  let sys : ℕ → SystemCode := fun e =>
    ((true, true), code7 e) :: ((true, false), code8 k e) :: baseSys
  let q : ℚ := 1 - 1 / ((k + 2).factorial : ℚ)
  have hsat : ∀ (e : ℕ) (v : Fin (k + 2) → ℝ),
      (∀ c ∈ sys e, satisfies (k + 2) v c) ↔ sysProp k F D C e v := by
    intro e v
    have hevalF : MvPolynomial.eval₂ (Int.castRingHom ℝ) v F_ext =
        MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i : Fin (k + 1) => v i.castSucc) F := by
      dsimp only [F_ext]
      rw [MvPolynomial.eval₂_rename]
      rfl
    have hevalB : MvPolynomial.eval₂ (Int.castRingHom ℝ) v B_poly =
        (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D := by
      simp only [B_poly, Xi, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, MvPolynomial.eval₂_one,
        MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X]
    have hp1 : MvPolynomial.eval₂ (Int.castRingHom ℝ) v p1 =
        v (Fin.last (k + 1)) * (4 * v (Fin.last (k + 1)) - 1) *
          (v (Fin.last (k + 1)) - 2) * (v (Fin.last (k + 1)) - 3) := by
      simp [p1, Xt]
    have hp2 : ∀ i : Fin (k + 1), MvPolynomial.eval₂ (Int.castRingHom ℝ) v (p2 i) =
        (3 - 2 * v (Fin.last (k + 1))) * v i.castSucc * (1 - v i.castSucc) := fun i => by
      simp [p2, Xt, Xi]
    have hp3 : ∀ i : Fin (k + 1), MvPolynomial.eval₂ (Int.castRingHom ℝ) v (p3 i) =
        (3 - 2 * v (Fin.last (k + 1))) * (2 - v i.castSucc) := fun i => by
      simp [p3, Xt, Xi]
    have hp4 : MvPolynomial.eval₂ (Int.castRingHom ℝ) v p4 =
        v (Fin.last (k + 1)) - 2 - ∑ i : Fin (k + 1), v i.castSucc := by
      simp [p4, Xt, Xi]
    have hp5 : MvPolynomial.eval₂ (Int.castRingHom ℝ) v p5 =
        4 * (C : ℝ) * v (Fin.last (k + 1)) * (2 - v (Fin.last (k + 1))) *
          (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D - 1 := by
      simp [p5, Xt, hevalB]
    have hp6 : MvPolynomial.eval₂ (Int.castRingHom ℝ) v p6 =
        16 * (2 - v (Fin.last (k + 1))) *
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) ^ 2 - 1 := by
      simp [p6, Xt, hevalF]
    have h0eq : v (0 : Fin (k + 2)) = v (0 : Fin (k + 1)).castSucc := rfl
    have hs7 : satisfies (k + 2) v ((true, true), code7 e) ↔
        v (0 : Fin (k + 1)).castSucc - ((e + 3 : ℕ) : ℝ) < 0 := by
      simp [satisfies, eval_decode_code7, h0eq]
    have hs8 : satisfies (k + 2) v ((true, false), code8 k e) ↔
        (3 - 2 * v (Fin.last (k + 1))) * (((e + 2 : ℕ) : ℝ) - v (0 : Fin (k + 1)).castSucc) ≤ 0 := by
      simp [satisfies, eval_decode_code8, h0eq]
    have hs1 : satisfies (k + 2) v ((true, false), c1) ↔
        v (Fin.last (k + 1)) * (4 * v (Fin.last (k + 1)) - 1) *
          (v (Fin.last (k + 1)) - 2) * (v (Fin.last (k + 1)) - 3) ≤ 0 := by
      simp [satisfies, hc1, hp1]
    have hs4 : satisfies (k + 2) v ((true, false), c4) ↔
        v (Fin.last (k + 1)) - 2 - ∑ i : Fin (k + 1), v i.castSucc ≤ 0 := by
      simp [satisfies, hc4, hp4]
    have hs5 : satisfies (k + 2) v ((true, false), c5) ↔
        4 * (C : ℝ) * v (Fin.last (k + 1)) * (2 - v (Fin.last (k + 1))) *
          (1 + ∑ i : Fin (k + 1), v i.castSucc) ^ D - 1 ≤ 0 := by
      simp [satisfies, hc5, hp5]
    have hs6 : satisfies (k + 2) v ((true, false), c6) ↔
        16 * (2 - v (Fin.last (k + 1))) *
          (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => v i.castSucc) F) ^ 2 - 1 ≤ 0 := by
      simp [satisfies, hc6, hp6]
    have hs2 : ∀ i : Fin (k + 1), satisfies (k + 2) v ((true, false), c2 i) ↔
        (3 - 2 * v (Fin.last (k + 1))) * v i.castSucc * (1 - v i.castSucc) ≤ 0 := fun i => by
      simp [satisfies, hc2, hp2]
    have hs3 : ∀ i : Fin (k + 1), satisfies (k + 2) v ((true, false), c3 i) ↔
        (3 - 2 * v (Fin.last (k + 1))) * (2 - v i.castSucc) ≤ 0 := fun i => by
      simp [satisfies, hc3, hp3]
    constructor
    · intro h
      refine ⟨hs7.mp (h _ (by simp [sys])),
        hs8.mp (h _ (by simp [sys])),
        hs1.mp (h _ (by simp [sys, baseSys])),
        hs4.mp (h _ (by simp [sys, baseSys])),
        hs5.mp (h _ (by simp [sys, baseSys])),
        hs6.mp (h _ (by simp [sys, baseSys])),
        fun i => hs2 i |>.mp (h _ (by simp [sys, baseSys])),
        fun i => hs3 i |>.mp (h _ (by simp [sys, baseSys]))⟩
    · rintro ⟨h7, h8, h1, h4, h5, h6, h2, h3⟩ c hc
      simp only [sys, baseSys, List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange,
        true_and, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | (((rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hs7.mpr h7
      · exact hs8.mpr h8
      · exact hs1.mpr h1
      · exact hs4.mpr h4
      · exact hs5.mpr h5
      · exact hs6.mpr h6
      · exact (hs2 i).mpr (h2 i)
      · exact (hs3 i).mpr (h3 i)
  apply hP_undec
  let enc : ℕ → ℕ × SystemCode × ℚ := fun e => (k + 2, sys e, q)
  have henc : Computable enc := computable_encodeSystem k baseSys q
  have hdecide_alg : Computable fun e : ℕ => decide (algorithm (enc e) = some false) := by
    have hcomp : Computable fun e : ℕ => algorithm (enc e) := halg.comp henc
    have hbeq : Computable fun o : Option Bool => decide (o = some false) := by
      have h1 : Primrec fun o : Option Bool =>
          Option.casesOn (motive := fun _ => Bool) o false (fun b => !b) :=
        Primrec.option_casesOn Primrec.id (Primrec.const false)
          (Primrec.not.comp Primrec.snd).to₂
      refine h1.to_comp.of_eq fun o => ?_
      cases o with
      | none => rfl
      | some b => cases b <;> rfl
    exact hbeq.comp hcomp
  have hiff : ∀ e : ℕ,
      (∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0) ↔
        algorithm (enc e) = some false := by
    intro e
    have hq_real : (q : ℝ) = 1 - (1 : ℝ) / ((k + 2).factorial : ℝ) := by simp [q]
    have hroot_iff :
        (∃ x : Fin k → ℕ, MvPolynomial.eval (Fin.cons (e : ℤ) (fun i => (x i : ℤ))) P = 0) ↔
          (q : ℝ) < (volume (projectedSet (k + 2) (sys e))).toReal := by
      rw [hq_real]
      exact ⟨root_implies_vol_gt (hsat e), vol_gt_implies_root (hsat e)⟩
    rw [hroot_iff]
    have hs := hspec (k + 2) (sys e) q
    dsimp only [enc] at hs ⊢
    cases ha : algorithm (k + 2, sys e, q) with
    | none =>
      rw [ha] at hs
      simp only [reduceCtorEq, iff_false]
      linarith
    | some b =>
      cases b with
      | true =>
        rw [ha] at hs
        simp only [Option.some.injEq, Bool.true_eq_false, iff_false]
        linarith
      | false =>
        rw [ha] at hs
        simp only [iff_true]
        exact hs
  refine ⟨fun e => decidable_of_iff _ (hiff e).symm, ?_⟩
  refine hdecide_alg.of_eq fun e => ?_
  simp only [decide_eq_decide]
  exact (hiff e).symm

end OMA.P_mo_101044

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101044.main) :=
  OMA.P_mo_101044.disproof_main
