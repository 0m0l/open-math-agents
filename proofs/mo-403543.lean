import OMAStatements.S_mo_403543
import Mathlib

namespace OMA.W273

open OMA.S_mo_403543

theorem step_zero (s : EEAState) (h : s.rCurr = 0) : eeaStep s = s := by
  simp [eeaStep, h]

theorem step_pos (s : EEAState) (h : s.rCurr ≠ 0) :
    eeaStep s = ⟨s.rCurr, s.rPrev % s.rCurr, s.tCurr,
      s.tPrev - (Nat.cast (s.rPrev / s.rCurr) : ℤ) * s.tCurr⟩ := by
  simp [eeaStep, h]

def Inv (M u : ℕ) (s : EEAState) : Prop :=
  ((M : ℤ) ∣ s.tPrev * u - s.rPrev) ∧ ((M : ℤ) ∣ s.tCurr * u - s.rCurr) ∧
  (s.tPrev * s.rCurr - s.tCurr * s.rPrev = M ∨ s.tPrev * s.rCurr - s.tCurr * s.rPrev = -M) ∧
  s.tPrev * s.tCurr ≤ 0 ∧
  ∀ a b : ℤ, (M : ℤ) ∣ a - b * u →
    ∃ x y : ℤ, a = x * s.rPrev + y * s.rCurr ∧ b = x * s.tPrev + y * s.tCurr

theorem inv_step (M u : ℕ) (s : EEAState) (h : Inv M u s) : Inv M u (eeaStep s) := by
  by_cases h0 : s.rCurr = 0
  · rw [step_zero s h0]
    exact h
  · rw [step_pos s h0]
    obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, h3, h4, h5⟩ := h
    have hm : (s.rPrev : ℤ) =
        s.rCurr * (Nat.cast (s.rPrev / s.rCurr) : ℤ) + (Nat.cast (s.rPrev % s.rCurr) : ℤ) := by
      have := (Nat.div_add_mod s.rPrev s.rCurr).symm
      rw [← Nat.cast_mul, ← Nat.cast_add]
      exact congrArg Nat.cast this
    have hq0 : (0 : ℤ) ≤ (Nat.cast (s.rPrev / s.rCurr) : ℤ) := Int.natCast_nonneg _
    unfold Inv
    dsimp only
    generalize (Nat.cast (s.rPrev / s.rCurr) : ℤ) = q at hm hq0 ⊢
    generalize (Nat.cast (s.rPrev % s.rCurr) : ℤ) = m at hm ⊢
    refine ⟨⟨c2, h2⟩, ⟨c1 - q * c2, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination h1 - q * h2 + hm
    · rcases h3 with h3 | h3
      · right
        linear_combination (-1) * h3 - s.tCurr * hm
      · left
        linear_combination (-1) * h3 - s.tCurr * hm
    · nlinarith [mul_nonneg hq0 (mul_self_nonneg s.tCurr), h4]
    · intro a b hab
      obtain ⟨x, y, ha, hb⟩ := h5 a b hab
      refine ⟨x * q + y, x, ?_, ?_⟩
      · linear_combination ha + x * hm
      · linear_combination hb

theorem inv_iter (M u : ℕ) : ∀ k, Inv M u (eeaIter M u k)
  | 0 => by
    unfold Inv eeaIter
    dsimp only
    refine ⟨⟨-1, by ring⟩, ⟨0, by ring⟩, Or.inr (by ring), by norm_num, ?_⟩
    rintro a b ⟨c, hc⟩
    exact ⟨c, b, by linear_combination hc, by ring⟩
  | k + 1 => inv_step M u _ (inv_iter M u k)

theorem half_step (s : EEAState) : 2 * (eeaStep (eeaStep s)).rCurr ≤ s.rCurr := by
  by_cases h0 : s.rCurr = 0
  · rw [step_zero s h0, step_zero s h0]
    omega
  · rw [step_pos s h0]
    by_cases h1 : s.rPrev % s.rCurr = 0
    · rw [step_zero _ h1]
      dsimp only
      omega
    · rw [step_pos _ h1]
      dsimp only
      have hlt : s.rPrev % s.rCurr < s.rCurr := Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      have h2 : s.rCurr % (s.rPrev % s.rCurr) < s.rPrev % s.rCurr :=
        Nat.mod_lt _ (Nat.pos_of_ne_zero h1)
      have h3 := Nat.div_add_mod s.rCurr (s.rPrev % s.rCurr)
      have h4 : 0 < s.rCurr / (s.rPrev % s.rCurr) :=
        Nat.div_pos hlt.le (Nat.pos_of_ne_zero h1)
      have h5 : s.rPrev % s.rCurr ≤ (s.rPrev % s.rCurr) * (s.rCurr / (s.rPrev % s.rCurr)) :=
        Nat.le_mul_of_pos_right _ h4
      omega

theorem half_iter (M u : ℕ) : ∀ j, (eeaIter M u (2 * j + 1)).rCurr * 2 ^ j ≤ (eeaIter M u 1).rCurr
  | 0 => by simp
  | j + 1 => by
    have h1 := half_iter M u j
    have h2 : eeaIter M u (2 * (j + 1) + 1) = eeaStep (eeaStep (eeaIter M u (2 * j + 1))) := rfl
    have h3 := half_step (eeaIter M u (2 * j + 1))
    rw [h2, pow_succ]
    calc (eeaStep (eeaStep (eeaIter M u (2 * j + 1)))).rCurr * (2 ^ j * 2)
        = (2 * (eeaStep (eeaStep (eeaIter M u (2 * j + 1)))).rCurr) * 2 ^ j := by ring
      _ ≤ (eeaIter M u (2 * j + 1)).rCurr * 2 ^ j := Nat.mul_le_mul_right _ h3
      _ ≤ _ := h1

theorem term_zero (M u : ℕ) (hu : u < M) : eeaR M u (2 * Nat.log 2 M + 2) = 0 := by
  have h1 := half_iter M u (Nat.log 2 M)
  have h2 : 2 * (eeaIter M u 1).rCurr < M := by
    have h3 : eeaIter M u 1 = eeaStep ⟨M, u, 0, 1⟩ := rfl
    rw [h3]
    by_cases h0 : u = 0
    · rw [step_zero _ h0]
      dsimp only
      omega
    · rw [step_pos _ h0]
      dsimp only
      have h4 : M % u < u := Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      have h5 := Nat.div_add_mod M u
      have h6 : 0 < M / u := Nat.div_pos hu.le (Nat.pos_of_ne_zero h0)
      have h7 : u ≤ u * (M / u) := Nat.le_mul_of_pos_right _ h6
      omega
  have h3 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  rw [pow_succ] at h3
  have h4 : eeaR M u (2 * Nat.log 2 M + 2) = (eeaIter M u (2 * Nat.log 2 M + 1)).rCurr := rfl
  rw [h4]
  by_contra hne
  have h5 : 1 ≤ (eeaIter M u (2 * Nat.log 2 M + 1)).rCurr := Nat.one_le_iff_ne_zero.2 hne
  have h6 : 2 ^ Nat.log 2 M ≤ (eeaIter M u (2 * Nat.log 2 M + 1)).rCurr * 2 ^ Nat.log 2 M :=
    Nat.le_mul_of_pos_left _ h5
  omega

theorem firstLe (M u A : ℕ) : ∀ fuel k,
    k ≤ eeaFirstLeAux M u A k fuel ∧ eeaFirstLeAux M u A k fuel ≤ k + fuel ∧
    (∀ i, k ≤ i → i < eeaFirstLeAux M u A k fuel → A < eeaR M u i) ∧
    (eeaFirstLeAux M u A k fuel < k + fuel → eeaR M u (eeaFirstLeAux M u A k fuel) ≤ A)
  | 0, k => by
    simp [eeaFirstLeAux]
    intro i h1 h2
    omega
  | fuel + 1, k => by
    by_cases h : eeaR M u k ≤ A
    · have h1 : eeaFirstLeAux M u A k (fuel + 1) = k := by simp [eeaFirstLeAux, h]
      rw [h1]
      refine ⟨le_rfl, by omega, ?_, fun _ => h⟩
      intro i h2 h3
      omega
    · have h1 : eeaFirstLeAux M u A k (fuel + 1) = eeaFirstLeAux M u A (k + 1) fuel := by
        simp [eeaFirstLeAux, h]
      rw [h1]
      obtain ⟨h2, h3, h4, h5⟩ := firstLe M u A fuel (k + 1)
      refine ⟨by omega, by omega, ?_, fun h6 => h5 (by omega)⟩
      intro i h6 h7
      by_cases h8 : i = k
      · rw [h8]
        omega
      · exact h4 i (by omega) h7

theorem claim1_int (x y rP rC tP tC a b A : ℤ) (ha : a = x * rP + y * rC)
    (hbx : b = x * tP + y * tC) (hC0 : 0 ≤ rC) (hP : A < rP) (ha1 : -A ≤ a) (ha2 : a ≤ A)
    (hb : 0 < b) (h4 : tP * tC ≤ 0) : |tC| ≤ b := by
  have hrP : 0 < rP := by linarith
  rw [abs_le]
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hy : 0 < y := by
      by_contra hy
      push Not at hy
      have p1 := mul_nonpos_of_nonpos_of_nonneg hy hC0
      have p2 := mul_nonpos_of_nonpos_of_nonneg (by linarith : x + 1 ≤ 0) hrP.le
      linarith
    rcases lt_trichotomy tC 0 with ht | ht | ht
    · exfalso
      have htP : 0 ≤ tP := by
        by_contra hh
        push Not at hh
        linarith [mul_pos_of_neg_of_neg hh ht]
      have p1 := mul_nonpos_of_nonpos_of_nonneg hx.le htP
      have p2 := mul_neg_of_pos_of_neg hy ht
      linarith
    · subst ht
      constructor <;> linarith
    · have htP : tP ≤ 0 := by
        by_contra hh
        push Not at hh
        linarith [mul_pos hh ht]
      have p1 := mul_nonneg_of_nonpos_of_nonpos hx.le htP
      have p2 := mul_nonneg (by linarith : (0 : ℤ) ≤ y - 1) ht.le
      constructor <;> linarith
  · subst hx
    have hby : b = y * tC := by linarith
    have h6 : |b| = |y| * |tC| := by rw [hby, abs_mul]
    rw [abs_of_pos hb] at h6
    have hy0 : y ≠ 0 := by
      rintro rfl
      linarith
    have h7 : 1 ≤ |y| := Int.one_le_abs hy0
    rw [← abs_le]
    have p1 := mul_nonneg (by linarith : (0 : ℤ) ≤ |y| - 1) (abs_nonneg tC)
    linarith
  · have hy : y < 0 := by
      by_contra hy
      push Not at hy
      have p1 := mul_nonneg hy hC0
      have p2 := mul_nonneg (by linarith : (0 : ℤ) ≤ x - 1) hrP.le
      linarith
    rcases lt_trichotomy tC 0 with ht | ht | ht
    · have htP : 0 ≤ tP := by
        by_contra hh
        push Not at hh
        linarith [mul_pos_of_neg_of_neg hh ht]
      have p1 := mul_nonneg hx.le htP
      have p2 := mul_nonneg_of_nonpos_of_nonpos (by linarith : y + 1 ≤ 0) ht.le
      constructor <;> linarith
    · subst ht
      constructor <;> linarith
    · exfalso
      have htP : tP ≤ 0 := by
        by_contra hh
        push Not at hh
        linarith [mul_pos hh ht]
      have p1 := mul_nonpos_of_nonneg_of_nonpos hx.le htP
      have p2 := mul_neg_of_neg_of_pos hy ht
      linarith

theorem core_int (M u rC rP tC tP a b A B c c2 x y : ℤ) (ha : a = x * rP + y * rC)
    (hbx : b = x * tP + y * tC) (hC0 : 0 ≤ rC) (hC : rC ≤ A) (hP : A < rP) (haabs : |a| ≤ A)
    (hb : 0 < b) (hbB : b ≤ B) (h4 : tP * tC ≤ 0)
    (h3 : tP * rC - tC * rP = M ∨ tP * rC - tC * rP = -M) (hAB : 2 * A * B < M)
    (hc : a - b * u = M * c) (h2 : tC * u - rC = M * c2) :
    a = y * rC ∧ b = y * tC ∧ a * tC - b * rC = 0 := by
  obtain ⟨ha1, ha2⟩ := abs_le.1 haabs
  have claim1 := claim1_int x y rP rC tP tC a b A ha hbx hC0 hP ha1 ha2 hb h4
  have hA0 : (0 : ℤ) ≤ A := by linarith
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have claim2 : a * tC - b * rC = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := M)
    · exact ⟨c * tC + b * c2, by linear_combination tC * hc + b * h2⟩
    · have h6 : |a * tC| ≤ A * B := by
        rw [abs_mul]
        exact mul_le_mul haabs (claim1.trans hbB) (abs_nonneg _) hA0
      have h7 : |b * rC| ≤ B * A := by
        rw [abs_mul, abs_of_pos hb, abs_of_nonneg hC0]
        exact mul_le_mul hbB hC hC0 hB0
      have h9 := abs_sub (a * tC) (b * rC)
      linarith
  have hdet : rP * tC - tP * rC ≠ 0 := by
    have hM : (0 : ℤ) < M := by
      have := mul_nonneg hA0 hB0
      linarith
    rcases h3 with h3 | h3 <;> intro h <;> linarith
  have hx0 : x = 0 := by
    have h6 : x * (rP * tC - tP * rC) = 0 := by
      linear_combination claim2 - tC * ha + rC * hbx
    rcases mul_eq_zero.1 h6 with h | h
    · exact h
    · exact absurd h hdet
  subst hx0
  exact ⟨by linarith, by linarith, claim2⟩

theorem core (M u A B : ℕ) (a : ℤ) (b : ℕ) (s : EEAState) (hinv : Inv M u s)
    (hC : s.rCurr ≤ A) (hP : A < s.rPrev) (hAB : 2 * A * B < M) (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (haA : a.natAbs ≤ A) (hbB : b ≤ B)
    (hmod : (M : ℤ) ∣ a - b * u) :
    s.rCurr = a.natAbs ∧ s.tCurr.natAbs = b ∧ a * s.tCurr = b * s.rCurr := by
  obtain ⟨-, ⟨c2, h2⟩, h3, h4, h5⟩ := hinv
  obtain ⟨x, y, ha, hbx⟩ := h5 a b hmod
  obtain ⟨c, hc⟩ := hmod
  have haabs : |a| ≤ (A : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast haA
  obtain ⟨ha', hb2, claim2⟩ := core_int M u s.rCurr s.rPrev s.tCurr s.tPrev a b A B c c2 x y ha hbx
    (Int.natCast_nonneg _) (by exact_mod_cast hC) (by exact_mod_cast hP) haabs
    (by exact_mod_cast hb) (by exact_mod_cast hbB) h4 h3 (by exact_mod_cast hAB) hc h2
  have hy1 : y.natAbs = 1 := by
    have h6 : y.natAbs ∣ a.natAbs := by
      rw [ha', Int.natAbs_mul]
      exact dvd_mul_right _ _
    have h7 : y.natAbs ∣ b := by
      have h8 : b = (y * s.tCurr).natAbs := by rw [← hb2, Int.natAbs_natCast]
      rw [h8, Int.natAbs_mul]
      exact dvd_mul_right _ _
    exact Nat.eq_one_of_dvd_coprimes hcop h6 h7
  have hy2 : y = 1 ∨ y = -1 := by omega
  have h10 : a * s.tCurr = b * s.rCurr := by linear_combination claim2
  rcases hy2 with rfl | rfl
  · rw [one_mul] at ha' hb2
    refine ⟨?_, ?_, h10⟩
    · rw [ha', Int.natAbs_natCast]
    · rw [← hb2, Int.natAbs_natCast]
  · refine ⟨?_, ?_, h10⟩
    · rw [ha', Int.natAbs_mul]
      simp
    · have h11 : s.tCurr = -(b : ℤ) := by linarith
      rw [h11, Int.natAbs_neg, Int.natAbs_natCast]

theorem wang (M u A B : ℕ) (a : ℤ) (b : ℕ) (hu : u < M) (hAB : 2 * A * B < M) (hb : 0 < b)
    (hcop : Nat.Coprime a.natAbs b) (haA : a.natAbs ≤ A) (hbB : b ≤ B)
    (hmod : (M : ℤ) ∣ a - b * u) :
    1 ≤ wangIndex M u A ∧ wangIndex M u A ≤ 2 * Nat.log 2 M + 2 ∧
    eeaR M u (wangIndex M u A) = a.natAbs ∧
    (eeaT M u (wangIndex M u A)).natAbs = b ∧
    eeaT M u (wangIndex M u A) ≠ 0 ∧
    a * eeaT M u (wangIndex M u A) = (b : ℤ) * (eeaR M u (wangIndex M u A) : ℤ) := by
  obtain ⟨h1, h2, h3, h4⟩ := firstLe M u A (2 * Nat.log 2 M + 1) 1
  have hk : wangIndex M u A = eeaFirstLeAux M u A 1 (2 * Nat.log 2 M + 1) := rfl
  rw [← hk] at h1 h2 h3 h4
  have hle : eeaR M u (wangIndex M u A) ≤ A := by
    by_cases h5 : wangIndex M u A < 1 + (2 * Nat.log 2 M + 1)
    · exact h4 h5
    · have h6 : wangIndex M u A = 2 * Nat.log 2 M + 2 := by omega
      rw [h6, term_zero M u hu]
      omega
  have hAM : A < M := by nlinarith
  generalize wangIndex M u A = k at *
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hP : A < (eeaIter M u j).rPrev := by
    cases j with
    | zero => exact hAM
    | succ i =>
      have h5 : A < eeaR M u (i + 1) := h3 (i + 1) (by omega) (by omega)
      have h6 : eeaR M u (i + 1) = (eeaIter M u i).rCurr := rfl
      have h7 : eeaIter M u (i + 1) = eeaStep (eeaIter M u i) := rfl
      rw [h7, step_pos _ (by omega)]
      dsimp only
      omega
  have hcore := core M u A B a b (eeaIter M u j) (inv_iter M u j) hle hP hAB hb hcop haA hbB hmod
  have e1 : eeaR M u (j + 1) = (eeaIter M u j).rCurr := rfl
  have e2 : eeaT M u (j + 1) = (eeaIter M u j).tCurr := rfl
  rw [e1, e2]
  obtain ⟨c1, c2, c3⟩ := hcore
  refine ⟨h1, by omega, c1, c2, ?_, c3⟩
  intro h0
  rw [h0] at c2
  simp at c2
  omega

theorem trunc_lt (p : ℕ) (hp : 2 ≤ p) : ∀ (n : ℕ) (x : Fin n → ℕ), (∀ j, x j < p) →
    ∑ j : Fin n, x j * p ^ (j : ℕ) < p ^ n
  | 0, x, _ => by simp
  | n + 1, x, hx => by
    rw [Fin.sum_univ_castSucc]
    have h1 := trunc_lt p hp n (fun j => x j.castSucc) (fun j => hx _)
    have h2 : x (Fin.last n) * p ^ n ≤ (p - 1) * p ^ n :=
      Nat.mul_le_mul_right _ (by have := hx (Fin.last n); omega)
    have h3 : (p - 1) * p ^ n + p ^ n = p ^ (n + 1) := by
      rw [pow_succ]
      have h4 : p - 1 + 1 = p := by omega
      have h5 : (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
      rw [h5, h4, mul_comm]
    simp only [Fin.val_castSucc, Fin.val_last] at h1 ⊢
    omega

theorem modeq_dvd (M u : ℕ) (a : ℤ) (b : ℕ) (h : (b : ℤ) * (u : ℤ) ≡ a [ZMOD (M : ℤ)]) :
    (M : ℤ) ∣ a - b * u := (Int.modEq_iff_dvd).1 h

theorem ratio (a t : ℤ) (b r : ℕ) (hb : 0 < b) (ht : t ≠ 0) (h : a * t = (b : ℤ) * (r : ℤ)) :
    (r : ℚ) / (t : ℚ) = (a : ℚ) / (b : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht
  rw [div_eq_div_iff ht' hb']
  have : ((a * t : ℤ) : ℚ) = (((b : ℤ) * (r : ℤ) : ℤ) : ℚ) := by rw [h]
  push_cast at this
  linarith

theorem uniq (M u A B : ℕ) (a a' : ℤ) (b b' : ℕ) (hAB : 2 * A * B < M)
    (haA : a.natAbs ≤ A) (hbB : b ≤ B) (haA' : a'.natAbs ≤ A) (hbB' : b' ≤ B)
    (h1 : (M : ℤ) ∣ a - b * u) (h2 : (M : ℤ) ∣ a' - b' * u) : a' * (b : ℤ) = a * (b' : ℤ) := by
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  have h3 : a' * (b : ℤ) - a * (b' : ℤ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := (M : ℤ))
    · exact ⟨b * c2 - b' * c1, by linear_combination (b : ℤ) * h2 - (b' : ℤ) * h1⟩
    · have e1 : |a| ≤ (A : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast haA
      have e2 : |a'| ≤ (A : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast haA'
      have e3 : (b : ℤ) ≤ B := by exact_mod_cast hbB
      have e4 : (b' : ℤ) ≤ B := by exact_mod_cast hbB'
      have hA0 : (0 : ℤ) ≤ A := Int.natCast_nonneg _
      have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg _
      have hb0' : (0 : ℤ) ≤ b' := Int.natCast_nonneg _
      have h6 : |a' * (b : ℤ)| ≤ A * B := by
        rw [abs_mul, abs_of_nonneg hb0]
        exact mul_le_mul e2 e3 hb0 hA0
      have h7 : |a * (b' : ℤ)| ≤ A * B := by
        rw [abs_mul, abs_of_nonneg hb0']
        exact mul_le_mul e1 e4 hb0' hA0
      have h8 : (2 * A * B : ℤ) < M := by exact_mod_cast hAB
      have h9 := abs_sub (a' * (b : ℤ)) (a * (b' : ℤ))
      linarith
  linarith

theorem digits_sum (p n : ℕ) :
    padicTrunc p (3 * n + 2) (fun j => if j.val = 0 ∨ j.val = n + 1 then 1 else 0) =
      p ^ (n + 1) + 1 := by
  unfold padicTrunc
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = 0 ∨ j = n + 1 then 1 else 0) * p ^ j)
    (3 * n + 2 + 1)]
  have h : ∀ j : ℕ, (if j = 0 ∨ j = n + 1 then 1 else 0) * p ^ j =
      (if j = 0 then 1 else 0) + (if j = n + 1 then p ^ (n + 1) else 0) := by
    intro j
    by_cases h0 : j = 0
    · subst h0
      simp
    · by_cases h1 : j = n + 1
      · subst h1
        simp
      · simp [h0, h1]
  simp only [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  ring

theorem part3 (p : ℕ) (C : ℝ) (hp : 2 ≤ p) :
    ∃ (N : ℕ) (x : Fin (N + 1) → ℕ) (a₁ : ℤ) (b₁ : ℕ) (a₂ : ℤ) (b₂ : ℕ),
        (∀ j, x j < p) ∧
        0 < b₁ ∧ 0 < b₂ ∧
        Nat.Coprime b₁ p ∧ Nat.Coprime b₂ p ∧
        Nat.Coprime a₁.natAbs b₁ ∧ Nat.Coprime a₂.natAbs b₂ ∧
        (b₁ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₁ [ZMOD (p ^ (N + 1) : ℤ)] ∧
        (b₂ : ℤ) * (padicTrunc p N x : ℤ) ≡ a₂ [ZMOD (p ^ (N + 1) : ℤ)] ∧
        C * (a₁.natAbs : ℝ) * (b₁ : ℝ) < (p ^ (N + 1) : ℝ) ∧
        C * (a₂.natAbs : ℝ) * (b₂ : ℝ) < (p ^ (N + 1) : ℝ) ∧
        (a₁ : ℚ) / (b₁ : ℚ) ≠ (a₂ : ℚ) / (b₂ : ℚ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  have hP2 : 2 ^ (n + 1) ≤ p ^ (n + 1) := Nat.pow_le_pow_left hp _
  have hP3 : 2 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hpow : p ^ (3 * n + 2 + 1) = (p ^ (n + 1)) ^ 3 := by ring
  have hCP : C < ((p ^ (n + 1) : ℕ) : ℝ) := by
    have h1 : ((2 ^ n : ℕ) : ℝ) ≤ ((p ^ (n + 1) : ℕ) : ℝ) := by
      have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans hP2
    push_cast at h1 ⊢
    linarith
  have hdvd : p ∣ p ^ (n + 1) := dvd_pow_self p (by omega)
  generalize hPdef : p ^ (n + 1) = P at *
  have hP : 2 ≤ P := by omega
  refine ⟨3 * n + 2, fun j => if j.val = 0 ∨ j.val = n + 1 then 1 else 0, 1, P * (P - 1) + 1,
    ((P + 1 : ℕ) : ℤ), 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> omega
  · omega
  · omega
  · have h1 := Nat.gcd_dvd_left (P * (P - 1) + 1) p
    have h2 := Nat.gcd_dvd_right (P * (P - 1) + 1) p
    have h3 : Nat.gcd (P * (P - 1) + 1) p ∣ P * (P - 1) := (h2.trans hdvd).mul_right _
    exact Nat.dvd_one.1 ((Nat.dvd_add_right h3).1 h1)
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_right _
  · rw [digits_sum, hPdef, Int.modEq_iff_dvd]
    have hc : ((P * (P - 1) + 1 : ℕ) : ℤ) = (P : ℤ) * ((P : ℤ) - 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
    rw [hc]
    refine ⟨-1, ?_⟩
    have hpz : ((p : ℤ) ^ (3 * n + 2 + 1)) = (P : ℤ) ^ 3 := by exact_mod_cast hpow
    rw [hpz]
    push_cast
    ring
  · rw [digits_sum, hPdef]
    have h1 : ((1 : ℕ) : ℤ) * ((P + 1 : ℕ) : ℤ) = ((P + 1 : ℕ) : ℤ) := by simp
    rw [h1]
  · have hc : ((P * (P - 1) + 1 : ℕ) : ℝ) = (P : ℝ) * ((P : ℝ) - 1) + 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp
    have hpz : ((p : ℝ) ^ (3 * n + 2 + 1)) = (P : ℝ) ^ 3 := by exact_mod_cast hpow
    have hPr : (2 : ℝ) ≤ P := by exact_mod_cast hP
    rw [hc, hpz]
    simp only [Int.natAbs_one, Nat.cast_one, mul_one]
    have hpos : (0 : ℝ) < (P : ℝ) * ((P : ℝ) - 1) + 1 := by nlinarith
    have h1 := mul_lt_mul_of_pos_right hCP hpos
    nlinarith
  · have hpz : ((p : ℝ) ^ (3 * n + 2 + 1)) = (P : ℝ) ^ 3 := by exact_mod_cast hpow
    have hPr : (2 : ℝ) ≤ P := by exact_mod_cast hP
    rw [hpz]
    simp only [Int.natAbs_natCast, Nat.cast_one, mul_one]
    push_cast
    have hpos : (0 : ℝ) < (P : ℝ) + 1 := by linarith
    have h1 := mul_lt_mul_of_pos_right hCP hpos
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (P : ℝ)) (by linarith : (0 : ℝ) ≤ (P : ℝ) - 2)]
  · intro h
    have hb1 : (1 : ℚ) ≤ ((P * (P - 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.le_add_left 1 _
    have h2 : ((1 : ℤ) : ℚ) / ((P * (P - 1) + 1 : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      simpa using hb1
    have hPq : (2 : ℚ) ≤ P := by exact_mod_cast hP
    rw [h] at h2
    simp at h2
    linarith

end OMA.W273

theorem OMA.solution : type_of% @OMA.S_mo_403543.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p N x a b hp hx hb hcop hmod hlt
    have hM : ((p : ℤ) ^ (N + 1)) = ((p ^ (N + 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hM] at hmod
    have hu : OMA.S_mo_403543.padicTrunc p N x < p ^ (N + 1) := OMA.W273.trunc_lt p hp (N + 1) x hx
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := OMA.W273.wang (p ^ (N + 1)) (OMA.S_mo_403543.padicTrunc p N x)
      a.natAbs b a b hu hlt hb hcop le_rfl le_rfl (OMA.W273.modeq_dvd _ _ _ _ hmod)
    exact ⟨OMA.W273.term_zero _ _ hu, _, w1, w2, w3, w4, w5, w6, OMA.W273.ratio a _ b _ hb w5 w6⟩
  · intro p N A B x a b hp hx hAB hb hcop haA hbB hmod
    have hM : ((p : ℤ) ^ (N + 1)) = ((p ^ (N + 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [hM] at hmod ⊢
    have hu : OMA.S_mo_403543.padicTrunc p N x < p ^ (N + 1) := OMA.W273.trunc_lt p hp (N + 1) x hx
    have hd := OMA.W273.modeq_dvd _ _ _ _ hmod
    refine ⟨?_, ?_⟩
    · intro a' b' hb' ha' hbB' hmod'
      have hd' := OMA.W273.modeq_dvd _ _ _ _ hmod'
      have h1 := OMA.W273.uniq _ _ A B a a' b b' hAB haA hbB ha' hbB' hd hd'
      refine ⟨h1, ?_⟩
      have e1 : (b' : ℚ) ≠ 0 := by positivity
      have e2 : (b : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff e1 e2]
      exact_mod_cast h1
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := OMA.W273.wang (p ^ (N + 1))
        (OMA.S_mo_403543.padicTrunc p N x) A B a b hu hAB hb hcop haA hbB hd
      exact ⟨w1, w2, w3, w4, w5, w6, OMA.W273.ratio a _ b _ hb w5 w6⟩
  · intro p C hp
    exact OMA.W273.part3 p C hp
