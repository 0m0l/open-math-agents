import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R3 of step CollatzConjecture.collatz_conjecture.R1.H2
-- Credit: @aaddbda

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3

open CollatzConjecture

def H1 : Prop :=
  ∀ K N : ℕ, 2 ≤ K → 3 ^ K < 2 ^ N →
    (1 : ℝ) / ((2 : ℝ) ^ 100 * (K : ℝ) ^ 20) ≤
      (N : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3

def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    let o := ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card
    n ≤ 2 ^ 100 * o ^ 21 → False

lemma iter_mod {n k : ℕ} (hk : collatzStep^[k] n = n) (i : ℕ) :
    collatzStep^[i] n = collatzStep^[i % k] n := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  rw [Function.iterate_add_apply]
  congr 1
  induction i / k with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, hk, ih]

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

lemma iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < collatzStep^[t] n := by
  induction t generalizing n with
  | zero => simpa using hn
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

lemma collatzStep_even {x : ℕ} (hx : x % 2 = 0) : collatzStep x = x / 2 := by
  rw [collatzStep, if_pos (Nat.even_iff.mpr hx)]

lemma collatzStep_odd {x : ℕ} (hx : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)]

lemma orbit_one (t : ℕ) : collatzStep^[t] 1 = 1 ∨ collatzStep^[t] 1 = 2 ∨
    collatzStep^[t] 1 = 4 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  intro h1 h2 n k hn hk hcyc
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.range k)
    (fun i => collatzStep^[i] n) hne
  set m := collatzStep^[i0] n with hm
  have hmin' : ∀ j : ℕ, m ≤ collatzStep^[j] n := by
    intro j
    rw [iter_mod hcyc j]
    exact hmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  have hmcyc : collatzStep^[k] m = m := by
    rw [hm, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hmall : ∀ j : ℕ, m ≤ collatzStep^[j] m := by
    intro j
    rw [hm, ← Function.iterate_add_apply]
    exact hmin' _
  have hmpos : 0 < m := iterate_pos hn i0
  have hn_of_m : ∃ j, collatzStep^[j] m = n := by
    refine ⟨k - i0 % k, ?_⟩
    have hi0k : i0 < k := Finset.mem_range.mp hi0
    rw [hm, ← Function.iterate_add_apply, iter_mod hcyc]
    have : (k - i0 % k + i0) % k = 0 := by
      rw [Nat.mod_eq_of_lt hi0k]
      rw [Nat.sub_add_cancel hi0k.le, Nat.mod_self]
    rw [this]
    rfl
  by_cases hmone : m = 1
  · obtain ⟨t, ht⟩ := hn_of_m
    have horb := orbit_one t
    rw [hmone] at ht
    rw [ht] at horb
    exact horb
  · have hmgt : 1 < m := by omega
    let o : ℕ → ℕ := fun t =>
      ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
    let e : ℕ → ℕ := fun t =>
      ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card
    have hcount : ∀ t, o t + e t = t := by
      intro t
      induction t with
      | zero => simp [o, e]
      | succ t ih =>
        rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
        · have ho_succ : o (t + 1) = o t := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          have he_succ : e (t + 1) = e t + 1 := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          omega
        · have ho_succ : o (t + 1) = o t + 1 := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          have he_succ : e (t + 1) = e t := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          omega
    have hupper : ∀ t, 2 ^ (e t) * m ^ (o t) * collatzStep^[t] m ≤
        (3 * m + 1) ^ (o t) * m := by
      intro t
      induction t with
      | zero => simp [o, e]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
        · have ho_succ : o (t + 1) = o t := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          have he_succ : e (t + 1) = e t + 1 := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          have hstep : collatzStep (collatzStep^[t] m) = collatzStep^[t] m / 2 :=
            collatzStep_even hp
          have hdiv : 2 * (collatzStep^[t] m / 2) = collatzStep^[t] m := by omega
          rw [ho_succ, he_succ, hstep, pow_succ]
          calc
            2 ^ e t * 2 * m ^ o t * (collatzStep^[t] m / 2)
                = 2 ^ e t * m ^ o t * (2 * (collatzStep^[t] m / 2)) := by ring
            _ = 2 ^ e t * m ^ o t * collatzStep^[t] m := by rw [hdiv]
            _ ≤ (3 * m + 1) ^ o t * m := ih
        · have ho_succ : o (t + 1) = o t + 1 := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          have he_succ : e (t + 1) = e t := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          have hstep : collatzStep (collatzStep^[t] m) = 3 * collatzStep^[t] m + 1 :=
            collatzStep_odd hp
          have hmx : m * (3 * collatzStep^[t] m + 1) ≤ (3 * m + 1) * collatzStep^[t] m := by
            nlinarith [hmall t]
          rw [ho_succ, he_succ, hstep, pow_succ, pow_succ]
          calc
            2 ^ e t * (m ^ o t * m) * (3 * collatzStep^[t] m + 1)
                = 2 ^ e t * m ^ o t * (m * (3 * collatzStep^[t] m + 1)) := by ring
            _ ≤ 2 ^ e t * m ^ o t * ((3 * m + 1) * collatzStep^[t] m) :=
                Nat.mul_le_mul_left _ hmx
            _ = (3 * m + 1) * (2 ^ e t * m ^ o t * collatzStep^[t] m) := by ring
            _ ≤ (3 * m + 1) * ((3 * m + 1) ^ o t * m) := Nat.mul_le_mul_left _ ih
            _ = (3 * m + 1) ^ o t * (3 * m + 1) * m := by ring
    have hlower : ∀ t, 3 ^ (o t) * m ≤ 2 ^ (e t) * collatzStep^[t] m := by
      intro t
      induction t with
      | zero => simp [o, e]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        rcases Nat.mod_two_eq_zero_or_one (collatzStep^[t] m) with hp | hp
        · have ho_succ : o (t + 1) = o t := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          have he_succ : e (t + 1) = e t + 1 := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          have hstep : collatzStep (collatzStep^[t] m) = collatzStep^[t] m / 2 :=
            collatzStep_even hp
          have hdiv : 2 * (collatzStep^[t] m / 2) = collatzStep^[t] m := by omega
          rw [ho_succ, he_succ, hstep, pow_succ]
          calc
            3 ^ o t * m ≤ 2 ^ e t * collatzStep^[t] m := ih
            _ = 2 ^ e t * (2 * (collatzStep^[t] m / 2)) := by rw [hdiv]
            _ = 2 ^ e t * 2 * (collatzStep^[t] m / 2) := by ring
        · have ho_succ : o (t + 1) = o t + 1 := by
            dsimp [o]
            rw [Finset.range_add_one, Finset.filter_insert, if_pos hp,
              Finset.card_insert_of_notMem (by simp)]
          have he_succ : e (t + 1) = e t := by
            dsimp [e]
            rw [Finset.range_add_one, Finset.filter_insert, if_neg (by omega)]
          have hstep : collatzStep (collatzStep^[t] m) = 3 * collatzStep^[t] m + 1 :=
            collatzStep_odd hp
          rw [ho_succ, he_succ, hstep, pow_succ]
          calc
            3 ^ o t * 3 * m = 3 * (3 ^ o t * m) := by ring
            _ ≤ 3 * (2 ^ e t * collatzStep^[t] m) := Nat.mul_le_mul_left _ ih
            _ = 2 ^ e t * (3 * collatzStep^[t] m) := by ring
            _ ≤ 2 ^ e t * (3 * collatzStep^[t] m + 1) := Nat.mul_le_mul_left _ (by omega)
    have ho := hcount k
    have ho0 : o k ≠ 0 := by
      intro hoz
      have hs := hupper k
      rw [hmcyc, hoz] at hs
      have hek : e k = k := by omega
      rw [hek] at hs
      simp at hs
      have hp2 : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega : k ≠ 0)
      nlinarith [hmpos]
    have ho1 : o k ≠ 1 := by
      intro hoeq
      have hlow := hlower k
      rw [hmcyc, hoeq] at hlow
      have hup := hupper k
      rw [hmcyc, hoeq] at hup
      have hB : 2 ^ (e k) * m ≤ 3 * m + 1 := by nlinarith [hup, hmpos]
      have : m ≤ 1 := by
        by_cases he0 : e k = 0
        · rw [he0] at hlow
          norm_num at hlow
          omega
        · by_cases he1 : e k = 1
          · rw [he1] at hlow
            norm_num at hlow
            omega
          · have he2 : 2 ≤ e k := by omega
            have hp2 : 4 ≤ 2 ^ (e k) := by
              calc
                4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (e k) := Nat.pow_le_pow_right (by omega) he2
            nlinarith [hB, hp2, hmpos]
      omega
    have ho2 : 2 ≤ o k := by omega
    have h3lt2 : 3 ^ (o k) < 2 ^ (e k) := by
      have hs := hlower k
      rw [hmcyc] at hs
      have hweak : 3 ^ (o k) ≤ 2 ^ (e k) := Nat.le_of_mul_le_mul_right hs hmpos
      by_contra hnot
      have hepos : 0 < e k := by
        by_contra hz
        have hez : e k = 0 := by omega
        rw [hez] at hweak
        have hpow : 1 < 3 ^ (o k) :=
          calc
            1 < 3 ^ 2 := by decide
            _ ≤ 3 ^ (o k) := Nat.pow_le_pow_right (by decide) ho2
        omega
      have hmod3 : 3 ^ (o k) % 2 = 1 := by simp [Nat.pow_mod]
      have hmod2 : 2 ^ (e k) % 2 = 0 := by simp [Nat.pow_mod, hepos.ne']
      have heq : 3 ^ (o k) = 2 ^ (e k) := by omega
      rw [heq] at hmod3
      omega
    have hprod : 2 ^ (e k) * m ^ (o k) ≤ (3 * m + 1) ^ (o k) := by
      have hs := hupper k
      rw [hmcyc] at hs
      nlinarith [hmpos]
    have hlog : (e k : ℝ) * Real.log 2 - (o k : ℝ) * Real.log 3 ≤
        (o k : ℝ) / (3 * (m : ℝ)) := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (e k) * (m : ℝ) ^ (o k) := by positivity
      have hpos2 : (0 : ℝ) < ((3 * m + 1 : ℕ) : ℝ) ^ (o k) := by positivity
      have hprodR : ((2 : ℝ) ^ (e k) * (m : ℝ) ^ (o k)) ≤
          ((3 * m + 1 : ℕ) : ℝ) ^ (o k) := by exact_mod_cast hprod
      have hl := Real.log_le_log hpos1 hprodR
      have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hfactor : (3 * (m : ℝ) + 1) =
          3 * (m : ℝ) * (1 + 1 / (3 * (m : ℝ))) := by
        field_simp
      have hlogfactor : Real.log (3 * (m : ℝ) + 1) =
          Real.log 3 + Real.log (m : ℝ) + Real.log (1 + 1 / (3 * (m : ℝ))) := by
        rw [hfactor, Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
          Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
      have hbound := Real.log_le_sub_one_of_pos
        (by positivity : (0 : ℝ) < 1 + 1 / (3 * (m : ℝ)))
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))] at hl
      simp only [Real.log_pow] at hl
      have hcast : ((3 * m + 1 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by norm_num
      rw [hcast, hlogfactor] at hl
      have hbound' : Real.log (1 + 1 / (3 * (m : ℝ))) ≤ 1 / (3 * (m : ℝ)) := by
        nlinarith [hbound]
      have hdiff : (e k : ℝ) * Real.log 2 - (o k : ℝ) * Real.log 3 ≤
          (o k : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := by
        linear_combination hl
      calc
        (e k : ℝ) * Real.log 2 - (o k : ℝ) * Real.log 3 ≤
            (o k : ℝ) * Real.log (1 + 1 / (3 * (m : ℝ))) := hdiff
        _ ≤ (o k : ℝ) / (3 * (m : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_left hbound'
            (by positivity : (0 : ℝ) ≤ (o k : ℝ))
          simpa [div_eq_mul_inv] using hmul
    have hgap : (1 : ℝ) / ((2 : ℝ) ^ 100 * (o k : ℝ) ^ 20) ≤
        (e k : ℝ) * Real.log 2 - (o k : ℝ) * Real.log 3 := by
      exact h1 (o k) (e k) (by omega) h3lt2
    have hbound : (3 : ℝ) * m ≤ (2 : ℝ) ^ 100 * (o k : ℝ) ^ 21 := by
      have hcombined := le_trans hgap hlog
      have hcross := (div_le_div_iff₀
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ 100 * (o k : ℝ) ^ 20)
        (by positivity : (0 : ℝ) < 3 * (m : ℝ))).mp hcombined
      nlinarith [hcross]
    have hboundN : m ≤ 2 ^ 100 * o k ^ 21 := by
      have hcastprod : ((2 ^ 100 * o k ^ 21 : ℕ) : ℝ) =
          (2 : ℝ) ^ 100 * (o k : ℝ) ^ 21 := by norm_num
      have hNreal : (m : ℝ) ≤ ((2 ^ 100 * o k ^ 21 : ℕ) : ℝ) := by
        rw [hcastprod]
        nlinarith [hbound]
      exact_mod_cast hNreal
    exfalso
    exact (h2 m k hmgt hk hmcyc hmall) hboundN

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3
