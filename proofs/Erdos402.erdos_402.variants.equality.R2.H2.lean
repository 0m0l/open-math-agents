import OMAReductions.R_Erdos402_erdos_402_variants_equality_R2
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

private lemma lts_dvd12 {a b n : ℕ} (ha : 0 < a) (hn : 0 < n) (hn4 : n ≤ 4)
    (h : (a : ℚ) / n ≤ (a.gcd b : ℚ)) : a ∣ 12 * b := by
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hab : a ≤ n * a.gcd b := by
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have hh := (div_le_iff₀ hn').mp h
    exact_mod_cast (show (a : ℚ) ≤ (n : ℚ) * (a.gcd b : ℚ) by linarith)
  have hd : a / a.gcd b ≤ 4 := by
    apply (Nat.div_le_iff_le_mul hg).2
    have : n * a.gcd b ≤ 4 * a.gcd b := Nat.mul_le_mul_right _ hn4
    omega
  have hd0 : 0 < a / a.gcd b := Nat.div_pos (Nat.gcd_le_left _ ha) hg
  have hd12 : a / a.gcd b ∣ 12 := by
    interval_cases hq : a / a.gcd b <;> norm_num at *
  have he : a = a.gcd b * (a / a.gcd b) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  rw [he]
  exact mul_dvd_mul (Nat.gcd_dvd_right _ _) hd12 |>.trans (by rw [mul_comm])

private def smallSet : Finset ℕ := {1, 2, 3, 4, 6, 12}

private lemma small_classification :
    ∀ A ∈ smallSet.powerset, A.card ≤ 4 → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
      (∀ a ∈ A, ∀ b ∈ A, a ≤ A.card * a.gcd b) →
      A = Icc 1 A.card ∨ A = (Icc 1 A.card).image ((Icc 1 A.card).lcm id / ·) ∨
        A = {2, 3, 4, 6} := by
  decide

private lemma lts402 (A : Finset ℕ) (h4 : A.card ≤ 4) (h0 : 0 ∉ A)
    (hne : A.Nonempty) (hg : A.gcd id = 1)
    (hi : ∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ (a.gcd b : ℚ)) :
    A = Icc 1 A.card ∨ A = (Icc 1 A.card).image ((Icc 1 A.card).lcm id / ·) ∨
      A = {2, 3, 4, 6} := by
  have hn : 0 < A.card := Finset.card_pos.mpr hne
  have hsub : A ⊆ smallSet := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro he; apply h0; simpa [he] using ha)
    have hd : a ∣ A.gcd (fun b => 12 * id b) := Finset.dvd_gcd (by
      intro b hb
      exact lts_dvd12 ha0 hn h4 (hi a ha b hb))
    rw [Finset.gcd_mul_left] at hd
    have hd' : a ∣ 12 := by simpa [hg] using hd
    have hale : a ≤ 12 := Nat.le_of_dvd (by decide) hd'
    interval_cases a <;> norm_num [smallSet] at *
  apply small_classification A (Finset.mem_powerset.mpr hsub) h4 h0 hne hg
  intro a ha b hb
  have hh := (div_le_iff₀ (show (0 : ℚ) < A.card by exact_mod_cast hn)).mp (hi a ha b hb)
  have hh' : (a : ℚ) ≤ (A.card : ℚ) * (a.gcd b : ℚ) := by linarith
  exact_mod_cast hh'




theorem OMA.solution : OMA.R_Erdos402_erdos_402_variants_equality_R2.H2 := by
  intro A h4 h0 hne hg hi
  exact lts402 A h4 h0 hne hg hi
