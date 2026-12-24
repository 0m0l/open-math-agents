import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A one-sided fourth moment for prime mass bounds the number of empty aligned dyadic blocks. -/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter

private theorem power_split {a b : ℕ} (hab : a ≤ b) :
    (2 : ℕ) ^ (b - a) * 2 ^ a = 2 ^ b := by
  rw [← pow_add, Nat.sub_add_cancel hab]

/-- A fourth moment bound for the lower tail of prime mass at a sub-square-root interval width.
Only windows with less than half the expected prime mass contribute. -/
def H1 : Prop := ∃ p q : ℕ, 0 < p ∧ 2 * p < q ∧ ∀ᶠ r : ℕ in atTop,
  let h : ℕ := 2 ^ (p * r / q - 1)
  let deficit (x : ℕ) : ℝ :=
    max ((h : ℝ) - 2 * (∑ m ∈ (Ioc x (x + h)).filter Nat.Prime, Real.log (m : ℝ))) 0
  (∑ x ∈ Ico (2 ^ r) (2 ^ (r + 2)), deficit x ^ 4) ≤
    (2 : ℝ) ^ (r / (8 * q)) * (h : ℝ) ^ 5

/-- Each empty aligned block of width twice h contains h distinct starts of empty
length h intervals, with no start shared between blocks. -/
def H2 : Prop := ∀ lo hi h : ℕ,
  ((Ico lo hi).filter (fun i =>
    ((Ioc (i * (2 * h)) ((i + 1) * (2 * h))).filter Nat.Prime).card = 0)).card * h ≤
  ((Ico (lo * (2 * h)) (hi * (2 * h))).filter (fun x =>
    ((Ioc x (x + h)).filter Nat.Prime).card = 0)).card

theorem main : H1 → H2 →
    OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨p, q, hp, hpq, hMoment⟩ hPack
  refine ⟨p, q, hp, hpq, ?_⟩
  filter_upwards [hMoment, eventually_ge_atTop q] with r hr hqr
  let a : ℕ := p * r / q
  let h : ℕ := 2 ^ (a - 1)
  let deficit (x : ℕ) : ℝ :=
    max ((h : ℝ) - 2 * (∑ m ∈ (Ioc x (x + h)).filter Nat.Prime, Real.log (m : ℝ))) 0
  have ha : 1 ≤ a := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).2
    rw [one_mul]
    exact hqr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r (show 1 ≤ p from hp))
  have har : a ≤ r := Nat.div_le_of_le_mul (Nat.mul_le_mul_right r (by omega))
  have hwidth : 2 * h = 2 ^ a := by
    rw [show a = (a - 1) + 1 by omega, pow_succ]
    exact Nat.mul_comm _ _
  let E := (Ico (2 ^ (r - a)) (2 ^ (r + 2 - a))).filter (fun i =>
    ((Ioc (i * 2 ^ a) ((i + 1) * 2 ^ a)).filter Nat.Prime).card = 0)
  let W := Ico (2 ^ r) (2 ^ (r + 2))
  let F := W.filter (fun x => ((Ioc x (x + h)).filter Nat.Prime).card = 0)
  have hEF : E.card * h ≤ F.card := by
    have hp := hPack (2 ^ (r - a)) (2 ^ (r + 2 - a)) h
    rwa [hwidth, power_split har, power_split (har.trans (Nat.le_add_right r 2))] at hp
  have hdeficit (x : ℕ) (hx : x ∈ F) : deficit x = (h : ℝ) := by
    have hempty := Finset.card_eq_zero.mp (Finset.mem_filter.mp hx).2
    simp [deficit, hempty]
  have hcast : (E.card : ℝ) * (h : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hEF
  have hlower : (E.card : ℝ) * (h : ℝ) ^ 5 ≤ ∑ x ∈ W, deficit x ^ 4 := by
    calc
      (E.card : ℝ) * (h : ℝ) ^ 5 = ((E.card : ℝ) * (h : ℝ)) * (h : ℝ) ^ 4 := by
        rw [pow_succ', mul_assoc]
      _ ≤ (F.card : ℝ) * (h : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = ∑ x ∈ F, deficit x ^ 4 := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [hdeficit x hx])]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => by positivity)
  have hUpper : (∑ x ∈ W, deficit x ^ 4) ≤
      (2 : ℝ) ^ (r / (8 * q)) * (h : ℝ) ^ 5 := hr
  have hcancel := le_of_mul_le_mul_right (hlower.trans hUpper)
    (by dsimp [h]; positivity : (0 : ℝ) < (h : ℝ) ^ 5)
  change E.card ≤ (2 : ℕ) ^ (r / (8 * q))
  exact_mod_cast hcancel

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1_H1_R1
