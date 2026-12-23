import OMAStatements.S_oeis_a273766
import Mathlib

open OMA.S_oeis_a273766

namespace A273766Aux

def off (L : List (ℤ × ℤ)) : Grid := fun x y => !decide ((x, y) ∈ L)

-- Same argument as the merged proof: outside the 5 × 5 box both the old and the new grid are constant.
lemma step_eq (g : Grid) (L : List (ℤ × ℤ))
    (hg : ∀ u v, ¬(-1 ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1) → g u v = g 9 9 := by
      intro u v h; simp [off, initial, state] <;> omega)
    (hL : ∀ u v, ¬(-2 ≤ u ∧ u ≤ 2 ∧ -2 ≤ v ∧ v ≤ 2) → off L u v = true := by
      intro u v h; simp [off] <;> omega)
    (hbox : ∀ x ∈ [-2, -1, 0, 1, 2], ∀ y ∈ [-2, -1, 0, 1, 2], step g x y = off L x y := by decide) :
    step g = off L := by
  funext x y
  by_cases h : -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2
  · exact hbox x (by simp; omega) y (by simp; omega)
  · rw [hL x y h]
    simp only [step, neighbors, hg x y (by omega), hg (x + 1) y (by omega), hg (x - 1) y (by omega),
      hg x (y + 1) (by omega), hg x (y - 1) (by omega)]
    cases g 9 9 <;> rfl

lemma s1 : state 1 = off [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)] := step_eq _ _

lemma s2 : state 2 = off [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)] :=
  (congrArg step s1).trans (step_eq _ _)

lemma s3 : state 3 = off [(0, 0)] := (congrArg step s2).trans (step_eq _ _)

lemma sN (n : ℕ) : state (n + 4) = off [] := by
  induction n with
  | zero => exact (congrArg step s3).trans (step_eq _ _)
  | succ k ih => exact (congrArg step ih).trans (step_eq _ _)

lemma ha : a 0 = 1 ∧ a 1 = 4 ∧ a 2 = 17 ∧ a 3 = 48 := by
  unfold a
  rw [s1, s2, s3]
  decide

lemma a_cl (n : ℕ) (hn : 4 ≤ n) : a n = (2 * n + 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, sN, off, bit]
  ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℤ) (c : ℤ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A273766Aux

set_option maxHeartbeats 1600000 in
open A273766Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a273766.main := by
  refine ⟨fun n hn => by rw [a_cl n hn]; ring, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp (disch := omega) [a_cl]
    ring
  · have hD : ((1 : PowerSeries ℤ) - PowerSeries.X) ^ 3 =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-3) * PowerSeries.X ^ 1 +
        PowerSeries.C 3 * PowerSeries.X ^ 2 + PowerSeries.C (-1) * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + PowerSeries.X + 8 * PowerSeries.X ^ 2 + 8 * PowerSeries.X ^ 3
        - 16 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 5 + PowerSeries.X ^ 6 : PowerSeries ℤ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 1 * PowerSeries.X ^ 1 +
        PowerSeries.C 8 * PowerSeries.X ^ 2 + PowerSeries.C 8 * PowerSeries.X ^ 3 +
        PowerSeries.C (-16) * PowerSeries.X ^ 4 + PowerSeries.C 5 * PowerSeries.X ^ 5 +
        PowerSeries.C 1 * PowerSeries.X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp (disch := omega) [ha, a_cl] <;> ring
