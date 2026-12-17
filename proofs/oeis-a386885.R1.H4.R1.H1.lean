import OMAReductions.R_oeis_a386885_R1_H4_R1
import Mathlib

namespace OMA.A386885aux

open OMA.S_oeis_a386885

theorem step_even (a b t : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    step (a * t + b) = (-(a / 2)) * t + (-(b / 2)) := by
  obtain ⟨a1, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨b1, rfl⟩ := Int.dvd_of_emod_eq_zero hb
  have e : 2 * a1 * t + 2 * b1 = 2 * (a1 * t + b1) := by ring
  have h2 : (2 : ℤ) ≠ 0 := by norm_num
  rw [e]
  unfold step
  rw [if_pos (Int.mul_emod_right 2 _), Int.mul_ediv_cancel_left _ h2,
    Int.mul_ediv_cancel_left _ h2, Int.mul_ediv_cancel_left _ h2]
  ring

theorem step_odd (a b t : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 1) :
    step (a * t + b) = (3 * a) * t + (3 * b + 1) := by
  obtain ⟨a1, rfl⟩ := Int.dvd_of_emod_eq_zero ha
  have e : (2 * a1 * t + b) % 2 = b % 2 := by
    rw [show 2 * a1 * t + b = b + 2 * (a1 * t) by ring, Int.add_mul_emod_self_left]
  unfold step
  rw [if_neg (by rw [e, hb]; norm_num)]
  ring

/-- Uniform descent test for the affine form `a * t + b` against `8192 * t + r`. -/
def D (a b r : ℤ) : Bool :=
  decide ((b.natAbs : ℤ) + r.natAbs < 40 * (8192 - (a.natAbs : ℤ))) &&
    (List.range 81).all (fun i =>
      decide ((a * ((i : ℤ) - 40) + b).natAbs < (8192 * ((i : ℤ) - 40) + r).natAbs))

theorem D_sound (a b r : ℤ) (h : D a b r = true) (t : ℤ) :
    (a * t + b).natAbs < (8192 * t + r).natAbs := by
  unfold D at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  by_cases ht : -40 ≤ t ∧ t ≤ 40
  · have hi : (t + 40).toNat < 81 := by omega
    have hc : (((t + 40).toNat : ℕ) : ℤ) = t + 40 := Int.toNat_of_nonneg (by omega)
    have h3 := of_decide_eq_true
      (List.all_eq_true.mp h2 (t + 40).toNat (List.mem_range.mpr hi))
    rw [hc, show t + 40 - 40 = t by ring] at h3
    exact h3
  · have ht' : 40 < |t| := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
    rw [Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs] at h1
    have e1 : |a * t + b| ≤ |a| * |t| + |b| := by
      calc |a * t + b| ≤ |a * t| + |b| := abs_add_le _ _
        _ = |a| * |t| + |b| := by rw [abs_mul]
    have e2 : 8192 * |t| ≤ |8192 * t + r| + |r| := by
      have h4 : |8192 * t + r - r| ≤ |8192 * t + r| + |r| := abs_sub _ _
      rw [add_sub_cancel_right, abs_mul] at h4
      simpa using h4
    have hb0 : 0 ≤ |b| := abs_nonneg b
    have hr0 : 0 ≤ |r| := abs_nonneg r
    have hpos : 0 ≤ 8192 - |a| := by linarith
    have e3 : (8192 - |a|) * 40 ≤ (8192 - |a|) * |t| :=
      mul_le_mul_of_nonneg_left (le_of_lt ht') hpos
    nlinarith

/-- Follow the affine form through the map until the descent test succeeds. -/
def go : ℕ → ℤ → ℤ → ℤ → Bool
  | 0, a, b, r => D a b r
  | f + 1, a, b, r =>
    D a b r || (decide (a % 2 = 0) &&
      (if b % 2 = 0 then go f (-(a / 2)) (-(b / 2)) r else go f (3 * a) (3 * b + 1) r))

theorem go_sound : ∀ (f : ℕ) (a b r : ℤ), go f a b r = true →
    ∀ t : ℤ, ∃ k : ℕ, (step^[k] (a * t + b)).natAbs < (8192 * t + r).natAbs := by
  intro f
  induction f with
  | zero =>
    intro a b r h t
    exact ⟨0, D_sound a b r h t⟩
  | succ f ih =>
    intro a b r h t
    unfold go at h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨ha, h⟩
    · exact ⟨0, D_sound a b r h t⟩
    · by_cases hb : b % 2 = 0
      · rw [if_pos hb] at h
        obtain ⟨k, hk⟩ := ih _ _ r h t
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, step_even a b t ha hb]
        exact hk
      · rw [if_neg hb] at h
        obtain ⟨k, hk⟩ := ih _ _ r h t
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, step_odd a b t ha (by omega)]
        exact hk

theorem key : ∀ r ∈ ([51, 83, 115, 275, 339, 403, 467, 595, 659, 851, 979, 1107, 1139, 1171, 1235, 1299, 1363, 1395, 1491, 1523, 1619, 1651, 1811, 1875, 2003, 2131, 2163, 2291, 2323, 2387, 2547, 2579, 2643, 2707, 2899, 2995, 3027, 3059, 3155, 3187, 3283, 3347, 3411, 3539, 3603, 3667, 3699, 3763, 3923, 4019, 4051, 4115, 4179, 4211, 4371, 4435, 4467, 4531, 4595, 4691, 4755, 4883, 4947, 5075, 5203, 5235, 5395, 5459, 5491, 5587, 5651, 5715, 5907, 5971, 6003, 6067, 6099, 6227, 6259, 6355, 6419, 6483, 6643, 6739, 6771, 6995, 7123, 7251, 7283, 7379, 7443, 7507, 7539, 7699, 7763, 7795, 7827, 7891, 7955, 8019, 8115, 8147] : List ℤ), go 25 8192 r r = true := by
  decide +kernel

end OMA.A386885aux

open OMA.S_oeis_a386885 OMA.A386885aux in
theorem OMA.solution : OMA.R_oeis_a386885_R1_H4_R1.H1 := by
  intro x _ hmem
  have e : 8192 * (x / 8192) + x % 8192 = x := by omega
  obtain ⟨k, hk⟩ := go_sound 25 8192 (x % 8192) (x % 8192) (key _ hmem) (x / 8192)
  rw [e] at hk
  exact ⟨k, hk⟩
