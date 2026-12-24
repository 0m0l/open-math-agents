import OMAReductions.R_mse_4806891_R1
import Mathlib

/-!
# Classification for fixed normalized sums of adjacent sides

The two side differences must be s*w and -r*w. In their common squared
parameter z = w^2 the quartic becomes a quadratic. Reversing the
quadratic at z = 1 gives a discriminant with three factors.
-/

namespace MidPair

private lemma disc (u v X : ℚ) (hu : 1 < u) (hv : 1 < v) (hx : 1 ≤ X) :
    (4 * ((u - 1) * (v - 1) + 1) * X - (2 * u * v - u - v)) ^ 2 =
        (u - 1) * (v - 1) * (4 * u * v - (u - v) ^ 2) ↔
    (u - v) ^ 2 * (1 - (1 - 1 / X)) ^ 2 + 16 * u * v * (1 - 1 / X) -
      8 * (u + v) * (1 + (1 - 1 / X)) + 32 = 0 := by
  have hp : 0 < X := by linarith
  have he : 0 < (u - 1) * (v - 1) + 1 :=
    add_pos (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)) one_pos
  rw [← sub_eq_zero]
  have hid :
      (4 * ((u - 1) * (v - 1) + 1) * X - (2 * u * v - u - v)) ^ 2 -
      (u - 1) * (v - 1) * (4 * u * v - (u - v) ^ 2) =
      (((u - 1) * (v - 1) + 1) * X ^ 2) *
      ((u - v) ^ 2 * (1 - (1 - 1 / X)) ^ 2 + 16 * u * v * (1 - 1 / X) -
        8 * (u + v) * (1 + (1 - 1 / X)) + 32) := by
    field_simp
    ring
  rw [hid, mul_eq_zero, or_iff_right (ne_of_gt (mul_pos he (by positivity)))]

private lemma balance (r s w : ℚ) :
    let a := (r + s * w) / 2
    let b := (r - s * w) / 2
    let c := (s - r * w) / 2
    let d := (s + r * w) / 2
    a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2 ∧
    4 * (a ^ 2 + c ^ 2) = (r ^ 2 + s ^ 2) * (1 + w ^ 2) ∧
    (r ^ 2 - s ^ 2) ^ 2 * (1 - w ^ 2) ^ 2 + 16 * r ^ 2 * s ^ 2 * w ^ 2 -
      8 * (r ^ 2 + s ^ 2) * (1 + w ^ 2) + 32 =
      16 * (2 + a ^ 4 + 2 * b ^ 4 + c ^ 4 -
        (2 * (a ^ 2 + c ^ 2) + 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2)) := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

end MidPair

open MidPair

theorem OMA.solution : OMA.R_mse_4806891_R1.H2 := by
  intro r s hr hs
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hs2 : 1 < s ^ 2 := by nlinarith
  constructor
  · rintro ⟨X,hd,hx,⟨w,hw⟩,hu,hv,hg⟩
    have ew : 1 - 1 / X = w ^ 2 := by simpa only [sq] using hw
    have hq := (disc _ _ _ hr2 hs2 hx).mp hd
    rw [ew] at hq hu hv hg
    obtain ⟨hw1,hw2⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (r*w)).mp (by rwa [mul_pow]))
    obtain ⟨hw3,hw4⟩ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one (s*w)).mp (by rwa [mul_pow]))
    obtain ⟨he,hf,hk⟩ := balance r s w
    refine ⟨(r+s*w)/2, (r-s*w)/2, (s-r*w)/2, (s+r*w)/2, by ring, by ring,
      ⟨by linarith only [hw3], by linarith only [hw4]⟩,
      ⟨by linarith only [hw2], by linarith only [hw1]⟩, he, ?_, ?_⟩
    · linarith only [hg,hf]
    · linarith only [hq,hk]
  · rintro ⟨a,b,c,d,ha,hc,⟨hab,hba⟩,⟨hcd,hdc⟩,he,hg,hq⟩
    let w := (a-b)/s
    have hs0 : 0 < s := by linarith
    have sw : s*w = a-b := mul_div_cancel₀ _ (ne_of_gt hs0)
    have rw' : r*w = d-c := by
      apply mul_left_cancel₀ (ne_of_gt hs0)
      rw [mul_left_comm, sw, ha,hc]
      linarith only [he]
    have hu : r ^ 2 * w ^ 2 < 1 := by
      rw [← mul_pow, rw', sq_lt_one_iff_abs_lt_one, abs_lt]
      constructor <;> linarith
    have hv : s ^ 2 * w ^ 2 < 1 := by
      rw [← mul_pow, sw, sq_lt_one_iff_abs_lt_one, abs_lt]
      constructor <;> linarith
    have hw : w ^ 2 < 1 := by
      nlinarith only [hu, mul_nonneg (sub_nonneg.mpr hr2.le) (sq_nonneg w)]
    have hpos : 0 < 1 - w ^ 2 := by linarith
    let X := 1 / (1 - w ^ 2)
    have hx : 1 ≤ X := (one_le_div hpos).mpr (by nlinarith)
    have ew : 1 - 1 / X = w ^ 2 := by
      dsimp [X]
      rw [one_div_one_div]
      ring
    obtain ⟨_,hf,hk⟩ := balance r s w
    simp only [show (r + s*w)/2 = a by linarith,
        show (r - s*w)/2 = b by linarith,
        show (s - r*w)/2 = c by linarith] at hf hk
    refine ⟨X, (disc _ _ _ hr2 hs2 hx).mpr ?_, hx, ⟨w, ew.trans (sq w)⟩, ?_, ?_, ?_⟩
    · rw [ew]
      linarith only [hk,hq]
    · rwa [ew]
    · rwa [ew]
    · rw [ew]
      linarith only [hf,hg]
