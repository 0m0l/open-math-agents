import OMAStatements.S_mo_112685
import Mathlib

-- Problem: mo-112685
-- Upstream: https://mathoverflow.net/questions/112685
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_112685
open OMA.S_mo_112685

lemma coeff (p : ℕ) {D : ℤ} (a : QuadInt D) :
    (↑p ∣ 2 * (p : ℤ) + quadNorm a) ↔ (p : ℤ) ∣ quadNorm a :=
  dvd_add_right (dvd_mul_left _ _)

lemma normEq {D : ℤ} (a : QuadInt D) :
    4 * quadNorm a = a.x * a.x - D * a.y * a.y :=
  Int.mul_ediv_cancel' a.norm_int

lemma casesNorm {p : ℕ} {D : ℤ} (a : QuadInt D) (hp : p.Prime)
    (hn : (p : ℤ) ∣ quadNorm a) :
    ((p : ℤ) ∣ a.x ∧ (p : ℤ) ∣ a.y) ∨
    ∃ r : ℤ, (p : ℤ) ∣ r * r - D ∧ ((p : ℤ) ∣ r → (p : ℤ) ∣ a.x) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (p : ℤ) ∣ a.x * a.x - D * a.y * a.y := by
    rw [← normEq]
    exact dvd_mul_of_dvd_right hn _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  replace h := sub_eq_zero.mp h
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hy : (a.y : ZMod p) = 0
  · left
    simp [hy] at h
    exact ⟨h, hy⟩
  · let z := (a.x : ZMod p) / a.y
    right
    refine ⟨(z.val : ℤ), ?_, ?_⟩
    · push_cast
      rw [ZMod.natCast_zmod_val, sub_eq_zero]
      unfold z
      rw [div_mul_div_comm, h, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero hy hy)]
    · push_cast
      rw [ZMod.natCast_zmod_val]
      exact fun hz => (div_eq_zero_iff.mp hz).resolve_right hy

lemma small {p : ℕ} {x : ℤ} (hp : 16 < p) (hx : (p : ℤ) ∣ x)
    (hb : x * x ≤ 16 * (p : ℤ)) : x = 0 := by
  by_contra hn
  have h := Int.le_of_dvd (mul_self_pos.mpr hn) (mul_dvd_mul hx hx)
  have ht : (16 : ℤ) < p := by exact_mod_cast hp
  nlinarith

lemma bounds {p : ℕ} {D : ℤ} {a : QuadInt D} (hd : 0 < D)
    (hb : SatisfiesWeilBound p a) :
    a.x * a.x ≤ 16 * (p : ℤ) ∧ a.y * a.y ≤ 16 * (p : ℤ) := by
  unfold SatisfiesWeilBound at hb
  have hd' : 1 ≤ D := hd
  constructor <;> nlinarith [mul_self_nonneg a.x, mul_self_nonneg a.y,
    mul_le_mul_of_nonneg_right hd' (mul_self_nonneg a.y)]

end OMA.Aux_mo_112685

open OMA.Aux_mo_112685 OMA.S_mo_112685

theorem OMA.solution : type_of% @OMA.S_mo_112685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p D a T
    refine ⟨?_, ?_, ?_⟩
    · unfold frobPoly quadTr
      linear_combination T ^ 2 * normEq a
    · refine ⟨2 * T ^ 2 - quadTr a * T + p, ?_⟩
      unfold frobPoly
      ring
    · simp only [IsOrdinary, IsAlmostOrdinary, IsPRankZero, coeff, iff_self, and_self]
  · intro p D hp h2
    constructor
    · rintro ⟨a, hn, hx⟩
      rcases casesNorm a hp ((coeff p a).mp hn) with h | ⟨r, hr, hi⟩
      · exact (hx h.1).elim
      · exact ⟨r, hr, fun h => hx (hi h)⟩
    · rintro ⟨r, hr, hn⟩
      have he : 2 * r * (2 * r) - D * 2 * 2 = 4 * (r * r - D) := by ring
      let a : QuadInt D := ⟨2 * r, 2, ⟨r * r - D, he⟩⟩
      refine ⟨a, (coeff p a).mpr ?_, ?_⟩
      · change (p : ℤ) ∣ (2 * r * (2 * r) - D * 2 * 2) / 4
        rw [he, Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)]
        exact hr
      · intro h
        have hd := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
          (show (p : ℤ) ∣ 2 * r from h)).resolve_right hn
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
        have := hp.two_le
        omega
  · intro p D a hp ht hd hi hb
    have hz : ¬ IsOrdinary p a ↔ a.x = 0 ∧ a.y = 0 := by
      rw [IsOrdinary, not_not, coeff]
      constructor
      · intro hn
        rcases casesNorm a hp hn with h | ⟨r, hr, _⟩
        · exact ⟨small ht h.1 (bounds hd hb).1, small ht h.2 (bounds hd hb).2⟩
        · exact (hi r hr).elim
      · rintro ⟨hx, hy⟩
        simp [quadNorm, hx, hy]
    refine ⟨hz, fun hn T => ?_⟩
    obtain ⟨hx, hy⟩ := hz.mp hn
    simp [frobPoly, quadTr, quadNorm, hx, hy]
    ring
  · intro p D a _ ht hd hb h
    have hx : quadTr a = 0 := small ht h.2 (bounds hd hb).1
    exact ⟨hx, fun T => by simp [frobPoly, hx]⟩
