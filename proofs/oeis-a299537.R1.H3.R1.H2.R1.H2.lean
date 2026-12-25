import OMAReductions.R_oeis_a299537_R1_H3_R1_H2_R1
import Mathlib

/-!
# An exact remainder test for Sun's doubled-power condition, A299537

The forward parametrization and the proposed valuation test are from
@loisperrigon (desk 1202110). We prove both directions, including zero
remainder and the case c = 0. The indexing starts at 2·4^0 because 1
cannot be twice a natural number. Parent reduction by @dogaozden,
after @PieLord757 and the statement of @azmiozgen.
-/
-- Credit: @pankajarm

open OMA.S_oeis_a299537

private lemma scale_iff (x : ℕ) : IsPow4 (2*x) ↔ ∃ i : ℕ, x = 2 * 4^i := by
  constructor
  · rintro ⟨_|i, h⟩
    · simp only [pow_zero] at h
      omega
    · rw [pow_succ] at h
      exact ⟨i, by omega⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i+1, by ring⟩

private lemma ratio {s t : ℕ} (hs : IsPow4 (2*s)) (ht : IsPow4 (2*t)) (hst : s ≤ t) :
    ∃ i j : ℕ, s = 2*4^i ∧ t = s*4^j := by
  obtain ⟨i, rfl⟩ := (scale_iff s).mp hs
  obtain ⟨k, rfl⟩ := (scale_iff t).mp ht
  have h : i ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp (by omega)
  refine ⟨i, k-i, rfl, ?_⟩
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]

private lemma mod_three (j : ℕ) : ∃ c : ℕ, 4^j = 1 + 3*c := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨1+4*c, by rw [pow_succ, hc]; ring⟩

theorem OMA.solution : OMA.R_oeis_a299537_R1_H3_R1_H2_R1.H2 := by
  intro n
  constructor
  · rintro ⟨x, y, z, w, h, hx | hy, ht⟩
    · obtain ⟨i, j, hi, hj⟩ := ratio hx ht (by omega)
      obtain ⟨c, hc⟩ := mod_three j
      rw [hc, mul_add, mul_one, show x*(3*c) = 3*(x*c) by ring] at hj
      have he : y = x*c := by omega
      refine ⟨i, c, j, z^2+w^2, Or.inl hc.symm, ?_,
        Nat.eq_sq_add_sq_iff.mp ⟨z,w,rfl⟩⟩
      rw [← h, he, hi]
      ring
    · obtain ⟨i, j, hi, hj⟩ := ratio hy ht (by omega)
      have hy0 : 0 < y := by rw [hi]; positivity
      have h3 : 3 ≤ 4^j := by
        by_contra! ht'
        have hm := Nat.mul_lt_mul_of_pos_left ht' hy0
        omega
      let c := 4^j - 3
      have hc : c + 3 = 4^j := Nat.sub_add_cancel h3
      rw [← hc, mul_add] at hj
      have he : x = y*c := by omega
      refine ⟨i, c, j, z^2+w^2, Or.inr hc, ?_,
        Nat.eq_sq_add_sq_iff.mp ⟨z,w,rfl⟩⟩
      rw [← h, he, hi]
      ring
  · rintro ⟨i, c, j, R, hp, hn, hv⟩
    obtain ⟨z,w,rfl⟩ := Nat.eq_sq_add_sq_iff.mpr hv
    let s := 2*4^i
    have hs : IsPow4 (2*s) := (scale_iff s).mpr ⟨i,rfl⟩
    have hsj : IsPow4 (2*(s * 4^j)) := (scale_iff _).mpr
      ⟨i+j, by rw [pow_add]; unfold s; ring⟩
    rcases hp with h | h
    · refine ⟨s, s*c, z, w, ?_, Or.inl hs, ?_⟩
      · rw [hn]; unfold s; ring
      · rwa [show s + 3*(s*c) = s*4^j by rw [← h]; ring]
    · refine ⟨s*c, s, z, w, ?_, Or.inr hs, ?_⟩
      · rw [hn]; unfold s; ring
      · rwa [show s*c + 3*s = s*4^j by rw [← h]; ring]
