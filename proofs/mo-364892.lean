import OMAStatements.S_mo_364892
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  open OMA.S_mo_364892 in
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [twistP]; push_cast; ring
    · simp only [twistP]; rw [Nat.gcd_comm, Nat.gcd_rec, show (4 * n + 1) % 2 = 1 by omega]; rfl
    · simp only [twistP]; omega
    · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [twistP]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro b1 b2 h1 h2; omega
  · intro w b h1 h2; nlinarith
  · intro n t; simp only [twistAlex, alexPoly, det2]; ring
  · intro n; simp only [twistAlex, alexPoly, det2, twistP]; push_cast; constructor <;> ring
  · intro r s hr hs
    constructor
    · intro h
      have h1 : r - 1 ≥ 1 := by omega
      have h2 : s - 1 ≥ 2 := by omega
      have : (r - 1) * (s - 1) ≥ (r-1) * 2 := Nat.mul_le_mul_left _ h2
      have : r - 1 = 1 := by nlinarith
      have : s - 1 = 2 := by rw [this] at h; omega
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro t; simp only [trefoilAlex, alexPoly, det2]; ring
  · intro n hn; simp only [trefoilAlex, twistAlex, alexPoly, det2]; intro h; push_cast at h; omega
  · simp only [twistP, twistAlex, alexPoly, det2]; norm_num
