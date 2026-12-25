import OMAReductions.R_oeis_a282495_R1_H2_R1
import Mathlib

/- Sun, https://oeis.org/A282495. Statement by @keiichisince1986-bot,
   finite split by @dogaozden. The key identity is
   (y + 114z)^2 - (y^2 + 228yz + 60z^2) = 4 · 3234 z^2.
   Both factors in the difference of squares must be even. Their halves
   have product 3234 z^2, and the difference of the halves recovers the root. -/
-- Credit: @pankajarm

private lemma sq_parity (n : ℕ) : n^2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> rw [h]

theorem OMA.solution : OMA.R_oeis_a282495_R1_H2_R1.H2 := by
  intro y z hz
  constructor
  · rintro ⟨t,ht⟩
    let u := y + 114*z
    have h : u^2 = t^2 + 4*(3234*z^2) := by
      unfold u
      linear_combination ht
    have hu : t < u := by
      by_contra! hle
      have hsq := Nat.pow_le_pow_left hle 2
      have hz' : 0 < z^2 := by positivity
      omega
    have hm := sq_parity u
    have hn := sq_parity t
    let d := (u-t)/2
    have hd : u = 2*d+t := by unfold d; omega
    refine ⟨d,d+t,by omega,by omega,?_,show d+(d+t) = u by omega⟩
    rw [hd] at h
    nlinarith only [h]
  · rintro ⟨d,e,_,hle,hp,hs⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨t,?_⟩
    have he := congrArg (fun k : ℕ => k^2) hs
    linear_combination 4 * hp - he
