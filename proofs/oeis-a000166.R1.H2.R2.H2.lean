import OMAReductions.R_oeis_a000166_R1_H2_R2

/- For even n, D_n is congruent to -44 modulo n-5. Every odd prime
   dividing n-5 is therefore a square modulo 11 by quadratic reciprocity.
   But 11*b^2-4 is congruent to 7, a nonsquare. -/

open OMA.R_oeis_a000166_R1_H2_R2

private lemma recip11 (p : ℕ) (hp : Nat.Prime p) (ho : p % 2 = 1)
    (hs : IsSquare (-44 : ZMod p)) : IsSquare (p : ZMod 11) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_cases e : p = 11
  · subst p; exact ⟨0,by rw [zero_mul]; exact (ZMod.natCast_eq_zero_iff 11 11).mpr (dvd_refl _)⟩
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hh
    have := hp.two_le
    omega
  have neg : IsSquare (-(11:ℕ) : ZMod p) := by
    obtain ⟨x,hx⟩ := hs
    refine ⟨x/2, ?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero two two),← hx]
    norm_num
  by_cases h : p % 4 = 1
  · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=11) h (by decide)).mp
    have t := neg.mul (ZMod.exists_sq_eq_neg_one_iff.mpr (show p%4 ≠ 3 by omega))
    simpa using t
  · have hp3 : p % 4 = 3 := by omega
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=11) (q:=p)
      (by decide) hp3 (Ne.symm e)).mpr
    intro sq
    obtain ⟨x,hx⟩ := neg
    obtain ⟨y,hy⟩ := sq
    have yn : y ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at hy
      have hdiv := (ZMod.natCast_eq_zero_iff 11 p).mp hy
      rcases (show Nat.Prime 11 by decide).eq_one_or_self_of_dvd p hdiv with a|a
      · exact hp.ne_one a
      · exact e a
    apply ZMod.exists_sq_eq_neg_one_iff.mp _ hp3
    refine ⟨x/y, ?_⟩
    rw [div_mul_div_comm,eq_div_iff (mul_ne_zero yn yn),← hx,← hy]
    ring

private theorem squareModEleven (m : ℕ) (ho : m%2 = 1) (x : ℤ)
    (h : (m : ℤ) ∣ x^2 - (-44)) : IsSquare (m : ZMod 11) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases e : m = 1
    · subst m; exact ⟨1,by decide⟩
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd e
    have hp2 : p % 2 = 1 := by
      rw [Nat.mul_mod] at ho
      by_contra hh
      rw [show p%2=0 by omega, zero_mul] at ho
      omega
    have hk : k % 2 = 1 := by rw [Nat.mul_mod,hp2,one_mul] at ho; omega
    rw [Nat.cast_mul] at h ⊢
    apply IsSquare.mul
    · apply recip11 p hp hp2
      have z := (ZMod.intCast_eq_intCast_iff_dvd_sub (-44) (x^2) p).mpr
        (dvd_trans (dvd_mul_right _ _) h)
      push_cast at z
      exact ⟨(x : ZMod p),by rw [z,pow_two]⟩
    · exact ih k (by nlinarith [hp.two_le,show 0<k by omega]) hk (dvd_trans (dvd_mul_left _ _) h)

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R2.H2 := by
  intro b a hb hn _ _ _ _ _ _ _ hs
  have he : (11*b^2+1)%2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hb]
  obtain ⟨m,hm⟩ : ∃ m, 11*b^2+1 = m+5 := ⟨11*b^2-4, by omega⟩
  obtain ⟨c,hc⟩ := u_period m 5
  have h5 : (-1:ℤ)^5 * (numDerangements 5 : ℤ) = -44 := by
    simp [numDerangements_add_two]
  rw [← hm, U_even _ he, hs, h5] at hc
  push_cast at hc
  have sq := squareModEleven m (by omega) (a : ℤ) ⟨c, by linear_combination hc⟩
  have z : (m : ZMod 11) = 7 := by
    rw [← ZMod.natCast_mod m 11, show m%11=7 by omega]
    decide
  rw [z] at sq
  obtain ⟨u,hu⟩ := sq
  exact (by decide : ∀ v : ZMod 11, (7 : ZMod 11) ≠ v*v) u hu
