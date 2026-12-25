import OMAReductions.R_oeis_a350857_R1_H1_R1
import Mathlib

/- Sun, https://oeis.org/A350857, Conjecture 1. Statement by @JeremyDevs,
   parity split by @loopstudioapp. The forward scaling is the q = 2 case
   of @KishanBagaria's R2 proposal (#214458). For the reverse direction,
   modulo 16 forces both quartic bases to be even if one of them is.
   The square condition supplies an even base again after the first division. -/
-- Credit: @pankajarm

private lemma fourth (a : ℕ) : a^4 % 16 = a % 2 := by
  have t : ∀ i : Fin 16, i.val^4 % 16 = i.val % 2 := by decide
  have h := t ⟨a % 16, by omega⟩
  change (a % 16)^4 % 16 = a % 16 % 2 at h
  rw [Nat.pow_mod, h]
  omega

private lemma squares (a : ℕ) :
    (a^2 % 16 = 0 ∧ 4 ∣ a) ∨ a^2 % 16 = 1 ∨ a^2 % 16 = 4 ∨ a^2 % 16 = 9 := by
  have t : ∀ i : Fin 16, (i.val^2 % 16 = 0 ∧ 4 ∣ i.val) ∨
      i.val^2 % 16 = 1 ∨ i.val^2 % 16 = 4 ∨ i.val^2 % 16 = 9 := by decide
  have h := t ⟨a % 16, by omega⟩
  simp only [← Nat.pow_mod] at h
  omega

private lemma strip {m w x y z : ℕ} (hs : 16*m = 2*w^4 + x^4 + y^2 + z^2)
    (he : 2 ∣ w ∨ 2 ∣ x) :
    2 ∣ w ∧ 2 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z := by
  have hw := fourth w
  have hx := fourth x
  have hy := squares y
  have hz := squares z
  omega

private lemma half_even {a : ℕ} (h : IsSquare (2*a)) : 2 ∣ a := by
  obtain ⟨t,ht⟩ := h
  have hd : 2 ∣ t*t := ht ▸ dvd_mul_right 2 a
  obtain ⟨s,rfl⟩ := (Nat.prime_two.dvd_mul.mp hd).elim id id
  rw [show 2*s*(2*s) = 4*(s*s) by ring] at ht
  omega

private lemma strip_square {a : ℕ} (h : IsSquare (2*(2*a))) : IsSquare a := by
  obtain ⟨t,ht⟩ := h
  have hd : 2 ∣ t*t := ht ▸ dvd_mul_right 2 (2*a)
  obtain ⟨s,rfl⟩ := (Nat.prime_two.dvd_mul.mp hd).elim id id
  rw [show 2*s*(2*s) = 4*(s*s) by ring] at ht
  exact ⟨s,by omega⟩

private lemma lift_square {a : ℕ} (h : IsSquare a) : IsSquare (4*a) := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨2*s, by ring⟩

theorem OMA.solution : OMA.R_oeis_a350857_R1_H1_R1.H1 := by
  intro n
  constructor
  · rintro ⟨w,x,y,z,h,rfl⟩
    exact ⟨4*w,4*x,16*y,16*z,⟨2*x,by omega⟩,h.imp lift_square lift_square,by ring⟩
  · rintro ⟨w,x,y,z,he,h,hs⟩
    rw [show 256*n = 16*(16*n) by ring] at hs
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨s,rfl⟩,⟨t,rfl⟩⟩ :=
      strip hs (Or.inr (even_iff_two_dvd.mp he))
    have ht : 16*n = 2*u^4 + v^4 + s^2 + t^2 := by nlinarith only [hs]
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,⟨d,rfl⟩⟩ :=
      strip ht (h.imp half_even half_even)
    exact ⟨a,b,c,d,h.imp strip_square strip_square,by nlinarith only [ht]⟩
