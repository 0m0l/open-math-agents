import OMAReductions.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2

-- Credit: @Deldor14

/-! Square roots and gap bounds for a hypothetical extension of a regular quadruple. -/

namespace RegularFive

-- The two consecutive squares around (s*t)^2 force both gap bounds.
private lemma gap (a b c r s t : ℕ) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hr : a*b+1 = r^2) (hs : a*c+1 = s^2) (ht : b*c+1 = t^2) :
    s*t < c*r ∧ a+b+2*r ≤ c := by
  have ar : a < r := by
    by_contra! h
    linarith only [Nat.pow_le_pow_left h 2, hr, Nat.mul_lt_mul_of_pos_left hab ha]
  have hc : 1 < c := by omega
  have eq : (s*t)^2 + c*c = (c*r)^2 + c*(a+b) + 1 := by
    rw [mul_pow, mul_pow, ← hr, ← hs, ← ht]
    ring
  have lt : s*t < c*r := by
    by_contra! h
    rcases h.eq_or_lt with h' | h'
    · rw [h'] at eq
      rcases le_or_gt c (a+b) with h₁ | h₁
      · linarith only [eq, Nat.mul_le_mul_left c h₁]
      · linarith only [eq, hc, Nat.mul_le_mul_left c (Nat.succ_le_of_lt h₁)]
    · have h₁ : a+b < c+2*r := by omega
      linarith only [eq, Nat.pow_le_pow_left (Nat.succ_le_of_lt h') 2,
        Nat.mul_lt_mul_of_pos_left h₁ (by omega : 0 < c)]
  refine ⟨lt, ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show c*r ≠ 0 by omega)
  have h₁ := Nat.pow_le_pow_left (show s*t ≤ k by omega) 2
  have h₂ : c*(a+b+2*r) ≤ c*c := by
    have he : (c*r)^2 + 1 = k^2 + 2*(c*r) := by rw [hk, Nat.succ_eq_add_one]; ring
    linarith only [eq, h₁, he]
  exact Nat.le_of_mul_le_mul_left h₂ (by omega)

private lemma extSq (a b c d r s t : ℕ)
    (hr : a*b+1 = r^2) (hs : a*c+1 = s^2) (ht : b*c+1 = t^2)
    (hd : d = a+b+c+2*a*b*c+2*(r*s*t)) :
    a*d+1 = (a*t+r*s)^2 := by
  rw [hd, add_sq, mul_pow, mul_pow, ← hr, ← hs, ← ht]
  ring

end RegularFive

open RegularFive DiophantineTuple

theorem OMA.solution : OMA.R_DiophantineTuple_noIntegralDiophantineFiveTuple_R1_H1_R2.H1 := by
  intro a b c d e ha hab hbc hcd hde hd h
  have roots : ∀ i ∈ ({a,b,c,d,e} : Finset ℕ), ∀ j ∈ ({a,b,c,d,e} : Finset ℕ),
      i < j → ∃ k : ℕ, i*j+1 = k^2 := by
    intro i hi j hj hij
    obtain ⟨k, hk⟩ := h.2 i hi j hj hij.ne
    exact ⟨k, by simpa only [pow_two] using hk⟩
  obtain ⟨r, hr⟩ := roots a (by simp) b (by simp) hab
  obtain ⟨s, hs⟩ := roots a (by simp) c (by simp) (by omega)
  obtain ⟨t, ht⟩ := roots b (by simp) c (by simp) hbc
  obtain ⟨x, hx⟩ := roots a (by simp) e (by simp) (by omega)
  obtain ⟨y, hy⟩ := roots b (by simp) e (by simp) (by omega)
  obtain ⟨z, hz⟩ := roots c (by simp) e (by simp) (by omega)
  obtain ⟨w, hw⟩ := roots d (by simp) e (by simp) hde
  have hd' : d = a+b+c+2*a*b*c+2*(r*s*t) := by
    unfold regularExtension at hd
    rw [hr, hs, ht, ← mul_pow, ← mul_pow, pow_two, Nat.sqrt_eq] at hd
    exact hd
  have had := extSq a b c d r s t hr hs ht hd'
  have hbd := extSq b a c d r t s (by rwa [mul_comm b a]) ht hs (by rw [hd']; ring)
  have hc' := extSq c a b d s t r (by rwa [mul_comm c a]) (by rwa [mul_comm c b])
    hr (by rw [hd']; ring)
  obtain ⟨lt, ge⟩ := gap c d e _ z w (by omega) hcd hde hc' hz hw
  refine ⟨r,s,t,x,y,z,w,hr,hs,ht,had,hbd,hc',hx,hy,hz,hw,?_,?_,?_,
    (gap a b c r s t ha hab hbc hr hs ht).1,ge,lt⟩
  · rw [← hz, ← hx]; ring
  · rw [← hz, ← hy]; ring
  · rw [← hz, ← hw]; ring
