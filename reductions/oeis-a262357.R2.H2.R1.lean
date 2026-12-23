import OMAReductions.R_oeis_a262357_R2

-- Reduction oeis-a262357.R2.H2.R1 of step oeis-a262357.R2.H2
-- Credit: @Sovexe

namespace OMA.R_oeis_a262357_R2_H2_R1

open OMA.S_oeis_a262357

/-- The unique tuple has no common prime divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 ≠ 0 → a n = 1 →
    ∀ w x y z : ℕ, P n w x y z →
    (∀ p : ℕ, p.Prime → p ∣ w → p ∣ x → p ∣ y → p ∣ z → False) →
    n ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ)

/-- Only eight families need a new representation under odd prime scaling.
The scaled old tuple cannot satisfy the last condition. -/
def H2 : Prop :=
  ∀ m ∈ ({1, 3, 11, 43, 547, 763, 1739, 6783} : Finset ℕ),
    ∀ p : ℕ, p.Prime → 2 < p →
      ∃ w x y z : ℕ, P (p^2*m) w x y z ∧ ¬ (p ∣ w ∧ p ∣ x ∧ p ∣ y ∧ p ∣ z)

lemma cancel_square (p q : ℕ) (hp : 0 < p) (h : IsSquare (p^4*q)) : IsSquare q := by
  obtain ⟨r, hr⟩ := h
  have dvd : (p^2)^2 ∣ r^2 := ⟨q, by rw [pow_two r, ← hr, ← pow_mul]⟩
  obtain ⟨s, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dvd
  refine ⟨s, Nat.eq_of_mul_eq_mul_left (show 0 < p^4 by positivity) ?_⟩
  rw [hr]
  ring

lemma scale (p n w x y z : ℕ) (hp : 0 < p) :
    P (p^2*n) (p*w) (p*x) (p*y) (p*z) ↔ P n w x y z := by
  unfold P
  rw [show (p*w)^2+(p*x)^2+(p*y)^2+(p*z)^2 = p^2*(w^2+x^2+y^2+z^2) by ring,
    show (p*w)^2*(p*x)^2 + 5*(p*x)^2*(p*y)^2 + 80*(p*y)^2*(p*z)^2 + 20*(p*z)^2*(p*w)^2 =
      p^4*(w^2*x^2+5*x^2*y^2+80*y^2*z^2+20*z^2*w^2) by ring]
  constructor
  · rintro ⟨hw, he, hs⟩
    exact ⟨(Nat.mul_pos_iff_of_pos_left hp).mp hw, Nat.eq_of_mul_eq_mul_left (by positivity) he,
      cancel_square _ _ hp hs⟩
  · rintro ⟨hw, he, r, hr⟩
    exact ⟨Nat.mul_pos hp hw, congrArg (p^2 * ·) he, p^2*r, by rw [hr]; ring⟩

lemma unique_tuple {n : ℕ} (one : a n = 1) {w x y z u v r s : ℕ}
    (h : P n w x y z) (g : P n u v r s) : (w,x,y,z) = (u,v,r,s) := by
  unfold a at one
  obtain ⟨t, ht⟩ := Set.ncard_eq_one.mp one
  have same (b : ℕ × ℕ × ℕ × ℕ) (hb : P n b.1 b.2.1 b.2.2.1 b.2.2.2) : b = t := by
    rw [← Set.mem_singleton_iff, ← ht]
    exact hb
  exact (same (w,x,y,z) h).trans (same (u,v,r,s) g).symm

lemma descend (p n w x y z : ℕ) (hp : 0 < p)
    (h : P (p^2*n) (p*w) (p*x) (p*y) (p*z)) (one : a (p^2*n) = 1) : a n = 1 := by
  unfold a
  apply Set.ncard_eq_one.mpr
  refine ⟨(w,x,y,z), ?_⟩
  ext ⟨u,v,r,s⟩
  rw [Set.mem_singleton_iff]
  change P n u v r s ↔ _
  constructor
  · intro g
    have eq := unique_tuple one ((scale p n u v r s hp).mpr g) h
    simpa only [Prod.mk.injEq, Nat.mul_right_inj hp.ne'] using eq
  · intro eq
    cases eq
    exact (scale _ _ _ _ _ _ hp).mp h

theorem main : H1 → H2 → OMA.R_oeis_a262357_R2.H2 := by
  intro prim families n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn mod4 one
    have card := one
    unfold a at card
    obtain ⟨⟨w,x,y,z⟩, seteq⟩ := Set.ncard_eq_one.mp card
    have h : P n w x y z := by
      change (w,x,y,z) ∈ {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}
      rw [seteq]
      exact Set.mem_singleton _
    apply prim n hn mod4 one w x y z h
    intro p pp dw dx dy dz
    obtain ⟨w, rfl⟩ := dw
    obtain ⟨x, rfl⟩ := dx
    obtain ⟨y, rfl⟩ := dy
    obtain ⟨z, rfl⟩ := dz
    let m := w^2+x^2+y^2+z^2
    have eq : n = p^2*m := by rw [← h.2.1]; dsimp [m]; ring
    have pm : 0 < m := by
      by_contra! hm
      rw [show m = 0 by omega, mul_zero] at eq
      omega
    have notfour : n % 4 ≠ 0 := mod4
    have big : 2 < p := by
      have := pp.two_le
      by_contra! le
      rw [show p = 2 by omega] at eq
      norm_num at eq
      omega
    have mm : m % 4 ≠ 0 := by
      intro bad
      rw [eq] at notfour
      exact notfour (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero bad) _))
    have lt : m < n := by
      rw [eq]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < p^2 by nlinarith) pm
    rw [eq] at h one
    have old := ih m lt pm mm (descend p m w x y z pp.pos h one)
    obtain ⟨u,v,r,s,g,new⟩ := families m old p pp big
    have same := unique_tuple one g h
    simp only [Prod.mk.injEq] at same
    rcases same with ⟨rfl,rfl,rfl,rfl⟩
    exact new ⟨dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..,dvd_mul_right ..⟩

end OMA.R_oeis_a262357_R2_H2_R1
