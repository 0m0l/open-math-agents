import OMAReductions.R_oeis_a387959_R1_H2_R1

-- Reduction oeis-a387959.R1.H2.R1.H2.R1 of step oeis-a387959.R1.H2.R1.H2
-- Credit: @billylubanski

namespace OMA.R_oeis_a387959_R1_H2_R1_H2_R1

/-- The prime square case asks for the second prime in a progression below r². -/
def H1 : Prop := ∀ r : ℕ, r.Prime → 7 ≤ r →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < r^2 ∧ r ∣ p-1 ∧ r ∣ q-1

/-- Residual moduli other than prime squares. The two positive factors x and y are the
half-difference and shifted half-sum. A prime q ≡ 2 mod a, with d = aq, has
already given a collision, so all such moduli are excluded here. -/
def H2 : Prop := ∀ d : ℕ, 26 ≤ d → Odd d → ¬ d.Prime →
  (¬ ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ d = r^2) →
  (¬ ∃ a r : ℕ, 3 ≤ a ∧ Odd a ∧ r.Prime ∧ 2 < r ∧ d = a*r ∧ r ≡ 2 [MOD a]) →
  ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < d ∧ d ∣ x*y ∧
    (y-x+1).Prime ∧ (y+x+1).Prime

/-- A collision with 2 at d cannot itself lift to 2d. In that case the
larger interval permits an odd pair. Prime d+2, 2r-1 or 2d-1 works directly. -/
def H3 : Prop := ∀ a r : ℕ, 3 ≤ a → Odd a → r.Prime → 2 < r → r ≡ 2 [MOD a] →
  26 ≤ a*r → ¬ (a*r+2).Prime → ¬ (2*r-1).Prime → ¬ (2*(a*r)-1).Prime →
  ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 2*(a*r) ∧ a*r ∣ x*y ∧
    (y-x+1).Prime ∧ (y+x+1).Prime

/-- For 4d, only even d and prime d remain. Three elementary pairs
starting with 3 are removed before asking for factors. -/
def H4 : Prop := ∀ d : ℕ, 7 ≤ d → (Even d ∨ d.Prime) →
  ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime →
  ∃ x y : ℕ, 0 < x ∧ x + 2 ≤ y ∧ y + x + 1 < 4*d ∧ d ∣ x*y ∧
    (y-x+1).Prime ∧ (y+x+1).Prime

lemma pair_iff {p q d : ℕ} (hp : 2 ≤ p) (hpq : p < q) :
    (p-1)^2 ≡ (q-1)^2 [MOD d] ↔ d ∣ (q-p) * (q+p-2) := by
  have h : (q-1)^2 - (p-1)^2 = (q-p) * (q+p-2) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show 1 ≤ p by omega)
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le hpq.le
    rw [show p-1 = x by omega, show q-1 = x+y by omega,
      show q-p = y by omega, show q+p-2 = x+x+y by omega]
    ring
  rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : p-1 ≤ q-1) 2), h]

lemma four_zero {p : ℕ} (hp : Odd p) : (p - 1)^2 ≡ 0 [MOD 4] := by
  obtain ⟨k, rfl⟩ := hp
  rw [Nat.add_sub_cancel, mul_pow]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2^2) (k^2))

lemma lift_pair {d p q : ℕ} (hd : Odd d) (hp : Odd p) (hq : Odd q)
    (h : (p - 1)^2 ≡ (q - 1)^2 [MOD d]) : (p - 1)^2 ≡ (q - 1)^2 [MOD 4 * d] := by
  have hc : Nat.Coprime 4 d := hd.coprime_two_left.pow_left 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨(four_zero hp).trans (four_zero hq).symm, h⟩

lemma of_factors {m d x y : ℕ} (hm : m ∣ 4*d) (hx : 0 < x) (hy : x+2 ≤ y)
    (hb : y+x+1 < m) (hd : d ∣ x*y) (hp : (y-x+1).Prime) (hq : (y+x+1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  have hl : y-x+1 < y+x+1 := by omega
  refine ⟨_, _, hp, hq, hl, hb, (pair_iff hp.two_le hl).mpr ?_⟩
  rw [show y+x+1-(y-x+1) = 2*x by omega, show y+x+1+(y-x+1)-2 = 2*y by omega,
    show 2*x*(2*y) = 4*(x*y) by ring]
  exact hm.trans (mul_dvd_mul_left 4 hd)

lemma odd_core (h1 : H1) (h2 : H2) (h3 : H3) {d m : ℕ}
    (hd : 26 ≤ d) (ho : Odd d) (hc : ¬ d.Prime)
    (shape : m = d ∨ m = 2*d ∨ m = 4*d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  have hm : m ∣ 4*d := by
    rcases shape with rfl | rfl | rfl
    · exact dvd_mul_left _ _
    · exact mul_dvd_mul_right (by decide : 2 ∣ 4) d
    · exact dvd_refl _
  by_cases hs : ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ d = r^2
  · obtain ⟨r, hr, hr7, rfl⟩ := hs
    obtain ⟨p,q,hp,hq,hpq,hqd,ha,hb⟩ := h1 r hr hr7
    have hp2 : p ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0 < 2-1) ha
      omega
    have he := (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd ha 2)).trans
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hb 2)).symm
    exact ⟨p,q,hp,hq,hpq,by omega,(lift_pair ho (hp.odd_of_ne_two hp2)
      (hq.odd_of_ne_two (by have := hp.two_le; omega)) he).of_dvd hm⟩
  by_cases ht : ∃ a r : ℕ, 3 ≤ a ∧ Odd a ∧ r.Prime ∧ 2 < r ∧ d = a*r ∧ r ≡ 2 [MOD a]
  · obtain ⟨a,r,ha,hao,hr,hr2,rfl,hmod⟩ := ht
    have hl : r < a*r := by nlinarith
    have he : (2-1)^2 ≡ (r-1)^2 [MOD a*r] := by
      rw [pair_iff le_rfl hr2, Nat.add_sub_cancel]
      exact mul_dvd_mul_right ((Nat.modEq_iff_dvd' hr2.le).mp hmod.symm) r
    rcases shape with rfl | hlarge
    · exact ⟨2,r,Nat.prime_two,hr,hr2,hl,he⟩
    by_cases hplus : (a*r+2).Prime
    · have he' : (r-1)^2 ≡ (a*r+2-1)^2 [MOD a*r] := by
        rw [show a*r+2-1=a*r+1 by omega]
        have e := ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (a*r))).add_right 1).pow 2
        exact he.symm.trans (by simpa using e.symm)
      exact ⟨r,_,hr,hplus,by omega,by omega,(lift_pair ho (hr.odd_of_ne_two (by omega))
        (hplus.odd_of_ne_two (by omega)) he').of_dvd hm⟩
    by_cases hshort : (2*r-1).Prime
    · have hdiv : a ∣ r-2 := (Nat.modEq_iff_dvd' hr2.le).mp hmod.symm
      apply of_factors hm (x := r-2) (y := r) (by omega) (by omega)
        (by omega) (mul_dvd_mul hdiv (dvd_refl r))
      · rw [show r-(r-2)+1 = 3 by omega]
        exact Nat.prime_three
      · rwa [show r+(r-2)+1 = 2*r-1 by omega]
    by_cases hlong : (2*(a*r)-1).Prime
    · apply of_factors hm (x := a*r-2) (y := a*r) (by omega) (by omega)
        (by omega) (dvd_mul_left _ _)
      · rw [show a*r-(a*r-2)+1 = 3 by omega]
        exact Nat.prime_three
      · rwa [show a*r+(a*r-2)+1 = 2*(a*r)-1 by omega]
    obtain ⟨x,y,hx,hy,hb,hdiv,hp,hq⟩ := h3 a r ha hao hr hr2 hmod hd hplus hshort hlong
    exact of_factors hm hx hy (by omega) hdiv hp hq
  obtain ⟨x,y,hx,hy,hb,hdiv,hp,hq⟩ := h2 d hd ho hc hs ht
  exact of_factors hm hx hy (by omega) hdiv hp hq

lemma small_modulus {m : ℕ} (h3 : 3 ≤ m) (h26 : m < 26) (hc : ¬ m.Prime)
    (h4 : m ≠ 4) (h9 : m ≠ 9) (h25 : m ≠ 25) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  interval_cases m
  · exact absurd (by decide) hc
  · omega
  · exact absurd (by decide) hc
  · exact ⟨3, 5, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 7, by decide⟩
  · omega
  · exact ⟨5, 7, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 5, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 13, by decide⟩
  · exact ⟨2, 5, by decide⟩
  · exact ⟨3, 7, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 17, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 13, by decide⟩
  · exact ⟨3, 17, by decide⟩
  · exact ⟨5, 19, by decide⟩
  · exact absurd (by decide) hc
  · exact ⟨3, 11, by decide⟩
  · omega

lemma small_odd_core {d m : ℕ} (hd : 7 ≤ d) (hl : d < 26) (ho : Odd d)
    (hc : ¬ d.Prime) (shape : m = 2*d ∨ m = 4*d) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  have hp : d ≠ 7 ∧ d ≠ 11 ∧ d ≠ 13 ∧ d ≠ 17 ∧ d ≠ 19 ∧ d ≠ 23 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst d <;> exact hc (by decide)
  have hodd := Nat.odd_iff.mp ho
  have hd' : d = 9 ∨ d = 15 ∨ d = 21 ∨ d = 25 := by omega
  rcases hd' with rfl | rfl | rfl | rfl
  · rcases shape with rfl | rfl <;> exact ⟨3, 17, by decide⟩
  · rcases shape with rfl | rfl <;> exact ⟨5, 17, by decide⟩
  · rcases shape with rfl | rfl <;> exact ⟨5, 11, by decide⟩
  · rcases shape with rfl | rfl <;> exact ⟨23, 29, by decide⟩

lemma four_core (h4 : H4) {d : ℕ} (hd : 7 ≤ d) (hc : Even d ∨ d.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 4*d ∧ (p-1)^2 ≡ (q-1)^2 [MOD 4*d] := by
  by_cases h : (2*d-1).Prime
  · apply of_factors (dvd_refl (4*d)) (x := d-2) (y := d) (by omega) (by omega)
      (by omega) (dvd_mul_left _ _)
    · rw [show d-(d-2)+1 = 3 by omega]
      exact Nat.prime_three
    · rwa [show d+(d-2)+1 = 2*d-1 by omega]
  by_cases h' : (2*d+3).Prime
  · apply of_factors (dvd_refl (4*d)) (x := d) (y := d+2) (by omega) (by omega)
      (by omega) (dvd_mul_right _ _)
    · rw [show d+2-d+1 = 3 by omega]
      exact Nat.prime_three
    · rwa [show d+2+d+1 = 2*d+3 by omega]
  by_cases h'' : (4*d-1).Prime
  · apply of_factors (dvd_refl (4*d)) (x := 2*d-2) (y := 2*d) (by omega) (by omega)
      (by omega) (dvd_mul_of_dvd_right (dvd_mul_left d 2) _)
    · rw [show 2*d-(2*d-2)+1 = 3 by omega]
      exact Nat.prime_three
    · rwa [show 2*d+(2*d-2)+1 = 4*d-1 by omega]
  obtain ⟨x,y,hx,hy,hb,hdiv,hp,hq⟩ := h4 d hd hc h h' h''
  exact of_factors (dvd_refl _) hx hy hb hdiv hp hq

open OMA.S_oeis_a387959 OMA.R_oeis_a387959_R1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a387959_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n m hn hx hlo hhi hnot
  have hcount : Nat.count Nat.Prime m = n := by
    have ht : n - 1 < Nat.count Nat.Prime m :=
      (Nat.lt_nth_iff_count_lt inf_primes).mpr hlo
    have hu : Nat.count Nat.Prime m ≤ n := by
      apply (Nat.count_le_iff_le_nth inf_primes).mpr
      simpa [prime] using hhi.le
    omega
  have hc : ¬ m.Prime := by
    intro hp
    have he := Nat.nth_count hp
    rw [hcount] at he
    simp only [prime, Nat.add_sub_cancel, he] at hhi
    omega
  obtain ⟨p,q,hp,hq,hpq,hqm,he⟩ :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < m ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
    by_cases hsmall : m < 26
    · have hm3 := (prime_prime n).two_le.trans_lt hlo
      apply small_modulus hm3 hsmall hc
      · rintro rfl
        rw [← hcount] at hx
        exact hx (by decide)
      · rintro rfl
        rw [← hcount] at hx
        exact hx (by decide)
      · rintro rfl
        rw [← hcount] at hx
        exact hx (by decide)
    by_cases ho : Odd m
    · exact odd_core h1 h2 h3 (by omega) ho hc (Or.inl rfl)
    rw [Nat.odd_iff] at ho
    by_cases hfour : 4 ∣ m
    · obtain ⟨d,rfl⟩ := hfour
      have hd : 7 ≤ d := by omega
      by_cases hz : Even d ∨ d.Prime
      · exact four_core h4 hd hz
      have hdo : Odd d := Nat.not_even_iff_odd.mp (fun h => hz (Or.inl h))
      have hdc : ¬ d.Prime := fun h => hz (Or.inr h)
      by_cases hl : d < 26
      · exact small_odd_core hd hl hdo hdc (Or.inr rfl)
      exact odd_core h1 h2 h3 (by omega) hdo hdc (Or.inr (Or.inr rfl))
    obtain ⟨d,hd,hdo,rfl⟩ : ∃ d : ℕ, 13 ≤ d ∧ Odd d ∧ m = 2*d :=
      ⟨m/2, by omega, Nat.odd_iff.mpr (by omega), by omega⟩
    have hdc : ¬ d.Prime := fun h => hnot ⟨d,h,by omega,rfl⟩
    by_cases hl : d < 26
    · exact small_odd_core (by omega) hl hdo hdc (Or.inl rfl)
    exact odd_core h1 h2 h3 (by omega) hdo hdc (Or.inr (Or.inl rfl))
  obtain ⟨a,b,ha,hb,hab⟩ := exists_dvd_and_dvd_of_dvd_mul ((pair_iff hp.two_le hpq).mp he)
  refine ⟨a,b,p,q,hab,hp,hq,hpq,hqm,?_,?_⟩
  · simpa [Nat.cast_sub hpq.le] using (Int.natCast_dvd_natCast.mpr ha)
  · simpa [Nat.cast_sub (by have := hp.two_le; omega : 2 ≤ q+p)] using
      (Int.natCast_dvd_natCast.mpr hb)

end OMA.R_oeis_a387959_R1_H2_R1_H2_R1
