import OMAReductions.R_oeis_a387959_R1

-- Reduction oeis-a387959.R1.H1.R1 of step oeis-a387959.R1.H1
-- Credit: @billylubanski
-- Use the last available prime P, which may exceed the modulus. An odd
-- prime pair modulo an odd d also works modulo 2d and 4d. A pair starting
-- with 2 does not lift, so only that case needs a separate result for 2d.
-- The last branch handles multiples of eight by half-difference and half-sum.

namespace OMA.R_oeis_a387959_R1_H1_R1

/-- Odd core without a collision with 2, up to and including the available prime. -/
def H1 : Prop := ∀ d P : ℕ, 7 ≤ d → Odd d → P.Prime → d ≤ P →
  (¬ ∃ t : ℕ, t.Prime ∧ 2 < t ∧ t ≤ P ∧ d ∣ (t-2)*t) →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ q ≤ P ∧ d ∣ (q-p)*(q+p-2)

/-- When 2 collides at d, find an odd pair by the first prime at or above 2d.
Two explicit odd pairs are handled in the reduction itself. -/
def H2 : Prop := ∀ d P : ℕ, 7 ≤ d → Odd d → P.Prime → 2*d ≤ P →
  (∃ t : ℕ, t.Prime ∧ 2 < t ∧ t ≤ P ∧ d ∣ (t-2)*t) →
  ¬ (2*d-1).Prime → ¬ (P-2*d).Prime →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ q ≤ P ∧ d ∣ (q-p)*(q+p-2)

/-- Residual multiples 4d of eight. The endpoint P is allowed. -/
def H3 : Prop := ∀ d P : ℕ, 8 ≤ d → Even d → P.Prime → 4*d ≤ P →
  ¬ (2*d-1).Prime → ¬ (2*d+3).Prime → ¬ (4*d-1).Prime → ¬ (P-2*d).Prime →
  ∃ x y : ℕ, 0 < x ∧ x+2 ≤ y ∧ y+x+1 ≤ P ∧ d ∣ x*y ∧
    (y-x+1).Prime ∧ (y+x+1).Prime

open OMA.S_oeis_a387959 OMA.R_oeis_a387959_R1

private lemma index_below {p n : ℕ} (hp : p.Prime) (hlt : p < prime (n + 1)) :
    ∃ i ∈ Set.Icc 1 n, prime i = p := by
  have he := Nat.nth_count hp
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime n := by
    simpa [prime, he] using hlt
  have hi := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp h
  exact ⟨Nat.count Nat.Prime p + 1, ⟨by omega, by omega⟩, by simpa [prime] using he⟩


private lemma next_bound {n m q k : ℕ} (hm : m < prime (n+1))
    (hcount : Nat.count Nat.Prime m.succ = k) (hnext : Nat.count Nat.Prime q.succ = k+1)
    (hne : n ≠ k) : q < prime (n+1) := by
  simp only [prime, Nat.add_sub_cancel] at hm ⊢
  have ha := (Nat.count_le_iff_le_nth inf_primes).mpr (Nat.succ_le_of_lt hm)
  apply Nat.succ_le_iff.mp
  apply (Nat.count_le_iff_le_nth inf_primes).mp
  omega

private lemma small_pair {n m : ℕ} (hn : 1 ≤ n)
    (hx : n ∉ ({1, 2, 4, 9} : Finset ℕ)) (hm : m < prime (n+1)) (hm0 : 0 < m) (small : m < 30 ∨ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < prime (n+1) ∧ (p - 1)^2 ≡ (q - 1)^2 [MOD m] := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  have h5 : 5 < prime (n+1) := by
    simp only [prime, Nat.add_sub_cancel]
    apply Nat.succ_le_iff.mp
    apply (Nat.count_le_iff_le_nth inf_primes).mp
    change Nat.count Nat.Prime 6 ≤ n
    have : Nat.count Nat.Prime 6 = 3 := by decide
    omega
  by_cases h2m : m = 2
  · subst m
    exact ⟨3, 5, by decide, by decide, by decide, h5, by decide⟩
  by_cases hp : m.Prime
  · have := hp.two_le
    refine ⟨2, m, by decide, hp, by omega, hm, Nat.modEq_iff_dvd.mpr ?_⟩
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    exact ⟨(m : ℤ) - 2, by ring⟩
  by_cases h26 : 26 ≤ m
  · have hlt := small.resolve_right hp
    interval_cases m
    · exact ⟨11, 17, by decide, by decide, by decide, by omega, by decide⟩
    · exact ⟨7, 13, by decide, by decide, by decide, by omega, by decide⟩
    · exact ⟨5, 11, by decide, by decide, by decide, by omega, by decide⟩
    · exact absurd (by decide) hp
  by_cases h9 : m = 9
  · subst m
    have ht : 11 < prime (n+1) := next_bound (k:=4) hm (by decide) (by decide) hx.2.2.1
    exact ⟨2, 11, by decide, by decide, by decide, ht, by decide⟩
  by_cases h25 : m = 25
  · subst m
    have ht : 29 < prime (n+1) := next_bound (k:=9) hm (by decide) (by decide) hx.2.2.2
    exact ⟨23, 29, by decide, by decide, by decide, ht, by decide⟩
  have hlt : m < 26 := by omega
  interval_cases m <;> first
    | exact absurd (by decide) hp
    | exact (h2m rfl).elim
    | exact (h9 rfl).elim
    | exact (h25 rfl).elim
    | exact ⟨3, 5, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨3, 7, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨5, 7, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨5, 11, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨2, 5, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨7, 13, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨11, 13, by decide, by decide, by decide, by omega, by decide⟩
    | exact ⟨3, 11, by decide, by decide, by decide, by omega, by decide⟩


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


lemma odd_case (h1 : H1) (h2 : H2) {m d P : ℕ} (hd : 7 ≤ d) (ho : Odd d)
    (hm : m = d ∨ m = 2*d ∨ m = 4*d) (hP : P.Prime) (hb : m ≤ P) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ P ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  by_cases direct : m = d ∧ ∃ t : ℕ, t.Prime ∧ 2 < t ∧ t ≤ P ∧ d ∣ (t-2)*t
  · obtain ⟨rfl,t,ht,ht2,htp,htd⟩ := direct
    exact ⟨2,t,Nat.prime_two,ht,ht2,htp,(pair_iff le_rfl ht2).mpr (by simpa using htd)⟩
  have pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 < p ∧ p < q ∧ q ≤ P ∧ d ∣ (q-p)*(q+p-2) := by
    by_cases ht : ∃ t : ℕ, t.Prime ∧ 2 < t ∧ t ≤ P ∧ d ∣ (t-2)*t
    · have hm' : m ≠ d := fun e => direct ⟨e,ht⟩
      have hb' : 2*d ≤ P := by omega
      by_cases ha : (2*d-1).Prime
      · refine ⟨3,_,Nat.prime_three,ha,by omega,by omega,by omega,?_⟩
        rw [show 2*d-1+3-2 = 2*d by omega]
        exact dvd_mul_of_dvd_right (dvd_mul_left d 2) _
      by_cases he : (P-2*d).Prime
      · have hp := hP.odd_of_ne_two (by omega)
        have h2p := he.two_le
        have := Nat.odd_iff.mp hp
        refine ⟨_,P,he,hP,by omega,by omega,le_rfl,?_⟩
        rw [show P-(P-2*d) = 2*d by omega]
        exact dvd_mul_of_dvd_left (dvd_mul_left d 2) _
      exact h2 d P hd ho hP hb' ht ha he
    exact h1 d P hd ho hP (by omega) ht
  obtain ⟨p,q,hp,hq,hp2,hpq,hqp,hdv⟩ := pair
  have e := lift_pair ho (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega))
    ((pair_iff hp.two_le hpq).mpr hdv)
  have hdiv : m ∣ 4*d := by
    rcases hm with rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨2,by ring⟩
    · exact dvd_refl _
  exact ⟨p,q,hp,hq,hpq,hqp,e.of_dvd hdiv⟩

lemma of_factors {m d x y P : ℕ} (hm : m ∣ 4*d) (hx : 0 < x) (hy : x+2 ≤ y)
    (hb : y+x+1 ≤ P) (hd : d ∣ x*y) (hp : (y-x+1).Prime) (hq : (y+x+1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ P ∧ (p-1)^2 ≡ (q-1)^2 [MOD m] := by
  have hl : y-x+1 < y+x+1 := by omega
  refine ⟨_, _, hp, hq, hl, hb, (pair_iff hp.two_le hl).mpr ?_⟩
  rw [show y+x+1-(y-x+1) = 2*x by omega, show y+x+1+(y-x+1)-2 = 2*y by omega,
    show 2*x*(2*y) = 4*(x*y) by ring]
  exact hm.trans (mul_dvd_mul_left 4 hd)

lemma four_core (h3 : H3) {d P : ℕ} (hd : 8 ≤ d) (hc : Even d) (hP : P.Prime) (hb : 4*d ≤ P) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ P ∧ (p-1)^2 ≡ (q-1)^2 [MOD 4*d] := by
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
  by_cases he : (P-2*d).Prime
  · refine ⟨_,P,he,hP,by omega,le_rfl,(pair_iff he.two_le (by omega)).mpr ?_⟩
    rw [show P-(P-2*d) = 2*d by omega, show P+(P-2*d)-2 = 2*(P-d-1) by omega]
    exact ⟨P-d-1,by ring⟩
  obtain ⟨x,y,hx,hy,hl,hdiv,hp,hq⟩ := h3 d P hd hc hP hb h h' h'' he
  exact of_factors (dvd_refl _) hx hy hl hdiv hp hq

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387959_R1.H1 := by
  intro h1 h2 h3 n hn hx m hnm hmp hinj
  have hm := hmp.trans_lt (prime_lt hn (Nat.lt_succ_self n))
  have pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < prime (n+1) ∧
      (p-1)^2 ≡ (q-1)^2 [MOD m] := by
    by_cases small : m < 30 ∨ m.Prime
    · exact small_pair hn hx hm (by omega) small
    push Not at small
    have aux : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ prime n ∧
        (p-1)^2 ≡ (q-1)^2 [MOD m] := by
      by_cases odd : Odd m
      · exact odd_case h1 h2 (by omega) odd (Or.inl rfl) (prime_prime n) hmp
      rw [Nat.odd_iff] at odd
      by_cases hd : 4 ∣ m
      · obtain ⟨d,rfl⟩ := hd
        by_cases he : Even d
        · exact four_core h3 (by omega) he (prime_prime n) hmp
        exact odd_case h1 h2 (by omega) (Nat.not_even_iff_odd.mp he)
          (Or.inr (Or.inr rfl)) (prime_prime n) hmp
      obtain ⟨d,ho,rfl⟩ : ∃ d : ℕ, Odd d ∧ m = 2*d :=
        ⟨m/2, Nat.odd_iff.mpr (by omega), by omega⟩
      exact odd_case h1 h2 (by omega) ho (Or.inr (Or.inl rfl)) (prime_prime n) hmp
    obtain ⟨p,q,hp,hq,hpq,hl,he⟩ := aux
    exact ⟨p,q,hp,hq,hpq,hl.trans_lt (prime_lt hn (Nat.lt_succ_self n)),he⟩
  obtain ⟨p, q, hp, hq, hpq, hqt, he⟩ := pair
  obtain ⟨i, hi, hip⟩ := index_below hp (hpq.trans hqt)
  obtain ⟨j, hj, hjq⟩ := index_below hq hqt
  have hij := hinj hi hj (by simpa only [hip, hjq] using
    (show (p-1)^2 % m = (q-1)^2 % m from he))
  subst j
  omega

end OMA.R_oeis_a387959_R1_H1_R1
