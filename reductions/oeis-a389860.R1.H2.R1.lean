import OMAReductions.R_oeis_a389860_R1

/-!
When a three-element totient fibre has integral mean and all its members are
multiples of four, all three must also be multiples of nine. The switch
between 2t and 3t proves this by comparing their contributions modulo three.
Odd-factor substitutions give four necessary divisors when a multiple of nine
has no replacement coprime to three.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H2_R1

private lemma replace_odd_factor {a b t : ℕ} (ht : 0 < t) (hb : 0 < b)
    (ha4 : Nat.Coprime 4 a) (hb3 : ¬ 3 ∣ b) (ht3 : ¬ 3 ∣ t)
    (he : (b * t).totient = (a * t).totient) :
    ∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = (a * t).totient ∧ (4 ∣ a * t → 4 ∣ z) :=
  ⟨b * t, Nat.mul_pos hb ht, Nat.prime_three.not_dvd_mul hb3 ht3, he,
    fun h => dvd_mul_of_dvd_right (ha4.dvd_of_dvd_mul_left h) b⟩

/-- A multiple of nine can be replaced by a preimage coprime to three,
preserving divisibility by four, unless it contains one of four divisors. -/
theorem nine_alternatives {a : ℕ} (ha : 0 < a) (h9 : 9 ∣ a) :
    (∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = a.totient ∧ (4 ∣ a → 4 ∣ z)) ∨
      81 ∣ a ∨ 27 * 19 ∣ a ∨ 63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a := by
  by_cases h81 : 81 ∣ a
  · exact Or.inr (Or.inl h81)
  by_cases h27 : 27 ∣ a
  · obtain ⟨t, rfl⟩ := h27
    by_cases h19 : 19 ∣ t
    · exact Or.inr (Or.inr (Or.inl (Nat.mul_dvd_mul_left 27 h19)))
    have h3 : ¬ 3 ∣ t := by omega
    left
    apply replace_odd_factor (b := 19) (by omega) (by decide) (by decide) (by decide) h3
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 19) h19,
      Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 3),
      show Nat.totient 27 = 18 by decide]
  obtain ⟨t, rfl⟩ := h9
  have h3 : ¬ 3 ∣ t := by omega
  by_cases h7 : 7 ∣ t
  · obtain ⟨u, rfl⟩ := h7
    have hu3 : ¬ 3 ∣ u := fun h => h3 (dvd_mul_of_dvd_right h 7)
    have h9u := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2
    by_cases hu7 : 7 ∣ u
    · by_cases hu43 : 43 ∣ u
      · right; right; right; right
        have h := (by decide : Nat.Coprime 7 43).mul_dvd_of_dvd_of_dvd hu7 hu43
        simpa only [show 9 * 49 * 43 = 9 * (7 * (7 * 43)) by decide, Nat.mul_assoc] using
          (Nat.mul_dvd_mul_left 9 (Nat.mul_dvd_mul_left 7 h))
      left
      rw [show 9 * (7 * u) = 63 * u by omega]
      apply replace_odd_factor (b := 43) (by omega) (by decide) (by decide) (by decide) hu3
      rw [show 63 * u = 9 * (7 * u) by omega, Nat.totient_mul h9u,
        Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) hu7,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) hu43,
        show Nat.totient 9 = 6 by decide]
      omega
    · by_cases hu37 : 37 ∣ u
      · right; right; right; left
        simpa only [show 63 = 9 * 7 by decide, Nat.mul_assoc] using Nat.mul_dvd_mul_left 63 hu37
      left
      rw [show 9 * (7 * u) = 63 * u by omega]
      apply replace_odd_factor (b := 37) (by omega) (by decide) (by decide) (by decide) hu3
      rw [show 63 * u = 9 * (7 * u) by omega, Nat.totient_mul h9u,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) hu7,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 37) hu37,
        show Nat.totient 9 = 6 by decide]
      omega
  · left
    apply replace_odd_factor (b := 7) (by omega) (by decide) (by decide) (by decide) h3
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7,
      Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2),
      show Nat.totient 9 = 6 by decide]

private lemma blocker_totient {a : ℕ}
    (h : 81 ∣ a ∨ 27 * 19 ∣ a ∨ 63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a) : 27 ∣ a.totient := by
  rcases h with h | h | h | h
  · exact (by decide : 27 ∣ Nat.totient 81).trans (Nat.totient_dvd_of_dvd h)
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h)
    rw [Nat.totient_mul (by decide : Nat.Coprime 27 19)]
    decide
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h)
    rw [Nat.totient_mul (by decide : Nat.Coprime 63 37)]
    decide
  · apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd ((by decide : 63 * 43 ∣ 9 * 49 * 43).trans h))
    rw [Nat.totient_mul (by decide : Nat.Coprime 63 43)]
    decide

/-- Every totient value not divisible by 27 has a preimage coprime to 3. -/
theorem preimage_avoiding_three (a : ℕ) (hk : ¬ 27 ∣ a.totient) :
    ∃ z : ℕ, 0 < z ∧ ¬ 3 ∣ z ∧ z.totient = a.totient := by
  have ha : 0 < a := by
    by_contra! h
    obtain rfl : a = 0 := by omega
    exact hk (by simp)
  by_cases h9 : 9 ∣ a
  · rcases nine_alternatives ha h9 with ⟨z, hz, h3, he, _⟩ | h
    · exact ⟨z, hz, h3, he⟩
    · exact (hk (blocker_totient h)).elim
  by_cases h3 : 3 ∣ a
  · obtain ⟨t, rfl⟩ := h3
    have ht : ¬ 3 ∣ t := by omega
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three ht]
    by_cases h2 : 2 ∣ t
    · exact ⟨2 * t, by omega, Nat.prime_three.not_dvd_mul (by decide) ht,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2⟩
    · have ho : Odd t := Nat.odd_iff.mpr (by omega)
      refine ⟨4 * t, by omega, Nat.prime_three.not_dvd_mul (by decide) ht, ?_⟩
      rw [Nat.totient_mul (ho.coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]
  · exact ⟨a, ha, h3, rfl⟩

private lemma paired {s : Finset ℕ} {k z : ℕ}
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (h4 : 4 ∣ z) (hz : z ∈ s) (h9 : ¬ 9 ∣ z) :
    ∃ t : ℕ, 0 < t ∧ ¬ 3 ∣ t ∧ 2 * t ∈ s ∧ 3 * t ∈ s ∧ (z = 2 * t ∨ z = 3 * t) := by
  obtain ⟨hp, he⟩ := (hs z).mp hz
  have eqphi (t : ℕ) (ht : 2 ∣ t) (ht3 : ¬ 3 ∣ t) : (2*t).totient = (3*t).totient := by
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two ht,
      Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three ht3]
  by_cases h3 : 3 ∣ z
  · obtain ⟨t, rfl⟩ := h3
    have ht3 : ¬ 3 ∣ t := by omega
    exact ⟨t, by omega, ht3, (hs _).mpr ⟨by omega, (eqphi t (by omega) ht3).trans he⟩,
      hz, Or.inr rfl⟩
  · obtain ⟨t, rfl⟩ := (by omega : 2 ∣ z)
    have ht3 : ¬ 3 ∣ t := by omega
    exact ⟨t, by omega, ht3, hz, (hs _).mpr ⟨by omega, (eqphi t (by omega) ht3).symm.trans he⟩,
      Or.inl rfl⟩

private lemma integral_pair_all_four {k : ℕ} (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = 2)
    (hm : 2 ∣ ∑ v ∈ s, v) : ∀ v ∈ s, 4 ∣ v := by
  obtain ⟨_, hf | ⟨x, y, hx, _, shape, _, _, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (n := 2) (by decide) s hs hc hm
  · exact hf
  · have hxo := Nat.odd_iff.mp hx
    have hxy : x ≠ y := by omega
    have h2y : 2*x ≠ y := by omega
    have hx2 : x ≠ 2*x := by omega
    simp [hset, hx2, hxy, h2y] at hc

private lemma pair_from_not_nine {k z : ℕ} (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = 2)
    (hf : ∀ v ∈ s, 4 ∣ v) (hz : z ∈ s) (h9 : ¬ 9 ∣ z) :
    ∃ t : ℕ, 0 < t ∧ 4 ∣ t ∧ ¬ 3 ∣ t ∧ s = {2*t, 3*t} := by
  obtain ⟨t, ht, ht3, h2, h3, _⟩ := paired hs (hf z hz) hz h9
  have htf := hf (3*t) h3
  refine ⟨t, ht, by omega, ht3, ?_⟩
  have hne : 2*t ≠ 3*t := by omega
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, h2, h3]
  · simp [hc, hne]

/-- Away from multiples of 27, a two-element integral-mean fibre has the
specific ratio 3/2. Both elements are multiples of four. -/
theorem integral_pair_shape {k : ℕ} (hk : ¬ 27 ∣ k) (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = 2)
    (hm : 2 ∣ ∑ v ∈ s, v) :
    ∃ t : ℕ, 0 < t ∧ 4 ∣ t ∧ ¬ 3 ∣ t ∧ s = {2*t, 3*t} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he := ((hs a).mp ha).2
  obtain ⟨z, hz, hz3, hza⟩ := preimage_avoiding_three a (he ▸ hk)
  exact pair_from_not_nine s hs hc (integral_pair_all_four s hs hc hm)
    ((hs z).mpr ⟨hz, hza.trans he⟩) (by omega)

/-- The totient divisor contributed by the four prime squares forced by the
ratio 3/2, together with the factor eight in its smaller member. -/
theorem ratio_pair_value {t : ℕ} (h4 : 4 ∣ t) (hq : 59455 ^ 2 ∣ t) :
    9626953600 ∣ (2*t).totient := by
  have hd := Nat.mul_dvd_mul_left 2
    ((by decide : Nat.Coprime 4 (59455 ^ 2)).mul_dvd_of_dvd_of_dvd h4 hq)
  apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd hd)
  rw [show 2 * (4 * 59455 ^ 2) = 8 * (5^2 * (11^2 * (23^2 * 47^2))) by decide,
    Nat.totient_mul (by decide : Nat.Coprime 8 (5^2 * (11^2 * (23^2 * 47^2)))),
    Nat.totient_mul (by decide : Nat.Coprime (5^2) (11^2 * (23^2 * 47^2))),
    Nat.totient_mul (by decide : Nat.Coprime (11^2) (23^2 * 47^2)),
    Nat.totient_mul (by decide : Nat.Coprime (23^2) (47^2)),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 5) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 11) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 23) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 47) 1,
    show Nat.totient 8 = 4 by decide]
  decide

/-- A singleton or a three-member integral-mean fibre of multiples of four
must consist entirely of multiples of nine. -/
theorem all_nine {s : Finset ℕ} {k : ℕ}
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hf : ∀ v ∈ s, 4 ∣ v)
    (hc : s.card = 1 ∨ s.card = 3) (hm : s.card = 3 → 3 ∣ ∑ v ∈ s, v) :
    ∀ v ∈ s, 9 ∣ v := by
  intro v hv
  by_contra h9
  obtain ⟨t, ht, ht3, h2t, h3t, _⟩ := paired hs (hf v hv) hv h9
  have hab : 2*t ≠ 3*t := by omega
  rcases hc with hc | hc
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
    simp only [hu, Finset.mem_singleton] at h2t h3t
    omega
  have hb : 3*t ∈ s.erase (2*t) := Finset.mem_erase.mpr ⟨hab.symm, h3t⟩
  have hc1 : ((s.erase (2*t)).erase (3*t)).card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem h2t, hc]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
  have hum : u ∈ (s.erase (2*t)).erase (3*t) := by simp [hu]
  obtain ⟨hub, hum'⟩ := Finset.mem_erase.mp hum
  obtain ⟨hua, hus⟩ := Finset.mem_erase.mp hum'
  have hset : s = {2*t, 3*t, u} := calc
    s = insert (2*t) (s.erase (2*t)) := (Finset.insert_erase h2t).symm
    _ = insert (2*t) (insert (3*t) ((s.erase (2*t)).erase (3*t))) := by rw [Finset.insert_erase hb]
    _ = _ := by rw [hu]
  have hsum := hm hc
  simp [hset, hab, hua.symm, hub.symm] at hsum
  have hu3 : ¬ 3 ∣ u := by omega
  obtain ⟨r, _, _, _, h3r, hur⟩ := paired hs (hf u hus) hus (by omega)
  simp only [hset, Finset.mem_insert, Finset.mem_singleton] at h3r
  omega

/-- A counterexample of odd multiplicity in the original problem must have
its totient divisible by 27. -/
theorem integral_mean_forces_twenty_seven {n k : ℕ} (hn : n = 1 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) : 27 ∣ k := by
  obtain ⟨_, hf | ⟨x, y, hx, hy, shape, _, hyk, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (by omega) s hs hc hm
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have ht9 := all_nine hs hf (by omega) (by intro h; simpa only [← hc, h] using hm) t ht
    obtain ⟨hp, he⟩ := (hs t).mp ht
    rcases nine_alternatives hp ht9 with ⟨z, hz, hz3, heq, _⟩ | h
    · have h9z := all_nine hs hf (by omega) (by intro h; simpa only [← hc, h] using hm)
        z ((hs z).mpr ⟨hz, heq.trans he⟩)
      omega
    · exact he ▸ blocker_totient h
  · rcases nine_alternatives hy (by omega : 9 ∣ y) with ⟨z, hz, hz3, he, h4⟩ | h
    · have hz4 := h4 (by omega)
      have hmem := (hs z).mpr ⟨hz, he.trans hyk⟩
      simp only [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hxo := Nat.odd_iff.mp hx
      omega
    · exact hyk ▸ blocker_totient h

private lemma two_replacements {x a b c t : ℕ} (ht : 0 < t) (ha : Odd a)
    (hb : Odd b) (hc : Odd c) (hne : b ≠ c) (hb3 : ¬ 3 ∣ b*t) (hc3 : ¬ 3 ∣ c*t)
    (eb : (b*t).totient = 2*(a*t).totient) (ec : (c*t).totient = 2*(a*t).totient)
    (four : ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = (4*(a*t)).totient → 9 ∣ z)
    (odd : ∀ z : ℕ, Odd z → z.totient = (4*(a*t)).totient → z = x) : False := by
  have hbpos := Nat.mul_pos hb.pos ht
  have hbc : b*t ≠ c*t := fun h => hne (Nat.eq_of_mul_eq_mul_right ht h)
  by_cases h2 : 2 ∣ t
  · have ha2 : 2 ∣ a*t := dvd_mul_of_dvd_right h2 a
    have he : (4*(a*t)).totient = 4*(a*t).totient := by
      rw [show 4*(a*t) = 2*(2*(a*t)) by ring,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 _),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two ha2]
      omega
    have hbe : (3*(b*t)).totient = (4*(a*t)).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hb3, eb, he]; omega
    have hce : (3*(c*t)).totient = (4*(a*t)).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hc3, ec, he]; omega
    by_cases h4 : 4 ∣ t
    · have h := four (3*(b*t)) (by omega) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h4 b) 3) hbe
      omega
    · obtain ⟨u, rfl⟩ := h2
      have huo : Odd u := Nat.odd_iff.mpr (by omega)
      have bOdd := (by decide : Odd 3).mul (hb.mul huo)
      have cOdd := (by decide : Odd 3).mul (hc.mul huo)
      rw [show 3*(b*(2*u)) = 2*(3*(b*u)) by ring, Nat.totient_two_mul_of_odd bOdd] at hbe
      rw [show 3*(c*(2*u)) = 2*(3*(c*u)) by ring, Nat.totient_two_mul_of_odd cOdd] at hce
      have h := (odd _ bOdd hbe).trans (odd _ cOdd hce).symm
      exact hne (Nat.eq_of_mul_eq_mul_right huo.pos (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h))
  · have ho : Odd t := Nat.odd_iff.mpr (by omega)
    have he : (4*(a*t)).totient = 2*(a*t).totient := by
      rw [Nat.totient_mul ((ha.mul ho).coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]
    exact hbc ((odd _ (hb.mul ho) (eb.trans he.symm)).trans (odd _ (hc.mul ho) (ec.trans he.symm)).symm)

private lemma absent_prime {a y p : ℕ} (h : ¬ 81 ∣ y.totient) (hy : a ∣ y)
    (h27 : 27 ∣ a.totient) (hc : a.Coprime p) (hp : p.Prime) (h3 : 3 ∣ p-1) : ¬ p ∣ y := by
  intro hd
  apply h
  apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd hy hd))
  rw [Nat.totient_mul hc, Nat.totient_prime hp]
  exact Nat.mul_dvd_mul h27 h3

set_option maxHeartbeats 1600000 in
private lemma even_shape_blockers {x y : ℕ} (hy : 0 < y) (hy4 : 4 ∣ y) (hy9 : 9 ∣ y)
    (four : ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = y.totient → 9 ∣ z)
    (odd : ∀ z : ℕ, Odd z → z.totient = y.totient → z = x) : 81 ∣ y.totient := by
  by_contra hk
  have forced (z : ℕ) (hz : 0 < z) (hf : 4 ∣ z) (he : z.totient = y.totient) :
      81 ∣ z ∨ 27*19 ∣ z ∨ 63*37 ∣ z ∨ 9*49*43 ∣ z := by
    rcases nine_alternatives hz (four z hz hf he) with ⟨b, hp, h3, hb, h4⟩ | h
    · have := four b hp (h4 hf) (hb.trans he)
      omega
    · exact h
  rcases forced y hy hy4 rfl with h81 | h19 | h37 | h43
  · obtain ⟨t, rfl⟩ := (by decide : Nat.Coprime 4 81).mul_dvd_of_dvd_of_dvd hy4 h81
    have ht3 : ¬ 3 ∣ t := by
      intro h
      have hd : 243 ∣ 4*81*t := by omega
      apply hk
      exact (by rw [show 243 = 3^(4+1) by decide, Nat.totient_prime_pow_succ Nat.prime_three]; decide :
        81 ∣ Nat.totient 243).trans (Nat.totient_dvd_of_dvd hd)
    have absent (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime 81 p) (h3 : 3 ∣ p-1) : ¬ p ∣ t :=
      fun hd => absent_prime hk h81 (by decide) hc hp h3 (dvd_mul_of_dvd_right hd _)
    have h7 := absent 7 (by decide) (by decide) (by decide)
    have h19 := absent 19 (by decide) (by decide) (by decide)
    have h109 := absent 109 (by decide) (by decide) (by decide)
    have cop81 := (Nat.prime_three.coprime_iff_not_dvd.mpr ht3).pow_left 4
    have cop133 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).mul_left
      ((by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr h19)
    rw [Nat.mul_assoc] at four odd
    apply two_replacements (a := 81) (b := 109) (c := 133) (t := t) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      (Nat.prime_three.not_dvd_mul (by decide) ht3) (Nat.prime_three.not_dvd_mul (by decide) ht3)
      _ _ four odd
    · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 109) h109,
        Nat.totient_mul cop81, show Nat.totient 81 = 54 by decide]
      omega
    · rw [Nat.totient_mul cop133, Nat.totient_mul cop81,
        show Nat.totient 133 = 108 by rw [show 133 = 7*19 by decide,
          Nat.totient_mul (by decide : Nat.Coprime 7 19)]; decide,
        show Nat.totient 81 = 54 by decide]
      omega
  · apply hk
    apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h19)
    rw [Nat.totient_mul (by decide : Nat.Coprime 27 19)]
    decide
  · apply hk
    apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd h37)
    rw [Nat.totient_mul (by decide : Nat.Coprime 63 37)]
    decide
  · have hcore : 63*43 ∣ y := (by decide : 63*43 ∣ 9*49*43).trans h43
    have hval : 27 ∣ (63*43).totient := by
      rw [Nat.totient_mul (by decide : Nat.Coprime 63 43)]; decide
    have absent (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime (63*43) p) (h3 : 3 ∣ p-1) : ¬ p ∣ y :=
      absent_prime hk hcore hval hc hp h3
    have h27 : ¬ 27 ∣ y := by
      intro h
      have hd := (by decide : Nat.Coprime 27 (7*43)).mul_dvd_of_dvd_of_dvd h
        ((by decide : 7*43 ∣ 9*49*43).trans h43)
      apply hk
      apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd hd)
      rw [Nat.totient_mul (by decide : Nat.Coprime 27 (7*43)),
        Nat.totient_mul (by decide : Nat.Coprime 7 43)]
      decide
    have h1849 : 43^2 ∣ y := by
      by_contra hn
      obtain ⟨u, rfl⟩ := (dvd_mul_left 43 (9*49)).trans h43
      have h43u : ¬ 43 ∣ u := fun h => hn (Nat.mul_dvd_mul_left 43 h)
      have hu4 := (by decide : Nat.Coprime 4 43).dvd_of_dvd_mul_left hy4
      have hu63 : 63 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 43)
        (by simpa only [Nat.mul_comm 63 43] using hcore)
      have h42 : 42 ∣ u := (by decide : Nat.Coprime 2 21).mul_dvd_of_dvd_of_dvd
        ((by decide : 2 ∣ 4).trans hu4) ((by decide : 21 ∣ 63).trans hu63)
      have hs := Nat.totient_gcd_mul_totient_mul 42 u
      rw [Nat.gcd_eq_left h42] at hs
      have hscale : (42*u).totient = 42*u.totient := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by decide : 0 < 42))
        simpa only [mul_left_comm, mul_comm, mul_assoc] using hs
      have he : (42*u).totient = (43*u).totient := by
        rw [hscale, Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 43) h43u]
      have h19 := absent 19 (by decide) (by decide) (by decide)
      have h37 := absent 37 (by decide) (by decide) (by decide)
      have hn19 := (by decide : Nat.Prime 19).not_dvd_mul (by decide : ¬ 19 ∣ 42)
        (fun h => h19 (dvd_mul_of_dvd_right h 43))
      have hn37 := (by decide : Nat.Prime 37).not_dvd_mul (by decide : ¬ 37 ∣ 42)
        (fun h => h37 (dvd_mul_of_dvd_right h 43))
      have hn43 := (by decide : Nat.Prime 43).not_dvd_mul (by decide : ¬ 43 ∣ 42) h43u
      have hn81 : ¬ 81 ∣ 42*u := by
        intro h
        have h27u : 27 ∣ 14*u := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) (by
          simpa only [show 3*27 = 81 by decide, ← Nat.mul_assoc, show 3*14 = 42 by decide] using h)
        exact h27 (dvd_mul_of_dvd_right ((by decide : Nat.Coprime 27 14).dvd_of_dvd_mul_left h27u) 43)
      rcases forced (42*u) (by omega) (dvd_mul_of_dvd_right hu4 42) he with h | h | h | h
      · exact hn81 h
      · exact hn19 ((dvd_mul_left 19 27).trans h)
      · exact hn37 ((dvd_mul_left 37 63).trans h)
      · exact hn43 ((dvd_mul_left 43 (9*49)).trans h)
    have h4core := (by decide : Nat.Coprime 4 (9*49)).mul_dvd_of_dvd_of_dvd hy4
      ((dvd_mul_right (9*49) 43).trans h43)
    have hfixed := (by decide : Nat.Coprime (4*9*49) (43^2)).mul_dvd_of_dvd_of_dvd
      h4core h1849
    obtain ⟨r, hr⟩ := hfixed
    let t := (7*43)*r
    have hyt : y = 4*((9*(7*43))*t) := hr.trans (by dsimp [t]; ring)
    have ht : 0 < t := by rw [hyt] at hy; omega
    have ht3 : ¬ 3 ∣ t := by
      rintro ⟨v, hv⟩
      apply h27
      rw [hyt, hv]
      exact ⟨4*(7*43)*v, by ring⟩
    have h13 := absent 13 (by decide) (by decide) (by decide)
    have p3613 : Nat.Prime 3613 := by norm_num
    have h3613 := absent 3613 p3613 (by decide) (by decide)
    have td : t ∣ y := hyt ▸ dvd_mul_of_dvd_right (dvd_mul_left t (9*(7*43))) 4
    have hu13 := (by decide : Nat.Prime 13).not_dvd_mul (by decide : ¬ 13 ∣ 7*43)
      (fun h => h13 (h.trans td))
    have hu3613 : ¬ 3613 ∣ t := fun h => h3613 (h.trans td)
    have ht301 : 7*43 ∣ t := dvd_mul_right _ r
    have hs := Nat.totient_gcd_mul_totient_mul (7*43) t
    rw [Nat.gcd_eq_left ht301] at hs
    have hscale : ((7*43)*t).totient = (7*43)*t.totient := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (by decide : 0 < 7*43))
      simpa only [mul_left_comm, mul_comm, mul_assoc] using hs
    have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr
      (Nat.prime_three.not_dvd_mul (by decide : ¬ 3 ∣ 7*43) ht3)).pow_left 2
    rw [hyt] at four odd
    apply two_replacements (a := 9*(7*43)) (b := 13*(7*43)) (c := 3613) ht
      (by decide) (by decide) (by decide) (by decide)
      (Nat.prime_three.not_dvd_mul (by decide) ht3) (Nat.prime_three.not_dvd_mul (by decide) ht3)
      _ _ four odd
    · rw [show 13*(7*43)*t = 13*((7*43)*t) by ring,
        Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) hu13,
        show 9*(7*43)*t = 9*((7*43)*t) by ring, Nat.totient_mul hcop,
        show Nat.totient 9 = 6 by decide]
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd p3613 hu3613,
        show 9*(7*43)*t = 9*((7*43)*t) by ring, Nat.totient_mul hcop, hscale,
        show Nat.totient 9 = 6 by decide]
      omega

private lemma all_four_nine {k : ℕ} (s : Finset ℕ) (hn : s.Nonempty)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hf : ∀ v ∈ s, 4 ∣ v) (h9 : ∀ v ∈ s, 9 ∣ v) : 81 ∣ k := by
  obtain ⟨y, hym⟩ := hn
  obtain ⟨hy, he⟩ := (hs y).mp hym
  have mem (z : ℕ) (hz : 0 < z) (h : z.totient = y.totient) := (hs z).mpr ⟨hz, h.trans he⟩
  rw [← he]
  apply even_shape_blockers (x := 0) hy (hf y hym) (h9 y hym)
  · exact fun z hz _ h => h9 z (mem z hz h)
  · intro z ho h
    have h4 := hf z (mem z ho.pos h)
    have hodd := Nat.odd_iff.mp ho
    omega

/-- For a singleton or a triple with integral mean, the totient value is
divisible by 81. -/
theorem integral_mean_forces_eighty_one {n k : ℕ} (hn : n = 1 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ v ∈ s, v) : 81 ∣ k := by
  obtain ⟨_, hf | ⟨x, y, hx, hy, shape, _, hyk, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases (by omega) s hs hc hm
  · exact all_four_nine s (Finset.card_pos.mp (by omega)) hs hf
      (all_nine hs hf (by omega) (by intro h; simpa only [← hc, h] using hm))
  · have mem (z : ℕ) (hz : 0 < z) (he : z.totient = y.totient) : z = x ∨ z = 2*x ∨ z = y := by
      simpa only [hset, Finset.mem_insert, Finset.mem_singleton] using (hs z).mpr ⟨hz, he.trans hyk⟩
    have hxo := Nat.odd_iff.mp hx
    rw [← hyk]
    apply even_shape_blockers (x := x) hy (by omega) (by omega)
    · intro z hz h4 he
      have := mem z hz he
      omega
    · intro z ho he
      have := mem z ho.pos he
      have hzo := Nat.odd_iff.mp ho
      omega

/-- The ratio 3/2 is still forced for an integral-mean pair if the totient
is divisible by 27 but not by 81. -/
theorem integral_pair_shape_of_not_eighty_one {k : ℕ} (hk : ¬ 81 ∣ k) (s : Finset ℕ)
    (hs : ∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) (hc : s.card = 2)
    (hm : 2 ∣ ∑ v ∈ s, v) : ∃ t : ℕ, 0 < t ∧ 4 ∣ t ∧ ¬ 3 ∣ t ∧ s = {2*t, 3*t} := by
  have hf := integral_pair_all_four s hs hc hm
  by_cases h9 : ∀ z ∈ s, 9 ∣ z
  · exact (hk (all_four_nine s (Finset.card_pos.mp (by omega)) hs hf h9)).elim
  push Not at h9
  obtain ⟨z, hz, hn⟩ := h9
  exact pair_from_not_nine s hs hc hf hz hn

/-- Exclude a three-member fibre when all its members are multiples of 108. -/
def H1 : Prop := ∀ k : ℕ, 81 ∣ k → ∀ s : Finset ℕ,
  (∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) → (∀ v ∈ s, 108 ∣ v) → s.card ≠ 3

/-- Exclude three members when all are multiples of 36 and a member with
exactly two factors of three contains one of the forced odd divisors. -/
def H2 : Prop := ∀ k : ℕ, 81 ∣ k → ∀ s : Finset ℕ,
  (∀ v : ℕ, v ∈ s ↔ 0 < v ∧ v.totient = k) → (∀ v ∈ s, 36 ∣ v) →
  (∃ a ∈ s, ¬ 27 ∣ a ∧ (63 * 37 ∣ a ∨ 9 * 49 * 43 ∣ a)) → s.card ≠ 3

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H2 := by
  intro high exactNine k _ s hs hc hf hm
  have h9 := all_nine hs hf (Or.inr hc) (fun _ => hm)
  have h36 (a : ℕ) (ha : a ∈ s) := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
    (hf a ha) (h9 a ha)
  have hk := integral_mean_forces_eighty_one (Or.inr rfl) s hs hc hm
  by_cases hall : ∀ a ∈ s, 27 ∣ a
  · exact high k hk s hs (fun a ha => (by decide : Nat.Coprime 4 27).mul_dvd_of_dvd_of_dvd
      (hf a ha) (hall a ha)) hc
  push Not at hall
  obtain ⟨a, ha, ha27⟩ := hall
  obtain ⟨hp, he⟩ := (hs a).mp ha
  rcases nine_alternatives hp (h9 a ha) with ⟨z, hz, hz3, heq, _⟩ | h
  · have hn := h9 z ((hs z).mpr ⟨hz, heq.trans he⟩)
    omega
  · exact exactNine k hk s hs h36 ⟨a, ha, ha27, by omega⟩ hc

end OMA.R_oeis_a389860_R1_H2_R1
