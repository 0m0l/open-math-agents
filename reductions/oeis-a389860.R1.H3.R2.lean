import OMAReductions.R_oeis_a389860_R1

/-!
An isolated multiple of four in a totient fibre gives a unique even preimage
at half the totient. At small 2-adic orders, explicit odd preimages exclude
the three-element fibres having integral mean.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H3_R2

private lemma phi_four {w : ℕ} (hw : Odd w) : (4 * w).totient = 2 * w.totient := by
  rw [Nat.totient_mul (hw.coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]

private lemma scale_pow {p t : ℕ} (hp : p.Prime) (hpt : p ∣ t) (e : ℕ) :
    (p ^ e * t).totient = p ^ e * t.totient := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hpt _),
      ih, mul_assoc]

private lemma missing {a p w : ℕ} (hk : ¬ 8 ∣ w.totient) (ha : a ∣ w)
    (hc : a.Coprime p) (hp : p.Prime) (h8 : 8 ∣ a.totient * (p - 1)) : ¬ p ∣ w := by
  intro h
  apply hk
  apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd (hc.mul_dvd_of_dvd_of_dvd ha h))
  simpa only [Nat.totient_mul hc, Nat.totient_prime hp] using h8

/-- An available odd prime with totient 2c fixes the ratio between a unique
odd preimage upstairs and an odd preimage downstairs. -/
private lemma odd_ratio {w x d c t : ℕ} (hw : Odd w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2 * w.totient → z = x)
    (he : w = d * t) (hp : (2 * c + 1).Prime) (hn : ¬ (2 * c + 1) ∣ w)
    (hphi : (d * t).totient = c * t.totient) : d * x = (2 * c + 1) * w := by
  have ht := (Nat.odd_mul.mp (he ▸ hw)).2
  have hpt : ¬ (2 * c + 1) ∣ t := fun h => hn (he ▸ dvd_mul_of_dvd_right h d)
  have h := only ((2 * c + 1) * t) ((show Odd (2 * c + 1) from ⟨c, rfl⟩).mul ht) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpt, Nat.add_one_sub_one, he, hphi, mul_assoc])
  rw [← h, he]
  ring

private lemma supported_three {w x : ℕ} (hw : Odd w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2 * w.totient → z = x)
    (e : ℕ) (h : 3 ^ (e + 1) ∣ w) (hp : (2 * 3 ^ e + 1).Prime)
    (hn : ¬ (2 * 3 ^ e + 1) ∣ w) : 3 ^ e * x = (2 * 3 ^ e + 1) * w := by
  obtain ⟨u, hu⟩ := h
  have he : w = 3 ^ e * (3 * u) := by simpa only [pow_succ, mul_assoc] using hu
  exact odd_ratio hw only he hp hn (scale_pow Nat.prime_three (dvd_mul_right 3 u) e)

private lemma exact_three {w x c : ℕ} (hw : Odd w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2 * w.totient → z = x)
    (e : ℕ) (h : 3 ^ e ∣ w) (hn : ¬ 3 ^ (e + 1) ∣ w)
    (hc : (3 ^ e).totient = c) (hp : (2 * c + 1).Prime) (habs : ¬ (2 * c + 1) ∣ w) :
    3 ^ e * x = (2 * c + 1) * w := by
  obtain ⟨t, he⟩ := h
  have ht : ¬ 3 ∣ t := fun h => hn (he ▸ (by simpa only [pow_succ] using Nat.mul_dvd_mul_left (3 ^ e) h))
  apply odd_ratio hw only he hp habs
  rw [Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left e), hc]

private lemma seven_squared {w : ℕ} (hw : Odd w) (h3 : 3 ∣ w) (h7 : 7 ∣ w)
    (prev : ∀ z : ℕ, 0 < z → z.totient = w.totient → z = w ∨ z = 2 * w) : 49 ∣ w := by
  obtain ⟨t, rfl⟩ := h7
  by_contra h
  have ht := (Nat.odd_mul.mp hw).2
  have h7t : ¬ 7 ∣ t := fun d => h (Nat.mul_dvd_mul_left 7 d)
  have h3t := (by decide : Nat.Coprime 3 7).dvd_of_dvd_mul_left h3
  have ht0 := ht.pos
  have alt := prev (12 * t) (by omega) (by
    rw [show 12 * t = 4 * (3 * t) by omega, phi_four ((by decide : Odd 3).mul ht),
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3t,
      Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7t]
    omega)
  omega

private lemma distinct_ratios {a b c d w x : ℕ} (hw : 0 < w) (h1 : a * x = b * w)
    (h2 : c * x = d * w) (hne : c * b ≠ a * d) : False := by
  apply hne
  apply Nat.eq_of_mul_eq_mul_right hw
  calc
    c * b * w = c * (b * w) := Nat.mul_assoc _ _ _
    _ = a * (d * w) := by rw [← h1, ← h2]; ring
    _ = a * d * w := (Nat.mul_assoc _ _ _).symm

private lemma incompatible_odd_fibres {w x : ℕ} (hw : Odd w) (hshape : 27 ∣ w ∨ 63 ∣ w)
    (hk : ¬ 8 ∣ w.totient)
    (prev : ∀ z : ℕ, 0 < z → z.totient = w.totient → z = w ∨ z = 2 * w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2 * w.totient → z = x) : False := by
  have h9 : 9 ∣ w :=
    hshape.elim (fun h => (by decide : 9 ∣ 27).trans h) (fun h => (by decide : 9 ∣ 63).trans h)
  have h3 := (by decide : 3 ∣ 9).trans h9
  have hw0 := hw.pos
  by_cases h7 : 7 ∣ w
  · have h21 := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
    have h49 := seven_squared hw h3 h7 prev
    have h441 := (by decide : Nat.Coprime 9 49).mul_dvd_of_dvd_of_dvd h9 h49
    have r43 : 21 * x = 43 * w := by
      obtain ⟨t, he⟩ := h441
      have hw' : w = 21 * (21 * t) := he.trans (by ring)
      apply odd_ratio (c := 21) hw only hw' (by decide)
        (missing hk h21 (by decide) (by decide) (by decide))
      rw [show 21 * (21 * t) = 3 * (7 * (21 * t)) by omega,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by omega : 3 ∣ 7 * (21 * t)),
        Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) (by omega : 7 ∣ 21 * t)]
      ring
    by_cases h27 : 27 ∣ w
    · have r19 : 9 * x = 19 * w := supported_three hw only 2 h27 (by decide)
        (missing hk h21 (by decide) (by decide) (by decide))
      exact distinct_ratios hw0 r43 r19 (by decide)
    · have r13 : 9 * x = 13 * w := exact_three (c := 6) hw only 2 h9 h27 (by decide) (by decide)
        (missing hk h3 (by decide) (by decide) (by decide))
      exact distinct_ratios hw0 r43 r13 (by decide)
  · have h27 : 27 ∣ w := hshape.resolve_right (fun h => h7 ((by decide : 7 ∣ 63).trans h))
    have r7 : 3 * x = 7 * w := supported_three hw only 1 h9 (by decide) h7
    by_cases h19 : 19 ∣ w
    · have h57 := (by decide : Nat.Coprime 3 19).mul_dvd_of_dvd_of_dvd h3 h19
      by_cases h81 : 81 ∣ w
      · by_cases h243 : 243 ∣ w
        · have p163 : Nat.Prime 163 := by norm_num
          have r163 : 81 * x = 163 * w := supported_three hw only 4 h243 p163
            (missing (a := 57) hk h57 (by decide) p163 (by decide))
          exact distinct_ratios hw0 r7 r163 (by decide)
        · have r109 : 81 * x = 109 * w := exact_three (c := 54) hw only 4 h81 h243 (by decide) (by decide)
            (missing hk h3 (by decide) (by decide) (by decide))
          exact distinct_ratios hw0 r7 r109 (by decide)
      · have r37 : 27 * x = 37 * w := exact_three (c := 18) hw only 3 h27 h81 (by decide) (by decide)
          (missing hk h3 (by decide) (by decide) (by decide))
        exact distinct_ratios hw0 r7 r37 (by decide)
    · have r19 : 9 * x = 19 * w := supported_three hw only 2 h27 (by decide) h19
      exact distinct_ratios hw0 r7 r19 (by decide)

private lemma even_downstairs {a z : ℕ} (ha : 2 ∣ a)
    (iso : ∀ v : ℕ, 0 < v → 4 ∣ v → v.totient = (2 * a).totient → v = 2 * a)
    (hz : 0 < z) (h2 : 2 ∣ z) (he : z.totient = a.totient) : z = a := by
  have h := iso (2 * z) (by omega) (Nat.mul_dvd_mul_left 2 h2) (by
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two ha, he])
  omega

private lemma previous_pair {w : ℕ} (hw : Odd w)
    (iso : ∀ v : ℕ, 0 < v → 4 ∣ v → v.totient = (4 * w).totient → v = 4 * w)
    (z : ℕ) (hz : 0 < z) (he : z.totient = w.totient) : z = w ∨ z = 2 * w := by
  by_cases h2 : 2 ∣ z
  · have h := iso (2 * z) (by omega) (Nat.mul_dvd_mul_left 2 h2) (by
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2, phi_four hw, he])
    omega
  · have ho : Odd z := Nat.odd_iff.mpr (by omega)
    have h := iso (4 * z) (by omega) (dvd_mul_right 4 z) (by rw [phi_four ho, phi_four hw, he])
    omega

/-- At these totient values, an isolated multiple of four of either partner
shape cannot coexist with at most one odd preimage. -/
theorem small_obstruction {x y : ℕ} (hy : 0 < y) (shape : 108 ∣ y ∨ 252 ∣ y)
    (below : ¬ 16 ∣ y.totient)
    (iso : ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = y.totient → z = y)
    (only : ∀ z : ℕ, Odd z → z.totient = y.totient → z = x) : False := by
  by_cases h8 : 8 ∣ y
  · have h7 : ¬ 7 ∣ y := by
      intro h
      have h168 := (by decide : Nat.Coprime 24 7).mul_dvd_of_dvd_of_dvd (by omega : 24 ∣ y) h
      exact below ((by decide : 16 ∣ Nat.totient 168).trans (Nat.totient_dvd_of_dvd h168))
    obtain ⟨t, rfl⟩ := (by omega : 6 ∣ y)
    have h7t : ¬ 7 ∣ t := fun h => h7 (dvd_mul_of_dvd_right h 6)
    have h4t : 4 ∣ t := by omega
    have alt := iso (7 * t) (by omega) (dvd_mul_of_dvd_right h4t 7) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7t,
        show 6 * t = 2 * (3 * t) by omega,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 3 * t),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (by omega : 3 ∣ t)]
      omega)
    omega
  · obtain ⟨w, rfl⟩ := (by omega : 4 ∣ y)
    have hw : Odd w := Nat.odd_iff.mpr (by omega)
    rw [phi_four hw] at below only
    exact incompatible_odd_fibres hw (by omega) (by omega) (previous_pair hw iso) only

private lemma four_member {x y z : ℕ} (hx : Odd x) (hz : 4 ∣ z)
    (h : z = x ∨ z = 2 * x ∨ z = y) : z = y := by
  have := Nat.odd_iff.mp hx
  omega

private lemma odd_member {x y z : ℕ} (hz : Odd z) (hy : 4 ∣ y)
    (h : z = x ∨ z = 2 * x ∨ z = y) : z = x := by
  have := Nat.odd_iff.mp hz
  omega

/-- Together with the odd-preimage theorem from the sibling reduction, this
excludes integral means for all three multiplicities whenever 16 does not
divide k. -/
theorem integral_mean_forces_sixteen
    (odd_preimage : ∀ m : ℕ, ¬ 16 ∣ m.totient → ∃ z : ℕ, Odd z ∧ z.totient = m.totient)
    {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hc : s.card = n)
    (hmean : n ∣ ∑ z ∈ s, z) : 16 ∣ k := by
  by_contra hk
  obtain ⟨_, hall | ⟨x, y, hx, hy, hshape, _, hyk, hset⟩⟩ :=
    OMA.R_oeis_a389860_R1.integral_mean_cases hn s hs hc hmean
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have htk := ((hs t).mp ht).2
    obtain ⟨z, ho, he⟩ := odd_preimage t (htk ▸ hk)
    have h4 := hall z ((hs z).mpr ⟨ho.pos, he.trans htk⟩)
    exact ho.not_two_dvd_nat ((by decide : 2 ∣ 4).trans h4)
  · have mem (z : ℕ) (hz : 0 < z) (he : z.totient = y.totient) : z = x ∨ z = 2 * x ∨ z = y := by
      simpa only [hset, Finset.mem_insert, Finset.mem_singleton] using (hs z).mpr ⟨hz, he.trans hyk⟩
    exact small_obstruction hy hshape (hyk ▸ hk)
      (fun z hz h4 he => four_member hx h4 (mem z hz he))
      (fun z ho he => odd_member ho (by omega) (mem z ho.pos he))

/-- The singleton obstruction at half the original totient. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → 4 ∣ a → (108 ∣ a ∨ 252 ∣ a) → 16 ∣ a.totient →
  ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ b ≠ a

/-- When the lower fibre is the odd number w and its double, an odd preimage
at twice its totient must have a second odd companion. -/
def H2 : Prop := ∀ w x : ℕ, Odd w → (27 ∣ w ∨ 63 ∣ w) → 8 ∣ w.totient →
  (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2 * w) →
  Odd x → x.totient = 2 * w.totient →
  ∃ z : ℕ, Odd z ∧ z.totient = 2 * w.totient ∧ z ≠ x

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H3 := by
  intro second nextOdd x y hx hy shape hxy
  by_contra hn
  have mem (z : ℕ) (hz : 0 < z) (he : z.totient = y.totient) : z = x ∨ z = 2 * x ∨ z = y := by
    by_contra! h
    exact hn ⟨z, hz, he, h.1, h.2.1, h.2.2⟩
  have iso (z : ℕ) (hz : 0 < z) (h4 : 4 ∣ z) (he : z.totient = y.totient) : z = y :=
    four_member hx h4 (mem z hz he)
  have only (z : ℕ) (ho : Odd z) (he : z.totient = y.totient) : z = x :=
    odd_member ho (by omega) (mem z ho.pos he)
  have h16 : 16 ∣ y.totient := by
    by_contra h
    exact small_obstruction hy shape h iso only
  by_cases h8 : 8 ∣ y
  · obtain ⟨t, rfl⟩ := h8
    rw [show 8 * t = 2 * (4 * t) by omega] at iso
    have ha : 0 < 4 * t := by omega
    have hs : 108 ∣ 4 * t ∨ 252 ∣ 4 * t := by omega
    have unique (z : ℕ) (hz : 0 < z) (he : z.totient = (4 * t).totient) : z = 4 * t := by
      by_cases h2 : 2 ∣ z
      · exact even_downstairs (by omega : 2 ∣ 4 * t) iso hz h2 he
      · have ho : Odd z := Nat.odd_iff.mpr (by omega)
        have h := even_downstairs (by omega : 2 ∣ 4 * t) iso (by omega : 0 < 2 * z)
          (dvd_mul_right 2 z) ((Nat.totient_two_mul_of_odd ho).trans he)
        omega
    have h16a : 16 ∣ (4 * t).totient := by
      by_contra h
      exact small_obstruction (x := 4 * t) ha hs h (fun z hz _ he => unique z hz he)
        (fun z ho he => unique z ho.pos he)
    obtain ⟨b, hb, he, hne⟩ := second (4 * t) ha (dvd_mul_right 4 t) hs h16a
    exact hne (unique b hb he)
  · obtain ⟨w, rfl⟩ := (by omega : 4 ∣ y)
    have hw : Odd w := Nat.odd_iff.mpr (by omega)
    rw [phi_four hw] at h16 hxy only
    obtain ⟨z, ho, hz, hne⟩ := nextOdd w x hw (by omega) (by omega) (previous_pair hw iso) hx hxy
    exact hne (only z ho hz)

end OMA.R_oeis_a389860_R1_H3_R2
