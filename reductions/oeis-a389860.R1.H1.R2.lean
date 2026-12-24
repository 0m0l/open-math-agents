import OMAReductions.R_oeis_a389860_R1

/-!
Bounds for a nonempty totient fibre with at most two positive preimages, all
multiples of four. Halving gives a preimage of exact 2-adic order two. A
missing square then either supplies an odd preimage or fixes the ratio of the
two preimages. The two branches use prime-square switches of the kind in
Section 7 of Kevin Ford's The distribution of totients.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H1_R2

private lemma scale_of_dvd {d t : ℕ} (hd : 0 < d) (ht : d ∣ t) :
    (d * t).totient = d * t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul d t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

/-- A missing prime square forces a specific partner in a two-element fibre.
The support parameter r lets the same argument use either d squared or the
smaller factor 8 in the switch between 4 and 5. -/
private lemma square_or_partner {a b d r : ℕ} (ha : 0 < a) (hp : (d + 1).Prime)
    (hc : r.Coprime (d + 1)) (hdr : d * r ∣ a)
    (scale : ∀ t : ℕ, r ∣ t → (d * t).totient = d * t.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) :
    (d + 1) ^ 2 ∣ a ∨ ∃ t : ℕ, 0 < t ∧ r ∣ t ∧ ¬ (d + 1) ∣ t ∧
      ((a = d * t ∧ b = (d + 1) * t) ∨ (a = (d + 1) * t ∧ b = d * t)) := by
  by_cases hsq : (d + 1) ^ 2 ∣ a
  · exact Or.inl hsq
  right
  have hd : 0 < d := by have := hp.two_le; omega
  have eqphi (t : ℕ) (hrt : r ∣ t) (hpt : ¬ (d + 1) ∣ t) :
      (d * t).totient = ((d + 1) * t).totient := by
    rw [scale t hrt, Nat.totient_mul_of_prime_of_not_dvd hp hpt, Nat.add_one_sub_one]
  by_cases hpa : d + 1 ∣ a
  · obtain ⟨t, he⟩ := hpa
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hrt := hc.dvd_of_dvd_mul_left (he ▸ ((dvd_mul_left r d).trans hdr))
    have hpt : ¬ (d + 1) ∣ t := by
      intro h
      exact hsq (he ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d + 1) h))
    have alt := only (d * t) (Nat.mul_pos hd ht) (he ▸ eqphi t hrt hpt)
    have hlt : d * t < a := by rw [he, Nat.add_mul]; omega
    exact ⟨t, ht, hrt, hpt, Or.inr ⟨he, (alt.resolve_left (Nat.ne_of_lt hlt)).symm⟩⟩
  · obtain ⟨s, hs⟩ := hdr
    have he : a = d * (r * s) := by simpa only [Nat.mul_assoc] using hs
    have ht := Nat.pos_of_mul_pos_left (he ▸ ha)
    have hpt : ¬ (d + 1) ∣ r * s := fun h => hpa (he ▸ dvd_mul_of_dvd_right h d)
    have hrt : r ∣ r * s := dvd_mul_right r s
    have alt := only ((d + 1) * (r * s)) (Nat.mul_pos hp.pos ht)
      (he ▸ (eqphi (r * s) hrt hpt).symm)
    have hlt : a < (d + 1) * (r * s) := by rw [he, Nat.add_mul]; omega
    exact ⟨r * s, ht, hrt, hpt, Or.inl ⟨he, (alt.resolve_left (Nat.ne_of_gt hlt)).symm⟩⟩

/-- A pair in the ratio (d+1)/d cannot also be in the ratio (q+1)/q for a
different q. Consequently every other available switch forces a prime square. -/
private lemma other_square {d t q r : ℕ} (ht : 0 < t) (hd : 0 < d) (hne : q ≠ d)
    (hp : (q + 1).Prime) (hc : r.Coprime (q + 1)) (hqr : q * r ∣ d * t)
    (scale : ∀ v : ℕ, r ∣ v → (q * v).totient = q * v.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d * t).totient →
      z = d * t ∨ z = (d + 1) * t) : (q + 1) ^ 2 ∣ d * t := by
  rcases square_or_partner (Nat.mul_pos hd ht) hp hc hqr scale only with h | ⟨v, hv, _, _, h⟩
  · exact h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Nat.add_mul, Nat.one_mul] at h2
      have htv : t = v := by omega
      subst v
      exact (hne (Nat.eq_of_mul_eq_mul_right ht h1.symm)).elim
    · simp only [Nat.add_mul, Nat.one_mul] at h1 h2
      omega

private lemma record_square {a m f p : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = f)
    (hp : p.Prime) (hc : m.Coprime p) (hs : p^2 ∣ a) :
    (m*p)^2 ∣ a ∧ ((m*p)^2).totient = f*(p*(p-1)) := by
  have hc2 := (hc.pow_left 2).pow_right 2
  rw [mul_pow, Nat.totient_mul hc2, Nat.totient_prime_pow_succ hp 1, pow_one, h.2]
  exact ⟨hc2.mul_dvd_of_dvd_of_dvd h.1 hs, rfl⟩

/-- At the even member d*t of the fixed-ratio pair, a different switch
forces its prime square. The primes used here are all 2 modulo 3. -/
private lemma auxiliary_square {d t m c u : ℕ} (ht : 0 < t) (hd : 0 < d)
    (h8 : 8 ∣ d*t) (hr : d = 2 ∨ 3 ∣ d)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d*t).totient → z = d*t ∨ z = (d+1)*t)
    (hm : m^2 ∣ d*t) (hc : c = 2 ∨ c = 4) (ho : Odd u) (hu : u ∣ m)
    (hmod : (c*u+1) % 3 = 2) (hs : 3 < c*u+1) (hp : (c*u+1).Prime) : (c*u+1)^2 ∣ d*t := by
  have hu2 := (pow_dvd_pow_of_dvd hu 2).trans hm
  have h8u := ((ho.coprime_two_left.pow_left 3).pow_right 2).mul_dvd_of_dvd_of_dvd h8 hu2
  have hqr : (c*u)*(2*u) ∣ d*t := by
    apply Dvd.dvd.trans _ h8u
    rcases hc with rfl | rfl
    · exact ⟨2, by ring⟩
    · exact ⟨1, by ring⟩
  have hcop : (2*u).Coprime (c*u+1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (c*u))).of_dvd_left
      (Nat.mul_dvd_mul_right (by omega : 2 ∣ c) u)
  apply other_square ht hd (by omega) hp hcop hqr _ only
  intro v hv
  have hpos := ho.pos
  rcases hc with rfl | rfl
  · exact scale_of_dvd (by omega) hv
  · rw [show 4*u*v = 2*((2*u)*v) by ring, Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_right 2 u) v), scale_of_dvd (by omega : 0 < 2*u) hv]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- Fixed-ratio pairs with d=2 or 3 dividing d leave all 27 indicated
prime-square switches available at the member divisible by eight. -/
private theorem ratio_bound {d t : ℕ} (ht : 0 < t) (hd : 0 < d) (eight_dvd : 8 ∣ d*t)
    (hr : d = 2 ∨ 3 ∣ d)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d*t).totient → z = d*t ∨ z = (d+1)*t) :
    2^39 ∣ (d*t).totient ∧ 10^203 < (d*t).totient := by
  have step {m f : ℕ} (h : m^2 ∣ d*t ∧ (m^2).totient = f) (c u : ℕ)
      (valid : (c = 2 ∨ c = 4) ∧ u % 2 = 1 ∧ u ∣ m ∧ (c*u+1) % 3 = 2 ∧
        3 < c*u+1 ∧ m.Coprime (c*u+1)) (hp : (c*u+1).Prime) :=
    record_square h hp valid.2.2.2.2.2 (auxiliary_square ht hd eight_dvd hr only h.1 valid.1
      (Nat.odd_iff.mpr valid.2.1) valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2.1 hp)
  have seed : 1^2 ∣ d*t ∧ (1^2 : ℕ).totient = 1 := by simp
  have h1 := step seed 4 1 (by decide) (by norm_num)
  have h2 := step h1 2 5 (by decide) (by norm_num)
  have h3 := step h2 2 11 (by decide) (by norm_num)
  have h4 := step h3 2 23 (by decide) (by norm_num)
  have h5 := step h4 4 115 (by decide) (by norm_num)
  have h6 := step h5 4 235 (by decide) (by norm_num)
  have h7 := step h6 4 253 (by decide) (by norm_num)
  have h8 := step h7 2 1013 (by decide) (by norm_num)
  have h9 := step h8 4 517 (by decide) (by norm_num)
  have h10 := step h9 2 1265 (by decide) (by norm_num)
  have h11 := step h10 2 2069 (by decide) (by norm_num)
  have h12 := step h11 2 2585 (by decide) (by norm_num)
  have h13 := step h12 4 2305 (by decide) (by norm_num)
  have h14 := step h13 2 5171 (by decide) (by norm_num)
  have h15 := step h14 2 9221 (by decide) (by norm_num)
  have h16 := step h15 4 5065 (by decide) (by norm_num)
  have h17 := step h16 2 18443 (by decide) (by norm_num)
  have h18 := step h17 4 10345 (by decide) (by norm_num)
  have h19 := step h18 2 41381 (by decide) (by norm_num)
  have h20 := step h19 4 20695 (by decide) (by norm_num)
  have h21 := step h20 4 21643 (by decide) (by norm_num)
  have h22 := step h21 4 22297 (by decide) (by norm_num)
  have h23 := step h22 4 25855 (by decide) (by norm_num)
  have h24 := step h23 2 51755 (by decide) (by norm_num)
  have h25 := step h24 2 53015 (by decide) (by norm_num)
  have h26 := step h25 2 55715 (by decide) (by norm_num)
  have h27 := step h26 2 82763 (by decide) (by norm_num)
  have finish {m f : ℕ} (h : m^2 ∣ d*t ∧ (m^2).totient = f)
      (cop : Nat.Coprime 8 (m^2)) (size : 2^39 ∣ 4*f ∧ 10^203 < 4*f) :
      2^39 ∣ (d*t).totient ∧ 10^203 < (d*t).totient := by
    have hf := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd eight_dvd h.1)
    rw [Nat.totient_mul cop,show Nat.totient 8 = 4 by decide,h.2] at hf
    exact ⟨size.1.trans hf,lt_of_lt_of_le size.2 (Nat.le_of_dvd (Nat.totient_pos.mpr
      (Nat.mul_pos hd ht)) hf)⟩
  exact finish h27 (by decide) (by decide)

private lemma phi_four {w : ℕ} (hw : Odd w) : (4*w).totient = 2*w.totient := by
  rw [Nat.totient_mul (hw.coprime_two_left.pow_left 2), show Nat.totient 4 = 2 by decide]

/-- Removing one factor of three preserves a multiplier of three. Removing
two gives six at exact order two and nine once a third factor is present. -/
private lemma odd_coefficient {w u c D : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (hu : u^2 ∣ w) (hu3 : Nat.Coprime 3 u)
    (mode : (D = 6 ∧ ¬ 27 ∣ w) ∨ (D = 9 ∧ 27 ∣ w)) (hc : c = 3 ∨ c = D) :
    ∃ v : ℕ, Odd v ∧ v ∣ w ∧ w.totient = (c*u)*v.totient := by
  have cop : Nat.Coprime 9 (u^2) := (hu3.pow_left 2).pow_right 2
  obtain ⟨s, hs⟩ := cop.mul_dvd_of_dvd_of_dvd h9 hu
  have he : w = 9*(u*(u*s)) := hs.trans (by ring)
  have hpos := hw.pos
  have hu0 : 0 < u := by
    by_contra hn
    have hz : u = 0 := by omega
    simp only [hz, Nat.zero_mul, Nat.mul_zero] at he
    omega
  rcases hc with rfl | rfl
  · have e : w = (3*u)*(3*u*s) := he.trans (by ring)
    exact ⟨3*u*s, (Nat.odd_mul.mp (e ▸ hw)).2, ⟨3*u, e.trans (Nat.mul_comm _ _)⟩,
      by rw [e, scale_of_dvd (by positivity) (dvd_mul_right (3*u) s)]⟩
  · have e : w = (9*u)*(u*s) := he.trans (by ring)
    refine ⟨u*s, (Nat.odd_mul.mp (e ▸ hw)).2, ⟨9*u, e.trans (Nat.mul_comm _ _)⟩, ?_⟩
    rcases mode with ⟨rfl, low⟩ | ⟨rfl, high⟩
    · have hnot : ¬ 3 ∣ u*(u*s) := by rw [he] at low; omega
      rw [he, Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr hnot).pow_left 2),
        show Nat.totient 9 = 6 by decide, scale_of_dvd hu0 (dvd_mul_right u s)]
      ring
    · have h3 : 3 ∣ u*(u*s) := by rw [he] at high; omega
      rw [he, show 9*(u*(u*s)) = 3*(3*(u*(u*s))) by ring,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three (dvd_mul_right 3 _),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3, scale_of_dvd hu0 (dvd_mul_right u s)]
      ring

/-- Absence of an odd preimage forces q into w. If it occurred just once,
replacing it by q−1 fixes the second preimage and invokes the other chain. -/
private lemma primary_square {w b D c u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (hb : 4 ∣ b)
    (only : ∀ z : ℕ, 0 < z → z.totient = (4*w).totient → z = 4*w ∨ z = b)
    (small : ¬ (2^39 ∣ (4*w).totient ∧ 10^203 < (4*w).totient))
    (mode : (D = 6 ∧ ¬ 27 ∣ w) ∨ (D = 9 ∧ 27 ∣ w))
    (hu : u^2 ∣ w) (hu3 : Nat.Coprime 3 u) (hc : c = 3 ∨ c = D)
    (hp : (2*c*u+1).Prime) : (2*c*u+1)^2 ∣ w := by
  let d := 2*c*u
  have hD : D = 6 ∨ D = 9 := mode.imp And.left And.left
  have hc0 : 0 < c := by omega
  have hu0 : 0 < u := by
    have := hw.pos
    by_contra hn
    have : u = 0 := by omega
    simp_all
  have hdpos : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) hc0) hu0
  have h3d : 3 ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 3 ∣ c) 2) u
  have hqodd : Odd (d+1) := ⟨c*u, by dsimp [d]; ring⟩
  have hq : d+1 ∣ w := by
    by_contra h
    obtain ⟨v, hv, hvw, hphi⟩ := odd_coefficient hw h9 hu hu3 mode hc
    have hnv : ¬ d+1 ∣ v := fun h' => h (h'.trans hvw)
    have he : ((d+1)*v).totient = (4*w).totient := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hnv, Nat.add_one_sub_one, phi_four hw, hphi]
      ring
    have ho := hqodd.mul hv
    have h4 := (only ((d+1)*v) ho.pos he).elim (fun e => e ▸ dvd_mul_right 4 w) (fun e => e ▸ hb)
    exact ho.not_two_dvd_nat ((by decide : 2 ∣ 4).trans h4)
  by_contra hn
  obtain ⟨r, hwr⟩ := hq
  have hr := Nat.pos_of_mul_pos_left (hwr ▸ hw.pos)
  have e : 4*w = (d+1)*(4*r) := by rw [hwr]; ring
  have hq4 : (d+1).Coprime 4 := hqodd.coprime_two_right.pow_right 2
  have hnq : ¬ d+1 ∣ 4*r := by
    intro h
    exact hn (hwr ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d+1) (hq4.dvd_of_dvd_mul_left h)))
  have cop9 : Nat.Coprime 9 (u^2) := (hu3.pow_left 2).pow_right 2
  have h9u := cop9.mul_dvd_of_dvd_of_dvd h9 hu
  have h36u : 36*u ∣ 4*w := by
    have h9one : 9*u ∣ w := (Nat.mul_dvd_mul_left 9 (dvd_pow_self u (by decide : 2 ≠ 0))).trans h9u
    simpa only [← Nat.mul_assoc] using Nat.mul_dvd_mul_left 4 h9one
  have hd4 : d ∣ 4*r := by
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)).dvd_of_dvd_mul_left
    rw [← e]
    have cases : c = 3 ∨ c = 6 ∨ c = 9 := by omega
    have h2c : 2*c ∣ 36 := by rcases cases with rfl | rfl | rfl <;> decide
    exact (Nat.mul_dvd_mul_right h2c u).trans h36u
  have hphi : (d*(4*r)).totient = (4*w).totient := by
    rw [e, scale_of_dvd hdpos hd4, Nat.totient_mul_of_prime_of_not_dvd hp hnq, Nat.add_one_sub_one]
  have hlt : d*(4*r) < 4*w := by rw [e, Nat.add_mul, Nat.one_mul]; omega
  have hpartner := (only (d*(4*r)) (by positivity) hphi).resolve_left (Nat.ne_of_lt hlt)
  have closed (z : ℕ) (hz : 0 < z) (h : z.totient = (d*(4*r)).totient) :
      z = d*(4*r) ∨ z = (d+1)*(4*r) :=
    (only z hz (h.trans hphi)).elim (fun he => Or.inr (he.trans e))
      (fun he => Or.inl (he.trans hpartner.symm))
  have h2d : 2 ∣ d := dvd_mul_of_dvd_left (dvd_mul_right 2 c) u
  have h8 : 8 ∣ d*(4*r) := Nat.mul_dvd_mul h2d (dvd_mul_right 4 r)
  exact small (hphi ▸ ratio_bound (by omega) hdpos h8 (Or.inr h3d) closed)

private lemma start_primary {w : ℕ} (h : 903^2 ∣ w) :
    301^2 ∣ w ∧ (301^2 : ℕ).totient = 42*1806 := by
  refine ⟨(by decide : 301^2 ∣ 903^2).trans h, ?_⟩
  rw [show 301^2 = 7^2*43^2 by decide, Nat.totient_mul (by decide : Nat.Coprime (7^2) (43^2)),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 7) 1,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 43) 1]
  decide

private lemma finish_primary {w m f : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (h : m^2 ∣ w ∧ (m^2).totient = f) (hc : Nat.Coprime 36 (m^2))
    (bound : 2^39 ∣ 12*f ∧ 10^203 < 12*f) :
    2^39 ∣ (4*w).totient ∧ 10^203 < (4*w).totient := by
  have c9 := hc.coprime_dvd_left (by decide : 9 ∣ 36)
  have hd : 36*m^2 ∣ 4*w := by
    simpa only [← Nat.mul_assoc] using Nat.mul_dvd_mul_left 4 (c9.mul_dvd_of_dvd_of_dvd h9 h.1)
  have hf := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_mul hc, show Nat.totient 36 = 12 by decide, h.2] at hf
  exact ⟨bound.1.trans hf, lt_of_lt_of_le bound.2 (Nat.le_of_dvd (Nat.totient_pos.mpr
    (Nat.mul_pos (by decide : 0 < 4) hw.pos)) hf)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- At 4*w, where w is odd and contains 903 squared, use c = 3 and either
6 or 9. Each row supplies c and u for the next prime 2*c*u+1. -/
private theorem core_bound {w b : ℕ} (hw : Odd w) (hcore : 903^2 ∣ w) (hb : 4 ∣ b)
    (only : ∀ z : ℕ, 0 < z → z.totient = (4*w).totient → z = 4*w ∨ z = b) :
    2^39 ∣ (4*w).totient ∧ 10^203 < (4*w).totient := by
  by_contra small
  have nine_dvd := (by decide : 9 ∣ 903^2).trans hcore
  have seed := start_primary hcore
  have step (D : ℕ) (mode : (D = 6 ∧ ¬ 27 ∣ w) ∨ (D = 9 ∧ 27 ∣ w)) {m f : ℕ}
      (h : m^2 ∣ w ∧ (m^2).totient = f) (c u : ℕ)
      (valid : (c = 3 ∨ c = D) ∧ u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (2*c*u+1))
      (hp : (2*c*u+1).Prime) :=
    record_square h hp valid.2.2.2 (primary_square hw nine_dvd hb only small mode
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1 valid.1 hp)
  by_cases h27 : 27 ∣ w
  · have add {m f : ℕ} := @step 9 (Or.inr ⟨rfl, h27⟩) m f
    have h1 := add seed 9 1 (by decide) (by norm_num)
    have h2 := add h1 9 7 (by decide) (by norm_num)
    have h3 := add h2 9 127 (by decide) (by norm_num)
    have h4 := add h3 3 817 (by decide) (by norm_num)
    have h5 := add h4 9 301 (by decide) (by norm_num)
    have h6 := add h5 3 2287 (by decide) (by norm_num)
    have h7 := add h6 3 2413 (by decide) (by norm_num)
    have h8 := add h7 3 13723 (by decide) (by norm_num)
    have h9 := add h8 9 5461 (by decide) (by norm_num)
    have h10 := add h9 3 16891 (by decide) (by norm_num)
    have h11 := add h10 9 16891 (by decide) (by norm_num)
    have h12 := add h11 3 102961 (by decide) (by norm_num)
    have h13 := add h12 9 38227 (by decide) (by norm_num)
    have h14 := add h13 9 93157 (by decide) (by norm_num)
    have h15 := add h14 3 622597 (by decide) (by norm_num)
    have h16 := add h15 3 622681 (by decide) (by norm_num)
    have h17 := add h16 3 688387 (by decide) (by norm_num)
    have h18 := add h17 3 720727 (by decide) (by norm_num)
    have h19 := add h18 9 260737 (by decide) (by norm_num)
    have h20 := add h19 9 275101 (by decide) (by norm_num)
    have h21 := add h20 9 590089 (by decide) (by norm_num)
    have h22 := add h21 3 1838833 (by decide) (by norm_num)
    have h23 := add h22 9 622681 (by decide) (by norm_num)
    have h24 := add h23 3 1925707 (by decide) (by norm_num)
    have h25 := add h24 9 652099 (by decide) (by norm_num)
    have h26 := add h25 3 2033143 (by decide) (by norm_num)
    have h27 := add h26 3 4358767 (by decide) (by norm_num)
    have h28 := add h27 3 4427323 (by decide) (by norm_num)
    have h29 := add h28 3 4693267 (by decide) (by norm_num)
    have h30 := add h29 9 1868479 (by decide) (by norm_num)
    have h31 := add h30 3 5776741 (by decide) (by norm_num)
    have h32 := add h31 9 4357921 (by decide) (by norm_num)
    have h33 := add h32 3 13073767 (by decide) (by norm_num)
    have h34 := add h33 9 4358179 (by decide) (by norm_num)
    have h35 := add h34 3 13076047 (by decide) (by norm_num)
    exact small (finish_primary hw nine_dvd h35 (by decide) (by decide))
  · have add {m f : ℕ} := @step 6 (Or.inl ⟨rfl, h27⟩) m f
    have h1 := add seed 6 1 (by decide) (by norm_num)
    have h2 := add h1 3 13 (by decide) (by norm_num)
    have h3 := add h2 6 13 (by decide) (by norm_num)
    have h4 := add h3 3 91 (by decide) (by norm_num)
    have h5 := add h4 6 91 (by decide) (by norm_num)
    have h6 := add h5 3 553 (by decide) (by norm_num)
    have h7 := add h6 6 301 (by decide) (by norm_num)
    have h8 := add h7 3 1027 (by decide) (by norm_num)
    have h9 := add h8 6 553 (by decide) (by norm_num)
    have h10 := add h9 6 559 (by decide) (by norm_num)
    have h11 := add h10 3 6163 (by decide) (by norm_num)
    have h12 := add h11 6 3319 (by decide) (by norm_num)
    have h13 := add h12 3 6751 (by decide) (by norm_num)
    have h14 := add h13 3 7111 (by decide) (by norm_num)
    have h15 := add h14 6 3829 (by decide) (by norm_num)
    have h16 := add h15 6 3913 (by decide) (by norm_num)
    have h17 := add h16 3 12403 (by decide) (by norm_num)
    have h18 := add h17 6 6751 (by decide) (by norm_num)
    have h19 := add h18 6 7111 (by decide) (by norm_num)
    have h20 := add h19 6 7189 (by decide) (by norm_num)
    have h21 := add h20 6 7651 (by decide) (by norm_num)
    have h22 := add h21 6 14209 (by decide) (by norm_num)
    have h23 := add h22 3 43141 (by decide) (by norm_num)
    have h24 := add h23 6 23521 (by decide) (by norm_num)
    have h25 := add h24 6 25291 (by decide) (by norm_num)
    exact small (finish_primary hw nine_dvd h25 (by decide) (by decide))

private lemma ratio_at_multiples {d t : ℕ} (hd : d = 2 ∨ d = 6 ∨ d = 42) (ht : 0 < t)
    (hl : 4 ∣ d*t) (hr : 4 ∣ (d+1)*t)
    (only : ∀ z : ℕ, 0 < z → z.totient = (d*t).totient → z = d*t ∨ z = (d+1)*t) :
    2^39 ∣ (d*t).totient ∧ 10^203 < (d*t).totient := by
  rw [Nat.add_mul, Nat.one_mul] at hr
  have ht4 : 4 ∣ t := by omega
  exact ratio_bound ht (by omega) (Nat.mul_dvd_mul (by omega : 2 ∣ d) ht4) (by omega) only

private lemma basic_square {a b : ℕ} (ha : 0 < a) (h4 : 4 ∣ a) (hb : 4 ∣ b)
    (he : b.totient = a.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b)
    (small : ¬ (2^39 ∣ a.totient ∧ 10^203 < a.totient))
    (d : ℕ) (hd : d = 2 ∨ d = 6 ∨ d = 42) (hp : (d+1).Prime) (hdd : d*d ∣ a) :
    (d+1)^2 ∣ a := by
  have hpos : 0 < d := by omega
  have hc : d.Coprime (d+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)
  rcases square_or_partner ha hp hc hdd (fun _ => scale_of_dvd hpos) only with
    sq | ⟨t, ht, _, _, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact sq
  · exact (small (ratio_at_multiples hd ht h4 hb only)).elim
  · have bound := ratio_at_multiples hd ht hb h4 (fun z hz h => (only z hz (h.trans he)).symm)
    rw [he] at bound
    exact (small bound).elim

/-- The first three switches force the classical factor 1806 squared. -/
private theorem basic_divisor {a b : ℕ} (ha : 0 < a) (h4 : 4 ∣ a) (hb : 4 ∣ b)
    (he : b.totient = a.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b)
    (small : ¬ (2^39 ∣ a.totient ∧ 10^203 < a.totient)) : 4*903^2 ∣ a := by
  have forced := basic_square ha h4 hb he only small
  have h9 : 9 ∣ a := forced 2 (by decide) (by decide) h4
  have h36 := (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd h4 h9
  have h49 : 49 ∣ a := forced 6 (by decide) (by decide) h36
  have h1764 := (by decide : Nat.Coprime 36 49).mul_dvd_of_dvd_of_dvd h36 h49
  have h1849 : 1849 ∣ a := forced 42 (by decide) (by decide) h1764
  exact (by decide : Nat.Coprime 1764 1849).mul_dvd_of_dvd_of_dvd h1764 h1849

private lemma four_with_odd {a : ℕ} (h : a % 8 = 4) : ∃ w : ℕ, Odd w ∧ a = 4*w := by
  have h4 : 4 ∣ a := by omega
  obtain ⟨w,rfl⟩ := h4
  exact ⟨w,Nat.odd_iff.mpr (by omega),rfl⟩

/-- Combine the initial switches with the chains at an odd cofactor. -/
private theorem normalized_bound {a b : ℕ} (ha : 0 < a) (hres : a % 8 = 4) (hb : 4 ∣ b)
    (he : b.totient = a.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) :
    2^39 ∣ a.totient ∧ 10^203 < a.totient := by
  obtain ⟨w,hw,rfl⟩ := four_with_odd hres
  by_contra small
  have base : 4*903^2 ∣ 4*w := basic_divisor ha (dvd_mul_right 4 w) hb he only small
  have hc : 903^2 ∣ w := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) base
  exact small (core_bound hw hc hb only)

/-- If both members are multiples of eight, their halves still exhaust the
new fibre. An odd preimage downstairs would lift to four times that odd number. -/
private lemma closed_halves {a b : ℕ} (ha : 4 ∣ a) (hb : 4 ∣ b)
    (only : ∀ z : ℕ, 0 < z → z.totient = (2 * a).totient → z = 2 * a ∨ z = 2 * b)
    (z : ℕ) (hz : 0 < z) (he : z.totient = a.totient) : z = a ∨ z = b := by
  have h2a : 2 ∣ a := (by decide : 2 ∣ 4).trans ha
  by_cases h2z : 2 ∣ z
  · have h := only (2 * z) (by omega) (by
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2z,
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2a, he])
    omega
  · have ho : Odd z := Nat.odd_iff.mpr (by omega)
    have h := only (4 * z) (by omega) (by
      rw [Nat.totient_mul (ho.coprime_two_left.pow_left 2),
        Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2a, he, show Nat.totient 4 = 2 by decide])
    omega

/-- Any fibre contained in two positive multiples of four has a totient
larger than the bound and divisible by 2 to the thirty-ninth power. The
two designated multiples may coincide. -/
theorem two_even_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ha4 : 4 ∣ a) (hb4 : 4 ∣ b)
    (he : b.totient = a.totient)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b) :
    2^39 ∣ a.totient ∧ 10^203 < a.totient := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha8 : 8 ∣ a
    · by_cases hb8 : 8 ∣ b
      · obtain ⟨u, rfl⟩ := ha8
        obtain ⟨v, rfl⟩ := hb8
        rw [show 8*u = 2*(4*u) by omega, show 8*v = 2*(4*v) by omega] at he only
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 4*v),
          Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 4*u)] at he
        have step := ih (4*u) (by omega) (b := 4*v) (by omega) (by omega) (dvd_mul_right 4 u)
          (dvd_mul_right 4 v) (by omega) (closed_halves (dvd_mul_right 4 u) (dvd_mul_right 4 v) only)
        have dv : 4*u ∣ 8*u := Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) u
        have hd := Nat.totient_dvd_of_dvd dv
        exact ⟨step.1.trans hd, lt_of_lt_of_le step.2 (Nat.le_of_dvd (Nat.totient_pos.mpr ha) hd)⟩
      · exact he ▸ normalized_bound hb (by omega) ha4 he.symm
          (fun z hz h => (only z hz (h.trans he)).symm)
    · exact normalized_bound ha (by omega) hb4 he only

private theorem bounded_card {k : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hn : s.Nonempty)
    (hall : ∀ z ∈ s, 4 ∣ z) (hc : s.card ≤ 2) : 2^39 ∣ k ∧ 10^203 < k := by
  have hpos := Finset.card_pos.mpr hn
  rcases (by omega : s.card = 1 ∨ s.card = 2) with one | two
  · obtain ⟨a, eqset⟩ := Finset.card_eq_one.mp one
    have ha : a ∈ s := by simp [eqset]
    obtain ⟨ha0, hak⟩ := (hs a).mp ha
    exact hak ▸ two_even_bound ha0 ha0 (hall a ha) (hall a ha) rfl (fun z hz he => by
      left
      simpa only [eqset, Finset.mem_singleton] using (hs z).mpr ⟨hz, he.trans hak⟩)
  · obtain ⟨a,b,_,eqset⟩ := Finset.card_eq_two.mp two
    have ha : a ∈ s := by simp [eqset]
    have hb : b ∈ s := by simp [eqset]
    obtain ⟨ha0, hak⟩ := (hs a).mp ha
    obtain ⟨hb0, hbk⟩ := (hs b).mp hb
    exact hak ▸ two_even_bound ha0 hb0 (hall a ha) (hall b hb) (hbk.trans hak.symm) (fun z hz he => by
      simpa only [eqset, Finset.mem_insert, Finset.mem_singleton] using (hs z).mpr ⟨hz, he.trans hak⟩)

/-- Throughout the indicated range or away from multiples of 2^39, every
nonempty fibre of size at most two consists of an odd integer and its double. -/
theorem small_fibre_shape {k : ℕ} (outside : k ≤ 10^203 ∨ ¬ 2^39 ∣ k)
    (s : Finset ℕ) (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k)
    (hn : s.Nonempty) (hc : s.card ≤ 2) : ∃ x : ℕ, Odd x ∧ s = {x,2*x} := by
  by_cases existsOdd : ∃ x ∈ s, Odd x
  · obtain ⟨x,hx,ho⟩ := existsOdd
    exact ⟨x,ho,OMA.R_oeis_a389860_R1.small_with_odd hs hx ho hc⟩
  · have hall (z : ℕ) (hz : z ∈ s) : 4 ∣ z := by
      have ⟨hz0, he⟩ := (hs z).mp hz
      rcases Nat.even_or_odd z with ⟨u,hu⟩ | ho
      · by_contra h
        have eu : z = 2*u := by omega
        have odd : Odd u := Nat.odd_iff.mpr (by omega)
        have hphi : u.totient = k := by
          rw [eu, Nat.totient_mul odd.coprime_two_left, Nat.totient_two, one_mul] at he
          exact he
        exact existsOdd ⟨u,(hs u).mpr ⟨by omega,hphi⟩,odd⟩
      · exact (existsOdd ⟨z,hz,ho⟩).elim
    obtain ⟨hd,hl⟩ := bounded_card s hs hn hall hc
    exact (outside.elim (fun h => (Nat.not_lt_of_ge h) hl) (fun h => h hd)).elim

/-- For one or two positive preimages, an integral mean forces both bounds. -/
theorem one_two_integral_bound {n k : ℕ} (hn : n = 1 ∨ n = 2) (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k)
    (hc : s.card = n) (hm : n ∣ ∑ z ∈ s, z) : 2^39 ∣ k ∧ 10^203 < k := by
  by_contra small
  have outside : k ≤ 10^203 ∨ ¬ 2^39 ∣ k := by
    by_cases hd : 2^39 ∣ k
    · exact Or.inl (Nat.le_of_not_gt (fun hl => small ⟨hd,hl⟩))
    · exact Or.inr hd
  obtain ⟨x,ho,he⟩ := small_fibre_shape outside s hs (Finset.card_pos.mp (by omega)) (by omega)
  have hx := ho.pos
  have hne : x ≠ 2*x := by omega
  have card : s.card = 2 := by simp [he,hne]
  have sum : ∑ z ∈ s, z = x+2*x := by simp [he,hne]
  have hn2 : n = 2 := hc.symm.trans card
  rw [hn2, sum] at hm
  have hxmod := Nat.odd_iff.mp ho
  omega

/-- Halving an isolated multiple of eight gives a singleton one level down. -/
private theorem isolated_eight_bound {y : ℕ} (hy : 0 < y) (h8 : 8 ∣ y)
    (iso : ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = y.totient → z = y) :
    2^40 ∣ y.totient ∧ 2*10^203 < y.totient := by
  obtain ⟨t, rfl⟩ := h8
  have he : (8*t).totient = 2*(4*t).totient := by
    rw [show 8*t = 2*(4*t) by omega]
    exact Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega)
  have only (z : ℕ) (hz : 0 < z) (h : z.totient = (4*t).totient) : z = 4*t := by
    by_cases h2 : 2 ∣ z
    · have e := iso (2*z) (by omega) (Nat.mul_dvd_mul_left 2 h2) (by
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2, he, h])
      omega
    · have ho : Odd z := Nat.odd_iff.mpr (by omega)
      have e := iso (4*z) (by omega) (dvd_mul_right 4 z) (by rw [phi_four ho, he, h])
      omega
  have ht : 0 < 4*t := by omega
  obtain ⟨hd,hl⟩ := two_even_bound ht ht (dvd_mul_right 4 t) (dvd_mul_right 4 t) rfl
    (fun z hz h => Or.inl (only z hz h))
  rw [he]
  exact ⟨Nat.mul_dvd_mul_left 2 hd, Nat.mul_lt_mul_of_pos_left hl (by decide)⟩

/-- For a three-member fibre containing an odd x, the third member is four
modulo eight throughout the stated range or away from multiples of 2^40. -/
theorem three_with_odd {k x : ℕ} (outside : k ≤ 2*10^203 ∨ ¬ 2^40 ∣ k)
    (s : Finset ℕ) (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k)
    (hc : s.card = 3) (hx : x ∈ s) (ho : Odd x) :
    ∃ y : ℕ, y % 8 = 4 ∧ s = {x,2*x,y} := by
  obtain ⟨y,hy,hy4,he,shape,iso⟩ := OMA.R_oeis_a389860_R1.triple_fiber s hs hc hx ho
  refine ⟨y,?_,shape⟩
  by_contra bad
  obtain ⟨hd,hl⟩ := isolated_eight_bound hy (by omega)
    (fun z hz h4 h => iso z hz h4 (h.trans he))
  rw [he] at hd hl
  exact outside.elim (fun h => (Nat.not_lt_of_ge h) hl) (fun h => h hd)

/-- The singleton obstruction restricted to the surviving totient values. -/
def H1 : Prop := ∀ a : ℕ, 0 < a → 4 ∣ a → 2^39 ∣ a.totient → 10^203 < a.totient →
  ∃ b : ℕ, 0 < b ∧ b.totient = a.totient ∧ b ≠ a

/-- A third preimage for two given multiples of four in the surviving range. -/
def H2 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 4 ∣ a → 4 ∣ b → a ≠ b →
  b.totient = a.totient → 2^39 ∣ a.totient → 10^203 < a.totient →
  ∃ c : ℕ, 0 < c ∧ c.totient = a.totient ∧ c ≠ a ∧ c ≠ b

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H1 := by
  intro second third k _ s hs hn hall
  by_contra low
  obtain ⟨hd,hl⟩ := bounded_card s hs hn hall (by omega)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨ha0,hak⟩ := (hs a).mp ha
  rw [← hak] at hd hl
  obtain ⟨b,hb0,hba,hne⟩ := second a ha0 (hall a ha) hd hl
  have hb := (hs b).mpr ⟨hb0,hba.trans hak⟩
  obtain ⟨c,hc0,hca,hna,hnb⟩ := third a b ha0 hb0 (hall a ha) (hall b hb) hne.symm hba hd hl
  have hcm := (hs c).mpr ⟨hc0,hca.trans hak⟩
  have incl : ({a,b,c} : Finset ℕ) ⊆ s := by simp [Finset.insert_subset_iff,ha,hb,hcm]
  have count : ({a,b,c} : Finset ℕ).card = 3 := by simp [hne.symm,hna.symm,hnb.symm]
  exact low (count ▸ Finset.card_le_card incl)

end OMA.R_oeis_a389860_R1_H1_R2
