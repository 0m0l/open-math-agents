import OMAReductions.R_oeis_a389860_R1

/-!
Consider the smallest member of a three-member integral-mean totient fibre
consisting of multiples of four. All three members are divisible by nine.
A prime already present in the smallest member cannot be switched down to
its predecessor. Three disjoint lists handle the case of divisibility by eight.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H2_R2

private lemma scale_of_dvd {d t : ℕ} (hd : 0 < d) (ht : d ∣ t) :
    (d * t).totient = d * t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul d t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hd)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

private lemma record_square {a m f p : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = f)
    (hp : p.Prime) (hc : m.Coprime p) (hs : p^2 ∣ a) :
    (m*p)^2 ∣ a ∧ ((m*p)^2).totient = f*(p*(p-1)) := by
  have hc2 := (hc.pow_left 2).pow_right 2
  rw [mul_pow, Nat.totient_mul hc2, Nat.totient_prime_pow_succ hp 1, pow_one, h.2]
  exact ⟨hc2.mul_dvd_of_dvd_of_dvd h.1 hs, rfl⟩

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

/-- A single prime outside w can account for all odd replacements that
equal x. Pick one such divisor of x if it exists. -/
private lemma foreign_choice (w x : ℕ) : ∃ e : ℕ, ∀ p v : ℕ, p.Prime → p ≠ e →
    v ∣ w → p*v = x → p ∣ w := by
  by_cases existsPrime : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ ¬ p ∣ w
  · obtain ⟨e,he,hex,hew⟩ := existsPrime
    refine ⟨e,?_⟩
    intro p v hp away hv eq
    have h := (he.dvd_mul.mp (eq ▸ hex)).resolve_right (fun h => hew (h.trans hv))
    exact (away ((Nat.prime_dvd_prime_iff_eq he hp).mp h).symm).elim
  · refine ⟨0,?_⟩
    intro p v hp _ _ eq
    by_contra h
    exact existsPrime ⟨p,hp,eq ▸ dvd_mul_right p v,h⟩

-- The pairing argument is also used in the sibling reduction R1.H2.R1.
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

private lemma all_nine {s : Finset ℕ} {k : ℕ}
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

/-- If d+1 occurs once, replacing it by d gives a smaller member. -/
private lemma minimum_square {a d r : ℕ} (ha : 0 < a)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = a.totient → a ≤ z)
    (hp : (d+1).Prime) (cop : r.Coprime (d+1)) (hr : r ∣ a)
    (scale : ∀ t : ℕ, r ∣ t → (d*t).totient = d*t.totient)
    (present : d+1 ∣ a) : (d+1)^2 ∣ a := by
  obtain ⟨t,eq⟩ := present
  have hpos := Nat.pos_of_mul_pos_left (eq ▸ ha)
  have hrt := cop.dvd_of_dvd_mul_left (eq ▸ hr)
  by_contra hn
  have hpt : ¬ d+1 ∣ t := by
    intro h
    exact hn (eq ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d+1) h))
  have h := hp.two_le
  have hd : 0 < d := by omega
  have hv := minimum (d*t) (Nat.mul_pos hd hpos) (by
    rw [eq,scale t hrt,Nat.totient_mul_of_prime_of_not_dvd hp hpt,Nat.add_one_sub_one])
  rw [eq,Nat.add_mul,Nat.one_mul] at hv
  omega

/-- A missing prime introduces a prime factor outside a in the alternative.
Each of the two other preimages can account for at most one such prime. -/
private lemma three_switch {a b c d r e f : ℕ} (ha : 0 < a)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = a.totient → a ≤ z)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b ∨ z = c)
    (eb : ∀ p v : ℕ, p.Prime → p ≠ e → v ∣ a → p*v = b → p ∣ a)
    (fc : ∀ p v : ℕ, p.Prime → p ≠ f → v ∣ a → p*v = c → p ∣ a)
    (away : d+1 ≠ e ∧ d+1 ≠ f) (hp : (d+1).Prime) (cop : r.Coprime (d+1))
    (hprod : d*r ∣ a) (scale : ∀ t : ℕ, r ∣ t → (d*t).totient = d*t.totient) :
    (d+1)^2 ∣ a := by
  apply minimum_square ha minimum hp cop ((dvd_mul_left r d).trans hprod) scale
  by_contra miss
  obtain ⟨s,hs⟩ := hprod
  have eq : a = d*(r*s) := hs.trans (Nat.mul_assoc _ _ _)
  have rt := Nat.pos_of_mul_pos_left (eq ▸ ha)
  have dvd : r*s ∣ a := eq ▸ dvd_mul_left (r*s) d
  have hn : ¬ d+1 ∣ r*s := fun h => miss (h.trans dvd)
  have alt := only ((d+1)*(r*s)) (Nat.mul_pos hp.pos rt) (by
    rw [eq,Nat.totient_mul_of_prime_of_not_dvd hp hn,Nat.add_one_sub_one,scale _ (dvd_mul_right r s)])
  rcases alt with he | he | he
  · exact miss (he ▸ dvd_mul_right (d+1) (r*s))
  · exact miss (eb _ _ hp away.1 dvd he)
  · exact miss (fc _ _ hp away.2 dvd he)

/-- At a multiple of 72 all four multipliers have the support they need. -/
private lemma high_support {a b c e f C u : ℕ} (ha : 0 < a) (h72 : 72 ∣ a)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = a.totient → a ≤ z)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b ∨ z = c)
    (eb : ∀ p v : ℕ, p.Prime → p ≠ e → v ∣ a → p*v = b → p ∣ a)
    (fc : ∀ p v : ℕ, p.Prime → p ≠ f → v ∣ a → p*v = c → p ∣ a)
    (hc : C = 2 ∨ C = 4 ∨ C = 6 ∨ C = 12) (hu : u^2 ∣ a)
    (valid : 0 < u ∧ Nat.Coprime 72 (u^2) ∧ (6*u).Coprime (C*u+1))
    (away : C*u+1 ≠ e ∧ C*u+1 ≠ f) (hp : (C*u+1).Prime) : (C*u+1)^2 ∣ a := by
  have hCu : (C*u)*(6*u) ∣ a := by
    have h := Nat.mul_dvd_mul_right (by rcases hc with rfl | rfl | rfl | rfl <;> decide : C*6 ∣ 72) (u^2)
    rw [show (C*u)*(6*u) = C*6*u^2 by ring]
    exact h.trans (valid.2.1.mul_dvd_of_dvd_of_dvd h72 hu)
  apply three_switch ha minimum only eb fc away hp valid.2.2 hCu
  intro t ht
  have hu0 := valid.1
  have h2 : 2*u ∣ t := (Nat.mul_dvd_mul_right (by decide : 2 ∣ 6) u).trans ht
  rcases hc with rfl | rfl | rfl | rfl
  · exact scale_of_dvd (by omega) h2
  · rw [show 4*u*t = 2*((2*u)*t) by ring,Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_right 2 u) t),scale_of_dvd (by omega : 0 < 2*u) h2]
    ring
  · exact scale_of_dvd (by omega) ht
  · rw [show 12*u*t = 2*((6*u)*t) by ring,Nat.totient_mul_of_prime_of_dvd Nat.prime_two
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) u) t),scale_of_dvd (by omega : 0 < 6*u) ht]
    ring

private lemma at_four {w u C D : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = (4*w).totient → 4*w ≤ z)
    (evenOnly : ∀ z : ℕ, Odd z → z.totient = (4*w).totient → False)
    (mode : (D = 6 ∧ ¬ 27 ∣ w) ∨ (D = 9 ∧ 27 ∣ w)) (hc : C = 3 ∨ C = D)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) (hp : (2*C*u+1).Prime) : (2*C*u+1)^2 ∣ w := by
  let d := 2*C*u
  have odd : Odd (d+1) := ⟨C*u,by dsimp [d]; ring⟩
  have present : d+1 ∣ w := by
    by_contra miss
    obtain ⟨v,hv,hvw,he⟩ := odd_coefficient hw h9 hu cop mode hc
    have hnot : ¬ d+1 ∣ v := fun h => miss (h.trans hvw)
    exact evenOnly ((d+1)*v) (odd.mul hv) (by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hnot,Nat.add_one_sub_one,
        Nat.totient_mul (hw.coprime_two_left.pow_left 2),show Nat.totient 4 = 2 by decide,he]
      ring)
  have h9u := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h9 hu
  have hd9 := (Nat.mul_dvd_mul_left 9 (dvd_pow_self u (by decide : 2 ≠ 0))).trans h9u
  have h36 : 36*u ∣ 4*w := by simpa only [← Nat.mul_assoc] using Nat.mul_dvd_mul_left 4 hd9
  have hD : D = 6 ∨ D = 9 := mode.imp And.left And.left
  have hc' : C = 3 ∨ C = 6 ∨ C = 9 := by omega
  have hC : 2*C ∣ 36 := by rcases hc' with rfl | rfl | rfl <;> decide
  have hd := hp.two_le
  have hd0 : 0 < d := by dsimp [d]; omega
  have hs := minimum_square (Nat.mul_pos (by decide : 0 < 4) hw.pos) minimum hp
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d))
    ((Nat.mul_dvd_mul_right hC u).trans h36) (fun _ => scale_of_dvd hd0)
    (dvd_mul_of_dvd_right present 4)
  exact ((odd.coprime_two_right.pow_right 2).pow_left 2).dvd_of_dvd_mul_left hs

private lemma finish {a m f base val : ℕ} (ha : 0 < a) (hb : base ∣ a)
    (hm : m^2 ∣ a) (hf : (m^2).totient = f)
    (cop : base.Coprime (m^2)) (hv : base.totient = val)
    (numbers : 2^24*3^15 ∣ val*f ∧ 10^203 < val*f) :
    2^24*3^15 ∣ a.totient ∧ 10^203 < a.totient := by
  have hd := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd hb hm)
  rw [Nat.totient_mul cop,hv,hf] at hd
  exact ⟨numbers.1.trans hd,lt_of_lt_of_le numbers.2 (Nat.le_of_dvd (Nat.totient_pos.mpr ha) hd)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private theorem exact_four_bound {w : ℕ} (hw : Odd w) (nine : 9 ∣ w)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = (4*w).totient → 4*w ≤ z)
    (evenOnly : ∀ z : ℕ, Odd z → z.totient = (4*w).totient → False) :
    2^24*3^15 ∣ (4*w).totient ∧ 10^203 < (4*w).totient := by
  have add (D : ℕ) (mode : (D = 6 ∧ ¬ 27 ∣ w) ∨ (D = 9 ∧ 27 ∣ w)) {m f : ℕ}
      (h : m^2 ∣ w ∧ (m^2).totient = f) (C u : ℕ)
      (valid : (C = 3 ∨ C = D) ∧ u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (2*C*u+1))
      (hp : (2*C*u+1).Prime) :=
    record_square h hp valid.2.2.2 (at_four hw nine minimum evenOnly mode valid.1
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1 hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  have finishHere {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f)
      (cop : Nat.Coprime 36 (m^2)) (bound : 2^24*3^15 ∣ 12*f ∧ 10^203 < 12*f) :=
    finish (Nat.mul_pos (by decide : 0 < 4) hw.pos) (Nat.mul_dvd_mul_left 4 nine)
      (dvd_mul_of_dvd_right h.1 4) h.2 cop (by decide : Nat.totient 36 = 12) bound
  by_cases high : 27 ∣ w
  · have step {m f : ℕ} := @add 9 (Or.inr ⟨rfl,high⟩) m f
    have row1 := step seed 3 1 (by decide) (by norm_num)
    have row2 := step row1 9 1 (by decide) (by norm_num)
    have row3 := step row2 3 7 (by decide) (by norm_num)
    have row4 := step row3 9 7 (by decide) (by norm_num)
    have row5 := step row4 9 127 (by decide) (by norm_num)
    have row6 := step row5 3 817 (by decide) (by norm_num)
    have row7 := step row6 9 301 (by decide) (by norm_num)
    have row8 := step row7 3 2287 (by decide) (by norm_num)
    have row9 := step row8 3 2413 (by decide) (by norm_num)
    have row10 := step row9 3 13723 (by decide) (by norm_num)
    have row11 := step row10 9 5461 (by decide) (by norm_num)
    have row12 := step row11 3 16891 (by decide) (by norm_num)
    have row13 := step row12 9 16891 (by decide) (by norm_num)
    have row14 := step row13 3 102961 (by decide) (by norm_num)
    have row15 := step row14 9 38227 (by decide) (by norm_num)
    have row16 := step row15 9 93157 (by decide) (by norm_num)
    have row17 := step row16 3 622597 (by decide) (by norm_num)
    have row18 := step row17 3 622681 (by decide) (by norm_num)
    have row19 := step row18 3 688387 (by decide) (by norm_num)
    have row20 := step row19 3 720727 (by decide) (by norm_num)
    have row21 := step row20 9 260737 (by decide) (by norm_num)
    have row22 := step row21 9 275101 (by decide) (by norm_num)
    exact finishHere row22 (by decide) (by decide)
  · have step {m f : ℕ} := @add 6 (Or.inl ⟨rfl,high⟩) m f
    have row1 := step seed 3 1 (by decide) (by norm_num)
    have row2 := step row1 6 1 (by decide) (by norm_num)
    have row3 := step row2 3 7 (by decide) (by norm_num)
    have row4 := step row3 3 13 (by decide) (by norm_num)
    have row5 := step row4 6 13 (by decide) (by norm_num)
    have row6 := step row5 3 91 (by decide) (by norm_num)
    have row7 := step row6 6 91 (by decide) (by norm_num)
    have row8 := step row7 3 553 (by decide) (by norm_num)
    have row9 := step row8 6 301 (by decide) (by norm_num)
    have row10 := step row9 3 1027 (by decide) (by norm_num)
    have row11 := step row10 6 553 (by decide) (by norm_num)
    have row12 := step row11 6 559 (by decide) (by norm_num)
    have row13 := step row12 3 6163 (by decide) (by norm_num)
    have row14 := step row13 6 3319 (by decide) (by norm_num)
    have row15 := step row14 3 6751 (by decide) (by norm_num)
    have row16 := step row15 3 7111 (by decide) (by norm_num)
    have row17 := step row16 6 3829 (by decide) (by norm_num)
    have row18 := step row17 6 3913 (by decide) (by norm_num)
    have row19 := step row18 3 12403 (by decide) (by norm_num)
    have row20 := step row19 6 6751 (by decide) (by norm_num)
    have row21 := step row20 6 7111 (by decide) (by norm_num)
    have row22 := step row21 6 7189 (by decide) (by norm_num)
    have row23 := step row22 6 7651 (by decide) (by norm_num)
    have row24 := step row23 6 14209 (by decide) (by norm_num)
    have row25 := step row24 3 43141 (by decide) (by norm_num)
    have row26 := step row25 6 23521 (by decide) (by norm_num)
    have row27 := step row26 6 25291 (by decide) (by norm_num)
    exact finishHere row27 (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
/-- The lists beginning with 5, 7 and 13 are disjoint. The two other
members of the fibre can affect at most two lists. -/
private theorem eight_bound {a b c : ℕ} (ha : 0 < a) (h72 : 72 ∣ a)
    (minimum : ∀ z : ℕ, 0 < z → z.totient = a.totient → a ≤ z)
    (only : ∀ z : ℕ, 0 < z → z.totient = a.totient → z = a ∨ z = b ∨ z = c) :
    2^24*3^15 ∣ a.totient ∧ 10^203 < a.totient := by
  obtain ⟨e,eb⟩ := foreign_choice a b
  obtain ⟨f,fc⟩ := foreign_choice a c
  let first : Finset ℕ := {5, 11, 23, 31, 47, 61, 67, 139, 269, 277, 283, 311, 331, 367, 373, 461, 557, 661, 683, 691, 733, 941, 1013, 1109, 1367, 1381, 1427, 1493, 1663, 1669, 1699, 1831, 1861, 1867, 1987, 2011, 2027, 2069, 2203}
  let second : Finset ℕ := {7, 29, 43, 59, 173, 347, 349, 709, 827, 1039, 2083, 2423, 2437, 2837, 3613, 4157, 4957, 9749, 10267, 11579, 14533, 14879, 19853, 20533, 23159, 24943, 29077, 29759, 30103, 33923}
  let colour (p : ℕ) : ℕ := if p ∈ first then 0 else if p ∈ second then 1 else 2
  have pick : ∃ i : ℕ, i ≤ 2 ∧ i ≠ colour e ∧ i ≠ colour f := by
    by_cases h0 : 0 ≠ colour e ∧ 0 ≠ colour f
    · exact ⟨0,by decide,h0⟩
    by_cases h1 : 1 ≠ colour e ∧ 1 ≠ colour f
    · exact ⟨1,by decide,h1⟩
    · exact ⟨2,by decide,by omega,by omega⟩
  obtain ⟨i,hi,he,hf⟩ := pick
  have step {m v : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = v) (C u : ℕ)
      (valid : (C = 2 ∨ C = 4 ∨ C = 6 ∨ C = 12) ∧ u ∣ m ∧
        (0 < u ∧ Nat.Coprime 72 (u^2) ∧ (6*u).Coprime (C*u+1)) ∧ m.Coprime (C*u+1))
      (mark : colour (C*u+1) = i) (hp : (C*u+1).Prime) :=
    record_square h hp valid.2.2.2 (high_support ha h72 minimum only eb fc valid.1
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1
      ⟨fun eq => he (mark.symm.trans (congrArg colour eq)),fun eq => hf (mark.symm.trans (congrArg colour eq))⟩ hp)
  have finishHere {m v : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = v)
      (cop : Nat.Coprime 72 (m^2)) (bound : 2^24*3^15 ∣ 24*v ∧ 10^203 < 24*v) :=
    finish ha h72 h.1 h.2 cop (by decide : Nat.totient 72 = 24) bound
  have seed : 1^2 ∣ a ∧ (1^2 : ℕ).totient = 1 := by simp
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · have row1 := step seed 4 1 (by decide) (by decide) (by norm_num)
    have row2 := step row1 2 5 (by decide) (by decide) (by norm_num)
    have row3 := step row2 2 11 (by decide) (by decide) (by norm_num)
    have row4 := step row3 6 5 (by decide) (by decide) (by norm_num)
    have row5 := step row4 2 23 (by decide) (by decide) (by norm_num)
    have row6 := step row5 12 5 (by decide) (by decide) (by norm_num)
    have row7 := step row6 6 11 (by decide) (by decide) (by norm_num)
    have row8 := step row7 6 23 (by decide) (by decide) (by norm_num)
    have row9 := step row8 4 67 (by decide) (by decide) (by norm_num)
    have row10 := step row9 12 23 (by decide) (by decide) (by norm_num)
    have row11 := step row10 6 47 (by decide) (by decide) (by norm_num)
    have row12 := step row11 2 155 (by decide) (by decide) (by norm_num)
    have row13 := step row12 6 55 (by decide) (by decide) (by norm_num)
    have row14 := step row13 6 61 (by decide) (by decide) (by norm_num)
    have row15 := step row14 12 31 (by decide) (by decide) (by norm_num)
    have row16 := step row15 4 115 (by decide) (by decide) (by norm_num)
    have row17 := step row16 4 139 (by decide) (by decide) (by norm_num)
    have row18 := step row17 12 55 (by decide) (by decide) (by norm_num)
    have row19 := step row18 2 341 (by decide) (by decide) (by norm_num)
    have row20 := step row19 6 115 (by decide) (by decide) (by norm_num)
    have row21 := step row20 12 61 (by decide) (by decide) (by norm_num)
    have row22 := step row21 4 235 (by decide) (by decide) (by norm_num)
    have row23 := step row22 4 253 (by decide) (by decide) (by norm_num)
    have row24 := step row23 4 277 (by decide) (by decide) (by norm_num)
    have row25 := step row24 2 683 (by decide) (by decide) (by norm_num)
    have row26 := step row25 12 115 (by decide) (by decide) (by norm_num)
    have row27 := step row26 2 713 (by decide) (by decide) (by norm_num)
    have row28 := step row27 4 373 (by decide) (by decide) (by norm_num)
    have row29 := step row28 6 277 (by decide) (by decide) (by norm_num)
    have row30 := step row29 12 139 (by decide) (by decide) (by norm_num)
    have row31 := step row30 6 283 (by decide) (by decide) (by norm_num)
    have row32 := step row31 6 305 (by decide) (by decide) (by norm_num)
    have row33 := step row32 12 155 (by decide) (by decide) (by norm_num)
    have row34 := step row33 6 311 (by decide) (by decide) (by norm_num)
    have row35 := step row34 6 331 (by decide) (by decide) (by norm_num)
    have row36 := step row35 6 335 (by decide) (by decide) (by norm_num)
    have row37 := step row36 2 1013 (by decide) (by decide) (by norm_num)
    have row38 := step row37 4 517 (by decide) (by decide) (by norm_num)
    have row39 := step row38 6 367 (by decide) (by decide) (by norm_num)
    exact finishHere row39 (by decide) (by decide)
  · have row1 := step seed 6 1 (by decide) (by decide) (by norm_num)
    have row2 := step row1 4 7 (by decide) (by decide) (by norm_num)
    have row3 := step row2 6 7 (by decide) (by decide) (by norm_num)
    have row4 := step row3 2 29 (by decide) (by decide) (by norm_num)
    have row5 := step row4 4 43 (by decide) (by decide) (by norm_num)
    have row6 := step row5 2 173 (by decide) (by decide) (by norm_num)
    have row7 := step row6 12 29 (by decide) (by decide) (by norm_num)
    have row8 := step row7 12 59 (by decide) (by decide) (by norm_num)
    have row9 := step row8 2 413 (by decide) (by decide) (by norm_num)
    have row10 := step row9 6 173 (by decide) (by decide) (by norm_num)
    have row11 := step row10 6 347 (by decide) (by decide) (by norm_num)
    have row12 := step row11 2 1211 (by decide) (by decide) (by norm_num)
    have row13 := step row12 12 203 (by decide) (by decide) (by norm_num)
    have row14 := step row13 4 709 (by decide) (by decide) (by norm_num)
    have row15 := step row14 12 301 (by decide) (by decide) (by norm_num)
    have row16 := step row15 4 1039 (by decide) (by decide) (by norm_num)
    have row17 := step row16 12 413 (by decide) (by decide) (by norm_num)
    have row18 := step row17 4 2437 (by decide) (by decide) (by norm_num)
    have row19 := step row18 6 1711 (by decide) (by decide) (by norm_num)
    have row20 := step row19 2 5789 (by decide) (by decide) (by norm_num)
    have row21 := step row20 12 1211 (by decide) (by decide) (by norm_num)
    have row22 := step row21 2 7439 (by decide) (by decide) (by norm_num)
    have row23 := step row22 4 4963 (by decide) (by decide) (by norm_num)
    have row24 := step row23 12 1711 (by decide) (by decide) (by norm_num)
    have row25 := step row24 2 11579 (by decide) (by decide) (by norm_num)
    have row26 := step row25 6 4157 (by decide) (by decide) (by norm_num)
    have row27 := step row26 12 2423 (by decide) (by decide) (by norm_num)
    have row28 := step row27 2 14879 (by decide) (by decide) (by norm_num)
    have row29 := step row28 6 5017 (by decide) (by decide) (by norm_num)
    have row30 := step row29 2 16961 (by decide) (by decide) (by norm_num)
    exact finishHere row30 (by decide) (by decide)
  · have row1 := step seed 12 1 (by decide) (by decide) (by norm_num)
    have row2 := step row1 4 13 (by decide) (by decide) (by norm_num)
    have row3 := step row2 6 13 (by decide) (by decide) (by norm_num)
    have row4 := step row3 2 53 (by decide) (by decide) (by norm_num)
    have row5 := step row4 12 13 (by decide) (by decide) (by norm_num)
    have row6 := step row5 4 79 (by decide) (by decide) (by norm_num)
    have row7 := step row6 6 107 (by decide) (by decide) (by norm_num)
    have row8 := step row7 6 1027 (by decide) (by decide) (by norm_num)
    have row9 := step row8 12 643 (by decide) (by decide) (by norm_num)
    have row10 := step row9 2 4121 (by decide) (by decide) (by norm_num)
    have row11 := step row10 12 689 (by decide) (by decide) (by norm_num)
    have row12 := step row11 2 8243 (by decide) (by decide) (by norm_num)
    have row13 := step row12 12 1391 (by decide) (by decide) (by norm_num)
    have row14 := step row13 4 7717 (by decide) (by decide) (by norm_num)
    have row15 := step row14 2 16799 (by decide) (by decide) (by norm_num)
    have row16 := step row15 6 6163 (by decide) (by decide) (by norm_num)
    have row17 := step row16 6 8243 (by decide) (by decide) (by norm_num)
    have row18 := step row17 4 12403 (by decide) (by decide) (by norm_num)
    have row19 := step row18 6 8321 (by decide) (by decide) (by norm_num)
    have row20 := step row19 2 25043 (by decide) (by decide) (by norm_num)
    have row21 := step row20 12 5671 (by decide) (by decide) (by norm_num)
    have row22 := step row21 6 12403 (by decide) (by decide) (by norm_num)
    have row23 := step row22 2 54431 (by decide) (by decide) (by norm_num)
    have row24 := step row23 4 49459 (by decide) (by decide) (by norm_num)
    have row25 := step row24 12 16799 (by decide) (by decide) (by norm_num)
    have row26 := step row25 2 108173 (by decide) (by decide) (by norm_num)
    exact finishHere row26 (by decide) (by decide)

/-- In an integral-mean triple of positive multiples of four the common
totient exceeds the bound and has the indicated prime-power divisors. -/
theorem all_four_bound {k : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hc : s.card = 3)
    (hall : ∀ z ∈ s, 4 ∣ z) (mean : 3 ∣ ∑ z ∈ s, z) :
    2^24*3^15 ∣ k ∧ 10^203 < k := by
  have nine := all_nine hs hall (Or.inr hc) (fun _ => mean)
  obtain ⟨a,ham,hmin⟩ := s.exists_min_image id (Finset.card_pos.mp (by omega))
  obtain ⟨ha,hak⟩ := (hs a).mp ham
  have minimum (z : ℕ) (hz : 0 < z) (he : z.totient = a.totient) : a ≤ z :=
    hmin z ((hs z).mpr ⟨hz,he.trans hak⟩)
  have h9 := nine a ham
  have h4 := hall a ham
  by_cases h8 : 8 ∣ a
  · have rest : (s.erase a).card = 2 := by rw [Finset.card_erase_of_mem ham,hc]
    obtain ⟨b,c,_,eq⟩ := Finset.card_eq_two.mp rest
    have only (z : ℕ) (hz : 0 < z) (he : z.totient = a.totient) : z = a ∨ z = b ∨ z = c := by
      by_cases hza : z = a
      · exact Or.inl hza
      · have mem := Finset.mem_erase.mpr ⟨hza,(hs z).mpr ⟨hz,he.trans hak⟩⟩
        exact Or.inr (by simpa only [eq,Finset.mem_insert,Finset.mem_singleton] using mem)
    exact hak ▸ eight_bound ha ((by decide : Nat.Coprime 8 9).mul_dvd_of_dvd_of_dvd h8 h9) minimum only
  · obtain ⟨w,rfl⟩ := h4
    have hw : Odd w := Nat.odd_iff.mpr (by omega)
    have hw9 : 9 ∣ w := (by decide : Nat.Coprime 9 4).dvd_of_dvd_mul_left h9
    have evenOnly (z : ℕ) (hz : Odd z) (he : z.totient = (4*w).totient) : False :=
      hz.not_two_dvd_nat ((by decide : 2 ∣ 4).trans (hall z ((hs z).mpr ⟨hz.pos,he.trans hak⟩)))
    exact hak ▸ exact_four_bound hw hw9 minimum evenOnly

/-- Find a fourth member when the least member is divisible by eight. -/
def H1 : Prop := ∀ k a : ℕ, 2^24*3^15 ∣ k → 10^203 < k → ∀ s : Finset ℕ,
  (∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) → (∀ z ∈ s, 36 ∣ z) →
  a ∈ s → (∀ z ∈ s, a ≤ z) → 8 ∣ a → 4 ≤ s.card

/-- Find a fourth member at exact 2-adic order two of the least member. -/
def H2 : Prop := ∀ k a : ℕ, 2^24*3^15 ∣ k → 10^203 < k → ∀ s : Finset ℕ,
  (∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) → (∀ z ∈ s, 36 ∣ z) →
  a ∈ s → (∀ z ∈ s, a ≤ z) → a % 8 = 4 → 4 ≤ s.card

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1.H2 := by
  intro high low k _ s hs hc hall mean
  obtain ⟨hd,hl⟩ := all_four_bound s hs hc hall mean
  have nine := all_nine hs hall (Or.inr hc) (fun _ => mean)
  have all36 (z : ℕ) (hz : z ∈ s) : 36 ∣ z :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd (hall z hz) (nine z hz)
  obtain ⟨a,ha,minimum⟩ := s.exists_min_image id (Finset.card_pos.mp (by omega))
  have h4 := hall a ha
  by_cases h8 : 8 ∣ a
  · have := high k a hd hl s hs all36 ha minimum h8
    omega
  · have := low k a hd hl s hs all36 ha minimum (by omega)
    omega

end OMA.R_oeis_a389860_R1_H2_R2
