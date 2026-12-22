import OMAReductions.R_oeis_a389860_R1_H3_R2

/-!
Suppose the preimages of φ(w) are w and 2w, with w odd and divisible by
nine. A unique odd preimage at twice that totient forces explicit chains
of prime squares. The chains depend on the exponent of three in w.
-/

-- Credit: @wchen-ai

namespace OMA.R_oeis_a389860_R1_H3_R2_H2_R1

private lemma scale {a t : ℕ} (ha : 0 < a) (ht : a ∣ t) :
    (a*t).totient = a*t.totient := by
  have h := Nat.totient_gcd_mul_totient_mul a t
  rw [Nat.gcd_eq_left ht] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ha)
  simpa only [mul_left_comm, mul_comm, mul_assoc] using h

private lemma coefficient {w u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) :
    ∃ v : ℕ, Odd v ∧ v ∣ w ∧ w.totient = (6*u)*v.totient := by
  have both := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h9 hu
  obtain ⟨s,hs⟩ := both
  have eq : w = 9*(u*(u*s)) := hs.trans (by ring)
  have pos := hw.pos
  have hu0 : 0 < u := by
    by_contra hn
    have hz : u = 0 := by omega
    simp only [hz,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  have e : w = (9*u)*(u*s) := eq.trans (by ring)
  have h3 : ¬ 3 ∣ u*(u*s) := by rw [eq] at h27; omega
  refine ⟨u*s,(Nat.odd_mul.mp (e ▸ hw)).2,⟨9*u,e.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 2),
    show Nat.totient 9 = 6 by decide, scale hu0 (dvd_mul_right u s)]
  ring

/-- A second multiple of four at the upper value would yield a second
even member in the lower fibre. -/
private lemma isolated {w z : ℕ} (hw : Odd w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hz : 0 < z) (he : (4*z).totient = (4*w).totient) : z = w := by
  have double (t : ℕ) : (4*t).totient = 2*(2*t).totient := by
    rw [show 4*t = 2*(2*t) by omega, Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 t)]
  rw [double z,double w,Nat.totient_two_mul_of_odd hw] at he
  have h := pair (2*z) (by omega) (by omega)
  have := Nat.odd_iff.mp hw
  omega

private lemma supported_square {w d : ℕ} (hw : Odd w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hd0 : 0 < d) (h2 : 2 ∣ d) (support : d ∣ 4*w) (hp : (d+1).Prime)
    (mem : d+1 ∣ w) : (d+1)^2 ∣ w := by
  have hodd : Odd (d+1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨r,hr⟩ := mem
  have pos := hw.pos
  have hr0 := Nat.pos_of_mul_pos_left (hr ▸ pos)
  by_contra hn
  have hnot : ¬ d+1 ∣ 4*r := by
    have hcop : (d+1).Coprime 4 := hodd.coprime_two_right.pow_right 2
    intro h
    exact hn (hr ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left (d+1) (hcop.dvd_of_dvd_mul_left h)))
  have eq : 4*w = (d+1)*(4*r) := by rw [hr]; ring
  have ht : d ∣ 4*r := by
    apply (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right d)).dvd_of_dvd_mul_left
    rw [← eq]
    exact support
  have alt : (4*(d*r)).totient = (4*w).totient := by
    rw [show 4*(d*r) = d*(4*r) by ring,eq,scale hd0 ht,
      Nat.totient_mul_of_prime_of_not_dvd hp hnot,Nat.add_one_sub_one]
  have e := isolated hw pair (Nat.mul_pos hd0 hr0) alt
  have eqr : w = (d+1)*r := hr
  have lt : d*r < w := by rw [eqr,Nat.add_mul,Nat.one_mul]; omega
  exact (Nat.ne_of_lt lt) e

/-- For the primes used here, a prime present in w must occur squared.
Otherwise replacing it by its predecessor produces an additional multiple of four. -/
private lemma present_square {w c u : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hc : c = 6 ∨ c = 12) (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u)
    (hp : (c*u+1).Prime) (mem : c*u+1 ∣ w) : (c*u+1)^2 ∣ w := by
  have bound := hp.two_le
  have h2 := dvd_mul_of_dvd_left (by omega : 2 ∣ c) u
  have both := ((cop.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd h9 hu
  have h9u : 9*u ∣ w := (Nat.mul_dvd_mul_left 9 (dvd_pow_self u (by decide : 2 ≠ 0))).trans both
  have h36 : 36*u ∣ 4*w := by simpa only [← Nat.mul_assoc] using Nat.mul_dvd_mul_left 4 h9u
  exact supported_square hw pair (by omega) h2
    ((Nat.mul_dvd_mul_right (by rcases hc with rfl | rfl <;> decide : c ∣ 36) u).trans h36) hp mem

private lemma lower_square {w u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) (hp : (6*u+1).Prime) : (6*u+1)^2 ∣ w := by
  apply present_square hw h9 pair (Or.inl rfl) hu cop hp
  by_contra miss
  obtain ⟨v,hv,hvw,he⟩ := coefficient hw h9 h27 hu cop
  have hpv : ¬ 6*u+1 ∣ v := fun h => miss (h.trans hvw)
  have odd : Odd (6*u+1) := ⟨3*u,by omega⟩
  have prododd := odd.mul hv
  have h := pair ((6*u+1)*v) prododd.pos (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hpv,Nat.add_one_sub_one,he])
  rcases h with eq | eq
  · exact miss (eq ▸ dvd_mul_right (6*u+1) v)
  · exact prododd.not_two_dvd_nat (eq ▸ dvd_mul_right 2 w)

/-- When 13 is missing, every odd preimage at the doubled value contains
13 if that odd preimage is unique. -/
private lemma thirteen_in_upper {w x : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (miss : ¬ 13 ∣ w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) : 13 ∣ x := by
  obtain ⟨v,hv,hvw,he⟩ := coefficient (u := 1) hw h9 h27 (by simp) (by decide)
  have hn : ¬ 13 ∣ v := fun h => miss (h.trans hvw)
  have e := only (13*v) ((by decide : Odd 13).mul hv) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 13) hn,he]
    omega)
  exact e ▸ dvd_mul_right 13 v

private lemma upper_square {w x u : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x)
    (miss : ¬ 13 ∣ w) (hit : 13 ∣ x)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) (away : 12*u+1 ≠ 13)
    (hp : (12*u+1).Prime) : (12*u+1)^2 ∣ w := by
  apply present_square hw h9 pair (Or.inr rfl) hu cop hp
  by_contra hn
  obtain ⟨v,hv,hvw,he⟩ := coefficient hw h9 h27 hu cop
  have hqv : ¬ 12*u+1 ∣ v := fun h => hn (h.trans hvw)
  have odd : Odd (12*u+1) := ⟨6*u,by omega⟩
  have e := only ((12*u+1)*v) (odd.mul hv) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hqv,Nat.add_one_sub_one,he]
    ring)
  have h13 : (13 : ℕ).Prime := by decide
  have hnq : ¬ 13 ∣ 12*u+1 := fun h => away ((Nat.prime_dvd_prime_iff_eq h13 hp).mp h).symm
  exact (h13.not_dvd_mul hnq (fun h => miss (h.trans hvw))) (e ▸ hit)

private lemma record_square {a m f p : ℕ} (h : m^2 ∣ a ∧ (m^2).totient = f)
    (hp : p.Prime) (hc : m.Coprime p) (hs : p^2 ∣ a) :
    (m*p)^2 ∣ a ∧ ((m*p)^2).totient = f*(p*(p-1)) := by
  have hc2 := (hc.pow_left 2).pow_right 2
  rw [mul_pow, Nat.totient_mul hc2, Nat.totient_prime_pow_succ hp 1, pow_one, h.2]
  exact ⟨hc2.mul_dvd_of_dvd_of_dvd h.1 hs, rfl⟩

private lemma cert_124027567 : Nat.Prime 124027567 := by
  apply lucas_primality _ (10 : ZMod 124027567) (by reduce_mod_char)
  intro r hr h
  rw [show 124027567-1 = 2*(3*(13*(43*(36979)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 36979)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_141569107 : Nat.Prime 141569107 := by
  apply lucas_primality _ (3 : ZMod 141569107) (by reduce_mod_char)
  intro r hr h
  rw [show 141569107-1 = 2*(3*(7*(79*(42667)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 79),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 42667)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_141588763 : Nat.Prime 141588763 := by
  apply lucas_primality _ (2 : ZMod 141588763) (by reduce_mod_char)
  intro r hr h
  rw [show 141588763-1 = 2*(3*(7*(547*(6163)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 547),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6163)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_262218037 : Nat.Prime 262218037 := by
  apply lucas_primality _ (2 : ZMod 262218037) (by reduce_mod_char)
  intro r hr h
  rw [show 262218037-1 = 2*(2*(3*(21851503))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_11275375549 : Nat.Prime 11275375549 := by
  apply lucas_primality _ (6 : ZMod 11275375549) (by reduce_mod_char)
  intro r hr h
  rw [show 11275375549-1 = 2*(2*(3*(43*(21851503)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_13158242509 : Nat.Prime 13158242509 := by
  apply lucas_primality _ (10 : ZMod 13158242509) (by reduce_mod_char)
  intro r hr h
  rw [show 13158242509-1 = 2*(2*(3*(3613*(303493)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 303493)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_2909046891643 : Nat.Prime 2909046891643 := by
  apply lucas_primality _ (7 : ZMod 2909046891643) (by reduce_mod_char)
  intro r hr h
  rw [show 2909046891643-1 = 2*(3*(43*(11275375549))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr cert_11275375549] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_17454281349859 : Nat.Prime 17454281349859 := by
  apply lucas_primality _ (10 : ZMod 17454281349859) (by reduce_mod_char)
  intro r hr h
  rw [show 17454281349859-1 = 2*(3*(2909046891643)) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr cert_2909046891643] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_20368965927463 : Nat.Prime 20368965927463 := by
  apply lucas_primality _ (3 : ZMod 20368965927463) (by reduce_mod_char)
  intro r hr h
  rw [show 20368965927463-1 = 2*(3*(43*(3613*(21851503)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 21851503)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_23763792494527 : Nat.Prime 23763792494527 := by
  apply lucas_primality _ (10 : ZMod 23763792494527) (by reduce_mod_char)
  intro r hr h
  rw [show 23763792494527-1 = 2*(3*(7*(43*(3613*(3641917))))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3641917)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma finish {w m f : ℕ} (hw : Odd w) (h9 : 9 ∣ w)
    (h : m^2 ∣ w ∧ (m^2).totient = f) (cop : Nat.Coprime 9 (m^2))
    (numbers : 2^20*3^14 ∣ 6*f ∧ 5*10^202 < 6*f) :
    2^20*3^14 ∣ w.totient ∧ 5*10^202 < w.totient := by
  have hdiv := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd h9 h.1)
  rw [Nat.totient_mul cop,show Nat.totient 9 = 6 by decide,h.2] at hdiv
  exact ⟨numbers.1.trans hdiv,lt_of_lt_of_le numbers.2
    (Nat.le_of_dvd (Nat.totient_pos.mpr hw.pos) hdiv)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
/-- At exact order two at the prime 3, a unique odd member at the upper
value forces the lower totient past the bound and forces the stated divisor. -/
theorem exact_nine_bound {w x : ℕ} (hw : Odd w) (h9 : 9 ∣ w) (h27 : ¬ 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) :
    2^20*3^14 ∣ w.totient ∧ 5*10^202 < w.totient := by
  have lower {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (u : ℕ)
      (valid : u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (6*u+1))
      (hp : (6*u+1).Prime) :=
    record_square h hp valid.2.2 (lower_square hw h9 h27 pair
      ((pow_dvd_pow_of_dvd valid.1 2).trans h.1) valid.2.1 hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  have seven := lower seed 1 (by decide) (by decide)
  by_cases h13 : 13 ∣ w
  · have sq := present_square (c := 12) (u := 1) hw h9 pair (Or.inr rfl)
      (by simp) (by decide) (by decide) h13
    have row2 := record_square seven (by decide : Nat.Prime 13) (by decide) sq
    have row3 := lower row2 7 (by decide) (by norm_num : Nat.Prime 43)
    have row4 := lower row3 13 (by decide) (by norm_num : Nat.Prime 79)
    have row5 := lower row4 91 (by decide) (by norm_num : Nat.Prime 547)
    have row6 := lower row5 553 (by decide) (by norm_num : Nat.Prime 3319)
    have row7 := lower row6 1027 (by decide) (by norm_num : Nat.Prime 6163)
    have row8 := lower row7 6163 (by decide) (by norm_num : Nat.Prime 36979)
    have row9 := lower row8 7111 (by decide) (by norm_num : Nat.Prime 42667)
    have row10 := lower row9 43141 (by decide) (by norm_num : Nat.Prime 258847)
    have row11 := lower row10 258853 (by decide) (by norm_num : Nat.Prime 1553119)
    have row12 := lower row11 262201 (by decide) (by norm_num : Nat.Prime 1573207)
    have row13 := lower row12 305773 (by decide) (by norm_num : Nat.Prime 1834639)
    have row14 := lower row13 309127 (by decide) (by norm_num : Nat.Prime 1854763)
    have row15 := lower row14 1855321 (by decide) (by norm_num : Nat.Prime 11131927)
    have row16 := lower row15 3370693 (by decide) (by norm_num : Nat.Prime 20224159)
    have row17 := lower row16 3408613 (by decide) (by norm_num : Nat.Prime 20451679)
    have row18 := lower row17 20671261 (by decide) cert_124027567
    have row19 := lower row18 23594851 (by decide) cert_141569107
    have row20 := lower row19 23598127 (by decide) cert_141588763
    exact finish hw h9 row20 (by decide) (by decide)
  · have hit := thirteen_in_upper hw h9 h27 h13 only
    have upper {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (u : ℕ)
        (valid : u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (12*u+1) ∧ 12*u+1 ≠ 13)
        (hp : (12*u+1).Prime) :=
      record_square h hp valid.2.2.1 (upper_square hw h9 h27 pair only h13 hit
        ((pow_dvd_pow_of_dvd valid.1 2).trans h.1) valid.2.1 valid.2.2.2 hp)
    have row2 := lower seven 7 (by decide) (by norm_num : Nat.Prime 43)
    have row3 := upper row2 301 (by decide) (by norm_num : Nat.Prime 3613)
    have row4 := upper row3 25291 (by decide) (by norm_num : Nat.Prime 303493)
    have row5 := upper row4 303493 (by decide) (by norm_num : Nat.Prime 3641917)
    have row6 := lower row5 3641917 (by decide) (by norm_num : Nat.Prime 21851503)
    have row7 := upper row6 21851503 (by decide) cert_262218037
    have row8 := upper row7 939614629 (by decide) cert_11275375549
    have row9 := upper row8 1096520209 (by decide) cert_13158242509
    have row10 := lower row9 484841148607 (by decide) cert_2909046891643
    have row11 := lower row10 2909046891643 (by decide) cert_17454281349859
    have row12 := lower row11 3394827654577 (by decide) cert_20368965927463
    have row13 := lower row12 3960632082421 (by decide) cert_23763792494527
    exact finish hw h9 row13 (by decide) (by decide)

private lemma mixed_data {k x y : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hx : Odd x)
    (shape : s = {x,2*x,y}) (res : y % 8 = 4) (mean : 3 ∣ ∑ z ∈ s, z) :
    ∃ w : ℕ, Odd w ∧ 9 ∣ w ∧ y = 4*w ∧ k = 2*w.totient ∧
      (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w) ∧
      (∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) := by
  have hx2 := Nat.odd_iff.mp hx
  have hm := (hs y).mp (by simp [shape])
  obtain ⟨hy,hyk⟩ := hm
  have h4 : 4 ∣ y := by omega
  have nx : x ≠ 2*x := by omega
  have ny : x ≠ y := by omega
  have nd : 2*x ≠ y := by omega
  have sum : ∑ z ∈ s, z = x + (2*x + y) := by simp [shape,nx,ny,nd]
  rw [sum] at mean
  have members (z : ℕ) (hz : 0 < z) (he : z.totient = y.totient) : z = x ∨ z = 2*x ∨ z = y := by
    simpa only [shape,Finset.mem_insert,Finset.mem_singleton] using (hs z).mpr ⟨hz,he.trans hyk⟩
  have iso (z : ℕ) (hz : 0 < z) (hz4 : 4 ∣ z) (he : z.totient = y.totient) : z = y := by
    have := members z hz he
    omega
  have form := OMA.R_oeis_a389860_R1.totient_isolation_divisibility y hy h4 (by omega) iso
  obtain ⟨w,rfl⟩ := h4
  have hw : Odd w := Nat.odd_iff.mpr (by omega)
  have h9 : 9 ∣ w := by omega
  have phi (v : ℕ) (hv : Odd v) : (4*v).totient = 2*v.totient := by
    rw [Nat.totient_mul (hv.coprime_two_left.pow_left 2),show Nat.totient 4 = 2 by decide]
  have pair (z : ℕ) (hz : 0 < z) (he : z.totient = w.totient) : z = w ∨ z = 2*w := by
    by_cases h2 : 2 ∣ z
    · have h := iso (2*z) (by omega) (Nat.mul_dvd_mul_left 2 h2) (by
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2,phi w hw,he])
      exact Or.inr (by omega)
    · have ho : Odd z := Nat.odd_iff.mpr (by omega)
      have h := iso (4*z) (by omega) (dvd_mul_right 4 z) (by rw [phi z ho,phi w hw,he])
      exact Or.inl (by omega)
  have only (z : ℕ) (hz : Odd z) (he : z.totient = 2*w.totient) : z = x := by
    have mem := members z hz.pos (he.trans (phi w hw).symm)
    have := Nat.odd_iff.mp hz
    omega
  exact ⟨w,hw,h9,rfl,hyk.symm.trans (phi w hw),pair,only⟩

/-- An integral-mean fibre {x,2x,y} with x odd and y four modulo eight
must satisfy the upper bounds whenever 27 does not divide y. -/
theorem mixed_three_bound {k x y : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hx : Odd x)
    (shape : s = {x,2*x,y}) (res : y % 8 = 4) (low : ¬ 27 ∣ y)
    (mean : 3 ∣ ∑ z ∈ s, z) : 2^21*3^14 ∣ k ∧ 10^203 < k := by
  obtain ⟨w,hw,h9,hy,rfl,pair,only⟩ := mixed_data s hs hx shape res mean
  have h27 : ¬ 27 ∣ w := fun h => low (hy ▸ dvd_mul_of_dvd_right h 4)
  obtain ⟨hd,hl⟩ := exact_nine_bound hw h9 h27 pair only
  exact ⟨Nat.mul_dvd_mul_left 2 hd,Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 2)⟩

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

private lemma scale_three {t : ℕ} (h : 3 ∣ t) (a : ℕ) :
    (3^a*t).totient = 3^a*t.totient := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',mul_assoc,Nat.totient_mul_of_prime_of_dvd Nat.prime_three
      (dvd_mul_of_dvd_right h _),ih,mul_assoc]

/-- Remove a power of three while retaining a factor of three. -/
private lemma retained {w u : ℕ} (hw : Odd w) (a : ℕ) (h3 : 3^(a+1) ∣ w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) :
    (2*3^a)*u ∣ 4*w ∧ ∃ v : ℕ, Odd v ∧ v ∣ w ∧ 2*w.totient = ((2*3^a)*u)*v.totient := by
  obtain ⟨t,ht⟩ := ((cop.pow_left (a+1)).pow_right 2).mul_dvd_of_dvd_of_dvd h3 hu
  have eq : w = (3^a*u)*(3*u*t) := ht.trans (by rw [pow_succ,pow_two]; ring)
  have hpos := hw.pos
  have hu0 : 0 < u := by
    by_contra bad
    have hz : u = 0 := by omega
    simp only [hz,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  refine ⟨⟨2*(3*u*t),by rw [eq]; ring⟩,3*u*t,(Nat.odd_mul.mp (eq ▸ hw)).2,
    ⟨3^a*u,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  have dv : 3 ∣ u*(3*u*t) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right 3 u) t) u
  have du : u ∣ 3*u*t := dvd_mul_of_dvd_left (dvd_mul_left u 3) t
  rw [eq,mul_assoc,scale_three dv a,scale hu0 du]
  ring

/-- Remove the full power of three, whose totient contributes 2*3^a. -/
private lemma exhausted {w u : ℕ} (hw : Odd w) (a : ℕ) (h3 : 3^(a+1) ∣ w) (absent : ¬ 3^(a+2) ∣ w)
    (hu : u^2 ∣ w) (cop : Nat.Coprime 3 u) :
    (4*3^a)*u ∣ 4*w ∧ ∃ v : ℕ, Odd v ∧ v ∣ w ∧ 2*w.totient = ((4*3^a)*u)*v.totient := by
  obtain ⟨t,ht⟩ := ((cop.pow_left (a+1)).pow_right 2).mul_dvd_of_dvd_of_dvd h3 hu
  have eq : w = 3^(a+1)*(u*(u*t)) := ht.trans (by ring)
  have e : w = (3^(a+1)*u)*(u*t) := eq.trans (by ring)
  have pos := hw.pos
  have hu0 : 0 < u := by
    by_contra bad
    have hz : u = 0 := by omega
    simp only [hz,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  have hn : ¬ 3 ∣ u*(u*t) := by
    intro h
    apply absent
    rw [eq,show a+2 = (a+1)+1 by omega,pow_succ (3 : ℕ) (a+1)]
    exact Nat.mul_dvd_mul_left (3^(a+1)) h
  refine ⟨⟨3*(u*t),by rw [e,pow_succ]; ring⟩,u*t,(Nat.odd_mul.mp (e ▸ hw)).2,
    ⟨3^(a+1)*u,e.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.totient_mul ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).pow_left (a+1)),
    Nat.totient_prime_pow_succ Nat.prime_three a,scale hu0 (dvd_mul_right u t)]
  ring

private lemma foreign_square {w x e c u : ℕ} (hw : Odd w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x)
    (choose : ∀ p v : ℕ, p.Prime → p ≠ e → v ∣ w → p*v = x → p ∣ w)
    (even : 2 ∣ c) (away : c*u+1 ≠ e) (hp : (c*u+1).Prime)
    (data : c*u ∣ 4*w ∧ ∃ v : ℕ, Odd v ∧ v ∣ w ∧ 2*w.totient = (c*u)*v.totient) :
    (c*u+1)^2 ∣ w := by
  have h2 := dvd_mul_of_dvd_left even u
  have odd : Odd (c*u+1) := Nat.odd_iff.mpr (by omega)
  have hd := hp.two_le
  have hpos : 0 < c*u := by omega
  apply supported_square hw pair hpos h2 data.1 hp
  by_contra miss
  obtain ⟨v,hv,hvw,he⟩ := data.2
  have hnot : ¬ c*u+1 ∣ v := fun h => miss (h.trans hvw)
  have eq := only ((c*u+1)*v) (odd.mul hv) (by
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hnot,Nat.add_one_sub_one,he])
  exact miss (choose _ v hp away hvw eq)

private lemma finish_high {w m f : ℕ} (hw : Odd w) (h27 : 27 ∣ w)
    (h : m^2 ∣ w ∧ (m^2).totient = f) (cop : Nat.Coprime 27 (m^2))
    (numbers : 2^19*3^30 ∣ 18*f ∧ 5*10^202 < 18*f) :
    2^19*3^30 ∣ w.totient ∧ 5*10^202 < w.totient := by
  have hdiv := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd h27 h.1)
  rw [Nat.totient_mul cop,show Nat.totient 27 = 18 by decide,h.2] at hdiv
  exact ⟨numbers.1.trans hdiv,lt_of_lt_of_le numbers.2
    (Nat.le_of_dvd (Nat.totient_pos.mpr hw.pos) hdiv)⟩

private lemma cert_114403903 : Nat.Prime 114403903 := by
  apply lucas_primality _ (3 : ZMod 114403903) (by reduce_mod_char)
  intro r hr h
  rw [show 114403903-1 = 2*(3*(19*(1003543))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1003543)] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_153064123 : Nat.Prime 153064123 := by
  apply lucas_primality _ (2 : ZMod 153064123) (by reduce_mod_char)
  intro r hr h
  rw [show 153064123-1 = 2*(3*(109*(234043))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 234043)] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_154968019 : Nat.Prime 154968019 := by
  apply lucas_primality _ (2 : ZMod 154968019) (by reduce_mod_char)
  intro r hr h
  rw [show 154968019-1 = 2*(3*(25828003)) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 25828003)] at h
  rcases h with rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_217513207 : Nat.Prime 217513207 := by
  apply lucas_primality _ (5 : ZMod 217513207) (by reduce_mod_char)
  intro r hr h
  rw [show 217513207-1 = 2*(3*(3*(109*(110863)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 110863)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_227489203 : Nat.Prime 227489203 := by
  apply lucas_primality _ (2 : ZMod 227489203) (by reduce_mod_char)
  intro r hr h
  rw [show 227489203-1 = 2*(3*(3*(3*(4212763)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 4212763)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_227491219 : Nat.Prime 227491219 := by
  apply lucas_primality _ (3 : ZMod 227491219) (by reduce_mod_char)
  intro r hr h
  rw [show 227491219-1 = 2*(3*(3*(19*(665179)))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 665179)] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private lemma cert_464869807 : Nat.Prime 464869807 := by
  apply lucas_primality _ (3 : ZMod 464869807) (by reduce_mod_char)
  intro r hr h
  rw [show 464869807-1 = 2*(3*(163*(475327))) by decide] at h
  simp only [hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163),
    Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 475327)] at h
  rcases h with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem lists_three {w e : ℕ} (hw : Odd w) (h27 : 27 ∣ w)
    (force : ∀ c u : ℕ, (c = 6 ∨ c = 18 ∨ c = 36) → u^2 ∣ w → Nat.Coprime 3 u →
      c*u+1 ≠ e → (c*u+1).Prime → (c*u+1)^2 ∣ w) :
    2^19*3^30 ∣ w.totient ∧ 5*10^202 < w.totient := by
  let first : Finset ℕ := {19, 37, 223, 4219, 25309, 25423, 152533, 152539, 480967, 915199, 936619, 1442899, 2885803, 5619709, 8655679, 16935067, 17314819, 17389447, 52168339}
  have add {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (c u : ℕ)
      (valid : (c = 6 ∨ c = 18 ∨ c = 36) ∧ u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (c*u+1))
      (away : c*u+1 ≠ e) (hp : (c*u+1).Prime) :=
    record_square h hp valid.2.2.2 (force c u valid.1
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1 away hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  by_cases hit : e ∈ first
  · have away {p : ℕ} (off : p ∉ first) : p ≠ e := fun eq => off (eq ▸ hit)
    have row1 := add seed 6 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 7)
    have row2 := add row1 6 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 43)
    have row3 := add row2 18 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 127)
    have row4 := add row3 36 43 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1549)
    have row5 := add row4 18 127 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2287)
    have row6 := add row5 18 301 (by decide) (away (by decide)) (by norm_num : Nat.Prime 5419)
    have row7 := add row6 36 301 (by decide) (away (by decide)) (by norm_num : Nat.Prime 10837)
    have row8 := add row7 6 2287 (by decide) (away (by decide)) (by norm_num : Nat.Prime 13723)
    have row9 := add row8 18 1549 (by decide) (away (by decide)) (by norm_num : Nat.Prime 27883)
    have row10 := add row9 6 13723 (by decide) (away (by decide)) (by norm_num : Nat.Prime 82339)
    have row11 := add row10 18 5461 (by decide) (away (by decide)) (by norm_num : Nat.Prime 98299)
    have row12 := add row11 36 5461 (by decide) (away (by decide)) (by norm_num : Nat.Prime 196597)
    have row13 := add row12 6 66607 (by decide) (away (by decide)) (by norm_num : Nat.Prime 399643)
    have row14 := add row13 36 13723 (by decide) (away (by decide)) (by norm_num : Nat.Prime 494029)
    have row15 := add row14 18 38227 (by decide) (away (by decide)) (by norm_num : Nat.Prime 688087)
    have row16 := add row15 6 196597 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1179583)
    have row17 := add row16 18 66607 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1198927)
    have row18 := add row17 36 38227 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1376173)
    have row19 := add row18 36 66607 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2397853)
    have row20 := add row19 18 196597 (by decide) (away (by decide)) (by norm_num : Nat.Prime 3538747)
    have row21 := add row20 6 688387 (by decide) (away (by decide)) (by norm_num : Nat.Prime 4130323)
    have row22 := add row21 36 195181 (by decide) (away (by decide)) (by norm_num : Nat.Prime 7026517)
    exact finish_high hw h27 row22 (by decide) (by decide)
  · have away {p : ℕ} (on : p ∈ first) : p ≠ e := fun eq => hit (eq ▸ on)
    have row1 := add seed 18 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 19)
    have row2 := add row1 36 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 37)
    have row3 := add row2 6 37 (by decide) (away (by decide)) (by norm_num : Nat.Prime 223)
    have row4 := add row3 6 703 (by decide) (away (by decide)) (by norm_num : Nat.Prime 4219)
    have row5 := add row4 36 703 (by decide) (away (by decide)) (by norm_num : Nat.Prime 25309)
    have row6 := add row5 6 4237 (by decide) (away (by decide)) (by norm_num : Nat.Prime 25423)
    have row7 := add row6 36 4237 (by decide) (away (by decide)) (by norm_num : Nat.Prime 152533)
    have row8 := add row7 6 25423 (by decide) (away (by decide)) (by norm_num : Nat.Prime 152539)
    have row9 := add row8 6 80161 (by decide) (away (by decide)) (by norm_num : Nat.Prime 480967)
    have row10 := add row9 6 152533 (by decide) (away (by decide)) (by norm_num : Nat.Prime 915199)
    have row11 := add row10 6 156103 (by decide) (away (by decide)) (by norm_num : Nat.Prime 936619)
    have row12 := add row11 18 80161 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1442899)
    have row13 := add row12 6 480967 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2885803)
    have row14 := add row13 36 156103 (by decide) (away (by decide)) (by norm_num : Nat.Prime 5619709)
    have row15 := add row14 18 480871 (by decide) (away (by decide)) (by norm_num : Nat.Prime 8655679)
    have row16 := add row15 18 940837 (by decide) (away (by decide)) (by norm_num : Nat.Prime 16935067)
    have row17 := add row16 6 2885803 (by decide) (away (by decide)) (by norm_num : Nat.Prime 17314819)
    have row18 := add row17 6 2898241 (by decide) (away (by decide)) (by norm_num : Nat.Prime 17389447)
    have row19 := add row18 18 2898241 (by decide) (away (by decide)) (by norm_num : Nat.Prime 52168339)
    exact finish_high hw h27 row19 (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem lists_four {w e : ℕ} (hw : Odd w) (h27 : 27 ∣ w)
    (force : ∀ c u : ℕ, (c = 6 ∨ c = 18 ∨ c = 54 ∨ c = 108) → u^2 ∣ w → Nat.Coprime 3 u →
      c*u+1 ≠ e → (c*u+1).Prime → (c*u+1)^2 ∣ w) :
    2^19*3^30 ∣ w.totient ∧ 5*10^202 < w.totient := by
  let first : Finset ℕ := {19, 109, 2053, 110863, 234043, 665179, 702127, 4212763, 12083959, 12638383, 25276579, 25510579, 75830299, 153064123, 217513207, 227489203, 227491219}
  have add {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (c u : ℕ)
      (valid : (c = 6 ∨ c = 18 ∨ c = 54 ∨ c = 108) ∧ u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (c*u+1))
      (away : c*u+1 ≠ e) (hp : (c*u+1).Prime) :=
    record_square h hp valid.2.2.2 (force c u valid.1
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1 away hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  by_cases hit : e ∈ first
  · have away {p : ℕ} (off : p ∉ first) : p ≠ e := fun eq => off (eq ▸ hit)
    have row1 := add seed 6 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 7)
    have row2 := add row1 6 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 43)
    have row3 := add row2 18 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 127)
    have row4 := add row3 54 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 379)
    have row5 := add row4 108 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 757)
    have row6 := add row5 18 127 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2287)
    have row7 := add row6 18 301 (by decide) (away (by decide)) (by norm_num : Nat.Prime 5419)
    have row8 := add row7 18 379 (by decide) (away (by decide)) (by norm_num : Nat.Prime 6823)
    have row9 := add row8 18 757 (by decide) (away (by decide)) (by norm_num : Nat.Prime 13627)
    have row10 := add row9 6 2287 (by decide) (away (by decide)) (by norm_num : Nat.Prime 13723)
    have row11 := add row10 6 2653 (by decide) (away (by decide)) (by norm_num : Nat.Prime 15919)
    have row12 := add row11 54 757 (by decide) (away (by decide)) (by norm_num : Nat.Prime 40879)
    have row13 := add row12 108 379 (by decide) (away (by decide)) (by norm_num : Nat.Prime 40933)
    have row14 := add row13 6 6823 (by decide) (away (by decide)) (by norm_num : Nat.Prime 40939)
    have row15 := add row14 6 13723 (by decide) (away (by decide)) (by norm_num : Nat.Prime 82339)
    have row16 := add row15 18 5299 (by decide) (away (by decide)) (by norm_num : Nat.Prime 95383)
    have row17 := add row16 108 889 (by decide) (away (by decide)) (by norm_num : Nat.Prime 96013)
    have row18 := add row17 18 5461 (by decide) (away (by decide)) (by norm_num : Nat.Prime 98299)
    have row19 := add row18 54 2287 (by decide) (away (by decide)) (by norm_num : Nat.Prime 123499)
    have row20 := add row19 54 2653 (by decide) (away (by decide)) (by norm_num : Nat.Prime 143263)
    have row21 := add row20 18 15919 (by decide) (away (by decide)) (by norm_num : Nat.Prime 286543)
    have row22 := add row21 54 5419 (by decide) (away (by decide)) (by norm_num : Nat.Prime 292627)
    have row23 := add row22 54 6823 (by decide) (away (by decide)) (by norm_num : Nat.Prime 368443)
    have row24 := add row23 18 32551 (by decide) (away (by decide)) (by norm_num : Nat.Prime 585919)
    have row25 := add row24 6 111433 (by decide) (away (by decide)) (by norm_num : Nat.Prime 668599)
    exact finish_high hw h27 row25 (by decide) (by decide)
  · have away {p : ℕ} (on : p ∈ first) : p ≠ e := fun eq => hit (eq ▸ on)
    have row1 := add seed 18 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 19)
    have row2 := add row1 108 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 109)
    have row3 := add row2 108 19 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2053)
    have row4 := add row3 54 2053 (by decide) (away (by decide)) (by norm_num : Nat.Prime 110863)
    have row5 := add row4 6 39007 (by decide) (away (by decide)) (by norm_num : Nat.Prime 234043)
    have row6 := add row5 6 110863 (by decide) (away (by decide)) (by norm_num : Nat.Prime 665179)
    have row7 := add row6 18 39007 (by decide) (away (by decide)) (by norm_num : Nat.Prime 702127)
    have row8 := add row7 6 702127 (by decide) (away (by decide)) (by norm_num : Nat.Prime 4212763)
    have row9 := add row8 54 223777 (by decide) (away (by decide)) (by norm_num : Nat.Prime 12083959)
    have row10 := add row9 6 2106397 (by decide) (away (by decide)) (by norm_num : Nat.Prime 12638383)
    have row11 := add row10 6 4212763 (by decide) (away (by decide)) (by norm_num : Nat.Prime 25276579)
    have row12 := add row11 6 4251763 (by decide) (away (by decide)) (by norm_num : Nat.Prime 25510579)
    have row13 := add row12 6 12638383 (by decide) (away (by decide)) (by norm_num : Nat.Prime 75830299)
    have row14 := add row13 6 25510687 (by decide) (away (by decide)) cert_153064123
    have row15 := add row14 18 12084067 (by decide) (away (by decide)) cert_217513207
    have row16 := add row15 54 4212763 (by decide) (away (by decide)) cert_227489203
    have row17 := add row16 18 12638401 (by decide) (away (by decide)) cert_227491219
    exact finish_high hw h27 row17 (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem lists_five {w e : ℕ} (hw : Odd w) (h27 : 27 ∣ w)
    (force : ∀ c u : ℕ, (c = 6 ∨ c = 18 ∨ c = 54 ∨ c = 162) → u^2 ∣ w → Nat.Coprime 3 u →
      c*u+1 ≠ e → (c*u+1).Prime → (c*u+1)^2 ∣ w) :
    2^19*3^30 ∣ w.totient ∧ 5*10^202 < w.totient := by
  let first : Finset ℕ := {19, 163, 3079, 8803, 18583, 26407, 158443, 475327, 1003543, 3011263, 8555887, 18062503, 25828003, 57213979, 77484007, 114403903, 154968019, 464869807}
  have add {m f : ℕ} (h : m^2 ∣ w ∧ (m^2).totient = f) (c u : ℕ)
      (valid : (c = 6 ∨ c = 18 ∨ c = 54 ∨ c = 162) ∧ u ∣ m ∧ Nat.Coprime 3 u ∧ m.Coprime (c*u+1))
      (away : c*u+1 ≠ e) (hp : (c*u+1).Prime) :=
    record_square h hp valid.2.2.2 (force c u valid.1
      ((pow_dvd_pow_of_dvd valid.2.1 2).trans h.1) valid.2.2.1 away hp)
  have seed : 1^2 ∣ w ∧ (1^2 : ℕ).totient = 1 := by simp
  by_cases hit : e ∈ first
  · have away {p : ℕ} (off : p ∉ first) : p ≠ e := fun eq => off (eq ▸ hit)
    have row1 := add seed 6 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 7)
    have row2 := add row1 6 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 43)
    have row3 := add row2 18 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 127)
    have row4 := add row3 54 7 (by decide) (away (by decide)) (by norm_num : Nat.Prime 379)
    have row5 := add row4 18 127 (by decide) (away (by decide)) (by norm_num : Nat.Prime 2287)
    have row6 := add row5 18 301 (by decide) (away (by decide)) (by norm_num : Nat.Prime 5419)
    have row7 := add row6 18 379 (by decide) (away (by decide)) (by norm_num : Nat.Prime 6823)
    have row8 := add row7 162 43 (by decide) (away (by decide)) (by norm_num : Nat.Prime 6967)
    have row9 := add row8 6 2287 (by decide) (away (by decide)) (by norm_num : Nat.Prime 13723)
    have row10 := add row9 6 2653 (by decide) (away (by decide)) (by norm_num : Nat.Prime 15919)
    have row11 := add row10 6 6823 (by decide) (away (by decide)) (by norm_num : Nat.Prime 40939)
    have row12 := add row11 6 13723 (by decide) (away (by decide)) (by norm_num : Nat.Prime 82339)
    have row13 := add row12 18 5461 (by decide) (away (by decide)) (by norm_num : Nat.Prime 98299)
    have row14 := add row13 54 2287 (by decide) (away (by decide)) (by norm_num : Nat.Prime 123499)
    have row15 := add row14 18 6967 (by decide) (away (by decide)) (by norm_num : Nat.Prime 125407)
    have row16 := add row15 54 2653 (by decide) (away (by decide)) (by norm_num : Nat.Prime 143263)
    have row17 := add row16 18 15919 (by decide) (away (by decide)) (by norm_num : Nat.Prime 286543)
    have row18 := add row17 54 5419 (by decide) (away (by decide)) (by norm_num : Nat.Prime 292627)
    have row19 := add row18 54 6823 (by decide) (away (by decide)) (by norm_num : Nat.Prime 368443)
    have row20 := add row19 6 111433 (by decide) (away (by decide)) (by norm_num : Nat.Prime 668599)
    have row21 := add row20 18 38227 (by decide) (away (by decide)) (by norm_num : Nat.Prime 688087)
    have row22 := add row21 18 40939 (by decide) (away (by decide)) (by norm_num : Nat.Prime 736903)
    have row23 := add row22 54 13723 (by decide) (away (by decide)) (by norm_num : Nat.Prime 741043)
    have row24 := add row23 18 48769 (by decide) (away (by decide)) (by norm_num : Nat.Prime 877843)
    exact finish_high hw h27 row24 (by decide) (by decide)
  · have away {p : ℕ} (on : p ∈ first) : p ≠ e := fun eq => hit (eq ▸ on)
    have row1 := add seed 18 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 19)
    have row2 := add row1 162 1 (by decide) (away (by decide)) (by norm_num : Nat.Prime 163)
    have row3 := add row2 162 19 (by decide) (away (by decide)) (by norm_num : Nat.Prime 3079)
    have row4 := add row3 54 163 (by decide) (away (by decide)) (by norm_num : Nat.Prime 8803)
    have row5 := add row4 6 3097 (by decide) (away (by decide)) (by norm_num : Nat.Prime 18583)
    have row6 := add row5 162 163 (by decide) (away (by decide)) (by norm_num : Nat.Prime 26407)
    have row7 := add row6 6 26407 (by decide) (away (by decide)) (by norm_num : Nat.Prime 158443)
    have row8 := add row7 18 26407 (by decide) (away (by decide)) (by norm_num : Nat.Prime 475327)
    have row9 := add row8 6 167257 (by decide) (away (by decide)) (by norm_num : Nat.Prime 1003543)
    have row10 := add row9 6 501877 (by decide) (away (by decide)) (by norm_num : Nat.Prime 3011263)
    have row11 := add row10 18 475327 (by decide) (away (by decide)) (by norm_num : Nat.Prime 8555887)
    have row12 := add row11 6 3010417 (by decide) (away (by decide)) (by norm_num : Nat.Prime 18062503)
    have row13 := add row12 18 1434889 (by decide) (away (by decide)) (by norm_num : Nat.Prime 25828003)
    have row14 := add row13 6 9535663 (by decide) (away (by decide)) (by norm_num : Nat.Prime 57213979)
    have row15 := add row14 54 1434889 (by decide) (away (by decide)) (by norm_num : Nat.Prime 77484007)
    have row16 := add row15 6 19067317 (by decide) (away (by decide)) cert_114403903
    have row17 := add row16 6 25828003 (by decide) (away (by decide)) cert_154968019
    have row18 := add row17 6 77478301 (by decide) (away (by decide)) cert_464869807
    exact finish_high hw h27 row18 (by decide) (by decide)

/-- At least three factors of three in w give two disjoint lists in each
of the cases of exact order three, exact order four, or order at least five.
The exceptional prime can obstruct at most one list. -/
theorem higher_three_bound {w x : ℕ} (hw : Odd w) (h27 : 27 ∣ w)
    (pair : ∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w)
    (only : ∀ z : ℕ, Odd z → z.totient = 2*w.totient → z = x) :
    2^19*3^30 ∣ w.totient ∧ 5*10^202 < w.totient := by
  obtain ⟨e,choice⟩ := foreign_choice w x
  have h9 := (by decide : 9 ∣ 27).trans h27
  by_cases h81 : 81 ∣ w
  · by_cases h243 : 243 ∣ w
    · apply lists_five (e := e) hw h27
      intro c u hc hu cop away hp
      apply foreign_square hw pair only choice (by omega : 2 ∣ c) away hp
      rcases hc with rfl | rfl | rfl | rfl
      · exact retained hw 1 h9 hu cop
      · exact retained hw 2 h27 hu cop
      · exact retained hw 3 h81 hu cop
      · exact retained hw 4 h243 hu cop
    · apply lists_four (e := e) hw h27
      intro c u hc hu cop away hp
      apply foreign_square hw pair only choice (by omega : 2 ∣ c) away hp
      rcases hc with rfl | rfl | rfl | rfl
      · exact retained hw 1 h9 hu cop
      · exact retained hw 2 h27 hu cop
      · exact retained hw 3 h81 hu cop
      · exact exhausted hw 3 h81 h243 hu cop
  · apply lists_three (e := e) hw h27
    intro c u hc hu cop away hp
    apply foreign_square hw pair only choice (by omega : 2 ∣ c) away hp
    rcases hc with rfl | rfl | rfl
    · exact retained hw 1 h9 hu cop
    · exact retained hw 2 h27 hu cop
    · exact exhausted hw 2 h27 h81 hu cop

/-- For an integral-mean mixed triple whose third member is four modulo
eight, both lower bounds hold at every possible exponent of three. -/
theorem all_mixed_four_mod_eight {k x y : ℕ} (s : Finset ℕ)
    (hs : ∀ z : ℕ, z ∈ s ↔ 0 < z ∧ z.totient = k) (hx : Odd x)
    (shape : s = {x,2*x,y}) (res : y % 8 = 4) (mean : 3 ∣ ∑ z ∈ s, z) :
    2^20*3^14 ∣ k ∧ 10^203 < k := by
  obtain ⟨w,hw,h9,_,rfl,pair,only⟩ := mixed_data s hs hx shape res mean
  suffices h : 2^19*3^14 ∣ w.totient ∧ 5*10^202 < w.totient from
    ⟨Nat.mul_dvd_mul_left 2 h.1,Nat.mul_lt_mul_of_pos_left h.2 (by decide : 0 < 2)⟩
  by_cases h27 : 27 ∣ w
  · obtain ⟨hd,hl⟩ := higher_three_bound hw h27 pair only
    exact ⟨(by decide : 2^19*3^14 ∣ 2^19*3^30).trans hd,hl⟩
  · obtain ⟨hd,hl⟩ := exact_nine_bound hw h9 h27 pair only
    exact ⟨(by decide : 2^19*3^14 ∣ 2^20*3^14).trans hd,hl⟩

/-- The case where at least three factors of 3 divide the odd lower member. -/
def H1 : Prop := ∀ w x : ℕ, Odd w → 27 ∣ w → 2^19*3^30 ∣ w.totient → 5*10^202 < w.totient →
  (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w) →
  Odd x → x.totient = 2*w.totient → ∃ z : ℕ, Odd z ∧ z.totient = 2*w.totient ∧ z ≠ x

/-- The exact-order-two case restricted to the remaining totient values. -/
def H2 : Prop := ∀ w x : ℕ, Odd w → 63 ∣ w → ¬ 27 ∣ w →
  2^20*3^14 ∣ w.totient → 5*10^202 < w.totient →
  (∀ v : ℕ, 0 < v → v.totient = w.totient → v = w ∨ v = 2*w) →
  Odd x → x.totient = 2*w.totient → ∃ z : ℕ, Odd z ∧ z.totient = 2*w.totient ∧ z ≠ x

theorem main : H1 → H2 → OMA.R_oeis_a389860_R1_H3_R2.H2 := by
  intro high low w x hw shape _ pair hx he
  by_contra bad
  have only (z : ℕ) (hz : Odd z) (heq : z.totient = 2*w.totient) : z = x := by
    by_contra hn
    exact bad ⟨z,hz,heq,hn⟩
  by_cases h27 : 27 ∣ w
  · obtain ⟨hd,hl⟩ := higher_three_bound hw h27 pair only
    exact bad (high w x hw h27 hd hl pair hx he)
  · have h63 := shape.resolve_left h27
    obtain ⟨hd,hl⟩ := exact_nine_bound hw ((by decide : 9 ∣ 63).trans h63) h27 pair only
    exact bad (low w x hw h63 h27 hd hl pair hx he)

end OMA.R_oeis_a389860_R1_H3_R2_H2_R1
