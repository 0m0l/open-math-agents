import OMAReductions.R_oeis_a078615_R2

/-!
# Exclusion of exactly four prime factors for A078615

This proves the four-prime case of Theorem 2 of Kevin A. Broughan,
Jean-Marie De Koninck, Imre Kátai and Florian Luca, "On Integers for Which
the Sum of Divisors is the Square of the Squarefree Core", Journal of
Integer Sequences 15 (2012), Article 12.7.5. See also their Lemma 1.
https://cs.uwaterloo.ca/journals/JIS/VOL15/Broughan/broughan20.pdf

The merged reduction oeis-a078615.R2 by @hafidh561 (#140887) incorporates
lemmas from oeis-a078615.R1 by @yuka30240 (#34992). We use their
solution_parameters, parameter_parity, sigma_mod_prime_square and related
prime-power lemmas. The extraction of the last two primes follows their
three-prime argument.

Write n = 2^a p q^i r^j with p of exponent one. At least one of i and j,
say j, is even. Thus B = σ(r^j) is coprime to r, exceeds r² and equals
1+r modulo r². In particular B divides p²q². When i is odd, residues
modulo four force a copy of r into the Mersenne factor σ(2^a). When i
is even we order q < r and distinguish whether r divides (p+1)/4.
In each case the remaining possibilities for B contradict its size
or its first two base-r digits. This proves there is no solution with
exactly four distinct prime factors.
-/

namespace CoreFour
open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R2

private structure Band (q A : ℕ) : Prop where
  low : q ^ 2 + q + 1 ≤ A
  gap : A = q ^ 2 + q + 1 ∨ q ^ 4 < A
  cop : A.Coprime q
  lift : A ≡ q + 1 [MOD q ^ 2]

private lemma band_sigma {q i : ℕ} (hq : q.Prime) (ho : Odd q) (hi : 0 < i)
    (hs : Odd (sigma 1 (q ^ i))) : Band q (sigma 1 (q ^ i)) := by
  have h := geom_parity ho i
  rw [← sigma_one_apply_prime_pow hq] at h
  unfold Nat.ModEq at h
  have hi2 : i = 2 ∨ 4 ≤ i := by have := Nat.odd_iff.mp hs; omega
  have hq2 := hq.two_le
  have hg : sigma 1 (q ^ i) = q ^ 2 + q + 1 ∨ q ^ 4 < sigma 1 (q ^ i) := by
    rcases hi2 with rfl | h4
    · left
      rw [sigma_one_apply_prime_pow hq]
      norm_num [Finset.sum_range_succ]
      ring
    · right
      have hh : q ^ 4 ≤ q ^ i := Nat.pow_le_pow_right hq.pos h4
      exact hh.trans_lt (lt_sigma (by nlinarith [show 2^4 ≤ q^4 from Nat.pow_le_pow_left hq2 4]))
  refine ⟨?_, hg, sigma_coprime_prime hq, sigma_mod_prime_square hq hi⟩
  rcases hg with h | h
  · exact h.ge
  · have h1 : q ^ 2 + q + 1 ≤ q ^ 4 := calc
      _ ≤ (q ^ 2)^2 := by nlinarith [show q+1 ≤ q^2 by nlinarith, show 4 ≤ q^2 by nlinarith]
      _ = _ := by ring
    exact h1.trans h.le

private lemma Band.one {r B : ℕ} (h : Band r B) : B ≡ 1 [MOD r] := by
  have hs : B ≡ r + 1 [MOD r] := h.lift.of_dvd (dvd_pow_self _ (by decide))
  exact hs.trans (by simp [Nat.ModEq])

private lemma Band.noSquare {r B p : ℕ} (h : Band r B) (hr : 3 ≤ r) (hp : p ≤ r ^ 2) :
    B ≠ p ^ 2 := by
  intro he
  rcases h.gap with hb | hb
  · by_cases hh : p ≤ r
    · have := Nat.pow_le_pow_left hh 2
      omega
    · have := Nat.pow_le_pow_left (show r+1 ≤ p by omega) 2
      nlinarith
  · have := Nat.pow_le_pow_left hp 2
    nlinarith

private lemma prod_neg {r a b c d : ℕ} (h : r ∣ a + c) (j : r ∣ b + d) :
    a * b ≡ c * d [MOD r] := by
  have hh := h.modEq_zero_nat.mul_right b
  have jj := j.modEq_zero_nat.mul_left c
  rw [add_mul, zero_mul] at hh
  rw [mul_add, mul_zero, add_comm] at jj
  exact Nat.ModEq.add_right_cancel' _ (hh.trans jj.symm)

private lemma square_neg {r a c : ℕ} (h : r ∣ a + c) : a ^ 2 ≡ c ^ 2 [MOD r] := by
  simpa only [sq] using prod_neg h h

private lemma neg_one {r a c : ℕ} (h : r ∣ a + c) (ha : a ≡ 1 [MOD r]) :
    r ∣ 1 + c :=
  Nat.modEq_zero_iff_dvd.mp ((ha.symm.add_right c).trans h.modEq_zero_nat)

private lemma sq_dvd_prod {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : x ∣ p ^ 2 * q ^ 2) :
    ∃ u v, (u = 1 ∨ u = p ∨ u = p ^ 2) ∧ (v = 1 ∨ v = q ∨ v = q ^ 2) ∧ x = u * v := by
  obtain ⟨u,v,hu,hv,h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  exact ⟨u,v,divisors_prime_square hp hu,divisors_prime_square hq hv,h⟩

private lemma no_four_square {p q : ℕ} (hp : p.Prime) (hq : 3 ≤ q)
    (h : p + 1 = 4 * q ^ 2) : False := by
  have he : (2*q-1)*(2*q+1) = p := by
    have hx : 2*q-1+1 = 2*q := by omega
    nlinarith [congrArg (fun x : ℕ => x*(2*q+1)) hx]
  have hd : 2*q-1 ∣ p := ⟨_, he.symm⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h' | h'
  · omega
  · nlinarith

private lemma div_sq_times_prime {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : x ∣ p ^ 2 * q) :
    x = 1 ∨ x = p ∨ x = p ^ 2 ∨ x = q ∨ x = p*q ∨ x = p^2*q := by
  obtain ⟨u,v,hu,hv,h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rcases divisors_prime_square hp hu with rfl | rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd _ hv with rfl | rfl <;> simp [h]

/- If p and q both have odd exponent, their residues force r into the
   Mersenne factor. Only one more copy of r is then available. -/

private lemma force_r {M p q r : ℕ} (hpp : p.Prime) (hqq : q.Prime) (hr : r.Prime) (hM : M % 4 = 3)
    (hp : p % 4 = 1) (hq : q % 4 = 1) (hd : M ∣ p^2*q^2*r^2) : r ∣ M ∧ r%4=3 := by
  obtain ⟨a,b,ha,hb,h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨u,v,hu,hv,h'⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  have hmod {a b : ℕ} (ha : a.Prime) (hm : a % 4 = 1) (h : b ∣ a ^ 2) : b % 4 = 1 := by
    rcases divisors_prime_square ha h with rfl | rfl | rfl
    · decide
    · exact hm
    · rw [Nat.pow_mod, hm]
  have ha4 : a%4 = 1 := by
    rw [h', Nat.mul_mod, hmod hpp hp hu, hmod hqq hq hv]
  rw [h, Nat.mul_mod, ha4, one_mul, Nat.mod_mod] at hM
  rcases divisors_prime_square hr hb with h''|h''|h''
  · omega
  · rw [h,h'']
    exact ⟨dvd_mul_left _ _,by omega⟩
  · rw [h'',Nat.pow_mod] at hM
    have h4 : r%4<4 := Nat.mod_lt _ (by decide)
    interval_cases (r%4) <;> contradiction

private lemma linear_slot {p q r s t l m B : ℕ} (hr : r.Prime) (hp : p.Prime)
    (hps : p + 1 = 2 * s) (hql : q + 1 = 2 * l) (hlt : q < p) (hq : 5 ≤ q)
    (ht : l ∣ t) (htc : t.Coprime q)
    (he : m * s * t * B = p^2*q^2*r) : l = r ∧ s ∣ q^2 := by
  have htD : t ∣ p ^ 2 * r := (htc.pow_right 2).dvd_of_dvd_mul_right (by
    rw [show p^2*r*q^2 = p^2*q^2*r by ring, ← he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hlp : l.Coprime p := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have hl := (hlp.pow_right 2).dvd_of_dvd_mul_left (ht.trans htD)
  rcases hr.eq_one_or_self_of_dvd _ hl with hh | hh
  · omega
  refine ⟨hh,?_⟩
  have hsp : s.Coprime p := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  apply (hsp.pow_right 2).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_right hr.pos
  rw [← he]
  apply dvd_mul_of_dvd_left
  exact mul_dvd_mul (dvd_mul_left _ _) (hh ▸ ht)

private lemma no_linear {p q r B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hr3 : 3 ≤ r) (hr4 : r % 4 = 3) (hB : Band r B)
    (hpr : p+3 = 4*r) (hqr : q+1 = 2*r) (hd : B ∣ p^2*q) : False := by
  have hx : r ∣ p + 3 := hpr ▸ dvd_mul_left _ _
  have hy : r ∣ q + 1 := hqr ▸ dvd_mul_left _ _
  have lo := hB.low
  have hm := hB.one
  rcases div_sq_times_prime hp hq hd with h|h|h|h|h|h
  · omega
  · rw [h] at hm
    have := Nat.le_of_dvd (by decide) (neg_one hx hm)
    have hd' := neg_one hx hm
    rcases (show r = 3 ∨ r = 7 by omega) with rfl|rfl <;> norm_num at hd'
  · rw [h] at hm
    have hd' : r ∣ 8 := (hm.symm.trans (square_neg hx)).dvd'
    have := Nat.le_of_dvd (by decide) hd'
    rcases (show r = 3 ∨ r = 7 by omega) with rfl|rfl <;> norm_num at hd'
  · nlinarith
  · rw [h] at hm
    have hd' : r ∣ 2 := (hm.symm.trans (prod_neg hx hy)).dvd'
    have := Nat.le_of_dvd (by decide) hd'
    omega
  · rw [h] at hm
    have hh := hm.symm.trans ((square_neg hx).mul_right q)
    have hd' : r ∣ 10 := Nat.modEq_zero_iff_dvd.mp (by
      calc
        10 = 1 + 3^2 := by decide
        _ ≡ 3^2*q + 3^2 [MOD r] := hh.add_right _
        _ = 3^2*(q+1) := by ring
        _ ≡ 0 [MOD r] := (dvd_mul_of_dvd_right hy _).modEq_zero_nat)
    have := Nat.le_of_dvd (by decide) hd'
    rcases (show r = 3 ∨ r = 7 by omega) with rfl|rfl <;> norm_num at hd'

private lemma lift_step {r B k : ℕ} (hr : r.Prime) (hB : Band r B)
    (hh : B + r*k ≡ 1 [MOD r^2]) : r ∣ 1+k := by
  have h := (hB.lift.symm.add_right (r*k)).trans hh
  rw [show r+1+r*k = r*(1+k)+1 by ring, sq] at h
  have hh' : r*(1+k)+1 ≡ r*0+1 [MOD r*r] := by simpa using h
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.mul_left_cancel' hr.ne_zero
    (Nat.ModEq.add_right_cancel' 1 hh'))

private lemma no_quadratic {p q r B : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hr3 : 3 ≤ r) (hr4 : r % 4 = 3) (hB : Band r B)
    (hps : p+1 = 2*q^2) (hqr : q+1 = 2*r) (hd : B ∣ p^2) : False := by
  have hpr : p = 8*r*(r-1)+1 := by
    have h := congrArg (fun y : ℕ => y^2) hqr
    have hz : r-1+1 = r := by omega
    nlinarith [congrArg (fun x : ℕ => r*x) hz]
  have lo := hB.low
  rcases divisors_prime_square hp hd with hh|hh|hh
  · omega
  · have he : B + r*8 ≡ 1 [MOD r^2] := by
      rw [hh, show p + r*8 = r^2*8 + 1 by nlinarith [congrArg (fun y : ℕ => y^2) hqr]]
      exact Nat.ModEq.modulus_mul_add
    have hf : r ∣ 9 := lift_step hr hB he
    have := Nat.le_of_dvd (by decide) hf
    rcases divisors_prime_square (show Nat.Prime 3 by decide) hf with h|h|h
    · omega
    · subst r
      norm_num at hpr
      rw [hpr] at hp
      norm_num at hp
    · omega
  · have he : B + r*16 ≡ 1 [MOD r^2] := by
      have hx : p^2 + r*16 = r^2 * (64*(r-1)^2+16) + 1 := by
        rw [hpr]
        have hz : r-1+1 = r := by omega
        nlinarith [congrArg (fun x : ℕ => r*x) hz]
      rw [hh, hx]
      exact Nat.ModEq.modulus_mul_add
    have hf : r ∣ 17 := lift_step hr hB he
    rcases (show Nat.Prime 17 by decide).eq_one_or_self_of_dvd _ hf with hr'|hr' <;> omega

private lemma same_power {p q r s t m B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqp : q < p) (hq5 : 5 ≤ q) (hr4 : r%4 = 3) (hr3 : 3 ≤ r)
    (hps : p + 1 = 2*s) (hqt : q+1 = 2*t) (hB : Band r B)
    (he : m*s*t*B = p^2*q^2*r) : False := by
  have htc : t.Coprime q := (Nat.coprime_of_lt_prime (by omega) (by omega) hq).symm
  obtain ⟨rfl,hs⟩ := linear_slot hr hp hps hqt hqp hq5 dvd_rfl htc he
  have he' : m*s*B = p^2*q^2 := Nat.eq_of_mul_eq_mul_right hr.pos (by
    rw [← he]; ring)
  rcases divisors_prime_square hq hs with h|h|h
  · omega
  · have hd : B ∣ p^2*q := by
      apply Nat.dvd_of_mul_dvd_mul_right hq.pos
      rw [show p^2*q*q = p^2*q^2 by ring, ← he',h]
      exact ⟨m, by ring⟩
    exact no_linear hp hq hr hr3 hr4 hB (by omega) hqt hd
  · have hd : B ∣ p^2 := by
      apply Nat.dvd_of_mul_dvd_mul_right (pow_pos hq.pos 2)
      rw [← he',h]
      exact ⟨m, by ring⟩
    rw [h] at hps
    exact no_quadratic hp hr hr3 hr4 hB hps hqt hd

private lemma high_power {p q r s t M m B : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (htc : t.Coprime q) (ht : q+1 ∣ 2*t) (hq4 : q%4 = 1)
    (hps : p+1 = 2*s) (hB : Band r B) (hM : 3 ≤ M)
    (he : m*s*t*B = p^2*q^2*r) (hfull : M*s*t*B = p^2*q^2*r^2)
    (hi : q^5 < 2*t) : False := by
  have hp2 := hp.two_le
  have hs : 0 < s := by omega
  have hq : 0 < q := by omega
  have hr0 := hr.pos
  have hB' : r^2 ≤ B := by have := hB.low; omega
  have hh : 3*s*q^5*r^2 < 2*(p^2*q^2*r^2) := calc
    _ < 3*s*(2*t)*r^2 := by gcongr
    _ ≤ M*s*(2*t)*B := by gcongr
    _ = _ := by rw [← hfull]; ring
  have hh' : 3*q^3 < 4*p := by
    apply Nat.lt_of_mul_lt_mul_right (a := s*q^2*r^2)
    calc
      _ = 3*s*q^5*r^2 := by ring
      _ < 2*(p^2*q^2*r^2) := hh
      _ = 2*p*p*q^2*r^2 := by ring
      _ ≤ 2*p*(2*s)*q^2*r^2 := by gcongr; omega
      _ = _ := by ring
  have hq' : 8*q^2 ≤ 3*q^3 := by
    nlinarith [Nat.mul_le_mul_right (q^2) hq5]
  have hqp : q < p := by nlinarith
  obtain ⟨l,hl⟩ : 2 ∣ q+1 := by omega
  rw [hl] at ht
  obtain ⟨_,hd⟩ := linear_slot hr hp hps hl hqp hq5
    (Nat.dvd_of_mul_dvd_mul_left (by decide) ht) htc he
  have := Nat.le_of_dvd (pow_pos hq 2) hd
  omega

private lemma two_odd {p q r M A B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp4 : p%4 = 1) (hq4 : q%4 = 1) (hr3 : 3 ≤ r) (hne : p ≠ q)
    (hM : M%4 = 3) (hB : Band r B)
    (hc : A.Coprime q) (hd : q+1 ∣ A) (hg : A = q+1 ∨ q^5 < A)
    (he : M * (p+1) * A * B = 4 * (p^2*q^2*r^2)) : False := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hq5 : 5 ≤ q := by have := hq.two_le; omega
  obtain ⟨s,hs⟩ : 2 ∣ p+1 := by omega
  obtain ⟨t,ht⟩ : 2 ∣ A := (show 2 ∣ q+1 by omega).trans hd
  have he' : M*s*t*B = p^2*q^2*r^2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by
    rw [← he, hs, ht]; ring)
  have hMd : M ∣ p^2*q^2*r^2 := by rw [← he']; exact ⟨s*t*B,by ring⟩
  obtain ⟨⟨m,hm⟩,hr4⟩ := force_r hp hq hr hM hp4 hq4 hMd
  have he'' : m*s*t*B = p^2*q^2*r := Nat.eq_of_mul_eq_mul_right hr.pos (by
    rw [show p^2*q^2*r*r = p^2*q^2*r^2 by ring, ← he',hm];ring)
  rcases hg with hg|hg
  · rw [hg] at ht
    rcases lt_or_gt_of_ne hne with h|h
    · exact same_power (m := m) hq hp hr h hp5 hr4 hr3 ht hs hB (by
        rw [show q^2*p^2*r=p^2*q^2*r by ring, ← he''];ring)
    · exact same_power hp hq hr h hq5 hr4 hr3 hs ht hB he''
  · rw [ht] at hd hg hc
    have htc : t.Coprime q := hc.coprime_dvd_left (dvd_mul_left _ _)
    exact high_power hp hr hq5 htc hd hq4 hs hB (by omega) he'' he' hg

/- Now both remaining exponents are even. Take q < r, put d=(p+1)/4,
   and use B = σ(r^j) > r². -/

private lemma large_slot {p q r A M f : ℕ} (hp : p.Prime) (hr : r.Prime) (hq3 : 3 ≤ q)
    (hM : 3 ≤ M) (hA : Band q A) (hd : p + 1 = 4*(r*f))
    (hdiv : r ∣ q^2 + 1) (hqr : q + 1 < r) (he : M*f*A = p*r) : False := by
  have hr' := Nat.le_of_dvd (by positivity) hdiv
  have hAr : r < A := by have := hA.low;omega
  have hf : 0 < f := Nat.pos_of_ne_zero (by intro h;rw [h] at hd;simp at hd)
  have hh : M*f < p := Nat.lt_of_mul_lt_mul_right (a := r)
    (by rw [← he];exact Nat.mul_lt_mul_of_pos_left hAr (by positivity))
  have hmf_d : M*f ∣ p*r := by rw [← he];exact dvd_mul_right _ _
  have hmf_pos : 1 < M*f := by nlinarith
  have hmf : M*f ∣ r :=
    (Nat.coprime_of_lt_prime (by omega) hh hp).symm.dvd_of_dvd_mul_left hmf_d
  have hh' : M*f = r := (hr.eq_one_or_self_of_dvd _ hmf).resolve_left (by omega)
  have hfp : f = 1 := by
    have hf' : f ∣ r := by rw [← hh']; exact dvd_mul_left _ _
    rcases hr.eq_one_or_self_of_dvd _ hf' with ht | ht
    · exact ht
    · rw [ht] at hh';nlinarith [hr.pos]
  rw [hfp,mul_one] at hd
  rw [hh',mul_comm] at he
  have hAp : A = p := Nat.eq_of_mul_eq_mul_right hr.pos he
  rcases hA.gap with h|h
  · have h' : r ∣ q+1 := (Nat.dvd_add_right hdiv).mp
      (by rw [show q^2+1+(q+1) = 4*r by omega]; exact dvd_mul_left _ _)
    exact (not_le.mpr hqr) (Nat.le_of_dvd (by positivity) h')
  · have hq2 : 9 ≤ q^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right (q^2) hq2]

private lemma square_slot {p q r A M f : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hM : 3 ≤ M) (hA : Band q A) (hB : Band r (p^2))
    (hd : p+1 = 4*(r*f)) (he : M*f*A = q^2*r) : False := by
  have hAr : A ∣ r := (hA.cop.pow_right 2).dvd_of_dvd_mul_left (by
    rw [← he];exact dvd_mul_left _ _)
  have hAl := hA.low
  rcases hr.eq_one_or_self_of_dvd _ hAr with h|h
  · omega
  rw [h] at he hAl
  have he' := Nat.eq_of_mul_eq_mul_right hr.pos he
  have hfd : f ∣ q^2 := by rw [← he'];exact dvd_mul_left _ _
  have hfl : f ≤ q := by
    rcases divisors_prime_square hq hfd with h'|h'|h'
    · omega
    · omega
    · rw [h'] at he'
      nlinarith [Nat.mul_le_mul_right (q^2) hM, show 9 ≤ q^2 by nlinarith]
  have hrq : 4*q ≤ r := by nlinarith
  have hp : p ≤ r^2 := by
    nlinarith [Nat.mul_le_mul_left r hfl,Nat.mul_le_mul_left r hrq]
  exact hB.noSquare hr3 hp rfl

private lemma both_high {q r M A f : ℕ} (hr : r.Prime) (hq3 : 3 ≤ q)
    (hM : 3 ≤ M) (hA : Band q A) (he : M*f*A = r) : False := by
  have := hA.low
  have hf : 0 < f := Nat.pos_of_ne_zero (by
    intro h; rw [h] at he; simp at he;exact hr.ne_zero he.symm)
  have hm : M ∣ r := by rw [← he];exact ⟨f*A,by ring⟩
  rcases hr.eq_one_or_self_of_dvd _ hm with h | h
  · omega
  rw [h] at he
  have hf' : 2 ≤ f*A := by nlinarith
  nlinarith [Nat.mul_le_mul_left r hf']

private lemma has_r {p q r M A B f : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hqr : q+1 < r)
    (hM : 3 ≤ M) (hA : Band q A) (hB : Band r B)
    (hd : p+1 = 4*(r*f)) (he : M*f*A*B = p^2*q^2*r) : False := by
  have hrp : r ∣ p+1 := by rw [hd];exact ⟨4*f,by ring⟩
  have hbn := hB.one
  have hbl := hB.low
  have hbq : q^2 < B := by nlinarith
  have hb : B ∣ p^2*q^2 := hB.cop.dvd_of_dvd_mul_right (by rw [← he];exact dvd_mul_left _ _)
  obtain ⟨u,v,hu,hv,h⟩ := sq_dvd_prod hp hq hb
  rcases hu with h₁|h₁|h₁ <;> subst u
  · rw [one_mul] at h
    rcases hv with h'|h'|h' <;> nlinarith
  · rcases hv with h₂|h₂|h₂ <;> subst v
    · rw [mul_one] at h
      rw [h] at hbn
      have := Nat.le_of_dvd (by decide) (neg_one hrp hbn)
      omega
    · rw [h] at hbn
      have hz : r ∣ p*q+q := by simpa [add_mul] using dvd_mul_of_dvd_left hrp q
      have := Nat.le_of_dvd (by positivity) (neg_one hz hbn)
      omega
    · rw [h] at hbn he
      have hz : r ∣ p*q^2+q^2 := by simpa [add_mul] using dvd_mul_of_dvd_left hrp (q^2)
      have hd' := neg_one hz hbn
      rw [add_comm] at hd'
      have he' : M*f*A = p*r := Nat.eq_of_mul_eq_mul_right (mul_pos hp.pos (pow_pos hq.pos 2))
        (by rw [he];ring)
      exact large_slot hp hr hq3 hM hA hd hd' hqr he'
  · rcases hv with h₂|h₂|h₂ <;> subst v
    · rw [mul_one] at h
      rw [h] at hB he
      have he' : M*f*A = q^2*r := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
        (by rw [he];ring)
      exact square_slot hq hr hq3 hr3 hM hA hB hd he'
    · rw [h] at hbn
      have ht : 1 ≡ q [MOD r] := by
        simpa using hbn.symm.trans ((square_neg hrp).mul_right q)
      have : 1 = q := ht.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · rw [h] at he
      have he' : M*f*A = r := Nat.eq_of_mul_eq_mul_right (mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2))
        (by rw [he];ring)
      exact both_high hr hq3 hM hA he'

private lemma three_lead {q r M A B : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq5 : 5 ≤ q) (hqr : q+1 < r) (hM : 3 ≤ M) (hA : Band q A) (hB : Band r B)
    (he : M*A*B = 3^2*q^2*r^2) : False := by
  have hr3 : 3 ≤ r := by omega
  have lo := hB.low
  have h9 : 9*q < B := by nlinarith
  have hq' : q^2 < B := by nlinarith
  have hd : B ∣ 3^2*q^2 :=
    (hB.cop.pow_right 2).dvd_of_dvd_mul_right (by rw [← he];exact dvd_mul_left _ _)
  have hb : B = 3*q^2 := by
    obtain ⟨u,v,hu,hv,h⟩ := sq_dvd_prod (show Nat.Prime 3 by decide) hq hd
    rcases hu with h₁|h₁|h₁ <;> subst u
    · rcases hv with h₂|h₂|h₂ <;> subst v <;> nlinarith
    · rcases hv with h₂|h₂|h₂ <;> subst v
      · nlinarith
      · nlinarith
      · exact h
    · rcases hv with h₂|h₂|h₂ <;> subst v
      · nlinarith
      · nlinarith
      · exact (hB.noSquare hr3 (show 3*q ≤ r^2 by nlinarith)
          (by rw [h];ring)).elim
  have hr' : r < 2*q := by nlinarith
  have ha3 : 3*r < A := by nlinarith [hA.low]
  have he' : M*A = 3*r^2 := Nat.eq_of_mul_eq_mul_right (m := 3*q^2) (by positivity)
    (by rw [← hb,he,hb]; ring)
  have hn : ¬ r ∣ M := by
    intro h
    have hm := Nat.le_of_dvd (by omega) h
    nlinarith [Nat.mul_le_mul_right A hm, Nat.mul_lt_mul_of_pos_left ha3 hr.pos]
  have hd' : M ∣ 3 := ((hr.coprime_iff_not_dvd.mpr hn).symm.pow_right 2).dvd_of_dvd_mul_right
    (by rw [← he'];exact dvd_mul_right _ _)
  have hm : M = 3 := by have := Nat.le_of_dvd (by decide) hd';omega
  rw [hm] at he'
  exact hA.noSquare (by omega) (show r ≤ q^2 by nlinarith) (by omega)

private lemma no_middle {p q r B : ℕ} (hq3 : 3 ≤ q) (hqr : q+1 < r)
    (hp : p+1=4*q) (hB : Band r B) (hb : B=p*q) : False := by
  have hl := hB.low
  have hb' : B = 4*q^2 - q := by
    have h : B+q=4*q^2 := by nlinarith
    omega
  have hr : r < 2*q := by nlinarith
  rcases hB.gap with h|h
  · have hh := Nat.pow_le_pow_left (show r+1 ≤ 2*q by omega) 2
    nlinarith [Nat.mul_le_mul_right (r+1) (show r+1 ≤ 2*q by omega)]
  · have hq' : 4 < r^2 := by nlinarith
    nlinarith [Nat.mul_lt_mul_of_pos_right hq' (pow_pos hr.pos 2)]

private lemma high_q {p q r M A B : ℕ} (hr : r.Prime)
    (hq3 : 3 ≤ q) (hpr : p+1 = 4*q) (hM : 3 ≤ M) (hA : Band q A) (hB : Band r B)
    (he : M*A*B = p^2*q*r^2) (hb : B = p^2*q) : False := by
  have he' : M*A = r^2 := Nat.eq_of_mul_eq_mul_right
    (show 0 < B by have := hB.low;omega) (by rw [he,hb];ring)
  have ha' : A ∣ r^2 := by rw [← he'];exact dvd_mul_left _ _
  have ha := hA.low
  have har : A = r := by
    rcases divisors_prime_square hr ha' with h|h|h
    · omega
    · exact h
    · rw [h] at he'
      nlinarith [Nat.mul_le_mul_right (r^2) hM, pow_pos hr.pos 2]
  have hrq : q^2 < r := by omega
  have hBr : B = r^2+r+1 := by
    rcases hB.gap with h|h
    · exact h
    · have hp' : p < r := by nlinarith
      have hq' : q < r^2 := by nlinarith
      have hh : p^2 * q < r^2 * r^2 := by gcongr
      nlinarith
  have hr' : r ≡ 1 [MOD q] := by rw [← har];exact hA.one
  have h3 : q ∣ 3 := by
    have hh : B ≡ 3 [MOD q] := by
      rw [hBr]
      exact ((hr'.pow 2).add hr').add_right 1
    exact Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (by
      rw [hb];exact (dvd_mul_left q _).modEq_zero_nat))
  have hq' : q = 3 := by have := Nat.le_of_dvd (by decide) h3;omega
  have hp' : p = 11 := by omega
  rw [hp', hq'] at hb
  rcases le_or_gt r 18 with h|h <;> nlinarith

private lemma q_lead {p q r M A B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 ≤ q) (hqr : q+1 < r) (hpr : p+1 = 4*q)
    (hM : 3 ≤ M) (hA : Band q A) (hB : Band r B)
    (he : M*A*B = p^2*q*r^2) : False := by
  have hBd : B ∣ p^2*q := (hB.cop.pow_right 2).dvd_of_dvd_mul_right (by
    rw [← he];exact dvd_mul_left _ _)
  have hh := hB.low
  have hp' : p < r^2 := by nlinarith
  rcases div_sq_times_prime hp hq hBd with h|h|h|h|h|h
  · omega
  · omega
  · exact hB.noSquare (by omega) hp'.le h
  · omega
  · exact no_middle hq3 hqr hpr hB h
  · exact high_q hr hq3 hpr hM hA hB he h

private lemma one_odd {p q r M A B : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hq3 : 3 ≤ q) (hqr : q+1 < r) (hne : p ≠ q)
    (hM : 3 ≤ M) (hA : Band q A) (hB : Band r B) (hd4 : 4 ∣ p+1)
    (he : M*(p+1)*A*B = 4*(p^2*q^2*r^2)) : False := by
  obtain ⟨d,hd⟩ := hd4
  have he' : M*d*A*B = p^2*q^2*r^2 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (by rw [← he,hd];ring)
  by_cases hrd : r ∣ d
  · obtain ⟨f,hf⟩ := hrd
    rw [hf] at hd he'
    have he'' : M*f*A*B = p^2*q^2*r := Nat.eq_of_mul_eq_mul_right hr.pos (by
      rw [show p^2*q^2*r*r = p^2*q^2*r^2 by ring, ← he'];ring)
    exact has_r hp hq hr hq3 (by omega) hqr hM hA hB hd he''
  have hdp : d.Coprime p := (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have hdd : d ∣ q^2 := (hdp.pow_right 2).dvd_of_dvd_mul_left
    (((hr.coprime_iff_not_dvd.mpr hrd).symm.pow_right 2).dvd_of_dvd_mul_right
      (show d ∣ p^2*q^2*r^2 by rw [← he'];exact ⟨M*A*B,by ring⟩))
  rcases divisors_prime_square hq hdd with h|h|h
  · have hp3 : p = 3 := by omega
    have hq5 : 5 ≤ q := by
      have ho := Nat.odd_iff.mp (hq.odd_iff.mpr hq3)
      omega
    rw [h,mul_one,hp3] at he'
    exact three_lead hq hr hq5 hqr hM hA hB he'
  · rw [h] at hd he'
    have h' : M*A*B = p^2*q*r^2 := Nat.eq_of_mul_eq_mul_right hq.pos (by
      rw [show p^2*q*r^2*q = p^2*q^2*r^2 by ring, ← he'];ring)
    exact q_lead hp hq hr hq3 hqr hd hM hA hB h'
  · rw [h] at hd
    exact no_four_square hp hq3 hd

/- The two 2-adic alternatives from the parent reduction. -/

private lemma even_sigma {q i : ℕ} (hq : q.Prime) (ho : Odd q) (hi : 0 < i)
    (he : sigma 1 (q^i) % 4 = 2) :
    q%4 = 1 ∧ q+1 ∣ sigma 1 (q^i) ∧
      (sigma 1 (q^i) = q+1 ∨ q^5 < sigma 1 (q^i)) := by
  have hg := geom_parity ho i
  rw [← sigma_one_apply_prime_pow hq] at hg
  unfold Nat.ModEq at hg
  have hp : q+1 ∣ sigma 1 (q^i) := by
    rw [sigma_one_apply_prime_pow hq, show i+1=2*((i+1)/2) by omega]
    exact succ_dvd_geom_pairs _ _
  have hq4 : q%4 = 1 := by
    have ht : ¬ 4 ∣ q+1 := fun hd => (show ¬ 4 ∣ sigma 1 (q^i) by omega) (hd.trans hp)
    have := Nat.odd_iff.mp ho
    omega
  have hs : sigma 1 (q^i) ≡ i + 1 [MOD 4] := by
    rw [sigma_one_apply_prime_pow hq]
    have hh : q ≡ 1 [MOD 4] := hq4
    simpa using Nat.ModEq.sum (s := Finset.range (i+1)) (g := fun _ => 1)
      (fun j _ => by simpa using hh.pow j)
  unfold Nat.ModEq at hs
  refine ⟨hq4,hp,?_⟩
  rcases (show i=1 ∨ 5 ≤ i by omega) with h|h
  · left
    rw [h,pow_one,sigma_prime hq]
  · right
    have hu := Nat.pow_le_pow_right hq.pos h
    have hq2 := Nat.pow_le_pow_left hq.two_le 5
    exact hu.trans_lt (lt_sigma (by omega))

private lemma pair_mod {A B : ℕ} (h : A * B % 4 = 2) :
    (A%4 = 2 ∧ Odd B) ∨ (B%4 = 2 ∧ Odd A) := by
  have hsmall : ∀ a b : Fin 4, a.val * b.val % 4 = 2 →
      (a.val=2 ∧ b.val%2=1) ∨ (b.val=2 ∧ a.val%2=1) := by decide
  rw [Nat.mul_mod] at h
  have t := hsmall ⟨A%4,Nat.mod_lt _ (by decide)⟩ ⟨B%4,Nat.mod_lt _ (by decide)⟩ h
  simp only [Nat.odd_iff]
  dsimp only at t
  omega

private lemma exclude {p q r i j M : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hoq : Odd q) (hor : Odd r) (hne : q ≠ r) (hpq : p ≠ q) (hpr : p ≠ r)
    (hi : 0 < i) (hj : 0 < j) (hM : M%4 = 3)
    (he : M*(p+1)*sigma 1 (q^i)*sigma 1 (r^j) = 4*(p^2*q^2*r^2))
    (hpar : ((p+1)%8 = 4 ∧ Odd (sigma 1 (q^i)*sigma 1 (r^j))) ∨
      ((p+1)%4 = 2 ∧ (sigma 1 (q^i)*sigma 1 (r^j))%4 = 2)) : False := by
  have hq3 := hq.odd_iff.mp hoq
  have hr3 := hr.odd_iff.mp hor
  have he' : M*(p+1)*sigma 1 (r^j)*sigma 1 (q^i) = 4*(p^2*r^2*q^2) := by
    rw [show p^2*r^2*q^2 = p^2*q^2*r^2 by ring, ← he];ring
  rcases hpar with ⟨hd,hodd⟩|⟨hd,h2⟩
  · have hA := band_sigma hq hoq hi (hodd.of_dvd_nat (dvd_mul_right _ _))
    have hB := band_sigma hr hor hj (hodd.of_dvd_nat (dvd_mul_left _ _))
    have := Nat.odd_iff.mp hoq
    have := Nat.odd_iff.mp hor
    rcases lt_or_gt_of_ne hne with h|h
    · exact one_odd hp hq hr hq3 (by omega) hpq (by omega) hA hB (by omega) he
    · exact one_odd hp hr hq hr3 (by omega) hpr (by omega) hB hA (by omega) he'
  · rcases pair_mod h2 with ⟨hA,hB⟩|⟨hB,hA⟩
    · obtain ⟨hq4,hdq,hg⟩ := even_sigma hq hoq hi hA
      exact two_odd hp hq hr (by omega) hq4 hr3 hpq hM (band_sigma hr hor hj hB)
        (sigma_coprime_prime hq) hdq hg he
    · obtain ⟨hr4,hdr,hg⟩ := even_sigma hr hor hj hB
      exact two_odd hp hr hq (by omega) hr4 hq3 hpr hM (band_sigma hq hoq hi hA)
        (sigma_coprime_prime hr) hdr hg he'

private lemma close_cofactor {p e u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u)
    (hpu : ¬ p ∣ u) (hcard : u.primeFactors.card = 2)
    (hbal : 4 * (a u * p^2) = (p+1) * sigma 1 (2^(e+1)) * sigma 1 u) : False := by
  obtain ⟨q,r,hne,hqr⟩ := Finset.card_eq_two.mp hcard
  have hqmem : q ∈ u.primeFactors := by simp [hqr]
  have hrmem : r ∈ u.primeFactors := by simp [hqr]
  have hq := Nat.prime_of_mem_primeFactors hqmem
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hdq := Nat.dvd_of_mem_primeFactors hqmem
  have hdr := Nat.dvd_of_mem_primeFactors hrmem
  have hoq := hu.of_dvd_nat hdq
  have hor := hu.of_dvd_nat hdr
  have hpq : p ≠ q := by rintro rfl;exact hpu hdq
  have hpr : p ≠ r := by rintro rfl;exact hpu hdr
  have hi := hq.factorization_pos_of_dvd hu.pos.ne' hdq
  have hj := hr.factorization_pos_of_dvd hu.pos.ne' hdr
  have hrad : a u = q^2*r^2 := by simp [a,rad,hqr,hne,mul_pow]
  have hsig : sigma 1 u =
      sigma 1 (q ^ u.factorization q) * sigma 1 (r ^ u.factorization r) := by
    have he : u = q ^ u.factorization q * r ^ u.factorization r := by
      have h : (∏ z ∈ u.primeFactors, z ^ u.factorization z) = u :=
        Nat.prod_factorization_pow_eq_self hu.pos.ne'
      simpa [hqr,hne] using h.symm
    have hcop := (Nat.coprime_primes hq hr).mpr hne
    rw [← isMultiplicative_sigma.map_mul_of_coprime
      ((hcop.pow_left (u.factorization q)).pow_right (u.factorization r)), ← he]
  have hM : sigma 1 (2^(e+1))%4 = 3 := by
    have hs := sigma_two_pow_add_one (e+1)
    have hd : 4 ∣ 2^(e+1+1) := pow_dvd_pow 2 (by omega : 2 ≤ e+1+1)
    omega
  have hpar := parameter_parity ho hu hbal
  rw [hsig] at hpar
  rw [hrad,hsig] at hbal
  apply exclude hp hq hr hoq hor hne hpq hpr hi hj hM _ hpar
  calc
    _ = (p+1)*sigma 1 (2^(e+1))*
        (sigma 1 (q^u.factorization q)*sigma 1 (r^u.factorization r)) := by ring
    _ = _ := by rw [← hbal];ring

end CoreFour

open ArithmeticFunction OMA.S_oeis_a078615 OMA.R_oeis_a078615_R2

theorem OMA.solution : OMA.R_oeis_a078615_R2.H1 := by
  intro n hcard hsol
  have hn : 1 < n := by
    by_contra! h
    interval_cases n <;> simp at hcard
  obtain ⟨p,e,u,hp,ho,hu,hpu,rfl,hbal⟩ := solution_parameters hn hsol
  have h2 : 2 ∉ u.primeFactors := fun h =>
    (show ¬ 2 ∣ u by have := Nat.odd_iff.mp hu;omega) (Nat.dvd_of_mem_primeFactors h)
  have hpm : p ∉ u.primeFactors := fun h => hpu (Nat.dvd_of_mem_primeFactors h)
  have hne : p ≠ 2 := by have := Nat.odd_iff.mp ho;omega
  have hpos : 2 ^ (e+1) * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) hu.pos.ne'
  rw [Nat.primeFactors_mul hp.ne_zero hpos,
    Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hu.pos.ne',
    Nat.primeFactors_pow_succ, hp.primeFactors, Nat.prime_two.primeFactors] at hcard
  have hpi : p ∉ insert 2 u.primeFactors := by simp [hne,hpm]
  simp only [Finset.singleton_union, Finset.card_insert_of_notMem hpi,
    Finset.card_insert_of_notMem h2] at hcard
  exact (CoreFour.close_cofactor hp ho hu hpu (by omega) hbal).elim
