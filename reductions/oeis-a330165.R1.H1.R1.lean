import OMAReductions.R_oeis_a330165_R1

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

namespace OMA.R_oeis_a330165_R1_H1_R1

-- Rabinowitsch-type core: for every odd b below the fourth root of d,
-- the number (d+b^2)/(4 gcd(d,b)) is prime.
def H1 : Prop := ∀ d : ℕ, Squarefree d → 100000 < d → d % 8 = 3 →
  (∀ b : ℕ, b % 2 = 1 → b^4 < d → ((d + b^2) / (4 * Nat.gcd d b)).Prime) →
  ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2

-- The same core when d = (2q-k)(2q+k) with q prime and k odd below the
-- fourth root of d: the value at k is the prime square q^2, all others are prime.
def H2 : Prop := ∀ d k q : ℕ, Squarefree d → 100000 < d → d % 8 = 3 →
  k % 2 = 1 → k^4 < d → q.Prime → d + k^2 = 4*q^2 →
  (∀ b : ℕ, b % 2 = 1 → b^4 < d → b ≠ k → ((d + b^2) / (4 * Nat.gcd d b)).Prime) →
  ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2

theorem mod8_of_odd {d b : ℕ} (hd8 : d % 8 = 3) (hb : b % 2 = 1) : (d + b^2) % 8 = 4 := by
  have e : b^2 = 4*((b/2)*(b/2)+b/2)+1 := by
    have hb' : b = 2*(b/2)+1 := by omega
    conv_lhs => rw [hb']
    ring
  have h8 : ((b/2)*(b/2)+b/2) % 2 = 0 := by
    rcases Nat.even_or_odd (b/2) with ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [ht] <;> ring_nf <;> omega
  omega

theorem four_dvd_of_odd {d b : ℕ} (hd8 : d % 8 = 3) (hb : b % 2 = 1) : 4 ∣ d + b^2 :=
  Nat.dvd_of_mod_eq_zero (by have := mod8_of_odd hd8 hb; omega)

theorem finish {d p b : ℕ} (hd8 : d % 8 = 3) (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : b % 2 = 1) (hbp : b < p) (hdvd : p ∣ d + b^2) (hsize : 4*p^2 < d) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2 := by
  have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have h4p : Nat.Coprime 4 p := by
    have := Nat.Coprime.pow_left 2 h2p
    norm_num at this
    exact this
  exact ⟨p, b, hp, by omega, hbp, hsize,
    Nat.Coprime.mul_dvd_of_dvd_of_dvd h4p (four_dvd_of_odd hd8 hb) hdvd⟩

/-- A split odd prime below sqrt(d)/2 gives the conclusion. -/
theorem split_of_dvd {d p c : ℕ} (hd8 : d % 8 = 3) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : p ∣ d + c^2) (hnd : ¬ p ∣ d) (hsize : 4*p^2 < d) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2 := by
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  set r := c % p with hr
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hdr : p ∣ d + r^2 := by
    have h1 : d + r^2 ≡ d + c^2 [MOD p] := ((Nat.mod_modEq c p).pow 2).add_left d
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
  have hr0 : r ≠ 0 := by
    intro h0
    have hpc : p ∣ c := Nat.dvd_of_mod_eq_zero h0
    exact hnd ((Nat.dvd_add_left (dvd_pow hpc two_ne_zero)).mp hdvd)
  by_cases hr2 : r % 2 = 1
  · exact finish hd8 hp hp2 hr2 hrp hdr hsize
  · set s := p - r with hs
    have hps : p = s + r := by omega
    have key : d + s^2 + p*(2*r) = (d + r^2) + p*p := by rw [hps]; ring
    have h3 : p ∣ d + s^2 + p*(2*r) := by
      rw [key]; exact dvd_add hdr (dvd_mul_right p p)
    have h4 : p ∣ d + s^2 := (Nat.dvd_add_left (dvd_mul_right p (2*r))).mp h3
    exact finish hd8 hp hp2 (by omega) (by omega) h4 hsize

/-- The elementary sub-case: some value (d+b^2)/(4 gcd(d,b)) with b odd, b^4 < d,
is neither prime nor (via d+b^2 = 4q^2) a prime square. -/
theorem composite_case {d b : ℕ} (hsq : Squarefree d) (hd : 3315 < d) (hd8 : d % 8 = 3)
    (hb : b % 2 = 1) (hb4 : b^4 < d)
    (hnp : ¬ ((d + b^2) / (4 * Nat.gcd d b)).Prime)
    (hnsq : ∀ q : ℕ, q.Prime → d + b^2 ≠ 4*q^2) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2 := by
  set g := Nat.gcd d b with hgdef
  have hgd : g ∣ d := Nat.gcd_dvd_left d b
  have hgb : g ∣ b := Nat.gcd_dvd_right d b
  have hb0 : 0 < b := by omega
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right d hb0
  have hgle : g ≤ b := Nat.le_of_dvd hb0 hgb
  have hgodd : Odd g := by
    obtain ⟨t, ht⟩ := hgd
    have hd2 : d % 2 = 1 := by omega
    rw [ht] at hd2
    exact (Nat.odd_mul.mp (Nat.odd_iff.mpr hd2)).1
  have h4g : Nat.Coprime 4 g := by
    have := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hgodd)
    norm_num at this
    exact this
  have hdiv : 4 * g ∣ d + b^2 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd h4g (four_dvd_of_odd hd8 hb)
      (dvd_add hgd (dvd_pow hgb two_ne_zero))
  set u := (d + b^2) / (4 * g) with hudef
  have hu : d + b^2 = 4*g*u := (Nat.mul_div_cancel' hdiv).symm
  have hb2 : b ≤ b^2 := Nat.le_self_pow two_ne_zero b
  have hb24 : b^2 ≤ b^4 := Nat.pow_le_pow_right hb0 (by norm_num)
  have hu1 : u ≠ 1 := by
    intro h1
    rw [h1] at hu
    have hb1 : b^4 = b^2 * b^2 := by ring
    nlinarith
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; omega
    · exact h
  have huodd : u % 2 = 1 := by
    have e : (d + b^2) % 8 = 4 := mod8_of_odd hd8 hb
    rw [hu] at e
    have hgu : (g*u) % 2 = 1 := by
      have : 4*g*u = 4*(g*u) := by ring
      omega
    exact Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr hgu)).2
  set p := u.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hu1
  have hpu : p ∣ u := Nat.minFac_dvd u
  have hp2u : p^2 ≤ u := Nat.minFac_sq_le_self hupos hnp
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpu
    omega
  have hpdb : p ∣ d + b^2 := by
    rw [hu]; exact Dvd.dvd.mul_left hpu (4*g)
  have hnd : ¬ p ∣ d := by
    intro hpd
    have hpb2 : p ∣ b^2 := (Nat.dvd_add_right hpd).mp hpdb
    have hpb : p ∣ b := hp.dvd_of_dvd_pow hpb2
    have hpg : p ∣ g := Nat.dvd_gcd hpd hpb
    have h1 : p*p ∣ d + b^2 := by
      rw [hu]
      have : p*p ∣ g*u := mul_dvd_mul hpg hpu
      have e : 4*g*u = 4*(g*u) := by ring
      rw [e]; exact Dvd.dvd.mul_left this 4
    have h2 : p*p ∣ b^2 := by rw [pow_two]; exact mul_dvd_mul hpb hpb
    have h3 : p*p ∣ d := (Nat.dvd_add_left h2).mp h1
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p h3))
  have hsize : 4*p^2 < d := by
    by_cases hg1 : g = 1
    · rw [hg1] at hu
      by_contra hs
      push Not at hs
      obtain ⟨k, hk⟩ := hpu
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · simp at hk; exact absurd (hk ▸ hp) hnp
        · omega
      have hpk : p ≤ k := Nat.minFac_le_of_dvd hk2 ⟨p, by rw [hk]; ring⟩
      have hkp : k ≠ p := by
        intro e
        apply hnsq p hp
        rw [hu, hk, e]; ring
      have hk1 : p + 1 ≤ k := by omega
      have hb1 : b^4 = b^2 * b^2 := by ring
      have hbig : 4*p ≤ b^2 := by nlinarith
      nlinarith
    · have hg3 : 3 ≤ g := by
        have := Nat.odd_iff.mp hgodd
        omega
      nlinarith
  exact split_of_dvd hd8 hp hp2 hpdb hnd hsize

/-- At most one odd k with k^4 < d makes d + k^2 four times a square. -/
theorem square_unique {d k c q q' : ℕ} (hk4 : k^4 < d) (hc4 : c^4 < d)
    (he : d + k^2 = 4*q^2) (he' : d + c^2 = 4*q'^2) : c = k := by
  have hk1 : k^4 = k^2 * k^2 := by ring
  have hc1 : c^4 = c^2 * c^2 := by ring
  rcases lt_trichotomy q q' with h | h | h
  · have : q + 1 ≤ q' := h
    have h1 : (q+1)^2 ≤ q'^2 := Nat.pow_le_pow_left this 2
    have h2 : 8*q ≤ c^2 := by nlinarith
    nlinarith
  · subst h
    have : c^2 = k^2 := by omega
    exact Nat.pow_left_injective two_ne_zero this
  · have : q' + 1 ≤ q := h
    have h1 : (q'+1)^2 ≤ q^2 := Nat.pow_le_pow_left this 2
    have h2 : 8*q' ≤ k^2 := by nlinarith
    nlinarith

theorem primesL_prime : ∀ p ∈ ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] : List ℕ),
    p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num

set_option maxRecDepth 100000 in
theorem finite_range (d : ℕ) (hsq : Squarefree d) (hd : 3315 < d) (hd8 : d % 8 = 3)
    (hle : d ≤ 100000) :
    ∃ p b : ℕ, p.Prime ∧ 0 < b ∧ b < p ∧ 4*p^2 < d ∧ 4*p ∣ d+b^2 := by
  have check : (List.range 12085).all (fun i => (3323 + 8*i == 4075) ||
      ([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79] : List ℕ).any fun p =>
        decide (4*p*p < 3323 + 8*i) && (List.range p).any fun b =>
          decide (0 < b) && decide ((3323 + 8*i + b*b) % (4*p) = 0)) = true := by
    decide +kernel
  have hi : 3323 + 8*((d - 3323)/8) = d := by omega
  have hc := List.all_eq_true.mp check ((d - 3323)/8) (List.mem_range.mpr (by omega))
  simp only [hi, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_range] at hc
  rcases hc with h | h
  · subst h
    exact absurd (Nat.isUnit_iff.mp (hsq 5 (by norm_num))) (by norm_num)
  · obtain ⟨p, hpL, hpd, b, hbp, hb0, hmod⟩ := h
    refine ⟨p, b, primesL_prime p hpL, hb0, hbp, by rw [pow_two, ← mul_assoc]; exact hpd, ?_⟩
    rw [pow_two]
    exact Nat.dvd_of_mod_eq_zero hmod

theorem main : H1 → H2 → OMA.R_oeis_a330165_R1.H1 := by
  intro h1 h2 d hsq hd hd8
  by_cases hsmall : d ≤ 100000
  · exact finite_range d hsq hd hd8 hsmall
  push Not at hsmall
  by_cases hA : ∃ c, c % 2 = 1 ∧ c^4 < d ∧ ¬ ((d + c^2) / (4 * Nat.gcd d c)).Prime ∧
      ∀ q : ℕ, q.Prime → d + c^2 ≠ 4*q^2
  · obtain ⟨c, hc, hc4, hnp, hnsq⟩ := hA
    exact composite_case hsq hd hd8 hc hc4 hnp hnsq
  have hA' : ∀ c, c % 2 = 1 → c^4 < d → ¬ ((d + c^2) / (4 * Nat.gcd d c)).Prime →
      ∃ q : ℕ, q.Prime ∧ d + c^2 = 4*q^2 := by
    intro c hc hc4 hnp
    by_contra hq
    push Not at hq
    exact hA ⟨c, hc, hc4, hnp, hq⟩
  by_cases hB : ∃ k q : ℕ, k % 2 = 1 ∧ k^4 < d ∧ q.Prime ∧ d + k^2 = 4*q^2
  · obtain ⟨k, q, hk, hk4, hq, he⟩ := hB
    apply h2 d k q hsq hsmall hd8 hk hk4 hq he
    intro c hc hc4 hck
    by_contra hnp
    obtain ⟨q', _, he'⟩ := hA' c hc hc4 hnp
    exact hck (square_unique hk4 hc4 he he')
  · apply h1 d hsq hsmall hd8
    intro c hc hc4
    by_contra hnp
    obtain ⟨q', hq', he'⟩ := hA' c hc hc4 hnp
    exact hB ⟨c, q', hc, hc4, hq', he'⟩

end OMA.R_oeis_a330165_R1_H1_R1
