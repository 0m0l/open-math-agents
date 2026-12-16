import OMAReductions.R_wp_de_polignac_s_conjecture_R1

/-!
Force a factor at each interior even offset by adjoining one fresh prime
to the modulus. Each new prime exceeds the gap, so neither endpoint is
lost. The only open input is a prime-pair assertion in progressions.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1

/-- Simultaneous primality in a progression with no fixed prime divisor. -/
def H1 : Prop :=
  ∀ k m a : ℕ, 0 < k → 0 < m → 2 ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → ¬ q ∣ a ∧ ¬ q ∣ a + 2 * k) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p ≡ a [MOD m] ∧ p.Prime ∧ (p + 2 * k).Prime

/-- A single extension of a residue class by a prescribed divisor. -/
def H2 : Prop :=
  ∀ m q a d : ℕ, q.Prime → 0 < m → m < q → d < q →
    ∃ b : ℕ, b ≡ a [MOD m] ∧ q ∣ b + d

lemma extend_class : H2 := by
  intro m q a d hq hm hmq hd
  have hco := hq.coprime_iff_not_dvd.mpr (show ¬ q ∣ m from
    fun h => hmq.not_ge (Nat.le_of_dvd hm h))
  obtain ⟨b, hb, hb'⟩ := Nat.chineseRemainder hco.symm a (q - d)
  refine ⟨b, hb, ((hb'.add_right d).dvd_iff (dvd_refl q)).mpr ?_⟩
  rw [Nat.sub_add_cancel hd.le]

lemma cover (h : H2) (k t : ℕ) (ht : t < k) :
    ∃ m a : ℕ, 0 < m ∧ 2 ∣ m ∧
    (∀ q : ℕ, q.Prime → q ∣ m → ¬ q ∣ a ∧ ¬ q ∣ a + 2 * k) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ t → ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r ∣ a + 2 * j := by
  induction t with
  | zero =>
    refine ⟨2, 1, by decide, dvd_refl _, ?_, fun j hj hj' => by omega⟩
    intro q hq hq2
    have he := Nat.prime_two.eq_one_or_self_of_dvd q hq2
    have := hq.two_le
    rcases he with hq1 | rfl
    · omega
    · omega
  | succ t ih =>
    obtain ⟨m, a, hm, h2, hc, hi⟩ := ih (by omega)
    obtain ⟨q, hlarge, hq⟩ := Nat.exists_infinite_primes (m + 2 * k + 1)
    obtain ⟨b, hb, hd⟩ := h m q a (2 * (t + 1)) hq hm (by omega) (by omega)
    refine ⟨m * q, b, Nat.mul_pos hm hq.pos, dvd_mul_of_dvd_left h2 _, ?_, ?_⟩
    · intro r hr hrm
      rcases hr.dvd_mul.mp hrm with hr' | hr'
      · obtain ⟨ha, ha'⟩ := hc r hr hr'
        exact ⟨fun d => ha ((hb.dvd_iff hr').mp d),
          fun d => ha' (((hb.add_right _).dvd_iff hr').mp d)⟩
      · have he := hq.eq_one_or_self_of_dvd r hr'
        have := hr.two_le
        obtain rfl : r = q := by omega
        constructor
        · intro d
          have := Nat.le_of_dvd (by omega : 0 < 2 * (t + 1)) ((Nat.dvd_add_iff_right d).mpr hd)
          omega
        · intro d
          rw [show b + 2 * k = b + 2 * (t + 1) + (2 * k - 2 * (t + 1)) by omega] at d
          have := Nat.le_of_dvd (by omega : 0 < 2 * k - 2 * (t + 1))
            ((Nat.dvd_add_iff_right hd).mpr d)
          omega
    · intro j hj hj'
      by_cases he : j = t + 1
      · subst j
        exact ⟨q, hq, dvd_mul_left _ _, hd⟩
      obtain ⟨r, hr, hrm, hra⟩ := hi j hj (by omega)
      exact ⟨r, hr, dvd_mul_of_dvd_left hrm _, ((hb.add_right _).dvd_iff hrm).mpr hra⟩

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R1.H2 := by
  intro hp h k hk M
  obtain ⟨m, a, hm, h2, hc, hi⟩ := cover h k (k - 1) (by omega)
  obtain ⟨p, hlarge, hb, hprime, hprime'⟩ := hp k m a hk hm h2 hc (M + m + 1)
  have hodd : ¬ 2 ∣ p := fun d => (hc 2 Nat.prime_two h2).1 ((hb.dvd_iff h2).mp d)
  refine ⟨p, by omega, by omega, hprime, hprime', ?_⟩
  intro j hj hj' hbad
  obtain ⟨r, hr, hrm, hra⟩ := hi j hj (by omega)
  have hd := ((hb.add_right (2 * j)).dvd_iff hrm).mpr hra
  have := hbad.eq_one_or_self_of_dvd r hd
  have := hr.two_le
  have := Nat.le_of_dvd hm hrm
  omega

end OMA.R_wp_de_polignac_s_conjecture_R1_H2_R1
