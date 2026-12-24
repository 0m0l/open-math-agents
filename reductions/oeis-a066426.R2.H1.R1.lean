import OMAReductions.R_oeis_a066426_R2

/-!
# Smaller even endpoints in the additive totient problem

Credit: @rongou

When the even endpoint is twice a prime, shifts three and fifteen give a
composite solution of the quotient-two case of Lehmer's totient problem.
Shift twenty-one gives a solution to twice the totient equaling the number
plus one, this time away from multiples of three.

The first step bounds the odd endpoints whose totient is prime to three.
There must be at least 33 distinct prime divisors other than three. Either
omitting five from the endpoint or omitting five from its totient gives
the stronger bounds below. The lemma endpoint_bounds applies to both
orientations. Pure powers of three as the odd part of the smaller even
endpoint are impossible for all three shifts by reduction modulo 128.

Sources: https://oeis.org/A066426 and https://oeis.org/A050474
-/

namespace OMA.R_oeis_a066426_R2_H1_R1

/-- Bounds from the Euler product after removing the optional factor three. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → ¬3 ∣ m → ¬3 ∣ m.totient →
    7 ≤ m.primeFactors.card → 2 * m.totient ≤ m + 5 →
    (33 ≤ m.primeFactors.card ∧ 10 ^ 66 < m) ∧
    (¬5 ∣ m → 514 ≤ m.primeFactors.card ∧ 10 ^ 1752 < m) ∧
    (¬5 ∣ m.totient → 373 ≤ m.primeFactors.card ∧ 10 ^ 1263 < m)

/-- The quotient-two Lehmer equation at shifts three and fifteen. -/
def H2 : Prop :=
  ∀ o : ℕ, Squarefree o → ¬o.Prime → o % 3 = 1 → 3 ∣ o.totient →
    7 ≤ o.primeFactors.card →
    (((o - 3) / 2).Prime ∨ ((o - 15) / 2).Prime) → 2 * o.totient + 1 ≠ o

/-- The equation of A050474 for a candidate at shift twenty-one. -/
def H3 : Prop :=
  ∀ o : ℕ, Squarefree o → ¬o.Prime → ¬3 ∣ o → 7 ≤ o.primeFactors.card →
    (3 ∣ o.totient ∨ (373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o)) →
    ((o - 21) / 2).Prime → 2 * o.totient ≠ o + 1

/-- Remaining even endpoints with composite odd part or higher two-adic order. -/
def H4 : Prop :=
  ∀ n ∈ ({3, 15, 21} : Finset ℕ), ∀ a u o : ℕ, Odd u → Odd o →
    1 < u → (a ≠ 0 ∨ ¬u.Prime) → (∀ t : ℕ, u ≠ 3 ^ (t + 1)) →
    (n = 3 → ¬3 ∣ o) →
    (3 ∣ o.totient ∨
      ((33 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 66 < o) ∧
      (¬5 ∣ o → 514 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 1752 < o) ∧
      (¬5 ∣ o.totient → 373 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 1263 < o))) →
    2 ^ (a + u.primeFactors.card) ∣ n.totient →
    7 ≤ (o.primeFactors.erase 3).card → 128 ∣ 2 ^ a * u.totient + n.totient →
    o = 2 ^ (a + 1) * u + n → o.totient ≠ 2 ^ a * u.totient + n.totient

/-- In either orientation at most one factor of three is removed when the
totient is prime to three. After this division the totient is within an
additive error of five of the required doubled bound. -/
theorem remove_three {o : ℕ} (ho : Odd o) (ht : ¬3 ∣ o.totient)
    (h2 : 2 * o.totient ≤ o + 3) (h3 : 3 ∣ o → 3 * o.totient ≤ o + 15) :
    ∃ m : ℕ, Odd m ∧ ¬3 ∣ m ∧ ¬3 ∣ m.totient ∧ m ∣ o ∧ m ≤ o ∧
      m.primeFactors = o.primeFactors.erase 3 ∧ 2 * m.totient ≤ m + 5 := by
  by_cases hd : 3 ∣ o
  · have hbound := h3 hd
    obtain ⟨m, rfl⟩ := hd
    have hm : ¬3 ∣ m := by
      intro h
      have h9 : 9 ∣ 3 * m := Nat.mul_dvd_mul_left 3 h
      have hphi := Nat.totient_dvd_of_dvd h9
      rw [show Nat.totient 9 = 6 by decide] at hphi
      exact ht ((by decide : 3 ∣ 6).trans hphi)
    have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr hm
    have heq := Nat.totient_mul hcop
    rw [show Nat.totient 3 = 2 by decide] at heq
    have hnmem : 3 ∉ m.primeFactors := fun hp => hm (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨m, ?_, hm, ?_, dvd_mul_left _ _, by omega, ?_, by omega⟩
    · obtain ⟨j, hj⟩ := ho
      exact Nat.odd_iff.mpr (by omega)
    · intro hx
      exact ht (heq ▸ hx.trans (dvd_mul_left _ _))
    · rw [hcop.primeFactors_mul, Nat.prime_three.primeFactors, Finset.singleton_union,
        Finset.erase_insert hnmem]
  · have hnmem : 3 ∉ o.primeFactors := fun hp => hd (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨o, ho, hd, ht, dvd_rfl, le_rfl, (Finset.erase_eq_of_notMem hnmem).symm, by omega⟩

/-- Apply the bounds to the odd endpoint in either orientation of A066426. -/
theorem endpoint_bounds (hbound : H1) {n o e : ℕ} (hn : n ∈ ({3,15,21} : Finset ℕ))
    (ho : Odd o) (he : Even e) (hcard : 7 ≤ (o.primeFactors.erase 3).card)
    (h : (o = e + n ∧ o.totient = e.totient + n.totient) ∨
      (e = o + n ∧ e.totient = o.totient + n.totient)) :
    3 ∣ o.totient ∨
      ((33 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 66 < o) ∧
      (¬5 ∣ o → 514 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 1752 < o) ∧
      (¬5 ∣ o.totient → 373 ≤ (o.primeFactors.erase 3).card ∧ 10 ^ 1263 < o)) := by
  by_cases hd : 3 ∣ o.totient
  · exact Or.inl hd
  apply Or.inr
  have hn3 : 3 ∣ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  have hb3 (h3o : 3 ∣ o) : 3 * o.totient ≤ o + 15 := by
    have h2e := he.two_dvd
    have h6 : 6 ∣ e := by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact OMA.R_oeis_a066426_R2.endpoint_bound_at_three n o e hn h6 h
  obtain ⟨m, hodd, hm3, ht3, hdiv, hle, hf, hrat⟩ := remove_three ho hd
    (OMA.R_oeis_a066426_R2.odd_endpoint_bound n o e hn he h) hb3
  rw [← hf] at hcard ⊢
  obtain ⟨hbase, hnum, hphi⟩ := hbound m hodd hm3 ht3 hcard hrat
  refine ⟨⟨hbase.1, hbase.2.trans_le hle⟩, ?_, ?_⟩
  · intro h5
    obtain ⟨hc, hs⟩ := hnum fun hx => h5 (hx.trans hdiv)
    exact ⟨hc, hs.trans_le hle⟩
  · intro h5
    obtain ⟨hc, hs⟩ := hphi fun hx => h5 (hx.trans (Nat.totient_dvd_of_dvd hdiv))
    exact ⟨hc, hs.trans_le hle⟩

theorem squarefree_unit_gap {m : ℕ} (h : 2 * m.totient + 1 = m ∨ 2 * m.totient = m + 1) :
    Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hm : p ∣ m := (dvd_mul_right p p).trans hpp
  have hpow : p ^ (1 + 1) ∣ m := by simpa [pow_two] using hpp
  have hh := Nat.totient_dvd_of_dvd hpow
  rw [Nat.totient_prime_pow_succ hp, pow_one] at hh
  have ht : p ∣ 2 * m.totient := ((dvd_mul_right p (p - 1)).trans hh).trans (dvd_mul_left _ _)
  apply hp.ne_one
  apply Nat.dvd_one.mp
  rcases h with h | h
  · exact (Nat.dvd_add_right ht).mp (by rwa [h])
  · exact (Nat.dvd_add_right hm).mp (h ▸ ht)

theorem prod_mod_three {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, f p % 3 = 0 ∨ f p % 3 = 1) :
    (∏ p ∈ s, f p) % 3 = 0 ∨ (∏ p ∈ s, f p) % 3 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have ha := h p (Finset.mem_insert_self _ _)
    have hb := ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    rw [Finset.prod_insert hps, Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

/-- Off the multiples of three, a squarefree totient never has residue two. -/
theorem squarefree_totient_mod_three {m : ℕ} (hs : Squarefree m) (hm : ¬3 ∣ m) :
    m.totient % 3 = 0 ∨ m.totient % 3 = 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  apply prod_mod_three
  intro p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have h3 : ¬3 ∣ p := fun h => hm (h.trans hd)
  have hpos := hprime.pos
  omega

/-- The odd factor in a squarefree-support budget of one is a pure power of three. -/
theorem budget_at_three {a u : ℕ} (hu : Odd u) (h3 : 3 ∣ 2 ^ (a + 1) * u)
    (hb : 2 ^ (a + u.primeFactors.card) ∣ 2) :
    a = 0 ∧ ∃ t : ℕ, u = 3 ^ (t + 1) := by
  have hu0 : u ≠ 0 := by obtain ⟨j, hj⟩ := hu; omega
  have h3u : 3 ∣ u := by
    rcases Nat.prime_three.dvd_mul.mp h3 with ha | h
    · have := Nat.prime_three.dvd_of_dvd_pow ha
      omega
    · exact h
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3u, hu0⟩
  have hpos := Finset.card_pos.mpr ⟨3, hmem⟩
  have hone : a + u.primeFactors.card ≤ 1 := by
    by_contra! hh
    have : 4 ∣ 2 := (pow_dvd_pow 2 (show 2 ≤ a + u.primeFactors.card by omega)).trans hb
    omega
  refine ⟨by omega, ?_⟩
  have heq : u.primeFactors = {3} := by
    ext q
    rw [Finset.mem_singleton]
    exact ⟨fun hq => Finset.card_le_one.mp (by omega) q hq 3 hmem, fun hq => hq ▸ hmem⟩
  have hprod := Nat.prod_primeFactors_pow_factorization hu0
  rw [heq, Finset.prod_singleton] at hprod
  have hpos' := Nat.prime_three.factorization_pos_of_dvd hu0 h3u
  exact ⟨u.factorization 3 - 1, by rwa [show u.factorization 3 - 1 + 1 = u.factorization 3 by omega]⟩

theorem three_pow_mod_eight (t : ℕ) : 3 ^ t % 8 = 1 ∨ 3 ^ t % 8 = 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- A pure two-three support is incompatible with the smaller even endpoint
congruence, for each of the three shifts. -/
theorem no_smaller_smooth (n a t : ℕ) (hn : n ∈ ({3, 15, 21} : Finset ℕ)) :
    ¬128 ∣ 2 ^ (a + 1) * 3 ^ t + n.totient := by
  intro hd
  have hp := three_pow_mod_eight t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  by_cases h : 6 ≤ a
  · have h1 : 128 ∣ 2 ^ (a + 1) := pow_dvd_pow 2 (show 7 ≤ a + 1 by omega)
    have h2 : 128 ∣ 2 ^ (a + 1) * 3 ^ t := h1.trans (dvd_mul_right _ _)
    have h3 := (Nat.dvd_add_right h2).mp hd
    rcases hn with rfl | rfl | rfl <;> revert h3 <;> decide
  · rcases hn with rfl | rfl | rfl <;> interval_cases a <;>
      norm_num [show Nat.totient 3 = 2 by decide, show Nat.totient 15 = 8 by decide,
        show Nat.totient 21 = 12 by decide] at hd <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a066426_R2.H1 := by
  intro hbound hlehmer hplus hrest n hn a u o hu ho hb hc h128 he hphi
  have hn' : n = 3 ∨ n = 15 ∨ n = 21 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hn
  have hnv : n.totient = 2 ∨ n.totient = 8 ∨ n.totient = 12 := by
    rcases hn' with rfl | rfl | rfl <;> decide
  have h3n : 3 ∣ n := by rcases hn' with rfl | rfl | rfl <;> decide
  have hpow := (Nat.prime_two.coprime_iff_not_dvd.mpr hu.not_two_dvd_nat).pow_left (a + 1)
  have hte : (2 ^ (a + 1) * u).totient = 2 ^ a * u.totient := by
    rw [Nat.totient_mul hpow, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  have heven : Even (2 ^ (a + 1) * u) := by
    refine ⟨2 ^ a * u, ?_⟩
    rw [pow_succ]; ring
  have hbounds := endpoint_bounds hbound hn ho heven hc (Or.inl ⟨he, by rw [hte, hphi]⟩)
  have hnontriv : 1 < u := by
    have hpos : 0 < u := by obtain ⟨j, hj⟩ := hu; omega
    by_contra! hh
    obtain rfl : u = 1 := by omega
    simp at hb h128
    have hx := Nat.le_of_dvd (show 0 < n.totient by omega) hb
    omega
  have hnopow (t : ℕ) : u ≠ 3 ^ (t + 1) := by
    rintro rfl
    apply no_smaller_smooth n a t hn
    have eq : 2 ^ a * (3 ^ (t + 1)).totient = 2 ^ (a + 1) * 3 ^ t := by
      rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 2 a]
      simp only [Nat.reduceSub]; ring
    rwa [eq] at h128
  have hn3 (hn3 : n = 3) : ¬3 ∣ o := by
    subst n
    intro h3o
    have h3e : 3 ∣ 2 ^ (a + 1) * u := by omega
    obtain ⟨_, t, ht⟩ := budget_at_three hu h3e (by
      simpa only [show Nat.totient 3 = 2 by decide] using hb)
    exact hnopow t ht
  by_cases hp : a = 0 ∧ u.Prime
  · obtain ⟨rfl, hupr⟩ := hp
    change o = 2 * u + n at he
    simp only [pow_zero, one_mul, Nat.totient_prime hupr] at hphi
    have hu' := hupr.pos
    have h3o : ¬3 ∣ o := by
      intro h3o
      have h3u : 3 ∣ u := by omega
      have hu3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hupr).mp h3u
      exact hnopow 0 (by simpa using hu3.symm)
    have hnmem : 3 ∉ o.primeFactors := fun hp => h3o (Nat.dvd_of_mem_primeFactors hp)
    rw [Finset.erase_eq_of_notMem hnmem] at hc hbounds
    have hcomp : ¬o.Prime := by
      intro ho'
      rw [ho'.primeFactors, Finset.card_singleton] at hc
      omega
    have hpr : ((o - n) / 2).Prime := by rwa [show (o - n) / 2 = u by omega]
    by_cases hn21 : n = 21
    · subst n
      rw [show Nat.totient 21 = 12 by decide] at hphi
      have hrel : 2 * o.totient = o + 1 := by omega
      apply hplus o (squarefree_unit_gap (Or.inr hrel)) hcomp h3o hc _ hpr hrel
      rcases hbounds with h3 | ⟨_, h514, h373⟩
      · exact Or.inl h3
      apply Or.inr
      by_cases h5 : 5 ∣ o
      · exact h373 (by omega)
      · obtain ⟨hc', hs⟩ := h514 h5
        exact ⟨by omega, (pow_le_pow_right₀ (by decide : 1 ≤ (10:ℕ))
          (by decide : 1263 ≤ 1752)).trans_lt hs⟩
    · have hnsmall : n = 3 ∨ n = 15 := by omega
      have hrel : 2 * o.totient + 1 = o := by
        rcases hnsmall with rfl | rfl <;>
          simp only [show Nat.totient 3 = 2 by decide, show Nat.totient 15 = 8 by decide] at hphi <;> omega
      have hs := squarefree_unit_gap (Or.inl hrel)
      have hres := squarefree_totient_mod_three hs h3o
      exact hlehmer o hs hcomp (by omega) (by omega) hc
        (hnsmall.elim (fun h => Or.inl (h ▸ hpr)) (fun h => Or.inr (h ▸ hpr))) hrel
  · exact hrest n hn a u o hu ho hnontriv (by tauto) hnopow hn3 hbounds hb hc h128 he hphi

end OMA.R_oeis_a066426_R2_H1_R1
