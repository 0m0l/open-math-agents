import OMAReductions.R_oeis_a066426_R2

/-!
# Larger even endpoints in the additive totient problem

Credit: @rongou

At shift three, all positive multiples of three are excluded in both
orientations. The previous reduction bounds the even endpoint to twice a
power of three. In the larger-even orientation, removing one factor of
three from the odd endpoint leaves a squarefree number coprime to three
whose totient would be two modulo three. At shift fifteen the same argument
excludes a power of three as the odd part of the larger even endpoint.

At shifts three and fifteen a larger even endpoint twice a prime produces
the same equation for the odd endpoint: twice its totient plus three equals
the endpoint. The first step bounds both its size and its number of prime
factors. The second and third steps record the remaining arithmetic cases.

Source: https://oeis.org/A066426
-/

namespace OMA.R_oeis_a066426_R2_H2_R1

/-- A repeated prime divides both the number and its totient. -/
theorem squarefree_of_totient_relation {m c b : ℕ} (hc : m.Coprime c)
    (h : b * m.totient + c = m) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hm : p ∣ m := (dvd_mul_right p p).trans hpp
  have ht : p ∣ m.totient := by
    have hpow : p ^ (1 + 1) ∣ m := by simpa [pow_two] using hpp
    have hh := Nat.totient_dvd_of_dvd hpow
    rw [Nat.totient_prime_pow_succ hp] at hh
    simp only [pow_one] at hh
    exact (dvd_mul_right p (p - 1)).trans hh
  have hd : p ∣ b * m.totient := ht.trans (dvd_mul_left _ _)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hm ((Nat.dvd_add_right hd).mp (by rwa [h])))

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

/-- If the even number is three times its totient and nine divides it, the
larger even endpoint cannot give equality for shift 3 or 15. -/
theorem no_larger_smooth {n x o : ℕ} (hn : n = 3 ∨ n = 15) (hx : 3 ∣ x)
    (hsize : 3 * x = o + n) (hphi : x = o.totient + n.totient) : False := by
  let m := x - n / 3
  have ho : o = 3 * m := by rcases hn with rfl | rfl <;> dsimp [m] <;> omega
  have h3m : ¬3 ∣ m := by rcases hn with rfl | rfl <;> dsimp [m] <;> omega
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr h3m
  rw [ho, Nat.totient_mul hc, show Nat.totient 3 = 2 by decide] at hphi
  rcases hn with rfl | rfl
  · have hrel : 2 * m.totient + 1 = m := by
      change 2 * m.totient + 1 = x - 1
      rw [show Nat.totient 3 = 2 by decide] at hphi
      omega
    have hs := squarefree_of_totient_relation (Nat.coprime_one_right m) hrel
    have hm := squarefree_totient_mod_three hs h3m
    rw [show Nat.totient 3 = 2 by decide] at hphi
    omega
  · have ht : Nat.totient 15 = 8 := by decide
    rw [ht] at hphi
    have hrel : 2 * m.totient + 3 = m := by change 2 * m.totient + 3 = x - 5; omega
    have hs := squarefree_of_totient_relation hc.symm hrel
    have hm := squarefree_totient_mod_three hs h3m
    omega

/-- At shift 3 the complete multiples-of-three subfamily is impossible. -/
theorem shift_three_on_multiples {k : ℕ} (hk : 0 < k) (h3k : 3 ∣ k) :
    (k + 3).totient ≠ 2 + k.totient := by
  intro heq
  have hn : 3 ∈ ({3, 15, 21} : Finset ℕ) := by decide
  have ht : Nat.totient 3 = 2 := by decide
  by_cases hsmall : k ≤ 600
  · exact OMA.R_oeis_a066426_R2.finite_part 3 k hn hk hsmall (ht ▸ heq)
  have exclude (o e : ℕ) (ho : Odd o) (he : Even e) (hsize : 600 < o) (hepos : 0 < e)
      (h3e : 3 ∣ e) (h : (o = e + 3 ∧ o.totient = e.totient + (Nat.totient 3)) ∨
      (e = o + 3 ∧ e.totient = o.totient + (Nat.totient 3))) : False := by
    have hcard := OMA.R_oeis_a066426_R2.seven_odd_primes 3 o e hn ho he hsize h
    have hd : 128 ∣ o.totient := (pow_dvd_pow 2 hcard).trans
      (OMA.R_oeis_a066426_R2.two_pow_card_dvd o ho _ (Finset.erase_subset 3 _))
    obtain ⟨a, u, hu, hform, hphi⟩ := OMA.R_oeis_a066426_R2.even_endpoint e he hepos.ne'
    have hb := OMA.R_oeis_a066426_R2.even_factor_budget a u o 3 hu hn hd (by
      rw [← hphi]
      exact h.imp And.right And.right)
    obtain ⟨rfl, t, rfl⟩ := budget_at_three hu (hform ▸ h3e) (ht ▸ hb)
    rw [Nat.totient_prime_pow_succ Nat.prime_three] at hphi
    simp only [pow_zero, one_mul, Nat.reduceSub] at hphi hform
    rcases h with ⟨_, hs⟩ | ⟨hs, heq'⟩
    · apply no_smaller_smooth 3 0 t hn
      rw [hs, hphi] at hd
      change 128 ∣ 2 * 3 ^ t + Nat.totient 3
      simpa only [Nat.mul_comm (3 ^ t) 2] using hd
    · cases t with
      | zero => simp at hform; omega
      | succ j =>
        apply no_larger_smooth (n := 3) (x := 3 ^ (j + 1) * 2) (o := o) (Or.inl rfl)
        · exact (dvd_pow_self 3 (Nat.succ_ne_zero j)).trans (dvd_mul_right _ _)
        · rw [pow_succ (3 : ℕ) (j + 1)] at hform
          omega
        · omega
  rcases Nat.even_or_odd k with he | ho
  · exact exclude (k + 3) k (he.add_odd (by decide : Odd 3)) he (by omega) hk h3k
      (Or.inl ⟨rfl, by omega⟩)
  · exact exclude k (k + 3) ho (ho.add_odd (by decide : Odd 3)) (by omega) (by omega)
      (by omega) (Or.inr ⟨rfl, by omega⟩)

/-- Exclude a power of three as the odd part of the larger even endpoint. -/
theorem larger_pure_three {n o a t : ℕ} (hn : n = 3 ∨ n = 15) (ho : 0 < o)
    (hsize : 2 ^ (a + 1) * 3 ^ (t + 1) = o + n)
    (hm : 2 ^ a * (3 ^ (t + 1)).totient % 128 = n.totient)
    (hphi : 2 ^ a * (3 ^ (t + 1)).totient = o.totient + n.totient) : False := by
  have hfactor : 2 ^ a * (3 ^ (t + 1)).totient = 2 ^ (a + 1) * 3 ^ t := by
    rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 2 a]
    simp only [Nat.reduceSub]
    ring
  rw [hfactor] at hm hphi
  cases t with
  | zero =>
    simp only [pow_zero, mul_one] at hm hphi
    have hnon := Nat.totient_pos.mpr ho
    by_cases h : 6 ≤ a
    · have hg : 128 ∣ 2 ^ (a + 1) := pow_dvd_pow 2 (show 7 ≤ a + 1 by omega)
      rw [Nat.mod_eq_zero_of_dvd hg] at hm
      rcases hn with rfl | rfl <;> revert hm <;> decide
    · have hlt : 2 ^ (a + 1) < 128 := Nat.pow_lt_pow_right (by decide : 1 < 2) (show a + 1 < 7 by omega)
      rw [Nat.mod_eq_of_lt hlt] at hm
      omega
  | succ t =>
    apply no_larger_smooth hn (x := 2 ^ (a + 1) * 3 ^ (t + 1)) (o := o) _ _ hphi
    · exact (dvd_pow_self 3 (Nat.succ_ne_zero t)).trans (dvd_mul_left _ _)
    · rw [pow_succ (3 : ℕ) (t + 1)] at hsize
      nlinarith only [hsize]

/-- The two shifts share the same residual equation when the larger
endpoint is twice an odd prime. -/
theorem twice_prime_gap_three {n o p : ℕ} (hn : n = 3 ∨ n = 15)
    (hp : p.Prime) (he : 2 * p = o + n)
    (hphi : p.totient = o.totient + n.totient) :
    ¬3 ∣ o ∧ 2 * o.totient + 3 = o := by
  have hpr := Nat.totient_prime hp
  have hp1 := hp.pos
  have hgap : 2 * o.totient + 3 = o := by
    rcases hn with rfl | rfl <;>
      simp only [show Nat.totient 3 = 2 by decide, show Nat.totient 15 = 8 by decide] at hphi <;> omega
  refine ⟨?_, hgap⟩
  intro h3o
  have h3p : 3 ∣ p := by rcases hn with rfl | rfl <;> omega
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
  subst p
  rcases hn with rfl | rfl
  · have hh : o = 3 := by omega
    subst o
    revert hgap
    decide
  · omega

/-- Prime factors and size of an integer satisfying the gap-three equation
away from multiples of three. -/
def H1 : Prop :=
  ∀ o : ℕ, 2 * o.totient + 3 = o → ¬3 ∣ o →
    Squarefree o ∧ o % 6 = 5 ∧
    (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) ∧
    ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨
      (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o))

/-- The gap-three equation on the permitted squarefree prime supports. -/
def H2 : Prop :=
  ∀ o : ℕ, Squarefree o → o % 6 = 5 →
    (∀ p ∈ o.primeFactors, p % 6 = 5 ∧ (5 ∣ o → p % 5 ≠ 1)) →
    ((5 ∣ o ∧ 373 ≤ o.primeFactors.card ∧ 10 ^ 1263 < o) ∨
      (¬5 ∣ o ∧ 514 ≤ o.primeFactors.card ∧ 10 ^ 1752 < o)) →
    (((o + 3) / 2).Prime ∨ ((o + 15) / 2).Prime) →
    2 * o.totient + 3 ≠ o

/-- All remaining larger even endpoints, with the pure powers of three
and twice-prime families removed at shifts three and fifteen. -/
def H3 : Prop :=
  ∀ n ∈ ({3, 15, 21} : Finset ℕ), ∀ a u o : ℕ, Odd u → Odd o → 1 < u →
    (n = 3 → ¬3 ∣ o) →
    ((n = 3 ∨ n = 15) → (a ≠ 0 ∨ ¬u.Prime) ∧ ∀ t : ℕ, u ≠ 3 ^ (t + 1)) →
    2 ^ (a + u.primeFactors.card) ∣ n.totient →
    7 ≤ (o.primeFactors.erase 3).card → (2 ^ a * u.totient) % 128 = n.totient →
    2 ^ (a + 1) * u = o + n → 2 ^ a * u.totient ≠ o.totient + n.totient

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066426_R2.H2 := by
  intro hbound hgap hrest n hn a u o hu ho hbudget hcard hm he hphi
  have huo : 0 < u := by obtain ⟨j, hj⟩ := hu; omega
  have hop : 0 < o := by obtain ⟨j, hj⟩ := ho; omega
  have hnpos : 0 < n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  have hu1 : 1 < u := by
    by_contra! hh
    obtain rfl : u = 1 := by omega
    simp at hbudget hphi
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hnpos) hbudget
    have hpos := Nat.totient_pos.mpr hop
    omega
  by_cases hp : (n = 3 ∨ n = 15) ∧ a = 0 ∧ u.Prime
  · obtain ⟨hn', rfl, hpr⟩ := hp
    change 2 * u = o + n at he
    simp only [pow_zero, one_mul] at hphi
    obtain ⟨h3, hrel⟩ := twice_prime_gap_three hn' hpr he hphi
    obtain ⟨hsf, hres, hs, hsize⟩ := hbound o hrel h3
    apply hgap o hsf hres hs hsize _ hrel
    have hd : (o + n) / 2 = u := by omega
    rw [← hd] at hpr
    exact hn'.elim (fun h => Or.inl (h ▸ hpr)) (fun h => Or.inr (h ▸ hpr))
  · have hsm (hn' : n = 3 ∨ n = 15) (t : ℕ) : u ≠ 3 ^ (t + 1) := by
      rintro rfl
      exact larger_pure_three hn' hop he hm hphi
    have h3 (hn' : n = 3) : ¬3 ∣ o := by
      subst n
      intro h3o
      apply shift_three_on_multiples hop h3o
      have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hu.not_two_dvd_nat).pow_left (a + 1)
      rw [← he, Nat.totient_mul hc, Nat.totient_prime_pow_succ Nat.prime_two]
      simp only [Nat.reduceSub, mul_one]
      rw [hphi, show Nat.totient 3 = 2 by decide, Nat.add_comm]
    apply hrest n hn a u o hu ho hu1 h3 _ hbudget hcard hm he hphi
    intro hn'
    exact ⟨or_iff_not_imp_left.mpr (fun ha hpr => hp ⟨hn', by omega, hpr⟩), hsm hn'⟩

end OMA.R_oeis_a066426_R2_H2_R1
