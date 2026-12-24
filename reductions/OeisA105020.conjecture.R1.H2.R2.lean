import OMAReductions.R_OeisA105020_conjecture_R1

-- Reduction OeisA105020.conjecture.R1.H2.R2 of step OeisA105020.conjecture.R1.H2
-- Credit: @kumagi

/-!
# A parity sieve with a switched divisor sum

For x = N - p with no prime divisor up to the fifth root of N, the
Liouville weight detects odd factor counts. In the composite case
the two smallest prime factors give a divisor d in a short range.
We charge such exceptions to a sum over d and the complementary
factor k. The two estimates below remain conjectural.
-/

namespace OMA.R_OeisA105020_conjecture_R1_H2_R2

open Finset ArithmeticFunction

/-- A one-sided bound on the parity bias among sifted complements. -/
def H1 : Prop :=
  ∀ m : ℕ, 63 ≤ m →
    let N := 4 * m + 2
    let R := (range N).filter fun p => p.Prime ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5
    5 * (∑ p ∈ R, liouville (N - p)) ≤ (R.card : ℤ)

/-- An upper bound counting incidences with multiplicity. Neither d nor k
is required to have a prescribed number of prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, 63 ≤ m →
    let N := 4 * m + 2
    let R := (range N).filter fun p => p.Prime ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5
    let D := (Icc 2 N).filter fun d =>
      ¬ d.Prime ∧ N ^ 2 < d ^ 5 ∧ d ^ 3 ≤ N ^ 2 ∧ N < d.minFac ^ 5
    let K := fun d : ℕ => (Icc 2 (N / d)).filter fun k =>
      d ≤ k ^ 2 ∧ N < k.minFac ^ 5 ∧ (N - d * k).Prime
    3 * (∑ d ∈ D, (K d).card) < R.card

lemma prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

lemma split_factor {x : ℕ} (hx : 1 < x) (hc : ¬ x.Prime) :
    ∃ t, x = x.minFac * t ∧ 1 < t := by
  obtain ⟨t, ht⟩ := Nat.minFac_dvd x
  refine ⟨t, ht, ?_⟩
  have hp := Nat.minFac_prime (n := x) (by omega)
  by_contra! h
  interval_cases t
  · simp at ht
    omega
  · rw [mul_one] at ht
    exact hc (ht.symm ▸ hp : Nat.Prime x)

/-- The product of the two least factors, including repetitions, lies
strictly above N^(2/5) and at most N^(2/3). -/
lemma factor_pair {x N : ℕ} (hx : 1 < x) (hN : x ≤ N) (hr : N < x.minFac ^ 5)
    (hc : ¬ x.Prime) (hs : liouville x = -1) :
    ∃ d k : ℕ, x = d * k ∧ 2 ≤ d ∧ d ≤ N ∧ ¬ d.Prime ∧
      N ^ 2 < d ^ 5 ∧ d ^ 3 ≤ N ^ 2 ∧ N < d.minFac ^ 5 ∧
      2 ≤ k ∧ k ≤ N / d ∧ d ≤ k ^ 2 ∧ N < k.minFac ^ 5 := by
  obtain ⟨t, ht, ht'⟩ := split_factor hx hc
  let a := x.minFac
  let b := t.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hb : b.Prime := Nat.minFac_prime (by omega)
  change x = a * t at ht
  have htc : ¬ t.Prime := by
    intro hp
    have h := congrArg (fun u : ℕ => liouville u) ht
    change liouville x = liouville (a * t) at h
    rw [hs, liouville_apply_mul, prime_sign ha, prime_sign hp] at h
    norm_num at h
  obtain ⟨k, hk, hk'⟩ := split_factor ht' htc
  change t = b * k at hk
  have htk : k ∣ t := ⟨b, hk.trans (mul_comm b k)⟩
  have htx : t ∣ x := ⟨a, ht.trans (mul_comm a t)⟩
  have hab : a ≤ b := Nat.minFac_le_of_dvd hb.two_le ((Nat.minFac_dvd t).trans htx)
  have hbk : b ≤ k := Nat.minFac_le_of_dvd hk' htk
  let d := a * b
  have hd : 2 ≤ d := by
    exact ha.two_le.trans (Nat.le_mul_of_pos_right a hb.pos)
  have hdk : x = d * k := ht.trans (by rw [hk, ← mul_assoc])
  have hsq : d ≤ k ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (hab.trans hbk) hbk
  have rough : ∀ u : ℕ, 1 < u → u ∣ x → N < u.minFac ^ 5 := by
    intro u hu hux
    have hp := Nat.minFac_prime (n := u) (by omega)
    exact hr.trans_le (Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd u).trans hux)) 5)
  have hdx : d ∣ x := ⟨k, hdk⟩
  refine ⟨d, k, hdk, hd, (Nat.le_of_dvd (by omega) hdx).trans hN,
    Nat.not_prime_mul ha.ne_one hb.ne_one, ?_, ?_, rough d hd hdx, hk', ?_, hsq,
    rough k hk' (htk.trans htx)⟩
  · change N < a ^ 5 at hr
    calc
      N ^ 2 = N * N := sq N
      _ < a ^ 5 * b ^ 5 := Nat.mul_lt_mul_of_lt_of_lt hr
        (hr.trans_le (Nat.pow_le_pow_left hab 5))
      _ = d ^ 5 := (mul_pow a b 5).symm
  · calc
      d ^ 3 = d ^ 2 * d := pow_succ d 2
      _ ≤ d ^ 2 * k ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = x ^ 2 := by rw [← mul_pow, ← hdk]
      _ ≤ N ^ 2 := Nat.pow_le_pow_left hN 2
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [mul_comm, ← hdk]
    exact hN

/-- Each exceptional p occurs in the image of the switched sum. Multiple
factorizations with the same product cause no problem for this upper bound. -/
lemma switched (N : ℕ) :
    let R := (range N).filter fun p => p.Prime ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5
    let D := (Icc 2 N).filter fun d =>
      ¬ d.Prime ∧ N ^ 2 < d ^ 5 ∧ d ^ 3 ≤ N ^ 2 ∧ N < d.minFac ^ 5
    let K := fun d : ℕ => (Icc 2 (N / d)).filter fun k =>
      d ≤ k ^ 2 ∧ N < k.minFac ^ 5 ∧ (N - d * k).Prime
    (R.filter fun p => ¬ (N - p).Prime ∧ liouville (N - p) = -1).card ≤
      ∑ d ∈ D, (K d).card := by
  intro R D K
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z => N - z.1 * z.2
  have sub : (R.filter fun p => ¬ (N - p).Prime ∧ liouville (N - p) = -1) ⊆
      (D.sigma K).image f := by
    intro p hp
    obtain ⟨hR, hc, hs⟩ := mem_filter.mp hp
    obtain ⟨_, hprime, hx, hr⟩ := mem_filter.mp hR
    obtain ⟨d, k, he, hd, hu, hn, hlo, hhi, hd', hk, hv, hsq, hk'⟩ :=
      factor_pair hx (Nat.sub_le N p) hr hc hs
    have heq : N - d * k = p := by omega
    refine mem_image.mpr ⟨⟨d, k⟩, mem_sigma.mpr ⟨?_, ?_⟩, heq⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, hu⟩, hn, hlo, hhi, hd'⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hv⟩, hsq, hk', heq.symm ▸ hprime⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_sigma D K).le)

lemma parity_count (N : ℕ) (R : Finset ℕ) (h : ∀ p ∈ R, 1 < N - p) :
    (R.card : ℤ) ≤ (∑ p ∈ R, liouville (N - p)) +
      2 * ((R.filter fun p => (N - p).Prime).card : ℤ) +
      2 * ((R.filter fun p => ¬ (N - p).Prime ∧ liouville (N - p) = -1).card : ℤ) := by
  have hsum : (∑ _p ∈ R, (1 : ℤ)) ≤
      ∑ p ∈ R, (liouville (N - p) + 2 * (if (N - p).Prime then 1 else 0) +
        2 * (if ¬ (N - p).Prime ∧ liouville (N - p) = -1 then 1 else 0)) := by
    apply sum_le_sum
    intro p hp
    have hsign : liouville (N - p) = 1 ∨ liouville (N - p) = -1 := by
      have hx := h p hp
      rw [liouville_apply (by omega : N - p ≠ 0)]
      exact neg_one_pow_eq_or ℤ _
    rcases hsign with hs | hs <;> by_cases hpr : (N - p).Prime <;> norm_num [hs, hpr]
  simpa only [sum_add_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]
    using hsum

/-- Under the two estimates, more than one in fifteen sifted complements
are prime. This lower bound counts distinct ordered representations. -/
lemma quantitative (h₁ : H1) (h₂ : H2) :
    ∀ m : ℕ, 63 ≤ m →
    let N := 4 * m + 2
    let R := (range N).filter fun p => p.Prime ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5
    R.card < 15 * (R.filter fun p => (N - p).Prime).card := by
  intro m hm N R
  have h := parity_count N R (fun _ hp => (mem_filter.mp hp).2.2.1)
  have hL := h₁ m hm
  have hC := h₂ m hm
  have hS := switched N
  dsimp only at hL hC hS
  dsimp only [R, N] at *
  omega

set_option maxHeartbeats 2000000 in
lemma small (m : ℕ) (hm : 0 < m) (h : m < 63) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 4 * m + 2 = p + q := by
  have cert : ∀ i : Fin 62, ∃ j : Fin 10, Nat.Prime (2 * j.val + 3) ∧
      Nat.Prime (4 * (i.val + 1) + 2 - (2 * j.val + 3)) := by decide +kernel
  obtain ⟨j, hp, hq⟩ := cert ⟨m - 1, by omega⟩
  dsimp only at hq
  rw [Nat.sub_add_cancel hm] at hq
  refine ⟨_, _, hp, hq, ?_⟩
  have := hq.two_le
  omega

theorem main : H1 → H2 → OMA.R_OeisA105020_conjecture_R1.H2 := by
  intro h₁ h₂ m hm
  by_cases h : m < 63
  · exact small m hm h
  have hq := quantitative h₁ h₂ m (by omega)
  dsimp only at hq
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hq))
  obtain ⟨hr, hprime⟩ := mem_filter.mp hp
  obtain ⟨hpn, hpp, _⟩ := mem_filter.mp hr
  have := mem_range.mp hpn
  exact ⟨p, _, hpp, hprime, by omega⟩

end OMA.R_OeisA105020_conjecture_R1_H2_R2
