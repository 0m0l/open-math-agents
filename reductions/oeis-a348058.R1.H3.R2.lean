import OMAReductions.R_oeis_a348058_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @green87945
-- OEIS A348058, odd-witness step R1.H3 of @kimu3-slime.
-- An even witness factors as t*d with d its squarefree kernel. Its
-- congruence descends to offset m/t, and the converse lifts it back.
-- The local divisibility and the scaling for offset 1 are related to
-- Grau, Oller-Marcén and Sadornil, "On μ-Sondow Numbers", arXiv:2111.14211, Props. 3 and 5.

namespace OMA.R_oeis_a348058_R1_H3_R2

/-- An odd prime p has a direct squarefree witness unless a squarefree
offset-one solution divisible by p already supplies a witness by scaling. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 2 = 1 →
    (¬ ∃ D : ℕ, 1 < D ∧ 2 ∣ D ∧ Squarefree D ∧ p ∣ D ∧
      D ∣ (∑ q ∈ D.primeFactors, D / q) + 1) →
    ∃ d : ℕ, p < d ∧ 2 ∣ d ∧ Squarefree d ∧ d ∣ (∑ q ∈ d.primeFactors, d / q) + p

/-- An odd composite m has a direct squarefree witness unless a solution
for a proper divisor m/t lifts along t, using only primes already in d. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ¬ m.Prime → m % 2 = 1 →
    (¬ ∃ t d : ℕ, 1 < t ∧ t ∣ m ∧ m / t < d ∧ 2 ∣ d ∧ Squarefree d ∧
      t.primeFactors ⊆ d.primeFactors ∧ d ∣ (∑ q ∈ d.primeFactors, d / q) + m / t) →
    ∃ d : ℕ, m < d ∧ 2 ∣ d ∧ Squarefree d ∧ d ∣ (∑ q ∈ d.primeFactors, d / q) + m


lemma cancel_scale {t d u m : Nat} (ht : 0 < t)
    (hw : t * d ∣ t * u + m) : t ∣ m ∧ d ∣ u + m / t := by
  have hm : t ∣ m := (Nat.dvd_add_right (Nat.dvd_mul_right t u)).mp
    (Nat.dvd_trans (Nat.dvd_mul_right t d) hw)
  refine ⟨hm, (Nat.mul_dvd_mul_iff_left ht).mp ?_⟩
  simpa only [Nat.mul_add, Nat.mul_div_cancel' hm] using hw

lemma primeSum_smul {t d : ℕ} (ht : 0 < t) (hd : 0 < d)
    (hsub : t.primeFactors ⊆ d.primeFactors) :
    (∑ p ∈ (t * d).primeFactors, (t * d) / p) = t * (∑ p ∈ d.primeFactors, d / p) := by
  rw [Nat.primeFactors_mul ht.ne' hd.ne', Finset.union_eq_right.mpr hsub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => Nat.mul_div_assoc t (Nat.dvd_of_mem_primeFactors hp)

lemma normalize_witness {k m : ℕ} (hk : 0 < k)
    (hw : k ∣ (∑ p ∈ k.primeFactors, k / p) + m) :
    ∃ t d : ℕ, 0 < t ∧ 0 < d ∧ k = t * d ∧ d = (∏ p ∈ k.primeFactors, p) ∧
      d.primeFactors = k.primeFactors ∧ Squarefree d ∧ t.primeFactors ⊆ d.primeFactors ∧
      (∑ p ∈ k.primeFactors, k / p) = t * (∑ p ∈ d.primeFactors, d / p) ∧
      t ∣ m ∧ d ∣ (∑ p ∈ d.primeFactors, d / p) + m / t := by
  let d := ∏ p ∈ k.primeFactors, p
  let t := k / d
  have hd : 0 < d := by simpa [d, ← Nat.radical_eq_prod_primeFactors] using Nat.radical_pos k
  have hdk : d ∣ k := Nat.prod_primeFactors_dvd k
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hk hdk) hd
  have hkt : k = t * d := (Nat.div_mul_cancel hdk).symm
  have hf : d.primeFactors = k.primeFactors := Nat.primeFactors_prod_primeFactors k
  have hsq : Squarefree d := by
    rw [show d = _ by exact Nat.radical_eq_prod_primeFactors.symm]
    exact UniqueFactorizationMonoid.squarefree_radical
  have hsub : t.primeFactors ⊆ d.primeFactors := by
    rw [hf]
    exact Nat.primeFactors_mono (show t ∣ k from ⟨d, hkt⟩) hk.ne'
  have hsum : (∑ p ∈ k.primeFactors, k / p) = t * (∑ p ∈ d.primeFactors, d / p) := by
    calc (∑ p ∈ k.primeFactors, k / p) = (∑ p ∈ (t * d).primeFactors, (t * d) / p) := by rw [← hkt]
      _ = _ := primeSum_smul ht hd hsub
  have hscaled : t * d ∣ t * (∑ p ∈ d.primeFactors, d / p) + m := by
    rwa [← hkt, ← hsum]
  exact ⟨t, d, ht, hd, hkt, rfl, hf, hsq, hsub, hsum, cancel_scale ht hscaled⟩

/-- Modulo each prime divisor, the cofactor belonging to that prime is the
only summand that need not vanish. -/
theorem prime_dvd_cofactor_add {d u p : ℕ} (hp : p ∈ d.primeFactors)
    (h : d ∣ (∑ q ∈ d.primeFactors, d / q) + u) :
    p ∣ d / p + u := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have hrest : p ∣ ∑ q ∈ d.primeFactors.erase p, d / q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    have pq := (Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors hmem)).mpr hne.symm
    exact (Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hmem)).mpr
      (pq.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hmem) pd)
  have hsum := pd.trans h
  rw [← Finset.sum_erase_add _ _ hp, Nat.add_assoc] at hsum
  exact (Nat.dvd_add_right hrest).mp hsum

/-- A squarefree core and the reduced offset must be coprime. -/
theorem coprime_of_core_dvd {d u : ℕ} (hs : Squarefree d)
    (h : d ∣ (∑ q ∈ d.primeFactors, d / q) + u) : d.Coprime u := by
  apply Nat.coprime_of_dvd
  intro p pp pd pu
  have hp : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨pp, pd, hs.ne_zero⟩
  have hquot := (Nat.dvd_add_left pu).mp (prime_dvd_cofactor_add hp h)
  exact Nat.squarefree_iff_prime_squarefree.mp hs p pp ((Nat.dvd_div_iff_mul_dvd pd).mp hquot)

/-- The multiplicative factor in a core decomposition is intrinsic. -/
theorem gcd_eq_scale {k m t d u : ℕ} (hk : k = t*d) (hm : m = t*u)
    (hs : Squarefree d) (h : d ∣ (∑ q ∈ d.primeFactors, d / q) + u) :
    k.gcd m = t := by
  rw [hk, hm, Nat.gcd_mul_left, (coprime_of_core_dvd hs h).gcd_eq_one, mul_one]

/-- If the multiplier introduces no new prime, it too is coprime to the
reduced offset. Thus t is a unitary divisor of m = t*u. -/
theorem coprime_scale_of_support {t d u : ℕ} (ht : t ≠ 0)
    (hsub : t.primeFactors ⊆ d.primeFactors) (hdu : d.Coprime u) : t.Coprime u := by
  apply Nat.coprime_of_dvd
  intro p pp pt pu
  have pd := Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨pp, pt, ht⟩))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, pp, pd, pu⟩) hdu

/-- A prime power has no unitary divisors except 1 and itself. -/
theorem unitary_prime_power_cases {p e t u : ℕ} (pp : p.Prime)
    (hm : p^e = t*u) (htu : t.Coprime u) : t = 1 ∨ t = p^e := by
  have ht : t ∣ p^e := ⟨u, hm⟩
  have hu : u ∣ p^e := ⟨t, hm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨i, _, hit⟩ := (Nat.dvd_prime_pow pp).mp ht
  obtain ⟨j, _, hju⟩ := (Nat.dvd_prime_pow pp).mp hu
  cases i with
  | zero => exact Or.inl (by simpa using hit)
  | succ i =>
    cases j with
    | zero => exact Or.inr (by simpa [hju] using hm.symm)
    | succ j =>
      have pt : p ∣ t := by rw [hit, pow_succ]; exact dvd_mul_left _ _
      have pu : p ∣ u := by rw [hju, pow_succ]; exact dvd_mul_left _ _
      exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, pp, pt, pu⟩) htu)

/-- For a multiplier supported on D, this is the forward construction of
Grau, Oller-Marcén and Sadornil, On μ-Sondow Numbers, Proposition 3. -/
theorem weak_primary_family {m D : ℕ} (hm : 0 < m) (hD : 1 < D) (he : 2 ∣ D)
    (hs : m.primeFactors ⊆ D.primeFactors)
    (hw : D ∣ (∑ p ∈ D.primeFactors, D / p) + 1) :
    m < m * D ∧ 2 ∣ m * D ∧
      m * D ∣ (∑ p ∈ (m * D).primeFactors, (m * D) / p) + m := by
  refine ⟨by simpa using Nat.mul_lt_mul_of_pos_left hD hm,
    he.trans (dvd_mul_left D m), ?_⟩
  rw [primeSum_smul hm (by omega) hs]
  simpa only [Nat.mul_add, Nat.mul_one] using (mul_dvd_mul_left m hw)

/-- The single choice D = 42 gives an explicit even witness for every
input whose prime factors are drawn from 3 and 7. -/
theorem family_42 (i j : ℕ) :
    let m := 3 ^ i * 7 ^ j
    m < m * 42 ∧ 2 ∣ m * 42 ∧
      m * 42 ∣ (∑ p ∈ (m * 42).primeFactors, (m * 42) / p) + m := by
  dsimp only
  have h42 : (42 : ℕ).primeFactors = {2, 3, 7} := by
    rw [show (42 : ℕ) = 2 * (3 * 7) by decide, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
      Nat.prime_three.primeFactors, (show Nat.Prime 7 by decide).primeFactors]
    decide
  apply weak_primary_family (by positivity) (by decide) (by decide) _
    (by rw [h42]; decide)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rcases pp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h | h
  · have hp3 := pp.dvd_of_dvd_pow h
    exact Nat.mem_primeFactors.mpr ⟨pp, hp3.trans (by decide : 3 ∣ 42), by decide⟩
  · have hp7 := pp.dvd_of_dvd_pow h
    exact Nat.mem_primeFactors.mpr ⟨pp, hp7.trans (by decide : 7 ∣ 42), by decide⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- For the odd input 63 the least even witness in the parent step is 702. -/
theorem least_even_witness_63 :
    IsLeast {k : ℕ | 63 < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + 63} 702 := by
  constructor
  · change 63 < 702 ∧ 2 ∣ 702 ∧ 702 ∣ (∑ p ∈ (702 : ℕ).primeFactors, 702 / p) + 63
    decide +kernel
  · intro k hk
    change 63 < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + 63 at hk
    by_contra! h
    obtain ⟨i, hi⟩ := hk.2.1
    have hrange : i < 351 := by omega
    have check : ∀ x : Fin 351, 63 < 2 * x.val →
        ¬ (2 * x.val) ∣ (∑ p ∈ (2 * x.val).primeFactors, (2 * x.val) / p) + 63 := by
      decide +kernel
    subst k
    exact check ⟨i, hrange⟩ hk.1 hk.2.2


/-- Without the evenness requirement, the least witness for 63 is 85. -/
theorem least_witness_63 :
    IsLeast {k : ℕ | 63 < k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + 63} 85 := by
  constructor
  · change 63 < 85 ∧ 85 ∣ (∑ p ∈ (85 : ℕ).primeFactors, 85 / p) + 63
    decide +kernel
  · intro k hk
    change 63 < k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + 63 at hk
    by_contra! h
    have check : ∀ x : Fin 85, 63 < x.val →
        ¬ x.val ∣ (∑ p ∈ x.val.primeFactors, x.val / p) + 63 := by
      decide +kernel
    exact check ⟨k, h⟩ hk.1 hk.2


/-- An arbitrary even witness exists exactly when a squarefree core for a
divisor of m exists with the required support and strict size bound. -/
theorem witness_iff (m : ℕ) (hm : m % 2 = 1) :
    (∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + m) ↔
    ∃ t d : ℕ, t ∣ m ∧ m / t < d ∧ 2 ∣ d ∧ Squarefree d ∧
      t.primeFactors ⊆ d.primeFactors ∧ d ∣ (∑ p ∈ d.primeFactors, d / p) + m / t := by
  constructor
  · rintro ⟨k, hmk, he, hw⟩
    obtain ⟨t, d, ht, _, hk, _, hfac, hs, hsub, _, htm, hred⟩ :=
      normalize_witness (by omega : 0 < k) hw
    have hd2 : 2 ∣ d := Nat.dvd_of_mem_primeFactors (p := 2) (by
      rw [hfac]
      exact Nat.prime_two.mem_primeFactors he (by omega))
    have hbound : t * (m / t) < t*d := by rwa [Nat.mul_div_cancel' htm, ← hk]
    exact ⟨t, d, htm, Nat.lt_of_mul_lt_mul_left hbound, hd2, hs, hsub, hred⟩
  · rintro ⟨t, d, htm, hlt, he, _, hsub, hw⟩
    have ht : 0 < t := Nat.pos_of_dvd_of_pos htm (by omega)
    have hm' := Nat.mul_div_cancel' htm
    have hmk := Nat.mul_lt_mul_of_pos_left hlt ht
    rw [hm'] at hmk
    refine ⟨t*d, hmk, he.trans (dvd_mul_left _ _), ?_⟩
    rw [primeSum_smul ht ((Nat.zero_le _).trans_lt hlt) hsub]
    simpa only [Nat.mul_add, hm'] using (mul_dvd_mul_left t hw)

private theorem direct_witness {m : ℕ}
    (h : ∃ d : ℕ, m < d ∧ 2 ∣ d ∧ Squarefree d ∧ d ∣ (∑ q ∈ d.primeFactors, d/q) + m) :
    ∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ q ∈ k.primeFactors, k/q) + m := by
  obtain ⟨d, hlt, he, _, hdvd⟩ := h
  exact ⟨d, hlt, he, hdvd⟩

/-- Both proposed obstructions are necessary consequences of the parent
step, in addition to being sufficient for it. -/
theorem necessary (hx : OMA.R_oeis_a348058_R1.H3) : H1 ∧ H2 := by
  constructor
  · intro p hp hodd hn
    obtain ⟨t, d, htp, hlt, he, hs, hsub, hw⟩ := (witness_iff p hodd).mp (hx p hodd)
    rcases (Nat.dvd_prime hp).mp htp with h | h
    · subst t
      exact ⟨d, by simpa using hlt, he, hs, by simpa using hw⟩
    · subst t
      rw [Nat.div_self hp.pos] at hlt hw
      exact False.elim (hn ⟨d, hlt, he, hs,
        Nat.dvd_of_mem_primeFactors (hsub hp.mem_primeFactors_self), hw⟩)
  · intro m hm _ hodd hn
    obtain ⟨t, d, htm, hlt, he, hs, hsub, hw⟩ := (witness_iff m hodd).mp (hx m hodd)
    have ht : 0 < t := Nat.pos_of_dvd_of_pos htm (by omega)
    by_cases h : t = 1
    · subst t
      exact ⟨d, by simpa using hlt, he, hs, by simpa using hw⟩
    · exact False.elim (hn ⟨t, d, by omega, htm, hlt, he, hs, hsub, hw⟩)

theorem main : H1 → H2 → OMA.R_oeis_a348058_R1.H3 := by
  intro h₁ h₂ m hodd
  by_cases hm : m = 1
  · subst m
    exact ⟨2, by decide, by decide, by rw [Nat.prime_two.primeFactors, Finset.sum_singleton]⟩
  by_cases hp : m.Prime
  · by_cases inherited : ∃ D : ℕ, 1 < D ∧ 2 ∣ D ∧ Squarefree D ∧ m ∣ D ∧
        D ∣ (∑ q ∈ D.primeFactors, D/q) + 1
    · obtain ⟨d, hlt, he, hs, hmd, hw⟩ := inherited
      apply (witness_iff m hodd).mpr
      refine ⟨m, d, dvd_refl _, ?_, he, hs, Nat.primeFactors_mono hmd hs.ne_zero, ?_⟩
      · rwa [Nat.div_self hp.pos]
      · rwa [Nat.div_self hp.pos]
    · exact direct_witness (h₁ m hp hodd inherited)
  · by_cases inherited : ∃ t d : ℕ, 1 < t ∧ t ∣ m ∧ m/t < d ∧ 2 ∣ d ∧ Squarefree d ∧
        t.primeFactors ⊆ d.primeFactors ∧ d ∣ (∑ q ∈ d.primeFactors, d/q) + m/t
    · obtain ⟨t, d, _, htm, hlt, he, hs, hsub, hw⟩ := inherited
      exact (witness_iff m hodd).mpr ⟨t, d, htm, hlt, he, hs, hsub, hw⟩
    · exact direct_witness (h₂ m (by omega) hp hodd inherited)

theorem exact_split : (H1 ∧ H2) ↔ OMA.R_oeis_a348058_R1.H3 :=
  ⟨fun h => main h.1 h.2, necessary⟩

end OMA.R_oeis_a348058_R1_H3_R2

