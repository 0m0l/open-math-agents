import OMAReductions.R_Erdos385_erdos_385_parts_ii_R2

/-! Prime quotients yield composite witnesses because their next multiples are distinct. -/

namespace OMA.R_Erdos385_erdos_385_parts_ii_R2_H2_R1

open Filter

/-- A short interval prime quotient problem. Count primes just below the
square root for which the integer quotient is also prime. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ᶠ x : ℕ in atTop, ∃ S : Finset ℕ, K < S.card ∧
    ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ x / p ∧ x / p + 1 < 2 * p ∧ (x / p).Prime

/-- Uniqueness of the large odd prime factor of an even number below twice
its square. Two distinct such factors would force a third factor of at least two. -/
def H2 : Prop :=
  ∀ a p r : ℕ, Even a → 0 < a → p.Prime → r.Prime → 2 < p → 2 < r →
    p ∣ a → r ∣ a → a < 2 * p * p → a < 2 * r * r → p = r

theorem uniqueness : H2 := by
  intro a p r ev ha pp pr hp hr dp dr bp br
  by_contra ne
  have cp := (Nat.coprime_primes Nat.prime_two pp).mpr (by omega)
  have cr := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
  have cpr := (Nat.coprime_primes pp pr).mpr ne
  have d := cp.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp ev) dp
  have le := Nat.le_of_dvd ha
    ((Nat.coprime_mul_iff_left.mpr ⟨cr, cpr⟩).mul_dvd_of_dvd_of_dvd d dr)
  rcases le_total p r with h | h
  · exact (not_le_of_gt bp) ((Nat.mul_le_mul_left (2*p) h).trans le)
  · exact (not_le_of_gt br) ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 h)).trans le)

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_parts_ii_R2.H2 := by
  intro count unique M
  filter_upwards [eventually_atTop.2 (show ∃ N : ℕ, ∀ n ≥ N,
      ∃ S : Finset ℕ, M < S.card ∧ ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ (n-1) / p ∧
        (n-1) / p + 1 < 2 * p ∧ ((n-1) / p).Prime from by
    obtain ⟨N, h⟩ := eventually_atTop.1 (count M)
    exact ⟨N+1, fun n hn => h _ (by omega)⟩), eventually_ge_atTop 1] with n hs hn
  obtain ⟨S, hcard, good⟩ := hs
  let q := fun p : ℕ => (n-1) / p
  let f := fun p : ℕ => p * (q p + 1)
  have bounds (p : ℕ) (hp : p ∈ S) :
      n ≤ f p ∧ Even (f p) ∧ f p < 2 * p * p := by
    obtain ⟨pp, hp2, hq, hb, pq⟩ := good p hp
    change p ≤ q p at hq
    refine ⟨?_, ?_, ?_⟩
    · have h : n - 1 < p * (q p + 1) :=
        (Nat.div_lt_iff_lt_mul pp.pos).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm _ _)
      unfold f
      omega
    · have ho : Odd (q p) := pq.odd_of_ne_two (by change q p ≠ 2; omega)
      exact (ho.add_odd (by decide : Odd (1 : ℕ))).mul_left p
    · unfold f
      rw [Nat.mul_comm (2 * p) p]
      exact Nat.mul_lt_mul_of_pos_left hb pp.pos
  have inj : Set.InjOn f ↑S := by
    intro p hp r hr he
    obtain ⟨hl, ev, hu⟩ := bounds p hp
    apply unique (f p) p r ev (by omega) (good p hp).1 (good r hr).1
      (good p hp).2.1 (good r hr).2.1 (dvd_mul_right _ _) _ hu
    · rw [he]
      exact (bounds r hr).2.2
    · rw [he]
      exact dvd_mul_right _ _
  by_contra fail
  have sub : S.image f ⊆ Finset.Ico n (n+M) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_Ico.mpr ⟨(bounds p hp).1, ?_⟩
    by_contra! large
    obtain ⟨pp, hp2, hq, _, pq⟩ := good p hp
    change p ≤ q p at hq
    change (q p).Prime at pq
    have hm : 1 < p * q p := by nlinarith
    have fac := Nat.minFac_prime (show p * q p ≠ 1 by omega)
    have low : p ≤ (p * q p).minFac := by
      rcases fac.dvd_mul.mp (Nat.minFac_dvd _) with h | h
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq fac pp).mp h).symm
      · exact hq.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq fac pq).mp h).symm)
    apply fail
    refine ⟨p * q p, ⟨by omega, Nat.not_prime_mul pp.ne_one pq.ne_one⟩, ?_, ?_⟩
    · have h : p * q p ≤ n-1 := Nat.mul_div_le _ _
      omega
    · unfold f at large
      rw [Nat.mul_add, Nat.mul_one] at large
      omega
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj, Nat.card_Ico] at h
  omega

end OMA.R_Erdos385_erdos_385_parts_ii_R2_H2_R1
