import OMAReductions.R_oeis_a105402_R1_H2_R2

namespace OMA.R_oeis_a105402_R1_H2_R2_H1_R1

open Finset

private theorem not_dvd_geom_sum {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ¬ (p ∣ ∑ i ∈ Finset.range m, p ^ i) := by
  cases m with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ', pow_zero]
    intro hdvd
    have hsum : p ∣ ∑ i ∈ Finset.range k, p ^ (i + 1) := by
      refine Finset.dvd_sum fun i _ => ?_
      rw [pow_succ']
      exact dvd_mul_right p (p ^ i)
    have h1 : p ∣ 1 := (Nat.dvd_add_right hsum).mp hdvd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h1
    omega

private theorem three_dvd_geom_sum_three_of_mod_three_eq_one {p : ℕ} (hp : p % 3 = 1) :
    3 ∣ ∑ i ∈ Finset.range 3, p ^ i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hp' : p = 3 * (p / 3) + 1 := by omega
  refine ⟨3 * (p / 3) ^ 2 + 3 * (p / 3) + 1, ?_⟩
  nlinarith

private theorem geom_sum_prime_dvd_imp {m q p : ℕ} (hm : m.Prime) (hq : q.Prime)
    (hdvd : q ∣ ∑ i ∈ Finset.range m, p ^ i) :
    q = m ∨ m ∣ (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  set a : ZMod q := (p : ZMod q)
  have hsum : ∑ i ∈ Finset.range m, a ^ i = 0 := by
    have h0 : ((∑ i ∈ Finset.range m, p ^ i : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    simpa [a, Nat.cast_sum, Nat.cast_pow] using h0
  by_cases ha1 : a = 1
  · have hm0 : (m : ZMod q) = 0 := by
      simpa [ha1] using hsum
    have hqm : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp hm0
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hm).mp hqm)
  · have hpow : a ^ m = 1 := by
      have hmul : (∑ i ∈ Finset.range m, a ^ i) * (a - 1) = a ^ m - 1 :=
        geom_sum_mul a m
      rw [hsum, zero_mul] at hmul
      exact sub_eq_zero.mp hmul.symm
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow hm.ne_zero] at hpow
      exact zero_ne_one hpow
    have hord_dvd_m : orderOf a ∣ m := orderOf_dvd_of_pow_eq_one hpow
    have hord_ne1 : orderOf a ≠ 1 := fun h1 => ha1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf a = m :=
      (hm.eq_one_or_self_of_dvd _ hord_dvd_m).resolve_left hord_ne1
    have hfermat : a ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
    have hord_dvd_q : orderOf a ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
    exact Or.inr (hord_eq ▸ hord_dvd_q)

private theorem geom_sum_gt_one {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    1 < ∑ i ∈ Finset.range m, p ^ i := by
  have hsub : Finset.range 2 ⊆ Finset.range m := Finset.range_mono hm
  calc
    1 < 1 + p := by omega
    _ = ∑ i ∈ Finset.range 2, p ^ i := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    _ ≤ ∑ i ∈ Finset.range m, p ^ i := Finset.sum_le_sum_of_subset hsub

private theorem card_ge_two_of_closed {S : Finset ℕ} (hS_ne : S.Nonempty)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ 2 < p)
    (hclosed : ∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p ^ i).primeFactors ⊆ S) :
    2 ≤ S.card := by
  obtain ⟨p, hp⟩ := hS_ne
  have hp2 : 2 ≤ p := (hS_prime p hp).1.two_le
  obtain ⟨m, hm_prime, hm2, hsub⟩ := hclosed p hp
  have hs_gt1 : 1 < ∑ i ∈ range m, p ^ i := geom_sum_gt_one hp2 (by omega)
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : ∑ i ∈ range m, p ^ i ≠ 1)
  have hq_mem : q ∈ S := hsub (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩)
  have hq_ne : q ≠ p := by
    intro hqp
    subst hqp
    exact not_dvd_geom_sum hp2 (by omega) hq_dvd
  exact Finset.one_lt_card.mpr ⟨p, hp, q, hq_mem, hq_ne.symm⟩

/-- Branch 1: all primes in `S` satisfy `p ≡ 2 (mod 3)`, with cardinality `≥ 2` and cyclotomic
prime-factor constraints `q ≠ p ∧ (q = m ∨ m ∣ q - 1)`. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p ∧ p % 3 = 2) →
    (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧
      ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →
    False

/-- Branch 2: `S` contains at least one prime `p ≡ 1 (mod 3)`, where `3 ∉ S` forces `5 ≤ m`
for every `p ≡ 1 (mod 3)` in `S`, alongside `2 ≤ S.card` and cyclotomic prime-factor constraints. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, p.Prime ∧ 3 < p) → (∃ p ∈ S, p % 3 = 1) →
    (∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (p % 3 = 1 → 5 ≤ m) ∧
      (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧
      ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1)) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a105402_R1_H2_R2.H1 := by
  intro h1 h2 S hne hS h3 hclosed
  have hcard : 2 ≤ S.card := card_ge_two_of_closed hne hS hclosed
  have hS_gt3 : ∀ p ∈ S, p.Prime ∧ 3 < p := by
    intro p hp
    have ⟨hpr, hgt2⟩ := hS p hp
    refine ⟨hpr, ?_⟩
    have hne3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    omega
  have hmod_ne0 : ∀ p ∈ S, p % 3 ≠ 0 := by
    intro p hp hmod
    have ⟨hpr, hgt3⟩ := hS_gt3 p hp
    rcases hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  have henriched : ∀ p ∈ S, ∃ m : ℕ, m.Prime ∧ 2 < m ∧ (p % 3 = 1 → 5 ≤ m) ∧
      (∑ i ∈ range m, p ^ i).primeFactors ⊆ S ∧
      ∀ q ∈ (∑ i ∈ range m, p ^ i).primeFactors, q ≠ p ∧ (q = m ∨ m ∣ q - 1) := by
    intro p hp
    obtain ⟨m, hm_prime, hm2, hsub⟩ := hclosed p hp
    have hp2 : 2 ≤ p := (hS p hp).1.two_le
    refine ⟨m, hm_prime, hm2, ?_, hsub, ?_⟩
    · intro hpmod
      have hm_ne3 : m ≠ 3 := by
        intro hm3
        subst hm3
        have h3dvd : 3 ∣ ∑ i ∈ range 3, p ^ i :=
          three_dvd_geom_sum_three_of_mod_three_eq_one hpmod
        have hs_pos : ∑ i ∈ range 3, p ^ i ≠ 0 := by
          have := geom_sum_gt_one hp2 (by omega : 2 ≤ 3)
          omega
        exact h3 (hsub (Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hs_pos⟩))
      have hm_ne4 : m ≠ 4 := fun h => by subst h; exact absurd hm_prime (by decide)
      omega
    · intro q hq
      have ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
      refine ⟨?_, geom_sum_prime_dvd_imp hm_prime hq_prime hq_dvd⟩
      intro hqp
      subst hqp
      exact not_dvd_geom_sum hp2 (by omega) hq_dvd
  by_cases hex : ∃ p ∈ S, p % 3 = 1
  · exact h2 S hcard hS_gt3 hex henriched
  · refine h1 S hcard ?_ ?_
    · intro p hp
      have ⟨hpr, hgt3⟩ := hS_gt3 p hp
      have hne0 : p % 3 ≠ 0 := hmod_ne0 p hp
      have hne1 : p % 3 ≠ 1 := fun h => hex ⟨p, hp, h⟩
      exact ⟨hpr, hgt3, by omega⟩
    · intro p hp
      obtain ⟨m, hm_prime, hm2, -, hsub, hfac⟩ := henriched p hp
      exact ⟨m, hm_prime, hm2, hsub, hfac⟩

end OMA.R_oeis_a105402_R1_H2_R2_H1_R1
