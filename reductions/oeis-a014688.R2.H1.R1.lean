import OMAReductions.R_oeis_a014688_R2

-- Reduction oeis-a014688.R2.H1.R1 of step oeis-a014688.R2.H1
-- Credit: @ordinarybob

namespace OMA.R_oeis_a014688_R2_H1_R1

open scoped Classical

theorem rough_composite {z m : ℕ} (hm : 2 ≤ m) (hsize : m ≤ z^3)
    (hr : z < m.minFac) (hc : ¬m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p * q = m := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hmq⟩ : p ∣ m := Nat.minFac_dvd m
  have hq : 2 ≤ q := by
    by_contra h
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at hmq
      omega
    · have he : m = p := by simpa using hmq
      exact hc (he.symm ▸ hp)
  have hqd : q ∣ m := hmq ▸ dvd_mul_left q p
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq hqd
  refine ⟨p, q, hp, ?_, hr, hpq, hmq.symm⟩
  by_contra hcomp
  have hpr : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hqd)
  have hsq : p^2 ≤ q :=
    (Nat.pow_le_pow_left hpr 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  have hcube : p^3 ≤ m := calc
    p^3 = p * p^2 := by ring
    _ ≤ p * q := Nat.mul_le_mul_left p hsq
    _ = m := hmq.symm
  have hlt : z^3 < p^3 := Nat.pow_lt_pow_left hr (by decide)
  omega

theorem pair_rough {z m : ℕ}
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p * q = m) :
    z < m.minFac ∧ ¬m.Prime := by
  obtain ⟨p, q, hp, hq, hzp, hpq, rfl⟩ := h
  refine ⟨?_, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  have hprod : p * q ≠ 1 := by
    have := hp.two_le
    have := hq.two_le
    nlinarith
  have hr := Nat.minFac_prime hprod
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
  · rcases (Nat.dvd_prime hp).mp hd with he | he
    · exact (hr.ne_one he).elim
    · rwa [he]
  · rcases (Nat.dvd_prime hq).mp hd with he | he
    · exact (hr.ne_one he).elim
    · rw [he]
      omega

theorem counts (z : ℕ) (hz : 2 ≤ z) (w : Finset ℕ) (f : ℕ → ℕ)
    (size : ∀ n ∈ w, z < f n ∧ f n ≤ z^3) :
    (w.filter fun n => (f n).Prime).card +
      (w.filter fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p*q = f n).card =
      (w.filter fun n => z < (f n).minFac).card := by
  classical
  let rough := w.filter fun n => z < (f n).minFac
  have primes : rough.filter (fun n => (f n).Prime) = w.filter (fun n => (f n).Prime) := by
    ext n
    simp only [rough, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, h.2.minFac_eq.symm ▸ (size n h.1).1⟩, h.2⟩⟩
  have composites : rough.filter (fun n => ¬(f n).Prime) =
      w.filter (fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p*q = f n) := by
    ext n
    simp only [rough, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hw, hr⟩, hc⟩
      have hs := size n hw
      exact ⟨hw, rough_composite (by omega) hs.2 hr hc⟩
    · rintro ⟨hw, hpair⟩
      obtain ⟨hr, hc⟩ := pair_rough hpair
      exact ⟨⟨hw, hr⟩, hc⟩
  rw [← primes, ← composites]
  exact Finset.card_filter_add_card_filter_not _

/-- A lower sieve estimate on arbitrarily large windows. The benchmark is
the window size times the prime density in its value interval, rounded down. -/
def H1 : Prop := ∀ B : ℕ, ∃ z : ℕ, B ≤ z ∧ 2 ≤ z ∧
  let f (n : ℕ) := Nat.nth Nat.Prime (n-1) + n
  let y := z^3
  let w := (Finset.Ioc z y).filter (fun n => y/2 < f n ∧ f n ≤ y)
  w.card * (Nat.primeCounting y - Nat.primeCounting (y/2)) / (y-y/2) <
    (w.filter fun n => z < (f n).minFac).card

/-- An upper estimate for products of two primes on all sufficiently large windows. -/
def H2 : Prop := ∃ B : ℕ, ∀ z : ℕ, B ≤ z →
  let f (n : ℕ) := Nat.nth Nat.Prime (n-1) + n
  let y := z^3
  let w := (Finset.Ioc z y).filter (fun n => y/2 < f n ∧ f n ≤ y)
  (w.filter fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p*q = f n).card ≤
    w.card * (Nat.primeCounting y - Nat.primeCounting (y/2)) / (y-y/2)

theorem main : H1 → H2 → OMA.R_oeis_a014688_R2.H1 := by
  classical
  rintro lower ⟨B, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro bound
  obtain ⟨z, hz, hz₂, hs⟩ := lower (max B bound)
  have hp := upper z ((le_max_left _ _).trans hz)
  let f (n : ℕ) := Nat.nth Nat.Prime (n-1) + n
  let y := z^3
  let w := (Finset.Ioc z y).filter (fun n => y/2 < f n ∧ f n ≤ y)
  let benchmark := w.card * (Nat.primeCounting y - Nat.primeCounting (y/2)) / (y-y/2)
  change benchmark < (w.filter fun n => z < (f n).minFac).card at hs
  change (w.filter fun n => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ p ≤ q ∧ p*q = f n).card ≤
    benchmark at hp
  have hcount := counts z hz₂ w f fun n hn => by
    obtain ⟨hi, _, hupper⟩ := Finset.mem_filter.mp hn
    exact ⟨lt_of_lt_of_le (Finset.mem_Ioc.mp hi).1 (Nat.le_add_left _ _), hupper⟩
  have hpos : 0 < (w.filter fun n => (f n).Prime).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  obtain ⟨hw, hprime⟩ := Finset.mem_filter.mp hn
  have hzn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hw).1).1
  exact ⟨n, ⟨by omega, hprime⟩, by omega⟩

end OMA.R_oeis_a014688_R2_H1_R1
