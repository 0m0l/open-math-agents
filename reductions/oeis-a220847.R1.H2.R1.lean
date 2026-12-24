import OMAReductions.R_oeis_a220847_R1

-- Reduction oeis-a220847.R1.H2.R1 of step oeis-a220847.R1.H2
-- Credit: @zepedroc

/-!
# A220847, decreasing divisor counts: the square of a prime as the larger index

Write `N(n) = ∑_{d ∣ n} ∏_{e ∣ n, e > d} e` for the unreduced numerator, so that
`N(r ^ 2) = 1 + r ^ 2 + r ^ 3` for a prime `r` (`prime_sq_formula`).

Suppose `N(m) = N(r ^ 2)` with `m < r ^ 2` composite. Peeling the two largest divisors of `m`
(`peel_top`, `peel_second`) gives `N(m) = m * A + 1` with `A = (m / p) * B + 1`, `p` the least
prime factor of `m`, hence `m * A = r ^ 2 * (r + 1)`. Then (`prime_sq_case`):

* `r ∤ m`: otherwise `r ∣ A`, and `r ∣ m / p` because the cofactor `m / r < r` forces `p < r`,
  contradicting `A ≡ 1 (mod m / p)`;
* therefore `m ∣ r + 1`, say `r + 1 = m * t`, and `A = r ^ 2 * t` gives `t ≡ 1 (mod m / p)`;
* `t ≠ 1`: `r = m - 1` gives `N(m) < m ^ 3`, impossible by the size bounds
  `m ^ τ(m) ≤ N(m) ^ 2 < 4 * m ^ τ(m)` (`num_sq_bounds`, `no_collision_succ`);
* so `t ≥ 1 + m / p`, `r ^ 2 ≥ m ^ 3`, and the size bounds force `τ(m) ≥ 9`.

So the square-of-a-prime case of the hypothesis is reduced to the explicit family `H1`, in which
every `m` with at most eight divisors is already excluded, and `H2` is the remaining case where
the larger index is not the square of a prime (at least four divisors).
-/

namespace OMA.R_oeis_a220847_R1_H2_R1
open OMA.R_oeis_a220847_R1

/-- The numerator of the square of a prime. -/
theorem prime_sq_formula {r : ℕ} (hr : r.Prime) : (∑ d ∈ (r ^ 2).divisors, ∏ e ∈ Finset.filter (d < ·) (r ^ 2).divisors, e) = 1 + r ^ 2 + r ^ 3 := by
  have h1 := hr.one_lt
  have hrr : r < r ^ 2 := by nlinarith
  have ds : (r ^ 2).divisors = insert (r ^ 2) (insert r {1}) := by
    ext d
    rw [Nat.mem_divisors, Nat.dvd_prime_pow hr]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, -⟩
      interval_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨⟨2, le_refl _, rfl⟩, by positivity⟩
      · exact ⟨⟨1, by norm_num, by simp⟩, by positivity⟩
      · exact ⟨⟨0, by norm_num, by simp⟩, by positivity⟩
  rw [ds, append_max _ (r ^ 2)
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) <;> omega),
    append_max _ r (by simpa using h1)]
  rw [show (∑ d ∈ ({1} : Finset ℕ), ∏ e ∈ Finset.filter (d < ·) ({1} : Finset ℕ), e) = 1 by decide]
  ring

/-- Peeling the largest divisor. -/
theorem peel_top {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) = m * (∑ d ∈ (m.divisors.erase m), ∏ e ∈ Finset.filter (d < ·) (m.divisors.erase m), e) + 1 := by
  have mem := Nat.mem_divisors_self m hm.ne'
  have h : ∀ x ∈ m.divisors.erase m, x < m := by
    intro x hx
    exact lt_of_le_of_ne (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hx).2))
      (Finset.mem_erase.mp hx).1
  have eqn := append_max _ m h
  rwa [Finset.insert_erase mem] at eqn

/-- Peeling the second largest divisor `m / minFac m` of a composite number. -/
theorem peel_second {m : ℕ} (hm : 1 < m) :
    (∑ d ∈ (m.divisors.erase m), ∏ e ∈ Finset.filter (d < ·) (m.divisors.erase m), e) =
      (m / m.minFac) * (∑ d ∈ ((m.divisors.erase m).erase (m / m.minFac)), ∏ e ∈ Finset.filter (d < ·) ((m.divisors.erase m).erase (m / m.minFac)), e) + 1 := by
  have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : m.minFac ∣ m := Nat.minFac_dvd m
  have hD : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpd
  have mem : m / m.minFac ∈ m.divisors.erase m := by
    rw [Finset.mem_erase, Nat.mem_divisors]
    refine ⟨?_, ⟨Nat.div_dvd_of_dvd hpd, by omega⟩⟩
    intro h
    have := hpp.one_lt
    rw [h] at hD
    nlinarith
  have h : ∀ x ∈ (m.divisors.erase m).erase (m / m.minFac), x < m / m.minFac := by
    intro x hx
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hne', hx''⟩ := Finset.mem_erase.mp hx'
    obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hx''
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · exfalso; apply hne'; simp at hc; omega
      · omega
    have hpc : m.minFac ≤ c := Nat.minFac_le_of_dvd hc2 ⟨x, by rw [hc]; ring⟩
    have hle : x ≤ m / m.minFac := by
      rw [Nat.le_div_iff_mul_le hpp.pos]
      calc x * m.minFac ≤ x * c := Nat.mul_le_mul_left x hpc
        _ = m := hc.symm
    exact lt_of_le_of_ne hle hne
  have eqn := append_max _ (m / m.minFac) h
  rwa [Finset.insert_erase mem] at eqn

/-- Size of the numerator: `m ^ τ(m) ≤ N(m)^2 < 4 * m ^ τ(m)`. -/
theorem num_sq_bounds {m : ℕ} (hm : 0 < m) :
    m ^ m.divisors.card ≤ ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 ∧ ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 < 4 * m ^ m.divisors.card := by
  have b := size_bounds m.divisors (fun d hd => Nat.pos_of_mem_divisors hd)
  have b1 : (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) < 2 * ∏ d ∈ m.divisors, d := b.1
  have b2 : ∏ d ∈ m.divisors, d ≤ (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) := b.2 (Nat.one_mem_divisors.mpr hm.ne')
  have sq := denominator_square hm
  constructor
  · rw [← sq]; exact Nat.pow_le_pow_left b2 2
  · have h : ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 < (2 * ∏ d ∈ m.divisors, d) ^ 2 :=
      Nat.pow_lt_pow_left b1 (by norm_num)
    rw [mul_pow, sq] at h
    simpa using h

/-- A composite `m` with `m = r + 1` never has numerator `1 + r^2 + r^3`. -/
theorem no_collision_succ {m r : ℕ} (hm : 1 < m) (hmp : ¬ m.Prime) (hrm : r + 1 = m)
    (e : (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) = 1 + r ^ 2 + r ^ 3) : False := by
  have hm0 : 0 < m := by omega
  have hs := num_sq_bounds hm0
  have hN : (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) + 2 * m ^ 2 = m ^ 3 + m + 1 := by rw [e, ← hrm]; ring
  have hlt : (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) < m ^ 3 := by nlinarith
  have hlt3 : ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 < (m ^ 3) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
  have hk5 : m.divisors.card ≤ 5 := by
    by_contra h
    have h6 : m ^ 6 ≤ m ^ m.divisors.card := Nat.pow_le_pow_right hm0 (by omega)
    have h7 : (m ^ 3) ^ 2 = m ^ 6 := by ring
    have := hs.1
    omega
  have hN5 : ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 < 4 * m ^ 5 :=
    lt_of_lt_of_le hs.2 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hm0 hk5))
  by_cases h8 : 8 ≤ m
  · obtain ⟨w, hw⟩ : ∃ w, m = w + 2 := ⟨m - 2, by omega⟩
    have hw6 : 6 ≤ w := by omega
    have hNge : w * m ^ 2 ≤ (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) := by
      have : m ^ 3 = w * m ^ 2 + 2 * m ^ 2 := by rw [hw]; ring
      omega
    have h1 : (w * m ^ 2) ^ 2 ≤ ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e)) ^ 2 := Nat.pow_le_pow_left hNge 2
    have h2 : 4 * m ^ 5 ≤ (w * m ^ 2) ^ 2 := by
      have h3 : 4 * m ≤ w ^ 2 := by rw [hw]; nlinarith
      calc 4 * m ^ 5 = (4 * m) * m ^ 4 := by ring
        _ ≤ w ^ 2 * m ^ 4 := Nat.mul_le_mul_right _ h3
        _ = (w * m ^ 2) ^ 2 := by ring
    omega
  · have h46 : m = 4 ∨ m = 6 := by
      have h2 : ¬ Nat.Prime 4 := by norm_num
      have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by norm_num : Nat.Prime 2) hmp
      · exact absurd (by norm_num : Nat.Prime 3) hmp
      · left; rfl
      · exact absurd (by norm_num : Nat.Prime 5) hmp
      · right; rfl
      · exact absurd (by norm_num : Nat.Prime 7) hmp
    rcases h46 with rfl | rfl
    · have h4 : (∑ d ∈ (Nat.divisors 4), ∏ e ∈ Finset.filter (d < ·) (Nat.divisors 4), e) = 13 := by decide
      have hr3 : r = 3 := by omega
      rw [h4, hr3] at e
      norm_num at e
    · have h6 : (∑ d ∈ (Nat.divisors 6), ∏ e ∈ Finset.filter (d < ·) (Nat.divisors 6), e) = 61 := by decide
      have hr5 : r = 5 := by omega
      rw [h6, hr5] at e
      norm_num at e

/-- Structure of a hypothetical collision between a composite `m < r^2` and the square of a prime
`r`: `m` divides `r + 1`, the cofactor `t` is `> 1` and `≡ 1` modulo the second largest divisor of
`m`, and `m` has at least nine divisors. -/
theorem prime_sq_case {m r : ℕ} (hr : r.Prime) (hm : 1 < m) (hmp : ¬ m.Prime) (hlt : m < r ^ 2)
    (e : (∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) m.divisors, e) = (∑ d ∈ (r ^ 2).divisors, ∏ e ∈ Finset.filter (d < ·) (r ^ 2).divisors, e)) :
    ∃ t, r + 1 = m * t ∧ 1 < t ∧ t % (m / m.minFac) = 1 ∧ 9 ≤ m.divisors.card := by
  rw [prime_sq_formula hr] at e
  have hm0 : 0 < m := by omega
  have hs := num_sq_bounds hm0
  have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : m.minFac ∣ m := Nat.minFac_dvd m
  have hpD : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpd
  have hp2 : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hmp
  have h1 := peel_top hm0
  have h2 := peel_second hm
  generalize (∑ d ∈ (m.divisors.erase m), ∏ e ∈ Finset.filter (d < ·) (m.divisors.erase m), e) = A at h1 h2
  generalize (∑ d ∈ ((m.divisors.erase m).erase (m / m.minFac)), ∏ e ∈ Finset.filter (d < ·) ((m.divisors.erase m).erase (m / m.minFac)), e) = B at h2
  generalize hDdef : m / m.minFac = D at *
  generalize hpdef : m.minFac = p at *
  have hr1 := hr.one_lt
  have hmA : m * A = r ^ 2 * (r + 1) := by
    have : m * A + 1 = 1 + r ^ 2 + r ^ 3 := by rw [← h1]; exact e
    have h3 : r ^ 2 * (r + 1) = r ^ 2 + r ^ 3 := by ring
    omega
  have hpleD : p ≤ D := by
    have : p * p ≤ p * D := by rw [hpD, ← sq]; exact hp2
    exact Nat.le_of_mul_le_mul_left this hpp.pos
  have hD1 : 1 < D := by have := hpp.two_le; omega
  have hm4 : 4 ≤ m := by have := hpp.two_le; nlinarith
  -- Step 1: r does not divide m
  have hrm : ¬ r ∣ m := by
    rintro ⟨c, hc⟩
    have hcr : c < r := by
      by_contra h
      have : r * r ≤ r * c := Nat.mul_le_mul_left r (by omega)
      nlinarith
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · exfalso; apply hmp
        have hmr : m = r := by simpa using hc
        rw [hmr]; exact hr
      · omega
    have hrc : ¬ r ∣ c := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hcA : c * A = r * (r + 1) := by
      have : r * (c * A) = r * (r * (r + 1)) := by
        calc r * (c * A) = (r * c) * A := by ring
          _ = m * A := by rw [hc]
          _ = r ^ 2 * (r + 1) := hmA
          _ = r * (r * (r + 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hr.pos this
    have hrA : r ∣ A := (hr.dvd_mul.mp ⟨r + 1, hcA⟩).resolve_left hrc
    have hpc : p ≤ c := by
      rw [← hpdef]; exact Nat.minFac_le_of_dvd hc2 ⟨r, by rw [hc]; ring⟩
    have hrD : r ∣ D := by
      have : r ∣ p * D := by rw [hpD]; exact ⟨c, hc⟩
      rcases hr.dvd_mul.mp this with h | h
      · have := Nat.le_of_dvd hpp.pos h; omega
      · exact h
    have : r ∣ 1 := by
      have h3 : r ∣ D * B := Dvd.dvd.mul_right hrD B
      rw [h2] at hrA
      exact (Nat.dvd_add_right h3).mp hrA
    have := Nat.le_of_dvd one_pos this
    omega
  -- Step 2: m divides r + 1
  have hcop : Nat.Coprime m (r ^ 2) :=
    Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrm).symm
  have hmd : m ∣ r + 1 := hcop.dvd_of_dvd_mul_left ⟨A, hmA.symm⟩
  obtain ⟨t, ht⟩ := hmd
  have hAt : A = r ^ 2 * t := by
    have : m * A = m * (r ^ 2 * t) := by rw [hmA, ht]; ring
    exact Nat.eq_of_mul_eq_mul_left hm0 this
  have ht0 : 0 < t := by
    rcases t with _ | t
    · simp at ht
    · omega
  -- Step 3: t ≡ 1 modulo D
  have hmod : t % D = 1 := by
    have key : (D : ℤ) ∣ (1 : ℤ) - (t : ℤ) := by
      refine ⟨(p : ℤ) ^ 2 * D * t ^ 3 - 2 * p * t ^ 2 - B, ?_⟩
      have e1 : (r : ℤ) + 1 = p * D * t := by
        have : r + 1 = p * D * t := by rw [ht, hpD]
        exact_mod_cast this
      have e2 : (r : ℤ) ^ 2 * t = D * B + 1 := by
        have : r ^ 2 * t = D * B + 1 := by rw [← hAt, h2]
        exact_mod_cast this
      have e3 : (r : ℤ) = p * D * t - 1 := by linarith
      rw [e3] at e2
      linear_combination -e2
    have h3 : t ≡ 1 [MOD D] := Nat.modEq_iff_dvd.mpr key
    have h4 : t % D = 1 % D := h3
    rw [h4]
    exact Nat.mod_eq_of_lt hD1
  -- Step 4: t ≠ 1
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [mul_one] at ht
    exact no_collision_succ hm hmp ht e
  have ht2 : 1 < t := by omega
  -- Step 5: at least nine divisors
  have htD : D + 1 ≤ t := by
    by_contra h
    have : t < D ∨ t = D := by omega
    rcases this with h | h
    · rw [Nat.mod_eq_of_lt h] at hmod; omega
    · rw [h, Nat.mod_self] at hmod; omega
  have hDD : m ≤ D * D := by
    calc m = p * D := hpD.symm
      _ ≤ D * D := Nat.mul_le_mul_right D hpleD
  have hr_ge : m * D ≤ r := by
    have : m * (D + 1) ≤ m * t := Nat.mul_le_mul_left m htD
    nlinarith
  have hr2 : m ^ 3 ≤ r ^ 2 := by
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ m ^ 2 * (D * D) := Nat.mul_le_mul_left _ hDD
      _ = (m * D) ^ 2 := by ring
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr_ge 2
  have hk : 9 ≤ m.divisors.card := by
    by_contra h
    have h8 : m ^ m.divisors.card ≤ m ^ 8 := Nat.pow_le_pow_right hm0 (by omega)
    have hN2 : (1 + r ^ 2 + r ^ 3) ^ 2 < 4 * m ^ m.divisors.card := by rw [← e]; exact hs.2
    have h9 : (m ^ 3) ^ 3 ≤ (r ^ 2) ^ 3 := Nat.pow_le_pow_left hr2 3
    have hN3 : (r ^ 2) ^ 3 < (1 + r ^ 2 + r ^ 3) ^ 2 := by
      have h5 : (r ^ 2) ^ 3 = (r ^ 3) ^ 2 := by ring
      rw [h5]
      exact Nat.pow_lt_pow_left (by omega) (by norm_num)
    have h4 : 4 * m ^ 8 ≤ (m ^ 3) ^ 3 := by
      have h5 : (m ^ 3) ^ 3 = m * m ^ 8 := by ring
      rw [h5]
      exact Nat.mul_le_mul_right _ hm4
    omega
  exact ⟨t, ht, ht2, hmod, hk⟩

/-- Square of a prime as the larger index. A collision forces `m ∣ r + 1` with cofactor `t > 1`,
`t ≡ 1` modulo the second largest divisor of `m`, and `τ(m) ≥ 9`; it remains to exclude
`N(m) = 1 + r^2 + r^3` for those. -/
def H1 : Prop := ∀ m r t : ℕ, r.Prime → 1 < m → ¬ m.Prime → r + 1 = m * t → 1 < t →
    t % (m / m.minFac) = 1 → 9 ≤ m.divisors.card →
    (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) ≠ 1 + r ^ 2 + r ^ 3

/-- The larger index is not the square of a prime (so it has at least four divisors). -/
def H2 : Prop := ∀ m n : ℕ, 1 < m → m < n → ¬ m.Prime → ¬ n.Prime → ¬ m ∣ n →
    n.divisors.card < m.divisors.card →
    (∀ r : ℕ, r.Prime → n ≠ r ^ 2) →
    n ∣ (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) - 1 →
    (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) ≠
    (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (d < ·), e)

theorem main : H1 → H2 → OMA.R_oeis_a220847_R1.H2 := by
  intro h1 h2 m n hm hmn hmp hnp hnd hcard hdiv
  by_cases hsq : ∃ r : ℕ, r.Prime ∧ n = r ^ 2
  · obtain ⟨r, hr, rfl⟩ := hsq
    intro e
    obtain ⟨t, ht, ht1, hmod, hk⟩ := prime_sq_case hr hm hmp hmn e
    exact h1 m r t hr hm hmp ht ht1 hmod hk (e.trans (prime_sq_formula hr))
  · exact h2 m n hm hmn hmp hnp hnd hcard (fun r hr h => hsq ⟨r, hr, h⟩) hdiv

end OMA.R_oeis_a220847_R1_H2_R1
