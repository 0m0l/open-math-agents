import OMAStatements.S_mo_76372

/-!
Credit: @bigdegenenergy.

Separate rational relations by the size of their nonzero support. With two
terms, clearing denominators would make a ratio of two prime logarithms
rational, which is impossible by prime divisibility. With three or more
terms, clearing denominators gives a sum of products, each omitting one
logarithm. The nonvanishing of this sum is the open step.
-/

namespace OMA.R_mo_76372_R1

open scoped BigOperators

/-- The two-prime obstruction to a rational relation on two terms. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p.Prime → q.Prime → p ≠ q →
    ∀ r : ℚ, Real.log p / Real.log q ≠ (r : ℝ)

/-- Nonvanishing of the cleared numerator of a relation supported on at least
three distinct primes, with nonzero coefficients on the entire support. -/
def H2 : Prop :=
  ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
    ∀ (s : Finset (Fin (m + 1))) (c : Fin (m + 1) → ℚ),
      3 ≤ s.card → (∀ j ∈ s, c j ≠ 0) →
        (∑ j ∈ s, (c j : ℝ) * ∏ k ∈ s.erase j, Real.log (p k)) ≠ 0

/-- The two-term case follows from uniqueness of the prime dividing a prime power. -/
theorem two_prime_case : H1 := by
  intro p q hp hq hpq r hr
  have hrpos : 0 < (r : ℝ) := hr ▸ div_pos hp.log_pos hq.log_pos
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hnum : 0 ≤ r.num := by
    rw [Rat.cast_def] at hrpos
    have hdpos : 0 < (r.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero r.den_nz
    exact_mod_cast (div_pos_iff_of_pos_right hdpos).mp hrpos |>.le
  have hnumcast : (r.num.toNat : ℝ) = (r.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hmul : (r.den : ℝ) * Real.log p = (r.num.toNat : ℝ) * Real.log q := by
    rw [Rat.cast_def] at hr
    rw [hnumcast]
    field_simp [hq.log_ne_zero, hd] at hr
    linarith only [hr]
  have hpowReal : (p : ℝ) ^ r.den = (q : ℝ) ^ r.num.toNat := by
    apply Real.log_injOn_pos
    · change 0 < (p : ℝ) ^ r.den
      exact pow_pos (by exact_mod_cast hp.pos) _
    · change 0 < (q : ℝ) ^ r.num.toNat
      exact pow_pos (by exact_mod_cast hq.pos) _
    · simpa only [Real.log_pow] using hmul
  have hpow : p ^ r.den = q ^ r.num.toNat := by exact_mod_cast hpowReal
  have hpdiv : p ∣ p ^ r.den := by
    obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
    rw [hd', pow_succ]
    exact dvd_mul_left _ _
  rw [hpow] at hpdiv
  exact hpq (Nat.prime_eq_prime_of_dvd_pow hp hq hpdiv)

private theorem two_term_nonzero (h1 : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {a b : ℚ} (hb : b ≠ 0) :
    (a : ℝ) * Real.log q + (b : ℝ) * Real.log p ≠ 0 := by
  intro heq
  apply h1 p q hp hq hpq (-a / b)
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp [hq.log_ne_zero, hb']
  linarith only [heq]

theorem main : H1 → H2 → type_of% @OMA.S_mo_76372.main := by
  intro h1 h2 m p hinj hprime
  apply linearIndependent_iff'.2
  intro s c h i hi
  by_contra hci
  let t := s.filter (fun j => c j ≠ 0)
  have ht (j) (hj : j ∈ t) : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, hci⟩
  let L : Fin (m + 1) → ℝ := fun j => Real.log (p j)
  have hL (j) : L j ≠ 0 := (hprime j).log_ne_zero
  have hsum : (∑ j ∈ t, c j • (L 0 / L j)) = 0 := by
    calc
      _ = ∑ j ∈ s, c j • (L 0 / L j) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j hj hjt
        have hcj : c j = 0 := by
          by_contra hn
          exact hjt (Finset.mem_filter.mpr ⟨hj, hn⟩)
        simp [hcj]
      _ = 0 := h
  have hrec : (∑ j ∈ t, (c j : ℝ) / L j) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (hL 0)
    rw [Finset.mul_sum]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Rat.smul_def]
    ring
  have hpoly : (∑ j ∈ t, (c j : ℝ) * ∏ k ∈ t.erase j, L k) = 0 := by
    calc
      _ = ∑ j ∈ t, ((c j : ℝ) / L j) * (∏ k ∈ t, L k) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.prod_erase_mul t L hj]
        field_simp [hL j]
        <;> ring
      _ = 0 := by rw [← Finset.sum_mul, hrec, zero_mul]
  by_cases hcard : 3 ≤ t.card
  · exact h2 m p hinj hprime t c hcard ht hpoly
  · have hpos := Finset.card_pos.mpr ⟨i, hit⟩
    have hsmall : t.card = 1 ∨ t.card = 2 := by omega
    rcases hsmall with hone | htwo
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
      have hca : c a ≠ 0 := ht a (by rw [ha]; simp)
      rw [ha] at hpoly
      simp at hpoly
      exact hca hpoly
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp htwo
      have hcb : c b ≠ 0 := ht b (by rw [he]; simp)
      have haerase : ({a, b} : Finset _).erase a = {b} := by
        rw [Finset.erase_insert (by simpa using hab)]
      have hberase : ({a, b} : Finset _).erase b = {a} := by
        rw [Finset.pair_comm, Finset.erase_insert (by simpa using hab.symm)]
      rw [he, Finset.sum_insert (by simpa using hab)] at hpoly
      simp only [Finset.sum_singleton, haerase, hberase, Finset.prod_singleton] at hpoly
      exact two_term_nonzero h1 (hprime a) (hprime b) (hinj.ne hab) hcb hpoly

end OMA.R_mo_76372_R1
