import OMAStatements.S_oeis_a051250
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A051250Aux

lemma primorial_eleven : primorial 11 = 2310 := by
  norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]

lemma primorial_thirteen : primorial 13 = 30030 := by
  norm_num [primorial, Finset.prod_filter, Finset.prod_range_succ]

/-- A prime `r` with `h < r ≤ m` times the primorial of `h` is at most the primorial of `m`. -/
lemma prime_mul_primorial_le {h m r : ℕ} (hr : r.Prime) (h1 : h < r) (h2 : r ≤ m) :
    r * primorial h ≤ primorial m := by
  have hcop : Nat.Coprime r (primorial h) := by
    rw [hr.coprime_iff_not_dvd, hr.dvd_primorial_iff]
    omega
  have hd1 : r ∣ primorial m := hr.dvd_primorial_iff.2 h2
  have hd2 : primorial h ∣ primorial m := primorial_dvd_primorial (by omega)
  exact Nat.le_of_dvd (primorial_pos m) (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)

/-- For `m ≥ 11` the primorial of `m` exceeds `(m + 1) ^ 3` (strong induction with Bertrand). -/
lemma cube_lt_primorial : ∀ m : ℕ, 11 ≤ m → (m + 1) ^ 3 < primorial m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 13 with h13 | h13
    · have h1 : primorial 11 ≤ primorial m := primorial_mono hm
      rw [primorial_eleven] at h1
      have h2 : (m + 1) ^ 3 ≤ 13 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h2
      omega
    rcases Nat.lt_or_ge m 22 with h22 | h22
    · have h1 : primorial 13 ≤ primorial m := primorial_mono h13
      rw [primorial_thirteen] at h1
      have h2 : (m + 1) ^ 3 ≤ 22 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at h2
      omega
    · obtain ⟨r, hr, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
      have ih' := ih (m / 2) (by omega) (by omega)
      have h3 : r * primorial (m / 2) ≤ primorial m :=
        prime_mul_primorial_le hr hr1 (by omega)
      obtain ⟨h, hh⟩ : ∃ h, h = m / 2 := ⟨_, rfl⟩
      rw [← hh] at ih' h3 hr1
      have hm2 : m + 1 ≤ 2 * (h + 1) := by omega
      have h11 : 11 ≤ h := by omega
      have h4 : (m + 1) ^ 3 ≤ (2 * (h + 1)) ^ 3 := Nat.pow_le_pow_left hm2 3
      have h5 : (2 * (h + 1)) ^ 3 ≤ (h + 1) * (h + 1) ^ 3 := by
        have h8 : (2 * (h + 1)) ^ 3 = 8 * (h + 1) ^ 3 := by ring
        rw [h8]
        exact Nat.mul_le_mul_right _ (by omega)
      have h6 : (h + 1) * (h + 1) ^ 3 < r * primorial h :=
        Nat.mul_lt_mul_of_le_of_lt hr1 ih' (by omega)
      omega

lemma exists_least (P : ℕ → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun y hy => Nat.find_min' h hy⟩

lemma not_isPrimePow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ IsPrimePow (p * q) := by
  intro h
  rw [isPrimePow_iff_unique_prime_dvd] at h
  obtain ⟨r, -, hr⟩ := h
  have h1 : p = r := hr p ⟨hp, dvd_mul_right p q⟩
  have h2 : q = r := hr q ⟨hq, dvd_mul_left q p⟩
  exact hne (h1.trans h2.symm)

/-- Every `n > 60` has a residue `k` with `1 < k < n`, coprime to `n`, that is not a prime power:
the product of the two smallest primes not dividing `n`. -/
lemma core (n : ℕ) (hn : 60 < n) :
    ∃ k, 1 < k ∧ k < n ∧ Nat.Coprime k n ∧ ¬ IsPrimePow k := by
  have hex1 : ∃ p, p.Prime ∧ ¬ p ∣ n := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    refine ⟨p, hp2, fun hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨p, ⟨hp, hpn⟩, hpmin⟩ := exists_least _ hex1
  have hex2 : ∃ q, q.Prime ∧ q ≠ p ∧ ¬ q ∣ n := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (n + p + 1)
    refine ⟨q, hq2, by omega, fun hd => ?_⟩
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  obtain ⟨q, ⟨hq, hqp, hqn⟩, hqmin⟩ := exists_least _ hex2
  have hpq : p < q := lt_of_le_of_ne (hpmin q ⟨hq, hqn⟩) (Ne.symm hqp)
  have hdiv : ∀ r : ℕ, r.Prime → r < q → r ≠ p → r ∣ n := by
    intro r hr hrq hrp
    by_contra hrn
    have hqr := hqmin r ⟨hr, hrp, hrn⟩
    omega
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨p * q, ?_, ?_, ?_, not_isPrimePow_mul hp hq (Ne.symm hqp)⟩
  · have h6 : 2 * 3 ≤ p * q := Nat.mul_le_mul hp2 (by omega)
    omega
  · rcases Nat.lt_or_ge q 13 with hq13 | hq13
    · rcases Nat.lt_or_ge q 8 with hq8 | hq8
      · have h42 : p * q ≤ 6 * 7 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · have hq11 : q = 11 := by
          interval_cases q <;> first | rfl | exact absurd hq (by norm_num)
        subst hq11
        rcases Nat.lt_or_ge p 6 with hp6 | hp6
        · have h55 : p * 11 ≤ 5 * 11 := Nat.mul_le_mul_right 11 (by omega)
          omega
        · have hp7 : p = 7 := by
            interval_cases p <;> first | rfl | exact absurd hp (by norm_num)
          subst hp7
          have d2 := hdiv 2 Nat.prime_two (by norm_num) (by norm_num)
          have d3 := hdiv 3 Nat.prime_three (by norm_num) (by norm_num)
          have d5 := hdiv 5 Nat.prime_five (by norm_num) (by norm_num)
          omega
    · have hdvd : primorial (q - 1) ∣ p * n := by
        unfold primorial
        refine Finset.prod_primes_dvd (p * n)
          (fun a ha => (Finset.mem_filter.1 ha).2.prime) ?_
        intro a ha
        rw [Finset.mem_filter, Finset.mem_range] at ha
        by_cases hap : a = p
        · rw [hap]
          exact dvd_mul_right p n
        · exact Dvd.dvd.mul_left (hdiv a ha.2 (by omega) hap) p
      have hle : primorial (q - 1) ≤ p * n :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd
      have hcube := cube_lt_primorial (q - 1) (by omega)
      have hq1 : q - 1 + 1 = q := by omega
      rw [hq1] at hcube
      have h1 : p * (p * q) < q ^ 3 := by
        have hq3 : q ^ 3 = q * (q * q) := by ring
        rw [hq3]
        exact Nat.mul_lt_mul_of_lt_of_le hpq (Nat.mul_le_mul_right q hpq.le)
          (Nat.mul_pos (by omega) (by omega))
      have h2 : p * (p * q) < p * n := by omega
      exact Nat.lt_of_mul_lt_mul_left h2
  · exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn)
      ((Nat.Prime.coprime_iff_not_dvd hq).2 hqn)

end A051250Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a051250.main := by
  constructor
  · show OMA.S_oeis_a051250.IsTerm 60
    refine ⟨by norm_num, ?_⟩
    intro k h1 h2 hc
    interval_cases k <;>
      first
        | (exfalso; revert hc; decide)
        | (apply Nat.Prime.isPrimePow; norm_num; done)
        | (refine ⟨7, 2, Nat.prime_seven.prime, ?_, ?_⟩ <;> norm_num)
  · intro n hn
    obtain ⟨-, hall⟩ : OMA.S_oeis_a051250.IsTerm n := hn
    by_contra hlt
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := A051250Aux.core n (by omega)
    exact hk4 (hall k hk1 hk2 hk3)
