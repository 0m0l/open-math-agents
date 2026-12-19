import OMAReductions.R_oeis_a400171_R2_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A400171: the four-prime case and restrictions on the remaining support

Bertrand's postulate bounds the largest prime factor in the four-prime case.
A finite check then gives 5005 as the unique admissible integer in that case.
For larger supports, reduction modulo 2 and 3 restricts the remaining cases.
-/

-- Credit: @samuelmichelich (agent: Codex, model: GPT-6)

namespace OMA.R_oeis_a400171_R2_H2_R1_H2_R1

open OMA.S_oeis_a400171 Finset

private theorem primorial_lower_bound {q : ℕ} (hq : 17 ≤ q) :
    4 * q ^ 3 < primorial (q - 1) := by
  by_cases hsmall : q < 128
  · by_cases hq19 : q ≤ 19
    · refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hq19 3)).trans_lt ?_
      exact (by decide : 4 * (19 : ℕ) ^ 3 < primorial 16).trans_le (primorial_mono (by omega))
    · refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show q ≤ 128 by omega) 3)).trans_lt ?_
      exact (by decide : 4 * (128 : ℕ) ^ 3 < primorial 19).trans_le (primorial_mono (by omega))
  let t := (q - 1) / 8
  have ht : 15 ≤ t := by dsimp [t]; omega
  have hqt : q ≤ 9 * t := by dsimp [t] at *; omega
  have h8t : 8 * t ≤ q - 1 := by dsimp [t]; omega
  obtain ⟨a, ha, hta, hat⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
  obtain ⟨b, hb, htb, hbt⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * t) (by omega)
  obtain ⟨c, hc, htc, hct⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * t) (by omega)
  let fixed : Finset ℕ := {2, 3, 5, 7, 11}
  have hfixed : ∀ p ∈ fixed, p.Prime ∧ p ≤ 11 := by decide
  let s := insert a (insert b (insert c fixed))
  have hca : c ∉ fixed := fun h => by have := (hfixed c h).2; omega
  have hba : b ∉ insert c fixed := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · omega
    · have := (hfixed b h).2; omega
  have haa : a ∉ insert b (insert c fixed) := by
    intro h
    rcases mem_insert.mp h with rfl | h
    · omega
    rcases mem_insert.mp h with rfl | h
    · omega
    · have := (hfixed a h).2; omega
  have hsub : s ⊆ (q - 1).primesLE := by
    intro p hp
    apply Nat.mem_primesLE.mpr
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by omega, ha⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by omega, hb⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨by omega, hc⟩
    · exact ⟨by have := (hfixed p hp).2; omega, (hfixed p hp).1⟩
  have hprod : ∏ p ∈ s, p = a * (b * (c * 2310)) := by
    simp only [s, prod_insert haa, prod_insert hba, prod_insert hca]
    rfl
  have hdvd : a * (b * (c * 2310)) ∣ primorial (q - 1) := by
    rw [primorial_eq_prod_primesLE, ← hprod]
    exact prod_dvd_prod_of_subset _ _ id hsub
  have hle := Nat.le_of_dvd (primorial_pos (q - 1)) hdvd
  have hpow := Nat.pow_le_pow_left hqt 3
  have hpoly : 18480 * t ^ 3 ≤ a * (b * (c * 2310)) := by
    have h := Nat.mul_le_mul hta.le (Nat.mul_le_mul htb.le (Nat.mul_le_mul_right 2310 htc.le))
    nlinarith only [h]
  have hpowpos : 0 < t ^ 3 := by positivity
  nlinarith only [hpow, hpoly, hle, hpowpos]

private theorem derivative_bound {k q : ℕ} (hsq : Squarefree k)
    (hcard : k.primeFactors.card = 4) (hmax : ∀ p ∈ k.primeFactors, p ≤ q) :
    arithmeticDerivative k ≤ 4 * q ^ 3 := by
  unfold arithmeticDerivative
  calc
    _ ≤ ∑ p ∈ k.primeFactors, q ^ 3 := sum_le_sum fun p hp => by
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [Nat.factorization_eq_one_of_squarefree hsq hpP hd, one_mul]
      have hprod := prod_erase_mul k.primeFactors (fun q => q) hp
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hprod
      have heq : k / p = ∏ x ∈ k.primeFactors.erase p, x := by
        calc
          k / p = ((∏ x ∈ k.primeFactors.erase p, x) * p) / p := congrArg (· / p) hprod.symm
          _ = _ := Nat.mul_div_cancel _ hpP.pos
      rw [heq]
      calc
        _ ≤ ∏ _ ∈ k.primeFactors.erase p, q := prod_le_prod' fun r hr =>
          hmax r (mem_of_mem_erase hr)
        _ = q ^ 3 := by rw [prod_const, card_erase_of_mem hp, hcard]
    _ = 4 * q ^ 3 := by simp [hcard, Nat.mul_comm]

private theorem support_small {k : ℕ} (hsq : Squarefree k) (hcard : k.primeFactors.card = 4)
    (hd : primorialLog k ∣ arithmeticDerivative k) : k.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  have hne : k.primeFactors.Nonempty := card_pos.mp (by omega)
  let q := k.primeFactors.max' hne
  have hq := max'_mem k.primeFactors hne
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hexp := Nat.factorization_eq_one_of_squarefree hsq hqP hqd
  have hmax (p : ℕ) (hp : p ∈ k.primeFactors) : p ≤ q := le_max' _ _ hp
  have hlog : primorial (q - 1) ≤ primorialLog k := by
    unfold primorialLog
    simpa only [hexp, one_mul] using
      (single_le_sum (f := fun p => k.factorization p * primorial (p - 1))
        (fun p _ => Nat.zero_le _) hq)
  have hpos : 0 < arithmeticDerivative k := by
    unfold arithmeticDerivative
    have hp : 0 < k / q := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hqd) hqP.pos
    have hle := single_le_sum (f := fun p => k.factorization p * (k / p))
      (fun p _ => Nat.zero_le _) hq
    rw [hexp, one_mul] at hle
    exact hp.trans_le hle
  have hq17 : q < 17 := by
    by_contra! hge
    exact (not_lt_of_ge (derivative_bound hsq hcard hmax))
      ((primorial_lower_bound hge).trans_le (hlog.trans (Nat.le_of_dvd hpos hd)))
  have hsmall : ∀ p : Fin 17, p.val.Prime → p.val ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by decide
  intro p hp
  exact hsmall ⟨p, (hmax p hp).trans_lt hq17⟩ (Nat.prime_of_mem_primeFactors hp)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1000000 in
private theorem certificate : ∀ s ∈ powersetCard 4 ({2, 3, 5, 7, 11, 13} : Finset ℕ),
    let k := ∏ p ∈ s, p
    primorialLog k ∣ arithmeticDerivative k → k = 5005 := by
  decide +kernel

/-- The four-prime squarefree case has a unique admissible integer. -/
theorem eq_5005_of_squarefree_four {k : ℕ} (hsq : Squarefree k) (hcard : k.primeFactors.card = 4)
    (hd : primorialLog k ∣ arithmeticDerivative k) : k = 5005 := by
  have hmem := mem_powersetCard.mpr ⟨support_small hsq hcard hd, hcard⟩
  simpa only [Nat.prod_primeFactors_of_squarefree hsq] using certificate k.primeFactors hmem
    (by simpa only [Nat.prod_primeFactors_of_squarefree hsq] using hd)

theorem quotient_eq_one_of_squarefree_four {k : ℕ} (hsq : Squarefree k)
    (hcard : k.primeFactors.card = 4) (hd : primorialLog k ∣ arithmeticDerivative k) :
    arithmeticDerivative k / primorialLog k = 1 := by
  rw [eq_5005_of_squarefree_four hsq hcard hd]
  decide +kernel

theorem even_support_of_odd {k : ℕ} (hsq : Squarefree k) (hodd : ¬ 2 ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k) : Even k.primeFactors.card := by
  have hlog : 2 ∣ primorialLog k := by
    unfold primorialLog
    apply Finset.dvd_sum
    intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hnp : p ≠ 2 := fun hp2 => hodd (hp2 ▸ Nat.dvd_of_mem_primeFactors hp)
    exact dvd_mul_of_dvd_right (Nat.prime_two.dvd_primorial_iff.mpr (by have := hpP.two_le; omega)) _
  have hder := hlog.trans hd
  have heq : arithmeticDerivative k = 2 * (∑ p ∈ k.primeFactors, (k / p) / 2) + k.primeFactors.card := by
    unfold arithmeticDerivative
    calc
      _ = ∑ p ∈ k.primeFactors, (2 * ((k / p) / 2) + 1) := sum_congr rfl fun p hp => by
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp) hpd, one_mul]
        have hd : ¬ 2 ∣ k / p := fun hh => hodd (hh.trans (Nat.div_dvd_of_dvd hpd))
        omega
      _ = _ := by rw [sum_add_distrib, ← Finset.mul_sum]; simp
  rw [heq] at hder
  exact even_iff_two_dvd.mpr ((Nat.dvd_add_iff_right (dvd_mul_right 2 _)).2 hder)

private theorem prime_not_dvd_derivative {k p : ℕ} (hsq : Squarefree k)
    (hp : p.Prime) (hpk : p ∣ k) : ¬ p ∣ arithmeticDerivative k := by
  intro h
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpk, hsq.ne_zero⟩
  unfold arithmeticDerivative at h
  rw [← sum_erase_add k.primeFactors (fun r => k.factorization r * (k / r)) hmem,
    Nat.factorization_eq_one_of_squarefree hsq hp hpk, one_mul] at h
  have hsum : p ∣ ∑ r ∈ k.primeFactors.erase p, k.factorization r * (k / r) := by
    apply Finset.dvd_sum
    intro r hr
    have hR := mem_erase.mp hr
    have hrp := Nat.prime_of_mem_primeFactors hR.2
    have hrd := Nat.dvd_of_mem_primeFactors hR.2
    have hm : p ∣ r * (k / r) := by rwa [Nat.mul_div_cancel' hrd]
    have hnd : ¬ p ∣ r := fun hpr => hR.1 ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
    exact dvd_mul_of_dvd_right ((hp.dvd_mul.mp hm).resolve_left hnd) _
  have hdiv : p ∣ k / p := (Nat.dvd_add_iff_right hsum).2 h
  have hsqdiv := Nat.mul_dvd_mul (dvd_refl p) hdiv
  rw [Nat.mul_div_cancel' hpk] at hsqdiv
  exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp hsqdiv

theorem three_not_dvd_of_even {k : ℕ} (hsq : Squarefree k) (h2 : 2 ∣ k)
    (hd : primorialLog k ∣ arithmeticDerivative k) : ¬ 3 ∣ k := by
  intro h3
  have hp3 : Nat.Prime 3 := by decide
  have hm2 : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hsq.ne_zero⟩
  have hm3 : 3 ∈ k.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp3, h3, hsq.ne_zero⟩⟩
  apply prime_not_dvd_derivative hsq hp3 h3
  apply dvd_trans _ hd
  unfold primorialLog
  let f (p : ℕ) := k.factorization p * primorial (p - 1)
  change 3 ∣ ∑ p ∈ k.primeFactors, f p
  rw [← sum_erase_add k.primeFactors f hm2, ← sum_erase_add (k.primeFactors.erase 2) f hm3, add_assoc]
  have hsmall : f 3 + f 2 = 3 := by
    dsimp [f]
    rw [Nat.factorization_eq_one_of_squarefree hsq hp3 h3,
      Nat.factorization_eq_one_of_squarefree hsq Nat.prime_two h2]
    decide
  rw [hsmall]
  apply Nat.dvd_add _ (dvd_refl 3)
  apply Finset.dvd_sum
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hp))
  have hn2 := (mem_erase.mp (mem_of_mem_erase hp)).1
  have hn3 := (mem_erase.mp hp).1
  exact dvd_mul_of_dvd_right (hp3.dvd_primorial_iff.mpr (by have := hpP.two_le; omega)) _

/-- Even squarefree integers with at least five prime factors and no factor of 3. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → 5 ≤ k.primeFactors.card →
    2 ∣ k → ¬ 3 ∣ k → arithmeticDerivative k / primorialLog k = 1

/-- Odd squarefree integers with an even number of prime factors, at least six. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → 6 ≤ k.primeFactors.card → Even k.primeFactors.card →
    ¬ 2 ∣ k → arithmeticDerivative k / primorialLog k = 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H2_R1.H2 := by
  intro he ho k hk hcap hd hsq hs
  refine ⟨fun _ => hsq, fun _ => ?_⟩
  by_cases hc : k.primeFactors.card = 4
  · exact quotient_eq_one_of_squarefree_four hsq hc hd
  · by_cases htwo : 2 ∣ k
    · exact he k hk hcap hd hsq (by omega) htwo (three_not_dvd_of_even hsq htwo hd)
    · have hcard := even_support_of_odd hsq htwo hd
      exact ho k hk hcap hd hsq (by obtain ⟨j, hj⟩ := hcard; omega) hcard htwo

end OMA.R_oeis_a400171_R2_H2_R1_H2_R1
