import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1

/-!
For the simultaneous prime triple, write q = 60t+1. For each of the five
prime bases b below, b-1 divides 60. Thus the digit sum of 60t-1 is
congruent to b-2 modulo b-1. If b does not divide t, it either supplies
the desired witness immediately or forces 60t-1 to be a sum of exactly
b-2 powers of b. All such restrictions hold simultaneously. If every
base divides t, the surviving parameter is a multiple of their product.
The finite prefix is discharged without requiring the three primes.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1

private theorem powers_of_digits (b : ℕ) (ds : List ℕ) :
    ∃ es : List ℕ, es.length = ds.sum ∧ (es.map (b ^ ·)).sum = Nat.ofDigits b ds := by
  induction ds with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨es, hlen, hsum⟩ := ih
    refine ⟨List.replicate d 0 ++ es.map Nat.succ, by simp [hlen], ?_⟩
    simp [List.map_append, List.map_map, Function.comp_def, pow_succ',
      List.sum_map_mul_left, hsum, Nat.ofDigits_cons]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem finite_witness (t : ℕ) (ht : 2 ≤ t) (hmax : t ≤ 4096) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 60*t ∧ p ≤ (p.digits (60*t-1)).sum := by
  have table : ∀ i : Fin 4097, 2 ≤ i.val →
      ([7,11,13,17,19] : List ℕ).any (fun b =>
        decide (¬ b ∣ 60*i.val ∧ b ≤ (b.digits (60*i.val-1)).sum)) = true := by
    decide +kernel
  obtain ⟨p, hp, hw⟩ := List.any_eq_true.mp (table ⟨t, by omega⟩ ht)
  exact ⟨p, (show ∀ p ∈ ([7,11,13,17,19] : List ℕ), Nat.Prime p by decide) p hp,
    of_decide_eq_true hw⟩

/-- Away from the common progression, every base missing from t forces a
simultaneous sparse power-sum representation. -/
def H1 : Prop :=
  ∀ t : ℕ, 4096 < t → ¬ 1892891 ∣ t →
    (60*t+1).Prime → (30*t+1).Prime → (20*t+1).Prime →
    (∀ b ∈ ([7,11,13,31,61] : List ℕ), ¬ b ∣ t →
      ∃ es : List ℕ, es.length = b-2 ∧ (es.map (b ^ ·)).sum = 60*t-1) →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 60*t ∧ p ≤ (p.digits (60*t-1)).sum

/-- When all five bases are unavailable, the three linear forms lie on
the progression t = 1892891u. -/
def H2 : Prop :=
  ∀ u : ℕ, 0 < u →
    (113573460*u+1).Prime → (56786730*u+1).Prime → (37857820*u+1).Prime →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 113573460*u ∧ p ≤ (p.digits (113573460*u-1)).sum

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R1_H2_R1.H2 := by
  intro sparse progression q hq hbig h30 hpair
  obtain ⟨p, r, hp, hr, hq1, hq2⟩ := hpair
  have hpOdd := hp.eq_two_or_odd
  obtain ⟨t, rfl, rfl, rfl⟩ :
      ∃ t : ℕ, q = 60*t+1 ∧ p = 30*t+1 ∧ r = 20*t+1 := ⟨q / 60, by omega⟩
  change ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 60*t+1-1 ∧ p ≤ (p.digits (60*t+1-2)).sum
  rw [show 60*t+1-1 = 60*t by omega, show 60*t+1-2 = 60*t-1 by omega]
  by_cases small : t ≤ 4096
  · exact finite_witness t (by omega) small
  by_cases wheel : 1892891 ∣ t
  · obtain ⟨u, hu⟩ := wheel
    have hu0 : 0 < u := by omega
    rw [hu, ← Nat.mul_assoc] at hq hp hr ⊢
    exact progression u hu0 hq hp hr
  by_contra absent
  apply absent
  apply sparse t (by omega) wheel hq hp hr
  intro b hb hnd
  have basic : ∀ b ∈ ([7,11,13,31,61] : List ℕ), Nat.Prime b ∧ ¬ b ∣ 60 := by decide
  have prime := (basic b hb).1
  have nd : ¬ b ∣ 60*t := fun h => (prime.dvd_mul.mp h).elim (basic b hb).2 hnd
  have lt : (b.digits (60*t-1)).sum < b := by
    by_contra! h
    exact absent ⟨b, prime, nd, h⟩
  obtain ⟨es, hl, hs⟩ := powers_of_digits b (b.digits (60*t-1))
  refine ⟨es, hl.trans ?_, hs.trans (Nat.ofDigits_digits _ _)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hbase : b % (b-1) = 1 := by
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have hm := Nat.modEq_digits_sum (b-1) b hbase (60*t-1)
  unfold Nat.ModEq at hm
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> norm_num1 at hm ⊢ <;> omega

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1
