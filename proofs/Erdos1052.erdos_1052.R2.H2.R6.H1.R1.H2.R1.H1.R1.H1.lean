import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1
/- References:
Open Math Agents, Erdős 1052 sibling proof (2026), prime_product_valuation and balance_valuation.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H2.R1.H1.lean
-/

open Finset

private theorem prime_product_valuation {r : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hS p hp).ne_zero)]
  have hz (p : ℕ) (hp : p ∈ S) (hne : r ≠ p) : p.factorization r = 0 := by
    rw [← pow_one p, (hS p hp).factorization_pow, Finsupp.single_eq_of_ne hne]
  by_cases hr : r ∈ S
  · rw [if_pos hr, ← Finset.add_sum_erase S (fun p => p.factorization r) hr,
      Finset.sum_eq_zero (fun p hp => hz p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp).symm),
      add_zero]
    exact (hS r hr).factorization_self
  · rw [if_neg hr]
    exact Finset.sum_eq_zero fun p hp => hz p hp (fun h => hr (h ▸ hp))

private theorem balance_valuation {u c m r : ℕ} {S : Finset ℕ}
    (hu : u ≠ 0) (hc : c ≠ 0) (hr : r ≠ 2) (hS : ∀ p ∈ S, p.Prime)
    (hbal : u * (∏ p ∈ S, (p + 1)) = 2 ^ m * c * ∏ p ∈ S, p) :
    u.factorization r + (∑ p ∈ S, (p + 1).factorization r) =
      c.factorization r + (if r ∈ S then 1 else 0) := by
  have hS0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hP0 : (∏ p ∈ S, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have h2 : (2 : ℕ) ^ m ≠ 0 := (Nat.two_pow_pos _).ne'
  have h := congrArg (fun n : ℕ => n.factorization r) hbal
  change (u * ∏ p ∈ S, (p + 1)).factorization r =
    (2 ^ m * c * ∏ p ∈ S, p).factorization r at h
  rw [Nat.factorization_mul hu hP0, Nat.factorization_mul (mul_ne_zero h2 hc) hS0,
    Nat.factorization_mul h2 hc] at h
  simpa only [Finsupp.add_apply,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p : ∀ p ∈ S, p + 1 ≠ 0),
    Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr, zero_add,
    prime_product_valuation hS] using h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro c a u S hc hS hbal
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have hprod : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hprime q hq).ne_zero
  have hbal' : u * (∏ q ∈ S, (q + 1)) = 2 ^ (a + 1) * c * ∏ q ∈ S, q := by
    simpa only [Nat.add_comm 1, pow_succ', Nat.mul_assoc] using hbal
  have hu : u ≠ 0 := by
    intro hu
    have hne := mul_ne_zero (mul_ne_zero (Nat.two_pow_pos (a + 1)).ne' hc) hprod
    apply hne
    rw [← hbal', hu, zero_mul]
  let v := fun p r : ℕ => (p + 1).factorization r
  have hbudget (r : ℕ) (hr : r ≠ 2) :
      (∑ p ∈ S, v p r) ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
    have h := balance_valuation hu hc hr hprime hbal'
    exact (Nat.le_add_left _ _).trans_eq h
  have hnoC {r : ℕ} (hr : r ∈ S) : ¬ r ∣ c :=
    fun hd => (hS r hr).2 (dvd_mul_of_dvd_right hd _)
  let A := c.primeFactors.erase 2
  let T := S.filter (fun r => r ≠ 2 ∧ r % 3 = 2)
  let B := S.filter (fun p => p % 3 = 1 ∧
    ∃ r ∈ (ordCompl[2] (1 + p)).primeFactors, r ∉ S ∨ r % 3 ≠ 1)
  change B.card ≤ (∑ r ∈ c.primeFactors, c.factorization r) + c.factorization 3 + 1
  have hA : (∑ r ∈ A, ∑ p ∈ S, v p r) ≤ ∑ r ∈ c.primeFactors, c.factorization r := by
    calc
      _ ≤ ∑ r ∈ A, c.factorization r := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr2, hrc⟩ := Finset.mem_erase.mp hr
        have hrS : r ∉ S := fun h => hnoC h (Nat.dvd_of_mem_primeFactors hrc)
        simpa only [if_neg hrS, add_zero] using hbudget r hr2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  have hT : (∑ r ∈ T, ∑ p ∈ S, v p r) ≤ T.card := by
    calc
      _ ≤ ∑ _r ∈ T, 1 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hrS, hr2, _⟩ := Finset.mem_filter.mp hr
        simpa only [Nat.factorization_eq_zero_of_not_dvd (hnoC hrS), if_pos hrS, zero_add]
          using hbudget r hr2
      _ = _ := by simp
  have hT3 : T.card ≤ c.factorization 3 + 1 := by
    calc
      T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, v p 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp3 := (Finset.mem_filter.mp hp).2.2
        exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
      _ ≤ ∑ p ∈ S, v p 3 := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := (hbudget 3 (by decide)).trans (Nat.add_le_add_left (by split <;> omega) _)
  have hpoint (p : ℕ) (hp : p ∈ B) :
      1 ≤ (∑ r ∈ A, v p r) + ∑ r ∈ T, v p r := by
    obtain ⟨_, hp3, r, hr, hbad⟩ := Finset.mem_filter.mp hp
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hd := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.ordCompl_dvd (1 + p) 2)
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
        (Nat.dvd_of_mem_primeFactors hr)
    have hv : 1 ≤ v p r :=
      hrp.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by simpa [Nat.add_comm] using hd)
    by_cases hrS : r ∈ S
    · have hr3 : r % 3 ≠ 0 := by
        intro h
        have := (Nat.dvd_of_mod_eq_zero h).trans hd
        omega
      have hr31 := hbad.resolve_left (fun hn => hn hrS)
      have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hrS, hr2, by omega⟩
      have hsum := Finset.single_le_sum (f := fun q => v p q) (fun _ _ => Nat.zero_le _) hrT
      omega
    · have hsum := Finset.single_le_sum (f := fun q => v q r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mp hp).1
      have hbound : 1 ≤ c.factorization r := by
        have := hbudget r hr2
        rw [if_neg hrS, add_zero] at this
        omega
      have hrc : r ∣ c := by
        by_contra hn
        have := Nat.factorization_eq_zero_of_not_dvd hn
        omega
      have hrA : r ∈ A := Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hrp, hrc, hc⟩⟩
      have hval := Finset.single_le_sum (f := fun q => v p q) (fun _ _ => Nat.zero_le _) hrA
      omega
  calc
    B.card = ∑ _p ∈ B, 1 := by simp
    _ ≤ ∑ p ∈ B, ((∑ r ∈ A, v p r) + ∑ r ∈ T, v p r) := Finset.sum_le_sum hpoint
    _ ≤ ∑ p ∈ S, ((∑ r ∈ A, v p r) + ∑ r ∈ T, v p r) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (∑ r ∈ A, ∑ p ∈ S, v p r) + ∑ r ∈ T, ∑ p ∈ S, v p r := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := A),
        Finset.sum_comm (s := S) (t := T)]
    _ ≤ _ := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add hA (hT.trans hT3)
