import OMAStatements.S_mo_104535

open OMA.S_mo_104535
open scoped BigOperators

private def rootSum {R : Type} [CommRing R] (a b : R) (r : ℕ) : R :=
  ∑ j ∈ Finset.range (r + 1), a ^ j * b ^ (r - j)

private theorem rootSum_succ {R : Type} [CommRing R] (a b : R) (r : ℕ) :
    rootSum a b (r + 1) = b * rootSum a b r + a ^ (r + 1) := by
  unfold rootSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [show r + 1 - j = (r - j) + 1 by omega, pow_succ]
  ring

private theorem root_closed {R : Type} [CommRing R] (a b : R) :
    ∀ r, heckeSeq (a + b) (a * b) r = rootSum a b r
  | 0 => by simp [heckeSeq, rootSum]
  | 1 => by rw [rootSum_succ]; simp [heckeSeq, rootSum, add_comm]
  | r + 2 => by
    rw [heckeSeq, root_closed a b (r + 1), root_closed a b r, rootSum_succ a b (r + 1)]
    have h := rootSum_succ a b r
    rw [pow_succ]
    linear_combination a * h

private theorem hecke_dvd (t q : ℤ) : ∀ r, q ∣ heckeSeq t q r - t ^ r
  | 0 => by simp [heckeSeq]
  | 1 => by simp [heckeSeq]
  | r + 2 => by
    obtain ⟨u, hu⟩ := hecke_dvd t q (r + 1)
    refine ⟨t * u - heckeSeq t q r, ?_⟩
    rw [heckeSeq, pow_succ t (r + 1)]
    linear_combination t * hu

theorem OMA.solution : type_of% @OMA.S_mo_104535.main := by
  refine ⟨fun R _ a b r => root_closed a b r, hecke_dvd, ?_, ?_⟩
  · intro t q r s
    obtain ⟨u, hu⟩ := hecke_dvd t q (r + s)
    obtain ⟨v, hv⟩ := hecke_dvd t q r
    obtain ⟨w, hw⟩ := hecke_dvd t q s
    refine ⟨u - v * heckeSeq t q s - t ^ r * w, ?_⟩
    rw [pow_add] at hu
    linear_combination hu - heckeSeq t q s * hv - t ^ r * hw
  · intro p m hp hm t ht r hr
    have hd : (p : ℤ) ∣ (p : ℤ) ^ m := dvd_pow_self _ (Nat.ne_of_gt hm)
    have h := dvd_trans hd (hecke_dvd t ((p : ℤ) ^ m) r)
    have hpow : (p : ℤ) ∣ t ^ r := by
      have hsub := dvd_sub hr h
      rwa [show heckeSeq t ((p : ℤ) ^ m) r - (heckeSeq t ((p : ℤ) ^ m) r - t ^ r) = t ^ r by ring] at hsub
    apply ht
    have hn := Int.natAbs_dvd_natAbs.mpr hpow
    rw [Int.natAbs_natCast, Int.natAbs_pow] at hn
    exact Int.natAbs_dvd_natAbs.mp (by simpa using hp.dvd_of_dvd_pow hn)
