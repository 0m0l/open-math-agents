import OMAReductions.R_mo_506281_R2
import Mathlib

/-!
MathOverflow 506281. Credit to @datdzrgb for the statement and @WahajAB
for the excess criterion in PR #289565. See that reduction for earlier
work by YizhiJiao, Hiphex and SRestia on the construction.
-/

open Finset

theorem OMA.solution : OMA.R_mo_506281_R2.H2 := by
  intro n r hr hrn hsum d hd ha
  have hn : n ≠ 0 := by
    have hlt := (Nat.mem_properDivisors.mp hd).2
    omega
  obtain ⟨k, hk, rfl⟩ := (Nat.mem_properDivisors_iff_exists hn).mp hd
  have hk₀ : 0 < k := by omega
  let T := d.divisors.image (· * k)
  have hT : T ⊆ (d * k).divisors := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 k, hn⟩
  have hbig : 2 * (d * k) + k ≤ ∑ i ∈ T, i := by
    rw [Nat.abundant_iff_sum_divisors] at ha
    have hle : 2 * d + 1 ≤ ∑ i ∈ d.divisors, i := ha
    unfold T
    rw [sum_image]
    · simpa only [Finset.sum_mul, add_mul, one_mul, mul_assoc] using
        Nat.mul_le_mul_right k hle
    · intro x _ y _ he
      exact Nat.eq_of_mul_eq_mul_right hk₀ he
  have compare : ∀ U : Finset ℕ, U ⊆ (d*k).divisors →
      (∑ i ∈ U, i) ≤ ∑ i ∈ (d*k).divisors, i := by
    intro U hU
    exact Finset.sum_le_sum_of_subset_of_nonneg hU (by intros; omega)
  by_cases hkr : r ≤ k
  · have := compare T hT
    omega
  · have hout : r ∉ T := by
      intro hm
      obtain ⟨x, _, he⟩ := mem_image.mp hm
      have hdiv : k ∣ r := ⟨x, by rw [mul_comm, he]⟩
      rcases (Nat.dvd_prime hr).mp hdiv with h | h <;> omega
    have hin := compare (insert r T) (insert_subset (Nat.mem_divisors.mpr ⟨hrn, hn⟩) hT)
    rw [Finset.sum_insert hout] at hin
    omega
