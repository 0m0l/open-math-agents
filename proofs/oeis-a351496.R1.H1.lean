import OMAReductions.R_oeis_a351496_R1
import Mathlib

-- Step oeis-a351496.R1.H1: hypothesis H1 of reduction oeis-a351496.R1.
-- Credit: @perturbedmuffin

/-!
Step oeis-a351496.R1.H1: a valid sequence exists. `f n = p_n * p_(n+1)` (consecutive primes) is strictly
increasing, so the largest and second largest earlier terms are `f (n-1)` and `f (n-2)`;
`p_n` divides `gcd (f n) (f (n-1))`, and `f n`, `f (n-2)` are products of disjoint primes.
-/

namespace OMA.A351496H1

open OMA.S_oeis_a351496

/-- For a strictly increasing `f`, the largest of `f 1, ..., f (n-1)` is `f (n-1)`. -/
theorem largest_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) {n : ℕ} (hn : 2 ≤ n) :
    largest f n = f (n - 1) := by
  unfold largest
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact hf.monotone (Finset.mem_Icc.mp hi).2
  · exact Finset.le_sup (f := id)
      (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- For a strictly increasing `f`, the second largest of `f 1, ..., f (n-1)` is `f (n-2)`. -/
theorem second_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f) {n : ℕ} (hn : 3 ≤ n) :
    second f n = f (n - 2) := by
  unfold second
  rw [largest_of_strictMono hf (by omega)]
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb2
    have hi' := Finset.mem_Icc.mp hi
    have hne : i ≠ n - 1 := fun h => hb1 (by rw [h])
    exact hf.monotone (by omega)
  · apply Finset.le_sup (f := id)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image_of_mem f
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
    exact (hf (by omega : n - 2 < n - 1)).ne

end OMA.A351496H1

open OMA.S_oeis_a351496 OMA.A351496H1 in
theorem OMA.solution : OMA.R_oeis_a351496_R1.H1 := by
  have hp : ∀ i, (Nat.nth Nat.Prime i).Prime := fun i => Nat.prime_nth_prime i
  have hps : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hf : StrictMono (fun n => Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1)) := by
    intro a b hab
    exact Nat.mul_lt_mul'' (hps hab) (hps (by omega))
  have hcop : ∀ i j, i ≠ j → Nat.Coprime (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime j) :=
    fun i j hij => (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hps.injective h))
  refine ⟨fun n => Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1),
    fun n _ => Nat.mul_pos (hp n).pos (hp (n + 1)).pos, hf.injective.injOn, ?_⟩
  intro n hn
  rw [largest_of_strictMono hf (by omega), second_of_strictMono hf (by omega)]
  constructor
  · have hd : Nat.nth Nat.Prime n ∣ Nat.gcd (Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1))
        (Nat.nth Nat.Prime (n - 1) * Nat.nth Nat.Prime (n - 1 + 1)) := by
      refine Nat.dvd_gcd (dvd_mul_right _ _) ?_
      rw [Nat.sub_add_cancel (by omega)]
      exact dvd_mul_left _ _
    have hpos : 0 < Nat.gcd (Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1))
        (Nat.nth Nat.Prime (n - 1) * Nat.nth Nat.Prime (n - 1 + 1)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (hp n).pos (hp (n + 1)).pos)
    exact lt_of_lt_of_le (hp n).one_lt (Nat.le_of_dvd hpos hd)
  · show Nat.Coprime (Nat.nth Nat.Prime n * Nat.nth Nat.Prime (n + 1))
      (Nat.nth Nat.Prime (n - 2) * Nat.nth Nat.Prime (n - 2 + 1))
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_right <;> apply hcop <;> omega
    · apply Nat.Coprime.mul_right <;> apply hcop <;> omega
