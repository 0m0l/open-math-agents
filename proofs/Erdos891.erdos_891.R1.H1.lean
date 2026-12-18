import OMAReductions.R_Erdos891_erdos_891_R1
import Mathlib

namespace Erdos891R1H1

open Nat Filter Finset
open scoped ArithmeticFunction.omega

private theorem solve_H1 : OMA.R_Erdos891_erdos_891_R1.H1 := by
  intro hcore k hk
  let P : ℕ := (k - 1).nth Nat.Prime
  have hP : P.Prime := Nat.prime_nth_prime (k - 1)
  have hmono : StrictMono (fun i : ℕ => i.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime
  have hset_eq : (Finset.Icc 1 P).filter Nat.Prime = (Finset.range k).image (fun i => i.nth Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpP⟩, hp⟩
      let idx := Nat.count Nat.Prime p
      have hnth : idx.nth Nat.Prime = p := Nat.nth_count hp
      have hidx_le : idx ≤ k - 1 := by
        by_contra hgt
        have hlt : k - 1 < idx := by omega
        have := hmono hlt
        dsimp only at this
        rw [hnth] at this
        omega
      exact ⟨idx, by omega, hnth⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨(Nat.prime_nth_prime i).one_le, ?_⟩, Nat.prime_nth_prime i⟩
      exact hmono.monotone (by omega : i ≤ k - 1)
  have hcard : ((Finset.Icc 1 P).filter Nat.Prime).card = k := by
    rw [hset_eq, Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
  have hprod : ∏ p ∈ (Finset.Icc 1 P).filter Nat.Prime, p = ∏ i ∈ range k, i.nth Nat.Prime := by
    rw [hset_eq, Finset.prod_image (fun a _ b _ hab => hmono.injective hab)]
  obtain ⟨N, hN⟩ := hcore k P hk hP hcard
  rw [eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨j, hj, hcard_pf⟩ := hN n hn
  rw [hprod] at hj
  refine ⟨n + j, Finset.mem_Ico.mpr ⟨Nat.le_add_right n j, Nat.add_lt_add_left hj n⟩, ?_⟩
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  exact hcard_pf

end Erdos891R1H1

theorem OMA.solution : OMA.R_Erdos891_erdos_891_R1.H1 :=
  Erdos891R1H1.solve_H1
