import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3
import Mathlib

/-! Factorial-slope reduction of `Erdos647.erdos_647.variants.infinite.R3.H1` to Dickson's conjecture. -/

-- Credit: @ava-huang-dev

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1

def H1 : Prop :=
  (∀ k : ℕ, k ≤ 2 →
    {n : ℕ | ∀ j : ℕ, 0 < j → j < k → ∃ p : ℕ, p.Prime ∧ n - j = j * p}.Infinite) ∧
  (∀ k : ℕ, 3 ≤ k →
    (∀ j : ℕ, 0 < j → j < k →
      0 < (k - 1).factorial / j ∧ j * ((k - 1).factorial / j) = (k - 1).factorial) ∧
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, 0 < x ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ p ∣ (((k - 1).factorial / j) * x - 1)))

def H2 : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ a ∈ S, 0 < a) →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, 0 < x ∧ ∀ a ∈ S, ¬ p ∣ (a * x - 1)) →
    {x : ℕ | 0 < x ∧ ∀ a ∈ S, (a * x - 1).Prime}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_infinite_R3.H1 := by
  classical
  rintro ⟨hbase, hadm⟩ hdickson k
  by_cases hk2 : k ≤ 2
  · exact hbase k hk2
  · obtain ⟨hdiv, hloc⟩ := hadm k (by omega)
    let f : ℕ → ℕ := fun j => (k - 1).factorial / j
    let S : Finset ℕ := (Finset.Ico 1 k).image f
    have hne : S.Nonempty := ⟨f 1, Finset.mem_image.mpr ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
    have hpos : ∀ a ∈ S, 0 < a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
      exact (hdiv j (by omega) hjk).1
    have hadmS : ∀ p : ℕ, p.Prime → ∃ x : ℕ, 0 < x ∧ ∀ a ∈ S, ¬ p ∣ (a * x - 1) := by
      intro p hp
      obtain ⟨x, hx, hnot⟩ := hloc p hp
      refine ⟨x, hx, fun a ha => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
      exact hnot j (by omega) hjk
    have hinf := hdickson S hne hpos hadmS
    let F := (k - 1).factorial
    have hinj : Set.InjOn (fun x : ℕ => F * x) {x : ℕ | 0 < x ∧ ∀ a ∈ S, (a * x - 1).Prime} :=
      fun _ _ _ _ h => mul_left_cancel₀ (Nat.factorial_ne_zero (k - 1)) h
    refine (hinf.image hinj).mono ?_
    rintro n ⟨x, ⟨_, hprimes⟩, rfl⟩ j hj0 hjk
    have haS : f j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨hj0, hjk⟩, rfl⟩
    refine ⟨f j * x - 1, hprimes (f j) haS, ?_⟩
    calc
      F * x - j = (j * f j) * x - j * 1 := by rw [(hdiv j hj0 hjk).2, mul_one]
      _ = j * (f j * x) - j * 1 := by rw [mul_assoc]
      _ = j * (f j * x - 1) := (Nat.mul_sub j (f j * x) 1).symm

end OMA.R_Erdos647_erdos_647_variants_infinite_R3_H1_R1
