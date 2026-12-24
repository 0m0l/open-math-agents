import OMAStatements.S_oeis_a395520

-- Reduction oeis-a395520.R1 of A395520: First differences of A036349.
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a395520_R1

open OMA.S_oeis_a395520

/-- Every block of B+1 consecutive primes up to a prime gap value contains
at least one value already seen. This condition concerns only order of discovery. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n k : ℕ, 1 ≤ k → (a k).Prime → Nat.nth Nat.Prime (n + B) ≤ a k →
    ∃ d ≤ B, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ a j = Nat.nth Nat.Prime (n + d)

/-- A uniform deadline just for a prime and its immediate successor. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n k : ℕ, 1 ≤ k → a k = Nat.nth Nat.Prime (n + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + D ∧ a j = Nat.nth Nat.Prime n

/-- Necessity, including when some primes never occur. If a block of C+1 primes
is missing then its distinct values must all fit in the next C indices. -/
theorem necessary (h : type_of% @OMA.S_oeis_a395520.main) : H1 ∧ H2 := by
  obtain ⟨C, hC⟩ := h
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  constructor
  · refine ⟨C, ?_⟩
    intro n k hk hq htop
    by_contra missing
    let f := fun d => Nat.nth Nat.Prime (n + d)
    have inj : Function.Injective f := fun _ _ e => Nat.add_left_cancel (mono.injective e)
    have sub : (Finset.range (C + 1)).image f ⊆ (Finset.Ioc k (k + C)).image a := by
      intro p hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp
      have hd' : d ≤ C := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      have le : f d ≤ a k := (mono.monotone (Nat.add_le_add_left hd' n)).trans htop
      have lt : f d < a k := lt_of_le_of_ne le fun e =>
        missing ⟨d, hd', k, hk, le_rfl, e.symm⟩
      obtain ⟨j, hj, bound, he⟩ := hC _ _ k (Nat.prime_nth_prime (n + d)) hq lt hk rfl
      have later : k < j := lt_of_not_ge fun early => missing ⟨d, hd', j, hj, early, he⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioc.mpr ⟨later, bound⟩, he⟩
    have impossible := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ inj, Finset.card_range, Nat.card_Ioc] at impossible
    omega
  · exact ⟨C, fun n k hk he => hC _ _ k (Nat.prime_nth_prime n)
      (Nat.prime_nth_prime (n + 1)) (mono (Nat.lt_succ_self n)) hk he⟩

/-- Iterating the adjacent deadline d times costs at most d * D steps. -/
lemma descend {D : ℕ} (step : ∀ n k : ℕ, 1 ≤ k → a k = Nat.nth Nat.Prime (n + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + D ∧ a j = Nat.nth Nat.Prime n)
    (n d k : ℕ) (hk : 1 ≤ k) (he : a k = Nat.nth Nat.Prime (n + d)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k + d * D ∧ a j = Nat.nth Nat.Prime n := by
  induction d generalizing k with
  | zero => exact ⟨k, hk, by simp, he⟩
  | succ d ih =>
    obtain ⟨i, hi, hiD, ei⟩ := step (n + d) k hk he
    obtain ⟨j, hj, hjD, ej⟩ := ih i hi ei
    refine ⟨j, hj, ?_, ej⟩
    rw [Nat.succ_mul]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395520.main := by
  rintro ⟨B, blocks⟩ ⟨D, step⟩
  refine ⟨B * D, ?_⟩
  intro p q k hp hq hpq hk he
  let n := Nat.count Nat.Prime p
  let m := Nat.count Nat.Prime q
  have en : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have em : Nat.nth Nat.Prime m = q := Nat.nth_count hq
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hnm : n < m := mono.lt_iff_lt.mp (by rwa [en, em])
  have hit : ∃ d ≤ B, ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ a i = Nat.nth Nat.Prime (n + d) := by
    by_cases h : n + B ≤ m
    · exact blocks n k hk (he.symm ▸ hq) ((mono.monotone h).trans (em.trans he.symm).le)
    · refine ⟨m - n, by omega, k, hk, le_rfl, ?_⟩
      rw [Nat.add_sub_of_le hnm.le, em, he]
  obtain ⟨d, hd, i, hi, hik, ei⟩ := hit
  obtain ⟨j, hj, hjD, ej⟩ := descend step n d i hi ei
  exact ⟨j, hj, hjD.trans (Nat.add_le_add hik (Nat.mul_le_mul_right D hd)), ej.trans en⟩

end OMA.R_oeis_a395520_R1
