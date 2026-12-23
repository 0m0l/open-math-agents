import OMAReductions.R_oeis_a164014_R1

-- Reduction oeis-a164014.R1.H3.R1 of step oeis-a164014.R1.H3
-- Credit: @kimihiro64
-- Reuses @Value-DD's padded-tuple lemma; the mixed tuples below handle new classes.
-- The fixed tuples give a sum offset S and product P; k ≡ -S (mod P)
-- then forces the second multiplier (k+S)/P. Both divisibility and strict
-- inequality of the new multiplier hold for the whole stated progressions.

namespace OMA.R_oeis_a164014_R1_H3_R1

open OMA.S_oeis_a164014
open OMA.R_oeis_a164014_R1 (kill)

private def Residual (k : ℕ) : Prop :=
  (k - 1).Prime ∧ k % 64 = 24 ∧ k % 9 ≠ 2 ∧
  (k % 320 ≠ 152 ∧
   k % 224 ≠ 152 ∧
   k % 288 ≠ 248 ∧
   k % 640 ≠ 280 ∧
   k % 704 ≠ 152 ∧
   k % 800 ≠ 728 ∧
   k % 960 ≠ 856 ∧
   k % 1088 ≠ 728) ∧
  ∀ z : ℕ, HasSolution k z → z = k

/-- Explicit mixed tuples rule out eight progressions in the 24-mod-64 branch. -/
lemma mixed_exclusions (k : ℕ) (hk : k % 64 = 24)
    (ht : ∀ z : ℕ, HasSolution k z → z = k) :
    k % 320 ≠ 152 ∧
    k % 224 ≠ 152 ∧
    k % 288 ≠ 248 ∧
    k % 640 ≠ 280 ∧
    k % 704 ≠ 152 ∧
    k % 800 ≠ 728 ∧
    k % 960 ≠ 856 ∧
    k % 1088 ≠ 728 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    let v : Fin 4 → ℕ := ![2, 2, 8, 10]
    have hs : (∑ i, v i ^ 2) = 172 := by decide
    have hp : (∏ i, v i) = 320 := by decide
    exact kill k ((k + 168) / 320) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 5 → ℕ := ![2, 2, 2, 4, 7]
    have hs : (∑ i, v i ^ 2) = 77 := by decide
    have hp : (∏ i, v i) = 224 := by decide
    exact kill k ((k + 72) / 224) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 6 → ℕ := ![2, 2, 2, 3, 3, 4]
    have hs : (∑ i, v i ^ 2) = 46 := by decide
    have hp : (∏ i, v i) = 288 := by decide
    exact kill k ((k + 40) / 288) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 4 → ℕ := ![2, 2, 10, 16]
    have hs : (∑ i, v i ^ 2) = 364 := by decide
    have hp : (∏ i, v i) = 640 := by decide
    exact kill k ((k + 360) / 640) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 4 → ℕ := ![2, 2, 8, 22]
    have hs : (∑ i, v i ^ 2) = 556 := by decide
    have hp : (∏ i, v i) = 704 := by decide
    exact kill k ((k + 552) / 704) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 6 → ℕ := ![2, 2, 2, 4, 5, 5]
    have hs : (∑ i, v i ^ 2) = 78 := by decide
    have hp : (∏ i, v i) = 800 := by decide
    exact kill k ((k + 72) / 800) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 6 → ℕ := ![2, 2, 2, 8, 3, 5]
    have hs : (∑ i, v i ^ 2) = 110 := by decide
    have hp : (∏ i, v i) = 960 := by decide
    exact kill k ((k + 104) / 960) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht
  · intro h
    let v : Fin 5 → ℕ := ![2, 2, 2, 8, 17]
    have hs : (∑ i, v i ^ 2) = 365 := by decide
    have hp : (∏ i, v i) = 1088 := by decide
    exact kill k ((k + 360) / 1088) v (by decide) (by omega)
      (by rw [hs, hp]; omega) (by omega) ht

/-- The remaining dimensions divisible by three. -/
def H1 : Prop := {k : ℕ | Residual k ∧ k % 3 = 0}.Finite

/-- The remaining dimensions congruent to two modulo three. -/
def H2 : Prop := {k : ℕ | Residual k ∧ k % 3 = 2}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a164014_R1.H3 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  intro k hk
  obtain ⟨hp, h64, h9, ht⟩ := hk
  have hr : Residual k := ⟨hp, h64, h9, mixed_exclusions k h64 ht, ht⟩
  have h3 : k % 3 ≠ 1 := by
    intro h
    have hd : 3 ∣ k - 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  change (Residual k ∧ k % 3 = 0) ∨ (Residual k ∧ k % 3 = 2)
  by_cases h : k % 3 = 0
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨hr, by omega⟩

end OMA.R_oeis_a164014_R1_H3_R1
