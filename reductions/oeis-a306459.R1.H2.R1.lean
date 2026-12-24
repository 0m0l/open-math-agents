import OMAReductions.R_oeis_a306459_R1

-- Reduction oeis-a306459.R1.H2.R1 of step oeis-a306459.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a306459_R1_H2_R1

private def tetra (t : ℕ) : ℕ := (t + 2).choose 3

/-- Finite coverage using the terms whose values are at most one million. -/
def H1 : Prop :=
  ∀ n ∈ Finset.Ioc 200 1000000,
    ∃ w ∈ Finset.range 101, ∃ x ∈ Finset.range 181,
      ∃ y ∈ Finset.range 181, ∃ z ∈ Finset.range 181,
        w ^ 3 + (x + 2).choose 3 + (y + 2).choose 3 + (z + 2).choose 3 = n

/-- Square criterion for a pair of tetrahedral indices centered at `c`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n →
    ∃ w z c : ℕ,
      let base := w ^ 3 + (z + 2).choose 3 + 2 * (c + 2).choose 3
      let r := n - base
      let d := Nat.sqrt (r / (c + 1))
      base ≤ n ∧ d ≤ c ∧ (c + 1) * d ^ 2 = r

private theorem six_mul_tetra (t : ℕ) :
    6 * tetra t = (t + 2) * (t + 1) * t := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose' t 3
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, Nat.add_zero, Nat.mul_one]
    at h
  change (t + 2) * ((t + 1) * t) = 6 * (t + 3 - 1).choose 3 at h
  unfold tetra
  rw [show t + 3 - 1 = t + 2 by omega] at h
  rw [← h]
  ring

private theorem tetra_pair (c d : ℕ) (hd : d ≤ c) :
    tetra (c + d) + tetra (c - d) = 2 * tetra c + (c + 1) * d ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [Nat.mul_add, Nat.mul_add, six_mul_tetra, six_mul_tetra,
    show 6 * (2 * tetra c) = 2 * (6 * tetra c) by ring, six_mul_tetra]
  obtain ⟨a, rfl⟩ : ∃ a, c = a + d := ⟨c - d, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a306459_R1.H2 := by
  intro hFinite hSquare n hn
  by_cases hn' : n ≤ 1000000
  · obtain ⟨w, _, x, _, y, _, z, _, h⟩ := hFinite n (Finset.mem_Ioc.mpr ⟨hn, hn'⟩)
    exact ⟨w, x, y, z, h⟩
  · obtain ⟨w, z, c, hBase, hd, hSq⟩ := hSquare n (lt_of_not_ge hn')
    let base := w ^ 3 + (z + 2).choose 3 + 2 * (c + 2).choose 3
    let d := Nat.sqrt ((n - base) / (c + 1))
    change base ≤ n at hBase
    change d ≤ c at hd
    change (c + 1) * d ^ 2 = n - base at hSq
    refine ⟨w, z, c + d, c - d, ?_⟩
    change w ^ 3 + tetra z + tetra (c + d) + tetra (c - d) = n
    rw [Nat.add_assoc (w ^ 3 + tetra z), tetra_pair c d hd,
      ← Nat.add_assoc, hSq]
    change base + (n - base) = n
    omega

end OMA.R_oeis_a306459_R1_H2_R1
