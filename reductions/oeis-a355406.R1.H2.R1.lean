import OMAReductions.R_oeis_a355406_R1

-- Reduction oeis-a355406.R1.H2.R1 of step oeis-a355406.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a355406_R1_H2_R1

open OMA.S_oeis_a355406

/-- The even part of the count should be the full count at half the cutoff.
This is a finite identity, including the case of orbits that never hit a power. -/
def H1 : Prop :=
  let S := {m : ℕ | (¬ ∃ e : ℕ, m = 2 ^ e) ∧ maxPow2 m ≠ 16}
  ∀ n : ℕ, ((Set.Icc 1 n ∩ S).ncard : ℤ) =
    ((Set.Icc 1 (n / 2) ∩ S).ncard : ℤ) +
    ((Set.Icc 1 n ∩ {m : ℕ | m ∈ S ∧ m % 2 = 1}).ncard : ℤ)

/-- Only odd starting values need an asymptotic estimate. There are
n - floor(n/2) such inputs, including 1 in the denominator. -/
def H2 : Prop :=
  let S := {m : ℕ | (¬ ∃ e : ℕ, m = 2 ^ e) ∧ maxPow2 m ≠ 16}
  ∀ k : ℕ, ∃ T : ℕ, ∀ n : ℕ, T ≤ n →
    ((k : ℤ) + 1) *
      |16 * ((Set.Icc 1 n ∩ {m : ℕ | m ∈ S ∧ m % 2 = 1}).ncard : ℤ) -
        ((n : ℤ) - ((n / 2 : ℕ) : ℤ))| ≤ (n : ℤ)

/-- Absorb the finite initial segment in a single additive constant.
The slope 2 is preserved since twice the half-cutoff is at most n. -/
lemma contract (D : ℕ → ℤ) (T : ℕ)
    (step : ∀ n : ℕ, T ≤ n → D n ≤ D (n / 2) + n) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → D n < 16 * (n : ℤ) := by
  have finiteBound : ∀ t : ℕ, ∃ b : ℕ, ∀ n : ℕ, n ≤ t → D n ≤ (b : ℤ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨(D 0).toNat, ?_⟩
      intro n hn
      have : n = 0 := by omega
      subst n
      omega
    | succ t ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + (D (t + 1)).toNat, ?_⟩
      intro n hn
      by_cases h : n ≤ t
      · have := hb n h
        omega
      · have : n = t + 1 := by omega
        subst n
        omega
  obtain ⟨b, hb⟩ := finiteBound T
  have bound : ∀ n : ℕ, D n ≤ 2 * (n : ℤ) + b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ T
      · have := hb n hn
        omega
      · have hs := step n (by omega)
        have hi := ih (n / 2) (by omega)
        omega
  refine ⟨b + 1, ?_⟩
  intro n hn
  have := bound n
  omega

theorem main : H1 → H2 → OMA.R_oeis_a355406_R1.H2 := by
  intro splitCount oddEstimate k
  let S := {m : ℕ | (¬ ∃ e : ℕ, m = 2 ^ e) ∧ maxPow2 m ≠ 16}
  let C := fun n : ℕ => ((Set.Icc 1 n ∩ S).ncard : ℤ)
  let A := fun n : ℕ =>
    ((Set.Icc 1 n ∩ {m : ℕ | m ∈ S ∧ m % 2 = 1}).ncard : ℤ)
  let E := fun n : ℕ => 16 * C n - 1 * (n : ℤ)
  let w := (k : ℤ) + 1
  obtain ⟨T, hT⟩ := oddEstimate k
  apply contract (fun n => w * |E n|) T
  intro n hn
  let r := 16 * A n - ((n : ℤ) - ((n / 2 : ℕ) : ℤ))
  have hr : w * |r| ≤ (n : ℤ) := hT n hn
  have hc : C n = C (n / 2) + A n := splitCount n
  have he : E n = E (n / 2) + r := by
    dsimp only [E, r]
    rw [hc]
    ring
  change w * |E n| ≤ w * |E (n / 2)| + (n : ℤ)
  rw [he]
  calc
    _ ≤ w * (|E (n / 2)| + |r|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by unfold w; positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add le_rfl hr

end OMA.R_oeis_a355406_R1_H2_R1
