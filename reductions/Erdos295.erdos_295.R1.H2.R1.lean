import OMAReductions.R_Erdos295_erdos_295_R1

-- Reduction Erdos295.erdos_295.R1.H2.R1 of step Erdos295.erdos_295.R1.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos295_erdos_295_R1_H2_R1

open Filter Finset

/-- The divisor data for a positive rational give its final two unit fractions. -/
def H1 : Prop :=
  ∀ r : ℚ, let u := r.num.natAbs; let v := r.den;
    0 < r → ∀ d : ℕ, 0 < d → d < v → d ∣ v^2 → u ∣ v + d →
      ∃ q z : ℕ, 0 < q ∧ q < z ∧ u * q = v + d ∧
        r = 1 / (q : ℚ) + 1 / (z : ℚ)

/-- A nearly consecutive Egyptian-fraction prefix cannot end in two unit fractions. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N+m-1
    let t := (Finset.univ.filter fun i => B < a i).card
    N*t^2 ≤ A*(B*(B+t)) →
    ∀ q z : ℕ, N ≤ q → (∀ i, a i < q) → q < z →
      1 - ∑ i, 1 / (a i : ℚ) = 1 / (q : ℚ) + 1 / (z : ℚ) → False

theorem main : H1 → H2 → OMA.R_Erdos295_erdos_295_R1.H2 := by
  intro halg han A
  filter_upwards [han A] with N hN
  intro m a mono lower scaled
  dsimp only
  intro bounded rpos d hd dlt hdvd hud huN hlt
  let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
  have hu : 0 < r.num.natAbs := by
    have hrnum : 0 < r.num := Rat.num_pos.mpr (show 0 < r from rpos)
    exact Int.natAbs_pos.mpr (ne_of_gt hrnum)
  obtain ⟨q, z, hq, hqz, huq, hr⟩ := halg r rpos d hd dlt hdvd hud
  have huQ : (0 : ℚ) < r.num.natAbs := by exact_mod_cast hu
  apply hN m a mono lower scaled bounded q z
  · rw [← huq] at huN
    have huN' : (r.num.natAbs : ℚ) * N ≤ r.num.natAbs * q := by exact_mod_cast huN
    have hle : (N : ℚ) ≤ q := le_of_mul_le_mul_left huN' huQ
    exact_mod_cast hle
  · intro i
    rw [← huq] at hlt
    have hi := hlt i
    have hltQ : (r.num.natAbs : ℚ) * a i < r.num.natAbs * q := by exact_mod_cast hi
    have hai : (a i : ℚ) < q := lt_of_mul_lt_mul_left hltQ huQ.le
    exact_mod_cast hai
  · exact hqz
  · exact hr

end OMA.R_Erdos295_erdos_295_R1_H2_R1
