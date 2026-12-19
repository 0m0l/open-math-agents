import OMAReductions.R_Erdos288_erdos_288_R5_H1_R1

/-! Separate uniform prime-band congruences from a genuine change of coefficient.
The mixed case uses only the order of primes forced to have each coefficient.
A prime is forced to use one coefficient when its congruence for the other
coefficient fails. Thus the mixed test requires no search over breakpoints. -/

-- Credit: @mrcoven94

open Finset

namespace OMA.R_Erdos288_erdos_288_R5_H1_R1_H2_R1

/-- A single coefficient works throughout the middle prime band. -/
def H1 : Prop :=
  ∃ k B : ℕ, ∀ b : ℕ, B ≤ b →
    let L := Nat.lcmUpto b
    let S := (Ioc (b / 2) b).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let s := ((P - 1) * (∑ p ∈ S, L / p)) % P
    0 < s → s ∣ L →
    ∀ t : ℕ, (t = 1 ∨ t = 3) →
      (∀ p : ℕ, p.Prime → 3 < p → 2 * p ≤ b → b < 3 * p →
        p ∣ t * (L / p) + 2 * s) → 2 ^ b ≤ s ^ k

/-- Both coefficients are forced somewhere. Every prime forced to use one
must lie below every prime forced to use three. -/
def H2 : Prop :=
  ∃ k B : ℕ, ∀ b : ℕ, B ≤ b →
    let L := Nat.lcmUpto b
    let S := (Ioc (b / 2) b).filter Nat.Prime
    let P := ∏ p ∈ S, p
    let s := ((P - 1) * (∑ p ∈ S, L / p)) % P
    let inBand := fun p : ℕ => p.Prime ∧ 3 < p ∧ 2 * p ≤ b ∧ b < 3 * p
    let one := fun p : ℕ => p ∣ L / p + 2 * s
    let three := fun p : ℕ => p ∣ 3 * (L / p) + 2 * s
    0 < s → s ∣ L →
    (∃ p, inBand p ∧ ¬ one p) →
    (∃ q, inBand q ∧ ¬ three q) →
    (∀ p q, inBand p → inBand q → ¬ one p → ¬ three q → q < p) →
    2 ^ b ≤ s ^ k

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R5_H1_R1.H2 := by
  rintro ⟨k₁, B₁, uniform⟩ ⟨k₂, B₂, mixed⟩
  refine ⟨max k₁ k₂, max B₁ B₂, ?_⟩
  intro b hb L S P s hs hd ⟨j, _, _, hj⟩
  have finish₁ (h : 2 ^ b ≤ s ^ k₁) : 2 ^ b ≤ s ^ max k₁ k₂ :=
    h.trans (Nat.pow_le_pow_right hs (le_max_left _ _))
  have finish₂ (h : 2 ^ b ≤ s ^ k₂) : 2 ^ b ≤ s ^ max k₁ k₂ :=
    h.trans (Nat.pow_le_pow_right hs (le_max_right _ _))
  by_cases hone : ∀ p : ℕ, p.Prime → 3 < p → 2 * p ≤ b → b < 3 * p →
      p ∣ L / p + 2 * s
  · exact finish₁ (uniform b ((le_max_left _ _).trans hb) hs hd 1 (Or.inl rfl)
      (by simpa only [one_mul] using hone))
  by_cases hthree : ∀ p : ℕ, p.Prime → 3 < p → 2 * p ≤ b → b < 3 * p →
      p ∣ 3 * (L / p) + 2 * s
  · exact finish₁ (uniform b ((le_max_left _ _).trans hb) hs hd 3 (Or.inr rfl) hthree)
  push_neg at hone hthree
  obtain ⟨p, hp, hp₃, hp₂, hbp, hpOne⟩ := hone
  obtain ⟨q, hq, hq₃, hq₂, hbq, hqThree⟩ := hthree
  apply finish₂ (mixed b ((le_max_right _ _).trans hb) hs hd
    ⟨p, ⟨hp, hp₃, hp₂, hbp⟩, hpOne⟩ ⟨q, ⟨hq, hq₃, hq₂, hbq⟩, hqThree⟩ ?_)
  rintro x y ⟨hx, hx₃, hx₂, hbx⟩ ⟨hy, hy₃, hy₂, hby⟩ hxOne hyThree
  have hjx : j ≤ x := by
    by_contra h
    exact hxOne (by simpa only [if_neg h, one_mul] using hj x hx hx₃ hx₂ hbx)
  have hyj : y < j := by
    by_contra h
    have hjy := Nat.le_of_not_gt h
    exact hyThree (by simpa only [if_pos hjy] using hj y hy hy₃ hy₂ hby)
  exact hyj.trans_le hjx

end OMA.R_Erdos288_erdos_288_R5_H1_R1_H2_R1
