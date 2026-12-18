import OMAReductions.R_OeisA231830_conjecture_R2

-- Reduction OeisA231830.conjecture.R2.H2.R1 of step OeisA231830.conjecture.R2.H2
-- Credit: @EN1AK

namespace OMA.R_OeisA231830_conjecture_R2_H2_R1

/-- A critical residue forces the prime to be one modulo three.

Writing the residue as `t ^ 2` (possible along this orbit), the element
`(3 * t - 1) / 2` is a primitive cube root of unity in `ZMod p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ i : ℕ,
    let r := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p)
    (3 * r i + 1) % p = 0 → 3 ∣ p - 1

/-- The critical-reset tail, restricted to the primes not excluded by `H1`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 3 ∣ p - 1 → ∀ i j : ℕ, i + 1 + j < p →
    let r := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p)
    (3 * r i + 1) % p = 0 →
    ∀ seed : ℕ, (27 * seed + 4) % p ^ 2 = 0 →
      (Nat.rec (motive := fun _ => ℕ) seed (fun _ x => x * (x + 1) ^ 2) j + 1) % p ^ 2 ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA231830_conjecture_R2.H2 := by
  intro critical tail p hp hp4 i j hij
  dsimp only
  intro hit seed hseed
  exact tail p hp hp4 (critical p hp hp4 i hit) i j hij hit seed hseed

end OMA.R_OeisA231830_conjecture_R2_H2_R1
