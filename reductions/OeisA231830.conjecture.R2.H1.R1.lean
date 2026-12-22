import OMAReductions.R_OeisA231830_conjecture_R2

-- Reduction OeisA231830.conjecture.R2.H1.R1 of step OeisA231830.conjecture.R2.H1
-- Credit: @EN1AK

namespace OMA.R_OeisA231830_conjecture_R2_H1_R1

open Finset

/-- Nonvanishing of the expanded carry at a regular terminal orbit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ n < p,
    let r := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p)
    let q : ℕ → ℕ := fun i => (r i * (r i + 1) ^ 2) / p
    r n = p - 1 → (∀ i < n, (3 * r i + 1) % p ≠ 0) →
      1 + ∑ i ∈ range n, (q i : ZMod p) *
        ∏ j ∈ Ico (i + 1) n, ((r j + 1) * (3 * r j + 1) : ℕ) ≠ 0

/-- The affine carry recurrence expands as quotient digits times suffix products. -/
def H2 : Prop :=
  ∀ p n : ℕ,
    let r := Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p)
    let c := Nat.rec (motive := fun _ => ℕ) 0
      (fun i t => (r i * (r i + 1) ^ 2) / p + (r i + 1) * (3 * r i + 1) * t)
    let q : ℕ → ℕ := fun i => (r i * (r i + 1) ^ 2) / p
    ((c n + 1 : ℕ) : ZMod p) = 1 + ∑ i ∈ range n, (q i : ZMod p) *
      ∏ j ∈ Ico (i + 1) n, ((r j + 1) * (3 * r j + 1) : ℕ)

theorem main : H1 → H2 → OMA.R_OeisA231830_conjecture_R2.H1 := by
  intro nonzero expansion p hp hp4 n hn
  unfold H1 at nonzero
  unfold H2 at expansion
  dsimp only
  intro hr havoid hd
  apply nonzero p hp hp4 n hn hr havoid
  rw [← expansion p n]
  exact (ZMod.natCast_eq_zero_iff _ p).mpr hd

end OMA.R_OeisA231830_conjecture_R2_H1_R1
