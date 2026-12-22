import OMAReductions.R_oeis_a308617_R1

-- Reduction oeis-a308617.R1.H1.R1 of step oeis-a308617.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a308617_R1_H1_R1

open Nat Finset OMA.S_oeis_a308617

/-- There are no three distinct exponent-one hits around the seed. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x y z : ℕ,
      x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      z ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      x ≠ y → x ≠ z → y ≠ z →
      ¬ (x.factorization p = 1 ∧ y.factorization p = 1 ∧ z.factorization p = 1)

/-- Every triple of distinct hits is purely linear at p; equivalently, there is
no triple in which at least one hit has p-adic exponent two or more. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x y z : ℕ,
      x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      z ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      x ≠ y → x ≠ z → y ≠ z →
      x.factorization p = 1 ∧ y.factorization p = 1 ∧ z.factorization p = 1

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1.H1 := by
  intro linear pure p pp large i hi exponent label
  by_contra! three
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.mp three
  exact linear p pp large i hi exponent label x y z hx hy hz xy xz yz
    (pure p pp large i hi exponent label x y z hx hy hz xy xz yz)

end OMA.R_oeis_a308617_R1_H1_R1
