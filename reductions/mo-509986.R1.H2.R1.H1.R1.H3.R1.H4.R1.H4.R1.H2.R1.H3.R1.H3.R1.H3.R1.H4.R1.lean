import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Finite kernel exclusion on `(2 ^ 28, 2 ^ 28 + 3 * 2 ^ 25]` for
`mo-509986.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1.H3.R1.H4`.

1. `H1` (finite, kernel-checkable): no prime `268435456 < q <= 301989888` with `q % 8` in
   `{1, 7}` satisfies `q ^ 2 ∣ 2 ^ (q - 1) - 1`.
2. `H2` (finite, kernel-checkable): the same on `301989888 < q <= 335544320`.
3. `H3` (finite, kernel-checkable): the same on `335544320 < q <= 369098752`.
4. `H4` (open core): the parent sparsity bound, restricted to `q > 369098752`.

Every member of the parent set is a Wieferich prime (`wieferich_of_sq_dvd_cyclotomic`) with
`q % 8` in `{1, 7}`, so `H1`, `H2` and `H3` remove the range `(268435456, 369098752]`.
-/

namespace OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-- Finite Wieferich exclusion on `(268435456, 301989888]` for `q % 8` in `{1, 7}`. -/
def H1 : Prop :=
  ∀ q : ℕ, 268435456 < q → q ≤ 301989888 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(301989888, 335544320]` for `q % 8` in `{1, 7}`. -/
def H2 : Prop :=
  ∀ q : ℕ, 301989888 < q → q ≤ 335544320 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Finite Wieferich exclusion on `(335544320, 369098752]` for `q % 8` in `{1, 7}`. -/
def H3 : Prop :=
  ∀ q : ℕ, 335544320 < q → q ≤ 369098752 → q.Prime → (q % 8 = 1 ∨ q % 8 = 7) →
    ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1)

/-- Open core: the parent sparsity bound for primes `q > 369098752`. -/
def H4 : Prop :=
  ∃ C₁ : ℕ, ∀ Y : ℕ,
    {q : ℕ | 369098752 < q ∧ q ≤ Y ∧ q.Prime ∧
      43 ≤ orderOf (2 : ZMod q) ∧ Odd (orderOf (2 : ZMod q)) ∧
      576 * (Nat.log 2 (Nat.log 2 Y) + 1) < (orderOf (2 : ZMod q)) ^ 2 ∧
      ((q % 8 = 1 ∧ 8 * orderOf (2 : ZMod q) ∣ q - 1) ∨
       (q % 8 = 7 ∧ (8 * orderOf (2 : ZMod q) ∣ q + 2 * orderOf (2 : ZMod q) - 1 ∨
                     8 * orderOf (2 : ZMod q) ∣ q - 2 * orderOf (2 : ZMod q) - 1))) ∧
      (((orderOf (2 : ZMod q)).Prime ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs =
          2 ^ orderOf (2 : ZMod q) - 1 ∧
        ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = orderOf (2 : ZMod q) ∧
          2 * orderOf (2 : ZMod q) ∣ r - 1 ∧
          q ^ 2 * r ∣ 2 ^ orderOf (2 : ZMod q) - 1) ∨
       (¬ (orderOf (2 : ZMod q)).Prime ∧
        49 ≤ orderOf (2 : ZMod q) ∧
        3 ≤ (orderOf (2 : ZMod q)).minFac ∧
        (orderOf (2 : ZMod q)).minFac ^ 2 ≤ orderOf (2 : ZMod q) ∧
        ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs *
          (2 ^ (orderOf (2 : ZMod q) / (orderOf (2 : ZMod q)).minFac) - 1) ∣
          2 ^ orderOf (2 : ZMod q) - 1)) ∧
      q ^ 2 ∣ ((Polynomial.cyclotomic (orderOf (2 : ZMod q)) ℤ).eval 2).natAbs}.ncard ≤
      C₁ * (Nat.log 2 (Nat.log 2 Y) + 1)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H4 := by
  rintro h1 h2 h3 ⟨C₁, hC₁⟩
  refine ⟨C₁, fun Y => le_trans (Set.ncard_le_ncard ?_ ((Set.finite_le_nat Y).subset ?_)) (hC₁ Y)⟩
  · rintro q ⟨hq, hqY, hqp, h43, hodd, hreg, hcongr, hbranch, hsq⟩
    have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := by
      rcases hcongr with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hw : q ^ 2 ∣ 2 ^ (q - 1) - 1 :=
      OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1.wieferich_of_sq_dvd_cyclotomic
        (by omega) hqp hsq
    have hgt : 369098752 < q := by
      by_contra hle
      by_cases hlo : q ≤ 301989888
      · exact h1 q hq hlo hqp hmod8 hw
      · by_cases hmid : q ≤ 335544320
        · exact h2 q (by omega) hmid hqp hmod8 hw
        · exact h3 q (by omega) (by omega) hqp hmod8 hw
    exact ⟨hgt, hqY, hqp, h43, hodd, hreg, hcongr, hbranch, hsq⟩
  · rintro q ⟨_, hqY, _⟩
    exact hqY

end OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
