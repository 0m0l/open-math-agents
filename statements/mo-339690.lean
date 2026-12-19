import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Problem mo-339690: 4-torsion in the dual class group of imaginary quadratic fields

References:
- MathOverflow 339690: 4-torsion in the dual class group of imaginary quadratic fields.
- L. Rédei and H. Reichardt, "Die Anzahl der durch 4 teilbaren Invarianten der
  Klassengruppe eines beliebigen quadratischen Zahlkörpers", J. Reine Angew. Math.
  170 (1934), 69-74.

We formalize from first principles the algebraic and number-theoretic characterization
of the 4-torsion subgroup $\widehat{C(-D)}[4]$ of the dual class group (identifying
$\mu_4 \cong \mathbb{Z}/4\mathbb{Z}$ and $\mu_2 \cong \mathbb{Z}/2\mathbb{Z} \hookrightarrow
\mathbb{Z}/4\mathbb{Z}$ via $1 \mapsto 2$):
1. General Dual 4-Torsion Lifting Theorem:
   - For any abelian group `G`, a quadratic character `ψ : G →+ ZMod 2` lifts to a
     quartic character `χ : G →+ ZMod 4` (`2χ = embed2 ∘ ψ`) only if `ψ` vanishes on
     the 2-torsion subgroup `G[2]`.
   - On every cyclic group `ZMod m` (`m ≥ 1`), vanishing on 2-torsion is both necessary
     and sufficient for lifting to `Dual4`; lifting is preserved by direct products; and
     `ZMod m` admits a surjective (order-4) character iff `4 ∣ m`.
2. General Rédei Matrix & Rédei–Reichardt D-Splitting Equivalence over `ZMod 2`:
   - For any `t × t` Rédei matrix `R` over `ZMod 2` (`R i i = ∑_{j ≠ i} R i j`),
     every row sums to `0` (so the all-ones vector lies in `ker R`), and a D-splitting
     indicator `v : Fin t → ZMod 2` satisfies the Rédei–Reichardt second-kind splitting
     criterion `IsRedeiSplitting R v` if and only if `R.mulVec v = 0`.
3. Concrete Imaginary Quadratic Discriminants (`-15, -20, -39, -56`):
   - Exact classification of all Gauss reduced positive-definite binary quadratic forms
     `IsReducedForm D a b c` (`h(-15) = 2`, `h(-20) = 2`, `h(-39) = 4`, `h(-56) = 4`),
     contrasting the Rédei second-kind splittings `-39 = (-3)·13` and `-56 = 8·(-7)`
     (4-rank 1) against the non-Rédei splittings `-15 = (-3)·5` and `-20 = (-4)·5`
     (4-rank 0).
4. Fourth-Power Residue Criterion:
   - For any prime `p` with `p % 4 = 1` and nonzero `a : ZMod p`, if `a` is a 4th power
     in `ZMod p`, then Euler's 4th-power residue symbol satisfies `a ^ ((p - 1) / 4) = 1`;
     explicit separation for `2` at `p = 17` (`2^4 = -1`, not a 4th power) vs `p = 73`
     (`2^18 = 1`, `18^4 = 2`).
-/

namespace OMA.S_mo_339690

/-- Canonical inclusion `μ_2 ↪ μ_4` written additively as `ZMod 2 →+ ZMod 4` (`1 ↦ 2`). -/
def embed2 : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> decide

/-- A quartic character `χ : G →+ ZMod 4` lifts a quadratic character `ψ : G →+ ZMod 2`
when `χ^2 = ψ` (additively, `χ g + χ g = embed2 (ψ g)` for all `g : G`). -/
def IsDual4Lift {G : Type} [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4) : Prop :=
  ∀ g : G, χ g + χ g = embed2 (ψ g)

/-- A quadratic character `ψ : G →+ ZMod 2` vanishes on the 2-torsion subgroup `G[2]`. -/
def VanishesOnTwoTorsion {G : Type} [AddCommGroup G] (ψ : G →+ ZMod 2) : Prop :=
  ∀ g : G, g + g = 0 → ψ g = 0

/-- The Rédei matrix diagonal condition over `ZMod 2`: each diagonal entry equals the sum
of the off-diagonal entries in its row. -/
def IsRedeiMatrix {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2)) : Prop :=
  ∀ i : Fin t, R i i = ∑ j ∈ Finset.univ.erase i, R i j

/-- Rédei–Reichardt second-kind D-splitting condition for an indicator vector
`v : Fin t → ZMod 2`: for every `i` with `v i = 0`, the sum of `R i j` over `v j = 1`
vanishes, and symmetrically for every `i` with `v i = 1`, the sum over `v j = 0` vanishes. -/
def IsRedeiSplitting {t : ℕ} (R : Matrix (Fin t) (Fin t) (ZMod 2)) (v : Fin t → ZMod 2) : Prop :=
  (∀ i : Fin t, v i = 0 → ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j = 0) ∧
  (∀ i : Fin t, v i = 1 → ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j = 0)

/-- Gauss reduced positive-definite binary quadratic form `a x^2 + b x y + c y^2` of
discriminant `-D` (`b^2 - 4ac = -D`, `0 < a ≤ c`, `-a < b ≤ a`, and `a = c → 0 ≤ b`). -/
def IsReducedForm (D a b c : ℤ) : Prop :=
  b ^ 2 - 4 * a * c = -D ∧ 0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b)

/-- Main theorem for `mo-339690`:
1. Dual 4-torsion exact lifting criterion (`IsDual4Lift ↔ VanishesOnTwoTorsion` on cyclic
   groups and direct products, plus `4 ∣ m` characterization of order-4 characters).
2. General Rédei matrix kernel equivalence (`IsRedeiSplitting R v ↔ R.mulVec v = 0`).
3. Exact Gauss reduced-form classification and Rédei splitting separation for
   `-D ∈ {-15, -20, -39, -56}`.
4. General Euler 4th-power residue criterion and explicit `p = 17` vs `p = 73` separation. -/
theorem main :
    -- (1) General dual 4-torsion lifting theorem
    ((∀ (G : Type) [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4),
        IsDual4Lift ψ χ → VanishesOnTwoTorsion ψ) ∧
     (∀ (m : ℕ), 1 ≤ m → ∀ ψ : ZMod m →+ ZMod 2,
        (∃ χ : ZMod m →+ ZMod 4, IsDual4Lift ψ χ) ↔ VanishesOnTwoTorsion ψ) ∧
     (∀ (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (ψ : G₁ × G₂ →+ ZMod 2),
        (∃ χ : G₁ × G₂ →+ ZMod 4, IsDual4Lift ψ χ) ↔
          (∃ χ₁ : G₁ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inl G₁ G₂)) χ₁) ∧
          (∃ χ₂ : G₂ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inr G₁ G₂)) χ₂)) ∧
     (∀ m : ℕ, 1 ≤ m →
        ((∃ χ : ZMod m →+ ZMod 4, Function.Surjective χ) ↔ 4 ∣ m))) ∧
    -- (2) General Rédei matrix kernel & second-kind splitting equivalence
    (∀ (t : ℕ) (R : Matrix (Fin t) (Fin t) (ZMod 2)),
      IsRedeiMatrix R →
      (∀ i : Fin t, ∑ j : Fin t, R i j = 0) ∧
      Matrix.mulVec R (fun _ => (1 : ZMod 2)) = 0 ∧
      (∀ v : Fin t → ZMod 2, IsRedeiSplitting R v ↔ Matrix.mulVec R v = 0)) ∧
    -- (3) Exact reduced binary quadratic forms & Rédei splitting separation (-15, -20, -39, -56)
    ((∀ a b c : ℤ, IsReducedForm 15 a b c ↔ (a, b, c) = (1, 1, 4) ∨ (a, b, c) = (2, 1, 2)) ∧
     (¬ ∃ x : ZMod 5, x ^ 2 = (-3 : ZMod 5)) ∧ (¬ ∃ x : ZMod 3, x ^ 2 = (5 : ZMod 3)) ∧
     (∀ a b c : ℤ, IsReducedForm 20 a b c ↔ (a, b, c) = (1, 0, 5) ∨ (a, b, c) = (2, 2, 3)) ∧
     (5 % 8 ≠ 1) ∧
     (∀ a b c : ℤ, IsReducedForm 39 a b c ↔
        (a, b, c) = (1, 1, 10) ∨ (a, b, c) = (2, -1, 5) ∨
        (a, b, c) = (2, 1, 5) ∨ (a, b, c) = (3, 3, 4)) ∧
     (∃ x : ZMod 13, x ^ 2 = (-3 : ZMod 13)) ∧ (∃ x : ZMod 3, x ^ 2 = (13 : ZMod 3)) ∧
     (∀ a b c : ℤ, IsReducedForm 56 a b c ↔
        (a, b, c) = (1, 0, 14) ∨ (a, b, c) = (2, 0, 7) ∨
        (a, b, c) = (3, -2, 5) ∨ (a, b, c) = (3, 2, 5)) ∧
     (∃ x : ZMod 7, x ^ 2 = (8 : ZMod 7)) ∧ ((-7 : ℤ) % 8 = 1)) ∧
    -- (4) General Euler 4th-power residue criterion and p = 17 vs p = 73 separation
    ((∀ (p : ℕ) [Fact (Nat.Prime p)], p % 4 = 1 →
        ∀ a : ZMod p, a ≠ 0 → (∃ x : ZMod p, x ^ 4 = a) → a ^ ((p - 1) / 4) = 1) ∧
     ((2 : ZMod 17) ^ 4 = (-1 : ZMod 17) ∧ ¬ ∃ x : ZMod 17, x ^ 4 = (2 : ZMod 17)) ∧
     ((2 : ZMod 73) ^ 18 = (1 : ZMod 73) ∧ ∃ x : ZMod 73, x ^ 4 = (2 : ZMod 73))) := by
  sorry

end OMA.S_mo_339690
