import Mathlib

/-!
# Fine Selmer Groups, Pontryagin Duality, Iwasawa `μ`-Invariants, and `ℚ(E[p])` Degree Bounds

Source: https://mathoverflow.net/q/410708 (question body defining the fine
Selmer group `R_{p^∞}(E/ℚ_cyc) ⊆ H^1(ℚ_S/ℚ_cyc, E[p^∞])` as classes trivial at
all primes in `S`, recalling Coates-Sujatha Theorem 3.4 relating `μ(R_{p^∞}) = 0`
to the classical Iwasawa `μ = 0` conjecture for `F_cyc/F` where `F = ℚ(E[p])`).

This statement formalizes four exact algebraic pillars directly from the
question:

1. Fine Selmer inclusion and exact localization sequence:
   given a Selmer subgroup `Sel ≤ H` and local restriction homomorphisms
   `loc v : H →+ L v` for `v ∈ S`, the fine Selmer subgroup
   `R := {x ∈ Sel | ∀ v ∈ S, loc v x = 0}` satisfies `R ≤ Sel`, is an
   `AddSubgroup H`, and the induced map `Sel →+ ∀ v ∈ S, L v` has kernel
   matching `R` (so `Sel / R` embeds into `∏_{v ∈ S} L v`).
2. Quotient preservation of `p^m`-torsion and finiteness: if `f : M →+ N` is
   surjective and `p^m` annihilates `M`, then `p^m` annihilates `N` (and if
   `M` is finite then `N` is finite), modeling monotonicity of `μ = 0` under
   Pontryagin-dual surjections `Sel^∨ ↠ R^∨`.
3. Cokernel factorization of dual maps: any `f : N →+ D` vanishing on
   `i.range` descends uniquely to `(N ⧸ i.range) →+ D`.
4. Exact Galois degree bound for `F = ℚ(E[p])`: every subgroup
   `G ≤ Matrix.GeneralLinearGroup (Fin 2) (ZMod p)` (for prime `p`) satisfies
   `Fintype.card G ∣ p * (p - 1)^2 * (p + 1)` and
   `Fintype.card G ≤ p * (p - 1)^2 * (p + 1)`.

What is not formalized: Coates-Sujatha Theorem 3.4, Galois cohomology of
`ℚ_S/ℚ_cyc`, or the Iwasawa `μ = 0` conjecture itself.

Credit: @yhay81
-/

namespace OMA.S_mo_410708

theorem main :
    (∀ (H S : Type) [AddCommGroup H] (L : S → Type) [∀ v : S, AddCommGroup (L v)]
        (Sel : AddSubgroup H) (loc : ∀ v : S, H →+ L v),
      let fine : AddSubgroup H := Sel ⊓ ⨅ v : S, (loc v).ker
      fine ≤ Sel ∧
      (∀ x : H, x ∈ fine ↔ x ∈ Sel ∧ ∀ v : S, loc v x = 0) ∧
      ∃ φ : Sel →+ (∀ v : S, L v), ∀ x : Sel, x ∈ φ.ker ↔ (x : H) ∈ fine) ∧
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (p m : ℕ),
      Function.Surjective f →
      (∀ x : M, p ^ m • x = 0) →
      (∀ y : N, p ^ m • y = 0) ∧ (Finite M → Finite N)) ∧
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (D : Type) [AddCommGroup D]
        (i : M →+ N) (f : N →+ D),
      (∀ x : M, f (i x) = 0) →
      ∃ g : (N ⧸ i.range) →+ D, ∀ y : N, g (QuotientAddGroup.mk' i.range y) = f y) ∧
    (∀ (p : ℕ), Nat.Prime p →
      ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
        Nat.card G ∣ p * (p - 1) ^ 2 * (p + 1) ∧
        Nat.card G ≤ p * (p - 1) ^ 2 * (p + 1)) := by
  sorry

end OMA.S_mo_410708
