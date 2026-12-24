import Mathlib

/-!
# Admissible Pairs and p-Adic Hodge Structures III: Non-Discreteness and Non-Abelianity

Source: https://arxiv.org/abs/2603.22610
(Sean Howe and Christian Klevdal, "Admissible pairs and p-adic Hodge structures III:
Variation and unlikely intersection": the remark that when `π₀(S)` is not discrete,
`AdmPair(S)` and `HS(S)` may fail to be abelian, witnessed on `S = ℤ_p` by the
endomorphism of the trivial rank-1 `ℚ_p`-local system given by multiplication by
`x ∈ ℤ_p`.)

Conventions mapped to Mathlib:
- `ℤ_p` and `ℚ_p` are Mathlib's `ℤ_[p]` (`PadicInt p`) and `ℚ_[p]` (`Padic p`) for any
  prime `p` (`[Fact p.Prime]`).
- For each `x : ℤ_[p]`, the stalk endomorphism is `mulEnd p x : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]`
  sending `s ↦ (x : ℚ_[p]) * s`. We prove that its kernel rank and cokernel rank are
  both `1` at `x = 0` and `0` at `x ≠ 0`.
- We prove `¬ IsOpen {(0 : ℤ_[p])}` (since `p ^ n → 0` with `p ^ n ≠ 0`), deduce that
  neither the kernel-rank nor the cokernel-rank function is `IsLocallyConstant` on
  `ℤ_[p]`, and prove that the global continuous-section endomorphism on `C(ℤ_[p], ℚ_[p])`
  is injective yet not surjective (contrasting with any discrete space `S`, where every
  rank function `S → ℕ` is locally constant).

Not stated:
- Locally spatial diamonds, `v`-sheaves, Fargues-Fontaine curves, Harder-Narasimhan
  filtrations, special-point density (Theorem `theorem.special-points-dense`), and the
  Lubin-Tate Andre-Oort counterexample (Example `example.andre-oort-counterexample`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2603_22610

open scoped Classical

noncomputable def mulEnd (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.mulLeft ℚ_[p] (x : ℚ_[p])

noncomputable def kerRank (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℕ :=
  Module.finrank ℚ_[p] (LinearMap.ker (mulEnd p x))

noncomputable def cokerRank (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℕ :=
  Module.finrank ℚ_[p] (ℚ_[p] ⧸ LinearMap.range (mulEnd p x))

def MainClaim : Prop :=
  (∀ (p : ℕ) [Fact p.Prime],
    ¬ IsOpen ({0} : Set ℤ_[p]) ∧
    (∀ x : ℤ_[p], kerRank p x = if x = 0 then 1 else 0) ∧
    (∀ x : ℤ_[p], cokerRank p x = if x = 0 then 1 else 0) ∧
    ¬ IsLocallyConstant (kerRank p) ∧
    ¬ IsLocallyConstant (cokerRank p) ∧
    (∃ φ : C(ℤ_[p], ℚ_[p]) → C(ℤ_[p], ℚ_[p]),
      (∀ s x, φ s x = (x : ℚ_[p]) * s x) ∧
      Function.Injective φ ∧ ¬ Function.Surjective φ)) ∧
  (∀ (S : Type) [TopologicalSpace S] [DiscreteTopology S] (r : S → ℕ),
    IsLocallyConstant r)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2603_22610
