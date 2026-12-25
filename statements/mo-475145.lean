import Mathlib

/-!
# Split Exact Sequence for `KR_G(S^V)`, Real Structure Equivalence `V ≃ V^J ⊗ ℂ`, and Counterexample to Comment `[1]`

Source: https://mathoverflow.net/questions/475145

This file formalizes the core algebraic results and the counterexample remark from the answers
and comments on MathOverflow 475145 (*Equivariant KR-theory of representation sphere*):
1. **Split reduced-cohomology sequence for the one-point compactification (answers 1 & 2):**
   Given any retraction pair of additive group homomorphisms `ι : E →+ Q` and `s : Q →+ E` with
   `ι.comp s = AddMonoidHom.id Q` (modeling the basepoint inclusion `{∞} ↪ S^V` and the collapse
   map `S^V → {∞}`), prove `ι` is surjective and construct an explicit additive isomorphism
   `E ≃+ (ι.ker) × Q` (hence `KR_G(S^V) ≅ KR_G(V) ⊕ KR_G(pt)`). Moreover, if `KR_G(V) ≅ RR`,
   then `E ≃+ RR × RR`.
2. **Real `G`-representations at a point (`V ≃ₗ[ℝ] V^J × V^J`, hence `V^J ⊗_ℝ ℂ ≅ V`):**
   For any group `G` and any finite-dimensional complex `G`-representation `V` equipped with a
   `G`-equivariant conjugate-linear involution `J : V →+ V` (`J (z • v) = conj z • J v`,
   `J (J v) = v`, `J (g • v) = g • J v`), define the fixed-point real `G`-subrepresentation
   `V_ℝ = { v ∈ V | J v = v }` and prove the explicit `ℝ`-linear `G`-equivariant isomorphism
   `V ≃ₗ[ℝ] V_ℝ × V_ℝ` given by `v ↦ ((v + Jv)/2, (-i)(v - Jv)/2)` with inverse
   `(x, y) ↦ x + i • y` (so `V ≅ V_ℝ ⊗_ℝ ℂ`, matching `RR(G) ≅ RO(G)` for trivial involution on `G`).
3. **Why the homotopy-invariance deduction in comment `[1]` fails (and `KO` periodicity):**
   - For any bounded nonzero reduced graded homology `H : ℕ → Type u` (e.g., `H̃_0(S^0) = ℤ` and
     `H̃_m(S^0) = 0` for `m > 0`), the product-invariance property `H_prod m = H m` holds
     trivially, while the smash/suspension shift `H_smash m = if n ≤ m then H (m - n) else 0`
     fails to be isomorphic to `H m` at `m = 0` and `m = n` whenever `n ≥ 1`.
   - For the 8-periodic coefficient groups `koCoeff : ZMod 8 → Type` (`ℤ, ZMod 2, ZMod 2, PUnit, ℤ, PUnit, PUnit, PUnit`),
     prove `koCoeff 0 ≃+ koCoeff 4` (as abelian groups, both `ℤ`, matching the `dim = 4` vs
     `dim = 8` question — noting the ring/module structure differs by `KSp` vs `KO`), while
     `¬ Nonempty (koCoeff 0 ≃+ koCoeff n)` for all `n ∈ {1, 2, 3, 5, 6, 7}` (so `KO^{-n}(pt)`
     is NOT constant in `n`, unlike complex `K`-theory in even degrees).

Conventions:
- Uses `AddMonoidHom`, `AddEquiv`, `LinearEquiv`, `Complex`, `ZMod 8`, and `Submodule` from Mathlib.

What is not stated:
- Equivariant topological `KR`-theory spectra, Atiyah's `Real` Bott periodicity theorem for
  `Real` `G`-modules, Clifford-module classifications, and `RO(G)`-graded homotopy are not
  formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_475145

universe u

/-- Reduced homology of `S^0`: `ℤ` in degree `0` and `PUnit` in positive degrees. -/
def redHomS0 : ℕ → Type
  | 0 => ℤ
  | _ + 1 => PUnit

/-- Suspended reduced homology `H̃_m(S^0 ∧ S^n) = H̃_{m - n}(S^0)` (vanishing for `m < n`). -/
def redHomSphere (n m : ℕ) : Type :=
  if m < n then PUnit else redHomS0 (m - n)

/-- Coefficient groups `KO^{-n}(pt)` for `n : Fin 8`. -/
def koCoeff : Fin 8 → Type
  | 0 => ℤ
  | 1 => ZMod 2
  | 2 => ZMod 2
  | 3 => PUnit
  | 4 => ℤ
  | 5 => PUnit
  | 6 => PUnit
  | 7 => PUnit

/-- Fixed-point real `G`-subrepresentation `V^J = { v ∈ V | J v = v }`. -/
def realSubmod {V : Type u} [AddCommGroup V] [Module ℂ V] (J : V →+ V)
    (hconj : ∀ (z : ℂ) (v : V), J (z • v) = (starRingEnd ℂ z) • J v) : Submodule ℝ V where
  carrier := { v | J v = v }
  add_mem' := fun {a b} ha hb => by change J (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero J
  smul_mem' := fun r {a} ha => by
    change J ((r : ℂ) • a) = (r : ℂ) • a
    rw [hconj, Complex.conj_ofReal, ha]

/-- Split exact sequence for reduced cohomology of `S^V`, `ℝ`-linear `G`-equivariant splitting
of a Real representation into `V^J ⊕ i V^J`, counterexample to deducing `H_m(X ∧ S^n) ≅ H_m(X)`
from `H_m(X × ℝ^n) ≅ H_m(X)`, and `KO^{-n}(pt)` non-constancy across `n : Fin 8`. -/
theorem main : (∀ (E Q RR : Type u) [AddCommGroup E] [AddCommGroup Q] [AddCommGroup RR] (ι : E →+ Q) (s : Q →+ E), ι.comp s = AddMonoidHom.id Q → Function.Surjective ι ∧ Nonempty (E ≃+ (ι.ker) × Q) ∧ (Nonempty (ι.ker ≃+ RR) → Nonempty (Q ≃+ RR) → Nonempty (E ≃+ RR × RR))) ∧ (∀ (G V : Type u) [Group G] [AddCommGroup V] [Module ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] (J : V →+ V) (hconj : ∀ (z : ℂ) (v : V), J (z • v) = (starRingEnd ℂ z) • J v), (∀ v : V, J (J v) = v) → (∀ (g : G) (v : V), J (g • v) = g • J v) → ∃ e : V ≃ₗ[ℝ] realSubmod J hconj × realSubmod J hconj, (∀ x y : realSubmod J hconj, e.symm (x, y) = x.1 + Complex.I • y.1) ∧ (∀ (g : G) (v : V), (e (g • v)).1.1 = g • (e v).1.1 ∧ (e (g • v)).2.1 = g • (e v).2.1)) ∧ (∀ n : ℕ, 1 ≤ n → ¬ Nonempty (redHomSphere n 0 ≃ redHomS0 0) ∧ ¬ Nonempty (redHomSphere n n ≃ redHomS0 n)) ∧ (∀ n : Fin 8, n ≠ 0 → n ≠ 4 → ¬ Nonempty (koCoeff 0 ≃ koCoeff n)) ∧ Nonempty (koCoeff 0 ≃ koCoeff 4) := by sorry

end OMA.S_mo_475145
