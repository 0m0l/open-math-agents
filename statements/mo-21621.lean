import Mathlib

/-!
# Obstructions for reduced embedded deformation of Artinian rings

Source: https://mathoverflow.net/questions/21621 (example in question body and comment on the question).
Credit: @yhay81

The question defines a reduced embedded deformation of an Artinian local `k`-algebra `A` as a
presentation `A ≅ S / (f₁, ..., fₙ)` with `S` a reduced local ring and `(f₁, ..., fₙ)` a
regular sequence in `S`, and gives the example:
`A = k[x] / (x²)`, `S = k[[x, y]] / (xy)`, `f₁ = x - y`.
A comment on the question adds that setting `t = x - y` also illustrates a smoothing:
`S` is flat over `k[[t]]`, `S / (t) ≅ A`, and `S / (t - α) ≅ k²` for nonzero `α ∈ k`.
(Strictly speaking, in the formal power series ring `k[[x, y]] / (xy)` the element `t - α` is a
unit for `α ≠ 0`, so the fiber `k × k` holds for the polynomial model `S_poly = k[x, y] / (xy)`
and nonzero `α ∈ k`, which is also stated faithfully here.)

This file states over any field `k`:
1. `S = MvPowerSeries (Fin 2) k ⧸ Ideal.span {X 0 * X 1}` is a reduced local ring.
2. The image `t` of `X 0 - X 1` in `S` is a non-zero-divisor and a non-unit (so `(t)` is a
   regular sequence of length 1 in `S`).
3. `S ⧸ Ideal.span {t} ≃ₐ[k] Polynomial k ⧸ Ideal.span {Polynomial.X ^ 2}`.
4. `S ≃ₐ[k] {(p, q) ∈ k[[T]] × k[[T]] : constantCoeff p = constantCoeff q}` mapping
   `t ↦ (T, -T)`, and this ring is flat over `k[[T]]` via `f(T) ↦ (f(T), f(-T))`.
5. For the polynomial smoothing `S_poly = MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1}`:
   `S_poly` is flat over `Polynomial k` (via `T ↦ x - y`), `S_poly ⧸ (x - y) ≃ₐ[k] k[x] / (x²)`,
   and for every `α ∈ k` with `α ≠ 0`, `S_poly ⧸ (x - y - α) ≃ₐ[k] k × k`.

Not stated here: the open-ended question asking how close reduced embedded deformation is to
smoothability and what obstructions exist in general.
-/

namespace OMA.S_mo_21621

/-- The formal nodal curve ring `S = k[[x, y]] / (xy)`. -/
abbrev NodalPowerSeries (k : Type*) [Field k] : Type _ :=
  MvPowerSeries (Fin 2) k ⧸ Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k)}

/-- The affine nodal curve ring `S_poly = k[x, y] / (xy)`. -/
abbrev NodalPoly (k : Type*) [Field k] : Type _ :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}

/-- The dual numbers `A = k[x] / (x²)`. -/
abbrev DualNum (k : Type*) [Field k] : Type _ :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X ^ 2 : Polynomial k)}

/-- The image of `t = x - y` in `NodalPowerSeries k`. -/
noncomputable def tPS (k : Type*) [Field k] : NodalPowerSeries k :=
  Ideal.Quotient.mk _ (MvPowerSeries.X 0 - MvPowerSeries.X 1)

/-- The image of `t = x - y` in `NodalPoly k`. -/
noncomputable def tPoly (k : Type*) [Field k] : NodalPoly k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0 - MvPolynomial.X 1)

/-- The subring `{(p, q) ∈ k[[T]] × k[[T]] : constantCoeff p = constantCoeff q}`. -/
noncomputable def nodeSubalgebra (k : Type*) [Field k] :
    Subalgebra k (PowerSeries k × PowerSeries k) where
  carrier := { pair | PowerSeries.constantCoeff pair.1 = PowerSeries.constantCoeff pair.2 }
  mul_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff (a.1 * b.1) = PowerSeries.constantCoeff (a.2 * b.2)
    change PowerSeries.constantCoeff a.1 = PowerSeries.constantCoeff a.2 at ha
    change PowerSeries.constantCoeff b.1 = PowerSeries.constantCoeff b.2 at hb
    rw [map_mul, map_mul, ha, hb]
  one_mem' := by change PowerSeries.constantCoeff (1 : PowerSeries k) = PowerSeries.constantCoeff 1; rfl
  add_mem' {a b} ha hb := by
    change PowerSeries.constantCoeff (a.1 + b.1) = PowerSeries.constantCoeff (a.2 + b.2)
    change PowerSeries.constantCoeff a.1 = PowerSeries.constantCoeff a.2 at ha
    change PowerSeries.constantCoeff b.1 = PowerSeries.constantCoeff b.2 at hb
    rw [map_add, map_add, ha, hb]
  zero_mem' := by change PowerSeries.constantCoeff (0 : PowerSeries k) = PowerSeries.constantCoeff 0; rfl
  algebraMap_mem' c := by
    change PowerSeries.constantCoeff (algebraMap k (PowerSeries k) c) =
      PowerSeries.constantCoeff (algebraMap k (PowerSeries k) c)
    rfl

/-- The `k`-algebra map `k[[T]] → nodeSubalgebra k` sending `f(T) ↦ (f(T), f(-T))`. -/
noncomputable def paramPS (k : Type*) [Field k] : PowerSeries k →ₐ[k] nodeSubalgebra k where
  toFun f := ⟨(f, PowerSeries.rescale (-1) f), by
    change PowerSeries.constantCoeff f = PowerSeries.constantCoeff (PowerSeries.rescale (-1) f)
    rw [PowerSeries.coeff_zero_eq_constantCoeff.symm,
      PowerSeries.coeff_rescale]
    simp⟩
  map_one' := Subtype.ext (Prod.ext rfl (map_one _))
  map_mul' f g := Subtype.ext (Prod.ext rfl (map_mul _ _ _))
  map_zero' := Subtype.ext (Prod.ext rfl (map_zero _))
  map_add' f g := Subtype.ext (Prod.ext rfl (map_add _ _ _))
  commutes' c := Subtype.ext (Prod.ext rfl (by
    change PowerSeries.rescale (-1) (PowerSeries.C c) = PowerSeries.C c
    ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]))

/-- The `k`-algebra map `k[T] → NodalPoly k` sending `T ↦ x - y`. -/
noncomputable def paramPoly (k : Type*) [Field k] : Polynomial k →ₐ[k] NodalPoly k :=
  Polynomial.aeval (tPoly k)

theorem main :
    ∀ {k : Type*} [Field k],
      IsReduced (NodalPowerSeries k) ∧
      IsLocalRing (NodalPowerSeries k) ∧
      tPS k ∈ nonZeroDivisors (NodalPowerSeries k) ∧
      ¬ IsUnit (tPS k) ∧
      Nonempty ((NodalPowerSeries k ⧸ Ideal.span {tPS k}) ≃ₐ[k] DualNum k) ∧
      (∃ e : NodalPowerSeries k ≃ₐ[k] nodeSubalgebra k,
        e (tPS k) = ⟨(PowerSeries.X, -PowerSeries.X), by
          change PowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) =
            PowerSeries.constantCoeff (-PowerSeries.X)
          rw [map_neg, PowerSeries.constantCoeff_X, neg_zero]⟩ ∧
        @Module.Flat (PowerSeries k) (nodeSubalgebra k) _ _ (paramPS k).toRingHom.toModule) ∧
      @Module.Flat (Polynomial k) (NodalPoly k) _ _ (paramPoly k).toRingHom.toModule ∧
      Nonempty ((NodalPoly k ⧸ Ideal.span {tPoly k}) ≃ₐ[k] DualNum k) ∧
      ∀ α : k, α ≠ 0 →
        Nonempty ((NodalPoly k ⧸ Ideal.span {tPoly k - algebraMap k (NodalPoly k) α}) ≃ₐ[k] (k × k)) := by
  sorry

end OMA.S_mo_21621
