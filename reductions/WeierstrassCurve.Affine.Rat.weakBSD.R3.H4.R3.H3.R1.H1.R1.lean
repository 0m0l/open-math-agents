import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1
-- Credit: @Genovia35

/-!
# Splitting the geometric descent datum into its three classical parts

The target bundles three statements about an elliptic curve `E` over `ℚ`:

* `H1`: the Mordell-Weil theorem, `E(ℚ)` is finitely generated. This is the statement of the
  step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H1`, which already has a proof on main.
* `H2`: a curve with a rational point of order two has an integral model
  `y² = x³ + a x² + b x` with `b ≠ 0` and `a² - 4b ≠ 0`. This is elementary: move the point to
  the origin, complete the square in `y`, and clear denominators by scaling.
* `H3`: for every such model the two-isogeny `φ` to `y² = x³ - 2a x² + (a² - 4b) x` and its
  dual `ψ` exist on rational points, with `ψ ∘ φ = [2]`, kernels of order two, and the indices
  of their images bounded by the number of soluble quartic labels (Silverman-Tate, Chapter III).
  This is the only part that still needs the isogeny and the descent map.

The target is the conjunction of the first with the composition of the other two, so the three
parts can be proved independently.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1

/-- Mordell-Weil over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- A rational point of order two gives an integral model `y² = x³ + a x² + b x`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ x : E.Point, x ≠ 0 ∧ (2:ℕ) • x = 0) → ∃ a b : ℤ,
      b ≠ 0 ∧ a^2-4*b ≠ 0 ∧
      ∃ v : WeierstrassCurve.VariableChange ℚ, v • E = (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve ℚ)

/-- Descent by two-isogeny on a model `y² = x³ + a x² + b x`. -/
def H3 : Prop :=
  let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p:ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w^2 = d*u^4 + (a:ℚ)*u^2*v^2 + ((b:ℚ)/d)*v^4}
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a b : ℤ),
    b ≠ 0 → a^2-4*b ≠ 0 →
    (∃ v : WeierstrassCurve.VariableChange ℚ, v • E = (⟨0,(a:ℚ),0,(b:ℚ),0⟩ : WeierstrassCurve ℚ)) →
    let t : ℤ := a^2-4*b
    let E' : WeierstrassCurve.Affine ℚ := ⟨0,(-2*(a:ℚ)),0,(t:ℚ),0⟩
    ∃ (φ : E.Point →+ E'.Point) (ψ : E'.Point →+ E.Point),
      ψ.comp φ = nsmulAddMonoidHom 2 ∧ Nat.card φ.ker = 2 ∧ Nat.card ψ.ker = 2 ∧
      φ.range.index ≤ C (-2*a) t ∧ ψ.range.index ≤ C a b

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1.H1 := by
  intro mordellWeil model descent
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1.H1
  intro C E instE
  refine ⟨mordellWeil E, fun torsion => ?_⟩
  obtain ⟨a, b, hb, ht, hv⟩ := model E torsion
  exact ⟨a, b, hb, ht, hv, descent E a b hb ht hv⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1
