import Mathlib

/-!
# Non-uniqueness of compactifications of ℂ²: ℙ²(ℂ) vs Bl_p(ℙ²(ℂ))

Source: https://mathoverflow.net/questions/463100 (comment on the question, score 4).

Formalizes the concrete example behind the top comment:
> "Any smooth affine complex algebraic variety `X` admits a smooth compactification (by
> resolution of singularities), and this compactification is never unique if `dim(X) ≥ 2`,
> because you can always blow up a point in the boundary."

For the smooth affine complex surface `ℂ²` and the boundary point `p = [1 : 0 : 0] ∈ ℙ²(ℂ)`:
1. `ℙ²(ℂ)` (as `Projectivization ℂ (Fin 3 → ℂ)` with its quotient topology from `ℂ³ \ {0}`)
   is compact, and `ι₁ : ℂ² ↪ ℙ²(ℂ)`, `(x, y) ↦ [x : y : 1]`, is continuous, injective, and has
   dense image.
2. The blow-up `Bl_p(ℙ²(ℂ)) = {([x : y : z], [u : v]) ∈ ℙ²(ℂ) × ℙ¹(ℂ) | y * u = z * v}` is a
   closed (hence compact) subset of `ℙ²(ℂ) × ℙ¹(ℂ)`, and
   `ι₂ : ℂ² ↪ Bl_p(ℙ²(ℂ))`, `(x, y) ↦ ([x : y : 1], [1 : y])`, is continuous, injective, and has
   dense image in `Bl_p(ℙ²(ℂ))`.
3. The blow-down `π₁ : Bl_p(ℙ²(ℂ)) → ℙ²(ℂ)` and ruling `π₂ : Bl_p(ℙ²(ℂ)) → ℙ¹(ℂ)` are
   continuous surjections; `π₁` is injective outside `π₁⁻¹(p)` while `π₁⁻¹(p) = {p} × ℙ¹(ℂ)`.
4. `Bl_p(ℙ²(ℂ))` contains two disjoint embedded copies of `ℙ¹(ℂ)` (the fibers of `π₂` over
   `[1 : 0]` and `[0 : 1]`), whereas in `ℙ²(ℂ)` any two projective lines `{[v] | α(v) = 0}` and
   `{[v] | β(v) = 0}` (for nonzero `ℂ`-linear functionals `α, β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ`) have a
   nonempty intersection.

Notes on conventions:
- `ℙ²(ℂ)` and `ℙ¹(ℂ)` are Mathlib's `Projectivization ℂ (Fin 3 → ℂ)` and
  `Projectivization ℂ (Fin 2 → ℂ)` equipped with the quotient topology induced from
  `{v : Fin n → ℂ // v ≠ 0}`.
- The blow-up equation `q.rep 1 * r.rep 0 = q.rep 2 * r.rep 1` is proven independent of the
  choice of homogeneous representatives.
- This formalizes the concrete `ℙ²` vs `Bl_p(ℙ²)` non-uniqueness of compactifications of `ℂ²`
  from comment `[4]` on `mo-463100`; it does not formalize Hironaka's resolution of
  singularities or real-oriented blow-ups into manifolds with corners.

Credit: @yhay81
-/

namespace OMA.S_mo_463100

theorem main :
    let P2 := Projectivization ℂ (Fin 3 → ℂ)
    let P1 := Projectivization ℂ (Fin 2 → ℂ)
    letI : TopologicalSpace P2 :=
      TopologicalSpace.coinduced (fun v : {x : Fin 3 → ℂ // x ≠ 0} => Projectivization.mk ℂ v.1 v.2)
        inferInstance
    letI : TopologicalSpace P1 :=
      TopologicalSpace.coinduced (fun w : {x : Fin 2 → ℂ // x ≠ 0} => Projectivization.mk ℂ w.1 w.2)
        inferInstance
    let eqBl : P2 × P1 → Prop := fun qr =>
      qr.1.rep 1 * qr.2.rep 0 = qr.1.rep 2 * qr.2.rep 1
    let Bl : Set (P2 × P1) := {qr | eqBl qr}
    let e2 : ℂ × ℂ → Fin 3 → ℂ := fun p => ![p.1, p.2, 1]
    let e1 : ℂ × ℂ → Fin 2 → ℂ := fun p => ![1, p.2]
    let ptInf : P2 := Projectivization.mk ℂ ![1, 0, 0] (by
      intro h; have := congrFun h 0; norm_num at this)
    let ι1 : ℂ × ℂ → P2 := fun p =>
      Projectivization.mk ℂ (e2 p) (by intro h; have := congrFun h 2; simp [e2] at this)
    let ι2 : ℂ × ℂ → P2 × P1 := fun p =>
      (ι1 p, Projectivization.mk ℂ (e1 p) (by intro h; have := congrFun h 0; norm_num [e1] at this))
    (∀ (v : Fin 3 → ℂ) (hv : v ≠ 0) (w : Fin 2 → ℂ) (hw : w ≠ 0),
      eqBl (Projectivization.mk ℂ v hv, Projectivization.mk ℂ w hw) ↔
        v 1 * w 0 = v 2 * w 1) ∧
    (CompactSpace P2 ∧ IsClosed Bl ∧ IsCompact Bl) ∧
    (Function.Injective ι1 ∧ Continuous ι1 ∧ DenseRange ι1) ∧
    (∃ hmem : ∀ p : ℂ × ℂ, ι2 p ∈ Bl,
      let ι2Bl : ℂ × ℂ → Bl := fun p => ⟨ι2 p, hmem p⟩
      Function.Injective ι2Bl ∧ Continuous ι2Bl ∧ DenseRange ι2Bl) ∧
    (Function.Surjective (fun qr : Bl => qr.1.1) ∧
      Function.Surjective (fun qr : Bl => qr.1.2) ∧
      (∀ qr : Bl, qr.1.1 ≠ ptInf →
        ∀ qr' : Bl, qr'.1.1 = qr.1.1 → qr' = qr) ∧
      (∀ w : P1, (ptInf, w) ∈ Bl)) ∧
    (∃ L1 L2 : Set Bl, L1 ∩ L2 = ∅ ∧
      (∃ f1 : P1 → Bl, Function.Injective f1 ∧ Set.range f1 = L1) ∧
      (∃ f2 : P1 → Bl, Function.Injective f2 ∧ Set.range f2 = L2)) ∧
    (∀ α β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, α ≠ 0 → β ≠ 0 →
      ∃ q : P2, α q.rep = 0 ∧ β q.rep = 0) := by
  sorry

end OMA.S_mo_463100
