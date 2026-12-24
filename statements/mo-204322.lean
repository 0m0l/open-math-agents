import Mathlib

/-!
MathOverflow 204322
Source: https://mathoverflow.net/questions/204322/serre-spectral-sequence-and-cohomology-ring-of-circle-bundles
Credit: @asieke

Singular cohomology with coefficients in an arbitrary commutative ring `R` (for instance `ℤ` or a
field), the cup product, circle bundles, their Euler class (the transgression of the fibre generator
`α`), and the assertion that the additive isomorphism `H^*(E) ≅ coker e ⊕ (ker e ⊗ α)` read off from
the Serre spectral sequence can be taken to be one of modules over `coker e = H^*(B)/(e)`.
-/

namespace OMA.S_mo_204322

/-- The standard topological `n`-simplex. -/
abbrev Simplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

/-- The affine map of simplices induced by a map of vertices. -/
noncomputable def vmap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : C(Simplex m, Simplex n) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map f⟩

/-- Singular `n`-cochains of `X` with coefficients in `R`. -/
abbrev Cochain (R : Type) (X : Type) [TopologicalSpace X] (n : ℕ) : Type := C(Simplex n, X) → R

section Cohomology

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular coboundary: the alternating sum over the faces. -/
noncomputable def d (n : ℕ) : Cochain R X n →ₗ[R] Cochain R X (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * c (σ.comp (vmap i.succAbove))
  map_add' a b := by
    funext σ
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext σ
    simp [Finset.mul_sum, mul_left_comm]

/-- The cup product of singular cochains: front `p`-face times back `q`-face. -/
noncomputable def cup {p q : ℕ} (f : Cochain R X p) (g : Cochain R X q) : Cochain R X (p + q) :=
  fun σ => f (σ.comp (vmap (Fin.castLE (by omega)))) * g (σ.comp (vmap (Fin.natAdd p)))

/-- Pullback of cochains along a continuous map. -/
def pull (f : C(X, Y)) {n : ℕ} (c : Cochain R Y n) : Cochain R X n := fun σ => c (f.comp σ)

variable (R X) in
/-- Cocycles. -/
noncomputable def cocycles (n : ℕ) : Submodule R (Cochain R X n) := LinearMap.ker (d n)

variable (R X) in
/-- Coboundaries (zero in degree `0`). -/
noncomputable def cobounds : (n : ℕ) → Submodule R (Cochain R X n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d n)

variable (R X) in
/-- Singular cohomology `H^n(X; R)`. -/
abbrev H (n : ℕ) : Type := cocycles R X n ⧸ (cobounds R X n).comap (cocycles R X n).subtype

/-- The cohomology class of a cocycle. -/
noncomputable def cls {n : ℕ} (f : Cochain R X n) (hf : f ∈ cocycles R X n) : H R X n :=
  Submodule.Quotient.mk ⟨f, hf⟩

/-! ### The cup product on cohomology -/

variable (R X) in
/-- The cup product `H^p(X; R) × H^q(X; R) → H^(p+q)(X; R)`: the bilinear map with `[f] ∪ [g] = [f ∪ g]`
for all cocycles `f` and `g`. The specification includes that `f ∪ g` is a cocycle. Exactly one
bilinear map satisfies it; existence and uniqueness are shown in the proof file. -/
noncomputable def cupH (p q : ℕ) : H R X p →ₗ[R] H R X q →ₗ[R] H R X (p + q) :=
  Classical.epsilon fun μ => ∀ (f : Cochain R X p) (hf : f ∈ cocycles R X p)
    (g : Cochain R X q) (hg : g ∈ cocycles R X q),
    ∃ h : cup f g ∈ cocycles R X (p + q), μ (cls f hf) (cls g hg) = cls (cup f g) h

variable (R) in
/-- The induced map `f^* : H^n(Y; R) → H^n(X; R)`: the linear map with `f^*[c] = [f^* c]` for all
cocycles `c`. The specification includes that `f^* c` is a cocycle. Exactly one linear map satisfies
it; existence and uniqueness are shown in the proof file. -/
noncomputable def pullH (f : C(X, Y)) (n : ℕ) : H R Y n →ₗ[R] H R X n :=
  Classical.epsilon fun φ => ∀ (c : Cochain R Y n) (hc : c ∈ cocycles R Y n),
    ∃ h : pull f c ∈ cocycles R X n, φ (cls c hc) = cls (pull f c) h

/-- The degree `n` part of the ideal `(e)`, i.e. of the image of cupping with `e ∈ H^2(X; R)`. -/
noncomputable def eulerImage (e : H R X 2) : (n : ℕ) → Submodule R (H R X n)
  | 0 => ⊥
  | 1 => ⊥
  | n + 2 => LinearMap.range ((cupH R X n 2).flip e)

/-- The degree `n` part of the kernel of cupping with `e ∈ H^2(X; R)`. -/
noncomputable def eulerKer (e : H R X 2) (n : ℕ) : Submodule R (H R X n) :=
  LinearMap.ker ((cupH R X n 2).flip e)

/-- The degree `n` part of `coker e = H^*(X; R)/(e)`. -/
abbrev Coker (e : H R X 2) (n : ℕ) : Type := H R X n ⧸ eulerImage e n

end Cohomology

/-- A fibre bundle with fibre the circle `ℝ/ℤ`: a continuous map with local trivializations. -/
def IsCircleBundle {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : C(E, B)) : Prop :=
  ∀ b : B, ∃ t : Bundle.Trivialization UnitAddCircle π, b ∈ t.baseSet

/-- The standard loop `[0,1] → ℝ/ℤ`, as a singular `1`-simplex. -/
noncomputable def loop : C(Simplex 1, UnitAddCircle) :=
  ⟨fun p => ((p.1 1 : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

/-- The inclusion of a fibre. -/
def fibreIncl {E B : Type} [TopologicalSpace E] [TopologicalSpace B] (π : C(E, B)) (b : B) :
    C(π ⁻¹' {b}, E) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `e ∈ H^2(B; R)` is an Euler class of the circle bundle `π`: it is the transgression of the
generator `α` of `H^1(S^1; R)`, i.e. `d_2 α = e` in the Serre spectral sequence. Explicitly, there is
a cochain `a` on the total space whose restriction to each fibre is a cocycle representing `α` (value
`1` on the fundamental loop, for some identification of the fibre with the circle), and
`δ a = π^* ε` with `ε` a cocycle representing `e`. -/
def IsEulerClass {R : Type} [CommRing R] {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) (e : H R B 2) : Prop :=
  ∃ (a : Cochain R E 1) (ε : Cochain R B 2) (hε : ε ∈ cocycles R B 2),
    cls ε hε = e ∧ d 1 a = pull π ε ∧
    ∀ b : B, pull (fibreIncl π b) a ∈ cocycles R (π ⁻¹' {b}) 1 ∧
      ∃ h : UnitAddCircle ≃ₜ (π ⁻¹' {b}),
        pull (fibreIncl π b) a ((h : C(UnitAddCircle, π ⁻¹' {b})).comp loop) = 1

/-- A degree preserving additive (`R`-linear) isomorphism `coker e ⊕ (ker e ⊗ α) ≅ H^*(E; R)`, degree
by degree. In degree `0` only `coker e` contributes; in degree `n + 1` the summands are
`(coker e)^(n+1)` and `(ker e)^n ⊗ α`, since `α` has degree `1`. No compatibility with the
filtration of the spectral sequence is demanded. -/
structure GradedIso {R : Type} [CommRing R] (E : Type) {B : Type} [TopologicalSpace E]
    [TopologicalSpace B] (e : H R B 2) where
  zero : Coker e 0 ≃ₗ[R] H R E 0
  succ : ∀ n : ℕ, (Coker e (n + 1) × eulerKer e n) ≃ₗ[R] H R E (n + 1)

/-- Linearity of the isomorphism over `coker e`, equivalently over `H^*(B; R)`, which acts on
`H^*(E; R)` by `β • ω = π^* β ∪ ω` and on the two summands by `β • [y] = [β ∪ y]` and
`β • (x ⊗ α) = (β ∪ x) ⊗ α`. Every element of `coker e` is a class `[y]` with `y ∈ H^*(B; R)`.
That `β ∪ x` lies in `ker e` again is part of `succ_succ`; it always holds, as shown in the proof
file, so this is not an extra condition. -/
structure GradedIso.IsLinear {R : Type} [CommRing R] {E B : Type} [TopologicalSpace E]
    [TopologicalSpace B] {e : H R B 2} (Φ : GradedIso E e) (π : C(E, B)) : Prop where
  zero_zero : ∀ (β y : H R B 0),
    Φ.zero (Submodule.Quotient.mk (cupH R B 0 0 β y)) =
      cupH R E 0 0 (pullH R π 0 β) (Φ.zero (Submodule.Quotient.mk y))
  succ_zero : ∀ (m : ℕ) (β : H R B (m + 1)) (y : H R B 0),
    Φ.succ m (Submodule.Quotient.mk (cupH R B (m + 1) 0 β y), 0) =
      cupH R E (m + 1) 0 (pullH R π (m + 1) β) (Φ.zero (Submodule.Quotient.mk y))
  succ_succ : ∀ (m n : ℕ) (β : H R B m) (y : H R B (n + 1)) (x : eulerKer e n),
    ∃ h : cupH R B m n β x.1 ∈ eulerKer e (m + n),
      Φ.succ (m + n) (Submodule.Quotient.mk (cupH R B m (n + 1) β y), ⟨cupH R B m n β x.1, h⟩) =
        cupH R E m (n + 1) (pullH R π m β) (Φ.succ n (Submodule.Quotient.mk y, x))

/-- The claim as asked, for an arbitrary commutative coefficient ring `R`: for every circle bundle
`S^1 → E → B` with Euler class `e`, if `H^*(E) ≅ coker e ⊕ (ker e ⊗ α)` additively, then there is
such a graded isomorphism which is an isomorphism of `coker e`-modules.

The source reads the additive isomorphism off from the Serre spectral sequence and takes it for
granted. The spectral sequence itself only gives an extension of `ker e ⊗ α` by `coker e`. It
splits when `R` is a field, but not always for `R = ℤ`: for `U(2) → PU(2) = ℝP^3` the group
`H^3(E; ℤ)` is `ℤ`, while the direct sum is `ℤ ⊕ ℤ/2`. So the additive isomorphism is stated as a
hypothesis. The answer is about the module structure only, and not about extension problems.

Scope of the stronger results in the proof file, which are not part of this claim. They all concern
one explicit circle bundle over a closed 4-manifold, with an explicit Euler class:
* for every nontrivial commutative ring `R`, no graded isomorphism is linear over `coker e`; here the
  existence of an additive graded isomorphism is not asserted;
* for `R = ℤ`, and for `R` any field, an additive graded isomorphism exists and none is linear.
The refutation of the claim uses `R = ℤ`. For the zero ring the claim holds trivially. -/
theorem main : ∀ (R : Type) [CommRing R] (E B : Type) [TopologicalSpace E] [TopologicalSpace B]
    (π : C(E, B)) (e : H R B 2), IsCircleBundle π → IsEulerClass π e →
    Nonempty (GradedIso E e) → ∃ Φ : GradedIso E e, Φ.IsLinear π := by
  sorry

end OMA.S_mo_204322
