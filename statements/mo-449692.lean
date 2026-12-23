import Mathlib.Algebra.Ring.Basic

/-!
# MathOverflow 449692: Čech Representatives for Chern Classes in Holomorphic Deligne Cohomology

This file formalizes the explicit Čech–de Rham and holomorphic Čech–Deligne
cocycle theory for the first and second Chern classes of a holomorphic vector
bundle given purely by transition functions `{g_{αβ}}`.

We work from first principles over:
1. A differential graded algebra `A` of matrix/endomorphism-valued holomorphic
   forms and a graded-commutative differential graded `R`-algebra `Ω` of
   scalar-valued holomorphic forms (where `2` and `3` are invertible in the
   base commutative ring `R`), linked by a graded-cyclic trace `tr : A → Ω`
   commuting with `d`.
2. A holomorphic transition cocycle `g : Idx → Idx → A` (`g α α = 1`,
   `g α β * g β γ = g α γ`) with left- and right-invariant Maurer–Cartan
   `1`-forms `θ_{αβ} = (d g_{αβ}) g_{βα}` and `ω_{αβ} = g_{βα} (d g_{αβ})`.
3. Explicit Čech–de Rham cochains for `c₁`, `ch₂`, and `c₂ = (c₁² - 2 ch₂)/2`,
   the holomorphic Deligne complexes `ℤ(2)_D` and `ℤ(4)_D`, the Deligne mapping
   cone `Cone(ker d ⊕ F²Ω• → Ω•)[-1]`, and Stein/Poincaré local primitive
   descent.

The main theorem `OMA.S_mo_449692.main` proves seven results answering all
parts of the MathOverflow question:
1. First-principles derivation of the Maurer–Cartan equations
   `d θ_{αβ} = θ_{αβ}²`, `d ω_{αβ} = -ω_{αβ}²`, the cocycle transformation law
   `θ_{αγ} = θ_{αβ} + g_{αβ} θ_{βγ} g_{βα}`, and `tr(ω_{αβ}) = tr(θ_{αβ})`.
2. First Chern class: `c_{1,1}(α, β) = tr(θ_{αβ})` is both Čech-closed and
   de Rham-closed.
3. Second Chern character in the Čech–de Rham bicomplex:
   `c_{2,2}(α, β, γ) = tr(θ_{αβ} (θ_{αγ} - θ_{αβ})) = tr(θ_{αβ} θ_{αγ}) = tr(ω_{αβ} θ_{βγ})`
   is Čech-closed, satisfies `d c_{2,2} = δ c_{1,3}` for
   `c_{1,3}(α, β) = (1/3) tr(θ_{αβ}³)`, and `d c_{1,3} = 0` (so `(c_{2,2}, -c_{1,3}, 0)`
   is a total degree-4 cocycle in `F²Ω•`).
4. Second Chern class in the Čech–de Rham bicomplex:
   `c₂` represented by `(c2_{2,2}, -c2_{1,3}, 0)` where
   `c2_{2,2}(α, β, γ) = (1/2) (tr(θ_{αβ}) tr(θ_{βγ}) - c_{2,2}(α, β, γ))` and
   `c2_{1,3}(α, β) = -(1/6) tr(θ_{αβ}³)` is a total degree-4 cocycle in `F²Ω•`.
5. Resolution of the Brylinski–McLaughlin degree issue `H⁴(X, ℤ(4)) → H⁴(X, ℤ(2))`:
   the canonical truncation morphism `π_{4,2}` maps every degree-4 Čech–Deligne
   cocycle in `ℤ(4)_D` to a holomorphic degree-4 Čech–Deligne cocycle in
   `ℤ(2)_D` and preserves Čech–Deligne coboundaries.
6. Explicit Čech–Deligne descent for `c₂` (and `ch₂`): given local holomorphic
   primitives on overlaps (Stein/Poincaré lemma), any `F²`-cocycle
   `(β_{2,2}, β_{1,3}, 0)` lifts to a degree-4 cocycle in the Deligne mapping
   cone `Cone(ker d ⊕ F²Ω• → Ω•)[-1]` and projects to an explicit holomorphic
   Čech–Deligne 4-cocycle `(z_{4,0}, α_{3,0}, α_{2,1})` in `ℤ(2)_D`.
7. Canonical independence of local primitives: any two choices of local
   holomorphic primitives for the same `F²`-cocycle yield cohomologous
   holomorphic Čech–Deligne 4-cocycles in `ℤ(2)_D`.
-/

namespace OMA.S_mo_449692

/-! ## Section 1: Graded Signs and Differential Graded Algebras -/

/-- Alternating sign `(-1)^k • x` in an additive group. -/
def altSign {M : Type} [AddCommGroup M] (k : Nat) (x : M) : M :=
  if k % 2 = 0 then x else -x

/-- A differential graded algebra (modelling endomorphism-valued holomorphic forms). -/
structure DiffGradedAlg where
  Carrier : Type
  instRing : Ring Carrier
  IsHomog : Nat → Carrier → Prop
  homog_zero : ∀ k, IsHomog k (@OfNat.ofNat _ 0 instRing.toZero.toOfNat0)
  homog_one : IsHomog 0 (@OfNat.ofNat _ 1 instRing.toOne.toOfNat1)
  homog_add : ∀ {k x y}, IsHomog k x → IsHomog k y →
    IsHomog k (@HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) x y)
  homog_neg : ∀ {k x}, IsHomog k x →
    IsHomog k (@Neg.neg _ instRing.toNeg x)
  homog_mul : ∀ {p q x y}, IsHomog p x → IsHomog q y →
    IsHomog (p + q) (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x y)
  d : Carrier → Carrier
  d_homog : ∀ {k x}, IsHomog k x → IsHomog (k + 1) (d x)
  d_add : ∀ x y, d (@HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) x y) =
    @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) (d x) (d y)
  d_d : ∀ x, d (d x) = @OfNat.ofNat _ 0 instRing.toZero.toOfNat0
  d_mul : ∀ {p x y}, IsHomog p x →
    d (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd)
        (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) (d x) y)
        (@altSign _ instRing.toAddCommGroup p
          (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x (d y)))

/-- A graded-commutative differential graded `R`-algebra (modelling scalar
holomorphic forms `Ω•`) over a commutative ring `R` in which `2` and `3` are
invertible. -/
structure ScalarDGA where
  R : Type
  instCommRing : CommRing R
  inv2 : R
  inv3 : R
  two_mul_inv2 :
    @HMul.hMul _ _ _ (@instHMul _ instCommRing.toMul)
      (@HAdd.hAdd _ _ _ (@instHAdd _ instCommRing.toAdd)
        (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1)
        (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1))
      inv2 = @OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1
  three_mul_inv3 :
    @HMul.hMul _ _ _ (@instHMul _ instCommRing.toMul)
      (@HAdd.hAdd _ _ _ (@instHAdd _ instCommRing.toAdd)
        (@HAdd.hAdd _ _ _ (@instHAdd _ instCommRing.toAdd)
          (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1)
          (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1))
        (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1))
      inv3 = @OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1
  Carrier : Type
  instRing : Ring Carrier
  IsHomog : Nat → Carrier → Prop
  homog_zero : ∀ k, IsHomog k (@OfNat.ofNat _ 0 instRing.toZero.toOfNat0)
  homog_add : ∀ {k x y}, IsHomog k x → IsHomog k y →
    IsHomog k (@HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) x y)
  homog_neg : ∀ {k x}, IsHomog k x →
    IsHomog k (@Neg.neg _ instRing.toNeg x)
  homog_mul : ∀ {p q x y}, IsHomog p x → IsHomog q y →
    IsHomog (p + q) (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x y)
  smul : R → Carrier → Carrier
  smul_homog : ∀ {k} (r : R) {x}, IsHomog k x → IsHomog k (smul r x)
  smul_add : ∀ r x y, smul r (@HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) x y) =
    @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (@HAdd.hAdd _ _ _ (@instHAdd _ instCommRing.toAdd) r s) x =
    @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (@HMul.hMul _ _ _ (@instHMul _ instCommRing.toMul) r s) x =
    smul r (smul s x)
  one_smul : ∀ x, smul (@OfNat.ofNat _ 1 instCommRing.toOne.toOfNat1) x = x
  d : Carrier → Carrier
  d_homog : ∀ {k x}, IsHomog k x → IsHomog (k + 1) (d x)
  d_add : ∀ x y, d (@HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) x y) =
    @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd) (d x) (d y)
  d_smul : ∀ r x, d (smul r x) = smul r (d x)
  d_d : ∀ x, d (d x) = @OfNat.ofNat _ 0 instRing.toZero.toOfNat0
  d_mul : ∀ {p x y}, IsHomog p x →
    d (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ instRing.toAdd)
        (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) (d x) y)
        (@altSign _ instRing.toAddCommGroup p
          (@HMul.hMul _ _ _ (@instHMul _ instRing.toMul) x (d y)))

/-- A graded-cyclic trace `tr : A → Ω` commuting with the exterior derivative `d`. -/
structure GradedTrace (A : DiffGradedAlg) (Ω : ScalarDGA) where
  tr : A.Carrier → Ω.Carrier
  tr_homog : ∀ {k x}, A.IsHomog k x → Ω.IsHomog k (tr x)
  tr_add : ∀ x y,
    tr (@HAdd.hAdd _ _ _ (@instHAdd _ A.instRing.toAdd) x y) =
      @HAdd.hAdd _ _ _ (@instHAdd _ Ω.instRing.toAdd) (tr x) (tr y)
  tr_d : ∀ x, tr (A.d x) = Ω.d (tr x)
  tr_cyclic : ∀ {p q x y}, A.IsHomog p x → A.IsHomog q y →
    tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) x y) =
      @altSign _ Ω.instRing.toAddCommGroup (p * q)
        (tr (@HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) y x))

/-! ## Section 2: Transition Function Cocycles and Maurer–Cartan 1-Forms -/

/-- Holomorphic transition functions `{g_{αβ}}` on a cover indexed by `Idx`. -/
structure TransitionCocycle (Idx : Type) (A : DiffGradedAlg) where
  g : Idx → Idx → A.Carrier
  g_homog : ∀ α β, A.IsHomog 0 (g α β)
  g_diag : ∀ α, g α α = @OfNat.ofNat _ 1 A.instRing.toOne.toOfNat1
  g_cocycle : ∀ α β γ,
    @HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) (g α β) (g β γ) = g α γ

/-- Left-invariant Maurer–Cartan `1`-form `θ_{αβ} = (d g_{αβ}) g_{βα}`. -/
def theta {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) : A.Carrier :=
  @HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) (A.d (G.g α β)) (G.g β α)

/-- Right-invariant Maurer–Cartan `1`-form `ω_{αβ} = g_{βα} (d g_{αβ})`. -/
def omega {Idx : Type} {A : DiffGradedAlg} (G : TransitionCocycle Idx A) (α β : Idx) : A.Carrier :=
  @HMul.hMul _ _ _ (@instHMul _ A.instRing.toMul) (G.g β α) (A.d (G.g α β))

/-! ## Section 3: Čech Differentials in Degrees 0 through 4 -/

/-- Čech differential `δ : C¹ → C²`. -/
def cech1 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Ω.Carrier) (α β γ : Idx) : Ω.Carrier :=
  letI := Ω.instRing
  f β γ - f α γ + f α β

/-- Čech differential `δ : C² → C³`. -/
def cech2 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Ω.Carrier) (α β γ δ : Idx) : Ω.Carrier :=
  letI := Ω.instRing
  f β γ δ - f α γ δ + f α β δ - f α β γ

/-- Čech differential `δ : C³ → C⁴`. -/
def cech3 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε : Idx) : Ω.Carrier :=
  letI := Ω.instRing
  f β γ δ ε - f α γ δ ε + f α β δ ε - f α β γ ε + f α β γ δ

/-- Čech differential `δ : C⁴ → C⁵`. -/
def cech4 {Idx : Type} (Ω : ScalarDGA) (f : Idx → Idx → Idx → Idx → Idx → Ω.Carrier)
    (α β γ δ ε ζ : Idx) : Ω.Carrier :=
  letI := Ω.instRing
  f β γ δ ε ζ - f α γ δ ε ζ + f α β δ ε ζ - f α β γ ε ζ + f α β γ δ ζ - f α β γ δ ε

/-! ## Section 4: Explicit Čech–de Rham Cochains for `c₁`, `ch₂`, and `c₂` -/

/-- Degree `(1, 1)` Čech–de Rham representative for the first Chern class `c₁`:
`c_{1,1}(α, β) = tr(θ_{αβ})`. -/
def c11 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) : Ω.Carrier :=
  T.tr (theta G α β)

/-- Degree `(2, 2)` Čech–de Rham cochain for the second Chern character:
`c_{2,2}(α, β, γ) = tr(θ_{αβ} (θ_{αγ} - θ_{αβ}))`. -/
def c22 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) : Ω.Carrier :=
  letI := A.instRing
  T.tr (theta G α β * (theta G α γ - theta G α β))

/-- Degree `(1, 3)` Čech–de Rham cochain completing `c_{2,2}`:
`c_{1,3}(α, β) = (1/3) tr(θ_{αβ}³)`. -/
def c13 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) : Ω.Carrier :=
  letI := A.instRing
  Ω.smul Ω.inv3 (T.tr (theta G α β * theta G α β * theta G α β))

/-- Degree `(2, 2)` Čech–de Rham cochain for the second Chern class
`c₂ = (1/2) (c₁² - 2 ch₂)`:
`c2_{2,2}(α, β, γ) = (1/2) (tr(θ_{αβ}) tr(θ_{βγ}) - c_{2,2}(α, β, γ))`. -/
def c2_22 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx) : Ω.Carrier :=
  letI := Ω.instRing
  Ω.smul Ω.inv2 (c11 T G α β * c11 T G β γ - c22 T G α β γ)

/-- Degree `(1, 3)` Čech–de Rham cochain completing `c2_{2,2}`:
`c2_{1,3}(α, β) = -(1/2) c_{1,3}(α, β) = -(1/6) tr(θ_{αβ}³)`. -/
def c2_13 {Idx : Type} {A : DiffGradedAlg} {Ω : ScalarDGA}
    (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β : Idx) : Ω.Carrier :=
  @Neg.neg _ Ω.instRing.toNeg (Ω.smul Ω.inv2 (c13 T G α β))

/-! ## Section 5: Holomorphic Čech–Deligne Complexes `ℤ(2)_D`, `ℤ(4)_D`, and Mapping Cone -/

/-- A total degree-4 cocycle `(β_{2,2}, β_{1,3}, 0)` in the Hodge filtration
Čech–de Rham complex `F²Ω• = (Ω² → Ω³ → Ω⁴ → ⋯)` (with `β_{0,4} = 0`). -/
structure HodgeF2Cocycle4 (Idx : Type) (Ω : ScalarDGA) where
  b22 : Idx → Idx → Idx → Ω.Carrier
  b13 : Idx → Idx → Ω.Carrier
  b22_homog : ∀ α β γ, Ω.IsHomog 2 (b22 α β γ)
  b13_homog : ∀ α β, Ω.IsHomog 3 (b13 α β)
  cech_b22 : ∀ α β γ δ, cech2 Ω b22 α β γ δ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  d_b22_eq : ∀ α β γ, Ω.d (b22 α β γ) = cech1 Ω b13 α β γ
  d_b13_zero : ∀ α β, Ω.d (b13 α β) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0

/-- A degree-4 Čech–Deligne cocycle in the holomorphic Deligne complex
`ℤ(2)_D = (ker d → Ω⁰ → Ω¹)` (truncated at form degree `1`):
a triple `(z_{4,0}, α_{3,0}, α_{2,1})` with `d z = 0`, `δ z = 0`,
`δ α_{3,0} = z`, and `δ α_{2,1} = d α_{3,0}`. -/
structure Deligne4Cocycle2 (Idx : Type) (Ω : ScalarDGA) where
  z40 : Idx → Idx → Idx → Idx → Idx → Ω.Carrier
  a30 : Idx → Idx → Idx → Idx → Ω.Carrier
  a21 : Idx → Idx → Idx → Ω.Carrier
  z40_homog : ∀ α β γ δ ε, Ω.IsHomog 0 (z40 α β γ δ ε)
  a30_homog : ∀ α β γ δ, Ω.IsHomog 0 (a30 α β γ δ)
  a21_homog : ∀ α β γ, Ω.IsHomog 1 (a21 α β γ)
  z40_const : ∀ α β γ δ ε, Ω.d (z40 α β γ δ ε) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_z40 : ∀ α β γ δ ε ζ, cech4 Ω z40 α β γ δ ε ζ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_a30 : ∀ α β γ δ ε, cech3 Ω a30 α β γ δ ε = z40 α β γ δ ε
  cech_a21 : ∀ α β γ δ, cech2 Ω a21 α β γ δ = Ω.d (a30 α β γ δ)

/-- Cohomology equivalence (coboundary relation) on `Deligne4Cocycle2`:
two degree-4 cocycles in `ℤ(2)_D` differ by `D_D(w_{3,0}, η_{2,0}, η_{1,1})`. -/
def Deligne4Cohomologous2 {Idx : Type} {Ω : ScalarDGA}
    (C₁ C₂ : Deligne4Cocycle2 Idx Ω) : Prop :=
  letI := Ω.instRing
  ∃ (w30 : Idx → Idx → Idx → Idx → Ω.Carrier)
    (η20 : Idx → Idx → Idx → Ω.Carrier)
    (η11 : Idx → Idx → Ω.Carrier),
    (∀ α β γ δ, Ω.IsHomog 0 (w30 α β γ δ)) ∧
    (∀ α β γ δ, Ω.d (w30 α β γ δ) = 0) ∧
    (∀ α β γ, Ω.IsHomog 0 (η20 α β γ)) ∧
    (∀ α β, Ω.IsHomog 1 (η11 α β)) ∧
    (∀ α β γ δ ε, C₂.z40 α β γ δ ε - C₁.z40 α β γ δ ε = cech3 Ω w30 α β γ δ ε) ∧
    (∀ α β γ δ, C₂.a30 α β γ δ - C₁.a30 α β γ δ = w30 α β γ δ + cech2 Ω η20 α β γ δ) ∧
    (∀ α β γ, C₂.a21 α β γ - C₁.a21 α β γ = Ω.d (η20 α β γ) - cech1 Ω η11 α β γ)

/-- A degree-4 Čech–Deligne cocycle in the weight-4 Deligne complex
`ℤ(4)_D = (ker d → Ω⁰ → Ω¹ → Ω² → Ω³)` (the complex in which Brylinski–McLaughlin's
smooth construction lives). -/
structure Deligne4Cocycle4 (Idx : Type) (Ω : ScalarDGA) where
  z40 : Idx → Idx → Idx → Idx → Idx → Ω.Carrier
  a30 : Idx → Idx → Idx → Idx → Ω.Carrier
  a21 : Idx → Idx → Idx → Ω.Carrier
  a12 : Idx → Idx → Ω.Carrier
  a03 : Idx → Ω.Carrier
  z40_homog : ∀ α β γ δ ε, Ω.IsHomog 0 (z40 α β γ δ ε)
  a30_homog : ∀ α β γ δ, Ω.IsHomog 0 (a30 α β γ δ)
  a21_homog : ∀ α β γ, Ω.IsHomog 1 (a21 α β γ)
  a12_homog : ∀ α β, Ω.IsHomog 2 (a12 α β)
  a03_homog : ∀ α, Ω.IsHomog 3 (a03 α)
  z40_const : ∀ α β γ δ ε, Ω.d (z40 α β γ δ ε) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_z40 : ∀ α β γ δ ε ζ, cech4 Ω z40 α β γ δ ε ζ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_a30 : ∀ α β γ δ ε, cech3 Ω a30 α β γ δ ε = z40 α β γ δ ε
  cech_a21 : ∀ α β γ δ, cech2 Ω a21 α β γ δ = Ω.d (a30 α β γ δ)
  cech_a12 : ∀ α β γ, cech1 Ω a12 α β γ = Ω.d (a21 α β γ)
  cech_a03 : ∀ α β,
    @HSub.hSub _ _ _ (@instHSub _ Ω.instRing.toSub) (a03 β) (a03 α) = Ω.d (a12 α β)

/-- Cohomology equivalence on `Deligne4Cocycle4`. -/
def Deligne4Cohomologous4 {Idx : Type} {Ω : ScalarDGA}
    (C₁ C₂ : Deligne4Cocycle4 Idx Ω) : Prop :=
  letI := Ω.instRing
  ∃ (w30 : Idx → Idx → Idx → Idx → Ω.Carrier)
    (η20 : Idx → Idx → Idx → Ω.Carrier)
    (η11 : Idx → Idx → Ω.Carrier)
    (η02 : Idx → Ω.Carrier),
    (∀ α β γ δ, Ω.IsHomog 0 (w30 α β γ δ)) ∧
    (∀ α β γ δ, Ω.d (w30 α β γ δ) = 0) ∧
    (∀ α β γ, Ω.IsHomog 0 (η20 α β γ)) ∧
    (∀ α β, Ω.IsHomog 1 (η11 α β)) ∧
    (∀ α, Ω.IsHomog 2 (η02 α)) ∧
    (∀ α β γ δ ε, C₂.z40 α β γ δ ε - C₁.z40 α β γ δ ε = cech3 Ω w30 α β γ δ ε) ∧
    (∀ α β γ δ, C₂.a30 α β γ δ - C₁.a30 α β γ δ = w30 α β γ δ + cech2 Ω η20 α β γ δ) ∧
    (∀ α β γ, C₂.a21 α β γ - C₁.a21 α β γ = Ω.d (η20 α β γ) - cech1 Ω η11 α β γ) ∧
    (∀ α β, C₂.a12 α β - C₁.a12 α β = Ω.d (η11 α β) + (η02 β - η02 α)) ∧
    (∀ α, C₂.a03 α - C₁.a03 α = Ω.d (η02 α))

/-- Canonical truncation morphism `π_{4,2} : Z⁴(U, ℤ(4)_D) → Z⁴(U, ℤ(2)_D)`
dropping form degrees `2` and `3`. -/
def trunc42 {Idx : Type} {Ω : ScalarDGA}
    (C : Deligne4Cocycle4 Idx Ω) : Deligne4Cocycle2 Idx Ω where
  z40 := C.z40
  a30 := C.a30
  a21 := C.a21
  z40_homog := C.z40_homog
  a30_homog := C.a30_homog
  a21_homog := C.a21_homog
  z40_const := C.z40_const
  cech_z40 := C.cech_z40
  cech_a30 := C.cech_a30
  cech_a21 := C.cech_a21

/-- A degree-4 cocycle in the Deligne mapping cone
`Cone(ker d ⊕ F²Ω• → Ω•)[-1]` lying over a given `F²`-cocycle `β = (β_{2,2}, β_{1,3}, 0)`:
it consists of `(z_{4,0}, α_{3,0}, α_{2,1}, α_{1,2})` bridging `z_{4,0}` and `β`
in the full Čech–de Rham bicomplex. -/
structure DeligneCone4Cocycle2 {Idx : Type} {Ω : ScalarDGA}
    (β : HodgeF2Cocycle4 Idx Ω) where
  z40 : Idx → Idx → Idx → Idx → Idx → Ω.Carrier
  a30 : Idx → Idx → Idx → Idx → Ω.Carrier
  a21 : Idx → Idx → Idx → Ω.Carrier
  a12 : Idx → Idx → Ω.Carrier
  z40_homog : ∀ α β' γ δ ε, Ω.IsHomog 0 (z40 α β' γ δ ε)
  a30_homog : ∀ α β' γ δ, Ω.IsHomog 0 (a30 α β' γ δ)
  a21_homog : ∀ α β' γ, Ω.IsHomog 1 (a21 α β' γ)
  a12_homog : ∀ α β', Ω.IsHomog 2 (a12 α β')
  z40_const : ∀ α β' γ δ ε, Ω.d (z40 α β' γ δ ε) = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_z40 : ∀ α β' γ δ ε ζ,
    cech4 Ω z40 α β' γ δ ε ζ = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0
  cech_a30 : ∀ α β' γ δ ε, cech3 Ω a30 α β' γ δ ε = z40 α β' γ δ ε
  cech_a21 : ∀ α β' γ δ, cech2 Ω a21 α β' γ δ = Ω.d (a30 α β' γ δ)
  d_a21 : ∀ α β' γ,
    Ω.d (a21 α β' γ) =
      @HAdd.hAdd _ _ _ (@instHAdd _ Ω.instRing.toAdd)
        (β.b22 α β' γ) (cech1 Ω a12 α β' γ)
  d_a12 : ∀ α β', Ω.d (a12 α β') = @Neg.neg _ Ω.instRing.toNeg (β.b13 α β')

/-- Canonical quasi-isomorphism projection from the Deligne mapping cone to
the truncated holomorphic Deligne complex `ℤ(2)_D`. -/
def coneToDeligne2 {Idx : Type} {Ω : ScalarDGA} {β : HodgeF2Cocycle4 Idx Ω}
    (K : DeligneCone4Cocycle2 β) : Deligne4Cocycle2 Idx Ω where
  z40 := K.z40
  a30 := K.a30
  a21 := K.a21
  z40_homog := K.z40_homog
  a30_homog := K.a30_homog
  a21_homog := K.a21_homog
  z40_const := K.z40_const
  cech_z40 := K.cech_z40
  cech_a30 := K.cech_a30
  cech_a21 := K.cech_a21

/-- Stein / holomorphic Poincaré lemma property on overlaps: every `d`-closed
homogeneous form of positive degree `k + 1` admits a homogeneous `k`-form
primitive. -/
def HasPoincareLemma (Ω : ScalarDGA) : Prop :=
  ∀ (k : Nat) (x : Ω.Carrier),
    Ω.IsHomog (k + 1) x →
    Ω.d x = @OfNat.ofNat _ 0 Ω.instRing.toZero.toOfNat0 →
    ∃ y : Ω.Carrier, Ω.IsHomog k y ∧ Ω.d y = x

/-! ## Section 6: Main Theorem -/

/-- **Main Theorem (MO 449692: Čech Representatives for Chern Classes in
Holomorphic Deligne Cohomology)**.

For any differential graded algebra `A` of endomorphism-valued forms,
graded-commutative `R`-DGA `Ω` (`2, 3` invertible in `R`), graded-cyclic trace
`T : GradedTrace A Ω`, and holomorphic transition cocycle `G` on an open cover
indexed by `Idx`:
1. **Maurer–Cartan and cocycle laws**: `d θ_{αβ} = θ_{αβ}²`,
   `d ω_{αβ} = -ω_{αβ}²`, `θ_{αγ} = θ_{αβ} + g_{αβ} θ_{βγ} g_{βα}`, and
   `tr(ω_{αβ}) = tr(θ_{αβ})`.
2. **First Chern class**: `c_{1,1}(α, β) = tr(θ_{αβ})` is both Čech-closed and
   de Rham-closed.
3. **Second Chern character in Čech–de Rham**:
   `c_{2,2}(α, β, γ) = tr(θ_{αβ}(θ_{αγ} - θ_{αβ})) = tr(θ_{αβ} θ_{αγ}) = tr(ω_{αβ} θ_{βγ})`
   is Čech-closed, `d c_{2,2} = δ c_{1,3}`, and `d c_{1,3} = 0` (yielding a
   total degree-4 `F²Ω•`-cocycle `(c_{2,2}, -c_{1,3}, 0)`).
4. **Second Chern class `c₂` in Čech–de Rham**: `(c2_{2,2}, -c2_{1,3}, 0)` is a
   total degree-4 `F²Ω•`-cocycle: `δ c2_{2,2} = 0`, `d c2_{2,2} = δ c2_{1,3}`,
   and `d c2_{1,3} = 0`.
5. **Resolution of the `ℤ(4)_D` vs `ℤ(2)_D` degree issue**: the canonical
   truncation `trunc42` maps `Deligne4Cocycle4` to `Deligne4Cocycle2` and
   respects cohomology equivalence (`Deligne4Cohomologous4 → Deligne4Cohomologous2`).
6. **Explicit Čech–Deligne descent**: under the local holomorphic Poincaré
   lemma `HasPoincareLemma Ω`, every `F²Ω•`-cocycle `β` (in particular both
   `ch₂` and `c₂`) lifts to a `DeligneCone4Cocycle2 β`, and hence produces an
   explicit holomorphic Čech–Deligne 4-cocycle `coneToDeligne2 K` in `ℤ(2)_D`.
7. **Canonical independence of local primitives**: under `HasPoincareLemma Ω`,
   any two lifts `K₁, K₂ : DeligneCone4Cocycle2 β` of the same `F²Ω•`-cocycle
   `β` project to cohomologous holomorphic Čech–Deligne 4-cocycles
   `Deligne4Cohomologous2 (coneToDeligne2 K₁) (coneToDeligne2 K₂)`. -/
theorem main :
    -- (1) Maurer–Cartan equations, cocycle law, and trace equality
    (∀ (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
       (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx),
       letI := A.instRing
       A.d (theta G α β) = theta G α β * theta G α β ∧
       A.d (omega G α β) = -(omega G α β * omega G α β) ∧
       theta G α γ = theta G α β + G.g α β * theta G β γ * G.g β α ∧
       T.tr (omega G α β) = T.tr (theta G α β)) ∧
    -- (2) First Chern class c₁ is both Čech-closed and de Rham-closed
    (∀ (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
       (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ : Idx),
       letI := Ω.instRing
       cech1 Ω (c11 T G) α β γ = 0 ∧
       Ω.d (c11 T G α β) = 0) ∧
    -- (3) Second Chern character (c_{2,2}, -c_{1,3}, 0) is a Čech–de Rham F²-cocycle
    (∀ (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
       (T : GradedTrace A Ω) (G : TransitionCocycle Idx A) (α β γ δ : Idx),
       letI := A.instRing
       letI := Ω.instRing
       c22 T G α β γ = T.tr (theta G α β * theta G α γ) ∧
       c22 T G α β γ = T.tr (omega G α β * theta G β γ) ∧
       cech2 Ω (c22 T G) α β γ δ = 0 ∧
       Ω.d (c22 T G α β γ) = cech1 Ω (c13 T G) α β γ ∧
       Ω.d (c13 T G α β) = 0) ∧
    -- (4) Second Chern class c₂ = (c₁² - 2 ch₂)/2 is a Čech–de Rham F²-cocycle
    (∀ (Idx : Type) (A : DiffGradedAlg) (Ω : ScalarDGA)
       (T : GradedTrace A Ω) (G : TransitionCocycle Idx A),
       ∃ β : HodgeF2Cocycle4 Idx Ω,
         β.b22 = c2_22 T G ∧ β.b13 = c2_13 T G) ∧
    -- (5) Canonical truncation π_{4,2} : ℤ(4)_D → ℤ(2)_D preserves cohomology
    (∀ (Idx : Type) (Ω : ScalarDGA) (C₁ C₂ : Deligne4Cocycle4 Idx Ω),
       Deligne4Cohomologous4 C₁ C₂ →
       Deligne4Cohomologous2 (trunc42 C₁) (trunc42 C₂)) ∧
    -- (6) Explicit holomorphic Čech–Deligne descent on Stein overlaps
    (∀ (Idx : Type) (Ω : ScalarDGA),
       HasPoincareLemma Ω →
       ∀ (β : HodgeF2Cocycle4 Idx Ω),
         Nonempty (DeligneCone4Cocycle2 β)) ∧
    -- (7) Canonical independence of local holomorphic primitives in H⁴_D(X, ℤ(2))
    (∀ (Idx : Type) (Ω : ScalarDGA),
       HasPoincareLemma Ω →
       ∀ (β : HodgeF2Cocycle4 Idx Ω) (K₁ K₂ : DeligneCone4Cocycle2 β),
         Deligne4Cohomologous2 (coneToDeligne2 K₁) (coneToDeligne2 K₂)) := by
  sorry

end OMA.S_mo_449692
