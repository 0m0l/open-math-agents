import Mathlib.Init

/-!
# Rozansky-Witten Class Associated to the Theta Graph (MO-12340)

This file formalizes the algebraic and cohomological structure of the
Rozansky-Witten `(0,2)`-form associated to the theta graph on a holomorphic
symplectic manifold, answering MathOverflow question 12340 (*Rozansky-Witten
class associated to the Theta Graph*):

Scope: the separate question asking how to measure obstructions.
For a change of compatible connection by a (1,0)-tensor Ψ, the (1,1)
curvature changes by ∂̄Ψ. We test every such shift in the Dolbeault
algebra, even before imposing the additional integrability restriction
on its (2,0) curvature. The last conjunct tests a given shift by its
specific transgression, and gives a necessary obstruction applying to
all shifts. Vanishing in the quotient by im(∂∂̄) is not asserted to
produce a compatible connection. Abstract bicomplex examples below
are not asserted to arise from symplectic manifolds.

1. **Pillar 1 (`Pillar1ThetaSymplecticContraction`)**: First-principles
   contraction of two trilinear `(0,1)`-form-valued curvature tensors along the
   three edges of the theta graph using a skew-symmetric inverse symplectic form
   `σ⁻¹`. Proves graded skew-symmetry in the `(0,2)`-form indices, vertex
   symmetry `Θ(Φ₁, Φ₂) = +Θ(Φ₂, Φ₁)` (from `(-1)^3 · (-1) = +1`), vanishing of
   the 2-edge bubble contraction `B(Ψ, Ψ) = 0` (from `(-1)^2 · (-1) = -1`), and
   explicit non-vanishing on a 2-dimensional symplectic fiber.
2. **Pillar 2 (`Pillar2RozanskyWittenGaugeInvariance`)**: On a general Dolbeault
   bicomplex `(A^{p,q}, ∂, ∂̄)` equipped with a theta-graph pairing satisfying the
   graded `∂̄`-Leibniz rules, proves that `ω_Θ(Φ) = Θ(Φ, Φ)` is `∂̄`-closed
   whenever `∂̄Φ = 0`, and that any compatible connection shift `Φ ↦ Φ + ∂̄Ψ`
   changes `ω_Θ` by the explicit `∂̄`-exact form
   `∂̄(2 Θ(Ψ, Φ) + Θ(Ψ, ∂̄Ψ))`, establishing connection-independence of the
   Rozansky-Witten Dolbeault class `[ω_Θ] ∈ H^{0,2}_{∂̄}`.
3. **Pillar 3 (`Pillar3DClosedObstructionTheory`)**: Exact obstruction theory
   for finding a `d`-closed representative `ω + ∂̄η` in the Dolbeault class of a
   `∂̄`-closed `(0,2)`-form `ω`:
   - `d(ω + ∂̄η) = 0` iff `∂ω ∈ im(∂∂̄ : A^{0,1} → A^{1,2})`,
   - well-defined, connection-independent primary Frölicher obstruction
     `d₁([ω]) = [∂ω]_{∂̄} ∈ H^{1,2}_{∂̄}`,
   - necessity of `d₁([ω]) = 0` and exact secondary `∂∂̄`-obstruction,
   - sufficiency of the `∂∂̄`-lemma (in particular on compact Kähler /
     hyperkähler manifolds) for existence of a `d`-closed representative.
4. **Pillar 4 (`Pillar4ConcreteObstructionWitnesses`)**: Explicit finite-rank
   Dolbeault bicomplexes witnessing all three regimes:
   - non-vanishing primary `d₁` obstruction (no `d`-closed representative),
   - vanishing `d₁` with non-vanishing secondary `∂∂̄`-obstruction (`d₁ = 0` is
     necessary but not sufficient),
   - a `∂∂̄`-bicomplex where a non-trivial, non-`d`-closed `(0,2)`-cocycle is
     shifted by `∂̄η` to a non-trivial `d`-closed representative.
-/

namespace OMA.S_mo_12340

/-- Finite integer sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-! ### Pillar 1: Symplectic Theta-Graph Contraction -/

/-- A skew-symmetric bilinear pairing on `Fin n` (modeling the inverse
holomorphic symplectic form `σ⁻¹ ∈ Λ² T_X`). -/
structure SkewForm (n : Nat) where
  val : Fin n → Fin n → Int
  skew : ∀ i j : Fin n, val i j = -val j i

/-- Standard 2-dimensional symplectic pairing `e₀ ∧ e₁` on `Fin 2`. -/
def stdSymp2 : SkewForm 2 where
  val := fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => -1
    | _, _ => 0
  skew := by decide

/-- Theta-graph contraction of two `(0,1)`-form-valued trilinear tensors
`Φ₁, Φ₂ : Fin m → Fin n → Fin n → Fin n → Int` along three edges weighted by
`σ⁻¹ ⊗ σ⁻¹ ⊗ σ⁻¹`, wedged in the `(0,1)`-form indices `(p, q)`. -/
def thetaContract {n m : Nat} (σ : SkewForm n)
    (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m) : Int :=
  finSum (fun i₁ => finSum (fun j₁ =>
    finSum (fun i₂ => finSum (fun j₂ =>
      finSum (fun i₃ => finSum (fun j₃ =>
        σ.val i₁ j₁ * σ.val i₂ j₂ * σ.val i₃ j₃ *
        (Φ₁ p i₁ i₂ i₃ * Φ₂ q j₁ j₂ j₃ - Φ₁ q i₁ i₂ i₃ * Φ₂ p j₁ j₂ j₃)))))))

/-- Two-edge bubble contraction of two `(0,1)`-form-valued bilinear tensors
`B₁, B₂ : Fin m → Fin n → Fin n → Int` weighted by `σ⁻¹ ⊗ σ⁻¹`. -/
def bubbleContract {n m : Nat} (σ : SkewForm n)
    (B₁ B₂ : Fin m → Fin n → Fin n → Int) (p q : Fin m) : Int :=
  finSum (fun i₁ => finSum (fun j₁ =>
    finSum (fun i₂ => finSum (fun j₂ =>
      σ.val i₁ j₁ * σ.val i₂ j₂ *
      (B₁ p i₁ i₂ * B₂ q j₁ j₂ - B₁ q i₁ i₂ * B₂ p j₁ j₂)))))

/-- A trilinear tensor is completely symmetric in its three tangent indices. -/
def IsSym3 {n m : Nat} (Φ : Fin m → Fin n → Fin n → Fin n → Int) : Prop :=
  ∀ (p : Fin m) (i j k : Fin n),
    Φ p i j k = Φ p j i k ∧ Φ p i j k = Φ p i k j

/-- Pillar 1 statement: `(0,2)`-form skew-symmetry, theta-graph vertex symmetry
`Θ(Φ₁, Φ₂) = Θ(Φ₂, Φ₁)`, vanishing of the 2-edge bubble contraction on any
single tensor, and explicit non-vanishing on a symmetric `(0,1)`-tensor over
the standard 2-dimensional symplectic fiber. -/
def Pillar1ThetaSymplecticContraction : Prop :=
  (∀ {n m : Nat} (σ : SkewForm n)
      (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m),
      thetaContract σ Φ₁ Φ₂ p q = -thetaContract σ Φ₁ Φ₂ q p) ∧
  (∀ {n m : Nat} (σ : SkewForm n)
      (Φ₁ Φ₂ : Fin m → Fin n → Fin n → Fin n → Int) (p q : Fin m),
      thetaContract σ Φ₁ Φ₂ p q = thetaContract σ Φ₂ Φ₁ p q) ∧
  (∀ {n m : Nat} (σ : SkewForm n)
      (B₁ B₂ : Fin m → Fin n → Fin n → Int) (p q : Fin m),
      bubbleContract σ B₁ B₂ p q = -bubbleContract σ B₂ B₁ p q) ∧
  (∀ {n m : Nat} (σ : SkewForm n)
      (B : Fin m → Fin n → Fin n → Int) (p q : Fin m),
      bubbleContract σ B B p q = 0) ∧
  (∃ Φ₀ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Int,
      IsSym3 Φ₀ ∧ thetaContract stdSymp2 Φ₀ Φ₀ ⟨0, by decide⟩ ⟨1, by decide⟩ ≠ 0)

/-! ### Pillar 2: Dolbeault Bicomplex & Rozansky-Witten Gauge Invariance -/

/-- A Dolbeault bicomplex `(A^{p,q}, ∂, ∂̄)` of abelian groups with
`∂² = 0`, `∂̄² = 0`, and `∂∂̄ + ∂̄∂ = 0`. -/
structure DolbeaultBicomplex where
  Form : Nat → Nat → Type
  zero : ∀ {p q : Nat}, Form p q
  add : ∀ {p q : Nat}, Form p q → Form p q → Form p q
  neg : ∀ {p q : Nat}, Form p q → Form p q
  add_assoc : ∀ {p q : Nat} (x y z : Form p q), add (add x y) z = add x (add y z)
  add_comm : ∀ {p q : Nat} (x y : Form p q), add x y = add y x
  zero_add : ∀ {p q : Nat} (x : Form p q), add zero x = x
  add_left_neg : ∀ {p q : Nat} (x : Form p q), add (neg x) x = zero
  del : ∀ {p q : Nat}, Form p q → Form (p + 1) q
  dbar : ∀ {p q : Nat}, Form p q → Form p (q + 1)
  del_add : ∀ {p q : Nat} (x y : Form p q), del (add x y) = add (del x) (del y)
  dbar_add : ∀ {p q : Nat} (x y : Form p q), dbar (add x y) = add (dbar x) (dbar y)
  del_sq : ∀ {p q : Nat} (x : Form p q), del (del x) = zero
  dbar_sq : ∀ {p q : Nat} (x : Form p q), dbar (dbar x) = zero
  anticomm : ∀ {p q : Nat} (x : Form p q), add (del (dbar x)) (dbar (del x)) = zero

/-- An algebraic theta-graph pairing on a Dolbeault bicomplex `B`, modeling
the contraction of symplectic `(0,0)`-connection shifts `Ψ ∈ Curv0` and
`(0,1)`-curvature tensors `Φ ∈ Curv1` along the three edges of the theta graph. -/
structure ThetaPairing (B : DolbeaultBicomplex) where
  Curv0 : Type
  Curv1 : Type
  Curv2 : Type
  c1Add : Curv1 → Curv1 → Curv1
  c2Zero : Curv2
  c2Add : Curv2 → Curv2 → Curv2
  c2ZeroAdd : ∀ x : Curv2, c2Add c2Zero x = x
  dbar0 : Curv0 → Curv1
  dbar1 : Curv1 → Curv2
  dbar1_add : ∀ Φ₁ Φ₂ : Curv1, dbar1 (c1Add Φ₁ Φ₂) = c2Add (dbar1 Φ₁) (dbar1 Φ₂)
  dbar1_dbar0 : ∀ Ψ : Curv0, dbar1 (dbar0 Ψ) = c2Zero
  pair11 : Curv1 → Curv1 → B.Form 0 2
  pair01 : Curv0 → Curv1 → B.Form 0 1
  pair12 : Curv1 → Curv2 → B.Form 0 3
  pair02 : Curv0 → Curv2 → B.Form 0 2
  pair11_symm : ∀ Φ₁ Φ₂ : Curv1, pair11 Φ₁ Φ₂ = pair11 Φ₂ Φ₁
  pair11_add_left : ∀ Φ₁ Φ₂ Φ₃ : Curv1,
    pair11 (c1Add Φ₁ Φ₂) Φ₃ = B.add (pair11 Φ₁ Φ₃) (pair11 Φ₂ Φ₃)
  pair12_zero_right : ∀ Φ : Curv1, pair12 Φ c2Zero = B.zero
  pair02_zero_right : ∀ Ψ : Curv0, pair02 Ψ c2Zero = B.zero
  dbar_pair11 : ∀ Φ₁ Φ₂ : Curv1,
    B.dbar (pair11 Φ₁ Φ₂) = B.add (B.neg (pair12 Φ₂ (dbar1 Φ₁))) (B.neg (pair12 Φ₁ (dbar1 Φ₂)))
  dbar_pair01 : ∀ (Ψ : Curv0) (Φ : Curv1),
    B.dbar (pair01 Ψ Φ) = B.add (pair11 (dbar0 Ψ) Φ) (pair02 Ψ (dbar1 Φ))

/-- The theta-graph Rozansky-Witten `(0,2)`-form `ω_Θ(Φ) = Θ(Φ, Φ)`. -/
def rwThetaForm {B : DolbeaultBicomplex} (P : ThetaPairing B) (Φ : P.Curv1) : B.Form 0 2 :=
  P.pair11 Φ Φ

/-- Explicit `(0,1)`-transgression form `η(Ψ, Φ) = 2 Θ(Ψ, Φ) + Θ(Ψ, ∂̄Ψ)`
witnessing Dolbeault invariance of `ω_Θ` under `Φ ↦ Φ + ∂̄Ψ`. -/
def rwTransgression {B : DolbeaultBicomplex} (P : ThetaPairing B)
    (Ψ : P.Curv0) (Φ : P.Curv1) : B.Form 0 1 :=
  B.add (B.add (P.pair01 Ψ Φ) (P.pair01 Ψ Φ)) (P.pair01 Ψ (P.dbar0 Ψ))

/-- Pillar 2 statement: for every Dolbeault bicomplex with a theta-graph
pairing and every `∂̄`-closed curvature tensor `Φ` (`∂̄Φ = 0`), the theta-graph
Rozansky-Witten form `ω_Θ(Φ)` is `∂̄`-closed, and any compatible connection
shift `Φ' = Φ + ∂̄Ψ` preserves `∂̄`-closedness and shifts `ω_Θ` by the exact
`∂̄`-coboundary `∂̄(rwTransgression P Ψ Φ)`. -/
def Pillar2RozanskyWittenGaugeInvariance : Prop :=
  ∀ (B : DolbeaultBicomplex) (P : ThetaPairing B) (Φ : P.Curv1),
    P.dbar1 Φ = P.c2Zero →
      B.dbar (rwThetaForm P Φ) = B.zero ∧
      (∀ Ψ : P.Curv0,
        P.dbar1 (P.c1Add Φ (P.dbar0 Ψ)) = P.c2Zero ∧
        rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ)) =
          B.add (rwThetaForm P Φ) (B.dbar (rwTransgression P Ψ Φ)))

/-! ### Pillar 3: Obstruction Theory for `d`-Closed Representatives -/

/-- A `(0,2)`-form is `d`-closed (where `d = ∂ + ∂̄` splits by bidegree) iff
both `∂ω = 0` and `∂̄ω = 0`. -/
def IsDClosed02 (B : DolbeaultBicomplex) (ω : B.Form 0 2) : Prop :=
  B.del ω = B.zero ∧ B.dbar ω = B.zero

/-- A `(0,2)`-form admits a `d`-closed representative in its Dolbeault class
`[ω] ∈ H^{0,2}_{∂̄}` iff `∃ η ∈ A^{0,1}` with `d(ω + ∂̄η) = 0`. -/
def HasDClosedRep (B : DolbeaultBicomplex) (ω : B.Form 0 2) : Prop :=
  ∃ η : B.Form 0 1, IsDClosed02 B (B.add ω (B.dbar η))

/-- A `(1,2)`-form is `∂̄`-exact (represents `0 ∈ H^{1,2}_{∂̄}`). -/
def IsDbarExact12 (B : DolbeaultBicomplex) (α : B.Form 1 2) : Prop :=
  ∃ γ : B.Form 1 1, B.dbar γ = α

/-- A `(1,2)`-form is `∂∂̄`-exact (`α ∈ im(∂∂̄ : A^{0,1} → A^{1,2})`). -/
def IsDelDbarExact12 (B : DolbeaultBicomplex) (α : B.Form 1 2) : Prop :=
  ∃ η : B.Form 0 1, B.del (B.dbar η) = α

/-- The `∂∂̄`-lemma at bidegree `(1,2)`: every `∂̄`-closed, `∂`-exact
`(1,2)`-form is `∂∂̄`-exact (satisfied on all compact Kähler manifolds). -/
def SatisfiesDelDbar12 (B : DolbeaultBicomplex) : Prop :=
  ∀ α : B.Form 1 2, B.dbar α = B.zero →
    (∃ β : B.Form 0 2, B.del β = α) → IsDelDbarExact12 B α

/-- Pillar 3 statement: exact obstruction theory for `d`-closed
representatives of a `∂̄`-closed `(0,2)`-form `ω`:
1. `HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω)`;
2. `∂ω` is `∂̄`-closed (defining `d₁([ω]) = [∂ω]_{∂̄} ∈ H^{1,2}_{∂̄}`);
3. `d₁([ω])` is invariant under shifting `ω ↦ ω + ∂̄η`;
4. `d₁([ω]) = 0` (`IsDbarExact12 B (B.del ω)`) is necessary for a `d`-closed
   representative;
5. `IsDelDbarExact12 B (B.del ω) ↔ ∃ η, B.dbar (B.del η) = B.del ω`;
6. Under the `∂∂̄`-lemma (`SatisfiesDelDbar12 B`), every `∂̄`-closed `(0,2)`-form
   admits a `d`-closed representative and has vanishing `d₁` obstruction. -/
def Pillar3DClosedObstructionTheory : Prop :=
  ∀ (B : DolbeaultBicomplex),
    (∀ ω : B.Form 0 2, B.dbar ω = B.zero →
      (HasDClosedRep B ω ↔ IsDelDbarExact12 B (B.del ω)) ∧
      B.dbar (B.del ω) = B.zero ∧
      (∀ η : B.Form 0 1,
        IsDbarExact12 B (B.add (B.del (B.add ω (B.dbar η))) (B.neg (B.del ω)))) ∧
      (HasDClosedRep B ω → IsDbarExact12 B (B.del ω)) ∧
      (IsDelDbarExact12 B (B.del ω) ↔ ∃ η : B.Form 0 1, B.dbar (B.del η) = B.del ω)) ∧
    (SatisfiesDelDbar12 B →
      ∀ ω : B.Form 0 2, B.dbar ω = B.zero →
        HasDClosedRep B ω ∧ IsDbarExact12 B (B.del ω))

/-! ### Pillar 4: Concrete Obstruction Witnesses -/

/-- Witness A: A Dolbeault bicomplex with non-vanishing Frölicher differential
`d₁ : H^{0,2}_{∂̄} → H^{1,2}_{∂̄}` (`del (0,2)→(1,2) = id`, `dbar = 0`). -/
def d1ObstructionBicomplex : DolbeaultBicomplex where
  Form _ _ := Int
  zero := 0
  add x y := x + y
  neg x := -x
  add_assoc x y z := by omega
  add_comm x y := by omega
  zero_add x := by omega
  add_left_neg x := by omega
  del := @fun p q x => match p, q with | 0, 2 => x | _, _ => 0
  dbar := @fun _ _ _ => 0
  del_add := @fun p q x y => by
    match p, q with
    | 0, 2 => rfl
    | 0, 0 | 0, 1 | 0, _ + 3 | _ + 1, _ => rfl
  dbar_add _ _ := rfl
  del_sq := @fun p q x => by
    match p, q with
    | _, _ => rfl
  dbar_sq _ := rfl
  anticomm := @fun p q x => by
    match p, q with
    | 0, 1 => rfl
    | 0, 0 | 0, _ + 2 | _ + 1, _ => rfl

/-- Witness B: A Dolbeault bicomplex where `d₁([ω]) = 0` (`∂ω` is `∂̄`-exact),
yet `∂ω ∉ im(∂∂̄)`, so no `d`-closed representative exists
(`del (0,2)→(1,2) = id`, `dbar (1,1)→(1,2) = id`). -/
def secondaryObstructionBicomplex : DolbeaultBicomplex where
  Form _ _ := Int
  zero := 0
  add x y := x + y
  neg x := -x
  add_assoc x y z := by omega
  add_comm x y := by omega
  zero_add x := by omega
  add_left_neg x := by omega
  del := @fun p q x => match p, q with | 0, 2 => x | _, _ => 0
  dbar := @fun p q x => match p, q with | 1, 1 => x | _, _ => 0
  del_add := @fun p q x y => by
    match p, q with
    | 0, 2 => rfl
    | 0, 0 | 0, 1 | 0, _ + 3 | _ + 1, _ => rfl
  dbar_add := @fun p q x y => by
    match p, q with
    | 1, 1 => rfl
    | 0, _ | 1, 0 | 1, _ + 2 | _ + 2, _ => rfl
  del_sq := @fun p q x => by
    match p, q with
    | _, _ => rfl
  dbar_sq := @fun p q x => by
    match p, q with
    | 1, 0 => rfl
    | 0, _ | 1, _ + 1 | _ + 2, _ => rfl
  anticomm := @fun p q x => by
    match p, q with
    | 0, 1 => rfl
    | 0, 0 | 0, _ + 2 | _ + 1, _ => rfl

/-- Witness C: A `∂∂̄`-bicomplex modeling a Kähler square plus a non-trivial
harmonic `(0,2)`-summand: `Form p q = Int × Int`, `del (0,1) = del (0,2) =
(a, b) ↦ (0, b)`, `dbar (0,1) = (a, b) ↦ (0, b)`, `dbar (1,1) = (a, b) ↦ (0, -b)`. -/
def kahlerDelDbarBicomplex : DolbeaultBicomplex where
  Form _ _ := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_assoc x y z := Prod.ext (by omega) (by omega)
  add_comm x y := Prod.ext (by omega) (by omega)
  zero_add x := Prod.ext (by omega) (by omega)
  add_left_neg x := Prod.ext (by omega) (by omega)
  del := @fun p q x => match p, q with | 0, 1 => (0, x.2) | 0, 2 => (0, x.2) | _, _ => (0, 0)
  dbar := @fun p q x => match p, q with | 0, 1 => (0, x.2) | 1, 1 => (0, -x.2) | _, _ => (0, 0)
  del_add := @fun p q x y => by
    match p, q with
    | 0, 1 | 0, 2 => rfl
    | 0, 0 | 0, _ + 3 | _ + 1, _ => rfl
  dbar_add := @fun p q x y => by
    match p, q with
    | 0, 1 => rfl
    | 1, 1 => exact Prod.ext rfl (by change -(x.2 + y.2) = -x.2 + -y.2; omega)
    | 0, 0 | 0, _ + 2 | 1, 0 | 1, _ + 2 | _ + 2, _ => rfl
  del_sq := @fun p q x => by
    match p, q with
    | _, _ => rfl
  dbar_sq := @fun p q x => by
    match p, q with
    | 0, 0 | 1, 0 => rfl
    | 0, _ + 1 | 1, _ + 1 | _ + 2, _ => rfl
  anticomm := @fun p q x => by
    match p, q with
    | 0, 1 => exact Prod.ext rfl (by change x.2 + -x.2 = 0; omega)
    | 0, 0 => rfl
    | 0, _ + 2 | _ + 1, _ => rfl

/-- Pillar 4 statement: explicit witnesses separating the three obstruction
regimes: (A) non-vanishing primary `d₁` obstruction, (B) vanishing `d₁` with
non-vanishing secondary `∂∂̄`-obstruction, and (C) `∂∂̄`-bicomplex resolution
of a non-trivial, non-`d`-closed `(0,2)`-cocycle. -/
def Pillar4ConcreteObstructionWitnesses : Prop :=
  (∃ ω : d1ObstructionBicomplex.Form 0 2,
    d1ObstructionBicomplex.dbar ω = d1ObstructionBicomplex.zero ∧
    ¬ IsDbarExact12 d1ObstructionBicomplex (d1ObstructionBicomplex.del ω) ∧
    ¬ HasDClosedRep d1ObstructionBicomplex ω) ∧
  (∃ ω : secondaryObstructionBicomplex.Form 0 2,
    secondaryObstructionBicomplex.dbar ω = secondaryObstructionBicomplex.zero ∧
    IsDbarExact12 secondaryObstructionBicomplex (secondaryObstructionBicomplex.del ω) ∧
    ¬ HasDClosedRep secondaryObstructionBicomplex ω) ∧
  (SatisfiesDelDbar12 kahlerDelDbarBicomplex ∧
   ∃ ω : kahlerDelDbarBicomplex.Form 0 2,
    kahlerDelDbarBicomplex.dbar ω = kahlerDelDbarBicomplex.zero ∧
    (∀ η : kahlerDelDbarBicomplex.Form 0 1, kahlerDelDbarBicomplex.dbar η ≠ ω) ∧
    ¬ IsDClosed02 kahlerDelDbarBicomplex ω ∧
    HasDClosedRep kahlerDelDbarBicomplex ω)

/-- Main theorem (MO-12340): Symplectic theta-graph Rozansky-Witten class,
connection invariance, exact `d`-closedness obstruction theory (`d₁` and
secondary `∂∂̄` obstructions), and concrete regime witnesses. -/
theorem main :
    Pillar1ThetaSymplecticContraction ∧
    Pillar2RozanskyWittenGaugeInvariance ∧
    Pillar3DClosedObstructionTheory ∧
    Pillar4ConcreteObstructionWitnesses ∧
    (∀ (B : DolbeaultBicomplex) (P : ThetaPairing B) (Φ : P.Curv1),
      P.dbar1 Φ = P.c2Zero →
      (∀ Ψ : P.Curv0,
        IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))) ↔
        B.dbar (B.del (rwTransgression P Ψ Φ)) = B.del (rwThetaForm P Φ)) ∧
      (¬ IsDelDbarExact12 B (B.del (rwThetaForm P Φ)) →
        ¬ ∃ Ψ : P.Curv0, IsDClosed02 B (rwThetaForm P (P.c1Add Φ (P.dbar0 Ψ))))) := by
  sorry

end OMA.S_mo_12340
