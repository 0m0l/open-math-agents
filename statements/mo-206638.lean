import Mathlib

/-!
# MO 206638: Representations and K-theory of a finite group

Let `G` be a finite group and `V` a finite-dimensional complex representation of `G`.
The question compares two ways of producing a class over `BG`:

* `Φ(V) = [EG ×_G V → BG]`, the class of the associated vector bundle;
* `Ψ(V)`: choose a `G`-invariant Hermitian inner product on `V` and an orthonormal basis,
  getting a unitary representation `ρ_u : G → U(n)`; take the classifying map
  `Bρ_u : BG → BU(n) → BU` and its homotopy class in `[BG, BU] = K̃⁰(BG)`.

It asks whether `Ψ` makes sense (is independent of the choices) and whether `Ψ` is `Φ`
followed by the projection `K⁰(BG) → K̃⁰(BG)`, `ξ ↦ ξ - rank ξ`.

Under the identification of `[BG, BU(n)]` with rank-`n` bundles by classifying maps
(`f ↦ f^* γ_n`, with `γ_n = EU(n) ×_{U(n)} ℂⁿ` the universal bundle), the reduced class of a map
`f : BG → BU(n)` is `[f^* γ_n] - n`. So `Ψ = proj ∘ Φ` says exactly that the pullback of `γ_n`
along `Bρ_u` is isomorphic, as a complex vector bundle, to `EG ×_G V`. That is what we state,
together with the well-definedness of both maps.

## Model

* A representation of `G` on `ℂⁿ` is a hom `ρ : G →* GL_n(ℂ)` (`V ≅ ℂⁿ` after choosing a basis).
* `EH → BH` is Milnor's infinite join construction for a topological group `H`: points of `EH`
  are formal sums `Σ tᵢ xᵢ` (`tᵢ ≥ 0`, finitely many nonzero, `Σ tᵢ = 1`, `xᵢ ∈ H`, with `xᵢ`
  forgotten where `tᵢ = 0`), with Milnor's strong topology (the coarsest one making every `tᵢ`
  continuous and every `xᵢ` continuous on `{tᵢ > 0}`); `H` acts by left multiplication and
  `BH = EH / H` carries the quotient topology. `B` is functorial for homomorphisms.
* The associated bundle `EH ×_H ℂⁿ` is the quotient of `EH × ℂⁿ` by `(e, v) ~ (h e, ρ(h) v)`,
  with the quotient topology, projection to `BH`, and fibre parametrisations
  `v ↦ [(e, v)]` (these fix the linear structure of every fibre).
* A complex vector bundle structure means: every point of the base lies in the base set of a
  local trivialisation (Mathlib's `Bundle.Trivialization`) that is `ℂ`-linear on fibres.
* `U(n)` is `Matrix.unitaryGroup (Fin n) ℂ` with the subspace topology of matrices.
-/

namespace OMA.S_mo_206638

open scoped Matrix ComplexOrder

/-! ### 1. Representations, invariant Hermitian forms, orthonormal bases -/

/-- A complex representation of `G` on `ℂⁿ`. -/
abbrev Rep (G : Type) [Group G] (n : ℕ) : Type :=
  G →* Matrix.GeneralLinearGroup (Fin n) ℂ

/-- `ρ` and `σ` are isomorphic representations: an invertible matrix intertwines them. -/
def RepIso {G : Type} [Group G] {n : ℕ} (ρ σ : Rep G n) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin n) ℂ,
    ∀ g : G, (A : Matrix (Fin n) (Fin n) ℂ) * (ρ g : Matrix (Fin n) (Fin n) ℂ) =
      (σ g : Matrix (Fin n) (Fin n) ℂ) * (A : Matrix (Fin n) (Fin n) ℂ)

/-- A `G`-invariant positive-definite Hermitian form `⟪v, w⟫ = vᴴ M w` on `ℂⁿ`. -/
structure InvHermForm {G : Type} [Group G] {n : ℕ} (ρ : Rep G n) where
  mat : Matrix (Fin n) (Fin n) ℂ
  posDef : mat.PosDef
  invariant : ∀ g : G,
    (ρ g : Matrix (Fin n) (Fin n) ℂ)ᴴ * mat * (ρ g : Matrix (Fin n) (Fin n) ℂ) = mat

/-- An orthonormal basis for the form `M`: the invertible matrix `B` whose columns are the basis
vectors, so `Bᴴ M B = 1`. -/
structure OrthonormalBasis' {G : Type} [Group G] {n : ℕ} {ρ : Rep G n} (M : InvHermForm ρ) where
  basis : Matrix.GeneralLinearGroup (Fin n) ℂ
  orthonormal : (basis : Matrix (Fin n) (Fin n) ℂ)ᴴ * M.mat * (basis : Matrix (Fin n) (Fin n) ℂ) = 1

/-- The matrices of `ρ` in an orthonormal basis `B`: `g ↦ B⁻¹ ρ(g) B`, a unitary representation
`G →* U(n)`. -/
def toUnitary {G : Type} [Group G] {n : ℕ} {ρ : Rep G n} {M : InvHermForm ρ}
    (B : OrthonormalBasis' M) : G →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun g :=
    ⟨((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (ρ g : Matrix (Fin n) (Fin n) ℂ) * (B.basis : Matrix (Fin n) (Fin n) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff']
      set Bi : Matrix (Fin n) (Fin n) ℂ :=
        ((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      set Bm : Matrix (Fin n) (Fin n) ℂ := (B.basis : Matrix (Fin n) (Fin n) ℂ)
      set R : Matrix (Fin n) (Fin n) ℂ := (ρ g : Matrix (Fin n) (Fin n) ℂ)
      have h1 : Bm * Bi = 1 := by simp [Bm, Bi]
      have hM : Biᴴ * Bi = M.mat := by
        have h2 : Biᴴ * Bmᴴ = 1 := by rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
        calc Biᴴ * Bi = Biᴴ * (Bmᴴ * M.mat * Bm) * Bi := by rw [B.orthonormal, Matrix.mul_one]
          _ = (Biᴴ * Bmᴴ) * M.mat * (Bm * Bi) := by simp only [Matrix.mul_assoc]
          _ = M.mat := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
      calc star (Bi * R * Bm) * (Bi * R * Bm)
          = Bmᴴ * (Rᴴ * (Biᴴ * Bi) * R) * Bm := by
            rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hM, M.invariant g, B.orthonormal]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' := fun g h => by
    apply Subtype.ext
    simp only [map_mul, Units.val_mul, Submonoid.coe_mul]
    have h1 : ((B.basis : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ((B.basis⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      simp
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((B.basis : Matrix.GeneralLinearGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ), h1, Matrix.one_mul]

/-! ### 2. Milnor's universal bundle `EH → BH` -/

/-- Formal sums `Σ tᵢ xᵢ` for Milnor's infinite join. -/
structure MilnorRaw (H : Type) where
  weight : ℕ →₀ ℝ
  nonneg : ∀ i, 0 ≤ weight i
  sum_one : weight.sum (fun _ r => r) = 1
  coord : ℕ → H

/-- Same weights, and the same coordinates wherever the weight is nonzero. -/
def milnorRawSetoid (H : Type) : Setoid (MilnorRaw H) where
  r p q := p.weight = q.weight ∧ ∀ i, p.weight i ≠ 0 → p.coord i = q.coord i
  iseqv :=
    ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩,
     fun ⟨hw, hc⟩ => ⟨hw.symm, fun i hi => (hc i (by rwa [hw])).symm⟩,
     fun ⟨hw1, hc1⟩ ⟨hw2, hc2⟩ =>
       ⟨hw1.trans hw2, fun i hi => (hc1 i hi).trans (hc2 i (by rwa [← hw1]))⟩⟩

/-- Milnor's total space `EH`. -/
def MilnorE (H : Type) : Type := Quotient (milnorRawSetoid H)

/-- The weight `tᵢ : EH → ℝ`. -/
def milnorWeight {H : Type} (i : ℕ) (e : MilnorE H) : ℝ :=
  Quotient.lift (s := milnorRawSetoid H) (fun p : MilnorRaw H => p.weight i) (fun _ _ h => by rw [h.1]) e

/-- The coordinate `xᵢ`, as `some xᵢ` where `tᵢ ≠ 0` and `none` where `tᵢ = 0`. -/
noncomputable def milnorCoordOpt {H : Type} (i : ℕ) (e : MilnorE H) : Option H :=
  Quotient.lift (s := milnorRawSetoid H)
    (fun p : MilnorRaw H => if p.weight i ≠ 0 then some (p.coord i) else none)
    (fun a b h => by
      by_cases ha : a.weight i ≠ 0
      · have hb : b.weight i ≠ 0 := by rwa [← h.1]
        simp only [ha, hb, if_true, ne_eq, not_false_eq_true, h.2 i ha]
      · have hb : ¬ b.weight i ≠ 0 := by rwa [← h.1]
        simp only [ha, hb, if_false])
    e

/-- The topology on `Option H` whose open sets are `Set.univ` and the sets `some '' U` with
`U ⊆ H` open. A map `f : X → Option H` is continuous for it iff `{x | ∃ h ∈ U, f x = some h}`
is open for every open `U`; for `f = milnorCoordOpt i` this says that `xᵢ` is continuous on
the open set `{tᵢ > 0}`. -/
def optCoordTop (H : Type) [TopologicalSpace H] : TopologicalSpace (Option H) where
  IsOpen s := s = Set.univ ∨ ∃ U : Set H, IsOpen U ∧ s = some '' U
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | ⟨U, hU, rfl⟩
    · simpa using ht
    · rcases ht with rfl | ⟨V, hV, rfl⟩
      · right; exact ⟨U, hU, by simp⟩
      · right
        refine ⟨U ∩ V, hU.inter hV, ?_⟩
        ext x
        cases x <;> simp
  isOpen_sUnion S hS := by
    by_cases hu : Set.univ ∈ S
    · left
      ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      exact ⟨Set.univ, hu, trivial⟩
    · right
      refine ⟨⋃ (s : Set (Option H)) (_ : s ∈ S), { h : H | some h ∈ s }, ?_, ?_⟩
      · refine isOpen_biUnion fun s hs => ?_
        rcases hS s hs with rfl | ⟨U, hU, rfl⟩
        · exact (hu hs).elim
        · convert hU using 1
          ext h
          simp
      · ext x
        cases x with
        | none =>
          simp only [Set.mem_sUnion, Set.mem_image, reduceCtorEq, and_false, exists_false,
            iff_false, not_exists, not_and]
          intro s hs hnone
          rcases hS s hs with rfl | ⟨U, _, rfl⟩
          · exact hu hs
          · simp at hnone
        | some h =>
          simp

/-- Milnor's strong topology on `EH`: the coarsest topology making every weight `tᵢ`
continuous and every coordinate `xᵢ` continuous on `{tᵢ > 0}`. -/
noncomputable instance instTopologicalSpaceMilnorE (H : Type) [TopologicalSpace H] :
    TopologicalSpace (MilnorE H) :=
  (⨅ i : ℕ, TopologicalSpace.induced (milnorWeight i) inferInstance) ⊓
  (⨅ i : ℕ, TopologicalSpace.induced (milnorCoordOpt i) (optCoordTop H))

/-- Left action of `H` on `EH`: `h · Σ tᵢ xᵢ = Σ tᵢ (h xᵢ)`. -/
def milnorAct {H : Type} [Group H] (h : H) (e : MilnorE H) : MilnorE H :=
  Quotient.lift (s := milnorRawSetoid H)
    (fun p : MilnorRaw H => Quotient.mk (milnorRawSetoid H)
      ⟨p.weight, p.nonneg, p.sum_one, fun i => h * p.coord i⟩)
    (fun a b hab => Quotient.sound ⟨hab.1, fun i hi => by simp only [hab.2 i hi]⟩)
    e

/-- Orbits of the `H`-action on `EH`. -/
def milnorBaseSetoid (H : Type) [Group H] : Setoid (MilnorE H) where
  r e₁ e₂ := ∃ h : H, milnorAct h e₁ = e₂
  iseqv := by
    refine ⟨fun e => ⟨1, ?_⟩, fun {x y} hxy => ?_, fun {x y z} hxy hyz => ?_⟩
    · induction e using Quotient.ind with
      | _ p => exact Quotient.sound ⟨rfl, fun i _ => one_mul _⟩
    · obtain ⟨h, rfl⟩ := hxy
      refine ⟨h⁻¹, ?_⟩
      induction x using Quotient.ind with
      | _ p => exact Quotient.sound ⟨rfl, fun i _ => inv_mul_cancel_left _ _⟩
    · obtain ⟨h1, rfl⟩ := hxy
      obtain ⟨h2, rfl⟩ := hyz
      refine ⟨h2 * h1, ?_⟩
      induction x using Quotient.ind with
      | _ p => exact Quotient.sound ⟨rfl, fun i _ => mul_assoc _ _ _⟩

/-- Milnor's classifying space `BH = EH / H`, with the quotient topology. -/
def MilnorB (H : Type) [Group H] : Type := Quotient (milnorBaseSetoid H)

noncomputable instance instTopologicalSpaceMilnorB (H : Type) [Group H] [TopologicalSpace H] :
    TopologicalSpace (MilnorB H) :=
  instTopologicalSpaceQuotient

/-- `Eρ : EG → EH`, `Σ tᵢ xᵢ ↦ Σ tᵢ ρ(xᵢ)`, for a homomorphism `ρ : G →* H`. -/
def milnorEMap {G H : Type} [Group G] [Group H] (ρ : G →* H) (e : MilnorE G) : MilnorE H :=
  Quotient.lift (s := milnorRawSetoid G)
    (fun p : MilnorRaw G => Quotient.mk (milnorRawSetoid H)
      ⟨p.weight, p.nonneg, p.sum_one, fun i => ρ (p.coord i)⟩)
    (fun a b hab => Quotient.sound ⟨hab.1, fun i hi => by simp only [hab.2 i hi]⟩)
    e

/-- The classifying map `Bρ : BG → BH` of a homomorphism `ρ : G →* H`. -/
def milnorBMap {G H : Type} [Group G] [Group H] (ρ : G →* H) (b : MilnorB G) : MilnorB H :=
  Quotient.lift (s := milnorBaseSetoid G)
    (fun e => Quotient.mk (milnorBaseSetoid H) (milnorEMap ρ e))
    (fun e₁ e₂ ⟨g, hg⟩ => Quotient.sound ⟨ρ g, by
      subst hg
      induction e₁ using Quotient.ind with
      | _ p => exact Quotient.sound ⟨rfl, fun i _ => (map_mul ρ g (p.coord i)).symm⟩⟩)
    b

/-! ### 3. Associated bundles `EH ×_H ℂⁿ → BH` -/

/-- `(e, v) ~ (h · e, ρ(h) v)`. -/
def assocSetoid {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Setoid (MilnorE H × (Fin n → ℂ)) where
  r p q := ∃ h : H, milnorAct h p.1 = q.1 ∧ (ρ h : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.2 = q.2
  iseqv := by
    refine ⟨fun p => ⟨1, ?_, by simp⟩, fun {p q} hpq => ?_, fun {p q r} hpq hqr => ?_⟩
    · obtain ⟨e, v⟩ := p
      induction e using Quotient.ind with
      | _ x => exact Quotient.sound ⟨rfl, fun i _ => one_mul _⟩
    · obtain ⟨h, h1, h2⟩ := hpq
      refine ⟨h⁻¹, ?_, ?_⟩
      · rw [← h1]
        obtain ⟨e, v⟩ := p
        induction e using Quotient.ind with
        | _ x => exact Quotient.sound ⟨rfl, fun i _ => inv_mul_cancel_left _ _⟩
      · rw [← h2, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
    · obtain ⟨h, h1, h2⟩ := hpq
      obtain ⟨k, k1, k2⟩ := hqr
      refine ⟨k * h, ?_, ?_⟩
      · rw [← k1, ← h1]
        obtain ⟨e, v⟩ := p
        induction e using Quotient.ind with
        | _ x => exact Quotient.sound ⟨rfl, fun i _ => mul_assoc _ _ _⟩
      · rw [← k2, ← h2, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul]

/-- The total space `EH ×_H ℂⁿ` (quotient topology). -/
def Assoc {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Type :=
  Quotient (assocSetoid ρ)

noncomputable instance instTopologicalSpaceAssoc {H : Type} [Group H] [TopologicalSpace H] {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ) : TopologicalSpace (Assoc ρ) :=
  instTopologicalSpaceQuotient

/-- The class `[(e, v)]`; for fixed `e` this parametrises the fibre over `[e]` linearly. -/
def assocMk {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ)
    (e : MilnorE H) (v : Fin n → ℂ) : Assoc ρ :=
  Quotient.mk (assocSetoid ρ) (e, v)

/-- The projection `EH ×_H ℂⁿ → BH`, `[(e, v)] ↦ [e]`. -/
def assocProj {H : Type} [Group H] {n : ℕ} (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Assoc ρ → MilnorB H :=
  Quotient.lift (s := assocSetoid ρ) (fun p => Quotient.mk (milnorBaseSetoid H) p.1)
    (fun _ _ ⟨h, h1, _⟩ => Quotient.sound ⟨h, h1⟩)

/-- `EH ×_H ℂⁿ → BH` is a complex vector bundle of rank `n`, with the linear structure on the
fibres given by the parametrisations `v ↦ [(e, v)]`: every point of `BH` lies in the base set
of a local trivialisation that is `ℂ`-linear on fibres. -/
def IsComplexVectorBundle {H : Type} [Group H] [TopologicalSpace H] {n : ℕ}
    (ρ : H →* Matrix.GeneralLinearGroup (Fin n) ℂ) : Prop :=
  ∀ b : MilnorB H, ∃ t : Bundle.Trivialization (Fin n → ℂ) (assocProj ρ),
    b ∈ t.baseSet ∧
    ∀ e : MilnorE H, Quotient.mk (milnorBaseSetoid H) e ∈ t.baseSet →
      IsLinearMap ℂ (fun v : Fin n → ℂ => (t (assocMk ρ e v)).2)

/-- The standard representation of `U(n)` on `ℂⁿ`. -/
def unitaryStd (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
  Unitary.toUnits

/-- The total space `{(x, z) | f x = π z}` of the pullback bundle `f^* Z`, with the subspace
topology of `X × Z`. -/
abbrev PullbackTotal {X Y Z : Type} (f : X → Y) (π : Z → Y) : Type :=
  { p : X × Z // f p.1 = π p.2 }

/-- `f` and `g` are homotopic: there is a continuous `F : [0, 1] × X → Y` from `f` to `g`. -/
def Homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y) : Prop :=
  ∃ F : unitInterval × X → Y, Continuous F ∧ (∀ x, F (0, x) = f x) ∧ ∀ x, F (1, x) = g x

/-! ### Main theorem -/

/-- **MO 206638.** For a finite group `G` (discrete):
1. (`Φ` is defined) `EG ×_G ℂⁿ → BG` is a complex vector bundle for every representation, and so
   is the universal bundle `γ_n = EU(n) ×_{U(n)} ℂⁿ → BU(n)`.
2. (`Ψ` is defined) every representation has an invariant Hermitian form and an orthonormal basis;
   and for isomorphic representations `ρ ≅ σ` (in particular `σ = ρ`) and any choices of forms
   and orthonormal bases, the classifying maps `Bρ_u, Bσ_u : BG → BU(n)` are homotopic.
3. (`Ψ = proj ∘ Φ`) for any choice, the pullback `(Bρ_u)^* γ_n` is isomorphic to `EG ×_G ℂⁿ`:
   a homeomorphism of total spaces over `BG` that is `ℂ`-linear on fibres. -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G],
    (∀ (n : ℕ) (ρ : Rep G n), IsComplexVectorBundle ρ) ∧
    (∀ n : ℕ, IsComplexVectorBundle (unitaryStd n)) ∧
    (∀ (n : ℕ) (ρ : Rep G n), ∃ M : InvHermForm ρ, Nonempty (OrthonormalBasis' M)) ∧
    (∀ (n : ℕ) (ρ σ : Rep G n), RepIso ρ σ →
      ∀ (M : InvHermForm ρ) (B : OrthonormalBasis' M) (M' : InvHermForm σ)
        (B' : OrthonormalBasis' M'),
        Homotopic (milnorBMap (toUnitary B)) (milnorBMap (toUnitary B'))) ∧
    (∀ (n : ℕ) (ρ : Rep G n) (M : InvHermForm ρ) (B : OrthonormalBasis' M),
      ∃ Θ : PullbackTotal (milnorBMap (toUnitary B)) (assocProj (unitaryStd n)) ≃ₜ Assoc ρ,
        (∀ p, assocProj ρ (Θ p) = p.1.1) ∧
        ∀ (e : MilnorE G) (e' : MilnorE (Matrix.unitaryGroup (Fin n) ℂ))
          (h : milnorBMap (toUnitary B) (Quotient.mk (milnorBaseSetoid G) e) =
            Quotient.mk (milnorBaseSetoid _) e'),
          ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ), ∀ v : Fin n → ℂ,
            Θ ⟨(Quotient.mk (milnorBaseSetoid G) e, assocMk (unitaryStd n) e' v), h⟩ =
              assocMk ρ e (L v)) := by sorry

end OMA.S_mo_206638
