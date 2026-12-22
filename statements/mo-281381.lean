import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Instances.Matrix

/-!
# A question of Jacquet-Rallis on self-contragredient representation

Source: https://mathoverflow.net/questions/281381

Let `F` be a `p`-adic field and `n` a positive integer. Let
`H_0 = { diag(a, a) : a ∈ GL_n(F) } ⊂ GL_{2n}(F)`. Given an irreducible smooth complex
representation `π` of `GL_{2n}(F)` with `Hom_{H_0}(π, 1) ≠ 0`, must `π` be
self-contragredient?
-/

namespace OMA.S_mo_281381

noncomputable section

/-- Canonical index equivalence identifying `Fin n ⊕ Fin n` with `Fin (2 * n)`, sending
the first summand to `{0, ..., n - 1}` and the second summand to `{n, ..., 2n - 1}`. -/
def blockIndexEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul n).symm)

/-- The `2n × 2n` block diagonal matrix `diag(a, a)` formed from an `n × n` matrix `a`. -/
def diagBlockMatrix (F : Type) [Zero F] (n : ℕ)
    (a : Matrix (Fin n) (Fin n) F) : Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  Matrix.reindex (blockIndexEquiv n) (blockIndexEquiv n) (Matrix.fromBlocks a 0 0 a)

/-- Multiplicative homomorphism `a ↦ diag(a, a)` from `M_n(F)` to `M_{2n}(F)`. -/
def diagBlockMonoidHom (F : Type) [CommSemiring F] (n : ℕ) :
    Matrix (Fin n) (Fin n) F →* Matrix (Fin (2 * n)) (Fin (2 * n)) F where
  toFun := diagBlockMatrix F n
  map_one' :=
    (congrArg (Matrix.reindex (blockIndexEquiv n) (blockIndexEquiv n))
      (Matrix.fromBlocks_one (l := Fin n) (m := Fin n) (α := F))).trans
      (Matrix.reindexAlgEquiv F F (blockIndexEquiv n)).map_one
  map_mul' a b :=
    ((congrArg (Matrix.reindex (blockIndexEquiv n) (blockIndexEquiv n))
      ((Matrix.ext fun i j =>
        match i, j with
        | Sum.inl i₁, Sum.inl j₁ =>
            (add_zero ((a * b) i₁ j₁)).symm.trans
              (congrArg ((a * b) i₁ j₁ + ·)
                (congrFun (congrFun
                  (zero_mul (0 : Matrix (Fin n) (Fin n) F)).symm i₁) j₁))
        | Sum.inl i₁, Sum.inr j₂ =>
            (add_zero (0 : F)).symm.trans
              (congrArg₂ (· + ·)
                (congrFun (congrFun (mul_zero a).symm i₁) j₂)
                (congrFun (congrFun (zero_mul b).symm i₁) j₂))
        | Sum.inr i₂, Sum.inl j₁ =>
            (add_zero (0 : F)).symm.trans
              (congrArg₂ (· + ·)
                (congrFun (congrFun (zero_mul b).symm i₂) j₁)
                (congrFun (congrFun (mul_zero a).symm i₂) j₁))
        | Sum.inr i₂, Sum.inr j₂ =>
            (zero_add ((a * b) i₂ j₂)).symm.trans
              (congrArg (· + (a * b) i₂ j₂)
                (congrFun (congrFun
                  (zero_mul (0 : Matrix (Fin n) (Fin n) F)).symm i₂) j₂))).trans
        (Matrix.fromBlocks_multiply a (0 : Matrix (Fin n) (Fin n) F)
          (0 : Matrix (Fin n) (Fin n) F) a b 0 0 b).symm)).trans
      ((Matrix.reindexAlgEquiv F F (blockIndexEquiv n)).map_mul
        (Matrix.fromBlocks a 0 0 a) (Matrix.fromBlocks b 0 0 b)))

/-- Diagonal block embedding `a ↦ diag(a, a)` of `GL_n(F)` into `GL_{2n}(F)`. -/
def diagEmbed (F : Type) [Field F] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n) F →* Matrix.GeneralLinearGroup (Fin (2 * n)) F :=
  Units.map (diagBlockMonoidHom F n)

/-- The diagonal subgroup `H_0 = { diag(a, a) : a ∈ GL_n(F) } ≤ GL_{2n}(F)`. -/
def diagSubgroup (F : Type) [Field F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * n)) F) :=
  (diagEmbed F n).range

/-- A complex representation `(π, V)` of a topological group `G` is smooth if every vector
in `V` has open stabilizer in `G`. -/
def IsSmoothRep {G V : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (π : G →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ v : V, IsOpen {g : G | π g v = v}

/-- A complex representation `(π, V)` of a group `G` is irreducible if `V` is nontrivial and
has no `G`-invariant `ℂ`-subspaces other than `⊥` and `⊤`. -/
def IsIrreducibleRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧
    ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤

/-- The space `Hom_H(π, 1)` of `H`-invariant complex linear forms on `V`. -/
def invariantLinearForms {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (H : Subgroup G) (π : G →* (V →ₗ[ℂ] V)) : Submodule ℂ (V →ₗ[ℂ] ℂ) where
  carrier := {Λ : V →ₗ[ℂ] ℂ | ∀ h ∈ H, ∀ v : V, Λ (π h v) = Λ v}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ h hh v := congrArg₂ (· + ·) (h₁ h hh v) (h₂ h hh v)
  smul_mem' c {_} hΛ h hh v := congrArg (c • ·) (hΛ h hh v)

/-- The algebraic dual action `(g · φ)(v) = φ(π(g⁻¹) v)` on `V →ₗ[ℂ] ℂ`. -/
def dualRep {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) : G →* ((V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) where
  toFun g :=
    { toFun := fun φ => φ.comp (π g⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => LinearMap.ext fun v =>
    congrArg φ (congrArg (fun f : V →ₗ[ℂ] V => f v)
      ((congrArg π inv_one).trans π.map_one))
  map_mul' g₁ g₂ := LinearMap.ext fun φ => LinearMap.ext fun v =>
    congrArg φ (congrArg (fun f : V →ₗ[ℂ] V => f v)
      ((congrArg π (mul_inv_rev g₁ g₂)).trans (π.map_mul g₂⁻¹ g₁⁻¹)))

/-- The underlying subspace `Ṽ` of the contragredient representation, consisting of all
smooth linear forms on `V` (those with open stabilizer in `G`). -/
def smoothDual {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : G →* (V →ₗ[ℂ] V)) : Submodule ℂ (V →ₗ[ℂ] ℂ) where
  carrier := {φ : V →ₗ[ℂ] ℂ | IsOpen {g : G | dualRep π g φ = φ}}
  zero_mem' :=
    @Eq.ndrec (Set G) Set.univ IsOpen isOpen_univ
      {g : G | dualRep π g 0 = 0}
      (Set.eq_univ_of_forall fun g => (dualRep π g).map_zero).symm
  add_mem' {φ₁ φ₂} h₁ h₂ := isOpen_iff_forall_mem_open.mpr fun s hs =>
    ⟨(s * ·) '' ({g : G | dualRep π g φ₁ = φ₁} ∩ {g : G | dualRep π g φ₂ = φ₂}),
      fun _ ⟨u, ⟨hu₁, hu₂⟩, hsu⟩ => hsu ▸
        (((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f (φ₁ + φ₂))
          ((dualRep π).map_mul s u)).trans
          (congrArg (dualRep π s)
            (((dualRep π u).map_add φ₁ φ₂).trans (congrArg₂ (· + ·) hu₁ hu₂)))).trans hs),
      isOpenMap_mul_left s _ (h₁.inter h₂),
      ⟨1, ⟨congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ₁) (dualRep π).map_one,
        congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ₂) (dualRep π).map_one⟩,
        mul_one s⟩⟩
  smul_mem' c {φ} hφ := isOpen_iff_forall_mem_open.mpr fun s hs =>
    ⟨(s * ·) '' {g : G | dualRep π g φ = φ},
      fun _ ⟨u, hu, hsu⟩ => hsu ▸
        (((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f (c • φ))
          ((dualRep π).map_mul s u)).trans
          (congrArg (dualRep π s)
            (((dualRep π u).map_smul c φ).trans (congrArg (c • ·) hu)))).trans hs),
      isOpenMap_mul_left s _ hφ,
      ⟨1, congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ) (dualRep π).map_one,
        mul_one s⟩⟩

/-- The contragredient (smooth dual) representation `π̃` of `G` on `smoothDual π`. -/
def contragredientRep {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : G →* (V →ₗ[ℂ] V)) :
    G →* (smoothDual π →ₗ[ℂ] smoothDual π) where
  toFun g :=
    { toFun := fun φ =>
        ⟨dualRep π g φ.1,
          @Eq.ndrec (Set G) {x : G | dualRep π (g⁻¹ * x * g) φ.1 = φ.1} IsOpen
            (φ.2.preimage
              (show Continuous fun x : G => g⁻¹ * x * g from
                (continuous_const.mul continuous_id).mul continuous_const))
            {x : G | dualRep π x (dualRep π g φ.1) = dualRep π g φ.1}
            (Set.ext fun x =>
              ⟨fun (hx : dualRep π (g⁻¹ * x * g) φ.1 = φ.1) =>
                (((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ.1)
                  ((dualRep π).map_mul x g)).symm.trans
                  (congrArg (fun k : G => dualRep π k φ.1)
                    ((congrArg (· * g) (mul_inv_cancel_left g x).symm).trans
                      (mul_assoc g (g⁻¹ * x) g)))).trans
                  ((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ.1)
                    ((dualRep π).map_mul g (g⁻¹ * x * g))).trans
                    (congrArg (dualRep π g) hx))),
              fun (hx : dualRep π x (dualRep π g φ.1) = dualRep π g φ.1) =>
                (((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ.1)
                  ((dualRep π).map_mul (g⁻¹ * x) g)).trans
                  (congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f (dualRep π g φ.1))
                    ((dualRep π).map_mul g⁻¹ x))).trans
                  ((congrArg (dualRep π g⁻¹) hx).trans
                    (((congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ.1)
                      ((dualRep π).map_mul g⁻¹ g)).symm.trans
                      (congrArg (fun k : G => dualRep π k φ.1) (inv_mul_cancel g))).trans
                      (congrArg (fun f : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ) => f φ.1)
                        (dualRep π).map_one))))⟩)⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  map_one' := LinearMap.ext fun φ => Subtype.ext
    (congrArg (fun f => f φ.1) (dualRep π).map_one)
  map_mul' g₁ g₂ := LinearMap.ext fun φ => Subtype.ext
    (congrArg (fun f => f φ.1) ((dualRep π).map_mul g₁ g₂))

/-- A representation `π` of `G` is self-contragredient if it is isomorphic as a
`G`-representation to its contragredient `contragredientRep π`. -/
def IsSelfContragredient {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module ℂ V] (π : G →* (V →ₗ[ℂ] V)) : Prop :=
  ∃ T : V ≃ₗ[ℂ] smoothDual π, ∀ (g : G) (v : V), T (π g v) = contragredientRep π g (T v)

/-- Question of Jacquet and Rallis (1996, p. 67): for every `p`-adic field `F`, every positive
integer `n`, and every irreducible smooth complex representation `π` of `GL_{2n}(F)`, does
`Hom_{H_0}(π, 1) ≠ 0` imply that `π` is self-contragredient? -/
theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)]
      (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
      [Algebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] [IsModuleTopology ℚ_[p] F]
      (n : ℕ), 0 < n →
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
        (π : Matrix.GeneralLinearGroup (Fin (2 * n)) F →* (V →ₗ[ℂ] V)),
        IsSmoothRep π →
        IsIrreducibleRep π →
        Nontrivial (invariantLinearForms (diagSubgroup F n) π) →
        IsSelfContragredient π := by
  sorry

end

end OMA.S_mo_281381
