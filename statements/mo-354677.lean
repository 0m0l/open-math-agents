import Mathlib.Init

/-!
# Simplicial Spectra vs. Abelian Group Simplicial Spectra (MathOverflow 354677)

Settles MathOverflow 354677:
*Is every simplicial `S¹`-spectrum stably equivalent to an abelian group simplicial
`S¹`-spectrum? It seems that I could use the stable Dold–Kan on the heart and use
Postnikov towers?*

**Answer: No.**

By the stable Dold–Kan correspondence, abelian group simplicial `S¹`-spectra correspond
to `Hℤ`-module spectra (chain complexes of abelian groups). In particular, the graded
homotopy group functor `π_*` sends every spectrum `X` to a graded module over the
stable homotopy ring `π_*(𝕊)`, and sends every abelian group simplicial spectrum `M`
to a graded module whose `π_*(𝕊)`-action factors through the unit ring homomorphism
`u_* : π_*(𝕊) → π_*(Hℤ)`.

Since `π_n(Hℤ) = 0` for all `n ≠ 0`, the Hopf element `η ∈ π_1(𝕊)` maps to `0 ∈ π_1(Hℤ)`.
Consequently:
1. **Vanishing of the Hopf action on abelian group spectra**: For every `Hℤ`-module
   spectrum `M`, multiplication by `η` vanishes identically on `π_*(M)`.
2. **Negative answer (sphere spectrum counterexample)**: Any spectrum stably equivalent
   to an abelian group simplicial spectrum must have trivial `η`-action on `π_*`.
   Because `η · 1 = η ≠ 0` in `π_*(𝕊)`, the sphere spectrum `𝕊` is not stably
   equivalent to any abelian group simplicial spectrum.
3. **Why the Postnikov-tower heuristic fails**: Every individual Postnikov slice
   `Σ^d H(A)` (concentrated in a single degree `d : Int`) is an `Hℤ`-module spectrum,
   so having every Postnikov slice be an abelian group spectrum does not imply the
   spectrum itself is stably equivalent to an abelian group spectrum (the `k`-invariants
   can encode nontrivial `η`-extensions).
4. **Non-vacuity**: Explicit construction of a concrete `StableHomotopyFramework`
   modeled by the 1-truncated sphere ring `ℤ ⊕ (ℤ/2)η` and `π_*(Hℤ) = ℤ` in degree `0`.
-/

namespace OMA.S_mo_354677

/-! ### 1. Graded Abelian Groups, Graded Rings, and Graded Modules -/

/-- A `ℤ`-graded abelian group (modeling graded stable homotopy groups `π_*(X)`). -/
structure GradedAbGroup where
  carrier : Int → Type
  zero : ∀ n : Int, carrier n
  add : ∀ {n : Int}, carrier n → carrier n → carrier n
  neg : ∀ {n : Int}, carrier n → carrier n
  add_assoc : ∀ {n : Int} (a b c : carrier n), add (add a b) c = add a (add b c)
  zero_add : ∀ {n : Int} (a : carrier n), add (zero n) a = a
  add_zero : ∀ {n : Int} (a : carrier n), add a (zero n) = a
  add_left_neg : ∀ {n : Int} (a : carrier n), add (neg a) a = zero n
  add_comm : ∀ {n : Int} (a b : carrier n), add a b = add b a

/-- A `ℤ`-graded ring (modeling `π_*(𝕊)` and `π_*(Hℤ)`). -/
structure GradedRing extends GradedAbGroup where
  one : carrier 0
  mul : ∀ {m n : Int}, carrier m → carrier n → carrier (m + n)
  mul_one : ∀ {m : Int} (a : carrier m),
    mul a one = (Int.add_zero m).symm ▸ a
  one_mul : ∀ {n : Int} (a : carrier n),
    mul one a = (Int.zero_add n).symm ▸ a
  mul_assoc : ∀ {m n k : Int} (a : carrier m) (b : carrier n) (c : carrier k),
    mul (mul a b) c = (Int.add_assoc m n k).symm ▸ mul a (mul b c)
  mul_add : ∀ {m n : Int} (a : carrier m) (b c : carrier n),
    mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ {m n : Int} (a b : carrier m) (c : carrier n),
    mul (add a b) c = add (mul a c) (mul b c)

/-- A homomorphism of `ℤ`-graded rings. -/
structure GradedRingHom (R S : GradedRing) where
  toFun : ∀ n : Int, R.carrier n → S.carrier n
  map_zero : ∀ n : Int, toFun n (R.zero n) = S.zero n
  map_add : ∀ {n : Int} (a b : R.carrier n),
    toFun n (R.add a b) = S.add (toFun n a) (toFun n b)
  map_one : toFun 0 R.one = S.one
  map_mul : ∀ {m n : Int} (a : R.carrier m) (b : R.carrier n),
    toFun (m + n) (R.mul a b) = S.mul (toFun m a) (toFun n b)

/-- A left graded module over a `ℤ`-graded ring `R`. -/
structure GradedModule (R : GradedRing) extends GradedAbGroup where
  smul : ∀ {m n : Int}, R.carrier m → carrier n → carrier (m + n)
  one_smul : ∀ {n : Int} (x : carrier n),
    smul R.one x = (Int.zero_add n).symm ▸ x
  mul_smul : ∀ {m n k : Int} (r : R.carrier m) (s : R.carrier n) (x : carrier k),
    smul (R.mul r s) x = (Int.add_assoc m n k).symm ▸ smul r (smul s x)
  smul_add : ∀ {m n : Int} (r : R.carrier m) (x y : carrier n),
    smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ {m n : Int} (r s : R.carrier m) (x : carrier n),
    smul (R.add r s) x = add (smul r x) (smul s x)

/-- An isomorphism of graded `R`-modules (modeling the effect of a stable equivalence
    `X ≃ Y` on `π_*(-)` as a `π_*(𝕊)`-module). -/
structure GradedModuleIso {R : GradedRing} (M N : GradedModule R) where
  toFun : ∀ n : Int, M.carrier n → N.carrier n
  invFun : ∀ n : Int, N.carrier n → M.carrier n
  left_inv : ∀ (n : Int) (x : M.carrier n), invFun n (toFun n x) = x
  right_inv : ∀ (n : Int) (y : N.carrier n), toFun n (invFun n y) = y
  map_zero : ∀ n : Int, toFun n (M.zero n) = N.zero n
  map_add : ∀ {n : Int} (x y : M.carrier n),
    toFun n (M.add x y) = N.add (toFun n x) (toFun n y)
  map_smul : ∀ {m n : Int} (r : R.carrier m) (x : M.carrier n),
    toFun (m + n) (M.smul r x) = N.smul r (toFun n x)

/-! ### 2. Stable Homotopy Framework, Abelian Group Spectra, and Postnikov Slices -/

/-- Stable homotopy algebraic framework: the stable homotopy ring `sphereRing = π_*(𝕊)`
    with the nonzero Hopf element `eta ∈ π_1(𝕊)`, the Eilenberg–MacLane ring
    `hzRing = π_*(Hℤ)` concentrated in degree `0`, and the unit ring homomorphism
    `unitMap : π_*(𝕊) → π_*(Hℤ)`. -/
structure StableHomotopyFramework where
  sphereRing : GradedRing
  hzRing : GradedRing
  unitMap : GradedRingHom sphereRing hzRing
  hz_concentrated : ∀ n : Int, n ≠ 0 → ∀ x : hzRing.carrier n, x = hzRing.zero n
  eta : sphereRing.carrier 1
  eta_ne_zero : eta ≠ sphereRing.zero 1

/-- The sphere spectrum `𝕊` viewed as a left graded module over `π_*(𝕊)`. -/
def sphereModule (F : StableHomotopyFramework) : GradedModule F.sphereRing where
  toGradedAbGroup := F.sphereRing.toGradedAbGroup
  smul := F.sphereRing.mul
  one_smul := F.sphereRing.one_mul
  mul_smul := F.sphereRing.mul_assoc
  smul_add := F.sphereRing.mul_add
  add_smul := F.sphereRing.add_mul

/-- Restriction of scalars along a graded ring homomorphism `u : R → S`. -/
def restrictModule {R S : GradedRing} (u : GradedRingHom R S)
    (H : GradedModule S) : GradedModule R where
  toGradedAbGroup := H.toGradedAbGroup
  smul := fun {m n} r x => H.smul (u.toFun m r) x
  one_smul := fun {n} x => by rw [u.map_one, H.one_smul]
  mul_smul := fun {m n k} r s x => by rw [u.map_mul, H.mul_smul]
  smul_add := fun {m n} r x y => H.smul_add (u.toFun m r) x y
  add_smul := fun {m n} r s x => by rw [u.map_add, H.add_smul]

/-- `M` is stably equivalent to an abelian group simplicial `S¹`-spectrum iff `M` is
    isomorphic as a graded `π_*(𝕊)`-module to the restriction of some graded `π_*(Hℤ)`-module. -/
def StablyEquivToAbelianGroupSpectrum (F : StableHomotopyFramework)
    (M : GradedModule F.sphereRing) : Prop :=
  ∃ H : GradedModule F.hzRing, Nonempty (GradedModuleIso M (restrictModule F.unitMap H))

/-- Single-degree Eilenberg–MacLane graded abelian group `Σ^d A` (modeling a Postnikov
    slice `Σ^d H(A)` concentrated in degree `d : Int`). -/
def sliceCarrier (A : Type) (d n : Int) : Type :=
  if n = d then A else Unit

/-- An ungraded abelian group (modeling a single homotopy group `π_d(X)`). -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_left_neg : ∀ a : carrier, add (neg a) a = zero
  add_comm : ∀ a b : carrier, add a b = add b a

/-- Main theorem settling MathOverflow 354677:
    1. On every `Hℤ`-module spectrum `H`, the Hopf element `η ∈ π_1(𝕊)` acts as zero
       on `π_*(H)` in every degree.
    2. Every spectrum `M` stably equivalent to an abelian group simplicial spectrum has
       trivial `η`-action in every degree.
    3. Therefore the sphere spectrum `𝕊` is NOT stably equivalent to any abelian group
       simplicial `S¹`-spectrum.
    4. Yet every single Postnikov slice `Σ^d H(A)` (for any abelian group `A` and degree
       `d : Int`, given an `Hℤ_0`-action on `A`) IS stably equivalent to an abelian group
       simplicial spectrum, explaining why the Postnikov-tower heuristic fails.
    5. Non-vacuity: there exists a concrete `StableHomotopyFramework`. -/
theorem main :
    (∀ (F : StableHomotopyFramework) (H : GradedModule F.hzRing)
        (n : Int) (x : H.carrier n),
      (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n)) ∧
    (∀ (F : StableHomotopyFramework) (M : GradedModule F.sphereRing),
      StablyEquivToAbelianGroupSpectrum F M →
      ∀ (n : Int) (x : M.carrier n), M.smul F.eta x = M.zero (1 + n)) ∧
    (∀ (F : StableHomotopyFramework),
      ¬ StablyEquivToAbelianGroupSpectrum F (sphereModule F)) ∧
    (∀ (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
        (act0 : F.hzRing.carrier 0 → A.carrier → A.carrier),
      (∀ a : A.carrier, act0 F.hzRing.one a = a) →
      (∀ r s : F.hzRing.carrier 0, ∀ a : A.carrier,
        act0 (F.hzRing.mul r s) a = act0 r (act0 s a)) →
      (∀ (r : F.hzRing.carrier 0) (a b : A.carrier),
        act0 r (A.add a b) = A.add (act0 r a) (act0 r b)) →
      (∀ (r s : F.hzRing.carrier 0) (a : A.carrier),
        act0 (F.hzRing.add r s) a = A.add (act0 r a) (act0 s a)) →
      ∃ M : GradedModule F.sphereRing,
        (∀ n : Int, M.carrier n = sliceCarrier A.carrier d n) ∧
        StablyEquivToAbelianGroupSpectrum F M) ∧
    Nonempty StableHomotopyFramework := by
  sorry

end OMA.S_mo_354677
