import Mathlib

/-!
# Is a derived scheme determined by classical + formal points?

Source: https://mathoverflow.net/questions/465946

We formalize the negative answer to MathOverflow question 465946 by constructing two affine derived
schemes `Spec(R₁)` and `Spec(R₂)` over an algebraically closed field `k` of characteristic `0`
(represented by connective commutative differential graded `k`-algebras `R₁` and `R₂` with
homological `ℕ`-grading) such that:
1. Their classical parts coincide: `H₀(R₁) ≃ₐ[k] H₀(R₂)`, and their restrictions to all discrete
   commutative `k`-algebras `B` are naturally in bijection.
2. They are Zariski-locally strictly isomorphic over a principal open cover `{D(f₁), D(f₂)}` of
   `Spec(R₁,₀)`.
3. Their Zariski stalks at every prime ideal are strictly isomorphic as connective cdgas.
4. Their `n`-th infinitesimal neighborhoods at every maximal ideal are strictly isomorphic as
   connective cdgas for all `n : ℕ`.
5. Their formal neighborhood functors at every geometric point `x : H₀(R₁) →ₐ[k] Ω` (for every
   algebraically closed field extension `Ω/k`) are naturally isomorphic on all test connective
   cdgas `(B, ψ)` with nilpotent kernel `ker(ψ)` (including all Artinian local connective cdgas).
6. They are not weakly equivalent as connective cdgas over `k` (no finite zigzag of
   quasi-isomorphisms connects `R₁` and `R₂`).
-/

namespace OMA.S_mo_465946

open scoped TensorProduct

/-- A connective commutative differential graded `k`-algebra (cdga) with homological `ℕ`-grading
and degree `-1` differential `d`. -/
structure ConnectiveCDGA (k : Type) [Field k] where
  carrier : Type
  ring : Ring carrier
  alg : Algebra k carrier
  deg : ℕ → Submodule k carrier
  isInternal : DirectSum.IsInternal deg
  one_mem : (1 : carrier) ∈ deg 0
  mul_mem : ∀ {i j x y}, x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  mul_comm_graded : ∀ {i j x y}, x ∈ deg i → y ∈ deg j →
    y * x = ((-1 : ℤ) ^ (i * j)) • (x * y)
  d : carrier →ₗ[k] carrier
  d_zero : ∀ {x}, x ∈ deg 0 → d x = 0
  d_mem : ∀ {n x}, x ∈ deg (n + 1) → d x ∈ deg n
  d_comp_d : ∀ x, d (d x) = 0
  d_mul : ∀ {i x y}, x ∈ deg i →
    d (x * y) = d x * y + ((-1 : ℤ) ^ i) • (x * d y)

namespace ConnectiveCDGA

variable {k : Type} [Field k]

instance instRing (R : ConnectiveCDGA k) : Ring R.carrier := R.ring
instance instAlgebra (R : ConnectiveCDGA k) : Algebra k R.carrier := R.alg

/-- The degree-0 part of a connective cdga, as a `k`-subalgebra of `R.carrier`. -/
def degZeroSubalgebra (R : ConnectiveCDGA k) : Subalgebra k R.carrier where
  carrier := (R.deg 0 : Set R.carrier)
  mul_mem' ha hb := by simpa using R.mul_mem ha hb
  one_mem' := R.one_mem
  add_mem' := (R.deg 0).add_mem
  zero_mem' := (R.deg 0).zero_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (R.deg 0).smul_mem c R.one_mem

instance instCommRingDegZero (R : ConnectiveCDGA k) : CommRing R.degZeroSubalgebra :=
  { (inferInstance : Ring R.degZeroSubalgebra) with
    mul_comm := fun a b => Subtype.ext <| by
      have h := R.mul_comm_graded a.2 b.2
      simpa using h.symm }

/-- `R.carrier` is an algebra over its commutative degree-0 subalgebra (whose elements lie in
the center of `R.carrier` by graded-commutativity in degree 0). -/
instance instDegZeroAlgebra (R : ConnectiveCDGA k) : Algebra R.degZeroSubalgebra R.carrier where
  algebraMap := R.degZeroSubalgebra.val.toRingHom
  smul a x := a.1 * x
  commutes' a x := by
    obtain ⟨y, rfl⟩ := R.isInternal.2 x
    refine DirectSum.induction_on y ?_ ?_ ?_
    · simp
    · intro i z
      have h := R.mul_comm_graded a.2 z.2
      simpa [DirectSum.coeAddMonoidHom_of] using h.symm
    · intro u v hu hv
      simp only [map_add, mul_add, add_mul, hu, hv]
  smul_def' _ _ := rfl

/-- The `n`-th homogeneous component viewed as a submodule over the degree-0 subalgebra. -/
def degOverZero (R : ConnectiveCDGA k) (n : ℕ) : Submodule R.degZeroSubalgebra R.carrier where
  carrier := (R.deg n : Set R.carrier)
  add_mem' := (R.deg n).add_mem
  zero_mem' := (R.deg n).zero_mem
  smul_mem' a x hx := by
    change a.1 * x ∈ R.deg n
    simpa using R.mul_mem a.2 hx

/-- The differential `d` is linear over the degree-0 subalgebra because `d` vanishes in degree 0. -/
def dOverZero (R : ConnectiveCDGA k) : R.carrier →ₗ[R.degZeroSubalgebra] R.carrier where
  toFun := R.d
  map_add' := R.d.map_add
  map_smul' a x := by
    change R.d (a.1 * x) = a.1 * R.d x
    rw [R.d_mul a.2, R.d_zero a.2]
    simp

/-- The ideal of degree-0 boundaries `d(R₁) ⊆ R₀`. -/
def boundaryIdeal (R : ConnectiveCDGA k) : Ideal R.degZeroSubalgebra where
  carrier := { a : R.degZeroSubalgebra | ∃ y ∈ R.deg 1, R.d y = a.1 }
  zero_mem' := ⟨0, (R.deg 1).zero_mem, R.d.map_zero⟩
  add_mem' := by
    rintro a b ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    exact ⟨y₁ + y₂, (R.deg 1).add_mem hy₁ hy₂, by rw [R.d.map_add, h₁, h₂]; rfl⟩
  smul_mem' := by
    rintro c a ⟨y, hy, h⟩
    refine ⟨c.1 * y, by simpa using R.mul_mem c.2 hy, ?_⟩
    rw [R.d_mul c.2, R.d_zero c.2, h]
    simp

/-- The classical truncation ring `H₀(R) = R₀ / d(R₁)`. -/
abbrev H0Ring (R : ConnectiveCDGA k) : Type :=
  R.degZeroSubalgebra ⧸ R.boundaryIdeal

/-- The canonical quotient map `R₀ →ₐ[k] H₀(R)`. -/
def h0Mk (R : ConnectiveCDGA k) : R.degZeroSubalgebra →ₐ[k] R.H0Ring :=
  Ideal.Quotient.mkₐ k R.boundaryIdeal

/-- Cycles in homological degree `n`. -/
def cycles (R : ConnectiveCDGA k) (n : ℕ) : Submodule k R.carrier where
  carrier := { x : R.carrier | x ∈ R.deg n ∧ R.d x = 0 }
  zero_mem' := ⟨(R.deg n).zero_mem, R.d.map_zero⟩
  add_mem' ha hb := ⟨(R.deg n).add_mem ha.1 hb.1, by rw [R.d.map_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c x hx := ⟨(R.deg n).smul_mem c hx.1, by rw [R.d.map_smul, hx.2, smul_zero]⟩

/-- The differential restricted to degree `n + 1`, landing in `n`-cycles. -/
def dToCycles (R : ConnectiveCDGA k) (n : ℕ) : R.deg (n + 1) →ₗ[k] R.cycles n where
  toFun y := ⟨R.d y.1, R.d_mem y.2, R.d_comp_d y.1⟩
  map_add' x y := Subtype.ext (R.d.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (R.d.map_smul c x.1)

/-- Boundaries in homological degree `n`, as a `k`-submodule of `n`-cycles. -/
def boundaries (R : ConnectiveCDGA k) (n : ℕ) : Submodule k (R.cycles n) :=
  LinearMap.range (R.dToCycles n)

/-- The `n`-th homology `k`-vector space `Hₙ(R) = Zₙ(R) / Bₙ(R)`. -/
abbrev Homology (R : ConnectiveCDGA k) (n : ℕ) : Type :=
  R.cycles n ⧸ R.boundaries n

end ConnectiveCDGA

/-- A morphism of connective cdgas over `k`. -/
structure CDGAHom {k : Type} [Field k] (R S : ConnectiveCDGA k) where
  toAlgHom : R.carrier →ₐ[k] S.carrier
  map_deg : ∀ n x, x ∈ R.deg n → toAlgHom x ∈ S.deg n
  map_d : ∀ x, toAlgHom (R.d x) = S.d (toAlgHom x)

namespace CDGAHom

variable {k : Type} [Field k]

/-- Identity morphism of connective cdgas. -/
def id (R : ConnectiveCDGA k) : CDGAHom R R where
  toAlgHom := AlgHom.id k R.carrier
  map_deg _ _ hx := hx
  map_d _ := rfl

/-- Composition of connective cdga morphisms. -/
def comp {R S T : ConnectiveCDGA k} (g : CDGAHom S T) (f : CDGAHom R S) : CDGAHom R T where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_deg n x hx := g.map_deg n _ (f.map_deg n x hx)
  map_d x := by
    change g.toAlgHom (f.toAlgHom (R.d x)) = T.d (g.toAlgHom (f.toAlgHom x))
    rw [f.map_d, g.map_d]

/-- Restriction of a cdga morphism to degree-0 subalgebras. -/
def degZeroMap {R S : ConnectiveCDGA k} (f : CDGAHom R S) :
    R.degZeroSubalgebra →ₐ[k] S.degZeroSubalgebra where
  toFun a := ⟨f.toAlgHom a.1, f.map_deg 0 a.1 a.2⟩
  map_one' := Subtype.ext f.toAlgHom.map_one
  map_mul' a b := Subtype.ext (f.toAlgHom.map_mul a.1 b.1)
  map_zero' := Subtype.ext f.toAlgHom.map_zero
  map_add' a b := Subtype.ext (f.toAlgHom.map_add a.1 b.1)
  commutes' c := Subtype.ext (f.toAlgHom.commutes c)

/-- Induced map on `n`-cycles. -/
def cyclesMap {R S : ConnectiveCDGA k} (f : CDGAHom R S) (n : ℕ) :
    R.cycles n →ₗ[k] S.cycles n where
  toFun x := ⟨f.toAlgHom x.1, f.map_deg n x.1 x.2.1, by rw [← f.map_d, x.2.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add f.toAlgHom x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul f.toAlgHom c x.1)

/-- Induced map on `n`-th homology. -/
def homologyMap {R S : ConnectiveCDGA k} (f : CDGAHom R S) (n : ℕ) :
    R.Homology n →ₗ[k] S.Homology n :=
  Submodule.mapQ (R.boundaries n) (S.boundaries n) (f.cyclesMap n) <| by
    rintro x ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨f.toAlgHom y, f.map_deg (n + 1) y hy⟩, ?_⟩
    exact Subtype.ext (f.map_d y).symm

/-- A cdga morphism is a quasi-isomorphism if it induces a bijection on `Hₙ` for every `n`. -/
def IsQuasiIso {R S : ConnectiveCDGA k} (f : CDGAHom R S) : Prop :=
  ∀ n : ℕ, Function.Bijective (f.homologyMap n)

end CDGAHom

/-- Two connective cdgas are weakly equivalent if they are connected by a finite zigzag of
quasi-isomorphisms (equivalence in the homotopy category `Ho(cdga_k^cn)`). -/
def WeakEquiv {k : Type} [Field k] (R S : ConnectiveCDGA k) : Prop :=
  Relation.EqvGen (fun A B : ConnectiveCDGA k => ∃ f : CDGAHom A B, f.IsQuasiIso) R S

/-- A strict isomorphism of connective cdgas over `k`. -/
structure CDGAIso {k : Type} [Field k] (R S : ConnectiveCDGA k) where
  toHom : CDGAHom R S
  invHom : CDGAHom S R
  left_inv : ∀ x, invHom.toAlgHom (toHom.toAlgHom x) = x
  right_inv : ∀ y, toHom.toAlgHom (invHom.toAlgHom y) = y

/-- A discrete commutative `k`-algebra `B` viewed as a connective cdga concentrated in degree 0. -/
def discreteCDGA (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k B] : ConnectiveCDGA k where
  carrier := B
  ring := inferInstance
  alg := inferInstance
  deg n := match n with | 0 => ⊤ | _ + 1 => ⊥
  isInternal := by
    let degB : ℕ → Submodule k B := fun m => match m with | 0 => ⊤ | _ + 1 => ⊥
    have hcoe : ∀ x : DirectSum ℕ (fun i => degB i),
        DirectSum.coeAddMonoidHom degB x = (x 0 : B) := by
      intro x
      refine DirectSum.induction_on x ?_ ?_ ?_
      · simp
      · intro i z
        cases i with
        | zero => simp [DirectSum.coeAddMonoidHom_of]
        | succ m =>
          have hz : (z : B) = 0 := z.2
          have h0 : DirectSum.of (fun i => degB i) (m + 1) z 0 = 0 :=
            DirectSum.of_eq_of_ne (m + 1) 0 z (Nat.succ_ne_zero m).symm
          simp [DirectSum.coeAddMonoidHom_of, hz, h0]
      · intro u v hu hv
        simp [map_add, hu, hv]
    constructor
    · intro x y hxy
      ext n
      cases n with
      | zero =>
        exact (hcoe x).symm.trans (hxy.trans (hcoe y))
      | succ m =>
        have hx : ((x (m + 1) : _) : B) = 0 := (x (m + 1)).2
        have hy : ((y (m + 1) : _) : B) = 0 := (y (m + 1)).2
        exact hx.trans hy.symm
    · intro b
      refine ⟨DirectSum.of (fun i => degB i) 0 ⟨b, trivial⟩, ?_⟩
      simp [degB]
  one_mem := trivial
  mul_mem := by
    intro i j x y hx hy
    cases i <;> cases j
    · trivial
    · simp only [Submodule.mem_bot] at hy; simp [hy]
    · simp only [Submodule.mem_bot] at hx; simp [hx]
    · simp only [Submodule.mem_bot] at hx; simp [hx]
  mul_comm_graded := by
    intro i j x y hx hy
    cases i <;> cases j
    · simp [mul_comm]
    · simp only [Submodule.mem_bot] at hy; simp [hy]
    · simp only [Submodule.mem_bot] at hx; simp [hx]
    · simp only [Submodule.mem_bot] at hx; simp [hx]
  d := 0
  d_zero _ := rfl
  d_mem _ := by simp
  d_comp_d _ := rfl
  d_mul _ := by simp

/-- The `k`-algebra homomorphism `H₀(R) →ₐ[k] B` induced by a cdga morphism into a discrete
commutative `k`-algebra `B`. -/
def h0AlgHom {k : Type} [Field k] (R : ConnectiveCDGA k)
    {B : Type} [CommRing B] [Algebra k B] (φ : CDGAHom R (discreteCDGA k B)) :
    R.H0Ring →ₐ[k] B :=
  Ideal.Quotient.liftₐ R.boundaryIdeal
    (φ.toAlgHom.comp R.degZeroSubalgebra.val) <| by
      rintro a ⟨y, hy, h⟩
      change φ.toAlgHom a.1 = 0
      rw [← h, φ.map_d]
      rfl

section BaseChange

variable {k : Type} [Field k] (R : ConnectiveCDGA k)
  (T : Type) [CommRing T] [Algebra R.degZeroSubalgebra T]

/-- The `k`-algebra structure on `T ⊗[R₀] R` obtained from `k → R₀ → T ⊗[R₀] R`. -/
noncomputable local instance baseChangeAlg : Algebra k (T ⊗[R.degZeroSubalgebra] R.carrier) :=
  Algebra.compHom (T ⊗[R.degZeroSubalgebra] R.carrier) (algebraMap k R.degZeroSubalgebra)

/-- The `n`-th graded piece of `T ⊗[R₀] R`. -/
noncomputable def baseChangeDeg (n : ℕ) :
    Submodule k (T ⊗[R.degZeroSubalgebra] R.carrier) where
  carrier := ((R.degOverZero n).baseChange T : Set (T ⊗[R.degZeroSubalgebra] R.carrier))
  zero_mem' := ((R.degOverZero n).baseChange T).zero_mem
  add_mem' := ((R.degOverZero n).baseChange T).add_mem
  smul_mem' c x hx := by
    have hsmul : c • x = (algebraMap R.degZeroSubalgebra T (algebraMap k R.degZeroSubalgebra c)) • x := by
      clear hx
      rw [Algebra.smul_def]
      change ((algebraMap R.degZeroSubalgebra T (algebraMap k R.degZeroSubalgebra c)) ⊗ₜ[R.degZeroSubalgebra] (1 : R.carrier)) * x = _
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [mul_add, smul_add, ih₁, ih₂]
    rw [hsmul]
    exact ((R.degOverZero n).baseChange T).smul_mem _ hx

/-- The differential on `T ⊗[R₀] R` obtained by `T`-linear extension of `R.d`. -/
noncomputable def baseChangeD :
    (T ⊗[R.degZeroSubalgebra] R.carrier) →ₗ[k] (T ⊗[R.degZeroSubalgebra] R.carrier) where
  toFun := R.dOverZero.lTensor T
  map_add' := (R.dOverZero.lTensor T).map_add
  map_smul' c x := by
    have hsmul : ∀ z : T ⊗[R.degZeroSubalgebra] R.carrier,
        c • z = (algebraMap k R.degZeroSubalgebra c) • z := fun z => by
      rw [Algebra.smul_def]
      change ((algebraMap R.degZeroSubalgebra T (algebraMap k R.degZeroSubalgebra c)) ⊗ₜ[R.degZeroSubalgebra] (1 : R.carrier)) * z = _
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', Algebra.smul_def]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [mul_add, smul_add, ih₁, ih₂]
    change R.dOverZero.lTensor T (c • x) = c • (R.dOverZero.lTensor T x)
    rw [hsmul x, hsmul _, (R.dOverZero.lTensor T).map_smul]

private def baseChangeMulMem {i j : ℕ} {x y : T ⊗[R.degZeroSubalgebra] R.carrier}
    (hx : x ∈ baseChangeDeg R T i) (hy : y ∈ baseChangeDeg R T j) :
    x * y ∈ baseChangeDeg R T (i + j) := by
  change x ∈ LinearMap.range ((R.degOverZero i).subtype.lTensor T) at hx
  change y ∈ LinearMap.range ((R.degOverZero j).subtype.lTensor T) at hy
  change x * y ∈ LinearMap.range ((R.degOverZero (i + j)).subtype.lTensor T)
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      refine ⟨(t₁ * t₂) ⊗ₜ ⟨r₁.1 * r₂.1, R.mul_mem r₁.2 r₂.2⟩, ?_⟩
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add v₁ v₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨w₁, hw₁⟩
      rcases ih₂ with ⟨w₂, hw₂⟩
      exact ⟨w₁ + w₂, by rw [map_add, map_add, mul_add, hw₁, hw₂]⟩
  | add u₁ u₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨w₁, hw₁⟩
    rcases ih₂ with ⟨w₂, hw₂⟩
    exact ⟨w₁ + w₂, by rw [map_add, map_add, add_mul, hw₁, hw₂]⟩

private def baseChangeMulComm {i j : ℕ} {x y : T ⊗[R.degZeroSubalgebra] R.carrier}
    (hx : x ∈ baseChangeDeg R T i) (hy : y ∈ baseChangeDeg R T j) :
    y * x = ((-1 : ℤ) ^ (i * j)) • (x * y) := by
  change x ∈ LinearMap.range ((R.degOverZero i).subtype.lTensor T) at hx
  change y ∈ LinearMap.range ((R.degOverZero j).subtype.lTensor T) at hy
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul t₂ r₂ =>
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_comm t₂ t₁, R.mul_comm_graded r₁.2 r₂.2]
      exact map_zsmul (TensorProduct.mk R.degZeroSubalgebra T R.carrier (t₁ * t₂))
        ((-1 : ℤ) ^ (i * j)) (r₁.1 * r₂.1)
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, add_mul, mul_add, smul_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, mul_add, add_mul, smul_add, ih₁, ih₂]

private def baseChangeDMul {i : ℕ} {x y : T ⊗[R.degZeroSubalgebra] R.carrier}
    (hx : x ∈ baseChangeDeg R T i) :
    baseChangeD R T (x * y) =
      baseChangeD R T x * y + ((-1 : ℤ) ^ i) • (x * baseChangeD R T y) := by
  change x ∈ LinearMap.range ((R.degOverZero i).subtype.lTensor T) at hx
  rcases hx with ⟨u, rfl⟩
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul t₁ r₁ =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [mul_zero, (baseChangeD R T).map_zero, mul_zero, mul_zero, smul_zero, add_zero]
    | tmul t₂ r₂ =>
      simp only [LinearMap.lTensor_tmul, Submodule.coe_subtype,
        Algebra.TensorProduct.tmul_mul_tmul]
      change (t₁ * t₂) ⊗ₜ[R.degZeroSubalgebra] R.d (r₁.1 * r₂) =
        (t₁ ⊗ₜ[R.degZeroSubalgebra] R.d r₁.1) * (t₂ ⊗ₜ[R.degZeroSubalgebra] r₂) +
          ((-1 : ℤ) ^ i) • ((t₁ ⊗ₜ[R.degZeroSubalgebra] r₁.1) *
            (t₂ ⊗ₜ[R.degZeroSubalgebra] R.d r₂))
      rw [R.d_mul r₁.2, TensorProduct.tmul_add,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      congr 1
      exact map_zsmul (TensorProduct.mk R.degZeroSubalgebra T R.carrier (t₁ * t₂))
        ((-1 : ℤ) ^ i) (r₁.1 * R.d r₂)
    | add y₁ y₂ ih₁ ih₂ =>
      rw [mul_add, (baseChangeD R T).map_add, ih₁, ih₂, mul_add, (baseChangeD R T).map_add,
        mul_add, smul_add]
      abel
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, add_mul, (baseChangeD R T).map_add, ih₁, ih₂, (baseChangeD R T).map_add,
      add_mul, add_mul, smul_add]
    abel

/-- Base change of a connective cdga `R` along a commutative `R₀`-algebra `T` (used for Zariski
localizations `Localization.Away f`, Zariski stalks `Localization.AtPrime p`, and `n`-th
infinitesimal neighborhoods `R₀ ⧸ m^n`). -/
noncomputable def baseChangeCDGA : ConnectiveCDGA k :=
  letI : DirectSum.Decomposition R.degOverZero :=
    DirectSum.IsInternal.chooseDecomposition R.degOverZero R.isInternal
  { carrier := T ⊗[R.degZeroSubalgebra] R.carrier
    ring := inferInstance
    alg := baseChangeAlg R T
    deg := baseChangeDeg R T
    isInternal := (DirectSum.Decomposition.baseChange (ℳ := R.degOverZero) (S := T)).isInternal
    one_mem := ⟨1 ⊗ₜ ⟨1, R.one_mem⟩, rfl⟩
    mul_mem := baseChangeMulMem R T
    mul_comm_graded := baseChangeMulComm R T
    d := baseChangeD R T
    d_zero := fun {x} hx => by
      change x ∈ LinearMap.range ((R.degOverZero 0).subtype.lTensor T) at hx
      rcases hx with ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        change t ⊗ₜ[R.degZeroSubalgebra] R.d r.1 = 0
        rw [R.d_zero r.2, TensorProduct.tmul_zero]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [map_add, (baseChangeD R T).map_add, ih₁, ih₂, add_zero]
    d_mem := fun {n x} hx => by
      change x ∈ LinearMap.range ((R.degOverZero (n + 1)).subtype.lTensor T) at hx
      change baseChangeD R T x ∈ LinearMap.range ((R.degOverZero n).subtype.lTensor T)
      rcases hx with ⟨u, rfl⟩
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        exact ⟨t ⊗ₜ ⟨R.d r.1, R.d_mem r.2⟩, rfl⟩
      | add u₁ u₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨w₁, hw₁⟩
        rcases ih₂ with ⟨w₂, hw₂⟩
        exact ⟨w₁ + w₂, by rw [map_add, map_add, (baseChangeD R T).map_add, hw₁, hw₂]⟩
    d_comp_d := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul t r =>
        change t ⊗ₜ[R.degZeroSubalgebra] R.d (R.d r) = 0
        rw [R.d_comp_d, TensorProduct.tmul_zero]
      | add x₁ x₂ ih₁ ih₂ =>
        rw [(baseChangeD R T).map_add, (baseChangeD R T).map_add, ih₁, ih₂, add_zero]
    d_mul := baseChangeDMul R T }

end BaseChange

/-- The set of `(B, ψ)`-points of the formal neighborhood of `Spec(R)` at a geometric point
`x : H₀(R) →ₐ[k] Ω`, where `B` is a connective cdga and `ψ : B₀ →ₐ[k] Ω` has nilpotent kernel. -/
def FormalPoints {k : Type} [Field k] (R : ConnectiveCDGA k)
    {Ω : Type} [Field Ω] [Algebra k Ω] (x : R.H0Ring →ₐ[k] Ω)
    (B : ConnectiveCDGA k) (ψ : B.degZeroSubalgebra →ₐ[k] Ω) : Type :=
  { φ : CDGAHom R B // ∀ a : R.degZeroSubalgebra, ψ (φ.degZeroMap a) = x (R.h0Mk a) }

/-- Functoriality of `FormalPoints` with respect to morphisms of test connective cdgas
`(B, ψ) → (B', ψ')`. -/
def FormalPoints.map {k : Type} [Field k] {R : ConnectiveCDGA k}
    {Ω : Type} [Field Ω] [Algebra k Ω] {x : R.H0Ring →ₐ[k] Ω}
    {B B' : ConnectiveCDGA k} {ψ : B.degZeroSubalgebra →ₐ[k] Ω} {ψ' : B'.degZeroSubalgebra →ₐ[k] Ω}
    (g : CDGAHom B B') (hg : ∀ b : B.degZeroSubalgebra, ψ' (g.degZeroMap b) = ψ b)
    (p : FormalPoints R x B ψ) : FormalPoints R x B' ψ' :=
  ⟨g.comp p.1, fun a => by
    have h1 : (g.comp p.1).degZeroMap a = g.degZeroMap (p.1.degZeroMap a) := rfl
    rw [h1, hg, p.2 a]⟩

/-- A derived scheme over an algebraically closed field `k` is not determined uniquely by its
classical truncation and its formal neighborhood at every geometric point. -/
theorem main :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k)
      (R₁ R₂ : ConnectiveCDGA k)
      (eDeg0 : R₁.degZeroSubalgebra ≃ₐ[k] R₂.degZeroSubalgebra)
      (e₀ : R₁.H0Ring ≃ₐ[k] R₂.H0Ring),
      (∀ a : R₁.degZeroSubalgebra, e₀ (R₁.h0Mk a) = R₂.h0Mk (eDeg0 a)) ∧
      (∀ (B : Type) [CommRing B] [Algebra k B],
        ∃ eB : CDGAHom R₁ (discreteCDGA k B) ≃ CDGAHom R₂ (discreteCDGA k B),
          ∀ φ : CDGAHom R₁ (discreteCDGA k B),
            h0AlgHom R₂ (eB φ) = (h0AlgHom R₁ φ).comp e₀.symm.toAlgHom) ∧
      (∃ f₁ f₂ : R₁.degZeroSubalgebra,
        Ideal.span ({f₁, f₂} : Set R₁.degZeroSubalgebra) = ⊤ ∧
        Nonempty (CDGAIso
          (baseChangeCDGA R₁ (Localization.Away f₁))
          (baseChangeCDGA R₂ (Localization.Away (eDeg0 f₁)))) ∧
        Nonempty (CDGAIso
          (baseChangeCDGA R₁ (Localization.Away f₂))
          (baseChangeCDGA R₂ (Localization.Away (eDeg0 f₂))))) ∧
      (∀ (p : Ideal R₁.degZeroSubalgebra) [p.IsPrime],
        letI : (Ideal.comap eDeg0.symm.toRingHom p).IsPrime :=
          Ideal.IsPrime.comap eDeg0.symm.toRingHom
        Nonempty (CDGAIso
          (baseChangeCDGA R₁ (Localization.AtPrime p))
          (baseChangeCDGA R₂ (Localization.AtPrime (Ideal.comap eDeg0.symm.toRingHom p))))) ∧
      (∀ (m : Ideal R₁.degZeroSubalgebra) [m.IsMaximal] (n : ℕ),
        Nonempty (CDGAIso
          (baseChangeCDGA R₁ (R₁.degZeroSubalgebra ⧸ (m ^ n)))
          (baseChangeCDGA R₂
            (R₂.degZeroSubalgebra ⧸ ((Ideal.comap eDeg0.symm.toRingHom m) ^ n))))) ∧
      (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
        (x : R₁.H0Ring →ₐ[k] Ω),
        let x' : R₂.H0Ring →ₐ[k] Ω := x.comp e₀.symm.toAlgHom
        ∃ (eFormal : ∀ (B : ConnectiveCDGA k) (ψ : B.degZeroSubalgebra →ₐ[k] Ω),
            Function.Surjective ψ →
            (∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b) →
            FormalPoints R₁ x B ψ ≃ FormalPoints R₂ x' B ψ),
          ∀ (B B' : ConnectiveCDGA k)
            (ψ : B.degZeroSubalgebra →ₐ[k] Ω) (ψ' : B'.degZeroSubalgebra →ₐ[k] Ω)
            (hsurj : Function.Surjective ψ)
            (hsurj' : Function.Surjective ψ')
            (hψ : ∀ b ∈ RingHom.ker ψ.toRingHom, IsNilpotent b)
            (hψ' : ∀ b ∈ RingHom.ker ψ'.toRingHom, IsNilpotent b)
            (g : CDGAHom B B')
            (hg : ∀ b : B.degZeroSubalgebra, ψ' (g.degZeroMap b) = ψ b)
            (p : FormalPoints R₁ x B ψ),
            (eFormal B' ψ' hsurj' hψ' (FormalPoints.map g hg p)).1 =
              g.comp (eFormal B ψ hsurj hψ p).1) ∧
      ¬ WeakEquiv R₁ R₂ := by
  sorry

end OMA.S_mo_465946
