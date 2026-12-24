import OMAStatements.S_mo_369412
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.Topology.Covering.Basic

namespace Mathoverflow369412

/-- Canonical holomorphic model with corners on complex Euclidean `n`-space. -/
noncomputable def complexModel (n : ℕ) :
    ModelWithCorners ℂ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n))

/-- Underlying real smooth model with corners on complex Euclidean `n`-space. -/
noncomputable def realModel (n : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℂ (Fin n))

/-- Predicate that `phi : M -> M` is a `k`-sheeted unramified holomorphic self-covering map of a
complex `n`-manifold `M`. -/
def IsHolomorphicCoveringOfDegree (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] (φ : M → M) (k : ℕ) : Prop :=
  ContMDiff (complexModel n) (complexModel n) ⊤ φ ∧
    IsCoveringMap φ ∧
    ∀ q : M, Nat.card (φ ⁻¹' {q}) = k

/-- The multiplicative set `D_hol(M)` of positive integers realized as sheet counts (equivalently,
top-degree cohomology and volume-class multiplication factors) of unramified holomorphic
self-covering maps of a complex `n`-manifold `M`. -/
def holomorphicCoveringDegrees (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ ∃ φ : M → M, IsHolomorphicCoveringOfDegree n φ k}

/-- Fiberwise real top-degree alternating `(2 * n)`-form on a complex `n`-manifold `M`. -/
def RealVolumeForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] : Type _ :=
  (p : M) → TangentSpace (realModel n) p [⋀^Fin (2 * n)]→L[ℝ] ℝ

/-- Smoothness of a fiberwise real `(2 * n)`-form `Omega` in every chart of `M` together with
nowhere-vanishing `Omega p != 0` at every point `p : M`. -/
def IsSmoothNowhereVanishingForm (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M] (Ω : RealVolumeForm n M) : Prop :=
  (∀ p : M, Ω p ≠ 0) ∧
    ∀ e ∈ atlas (EuclideanSpace ℂ (Fin n)) M,
      ContDiffOn ℝ ⊤
        (fun x : EuclideanSpace ℂ (Fin n) =>
          (Ω (e.symm x)).compContinuousLinearMap
            (mfderiv (realModel n) (realModel n) e.symm x))
        e.target

/-- Exact pointwise pullback relation `(phi^* Omega)_p = c * Omega_p` for a real top-degree `(2 *
n)`-form `Omega` along a map `phi : M -> M`. -/
def PullsBackVolumeFormBy (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) M]
    (Ω : RealVolumeForm n M) (φ : M → M) (c : ℝ) : Prop :=
  ∀ (p : M) (v : Fin (2 * n) → TangentSpace (realModel n) p),
    Ω (φ p) (fun i => mfderiv (realModel n) (realModel n) φ p (v i)) = c * Ω p v

/-- Natural density zero for a subset `S <= N`: `|S cap [1, N]| / N -> 0` as `N -> infty`. -/
def HasNaturalDensityZero (S : Set ℕ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Nat.card ↥(S ∩ Set.Icc 1 N) : ℝ) / (N : ℝ))
    Filter.atTop (nhds 0)

/-- Positive lower Dirichlet density for a set of prime numbers `P <= N`: there exists `delta > 0`
such that `sum_{p in P} p^(-s) >= delta * log(1 / (s - 1))` for all `s > 1` close to `1`. -/
def HasPosLowerDirichletDensity (P : Set ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p) ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ s : ℝ in nhdsWithin 1 (Set.Ioi 1),
        δ * Real.log (1 / (s - 1)) ≤ ∑' p : P, ((p : ℕ) : ℝ) ^ (-s)

/-- The primitive cube root of unity `omega = (-1 + i * sqrt 3) / 2`. -/
noncomputable def eisensteinOmega : ℂ :=
  (-1 + Complex.I * Real.sqrt 3) / 2

/-- Planar lattice `Z + Z * tau` in `C` generated additively by `1` and `tau`. -/
def planarLatticeOf (τ : ℂ) : AddSubgroup ℂ :=
  AddSubgroup.closure ({1, τ} : Set ℂ)

/-- The Eisenstein integer lattice `Z[omega] = Z + Z * omega` in `C`. -/
noncomputable def eisensteinLattice : AddSubgroup ℂ :=
  planarLatticeOf eisensteinOmega

/-- The Eisenstein elliptic curve `E_omega = C / Z[omega]`. -/
def EisensteinCurve : Type :=
  ℂ ⧸ eisensteinLattice

/-- Positive real cube root `x^(1/3)` used for pure-cubic orders `Z[1, (a b^2)^(1/3), (a^2
b)^(1/3)]`. -/
noncomputable def posCbrt (m : ℕ) : ℝ :=
  (m : ℝ) ^ ((1 : ℝ) / 3)

/-- Multiplication in the Dedekind type-1 pure-cubic integer order
`O_{a, b} = Z + Z * (a b^2)^(1/3) + Z * (a^2 b)^(1/3)`. -/
def cubicMul (a b : ℕ) (u v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (u.1 * v.1 + (a * b : ℤ) * (u.2.1 * v.2.2 + u.2.2 * v.2.1),
    u.1 * v.2.1 + u.2.1 * v.1 + (a : ℤ) * (u.2.2 * v.2.2),
    u.1 * v.2.2 + u.2.2 * v.1 + (b : ℤ) * (u.2.1 * v.2.1))

/-- Algebraic norm `N_{Q((a b^2)^(1/3))/Q}(x + y theta_1 + z theta_2) = x^3 + a b^2 y^3 + a^2 b z^3
- 3 a b x y z` on `O_{a, b}`. -/
def cubicNorm (a b : ℕ) (u : ℤ × ℤ × ℤ) : ℤ :=
  u.1 ^ 3 + (a : ℤ) * (b : ℤ) ^ 2 * u.2.1 ^ 3 +
    (a : ℤ) ^ 2 * (b : ℤ) * u.2.2 ^ 3 -
    3 * (a : ℤ) * (b : ℤ) * u.1 * u.2.1 * u.2.2

/-- Real embedding `sigma_1 : O_{a, b} -> R` sending `(x, y, z)` to
`x + y * (a b^2)^(1/3) + z * (a^2 b)^(1/3)`. -/
noncomputable def cubicRealEmb (a b : ℕ) (u : ℤ × ℤ × ℤ) : ℝ :=
  (u.1 : ℝ) + (u.2.1 : ℝ) * posCbrt (a * b ^ 2) + (u.2.2 : ℝ) * posCbrt (a ^ 2 * b)

/-- Complex embedding `sigma_2 : O_{a, b} -> C` sending `(x, y, z)` to
`x + y * omega * (a b^2)^(1/3) + z * omega^2 * (a^2 b)^(1/3)`. -/
noncomputable def cubicComplexEmb (a b : ℕ) (u : ℤ × ℤ × ℤ) : ℂ :=
  (u.1 : ℂ) + (u.2.1 : ℂ) * eisensteinOmega * (posCbrt (a * b ^ 2) : ℂ) +
    (u.2.2 : ℂ) * eisensteinOmega ^ 2 * (posCbrt (a ^ 2 * b) : ℂ)

/-- Universal cover `H x C = {(w, z) in C x C : 0 < Im w}` of an Inoue surface of type `S_M`. -/
def InoueCover : Type :=
  {p : ℂ × ℂ // 0 < p.1.im}

/-- Orbit relation on `H x C` generated by the semidirect product `Z |x O_{a, b}` acting via
`(m, u) . (w, z) = (sigma_1(eps)^m * w + sigma_1(u), sigma_2(eps)^m * z + sigma_2(u))`. -/
def inoueOrbitPred (a b : ℕ) (eps : ℤ × ℤ × ℤ) (p q : InoueCover) : Prop :=
  ∃ (m : ℤ) (u : ℤ × ℤ × ℤ),
    q.1.1 = ((cubicRealEmb a b eps ^ m : ℝ) : ℂ) * p.1.1 + (cubicRealEmb a b u : ℂ) ∧
    q.1.2 = cubicComplexEmb a b eps ^ m * p.1.2 + cubicComplexEmb a b u

/-- The compact non-Kahler Inoue--Oeljeklaus--Toma complex surface `S_M(a, b, eps)` obtained as the
quotient of `H x C` by the equivalence relation generated by `inoueOrbitPred a b eps` (which
coincides with `inoueOrbitPred a b eps` whenever `cubicNorm a b eps = 1` and `sigma_1(eps) > 0`). -/
def InoueSurface (a b : ℕ) (eps : ℤ × ℤ × ℤ) : Type :=
  Quot (inoueOrbitPred a b eps)

/-- The pure-cubic Inoue surface `S_2 = (H x C) / (Z |x Z[2^(1/3)])` attached to `K = Q(2^(1/3))`
and its norm-`1` fundamental unit `eps_2 = 1 + 2^(1/3) + 4^(1/3)`. -/
def InoueSurface2 : Type :=
  InoueSurface 2 1 (1, 1, 1)

/-- Canonical total volume `(3 * sqrt 3 / 2) * a * b * log(sigma_1(eps))` of the Inoue surface
`S_M(a, b, eps)` with respect to the invariant `4`-form `(Im w)^{-1} dx ^ dy ^ du ^ dv`. -/
noncomputable def inoueSurfaceVolume (a b : ℕ) (eps : ℤ × ℤ × ℤ) : ℝ :=
  3 * Real.sqrt 3 / 2 * ((a * b : ℕ) : ℝ) * Real.log (cubicRealEmb a b eps)

/-- Arithmetic admissibility predicate for `D_hol(E_omega)`: `k >= 1` and every prime `p = 2 (mod
3)` divides `k` to an even power. -/
def IsAdmissibleEisensteinDegree (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ p : ℕ, Nat.Prime p → p % 3 = 2 → Even (k.factorization p)

/-- Arithmetic admissibility predicate for `D_hol(S_2)`: `k >= 1` and every prime `p = 1 (mod 3)`
for which `2` is not a cube modulo `p` divides `k` to a power divisible by `3`. -/
def IsAdmissibleInoue2Degree (k : ℕ) : Prop :=
  1 ≤ k ∧
    ∀ p : ℕ, Nat.Prime p → p % 3 = 1 → (¬ ∃ r : ZMod p, r ^ 3 = 2) →
      3 ∣ k.factorization p

/-- The four Dedekind type-1 pure-cubic Inoue parameters `(a, b, eps)` associated to `Q(2^(1/3))`,
`Q(3^(1/3))`, `Q(6^(1/3))`, and `Q(12^(1/3))`, corresponding to the four lines of `P^1(F_3)`. -/
def fourCubicParams : Fin 4 → ℕ × ℕ × (ℤ × ℤ × ℤ)
  | 0 => (2, 1, (1, 1, 1))
  | 1 => (3, 1, (4, 3, 2))
  | 2 => (6, 1, (109, 60, 33))
  | 3 => (3, 2, (55, 24, 21))

/-- Predicate that an additive subgroup `Lambda` of `C^n` is a full-rank lattice, i.e., the `Z`-span
of an `R`-basis of `C^n` of cardinality `2 * n`. -/
def IsComplexLattice (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) : Prop :=
  ∃ B : Module.Basis (Fin (2 * n)) ℝ (Fin n → ℂ),
    ∀ z : Fin n → ℂ, z ∈ Λ ↔ ∃ c : Fin (2 * n) → ℤ, z = ∑ i : Fin (2 * n), (c i : ℝ) • B i

/-- The endomorphism ring `R(Lambda) = {A in End_C(C^n) : forall  lambda in Lambda, A lambda in
Lambda}` of a complex torus `C^n / Lambda`. -/
def torusEndRing (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) :
    Subring ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :=
  { carrier := {A | ∀ z ∈ Λ, A z ∈ Λ}
    mul_mem' := fun ha hb z hz => ha _ (hb z hz)
    one_mem' := fun _ hz => hz
    add_mem' := fun ha hb z hz => Λ.add_mem (ha z hz) (hb z hz)
    zero_mem' := fun _ _ => Λ.zero_mem
    neg_mem' := fun ha z hz => Λ.neg_mem (ha z hz) }

/-- Real determinant `det_R(A)` of a `C`-linear endomorphism `A` of `C^n`. -/
noncomputable def realDet {n : ℕ} (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : ℝ :=
  LinearMap.det (A.restrictScalars ℝ)

/-- The holomorphic degree monoid `D(Lambda) = {k >= 1 : exists  A in R(Lambda), det_R(A) = k}` of
a complex torus `C^n / Lambda`. -/
def torusDegreeSet (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ ∃ A ∈ torusEndRing n Λ, realDet A = (k : ℝ)}

/-- The set of obstructing primes of `Lambda`: primes `p` such that every `A in R(Lambda)` with
positive integer real determinant `m = det_R(A)` satisfies `2 | v_p(m)`. -/
def torusEvenValPrimes (n : ℕ) (Λ : AddSubgroup (Fin n → ℂ)) : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧
    ∀ A ∈ torusEndRing n Λ, ∀ m : ℕ, 1 ≤ m → realDet A = (m : ℝ) →
      Even (m.factorization p)}

/-- Product lattice `Lambda_1 x Lambda_2 <= C^2` of two planar lattices `Lambda_1, Lambda_2 <= C`.
-/
def prodPlanarLattice (Λ₁ Λ₂ : AddSubgroup ℂ) : AddSubgroup (Fin 2 → ℂ) :=
  { carrier := {z | z 0 ∈ Λ₁ ∧ z 1 ∈ Λ₂}
    add_mem' := fun h₁ h₂ => ⟨Λ₁.add_mem h₁.1 h₂.1, Λ₂.add_mem h₁.2 h₂.2⟩
    zero_mem' := ⟨Λ₁.zero_mem, Λ₂.zero_mem⟩
    neg_mem' := fun h => ⟨Λ₁.neg_mem h.1, Λ₂.neg_mem h.2⟩ }

/-- Triple product lattice `Lambda_1 x Lambda_2 x Lambda_3 <= C^3` of three planar lattices. -/
def triplePlanarLattice (Λ₁ Λ₂ Λ₃ : AddSubgroup ℂ) : AddSubgroup (Fin 3 → ℂ) :=
  { carrier := {z | z 0 ∈ Λ₁ ∧ z 1 ∈ Λ₂ ∧ z 2 ∈ Λ₃}
    add_mem' := fun h₁ h₂ =>
      ⟨Λ₁.add_mem h₁.1 h₂.1, Λ₂.add_mem h₁.2.1 h₂.2.1, Λ₃.add_mem h₁.2.2 h₂.2.2⟩
    zero_mem' := ⟨Λ₁.zero_mem, Λ₂.zero_mem, Λ₃.zero_mem⟩
    neg_mem' := fun h => ⟨Λ₁.neg_mem h.1, Λ₂.neg_mem h.2.1, Λ₃.neg_mem h.2.2⟩ }

/-- Minimal uncovered prime `(31, 61, 7, 13)` when omitting each single factor of the four-factor
pure-cubic Inoue `8`-fold attached to `fourCubicParams`. -/
def fourCubicMinMissedPrime : Fin 4 → ℕ
  | 0 => 31
  | 1 => 61
  | 2 => 7
  | 3 => 13

section
open Set Filter Topology MeasureTheory Metric Function ENNReal Subtype Quot Prod Module Matrix
open LinearMap (det det_comp det_conj toMatrix_apply)
private theorem zG_realDet_eq_norm_sq (n : ℕ) (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :realDet A=‖det A‖
  ^2:=by
 rw[realDet,LinearMap.det_restrictScalars,Algebra.norm_apply,←LinearMap.det_toMatrix
  Complex.basisOneI,det_fin_two,←Complex.normSq_eq_norm_sq]
 simp[toMatrix_apply,Complex.normSq_apply]
private theorem z1_t {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [MeasurableSpace
  M] [OpensMeasurableSpace M] {S : Set (Set M)} (h0 : ∅ ∈ S) (ho : ∀ V ∈ S, IsOpen V) {W : Set M}
  (hs : ∀ V ∈ S, V ⊆ W) (hc : ∀ x ∈ W, ∃ V ∈ S, x ∈ V) :∃D:ℕ→Set M,(∀m,MeasurableSet (D m))∧Pairwise
  (Disjoint on D)∧(⋃m,D m)=W∧∀m,∃V∈S,D m⊆V:=by
 have⟨T,h,g,i⟩:=TopologicalSpace.isOpen_sUnion_countable S ho
 have _:=(h.insert ∅).to_subtype;have⟨f,c⟩:=exists_surjective_nat ↥(insert ∅ T)
 have fS m:(f m).1∈S:=(insert_subset h0 g) (f m).2
 exact⟨disjointed fun m=>(f m).1, .disjointed fun m=>(ho _ (fS m)).measurableSet,disjoint_disjointed
   _,iUnion_disjointed.trans (subset_antisymm (iUnion_subset fun m=>hs _ (fS m)) fun x d=>
   let⟨V,vT,xv⟩:=i.symm▸(let⟨V,a,b⟩:=hc x d;⟨V,a,b⟩:x∈⋃₀ S)
  let⟨m,e⟩:=c ⟨V, .inr vT⟩;mem_iUnion.mpr ⟨m,(congrArg val e).symm▸xv⟩),
  fun m=>⟨_,fS m,disjointed_subset _ m⟩⟩
private theorem z1_n {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] {f : X → Y} (hc : Continuous f) (ho : IsOpenMap
  f) {U B : Set X} (hU : IsOpen U) (hi : InjOn f U) (hB : MeasurableSet B) (hBU : B ⊆ U) :
  MeasurableSet (f '' B):=by
 rw[←inter_eq_self_of_subset_right hBU,←image_preimage_coe,image_image]
 exact(IsOpenEmbedding.of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) (fun a b h
   =>Subtype.ext (hi a.2 b.2 h)) fun A c=>by
  simpa[image_image]using ho _ (hU.isOpenMap_subtype_val A
   c)).measurableEmbedding.measurableSet_image.mpr
  (measurable_subtype_coe hB)
private theorem zG_covering_measure_rigidity {M : Type*} [TopologicalSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (φ : M → M) (k : ℕ)
  (c : ℝ) (hk : 1 ≤ k) (hμ_pos : 0 < μ univ) (hμ_fin : μ univ < ⊤) (hc : 0 ≤ c) (hcov :
  IsCoveringMap φ) (hcard : ∀ q : M, Nat.card (φ ⁻¹' {q}) = k) (hscale : ∀ U : Set M, IsOpen U →
  InjOn φ U → μ (φ '' U) = ENNReal.ofReal c * μ U) :c=(k:ℝ)∧Measure.map φ μ=μ:=by
 have w:=hcov.continuous.measurable;let l:=(k:ENNReal)•μ;let n:=ENNReal.ofReal c•μ.map φ
 obtain⟨D,p,G,J,F⟩:=z1_t (S:={V|IsOpen V∧∀B,MeasurableSet B→B⊆V→l B=n B}) ⟨isOpen_empty,fun _ _ s=>
   by simp[subset_empty_iff.mp s]⟩ (fun _ h=>h.1) (fun _ _=>subset_univ _) fun q _=>by
  have⟨_,V,L,A,K,H,x⟩:=hcov q;have _:=Nat.finite_of_card_ne_zero (show Nat.card ↥(φ⁻¹'{q})≠0 by
   rw[hcard q];omega);let _:=Fintype.ofFinite ↥(φ⁻¹'{q});let g i (y:V):M:=(H.symm (y,i)).1
  have fg i (y:V):φ (g i y)=y.1:=by simpa[g]using(x (H.symm (y,i))).symm
  have E (W:Set M) (hW:IsOpen W):(l.restrict V) W=(n.restrict V) W:=by
   let T i:=g i '' (val⁻¹'W);have to1 i:IsOpen (T i):=by
    rw[show T i=val '' (H.symm '' ((val⁻¹'W)×ˢ{i}))from Set.ext fun _=>⟨fun⟨a,h,e⟩=>⟨_,⟨(a,i),⟨h,
     rfl⟩,rfl⟩,e⟩,fun⟨_,⟨⟨a,_⟩,⟨h,rfl⟩,rfl⟩,e⟩=>⟨a,h,e⟩⟩];exact K.isOpenMap_subtype_val _
     (H.symm.isOpenMap _ ((hW.preimage continuous_subtype_val).prod (isOpen_discrete _)))
   have hs i:μ (W∩V)= .ofReal c*μ (T i):=by
    rw[show W∩V=φ '' T i from Set.ext fun y=>⟨fun h=>⟨_,⟨⟨y,h.2⟩,h.1,rfl⟩,fg i _⟩,fun⟨_,⟨a,h,r⟩,e⟩=>
     by rw[←e,←r,fg];exact⟨h,a.2⟩⟩]
    exact hscale _ (to1 i) fun _ ⟨a,_,N⟩ _ ⟨b,_,O⟩ e=>by
     subst N O;exact congrArg (g i) (Subtype.ext ((fg i a).symm.trans (e.trans (fg i b))))
   simp only[l,n,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hW.measurableSet];rw
     [Measure.map_apply w (hW.inter A).measurableSet,show φ⁻¹'(W∩V)=⋃i,T i from Set.ext fun z=>⟨fun
     h=>mem_iUnion.mpr ⟨(H ⟨z,h.2⟩).2,(H ⟨z,h.2⟩).1,show((H ⟨z,h.2⟩).1:M)∈W by
     rw[x];exact h.1,congrArg val (H.symm_apply_apply ⟨z,h.2⟩)⟩,
    fun h=>let⟨i,a,ha,e⟩:=mem_iUnion.mp h;⟨by rwa[←e,fg],by rw[←e,fg];exact a.2⟩⟩,
    measure_iUnion (f:=T) (fun i j h=>disjoint_left.mpr fun _ ⟨a,_,r⟩ ⟨b,_,t⟩=>h (congrArg snd
     (H.symm.injective (Subtype.ext (r.trans t.symm))))) fun i=>(to1 i).measurableSet,
    tsum_fintype,Finset.mul_sum,Finset.sum_congr rfl fun i _=>(hs i).symm,
    Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,hcard q,nsmul_eq_mul]
  have _:IsFiniteMeasure (l.restrict V):=⟨by
   simpa[l]using mul_lt_top (natCast_lt_top k) ((measure_mono (subset_univ _)).trans_lt hμ_fin)⟩
  have eq:=ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen E (E _ isOpen_univ)
  exact⟨V,⟨A,fun B d s=>by
   simpa[Measure.restrict_apply d,inter_eq_left.mpr s]using congrArg (· B) eq⟩,L⟩
 have me B (d:MeasurableSet B):(k:ENNReal)*μ B= .ofReal c*(μ.map φ) B:=by
  have h m:=let⟨_,v,s⟩:=F m;v.2 _ (d.inter (p m)) (inter_subset_right.trans s)
  have u:=fun ν:Measure M=>(congrArg ν (by
   rw[←inter_iUnion,J,inter_univ]:(⋃m,B∩D m)=B)).symm.trans (measure_iUnion (fun _ _ e=>(G e).mono
   inter_subset_right inter_subset_right) fun m=>d.inter (p m))
  rw[u μ,u (μ.map φ),←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left];exact tsum_congr h
 have o:ENNReal.ofReal c=k:=(ENNReal.mul_left_inj hμ_pos.ne' hμ_fin.ne).mp
  (by simpa[Measure.map_apply w .univ,mul_comm]using(me _ .univ).symm)
 exact⟨(ENNReal.ofReal_eq_ofReal_iff hc k.cast_nonneg).mp (o.trans (ENNReal.ofReal_natCast k).symm),
  Measure.ext fun B d=>(ENNReal.mul_right_inj (by positivity) (natCast_ne_top k)).mp (o▸(me B
  d).symm)⟩
private noncomputable def z1_d (n : ℕ) :Basis (Fin (2*n)) ℝ (EuclideanSpace ℂ (Fin n)):=(Pi.basisFun
  ℝ (Fin (2*n))).map {
 toFun:=fun v=>WithLp.toLp 2 fun j=>⟨v ⟨2*j.1,by omega⟩,v ⟨2*j.1+1,by omega⟩⟩,
 invFun:=fun z k=>if k.1%2=0 then(z.ofLp ⟨k.1/2,by omega⟩).re else(z.ofLp ⟨k.1/2,by omega⟩).im,
 map_add':=fun _ _=>rfl,
 map_smul':=fun _ _=>(WithLp.equiv 2 _).injective (funext fun _=>Complex.ext (by simp) (by simp)),
 left_inv:=fun v=>funext fun k=>by dsimp;split_ifs<;>exact congrArg v (Fin.ext (by dsimp;omega)),
 right_inv:=fun z=>(WithLp.equiv 2 _).injective (funext fun j=>Complex.ext (by simp) (by
  simp[show(2*j.1+1)/2=j.1 by omega]))}
private noncomputable def z1_e (n : ℕ) :EuclideanSpace ℂ (Fin n) [⋀^Fin (2*n)]→L[ℝ] ℝ:=(z1_d
  n).det.mkContinuous (Fintype.card (Equiv.Perm (Fin (2*n)))) fun m=>by
 rw[Basis.det_apply,det_apply];refine(norm_sum_le _ _).trans ((Finset.sum_le_sum (g:=fun _=>∏i,‖m
  i‖) fun σ _=> ?_).trans_eq (by simp))
 rw[show ‖σ.sign•∏i,_‖=∏i,‖(z1_d n).repr (m i) (σ i)‖ by
  rcases Int.units_eq_one_or σ.sign with h|h<;>simp[h,norm_prod,Basis.toMatrix_apply]]
 exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) fun i _=>by
  change ‖if(σ i).1%2=0 then _ else _‖≤_;split_ifs
  exacts[(Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le _ _),(Complex.abs_im_le_norm _).trans
   (PiLp.norm_apply_le _ _)]
private structure zG_HolQuot (n : ℕ) where
 U:Set (EuclideanSpace ℂ (Fin n))
 hU:IsOpen U
 hConn:IsConnected U
 G:Type
 grp:Group G
 hCnt:Countable G
 act:G→EuclideanSpace ℂ (Fin n)→EuclideanSpace ℂ (Fin n)
 act_mem:∀g:G,∀x∈U,act g x∈U
 act_one:∀x∈U,act 1 x=x
 act_mul:∀g h:G,∀x∈U,act (g*h) x=act g (act h x)
 act_hol:∀g:G,ContDiffOn ℂ ⊤ (act g) U
 act_free:∀g:G,∀x∈U,act g x=x→g=1
 act_fin:∀K:Set (EuclideanSpace ℂ (Fin n)),IsCompact K→K⊆U→{g:G|∃x∈K,act g x∈K}.Finite
 act_cocompact:∃K:Set (EuclideanSpace ℂ (Fin n)),IsCompact K∧K⊆U∧∀x∈U,∃g:G,act g x∈K
private def zG_HolQuot.rel {n : ℕ} (D : zG_HolQuot n) (a b : D.U) :Prop:=∃g:D.G,b.1=D.act g a.1
private theorem zG_HolQuot.act_inv {n : ℕ} (D : zG_HolQuot n) (g : D.G) {x : EuclideanSpace ℂ (Fin
  n)} (hx : x ∈ D.U) :
 let _:=D.grp;D.act g⁻¹ (D.act g x)=x:=by
 let _:=D.grp;simpa[D.act_one x hx]using(D.act_mul g⁻¹ g x hx).symm
private theorem zG_HolQuot.rel_equiv {n : ℕ} (D : zG_HolQuot n) :Equivalence D.rel:=
 let _:=D.grp;⟨fun a=>⟨1,(D.act_one a.1 a.2).symm⟩,fun{a _} ⟨g,h⟩=>⟨g⁻¹,by rw[h,D.act_inv g a.2]⟩,
  fun{a _ _} ⟨g,hg⟩ ⟨h,hh⟩=>⟨h*g,by rw[hh,hg,D.act_mul _ _ _ a.2]⟩⟩
private def zG_HolQuot.Carrier {n : ℕ} (D : zG_HolQuot n) :Type:=Quot D.rel
private noncomputable instance zG_HolQuot.instTop {n : ℕ} (D : zG_HolQuot n) :TopologicalSpace
 D.Carrier:=instTopologicalSpaceQuot
private def zG_HolQuot.proj {n : ℕ} (D : zG_HolQuot n) :D.U→D.Carrier:=Quot.mk D.rel
private theorem zG_HolQuot.proj_eq_iff {n : ℕ} (D : zG_HolQuot n) (a b : D.U) :D.proj a=D.proj b↔
 D.rel a b:=⟨D.rel_equiv.eqvGen_iff.mp∘Quot.eq.mp,sound⟩
private def z1_x {n : ℕ} (D : zG_HolQuot n) {f g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin
 n)} (fm : ∀ x ∈ D.U, f x ∈ D.U) (gm : ∀ x ∈ D.U, g x ∈ D.U) (lr : ∀ x ∈ D.U, g (f x) = x) (rl : ∀ x
 ∈ D.U, f (g x) = x) (fh : ContDiffOn ℂ ⊤ f D.U) (gh : ContDiffOn ℂ ⊤ g D.U) :D.U≃ₜD.U:=⟨⟨fun a=>⟨f
 a.1,fm _ a.2⟩,fun a=>⟨g a.1,gm _ a.2⟩,fun a=>Subtype.ext (lr _ a.2),fun a=>Subtype.ext (rl _ a.2)⟩,
 (fh.continuousOn.comp_continuous continuous_subtype_val prop).subtype_mk _,
 (gh.continuousOn.comp_continuous continuous_subtype_val prop).subtype_mk _⟩
private def zG_HolQuot.actHomeo {n : ℕ} (D : zG_HolQuot n) (g : D.G) :D.U≃ₜD.U:=
 let _:=D.grp;z1_x D (D.act_mem g) (D.act_mem g⁻¹) (fun _=>D.act_inv g) (fun _ h=>by
  simpa[inv_inv]using D.act_inv g⁻¹ h) (D.act_hol g) (D.act_hol g⁻¹)
private theorem zG_HolQuot.isOpenMap_proj {n : ℕ} (D : zG_HolQuot n) :@IsOpenMap D.U D.Carrier _
  D.instTop D.proj:=fun W hW=>by
 change IsOpen (D.proj⁻¹'(D.proj '' W));convert isOpen_iUnion fun g=>(D.actHomeo g).isOpenMap W hW
  using 1
 ext;exact⟨fun⟨b,h,r⟩=>let⟨g,e⟩:=(D.proj_eq_iff _ _).mp r;mem_iUnion.mpr ⟨g,b,h,Subtype.ext (show
  D.act g _=_ from e.symm)⟩,fun h=>let⟨g,b,hb,e⟩:=mem_iUnion.mp h;⟨b,hb,(D.proj_eq_iff _ _).mpr ⟨g,
  (congrArg val e).symm⟩⟩⟩
private theorem zG_HolQuot.sep_balls {n : ℕ} (D : zG_HolQuot n) {x y : EuclideanSpace ℂ (Fin n)} (hx
  : x ∈ D.U) (hy : y ∈ D.U) :∃r:ℝ,0<r∧ball x r⊆D.U∧ball y r⊆D.U∧∀g:D.G,D.act g x≠y→Disjoint (D.act g
  '' ball x r) (ball y r):=by
 obtain⟨m,e,k⟩:=nhds_basis_closedBall.mem_iff.mp (D.hU.mem_nhds hx)
 obtain⟨o,f,b⟩:=nhds_basis_closedBall.mem_iff.mp (D.hU.mem_nhds hy)
 let K:=closedBall x m∪closedBall y o
 have u:∀ᶠ r in 𝓝[>] (0:ℝ),(0<r∧r<min m o)∧∀g∈{g|∃z∈K,D.act g z∈K},D.act g x≠y→Disjoint (D.act g ''
   ball x r) (ball y r):=inter_mem (Ioo_mem_nhdsGT (lt_min e f))
  ((eventually_all_finite (D.act_fin K ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (union_subset k b))).mpr fun g _=>if h:D.act g x=y then Eventually.of_forall fun _ a=>(a h).elim
    else
   have l:=half_pos (dist_pos.mpr h)
   let⟨δ,hδ,hm⟩:=continuousAt_iff.mp ((D.act_hol g).continuousOn.continuousAt (D.hU.mem_nhds hx)) _
    l
   mem_of_superset (Ioo_mem_nhdsGT (lt_min hδ l)) fun r ⟨_,c⟩ _=>disjoint_left.mpr fun _ ⟨z,i,d⟩ j=>
     by
    linarith[hm ((mem_ball.mp i).trans (c.trans_le (min_le_left _ _))),(mem_ball.mp (d▸j)).trans
     (c.trans_le (min_le_right _ _)),dist_triangle_left (D.act g x) y (D.act g z)])
 obtain⟨r,⟨c,rl⟩,rF⟩:=u.exists;have p {z:EuclideanSpace ℂ (Fin n)} {t} (h:r≤t):ball z r⊆closedBall z
  t:=ball_subset_closedBall.trans (closedBall_subset_closedBall h)
 have q:=p (z:=x) (rl.le.trans (min_le_left _ _));have s:=p (z:=y) (rl.le.trans (min_le_right _ _))
 exact⟨r,c,q.trans k,s.trans b,fun g v=>by
  by_cases h:∃z∈K,D.act g z∈K;exacts[rF g h v,disjoint_left.mpr fun _ ⟨z,i,d⟩ j=>h ⟨z, .inl (q i),
    .inr (s (d▸j))⟩]⟩
private theorem zG_HolQuot.wand_ball {n : ℕ} (D : zG_HolQuot n) {x : EuclideanSpace ℂ (Fin n)} (hx :
  x ∈ D.U) :
 let _:=D.grp
 ∃r:ℝ,0<r∧ball x r⊆D.U∧∀g:D.G,g≠1→Disjoint (D.act g '' ball x r) (ball x r):=by
 let _:=D.grp;obtain⟨r,c,a,_,b⟩:=D.sep_balls hx hx;exact⟨r,c,a,fun g h=>b g (h∘D.act_free g x hx)⟩
private theorem zG_HolQuot.t2 {n : ℕ} (D : zG_HolQuot n) :@T2Space D.Carrier D.instTop:=⟨fun p q h=>
  by
 obtain⟨a,rfl⟩:=exists_rep p;obtain⟨b,rfl⟩:=exists_rep q;obtain⟨r,hr,_,_,hd⟩:=D.sep_balls a.2 b.2
 have o z:=D.isOpenMap_proj _ ((isOpen_ball (x:=z) (ε:=r)).preimage continuous_subtype_val)
 exact⟨_,_,o a.1,o b.1,⟨a,mem_ball_self hr,rfl⟩,⟨b,mem_ball_self hr,rfl⟩,disjoint_left.mpr fun _ ⟨u,
   hu,eu⟩ ⟨v,hv,ev⟩=>let⟨g,hg⟩:=(D.proj_eq_iff u v).mp (eu.trans ev.symm)
  disjoint_left.mp (hd g fun e=>h ((D.proj_eq_iff a b).mpr ⟨g,e.symm⟩)) ⟨u.1,hu,hg.symm⟩ hv⟩⟩
private theorem zG_HolQuot.secondCountable {n : ℕ} (D : zG_HolQuot n) :@SecondCountableTopology
  D.Carrier D.instTop:=by
 let⟨B,c,_,b⟩:=TopologicalSpace.exists_countable_basis D.U
 exact(TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (s:=(D.proj '' ·) '' B) (fun _ ⟨u,h,e⟩
  =>e▸D.isOpenMap_proj u (b.isOpen h)) fun p W f d=>by
  obtain⟨a,rfl⟩:=exists_rep p;obtain⟨u,m,x,s⟩:=b.exists_subset_of_mem_open f (d.preimage
   continuous_quot_mk);exact⟨_,⟨u,m,rfl⟩,⟨a,x,rfl⟩,image_subset_iff.mpr s⟩).secondCountableTopology
  (c.image _)
private theorem zG_HolQuot.compact {n : ℕ} (D : zG_HolQuot n) :@CompactSpace D.Carrier D.instTop:=by
 obtain⟨K,kc,c,b⟩:=D.act_cocompact
 exact⟨eq_univ_of_forall (s:=D.proj '' (val⁻¹'K)) (fun p=>by
   obtain⟨a,rfl⟩:=exists_rep p;obtain⟨g,h⟩:=b a.1 a.2;exact⟨⟨_,D.act_mem g a.1 a.2⟩,h,
    ((D.proj_eq_iff a _).mpr ⟨g,rfl⟩).symm⟩)▸
  (IsInducing.subtypeVal.isCompact_iff.mpr (by
   rwa[image_preimage_coe,inter_eq_right.mpr c])).image continuous_quot_mk⟩
private theorem zG_HolQuot.connected {n : ℕ} (D : zG_HolQuot n) :@ConnectedSpace D.Carrier D.instTop
  :=
 have:=isConnected_iff_connectedSpace.mp D.hConn;Surjective.connectedSpace exists_rep
  continuous_quot_mk
private def zG_HolQuot.IsWandBall {n : ℕ} (D : zG_HolQuot n) (x : EuclideanSpace ℂ (Fin n)) (r : ℝ)
  :Prop:=
 let _:=D.grp
 0<r∧ball x r⊆D.U∧∀g:D.G,g≠1→Disjoint (D.act g '' ball x r) (ball x r)
private noncomputable def zG_HolQuot.mkPt {n : ℕ} (D : zG_HolQuot n) {x : EuclideanSpace ℂ (Fin n)}
 (hx : x ∈ D.U) :D.Carrier:=D.proj ⟨x,hx⟩
private theorem zG_HolQuot.wand_injOn {n : ℕ} (D : zG_HolQuot n) {x : EuclideanSpace ℂ (Fin n)} {r :
  ℝ} (hw : D.IsWandBall x r) {y z : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball x r) (hz : z ∈ ball x
  r) (heq : D.proj ⟨y, hw.2.1 hy⟩ = D.proj ⟨z, hw.2.1 hz⟩) :y=z:=by
 let _:=D.grp;obtain⟨g,a⟩:=(D.proj_eq_iff _ _).mp heq
 by_cases h:g=1;exacts[by simpa[h,D.act_one y (hw.2.1 hy)]using a.symm,
  (disjoint_left.mp (hw.2.2 g h) ⟨y,hy,a.symm⟩ hz).elim]
private noncomputable def zG_HolQuot.ballChart {n : ℕ} (D : zG_HolQuot n) (x : EuclideanSpace ℂ (Fin
  n)) (r : ℝ) (hw : D.IsWandBall x r) :@OpenPartialHomeomorph D.Carrier (EuclideanSpace ℂ (Fin n))
  D.instTop _:=by
 let _:=Classical.decPred (· ∈D.U);let B:=ball x r;let S:=D.proj '' (val⁻¹'B)
 have i:IsOpen S:=D.isOpenMap_proj _ (isOpen_ball.preimage continuous_subtype_val)
 let inv z:=if h:z∈D.U then D.proj ⟨z,h⟩else D.proj ⟨x,hw.2.1 (mem_ball_self hw.1)⟩
 let fwd p:=Classical.epsilon fun z=>z∈B∧inv z=p
 have c {z} (h:z∈B):inv z=D.proj ⟨z,hw.2.1 h⟩:=dif_pos (hw.2.1 h)
 have b {p}:p∈S→fwd p∈B∧inv (fwd p)=p:=fun⟨a,h,e⟩=>Classical.epsilon_spec (p:=fun z=>z∈B∧inv z=p)
  ⟨a.1,h,e▸c h⟩;have d {z} (h:z∈B):inv z∈S:=⟨⟨_,hw.2.1 h⟩,h,(c h).symm⟩;have g {z} (h:z∈B):=
  D.wand_injOn hw (b (d h)).1 h ((c (b (d h)).1).symm.trans ((b (d h)).2.trans (c h)))
 exact{
  toFun:=fwd,invFun:=inv,source:=S,target:=B,map_source':=fun _ h=>(b h).1,
  map_target':=fun _=>d,left_inv':=fun _ h=>(b h).2,right_inv':=fun _=>g,
  open_source:=i,open_target:=isOpen_ball,
  continuousOn_toFun:=(continuousOn_open_iff i).mpr fun V j=>by
   rw[show S∩V.preimage fwd=D.proj '' (val⁻¹'(B∩V))from Set.ext fun p=>⟨fun⟨h,v⟩=>⟨⟨_,hw.2.1 (b
    h).1⟩,⟨(b h).1,v⟩,(c (b h).1).symm.trans (b h).2⟩,fun⟨a,⟨f,v⟩,e⟩=>⟨e▸⟨a,f,rfl⟩,by
    change fwd p∈V;rwa[←e,←c f,g f]⟩⟩]
   exact D.isOpenMap_proj _ ((isOpen_ball.inter j).preimage continuous_subtype_val),
  continuousOn_invFun:=continuousOn_iff_continuous_domRestrict.mpr ((continuous_quot_mk.comp
   (continuous_subtype_val.subtype_mk fun y:B=>hw.2.1 y.2)).congr fun y=>(c y.2).symm)}
private theorem zG_HolQuot.ballChart_symm {n : ℕ} (D : zG_HolQuot n) (x : EuclideanSpace ℂ (Fin n))
 (r : ℝ) (hw : D.IsWandBall x r) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball x r) :(D.ballChart x
 r hw).symm z=D.proj ⟨z,hw.2.1 hz⟩:=dif_pos (hw.2.1 hz)
private theorem z1_c {n : ℕ} {D : zG_HolQuot n} {x : EuclideanSpace ℂ (Fin n)} {r : ℝ} (hw :
 D.IsWandBall x r) {p : D.Carrier} (hp : p ∈ (D.ballChart x r hw).source) :D.proj ⟨D.ballChart x r
 hw p,hw.2.1 ((D.ballChart x r hw).map_source hp)⟩=p:=(D.ballChart_symm x r hw ((D.ballChart x r
 hw).map_source hp)).symm.trans ((D.ballChart x r hw).left_inv hp)
private theorem z1_k {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace I]
  [DiscreteTopology I] {f : X → Y} (hf : Continuous f) {q : Y} {V : Set Y} (hV : IsOpen V) (hq : q ∈
  V) (inv : V × I → f ⁻¹' V) (hb : Bijective inv) (pr : ∀ v i, f (inv (v, i)).1 = v.1) (ci : ∀ i,
  Continuous fun v : V => (inv (v, i)).1) (oi : ∀ i (W : Set V), IsOpen W → IsOpen ((fun v => (inv
  (v, i)).1) '' W)) :IsEvenlyCovered f q I:=by
 let eq:=(Equiv.ofBijective inv hb).symm
 refine⟨inferInstance,V,hq,hV,hV.preimage hf,⟨eq,continuous_def.mpr fun A a=> ?_,
   continuous_prod_of_discrete_right.mpr fun i=>(ci i).subtype_mk _⟩,fun u=>by
  simpa using(pr (eq u).1 (eq u).2).symm.trans (congrArg (f∘val) (eq.symm_apply_apply u))⟩
 convert isOpen_iUnion fun i=>(oi i _ (a.preimage (.prodMk_left i))).preimage
  (continuous_subtype_val:Continuous (val:f⁻¹'V→X))using 1
 ext u;exact⟨fun h=>mem_iUnion.mpr ⟨(eq u).2,(eq u).1,h,congrArg val (eq.symm_apply_apply u)⟩,fun h
  =>let⟨i,v,hv,e⟩:=mem_iUnion.mp h;by simpa[show u=inv (v,i)from Subtype.ext e.symm,eq]using hv⟩
private theorem z1_z {n : ℕ} {D : zG_HolQuot n} {x r} (hw : D.IsWandBall x r) :
 let e:=D.ballChart x r hw
 Continuous (fun q:e.source=>(⟨e q.1,hw.2.1 (e.map_source q.2)⟩:D.U))∧
 IsOpenMap (fun q:e.source=>(⟨e q.1,hw.2.1 (e.map_source q.2)⟩:D.U)):=
 let e:=D.ballChart x r hw;let _:=D.instTop
 ⟨(e.continuousOn.comp_continuous continuous_subtype_val prop).subtype_mk _,fun W hW=>by
  convert (e.isOpen_image_of_subset_source (e.open_source.isOpenMap_subtype_val W hW)
   (coe_image_subset _ W)).preimage continuous_subtype_val using 1
  ext;exact⟨fun⟨q,h,r⟩=>r▸⟨_,⟨q,h,rfl⟩,rfl⟩,fun⟨_,⟨q,h,rfl⟩,r⟩=>⟨q,h,Subtype.ext r⟩⟩⟩
private theorem zG_HolQuot.isCoveringMap_proj {n : ℕ} (D : zG_HolQuot n) :@IsCoveringMap D.U
  D.Carrier _ D.instTop D.proj:=fun p=>by
 let _:=D.instTop;let _:=D.grp;let _:TopologicalSpace D.G:=⊥;have _:DiscreteTopology D.G:=⟨rfl⟩
 obtain⟨a,rfl⟩:=exists_rep p;obtain⟨r,hr,hb,wd⟩:=D.wand_ball a.2
 let hw:D.IsWandBall a.1 r:=⟨hr,hb,wd⟩;let e:=D.ballChart a.1 r hw;have⟨ec,eo⟩:=z1_z hw
 let fn (q:e.source) g:D.U:=D.actHomeo g ⟨e q.1,hb (e.map_source q.2)⟩;have pr (q:e.source) g:D.proj
  (fn q g)=q.1:=((D.proj_eq_iff _ _).mpr ⟨g,rfl⟩).symm.trans (z1_c hw q.2)
 refine(@z1_k _ _ D.G _ D.instTop _ _ D.proj continuous_quot_mk _ e.source e.open_source ⟨a,
   mem_ball_self hr,rfl⟩ (fun q=>⟨fn q.1 q.2,show D.proj _∈_ by rw[pr];exact q.1.2⟩) ⟨?_,fun⟨u,hu⟩=>
  let⟨g,hg⟩:=(D.proj_eq_iff _ _).mp (z1_c hw hu);⟨(⟨_,hu⟩,g),Subtype.ext (Subtype.ext hg.symm)⟩⟩
  pr (fun g=>(D.actHomeo g).continuous.comp ec) fun g=>(D.actHomeo g).isOpenMap.comp
   eo).to_isEvenlyCovered_preimage
 rintro⟨q,g⟩ ⟨s,k⟩ h;have m1:=e.map_source q.2;have m2:=e.map_source s.2
 have eq:D.act (k⁻¹*g) (e q.1)=e s.1:=by
  rw[D.act_mul _ _ _ (hb m1),show D.act g (e q.1)=D.act k (e s.1)from congrArg (val∘val) h,D.act_inv
   _ (hb m2)]
 obtain rfl:k=g:=inv_mul_eq_one.mp (by_contra fun b=>disjoint_left.mp (wd _ b) ⟨_,m1,eq⟩ m2)
 exact Prod.ext (Subtype.ext (e.injOn q.2 s.2 (by simpa[D.act_one _ (hb m1)]using eq))) rfl
private noncomputable instance zG_HolQuot.chartedSpace {n : ℕ} (D : zG_HolQuot n) :@ChartedSpace
  (EuclideanSpace ℂ (Fin n)) _ D.Carrier D.instTop:=
 let hs p:=Classical.epsilon_spec (p:=fun q:_×ℝ=>∃hw,p∈(D.ballChart q.1 q.2 hw).source)
  (let⟨a,ha⟩:=exists_rep p;let⟨r,hr,hb,hw⟩:=D.wand_ball a.2
   ⟨(a.1,r),⟨hr,hb,hw⟩,ha▸⟨a,mem_ball_self hr,rfl⟩⟩)
 ⟨{e|∃x r hw,e=D.ballChart x r hw},fun p=>D.ballChart _ _ (hs p).1,fun p=>(hs p).2,fun p=>⟨_,_,(hs
  p).1,rfl⟩⟩
private theorem z1_g {n : ℕ} {D : zG_HolQuot n} {F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ
  (Fin n)} (fm : ∀ x ∈ D.U, F x ∈ D.U) (fh : ContDiffOn ℂ ⊤ F D.U) {φ : D.Carrier → D.Carrier} (hφ :
  ∀ a : D.U, φ (D.proj a) = D.proj ⟨F a.1, fm a.1 a.2⟩) {a b : EuclideanSpace ℂ (Fin n)} {r s : ℝ}
  (u : D.IsWandBall a r) (v : D.IsWandBall b s) {z : EuclideanSpace ℂ (Fin n)} (h1 : z ∈ ball a r)
  (h2 : φ ((D.ballChart a r u).symm z) ∈ (D.ballChart b s v).source) :∃g,D.ballChart b s v (φ
  ((D.ballChart a r u).symm z))=D.act g (F z)∧(D.ballChart b s v∘φ∘(D.ballChart a r u).symm)=ᶠ[𝓝 z]
  D.act g∘F∧ContDiffAt ℂ ⊤ (D.act g∘F) z:=by
 obtain⟨g,e⟩:=(D.proj_eq_iff ⟨F z,fm z (u.2.1 h1)⟩ _).mp (by
  rw[z1_c v h2,←hφ ⟨z,u.2.1 h1⟩,D.ballChart_symm a r u h1])
 have d:=((D.act_hol g).contDiffAt (D.hU.mem_nhds (fm z (u.2.1 h1)))).comp z (fh.contDiffAt
  (D.hU.mem_nhds (u.2.1 h1)));refine⟨g,e, ?_,d⟩
 filter_upwards[isOpen_ball.mem_nhds h1,d.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (show
  D.act g (F z)∈_ by rw[←e];exact(D.ballChart b s v).map_source h2))]with y y1 c
 have c:D.act g (F y)∈ball b s:=c;change D.ballChart b s v (φ ((D.ballChart a r u).symm y))=D.act g
  (F y);rw[D.ballChart_symm a r u y1,hφ,(D.proj_eq_iff ⟨F y,fm y (u.2.1 y1)⟩ ⟨_,v.2.1 c⟩).mpr ⟨g,
  rfl⟩,←D.ballChart_symm b s v c,(D.ballChart b s v).right_inv c]
private theorem zG_HolQuot.transition_local {n : ℕ} (D : zG_HolQuot n) {x₁ x₂ : EuclideanSpace ℂ
 (Fin n)} {r₁ r₂ : ℝ} (hw₁ : D.IsWandBall x₁ r₁) (hw₂ : D.IsWandBall x₂ r₂) {z : EuclideanSpace ℂ
 (Fin n)} (hz : z ∈ ((D.ballChart x₁ r₁ hw₁).symm.trans (D.ballChart x₂ r₂ hw₂)).source) :∃g:D.G,
 D.act g z=(D.ballChart x₂ r₂ hw₂) ((D.ballChart x₁ r₁ hw₁).symm z)∧((D.ballChart x₁ r₁
 hw₁).symm.trans (D.ballChart x₂ r₂ hw₂))=ᶠ[𝓝 z] D.act g:=
 let⟨g,h,e,_⟩:=z1_g (φ:=id) (fun _ h=>h) contDiffOn_id (fun _=>rfl) hw₁ hw₂ hz.1 hz.2;⟨g,h.symm,e⟩
private theorem zG_HolQuot.isManifold {n : ℕ} (D : zG_HolQuot n) :@IsManifold ℂ _ (EuclideanSpace ℂ
  (Fin n)) _ _ (EuclideanSpace ℂ (Fin n)) _ (complexModel n) ⊤ D.Carrier D.instTop D.chartedSpace:=
  isManifold_of_contDiffOn (complexModel n) ⊤ D.Carrier fun _ _ ⟨_,_,u,r⟩ ⟨_,_,v,t⟩ _ h=>by
 subst r t;obtain⟨_,_,e,c⟩:=z1_g (φ:=id) (fun _ h=>h) contDiffOn_id (fun _=>rfl) u v h.1.1 h.1.2
 exact(c.congr_of_eventuallyEq e).contDiffWithinAt
private theorem zG_HolQuot.descendCover {n : ℕ} (D : zG_HolQuot n) (F Finv : EuclideanSpace ℂ (Fin
  n) → EuclideanSpace ℂ (Fin n)) (hF_mem : ∀ x ∈ D.U, F x ∈ D.U) (hFinv_mem : ∀ x ∈ D.U, Finv x ∈
  D.U) (hleft : ∀ x ∈ D.U, Finv (F x) = x) (hright : ∀ x ∈ D.U, F (Finv x) = x) (hF_hol : ContDiffOn
  ℂ ⊤ F D.U) (hFinv_hol : ContDiffOn ℂ ⊤ Finv D.U) (ρ : D.G → D.G) (hρ_one : let _ := D.grp; ρ 1 =
  1) (hρ_mul : let _ := D.grp; ∀ g h, ρ (g * h) = ρ g * ρ h) (hF_eq : ∀ g : D.G, ∀ x ∈ D.U, F (D.act
  g x) = D.act (ρ g) (F x)) {k : ℕ} (_hk : 1 ≤ k) (s : Fin k → D.G) (hs_cov : let _ := D.grp; ∀ h :
  D.G, ∃ i g, h = ρ g * s i) (hs_disj : let _ := D.grp; ∀ (i j : Fin k) (g : D.G), s i = ρ g * s j →
  i = j) :
 let _:TopologicalSpace D.Carrier:=D.instTop
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) D.Carrier:=D.chartedSpace
 ∃φ:D.Carrier→D.Carrier,(∀a:D.U,φ (D.proj a)=D.proj ⟨F a.1,hF_mem a.1 a.2⟩)∧
  IsHolomorphicCoveringOfDegree n φ k:=by
 let c:=EuclideanSpace ℂ (Fin n)
 let _:=D.grp;let _:=D.instTop;let _:=D.chartedSpace;have _:=D.isManifold;have _:=hρ_one;have _:=
  hρ_mul;let f:=z1_x D hFinv_mem hF_mem hright hleft hFinv_hol hF_hol
 let φ:D.Carrier→D.Carrier:=lift (D.proj∘f.symm)
  fun a _ ⟨g,h⟩=>(D.proj_eq_iff _ _).mpr ⟨ρ g,by dsimp[f,z1_x];rw[h,hF_eq g a.1 a.2]⟩
 have l:Continuous φ:=continuous_quot_lift _ (continuous_quot_mk.comp f.symm.continuous)
 have ev q:IsEvenlyCovered φ q (Fin k):=by
  obtain⟨b,rfl⟩:=exists_rep q;obtain⟨r,J,d,N⟩:=D.wand_ball b.2
  let o:D.IsWandBall b.1 r:=⟨J,d,N⟩;let e:=D.ballChart b.1 r o;have⟨O,P⟩:=z1_z o
  let B (v:e.source) i:=D.proj (f (D.actHomeo (s i) ⟨e v.1,d (e.map_source v.2)⟩))
  have w (v:e.source) i:=D.act_mem (s i) _ (d (e.map_source v.2));have pr v i:φ (B v i)=v.1:=
   ((D.proj_eq_iff _ _).mpr ⟨s i,hright _ (w v i)⟩).symm.trans (z1_c o v.2)
  have fe g {x} (hx:x∈D.U):F (D.act g (Finv x))=D.act (ρ g) x:=by
   rw[hF_eq _ _ (hFinv_mem _ hx),hright _ hx]
  refine z1_k l e.open_source ⟨b,mem_ball_self J,rfl⟩ (fun u=>⟨B u.1 u.2,show φ _∈_ by
    rw[pr];exact u.1.2⟩)
   ⟨?_, ?_⟩ pr (fun i=>continuous_quot_mk.comp (f.continuous.comp ((D.actHomeo (s
    i)).continuous.comp O)))
   fun i=>D.isOpenMap_proj.comp (f.isOpenMap.comp ((D.actHomeo (s i)).isOpenMap.comp P))
  · rintro⟨u,i⟩ ⟨v,j⟩ h;obtain⟨g,S⟩:=(D.proj_eq_iff _ _).mp (congrArg val h)
    have t:=e.map_source u.2;have L:=e.map_source v.2
    have H:D.act ((s j)⁻¹*(ρ g*s i)) (e u.1)=e v.1:=by
     rw[D.act_mul _ _ _ (d t),D.act_mul _ _ _ (d t),←fe g (w u i),←show F (Finv (D.act (s j) (e
      v.1)))=F (D.act g (Finv (D.act (s i) (e u.1))))from congrArg F S,hright _ (w v j),D.act_inv _
      (d L)]
    have E:=by_contra fun V=>disjoint_left.mp (N _ V) ⟨_,t,H⟩ L
    exact Prod.ext (Subtype.ext (e.injOn u.2 v.2 (by rwa[E,D.act_one _ (d t)]at H)))
     (hs_disj _ _ g (inv_mul_eq_one.mp E)).symm
  · rintro⟨p,m⟩;obtain⟨a,rfl⟩:=exists_rep p
    obtain⟨h,T⟩:=(D.proj_eq_iff _ _).mp (z1_c o m);obtain⟨i,g,rfl⟩:=hs_cov h;have M:=w ⟨_,m⟩ i
    exact⟨(⟨_,m⟩,i),Subtype.ext ((D.proj_eq_iff _ _).mpr ⟨g,by
     rw[←hleft a.1 a.2];exact(congrArg Finv ((fe g M).trans ((D.act_mul _ _ _ (d (e.map_source
      m))).symm.trans T.symm))).symm.trans (hleft _ (D.act_mem g _ (hFinv_mem _ M)))⟩)⟩
 refine⟨φ,fun _=>rfl,contMDiff_iff.mpr ⟨l,fun p q z K=> ?_⟩,fun q=>(ev
  q).to_isEvenlyCovered_preimage,fun q=>by
  rw[←Nat.card_congr (ev q).fiberHomeomorph.toEquiv,Nat.card_fin]⟩
 have⟨_,_,u,y⟩:=chart_mem_atlas (c) p;have⟨_,_,v,A⟩:=chart_mem_atlas (c) q
 obtain⟨_,_,R,Q⟩:=z1_g hF_mem hF_hol (fun _=>rfl) u v (show z∈(D.ballChart _ _ u).target by
  simpa[complexModel,extChartAt,y]using K.1) (by simpa[complexModel,extChartAt,y,A]using K.2)
 exact(Q.congr_of_eventuallyEq (by simpa[complexModel,extChartAt,y,A]using R)).contDiffWithinAt
private theorem zG_HolQuot.volumeForm_and_measure {n : ℕ} (D : zG_HolQuot n) (w : EuclideanSpace ℂ
  (Fin n) → ℝ) (hw_pos : ∀ x ∈ D.U, 0 < w x) (hw_smooth : ContDiffOn ℝ ⊤ w D.U) (hw_inv : ∀ g : D.G,
  ∀ x ∈ D.U, w (D.act g x) * ‖det (fderiv ℂ (D.act g) x).toLinearMap‖ ^ 2 = w x) (FD : Set
  (EuclideanSpace ℂ (Fin n))) (hFD_meas : MeasurableSet FD) (hFD_sub : FD ⊆ D.U) (hFD_uniq : ∀ x ∈
  D.U, ∃! g : D.G, D.act g x ∈ FD) :
 let _:TopologicalSpace D.Carrier:=D.instTop
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) D.Carrier:=D.chartedSpace
 let hMeas:MeasurableSpace D.Carrier:=borel D.Carrier
 ∃(Ω:RealVolumeForm n D.Carrier) (μ:@Measure D.Carrier hMeas),IsSmoothNowhereVanishingForm n Ω∧μ
  univ=∫⁻x in FD,ENNReal.ofReal (w x)∂volume∧(∀(F:EuclideanSpace ℂ (Fin n)→EuclideanSpace ℂ (Fin n))
  (φ:D.Carrier→D.Carrier) (k:ℕ),1≤k→(hFm:∀x∈D.U,F x∈D.U)→ContDiffOn ℂ ⊤ F D.U→(∀a:D.U,φ (D.proj a)=
  D.proj ⟨F a.1,hFm a.1 a.2⟩)→IsHolomorphicCoveringOfDegree n φ k→(∀x∈D.U,w (F x)*‖det (fderiv ℂ F
  x).toLinearMap‖^2=(k:ℝ)*w x)→PullsBackVolumeFormBy n Ω φ (k:ℝ)∧(∀W:Set D.Carrier,IsOpen W→InjOn φ
  W→μ (φ '' W)=(k:ENNReal)*μ W)):=by
 let E:=EuclideanSpace ℂ (Fin n);let _:=D.grp;let _:=D.hCnt;let _:=D.instTop
 let _:=D.chartedSpace;have _:=D.secondCountable;let mC:MeasurableSpace D.Carrier:=borel _
 have _:@BorelSpace D.Carrier D.instTop mC:=⟨rfl⟩;let I:=realModel n
 have _:IsManifold I ⊤ D.Carrier:=isManifold_of_contDiffOn I ⊤ _ fun _ _ ⟨_,_,u,r⟩ ⟨_,_,v,t⟩ _ h=>by
  subst r t;obtain⟨_,_,e,c⟩:=z1_g (φ:=id) (fun _ h=>h) contDiffOn_id (fun _=>rfl) u v h.1.1 h.1.2
  exact((c.restrict_scalars ℝ).congr_of_eventuallyEq e).contDiffWithinAt
 have md {M:Type} [TopologicalSpace M] [ChartedSpace E M] {f:M→D.Carrier} {p} {G:E→E}
  (hc:ContinuousAt f p) (hG:ContDiffAt ℂ ⊤ G (extChartAt I p p))
  (V:writtenInExtChartAt I I p f=ᶠ[𝓝 (extChartAt I p p)] G):
  mfderiv I I f p=(fderiv ℂ G (extChartAt I p p)).restrictScalars ℝ:=
  have d:=(hG.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ;
  (dif_pos (by
    rw[mdifferentiableAt_iff];exact⟨hc,(d.differentiableAt.congr_of_eventuallyEq
     V).differentiableWithinAt⟩):
   mfderiv _ _ _ _=_).trans (by
    rw[show range I=univ by simp[I,realModel],fderivWithin_univ,V.fderiv_eq,d.fderiv])
 have ed (L:E→L[ℂ] E):det (L.restrictScalars ℝ).toLinearMap=‖det L.toLinearMap‖^2:=by
  let q:=(EuclideanSpace.equiv (Fin n) ℂ).toLinearEquiv;rw[←det_conj (L.restrictScalars
   ℝ).toLinearMap (q.restrictScalars ℝ),←det_conj L.toLinearMap q,←zG_realDet_eq_norm_sq];rfl
 have sc (L:E→L[ℂ] E) v:z1_e n (L∘v)=‖det L.toLinearMap‖^2*z1_e n v:=ed L▸(z1_d n).det_comp
  (L.restrictScalars ℝ).toLinearMap v;have ca p:∃a r u,chartAt E p=D.ballChart a r u∧chartAt E p p∈
  ball a r:=let⟨a,r,u,e⟩:=chart_mem_atlas E p;⟨a,r,u,e,by
  rw[e];exact(D.ballChart a r u).map_source (e▸mem_chart_source E p)⟩
 let Ω:RealVolumeForm n D.Carrier:=fun p=>w (chartAt E p p)•z1_e n
 have hΩ:IsSmoothNowhereVanishingForm n Ω:=⟨fun p=>
  let⟨_,_,u,_,J⟩:=ca p
  smul_ne_zero (hw_pos _ (u.2.1 J)).ne' fun h=>one_ne_zero ((z1_d n).det_self.symm.trans (congrArg
   (· (z1_d n)) h)),
  fun _ ⟨a,r,u,e1⟩=>e1▸((hw_smooth.mono (u.2.1:(D.ballChart a r u).target⊆_)).smul (contDiffOn_const
    (c:=z1_e n))).congr fun z J=>by
   let e:=D.ballChart a r u;have⟨_,_,v,P,_⟩:=ca (e.symm z)
   obtain⟨g,H,V⟩:=D.transition_local u v ⟨J,P▸mem_chart_source E (e.symm z)⟩
   rw[md (e.symm.continuousOn.continuousAt (isOpen_ball.mem_nhds J)) ((D.act_hol g).contDiffAt
    (D.hU.mem_nhds (u.2.1 J))) (V.mono fun _ h=>by change chartAt E _ (e.symm _)=_;rwa[P])]
   ext y;change w (chartAt E _ _)*z1_e n (⇑(fderiv ℂ (D.act g) z)∘y)=w z*z1_e n y
   rw[P,←H,sc (fderiv ℂ (D.act g) z) y,←mul_assoc,hw_inv g z (u.2.1 J)]⟩
 let N:=volume.withDensity fun x=>ENNReal.ofReal (w x);let pS (T:Set E):=D.proj '' (val⁻¹'T)
 have cm {Y} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s T:Set E} {f:E→Y}
  (tm:MeasurableSet T) (ts:T⊆s) (hf:ContinuousOn f s) {A:Set Y} (am:MeasurableSet A):
  MeasurableSet (T∩f⁻¹'A):=by
  rw[←image_preimage_coe];exact(MeasurableEmbedding.subtype_coe tm).measurableSet_image.mpr
   ((hf.comp_continuous continuous_subtype_val (ts ·.2)).measurable am)
 have a2 {G:E→E} {c:ℝ} (hc:0≤c) (gh:ContDiffOn ℂ ⊤ G D.U)
  (gw:∀x∈D.U,w (G x)*‖det (fderiv ℂ G x).toLinearMap‖^2=c*w x)
  {S} (R:MeasurableSet S) (K:S⊆D.U) (gi:InjOn G S):MeasurableSet (G '' S)∧N (G '' S)= .ofReal c*N S
   :=by
  have hd x (h:x∈S):=(((gh.contDiffAt (D.hU.mem_nhds (K h))).differentiableAt (by
   simp)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt (s:=S)
  have hm:=measurable_image_of_fderivWithin R hd gi;refine⟨hm, ?_⟩;rw[withDensity_apply _ hm,
   withDensity_apply _ R,lintegral_image_eq_lintegral_abs_det_fderiv_mul (μ:=volume) R hd gi,←
   lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_congr_fun R fun x h=>by
   change ENNReal.ofReal |LinearMap.det _| *_=_;rw[ed,abs_of_nonneg (sq_nonneg _),←
    ENNReal.ofReal_mul (sq_nonneg _),mul_comm,gw x (K h),ENNReal.ofReal_mul hc]
 have pm:@Measurable _ _ _ mC D.proj:=measurable_iff_comap_le.mpr (by
  rw[BorelSpace.measurable_eq (α:=D.U),←borel_comap];exact borel_anti (continuous_iff_le_induced.mp
   continuous_quot_mk));let μ:Measure D.Carrier:=((N.comap val).restrict (val⁻¹'FD)).map D.proj
 have a4 {A} (hA:MeasurableSet A):μ A=N (FD∩val '' (D.proj⁻¹'A)):=by
  rw[Measure.map_apply pm hA,Measure.restrict_apply (pm hA),(MeasurableEmbedding.subtype_coe
   D.hU.measurableSet).comap_apply,image_inter_preimage,inter_comm]
 have a5 {x r} (l:D.IsWandBall x r) {T} (tm:MeasurableSet T) (tb:T⊆ball x r):μ (pS T)=N T:=by
  have o:=tb.trans l.2.1;let Sg g:=T∩D.act g⁻¹'FD
  have gm g:=cm tm o (D.act_hol g).continuousOn hFD_meas
  have Z g:MeasurableSet (D.act g '' Sg g)∧N (D.act g '' Sg g)=N (Sg g):=by
   simpa using a2 zero_le_one (D.act_hol g) (by simpa using hw_inv g) (gm g)
     (inter_subset_left.trans o)
    fun _ a _ b h=>by simpa[D.act_inv g (o a.1),D.act_inv g (o b.1)]using congrArg (D.act g⁻¹) h
  rw[a4 (@z1_n _ _ _ D.instTop _ mC _ ⟨rfl⟩ D.proj continuous_quot_mk D.isOpenMap_proj _ _
    (isOpen_ball.preimage continuous_subtype_val) (fun _ a _ b h=>Subtype.ext (D.wand_injOn l a b
    h)) (measurable_subtype_coe tm) (preimage_mono tb)),show FD∩val '' (D.proj⁻¹'pS T)=⋃g,D.act g ''
    Sg g from Set.ext fun y=>⟨fun⟨hy,_,⟨a,ha,r⟩,e⟩=>let⟨g,H⟩:=(D.proj_eq_iff _ _).mp r;
   mem_iUnion.mpr ⟨g,a.1,⟨ha,by rwa[mem_preimage,←H,e]⟩,H.symm.trans e⟩,
   fun h=>let⟨g,z,⟨J,H⟩,ey⟩:=mem_iUnion.mp h;
    ⟨ey▸H,⟨_,D.act_mem g z (o J)⟩,⟨⟨z,o J⟩,J,sound ⟨g,rfl⟩⟩,ey⟩⟩,
   measure_iUnion (f:=fun g=>D.act g '' Sg g) (fun g k h=>disjoint_left.mpr fun _ ⟨y,⟨t1,f1⟩,r1⟩ ⟨z,
     ⟨t2,f2⟩,r2⟩=>by
    obtain rfl:=D.wand_injOn l (tb t1) (tb t2) ((sound (b:=⟨_,D.act_mem g y (o t1)⟩) ⟨g,rfl⟩).trans
     ((congrArg D.proj (Subtype.ext (r1.trans r2.symm))).trans (sound (b:=⟨_,D.act_mem k z (o t2)⟩)
     ⟨k,rfl⟩).symm))
    exact h ((hFD_uniq y (o t1)).unique f1 f2)) fun g=>(Z g).1,
   tsum_congr fun g=>(Z g).2,
   ←measure_iUnion (fun _ _ h=>disjoint_left.mpr fun z a b=>h ((hFD_uniq z (o a.1)).unique a.2 b.2))
    gm,
   show(⋃g,Sg g)=T from Set.ext fun z=>⟨fun h=>let⟨_,a,_⟩:=mem_iUnion.mp h;a,fun h=>
    let⟨g,H,_⟩:=hFD_uniq z (o h);mem_iUnion.mpr ⟨g,h,H⟩⟩]
 refine⟨Ω,μ,hΩ,by simp[N,a4 .univ,inter_eq_left.mpr hFD_sub,withDensity_apply _ hFD_meas],
  fun F φ k _ hFm fh a3 cv fw=>⟨fun p v=> ?_,fun W hW wi=> ?_⟩⟩
 · have⟨a,r,u,e1,z1⟩:=ca p;obtain⟨_,_,u2,P,_⟩:=ca (φ p);have zU:=u.2.1 z1
   have sy:(D.ballChart a r u).symm (chartAt E p p)=p:=by
    rw[←e1];exact(chartAt E p).left_inv (mem_chart_source E p)
   obtain⟨g,H,V,hc⟩:=z1_g hFm fh a3 u u2 z1 (by rw[sy,←P];exact mem_chart_source E (φ p))
   rw[md cv.1.continuous.continuousAt hc (V.mono fun _ h=>by
    change chartAt E _ (φ ((chartAt E p).symm _))=_;rwa[e1,P])];let z:=chartAt E p p;change w
    (chartAt E (φ p) (φ p))*z1_e n (⇑(fderiv ℂ (D.act g∘F) z)∘v)=k*(w z*z1_e n v)
   rw[P,←sy,H,sc (fderiv ℂ (D.act g∘F) z) v,fderiv_comp z (((D.act_hol g).contDiffAt (D.hU.mem_nhds
     (hFm _ zU))).differentiableAt (by simp))
    ((fh.contDiffAt (D.hU.mem_nhds zU)).differentiableAt (by simp)),
    show LinearMap.det ((fderiv ℂ _ _).comp _).toLinearMap=_ from det_comp _ _,norm_mul,mul_pow,←
     mul_assoc,←mul_assoc,hw_inv g _ (hFm _ zU),fw _ zU,mul_assoc]
 · obtain⟨Bm,bm,bd,bu,bG⟩:=z1_t (S:={O|IsOpen O∧O⊆W∧∀B,MeasurableSet B→B⊆O→μ (φ '' B)=k*μ B})
     ⟨isOpen_empty,empty_subset _,fun _ _ s=>by simp[subset_empty_iff.mp s]⟩ (fun _ h=>h.1) (fun _ h
     =>h.2.1)
    fun p hp=>by
     obtain⟨a,rfl⟩:=exists_rep p;obtain⟨r1,a7,b1,w1⟩:=D.wand_ball a.2;obtain⟨r2,a1,b2,w2⟩:=
      D.wand_ball (hFm a.1 a.2);obtain⟨d,hd,db⟩:=Metric.mem_nhds_iff.mp (inter_mem
      ((fh.continuousOn.continuousAt (D.hU.mem_nhds a.2)).preimage_mem_nhds (ball_mem_nhds _ a1))
      ((D.hU.isOpenMap_subtype_val _ (hW.preimage continuous_quot_mk)).mem_nhds ⟨a,hp,rfl⟩));have Z
      :=ball_subset_ball (x:=a.1) (min_le_left r1 d);let l:D.IsWandBall a.1 _:=⟨lt_min a7 hd,Z.trans
      b1,fun g h=>(w1 g h).mono (image_mono Z) Z⟩;let e:=D.ballChart a.1 _ l;have a0 {z} (h:z∈ball
      a.1 (min r1 d)):=db (ball_subset_ball (min_le_right _ _) h)
     have sW:e.source⊆W:=fun _ ⟨u,hu,eu⟩=>let⟨v,hv,ev⟩:=(a0 hu).2;eu▸Subtype.ext ev▸hv
     refine⟨e.source,⟨e.open_source,sW,fun B hB Q=> ?_⟩,⟨a,mem_ball_self l.1,rfl⟩⟩
     have sb:e '' B⊆ball a.1 (min r1 d):=image_subset_iff.mpr fun _ m=>e.mapsTo (Q m);have K:=
      sb.trans l.2.1;have R:MeasurableSet (e '' B):=e.image_eq_target_inter_inv_preimage Q▸cm
      isOpen_ball.measurableSet Subset.rfl e.continuousOn_invFun hB
     have pB:pS (e '' B)=B:=Set.ext fun q=>⟨fun⟨u,⟨y,h,r⟩,t⟩=>by
       rwa[←t,show u=⟨e y,K ⟨y,h,rfl⟩⟩from Subtype.ext r.symm,z1_c l (Q h)],
      fun h=>⟨⟨_,K ⟨q,h,rfl⟩⟩,⟨q,h,rfl⟩,z1_c l (Q h)⟩⟩
     have eq {q} (h:q∈B):φ q=D.proj ⟨F (e q),hFm _ (K ⟨q,h,rfl⟩)⟩:=(congrArg φ (z1_c l (Q
      h)).symm).trans (a3 _);have⟨fm,a6⟩:=a2 k.cast_nonneg fh fw R K fun _ ⟨_,h1,r⟩ _ ⟨_,h2,t⟩ hf=>r
      ▸t▸congrArg e (wi (sW (Q h1)) (sW (Q h2)) ((eq h1).trans ((congrArg D.proj (Subtype.ext (by
      dsimp;rwa[r,t]))).trans (eq h2).symm)));rw[show φ '' B=pS (F '' (e '' B))from Set.ext fun _=>
      ⟨fun⟨q,h,r⟩=>⟨⟨_,hFm _ (K ⟨q,h,rfl⟩)⟩,mem_image_of_mem F ⟨q,h,rfl⟩,(eq h).symm.trans r⟩,fun⟨_,
      ⟨_,⟨q,h,rfl⟩,r⟩,t⟩=>⟨q,h,t▸(eq h).trans (congrArg D.proj (Subtype.ext r))⟩⟩,a5 ⟨a1,b2,w2⟩ fm
      fun _ ⟨_,y,r⟩=>r▸(a0 (sb y)).1,a6,ENNReal.ofReal_natCast,←a5 l R sb,pB]
   have bs m:Bm m⊆W:=let⟨_,h,s⟩:=bG m;s.trans h.2.1
   rw[←bu,image_iUnion,measure_iUnion (f:=fun m=>φ '' Bm m) (fun i j h=>disjoint_left.mpr fun _ ⟨p,
    hp,r⟩ ⟨q,hq,t⟩=>disjoint_left.mp (bd h) hp (wi (bs i hp) (bs j hq) (r.trans t.symm)▸hq)) (fun m
    =>@z1_n _ _ D.instTop D.instTop mC mC ⟨rfl⟩ ⟨rfl⟩ _ cv.1.continuous cv.2.1.isOpenMap _ _ hW wi
    (bm m) (bs m)),tsum_congr fun m=>let⟨_,h,s⟩:=bG m;h.2.2 _ (bm m) s,ENNReal.tsum_mul_left,←
    measure_iUnion bd bm]
end
/-- Universal orientation-preservation and degree-scaling identity for holomorphic covering maps:
every `C`-linear endomorphism `A` of `C^n` satisfies `det_R(A) = ||det_C(A)||^2` (strictly
positive when `det_C(A) != 0`), and whenever a `k`-sheeted covering map `phi : M -> M` (`k >= 1`)
of a finite-positive-measure second-countable Borel space locally scales `mu` by a real constant
`c >= 0` on injective open sets, `c` is forced to equal `k` and `phi` preserves `mu` under
pushforward. -/
theorem holomorphic_orientation_and_volume_degree :
    (∀ (n : ℕ) (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)),
      realDet A = ‖LinearMap.det A‖ ^ 2 ∧
        (LinearMap.det A ≠ 0 → 0 < realDet A)) ∧
    ∀ {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M]
      (μ : MeasureTheory.Measure M) (φ : M → M) (k : ℕ) (c : ℝ),
      1 ≤ k → 0 < μ Set.univ → μ Set.univ < ⊤ → 0 ≤ c →
      IsCoveringMap φ → (∀ q : M, Nat.card (φ ⁻¹' {q}) = k) →
      (∀ U : Set M, IsOpen U → Set.InjOn φ U → μ (φ '' U) = ENNReal.ofReal c * μ U) →
      c = (k : ℝ) ∧ MeasureTheory.Measure.map φ μ = μ := by
 exact⟨fun n A=>⟨zG_realDet_eq_norm_sq n A,fun _=>by rw[zG_realDet_eq_norm_sq];positivity⟩,
  zG_covering_measure_rigidity⟩
section
open Set Filter Topology MeasureTheory Metric Function Finset Polynomial Real Subtype Matrix ZMod
open intervalIntegral Submodule Prod Module
open Nat (prime_two prime_three prime_five prime_seven prime_dvd_prime_iff_eq)
open Fin (lastCases sum_univ_three forall_fin_two)
private def z1_b (a b : ℕ) (u : ℤ × ℤ × ℤ) :ℤ×ℤ×ℤ:=(u.1^2-(a*b:ℤ)*u.2.1*u.2.2,(a:ℤ)*u.2.2^2-u.1*
 u.2.1,(b:ℤ)*u.2.1^2-u.1*u.2.2)
private theorem zG_cubicMul_comm (a b : ℕ) (u v : ℤ × ℤ × ℤ) :cubicMul a b u v=cubicMul a b v u:=by
 ext<;>simp[cubicMul]<;>ring
private theorem zG_cubicMul_assoc (a b : ℕ) (u v w : ℤ × ℤ × ℤ) :cubicMul a b (cubicMul a b u v) w=
 cubicMul a b u (cubicMul a b v w):=by ext<;>simp[cubicMul]<;>ring
private theorem zG_cubicMul_one (a b : ℕ) (u : ℤ × ℤ × ℤ) :cubicMul a b u (1,0,0)=u:=by
 ext<;>simp[cubicMul]
private theorem zG_one_cubicMul (a b : ℕ) (u : ℤ × ℤ × ℤ) :cubicMul a b (1,0,0) u=u:=by
 ext<;>simp[cubicMul]
private theorem z1_m (a b : ℕ) (u : ℤ × ℤ × ℤ) :cubicMul a b u (z1_b a b u)=(cubicNorm a b u,0,0):=
 by ext<;>simp[cubicMul,z1_b,cubicNorm]<;>ring
private theorem zG_cubicNorm_mul (a b : ℕ) (u v : ℤ × ℤ × ℤ) :cubicNorm a b (cubicMul a b u v)=
 cubicNorm a b u*cubicNorm a b v:=by simp only[cubicNorm,cubicMul];ring
private theorem zG_posCbrt_nonneg (m : ℕ) :0≤posCbrt m:=rpow_nonneg m.cast_nonneg _
private theorem zG_posCbrt_cube (m : ℕ) :posCbrt m^3=(m:ℝ):=by
 rw[posCbrt,←rpow_natCast,←rpow_mul m.cast_nonneg];norm_num
private theorem zG_posCbrt_prod (a b : ℕ) :posCbrt (a*b^2)*posCbrt (a^2*b)=((a*b:ℕ):ℝ):=
 (Odd.strictMono_pow (n:=3) ⟨1,rfl⟩).injective (by
 rw[mul_pow,zG_posCbrt_cube,zG_posCbrt_cube];push_cast;ring)
private theorem z1_i (a b : ℕ) :posCbrt (a*b^2)^2=b*posCbrt (a^2*b):=(Odd.strictMono_pow (n:=3) ⟨1,
  rfl⟩).injective (by
 rw[←pow_mul,mul_comm 2,pow_mul,mul_pow,zG_posCbrt_cube,zG_posCbrt_cube];push_cast;ring)
private theorem zG_omega_re_im :eisensteinOmega.re= -1/2∧eisensteinOmega.im=sqrt 3/2∧
  (eisensteinOmega^2).re= -1/2∧(eisensteinOmega^2).im= -(sqrt 3/2)∧eisensteinOmega^2+eisensteinOmega
  +1=0∧eisensteinOmega^3=1:=by
 have h:eisensteinOmega^2+eisensteinOmega+1=0:=Complex.ext
  (by simp[sq,eisensteinOmega];linarith[sq_sqrt (by norm_num:(0:ℝ)≤3)]) (by
   simp[sq,eisensteinOmega];ring)
 have q:eisensteinOmega^2= -eisensteinOmega-1:=by linear_combination h
 exact⟨by simp[eisensteinOmega],by simp[eisensteinOmega],by rw[q];simp[eisensteinOmega];ring,
  by rw[q];simp[eisensteinOmega],h,by linear_combination (eisensteinOmega-1)*h⟩
private theorem zG_cubicRealEmb_mul (a b : ℕ) (u v : ℤ × ℤ × ℤ) :cubicRealEmb a b (cubicMul a b u v)
  =cubicRealEmb a b u*cubicRealEmb a b v:=by
 have p:=zG_posCbrt_prod a b;have c:posCbrt (a^2*b)^2=a*posCbrt (a*b^2):=by
  simpa[mul_comm b,mul_comm (b^2)]using z1_i b a
 simp only[cubicRealEmb,cubicMul];push_cast at p⊢
 linear_combination -(u.2.1*v.2.2+u.2.2*v.2.1:ℝ)*p-(u.2.1*v.2.1)*z1_i a b-(u.2.2*v.2.2)*c
private theorem zG_cubicComplexEmb_mul (a b : ℕ) (u v : ℤ × ℤ × ℤ) :cubicComplexEmb a b (cubicMul a
  b u v)=cubicComplexEmb a b u*cubicComplexEmb a b v:=by
 let w:=eisensteinOmega;have p:(posCbrt (a*b^2):ℂ)*posCbrt (a^2*b)=a*b:=mod_cast zG_posCbrt_prod a b
 have c:(posCbrt (a*b^2):ℂ)^2=b*posCbrt (a^2*b):=mod_cast z1_i a b
 have d:(posCbrt (a^2*b):ℂ)^2=a*posCbrt (a*b^2):=mod_cast (by
  simpa[mul_comm]using z1_i b a:posCbrt _^2=_);simp only[cubicComplexEmb,cubicMul];push_cast
 linear_combination -((u.2.1*v.2.2+u.2.2*v.2.1:ℂ)*w^3)*p-u.2.1*v.2.1*w^2*c-u.2.2*v.2.2*w^4*d-(a*b*
  (u.2.1*v.2.2+u.2.2*v.2.1)+a*(u.2.2*v.2.2)*posCbrt (a*b^2)*w)*zG_omega_re_im.2.2.2.2.2
private theorem zG_cubicComplexEmb_re_im (a b : ℕ) (u : ℤ × ℤ × ℤ) :(cubicComplexEmb a b u).re=(u.1:
  ℝ)-((u.2.1:ℝ)*posCbrt (a*b^2)+(u.2.2:ℝ)*posCbrt (a^2*b))/2∧(cubicComplexEmb a b u).im=sqrt 3/2*
  ((u.2.1:ℝ)*posCbrt (a*b^2)-(u.2.2:ℝ)*posCbrt (a^2*b)):=by
 have⟨e,c,f,d,_⟩:=zG_omega_re_im
 exact⟨by simp[cubicComplexEmb,e,c,f,d];ring,by simp[cubicComplexEmb,e,c,f,d];ring⟩
private theorem zG_cubicNorm_eq_emb (a b : ℕ) (u : ℤ × ℤ × ℤ) :(cubicNorm a b u:ℝ)=cubicRealEmb a b
  u*‖cubicComplexEmb a b u‖^2:=by
 have⟨h,g⟩:=zG_cubicComplexEmb_re_im a b u;let c:=posCbrt (a*b^2);let d:=posCbrt (a^2*b)
 rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,h,g,cubicRealEmb,cubicNorm]
 have e:=zG_posCbrt_cube (a*b^2);have f:=zG_posCbrt_cube (a^2*b);have p:=zG_posCbrt_prod a b;
  push_cast at*;linear_combination -(u.2.1:ℝ)^3*e-u.2.2^3*f+3*u.1*u.2.1*u.2.2*p-(u.1+u.2.1*c+u.2.2*
  d)*(u.2.1*c-u.2.2*d)^2/4*sq_sqrt (by norm_num:(0:ℝ)≤3)
private theorem zG_inert_mod_prime {a b p : ℕ} (hp : Nat.Prime p) (hpa : ¬ (p ∣ a)) (hpb : ¬ (p ∣
  b)) (hnc : ¬ ∃ r : ZMod p, r ^ 3 = (a : ZMod p) * b ^ 2) (u : ℤ × ℤ × ℤ) (hdvd : (p : ℤ) ∣
  cubicNorm a b u) :(p:ℤ)∣u.1∧(p:ℤ)∣u.2.1∧(p:ℤ)∣u.2.2:=by
 let _:=hpa;let _:Fact p.Prime:=⟨hp⟩;let Z t:=intCast_zmod_eq_zero_iff_dvd t p
 have v:(b:ZMod p)≠0:=hpb∘(natCast_eq_zero_iff b p).mp;let c:ZMod p:=a*b^2;let Q:(ZMod p)[X]:=X^3-C
  c;have s:Q.Monic:=monic_X_pow_sub_C c (by omega);have q:Q.natDegree=3:=natDegree_X_pow_sub_C
 have D {F:(ZMod p)[X]} (d1:F.natDegree=1) (h:F∣Q):False:=
   let⟨r,hr⟩:=exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq_of_pos zero_lt_one).mpr d1)
  hnc ⟨r,sub_eq_zero.mp (by simpa[Q]using eval_eq_zero_of_dvd_of_eval_eq_zero h hr)⟩
 let _:Fact (Irreducible Q):=⟨⟨fun h=>by
   have:=natDegree_eq_zero_of_isUnit h;omega,fun A B h=>by
  by_contra n;have⟨E,G⟩:=mul_ne_zero_iff.mp (h▸s.ne_zero);have⟨K,L⟩:=not_or.mp n
  have w {F:(ZMod p)[X]} (f:F≠0) (hu:¬IsUnit F):1≤F.natDegree:=Nat.pos_of_ne_zero fun z=>hu
   (eq_C_of_natDegree_eq_zero z▸isUnit_C.mpr (IsUnit.mk0 _ fun e=>f ((eq_C_of_natDegree_eq_zero
   z).trans (by simp[e]))));have:=w E K;have:=w G L;have:=q.symm.trans (h▸natDegree_mul E G)
  exact(show A.natDegree=1∨B.natDegree=1 by omega).elim (D · ⟨B,h⟩) (D
  · ⟨A,h.trans (mul_comm A B)⟩)⟩⟩
 let d:=AdjoinRoot.powerBasis s.ne_zero;let B:=d.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim
  _).trans q))
 have o (i:Fin 3):B i=d.gen^i.1:=by simp[B]
 have H:d.gen^3=AdjoinRoot.of Q c:=sub_eq_zero.mp (by simpa[d,Q]using AdjoinRoot.eval₂_root Q)
 let x:ZMod p:=u.1;let y:ZMod p:=u.2.1;let z:=(b:ZMod p)⁻¹*u.2.2
 let g:=AdjoinRoot.of Q x+AdjoinRoot.of Q y*d.gen+AdjoinRoot.of Q z*d.gen^2
 let M:Matrix (Fin 3) (Fin 3) _:=of ![![x,c*z,c*y],![y,x,c*z],![z,y,x]]
 have eq:Algebra.leftMulMatrix B g=M:=Matrix.ext fun i j=>by
  have h:g*B j=∑k,M k j•B k:=by
   dsimp only[M];fin_cases j<;>(rw[sum_univ_three];simp only[o,g,Algebra.smul_def,
    AdjoinRoot.algebraMap_eq,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one])
   · change _=AdjoinRoot.of Q x*1+AdjoinRoot.of Q y*_+AdjoinRoot.of Q z*_;ring
   · change _=AdjoinRoot.of Q (c*z)*1+AdjoinRoot.of Q x*_+AdjoinRoot.of Q y*_;rw[map_mul _ c];
      linear_combination AdjoinRoot.of Q z*H
   · change _=AdjoinRoot.of Q (c*y)*1+AdjoinRoot.of Q (c*z)*_+AdjoinRoot.of Q x*_;rw[map_mul _ c,
      map_mul _ c];linear_combination (AdjoinRoot.of Q y+AdjoinRoot.of Q z*d.gen)*H
  rw[Algebra.leftMulMatrix_eq_repr_mul,h,map_sum];simp[Finsupp.single_apply]
 have l:=(Z _).mpr hdvd;simp only[cubicNorm]at l;push_cast at l;rw[show(u.2.2:ZMod p)=b*z by
  simp[z,←mul_assoc,mul_inv_cancel₀ v]]at l;have J:g=0:=(Algebra.norm_eq_zero_iff_of_basis B).mp (by
  rw[Algebra.norm_eq_matrix_det B,eq,det_fin_three];simp[M];linear_combination l)
 have m:=Fintype.linearIndependent_iff.mp B.linearIndependent ![x,y,z] (by
  simpa[sum_univ_three,o,Algebra.smul_def,add_assoc,g]using J)
 exact⟨(Z _).mp (m 0),(Z _).mp (m 1),(Z _).mp ((mul_eq_zero.mp (m 2)).resolve_left (inv_ne_zero v))⟩
private theorem zG_cubicNorm_eq_zero_iff {a b : ℕ} (hab : (a, b) = (2, 1) ∨ (a, b) = (3, 1) ∨ (a, b)
  = (6, 1) ∨ (a, b) = (3, 2)) (u : ℤ × ℤ × ℤ) :cubicNorm a b u=0↔u=(0,0,0):=by
 refine⟨?_,fun h=>by simp[h,cubicNorm]⟩
 have d:∃p:ℕ,p.Prime∧∀v,(p:ℤ)∣cubicNorm a b v→(p:ℤ)∣v.1∧(p:ℤ)∣v.2.1∧(p:ℤ)∣v.2.2:=by
  let p:=if a=6 then 13 else 7;have c:p.Prime:=by
   dsimp only[p];split_ifs;exacts[Nat.prime_def_lt.mpr ⟨by
    omega,fun m l _=>by
     have:=Nat.pos_of_ne_zero (show m≠0 by rintro rfl;omega);interval_cases m<;>omega⟩,prime_seven]
  refine⟨p,c,zG_inert_mod_prime c (by rcases hab with h|h|h|h<;>cases h<;>dsimp[p]<;>omega)
   (by rcases hab with h|h|h|h<;>cases h<;>dsimp[p]<;>omega) fun⟨r,e⟩=> ?_⟩
  rcases hab with h|h|h|h<;>cases h<;>dsimp[p]at r e<;>norm_num at e<;>fin_cases r<;>cases e
 have⟨p,c,d⟩:=d
 suffices∀n (v:ℤ×ℤ×ℤ),v.1.natAbs+v.2.1.natAbs+v.2.2.natAbs≤n→cubicNorm a b v=0→v=(0,0,0)from this _
  u le_rfl
 intro n;induction n using Nat.strong_induction_on with |h n j=>
 rintro⟨x,y,z⟩ i f;dsimp at i
 by_cases g:x.natAbs+y.natAbs+z.natAbs=0
 · simp[show x=0 by omega,show y=0 by omega,show z=0 by omega]
 obtain⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩:=d (x,y,z) (f▸dvd_zero _)
 simp only[Int.natAbs_mul,Int.natAbs_natCast,←mul_add]at g i
 have:0<x.natAbs+y.natAbs+z.natAbs:=Nat.pos_of_ne_zero fun e=>g (by simp[e])
 have:=j _ (by nlinarith[c.two_le]) (x,y,z) le_rfl (mul_left_cancel₀ (pow_ne_zero 3 (mod_cast
   c.ne_zero:(p:ℤ)≠0))
  (by simp only[cubicNorm]at f⊢;linear_combination f));simp_all
private theorem zG_fourCubic_units (i : Fin 4) :cubicNorm (fourCubicParams i).1 (fourCubicParams
  i).2.1 (fourCubicParams i).2.2=1∧1<cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1
  (fourCubicParams i).2.2:=by
 fin_cases i<;>exact⟨by
  norm_num[fourCubicParams,cubicNorm],by
   simp only[fourCubicParams,cubicRealEmb,posCbrt];rw[add_assoc];exact lt_add_of_le_of_pos (by
    norm_num) (by positivity)⟩
private def z1_a (p : ℝ × ℂ) :Fin 3→ℝ:=![p.1,p.2.re,p.2.im]
private theorem z1_p :MeasurePreserving z1_a (volume.prod volume) volume:=(show z1_a=
  (MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0).symm∘Prod.map id ((MeasurableEquiv.finTwoArrow
  (α:=ℝ)).symm∘Complex.measurableEquivRealProd)from funext fun _=>funext fun i=>by
  fin_cases i<;>rfl)▸
 (volume_preserving_piFinSuccAbove (n:=2) _ 0).symm.comp ((MeasurePreserving.id _).prod
  ((volume_preserving_finTwoArrow ℝ).symm.comp Complex.volume_preserving_equiv_real_prod))
private theorem z1_y {a b p : ℕ} (ab : 0 < a * b) (hp : 0 < p) (r s : ℤ) :
 let f (t:ℤ×ℤ×ℤ):ℤ×ℤ×ℤ:=(p*t.1-r*t.2.1-s*t.2.2,t.2.1,t.2.2)
 let e u:=z1_a (cubicRealEmb a b u,cubicComplexEmb a b u)
 ∃B:Basis (Fin 3) ℝ (Fin 3→ℝ),
  |(of B).det| =3*sqrt 3/2*(a*b:ℕ)*p∧
  ∀c:Fin 3→ℤ,e (f (c 0,c 1,c 2))=∑i,(c i:ℝ)•B i:=by
 intro f e;let M:=of ![e (f (1,0,0)),e (f (0,1,0)),e (f (0,0,1))]
 have g:M.det=3*sqrt 3/2*(a*b:ℕ)*p:=by
  have q:=zG_posCbrt_prod a b;push_cast at q;rw[det_fin_three]
  simp only[M,e,z1_a,f,of_apply,cons_val_zero,cons_val_one,cons_val_two,head_cons,tail_cons,
   cubicRealEmb,(zG_cubicComplexEmb_re_im a b _).1,(zG_cubicComplexEmb_re_im a b _).2];push_cast
  linear_combination 3*sqrt 3/2*p*q
 have d:0<M.det:=g▸mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr ab)) (Nat.cast_pos.mpr hp)
 let B:=basisOfLinearIndependentOfCardEqFinrank (linearIndependent_rows_of_det_ne_zero d.ne') (by
  simp)
 have bm i:B i=M i:=by simp[B,coe_basisOfLinearIndependentOfCardEqFinrank]
 exact⟨B,by rw[show of B=M from funext bm,abs_of_pos d,g],fun c=>funext fun i=>by
  rw[sum_univ_three,bm 0,bm 1,bm 2];fin_cases i<;>
   simp[M,e,z1_a,f,cubicRealEmb,(zG_cubicComplexEmb_re_im a b _).1,(zG_cubicComplexEmb_re_im a b
    _).2]<;>ring⟩
private theorem z1_o {a b m : ℕ} {v : ℤ × ℤ × ℤ} (hm : 1 ≤ m) (hv : cubicNorm a b v = m) :0<
  cubicRealEmb a b v:=by_contra fun _=>by
 nlinarith[show(0:ℝ)<(m:ℤ)from mod_cast hm,hv▸zG_cubicNorm_eq_emb a b v,sq_nonneg ‖cubicComplexEmb a
  b v‖]
private theorem z1_r {R : ℝ} (R0 : 0 < R) :∃C:Set (Fin 3→ℝ),(∀x∈C,-x∈C)∧Convex ℝ C∧(∀q,z1_a q∈C→
   |q.1| *‖q.2‖^2<(R/3)^3)∧ENNReal.ofReal (Real.pi/6*R^3)≤volume C:=by
 let S:Set (ℝ× ℂ):={q| |q.1| +2*‖q.2‖<R};let C:=z1_a '' S;have n:Injective z1_a:=fun a b h=>Prod.ext
  (congrFun h 0) (Complex.ext (congrFun h 1) (congrFun h 2))
 refine⟨C,fun _ ⟨q,h,e⟩=>⟨(-q.1,-q.2),by
   simpa[S]using h,e▸funext fun i=>by fin_cases i<;>simp[z1_a]⟩,
  fun _ ⟨p,k,o⟩ _ ⟨q,m,r⟩ u v f j D=>⟨u•p+v•q, ?_,o▸r▸funext fun i=>by fin_cases i<;>simp[z1_a]⟩,
  ?_, ?_⟩
 · dsimp[S]at k m⊢
   have h1:=(abs_add_le (u*p.1) (v*q.1)).trans_eq (by
    rw[abs_mul,abs_mul,abs_of_nonneg f,abs_of_nonneg j]);have h2:=(norm_add_le (u•p.2) (v•
    q.2)).trans_eq (by rw[norm_smul,norm_smul,norm_of_nonneg f,norm_of_nonneg j])
   simp only[←Complex.real_smul];rcases f.eq_or_lt with rfl|l
   exacts[by
    simp_all,by
     linarith[mul_lt_mul_of_pos_left k l,mul_le_mul_of_nonneg_left m.le j,show u*R+v*R=R by
      rw[←add_mul,D,one_mul]]]
 · rintro z ⟨w,h,e⟩;have h: |z.1| +2*‖z.2‖<R:=n e▸h
   exact lt_of_le_of_lt (by
    nlinarith[sq_nonneg (|z.1| -‖z.2‖),abs_nonneg z.1,norm_nonneg z.2]: |z.1| *‖z.2‖^2≤((|z.1| +2*
     ‖z.2‖)/3)^3) (by gcongr)
 · let g t:=Real.pi/4*(R- |t|)^2;have c:Continuous g:=by
    fun_prop
   have B:C={x| |x 0| +2*sqrt (x 1^2+x 2^2)<R}:=Set.ext fun x=>⟨fun⟨q,h,e⟩=>by
     simpa[←e,z1_a,S,Complex.norm_def,Complex.normSq_apply,←sq]using h,
    fun h=>⟨(x 0,⟨x 1,x 2⟩),by
     simpa[S,Complex.norm_def,Complex.normSq_apply,←sq]using h,funext fun i=>by
      fin_cases i<;>rfl⟩⟩
   rw[←z1_p.measure_preimage (B▸(isOpen_lt (by fun_prop)
     continuous_const).measurableSet).nullMeasurableSet,
    n.preimage_image,Measure.prod_apply (isOpen_lt (by fun_prop) continuous_const).measurableSet]
   have A:∫t in(0:ℝ)..R,g t=Real.pi/12*R^3:=by
    rw[integral_congr fun t h=>show g t=Real.pi/4*(R-t)^2 by
      rw[uIcc_of_le R0.le]at h;simp[g,abs_of_nonneg h.1],
     intervalIntegral.integral_const_mul,integral_comp_sub_left (· ^2),integral_pow];ring
   calc ENNReal.ofReal (Real.pi/6*R^3)= .ofReal (∫t in -R..R,g t):=congrArg _ (by
    rw[←integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),show∫t
     in -R..0,g t=∫t in(0:ℝ)..R,g t by simpa[g]using integral_comp_neg g (a:=-R) (b:=0),A];ring)
    _=∫⁻t in Ioc (-R) R, .ofReal (g t):=by
     rw[integral_of_le (by linarith),ofReal_integral_eq_lintegral_ofReal c.integrableOn_Ioc
      (.of_forall fun _=>by positivity)]
    _≤_:=(setLIntegral_mono' measurableSet_Ioc fun t h=>by
     have d:0≤(R- |t|)/2:=by rcases h with ⟨_,_⟩;cases abs_cases t<;>linarith
     refine(le_of_eq ?_).trans (measure_mono (s:=ball (0:ℂ) ((R- |t|)/2)) fun _ y=>show |t| +2*‖_‖<R
      by linarith[mem_ball_zero_iff.mp y])
     rw[Complex.volume_ball,←ENNReal.ofReal_pow d,ENNReal.coe_nnreal_eq,←ENNReal.ofReal_mul (by
      positivity)]
     exact congrArg _ (by dsimp[g];ring)).trans (setLIntegral_le_lintegral _ _)
private theorem zG_fourCubic_prime_norm (i : Fin 4) {p : ℕ} (hp : Nat.Prime p) (hcube : ∃ r : ZMod
  p, r ^ 3 = ((fourCubicParams i).1 : ZMod p) * ((fourCubicParams i).2.1 : ZMod p) ^ 2) :∃v:ℤ×ℤ×ℤ,0<
  cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1 v∧cubicNorm (fourCubicParams i).1
  (fourCubicParams i).2.1 v=(p:ℤ):=by
 let F:=fourCubicParams i
 suffices∃v,cubicNorm F.1 F.2.1 v=p from let⟨v,h⟩:=this;⟨v,z1_o hp.pos h,h⟩
 have⟨r,E⟩:=hcube;by_cases hp7:7<p
 · let _:Fact p.Prime:=⟨hp⟩
   have g:(F.1,F.2.1)=(2,1)∨(F.1,F.2.1)=(3,1)∨(F.1,F.2.1)=(6,1)∨(F.1,F.2.1)=(3,2):=by
    fin_cases i<;>simp[F,fourCubicParams]
   generalize F.1=a,F.2.1=b at E g⊢
   let Z t q:=intCast_zmod_eq_zero_iff_dvd t q
   have N:0<a*b∧b<7:=by rcases g with h|h|h|h<;>cases h<;>omega
   have U:(b:ZMod p)≠0:=fun h=>absurd (Nat.le_of_dvd (by nlinarith) ((natCast_eq_zero_iff b p).mp
    h)) (by omega);let s:=r^2*(b:ZMod p)⁻¹
   have rs:r*s=a*b:=by dsimp[s];rw[←mul_assoc,←pow_succ',E];field_simp[U]
   have s3:s^3=(a:ZMod p)^2*b:=by dsimp[s];field_simp[U];rw[show r^6=(r^3)^2 by ring,E];ring
   obtain⟨B,dt,es⟩:=z1_y N.1 hp.pos r.val s.val;let M:ℕ:=if a*b=2 then 3 else if a*b=3 then 5 else 9
   have Mp:(0:ℝ)<(M*p:ℕ):=Nat.cast_pos.mpr (by dsimp[M];split_ifs<;>nlinarith)
   let R:ℝ:=3*((M*p:ℕ):ℝ)^(3⁻¹:ℝ)
   have r3:(R/3)^3=(M*p:ℕ):=by
    dsimp[R];rw[mul_div_cancel_left₀ _ (by norm_num),←rpow_natCast,←rpow_mul Mp.le];norm_num
   obtain⟨_,sy,cv,ag,vl⟩:=z1_r (show 0<R by positivity)
   have _:Countable (span ℤ (range B)).toAddSubgroup:=countable_coe_iff.mpr
    ((countable_range fun c:Fin 3→ℤ=>∑i,c i•B i).mono fun _ h=>(mem_span_range_iff_exists_fun ℤ).mp
     h)
   have⟨xL,ne,mm⟩:=exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
     (ZSpan.isAddFundamentalDomain' B volume) sy cv
    (lt_of_lt_of_le (by
     rw[ZSpan.volume_fundamentalDomain,dt,finrank_fin_fun,show(2:ENNReal)^3= .ofReal 8 by
      norm_num,←ENNReal.ofReal_mul (by positivity)];refine(ENNReal.ofReal_lt_ofReal_iff (by
      positivity)).mpr ?_;rw[show R^3=27*(M*p:ℕ)by linarith]
     have mb:16*sqrt 3<9*Real.pi:=by
      nlinarith[pi_gt_d4,sq_sqrt (show(0:ℝ)≤3 by norm_num),sqrt_nonneg 3]
     rcases g with h|h|h|h<;>cases h<;>dsimp[M]<;>push_cast<;>linarith[mul_lt_mul_of_pos_right mb
      (show(0:ℝ)<p by positivity),mul_pos pi_pos (show(0:ℝ)<p by positivity)]) vl)
   have⟨c,hc⟩:=(mem_span_range_iff_exists_fun ℤ).mp xL.2
   let u:ℤ×ℤ×ℤ:=(p*c 0-r.val*c 1-s.val*c 2,c 1,c 2);have V:z1_a (cubicRealEmb a b u,cubicComplexEmb
    a b u)=xL.1:=(es c).trans (by simpa only[Int.cast_smul_eq_zsmul]using hc)
   have lt:(cubicNorm a b u).natAbs<M*p:=mod_cast (by
    rw[Nat.cast_natAbs,Int.cast_abs,zG_cubicNorm_eq_emb,abs_mul,abs_of_nonneg (sq_nonneg
     ‖cubicComplexEmb a b u‖),←r3]
    exact ag _ (V.symm▸mm):((cubicNorm a b u).natAbs:ℝ)<(M*p:ℕ))
   obtain⟨k,hk⟩:(p:ℤ)∣cubicNorm a b u:=(Z _ p).mp (by
    simp[u,cubicNorm];linear_combination -(c 1:ZMod p)^3*E-(c 2:ZMod p)^3*s3-3*(r*c 1+s*c 2)*c 1*c 2
     *rs)
   have ka:(cubicNorm a b u).natAbs=p*k.natAbs:=by rw[hk,Int.natAbs_mul,Int.natAbs_natCast]
   have k0:1≤k.natAbs:=Nat.pos_of_ne_zero fun z=>ne (Subtype.ext (by
    rw[←V,(zG_cubicNorm_eq_zero_iff g u).mp (Int.natAbs_eq_zero.mp (by simp[ka,z]))]
    ext i;fin_cases i<;>simp[z1_a,cubicRealEmb,cubicComplexEmb]))
   suffices∀m,1≤m→m<M→∀v,(cubicNorm a b v).natAbs=p*m→∃w,cubicNorm a b w=p from this _ k0 (by
    nlinarith) u ka
   intro m;induction m using Nat.strong_induction_on with |h m ih=>
   intro m1 K v J;by_cases W:m=1
   · exact(Int.natAbs_eq (cubicNorm a b v)).elim (fun h=>⟨v,by rw[h,J,W,mul_one]⟩) fun h=>
      ⟨(-v.1,-v.2.1,-v.2.2),by
       rw[show cubicNorm a b (-v.1,-v.2.1,-v.2.2)= -cubicNorm a b v by
        simp[cubicNorm];ring,h,neg_neg,J,W,mul_one]⟩
   have H {q:ℕ} (h:q∣m):(q:ℤ)∣cubicNorm a b v:=Int.natCast_dvd.mpr ((dvd_mul_of_dvd_right h p).trans
    (J▸dvd_rfl))
   have A (q:ℕ) (w:ℤ×ℤ×ℤ) (l:1<q∧q<8) (hw:cubicNorm a b w=q)
    (hm:let t:=cubicMul a b (z1_b a b w) v;(q:ℤ)∣t.1∧(q:ℤ)∣t.2.1∧(q:ℤ)∣t.2.2):∃y,cubicNorm a b y=p:=
     by
    obtain⟨⟨x,hx⟩,⟨d,hd⟩,⟨z,hz⟩⟩:=hm;let y:=(x,d,z)
    have Q:(q:ℤ)*cubicNorm a b y=cubicNorm a b v:=mul_left_cancel₀ (pow_ne_zero 2 (by
      omega:(q:ℤ)≠0)) (by
     have e:=congrArg (cubicNorm a b) (Prod.ext hx (Prod.ext hd hz):cubicMul a b (z1_b a b w) v=(q*
      x,q*d,q*z));have a2:=congrArg (cubicNorm a b) (z1_m a b w)
     rw[zG_cubicNorm_mul,hw,show cubicNorm a b (q,0,0)=q^3 by simp[cubicNorm]]at a2
     rw[zG_cubicNorm_mul,show cubicNorm a b (z1_b a b w)=q^2 from mul_left_cancel₀ (by
       omega:(q:ℤ)≠0) (by linarith),
      show cubicNorm a b (q*x,q*d,q*z)=q^3*cubicNorm a b y by simp[y,cubicNorm];ring]at e;linarith)
    have e1:q*(cubicNorm a b y).natAbs=p*m:=by simpa[Int.natAbs_mul,J]using congrArg Int.natAbs Q
    obtain⟨n,rfl⟩:q∣m:=(hp.coprime_iff_not_dvd.mpr fun d=>by
     have:=Nat.le_of_dvd (by omega) d;omega).symm.dvd_of_dvd_mul_left ⟨_,e1.symm⟩
    exact ih n (by nlinarith) (by nlinarith) (by nlinarith) y (Nat.eq_of_mul_eq_mul_left (by
     omega:0<q) (by linarith))
   have G (q:ℕ) (w:ℤ×ℤ×ℤ) (l:q.Prime) (uq:q<8) (ab:(q:ℤ)∣a*b) (qm:q∣m) (hw:cubicNorm a b w=q)
    (hm:(q:ℤ)∣v.1→let t:=cubicMul a b (z1_b a b w) v;(q:ℤ)∣t.1∧(q:ℤ)∣t.2.1∧(q:ℤ)∣t.2.2):∃y,cubicNorm
     a b y=p:=by
    let _:Fact q.Prime:=⟨l⟩;have z:=(Z _ q).mpr (H qm);have z0:=(Z _ q).mpr ab;simp only[cubicNorm]
     at z;push_cast at z z0;exact A q w ⟨l.one_lt,uq⟩ hw (hm ((Z _ q).mp (eq_zero_of_pow_eq_zero (n
     :=3) (by linear_combination z-(b*v.2.1^3+a*v.2.2^3-3*v.1*v.2.1*v.2.2:ZMod q)*z0))))
   have nq {q:ℕ} (l:q.Prime) (e:m=q) (d:((q*q:ℕ):ℤ)∣cubicNorm a b v):False:=by
    subst e;have:=(prime_dvd_prime_iff_eq l hp).mp (Nat.dvd_of_mul_dvd_mul_right l.pos (J▸
     Int.natCast_dvd.mp d))
    have:M≤9:=by dsimp[M];split_ifs<;>omega
    rcases l.eq_two_or_odd with _| _<;>omega
   have m9:m<9:=by dsimp[M]at K;split_ifs at K<;>omega
   by_cases D:2∣m
   · rcases g with h|h|h|h<;>cases h
     · exact G 2 (0,1,0) prime_two (by omega) (by omega) D rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
     · by_cases o:v.1%2=1∧v.2.1%2=1∧v.2.2%2=1
       · exact A 4 (1,1,1) (by omega) rfl (by dsimp[cubicMul,z1_b];omega)
       have z:=(Z _ 2).mpr (H D);simp only[cubicNorm]at z;push_cast at z
       have T (x:ZMod 2):x^3=x:=by fin_cases x<;>rfl
       have mz:(v.1*v.2.1*v.2.2:ZMod 2)=0:=by
        rcases(show(2:ℤ)∣v.1∨(2:ℤ)∣v.2.1∨(2:ℤ)∣v.2.2 by omega)with d|d|d<;>simp[(Z _ 2).mpr d]
       have:=(Z (v.1+v.2.1+v.2.2) 2).mp (by
        push_cast;rwa[show(3:ZMod 2)=1 from rfl,show(9:ZMod 2)=1 from rfl,one_mul,one_mul,one_mul,T,
         T,T,mz,sub_zero]at z);exact A 2 (-1,1,0) (by omega) rfl (by dsimp[cubicMul,z1_b];omega)
     · exact G 2 (2,-1,0) prime_two (by omega) (by omega) D rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
     · exact G 2 (2,-2,1) prime_two (by omega) (by omega) D rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
   by_cases O:3∣m
   · rcases g with h|h|h|h<;>cases h<;>dsimp[M]at K
     · omega
     · exact G 3 (0,1,0) prime_three (by omega) (by omega) O rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
     · exact G 3 (3,2,-2) prime_three (by omega) (by omega) O rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
     · exact G 3 (3,1,-2) prime_three (by omega) (by omega) O rfl fun _=>by
        dsimp[cubicMul,z1_b];omega
   have h6:(a,b)=(6,1)∨(a,b)=(3,2):=by
    rcases g with h|h|h;exacts[by cases h;dsimp[M]at K;omega,by cases h;dsimp[M]at K;omega,h]
   by_cases Y:m=5
   · let _:Fact (Nat.Prime 5):=⟨prime_five⟩;have f:(5:ZMod 5)=0:=rfl;set z:=v.2.2
     have l (x y t:ℤ) (h:((x:ZMod 5)^3+y^3+t^3-3*x*y*t)=0):(5:ℤ)∣x+y+t∨(5:ℤ)∣x-t∧(5:ℤ)∣y-t:=
       (mul_eq_zero.mp (by
       linear_combination h:(x+y+t:ZMod 5)*((x-t)^2-(x-t)*(y-t)+(y-t)^2)=0)).imp
      (fun q=>(Z _ 5).mp (by simpa using q)) fun q=>by
       have d:(y-t:ZMod 5)=0:=by_contra fun d=>by
        let c:=(x-t:ZMod 5)*(y-t:ZMod 5)⁻¹
        rw[show(x-t:ZMod 5)=c*(y-t)from(inv_mul_cancel_right₀ d (x-t:ZMod 5)).symm]at q
        exact(fun c:ZMod 5=>show c^2-c+1≠0 by fin_cases c<;>intro e<;>cases e) c (mul_right_cancel₀
         (pow_ne_zero 2 d) (by linear_combination q))
       exact⟨(Z _ 5).mp (by simpa using sq_eq_zero_iff.mp (by simpa[d]using q)),(Z _ 5).mp (by
        simpa using d)⟩
     have L:=(Z _ 5).mpr (H (Y▸dvd_rfl));have P:=nq prime_five Y;simp only[cubicNorm]at L P;
      push_cast at L
     rcases h6 with h|h<;>cases h
     · rcases l v.1 v.2.1 z (by linear_combination L-(v.2.1^3+7*z^3-3*v.1*v.2.1*z)*f)with ⟨_,_⟩|⟨⟨i,
        hi⟩,⟨j,hj⟩⟩
       · exact A 5 (-1,1,0) (by omega) rfl (by dsimp[cubicMul,z1_b];omega)
       · cases P ⟨z^3-3*i*z^2+3*z*(i^2+6*j^2-6*i*j)+5*i^3+30*j^3,by
          rw[show v.1=z+5*i by omega,show v.2.1=z+5*j by omega];ring⟩
     · rcases l v.1 (3*v.2.1) (2*z) (by push_cast;linear_combination L+(3*v.2.1^3-2*z^3)*f)with ⟨_,
        _⟩|⟨⟨i,hi⟩,_⟩
       · exact A 5 (5,-1,-1) (by omega) rfl (by dsimp[cubicMul,z1_b];omega)
       · obtain⟨j,_⟩:(5:ℤ)∣v.2.1+z:=by
          omega
         cases P ⟨2*z^3+6*i*z^2+6*z*(i^2-6*j^2-3*i*j)+5*i^3+60*j^3,by
          rw[show v.1=2*z+5*i by omega,show v.2.1= -z+5*j by omega];ring⟩
   have S:m=7:=by omega
   rcases h6 with h|h<;>cases h
   · let _:Fact (Nat.Prime 7):=⟨prime_seven⟩;have e:=(Z _ 7).mpr (H (S▸dvd_rfl));simp only
      [cubicNorm]at e;push_cast at e
     have f:((v.1-v.2.1+v.2.2:ℤ):ZMod 7)*(v.1-2*v.2.1-3*v.2.2:ℤ)*(v.1+3*v.2.1+2*v.2.2:ℤ)=0:=by
      have s:(7:ZMod 7)=0:=rfl;push_cast;linear_combination e-(v.1*v.2.1^2-v.1*v.2.1*v.2.2+v.1*v.2.2
       ^2-v.2.1^2*v.2.2+v.2.1*v.2.2^2+6*v.2.2^3)*s
     rcases(mul_eq_zero.mp f).imp mul_eq_zero.mp id with (h|h)|h<;>have:=(Z _ 7).mp h
     exacts[A 7 (1,1,0) (by omega) rfl (by dsimp[cubicMul,z1_b];omega),
      A 7 (7,-2,-1) (by omega) rfl (by dsimp[cubicMul,z1_b];omega),
      A 7 (-5,1,1) (by omega) rfl (by dsimp[cubicMul,z1_b];omega)]
   · obtain⟨⟨x,hx⟩,⟨y,Q⟩,⟨z,hz⟩⟩:=zG_inert_mod_prime prime_seven (by omega) (by omega)
      (fun⟨r,e⟩=>by norm_num at e;fin_cases r<;>cases e) v (H (S▸dvd_rfl))
     cases nq prime_seven S ⟨7*cubicNorm 3 2 (x,y,z),by
      rw[show v=(7*x,7*y,7*z)from Prod.ext hx (Prod.ext Q hz)];simp[cubicNorm];ring⟩
 have:p=2∨p=3∨p=5∨p=7:=by
  have:=hp.two_le;have:=hp.eq_one_or_self_of_dvd 2;omega
 rcases this with rfl|rfl|rfl|rfl
 · exact⟨![(0,1,0),(-1,1,0),(2,-1,0),(2,-2,1)] i,by
    fin_cases i<;>norm_num[F,fourCubicParams,cubicNorm]⟩
 · exact⟨![(-5,4,0),(0,1,0),(3,2,-2),(3,1,-2)] i,by
    fin_cases i<;>norm_num[F,fourCubicParams,cubicNorm]⟩
 · exact⟨![(-3,0,2),(2,-1,0),(-1,1,0),(5,-1,-1)] i,by
    fin_cases i<;>norm_num[F,fourCubicParams,cubicNorm]⟩
 · by_cases D:i=2; · subst D;exact⟨(1,1,0),by norm_num[F,fourCubicParams,cubicNorm]⟩
   fin_cases i<;>first|exact (D rfl).elim|(dsimp[fourCubicParams]at E;norm_num at E;fin_cases r<;>
    cases E)
private theorem z1_f {p : ℕ} (hp : p.Prime) (hm : p % 3 ≠ 1) :∃r:ZMod p,r^3=2:=by
 let _:Fact p.Prime:=⟨hp⟩
 by_cases b:p=2; · subst b;exact⟨0,(natCast_self 2).symm⟩
 by_cases c:p=3; · subst c;exact⟨2,by norm_num;rfl⟩
 have:¬3∣p:=fun h=>c ((prime_dvd_prime_iff_eq prime_three hp).mp h).symm
 exact⟨2^((2*p-1)/3),by rw[←pow_mul,show(2*p-1)/3*3=(p-1)*2+1 by
   have:=hp.two_le;omega,
  pow_succ,pow_mul,pow_card_sub_one_eq_one (a:=(2:ZMod p)) fun h=>b ((prime_dvd_prime_iff_eq hp
   prime_two).mp ((natCast_eq_zero_iff 2 p).mp h)),one_pow,one_mul]⟩
private theorem zG_fourCubic_covers_every_prime {p : ℕ} (hp : Nat.Prime p) :∃(i:Fin 4) (v:ℤ×ℤ×ℤ),0<
  cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1 v∧cubicNorm (fourCubicParams i).1
  (fourCubicParams i).2.1 v=(p:ℤ):=by
 by_cases h:p%3≠1
 · exact⟨0,zG_fourCubic_prime_norm 0 hp (by simpa[fourCubicParams]using z1_f hp h)⟩
 have:p%3=1:=not_not.mp h
 let _:Fact p.Prime:=⟨hp⟩;have⟨g,j⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
 have f (q:ℕ) (hq:q.Prime) (l:q<4):∃a:ℤ,((g^a:(ZMod p)ˣ):ZMod p)=q:=(Subgroup.mem_zpowers_iff.mp (j
  (.mk0 q fun e=>by
  have:=(prime_dvd_prime_iff_eq hp hq).mp ((natCast_eq_zero_iff q p).mp e);have:=hq.two_le
  omega))).imp fun _=>congrArg Units.val
 have⟨a,c⟩:=f 2 prime_two (by omega);obtain⟨b,d⟩:=f 3 prime_three (by omega)
 obtain⟨i,e,he,k⟩:∃(i:Fin 4) (e:ℤ),e%3=0∧((g^e:(ZMod p)ˣ):ZMod p)=(fourCubicParams i).1*
   (fourCubicParams i).2.1^2:=if h0:a%3=0 then⟨0,a,h0,by simp[c,fourCubicParams]⟩
  else if h1:b%3=0 then⟨1,b,h1,by simp[d,fourCubicParams]⟩
  else if h2:(a+b)%3=0 then⟨2,a+b,h2,by simp[zpow_add,c,d,fourCubicParams];norm_num⟩
  else⟨3,a+a+b,by
   rcases(show a%3=1∨a%3=2 by omega)with _| _<;>omega,by simp[zpow_add,c,d,fourCubicParams];ring⟩
 exact⟨i,zG_fourCubic_prime_norm i hp ⟨(g^(e/3):(ZMod p)ˣ),by
  rw[←Units.val_pow_eq_pow_val,←zpow_natCast,←zpow_mul,show e/3*(3:ℕ)=e by omega,k]⟩⟩
private theorem z1_l {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) {a b : ℤ} (h : (p : ℤ) ∣ a ^ 2 - a * b
  + b ^ 2) :(p:ℤ)∣a∧(p:ℤ)∣b:=by
 let _:Fact p.Prime:=⟨hp⟩;let Z t:=intCast_zmod_eq_zero_iff_dvd t p
 have d:=(Z _).mpr h;push_cast at d;have c:(b:ZMod p)=0:=by_contra fun c=>by
  let w:=-(a:ZMod p)*(b:ZMod p)⁻¹
  have q:w^2+w+1=0:=by dsimp[w];field_simp[c];linear_combination d
  have f:w^3=1:=by linear_combination (w-1)*q
  have g:w=1:=by
   simpa[show p-1=3*(p/3)+1 by omega,pow_add,pow_mul,f]using pow_card_sub_one_eq_one (a:=w) fun e=>
    by simp[e]at f
  exact absurd ((prime_dvd_prime_iff_eq hp prime_three).mp ((natCast_eq_zero_iff 3 p).mp (by
   rw[g]at q;exact_mod_cast q))) (by omega)
 exact⟨(Z _).mp (sq_eq_zero_iff.mp (by simpa[c]using d)),(Z _).mp c⟩
private theorem zG_eisenstein_prime_norm {p : ℕ} (hp : Nat.Prime p) (hpm : p % 3 ≠ 2) :∃a b:ℤ,(p:ℤ)=
  a^2-a*b+b^2:=by
 by_cases i:p=3; · exact⟨1,-1,by omega⟩
 have:=hp.two_le;have:¬3∣p:=fun h=>i ((prime_dvd_prime_iff_eq prime_three hp).mp h).symm
 let _:Fact p.Prime:=⟨hp⟩;have⟨g,k⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
 let w:=g^((p-1)/3);let v:ZMod p:=w
 have n:v^3=1:=by rw[←Units.val_pow_eq_pow_val,←pow_mul,show(p-1)/3*3=p-1 by
   omega,
  ←Nat.totient_prime hp,←card_units_eq_totient,pow_card_eq_one,Units.val_one]
 have l:v^2+v+1=0:=(mul_eq_zero.mp (show(v-1)*_=0 by linear_combination n)).resolve_left
  (sub_ne_zero.mpr fun h=>absurd (Nat.le_of_dvd (by omega) (by
   simpa[orderOf_eq_card_of_forall_mem_zpowers k,card_units_eq_totient,Nat.totient_prime hp]using
    orderOf_dvd_of_pow_eq_one (Units.ext h):p-1∣(p-1)/3)) (by omega))
 have⟨c,d,ne,j⟩:=Fintype.exists_ne_map_eq_of_card_lt
  (fun q:Fin (p.sqrt+1)×Fin (p.sqrt+1)=>(q.1:ZMod p)+v*q.2) (by
   simpa[ZMod.card]using Nat.lt_succ_sqrt p)
 let a:ℤ:=c.1-d.1;let b:ℤ:=c.2-d.2;have hs:(p.sqrt:ℤ)^2<p:=mod_cast sq p.sqrt▸(Nat.sqrt_le
  p).lt_of_ne fun h=>hp.not_isSquare ⟨_,h.symm⟩
 have h0:0<a^2-a*b+b^2:=if hb:b=0 then by
  simpa[hb]using sq_pos_of_ne_zero fun ha:a=0=>ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by
   omega)))
  else by nlinarith[sq_nonneg (2*a-b),sq_pos_of_ne_zero hb]
 have⟨m,f⟩:=(intCast_zmod_eq_zero_iff_dvd (a^2-a*b+b^2) p).mp (by
  push_cast;linear_combination (a-v*b-b)*(by
   dsimp[a,b];push_cast;linear_combination j:(a:ZMod p)+v*b=0)+b^2*l)
 have m3:m<3:=by nlinarith[show a^2≤p.sqrt^2 by nlinarith[c.1.2,d.1.2],
  show b^2≤p.sqrt^2 by nlinarith[c.2.2,d.2.2],sq_nonneg (a+b)]
 have:m≠2:=fun e=>by
  obtain⟨⟨x,hx⟩,⟨y,hy⟩⟩:=z1_l prime_two rfl ⟨p,by rw[f,e];ring⟩
  have:(p:ℤ)*2=4*(x^2-x*y+y^2):=by rw[←e,←f,hx,hy];ring
  have:=(prime_dvd_prime_iff_eq prime_two hp).mp (by omega);omega
 have:0<m:=by nlinarith
 exact⟨a,b,by rw[f,show m=1 by omega,mul_one]⟩
private theorem z1_q (Q P : ℕ → Prop) (d : ℕ) (hd : 2 ≤ d) (h1 : Q 1) (hm : ∀ a b, Q a → Q b → Q (a
  * b)) (hw : ∀ p, Q (p ^ d)) (hr : ∀ p : ℕ, p.Prime → ¬P p → Q p) (hi : ∀ p m : ℕ, p.Prime → P p →
  p ∣ m → Q m → ∃ q : ℤ, (m : ℤ) = p ^ d * q ∧ ∀ n : ℕ, q = n → Q n) (k : ℕ) :(1≤k∧∀p:ℕ,p.Prime→P p→
  d∣k.factorization p)↔1≤k∧Q k:=by
 have qp a (ha:Q a):∀n,Q (a^n):=fun n=>Nat.rec h1 (fun _ h=>by rw[pow_succ'];exact hm _ _ ha h) n
 refine and_congr_right fun o=>⟨fun l=>by
  rw[←Nat.prod_factorization_pow_eq_self (by omega:k≠0)]
  exact prod_induction _ Q hm h1 fun p h=>
   let f:=Nat.prime_of_mem_primeFactors h
   by
    by_cases c:P p;exacts[let⟨t,e⟩:=l p f c;by
     dsimp;rw[e,pow_mul];exact qp _ (hw p) t,qp _ (hr p f c) _],
  fun r p f j=> ?_⟩
 induction k using Nat.strong_induction_on with |h m s=>
 by_cases i:p∣m;swap; · simp[Nat.factorization_eq_zero_of_not_dvd i]
 have⟨q,h,u⟩:=hi p m f j i r;obtain⟨n,rfl⟩:p^d∣m:=Int.natCast_dvd_natCast.mp ⟨q,by
  push_cast;exact h⟩
 have g:n≠0:=fun z=>by simp[z]at o
 rw[Nat.factorization_mul (pow_ne_zero d f.ne_zero) g,Finsupp.add_apply,f.factorization_pow,
  Finsupp.single_eq_same]
 exact dvd_add dvd_rfl (s n (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero g) (one_lt_pow₀ f.one_lt (by
   omega))) (Nat.pos_of_ne_zero g)
  (u n (mul_left_cancel₀ (pow_ne_zero d (mod_cast f.ne_zero:(p:ℤ)≠0)) (by
   push_cast at h;linarith))))
private theorem zG_eisenstein_admissible_iff (k : ℕ) :IsAdmissibleEisensteinDegree k↔1≤k∧∃a b:ℤ,(k:
  ℤ)=a^2-a*b+b^2:=by
 simpa only[IsAdmissibleEisensteinDegree,even_iff_two_dvd]using z1_q (fun m=>∃a b:ℤ,(m:ℤ)=a^2-a*b+b^
   2) (· %3=2) 2 le_rfl ⟨1,0,rfl⟩ (fun _ _ ⟨a,b,r⟩ ⟨c,d,s⟩=>⟨a*c-b*d,a*d+b*c-b*d,by
   push_cast;rw[r,s];ring⟩)
  (fun p=>⟨p,0,by push_cast;ring⟩) (fun _=>zG_eisenstein_prime_norm) (fun p m f g i ⟨x,y,e⟩=>by
   obtain⟨⟨a,rfl⟩,⟨b,rfl⟩⟩:=z1_l f g (by rw[←e];exact Int.natCast_dvd.mpr i)
   exact⟨_,e.trans (by ring),fun _ h=>⟨a,b,h.symm⟩⟩) k
private theorem zG_inoue2_admissible_iff (k : ℕ) :IsAdmissibleInoue2Degree k↔1≤k∧∃u:ℤ×ℤ×ℤ,0<
  cubicRealEmb 2 1 u∧cubicNorm 2 1 u=(k:ℤ):=by
 have d:=z1_q (fun m=>∃u,cubicNorm 2 1 u=m) (fun p=>p%3=1∧¬∃r:ZMod p,r^3=2) 3 (by omega)
  ⟨(1,0,0),rfl⟩ (fun _ _ ⟨u,r⟩ ⟨v,s⟩=>⟨cubicMul 2 1 u v,by rw[zG_cubicNorm_mul,r,s];rfl⟩)
  (fun p=>⟨(p,0,0),by simp[cubicNorm]⟩) (fun p a f=>(zG_fourCubic_prime_norm 0 a
   (by simpa[fourCubicParams]using if h1:p%3=1 then not_not.mp fun c=>f ⟨h1,c⟩else z1_f a h1)).imp
    fun _ h=>h.2)
  (fun p m a ⟨_,g⟩ i ⟨⟨j,l,n⟩,b⟩=>by
   obtain⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩:=zG_inert_mod_prime a (fun h=>by
     have:=Nat.le_of_dvd zero_lt_two h;have:=a.two_le;omega) a.not_dvd_one
    (by simpa using g) (j,l,n) (by rw[b];exact Int.natCast_dvd.mpr i)
   exact⟨_,b.symm.trans (by simp[cubicNorm];ring),fun _ h=>⟨(x,y,z),h⟩⟩) k
 simpa only[IsAdmissibleInoue2Degree,and_imp]using d.trans (and_congr_right fun e=>⟨fun⟨u,h⟩=>⟨u,
  z1_o e h,h⟩,fun⟨u,_,h⟩=>⟨u,h⟩⟩)
private theorem zG_eisenstein_mul_inoue2_all (k : ℕ) (hk : 1 ≤ k) :∃d₁ d₂:ℕ,
  IsAdmissibleEisensteinDegree d₁∧IsAdmissibleInoue2Degree d₂∧k=d₁*d₂:=by
 let g b:=k.factorization.prod fun p e=>if(p%3==1)=b then p^e else 1;have d:g true*g false=k:=by
  rw[←Finsupp.prod_mul,Finsupp.prod_congr (g2:=(· ^ ·)) fun p _=>by cases p%3==1<;>simp]
  exact Nat.prod_factorization_pow_eq_self (by omega)
 have nd b {p:ℕ} (pr:p.Prime) (hb:(p%3==1)≠b):(g b).factorization p=0:=
   Nat.factorization_eq_zero_of_not_dvd fun h=>by
  have⟨q,f,a⟩:=pr.prime.exists_mem_finset_dvd h;dsimp at a;split_ifs at a with c
  exacts[hb ((prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors f)).mp (pr.dvd_of_dvd_pow a)▸
   c),pr.not_dvd_one a]
 have gp b:1≤g b:=Nat.pos_of_ne_zero fun h=>by cases b<;>simp[h]at d<;>omega
 exact⟨_,_,⟨gp _,fun _ q r=>by rw[nd _ q (by simp[r])];exact .zero⟩,⟨gp _,fun _ q r _=>by
  rw[nd _ q (by simp[r])];exact dvd_zero 3⟩,d.symm⟩
private theorem zG_f3_three_hyperplanes (d r : ℕ) (hd : 1 ≤ d) (hr : r ≤ 3) (f : Fin r → (Fin d →
  ZMod 3) →ₗ[ZMod 3] ZMod 3) (hf : ∀ j : Fin r, f j ≠ 0) :∃v:Fin d→ZMod 3,∀j:Fin r,f j v≠0:=by
 let _:=hd;induction r with
 | zero=>exact⟨0,fun j=>j.elim0⟩
 | succ k o=>
  have⟨u,i⟩:=o (by omega) (f ·.castSucc) (hf ·.castSucc);obtain⟨v,n⟩:∃v,f (.last k) v≠0:=by_contra
   fun h=>hf _ (LinearMap.ext fun v=>not_not.mp fun c=>h ⟨v,c⟩)
  by_cases l:f (.last k) u≠0; · exact⟨u,lastCases l i⟩
  let g:Fin 3→_:=![v,u+v,u-v]
  let a (j:Fin k):Fin 3:=if f j.castSucc v=0 then 0 else if f j.castSucc (u+v)=0 then 1 else 2
  have⟨c,_,m⟩:=exists_mem_notMem_of_card_lt_card (s:=univ.image a) (t:=univ)
   (card_image_le.trans_lt (by simp;omega))
  refine⟨g c,lastCases (by fin_cases c<;>simp[g,not_not.mp l,n]) fun j e=>m (mem_image.mpr ⟨j,
   mem_univ _, ?_⟩)⟩
  have p:=i j;dsimp only[a,g]at e⊢;fin_cases c<;>dsimp at e⊢
  · exact if_pos e
  · rw[if_neg fun h=>p (by rwa[map_add,h,add_zero]at e),if_pos e]
  · have b:=sub_eq_zero.mp ((map_sub _ _ _).symm.trans e)
    rw[if_neg (b▸p),if_neg (by rw[map_add,←b,←two_mul];exact mul_ne_zero (by intro h;cases h) p)]
private structure zG_InoueGrp (a b : ℕ) (eps : ℤ × ℤ × ℤ) where
 m:ℤ
 u:ℤ×ℤ×ℤ
private def zG_cubicPow (a b : ℕ) (eps : ℤ × ℤ × ℤ) :ℕ→ℤ×ℤ×ℤ
 | 0=>(1,0,0)
 | k+1=>cubicMul a b (zG_cubicPow a b eps k) eps
private def zG_cubicZPow (a b : ℕ) (eps : ℤ × ℤ × ℤ) :ℤ→ℤ×ℤ×ℤ
 | Int.ofNat k=>zG_cubicPow a b eps k
 | Int.negSucc k=>zG_cubicPow a b (z1_b a b eps) (k+1)
private theorem zG_inoue_lattice_discrete_cocompact {a b : ℕ} (hab : 0 < a * b) :(∀R:ℝ,{u:ℤ×ℤ×ℤ|
   |cubicRealEmb a b u|≤R∧‖cubicComplexEmb a b u‖≤R}.Finite)∧(∃C:ℝ,0<C∧∀(x:ℝ) (z:ℂ),∃u:ℤ×ℤ×ℤ,
 |x+cubicRealEmb a b u|≤C∧‖z+cubicComplexEmb a b u‖≤C)∧
 (∀u:ℤ×ℤ×ℤ,cubicRealEmb a b u=0→cubicComplexEmb a b u=0→u=(0,0,0))∧
 ∃FD3:Set (ℝ× ℂ),MeasurableSet FD3∧(∀(x:ℝ) (z:ℂ),∃!u:ℤ×ℤ×ℤ,(x+cubicRealEmb a b u,z+cubicComplexEmb a
  b u)∈FD3)∧(volume.prod volume) FD3=ENNReal.ofReal (3*sqrt 3/2*((a*b:ℕ):ℝ)):=by
 let d:=cubicComplexEmb a b;let e:=cubicRealEmb a b;obtain⟨B,r,n⟩:=z1_y hab zero_lt_one 0 0
 let eu u:=z1_a (e u,d u);let g (u:ℤ×ℤ×ℤ):Fin 3→ℤ:=![u.1,u.2.1,u.2.2]
 have l:Injective g:=fun _ _ h=>Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))
 have ru u i:B.repr (eu u) i=g u i:=by
  have q:=n (g u);simp only[g,cons_val_zero,cons_val_one,cons_val_two,Nat.cast_one,one_mul,zero_mul,
   sub_zero]at q;rw[show eu u=_ from q];simp[g,Finsupp.single_apply]
 have fl x z:∃!u,z1_a (x,z)+eu u∈ZSpan.fundamentalDomain B:=
  let c:=B.repr (z1_a (x,z))
  ⟨(-⌊c 0⌋,-⌊c 1⌋,-⌊c 2⌋),fun i=>by
   simp only[map_add,Finsupp.add_apply,ru,show g (-⌊c 0⌋,-⌊c 1⌋,-⌊c 2⌋) i= -⌊c i⌋ by
    fin_cases i<;>rfl,Int.cast_neg,←sub_eq_add_neg]
   exact⟨Int.fract_nonneg (c i),Int.fract_lt_one (c i)⟩,
   fun u k=>l (funext fun i=>by
    have h:=k i;simp only[map_add,Finsupp.add_apply,ru]at h;have f:=Int.floor_eq_iff.mpr ⟨show((-g u
     i:ℤ):ℝ)≤c i by push_cast;linarith[h.1],by push_cast;linarith[h.2]⟩
    fin_cases i<;>simp[g]at f⊢<;>omega)⟩
 have va x z u:z1_a (x+e u,z+d u)=z1_a (x,z)+eu u:=
  funext fun i=>by fin_cases i<;>rfl
 have m:=ZSpan.fundamentalDomain_measurableSet B
 refine⟨fun R=> ?_,⟨1+2*∑i,‖B i‖,by positivity,fun x z=> ?_⟩,
  fun u o p=>l (funext fun i=>by
   have z:eu u=0:=(congrArg z1_a (Prod.ext (y:=((0:ℝ),(0:ℂ))) o p)).trans (funext fun j=>by
    fin_cases j<;>rfl)
   exact(Int.cast_eq_zero (α:=ℝ).mp ((ru u i).symm.trans (by simp[z]))).trans (by
    fin_cases i<;>rfl)),
  z1_a⁻¹'ZSpan.fundamentalDomain B,z1_p.measurable m,fun x z=>by
   convert fl x z using 3;exact .of_eq (congrArg (· ∈ZSpan.fundamentalDomain B) (va x z _)),
  by
   rw[z1_p.measure_preimage m.nullMeasurableSet,ZSpan.volume_fundamentalDomain,r,Nat.cast_one,
    mul_one]⟩
 · let L:=B.equivFun.toLinearMap.toContinuousLinearMap;let N:ℤ:=⌈‖L‖*max R 0⌉₊
   exact((Finite.pi' fun _=>Set.finite_Icc (-N) N).preimage l.injOn).subset fun u k i=>
     _root_.abs_le.mp (mod_cast (ru u i▸(norm_le_pi_norm (L (eu u)) i).trans ((L.le_opNorm _).trans
     ((mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun j=>by
    fin_cases j;exacts[k.1.trans (le_max_left _ _),(Complex.abs_re_le_norm _).trans (k.2.trans
     (le_max_left _ _)),(Complex.abs_im_le_norm _).trans (k.2.trans (le_max_left _ _))])
     (norm_nonneg L)).trans (Nat.le_ceil _))): |(g u i:ℝ)|≤N))
 · obtain⟨u,k,_⟩:=fl x z;set w:=z1_a (x,z)+eu u
   have hw:‖w‖≤∑i,‖B i‖:=B.sum_repr w▸(norm_sum_le _ _).trans (sum_le_sum fun i _=>by
    rw[norm_smul,norm_of_nonneg (k i).1];exact mul_le_of_le_one_left (norm_nonneg _) (k i).2.le)
   have q i: |z1_a (x+e u,z+d u) i|≤‖w‖:=by rw[←norm_eq_abs,va];exact norm_le_pi_norm w i
   exact⟨u,(q 0).trans (by linarith[norm_nonneg w]),(Complex.norm_le_abs_re_add_abs_im _).trans (by
    have:=q 1;have:=q 2;dsimp[z1_a]at*;linarith[norm_nonneg w])⟩
private theorem zG_cubicZPow_spec {a b : ℕ} {eps : ℤ × ℤ × ℤ} (hN : cubicNorm a b eps = 1) (hpos : 0
  < cubicRealEmb a b eps) :(∀m:ℤ,cubicRealEmb a b (zG_cubicZPow a b eps m)=cubicRealEmb a b eps^m)∧
  (∀m:ℤ,cubicComplexEmb a b (zG_cubicZPow a b eps m)=cubicComplexEmb a b eps^m)∧(∀m₁ m₂:ℤ,cubicMul a
  b (zG_cubicZPow a b eps m₁) (zG_cubicZPow a b eps m₂)=zG_cubicZPow a b eps (m₁+m₂))∧(∀m:ℤ,
  cubicNorm a b (zG_cubicZPow a b eps m)=1):=by
 let P:=zG_cubicZPow a b eps;have g:cubicMul a b eps (z1_b a b eps)=(1,0,0):=hN▸z1_m a b eps
 have st m:cubicMul a b (P m) eps=P (m+1):=by
  rcases m with _| _|k;exacts[rfl,(congrArg (cubicMul a b · eps) (zG_one_cubicMul a b _)).trans
   ((zG_cubicMul_comm a b _ _).trans g),(zG_cubicMul_assoc a b _ _ _).trans
   ((congrArg _ ((zG_cubicMul_comm a b _ _).trans g)).trans (zG_cubicMul_one a b _))]
 have d {R:Type} [Field R] (f:ℤ×ℤ×ℤ→R) (f1:f (1,0,0)=1)
  (fm:∀x y,f (cubicMul a b x y)=f x*f y) (f0:f eps≠0) (m:ℤ):f (P m)=f eps^m:=by
  induction m using Int.induction_on with
  | zero=>exact f1.trans (zpow_zero _).symm
  | succ _ c=>rw[←st,fm,c,zpow_add_one₀ f0]
  | pred _ c=>exact mul_right_cancel₀ f0 (by
   rw[←fm,st,sub_add_cancel,c,zpow_sub_one₀ f0,inv_mul_cancel_right₀ f0])
 exact⟨d _ (by simp[cubicRealEmb]) (zG_cubicRealEmb_mul a b) hpos.ne',
  d _ (by simp[cubicComplexEmb]) (zG_cubicComplexEmb_mul a b) fun h=>by
   simpa[hN,h]using zG_cubicNorm_eq_emb a b eps,
  fun r m=>by
   induction m using Int.induction_on with
   | zero=>exact(add_zero r).symm▸zG_cubicMul_one a b _
   | succ k c=>change cubicMul a b (P r) (P (k+1))=P (r+(k+1));rw[←add_assoc,←st (r+k),←st k,←
    zG_cubicMul_assoc,c]
   | pred k c=>
    have e:cubicMul a b (cubicMul a b (P r) (P (-k-1))) eps=cubicMul a b (P (r-k-1)) eps:=by
     simpa[zG_cubicMul_assoc,st,sub_eq_add_neg,add_assoc]using c
    simpa[zG_cubicMul_assoc,g,zG_cubicMul_one,sub_eq_add_neg,add_assoc]using congrArg (cubicMul a b
    · (z1_b a b eps)) e,
  fun m=>by
   have q:(cubicNorm a b (P m):ℚ)=1:=(d (fun u=>(cubicNorm a b u:ℚ)) (by simp[cubicNorm]) (fun x y=>
    by exact_mod_cast zG_cubicNorm_mul a b x y) (by simp[hN]) m).trans (by simp[hN]);exact_mod_cast
    q⟩
private def zG_cubicAdd (u v : ℤ × ℤ × ℤ) :ℤ×ℤ×ℤ:=(u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
private def zG_cubicNeg (u : ℤ × ℤ × ℤ) :ℤ×ℤ×ℤ:=(-u.1,-u.2.1,-u.2.2)
private structure z1_h (α : Type*) where inst:Group α
private def zG_inoueGrpInst {a b : ℕ} {eps : ℤ × ℤ × ℤ} (hN : cubicNorm a b eps = 1) (hpos : 0 <
  cubicRealEmb a b eps) :z1_h (zG_InoueGrp a b eps):=
 let md g h:zG_InoueGrp a b eps:=⟨g.m+h.m,zG_cubicAdd (cubicMul a b (zG_cubicZPow a b eps g.m) h.u)
  g.u⟩
 ⟨{
  mul:=md,one:=⟨0,0,0,0⟩,
  inv:=fun g=>⟨-g.m,zG_cubicNeg (cubicMul a b (zG_cubicZPow a b eps (-g.m)) g.u)⟩,
  mul_assoc:=fun g h k=>by
   change md (md g h) k=md g (md h k);dsimp[md];rw[add_assoc,←(zG_cubicZPow_spec hN hpos).2.2.1,
    zG_cubicMul_assoc];congr 1;ext<;>simp[cubicMul,zG_cubicAdd]<;>ring,
  one_mul:=fun⟨m,u⟩=>by
   change md ⟨0,0,0,0⟩ _=_;dsimp[md,zG_cubicZPow,zG_cubicPow];rw[zero_add,zG_one_cubicMul];congr 1
   ext<;>simp[zG_cubicAdd],
  mul_one:=fun⟨m,u⟩=>by
   change md _ ⟨0,0,0,0⟩=_;dsimp[md];rw[add_zero];congr 1;ext<;>simp[zG_cubicAdd,cubicMul],
  inv_mul_cancel:=fun⟨m,u⟩=>by change md _ _=⟨0,0,0,0⟩;simp[md,zG_cubicAdd,zG_cubicNeg]}⟩
private theorem zG_int_lattice_index_eq_abs_det {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (hdet : M.det
  ≠ 0) :∃s:Fin M.det.natAbs→(Fin m→ℤ),(∀u:Fin m→ℤ,∃(i:Fin M.det.natAbs) (g:Fin m→ℤ),u=M.mulVec g+s
  i)∧(∀(i j:Fin M.det.natAbs) (g:Fin m→ℤ),s i=M.mulVec g+s j→i=j):=by
 let N:=LinearMap.range M.mulVecLin
 have d:Injective M.mulVecLin:=fun a b h=>funext fun k=>mul_left_cancel₀ hdet
  (by
   simpa[mulVec_mulVec,adjugate_mul,smul_mulVec]using congrFun (congrArg M.adjugate.mulVec h) k)
 have c:M.det.natAbs=Nat.card ((Fin m→ℤ)⧸N):=LinearMap.det_toLin' M▸Submodule.natAbs_det_equiv N
  (LinearEquiv.ofInjective M.mulVecLin d).toAddEquiv
 have _:Finite ((Fin m→ℤ)⧸N):=Nat.finite_of_card_ne_zero (c▸Int.natAbs_ne_zero.mpr hdet)
 let e:=(Finite.equivFinOfCardEq c.symm).symm
 exact⟨fun i=>(e i).out,fun u=>((Submodule.Quotient.eq N).mp ((Submodule.Quotient.mk_out _).trans
   (e.apply_symm_apply (N.mkQ u)))).elim fun g h=>⟨_,-g,by
   rw[mulVec_neg,show M.mulVec g=_ from h];abel⟩,
  fun i j g h=>e.injective (by
   rw[←Submodule.Quotient.mk_out (e i),←Submodule.Quotient.mk_out (e j)];exact(Submodule.Quotient.eq
    N).mpr ⟨g,eq_sub_of_add_eq h.symm⟩)⟩
private theorem z1_s {m k : ℕ} {α : Type} (e : α ≃ (Fin m → ℤ)) (M : Matrix (Fin m) (Fin m) ℤ) (hk :
  1 ≤ k) (hd : M.det = k) :∃s:Fin k→α,(∀u,∃i g,e u=M.mulVec (e g)+e (s i))∧∀i j g,e (s i)=M.mulVec
  (e g)+e (s j)→i=j:=by
 obtain rfl:M.det.natAbs=k:=by simp[hd]
 have⟨s,c,d⟩:=zG_int_lattice_index_eq_abs_det M (by omega);exact⟨e.symm∘s,fun u=>
  let⟨i,g,h⟩:=c (e u);⟨i,e.symm g,by simpa using h⟩,fun i j g h=>d i j (e g) (by simpa using h)⟩
private theorem zG_cubic_cosets {a b k : ℕ} (v : ℤ × ℤ × ℤ) (hk : 1 ≤ k) (hv : cubicNorm a b v = (k
  : ℤ)) :∃s:Fin k→ℤ×ℤ×ℤ,(∀u:ℤ×ℤ×ℤ,∃(i:Fin k) (g:ℤ×ℤ×ℤ),u=zG_cubicAdd (cubicMul a b v g) (s i))∧(∀(i
  j:Fin k) (g:ℤ×ℤ×ℤ),s i=zG_cubicAdd (cubicMul a b v g) (s j)→i=j):=by
 let e:ℤ×ℤ×ℤ≃(Fin 3→ℤ):=⟨fun u=>![u.1,u.2.1,u.2.2],fun w=>(w 0,w 1,w 2),fun _=>rfl,fun _=>funext fun
  i=>by fin_cases i<;>rfl⟩;let M:Matrix (Fin 3) (Fin 3) ℤ:= .of ![![v.1,a*b*v.2.2,a*b*v.2.1],
  ![v.2.1,v.1,a*v.2.2],![v.2.2,b*v.2.1,v.1]]
 have hm g t:M.mulVec (e g)+e t=e (zG_cubicAdd (cubicMul a b v g) t):=funext fun i=>by
  change(M.mulVec ![g.1,g.2.1,g.2.2]) i+![t.1,t.2.1,t.2.2] i=![(zG_cubicAdd (cubicMul a b v g) t).1,
   (zG_cubicAdd (cubicMul a b v g) t).2.1,(zG_cubicAdd (cubicMul a b v g) t).2.2] i
  fin_cases i<;>simp[M,mulVec,dotProduct,sum_univ_three,cubicMul,zG_cubicAdd]<;>ring
 obtain⟨s,c,d⟩:=z1_s e M hk (by rw[det_fin_three,←hv];simp[M,cubicNorm];ring)
 simp only[hm,EmbeddingLike.apply_eq_iff_eq]at c d;exact⟨s,c,d⟩
private theorem zG_eisenstein_cosets {k : ℕ} (a b : ℤ) (hk : 1 ≤ k) (hab : (k : ℤ) = a ^ 2 - a * b +
  b ^ 2) :∃s:Fin k→ℤ×ℤ,(∀u:ℤ×ℤ,∃(i:Fin k) (g:ℤ×ℤ),u.1=a*g.1-b*g.2+(s i).1∧u.2=b*g.1+(a-b)*g.2+(s
  i).2)∧(∀(i j:Fin k) (g:ℤ×ℤ),(s i).1=a*g.1-b*g.2+(s j).1→(s i).2=b*g.1+(a-b)*g.2+(s j).2→i=j):=by
 let e:ℤ×ℤ≃(Fin 2→ℤ):=⟨fun u=>![u.1,u.2],fun w=>(w 0,w 1),fun _=>rfl,fun _=>funext fun i=>by
  fin_cases i<;>rfl⟩;let M:=of ![![a,-b],![b,a-b]]
 have hm u g t:e u=M.mulVec (e g)+e t↔u.1=a*g.1-b*g.2+t.1∧u.2=b*g.1+(a-b)*g.2+t.2:=by
  change(![u.1,u.2]=M.mulVec ![g.1,g.2]+![t.1,t.2])↔_
  simp only[funext_iff,forall_fin_two,Pi.add_apply,M,mulVec,dotProduct,Fin.sum_univ_two,of_apply,
   cons_val_zero,cons_val_one]
  exact⟨fun⟨r,s⟩=>⟨by linarith,by linarith⟩,fun⟨r,s⟩=>⟨by linarith,by linarith⟩⟩
 obtain⟨s,c,d⟩:=z1_s e M hk (by rw[det_fin_two,hab];simp[M];ring)
 simp only[hm]at c d;exact⟨s,c,fun i j g r t=>d i j g ⟨r,t⟩⟩
private theorem zG_eisenstein_mul_coords (a b c d : ℤ) :((a:ℂ)+b*eisensteinOmega)*((c:ℂ)+d*
  eisensteinOmega)=((a*c-b*d:ℤ):ℂ)+((b*c+a*d-b*d:ℤ):ℂ)*eisensteinOmega∧‖(a:ℂ)+b*eisensteinOmega‖^2=
  ((a^2-a*b+b^2:ℤ):ℝ):=by
 have⟨g,e,_,_,f,_⟩:=zG_omega_re_im;refine⟨by push_cast;linear_combination (b*d:ℂ)*f, ?_⟩
 rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp[g,e]
 linear_combination (b:ℝ)^2/4*sq_sqrt (by norm_num:(0:ℝ)≤3)
private theorem zG_inoue_holQuot {a b : ℕ} {eps : ℤ × ℤ × ℤ} (hab : 0 < a * b) (hN : cubicNorm a b
  eps = 1) (heps : 1 < cubicRealEmb a b eps) :∃D:zG_HolQuot 2,D.U={x:EuclideanSpace ℂ (Fin 2)| 0<
  (x.ofLp 0).im}∧∃hG:D.G=zG_InoueGrp a b eps,(∀(g:zG_InoueGrp a b eps) (x:EuclideanSpace ℂ (Fin 2)),
  D.act (cast hG.symm g) x=WithLp.toLp 2 ![((cubicRealEmb a b eps^g.m:ℝ):ℂ)*x.ofLp 0+(cubicRealEmb a
  b g.u:ℂ),cubicComplexEmb a b eps^g.m*x.ofLp 1+cubicComplexEmb a b g.u]):=by
 let d:=EuclideanSpace ℂ (Fin 2);have o:=zero_lt_one.trans heps;let _:=(zG_inoueGrpInst hN o).inst
 let l:=cubicRealEmb a b eps;let r:=cubicComplexEmb a b eps;have A:=log_pos heps
 have⟨rz,Y,_,_⟩:=zG_cubicZPow_spec hN o
 obtain⟨fn,⟨C,Cp,cc⟩,fr,_⟩:=zG_inoue_lattice_discrete_cocompact hab
 have L:r≠0:=fun h=>by simpa[hN,h,r]using zG_cubicNorm_eq_emb a b eps
 let f (g:zG_InoueGrp a b eps) (x:d):d:=WithLp.toLp 2 ![((l^g.m:ℝ):ℂ)*x.ofLp 0+cubicRealEmb a b g.u,
  r^g.m*x.ofLp 1+cubicComplexEmb a b g.u]
 have B:Continuous fun x:d=>(x.ofLp 0).im:=Complex.continuous_im.comp (PiLp.continuous_apply 2 _ 0)
 have _:Countable (zG_InoueGrp a b eps):=(show Injective fun g:zG_InoueGrp a b eps=>(g.m,g.u)from
  fun⟨_,_⟩ ⟨_,_⟩ h=>by cases h;rfl).countable
 refine⟨{
  U:={x| 0<(x.ofLp 0).im},hU:=isOpen_lt continuous_const B,
  hConn:=⟨⟨WithLp.toLp 2 ![.I,0],by simp⟩,Convex.isPreconnected fun x (j:(0:ℝ)<_) y (H:(0:ℝ)<_) s t
    hs ht st=>by
   change 0<((s•x+t•y).ofLp 0).im;simp only[PiLp.add_apply,PiLp.smul_apply,Complex.add_im,
    Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero];
    rcases hs.eq_or_lt with rfl|p;exacts[by
    simp_all,add_pos_of_pos_of_nonneg (mul_pos p j) (mul_nonneg ht H.le)]⟩,
  G:=_,grp:=_,hCnt:=inferInstance,act:=f,
  act_mem:=fun g _ h=>by simpa[f,←Complex.ofReal_zpow]using mul_pos (zpow_pos o g.m) h,
  act_one:=fun _ _=>(WithLp.equiv 2 _).injective (funext fun i=>by
   change(f ⟨0,0,0,0⟩ _).ofLp i=_;fin_cases i<;>simp[f,cubicRealEmb,cubicComplexEmb]),
  act_mul:=fun g h x _=>(WithLp.equiv 2 _).injective (funext fun i=>by
   have ra p q:cubicRealEmb a b (zG_cubicAdd p q)=cubicRealEmb a b p+cubicRealEmb a b q:=by
    simp[zG_cubicAdd,cubicRealEmb];ring
   have ca p q:cubicComplexEmb a b (zG_cubicAdd p q)=cubicComplexEmb a b p+cubicComplexEmb a b q:=by
    simp[zG_cubicAdd,cubicComplexEmb];ring
   rcases g with ⟨m,u⟩;rcases h with ⟨n,v⟩;change(f ⟨m+n,zG_cubicAdd (cubicMul a b (zG_cubicZPow a b
    eps m) v) u⟩ x).ofLp i=_
   fin_cases i<;>simp[f,ra,ca,zG_cubicRealEmb_mul,zG_cubicComplexEmb_mul,rz,Y,l,r,zpow_add₀
    (Complex.ofReal_ne_zero.mpr o.ne'),zpow_add₀ L]<;>ring),
  act_hol:=fun g=>let E:=EuclideanSpace.equiv (Fin 2) ℂ;
   (E.symm.contDiff.comp (contDiff_pi.mpr fun i=>by
    fin_cases i<;>exact(contDiff_const.mul ((ContinuousLinearMap.proj _).contDiff.comp
     E.contDiff)).add contDiff_const:ContDiff ℂ ⊤ (E∘f g))).contDiffOn,
  act_free:=fun⟨m,u⟩ x j h=>by
   have O:=congrArg (·.ofLp 0) h;have:l^m=1:=mul_right_cancel₀ j.ne' (by
    simpa[f,←Complex.ofReal_zpow]using congrArg Complex.im O);obtain rfl:m=0:=by_contra fun n=>
    (lt_or_gt_of_ne n).elim (fun q=>(zpow_lt_one_of_neg₀ heps q).ne this) fun q=>(one_lt_zpow₀ heps
    q).ne' this;rw[fr u (by simpa[f]using O) (by simpa[f]using congrArg (·.ofLp 1) h)];rfl,
  act_fin:=fun K J kU=>by
   rcases K.eq_empty_or_nonempty with rfl|ne; · simp
   have⟨y,H,V⟩:=J.exists_isMinOn ne B.continuousOn;obtain⟨z,_,P⟩:=J.exists_isMaxOn ne B.continuousOn
   have⟨R0,kR⟩:=J.isBounded.subset_closedBall 0;let R:=max R0 0;have W:=kU H
   let M:ℤ:=⌈log ((z.ofLp 0).im/(y.ofLp 0).im)/log l⌉₊;refine((finite_Icc (-M) M).biUnion fun m _=>
    (fn (R*(1+max (l^m) ‖r^m‖))).image fun u=>(⟨m,u⟩:zG_InoueGrp a b eps)).subset fun g ⟨x,j,F⟩=> ?_
   have N:(y.ofLp 0).im≤l^g.m*(x.ofLp 0).im∧l^g.m*(x.ofLp 0).im≤(z.ofLp 0).im:=by
    simpa[f,←Complex.ofReal_zpow]using And.intro (V F) (P F)
   have T {k:ℤ} (h:l^k≤(z.ofLp 0).im/(y.ofLp 0).im):k≤M:=mod_cast ((le_div_iff₀ A).mpr (log_zpow l k
    ▸log_le_log (zpow_pos o k) h)).trans (Nat.le_ceil _);have nb i {w} (hw:w∈K):‖w.ofLp i‖≤R:=
    (PiLp.norm_apply_le w i).trans ((mem_closedBall_zero_iff.mp (kR hw)).trans (le_max_left _ _))
   have bd i (c u:ℂ) (e:(f g x).ofLp i=c*x.ofLp i+u) (hc:‖c‖≤max (l^g.m) ‖r^g.m‖):‖u‖≤R*(1+max (l^
     g.m) ‖r^g.m‖):=by
    have:=eq_sub_of_add_eq' e.symm▸norm_sub_le ((f g x).ofLp i) (c*x.ofLp i);rw[norm_mul]at this
    nlinarith[nb i F,nb i j,mul_le_mul hc (nb i j) (norm_nonneg _) (by positivity),le_max_right R0
     0]
   exact mem_iUnion₂.mpr ⟨g.m,⟨neg_le.mp (T (by
    rw[zpow_neg,inv_eq_one_div,div_le_div_iff₀ (zpow_pos o _) W,one_mul,mul_comm]
    exact N.1.trans (mul_le_mul_of_nonneg_left (P j) (by positivity)))),
    T ((le_div_iff₀ W).mpr ((mul_le_mul_of_nonneg_left (V j) (by positivity)).trans N.2))⟩,g.u,
    ⟨(Complex.norm_real _).symm.trans_le (bd 0 _ _ rfl (by
      rw[Complex.norm_real,norm_of_nonneg (zpow_pos o _).le];exact le_max_left _ _)),
     bd 1 _ _ rfl (le_max_right _ _)⟩,rfl⟩,
  act_cocompact:=⟨(fun q:ℝ×ℝ× ℂ=>WithLp.toLp 2 ![q.2.1+q.1* .I,q.2.2]) '' (Icc 1 l×ˢclosedBall 0 C×ˢ
    closedBall 0 C),(isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _
    _))).image ((EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp (continuous_pi fun i=>by
    fin_cases i<;>dsimp<;>fun_prop)),
   fun _ ⟨_,h,e⟩=>e▸by simpa using zero_lt_one.trans_le h.1.1,
   fun x (j:(0:ℝ)<_)=>by
    let t:=log (x.ofLp 0).im/log l;let m:=-⌊t⌋;have S:=mul_pos (zpow_pos o m) j
    have Q:log (l^m*(x.ofLp 0).im)=Int.fract t*log l:=by
     rw[log_mul (zpow_pos o m).ne' j.ne',log_zpow,Int.fract,sub_mul,div_mul_cancel₀ _ A.ne'];
      push_cast[m];ring
    have⟨u,Z,h2⟩:=cc (l^m*(x.ofLp 0).re) (r^m*x.ofLp 1)
    exact⟨⟨m,u⟩,(_,_,_),⟨⟨exp_log S▸Q▸one_le_exp (mul_nonneg (Int.fract_nonneg _) A.le),
      (log_le_log_iff S o).mp (Q.trans_le (mul_le_of_le_one_left A.le (Int.fract_lt_one _).le))⟩,by
      simpa[norm_eq_abs]using Z,by simpa using h2⟩,
     (WithLp.equiv 2 _).injective (funext fun i=>by
      fin_cases i<;>simp[f,Complex.ext_iff];constructor<;>ring)⟩⟩},
  rfl,⟨rfl,fun _ _=>rfl⟩⟩
end

section
open Set Filter Topology MeasureTheory
open WithLp (toLp equiv)
open ENNReal (ofReal)
open Real (sqrt)
private theorem z30 {n : ℕ} {x y : EuclideanSpace ℂ (Fin n)} (h : ∀ i, x.ofLp i = y.ofLp i) :
 x = y := (equiv 2 _).injective (funext h)
private noncomputable def z3a {α : Type*} (m : α → α → α) (e : α) (pw : α → ℕ → α)
 (g : ℕ → α) (k : ℕ) : α :=
 ((List.range (k+1)).map fun p=>pw (g p) (k.factorization p)).foldr m e
private theorem z3b {α : Type*} (m : α → α → α) (e : α) (hc : ∀ x y, m x y = m y x)
 (ha : ∀ x y z, m (m x y) z = m x (m y z)) (h1 : ∀ x, m e x = x) (pw : α → ℕ → α)
 (p0 : ∀ x, pw x 0 = e) (p1 : ∀ x, pw x 1 = x) (pa : ∀ x a b, pw x (a + b) = m (pw x a) (pw x b))
 (g : ℕ → α) : z3a m e pw g 1 = e ∧
 (∀ j k,1≤j→1≤k→z3a m e pw g (j*k)=m (z3a m e pw g j) (z3a m e pw g k)) ∧
 ∀ {β : Type*} [CommMonoid β] (Φ : α → β), Φ e = 1 → (∀ x y, Φ (m x y) = Φ x * Φ y) →
  ∀ k, Φ (z3a m e pw g k) = ∏ p ∈ Finset.range (k + 1), Φ (g p) ^ k.factorization p := by
 let fd:ℕ→(ℕ → α) → α:=fun M f=>((List.range M).map f).foldr m e
 have hr:∀ (L:List α) a,L.foldr m (m a e)=m (L.foldr m e) a:=fun L a=>by
  induction L with
  | nil=>rw[List.foldr_nil,List.foldr_nil,h1,hc,h1]
  | cons _ _ ih=>simp only[List.foldr_cons,ih,ha]
 have hs:∀ M f,fd (M+1) f=m (fd M f) (f M):=fun M f=>by
  simpa[fd,List.range_succ] using hr _ _
 have hfm:∀ M f f',fd M (fun p=>m (f p) (f' p))=m (fd M f) (fd M f'):=fun M f f'=>by
  induction M with
  | zero=>simp[fd,h1]
  | succ n ih=>rw[hs,hs,hs,ih,ha,ha,←ha (fd n f'),hc (fd n f'),ha]
 have hfe:∀ k N,k≤N→fd (N+1) (fun p=>pw (g p) (k.factorization p)) =
  z3a m e pw g k:=fun k N hk=>by
  induction N with
  | zero=>rw[show k=0 by omega];rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hl
    · rfl
    · rw[hs,ih (by omega),show k.factorization (n+1)=0 from
       if h0:k=0 then by simp[h0] else Nat.factorization_eq_zero_of_not_dvd fun d=>by
        have:=Nat.le_of_dvd (Nat.pos_of_ne_zero h0) d;omega,p0,hc,h1]
 refine⟨by simp[z3a,List.range_succ,p0,h1],fun j k hj hk => ?_,fun Φ f1 fm k => ?_⟩
 · rw[←hfe j (j*k) (Nat.le_mul_of_pos_right j hk),←hfe k (j*k) (Nat.le_mul_of_pos_left k hj),←hfm]
   change fd (j*k+1) _=fd (j*k+1) _;congr 1;funext p
   simp[Nat.factorization_mul (by omega:j≠0) (by omega:k≠0),pa]
 · have hp:∀ x c,Φ (pw x c)=Φ x^c:=fun x c=>by
    induction c with | zero=>rw[p0,f1,pow_zero] | succ c ih=>rw[pa,fm,ih,p1,pow_succ]
   have hf:∀ M,Φ (fd M fun p=>pw (g p) (k.factorization p)) =
    ∏ p∈Finset.range M,Φ (g p)^k.factorization p:=fun M=>by
    induction M with | zero=>simp[fd,f1] | succ n ih=>rw[hs,Finset.prod_range_succ,fm,ih,hp]
   exact hf (k+1)
private theorem z3c {k : ℕ} (hk : 1 ≤ k) :
 ∏ p ∈ Finset.range (k + 1), (p : ℤ) ^ (k.factorization p) = (k : ℤ) := by
 have q0:k.factorization.support⊆Finset.range (k+1):=fun p hp=>by
  rw[Nat.support_factorization,Nat.mem_primeFactors]at hp
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hk hp.2.1))
 have q1 : ∏ p∈Finset.range (k+1),p^(k.factorization p)=k:=by
  rw[←Finset.prod_subset q0 (fun p _ hp=>by
   rw[Finsupp.notMem_support_iff.mp hp,pow_zero])]
  exact Nat.prod_factorization_pow_eq_self (by omega)
 exact_mod_cast q1
private noncomputable def zG_diagAffine {n : ℕ} (d c : Fin n → ℂ)
 (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
 toLp 2 fun i=>d i*x.ofLp i+c i
private theorem zG_diagAffine_spec {n : ℕ} (d c : Fin n → ℂ) :
 ContDiff ℂ ⊤ (zG_diagAffine d c) ∧
 ∀ x : EuclideanSpace ℂ (Fin n),
  LinearMap.det (fderiv ℂ (zG_diagAffine d c) x).toLinearMap = ∏ i : Fin n, d i := by
 let L:EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  {toFun:=fun v=>toLp 2 fun i=>d i*v.ofLp i
   map_add':=fun u v=>z30 (fun i=>mul_add (d i) _ _)
   map_smul':=fun r v=>z30 (fun i=>by
    change d i*(r*v.ofLp i)=r*(d i*v.ofLp i);ring)}
 let Lc:EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n):=L.toContinuousLinearMap
 have heq:zG_diagAffine d c=fun x=>Lc x+toLp 2 c:=by ext x i;rfl
 refine⟨by rw[heq];exact Lc.contDiff.add contDiff_const,fun x => ?_⟩
 have hfd:fderiv ℂ (zG_diagAffine d c) x=Lc:=by
  rw[heq];exact (Lc.hasFDerivAt.add_const (toLp 2 c)).fderiv
 rw[hfd];let bas:Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
 rw[←LinearMap.det_toMatrix bas]
 have q0:LinearMap.toMatrix bas bas Lc.toLinearMap=Matrix.diagonal d:=by
  ext i j
  simp[LinearMap.toMatrix_apply,bas,EuclideanSpace.basisFun_apply,Lc,L,
   PiLp.single_apply,Matrix.diagonal_apply,eq_comm]
 rw[q0,Matrix.det_diagonal]
private structure z3d (H M : Type*) [TopologicalSpace H] [TopologicalSpace M] where
 inst : ChartedSpace H M
private noncomputable def zG_transportChart {n : ℕ} {A B : Type*} [TopologicalSpace A]
 [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] (e : A ≃ₜ B) :
 z3d (EuclideanSpace ℂ (Fin n)) B :=
 {inst :=
  {atlas:={f | ∃ g∈atlas (EuclideanSpace ℂ (Fin n)) A,
    f=e.symm.toOpenPartialHomeomorph.trans g}
   chartAt:=fun q=>e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm q))
   mem_chart_source:=fun q=>⟨trivial,mem_chart_source _ (e.symm q)⟩
   chart_mem_atlas:=fun q=>⟨chartAt _ (e.symm q),chart_mem_atlas _ (e.symm q),rfl⟩}}
private theorem z3e {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] [ChartedSpace (EuclideanSpace ℂ (Fin n)) B]
 {f : A → B} {p : A} (hf : ContMDiffAt (complexModel n) (complexModel n) ⊤ f p) :
 ContMDiffAt (realModel n) (realModel n) ⊤ f p := by
 obtain⟨hc,h2⟩:=contMDiffAt_iff.mp hf;exact contMDiffAt_iff.mpr ⟨hc,
  by simpa[complexModel,realModel] using h2.restrict_scalars ℝ⟩
private theorem z3f {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] [ChartedSpace (EuclideanSpace ℂ (Fin n)) B]
 {f : A → B} (hf : ContMDiff (complexModel n) (complexModel n) ⊤ f) :
 ContMDiff (realModel n) (realModel n) ⊤ f := fun p => z3e (hf p)
private theorem z3cd {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] [ChartedSpace (EuclideanSpace ℂ (Fin n)) Y]
 {f : X → Y} (hf : Continuous f) (h : ∀ p, ∃ U ∈ 𝓝 (extChartAt (complexModel n) p p),
  ∀ z ∈ U, extChartAt (complexModel n) (f p) (f ((extChartAt (complexModel n) p).symm z)) = z) :
 ContMDiff (complexModel n) (complexModel n) ⊤ f := fun p => let ⟨_,hU,he⟩:=h p
 contMDiffAt_iff.mpr ⟨hf.continuousAt,contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq
  (eventually_nhdsWithin_of_eventually_nhds (Eventually.mono hU he)) (he _ (mem_of_mem_nhds hU))⟩
private theorem zG_transport_manifold (n : ℕ) {A B : Type*} [TopologicalSpace A]
 [TopologicalSpace B]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] [hM : IsManifold (complexModel n) ⊤ A]
 (e : A ≃ₜ B) :
 let _ : ChartedSpace (EuclideanSpace ℂ (Fin n)) B := (zG_transportChart e).inst
 IsManifold (complexModel n) ⊤ B ∧
 ContMDiff (complexModel n) (complexModel n) ⊤ e ∧
 ContMDiff (complexModel n) (complexModel n) ⊤ e.symm:=by
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) B:=(zG_transportChart e).inst
 have hcB:∀ q:B,chartAt (EuclideanSpace ℂ (Fin n)) q =
  e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm q)):=fun _=>rfl
 refine⟨
  {compatible:=by
    rintro _ _ ⟨g₁,h₁,rfl⟩ ⟨g₂,h₂,rfl⟩
    rw[show (e.symm.toOpenPartialHomeomorph.trans g₁).symm.trans
     (e.symm.toOpenPartialHomeomorph.trans g₂)=g₁.symm.trans g₂ by
     ext<;>simp[OpenPartialHomeomorph.trans_toPartialEquiv]];exact hM.compatible h₁ h₂},
  z3cd e.continuous fun p=>⟨_,(chartAt (EuclideanSpace ℂ (Fin n)) p).open_target.mem_nhds
   (by simp[complexModel,extChartAt]),fun _ h=>by
    simp[complexModel,extChartAt,hcB,(chartAt (EuclideanSpace ℂ (Fin n)) p).right_inv h]⟩,
  z3cd e.symm.continuous fun q=>⟨_,(chartAt (EuclideanSpace ℂ (Fin n)) (e.symm
    q)).open_target.mem_nhds
   (by simp[complexModel,extChartAt,hcB]),fun _ h=>by
    simp[complexModel,extChartAt,hcB,(chartAt (EuclideanSpace ℂ (Fin n)) (e.symm q)).right_inv h]⟩⟩
private theorem z3fw {n k : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) X] [ChartedSpace (EuclideanSpace ℂ (Fin n)) Y]
 (f : X ≃ₜ Y) {g : X → X} (hf : ContMDiff (complexModel n) (complexModel n) ⊤ f)
 (hs : ContMDiff (complexModel n) (complexModel n) ⊤ f.symm)
 (h : IsHolomorphicCoveringOfDegree n g k) : IsHolomorphicCoveringOfDegree n (f ∘ g ∘ f.symm) k :=
 let ⟨h1,h2,h3⟩:=h;⟨hf.comp (h1.comp hs),(isCoveringMap_iff_isCoveringMapOn_univ.mpr
  (by simpa using h2.isCoveringMapOn.homeomorph_comp f)).comp_homeomorph f.symm,fun q =>
  h3 (f.symm q)▸Nat.card_congr
   {toFun:=fun x=>⟨f.symm x.1,f.injective (x.2.trans (f.apply_symm_apply q).symm)⟩
    invFun:=fun y=>⟨f y.1,by change f (g _)=q;rw[f.symm_apply_apply,y.2,f.apply_symm_apply]⟩
    left_inv:=fun x=>Subtype.ext (f.apply_symm_apply x.1)
    right_inv:=fun y=>Subtype.ext (f.symm_apply_apply y.1)}⟩
private theorem zG_transport_cover {n k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] [IsManifold (complexModel n) ⊤ A]
 (e : A ≃ₜ B) {φ : A → A} :
 let _ : ChartedSpace (EuclideanSpace ℂ (Fin n)) B := (zG_transportChart e).inst
 IsHolomorphicCoveringOfDegree n (e ∘ φ ∘ e.symm) k↔IsHolomorphicCoveringOfDegree n φ k:=by
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) B:=(zG_transportChart e).inst
 obtain⟨_,he,hes⟩:=zG_transport_manifold n e
 exact⟨fun h=>(show e.symm∘(e ∘ φ ∘ e.symm)∘e.symm.symm=φ from funext fun _=>by simp) ▸
  z3fw e.symm hes he h,z3fw e he hes⟩
private theorem z3g {n : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
 [ChartedSpace (EuclideanSpace ℂ (Fin n)) A] [IsManifold (complexModel n) ⊤ A]
 (e : A ≃ₜ B) (Ω : RealVolumeForm n A) (hΩ : IsSmoothNowhereVanishingForm n Ω) :
 let _ : ChartedSpace (EuclideanSpace ℂ (Fin n)) B := (zG_transportChart e).inst
 ∃ ΩB:RealVolumeForm n B,IsSmoothNowhereVanishingForm n ΩB ∧
  ∀ (φ : A→A) (c:ℝ),ContMDiff (complexModel n) (complexModel n) ⊤ φ →
   PullsBackVolumeFormBy n Ω φ c→PullsBackVolumeFormBy n ΩB (e ∘ φ ∘ e.symm) c:=by
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) B:=(zG_transportChart e).inst
 obtain⟨_,he,hes⟩:=zG_transport_manifold n e;have heR:=z3f he;have q0:=z3f hes
 have hcB:∀ q:B,chartAt (EuclideanSpace ℂ (Fin n)) q =
  e.symm.toOpenPartialHomeomorph.trans (chartAt _ (e.symm q)):=fun _=>rfl
 have hms:∀ q:B,mfderiv (realModel n) (realModel n) e.symm q= .id ℝ _:=fun q=>by
  have hmd:=(q0 q).mdifferentiableAt (by simp)
  let g:=chartAt (EuclideanSpace ℂ (Fin n)) (e.symm q)
  have hv:writtenInExtChartAt (realModel n) (realModel n) q e.symm =ᶠ[𝓝
   (extChartAt (realModel n) q q)] id:=by
   have ht:(extChartAt (realModel n) q).target=g.target:=by
    simp[g,realModel,extChartAt,hcB]
   have ho:IsOpen (extChartAt (realModel n) q).target:=ht.symm▸g.open_target
   filter_upwards [ho.mem_nhds (mem_extChartAt_target (I:=realModel n) q)] with z hz
   rw[ht]at hz;change g (e.symm (e (g.symm z)))=z;rw[e.symm_apply_apply,g.right_inv hz]
  ext v;simp only[mfderiv,hmd, ↓reduceIte,show range (realModel n)=univ by simp[realModel],
   fderivWithin_univ,hv.fderiv_eq]
  exact congr_arg (· v) (fderiv_id (𝕜:=ℝ) (E:=EuclideanSpace ℂ (Fin n)))
 have hme:∀ p:A,mfderiv (realModel n) (realModel n) e p= .id ℝ _:=fun p=>by
  have h1:=mfderiv_comp p ((q0 (e p)).mdifferentiableAt (by simp))
   ((heR p).mdifferentiableAt (by simp))
  have hid:mfderiv (realModel n) (realModel n) (id:A→A) p= .id ℝ _:=by
   have hmd:MDifferentiableAt (realModel n) (realModel n) (id:A→A) p :=
    (z3f (contMDiff_id (I:=complexModel n) (n:=⊤)) p).mdifferentiableAt (by simp)
   let gp:=chartAt (EuclideanSpace ℂ (Fin n)) p
   have hw:writtenInExtChartAt (realModel n) (realModel n) p (id:A→A) =ᶠ[𝓝
    (extChartAt (realModel n) p p)] id:=by
    have ht:(extChartAt (realModel n) p).target=gp.target:=by
     simp[gp,realModel,extChartAt]
    have ho:IsOpen (extChartAt (realModel n) p).target:=ht.symm▸gp.open_target
    filter_upwards [ho.mem_nhds (mem_extChartAt_target (I:=realModel n) p)] with z hz
    rw[ht]at hz;exact gp.right_inv hz
   ext v;simp only[mfderiv,hmd, ↓reduceIte,
    show range (realModel n)=univ by simp[realModel],fderivWithin_univ,hw.fderiv_eq]
   exact congr_arg (· v) (fderiv_id (𝕜:=ℝ) (E:=EuclideanSpace ℂ (Fin n)))
  rw[show e.symm∘e=(id:A→A) from funext e.symm_apply_apply,hid,hms]at h1;exact h1.symm
 refine⟨fun q => Ω (e.symm q),⟨fun q=>hΩ.1 _,?_⟩,fun φ c hφ hp q v => ?_⟩
 · rintro _ ⟨g,hg,rfl⟩
   rw[show (e.symm.toOpenPartialHomeomorph.trans g).target=g.target by simp]
   refine (hΩ.2 g hg).congr fun z hz => ?_
   have hch:mfderiv (realModel n) (realModel n) (e∘g.symm) z =
    mfderiv (realModel n) (realModel n) g.symm z:=by
    rw[mfderiv_comp z ((heR _).mdifferentiableAt (by simp)) ((z3e
     ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hg)).contMDiffAt
      (g.open_target.mem_nhds hz))).mdifferentiableAt (by simp)),hme];rfl
   change (Ω (e.symm (e (g.symm z)))).compContinuousLinearMap
    (mfderiv (realModel n) (realModel n) (e∘g.symm) z)=_;rw[e.symm_apply_apply,hch];rfl
 · have m1:=(q0 q).mdifferentiableAt (by simp)
   have m2:=(z3f hφ (e.symm q)).mdifferentiableAt (by simp)
   have hch:mfderiv (realModel n) (realModel n) (e ∘ φ ∘ e.symm) q =
    mfderiv (realModel n) (realModel n) φ (e.symm q):=by
    rw[mfderiv_comp q ((heR _).mdifferentiableAt (by simp)) (m2.comp q m1),
     mfderiv_comp q m2 m1,hme,hms];rfl
   change Ω (e.symm (e (φ (e.symm q)))) (fun i =>
    mfderiv (realModel n) (realModel n) (e ∘ φ ∘ e.symm) q (v i))=_
   rw[e.symm_apply_apply,hch];exact hp (e.symm q) v
private def z3h (u v : ℤ × ℤ) : ℤ × ℤ := (u.1*v.1 - u.2*v.2,u.2*v.1+u.1*v.2 - u.2*v.2)
private def z3i (u : ℤ × ℤ) : ℕ → ℤ × ℤ
 | 0 => (1, 0)
 | k + 1 => z3h (z3i u k) u
private noncomputable def z3j (k : ℕ) : ℤ × ℤ := z3a z3h (1,0) z3i (fun p => if Nat.Prime p then
   if p=3 then (1,-1)
   else if p % 3=1 then
    Classical.epsilon fun u:ℤ × ℤ=>(p:ℤ)=u.1^2 - u.1*u.2+u.2^2
   else (1,0)
  else (1,0)) k
private noncomputable def z3k (k : ℕ) : ℤ × ℤ × ℤ :=
 z3a (cubicMul 2 1) (1,0,0) (zG_cubicPow 2 1) (fun p=>if Nat.Prime p then
   if p=2 then (0,1,0)
   else if p % 3=2 then
    Classical.epsilon fun v:ℤ × ℤ × ℤ=>0<cubicRealEmb 2 1 v∧cubicNorm 2 1 v=(p:ℤ)
   else (1,0,0)
  else (1,0,0)) k
private theorem z3l (k : ℕ) (f : ℕ → ℤ) (hf : ∀ p, 1 ≤ f p) :
 1 ≤ ∏ p ∈ Finset.range (k + 1), f p ^ k.factorization p := by
 have hp:∀ {a:ℤ} (e:ℕ),1≤a→1≤a^e:=fun e h=>by
  induction e with | zero=>simp | succ _ i=>rw[pow_succ];nlinarith
 have hm:∀ M,1≤∏ p∈Finset.range M,f p^k.factorization p:=fun M=>by
  induction M with
  | zero=>simp
  | succ n i=>rw[Finset.prod_range_succ];nlinarith[hp (k.factorization n) (hf n)]
 exact hm (k+1)
private theorem z3m :
 z3j 1 = (1, 0) ∧ z3k 1 = (1, 0, 0) ∧
 (∀ j k,1≤j→1≤k→z3j (j*k)=z3h (z3j j) (z3j k)∧z3k (j*k)=cubicMul 2 1 (z3k j) (z3k k)) ∧
 ∀ k,1≤k→∃ m₁ m₂:ℕ,1≤m₁∧1≤m₂∧m₁*m₂=k∧(m₁:ℤ)=(z3j k).1^2 - (z3j k).1*(z3j k).2+(z3j k).2^2 ∧
  0 < cubicRealEmb 2 1 (z3k k) ∧ cubicNorm 2 1 (z3k k) = (m₂ : ℤ) := by
 have heS:=z3b z3h (1,0) (fun _ _=>by ext<;>simp[z3h]<;>ring)
  (fun _ _ _=>by ext<;>simp[z3h]<;>ring) (fun _=>by ext<;>simp[z3h])
  z3i (fun _=>rfl) (fun _=>by ext<;>simp[z3i,z3h]) fun u a b=>by
   induction b with
   | zero=>ext<;>simp[z3i,z3h]
   | succ _ ih=>ext<;>simp[z3i,ih,z3h]<;>ring
 have hcS:=z3b (cubicMul 2 1) (1,0,0) (zG_cubicMul_comm 2 1) (zG_cubicMul_assoc 2 1)
  (zG_one_cubicMul 2 1) (zG_cubicPow 2 1) (fun _=>rfl) (zG_one_cubicMul 2 1) fun u a b=>by
   induction b with
   | zero=>simp[zG_cubicPow,zG_cubicMul_one]
   | succ _ ih=>simp[zG_cubicPow,ih,zG_cubicMul_assoc]
 let eN:ℤ × ℤ→ℤ:=fun u=>u.1^2 - u.1*u.2+u.2^2
 let ge:ℕ→ℤ × ℤ:=fun p=>if Nat.Prime p then if p=3 then (1,-1)
  else if p % 3=1 then Classical.epsilon fun u:ℤ × ℤ=>(p:ℤ)=eN u else (1,0) else (1,0)
 let gc:ℕ→ℤ × ℤ × ℤ:=fun p=>if Nat.Prime p then if p=2 then (0,1,0)
  else if p % 3=2 then Classical.epsilon fun v=>0<cubicRealEmb 2 1 v∧cubicNorm 2 1 v=p
  else (1,0,0) else (1,0,0)
 refine⟨(heS ge).1,(hcS gc).1,fun j k hj hk=>⟨(heS ge).2.1 j k hj hk,(hcS gc).2.1 j k hj hk⟩,
  fun k hk => ?_⟩
 have heN:=(heS ge).2.2 eN (by simp[eN]) (fun _ _=>by simp[eN,z3h];ring) k
 have hcN:=(hcS gc).2.2 (cubicNorm 2 1) (by simp[cubicNorm]) (zG_cubicNorm_mul 2 1) k
 have hcR:=(hcS gc).2.2 (cubicRealEmb 2 1) (by simp[cubicRealEmb]) (zG_cubicRealEmb_mul 2 1) k
 have hsp:∀ p,1≤eN (ge p)∧1≤cubicNorm 2 1 (gc p)∧0<cubicRealEmb 2 1 (gc p) ∧
  (Nat.Prime p→eN (ge p)*cubicNorm 2 1 (gc p)=p):=fun p=>by
  by_cases hp:Nat.Prime p
  · have hp1:(1:ℤ)≤p:=by exact_mod_cast hp.pos
    by_cases h3:p=3
    · subst h3;norm_num[ge,gc,eN,cubicNorm,cubicRealEmb,Nat.prime_three]
    by_cases h1:p % 3=1
    · have he:(p:ℤ)=eN (Classical.epsilon fun u:ℤ × ℤ=>(p:ℤ)=eN u) :=
       Classical.epsilon_spec (p:=fun u:ℤ × ℤ=>(p:ℤ)=eN u)
        (let ⟨a,b,h⟩:=zG_eisenstein_prime_norm hp (by omega);⟨(a,b),h⟩)
      simp only[ge,gc,hp,h3,h1, ↓reduceIte,if_neg (show p≠2 by omega)]
      rw[←he]
      exact⟨hp1,by norm_num[cubicNorm],by norm_num[cubicRealEmb],fun _=>by norm_num[cubicNorm]⟩
    have hm2:p % 3=2:=by
     have:=hp.two_le
     have:p % 3≠0:=fun z=>h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero z)).symm
     omega
    by_cases h2:p=2
    · subst h2;norm_num[ge,gc,eN,cubicNorm,cubicRealEmb,posCbrt,Nat.prime_two];positivity
    have _:Fact (Nat.Prime p):=⟨hp⟩
    have h2n:((2:ℕ) : ZMod p)≠0:=fun z=>h2 ((Nat.prime_dvd_prime_iff_eq hp
     Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp z))
    obtain⟨hrc,hnc⟩:=Classical.epsilon_spec (p:=fun v=>0<cubicRealEmb 2 1 v ∧
     cubicNorm 2 1 v=p) (zG_fourCubic_prime_norm 0 hp ⟨((2:ℕ) : ZMod p)^((2*p - 1)/3),by
      rw[←pow_mul,show ((2*p - 1)/3)*3=(p - 1)*2+1 by omega,pow_add,pow_one,
       pow_mul,ZMod.pow_card_sub_one_eq_one h2n];simp[fourCubicParams]⟩)
    simp only[ge,gc,hp,h3,h2,hm2, ↓reduceIte];exact⟨by simp[eN],by omega,hrc,fun _=>by simp[eN,hnc]⟩
  · simp[ge,gc,hp,eN,cubicNorm,cubicRealEmb]
 have ep:1≤eN (z3j k):=heN▸z3l k _ fun p=>(hsp p).1
 have cp:1≤cubicNorm 2 1 (z3k k):=hcN▸z3l k _ fun p=>(hsp p).2.1;have en:0≤eN (z3j k):=by linarith
 have cn:0≤cubicNorm 2 1 (z3k k):=by linarith
 have hpr:eN (z3j k)*cubicNorm 2 1 (z3k k)=k:=by
  rw[show eN (z3j k)=_ from heN,show cubicNorm 2 1 (z3k k)=_ from hcN,
   ←Finset.prod_mul_distrib,←z3c hk]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp:Nat.Prime p
  · rw[←mul_pow,(hsp p).2.2.2 hp]
  · simp[Nat.factorization_eq_zero_of_not_prime k hp]
 exact⟨(eN (z3j k)).toNat,(cubicNorm 2 1 (z3k k)).toNat,
  by zify;rwa[Int.toNat_of_nonneg en],by zify;rwa[Int.toNat_of_nonneg cn],
  by exact_mod_cast (by rw[Int.toNat_of_nonneg en,Int.toNat_of_nonneg cn,hpr] :
   ((eN (z3j k)).toNat:ℤ)*(cubicNorm 2 1 (z3k k)).toNat=k),
  Int.toNat_of_nonneg en,hcR▸Finset.prod_pos fun p _=>pow_pos (hsp p).2.2.1 _,
  (Int.toNat_of_nonneg cn).symm⟩
private noncomputable def z3n (i : Fin 4) (k : ℕ) : ℤ × ℤ × ℤ :=
 let P:=fourCubicParams i
 z3a (cubicMul P.1 P.2.1) (1,0,0) (zG_cubicPow P.1 P.2.1) (fun p=>if Nat.Prime p then
   let _:Nonempty (Fin 4 × (ℤ × ℤ × ℤ)):=⟨(0,(0,0,0))⟩
   let iv:=Classical.epsilon fun iv:Fin 4 × (ℤ × ℤ × ℤ) =>
    0<cubicRealEmb (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2 ∧
    cubicNorm (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2=p
   if iv.1=i then iv.2 else (1,0,0)
  else (1,0,0)) k
private theorem z3o :
 (∀ i, z3n i 1 = (1, 0, 0)) ∧
 (∀ i j k, 1 ≤ j → 1 ≤ k → z3n i (j * k) =
  cubicMul (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i j) (z3n i k)) ∧
 ∀ k, 1 ≤ k → ∃ m : Fin 4 → ℕ, (∀ i, 1 ≤ m i) ∧ ∏ i, m i = k ∧ ∀ i,
  0 < cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k) ∧
  cubicNorm (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k) = m i := by
 have hS:=fun i:Fin 4=>z3b (cubicMul (fourCubicParams i).1 (fourCubicParams i).2.1)
  (1,0,0) (zG_cubicMul_comm _ _) (zG_cubicMul_assoc _ _) (zG_one_cubicMul _ _) (zG_cubicPow _ _)
  (fun _=>rfl) (zG_one_cubicMul _ _) fun u a b=>by
   induction b with
   | zero=>simp[zG_cubicPow,zG_cubicMul_one]
   | succ _ ih=>rw[Nat.add_succ,zG_cubicPow,zG_cubicPow,ih,zG_cubicMul_assoc]
 refine⟨fun i=>(hS i _).1,fun i j k hj hk=>(hS i _).2.1 j k hj hk,fun k hk => ?_⟩
 let _:Nonempty (Fin 4 × (ℤ × ℤ × ℤ)):=⟨(0,(0,0,0))⟩
 let cP:ℕ→Fin 4 × (ℤ × ℤ × ℤ):=fun p=>Classical.epsilon fun iv:Fin 4 × (ℤ × ℤ × ℤ) =>
  0<cubicRealEmb (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2 ∧
  cubicNorm (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2=p
 have hch:∀ {p},Nat.Prime p →
  0<cubicRealEmb (fourCubicParams (cP p).1).1 (fourCubicParams (cP p).1).2.1 (cP p).2 ∧
  cubicNorm (fourCubicParams (cP p).1).1 (fourCubicParams (cP p).1).2.1 (cP p).2=p :=
  fun {p} hp=>Classical.epsilon_spec (p:=fun iv:Fin 4 × (ℤ × ℤ × ℤ) =>
   0<cubicRealEmb (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2 ∧
   cubicNorm (fourCubicParams iv.1).1 (fourCubicParams iv.1).2.1 iv.2=p)
   (let ⟨i,v,h⟩:=zG_fourCubic_covers_every_prime hp;⟨(i,v),h⟩)
 let gx:Fin 4→ℕ→ℤ × ℤ × ℤ:=fun i p =>
  if Nat.Prime p then if (cP p).1=i then (cP p).2 else (1,0,0) else (1,0,0)
 have hNi:∀ i,cubicNorm (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k) =
  ∏ p∈Finset.range (k+1),(if Nat.Prime p∧(cP p).1=i then (p:ℤ) else 1) ^
   k.factorization p:=fun i =>
  ((hS i (gx i)).2.2 (cubicNorm _ _) (by simp[cubicNorm]) (zG_cubicNorm_mul _ _) k).trans
   (Finset.prod_congr rfl fun p _ =>
    if hp:Nat.Prime p then if hi:(cP p).1=i then by
     simp only[gx,hp,hi,and_self, ↓reduceIte];rw[←hi,(hch hp).2]
    else by simp[gx,hp,hi,cubicNorm] else by simp[gx,hp,cubicNorm])
 have hpN:∀ i,1≤cubicNorm (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k) :=
  fun i=>(hNi i)▸z3l k _ fun p=>by
   split_ifs with h<;>[exact_mod_cast h.1.pos;exact le_rfl]
 have hpR:∀ i,0<cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k) :=
  fun i=>((hS i (gx i)).2.2 (cubicRealEmb _ _) (by simp[cubicRealEmb])
   (zG_cubicRealEmb_mul _ _) k)▸Finset.prod_pos fun p _=>pow_pos (
    if hp:Nat.Prime p then if hi:(cP p).1=i then
     by simp only[gx,hp,hi, ↓reduceIte];exact hi▸(hch hp).1
    else by simp[gx,hp,hi,cubicRealEmb] else by simp[gx,hp,cubicRealEmb]) _
 let m:Fin 4→ℕ:=fun i =>
  (cubicNorm (fourCubicParams i).1 (fourCubicParams i).2.1 (z3n i k)).toNat
 have hmZ:∀ i,(m i:ℤ)=cubicNorm _ _ (z3n i k) :=
  fun i=>Int.toNat_of_nonneg (by linarith[hpN i])
 refine⟨m,fun i=>by zify;rw[hmZ i];exact hpN i,?_,fun i=>⟨hpR i,(hmZ i).symm⟩⟩
 exact_mod_cast (by
  simp_rw[hmZ,hNi];rw[Finset.prod_comm,←z3c hk]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp:Nat.Prime p
  · generalize (cP p).1=ci;fin_cases ci<;>simp[hp]
  · simp[Nat.factorization_eq_zero_of_not_prime k hp] : (∏ i,(m i:ℤ))=k)
private theorem z3p :
 (∀ R : ℝ, {u : ℤ × ℤ | ‖(u.1 : ℂ) + u.2 * eisensteinOmega‖ ≤ R}.Finite) ∧
 (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ∃ u : ℤ × ℤ, ‖z + (u.1 + u.2 * eisensteinOmega)‖ ≤ C) ∧
 (∀ u : ℤ × ℤ, (u.1 : ℂ) + u.2 * eisensteinOmega = 0 → u = (0, 0)) ∧
 ∃ FD:Set ℂ,MeasurableSet FD∧(∀ z:ℂ,∃! u:ℤ × ℤ,z+(u.1+u.2*eisensteinOmega)∈FD) ∧
  volume FD = ofReal (sqrt 3 / 2) := by
 obtain⟨hre,him,_,_,_,_⟩:=zG_omega_re_im;have hs3:0<sqrt 3:=by positivity
 have h13:(1:ℝ)<sqrt 3:=by
  rw[←Real.sqrt_one];exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 let rep:ℂ→ℝ × ℝ:=fun z=>(z.re+z.im/sqrt 3,2*z.im/sqrt 3)
 let eC:ℤ × ℤ→ℂ:=fun u=>(u.1:ℂ)+(u.2:ℂ)*eisensteinOmega
 have hru:∀ u:ℤ × ℤ,rep (eC u)=((u.1:ℝ),(u.2:ℝ)):=fun u=>by
  ext<;>simp[rep,eC,hre,him]<;>field_simp;ring
 have hra:∀ z w,rep (z+w)=((rep z).1+(rep w).1,(rep z).2+(rep w).2):=fun _ _=>by
  ext<;>simp[rep]<;>ring
 have hfl:∀ z,∀ u:ℤ × ℤ,(rep (z+eC u)).1∈Ico 0 1∧(rep (z+eC u)).2∈Ico 0 1 ↔
  u=(-Int.floor (rep z).1,-Int.floor (rep z).2):=fun z u=>by
  rw[hra,hru];simp only[mem_Ico,Prod.ext_iff];refine⟨fun ⟨h0,h1⟩=>⟨?_,?_⟩,fun ⟨e1,e2⟩ => ?_⟩
  · have:Int.floor (rep z).1=-u.1 :=
     Int.floor_eq_iff.mpr ⟨by push_cast;linarith[h0.1],by push_cast;linarith[h0.2]⟩;omega
  · have:Int.floor (rep z).2=-u.2 :=
     Int.floor_eq_iff.mpr ⟨by push_cast;linarith[h1.1],by push_cast;linarith[h1.2]⟩;omega
  · rw[e1,e2];push_cast
    exact⟨⟨by linarith[Int.floor_le (rep z).1],by linarith[Int.lt_floor_add_one (rep z).1]⟩,
     ⟨by linarith[Int.floor_le (rep z).2],by linarith[Int.lt_floor_add_one (rep z).2]⟩⟩
 refine⟨fun R => ?_,⟨2,by norm_num,fun z => ?_⟩,fun u h0 => ?_,?_⟩
 · let B:=Nat.ceil (3*max R 0)
   refine ((finite_Icc (-B:ℤ) B).prod (finite_Icc (-B:ℤ) B)).subset fun u (hu:‖eC u‖≤R) => ?_
   have hr:=(Complex.abs_re_le_norm (eC u)).trans (hu.trans (le_max_left R 0))
   have hi:=(Complex.abs_im_le_norm (eC u)).trans (hu.trans (le_max_left R 0))
   have e1:(rep (eC u)).1=u.1:=congr_arg Prod.fst (hru u)
   have e2:(rep (eC u)).2=u.2:=congr_arg Prod.snd (hru u);dsimp only[rep]at e1 e2
   have h2 : |(u.2:ℝ)|≤B:=by
    rw[←e2,abs_div,abs_mul,abs_of_pos two_pos,abs_of_pos hs3]
    exact (div_le_self (by positivity) h13.le).trans
     (le_trans (by linarith[le_max_right R 0]) (Nat.le_ceil _))
   have h1 : |(u.1:ℝ)|≤B:=by
    rw[←e1];refine ((abs_add_le _ _).trans ?_).trans (Nat.le_ceil _);rw[abs_div,abs_of_pos hs3]
    linarith[div_le_self (abs_nonneg (eC u).im) h13.le,le_max_right R 0]
   exact⟨abs_le.mp (by exact_mod_cast h1),abs_le.mp (by exact_mod_cast h2)⟩
 · refine⟨(-Int.floor (rep z).1,-Int.floor (rep z).2),?_⟩
   obtain⟨h0,h1⟩:=(hfl z _).mpr rfl;set w:=z+eC (-Int.floor (rep z).1,-Int.floor (rep z).2)
   have he:w=(rep w).1+(rep w).2*eisensteinOmega:=by
    apply Complex.ext<;>simp[rep,hre,him]<;>field_simp[hs3.ne'];ring
   have hno:‖eisensteinOmega‖=1:=by
    nlinarith[norm_nonneg eisensteinOmega,show ‖eisensteinOmega‖ ^ 2=1 by
     rw[Complex.sq_norm,Complex.normSq_apply,hre,him];
      nlinarith[Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]]
   rw[he];refine (norm_add_le _ _).trans ?_
   rw[norm_mul,hno,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg h0.1,Real.norm_of_nonneg h1.1];linarith[h0.2,h1.2]
 · have h:=hru u;dsimp only[eC]at h;rw[h0]at h
   have h1:(0:ℝ)=u.1:=by simpa[rep] using congr_arg Prod.fst h
   have h2:(0:ℝ)=u.2:=by simpa[rep] using congr_arg Prod.snd h
   exact Prod.ext (by exact_mod_cast h1.symm) (by exact_mod_cast h2.symm)
 · let v:Fin 2→Fin 2→ℝ:=![![1,0],![-1/2,sqrt 3/2]]
   have hli:LinearIndependent ℝ v:=Fintype.linearIndependent_iff.mpr fun c hc=>by
    have c0:=congr_fun hc 0;have c1:=congr_fun hc 1;simp[Fin.sum_univ_two,v]at c0 c1
    have h1:c 1=0:=by nlinarith[hs3]
    have h0:c 0=0:=by linarith
    intro i;fin_cases i<;>assumption
   let bas:=Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank (by simp)).ge
   let vc:ℂ→Fin 2→ℝ:=fun z => ![z.re,z.im]
   have hbr:∀ z,bas.repr (vc z) 0=(rep z).1∧bas.repr (vc z) 1=(rep z).2:=fun z=>by
    rw[show vc z=(rep z).1•bas 0+(rep z).2•bas 1 from funext fun i=>by
     fin_cases i<;>simp[vc,bas,v,rep]<;>field_simp;ring];simp
   have hmp:MeasurePreserving vc volume volume :=
    (show vc=MeasurableEquiv.finTwoArrow.symm∘Complex.measurableEquivRealProd from
     funext fun _=>funext fun i=>by fin_cases i<;>rfl) ▸
     (volume_preserving_finTwoArrow ℝ).symm.comp Complex.volume_preserving_equiv_real_prod
   refine⟨vc ⁻¹' ZSpan.fundamentalDomain bas,(continuous_pi fun i=>by
    fin_cases i<;>[exact Complex.continuous_re;exact Complex.continuous_im]).measurable
    (ZSpan.fundamentalDomain_measurableSet bas),
    fun z=>⟨(-Int.floor (rep z).1,-Int.floor (rep z).2),?_,fun u hu => ?_⟩,?_⟩
   · change vc _∈ZSpan.fundamentalDomain bas
     rw[ZSpan.mem_fundamentalDomain];intro i;obtain⟨a,b⟩:=(hfl z _).mpr rfl
     fin_cases i<;>[exact (hbr _).1.symm▸a;exact (hbr _).2.symm▸b]
   · change vc _∈ZSpan.fundamentalDomain bas at hu
     rw[ZSpan.mem_fundamentalDomain]at hu;exact (hfl z u).mp ⟨(hbr _).1▸hu 0,(hbr _).2▸hu 1⟩
   · rw[hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet bas).nullMeasurableSet,
      ZSpan.volume_fundamentalDomain bas,show Matrix.of bas=Matrix.of v by ext;simp[bas,v],
      Matrix.det_fin_two];simp[v,abs_of_pos (half_pos hs3)]
private theorem z3q {a b : ℕ} {eps : ℤ × ℤ × ℤ}
 (heps : 1 < cubicRealEmb a b eps) (FD3 : Set (ℝ × ℂ)) (_ : MeasurableSet FD3)
 (hv : (volume.prod volume) FD3 = ofReal (3 * sqrt 3 / 2 * ((a * b : ℕ) : ℝ))) :
 ∫⁻ p : ℂ × ℂ in {p | p.1.im ∈ Ico 1 (cubicRealEmb a b eps) ∧ (p.1.re, p.2) ∈ FD3},
  ofReal p.1.im⁻¹ ∂(volume.prod volume) =
   ofReal (inoueSurfaceVolume a b eps) := by
 set l:=cubicRealEmb a b eps;let sw:ℂ × ℂ ≃ᵐ ℝ × (ℝ × ℂ) :=
  {toFun:=fun p=>(p.1.im,(p.1.re,p.2)),invFun:=fun q=>(⟨q.2.1,q.1⟩,q.2.2),
   left_inv:=fun ⟨⟨_,_⟩,_⟩=>rfl,right_inv:=fun ⟨_,⟨_,_⟩⟩=>rfl,
   measurable_toFun:=(Complex.continuous_im.comp continuous_fst).measurable.prodMk
    ((Complex.continuous_re.comp continuous_fst).measurable.prodMk measurable_snd),
   measurable_invFun:=(Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).measurable.prodMk
    (measurable_snd.comp measurable_snd)}
 have hmp:MeasurePreserving sw (volume.prod volume) (volume.prod (volume.prod volume)) :=
  ⟨sw.measurable,((measurePreserving_prodAssoc volume volume volume).comp
   (((Measure.measurePreserving_swap).prod (.id volume)).comp
    (Complex.volume_preserving_equiv_real_prod.prod (.id volume)))).map_eq⟩
 have hli:=hmp.setLIntegral_comp_preimage_emb sw.measurableEmbedding
  (fun q:ℝ × (ℝ × ℂ)=>ofReal q.1⁻¹) (Ico 1 l ×ˢ FD3)
 change ∫⁻ p:ℂ × ℂ in {p | p.1.im∈Ico 1 l∧(p.1.re,p.2)∈FD3},
  ofReal p.1.im⁻¹ ∂(volume.prod volume)=_ at hli
 have hI:∫⁻ y in Ico (1:ℝ) l,ofReal y⁻¹ ∂volume=ofReal (Real.log l):=by
  rw[Measure.restrict_congr_set Ico_ae_eq_Ioc,←ofReal_integral_eq_lintegral_ofReal
   (ContinuousOn.intervalIntegrable (by
    rw[uIcc_of_le heps.le];exact continuousOn_inv₀.mono fun _ h =>
     ne_of_gt (by linarith[h.1]))).1 ((ae_restrict_mem measurableSet_Ioc).mono fun _ h =>
     inv_nonneg.mpr (by linarith[h.1])),←intervalIntegral.integral_of_le heps.le,
   integral_inv_of_pos zero_lt_one (zero_lt_one.trans heps),div_one]
 have hpr:∫⁻ q:ℝ × (ℝ × ℂ),ofReal q.1⁻¹
  ∂((volume.restrict (Ico 1 l)).prod ((volume.prod volume).restrict FD3)) =
  (∫⁻ y in Ico (1:ℝ) l,ofReal y⁻¹ ∂volume) *
   ∫⁻ _:ℝ × ℂ in FD3,(1:ENNReal) ∂(volume.prod volume):=by
  simpa only[mul_one] using lintegral_prod_mul
   (μ:=volume.restrict (Ico 1 l)) (ν:=(volume.prod volume).restrict FD3)
   (f:=fun y:ℝ=>ofReal y⁻¹) (g:=fun _:ℝ × ℂ=>(1:ENNReal))
   (by fun_prop) (by fun_prop)
 rw[hli,←Measure.prod_restrict,hpr,hI,lintegral_const,Measure.restrict_apply_univ,
  one_mul,hv,←ENNReal.ofReal_mul (Real.log_nonneg heps.le)]
 exact congr_arg ofReal (by simp only[inoueSurfaceVolume,l];ring)
private structure z3r (n : ℕ) where
 D : zG_HolQuot n
 w : EuclideanSpace ℂ (Fin n) → ℝ
 hw_pos : ∀ x ∈ D.U, 0 < w x
 hw_sm : ContDiffOn ℝ ⊤ w D.U
 hw_inv : ∀ g:D.G,∀ x∈D.U,w (D.act g x)*‖LinearMap.det (fderiv ℂ (D.act g) x).toLinearMap‖ ^ 2=w x
 FD : Set (EuclideanSpace ℂ (Fin n))
 hFD_m : MeasurableSet FD
 hFD_sub : FD ⊆ D.U
 hFD_uniq : ∀ x ∈ D.U, ∃! g : D.G, D.act g x ∈ FD
 vol : ℝ
 hvol_pos : 0 < vol
 hvol : ∫⁻ x in FD, ofReal (w x) ∂volume = ofReal vol
 deg : ℕ → ℕ
 hdeg_pos : ∀ k, 1 ≤ k → 1 ≤ deg k
 F : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
 Finv : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
 hF_mem : ∀ k, 1 ≤ k → ∀ x ∈ D.U, F k x ∈ D.U
 hFinv_mem : ∀ k, 1 ≤ k → ∀ x ∈ D.U, Finv k x ∈ D.U
 hleft : ∀ k, 1 ≤ k → ∀ x ∈ D.U, Finv k (F k x) = x
 hright : ∀ k, 1 ≤ k → ∀ x ∈ D.U, F k (Finv k x) = x
 hF_hol : ∀ k, 1 ≤ k → ContDiff ℂ ⊤ (F k)
 hFinv_hol : ∀ k, 1 ≤ k → ContDiff ℂ ⊤ (Finv k)
 hF_one : ∀ x ∈ D.U, F 1 x = x
 hF_mul : ∀ j k, 1 ≤ j → 1 ≤ k → ∀ x ∈ D.U, F (j * k) x = F j (F k x)
 hF_w : ∀ k,1≤k→∀ x∈D.U,w (F k x)*‖LinearMap.det (fderiv ℂ (F k) x).toLinearMap‖ ^ 2=(deg k:ℝ)*w x
 hF_cov : ∀ k,1≤k→∃ (ρ : D.G→D.G) (s:Fin (deg k)→D.G),(let _:=D.grp; ρ 1=1) ∧
  (let _ := D.grp; ∀ g h, ρ (g * h) = ρ g * ρ h) ∧
  (∀ g x, x ∈ D.U → F k (D.act g x) = D.act (ρ g) (F k x)) ∧
  (let _ := D.grp; ∀ h, ∃ i g, h = ρ g * s i) ∧
  (let _ := D.grp; ∀ i j g, s i = ρ g * s j → i = j)
private noncomputable def z3s (m n : ℕ) :
 EuclideanSpace ℂ (Fin (m + n)) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
 LinearMap.toContinuousLinearMap
  {toFun:=fun x=>toLp 2 fun i=>x.ofLp (Fin.castAdd n i)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl}
private noncomputable def z3t (m n : ℕ) :
 EuclideanSpace ℂ (Fin (m + n)) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
 LinearMap.toContinuousLinearMap
  {toFun:=fun x=>toLp 2 fun j=>x.ofLp (Fin.natAdd m j)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl}
private noncomputable def z3u (m n : ℕ) :
 EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin (m + n)) :=
 LinearMap.toContinuousLinearMap
  {toFun:=fun p=>toLp 2
    (Fin.addCases (motive:=fun _=>ℂ) (fun i=>p.1.ofLp i) (fun j=>p.2.ofLp j))
   map_add':=fun p q=>z30 (fun k =>
    Fin.addCases (fun i=>by simp) (fun j=>by simp) k)
   map_smul':=fun r p=>z30 (fun k =>
    Fin.addCases (fun i=>by simp) (fun j=>by simp) k)}
private theorem z3v (m n : ℕ) :
 (∀ p, z3s m n (z3u m n p) = p.1) ∧ (∀ p, z3t m n (z3u m n p) = p.2) ∧
 (∀ x, z3u m n (z3s m n x, z3t m n x) = x) ∧
 MeasurePreserving (z3u m n) (volume.prod volume) volume ∧
 ∀ (A : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m))
  (B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) (x : EuclideanSpace ℂ (Fin (m + n))),
  DifferentiableAt ℂ A (z3s m n x) → DifferentiableAt ℂ B (z3t m n x) →
  LinearMap.det (fderiv ℂ (fun y => z3u m n (A (z3s m n y), B (z3t m n y)))
   x).toLinearMap = LinearMap.det (fderiv ℂ A (z3s m n x)).toLinearMap *
    LinearMap.det (fderiv ℂ B (z3t m n x)).toLinearMap := by
 have hL:∀ p,z3s m n (z3u m n p)=p.1:=fun _ =>
  z30 (fun i=>Fin.addCases_left (motive:=fun _=>ℂ) i)
 have hR:∀ p,z3t m n (z3u m n p)=p.2:=fun _ =>
  z30 (fun j=>Fin.addCases_right (motive:=fun _=>ℂ) j)
 have hJ:∀ x,z3u m n (z3s m n x,z3t m n x)=x:=fun _ =>
  z30 ((Fin.addCases (fun i=>Fin.addCases_left (motive:=fun _=>ℂ) i)
   fun j=>Fin.addCases_right (motive:=fun _=>ℂ) j))
 let lie:WithLp 2 (EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℝ]
  EuclideanSpace ℂ (Fin (m+n)) :=
  {toFun:=fun p=>z3u m n p.ofLp,map_add':=fun p q=>(z3u m n).map_add p.ofLp q.ofLp,
   map_smul':=fun r p=>(z3u m n).map_smul (r:ℂ) p.ofLp,
   invFun:=fun x=>toLp 2 (z3s m n x,z3t m n x),
   left_inv:=fun p=>(equiv 2 _).injective (Prod.ext (hL p.ofLp) (hR p.ofLp)),
   right_inv:=hJ,norm_map':=fun p=>by
    rw[←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2]
    simp only[EuclideanSpace.norm_sq_eq,Fin.sum_univ_add]
    congr 1<;>exact Finset.sum_congr rfl fun _ _=>by simp[z3u]}
 refine⟨hL,hR,hJ,lie.measurePreserving.comp (WithLp.volume_preserving_toLp _ _),
  fun A B x hA hB => ?_⟩
 let LA:=fderiv ℂ A (z3s m n x);let LB:=fderiv ℂ B (z3t m n x)
 rw[show fderiv ℂ (fun y=>z3u m n (A (z3s m n y),B (z3t m n y))) x =
  (z3u m n).comp ((LA.comp (z3s m n)).prod (LB.comp (z3t m n))) from
  ((z3u m n).hasFDerivAt.comp x ((hA.hasFDerivAt.comp x (z3s m n).hasFDerivAt).prodMk
   (hB.hasFDerivAt.comp x (z3t m n).hasFDerivAt))).fderiv]
 let bM:=(EuclideanSpace.basisFun (Fin m) ℂ).toBasis
 let bN:=(EuclideanSpace.basisFun (Fin n) ℂ).toBasis
 let bMN:=(EuclideanSpace.basisFun (Fin (m+n)) ℂ).toBasis.reindex finSumFinEquiv.symm
 rw[←LinearMap.det_toMatrix bMN,←LinearMap.det_toMatrix bM,←LinearMap.det_toMatrix bN,
  show LinearMap.toMatrix bMN bMN _=Matrix.fromBlocks (LinearMap.toMatrix bM bM LA.toLinearMap)
   0 0 (LinearMap.toMatrix bN bN LB.toLinearMap) from ?_,Matrix.det_fromBlocks_zero₂₁]
 have hn:∀ (i:Fin m) (j:Fin n),Fin.castAdd n i≠Fin.natAdd m j :=
  fun i j h=>by have:=congr_arg Fin.val h;dsimp at this;omega
 have s1:∀ i,z3s m n (EuclideanSpace.single (Fin.castAdd n i) 1)=EuclideanSpace.single i 1 :=
  fun i=>z30 (fun k=>by
   change (EuclideanSpace.single _ (1:ℂ)).ofLp _=_;simp[PiLp.single_apply,Fin.castAdd_inj])
 have s2:∀ j,z3s m n (EuclideanSpace.single (Fin.natAdd m j) 1)=0 :=
  fun j=>z30 (fun k=>by
   change (EuclideanSpace.single _ (1:ℂ)).ofLp _=0;simp[(hn k j).symm])
 have s3:∀ i,z3t m n (EuclideanSpace.single (Fin.castAdd n i) 1)=0 :=
  fun i=>z30 (fun k=>by
   change (EuclideanSpace.single _ (1:ℂ)).ofLp _=0;simp[hn i k])
 have s4:∀ j,z3t m n (EuclideanSpace.single (Fin.natAdd m j) 1)=EuclideanSpace.single j 1 :=
  fun j=>z30 (fun k=>by
   change (EuclideanSpace.single _ (1:ℂ)).ofLp _=_;simp[PiLp.single_apply,Fin.natAdd_inj])
 ext (i₁ | j₁) (i₂ | j₂) <;>
  simp[bMN,bM,bN,LinearMap.toMatrix_apply,Matrix.fromBlocks,EuclideanSpace.basisFun_apply,
   finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,s1,s2,s3,s4,map_zero] <;>
  simp[z3u]
private noncomputable def z3r.prod {m n : ℕ} (P : z3r m) (Q : z3r n) :
 z3r (m + n) :=
 let _:Group P.D.G:=P.D.grp;let _:Group Q.D.G:=Q.D.grp;let _:Countable P.D.G:=P.D.hCnt
 let _:Countable Q.D.G:=Q.D.hCnt;let sL:=z3s m n;let sR:=z3t m n;let jE:=z3u m n;have hP:=z3v m n
 let U:Set (EuclideanSpace ℂ (Fin (m+n))):={x | sL x∈P.D.U∧sR x∈Q.D.U}
 let act:P.D.G × Q.D.G→EuclideanSpace ℂ (Fin (m+n))→EuclideanSpace ℂ (Fin (m+n)) :=
  fun g x=>jE (P.D.act g.1 (sL x),Q.D.act g.2 (sR x))
 let D:zG_HolQuot (m+n) :=
  {U:=U
   hU:=(P.D.hU.preimage sL.continuous).inter (Q.D.hU.preimage sR.continuous)
   hConn:=by
    have q0:U=jE '' (P.D.U ×ˢ Q.D.U):=by
     ext x;constructor
     · intro hx;exact⟨(sL x,sR x),hx,hP.2.2.1 x⟩
     · rintro⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
       exact⟨(hP.1 (a,b)).symm▸ha,(hP.2.1 (a,b)).symm▸hb⟩
    rw[q0];exact (P.D.hConn.prod Q.D.hConn).image jE jE.continuous.continuousOn
   G:=P.D.G × Q.D.G
   grp:=inferInstance
   hCnt:=inferInstance
   act:=act
   act_mem:=fun g x hx =>
    ⟨(hP.1 _).symm▸P.D.act_mem g.1 _ hx.1,(hP.2.1 _).symm▸Q.D.act_mem g.2 _ hx.2⟩
   act_one:=fun x hx=>by
    simp only[act,Prod.fst_one,Prod.snd_one,P.D.act_one _ hx.1,Q.D.act_one _ hx.2];exact hP.2.2.1 x
   act_mul:=fun g h x hx=>by
    simp only[act,sL,sR,jE,hP.1,hP.2.1,Prod.fst_mul,Prod.snd_mul,
     P.D.act_mul g.1 h.1 _ hx.1,Q.D.act_mul g.2 h.2 _ hx.2]
   act_hol:=fun g=>jE.contDiff.contDiffOn.comp
    (((P.D.act_hol g.1).comp sL.contDiff.contDiffOn fun _ h=>h.1).prodMk
     ((Q.D.act_hol g.2).comp sR.contDiff.contDiffOn fun _ h=>h.2)) (mapsTo_univ _ _)
   act_free:=fun g x hx hgx=>Prod.ext
    (P.D.act_free g.1 _ hx.1 (by
     have h:=congr_arg sL hgx;simpa[act,sL,jE,hP.1] using h))
    (Q.D.act_free g.2 _ hx.2 (by
     have h:=congr_arg sR hgx;simpa[act,sR,jE,hP.2.1] using h))
   act_fin:=fun K hKc hKU =>
    ((P.D.act_fin (sL '' K) (hKc.image sL.continuous)
     (by rintro _ ⟨x,hx,rfl⟩;exact (hKU hx).1)).prod
     (Q.D.act_fin (sR '' K) (hKc.image sR.continuous)
      (by rintro _ ⟨x,hx,rfl⟩;exact (hKU hx).2))).subset
     fun g ⟨x,hxK,hgxK⟩ =>
      ⟨⟨sL x,mem_image_of_mem sL hxK,
       by simpa[act,sL,jE,hP.1] using mem_image_of_mem sL hgxK⟩,
       ⟨sR x,mem_image_of_mem sR hxK,
        by simpa[act,sR,jE,hP.2.1] using mem_image_of_mem sR hgxK⟩⟩
   act_cocompact:=by
    obtain⟨K₁,hK₁c,hK₁U,hK₁⟩:=P.D.act_cocompact;obtain⟨K₂,hK₂c,hK₂U,hK₂⟩:=Q.D.act_cocompact
    refine⟨jE '' (K₁ ×ˢ K₂),(hK₁c.prod hK₂c).image jE.continuous,?_,fun x hx => ?_⟩
    · rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact⟨(hP.1 (a,b)).symm▸hK₁U ha,(hP.2.1 (a,b)).symm▸hK₂U hb⟩
    · obtain⟨g₁,hg₁⟩:=hK₁ (sL x) hx.1;obtain⟨g₂,hg₂⟩:=hK₂ (sR x) hx.2
      exact⟨(g₁,g₂),(P.D.act g₁ (sL x),Q.D.act g₂ (sR x)),⟨hg₁,hg₂⟩,rfl⟩}
 let sLR:EuclideanSpace ℂ (Fin (m+n)) →L[ℝ] EuclideanSpace ℂ (Fin m):=sL.restrictScalars ℝ
 let sRR:EuclideanSpace ℂ (Fin (m+n)) →L[ℝ] EuclideanSpace ℂ (Fin n):=sR.restrictScalars ℝ
 {D:=D
  w:=fun x=>P.w (sL x)*Q.w (sR x),
  hw_pos:=fun x hx=>mul_pos (P.hw_pos _ hx.1) (Q.hw_pos _ hx.2),
  hw_sm:=(P.hw_sm.comp sLR.contDiff.contDiffOn fun _ h=>h.1).mul
   (Q.hw_sm.comp sRR.contDiff.contDiffOn fun _ h=>h.2)
  hw_inv:=fun g x hx=>by
   have hd:=hP.2.2.2.2 (P.D.act g.1) (Q.D.act g.2) x
    (((P.D.act_hol g.1).contDiffAt (P.D.hU.mem_nhds hx.1)).differentiableAt (by simp))
    (((Q.D.act_hol g.2).contDiffAt (Q.D.hU.mem_nhds hx.2)).differentiableAt (by simp))
   simp only[D,act,sL,sR,jE,hP.1,hP.2.1,hd,norm_mul,mul_pow]
   linear_combination Q.w (Q.D.act g.2 (sR x)) *
    ‖LinearMap.det (fderiv ℂ (Q.D.act g.2) (sR x)).toLinearMap‖ ^ 2*P.hw_inv g.1 _ hx.1 +
    P.w (sL x)*Q.hw_inv g.2 _ hx.2
  FD:={x | sL x∈P.FD∧sR x∈Q.FD}
  hFD_m:=(P.hFD_m.preimage sL.continuous.measurable).inter
   (Q.hFD_m.preimage sR.continuous.measurable)
  hFD_sub:=fun x hx=>⟨P.hFD_sub hx.1,Q.hFD_sub hx.2⟩
  hFD_uniq:=fun x hx=>by
   obtain⟨g₁,hg₁,hu₁⟩:=P.hFD_uniq (sL x) hx.1;obtain⟨g₂,hg₂,hu₂⟩:=Q.hFD_uniq (sR x) hx.2
   exact⟨(g₁,g₂),
    ⟨by simpa[D,act,sL,jE,hP.1] using hg₁,by simpa[D,act,sR,jE,hP.2.1] using hg₂⟩,
    fun g hg=>Prod.ext (hu₁ g.1 (by simpa[D,act,sL,jE,hP.1] using hg.1))
     (hu₂ g.2 (by simpa[D,act,sR,jE,hP.2.1] using hg.2))⟩
  vol:=P.vol*Q.vol
  hvol_pos:=mul_pos P.hvol_pos Q.hvol_pos
  hvol:=by
   let je:EuclideanSpace ℂ (Fin m) × EuclideanSpace ℂ (Fin n) ≃ᵐ
    EuclideanSpace ℂ (Fin (m+n)) :=
    {toFun:=jE
     invFun:=fun x=>(sL x,sR x)
     left_inv:=fun p=>Prod.ext (hP.1 p) (hP.2.1 p)
     right_inv:=hP.2.2.1
     measurable_toFun:=jE.continuous.measurable
     measurable_invFun:=sL.continuous.measurable.prodMk sR.continuous.measurable}
   have q1:(jE:_→_) ⁻¹' {x | sL x∈P.FD∧sR x∈Q.FD}=P.FD ×ˢ Q.FD:=by
    ext p;simp[sL,sR,jE,hP.1,hP.2.1]
   have hli:=hP.2.2.2.1.setLIntegral_comp_preimage_emb je.measurableEmbedding
    (fun x=>ofReal (P.w (sL x)*Q.w (sR x))) {x | sL x∈P.FD∧sR x∈Q.FD}
   change ∫⁻ p in (jE:_→_) ⁻¹' _,_ ∂_=_ at hli;rw[←hli,q1]
   have hfn:∀ p∈P.FD ×ˢ Q.FD,ofReal (P.w (sL (jE p))*Q.w (sR (jE p))) =
     ofReal (P.w p.1)*ofReal (Q.w p.2):=fun p hp=>by
    simp only[sL,sR,jE,hP.1,hP.2.1];exact ENNReal.ofReal_mul (P.hw_pos p.1 (P.hFD_sub hp.1)).le
   have ha1:AEMeasurable (fun x=>ofReal (P.w x)) (volume.restrict P.FD) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn P.hw_sm.continuousOn).mono
     P.hFD_sub).aemeasurable P.hFD_m
   have ha2:AEMeasurable (fun y=>ofReal (Q.w y)) (volume.restrict Q.FD) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn Q.hw_sm.continuousOn).mono
     Q.hFD_sub).aemeasurable Q.hFD_m
   rw[setLIntegral_congr_fun (P.hFD_m.prod Q.hFD_m) hfn,←Measure.prod_restrict,
    lintegral_prod_mul ha1 ha2,P.hvol,Q.hvol,←ENNReal.ofReal_mul P.hvol_pos.le]
  deg:=fun k=>P.deg k*Q.deg k
  hdeg_pos:=fun k hk=>Nat.mul_pos (P.hdeg_pos k hk) (Q.hdeg_pos k hk)
  F:=fun k x=>jE (P.F k (sL x),Q.F k (sR x))
  Finv:=fun k x=>jE (P.Finv k (sL x),Q.Finv k (sR x))
  hF_mem:=fun k hk x hx =>
   ⟨(hP.1 _).symm▸P.hF_mem k hk _ hx.1,(hP.2.1 _).symm▸Q.hF_mem k hk _ hx.2⟩
  hFinv_mem:=fun k hk x hx =>
   ⟨(hP.1 _).symm▸P.hFinv_mem k hk _ hx.1,(hP.2.1 _).symm▸Q.hFinv_mem k hk _ hx.2⟩
  hleft:=fun k hk x hx=>by
   simp only[sL,sR,jE,hP.1,hP.2.1,P.hleft k hk _ hx.1,Q.hleft k hk _ hx.2];exact hP.2.2.1 x
  hright:=fun k hk x hx=>by
   simp only[sL,sR,jE,hP.1,hP.2.1,P.hright k hk _ hx.1,Q.hright k hk _ hx.2];exact hP.2.2.1 x
  hF_hol:=fun k hk=>jE.contDiff.comp
   (((P.hF_hol k hk).comp sL.contDiff).prodMk ((Q.hF_hol k hk).comp sR.contDiff))
  hFinv_hol:=fun k hk=>jE.contDiff.comp
   (((P.hFinv_hol k hk).comp sL.contDiff).prodMk ((Q.hFinv_hol k hk).comp sR.contDiff))
  hF_one:=fun x hx=>by
   simp only[P.hF_one _ hx.1,Q.hF_one _ hx.2];exact hP.2.2.1 x
  hF_mul:=fun j k hj hk x hx=>by
   simp only[sL,sR,jE,hP.1,hP.2.1,P.hF_mul j k hj hk _ hx.1,Q.hF_mul j k hj hk _ hx.2]
  hF_w:=fun k hk x hx=>by
   have hd:=hP.2.2.2.2 (P.F k) (Q.F k) x
    ((P.hF_hol k hk).differentiable (by simp) _)
    ((Q.hF_hol k hk).differentiable (by simp) _)
   simp only[sL,sR,jE,hP.1,hP.2.1,hd,norm_mul,mul_pow,Nat.cast_mul]
   linear_combination Q.w (Q.F k (sR x)) *
    ‖LinearMap.det (fderiv ℂ (Q.F k) (sR x)).toLinearMap‖ ^ 2*P.hF_w k hk _ hx.1 +
    (P.deg k:ℝ)*P.w (sL x)*Q.hF_w k hk _ hx.2
  hF_cov:=fun k hk=>by
   obtain⟨ρ₁,s₁,h1₁,hm₁,he₁,hc₁,hd₁⟩:=P.hF_cov k hk;obtain⟨ρ₂,s₂,h1₂,hm₂,he₂,hc₂,hd₂⟩:=Q.hF_cov k hk
   refine⟨fun g=>(ρ₁ g.1,ρ₂ g.2),
    fun i=>(s₁ (finProdFinEquiv.symm i).1,s₂ (finProdFinEquiv.symm i).2),
    Prod.ext h1₁ h1₂,fun g h=>Prod.ext (hm₁ g.1 h.1) (hm₂ g.2 h.2),
    fun g x hx=>by
     simp only[D,act,sL,sR,jE,hP.1,hP.2.1,he₁ g.1 _ hx.1,he₂ g.2 _ hx.2],
    fun h => ?_,fun i j g hij => ?_⟩
   · obtain⟨i₁,g₁,hg₁⟩:=hc₁ h.1;obtain⟨i₂,g₂,hg₂⟩:=hc₂ h.2
     refine⟨finProdFinEquiv (i₁,i₂),(g₁,g₂),?_⟩
     simp only[Equiv.symm_apply_apply];exact Prod.ext hg₁ hg₂
   · apply finProdFinEquiv.symm.injective
     exact Prod.ext (hd₁ _ _ g.1 (congr_arg Prod.fst hij))
      (hd₂ _ _ g.2 (congr_arg Prod.snd hij))}
private theorem z3r.prodEquiv {m n : ℕ} (P : z3r m) (Q : z3r n) :
 Nonempty ((P.prod Q).D.Carrier ≃ P.D.Carrier × Q.D.Carrier) := by
 let _:Group P.D.G:=P.D.grp;let _:Group Q.D.G:=Q.D.grp;have hP:=z3v m n
 let toF:(P.prod Q).D.Carrier→P.D.Carrier × Q.D.Carrier :=
  Quot.lift (fun a=>(P.D.proj ⟨z3s m n a.1,a.2.1⟩,Q.D.proj ⟨z3t m n a.1,a.2.2⟩))
   (fun a b ⟨g,hg⟩=>Prod.ext
    ((P.D.proj_eq_iff _ _).mpr ⟨g.1,by
     have:=congr_arg (z3s m n) hg;simpa[z3r.prod,hP.1] using this⟩)
    ((Q.D.proj_eq_iff _ _).mpr ⟨g.2,by
     have:=congr_arg (z3t m n) hg;simpa[z3r.prod,hP.2.1] using this⟩))
 refine⟨Equiv.ofBijective toF ⟨fun p q h => ?_,fun ⟨p,q⟩ => ?_⟩⟩
 · obtain⟨a,rfl⟩:=Quot.exists_rep p;obtain⟨b,rfl⟩:=Quot.exists_rep q
   obtain⟨g₁,hg₁⟩:=(P.D.proj_eq_iff _ _).mp (congr_arg Prod.fst h)
   obtain⟨g₂,hg₂⟩:=(Q.D.proj_eq_iff _ _).mp (congr_arg Prod.snd h)
   exact ((P.prod Q).D.proj_eq_iff a b).mpr ⟨(g₁,g₂),by
    change b.1=z3u m n (P.D.act g₁ (z3s m n a.1),Q.D.act g₂ (z3t m n a.1))
    rw[←hg₁,←hg₂];exact (hP.2.2.1 b.1).symm⟩
 · obtain⟨a,rfl⟩:=Quot.exists_rep p;obtain⟨b,rfl⟩:=Quot.exists_rep q
   refine⟨(P.prod Q).D.proj ⟨z3u m n (a.1,b.1),
    (hP.1 (a.1,b.1)).symm▸a.2,(hP.2.1 (a.1,b.1)).symm▸b.2⟩,?_⟩
   exact Prod.ext (congr_arg P.D.proj (Subtype.ext (hP.1 (a.1,b.1))))
    (congr_arg Q.D.proj (Subtype.ext (hP.2.1 (a.1,b.1))))
private theorem z3r.build {n : ℕ} (P : z3r n) :
 let _ : TopologicalSpace P.D.Carrier := P.D.instTop
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) P.D.Carrier:=P.D.chartedSpace
 let hMeas:MeasurableSpace P.D.Carrier:=borel P.D.Carrier
 ∃ (Ω : RealVolumeForm n P.D.Carrier) (μ : @Measure P.D.Carrier hMeas)
  (φ : ℕ→P.D.Carrier→P.D.Carrier),
  IsSmoothNowhereVanishingForm n Ω ∧
  μ univ=ofReal P.vol ∧
  0 < μ univ∧μ univ<⊤ ∧
  φ 1=id ∧
  (∀ j k,1≤j→1≤k → φ (j*k)=φ j ∘ φ k) ∧
  ∀ k,1≤k→IsHolomorphicCoveringOfDegree n (φ k) (P.deg k) ∧
   PullsBackVolumeFormBy n Ω (φ k) (P.deg k:ℝ) ∧
   (∀ U:Set P.D.Carrier,IsOpen U→InjOn (φ k) U → μ (φ k '' U)=(P.deg k:ENNReal) * μ U) ∧
   Measure.map (φ k) μ=μ:=by
 let _:Group P.D.G:=P.D.grp;let _:TopologicalSpace P.D.Carrier:=P.D.instTop
 let _:ChartedSpace (EuclideanSpace ℂ (Fin n)) P.D.Carrier:=P.D.chartedSpace
 let _:MeasurableSpace P.D.Carrier:=borel P.D.Carrier;have _:BorelSpace P.D.Carrier:=⟨rfl⟩
 have _:T2Space P.D.Carrier:=P.D.t2;have _:SecondCountableTopology P.D.Carrier:=P.D.secondCountable
 have _:CompactSpace P.D.Carrier:=P.D.compact;have _:ConnectedSpace P.D.Carrier:=P.D.connected
 have _:IsManifold (complexModel n) ⊤ P.D.Carrier:=P.D.isManifold
 obtain⟨Ω,μ,hΩ,hμu,hpull⟩:=P.D.volumeForm_and_measure P.w P.hw_pos P.hw_sm P.hw_inv
  P.FD P.hFD_m P.hFD_sub P.hFD_uniq
 have hvu : μ univ=ofReal P.vol:=hμu.trans P.hvol
 have q0:0 < μ univ:=hvu▸ENNReal.ofReal_pos.mpr P.hvol_pos
 have q1 : μ univ<⊤:=hvu▸ENNReal.ofReal_lt_top;have hφ_ex:∀ k (hk:1≤k),∃ f:P.D.Carrier→P.D.Carrier,
  (∀ a:P.D.U,f (P.D.proj a)=P.D.proj ⟨P.F k a.1,P.hF_mem k hk a.1 a.2⟩) ∧
  IsHolomorphicCoveringOfDegree n f (P.deg k):=fun k hk=>by
  obtain⟨ρ,s,h1,hm,he,hc,hd⟩:=P.hF_cov k hk
  exact P.D.descendCover (P.F k) (P.Finv k) (P.hF_mem k hk) (P.hFinv_mem k hk)
   (P.hleft k hk) (P.hright k hk) (P.hF_hol k hk).contDiffOn (P.hFinv_hol k hk).contDiffOn
   ρ h1 hm he (P.hdeg_pos k hk) s hc hd
 let _:Nonempty (P.D.Carrier→P.D.Carrier):=⟨id⟩;let φ : ℕ→P.D.Carrier→P.D.Carrier:=fun k =>
  if hk:1≤k then Classical.epsilon fun f:P.D.Carrier→P.D.Carrier =>
   (∀ a:P.D.U,f (P.D.proj a)=P.D.proj ⟨P.F k a.1,P.hF_mem k hk a.1 a.2⟩) ∧
   IsHolomorphicCoveringOfDegree n f (P.deg k)
  else id
 have hφs:∀ k (hk:1≤k),(∀ a:P.D.U,φ k (P.D.proj a)=P.D.proj ⟨P.F k a.1,P.hF_mem k hk a.1 a.2⟩) ∧
  IsHolomorphicCoveringOfDegree n (φ k) (P.deg k):=fun k hk=>by
  have h:=Classical.epsilon_spec (hφ_ex k hk);dsimp only[φ];rwa[dif_pos hk]
 refine⟨Ω,μ,φ,hΩ,hvu,q0,q1,?_,?_,fun k hk => ?_⟩
 · ext q;obtain⟨a,rfl⟩:=Quot.exists_rep q
   change φ 1 (P.D.proj a)=P.D.proj a
   rw[(hφs 1 le_rfl).1 a];exact congr_arg P.D.proj (Subtype.ext (P.hF_one a.1 a.2))
 · intro j k hj hk;ext q;obtain⟨a,rfl⟩:=Quot.exists_rep q
   change φ (j*k) (P.D.proj a)=φ j (φ k (P.D.proj a))
   rw[(hφs (j*k) (Nat.mul_pos hj hk)).1 a,(hφs k hk).1 a,(hφs j hj).1]
   exact congr_arg P.D.proj (Subtype.ext (P.hF_mul j k hj hk a.1 a.2))
 · obtain⟨hmk,hcov⟩:=hφs k hk
   obtain⟨hpb,hsc⟩:=hpull (P.F k) (φ k) (P.deg k) (P.hdeg_pos k hk)
    (P.hF_mem k hk) (P.hF_hol k hk).contDiffOn hmk hcov (P.hF_w k hk)
   exact⟨hcov,hpb,hsc,(zG_covering_measure_rigidity μ (φ k) (P.deg k) (P.deg k:ℝ)
    (P.hdeg_pos k hk) q0 q1 (Nat.cast_nonneg _) hcov.2.1 hcov.2.2
    (fun U hUo hUi=>by simpa[ENNReal.ofReal_natCast] using hsc U hUo hUi)).2⟩
private theorem zG_inoueWV {a b : ℕ} {eps : ℤ × ℤ × ℤ} (hab : 0 < a * b)
 (hN : cubicNorm a b eps = 1) (heps : 1 < cubicRealEmb a b eps) (u : ℕ → ℤ × ℤ × ℤ)
 (deg : ℕ → ℕ) (hu1 : u 1 = (1, 0, 0))
 (humul : ∀ j k, 1 ≤ j → 1 ≤ k → u (j * k) = cubicMul a b (u j) (u k))
 (hdeg : ∀ k, 1 ≤ k → 1 ≤ deg k ∧ 0 < cubicRealEmb a b (u k) ∧
 cubicNorm a b (u k) = (deg k : ℤ)) :
 ∃ P : z3r 2, P.vol = inoueSurfaceVolume a b eps ∧ P.deg = deg ∧
  Nonempty (P.D.Carrier ≃ InoueSurface a b eps) := by
 let lam:=cubicRealEmb a b eps;have q0:0<lam:=zero_lt_one.trans heps
 let cpe:=cubicComplexEmb a b eps
 have hnc:∀ v,cubicNorm a b v≠0→cubicComplexEmb a b v≠0:=fun v hv h0=>hv (by
  exact_mod_cast (by rw[zG_cubicNorm_eq_emb,h0,norm_zero];ring:(cubicNorm a b v:ℝ)=0))
 have hne:∀ m:ℤ,‖((lam^m:ℝ) : ℂ)*cpe^m‖ ^ 2=lam^m:=fun m=>by
  have h1:=zG_cubicNorm_eq_emb a b eps;rw[hN,Int.cast_one]at h1;have h3:lam^m*(‖cpe‖ ^ m)^2=1:=by
   have:(lam*‖cpe‖ ^ 2)^m=1:=by rw[←h1,one_zpow]
   rwa[mul_zpow,←zpow_natCast ‖cpe‖ 2,←zpow_mul,
    show ((2:ℕ) : ℤ)*m=m*(2:ℕ) by ring,zpow_mul,zpow_natCast]at this
  rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg (zpow_pos q0 m).le,norm_zpow,mul_pow,
   sq (lam^m),mul_assoc,h3,mul_one]
 let G:=zG_InoueGrp a b eps;let _:Group G:=(zG_inoueGrpInst hN q0).inst
 obtain⟨hrz,hcz,hza,_⟩:=zG_cubicZPow_spec hN q0
 obtain⟨_,_,_,FD3,h3m,h3u,h3v⟩:=zG_inoue_lattice_discrete_cocompact hab
 obtain⟨D0,hDU,hDG,hDa⟩:=zG_inoue_holQuot hab hN heps
 let toG:D0.G→G:=cast hDG;let frG:G→D0.G:=cast hDG.symm
 have htf:∀ g,toG (frG g)=g:=fun _=>by simp[toG,frG]
 have hft:∀ g,frG (toG g)=g:=fun _=>by simp[toG,frG]
 let aD:G→Fin 2→ℂ:=fun g => ![((lam^g.m:ℝ) : ℂ),cpe^g.m]
 let aC:G→Fin 2→ℂ:=fun g => ![(cubicRealEmb a b g.u:ℂ),cubicComplexEmb a b g.u]
 have hae:∀ g,D0.act g=zG_diagAffine (aD (toG g)) (aC (toG g)):=fun g=>funext fun x=>by
  conv_lhs=>rw[←hft g,hDa]
  exact z30 (fun i=>by
   fin_cases i<;>simp[zG_diagAffine,aD,aC,lam,cpe])
 let FD:Set (EuclideanSpace ℂ (Fin 2)) :=
  {x | (x.ofLp 0).im∈Ico 1 lam∧((x.ofLp 0).re,x.ofLp 1)∈FD3}
 have c0:=PiLp.continuous_apply 2 (fun _:Fin 2=>ℂ) 0
 have c1:=PiLp.continuous_apply 2 (fun _:Fin 2=>ℂ) 1
 have q1:∀ x∈D0.U,∃! g,D0.act g x∈FD:=fun x hx=>by
  rw[hDU]at hx;change 0<(x.ofLp 0).im at hx;have hl:=Real.log_pos heps
  set q:=Real.log (x.ofLp 0).im/Real.log lam;let m0:ℤ:=-Int.floor q
  have hmi:∀ m:ℤ,lam^m*(x.ofLp 0).im∈Ico 1 lam↔m=m0:=fun m=>by
   have hp:=mul_pos (zpow_pos q0 m) hx
   have hlg:Real.log (lam^m*(x.ofLp 0).im)=m*Real.log lam+Real.log (x.ofLp 0).im:=by
    rw[Real.log_mul (zpow_pos q0 m).ne' hx.ne',Real.log_zpow]
   have f1:(Int.floor q:ℝ)*Real.log lam≤Real.log (x.ofLp 0).im:=(le_div_iff₀ hl).mp (Int.floor_le q)
   have f2:Real.log (x.ofLp 0).im<((Int.floor q:ℝ)+1)*Real.log lam :=
    (div_lt_iff₀ hl).mp (Int.lt_floor_add_one q)
   refine⟨fun ⟨ha,hb⟩ => ?_,fun e=>⟨?_,?_⟩⟩
   · have:Int.floor q=-m:=Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hl).mpr (by push_cast;linarith[Real.log_nonneg ha]),
       (div_lt_iff₀ hl).mpr (by push_cast;linarith[Real.log_lt_log hp hb])⟩;omega
   · rw[←Real.log_le_log_iff zero_lt_one hp,Real.log_one,hlg,e]
     simp only[m0,Int.cast_neg];linarith
   · rw[←Real.log_lt_log_iff hp q0,hlg,e];simp only[m0,Int.cast_neg];linarith
  obtain⟨u0,hu0,huu⟩:=h3u (lam^m0*(x.ofLp 0).re) (cpe^m0*x.ofLp 1)
  have hmm:∀ g:G,D0.act (frG g) x∈FD↔g=⟨m0,u0⟩:=fun ⟨gm,gu⟩=>by
   simp only[FD,mem_ofPred,frG,hDa,Matrix.cons_val_zero,
    Matrix.cons_val_one,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,lam,hmi]
   exact⟨fun ⟨e,h⟩=>by subst e;rw[huu gu h],fun e=>by cases e;exact⟨rfl,hu0⟩⟩
  exact⟨frG ⟨m0,u0⟩,(hmm _).mpr rfl,fun g hg=>hft g▸congr_arg frG ((hmm _).mp (by rwa[hft]))⟩
 let Fd:ℕ→Fin 2→ℂ:=fun k => ![(cubicRealEmb a b (u k) : ℂ),cubicComplexEmb a b (u k)]
 let Fi:ℕ→Fin 2→ℂ:=fun k => ![((cubicRealEmb a b (u k))⁻¹ : ℂ),(cubicComplexEmb a b (u k))⁻¹]
 have q2:Nonempty (D0.Carrier ≃ InoueSurface a b eps):=by
  have pU:∀ p:D0.U,0<(p.1.ofLp 0).im:=fun p=>by
   exact (Set.ext_iff.mp hDU p.1).mp p.2
  have mU:∀ c:InoueCover,toLp 2 ![c.1.1,c.1.2]∈D0.U:=fun c=>by rw[hDU];exact c.2
  refine⟨Equiv.ofBijective (Quot.lift (fun p=>Quot.mk _ ⟨(p.1.ofLp 0,p.1.ofLp 1),pU p⟩)
   fun p q ⟨g,hg⟩=>Quot.sound (by
    rw[←hft g,hDa]at hg;exact⟨(toG g).m,(toG g).u,congr_arg (·.ofLp 0) hg,congr_arg (·.ofLp 1) hg⟩))
   ⟨fun p q h => ?_,fun s=>by obtain⟨c,rfl⟩:=Quot.exists_rep s;exact⟨D0.proj ⟨_,mU c⟩,rfl⟩⟩⟩
  obtain⟨x,rfl⟩:=Quot.exists_rep p;obtain⟨y,rfl⟩:=Quot.exists_rep q
  have hg:∀ c d:InoueCover,Relation.EqvGen (inoueOrbitPred a b eps) c d →
   D0.proj ⟨_,mU c⟩=D0.proj ⟨_,mU d⟩:=fun c d h=>by
   induction h with
   | rel _ _ r =>
     obtain⟨m,v,r1,r2⟩:=r;exact (D0.proj_eq_iff _ _).mpr ⟨frG ⟨m,v⟩,z30 (fun i=>by
      rw[hDa];fin_cases i<;>[simpa[←Complex.ofReal_zpow] using r1;simpa using r2])⟩
   | refl=>rfl
   | symm _ _ _ i=>exact i.symm
   | trans _ _ _ _ _ i1 i2=>exact i1.trans i2
  have rt:∀ z:D0.U,(⟨toLp 2 ![z.1.ofLp 0,z.1.ofLp 1],
   mU ⟨(z.1.ofLp 0,z.1.ofLp 1),pU z⟩⟩ : D0.U)=z :=
   fun z=>Subtype.ext (z30 (fun i=>by fin_cases i<;>rfl))
  have hh:=hg _ _ (Quot.eq.mp h);rwa[rt x,rt y]at hh
 have hlr:∀ k,1≤k→∀ x,zG_diagAffine (Fi k) 0 (zG_diagAffine (Fd k) 0 x)=x ∧
  zG_diagAffine (Fd k) 0 (zG_diagAffine (Fi k) 0 x)=x:=fun k hk x=>by
  obtain⟨dp,rp,nk⟩:=hdeg k hk;have cn:=hnc (u k) (by rw[nk];exact_mod_cast (by omega:deg k≠0))
  constructor<;>exact z30 (fun i=>by
   fin_cases i<;>simp[zG_diagAffine,Fd,Fi,rp.ne',cn])
 let wv:z3r 2 :=
  {D:=D0,
   w:=fun x=>(x.ofLp 0).im⁻¹,
   hw_pos:=fun _ h=>by rw[hDU]at h;exact inv_pos.mpr h,
   hw_sm:=(Complex.imCLM.contDiff.comp ((contDiff_apply ℝ ℂ 0).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2→ℂ)).toContinuousLinearEquiv.contDiff)).contDiffOn.inv
    fun _ h=>by rw[hDU]at h;exact ne_of_gt h,
   hw_inv:=fun g x hx=>by
    have hp:0<(x.ofLp 0).im:=by rwa[hDU]at hx
    rw[hae g,(zG_diagAffine_spec _ _).2 x,Fin.prod_univ_two]
    simp only[aD,aC,zG_diagAffine,PiLp.toLp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
     hne,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    field_simp[(zpow_pos q0 _).ne',hp.ne'],
   FD:=FD,hFD_m:=(measurableSet_Ico.preimage (Complex.continuous_im.comp c0).measurable).inter
    (h3m.preimage ((Complex.continuous_re.comp c0).prodMk c1).measurable),
   hFD_sub:=fun _ h=>by rw[hDU];exact zero_lt_one.trans_le h.1.1,hFD_uniq:=q1,
   vol:=inoueSurfaceVolume a b eps,
   hvol_pos:=mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr hab)) (Real.log_pos heps),
   hvol:=by
    let lie:WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
     {toFun:=fun p=>toLp 2 ![p.ofLp.1,p.ofLp.2],
      map_add':=fun _ _=>z30 (fun i=>by fin_cases i<;>rfl),
      map_smul':=fun _ _=>z30 (fun i=>by fin_cases i<;>rfl),
      invFun:=fun x=>toLp 2 (x.ofLp 0,x.ofLp 1),left_inv:=fun _=>rfl,
      right_inv:=fun _=>z30 (fun i=>by fin_cases i<;>rfl),
      norm_map':=fun p=>by
       rw[←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two,WithLp.prod_norm_sq_eq_of_L2];rfl}
    let e2:ℂ × ℂ ≃ᵐ EuclideanSpace ℂ (Fin 2) :=
     {toFun:=fun p=>toLp 2 ![p.1,p.2],invFun:=fun x=>(x.ofLp 0,x.ofLp 1),
      left_inv:=fun _=>rfl,
      right_inv:=fun _=>(equiv 2 _).injective
       (funext fun i=>by fin_cases i<;>rfl),
      measurable_toFun:=((PiLp.continuous_toLp 2 _).comp
       (continuous_pi fun i=>by fin_cases i <;>
        [exact continuous_fst;exact continuous_snd])).measurable,
      measurable_invFun:=((PiLp.continuous_apply 2 _ 0).prodMk
       (PiLp.continuous_apply 2 _ 1)).measurable}
    rw[← (lie.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ)
     ).setLIntegral_comp_preimage_emb e2.measurableEmbedding _ FD]
    exact z3q heps FD3 h3m h3v,
   deg:=deg,hdeg_pos:=fun k hk=>(hdeg k hk).1,
   F:=fun k=>zG_diagAffine (Fd k) 0,Finv:=fun k=>zG_diagAffine (Fi k) 0,
   hF_mem:=fun k hk _ h=>by
    rw[hDU]at h ⊢;simpa[zG_diagAffine,Fd] using mul_pos (hdeg k hk).2.1 h,
   hFinv_mem:=fun k hk _ h=>by
    rw[hDU]at h ⊢;simpa[zG_diagAffine,Fi] using mul_pos (inv_pos.mpr (hdeg k hk).2.1) h,
   hleft:=fun k hk x _=>(hlr k hk x).1,hright:=fun k hk x _=>(hlr k hk x).2,
   hF_hol:=fun _ _=>(zG_diagAffine_spec _ _).1,hFinv_hol:=fun _ _=>(zG_diagAffine_spec _ _).1,
   hF_one:=fun _ _=>z30 (fun i=>by
    fin_cases i<;>simp[zG_diagAffine,Fd,hu1,cubicRealEmb,cubicComplexEmb]),
   hF_mul:=fun j k hj hk _ _=>z30 (fun i=>by
    fin_cases i<;>simp[zG_diagAffine,Fd,humul j k hj hk,zG_cubicRealEmb_mul,
     zG_cubicComplexEmb_mul,mul_assoc]),
   hF_w:=fun k hk x hx=>by
    have hp:0<(x.ofLp 0).im:=by rwa[hDU]at hx
    obtain⟨_,rp,nk⟩:=hdeg k hk;have he:=zG_cubicNorm_eq_emb a b (u k);rw[nk,Int.cast_natCast]at he
    rw[(zG_diagAffine_spec _ _).2 x,Fin.prod_univ_two]
    simp only[Fd,zG_diagAffine,PiLp.toLp_apply,Pi.zero_apply,add_zero,Matrix.cons_val_zero,
     Matrix.cons_val_one,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
     norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le,mul_pow,mul_inv]
    field_simp[rp.ne',hp.ne'];linarith[he],
   hF_cov:=fun k hk=>by
    let _:Group D0.G:=D0.grp;obtain⟨dp,_,nk⟩:=hdeg k hk
    obtain⟨sc,hcc,hcd⟩:=zG_cubic_cosets (u k) dp nk;let ρ0:G→G:=fun g=>⟨g.m,cubicMul a b (u k) g.u⟩
    have hfm:∀ g h:G,frG (g*h)=frG g*frG h:=fun g h=>by
     obtain⟨x0,hx0⟩:=D0.hConn.nonempty;have ha:D0.act (frG (g*h)) x0=D0.act (frG g*frG h) x0:=by
      rw[D0.act_mul _ _ x0 hx0,hDa,hDa,hDa];refine z30 (fun i => ?_)
      have r1:∀ p q,cubicRealEmb a b (zG_cubicAdd p q)=cubicRealEmb a b p+cubicRealEmb a b q :=
       fun _ _=>by simp[cubicRealEmb,zG_cubicAdd];ring
      have c1:∀ p q,cubicComplexEmb a b (zG_cubicAdd p q)=cubicComplexEmb a b p+cubicComplexEmb a b
        q :=
       fun _ _=>by simp[cubicComplexEmb,zG_cubicAdd];ring
      have eG:(g*h).m=g.m+h.m∧(g*h).u=zG_cubicAdd (cubicMul a b (zG_cubicZPow a b eps g.m) h.u) g.u
        :=
       ⟨rfl,rfl⟩
      fin_cases i<;>[simp only[Matrix.cons_val_zero,eG.1,eG.2,r1,zG_cubicRealEmb_mul,hrz,lam,
        zpow_add₀ q0.ne'];simp only[eG.1,eG.2,c1,zG_cubicComplexEmb_mul,hcz,
        zpow_add₀ (hnc eps (by rw[hN];norm_num))]]<;>push_cast<;>ring
     exact (inv_mul_eq_one.mp (D0.act_free _ x0 hx0 (by
      rw[D0.act_mul _ _ x0 hx0,ha,←D0.act_mul _ _ x0 hx0,inv_mul_cancel,D0.act_one x0 hx0]))).symm
    have hf1:frG ⟨0,(0,0,0)⟩=1 :=
     mul_left_cancel ((hfm ⟨0,(0,0,0)⟩ ⟨0,(0,0,0)⟩).symm.trans (mul_one _).symm)
    have hma:∀ w p q,cubicMul a b w (zG_cubicAdd p q) =
     zG_cubicAdd (cubicMul a b w p) (cubicMul a b w q):=fun _ _ _=>by
     ext<;>simp[cubicMul,zG_cubicAdd]<;>ring
    have hmG:∀ g h:G,g*h =
     ⟨g.m+h.m,zG_cubicAdd (cubicMul a b (zG_cubicZPow a b eps g.m) h.u) g.u⟩:=fun _ _=>rfl
    have hz0:zG_cubicZPow a b eps 0=(1,0,0):=rfl;refine⟨fun g=>frG (ρ0 (toG g)),fun i=>frG ⟨0,sc i⟩,
     by simp[←hf1,htf,ρ0,cubicMul],
     fun g h=>by
      dsimp only;conv_lhs=>rw[←hft g,←hft h,←hfm,htf]
      rw[←hfm];congr 1;simp only[ρ0,hmG,hma,←zG_cubicMul_assoc,
       zG_cubicMul_comm a b (u k) (zG_cubicZPow a b eps (toG g).m)],
     fun g x _=>by
      conv_lhs=>rw[←hft g]
      rw[hDa,hDa];exact z30 (fun i=>by
       fin_cases i<;>simp[zG_diagAffine,Fd,ρ0,zG_cubicRealEmb_mul,
        zG_cubicComplexEmb_mul]<;>ring),
     fun h => ?_,fun i j g hij => ?_⟩
    · dsimp only;let h':=toG h
      obtain⟨i,w,hw⟩:=hcc (cubicMul a b (zG_cubicZPow a b eps (-h'.m)) h'.u)
      refine⟨i,frG ⟨h'.m,cubicMul a b (zG_cubicZPow a b eps h'.m) w⟩,?_⟩
      rw[htf,←hfm];conv_lhs=>rw[←hft h]
      congr 1;change h'=_;rcases h' with⟨hm,hu⟩
      dsimp only[ρ0];rw[hmG];dsimp only;rw[add_zero];congr 1
      have e:=congr_arg (cubicMul a b (zG_cubicZPow a b eps hm)) hw
      rw[←zG_cubicMul_assoc,hza,add_neg_cancel,hz0,zG_one_cubicMul,hma,
      ←zG_cubicMul_assoc,zG_cubicMul_comm a b (zG_cubicZPow a b eps hm) (u k),
      zG_cubicMul_assoc]at e
      exact e.trans (by ext<;>simp[zG_cubicAdd,add_comm])
    · dsimp only at hij;rw[←hfm]at hij
      have h':=(htf _).symm.trans ((congr_arg toG hij).trans (htf _))
      have m0:(toG g).m=0:=by simpa[ρ0,hmG] using (congr_arg zG_InoueGrp.m h').symm
      have hu:sc i=zG_cubicAdd (sc j) (cubicMul a b (u k) (toG g).u):=by
       simpa[ρ0,hmG,m0,hz0,zG_one_cubicMul] using congr_arg zG_InoueGrp.u h'
      exact hcd i j (toG g).u (hu.trans (by ext<;>simp[zG_cubicAdd,add_comm]))}
 exact⟨wv,rfl,rfl,q2⟩
private theorem z3w (u : ℕ → ℤ × ℤ) (deg : ℕ → ℕ) (hu1 : u 1 = (1, 0))
 (humul : ∀ j k, 1 ≤ j → 1 ≤ k → u (j * k) = z3h (u j) (u k))
 (hdeg : ∀ k, 1 ≤ k → 1 ≤ deg k ∧ (deg k : ℤ) = (u k).1 ^ 2 - (u k).1 * (u k).2 + (u k).2 ^ 2) :
 ∃ P : z3r 1, P.vol = sqrt 3 / 2 ∧ P.deg = deg := by
 obtain⟨hfE,⟨CE,_,hcE⟩,h0E,FDE,hEm,hEu,hEv⟩:=z3p;let eC:ℤ × ℤ→ℂ:=fun v=>v.1+v.2*eisensteinOmega
 have hea:∀ p q,eC (p+q)=eC p+eC q:=fun _ _=>by simp[eC];ring
 have hem:∀ p q,eC (z3h p q)=eC p*eC q:=fun p q =>
  (zG_eisenstein_mul_coords p.1 p.2 q.1 q.2).1.symm
 have hen:∀ k,1≤k→‖eC (u k)‖ ^ 2=deg k:=fun k hk=>by
  rw[(zG_eisenstein_mul_coords (u k).1 (u k).2 0 0).2,← (hdeg k hk).2];push_cast;rfl
 have he0:∀ k,1≤k→eC (u k)≠0:=fun k hk h=>by
  have:=hen k hk;rw[h,norm_zero]at this
  nlinarith[show (1:ℝ)≤deg k by exact_mod_cast (hdeg k hk).1]
 let tA:=(Multiplicative.toAdd:Multiplicative (ℤ × ℤ) ≃ ℤ × ℤ);let oA:=tA.symm
 have _:Countable (Multiplicative (ℤ × ℤ)):=tA.injective.countable;let D:zG_HolQuot 1 :=
  {U:=univ,hU:=isOpen_univ,hConn:=isConnected_univ,G:=Multiplicative (ℤ × ℤ),
   grp:=inferInstance,hCnt:=inferInstance,
   act:=fun g=>zG_diagAffine (fun _=>1) (fun _=>eC (tA g)),
   act_mem:=fun _ _ _=>trivial,
   act_one:=fun _ _=>z30 (fun _=>by simp[zG_diagAffine,eC,tA]),
   act_mul:=fun g h _ _=>z30 (fun _=>by
    simp[zG_diagAffine,tA,hea];ring),
   act_hol:=fun _=>(zG_diagAffine_spec _ _).1.contDiffOn,
   act_free:=fun g x _ h=>tA.injective (h0E _ (by
    simpa[zG_diagAffine] using congr_arg (·.ofLp 0) h)),
   act_fin:=fun K hKc _=>by
    obtain⟨R,hR⟩:=hKc.isBounded.subset_closedBall 0;have bd:∀ y∈K,‖y.ofLp 0‖≤max R 0:=fun y hy =>
     (PiLp.norm_apply_le y 0).trans ((mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left _ _))
    refine ((hfE (2*max R 0)).image oA).subset fun g ⟨x,xK,gxK⟩=>⟨tA g,?_,tA.symm_apply_apply g⟩
    have h2:‖x.ofLp 0+eC (tA g)‖≤max R 0:=by simpa[zG_diagAffine] using bd _ gxK
    change ‖eC (tA g)‖≤_;rw[show eC (tA g)=(x.ofLp 0+eC (tA g)) - x.ofLp 0 by ring]
    exact (norm_sub_le _ _).trans (by linarith[bd x xK]),
   act_cocompact:=⟨Metric.closedBall 0 CE,isCompact_closedBall 0 CE,subset_univ _,fun x _ =>
    let ⟨v,hv⟩:=hcE (x.ofLp 0);⟨oA v,mem_closedBall_zero_iff.mpr (by
     simpa[EuclideanSpace.norm_eq,zG_diagAffine,oA,tA] using hv)⟩⟩}
 let wv:z3r 1 :=
  {D:=D,
   w:=fun _=>1,
   hw_pos:=fun _ _=>zero_lt_one,
   hw_sm:=contDiffOn_const,
   hw_inv:=fun _ x _=>by simp[D,(zG_diagAffine_spec _ _).2 x],
   FD:={x | x.ofLp 0∈FDE},hFD_m:=hEm.preimage (PiLp.continuous_apply 2 _ 0).measurable,
   hFD_sub:=subset_univ _,
   hFD_uniq:=fun x _=>let ⟨v,hv,hu⟩:=hEu (x.ofLp 0);⟨oA v,by simpa[D,zG_diagAffine,oA,tA],
    fun g hg=>tA.injective (hu _ (by simpa[D,zG_diagAffine] using hg))⟩,
   vol:=sqrt 3/2,hvol_pos:=by positivity,
   hvol:=by
    let lie:ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 1) :=
     {toFun:=fun z=>toLp 2 fun _=>z,map_add':=fun _ _=>rfl,
      map_smul':=fun _ _=>rfl,invFun:=fun x=>x.ofLp 0,left_inv:=fun _=>rfl,
      right_inv:=fun _=>z30 (fun i=>by fin_cases i;rfl),
      norm_map':=fun z=>by simp[PiLp.norm_eq_of_L2];rfl}
    rw[←lie.measurePreserving.setLIntegral_comp_preimage_emb
     lie.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ {x | x.ofLp 0∈FDE}]
    simpa[show (lie:ℂ→_) ⁻¹' {x | x.ofLp 0∈FDE}=FDE from rfl] using hEv,
   deg:=deg,hdeg_pos:=fun k hk=>(hdeg k hk).1,
   F:=fun k=>zG_diagAffine (fun _=>eC (u k)) 0,
   Finv:=fun k=>zG_diagAffine (fun _=>(eC (u k))⁻¹) 0,
   hF_mem:=fun _ _ _ _=>trivial,hFinv_mem:=fun _ _ _ _=>trivial,
   hleft:=fun k hk _ _=>(equiv 2 _).injective
    (funext fun _=>by simp[zG_diagAffine,he0 k hk]),
   hright:=fun k hk _ _=>(equiv 2 _).injective
    (funext fun _=>by simp[zG_diagAffine,he0 k hk]),
   hF_hol:=fun _ _=>(zG_diagAffine_spec _ _).1,hFinv_hol:=fun _ _=>(zG_diagAffine_spec _ _).1,
   hF_one:=fun _ _=>z30 (fun _=>by simp[zG_diagAffine,hu1,eC]),
   hF_mul:=fun j k hj hk _ _=>z30 (fun _=>by
    simp[zG_diagAffine,humul j k hj hk,hem,mul_assoc]),
   hF_w:=fun k hk x _=>by simp[(zG_diagAffine_spec _ _).2 x,hen k hk],
   hF_cov:=fun k hk=>by
    obtain⟨se,hcc,hcd⟩:=zG_eisenstein_cosets (u k).1 (u k).2 (hdeg k hk).1 (hdeg k hk).2
    refine⟨fun g=>oA (z3h (u k) (tA g)),fun i=>oA (se i),
     tA.injective (by ext<;>simp[oA,tA,z3h]),
     fun (g h:Multiplicative (ℤ × ℤ))=>tA.injective (by
     change z3h (u k) (g.toAdd+h.toAdd)=z3h (u k) g.toAdd+z3h (u k) h.toAdd
     ext<;>simp[z3h]<;>ring),
     fun g _ _=>z30 (fun _=>by
      simp[D,zG_diagAffine,oA,tA,hem,mul_add]),
     fun (h:Multiplicative (ℤ × ℤ))=>let ⟨i,w,hw⟩:=hcc (tA h);
     ⟨i,oA w,tA.injective (Prod.ext
      (hw.1.trans (by change _=(z3h (u k) w+se i).1;simp[z3h]))
      (hw.2.trans (by change _=(z3h (u k) w+se i).2;simp[z3h];ring)))⟩,
     fun i j (g:Multiplicative (ℤ × ℤ)) hij=>by
     have c:=congr_arg tA hij;exact hcd i j (tA g)
      (by have c1:(se i).1=(z3h (u k) g.toAdd+se j).1:=congr_arg Prod.fst c
          exact c1.trans (by simp[z3h];ring))
      (by have c2:(se i).2=(z3h (u k) g.toAdd+se j).2:=congr_arg Prod.snd c
          exact c2.trans (by simp[z3h];ring))⟩}
 exact⟨wv,rfl,rfl⟩
/-- Affirmative resolution of MathOverflow 369412 in every complex dimension `n >= 3`: the closed
connected complex `n`-manifold `M_n = E_omega^{n-2} x S_2` carries a smooth nowhere-vanishing
real `2n`-form `Omega`, a finite positive Borel volume measure `mu` of exact total mass `(sqrt
3 / 2)^(n - 2) * (3 * sqrt 3 * log(1 + 2^(1/3) + 4^(1/3)))`, and a faithful commutative
multiplicative monoid action `phi : N -> M -> M` of `k`-sheeted unramified holomorphic
self-covering maps satisfying `(phi k)^* Omega = k * Omega` pointwise, scaling local
`mu`-volumes by `k`, and preserving `mu` under pushforward for every `k >= 1`. -/
theorem holomorphic_covers_all_degrees_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Type) (hTop : TopologicalSpace M) (_ : @T2Space M hTop)
      (_ : @SecondCountableTopology M hTop) (_ : @CompactSpace M hTop)
      (_ : @ConnectedSpace M hTop)
      (hChart : @ChartedSpace (EuclideanSpace ℂ (Fin n)) _ M hTop)
      (_ : @IsManifold ℂ _ (EuclideanSpace ℂ (Fin n)) _ _ (EuclideanSpace ℂ (Fin n)) _
        (complexModel n) ⊤ M hTop hChart)
      (hMeas : MeasurableSpace M) (_ : @BorelSpace M hTop hMeas)
      (Ω : @RealVolumeForm n M hTop hChart)
      (μ : @MeasureTheory.Measure M hMeas)
      (φ : ℕ → M → M),
      @IsSmoothNowhereVanishingForm n M hTop hChart Ω ∧
      μ Set.univ =
        ENNReal.ofReal
          ((Real.sqrt 3 / 2) ^ (n - 2) * inoueSurfaceVolume 2 1 (1, 1, 1)) ∧
      0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧
      φ 1 = id ∧
      (∀ j k : ℕ, 1 ≤ j → 1 ≤ k → φ (j * k) = φ j ∘ φ k) ∧
      ∀ k : ℕ, 1 ≤ k →
        @IsHolomorphicCoveringOfDegree n M hTop hChart (φ k) k ∧
        @PullsBackVolumeFormBy n M hTop hChart Ω (φ k) (k : ℝ) ∧
        (∀ U : Set M, @IsOpen M hTop U → Set.InjOn (φ k) U →
          μ (φ k '' U) = (k : ENNReal) * μ U) ∧
        MeasureTheory.Measure.map (φ k) μ = μ := by
 obtain⟨hN2,heps2⟩:=zG_fourCubic_units 0;simp only[fourCubicParams]at hN2 heps2
 obtain⟨he1,hc1,hmul_ec,hfac⟩:=z3m
 let dE:ℕ→ℕ:=fun k=>((z3j k).1^2 - (z3j k).1*(z3j k).2+(z3j k).2^2).toNat
 let dC:ℕ→ℕ:=fun k=>(cubicNorm 2 1 (z3k k)).toNat
 obtain⟨PI,hPIv,hPId,_⟩:=zG_inoueWV (a:=2) (b:=1) (eps:=(1,1,1)) (by omega)
  hN2 heps2 z3k dC hc1 (fun j k hj hk=>(hmul_ec j k hj hk).2) (fun k hk=>by
   obtain⟨m₁,m₂,_,hm2,_,_,hr,hn2⟩:=hfac k hk
   have heq:dC k=m₂:=by dsimp[dC];rw[hn2];exact Int.toNat_natCast m₂
   exact⟨heq▸hm2,hr,heq▸hn2⟩)
 obtain⟨PE,hPEv,hPEd⟩:=z3w z3j dE he1
  (fun j k hj hk=>(hmul_ec j k hj hk).1) (fun k hk=>by
  obtain⟨m₁,_,hm1,_,_,hn1,_,_⟩:=hfac k hk
  have heq:dE k=m₁:=by dsimp[dE];rw[←hn1];exact Int.toNat_natCast m₁
  exact⟨heq▸hm1,heq▸hn1⟩)
 obtain⟨PE1,hPE1v,hPE1d⟩:=z3w (fun _=>(1,0)) (fun _=>1) rfl
  (fun _ _ _ _=>by ext<;>simp[z3h]) (fun _ _=>⟨le_rfl,by norm_num⟩)
 have q0:∀ r:ℕ,∃ Q:z3r (3+r),Q.vol=(sqrt 3/2)^(r+1)*inoueSurfaceVolume 2 1 (1,1,1) ∧
  ∀ k,1≤k→Q.deg k=k:=by
  intro r;induction r with
  | zero =>
    refine⟨PI.prod PE,?_,fun k hk => ?_⟩
    · change PI.vol*PE.vol=_;rw[hPIv,hPEv,pow_one,mul_comm]
    · change PI.deg k*PE.deg k=k;rw[hPId,hPEd]
      obtain⟨m₁,m₂,_,_,hmk,hn1,_,hn2⟩:=hfac k hk
      have h1:dE k=m₁:=by dsimp[dE];rw[←hn1];exact Int.toNat_natCast m₁
      have h2:dC k=m₂:=by dsimp[dC];rw[hn2];exact Int.toNat_natCast m₂
      rw[h1,h2,mul_comm,hmk]
  | succ r ih =>
    obtain⟨Q,hQv,hQd⟩:=ih;refine⟨Q.prod PE1,?_,fun k hk => ?_⟩
    · simp only[z3r.prod];rw[hQv,hPE1v,pow_succ];ring
    · simp only[z3r.prod];rw[hPE1d,mul_one,hQd k hk]
 obtain⟨r,rfl⟩:∃ r,n=3+r:=⟨n - 3,by omega⟩
 obtain⟨Q,hQv',hQd'⟩:=q0 r;have q1:3+r - 2=r+1:=by omega
 rw[←q1]at hQv';let _:TopologicalSpace Q.D.Carrier:=Q.D.instTop
 let _:MeasurableSpace Q.D.Carrier:=borel Q.D.Carrier
 obtain⟨Ω,μ,φ,hΩ,hμu,hpos,hlt,h1,hmul,hall⟩:=Q.build
 refine⟨Q.D.Carrier,Q.D.instTop,Q.D.t2,Q.D.secondCountable,Q.D.compact,Q.D.connected,
  Q.D.chartedSpace,Q.D.isManifold,borel Q.D.Carrier,⟨rfl⟩,Ω,μ,φ,hΩ,hQv'▸hμu,
  hpos,hlt,h1,hmul,fun k hk => ?_⟩
 have h:=hall k hk;rwa[hQd' k hk]at h
/-- Direct existential resolution of MathOverflow 369412: there exists a closed connected complex
manifold of positive complex dimension admitting `k`-sheeted unramified holomorphic self-covering
maps (pulling back the top-degree volume class by `k`) for every integer `k >= 1`. -/
theorem exists_closed_complex_manifold_holomorphic_covers_all_degrees :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (EuclideanSpace ℂ (Fin n)) M)
      (_ : IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n))) ⊤ M)
      (φ : ℕ → M → M),
      0 < n ∧
      ∀ k : ℕ, 1 ≤ k →
        ContMDiff (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n)))
          (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin n))) ⊤ (φ k) ∧
        IsCoveringMap (φ k) ∧
        ∀ q : M, Nat.card (φ k ⁻¹' {q}) = k := by
 obtain⟨M,hTop,hT2,hSC,hCpt,hCon,hCh,hMan,_,_,_,_,φ,_,_,_,_,_,_,hall⟩ :=
  holomorphic_covers_all_degrees_ge_three 3 le_rfl
 exact⟨3,M,hTop,hT2,hSC,hCpt,hCon,hCh,hMan,φ,by omega,fun k hk=>(hall k hk).1⟩
private theorem z3x :
 let rep : Fin 4 → ℕ → Prop := fun i k =>
  1≤k∧∃ u:ℤ × ℤ × ℤ,
  0<cubicRealEmb (fourCubicParams i).1 (fourCubicParams i).2.1 u ∧
  cubicNorm (fourCubicParams i).1 (fourCubicParams i).2.1 u=(k:ℤ)
 let sub3:Fin 4→ℕ→Prop:=fun idx k =>
  ∃ d:Fin 4→ℕ,d idx=1∧(∀ i,i≠idx→ rep i (d i))∧k=∏ i,d i
 ∀ idx:Fin 4,¬ sub3 idx (fourCubicMinMissedPrime idx) ∧
  ∀ k,1≤k→k<fourCubicMinMissedPrime idx→sub3 idx k:=by
 intro rep0 sub0 idx;let A:Fin 4→ℕ:=fun i=>(fourCubicParams i).1
 let B:Fin 4→ℕ:=fun i=>(fourCubicParams i).2.1;let rep:Fin 4→ℕ→Prop:=fun i k =>
  1≤k∧∃ u,0<cubicRealEmb (A i) (B i) u∧cubicNorm (A i) (B i) u=(k:ℤ)
 let sub3:ℕ→Prop:=fun k=>∃ d:Fin 4→ℕ,d idx=1∧(∀ i,i≠idx→ rep i (d i))∧k=∏ i,d i
 have hnr:∀ (i:Fin 4) p,Nat.Prime p→7≤p→3∣p - 1 →
  (A i*B i^2)^((p - 1)/3) % p≠1→¬ rep i p:=by
  rintro i p hp hp7 h3 hpw ⟨_,⟨ux,uy,uz⟩,_,hu⟩;let _:Fact (Nat.Prime p):=⟨hp⟩
  have hnd:∀ x:ℕ,0<x→x<7→¬ p∣x:=fun x hx hl hd=>by
   have:=Nat.le_of_dvd hx hd;omega
  have hA:¬ p∣A i:=hnd _ (by fin_cases i<;>simp[A,fourCubicParams])
   (by fin_cases i<;>simp[A,fourCubicParams])
  have hB:¬ p∣B i:=hnd _ (by fin_cases i<;>simp[B,fourCubicParams])
   (by fin_cases i<;>simp[B,fourCubicParams])
  have hnc:¬ ∃ r:ZMod p,r^3=(A i:ZMod p)*(B i:ZMod p)^2:=fun ⟨r,hr⟩=>by
   have hr0:r≠0:=fun h0=>by
    rw[h0,zero_pow (by omega)]at hr
    rcases hp.prime.dvd_mul.mp ((ZMod.natCast_eq_zero_iff (A i*B i^2) p).mp
     (by push_cast;exact hr.symm)) with h | h
    · exact hA h
    · exact hB (hp.prime.dvd_of_dvd_pow h)
   have h1:((((A i*B i^2)^((p - 1)/3) : ℕ) : ZMod p))=(1:ℕ):=by
    push_cast;rw[←hr,←pow_mul,show 3*((p - 1)/3)=p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hr0
   exact hpw (((ZMod.natCast_eq_natCast_iff' _ _ p).mp h1).trans (Nat.mod_eq_of_lt (by omega)))
  obtain⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩:=zG_inert_mod_prime hp hA hB hnc (ux,uy,uz) ⟨1,by omega⟩
  have hd:((p:ℤ)^3)∣cubicNorm (A i) (B i) (p*x,p*y,p*z) :=
   ⟨x^3+A i*B i^2*y^3+A i^2*B i*z^3 - 3*A i*B i*x*y*z,
    by simp[cubicNorm];ring⟩
  have hle:p^3≤p:=by exact_mod_cast Int.le_of_dvd (by exact_mod_cast hp.pos) (hu▸hd)
  have hp3:p*49≤p^3:=by nlinarith[mul_self_nonneg (p - 7:ℤ)]
  omega
 have hr1:∀ i,rep i 1:=fun i=>⟨le_rfl,(1,0,0),by norm_num[cubicRealEmb],by norm_num[cubicNorm]⟩
 have hsg:∀ i {q},i≠idx→ rep i q→sub3 q:=fun i {q} hne h =>
  ⟨fun j=>if j=i then q else 1,if_neg hne.symm,
   fun j _=>by by_cases e:j=i<;>[simp[e,h];simpa[e] using hr1 j],by simp⟩
 have q0:∀ (i:Fin 4) (q r:ℕ),Nat.Prime q→ r^3 % q=(A i*B i^2) % q→ rep i q :=
  fun i q r hq hm=>by
   let _:Fact (Nat.Prime q):=⟨hq⟩;exact⟨hq.pos,zG_fourCubic_prime_norm i hq ⟨r,by
    simpa using (ZMod.natCast_eq_natCast_iff' (r^3) (A i*B i^2) q).mpr hm⟩⟩
 refine⟨fun ⟨d,hd0,hrp,hpr⟩ => ?_,fun k => ?_⟩
 · set p:=fourCubicMinMissedPrime idx
   have hp:Nat.Prime p:=by
    fin_cases idx<;>refine Nat.prime_def_lt'.mpr ⟨by norm_num[p,fourCubicMinMissedPrime],
     fun m m2 ml ⟨c,hc⟩=>by
      dsimp[p,fourCubicMinMissedPrime]at ml hc
      by_cases h:m≤c
      · have:m≤7:=by nlinarith
        interval_cases m<;>omega
      · have:2≤c:=by nlinarith
        have:c≤7:=by nlinarith
        interval_cases c<;>omega⟩
   obtain⟨i,_,hpi⟩:=hp.prime.exists_mem_finset_dvd (show p ∣ ∏ j,d j from hpr▸dvd_rfl)
   have hne:i≠idx:=fun e=>hp.not_dvd_one (hd0▸e▸hpi)
   have q1:∀ j,1≤d j:=fun j=>if e:j=idx then e▸hd0▸le_rfl else (hrp j e).1
   have hle:d i≤p:=hpr▸Finset.single_le_prod' (fun j _=>q1 j) (Finset.mem_univ i);obtain⟨m,hm⟩:=hpi
   have hri:rep i p:=(show d i=p by
    rcases m with _ | _ | m<;>[linarith[q1 i,show d i=0 by simpa using hm];
     simp[hm];nlinarith[hp.pos]])▸hrp i hne
   have q2:∀ j:Fin 4,j≠idx→¬ rep j p:=fun j hj=>by
    fin_cases idx<;>fin_cases j <;>
     simp only[ne_eq,not_true_eq_false]at hj <;>
     exact hnr _ p hp (by norm_num[p,fourCubicMinMissedPrime])
      (by norm_num[p,fourCubicMinMissedPrime])
      (by norm_num[p,A,B,fourCubicMinMissedPrime,fourCubicParams])
   exact q2 i hne hri
 · induction k using Nat.strong_induction_on with | h k ih =>
   intro hk hlt
   by_cases hk1:k=1
   · exact hk1▸⟨fun _=>1,rfl,fun i _=>hr1 i,by simp⟩
   have hq:=Nat.minFac_prime hk1;obtain⟨m,hm⟩:=Nat.minFac_dvd k
   have hm1:1≤m:=Nat.pos_of_ne_zero fun e=>by simp[e]at hm;omega
   have hml:m<k:=by nlinarith[hq.two_le]
   obtain⟨db,b0,br,bp⟩:=ih m hml hm1 (hml.trans hlt)
   suffices hs:sub3 k.minFac by
    obtain⟨da,a0,ar,ap⟩:=hs;refine hm▸⟨fun i=>da i*db i,by simp[a0,b0],fun i hi => ?_,
     by rw[ap,bp,Finset.prod_mul_distrib]⟩
    obtain⟨h1,u,u1,u2⟩:=ar i hi;obtain⟨h2,v,v1,v2⟩:=br i hi
    exact⟨Nat.mul_pos h1 h2,cubicMul _ _ u v,(zG_cubicRealEmb_mul _ _ u v).symm▸mul_pos u1 v1,
     by rw[zG_cubicNorm_mul,u2,v2];push_cast;rfl⟩
   have hql:k.minFac<fourCubicMinMissedPrime idx:=(Nat.le_of_dvd hk (Nat.minFac_dvd k)).trans_lt hlt
   generalize k.minFac=q at hq hql ⊢
   by_cases he:q=2∨q=3∨q % 3=2
   · let i:Fin 4:=if idx=0 then 1 else 0
     have hne:i≠idx:=by fin_cases idx<;>exact Fin.ne_of_val_ne (by norm_num[i])
     have q9:i=0∨i=1:=by dsimp[i];split_ifs<;>simp
     refine hsg i hne ?_
     by_cases h2:q=2
     · subst h2;rcases q9 with e | e<;>rw[e] <;>
        [exact q0 0 2 0 hq (by norm_num[A,B,fourCubicParams]);
         exact q0 1 2 1 hq (by norm_num[A,B,fourCubicParams])]
     by_cases h3:q=3
     · subst h3;rcases q9 with e | e<;>rw[e] <;>
        [exact q0 0 3 2 hq (by norm_num[A,B,fourCubicParams]);
         exact q0 1 3 0 hq (by norm_num[A,B,fourCubicParams])]
     have hm2:q % 3=2:=by omega
     let _:Fact (Nat.Prime q):=⟨hq⟩;let c:=A i*B i^2;have hc:(c:ZMod q)≠0:=fun h0=>by
      have hd:=(ZMod.natCast_eq_zero_iff c q).mp h0
      rcases q9 with e | e<;>simp only[c,e,A,B,fourCubicParams]at hd
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd)
     refine⟨hq.pos,zG_fourCubic_prime_norm i hq ⟨(c:ZMod q)^((2*q - 1)/3),?_⟩⟩
     rw[←pow_mul,show ((2*q - 1)/3)*3=(q - 1)*2+1 by omega,pow_add,pow_one,
      pow_mul,ZMod.pow_card_sub_one_eq_one hc];simp[c,A,B]
   · have hnp:∀ a b,1<a→1<b→q≠a*b:=fun a b ha hb e =>
      @Nat.not_prime_mul a b (by omega) (by omega) (e▸hq)
     have h2:q % 2≠0:=fun h0=>he (Or.inl
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
     have h3:q % 3≠0:=fun h0=>he (Or.inr (Or.inl
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)).symm))
     have q3:q<61:=hql.trans_le (by fin_cases idx<;>simp[fourCubicMinMissedPrime])
     have:=hq.two_le;have:=hnp 5 5 (by omega) (by omega)
     have:=hnp 7 7 (by omega) (by omega);have:=hnp 5 11 (by omega) (by omega)
     have hqS:q=7∨q=13∨q=19∨q=31∨q=37∨q=43:=by omega
     have hw:∀ (i:Fin 4) (r:ℕ),i≠idx→ r^3 % q=(A i*B i^2) % q→sub3 q :=
      fun i r h m=>hsg i h (q0 i q r hq m)
     have go:∀ (i:Fin 4) r,fourCubicMinMissedPrime i≤q→ r^3 % q=(A i*B i^2) % q→sub3 q :=
      fun i r h m=>if e:i=idx then by subst e;omega else hw i r e m
     rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl <;>
      [exact go 2 3 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams]);
       exact go 3 4 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams]);
       exact go 3 10 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams]);
       exact go 0 4 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams]);
       exact go 2 14 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams]);
       exact go 0 20 (by norm_num[fourCubicMinMissedPrime]) (by norm_num[A,B,fourCubicParams])]
end

end Mathoverflow369412

theorem OMA.solution : type_of% @OMA.S_mo_369412.main :=
  Mathoverflow369412.exists_closed_complex_manifold_holomorphic_covers_all_degrees
