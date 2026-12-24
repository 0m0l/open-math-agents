import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace OMA.S_mo_374348

open MvPolynomial

/-- The bidegree `(4, 1)` polynomial `u(x^4 + y^4 + z^4) + v(x^4 + 2y^4 + 3z^4)` defining a smooth
surface `X ⊂ ℙ² × ℙ¹`, dehomogenized on the standard affine chart `W_{i,j} = D_+(x_i) × D_+(u_j)`
in the three affine coordinates `(X 0, X 1, X 2)` (two from `ℙ²` and one from `ℙ¹`). -/
noncomputable def chartPoly (k : Type*) [Field k] (i : Fin 3) (j : Fin 2) :
    MvPolynomial (Fin 3) k :=
  let c0 : MvPolynomial (Fin 3) k :=
    match i with
    | 0 => 1
    | 1 => X 0
    | 2 => X 0
  let c1 : MvPolynomial (Fin 3) k :=
    match i with
    | 0 => X 0
    | 1 => 1
    | 2 => X 1
  let c2 : MvPolynomial (Fin 3) k :=
    match i with
    | 0 => X 1
    | 1 => X 1
    | 2 => 1
  let F : MvPolynomial (Fin 3) k := c0 ^ 4 + c1 ^ 4 + c2 ^ 4
  let G : MvPolynomial (Fin 3) k := c0 ^ 4 + 2 * c1 ^ 4 + 3 * c2 ^ 4
  match j with
  | 0 => F + X 2 * G
  | 1 => X 2 * F + G

/-- The Segre map `k[w_0, ..., w_5] → k[X_0, X_1, X_2] / (chartPoly k i j)` on the affine chart
`D_+(w_{i,j}) ⊂ ℙ⁵` sending the six Segre coordinates `w_{a,b}` to the dehomogenizations of
`x_a u_b` at `x_i = 1, u_j = 1`. -/
noncomputable def segreChartHom (k : Type*) [Field k] (i : Fin 3) (j : Fin 2) :
    MvPolynomial (Fin 3 × Fin 2) k →ₐ[k]
      (MvPolynomial (Fin 3) k ⧸ Ideal.span {chartPoly k i j}) :=
  let px : Fin 3 → MvPolynomial (Fin 3) k := fun a =>
    match i, a with
    | 0, 0 => 1
    | 0, 1 => X 0
    | 0, 2 => X 1
    | 1, 0 => X 0
    | 1, 1 => 1
    | 1, 2 => X 1
    | 2, 0 => X 0
    | 2, 1 => X 1
    | 2, 2 => 1
  let pu : Fin 2 → MvPolynomial (Fin 3) k := fun b =>
    if b = j then 1 else X 2
  (Ideal.Quotient.mkₐ k (Ideal.span {chartPoly k i j})).comp
    (MvPolynomial.aeval fun p : Fin 3 × Fin 2 => px p.1 * pu p.2)

/-- Valid Laurent exponent condition for bidegree `(a, b)` sections of `𝒪_{ℙ² × ℙ¹}(a, b)` on
`U_I × V_J`. -/
def IsValidExp (a b : ℤ) (I : Finset (Fin 3)) (J : Finset (Fin 2))
    (e : (Fin 3 → ℤ) × (Fin 2 → ℤ)) : Prop :=
  e.1 0 + e.1 1 + e.1 2 = a ∧ e.2 0 + e.2 1 = b ∧
    (∀ i : Fin 3, i ∉ I → 0 ≤ e.1 i) ∧ (∀ j : Fin 2, j ∉ J → 0 ≤ e.2 j)

/-- Bidegree `(a, b)` sections of `𝒪_{ℙ² × ℙ¹}(a, b)` on the affine open `U_I × V_J`. -/
abbrev AmbientSec (k : Type*) [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2)) :=
  { e : (Fin 3 → ℤ) × (Fin 2 → ℤ) // IsValidExp a b I J e } →₀ k

/-- Restriction map on `𝒪_{ℙ² × ℙ¹}(a, b)` for `I ⊆ I'` and `J ⊆ J'`. -/
noncomputable def ambientRes (k : Type*) [Field k] (a b : ℤ)
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)} (hI : I ⊆ I') (hJ : J ⊆ J') :
    AmbientSec k a b I J →ₗ[k] AmbientSec k a b I' J' :=
  Finsupp.lmapDomain k k fun e =>
    ⟨e.1, e.2.1, e.2.2.1,
      fun i hi => e.2.2.2.1 i fun h => hi (hI h),
      fun j hj => e.2.2.2.2 j fun h => hj (hJ h)⟩

/-- Exponent shift by a nonnegative bidegree `(4, 1)` vector `(d1, d2)` on `AmbientSec`. -/
noncomputable def ambientShift (k : Type*) [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2))
    (d1 : Fin 3 → ℤ) (d2 : Fin 2 → ℤ)
    (hd1 : d1 0 + d1 1 + d1 2 = 4) (hd2 : d2 0 + d2 1 = 1)
    (hnn1 : ∀ i, 0 ≤ d1 i) (hnn2 : ∀ j, 0 ≤ d2 j) :
    AmbientSec k (a - 4) (b - 1) I J →ₗ[k] AmbientSec k a b I J :=
  Finsupp.lmapDomain k k fun e =>
    ⟨(e.1.1 + d1, e.1.2 + d2),
      by
        have h := e.2.1
        simp only [Pi.add_apply]
        omega,
      by
        have h := e.2.2.1
        simp only [Pi.add_apply]
        omega,
      fun i hi => add_nonneg (e.2.2.2.1 i hi) (hnn1 i),
      fun j hj => add_nonneg (e.2.2.2.2 j hj) (hnn2 j)⟩

/-- Multiplication by `P = u(x^4 + y^4 + z^4) + v(x^4 + 2y^4 + 3z^4)` from
`𝒪_{ℙ² × ℙ¹}(a - 4, b - 1)(U_I × V_J)` to `𝒪_{ℙ² × ℙ¹}(a, b)(U_I × V_J)`. -/
noncomputable def ambientMulP (k : Type*) [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2)) :
    AmbientSec k (a - 4) (b - 1) I J →ₗ[k] AmbientSec k a b I J :=
  ambientShift k a b I J ![4, 0, 0] ![1, 0] (by decide) (by decide) (by decide) (by decide) +
    ambientShift k a b I J ![0, 4, 0] ![1, 0] (by decide) (by decide) (by decide) (by decide) +
    ambientShift k a b I J ![0, 0, 4] ![1, 0] (by decide) (by decide) (by decide) (by decide) +
    ambientShift k a b I J ![4, 0, 0] ![0, 1] (by decide) (by decide) (by decide) (by decide) +
    (2 : k) • ambientShift k a b I J ![0, 4, 0] ![0, 1] (by decide) (by decide) (by decide) (by decide) +
    (3 : k) • ambientShift k a b I J ![0, 0, 4] ![0, 1] (by decide) (by decide) (by decide) (by decide)

/-- Sections of `𝒪_X(a, b)` on the affine open `(U_I × V_J) ∩ X`. -/
abbrev SurfaceSec (k : Type*) [Field k] (a b : ℤ)
    (I : Finset (Fin 3)) (J : Finset (Fin 2)) :=
  AmbientSec k a b I J ⧸ LinearMap.range (ambientMulP k a b I J)

/-- Restriction map on `𝒪_X(a, b)` for `I ⊆ I'` and `J ⊆ J'`. -/
noncomputable def surfaceRes (k : Type*) [Field k] (a b : ℤ)
    {I I' : Finset (Fin 3)} {J J' : Finset (Fin 2)} (hI : I ⊆ I') (hJ : J ⊆ J') :
    SurfaceSec k a b I J →ₗ[k] SurfaceSec k a b I' J' :=
  Submodule.mapQ _ _ (ambientRes k a b hI hJ) fun x hx => by
    rcases hx with ⟨y, rfl⟩
    refine ⟨ambientRes k (a - 4) (b - 1) hI hJ y, ?_⟩
    simp only [ambientMulP, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    have hcomm : ∀ (d1 : Fin 3 → ℤ) (d2 : Fin 2 → ℤ)
        (hd1 : d1 0 + d1 1 + d1 2 = 4) (hd2 : d2 0 + d2 1 = 1)
        (hnn1 : ∀ i, 0 ≤ d1 i) (hnn2 : ∀ j, 0 ≤ d2 j),
        ambientShift k a b I' J' d1 d2 hd1 hd2 hnn1 hnn2
          (ambientRes k (a - 4) (b - 1) hI hJ y) =
        ambientRes k a b hI hJ
          (ambientShift k a b I J d1 d2 hd1 hd2 hnn1 hnn2 y) := fun _ _ _ _ _ _ => by
      simp only [ambientRes, ambientShift, Finsupp.lmapDomain_apply]
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    rw [hcomm, hcomm, hcomm, hcomm, hcomm, hcomm]

/-- The three size-2 subsets of `Fin 3` in standard order `{0,1}, {0,2}, {1,2}`. -/
def pair3 : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 2}

/-- The product Čech cochain groups `C^q(𝒰|_X, 𝒪_X(a, b))` for the standard 6-chart affine
open cover `𝒰 = {U_i × V_j}` of `ℙ² × ℙ¹`. -/
def CechGroup (k : Type*) [Field k] (a b : ℤ) : ℕ → Type _
  | 0 => ∀ p : Fin 3 × Fin 2, SurfaceSec k a b {p.1} {p.2}
  | 1 => (∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2}) ×
      (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1})
  | 2 => (∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j}) ×
      (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1})
  | 3 => SurfaceSec k a b {0, 1, 2} {0, 1}
  | _ + 4 => PUnit

noncomputable instance instAddCommGroupCechGroup (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AddCommGroup (CechGroup k a b q)
  | 0 => inferInstanceAs (AddCommGroup (∀ p : Fin 3 × Fin 2, SurfaceSec k a b {p.1} {p.2}))
  | 1 => inferInstanceAs (AddCommGroup
      ((∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2}) ×
        (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1})))
  | 2 => inferInstanceAs (AddCommGroup
      ((∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j}) ×
        (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1})))
  | 3 => inferInstanceAs (AddCommGroup (SurfaceSec k a b {0, 1, 2} {0, 1}))
  | _ + 4 => inferInstanceAs (AddCommGroup PUnit)

noncomputable instance instModuleCechGroup (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, Module k (CechGroup k a b q)
  | 0 => inferInstanceAs (Module k (∀ p : Fin 3 × Fin 2, SurfaceSec k a b {p.1} {p.2}))
  | 1 => inferInstanceAs (Module k
      ((∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2}) ×
        (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1})))
  | 2 => inferInstanceAs (Module k
      ((∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j}) ×
        (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1})))
  | 3 => inferInstanceAs (Module k (SurfaceSec k a b {0, 1, 2} {0, 1}))
  | _ + 4 => inferInstanceAs (Module k PUnit)

/-- Total Čech differential `d^q : C^q(𝒰|_X, 𝒪_X(a, b)) → C^{q+1}(𝒰|_X, 𝒪_X(a, b))`. -/
noncomputable def cechDiff (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, CechGroup k a b q →ₗ[k] CechGroup k a b (q + 1)
  | 0 =>
    let pr0 (q : Fin 3 × Fin 2) : CechGroup k a b 0 →ₗ[k] SurfaceSec k a b {q.1} {q.2} :=
      LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => SurfaceSec k a b {p.1} {p.2}) q
    let dH : CechGroup k a b 0 →ₗ[k]
        (∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2}) :=
      LinearMap.pi fun p => match p.1 with
        | 0 =>
          (surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
              (Finset.Subset.refl _)).comp (pr0 (1, p.2)) -
          (surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
              (Finset.Subset.refl _)).comp (pr0 (0, p.2))
        | 1 =>
          (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
              (Finset.Subset.refl _)).comp (pr0 (2, p.2)) -
          (surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
              (Finset.Subset.refl _)).comp (pr0 (0, p.2))
        | 2 =>
          (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
              (Finset.Subset.refl _)).comp (pr0 (2, p.2)) -
          (surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
              (Finset.Subset.refl _)).comp (pr0 (1, p.2))
    let dV : CechGroup k a b 0 →ₗ[k] (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1}) :=
      LinearMap.pi fun i =>
        (surfaceRes k a b (Finset.Subset.refl _)
            (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp
          (LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => SurfaceSec k a b {p.1} {p.2})
            (i, (1 : Fin 2))) -
        (surfaceRes k a b (Finset.Subset.refl _)
            (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp
          (LinearMap.proj (R := k) (φ := fun p : Fin 3 × Fin 2 => SurfaceSec k a b {p.1} {p.2})
            (i, (0 : Fin 2)))
    LinearMap.prod dH dV
  | 1 =>
    let p1 : CechGroup k a b 1 →ₗ[k]
        (∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2}) :=
      LinearMap.fst k (∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2})
        (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1})
    let p2 : CechGroup k a b 1 →ₗ[k] (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1}) :=
      LinearMap.snd k (∀ p : Fin 3 × Fin 2, SurfaceSec k a b (pair3 p.1) {p.2})
        (∀ i : Fin 3, SurfaceSec k a b {i} {0, 1})
    let dH : CechGroup k a b 1 →ₗ[k] (∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j}) :=
      LinearMap.pi fun j =>
        (surfaceRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((2 : Fin 3), j)).comp p1) -
        (surfaceRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((1 : Fin 3), j)).comp p1) +
        (surfaceRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
            ((LinearMap.proj ((0 : Fin 3), j)).comp p1)
    let dMix : CechGroup k a b 1 →ₗ[k] (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1}) :=
      LinearMap.pi fun i =>
        let vert : CechGroup k a b 1 →ₗ[k] SurfaceSec k a b (pair3 i) {0, 1} :=
          -((surfaceRes k a b (Finset.Subset.refl (pair3 i))
                (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp
                ((LinearMap.proj (i, (1 : Fin 2))).comp p1) -
            (surfaceRes k a b (Finset.Subset.refl (pair3 i))
                (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp
                ((LinearMap.proj (i, (0 : Fin 2))).comp p1))
        let horiz : CechGroup k a b 1 →ₗ[k] SurfaceSec k a b (pair3 i) {0, 1} :=
          match i with
          | 0 =>
            (surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 0)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (1 : Fin 3)).comp p2) -
            (surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 0)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (0 : Fin 3)).comp p2)
          | 1 =>
            (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 1)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (2 : Fin 3)).comp p2) -
            (surfaceRes k a b (by decide : ({0} : Finset (Fin 3)) ⊆ pair3 1)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (0 : Fin 3)).comp p2)
          | 2 =>
            (surfaceRes k a b (by decide : ({2} : Finset (Fin 3)) ⊆ pair3 2)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (2 : Fin 3)).comp p2) -
            (surfaceRes k a b (by decide : ({1} : Finset (Fin 3)) ⊆ pair3 2)
                (Finset.Subset.refl _)).comp ((LinearMap.proj (1 : Fin 3)).comp p2)
        vert + horiz
    LinearMap.prod dH dMix
  | 2 =>
    let p1 : CechGroup k a b 2 →ₗ[k] (∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j}) :=
      LinearMap.fst k (∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j})
        (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1})
    let p2 : CechGroup k a b 2 →ₗ[k] (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1}) :=
      LinearMap.snd k (∀ j : Fin 2, SurfaceSec k a b {0, 1, 2} {j})
        (∀ i : Fin 3, SurfaceSec k a b (pair3 i) {0, 1})
    ((surfaceRes k a b (Finset.Subset.refl _)
        (by decide : ({1} : Finset (Fin 2)) ⊆ {0, 1})).comp ((LinearMap.proj (1 : Fin 2)).comp p1) -
     (surfaceRes k a b (Finset.Subset.refl _)
        (by decide : ({0} : Finset (Fin 2)) ⊆ {0, 1})).comp ((LinearMap.proj (0 : Fin 2)).comp p1)) +
    ((surfaceRes k a b (by decide : pair3 2 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (2 : Fin 3)).comp p2) -
     (surfaceRes k a b (by decide : pair3 1 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (1 : Fin 3)).comp p2) +
     (surfaceRes k a b (by decide : pair3 0 ⊆ {0, 1, 2}) (Finset.Subset.refl _)).comp
        ((LinearMap.proj (0 : Fin 3)).comp p2))
  | _ + 3 => 0

/-- The `q`-th Čech cohomology `H^q(X, 𝒪_X(a, b))` of the surface `X ⊂ ℙ² × ℙ¹`. -/
noncomputable def CechCohomology (k : Type*) [Field k] (a b : ℤ) : ℕ → Type _
  | 0 => LinearMap.ker (cechDiff k a b 0)
  | q + 1 =>
    @HasQuotient.Quotient (LinearMap.ker (cechDiff k a b (q + 1)))
      (Submodule k (LinearMap.ker (cechDiff k a b (q + 1))))
      Submodule.hasQuotient
      ((LinearMap.range (cechDiff k a b q)).comap
        (LinearMap.ker (cechDiff k a b (q + 1))).subtype)

noncomputable instance instAddCommGroupCechCohomology (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, AddCommGroup (CechCohomology k a b q)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (cechDiff k a b 0)))
  | _ + 1 => Submodule.Quotient.addCommGroup _

noncomputable instance instModuleCechCohomology (k : Type*) [Field k] (a b : ℤ) :
    ∀ q : ℕ, Module k (CechCohomology k a b q)
  | 0 => inferInstanceAs (Module k (LinearMap.ker (cechDiff k a b 0)))
  | _ + 1 => Submodule.Quotient.module _

/-- Main theorem (MO 374348): Over any field `k` of characteristic `0`, the bidegree `(4, 1)`
surface `X = V(u(x^4 + y^4 + z^4) + v(x^4 + 2y^4 + 3z^4)) ⊂ ℙ²_k × ℙ¹_k` is:
1. Smooth on every standard affine chart `W_{i,j}` (Jacobian ideal equals `⊤`),
2. Equipped with the very ample line bundle `L = 𝒪_X(1, 1)` (the Segre embedding
   `X ↪ ℙ² × ℙ¹ ↪ ℙ⁵` is a closed immersion on all six standard affine charts),
3. Acyclic in positive degrees for `𝒪_X`: `H^0(X, 𝒪_X) ≃_k k` and `H^q(X, 𝒪_X) = 0` for all
   `q > 0`,
4. Yet `L = 𝒪_X(1, 1)` has nonvanishing first cohomology: `H^1(X, 𝒪_X(1, 1)) ≃_k k`. -/
theorem main :
    ∀ (k : Type*) [Field k] [CharZero k],
      (∀ (i : Fin 3) (j : Fin 2),
        Ideal.span
          ({chartPoly k i j,
            pderiv 0 (chartPoly k i j),
            pderiv 1 (chartPoly k i j),
            pderiv 2 (chartPoly k i j)} : Set (MvPolynomial (Fin 3) k)) = ⊤) ∧
      (∀ (i : Fin 3) (j : Fin 2), Function.Surjective (segreChartHom k i j)) ∧
      Nonempty (CechCohomology k 0 0 0 ≃ₗ[k] k) ∧
      (∀ q : ℕ, 0 < q → Subsingleton (CechCohomology k 0 0 q)) ∧
      Nonempty (CechCohomology k 1 1 1 ≃ₗ[k] k) := by
  sorry

end OMA.S_mo_374348
