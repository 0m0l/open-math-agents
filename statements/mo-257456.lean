import Mathlib

/-!
# Cohomology rings of 3-torus bundles over the circle

Source: https://mathoverflow.net/questions/257456

For any monodromy matrix `A ∈ GL(3, ℤ)`, the 3-torus bundle `E_A` over `S¹` is the mapping torus
`(T³ × [0, 1]) / ((x, 1) ~ (A x, 0))`, an aspherical closed 4-manifold `K(Γ_A, 1)` with fundamental
group `Γ_A = ℤ³ ⋊_A ℤ`. Its singular cohomology ring `H*(E_A; R)` over any commutative ring `R`
(in particular `R = ℤ` and `R = ZMod n`) is canonically isomorphic to the group cohomology ring
`H*(Γ_A; R)` with trivial coefficients.

We give the explicit closed-form graded cohomology ring `Torus3Cohomology A R` directly in terms of
the matrix `A ∈ GL(3, ℤ)` and coefficient ring `R`:
- As a graded `R`-module, `H^k(E_A; R) ≅ ker(Λ^k(A)^T - I) ⊕ coker(Λ^{k-1}(A)^T - I)` for
  `0 ≤ k ≤ 4` (with `coker` absent at `k = 0` and `ker` absent at `k = 4`) and `0` for `k ≥ 5`.
- The cup product on cocycle representatives `(α₁, β₁)` of degree `p` and `(α₂, β₂)` of degree `q`
  is `(α₁ ∧ α₂, β₁ ∧ α₂ + (-1)^p (α₁ ∧ β₂) + cupCorrection(A)(α₁, α₂))`, where the explicit integer
  tensor `cupCorrection A` is computed directly from the Fox-derivative Koszul lift of `A` and
  captures all torsion/Bockstein cup products (such as `α_i²` over `ZMod n`).

`main` states that for every `A : Matrix.GeneralLinearGroup (Fin 3) ℤ` and every commutative ring
`R`, the standard inhomogeneous bar cohomology ring `GroupCohomology (Gamma A) R` is isomorphic as
a unital graded `R`-algebra to `Torus3Cohomology A R` (and confirms non-vacuity of the cocycle
hypotheses for the unit and both cup products).
-/

namespace OMA.S_mo_257456

/-! ### 1. Fundamental group `Γ_A = ℤ³ ⋊_A ℤ` -/

/-- Underlying type of the fundamental group `Γ_A = ℤ³ ⋊_A ℤ` of the 3-torus bundle with
monodromy `A ∈ GL(3, ℤ)`. -/
structure Gamma (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) where
  vec : Fin 3 → ℤ
  turn : ℤ
  deriving DecidableEq

/-- Explicit semidirect multiplication `(v₁, n₁) * (v₂, n₂) = (v₁ + A^{n₁} v₂, n₁ + n₂)`. -/
def gammaMul {A : Matrix.GeneralLinearGroup (Fin 3) ℤ} (x y : Gamma A) : Gamma A :=
  ⟨x.vec + (A ^ x.turn).val.mulVec y.vec, x.turn + y.turn⟩

/-- Explicit identity `(0, 0)` of `Γ_A`. -/
def gammaOne (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Gamma A :=
  ⟨0, 0⟩

/-- Explicit inverse `(v, n)⁻¹ = (-A^{-n} v, -n)` of `Γ_A`. -/
def gammaInv {A : Matrix.GeneralLinearGroup (Fin 3) ℤ} (x : Gamma A) : Gamma A :=
  ⟨-((A ^ (-x.turn)).val.mulVec x.vec), -x.turn⟩

/-! ### 2. Standard inhomogeneous bar cohomology ring `H*(Γ_A; R)` -/

/-- Inhomogeneous bar `k`-cochains on `Γ_A` with trivial coefficients in `R`. -/
abbrev BarCochain (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) (k : ℕ) : Type :=
  (Fin k → Gamma A) → R

/-- Face map `d_i` on a `(k+1)`-tuple of elements of `Γ_A` for `0 ≤ i ≤ k+1`. -/
def barFace {A : Matrix.GeneralLinearGroup (Fin 3) ℤ} {k : ℕ}
    (i : Fin (k + 2)) (xs : Fin (k + 1) → Gamma A) : Fin k → Gamma A :=
  fun j =>
    if j.val + 1 < i.val then
      xs j.castSucc
    else if j.val + 1 = i.val then
      gammaMul (xs j.castSucc) (xs j.succ)
    else
      xs j.succ

/-- Standard inhomogeneous bar coboundary `d^k : C^k(Γ_A; R) →ₗ[R] C^{k+1}(Γ_A; R)` with trivial
action on `R`. -/
def barDiff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    BarCochain A R k →ₗ[R] BarCochain A R (k + 1) where
  toFun f xs :=
    ∑ i : Fin (k + 2), ((-1 : R) ^ i.val) * f (barFace i xs)
  map_add' f g :=
    funext fun xs =>
      Eq.trans
        (Finset.sum_congr rfl fun i _ => mul_add ((-1 : R) ^ i.val) (f (barFace i xs))
          (g (barFace i xs)))
        Finset.sum_add_distrib
  map_smul' r f :=
    funext fun xs =>
      Eq.trans
        (Finset.sum_congr rfl fun i _ => mul_left_comm ((-1 : R) ^ i.val) r (f (barFace i xs)))
        (Finset.mul_sum Finset.univ (fun i : Fin (k + 2) => ((-1 : R) ^ i.val) * f (barFace i xs))
          r).symm

/-- Coboundary submodule in `BarCochain A R k` (`⊥` for `k = 0`, `range (barDiff k)` for `k+1`). -/
def barCoboundaries (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] :
    ∀ k : ℕ, Submodule R (BarCochain A R k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (barDiff A R k)

/-- Group cohomology `H^k(Γ_A; R) = ker(d^k) / (im(d^{k-1}) ∩ ker(d^k))`. -/
abbrev GroupCohomology (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    Type :=
  LinearMap.ker (barDiff A R k) ⧸
    Submodule.comap (LinearMap.ker (barDiff A R k)).subtype (barCoboundaries A R k)

/-- Standard Alexander–Whitney cup product on inhomogeneous bar cochains. -/
def barCup (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (p q : ℕ)
    (f : BarCochain A R p) (g : BarCochain A R q) : BarCochain A R (p + q) :=
  fun xs => f (fun i => xs (Fin.castAdd q i)) * g (fun j => xs (Fin.natAdd p j))

/-- The constant unit `0`-cochain `1 ∈ C^0(Γ_A; R)`. -/
def barOne (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] :
    BarCochain A R 0 :=
  fun _ => 1

/-! ### 3. Exterior algebra basis and closed-form cohomology modules -/

/-- Basis elements `{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃}` of the exterior algebra `Λ*(ℤ³)`. -/
inductive KIdx : Type
  | e0 | e1 | e2 | e3 | e12 | e13 | e23 | e123
  deriving DecidableEq

/-- Exterior degree of a basis element of `Λ*(ℤ³)`. -/
def KIdx.deg : KIdx → ℕ
  | .e0 => 0
  | .e1 | .e2 | .e3 => 1
  | .e12 | .e13 | .e23 => 2
  | .e123 => 3

/-- Degree-`k` basis subtype of `Λ^k(ℤ³)`. -/
abbrev KIdxDeg (k : ℕ) : Type := { s : KIdx // s.deg = k }

/-- `Fintype` instance on `KIdx` via the explicit 8-element finset. -/
instance instFintypeKIdx : Fintype KIdx where
  elems := {.e0, .e1, .e2, .e3, .e12, .e13, .e23, .e123}
  complete x :=
    KIdx.casesOn x
      (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_self _ _)))))))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))))

/-- Matrix entry `(Λ*(A))_{r, c}` of the exterior powers of `A ∈ GL(3, ℤ)` on `KIdx`. -/
def extMatEntry (A : Matrix (Fin 3) (Fin 3) ℤ) : KIdx → KIdx → ℤ
  | .e0, .e0 => 1
  | .e1, .e1 => A 0 0
  | .e1, .e2 => A 0 1
  | .e1, .e3 => A 0 2
  | .e2, .e1 => A 1 0
  | .e2, .e2 => A 1 1
  | .e2, .e3 => A 1 2
  | .e3, .e1 => A 2 0
  | .e3, .e2 => A 2 1
  | .e3, .e3 => A 2 2
  | .e12, .e12 => A 0 0 * A 1 1 - A 0 1 * A 1 0
  | .e12, .e13 => A 0 0 * A 1 2 - A 0 2 * A 1 0
  | .e12, .e23 => A 0 1 * A 1 2 - A 0 2 * A 1 1
  | .e13, .e12 => A 0 0 * A 2 1 - A 0 1 * A 2 0
  | .e13, .e13 => A 0 0 * A 2 2 - A 0 2 * A 2 0
  | .e13, .e23 => A 0 1 * A 2 2 - A 0 2 * A 2 1
  | .e23, .e12 => A 1 0 * A 2 1 - A 1 1 * A 2 0
  | .e23, .e13 => A 1 0 * A 2 2 - A 1 2 * A 2 0
  | .e23, .e23 => A 1 1 * A 2 2 - A 1 2 * A 2 1
  | .e123, .e123 =>
      A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)
  | _, _ => 0

/-- Degree-`k` dual monodromy difference operator `(Λ^k(A)^T - I)`. -/
def extDiff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ) :
    (KIdxDeg k → R) →ₗ[R] (KIdxDeg k → R) :=
  Matrix.mulVecLin (Matrix.of fun c r : KIdxDeg k =>
    ((extMatEntry A.val r.1 c.1 : ℤ) : R) - (if c = r then 1 else 0))

/-- Index type for the `τ`-component of degree `k` (`Empty` for `k = 0`, `KIdxDeg (k-1)` else). -/
def TauIdx : ℕ → Type
  | 0 => Empty
  | k + 1 => KIdxDeg k

/-- Difference operator `(Λ^{k-1}(A)^T - I)` on the `τ`-component of degree `k`. -/
def tauDiff (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] :
    ∀ k : ℕ, (TauIdx k → R) →ₗ[R] (TauIdx k → R)
  | 0 => 0
  | k + 1 => extDiff A R k

/-- Explicit closed-form cohomology `R`-module in degree `k` of the 3-torus bundle `E_A`:
`ker(Λ^k(A)^T - I) ⊕ coker(Λ^{k-1}(A)^T - I)`. -/
abbrev Torus3Cohomology (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R]
    (k : ℕ) : Type :=
  LinearMap.ker (extDiff A R k) × ((TauIdx k → R) ⧸ LinearMap.range (tauDiff A R k))

/-- Explicit cochain representative `(α, β)` in degree `k` for `Torus3Cohomology A R k`. -/
abbrev Torus3Cochain (R : Type) (k : ℕ) : Type :=
  (KIdxDeg k → R) × (TauIdx k → R)

/-- Quotient map from a cocycle representative `(α, β)` into `Torus3Cohomology A R k`. -/
def torus3Class (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (k : ℕ)
    (u : Torus3Cochain R k) (hu : extDiff A R k u.1 = 0) : Torus3Cohomology A R k :=
  (⟨u.1, hu⟩, Submodule.Quotient.mk u.2)

/-- Raw unit cochain representative `(1, 0)` in degree `0`. -/
def torus3OneRaw (R : Type) [CommRing R] : Torus3Cochain R 0 :=
  (fun _ => 1, Empty.elim)

/-! ### 4. Explicit Fox-derivative cup-product correction tensor `cupCorrection A` -/

noncomputable section

/-- Laurent polynomial ring `ℤ[ℤ³]` represented as finitely supported functions `ℤ³ →₀ ℤ`. -/
abbrev Z3Poly : Type := (Fin 3 → ℤ) →₀ ℤ

/-- Standard basis vector `e_i ∈ ℤ³`. -/
def stdVec (i : Fin 3) : Fin 3 → ℤ := Pi.single i 1

/-- Monomial `x^m ∈ ℤ[ℤ³]`. -/
def z3Mono (m : Fin 3 → ℤ) : Z3Poly := Finsupp.single m (1 : ℤ)

/-- Constant polynomial `1 ∈ ℤ[ℤ³]`. -/
def z3One : Z3Poly := Finsupp.single (0 : Fin 3 → ℤ) (1 : ℤ)

/-- Multiplication in `ℤ[ℤ³]`. -/
def z3Mul (p q : Z3Poly) : Z3Poly :=
  p.sum fun m₁ c₁ => q.sum fun m₂ c₂ => Finsupp.single (m₁ + m₂) (c₁ * c₂)

/-- Fox derivative `Q(x_i, n) = (x_i^n - 1) / (x_i - 1) ∈ ℤ[ℤ³]`. -/
def foxQ (i : Fin 3) (n : ℤ) : Z3Poly :=
  if 0 ≤ n then
    ∑ k ∈ Finset.range n.toNat, Finsupp.single ((k : ℤ) • stdVec i) (1 : ℤ)
  else
    - ∑ k ∈ Finset.range (-n).toNat, Finsupp.single (-((k + 1 : ℤ) • stdVec i)) (1 : ℤ)

/-- Apply `A ∈ M₃(ℤ)` to the exponents of a Laurent polynomial in `ℤ[ℤ³]`. -/
def mapAPoly (A : Matrix (Fin 3) (Fin 3) ℤ) (p : Z3Poly) : Z3Poly :=
  p.sum fun m c => Finsupp.single (A.mulVec m) c

/-- Koszul chain in `K_*(ℤ³) = ℤ[ℤ³] ⊗ Λ*(ℤ³)`. -/
abbrev KChain : Type := KIdx → Z3Poly

/-- Tensor Koszul chain in `K_*(ℤ³) ⊗_ℤ K_*(ℤ³)`. -/
abbrev KKChain : Type := (KIdx × KIdx) → ((Fin 3 → ℤ) × (Fin 3 → ℤ) →₀ ℤ)

/-- Koszul boundary `∂_K(e_s)` on basis elements `s : KIdx`. -/
def dKBasis : KIdx → KChain
  | .e0 => 0
  | .e1 => fun t => if t = .e0 then z3Mono (stdVec 0) - z3One else 0
  | .e2 => fun t => if t = .e0 then z3Mono (stdVec 1) - z3One else 0
  | .e3 => fun t => if t = .e0 then z3Mono (stdVec 2) - z3One else 0
  | .e12 => fun t =>
      if t = .e2 then z3Mono (stdVec 0) - z3One
      else if t = .e1 then -(z3Mono (stdVec 1) - z3One) else 0
  | .e13 => fun t =>
      if t = .e3 then z3Mono (stdVec 0) - z3One
      else if t = .e1 then -(z3Mono (stdVec 2) - z3One) else 0
  | .e23 => fun t =>
      if t = .e3 then z3Mono (stdVec 1) - z3One
      else if t = .e2 then -(z3Mono (stdVec 2) - z3One) else 0
  | .e123 => fun t =>
      if t = .e23 then z3Mono (stdVec 0) - z3One
      else if t = .e13 then -(z3Mono (stdVec 1) - z3One)
      else if t = .e12 then z3Mono (stdVec 2) - z3One else 0

/-- Koszul boundary `∂_K : KChain → KChain`. -/
def dK (u : KChain) : KChain :=
  fun t => ∑ s : KIdx, z3Mul (u s) (dKBasis s t)

/-- Contracting homotopy `s_K` on a single monomial `x^m e_s`. -/
def sKMono (m : Fin 3 → ℤ) (c : ℤ) : KIdx → KChain
  | .e0 => fun t =>
      if t = .e1 then
        c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))
      else if t = .e2 then
        c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2))
      else if t = .e3 then
        c • foxQ 2 (m 2)
      else 0
  | .e1 => 0
  | .e2 => fun t =>
      if t = .e12 then c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) else 0
  | .e3 => fun t =>
      if t = .e13 then c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2))
      else if t = .e23 then c • z3Mul (foxQ 1 (m 1)) (z3Mono (m 2 • stdVec 2)) else 0
  | .e12 | .e13 => 0
  | .e23 => fun t =>
      if t = .e123 then c • z3Mul (foxQ 0 (m 0)) (z3Mono (m 1 • stdVec 1 + m 2 • stdVec 2)) else 0
  | .e123 => 0

/-- Contracting homotopy `s_K : KChain → KChain`. -/
def sK (u : KChain) : KChain :=
  fun t => ∑ s : KIdx, (u s).sum fun m c => sKMono m c s t

/-- Exterior shuffle coefficient `sgn(I, J)` when `I ⊔ J = S`, else `0`. -/
def shuffleCoeff : KIdx → KIdx → KIdx → ℤ
  | .e0, .e0, .e0 => 1
  | .e1, .e0, .e1 | .e1, .e1, .e0 => 1
  | .e2, .e0, .e2 | .e2, .e2, .e0 => 1
  | .e3, .e0, .e3 | .e3, .e3, .e0 => 1
  | .e12, .e0, .e12 | .e12, .e1, .e2 | .e12, .e12, .e0 => 1
  | .e12, .e2, .e1 => -1
  | .e13, .e0, .e13 | .e13, .e1, .e3 | .e13, .e13, .e0 => 1
  | .e13, .e3, .e1 => -1
  | .e23, .e0, .e23 | .e23, .e2, .e3 | .e23, .e23, .e0 => 1
  | .e23, .e3, .e2 => -1
  | .e123, .e0, .e123 | .e123, .e1, .e23 | .e123, .e3, .e12
  | .e123, .e12, .e3 | .e123, .e23, .e1 | .e123, .e123, .e0 => 1
  | .e123, .e2, .e13 | .e123, .e13, .e2 => -1
  | _, _, _ => 0

/-- Indicator vector `m_I ∈ {0, 1}³` of a basis element `I : KIdx`. -/
def idxVec : KIdx → (Fin 3 → ℤ)
  | .e0 => 0
  | .e1 => stdVec 0
  | .e2 => stdVec 1
  | .e3 => stdVec 2
  | .e12 => stdVec 0 + stdVec 1
  | .e13 => stdVec 0 + stdVec 2
  | .e23 => stdVec 1 + stdVec 2
  | .e123 => stdVec 0 + stdVec 1 + stdVec 2

/-- Cubical diagonal `Δ_K : KChain → KKChain`. -/
def deltaK (u : KChain) : KKChain :=
  fun ⟨s₁, s₂⟩ =>
    ∑ s : KIdx,
      if shuffleCoeff s s₁ s₂ = 0 then 0
      else (u s).sum fun m c =>
        Finsupp.single (m, m + idxVec s₁) (c * shuffleCoeff s s₁ s₂)

/-- Tensor contracting homotopy `s_{K ⊗ K} : KKChain → KKChain`. -/
def sKK (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    (∑ s₁ : KIdx, (w (s₁, t₂)).sum fun ⟨m₁, m₂⟩ c =>
      (sKMono m₁ c s₁ t₁).sum fun nm₁ nc => Finsupp.single (nm₁, m₂) nc) +
    if t₁ = .e0 then
      ∑ s₂ : KIdx, (w (.e0, s₂)).sum fun ⟨_, m₂⟩ c =>
        (sKMono m₂ c s₂ t₂).sum fun nm₂ nc => Finsupp.single (0, nm₂) nc
    else 0

/-- Helper: evaluate a `KIdx → KChain` basis map `A`-semilinearly on a `KChain`. -/
def evalSemiK (A : Matrix (Fin 3) (Fin 3) ℤ) (f : KIdx → KChain) (u : KChain) : KChain :=
  fun t => ∑ s : KIdx, z3Mul (mapAPoly A (u s)) (f s t)

/-- Degree-by-degree `A`-semilinear Koszul lift `Ã : KIdx → KChain`. -/
def koszulLift1 (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KChain :=
  match s with
  | .e0 => fun t => if t = .e0 then z3One else 0
  | .e1 | .e2 | .e3 => sK (evalSemiK A (fun _ t => if t = .e0 then z3One else 0) (dKBasis s))
  | _ => 0

def koszulLift2 (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KChain :=
  match s with
  | .e12 | .e13 | .e23 => sK (evalSemiK A (koszulLift1 A) (dKBasis s))
  | _ => koszulLift1 A s

def koszulLift (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KChain :=
  match s with
  | .e123 => sK (evalSemiK A (koszulLift2 A) (dKBasis .e123))
  | _ => koszulLift2 A s

/-- Evaluate `Ã ⊗ Ã` on a `KKChain`. -/
def evalLiftTensor (A : Matrix (Fin 3) (Fin 3) ℤ) (w : KKChain) : KKChain :=
  fun ⟨t₁, t₂⟩ =>
    ∑ p : KIdx × KIdx, (w p).sum fun ⟨m₁, m₂⟩ c =>
      (z3Mul (mapAPoly A (z3Mono m₁)) (koszulLift A p.1 t₁)).sum fun nm₁ c₁ =>
        (z3Mul (mapAPoly A (z3Mono m₂)) (koszulLift A p.2 t₂)).sum fun nm₂ c₂ =>
          Finsupp.single (nm₁, nm₂) (c * c₁ * c₂)

/-- Evaluate a `KIdx → KKChain` basis map `A`-semilinearly on a `KChain`. -/
def evalSemiKK (A : Matrix (Fin 3) (Fin 3) ℤ) (h : KIdx → KKChain) (u : KChain) : KKChain :=
  fun p =>
    ∑ s : KIdx, (u s).sum fun m c =>
      (h s p).sum fun ⟨m₁, m₂⟩ hc =>
        Finsupp.single (A.mulVec m + m₁, A.mulVec m + m₂) (c * hc)

/-- Degree-by-degree `A`-semilinear diagonal homotopy `H : KIdx → KKChain`. -/
def koszulHom1 (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KKChain :=
  match s with
  | .e1 | .e2 | .e3 =>
      sKK (deltaK (koszulLift A s) -
        evalLiftTensor A (deltaK (fun t => if t = s then z3One else 0)))
  | _ => 0

def koszulHom2 (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KKChain :=
  match s with
  | .e12 | .e13 | .e23 =>
      sKK (deltaK (koszulLift A s) -
        evalLiftTensor A (deltaK (fun t => if t = s then z3One else 0)) -
        evalSemiKK A (koszulHom1 A) (dKBasis s))
  | _ => koszulHom1 A s

def koszulHom (A : Matrix (Fin 3) (Fin 3) ℤ) (s : KIdx) : KKChain :=
  match s with
  | .e123 =>
      sKK (deltaK (koszulLift A .e123) -
        evalLiftTensor A (deltaK (fun t => if t = .e123 then z3One else 0)) -
        evalSemiKK A (koszulHom2 A) (dKBasis .e123))
  | _ => koszulHom2 A s

/-- Augmented integer cup-product correction tensor `Hbar(A)(s, s₁, s₂) ∈ ℤ`. -/
def cupCorrection (A : Matrix (Fin 3) (Fin 3) ℤ) (s s₁ s₂ : KIdx) : ℤ :=
  (koszulHom A s (s₁, s₂)).sum fun _ c => c

/-- Exterior wedge product of degree-`p` and degree-`q` cochains on `Λ*(ℤ³)`. -/
def extWedge (R : Type) [CommRing R] {p q : ℕ}
    (α : KIdxDeg p → R) (β : KIdxDeg q → R) : KIdxDeg (p + q) → R :=
  fun s => ∑ i : KIdxDeg p, ∑ j : KIdxDeg q,
    ((shuffleCoeff s.1 i.1 j.1 : ℤ) : R) * α i * β j

/-- Helper: lift `β : TauIdx k → R` to `KIdx → R` (supported on degree `k - 1`). -/
def tauEval (R : Type) [CommRing R] : ∀ (k : ℕ), (TauIdx k → R) → KIdx → R
  | 0, _, _ => 0
  | k + 1, β, s => if h : s.deg = k then β ⟨s, h⟩ else 0

/-- Helper: lift `α : KIdxDeg k → R` to `KIdx → R` (supported on degree `k`). -/
def degEval (R : Type) [CommRing R] (k : ℕ) (α : KIdxDeg k → R) (s : KIdx) : R :=
  if h : s.deg = k then α ⟨s, h⟩ else 0

/-- Explicit closed-form cup product on cochain representatives of `Torus3Cohomology A R`:
- fiber component: `α₁ ∧ α₂`,
- `τ`-component (for `p + q = r + 1`):
  `(β₁ ∧ α₂) + (-1)^p (α₁ ∧ β₂) + cupCorrection(A)(α₁, α₂)`. -/
def torus3CupRaw (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R] (p q : ℕ)
    (u : Torus3Cochain R p) (v : Torus3Cochain R q) : Torus3Cochain R (p + q) :=
  (extWedge R u.1 v.1,
    match p + q with
    | 0 => Empty.elim
    | _ + 1 => fun s =>
        (∑ i : KIdx, ∑ j : KIdx,
          ((shuffleCoeff s.1 i j : ℤ) : R) *
            (tauEval R p u.2 i * degEval R q v.1 j +
              ((-1 : R) ^ p) * degEval R p u.1 i * tauEval R q v.2 j)) +
        ∑ i : KIdxDeg p, ∑ j : KIdxDeg q,
          ((cupCorrection A.val s.1 i.1 j.1 : ℤ) : R) * u.1 i * v.1 j)

/-- Main theorem for MO 257456: for every monodromy matrix `A ∈ GL(3, ℤ)` and every commutative
ring `R` (in particular `R = ℤ` and `R = ZMod n`), the group cohomology ring `H*(Γ_A; R)` of the
3-torus bundle over `S¹` is isomorphic as a unital graded `R`-algebra to the explicit closed-form
graded ring `Torus3Cohomology A R` with cup product `torus3CupRaw A R`. -/
theorem main :
    ∀ (A : Matrix.GeneralLinearGroup (Fin 3) ℤ) (R : Type) [CommRing R],
      barDiff A R 0 (barOne A R) = 0 ∧
      extDiff A R 0 (torus3OneRaw R).1 = 0 ∧
      (∀ (p q : ℕ) (x : BarCochain A R p) (y : BarCochain A R q),
        barDiff A R p x = 0 → barDiff A R q y = 0 →
        barDiff A R (p + q) (barCup A R p q x y) = 0) ∧
      (∀ (p q : ℕ) (u : Torus3Cochain R p) (v : Torus3Cochain R q),
        extDiff A R p u.1 = 0 → extDiff A R q v.1 = 0 →
        extDiff A R (p + q) (torus3CupRaw A R p q u v).1 = 0) ∧
      ∃ (e : ∀ k : ℕ, GroupCohomology A R k ≃ₗ[R] Torus3Cohomology A R k),
        (∀ (h1 : barDiff A R 0 (barOne A R) = 0)
           (h1' : extDiff A R 0 (torus3OneRaw R).1 = 0),
          e 0 (Submodule.Quotient.mk ⟨barOne A R, h1⟩) =
            torus3Class A R 0 (torus3OneRaw R) h1') ∧
        (∀ (p q : ℕ)
           (x : BarCochain A R p) (y : BarCochain A R q)
           (hx : barDiff A R p x = 0) (hy : barDiff A R q y = 0)
           (hxy : barDiff A R (p + q) (barCup A R p q x y) = 0)
           (u : Torus3Cochain R p) (v : Torus3Cochain R q)
           (hu : extDiff A R p u.1 = 0) (hv : extDiff A R q v.1 = 0)
           (huv : extDiff A R (p + q) (torus3CupRaw A R p q u v).1 = 0),
          e p (Submodule.Quotient.mk ⟨x, hx⟩) = torus3Class A R p u hu →
          e q (Submodule.Quotient.mk ⟨y, hy⟩) = torus3Class A R q v hv →
          e (p + q) (Submodule.Quotient.mk ⟨barCup A R p q x y, hxy⟩) =
            torus3Class A R (p + q) (torus3CupRaw A R p q u v) huv) := by
  sorry

end

end OMA.S_mo_257456
