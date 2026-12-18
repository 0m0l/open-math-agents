import Mathlib

/-!
# Capelli determinant equals the Duflo image of the standard determinant

Source: https://mathoverflow.net/questions/92348
Reference: A. Chervov, *Decomplexification of the Capelli identities and holomorphic factorization*,
arXiv:1203.5759, Proposition 1 (p. 12).

Let `K` be a field of characteristic `0` and let `gl_n(K)` be the general linear Lie algebra of
`n × n` matrices over `K` with commutator bracket `[A, B] = A B - B A` and standard basis
`E_{ij}` (`Matrix.single i j 1`).

1. In the symmetric algebra `S(gl_n(K)) ≅ K[E_{ij}]` (`MvPolynomial (Fin n × Fin n) K`), let
   `det(E)` be the standard commutative determinant of the `n × n` matrix of generators `(E_{ij})`.
2. Let `Duflo : S(gl_n(K)) → U(gl_n(K))` be the Duflo map `I_PBW ∘ j^{1/2}(∂)`, where:
   - `j(Y) = det_{gl_n}(sinh(ad(Y)/2) / (ad(Y)/2))` as a formal power series in the coordinates
     `Y_{ij}`,
   - `j^{1/2}(Y)` is its unique formal square root with constant term `1`,
   - `j^{1/2}(∂)` is the corresponding constant-coefficient differential operator on `K[E_{ij}]`,
   - `I_PBW : S(gl_n(K)) → U(gl_n(K))` is the Poincaré–Birkhoff–Witt symmetrization map.
3. In the universal enveloping algebra `U(gl_n(K))`, let
   `det^{col}(E + diag((n-1)/2, (n-3)/2, ..., -(n-1)/2))`
   be the column-ordered Capelli determinant (where entries from the first column appear first,
   second column second, and so on).

`theorem main` asserts that for every field `K` of characteristic `0` and every `n : ℕ`,
`Duflo(det(E)) = det^{col}(E + diag((n-1)/2, (n-3)/2, ..., -(n-1)/2))` in `U(gl_n(K))`.
-/

namespace OMA.S_mo_92348

universe u

/-- The general linear Lie algebra `gl_n(K)` of `n × n` matrices over `K` with commutator
bracket `[A, B] = A * B - B * A`. -/
def gl (K : Type u) (n : ℕ) : Type u :=
  Matrix (Fin n) (Fin n) K

instance instAddCommGroupGl (K : Type u) [CommRing K] (n : ℕ) : AddCommGroup (gl K n) :=
  inferInstanceAs (AddCommGroup (Matrix (Fin n) (Fin n) K))

instance instModuleGl (K : Type u) [CommRing K] (n : ℕ) : Module K (gl K n) :=
  inferInstanceAs (Module K (Matrix (Fin n) (Fin n) K))

instance instLieRingGl (K : Type u) [CommRing K] (n : ℕ) : LieRing (gl K n) :=
  @LieRing.ofAssociativeRing (Matrix (Fin n) (Fin n) K) inferInstance

instance instLieAlgebraGl (K : Type u) [CommRing K] (n : ℕ) : LieAlgebra K (gl K n) :=
  letI : LieRing (Matrix (Fin n) (Fin n) K) := LieRing.ofAssociativeRing
  LieAlgebra.ofAssociativeAlgebra (A := Matrix (Fin n) (Fin n) K) (R := K)

/-- The standard matrix unit `E_{ij} ∈ gl_n(K)` with `1` in position `(i, j)` and `0` elsewhere. -/
def E (K : Type u) [CommRing K] {n : ℕ} (i j : Fin n) : gl K n :=
  Matrix.single i j (1 : K)

/-- The standard commutative determinant `det(E) ∈ S(gl_n(K)) = MvPolynomial (Fin n × Fin n) K`. -/
noncomputable def commDet (K : Type u) [CommRing K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) K :=
  Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (R := K) (i, j))

/-- The column-ordered determinant `det^{col}(M)` of an `n × n` matrix `M` over a (possibly
noncommutative) ring `R`:
`∑ σ ∈ S_n, sgn(σ) • (M_{σ(0), 0} * M_{σ(1), 1} * ... * M_{σ(n-1), n-1})`. -/
def colDet {R : Type*} [Ring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n),
    (Equiv.Perm.sign σ : ℤ) • ((List.finRange n).map fun j => M (σ j) j).prod

/-- The shifted Capelli matrix `E + diag((n-1)/2, (n-3)/2, ..., -(n-1)/2)` with entries in
`U(gl_n(K))`. -/
noncomputable def capelliMatrix (K : Type u) [Field K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (UniversalEnvelopingAlgebra K (gl K n)) :=
  Matrix.of fun i j =>
    UniversalEnvelopingAlgebra.ι K (E K i j) +
      if i = j then
        algebraMap K (UniversalEnvelopingAlgebra K (gl K n)) (((n : K) - 1) / 2 - (i : K))
      else 0

/-- The Capelli determinant `det^{col}(E + diag((n-1)/2, ..., -(n-1)/2)) ∈ U(gl_n(K))`. -/
noncomputable def capelliDet (K : Type u) [Field K] (n : ℕ) :
    UniversalEnvelopingAlgebra K (gl K n) :=
  colDet (capelliMatrix K n)

/-- Multi-index factorial `∏ a ∈ d.support, (d a)!`. -/
def multiFactorial {ι : Type*} (d : ι →₀ ℕ) : ℕ :=
  ∏ a ∈ d.support, (d a).factorial

/-- The total degree `∑ a ∈ d.support, d a` of a multi-index `d`. -/
def multiDegree {ι : Type*} (d : ι →₀ ℕ) : ℕ :=
  d.sum fun _ k => k

/-- The multi-index counting occurrences of each element in a finite tuple `f : Fin m → ι`. -/
noncomputable def tupleMultiIndex {ι : Type*} [DecidableEq ι] {m : ℕ} (f : Fin m → ι) : ι →₀ ℕ :=
  ∑ r : Fin m, Finsupp.single (f r) 1

/-- The PBW symmetrization of a monomial `X^d` in `U(gl_n(K))`:
`(∏ a, (d a)!) / (|d|!) • ∑_{f : Fin |d| → Fin n × Fin n, count(f) = d} ∏_r ι(E_{f(r)})`,
which equals `(1 / |d|!) ∑_{σ ∈ S_{|d|}} ∏_r ι(E_{L(σ(r))})` for any listing `L` of `d`. -/
noncomputable def pbwMonomial (K : Type u) [Field K] (n : ℕ) (d : (Fin n × Fin n) →₀ ℕ) :
    UniversalEnvelopingAlgebra K (gl K n) :=
  let m := multiDegree d
  (((multiFactorial d : K) / (m.factorial : K))) •
    ∑ f ∈ (Finset.univ : Finset (Fin m → Fin n × Fin n)).filter
        (fun f => tupleMultiIndex f = d),
      ((List.finRange m).map fun r =>
        UniversalEnvelopingAlgebra.ι K (E K (f r).1 (f r).2)).prod

/-- The PBW symmetrization map `I_PBW : S(gl_n(K)) →ₗ[K] U(gl_n(K))`. -/
noncomputable def pbwSymmetrize (K : Type u) [Field K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) K →ₗ[K] UniversalEnvelopingAlgebra K (gl K n) where
  toFun p := ∑ d ∈ p.support, MvPolynomial.coeff d p • pbwMonomial K n d
  map_add' p q := by
    classical
    have hp : ∑ d ∈ p.support, MvPolynomial.coeff d p • pbwMonomial K n d =
        ∑ d ∈ p.support ∪ q.support, MvPolynomial.coeff d p • pbwMonomial K n d :=
      Finset.sum_subset Finset.subset_union_left (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul])
    have hq : ∑ d ∈ q.support, MvPolynomial.coeff d q • pbwMonomial K n d =
        ∑ d ∈ p.support ∪ q.support, MvPolynomial.coeff d q • pbwMonomial K n d :=
      Finset.sum_subset Finset.subset_union_right (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul])
    have hpq : ∑ d ∈ (p + q).support, MvPolynomial.coeff d (p + q) • pbwMonomial K n d =
        ∑ d ∈ p.support ∪ q.support, MvPolynomial.coeff d (p + q) • pbwMonomial K n d :=
      Finset.sum_subset MvPolynomial.support_add (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul])
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c p := by
    classical
    have hcp : ∑ d ∈ (c • p).support, MvPolynomial.coeff d (c • p) • pbwMonomial K n d =
        ∑ d ∈ p.support, MvPolynomial.coeff d (c • p) • pbwMonomial K n d :=
      Finset.sum_subset MvPolynomial.support_smul (fun d _ hd => by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul])
    rw [hcp, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- The matrix of `ad(Y)` acting on `gl_n` in the standard basis `{E_{ij}}`, with entries in
`MvPolynomial (Fin n × Fin n) K`:
`(ad(Y) E_{kl})_{ij} = (Y E_{kl} - E_{kl} Y)_{ij} = δ_{jl} Y_{ik} - δ_{ik} Y_{lj}`. -/
noncomputable def adMat (K : Type u) [CommRing K] (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun p q =>
    (if p.2 = q.2 then MvPolynomial.X (R := K) (p.1, q.1) else 0) -
      (if p.1 = q.1 then MvPolynomial.X (R := K) (q.2, p.2) else 0)

/-- The matrix of formal power series `sinh(ad(Y)/2) / (ad(Y)/2) = ∑_{m ≥ 0} (ad(Y))^{2m} / ((2m+1)! 4^m)`.
Because the entries of `(ad(Y))^{2m}` are homogeneous of degree `2m`, the coefficient of any
multi-index `d` receives a contribution only when `|d| = 2m`. -/
noncomputable def sinhAdOverAd (K : Type u) [Field K] (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPowerSeries (Fin n × Fin n) K) :=
  Matrix.of fun p q =>
    fun d =>
      let m := multiDegree d
      if m % 2 = 0 then
        ((1 : K) / (((m + 1).factorial : K) * (2 : K) ^ m)) *
          MvPolynomial.coeff d (((adMat K n) ^ m) p q)
      else 0

/-- The Duflo determinant series `j(Y) = det_{gl_n}(sinh(ad(Y)/2) / (ad(Y)/2))`. -/
noncomputable def dufloJ (K : Type u) [Field K] (n : ℕ) :
    MvPowerSeries (Fin n × Fin n) K :=
  Matrix.det (sinhAdOverAd K n)

/-- The formal square root `j^{1/2}(Y) = (1 + (j(Y) - 1))^{1/2}` with constant term `1`. -/
noncomputable def dufloJHalf (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    MvPowerSeries (Fin n × Fin n) K :=
  PowerSeries.subst (dufloJ K n - 1) (PowerSeries.binomialSeries K (1 / 2 : ℚ))

/-- Action of a formal power series `F(Y) = ∑_α c_α Y^α` as a constant-coefficient differential
operator `F(∂)` on `MvPolynomial ι K`, sending `X^β ↦ ∑_{α ≤ β} c_α (β! / (β - α)!) X^{β - α}`. -/
noncomputable def applyPowerSeriesDiff {ι : Type*} [DecidableEq ι] {K : Type u} [Field K]
    (F : MvPowerSeries ι K) : MvPolynomial ι K →ₗ[K] MvPolynomial ι K where
  toFun p :=
    ∑ β ∈ p.support,
      MvPolynomial.coeff β p •
        ∑ α ∈ Finset.Iic β,
          (MvPowerSeries.coeff α F * ((multiFactorial β : K) / (multiFactorial (β - α) : K))) •
            MvPolynomial.monomial (β - α) (1 : K)
  map_add' p q := by
    classical
    let term : (ι →₀ ℕ) → MvPolynomial ι K := fun β =>
      ∑ α ∈ Finset.Iic β,
        (MvPowerSeries.coeff α F * ((multiFactorial β : K) / (multiFactorial (β - α) : K))) •
          MvPolynomial.monomial (β - α) (1 : K)
    have hp : ∑ β ∈ p.support, MvPolynomial.coeff β p • term β =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β p • term β :=
      Finset.sum_subset Finset.subset_union_left (fun β _ hβ => by
        rw [MvPolynomial.notMem_support_iff.mp hβ, zero_smul])
    have hq : ∑ β ∈ q.support, MvPolynomial.coeff β q • term β =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β q • term β :=
      Finset.sum_subset Finset.subset_union_right (fun β _ hβ => by
        rw [MvPolynomial.notMem_support_iff.mp hβ, zero_smul])
    have hpq : ∑ β ∈ (p + q).support, MvPolynomial.coeff β (p + q) • term β =
        ∑ β ∈ p.support ∪ q.support, MvPolynomial.coeff β (p + q) • term β :=
      Finset.sum_subset MvPolynomial.support_add (fun β _ hβ => by
        rw [MvPolynomial.notMem_support_iff.mp hβ, zero_smul])
    change ∑ β ∈ (p + q).support, MvPolynomial.coeff β (p + q) • term β =
      (∑ β ∈ p.support, MvPolynomial.coeff β p • term β) +
      (∑ β ∈ q.support, MvPolynomial.coeff β q • term β)
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.coeff_add, add_smul]
  map_smul' c p := by
    classical
    let term : (ι →₀ ℕ) → MvPolynomial ι K := fun β =>
      ∑ α ∈ Finset.Iic β,
        (MvPowerSeries.coeff α F * ((multiFactorial β : K) / (multiFactorial (β - α) : K))) •
          MvPolynomial.monomial (β - α) (1 : K)
    have hcp : ∑ β ∈ (c • p).support, MvPolynomial.coeff β (c • p) • term β =
        ∑ β ∈ p.support, MvPolynomial.coeff β (c • p) • term β :=
      Finset.sum_subset MvPolynomial.support_smul (fun β _ hβ => by
        rw [MvPolynomial.notMem_support_iff.mp hβ, zero_smul])
    change ∑ β ∈ (c • p).support, MvPolynomial.coeff β (c • p) • term β =
      c • ∑ β ∈ p.support, MvPolynomial.coeff β p • term β
    rw [hcp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- The Duflo map `I_PBW ∘ j^{1/2}(∂) : S(gl_n(K)) →ₗ[K] U(gl_n(K))`. -/
noncomputable def dufloMap (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) K →ₗ[K] UniversalEnvelopingAlgebra K (gl K n) :=
  (pbwSymmetrize K n).comp (applyPowerSeriesDiff (dufloJHalf K n))

theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ),
      dufloMap K n (commDet K n) = capelliDet K n := by
  sorry

end OMA.S_mo_92348
