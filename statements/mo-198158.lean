import Mathlib

/-!
# How far finiteness dimension can be from edges? Example for `f_m(S/I) ≥ depth S/I + 2`

Source: https://mathoverflow.net/questions/198158

Let `(R, m)` be a commutative unital Noetherian local ring, `J` an ideal of `R`, and `M` a
finitely generated `R`-module with `dim M > 0`. The finiteness dimension
`f_J(M) = inf { i : H_J^i(M) is not finitely generated }` is defined in Chapter 9 of
Brodmann–Sharp, *Local Cohomology* (Definition 9.1.3), and satisfies
`depth M ≤ f_m(M) ≤ dim M`.

The question asks how far `f_m(M)` can be from the two edges `depth M` and `dim M`,
specifically for `M = S / I` (localized at the homogeneous maximal ideal `m`) where
`S = k[X₀, ..., X_{n-1}]` is a polynomial ring, and in particular whether there exist
examples with `dim S/I > depth S/I + 2`, `f_m(S/I) > depth S/I + 1`, and
`f_m(S/I) < dim S/I + 1`.

We formalize:
* The Čech complex `C•(f; M)` and Čech cohomology `CechCohomology R f M i` for any
  finite tuple `f : Fin m → R` over a commutative ring `R`, using Mathlib's `LocalizedModule`.
* Local cohomology `LocalCohomology R J M i` for an ideal `J` of a Noetherian ring `R` via
  the Čech complex on a finite generating set of `J` (Brodmann–Sharp, Theorem 5.1.19) and
  the finiteness dimension `finitenessDim R J M` (Definition 9.1.3).
* The `J`-depth `moduleDepth R J M` via Mathlib's `RingTheory.Sequence.IsRegular`.
* The local ring `LocalizedQuot k n I hI = (k[X₀, ..., X_{n-1}] / I)_m` at the homogeneous
  maximal ideal `m = (X₀, ..., X_{n-1})` for `I ⊆ m`, with Krull dimension `ringKrullDim`.
* The main theorem: over any field `k` and for arbitrary prescribed gaps `g₁, g₂ : ℕ`,
  there exist `n : ℕ` and `I ⊆ (X₀, ..., X_{n-1})` in `k[X₀, ..., X_{n-1}]` such that
  `R = (S/I)_m` has finite `depth R = d`, `f_m(R) = f`, and `dim R = D > 0` with
  `d + g₁ ≤ f` and `f + g₂ ≤ D`. In particular (`g₁ = 2, g₂ = 1`), `dim R > depth R + 2`,
  `f_m(R) > depth R + 1`, and `f_m(R) < dim R < dim R + 1`, and both distances from the
  edges can be arbitrarily large.
-/

namespace OMA.S_mo_198158

/-- Product of the generators indexed by a subset `s : Finset (Fin m)`. -/
def prodSub {R : Type} [CommRing R] {m : ℕ} (f : Fin m → R) (s : Finset (Fin m)) : R :=
  ∏ j ∈ s, f j

/-- Position (0-indexed rank) of `j` among the elements of `s` strictly less than `j`. -/
def posIn {m : ℕ} (s : Finset (Fin m)) (j : Fin m) : ℕ :=
  (s.filter (· < j)).card

/-- Subsets of `Fin m` of cardinality `i`, indexing the degree-`i` Čech cochain module. -/
abbrev CechIdx (m i : ℕ) : Type :=
  { s : Finset (Fin m) // s.card = i }

/-- Degree-`i` Čech cochain module `C^i(f; M) = ∏_{|s| = i} M_{∏_{j ∈ s} f_j}`. -/
abbrev CechCochain (R : Type) [CommRing R] {m : ℕ} (f : Fin m → R)
    (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) : Type :=
  ∀ s : CechIdx m i, LocalizedModule (Submonoid.powers (prodSub f s.1)) M

/-- Canonical localization map `M_{f_{s \ {j}}} → M_{f_s}` for `j ∈ s`. -/
noncomputable def cechLocMap {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {m : ℕ} (f : Fin m → R) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s) :
    LocalizedModule (Submonoid.powers (prodSub f (s.erase j))) M →ₗ[R]
    LocalizedModule (Submonoid.powers (prodSub f s)) M :=
  LocalizedModule.lift (Submonoid.powers (prodSub f (s.erase j)))
    (LocalizedModule.mkLinearMap (Submonoid.powers (prodSub f s)) M)
    (fun ⟨x, n, hx⟩ => by
      subst hx
      have hunit_s : IsUnit (algebraMap R (Module.End R
          (LocalizedModule (Submonoid.powers (prodSub f s)) M)) (prodSub f s)) :=
        IsLocalizedModule.Away.isUnit_algebraMap (LocalizedModule.mkLinearMap _ M) (prodSub f s)
      have hprod : prodSub f s = f j * prodSub f (s.erase j) :=
        (Finset.mul_prod_erase s f hj).symm
      have hunit_mul : IsUnit
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M)) (f j) *
           algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f (s.erase j))) := by
        rw [← map_mul, ← hprod]
        exact hunit_s
      have hcomm : Commute
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M)) (f j))
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f (s.erase j))) :=
        (Commute.all (f j) (prodSub f (s.erase j))).map (algebraMap R _)
      simpa only [map_pow] using (hcomm.isUnit_mul_iff.mp hunit_mul).2.pow n)

/-- The `i`-th Čech coboundary map `d^i : C^i(f; M) → C^{i+1}(f; M)`. -/
noncomputable def cechDiff (R : Type) [CommRing R] {m : ℕ} (f : Fin m → R)
    (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) :
    CechCochain R f M i →ₗ[R] CechCochain R f M (i + 1) where
  toFun η s :=
    ∑ j : Fin m,
      if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) •
          cechLocMap f hj (η ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩)
      else 0
  map_add' η₁ η₂ := by
    funext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [map_add, smul_add]
    · rw [add_zero]
  map_smul' r η := by
    funext s
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [map_smul, smul_comm]
    · rw [smul_zero]

/-- The `i`-th Čech cohomology module `H^i(C•(f; M))` of `M` with respect to `f : Fin m → R`. -/
noncomputable def CechCohomology (R : Type) [CommRing R] {m : ℕ} (f : Fin m → R)
    (M : Type) [AddCommGroup M] [Module R M] : ℕ → Type
  | 0 => LinearMap.ker (cechDiff R f M 0)
  | n + 1 =>
    LinearMap.ker (cechDiff R f M (n + 1)) ⧸
      (LinearMap.range (cechDiff R f M n)).comap
        (LinearMap.ker (cechDiff R f M (n + 1))).subtype

noncomputable instance instAddCommGroupCechCohomology (R : Type) [CommRing R]
    {m : ℕ} (f : Fin m → R) (M : Type) [AddCommGroup M] [Module R M] :
    ∀ i : ℕ, AddCommGroup (CechCohomology R f M i)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (cechDiff R f M 0)))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance instModuleCechCohomology (R : Type) [CommRing R]
    {m : ℕ} (f : Fin m → R) (M : Type) [AddCommGroup M] [Module R M] :
    ∀ i : ℕ, Module R (CechCohomology R f M i)
  | 0 => inferInstanceAs (Module R (LinearMap.ker (cechDiff R f M 0)))
  | _ + 1 => inferInstanceAs (Module R (_ ⧸ _))

/-- A finite generating tuple for an ideal `J` in a Noetherian commutative ring `R`. -/
noncomputable def idealGenTuple {R : Type} [CommRing R] [IsNoetherianRing R] (J : Ideal R) :
    Σ m : ℕ, Fin m → R :=
  let s : Finset R := Classical.choose (IsNoetherian.noetherian J)
  ⟨s.card, fun i => (s.equivFin.symm i).1⟩

/-- The `i`-th local cohomology module `H_J^i(M)` of `M` with respect to an ideal `J` of a
Noetherian ring `R` (Brodmann–Sharp, Theorem 5.1.19). -/
noncomputable def LocalCohomology (R : Type) [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) : Type :=
  CechCohomology R (idealGenTuple J).2 M i

noncomputable instance instAddCommGroupLocalCohomology (R : Type) [CommRing R]
    [IsNoetherianRing R] (J : Ideal R) (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) :
    AddCommGroup (LocalCohomology R J M i) :=
  instAddCommGroupCechCohomology R (idealGenTuple J).2 M i

noncomputable instance instModuleLocalCohomology (R : Type) [CommRing R]
    [IsNoetherianRing R] (J : Ideal R) (M : Type) [AddCommGroup M] [Module R M] (i : ℕ) :
    Module R (LocalCohomology R J M i) :=
  instModuleCechCohomology R (idealGenTuple J).2 M i

/-- The finiteness dimension `f_J(M) = inf { i : H_J^i(M) is not finitely generated }`
(Brodmann–Sharp, Definition 9.1.3). -/
noncomputable def finitenessDim (R : Type) [CommRing R] [IsNoetherianRing R]
    (J : Ideal R) (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  sInf { (i : ℕ∞) | ∃ n : ℕ, i = n ∧ ¬ Module.Finite R (LocalCohomology R J M n) }

/-- The `J`-depth of an `R`-module `M`: the supremum of lengths of `M`-regular sequences
with elements in `J`. -/
noncomputable def moduleDepth (R : Type) [CommRing R] (J : Ideal R)
    (M : Type) [AddCommGroup M] [Module R M] : ℕ∞ :=
  sSup { (l : ℕ∞) | ∃ rs : List R, (rs.length : ℕ∞) = l ∧
    (∀ r ∈ rs, r ∈ J) ∧ RingTheory.Sequence.IsRegular M rs }

/-- The homogeneous maximal ideal `(X₀, ..., X_{n-1}) = ker(constantCoeff)` of
`k[X₀, ..., X_{n-1}]`. -/
noncomputable def homMaxIdeal (k : Type) [Field k] (n : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin n))

instance instIsPrimeHomMaxIdeal (k : Type) [Field k] (n : ℕ) :
    (homMaxIdeal k n).IsPrime :=
  RingHom.ker_isPrime _

/-- Image of the homogeneous maximal ideal `(X₀, ..., X_{n-1})` in `k[X₀, ..., X_{n-1}] ⧸ I`
when `I ⊆ (X₀, ..., X_{n-1})`. -/
noncomputable def homMaxIdealQuot (k : Type) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≤ homMaxIdeal k n) :
    Ideal (MvPolynomial (Fin n) k ⧸ I) :=
  RingHom.ker (Ideal.Quotient.lift I (MvPolynomial.constantCoeff (R := k) (σ := Fin n))
    (fun _ hx => hI hx))

instance instIsPrimeHomMaxIdealQuot (k : Type) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≤ homMaxIdeal k n) :
    (homMaxIdealQuot k n I hI).IsPrime :=
  RingHom.ker_isPrime _

/-- The Noetherian local ring `(k[X₀, ..., X_{n-1}] ⧸ I)_m` localized at the homogeneous
maximal ideal `m = (X₀, ..., X_{n-1})`. -/
abbrev LocalizedQuot (k : Type) [Field k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≤ homMaxIdeal k n) : Type :=
  Localization.AtPrime (homMaxIdealQuot k n I hI)

/-- Answer to MathOverflow 198158: over any field `k` and for arbitrary gaps `g₁, g₂ : ℕ`,
there exist a polynomial ring `S = k[X₀, ..., X_{n-1}]` and an ideal `I ⊆ (X₀, ..., X_{n-1})`
such that the Noetherian local ring `R = (S/I)_m` has finite `depth R = d`, `f_m(R) = f`, and
`dim R = D > 0` satisfying `d + g₁ ≤ f` and `f + g₂ ≤ D`. In particular (`g₁ = 2, g₂ = 1`),
`dim R > depth R + 2`, `f_m(R) > depth R + 1`, and `f_m(R) < dim R < dim R + 1`, and
`f_m(R)` can be arbitrarily far from both edges `depth R` and `dim R`. -/
theorem main :
    ∀ (k : Type) [Field k] (g₁ g₂ : ℕ),
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)) (hI : I ≤ homMaxIdeal k n)
        (d f D : ℕ),
        0 < D ∧
        moduleDepth (LocalizedQuot k n I hI)
          (IsLocalRing.maximalIdeal (LocalizedQuot k n I hI))
          (LocalizedQuot k n I hI) = d ∧
        finitenessDim (LocalizedQuot k n I hI)
          (IsLocalRing.maximalIdeal (LocalizedQuot k n I hI))
          (LocalizedQuot k n I hI) = f ∧
        ringKrullDim (LocalizedQuot k n I hI) = (D : WithBot ℕ∞) ∧
        d + g₁ ≤ f ∧
        f + g₂ ≤ D := by
  sorry

end OMA.S_mo_198158
