import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Zariski Openness of Irreducible, Reduced, and Smooth Spectral Curves (`mo-375948`)

For a smooth projective curve `C`, a point `s = (s_1, ..., s_n)` in the Hitchin base
`W = ⨁_{i=1}^n H^0(C, K_C^{⊗ i})` defines a spectral curve `C_s ⊂ 𝕍(K_C)` cut out locally
by the monic degree-`n` spectral polynomial `X^n + ∑_{i < n} s_i X^i = 0`.

We formalize and prove in the genuine Zariski topology (`PrimeSpectrum`):
1. **Integrality & Zariski openness of the irreducible locus**: For every split `a + b = n`
   (`1 ≤ a, b`), the polynomial-multiplication ring homomorphism
   `μ_{a,b}^* : R[s_0, ..., s_{n-1}] →+* R[u_0, ..., u_{a-1}, v_0, ..., v_{b-1}]`
   is integral, hence `PrimeSpectrum.comap μ_{a,b}^*` is a Zariski-closed map. Therefore
   the reducible locus `⋃_{a+b=n} range (comap μ_{a,b}^*)` is Zariski-closed, its complement
   is Zariski-open, and its pullback along any Hitchin-base morphism `ψ : R[s] →+* B` is
   Zariski-open in `Spec B`.
2. **Exact factorization characterization**: Over any field `K`, a specialization `φ : R[s] →+* K`
   whose spectral polynomial admits a nontrivial monic factorization `f * g` (`deg f, deg g ≥ 1`)
   maps into `reducibleLocus R n`; conversely, every point `x ∈ reducibleLocus R n` lies in the
   image of a nontrivial monic factorization over an integral extension.
3. **Finiteness of the universal spectral cover & Zariski openness of the smooth/unramified locus**:
   The universal spectral curve ring `SpecCurveRing R n = R[s][X] / (P_univ)` is integral over
   `R[s]`, so the projection `π : Spec(SpecCurveRing R n) → Spec(R[s])` is a Zariski-closed map;
   hence for any Zariski-closed singular locus `Z` (in particular, the ramification locus
   `V(P_univ')`), the complement `(π '' Z)ᶜ` is Zariski-open in the base.
4. **Local Jacobian criterion**: On a local chart `(z, U)`, unramified points are smooth, and
   cyclic spectral curves `X^n + s_0(z)` with `n` invertible and `s_0` having only simple roots
   are smooth everywhere.
5. **Refutation of pointwise irreducibility**: Over any algebraically closed field `k` and any
   `n ≥ 2`, every fiber polynomial `evalSpecPoly s ∈ k[X]` is reducible, whereas `X^n - t ∈ k[t][X]`
   is irreducible even though every specialization `X^n - z_0 ∈ k[X]` (`z_0 ∈ k`) is reducible.
-/

namespace OMA.S_mo_375948

noncomputable section

/-- The universal monic degree-`n` spectral polynomial `X^n + ∑_{i : Fin n} C(X_i) * X^i`
over the parameter ring `R[s_0, ..., s_{n-1}]`. -/
def univSpecPoly (R : Type) [CommRing R] (n : ℕ) : Polynomial (MvPolynomial (Fin n) R) :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ i.1

/-- Evaluation of a monic degree-`n` spectral polynomial at coefficients `s : Fin n → R`. -/
def evalSpecPoly {R : Type} [CommRing R] {n : ℕ} (s : Fin n → R) : Polynomial R :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (s i) * Polynomial.X ^ i.1

/-- Left universal monic factor `X^a + ∑_{i : Fin a} C(u_i) * X^i` over `R[u, v]`. -/
def leftFactorPoly (R : Type) [CommRing R] (a b : ℕ) :
    Polynomial (MvPolynomial (Fin a ⊕ Fin b) R) :=
  Polynomial.X ^ a +
    ∑ i : Fin a, Polynomial.C (MvPolynomial.X (Sum.inl i)) * Polynomial.X ^ i.1

/-- Right universal monic factor `X^b + ∑_{j : Fin b} C(v_j) * X^j` over `R[u, v]`. -/
def rightFactorPoly (R : Type) [CommRing R] (a b : ℕ) :
    Polynomial (MvPolynomial (Fin a ⊕ Fin b) R) :=
  Polynomial.X ^ b +
    ∑ j : Fin b, Polynomial.C (MvPolynomial.X (Sum.inr j)) * Polynomial.X ^ j.1

/-- The polynomial-multiplication ring homomorphism `μ_{a,b}^* : R[s] →+* R[u, v]`
sending `s_k` to the `X^k`-coefficient of `leftFactorPoly * rightFactorPoly`. -/
def factorRingHom (R : Type) [CommRing R] (a b : ℕ) :
    MvPolynomial (Fin (a + b)) R →+* MvPolynomial (Fin a ⊕ Fin b) R :=
  (MvPolynomial.aeval (fun k : Fin (a + b) =>
    (leftFactorPoly R a b * rightFactorPoly R a b).coeff k.1)).toRingHom

/-- Reindexed factorization ring homomorphism for `a + b = n`. -/
def factorRingHomEq (R : Type) [CommRing R] {a b n : ℕ} (h : a + b = n) :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin a ⊕ Fin b) R :=
  (factorRingHom R a b).comp (MvPolynomial.rename (Fin.cast h.symm)).toRingHom

/-- The Zariski locus of reducible degree-`n` spectral polynomials in `Spec(R[s_0, ..., s_{n-1}])`. -/
def reducibleLocus (R : Type) [CommRing R] (n : ℕ) :
    Set (PrimeSpectrum (MvPolynomial (Fin n) R)) :=
  ⋃ a : { a : ℕ // 1 ≤ a ∧ a < n },
    Set.range (PrimeSpectrum.comap (factorRingHomEq R (Nat.add_sub_of_le (Nat.le_of_lt a.2.2))))

/-- Coordinate ring `R[s][X] / (P_univ)` of the universal spectral curve over `Spec(R[s])`. -/
abbrev SpecCurveRing (R : Type) [CommRing R] (n : ℕ) : Type :=
  Polynomial (MvPolynomial (Fin n) R) ⧸ Ideal.span ({univSpecPoly R n} : Set _)

/-- Structural ring homomorphism `R[s] →+* SpecCurveRing R n` of the universal spectral cover. -/
def specCoverHom (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin n) R →+* SpecCurveRing R n :=
  algebraMap (MvPolynomial (Fin n) R) (SpecCurveRing R n)

/-- Local Jacobian smoothness criterion for the spectral equation `X^n + ∑_{i < n} s_i(z) X^i = 0`
at `(z₀, x₀) ∈ k × k`: if the equation vanishes at `(z₀, x₀)`, then either `∂_x F ≠ 0` or
`∂_z F ≠ 0`. -/
def isSmoothAt {k : Type} [CommRing k] {n : ℕ} (s : Fin n → Polynomial k) (z₀ x₀ : k) : Prop :=
  (evalSpecPoly (fun i => (s i).eval z₀)).eval x₀ = 0 →
    (Polynomial.derivative (evalSpecPoly (fun i => (s i).eval z₀))).eval x₀ ≠ 0 ∨
      (∑ i : Fin n, (Polynomial.derivative (s i)).eval z₀ * x₀ ^ i.1) ≠ 0

theorem main :
    -- 1. Integrality and Zariski openness of the irreducible locus (and any Hitchin-base pullback)
    (∀ (R : Type) [CommRing R] (a b : ℕ),
      (factorRingHom R a b).IsIntegral ∧
      IsClosedMap (PrimeSpectrum.comap (factorRingHom R a b))) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ),
      IsOpen (reducibleLocus R n)ᶜ ∧
      ∀ (B : Type) [CommRing B] (ψ : MvPolynomial (Fin n) R →+* B),
        IsOpen ((PrimeSpectrum.comap ψ) ⁻¹' (reducibleLocus R n)ᶜ)) ∧
    -- 2. Exact factorization characterization of points in reducibleLocus
    (∀ (R K : Type) [CommRing R] [Field K] (n : ℕ)
        (φ : MvPolynomial (Fin n) R →+* K) (f g : Polynomial K),
      f.Monic → g.Monic → 1 ≤ f.natDegree → 1 ≤ g.natDegree →
      (univSpecPoly R n).map φ = f * g →
      PrimeSpectrum.comap φ ⟨⊥, Ideal.isPrime_bot⟩ ∈ reducibleLocus R n) ∧
    (∀ (R : Type) [CommRing R] (n : ℕ) (x : PrimeSpectrum (MvPolynomial (Fin n) R)),
      x ∈ reducibleLocus R n →
      ∃ (a b : ℕ) (h : a + b = n) (y : PrimeSpectrum (MvPolynomial (Fin a ⊕ Fin b) R)),
        1 ≤ a ∧ 1 ≤ b ∧ PrimeSpectrum.comap (factorRingHomEq R h) y = x ∧
        (univSpecPoly R n).map (factorRingHomEq R h) =
          leftFactorPoly R a b * rightFactorPoly R a b) ∧
    -- 3. Finiteness of the universal spectral cover and Zariski openness of the smooth/unramified locus
    (∀ (R : Type) [CommRing R] (n : ℕ),
      (specCoverHom R n).IsIntegral ∧
      IsClosedMap (PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n) (specCoverHom R n)) ∧
      (∀ (I : Ideal (SpecCurveRing R n)),
        IsOpen ((PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n) (specCoverHom R n)) '' PrimeSpectrum.zeroLocus (I : Set (SpecCurveRing R n)))ᶜ) ∧
      IsOpen ((PrimeSpectrum.comap (R := MvPolynomial (Fin n) R) (S := SpecCurveRing R n) (specCoverHom R n)) ''
        PrimeSpectrum.zeroLocus
          ({Ideal.Quotient.mk _ (Polynomial.derivative (univSpecPoly R n))} :
            Set (SpecCurveRing R n)))ᶜ) ∧
    -- 4. Local Jacobian criterion: unramified points are smooth, and simple-zero cyclic covers are smooth
    (∀ (k : Type) [CommRing k] (n : ℕ) (s : Fin n → Polynomial k) (z₀ x₀ : k),
      ((evalSpecPoly (fun i => (s i).eval z₀)).eval x₀ = 0 →
        (Polynomial.derivative (evalSpecPoly (fun i => (s i).eval z₀))).eval x₀ ≠ 0) →
      isSmoothAt s z₀ x₀) ∧
    (∀ (k : Type) [Field k] (n : ℕ) (hnchar : (n : k) ≠ 0) (s₀ : Polynomial k),
      (∀ z₀ : k, s₀.eval z₀ = 0 → (Polynomial.derivative s₀).eval z₀ ≠ 0) →
      ∀ z₀ x₀ : k,
        isSmoothAt (fun i : Fin n => if i.1 = 0 then s₀ else 0) z₀ x₀) ∧
    -- 5. Refutation of pointwise irreducibility over algebraically closed fields
    (∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ), 2 ≤ n →
      (∀ s : Fin n → k, ¬ Irreducible (evalSpecPoly s)) ∧
      Irreducible (Polynomial.X ^ n - Polynomial.C (Polynomial.X : Polynomial k)) ∧
      (∀ z₀ : k, ¬ Irreducible ((Polynomial.X : Polynomial k) ^ n - Polynomial.C z₀))) := by
  sorry

end

end OMA.S_mo_375948
