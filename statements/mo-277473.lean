import Mathlib

/-!
# Universal degree-e divisor on A_e × P^1_k: pushforward sequence and free rank-e algebra

Source: https://mathoverflow.net/questions/277473
Claim location: Answer (score 1) by Jason Starr.

The answer computes the algebra S = H^0(A_e × P^1_k, O_D) underlying the Stein factorization
of the universal degree-e divisor D subset A_e × P^1_k (for e >= 1 over a field k), where
A_e = Spec R with R = k[a_0, ..., a_e] = O(H^0(P^1_k, O(e))). From the short exact sequence
  0 -> pr_{P^1}^* O(-e) --(s)--> O_{A_e × P^1} -> i_* O_D -> 0
taking Cech cohomology along pr_A yields a short exact sequence of R-modules
  0 -> R -> S -> R ⊗_k H^1(P^1_k, O(-e)) -> 0
where H^1(P^1_k, O(-e)) has dimension e - 1 (basis t^(-1), ..., t^(-(e-1))) and S is a
free R-module of rank e (over the open monic locus {a_e = 1}, S = R[t]/(univMonic)).

Conventions mapped to Mathlib:
- `CoeffRing k e := MvPolynomial (Fin (e + 1)) k` is `R = k[a_0, ..., a_e]`.
- `iota0 R : Polynomial R ->+* LaurentPolynomial R` embeds `R[t]` via `Polynomial.toLaurent`.
- `iota1 R : Polynomial R ->+* LaurentPolynomial R` embeds `R[s]` via `s |-> t^(-1)`.
- `univPoly0 k e` is `∑ j, a_j t^j` and `univPoly1 k e` is `∑ j, a_j s^(e - j)`.
- `cechDiff R d` is the two-chart Cech differential `(p0, p1) |-> iota0 p0 - T d * iota1 p1`.
- `H0Twist R d := LinearMap.ker (cechDiff R d)` and
  `H1Twist R d := LaurentPolynomial R ⧸ LinearMap.range (cechDiff R d)`.
- `univMonic k e` is `t^e + ∑_{j < e} a_j t^j` and `UnivAlg k e := R[t] / (univMonic k e)`.

What is formalized (for every field `k` and every `e >= 1`):
1. `iota0 (univPoly0 k e) = T e * iota1 (univPoly1 k e)` (the universal section glues on the
   overlap of A_e × P^1_k).
2. `H0Twist R 0 ≃ₗ[R] R` and `Subsingleton (H1Twist R 0)`.
3. `Subsingleton (H0Twist R (-e))` and `H1Twist R (-e) ≃ₗ[R] (Fin (e - 1) → R)`.
4. `UnivAlg k e ≃ₗ[R] (Fin e → R)` (free `R`-module of rank `e`).
5. A split short exact sequence of `R`-modules
   `0 -> R -> UnivAlg k e -> H1Twist R (-e) -> 0`
   (with `Algebra.linearMap R (UnivAlg k e)` injective, `π` surjective, `Function.Exact`,
   and an explicit `R`-linear section `σ` with `π ∘ σ = id`).

Not formalized: pullback from `A_e` to `Hilb_2(X)` for a hypersurface `X ⊂ P^(n+1)`,
or the `GL(V)`-equivariant / `G_m`-grading structure of `S` over the locus `a_e = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_277473

/-- Polynomial coefficient ring `R = k[a_0, ..., a_e]` of the affine space `A_e`. -/
abbrev CoeffRing (k : Type) [Field k] (e : ℕ) := MvPolynomial (Fin (e + 1)) k

/-- Chart-0 inclusion `R[t] -> R[t, t^(-1)]`. -/
noncomputable def iota0 (R : Type) [CommRing R] : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.toLaurent

/-- Chart-1 inclusion `R[s] -> R[t, t^(-1)]` sending `s` to `t^(-1)`. -/
noncomputable def iota1 (R : Type) [CommRing R] : Polynomial R →+* LaurentPolynomial R :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- Chart-0 equation `∑_{j=0}^e a_j t^j` of the universal degree-`e` divisor. -/
noncomputable def univPoly0 (k : Type) [Field k] (e : ℕ) : Polynomial (CoeffRing k e) :=
  ∑ j : Fin (e + 1), Polynomial.monomial j.1 (MvPolynomial.X j)

/-- Chart-1 equation `∑_{j=0}^e a_j s^(e - j)` of the universal degree-`e` divisor. -/
noncomputable def univPoly1 (k : Type) [Field k] (e : ℕ) : Polynomial (CoeffRing k e) :=
  ∑ j : Fin (e + 1), Polynomial.monomial (e - j.1) (MvPolynomial.X j)

/-- Two-chart Cech differential for `pr^* O(d)` on `Spec R × P^1`. -/
noncomputable def cechDiff (R : Type) [CommRing R] (d : ℤ) :
    (Polynomial R × Polynomial R) →ₗ[R] LaurentPolynomial R where
  toFun p := iota0 R p.1 - LaurentPolynomial.T d * iota1 R p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
  map_smul' r p := by
    have hsm : ∀ x : LaurentPolynomial R, r • x = LaurentPolynomial.C r * x := by
      intro x
      change r • x = (algebraMap R (LaurentPolynomial R) r) * x
      exact Algebra.smul_def r x
    have hi0 : iota0 R (r • p.1) = LaurentPolynomial.C r * iota0 R p.1 := by
      rw [Polynomial.smul_eq_C_mul, map_mul, iota0, Polynomial.toLaurent_C]
    have hi1 : iota1 R (r • p.2) = LaurentPolynomial.C r * iota1 R p.2 := by
      rw [Polynomial.smul_eq_C_mul, map_mul, iota1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, hi0, hi1, hsm]
    ring

/-- Cech `H^0(Spec R × P^1, pr^* O(d))`. -/
noncomputable def H0Twist (R : Type) [CommRing R] (d : ℤ) :
    Submodule R (Polynomial R × Polynomial R) :=
  LinearMap.ker (cechDiff R d)

/-- Cech `H^1(Spec R × P^1, pr^* O(d))`. -/
abbrev H1Twist (R : Type) [CommRing R] (d : ℤ) :=
  LaurentPolynomial R ⧸ LinearMap.range (cechDiff R d)

/-- Monic universal degree-`e` polynomial `t^e + ∑_{j < e} a_j t^j` (slice `a_e = 1`). -/
noncomputable def univMonic (k : Type) [Field k] (e : ℕ) : Polynomial (CoeffRing k e) :=
  Polynomial.X ^ e + ∑ j : Fin e, Polynomial.monomial j.1 (MvPolynomial.X j.castSucc)

/-- Coordinate ring `S = R[t] / (univMonic)` of the universal divisor over the monic locus. -/
abbrev UnivAlg (k : Type) [Field k] (e : ℕ) :=
  Polynomial (CoeffRing k e) ⧸ Ideal.span {univMonic k e}

theorem main : ∀ (k : Type) [Field k] (e : ℕ), 1 ≤ e → (iota0 (CoeffRing k e) (univPoly0 k e) = LaurentPolynomial.T (e : ℤ) * iota1 (CoeffRing k e) (univPoly1 k e)) ∧ Nonempty (H0Twist (CoeffRing k e) 0 ≃ₗ[CoeffRing k e] CoeffRing k e) ∧ Subsingleton (H1Twist (CoeffRing k e) 0) ∧ Subsingleton (H0Twist (CoeffRing k e) (-(e : ℤ))) ∧ Nonempty (H1Twist (CoeffRing k e) (-(e : ℤ)) ≃ₗ[CoeffRing k e] (Fin (e - 1) → CoeffRing k e)) ∧ Nonempty (UnivAlg k e ≃ₗ[CoeffRing k e] (Fin e → CoeffRing k e)) ∧ (∃ (π : UnivAlg k e →ₗ[CoeffRing k e] H1Twist (CoeffRing k e) (-(e : ℤ))), Function.Surjective π ∧ Function.Exact (Algebra.linearMap (CoeffRing k e) (UnivAlg k e)) π ∧ Function.Injective (Algebra.linearMap (CoeffRing k e) (UnivAlg k e)) ∧ ∃ σ : H1Twist (CoeffRing k e) (-(e : ℤ)) →ₗ[CoeffRing k e] UnivAlg k e, π.comp σ = LinearMap.id) := by sorry

end OMA.S_mo_277473
