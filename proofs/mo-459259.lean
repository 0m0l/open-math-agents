import OMAStatements.S_mo_459259
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

namespace Mathoverflow459259

/-- The zero-argument Jacobi thetanull
`theta_{00}(w) = prod_{n >= 1} (1 - w^{2n}) (1 + w^{2n - 1})^2` for real `w`. -/
noncomputable def thetaNull00 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2

/-- The zero-argument Jacobi thetanull
`theta_{01}(w) = prod_{n >= 1} (1 - w^{2n}) (1 - w^{2n - 1})^2` for real `w`. -/
noncomputable def thetaNull01 (w : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2

/-- The third zero-argument Jacobi thetanull
`theta_{10}(w) = 2 w^{1/4} prod_{n >= 1} (1 - w^{2n}) (1 + w^{2n})^2` for real `w`. -/
noncomputable def thetaNull10 (w : ℝ) : ℝ :=
  2 * w ^ ((1 : ℝ) / 4) * ∏' n : ℕ, (1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * (n + 1))) ^ 2

/-- Legendre's incomplete elliptic integral of the first kind
`F(phi, k) = int_0^phi (1 - k^2 sin^2 x)^{-1/2} dx`. -/
noncomputable def ellipticF (φ k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..φ, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

/-- The complete elliptic integral of the first kind
`K(k) = int_0^{pi/2} (1 - k^2 sin^2 x)^{-1/2} dx`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)

/-- The elliptic nome `q(k) = exp(-pi K(sqrt(1 - k^2)) / K(k))`. -/
noncomputable def ellipticNome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipticK (Real.sqrt (1 - k ^ 2)) / ellipticK k)

/-- The Jacobi amplitude `am(u; k)`, inverse to `phi |-> F(phi, k)` for `k in (0, 1)`. -/
noncomputable def jacobiAm (u k : ℝ) : ℝ :=
  sInf {φ : ℝ | u ≤ ellipticF φ k}

/-- The Jacobian elliptic sine `sn(u; k) = sin(am(u; k))`. -/
noncomputable def jacobiSn (u k : ℝ) : ℝ :=
  Real.sin (sInf {φ : ℝ | u ≤ ellipticF φ k})

/-- The Jacobian elliptic cosine `cn(u; k) = cos(am(u; k))`. -/
noncomputable def jacobiCn (u k : ℝ) : ℝ :=
  Real.cos (sInf {φ : ℝ | u ≤ ellipticF φ k})

/-- The Jacobian delta amplitude `dn(u; k) = sqrt(1 - k^2 sn(u; k)^2)`. -/
noncomputable def jacobiDn (u k : ℝ) : ℝ :=
  Real.sqrt (1 - k ^ 2 * jacobiSn u k ^ 2)

/-- The Jacobian elliptic tangent `sc(u; k) = sn(u; k) / cn(u; k)`. -/
noncomputable def jacobiSc (u k : ℝ) : ℝ :=
  jacobiSn u k / jacobiCn u k

/-- Enumeration of all twelve Glaisher-Jacobi elliptic functions
`sn, cn, dn, ns, nc, nd, sc, cs, sd, ds, cd, dc`. -/
inductive JacobiFunc : Type
  | sn : JacobiFunc
  | cn : JacobiFunc
  | dn : JacobiFunc
  | ns : JacobiFunc
  | nc : JacobiFunc
  | nd : JacobiFunc
  | sc : JacobiFunc
  | cs : JacobiFunc
  | sd : JacobiFunc
  | ds : JacobiFunc
  | cd : JacobiFunc
  | dc : JacobiFunc

/-- Evaluation of any of the twelve Glaisher-Jacobi elliptic functions at `(u, k)`. -/
noncomputable def JacobiFunc.eval : JacobiFunc → ℝ → ℝ → ℝ
  | .sn, u, k => jacobiSn u k
  | .cn, u, k => jacobiCn u k
  | .dn, u, k => jacobiDn u k
  | .ns, u, k => 1 / jacobiSn u k
  | .nc, u, k => 1 / jacobiCn u k
  | .nd, u, k => 1 / jacobiDn u k
  | .sc, u, k => jacobiSn u k / jacobiCn u k
  | .cs, u, k => jacobiCn u k / jacobiSn u k
  | .sd, u, k => jacobiSn u k / jacobiDn u k
  | .ds, u, k => jacobiDn u k / jacobiSn u k
  | .cd, u, k => jacobiCn u k / jacobiDn u k
  | .dc, u, k => jacobiDn u k / jacobiCn u k

/-- Non-pole condition at `a K(k) / b` (for coprime `a : Z`, `b >= 1`) across all twelve
Glaisher-Jacobi elliptic functions: excludes `2 Z` for `{ns, cs, ds}` and `1 + 2 Z` for
`{nc, sc, dc}`. -/
def JacobiFunc.HasNoPole : JacobiFunc → ℤ → ℕ → Prop
  | .ns, a, b => ¬ (b = 1 ∧ Even a)
  | .cs, a, b => ¬ (b = 1 ∧ Even a)
  | .ds, a, b => ¬ (b = 1 ∧ Even a)
  | .nc, a, b => ¬ (b = 1 ∧ Odd a)
  | .sc, a, b => ¬ (b = 1 ∧ Odd a)
  | .dc, a, b => ¬ (b = 1 ∧ Odd a)
  | _, _, _ => True

/-- Arithmetic admissibility predicate for `sn(a K(k) / b; k)` (with `b >= 1`, `gcd(a, b) = 1`):
`b in {1, 2, 3, 6}` or `(b = 5 and a odd)`. -/
def IsAdmissibleSn (a : ℤ) (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ (b = 5 ∧ Odd a)

/-- Arithmetic admissibility predicate for `cn(a K(k) / b; k)` (with `b >= 1`, `gcd(a, b) = 1`):
`b in {1, 2, 3, 6}` or `(b = 5 and a even)`. -/
def IsAdmissibleCn (a : ℤ) (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ (b = 5 ∧ Even a)

/-- Arithmetic admissibility predicate for `dn(a K(k) / b; k)` (with `b >= 1`, `gcd(a, b) = 1`):
`b in {1, 2, 3, 4, 5, 6, 12}`. -/
def IsAdmissibleDn (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 12

/-- Arithmetic admissibility predicate for `sc(a K(k) / b; k)` (with `b >= 1`, `gcd(a, b) = 1`,
non-pole): `b in {1, 2, 3, 4, 6, 12}`. -/
def IsAdmissibleSc (b : ℕ) : Prop :=
  b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 6 ∨ b = 12

/-- Arithmetic admissibility predicate for thetanull-rationality of `g(a K(k) / b; k)` over `R`
or `C` (for coprime `a : Z`, `b >= 1`, non-pole). -/
def JacobiFunc.IsAdmissible : JacobiFunc → ℤ → ℕ → Prop
  | .sn, a, b => IsAdmissibleSn a b
  | .ns, a, b => IsAdmissibleSn a b
  | .sd, a, b => IsAdmissibleSn a b
  | .ds, a, b => IsAdmissibleSn a b
  | .cn, a, b => IsAdmissibleCn a b
  | .nc, a, b => IsAdmissibleCn a b
  | .cd, a, b => IsAdmissibleCn a b
  | .dc, a, b => IsAdmissibleCn a b
  | .dn, _, b => IsAdmissibleDn b
  | .nd, _, b => IsAdmissibleDn b
  | .sc, _, b => IsAdmissibleSc b
  | .cs, _, b => IsAdmissibleSc b

/-- Arithmetic admissibility predicate for `Q`-coefficient thetanull-rationality of
`g(a K(k) / b; k)` (for coprime `a : Z`, `b >= 1`, non-pole). -/
def JacobiFunc.IsRatAdmissible : JacobiFunc → ℤ → ℕ → Prop
  | .sn, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .ns, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .sd, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .ds, a, b => b = 1 ∨ (b = 3 ∧ Odd a)
  | .cn, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .nc, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .cd, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .dc, a, b => b = 1 ∨ (b = 3 ∧ Even a)
  | .dn, _, b => b = 1 ∨ b = 2 ∨ b = 3
  | .nd, _, b => b = 1 ∨ b = 2 ∨ b = 3
  | .sc, _, b => b = 1 ∨ b = 2
  | .cs, _, b => b = 1 ∨ b = 2

/-- The real quadratic subfield `Q(sqrt d)` of `R` generated by `sqrt d`. -/
noncomputable def realQuadField (d : ℝ) : Subfield ℝ :=
  Subfield.closure ({Real.sqrt d} : Set ℝ)

/-- The real biquadratic subfield `Q(sqrt 2, sqrt 3)` of `R`. -/
noncomputable def realBiquadField23 : Subfield ℝ :=
  Subfield.closure ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)

/-- The universal real triquadratic coefficient subfield `Q(sqrt 2, sqrt 3, sqrt 5)` of `R`
containing the coefficients of every thetanull-rational Jacobian division value. -/
noncomputable def realTriquadField235 : Subfield ℝ :=
  Subfield.closure ({Real.sqrt 2, Real.sqrt 3, Real.sqrt 5} : Set ℝ)

/-- The exact minimal real coefficient subfield
`K_min(g, a/b) in {Q, Q(sqrt 2), Q(sqrt 3), Q(sqrt 5), Q(sqrt 2, sqrt 3)}` required to express an
admissible division value `g(a K(k) / b; k)` as a rational function of thetanulls. -/
noncomputable def JacobiFunc.minCoeffField : JacobiFunc → ℤ → ℕ → Subfield ℝ
  | .sn, a, b | .ns, a, b | .sd, a, b | .ds, a, b =>
      if b = 2 then realQuadField 2
      else if b = 3 then (if a % 2 = 0 then realQuadField 3 else ⊥)
      else if b = 5 then realQuadField 5
      else if b = 6 then realBiquadField23
      else ⊥
  | .cn, a, b | .nc, a, b | .cd, a, b | .dc, a, b =>
      if b = 2 then realQuadField 2
      else if b = 3 then (if a % 2 = 0 then ⊥ else realQuadField 3)
      else if b = 5 then realQuadField 5
      else if b = 6 then realBiquadField23
      else ⊥
  | .dn, _, b | .nd, _, b =>
      if b = 4 then realQuadField 2
      else if b = 5 then realQuadField 5
      else if b = 6 then realQuadField 3
      else if b = 12 then realBiquadField23
      else ⊥
  | .sc, _, b | .cs, _, b =>
      if b = 3 then realQuadField 3
      else if b = 4 then realQuadField 2
      else if b = 6 then realQuadField 3
      else if b = 12 then realBiquadField23
      else ⊥

/-- Evaluation tuple `(theta_{00}(q(k)^{d_j}), theta_{01}(q(k)^{d_j}))_{j : Fin m}` of real
thetanulls at positive integer powers `d_j` of the elliptic nome `q(k)`. -/
noncomputable def thetanullVec {m : ℕ} (d : Fin m → ℕ) (k : ℝ) : Fin m ⊕ Fin m → ℝ :=
  Sum.elim
    (fun j => thetaNull00 (ellipticNome k ^ d j))
    (fun j => thetaNull01 (ellipticNome k ^ d j))

/-- Everywhere-regular thetanull-rationality over a real subfield `F <= R`: `f(k) = P(v(k))/Q(v(k))`
for all `k in (0, 1)` with `P, Q` over `F`, positive integer nome powers `d_j >= 1`, and
`Q(v(k)) != 0` everywhere on `(0, 1)`. -/
def IsThetanullRationalOverPos (F : Subfield ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) F),
    (∀ j : Fin m, 0 < d j) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q ≠ 0 ∧
      f k = MvPolynomial.eval₂ F.subtype (thetanullVec d k) P /
        MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q

/-- Field-level thetanull-rationality over a real subfield `F <= R`: `Q(v(k)) * f(k) = P(v(k))`
for all `k in (0, 1)` with `P, Q` over `F`, positive integer nome powers `d_j >= 1`, and
`Q(v(k_0)) != 0` at some `k_0 in (0, 1)`. -/
def IsThetanullRationalOver (F : Subfield ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) F),
    (∀ j : Fin m, 0 < d j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval₂ F.subtype (thetanullVec d k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval₂ F.subtype (thetanullVec d k) Q * f k =
        MvPolynomial.eval₂ F.subtype (thetanullVec d k) P

/-- Everywhere-regular real thetanull-rationality on `(0, 1)`: `f(k) = P(v(k)) / Q(v(k))` with
`P, Q in R[X, Y]`, positive integer nome powers `d_j >= 1`, and `Q(v(k)) != 0` for all
`k in (0, 1)`. -/
def IsThetanullRationalPos (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) ℝ),
    (∀ j : Fin m, 0 < d j) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (thetanullVec d k) Q ≠ 0 ∧
      f k = MvPolynomial.eval (thetanullVec d k) P / MvPolynomial.eval (thetanullVec d k) Q

/-- Real thetanull-rationality on `(0, 1)`: `f` belongs to the fraction field generated over `R`
by `{theta_{00}(q(k)^n), theta_{01}(q(k)^n) : n >= 1}`. -/
def IsThetanullRational (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (d : Fin m → ℕ) (P Q : MvPolynomial (Fin m ⊕ Fin m) ℝ),
    (∀ j : Fin m, 0 < d j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval (thetanullVec d k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (thetanullVec d k) Q * f k = MvPolynomial.eval (thetanullVec d k) P

/-- Extended complex evaluation tuple
`(theta_{00}(q(k)^{s_j}), theta_{01}(q(k)^{s_j}), theta_{10}(q(k)^{s_j}))_{j : Fin m}` encompassing
all three zero-argument Jacobi thetanulls at arbitrary positive rational powers `s_j in Q_{>0}` of
the elliptic nome `q(k)`. -/
noncomputable def fracThetanullVec {m : ℕ} (s : Fin m → ℚ) (k : ℝ) :
    Fin m ⊕ Fin m ⊕ Fin m → ℂ :=
  Sum.elim
    (fun j => ((thetaNull00 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ))
    (Sum.elim
      (fun j => ((thetaNull01 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ))
      (fun j => ((thetaNull10 (ellipticNome k ^ (s j : ℝ)) : ℝ) : ℂ)))

/-- Extended complex fractional-nome thetanull-rationality on `(0, 1)`: `f` belongs to the fraction
field generated over `C` by all three zero-argument Jacobi thetanulls
`{theta_{00}(q(k)^s), theta_{01}(q(k)^s), theta_{10}(q(k)^s) : s in Q_{>0}}`. -/
def IsComplexFractionalThetanullRational (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (s : Fin m → ℚ) (P Q : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℂ),
    (∀ j : Fin m, 0 < s j) ∧
    (∃ k₀ ∈ Set.Ioo (0 : ℝ) 1, MvPolynomial.eval (fracThetanullVec s k₀) Q ≠ 0) ∧
    ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      MvPolynomial.eval (fracThetanullVec s k) Q * ((f k : ℝ) : ℂ) =
        MvPolynomial.eval (fracThetanullVec s k) P

private noncomputable def zA2 (z τ : ℂ) : ℂ :=
  jacobiTheta₂ z τ

private noncomputable def zA0 (z τ : ℂ) : ℂ :=
  jacobiTheta₂ (z + 1 / 2) τ

private noncomputable def zA1 (z τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * z) *
    jacobiTheta₂ (z + τ / 2) τ

private noncomputable def zA3 (z τ : ℂ) : ℂ :=
  -Complex.I * Complex.exp (Real.pi * Complex.I * τ / 4 + Real.pi * Complex.I * z) *
    jacobiTheta₂ (z + 1 / 2 + τ / 2) τ

private noncomputable def zA7 (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))

section CoreProofs

open Complex Topology
open Filter hiding pi
open Real (pi)
open Set (Ioo)
open Finset (range Ico)

private lemma zDg (q : ℂ) (n : ℤ) : q ^ (n ^ 2) = q ^ (n.natAbs ^ 2) := by
  rw [show n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ) by rw [Nat.cast_pow, Int.natAbs_sq], zpow_natCast]
private lemma zDh {r R : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hR : 0 ≤ R) :
    Summable (fun n : ℤ => R ^ n.natAbs * r ^ (n.natAbs ^ 2)) := by
  have hnat : Summable (fun k : ℕ => R ^ k * r ^ (k ^ 2)) := by
    by_cases hr : r = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa only [Finset.mem_singleton] using hk
      rw [hr, zero_pow (pow_ne_zero 2 hk0), mul_zero]
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, R * r ^ M ≤ 1 := by
        have ht : Tendsto (fun m : ℕ => R * r ^ m) atTop (𝓝 (R * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul R
        rw [mul_zero] at ht; exact ((tendsto_order.mp ht).2 1 one_pos).exists.imp fun m hm => hm.le
      refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hr0 hr1)
        (eventually_atTop.mpr ⟨M + 1, fun k hk => ?_⟩)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hR k) (pow_nonneg hr0 _))]
      have hk2 : k ^ 2 = M * k + (k - M) * k := by
        have hle : M ≤ k := by omega
        zify [hle]; ring
      calc R ^ k * r ^ (k ^ 2)
          = (R * r ^ M) ^ k * r ^ ((k - M) * k) := by
            rw [hk2, pow_add, mul_pow, ← pow_mul, mul_assoc]
        _ ≤ 1 ^ k * r ^ ((k - M) * k) := by gcongr
        _ ≤ r ^ k := by
            rw [one_pow, one_mul]
            exact pow_le_pow_of_le_one hr0 hr1.le
              (le_mul_of_one_le_left (Nat.zero_le k) (by omega))
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using hnat,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat⟩
private lemma zD1 {q z : ℂ} (hq : ‖q‖ < 1) (_hz : z ≠ 0) :
    Summable (fun n : ℤ => z ^ n * q ^ (n ^ 2)) := by
  let R : ℝ := max ‖z‖ ‖z⁻¹‖; have hR0 : 0 ≤ R := le_trans (norm_nonneg z) (le_max_left _ _)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (zDh (norm_nonneg q) hq hR0))
  rw [norm_mul, zDg, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, norm_pow, Int.natAbs_natCast]
    exact pow_le_pow_left₀ (norm_nonneg z) (le_max_left _ _) k
  | negSucc k =>
    simp only [zpow_negSucc, norm_inv, norm_pow, ← inv_pow, Int.natAbs_negSucc]; rw [← norm_inv]
    exact pow_le_pow_left₀ (norm_nonneg z⁻¹) (le_max_right _ _) (k + 1)
private lemma zD5 {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (-((m + 1 : ℕ) : ℤ)) := by
  obtain ⟨h1, h2⟩ := summable_int_iff_summable_nat_and_neg.mp hf
  have h2' : Summable (fun m : ℕ => f (-((m + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff (f := fun m : ℕ => f (-(m : ℤ))) 1).mpr h2
  exact tsum_of_nat_of_neg_add_one h1 h2'
private lemma zFb {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℤ => q ^ (n ^ 2)) := by
  simpa only [one_zpow, one_mul] using zD1 hq one_ne_zero
private lemma zFc {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * q ^ (n ^ 2)) :=
  zD1 hq (by norm_num)
private lemma zH3 {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n * (n + 1))) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq))
  rw [norm_pow]
  cases n with
  | zero => simp only [Nat.zero_mul, pow_zero, le_refl]
  | succ k =>
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      (le_mul_of_one_le_right (Nat.zero_le _) (by omega))
private lemma zC9 {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 - q ^ m ≠ 0 := by
  intro h0; have h1 : ‖q‖ ^ m = 1 := by rw [← norm_pow, (sub_eq_zero.mp h0).symm, norm_one]
  linarith [pow_lt_one₀ (norm_nonneg q) hq hm.ne']
private lemma zEk {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    1 + q ^ m ≠ 0 := by
  intro h0; have h1 : q ^ m = -1 := eq_neg_of_add_eq_zero_right h0
  have h2 : ‖q‖ ^ m = 1 := by rw [← norm_pow, h1, norm_neg, norm_one]
  linarith [pow_lt_one₀ (norm_nonneg q) hq hm.ne']
private lemma zDj {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ∏ j ∈ range n, (1 - q ^ (2 * (j + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => zC9 hq (Nat.succ_pos _)
private lemma zDe {z : ℂ} (hz : ‖z‖ ≤ 1 / 5) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have hnorm_lo : 4 / 5 ≤ ‖1 + z‖ := by
    have htri := norm_add_le (1 + z) (-z)
    simp only [add_neg_cancel_right, norm_one, norm_neg] at htri; linarith
  have hnorm_hi : ‖1 + z‖ ≤ 6 / 5 := by
    have htri := norm_add_le (1 : ℂ) z; rw [norm_one] at htri; linarith
  have h1z_ne : 1 + z ≠ 0 := fun h => by rw [h, norm_zero] at hnorm_lo; linarith
  obtain ⟨w, hw_def⟩ : ∃ x : ℂ, x = Complex.log (1 + z) := ⟨_, rfl⟩
  have hexp_w : exp w = 1 + z := hw_def ▸ exp_log h1z_ne
  have hre_abs : |w.re| ≤ 1 / 4 := by
    have hre : w.re = Real.log ‖1 + z‖ := hw_def ▸ log_re (1 + z); rw [hre, abs_le]
    have he1 : (5 : ℝ) / 4 ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have he2 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
    refine ⟨?_, ?_⟩
    · rw [← Real.log_exp (-(1 / 4 : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (le_trans he2 hnorm_lo)
    · rw [← Real.log_exp (1 / 4 : ℝ)]
      exact Real.log_le_log (by linarith) (le_trans hnorm_hi (by linarith))
  have him_abs : |w.im| ≤ 1 / 3 := by
    have him : w.im = Complex.arg (1 + z) := hw_def ▸ log_im (1 + z)
    have hre_pos : 0 < (1 + z).re := by
      have := Complex.abs_re_le_norm z
      rw [abs_le] at this; simp only [add_re, Complex.one_re]; linarith
    have harg_lt : |w.im| < pi / 2 := by
      rw [him, abs_arg_lt_pi_div_two_iff]; exact Or.inl hre_pos
    have hsin_le : Real.sin |w.im| ≤ 1 / 4 := by
      rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos]), him,
        Complex.sin_arg, abs_div, abs_of_pos (by linarith : 0 < ‖1 + z‖), add_im,
        Complex.one_im, zero_add]
      rw [div_le_iff₀ (by linarith : 0 < ‖1 + z‖)]
      linarith [Complex.abs_im_le_norm z]
    have hsin_3 : (1 : ℝ) / 4 < Real.sin (1 / 3) := by
      linarith [Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 3 by norm_num)]
    by_contra hgt
    push Not at hgt
    have hmono : Real.sin (1 / 3) < Real.sin |w.im| :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, Real.two_le_pi]⟩
        ⟨by linarith [Real.pi_pos], harg_lt.le⟩ hgt
    linarith
  have hw_le : ‖w‖ ≤ 2 / 3 := by linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hbd := exp_bound (x := w) (by linarith : ‖w‖ ≤ 1) (n := 2) (by omega)
  have hsum2 : ∑ m ∈ range 2, w ^ m / (m.factorial : ℂ) = 1 + w := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  rw [hexp_w, hsum2, show 1 + z - (1 + w) = -(w - z) by ring, norm_neg] at hbd
  have hcoef : ((2 : ℕ).succ : ℝ) * (((2 : ℕ).factorial * (2 : ℕ) : ℝ))⁻¹ = 3 / 4 := by norm_num
  rw [hcoef] at hbd
  have hhalf : ‖w - z‖ ≤ 1 / 2 * ‖w‖ := by
    have : ‖w‖ * (3 / 4 * ‖w‖) ≤ ‖w‖ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw_le]) (norm_nonneg w)
    linarith only [hbd, this]
  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by simpa only [sub_add_cancel] using norm_add_le (w - z) z
  rw [← hw_def]; linarith only [hhalf, htri]
private lemma zAx {c q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 + c * q ^ (a * k + b)) ∧ ((∀ k : ℕ, 1 + c * q ^ (a * k + b) ≠ 0) →
        (∏' k : ℕ, (1 + c * q ^ (a * k + b))) ≠ 0) := by
  have hqa : ‖q‖ ^ a < 1 := pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have hsum : Summable (fun k : ℕ => ‖c * q ^ (a * k + b)‖) := by
    have hfun : (fun k : ℕ => ‖c * q ^ (a * k + b)‖) =
        fun k : ℕ => (‖c‖ * ‖q‖ ^ b) * (‖q‖ ^ a) ^ k := by
      ext k; rw [norm_mul, norm_pow, pow_add, pow_mul]; ring
    rw [hfun]; exact (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa).mul_left _
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ‖c * q ^ (a * k + b)‖ ≤ 1 / 5 := by
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      ((tendsto_order.mp hsum.tendsto_atTop_zero).2 (1 / 5) (by norm_num))
    exact ⟨K, fun k hk => (hK k hk).le⟩
  let g : ℕ → ℂ := fun k => 1 + c * q ^ (a * k + b)
  have hlog : Summable (fun k : ℕ => Complex.log (g (k + K))) :=
    Summable.of_norm_bounded ((hsum.comp_injective (add_left_injective K)).mul_left 2)
      fun k => zDe (hK (k + K) (Nat.le_add_left K k))
  have hfn : (exp ∘ fun k : ℕ => Complex.log (g (k + K))) = fun k : ℕ => g (k + K) := by
    ext k
    simp only [Function.comp_apply, g]; apply exp_log
    intro h0
    have h1 : ‖c * q ^ (a * (k + K) + b)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    linarith [hK (k + K) (Nat.le_add_left K k)]
  let S : ℂ := exp (∑' k : ℕ, Complex.log (g (k + K)))
  have hexp : HasProd (fun k : ℕ => g (k + K)) S := by
    have hc : HasProd (exp ∘ fun k : ℕ => Complex.log (g (k + K))) S := hlog.hasSum.cexp
    rwa [hfn] at hc
  have hfull : HasProd g ((∏ i ∈ range K, g i) * S) := by
    simpa only [mul_comm S] using hexp.prod_range_mul
  refine ⟨hfull.multipliable, fun hne => ?_⟩
  change (∏' i : ℕ, g i) ≠ 0
  rw [hfull.tprod_eq]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ => hne k) (exp_ne_zero _)
private lemma zB9 {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 - q ^ (a * k + b)) := by
  have h := (zAx (c := -1) hq a b ha).1
  have hf : (fun k : ℕ => 1 + (-1 : ℂ) * q ^ (a * k + b)) = fun k => 1 - q ^ (a * k + b) := by
    ext k; ring
  rwa [hf] at h
private lemma zCd {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a) :
    Multipliable (fun k : ℕ => 1 + q ^ (a * k + b)) := by
  have h := (zAx (c := 1) hq a b ha).1
  have hf : (fun k : ℕ => 1 + (1 : ℂ) * q ^ (a * k + b)) = fun k => 1 + q ^ (a * k + b) := by
    ext k; ring
  rwa [hf] at h
private lemma zBr {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) : (∏' k : ℕ, (1 - q ^ (a * k + b))) ≠ 0 := by
  have h := (zAx (c := -1) hq a b ha).2 fun k => by
    rw [neg_one_mul, ← sub_eq_add_neg]
    exact zC9 hq (Nat.add_pos_right (a * k) hb)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h
private lemma zFe {q : ℂ} (hq : ‖q‖ < 1) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) : (∏' k : ℕ, (1 + q ^ (a * k + b))) ≠ 0 := by
  have h := (zAx (c := 1) hq a b ha).2 fun k => by
    rw [one_mul]; exact zEk hq (Nat.add_pos_right (a * k) hb)
  simpa only [one_mul] using h
private lemma zD6 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∏ j ∈ range N, (1 + r ^ (2 * (j + 1))) ≤ Real.exp (1 / (1 - r ^ 2)) := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  calc ∏ j ∈ range N, (1 + r ^ (2 * (j + 1)))
      ≤ ∏ j ∈ range N, Real.exp (r ^ (2 * (j + 1))) :=
        Finset.prod_le_prod (fun j _ => by positivity) fun j _ =>
          by linarith [Real.add_one_le_exp (r ^ (2 * (j + 1)))]
    _ = Real.exp (∑ j ∈ range N, r ^ (2 * (j + 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 / (1 - r ^ 2)) := by
        apply Real.exp_le_exp.mpr
        calc ∑ j ∈ range N, r ^ (2 * (j + 1))
            ≤ ∑ j ∈ range N, (r ^ 2) ^ j :=
              Finset.sum_le_sum fun j _ => by
                rw [← pow_mul]; exact pow_le_pow_of_le_one hr0 hr1.le (by omega)
          _ ≤ ∑' j : ℕ, (r ^ 2) ^ j :=
              (summable_geometric_of_lt_one (sq_nonneg r) hr2).sum_le_tsum _ fun _ _ =>
                pow_nonneg (sq_nonneg r) _
          _ = 1 / (1 - r ^ 2) := by rw [tsum_geometric_of_lt_one (sq_nonneg r) hr2, one_div]
private lemma zE3 {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ, δ ≤ ‖∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))‖ := by
  have hm : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := by
    simpa only [Nat.mul_add] using zB9 hq 2 2 (by omega)
  have hPne : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) ≠ 0 := by
    simpa only [Nat.mul_add] using zBr hq 2 2 (by omega) (by omega)
  have htend : Tendsto (fun m : ℕ => ‖∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))‖)
      atTop (𝓝 ‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖) :=
    hm.hasProd.tendsto_prod_nat.norm
  have hpos : 0 < ‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖ / 2 := half_pos (norm_pos_iff.mpr hPne)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_order.mp htend).1 _ (half_lt_self (norm_pos_iff.mpr hPne)))
  have hfin : ∀ m : ℕ, 0 < ‖∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))‖ := fun m =>
    norm_pos_iff.mpr (zDj hq m)
  let S : Finset ℝ := (range M).image
    (fun m => ‖∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))‖) ∪
    {‖∏' k : ℕ, (1 - q ^ (2 * (k + 1)))‖ / 2}
  have hSne : S.Nonempty := ⟨_, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
  refine ⟨S.min' hSne, ?_, fun m => ?_⟩
  · obtain ⟨x, hx, hxmin⟩ : ∃ x ∈ S, S.min' hSne = x := ⟨S.min' hSne, S.min'_mem hSne, rfl⟩
    rw [hxmin]
    rcases Finset.mem_union.mp hx with him | hsing
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp him; exact hfin m
    · rw [Finset.mem_singleton.mp hsing]; exact hpos
  · by_cases hmM : m < M
    · exact S.min'_le _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hmM, rfl⟩))
    · exact le_trans (S.min'_le _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        (hM m (by omega)).le
private lemma zEa {q z : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) (N : ℕ) :
    ∏ k ∈ range N, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (∏ j ∈ range (2 * N), (1 - q ^ (2 * (j + 1)))) /
          ((∏ j ∈ range (N - n).toNat, (1 - q ^ (2 * (j + 1)))) *
            (∏ j ∈ range (N + n).toNat, (1 - q ^ (2 * (j + 1))))) *
          (z ^ n * q ^ (n ^ 2)) := by
  let P : ℕ → ℂ := fun m => ∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))
  have hPne : ∀ m, P m ≠ 0 := zDj hq
  have hPsucc : ∀ m, P (m + 1) = P m * (1 - q ^ (2 * (m + 1))) := Finset.prod_range_succ _
  let c : ℕ → ℤ → ℂ := fun M n =>
    if -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) then
      P (2 * M) / (P (M - n).toNat * P (M + n).toNat) * q ^ (n.natAbs ^ 2)
    else 0
  suffices hmain : ∀ M : ℕ,
      ∏ k ∈ range M, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
        ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c M n * z ^ n by
    rw [hmain N]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn; simp only [c, P, hn, and_self, ↓reduceIte, zDg]; ring
  intro M
  induction M with
  | zero =>
    simp only [c, P, Finset.range_zero, Finset.prod_empty, Nat.cast_zero, neg_zero,
      Finset.Icc_self, Finset.sum_singleton, le_refl, and_self, ↓reduceIte, Nat.mul_zero,
      sub_self, add_zero, Int.toNat_zero, mul_one, div_self one_ne_zero, Int.natAbs_zero,
      zero_pow (by omega : 2 ≠ 0), pow_zero, zpow_zero, mul_one]
  | succ K ih =>
    have hshift : ∀ m : ℤ, -(K : ℤ) ≤ m → m < (K : ℤ) →
        q ^ (2 * K + 1) * c K m * (1 - q ^ (2 * ((K - (m + 1)).toNat + 1))) =
          c K (m + 1) * (q ^ (2 * ((K - (m + 1)).toNat + 1)) - q ^ (4 * K + 2)) := by
      intro m hm1 hm2; have hc0 : -(K : ℤ) ≤ m ∧ m ≤ (K : ℤ) := ⟨hm1, hm2.le⟩
      have hc1 : -(K : ℤ) ≤ m + 1 ∧ m + 1 ≤ (K : ℤ) := ⟨by omega, by omega⟩
      simp only [c, hc0, hc1, and_self, ↓reduceIte]; let a := (K - (m + 1)).toNat
      let b := (K + m).toNat; have ha : (K - m).toNat = a + 1 := by dsimp only [a]; omega
      have hb : (K + (m + 1)).toNat = b + 1 := by dsimp only [b]; omega
      have hexp : 2 * K + 1 + m.natAbs ^ 2 = (m + 1).natAbs ^ 2 + 2 * (a + 1) := by
        have h1 : ((2 * K + 1 + m.natAbs ^ 2 : ℕ) : ℤ) =
            (((m + 1).natAbs ^ 2 + 2 * (a + 1) : ℕ) : ℤ) := by
          push_cast; rw [sq_abs, sq_abs]
          have haZ : (a : ℤ) + 1 = (K : ℤ) - m := by dsimp only [a]; omega
          linear_combination -2 * haZ
        exact Nat.cast_injective h1
      have hqsub : q ^ (2 * (a + 1)) * (1 - q ^ (2 * (b + 1))) =
          q ^ (2 * (a + 1)) - q ^ (4 * K + 2) := by
        rw [mul_sub, mul_one, ← pow_add, show 2 * (a + 1) + 2 * (b + 1) = 4 * K + 2 by
          dsimp only [a, b]; omega]
      rw [show (K - (m + 1)).toNat = a from rfl, ha, hb, hPsucc a, hPsucc b]; have hPa := hPne a
      have hPb := hPne b; have h1a := zC9 hq (m := 2 * (a + 1)) (by omega)
      have h1b := zC9 hq (m := 2 * (b + 1)) (by omega)
      have hpow : q ^ (2 * K + 1) * q ^ (m.natAbs ^ 2) =
          q ^ ((m + 1).natAbs ^ 2) * q ^ (2 * (a + 1)) := by
        rw [← pow_add, ← pow_add, hexp]
      rw [← hqsub]
      have hd1 : P a * (1 - q ^ (2 * (a + 1))) * P b ≠ 0 := mul_ne_zero (mul_ne_zero hPa h1a) hPb
      have hd2 : P a * (P b * (1 - q ^ (2 * (b + 1)))) ≠ 0 := mul_ne_zero hPa (mul_ne_zero hPb h1b)
      have hl : q ^ (2 * K + 1) * (P (2 * K) / (P a * (1 - q ^ (2 * (a + 1))) * P b) *
            q ^ (m.natAbs ^ 2)) * (1 - q ^ (2 * (a + 1))) =
          (q ^ (2 * K + 1) * P (2 * K) * q ^ (m.natAbs ^ 2) * (1 - q ^ (2 * (a + 1)))) /
            (P a * (1 - q ^ (2 * (a + 1))) * P b) := by ring
      rw [hl, div_eq_iff hd1]
      have hr : P (2 * K) / (P a * (P b * (1 - q ^ (2 * (b + 1))))) * q ^ ((m + 1).natAbs ^ 2) *
          (q ^ (2 * (a + 1)) * (1 - q ^ (2 * (b + 1)))) * (P a * (1 - q ^ (2 * (a + 1))) * P b) =
          P (2 * K) / (P a * (P b * (1 - q ^ (2 * (b + 1))))) *
            (P a * (P b * (1 - q ^ (2 * (b + 1))))) *
            (q ^ ((m + 1).natAbs ^ 2) * q ^ (2 * (a + 1)) * (1 - q ^ (2 * (a + 1)))) := by ring
      rw [hr, div_mul_cancel₀ _ hd2, ← hpow]; ring
    have hsymm : ∀ n : ℤ, c K (-n) = c K n := by
      intro n
      by_cases hn : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ)
      · have hn' : -(K : ℤ) ≤ -n ∧ -n ≤ (K : ℤ) := ⟨by omega, by omega⟩
        simp only [c, hn, hn', and_self, ↓reduceIte, sub_neg_eq_add, Int.natAbs_neg,
          show (K : ℤ) + -n = (K : ℤ) - n by ring, mul_comm (P (K + n).toNat)]
      · have hn' : ¬(-(K : ℤ) ≤ -n ∧ -n ≤ (K : ℤ)) := by omega
        simp only [c, hn, hn', ↓reduceIte]
    have hstep : ∀ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
        c (K + 1) n = (1 + q ^ (4 * K + 2)) * c K n +
          q ^ (2 * K + 1) * c K (n - 1) + q ^ (2 * K + 1) * c K (n + 1) := by
      intro n hn; rw [Finset.mem_Icc] at hn
      by_cases htop : n = ((K + 1 : ℕ) : ℤ)
      · subst htop
        have h1 : ¬(-(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) ∧ ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ)) := by
          push_cast; omega
        have h2 : -(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) - 1 ∧ ((K + 1 : ℕ) : ℤ) - 1 ≤ (K : ℤ) := by
          push_cast; omega
        have h3 : ¬(-(K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) + 1 ∧ ((K + 1 : ℕ) : ℤ) + 1 ≤ (K : ℤ)) := by
          push_cast; omega
        simp only [c, hn, h1, h2, h3, and_self, ↓reduceIte, mul_zero, add_zero, zero_add]
        rw [show (((K + 1 : ℕ) : ℤ) - ((K + 1 : ℕ) : ℤ)).toNat = 0 by omega,
          show (((K + 1 : ℕ) : ℤ) + ((K + 1 : ℕ) : ℤ)).toNat = 2 * (K + 1) by omega,
          show ((K : ℤ) - (((K + 1 : ℕ) : ℤ) - 1)).toNat = 0 by omega,
          show ((K : ℤ) + (((K + 1 : ℕ) : ℤ) - 1)).toNat = 2 * K by omega,
          show P 0 = 1 from rfl, one_mul, one_mul, div_self (hPne (2 * (K + 1))),
          div_self (hPne (2 * K)),
          show ((K + 1 : ℕ) : ℤ) - 1 = (K : ℤ) by push_cast; ring, Int.natAbs_natCast,
          Int.natAbs_natCast]
        simp only [one_mul, ← pow_add]; congr 1; ring
      · by_cases hbot : n = -((K + 1 : ℕ) : ℤ)
        · subst hbot
          have h1 : ¬(-(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) ∧ -((K + 1 : ℕ) : ℤ) ≤ (K : ℤ)) := by
            push_cast; omega
          have h2 : ¬(-(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) - 1 ∧
              -((K + 1 : ℕ) : ℤ) - 1 ≤ (K : ℤ)) := by push_cast; omega
          have h3 : -(K : ℤ) ≤ -((K + 1 : ℕ) : ℤ) + 1 ∧
              -((K + 1 : ℕ) : ℤ) + 1 ≤ (K : ℤ) := by push_cast; omega
          simp only [c, hn, h1, h2, h3, and_self, ↓reduceIte, mul_zero, add_zero]
          rw [show (((K + 1 : ℕ) : ℤ) - -((K + 1 : ℕ) : ℤ)).toNat = 2 * (K + 1) by omega,
            show (((K + 1 : ℕ) : ℤ) + -((K + 1 : ℕ) : ℤ)).toNat = 0 by omega,
            show ((K : ℤ) - (-((K + 1 : ℕ) : ℤ) + 1)).toNat = 2 * K by omega,
            show ((K : ℤ) + (-((K + 1 : ℕ) : ℤ) + 1)).toNat = 0 by omega,
            show P 0 = 1 from rfl, mul_one, mul_one, div_self (hPne (2 * (K + 1))),
            div_self (hPne (2 * K)),
            show (-((K + 1 : ℕ) : ℤ) + 1).natAbs = K by omega,
            show (-((K + 1 : ℕ) : ℤ)).natAbs = K + 1 by omega]
          simp only [one_mul, ← pow_add]; ring
        · have hmid : -(K : ℤ) ≤ n ∧ n ≤ (K : ℤ) := by push_cast at hn htop hbot; omega
          let a := (K - n).toNat; let b := (K + n).toNat
          have ha1 : 1 - q ^ (2 * (a + 1)) ≠ 0 := zC9 hq (Nat.succ_pos _)
          have hb1 : 1 - q ^ (2 * (b + 1)) ≠ 0 := zC9 hq (Nat.succ_pos _)
          have hleft : q ^ (2 * K + 1) * c K (n - 1) * (1 - q ^ (2 * (a + 1))) =
              c K n * (q ^ (2 * (a + 1)) - q ^ (4 * K + 2)) := by
            by_cases hlow : n = -(K : ℤ)
            · have hno : ¬(-(K : ℤ) ≤ n - 1 ∧ n - 1 ≤ (K : ℤ)) := by omega
              have ha2 : 2 * (a + 1) = 4 * K + 2 := by dsimp only [a]; omega
              simp only [c, hno, ↓reduceIte, mul_zero, zero_mul, ha2, sub_self]
            · simpa only [sub_add_cancel, a] using hshift (n - 1) (by omega) (by omega)
          have hright : q ^ (2 * K + 1) * c K (n + 1) * (1 - q ^ (2 * (b + 1))) =
              c K n * (q ^ (2 * (b + 1)) - q ^ (4 * K + 2)) := by
            by_cases hhigh : n = (K : ℤ)
            · have hno : ¬(-(K : ℤ) ≤ n + 1 ∧ n + 1 ≤ (K : ℤ)) := by omega
              have hb2 : 2 * (b + 1) = 4 * K + 2 := by dsimp only [b]; omega
              simp only [c, hno, ↓reduceIte, mul_zero, zero_mul, hb2, sub_self]
            · have hs := hshift (-n - 1) (by omega) (by omega)
              rw [show -n - 1 + 1 = -n by ring, show -n - 1 = -(n + 1) by ring, hsymm (n + 1),
                hsymm n, show (K - -n).toNat = b by dsimp only [b]; omega] at hs
              exact hs
          have hlhs : c (K + 1) n * ((1 - q ^ (2 * (a + 1))) * (1 - q ^ (2 * (b + 1)))) =
              c K n * ((1 - q ^ (4 * K + 2)) * (1 - q ^ (4 * K + 4))) := by
            simp only [c, hn, hmid, and_self, ↓reduceIte]
            rw [show (((K + 1 : ℕ) : ℤ) - n).toNat = a + 1 by dsimp only [a]; omega,
              show (((K + 1 : ℕ) : ℤ) + n).toNat = b + 1 by dsimp only [b]; omega,
              show (K - n).toNat = a from rfl, show (K + n).toNat = b from rfl,
              show 2 * (K + 1) = 2 * K + 1 + 1 by omega, hPsucc (2 * K + 1), hPsucc (2 * K),
              show 2 * (2 * K + 1) = 4 * K + 2 by omega,
              show 2 * (2 * K + 1 + 1) = 4 * K + 4 by omega, hPsucc a, hPsucc b]
            have hPa := hPne a; have hPb := hPne b; field_simp [hPa, hPb, ha1, hb1]
          apply mul_right_cancel₀ (mul_ne_zero ha1 hb1)
          rw [hlhs]
          have hxy : q ^ (2 * (a + 1)) * q ^ (2 * (b + 1)) = q ^ (4 * K + 4) := by
            rw [← pow_add]; congr 1; dsimp only [a, b]; omega
          calc c K n * ((1 - q ^ (4 * K + 2)) * (1 - q ^ (4 * K + 4)))
              = c K n * ((1 - q ^ (4 * K + 2)) *
                  (1 - q ^ (2 * (a + 1)) * q ^ (2 * (b + 1)))) := by rw [hxy]
            _ = (1 + q ^ (4 * K + 2)) * c K n *
                  ((1 - q ^ (2 * (a + 1))) * (1 - q ^ (2 * (b + 1)))) +
                c K n * (q ^ (2 * (a + 1)) - q ^ (4 * K + 2)) * (1 - q ^ (2 * (b + 1))) +
                c K n * (q ^ (2 * (b + 1)) - q ^ (4 * K + 2)) * (1 - q ^ (2 * (a + 1))) := by ring
            _ = _ := by rw [← hleft, ← hright]; ring
    rw [Finset.prod_range_succ, ih]
    have hexp_fac : (1 + z * q ^ (2 * K + 1)) * (1 + z⁻¹ * q ^ (2 * K + 1)) =
        (1 + q ^ (4 * K + 2)) + q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹ := by
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      calc (1 + z * q ^ (2 * K + 1)) * (1 + z⁻¹ * q ^ (2 * K + 1))
          = 1 + (z * z⁻¹) * (q ^ (2 * K + 1) * q ^ (2 * K + 1)) +
              q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹ := by ring
        _ = _ := by rw [hzz, one_mul, ← pow_add, show 2 * K + 1 + (2 * K + 1) = 4 * K + 2 by omega]
    have hrhs_step : ∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), c (K + 1) n * z ^ n =
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          (1 + q ^ (4 * K + 2)) * c K n * z ^ n) +
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          q ^ (2 * K + 1) * c K (n - 1) * z ^ n) +
        (∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          q ^ (2 * K + 1) * c K (n + 1) * z ^ n) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n hn => by rw [hstep n hn, add_mul, add_mul]
    rw [hexp_fac, hrhs_step]
    have hs0 : (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K n * z ^ n) * (1 + q ^ (4 * K + 2)) =
        ∑ n ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
          (1 + q ^ (4 * K + 2)) * c K n * z ^ n := by
      rw [Finset.sum_mul]
      have hcomm : ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K n * z ^ n * (1 + q ^ (4 * K + 2)) =
          ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 + q ^ (4 * K + 2)) * c K n * z ^ n :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hcomm]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) (fun n _ hnot => ?_)
      rw [Finset.mem_Icc] at hnot; simp only [c, hnot, ↓reduceIte, mul_zero, zero_mul]
    rw [show (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) *
        (1 + q ^ (4 * K + 2) + q ^ (2 * K + 1) * z + q ^ (2 * K + 1) * z⁻¹) =
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (1 + q ^ (4 * K + 2)) +
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (q ^ (2 * K + 1) * z) +
        (∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x) * (q ^ (2 * K + 1) * z⁻¹) by ring]
    rw [hs0]; congr 1
    · apply congrArg (_ + ·)
      rw [Finset.sum_mul]
      have h1 : ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x * (q ^ (2 * K + 1) * z) =
          ∑ n ∈ Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) + 1),
            q ^ (2 * K + 1) * c K (n - 1) * z ^ n := by
        refine Finset.sum_bij (fun m _ => m + 1)
          (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun n hn => ⟨n - 1, by rw [Finset.mem_Icc] at hn ⊢; omega, sub_add_cancel n 1⟩)
          fun m _ => by rw [add_sub_cancel_right, zpow_add_one₀ hz]; ring
      rw [h1]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hno : ¬(-(K : ℤ) ≤ n - 1 ∧ n - 1 ≤ (K : ℤ)) := by push_cast at hn; omega
      simp only [c, hno, ↓reduceIte, mul_zero, zero_mul]
    · rw [Finset.sum_mul]
      have h1 : ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), c K x * z ^ x * (q ^ (2 * K + 1) * z⁻¹) =
          ∑ n ∈ Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) - 1),
            q ^ (2 * K + 1) * c K (n + 1) * z ^ n := by
        refine Finset.sum_bij (fun m _ => m - 1)
          (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; omega)
          (fun _ _ _ _ h => by linarith)
          (fun n hn => ⟨n + 1, by rw [Finset.mem_Icc] at hn ⊢; omega, add_sub_cancel_right n 1⟩)
          fun m _ => by rw [sub_add_cancel, zpow_sub_one₀ hz]; ring
      rw [h1]
      refine Finset.sum_subset (fun n hn => by
          rw [Finset.mem_Icc] at hn ⊢; push_cast; omega) fun n hn hnot => ?_
      rw [Finset.mem_Icc] at hn hnot
      have hno : ¬(-(K : ℤ) ≤ n + 1 ∧ n + 1 ≤ (K : ℤ)) := by push_cast at hn; omega
      simp only [c, hno, ↓reduceIte, mul_zero, zero_mul]
private lemma zD7 {F : ℕ → ℤ → ℂ} {f : ℤ → ℂ} {g : ℤ → ℝ}
    (hg : Summable g) (hpw : ∀ n : ℤ, Tendsto (fun N : ℕ => F N n) atTop (𝓝 (f n)))
    (hbd : ∀ N : ℕ, ∀ n : ℤ, ‖F N n‖ ≤ g n) :
    Tendsto (fun N : ℕ => ∑' n : ℤ, F N n) atTop (𝓝 (∑' n : ℤ, f n)) := by
  have hg_nn : ∀ n : ℤ, 0 ≤ g n := fun n => le_trans (norm_nonneg _) (hbd 0 n)
  have hf_bd : ∀ n : ℤ, ‖f n‖ ≤ g n := fun n =>
    le_of_tendsto (hpw n).norm (Filter.Eventually.of_forall fun N => hbd N n)
  have hF_sum : ∀ N : ℕ, Summable (F N) := fun N =>
    Summable.of_norm_bounded hg fun n => hbd N n
  have hf_sum : Summable f := Summable.of_norm_bounded hg hf_bd; rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) < ε / 4 := by
    obtain ⟨s, hs⟩ := eventually_atTop.mp
      ((tendsto_order.mp hg.hasSum).1 (∑' n : ℤ, g n - ε / 4) (by linarith))
    refine ⟨s, ?_⟩
    have hsplit : (∑ n ∈ s, g n) + ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) = ∑' n : ℤ, g n := by
      have hite : Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else g n) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact hg_nn n])
          (fun n => by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg
      have hfin : Summable (fun n : ℤ => if n ∈ s then g n else 0) :=
        summable_of_ne_finset_zero (s := s) fun n hn => if_neg hn
      rw [show (∑ n ∈ s, g n) = ∑' n : ℤ, (if n ∈ s then g n else 0) by
        rw [tsum_eq_sum fun n hn => if_neg hn]
        exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm, ← hfin.tsum_add hite]
      exact tsum_congr fun n => by split_ifs <;> simp only [add_zero, zero_add]
    linarith [hs s Finset.Subset.rfl]
  have hfin_tend : Tendsto (fun N : ℕ => ∑ n ∈ s, (F N n - f n)) atTop
      (𝓝 (∑ _n ∈ s, (0 : ℂ))) :=
    tendsto_finsetSum s fun n _ => by simpa only [sub_self] using (hpw n).sub_const (f n)
  simp only [Finset.sum_const_zero] at hfin_tend
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  rw [dist_eq_norm, ← (hF_sum N).tsum_sub hf_sum]
  have hite_g : Summable (fun n : ℤ => if n ∈ s then (0 : ℝ) else 2 * g n) := by
    have : (fun n : ℤ => if n ∈ s then (0 : ℝ) else 2 * g n) =
        fun n : ℤ => 2 * (if n ∈ s then (0 : ℝ) else g n) := by
      ext n; split_ifs <;> ring
    rw [this]
    exact (Summable.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact hg_nn n])
      (fun n => by split_ifs <;> [exact hg_nn n; exact le_rfl]) hg).mul_left 2
  have hdecomp : (∑' n : ℤ, (F N n - f n)) =
      (∑ n ∈ s, (F N n - f n)) + ∑' n : ℤ, (if n ∈ s then 0 else F N n - f n) := by
    have h1 : Summable (fun n : ℤ => if n ∈ s then F N n - f n else 0) :=
      summable_of_ne_finset_zero (s := s) fun n hn => if_neg hn
    have h2 : Summable (fun n : ℤ => if n ∈ s then 0 else F N n - f n) :=
      Summable.of_norm_bounded hite_g fun n => by
        split_ifs
        · simp only [norm_zero, le_refl]
        · calc ‖F N n - f n‖ ≤ ‖F N n‖ + ‖f n‖ := norm_sub_le _ _
            _ ≤ 2 * g n := by linarith [hbd N n, hf_bd n]
    rw [show (∑ n ∈ s, (F N n - f n)) = ∑' n : ℤ, (if n ∈ s then F N n - f n else 0) by
      rw [tsum_eq_sum fun n hn => if_neg hn]
      exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm, ← h1.tsum_add h2]
    exact tsum_congr fun n => by split_ifs <;> simp only [add_zero, zero_add]
  have htail : ‖∑' n : ℤ, (if n ∈ s then 0 else F N n - f n)‖ ≤ 2 * (ε / 4) := by
    have hpt : ∀ n : ℤ, ‖if n ∈ s then (0 : ℂ) else F N n - f n‖ ≤
        if n ∈ s then (0 : ℝ) else 2 * g n := fun n => by
      split_ifs
      · simp only [norm_zero, le_refl]
      · linarith [norm_sub_le (F N n) (f n), hbd N n, hf_bd n]
    have hsn : Summable (fun n : ℤ => ‖if n ∈ s then (0 : ℂ) else F N n - f n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hite_g
    have h1 : ‖∑' n : ℤ, (if n ∈ s then 0 else F N n - f n)‖ ≤
        ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else 2 * g n) :=
      (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hpt hite_g)
    have h2 : ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else 2 * g n) =
        2 * ∑' n : ℤ, (if n ∈ s then (0 : ℝ) else g n) := by
      rw [← tsum_mul_left]; exact tsum_congr fun n => by split_ifs <;> ring
    linarith [h1, h2, hs]
  have hhead : ‖∑ n ∈ s, (F N n - f n)‖ < ε / 2 := by simpa only [dist_zero_right] using hN0 N hN
  rw [hdecomp]
  linarith [norm_add_le (∑ n ∈ s, (F N n - f n)) (∑' n : ℤ, (if n ∈ s then 0 else F N n - f n))]

private lemma zE4 (q z : ℂ) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasProd
      (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) *
        (1 + z⁻¹ * q ^ (2 * k + 1)))
      (∑' n : ℤ, z ^ n * q ^ (n ^ 2)) := by
  have hm1 : Multipliable (fun k : ℕ => 1 - q ^ (2 * (k + 1))) := by
    simpa only [Nat.mul_add] using zB9 hq 2 2 (by omega)
  have hm2 : Multipliable (fun k : ℕ => 1 + z * q ^ (2 * k + 1)) :=
    (zAx (c := z) hq 2 1 (by omega)).1
  have hm3 : Multipliable (fun k : ℕ => 1 + z⁻¹ * q ^ (2 * k + 1)) :=
    (zAx (c := z⁻¹) hq 2 1 (by omega)).1
  have hmp : HasProd
      (fun k : ℕ => (1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) *
        (1 + z⁻¹ * q ^ (2 * k + 1)))
      ((∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1)))) := by
    have h1' : HasProd (fun k : ℕ => 1 - q ^ (2 * k + 2))
        (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) := by
      simpa only [Nat.mul_add] using hm1.hasProd
    exact (h1'.mul hm2.hasProd).mul hm3.hasProd
  suffices heq : (∏' k : ℕ, (1 - q ^ (2 * (k + 1)))) * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
      (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1))) = ∑' n : ℤ, z ^ n * q ^ (n ^ 2) by
    rwa [← heq]
  let P : ℕ → ℂ := fun m => ∏ j ∈ range m, (1 - q ^ (2 * (j + 1)))
  let Pinf : ℂ := ∏' k : ℕ, (1 - q ^ (2 * (k + 1)))
  have hPtend : Tendsto P atTop (𝓝 Pinf) := hm1.hasProd.tendsto_prod_nat
  have hPinf_ne : Pinf ≠ 0 := by
    dsimp only [Pinf]
    simpa only [Nat.mul_add] using zBr hq 2 2 (by omega) (by omega)
  let F : ℕ → ℤ → ℂ := fun N n =>
    if -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) then
      P N * (P (2 * N) / (P (N - n).toNat * P (N + n).toNat)) * (z ^ n * q ^ (n ^ 2))
    else 0
  have hnat_tend : Tendsto
      (fun N : ℕ => ∏ k ∈ range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))))
      atTop (𝓝 (Pinf * (∏' k : ℕ, (1 + z * q ^ (2 * k + 1))) *
        (∏' k : ℕ, (1 + z⁻¹ * q ^ (2 * k + 1))))) :=
    hmp.tendsto_prod_nat
  have hprod_eq : ∀ N : ℕ, ∏ k ∈ range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
      ∑' n : ℤ, F N n := by
    intro N
    have hsplit : ∏ k ∈ range N,
        ((1 - q ^ (2 * k + 2)) * (1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) =
        P N * ∏ k ∈ range N, ((1 + z * q ^ (2 * k + 1)) * (1 + z⁻¹ * q ^ (2 * k + 1))) := by
      simp only [P, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_assoc]
    rw [hsplit, zEa hq hz N, Finset.mul_sum,
      tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn => by
        rw [Finset.mem_Icc] at hn; simp only [F, hn, ↓reduceIte]]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn; simp only [F, P, hn, and_self, ↓reduceIte, mul_assoc]
  obtain ⟨δ, hδ, hPlow⟩ := zE3 hq
  let M : ℝ := Real.exp (1 / (1 - ‖q‖ ^ 2))
  have hPup : ∀ m : ℕ, ‖P m‖ ≤ M := fun m => by
    calc ‖P m‖ ≤ ∏ j ∈ range m, ‖1 - q ^ (2 * (j + 1))‖ := (norm_prod _ _).le
      _ ≤ ∏ j ∈ range m, (1 + ‖q‖ ^ (2 * (j + 1))) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => by
            simpa only [norm_one, norm_pow] using norm_sub_le (1 : ℂ) (q ^ (2 * (j + 1)))
      _ ≤ M := zD6 (norm_nonneg q) hq m
  let C : ℝ := M ^ 2 / δ ^ 2
  have hF_bound : ∀ N : ℕ, ∀ n : ℤ, ‖F N n‖ ≤ C * ‖z ^ n * q ^ (n ^ 2)‖ := by
    intro N n
    by_cases hn : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ)
    · simp only [F, hn, and_self, ↓reduceIte]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [norm_mul, norm_div, norm_mul]
      have hnum : ‖P N‖ * ‖P (2 * N)‖ ≤ M ^ 2 := by
        rw [sq]
        exact mul_le_mul (hPup N) (hPup (2 * N)) (norm_nonneg _) (le_trans (norm_nonneg _) (hPup 0))
      have hden : δ ^ 2 ≤ ‖P (N - n).toNat‖ * ‖P (N + n).toNat‖ := by
        rw [sq]; exact mul_le_mul (hPlow _) (hPlow _) hδ.le (le_trans hδ.le (hPlow _))
      rw [← mul_div_assoc]; exact div_le_div₀ (sq_nonneg M) hnum (sq_pos_of_pos hδ) hden
    · simp only [F, hn, ↓reduceIte, norm_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg M) (sq_nonneg δ)) (norm_nonneg _)
  have hF_pw : ∀ n : ℤ, Tendsto (fun N : ℕ => F N n) atTop (𝓝 (z ^ n * q ^ (n ^ 2))) := by
    intro n
    have hcoeff : Tendsto
        (fun N : ℕ => P N * (P (2 * N) / (P (N - n).toNat * P (N + n).toNat)) *
          (z ^ n * q ^ (n ^ 2)))
        atTop (𝓝 (Pinf * (Pinf / (Pinf * Pinf)) * (z ^ n * q ^ (n ^ 2)))) := by
      have h2N : Tendsto (fun N : ℕ => P (2 * N)) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
          fun b => ⟨b, by omega⟩)
      have hsub : Tendsto (fun N : ℕ => P (N - n).toNat) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop.mpr fun b =>
          eventually_atTop.mpr ⟨(b + n.natAbs : ℕ), fun N hN => by omega⟩)
      have hadd : Tendsto (fun N : ℕ => P (N + n).toNat) atTop (𝓝 Pinf) :=
        hPtend.comp (tendsto_atTop.mpr fun b =>
          eventually_atTop.mpr ⟨(b + n.natAbs : ℕ), fun N hN => by omega⟩)
      exact (hPtend.mul (h2N.div (hsub.mul hadd) (mul_ne_zero hPinf_ne hPinf_ne))).mul_const _
    have hsimp : Pinf * (Pinf / (Pinf * Pinf)) * (z ^ n * q ^ (n ^ 2)) = z ^ n * q ^ (n ^ 2) := by
      have : Pinf * (Pinf / (Pinf * Pinf)) = 1 := by field_simp [hPinf_ne]
      rw [this, one_mul]
    rw [hsimp] at hcoeff
    exact hcoeff.congr' (eventually_atTop.mpr ⟨n.natAbs, fun N hN => by
      have hn : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := ⟨by omega, by omega⟩
      simp only [F, hn, and_self, ↓reduceIte]⟩)
  have htsum_tend : Tendsto (fun N : ℕ => ∑' n : ℤ, F N n) atTop
      (𝓝 (∑' n : ℤ, z ^ n * q ^ (n ^ 2))) :=
    zD7 ((zD1 hq hz).norm.mul_left C) hF_pw hF_bound
  simp_rw [hprod_eq] at hnat_tend
  exact tendsto_nhds_unique hnat_tend htsum_tend

private lemma zD8 {s q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 + s * q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + s * q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 + s * q ^ (k + 1)) := by
  let f : ℕ → ℂ := fun k => 1 + s * q ^ (k + 1)
  have h1 : Multipliable (fun k : ℕ => f (2 * k)) :=
    (zAx (c := s) hq 2 1 (by omega)).1
  have h2 : Multipliable (fun k : ℕ => f (2 * k + 1)) :=
    (zAx (c := s) hq 2 2 (by omega)).1
  have h3 : Multipliable f := by
    simpa only [f, one_mul] using (zAx (c := s) hq 1 1 (by omega)).1
  have hfeq : ∀ N : ℕ, (∏ k ∈ range N, f (2 * k)) * (∏ k ∈ range N, f (2 * k + 1)) =
        ∏ k ∈ range (2 * N), f k := by
    intro N
    induction N with
    | zero => simp only [Finset.range_zero, Finset.prod_empty, mul_one, Nat.mul_zero]
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      ring
  have ht1 : Tendsto
      (fun N : ℕ => (∏ k ∈ range N, f (2 * k)) * (∏ k ∈ range N, f (2 * k + 1)))
      atTop (𝓝 ((∏' k : ℕ, f (2 * k)) * (∏' k : ℕ, f (2 * k + 1)))) :=
    h1.hasProd.tendsto_prod_nat.mul h2.hasProd.tendsto_prod_nat
  have hdouble : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨b, fun N hN => by omega⟩
  have ht2 : Tendsto (fun N : ℕ => ∏ k ∈ range (2 * N), f k) atTop (𝓝 (∏' k : ℕ, f k)) :=
    h3.hasProd.tendsto_prod_nat.comp hdouble
  simp_rw [hfeq] at ht1
  exact tendsto_nhds_unique ht1 ht2
private lemma zEm {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2))) *
      (∏' k : ℕ, (1 + q ^ (2 * k + 1))) = 1 := by
  have hm_all_add := zCd hq 1 1 (by omega)
  have hm_all_sub := zB9 hq 1 1 (by omega)
  have hadd : (∏' k : ℕ, (1 + q ^ (2 * k + 1))) * (∏' k : ℕ, (1 + q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 + q ^ (k + 1)) := by
    simpa only [one_mul] using zD8 (s := 1) hq
  have hsub : (∏' k : ℕ, (1 - q ^ (2 * k + 1))) * (∏' k : ℕ, (1 - q ^ (2 * k + 2))) =
      ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using zD8 (s := -1) hq
  have hsq : (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 + q ^ (k + 1))) =
      ∏' k : ℕ, (1 - q ^ (2 * k + 2)) := by
    have hm : (∏' k : ℕ, (1 - q ^ (k + 1)) * (1 + q ^ (k + 1))) =
        (∏' k : ℕ, (1 - q ^ (k + 1))) * (∏' k : ℕ, (1 + q ^ (k + 1))) := by
      simpa only [one_mul] using (hm_all_sub.hasProd.mul hm_all_add.hasProd).tprod_eq
    rw [← hm]
    refine tprod_congr fun k => ?_
    calc (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) = 1 - q ^ (k + 1) * q ^ (k + 1) := by ring
      _ = 1 - q ^ (2 * k + 2) := by rw [← pow_add, show k + 1 + (k + 1) = 2 * k + 2 by omega]
  have heven_ne := zBr hq 2 2 (by omega) (by omega)
  apply mul_right_cancel₀ heven_ne
  set A := ∏' k : ℕ, (1 - q ^ (2 * k + 1))
  set B := ∏' k : ℕ, (1 + q ^ (2 * k + 2))
  set C := ∏' k : ℕ, (1 + q ^ (2 * k + 1))
  set D := ∏' k : ℕ, (1 - q ^ (2 * k + 2))
  calc A * B * C * D = (A * D) * (C * B) := by ring
    _ = D := by rw [hsub, hadd, hsq]
    _ = 1 * D := (one_mul D).symm

private lemma zAq {τ : ℂ} (hτ : 0 < τ.im) :
    ‖exp (↑pi * I * τ)‖ < 1 := by
  rw [norm_exp]
  have hre : (↑pi * I * τ).re = -pi * τ.im := by
    simp only [mul_re, mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, zero_mul, add_zero, zero_sub, neg_mul]
  rw [hre, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hτ

private lemma zDu {q w : ℂ} (hq : ‖q‖ < 1) (hw : w ≠ 0) :
    (∑' n : ℤ, w ^ n * q ^ (n ^ 2)) =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * w) *
        (1 + q ^ (2 * n + 1) * w⁻¹) := by
  have hj := (zE4 q w hq hw).tprod_eq.symm
  rw [hj]
  exact tprod_congr fun n => by
    rw [show 2 * n + 2 = 2 * (n + 1) by omega]; ring

private lemma zD2 (z τ : ℂ) :
    jacobiTheta₂ z τ =
      ∑' n : ℤ, exp (2 * ↑pi * I * z) ^ n * exp (↑pi * I * τ) ^ (n ^ 2) := by
  rw [jacobiTheta₂]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_int_mul, ← exp_int_mul, ← exp_add]
  congr 1; push_cast; ring

private lemma zAv (z τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (pi * Complex.I * τ)
    let w := Complex.exp (2 * pi * Complex.I * z)
    zA2 z τ =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * w) *
        (1 + q ^ (2 * n + 1) * w⁻¹) := by
  dsimp only
  rw [zA2, zD2]
  exact zDu (zAq hτ) (exp_ne_zero _)

private lemma zAy (z τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (pi * Complex.I * τ)
    let w := Complex.exp (2 * pi * Complex.I * z)
    zA0 z τ =
      ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1) * w) *
        (1 - q ^ (2 * n + 1) * w⁻¹) := by
  dsimp only
  have h0 := zAv (z + 1 / 2) τ hτ
  dsimp only at h0
  have hw : exp (2 * ↑pi * I * (z + 1 / 2)) = -exp (2 * ↑pi * I * z) := by
    rw [show 2 * ↑pi * I * (z + 1 / 2) = 2 * ↑pi * I * z + ↑pi * I by ring,
      exp_add, exp_pi_mul_I, mul_neg_one]
  have hwi : (-exp (2 * ↑pi * I * z))⁻¹ = -(exp (2 * ↑pi * I * z))⁻¹ := by
    rw [inv_neg]
  rw [zA0, ← zA2, h0, hw, hwi]
  exact tprod_congr fun n => by ring

private lemma zCr {f : ℕ → ℂ} (hf : Multipliable f)
    (h1 : Multipliable (fun n : ℕ => f (n + 1))) :
    (∏' n : ℕ, f n) = f 0 * ∏' n : ℕ, f (n + 1) := by
  have hfin : ∀ N : ℕ, (∏ k ∈ range (N + 1), f k) =
      f 0 * ∏ k ∈ range N, f (k + 1) := by
    intro N; rw [Finset.prod_range_succ', mul_comm]
  have ht1 : Tendsto (fun N : ℕ => ∏ k ∈ range (N + 1), f k) atTop (𝓝 (∏' n : ℕ, f n)) :=
    hf.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ => f 0 * ∏ k ∈ range N, f (k + 1)) atTop
      (𝓝 (f 0 * ∏' n : ℕ, f (n + 1))) :=
    h1.hasProd.tendsto_prod_nat.const_mul (f 0)
  simp_rw [hfin] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma zAz (z τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (pi * Complex.I * τ)
    let w := Complex.exp (2 * pi * Complex.I * z)
    zA1 z τ =
      2 * Complex.exp (pi * Complex.I * τ / 4) * Complex.cos (pi * z) *
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 1)) * w) *
          (1 + q ^ (2 * (n + 1)) * w⁻¹) := by
  dsimp only
  set q := exp (↑pi * I * τ)
  set w := exp (2 * ↑pi * I * z)
  have hq : ‖q‖ < 1 := zAq hτ
  have h0 := zAv (z + τ / 2) τ hτ
  dsimp only at h0
  have hwq : exp (2 * ↑pi * I * (z + τ / 2)) = w * q := by
    dsimp only [w, q]; rw [← exp_add]; congr 1; ring
  have hm1 : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
      zB9 hq 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 + q ^ (2 * (n + 1)) * w) := by
    simpa only [mul_comm w, show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
      (zAx (c := w) hq 2 2 (by omega)).1
  have hm3 : Multipliable (fun n : ℕ => 1 + q ^ (2 * n) * w⁻¹) := by
    simpa only [mul_comm w⁻¹, Nat.add_zero] using
      (zAx (c := w⁻¹) hq 2 0 (by omega)).1
  have hm3s : Multipliable (fun n : ℕ => 1 + q ^ (2 * (n + 1)) * w⁻¹) := by
    simpa only [mul_comm w⁻¹, show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
      (zAx (c := w⁻¹) hq 2 2 (by omega)).1
  have hrewrite : (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * (w * q)) *
      (1 + q ^ (2 * n + 1) * (w * q)⁻¹)) =
      (1 + w⁻¹) * ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 1)) * w) *
        (1 + q ^ (2 * (n + 1)) * w⁻¹) := by
    have hqne : q ≠ 0 := exp_ne_zero _
    have hcongr : (fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * (w * q)) *
        (1 + q ^ (2 * n + 1) * (w * q)⁻¹)) =
        fun n : ℕ => ((1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 1)) * w)) *
          (1 + q ^ (2 * n) * w⁻¹) := by
      ext n
      have h1 : q ^ (2 * n + 1) * (w * q) = q ^ (2 * (n + 1)) * w := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pow_succ]; ring
      have h2 : q ^ (2 * n + 1) * (w * q)⁻¹ = q ^ (2 * n) * w⁻¹ := by
        rw [mul_inv, pow_succ]; field_simp [hqne]
      rw [h1, h2]
    rw [hcongr, ((hm1.hasProd.mul hm2.hasProd).mul hm3.hasProd).tprod_eq,
      zCr hm3 hm3s, pow_zero, one_mul]
    rw [show ((∏' b : ℕ, (1 - q ^ (2 * (b + 1)))) * ∏' b : ℕ, (1 + q ^ (2 * (b + 1)) * w)) *
        ((1 + w⁻¹) * ∏' n : ℕ, (1 + q ^ (2 * (n + 1)) * w⁻¹)) =
      (1 + w⁻¹) * (((∏' b : ℕ, (1 - q ^ (2 * (b + 1)))) *
        ∏' b : ℕ, (1 + q ^ (2 * (b + 1)) * w)) *
        ∏' b : ℕ, (1 + q ^ (2 * (b + 1)) * w⁻¹)) by ring,
      ← ((hm1.hasProd.mul hm2.hasProd).mul hm3s.hasProd).tprod_eq]
  have hcos : exp (↑pi * I * τ / 4 + ↑pi * I * z) * (1 + w⁻¹) =
      2 * exp (↑pi * I * τ / 4) * Complex.cos (↑pi * z) := by
    have hwi : exp (↑pi * I * z) * w⁻¹ = exp (-(↑pi * z) * I) := by
      dsimp only [w]; rw [← exp_neg, ← exp_add]; congr 1; ring
    rw [exp_add, Complex.cos, mul_add, mul_one, mul_assoc _ _ w⁻¹, hwi,
      show ↑pi * I * z = ↑pi * z * I by ring]
    ring
  rw [zA1, ← zA2, h0, hwq, hrewrite, ← mul_assoc, hcos]

private lemma zAr (z τ : ℂ) (hτ : 0 < τ.im) :
    let q := Complex.exp (pi * Complex.I * τ)
    let w := Complex.exp (2 * pi * Complex.I * z)
    zA3 z τ =
      2 * Complex.exp (pi * Complex.I * τ / 4) * Complex.sin (pi * z) *
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1)) * w) *
          (1 - q ^ (2 * (n + 1)) * w⁻¹) := by
  dsimp only
  have h10 := zAz (z + 1 / 2) τ hτ
  dsimp only at h10
  have hw : exp (2 * ↑pi * I * (z + 1 / 2)) = -exp (2 * ↑pi * I * z) := by
    rw [show 2 * ↑pi * I * (z + 1 / 2) = 2 * ↑pi * I * z + ↑pi * I by ring,
      exp_add, exp_pi_mul_I, mul_neg_one]
  have hcos : Complex.cos (↑pi * (z + 1 / 2)) = -Complex.sin (↑pi * z) := by
    rw [show ↑pi * (z + 1 / 2) = ↑pi * z + ↑pi / 2 by ring,
      Complex.cos_add, show (↑pi : ℂ) / 2 = ↑(pi / 2) by push_cast; ring,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two,
      ofReal_zero, ofReal_one]
    ring
  have hrel : zA3 z τ = -zA1 (z + 1 / 2) τ := by
    rw [zA3, zA1,
      show ↑pi * I * τ / 4 + ↑pi * I * (z + 1 / 2) =
        (↑pi * I * τ / 4 + ↑pi * I * z) + ↑(pi / 2) * I by push_cast; ring,
      Complex.exp_add (_ + _) (↑(pi / 2) * I), exp_mul_I,
      show (↑(pi / 2) : ℂ).cos = 0 by rw [← ofReal_cos, Real.cos_pi_div_two, ofReal_zero],
      show (↑(pi / 2) : ℂ).sin = 1 by rw [← ofReal_sin, Real.sin_pi_div_two, ofReal_one]]
    ring
  rw [hrel, h10, hw, inv_neg, hcos]
  have hp : (∏' n : ℕ, (1 - exp (↑pi * I * τ) ^ (2 * (n + 1))) *
      (1 + exp (↑pi * I * τ) ^ (2 * (n + 1)) * -exp (2 * ↑pi * I * z)) *
      (1 + exp (↑pi * I * τ) ^ (2 * (n + 1)) * -(exp (2 * ↑pi * I * z))⁻¹)) =
      ∏' n : ℕ, (1 - exp (↑pi * I * τ) ^ (2 * (n + 1))) *
        (1 - exp (↑pi * I * τ) ^ (2 * (n + 1)) * exp (2 * ↑pi * I * z)) *
        (1 - exp (↑pi * I * τ) ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * z))⁻¹) :=
    tprod_congr fun n => by ring
  rw [hp]; ring

private lemma zA8 {q : ℂ} (hq : ‖q‖ < 1) : zA7 q ≠ 0 := by
  rw [zA7]
  simpa only [one_mul] using zBr hq 1 1 (by omega) (by omega)

private lemma zB1 {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) = zA7 q / zA7 (q ^ 2) ∧
      (∏' n : ℕ, (1 + q ^ (n + 1))) = zA7 (q ^ 2) / zA7 q ∧
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
        zA7 (q ^ 2) ^ 2 / (zA7 q * zA7 (q ^ 4)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have he1 := zA8 hq
  have he2 := zA8 hq2
  have he4 := zA8 hq4
  have hev : (∏' n : ℕ, (1 - q ^ (2 * n + 2))) = zA7 (q ^ 2) := by
    rw [zA7]; exact tprod_congr fun n => by
      rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
  have hev_add : (∏' n : ℕ, (1 + q ^ (2 * n + 2))) = ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) :=
    tprod_congr fun n => by rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
  have h1 : (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * zA7 (q ^ 2) = zA7 q := by
    rw [← hev, zA7]
    simpa only [neg_one_mul, ← sub_eq_add_neg] using zD8 (s := -1) hq
  have h2_gen : ∀ {u : ℂ}, ‖u‖ < 1 →
      zA7 u * (∏' n : ℕ, (1 + u ^ (n + 1))) = zA7 (u ^ 2) := by
    intro u hu
    have hms := zB9 hu 1 1 (by omega)
    have hma := zCd hu 1 1 (by omega)
    simp only [one_mul] at hms hma
    rw [zA7, zA7, ← (hms.hasProd.mul hma.hasProd).tprod_eq]
    refine tprod_congr fun n => ?_
    rw [← pow_mul, show 2 * (n + 1) = (n + 1) + (n + 1) by omega, pow_add]; ring
  have h2 := h2_gen hq
  have h2_sq : zA7 (q ^ 2) * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))) = zA7 (q ^ 4) := by
    simpa only [show (q ^ 2) ^ 2 = q ^ 4 by ring] using h2_gen hq2
  have hodd_eq : (∏' n : ℕ, (1 - q ^ (2 * n + 1))) = zA7 q / zA7 (q ^ 2) :=
    (eq_div_iff he2).mpr h1
  have hadd_eq : (∏' n : ℕ, (1 + q ^ (n + 1))) = zA7 (q ^ 2) / zA7 q :=
    (eq_div_iff he1).mpr (by rw [mul_comm]; exact h2)
  have hadd2_eq : (∏' n : ℕ, (1 + q ^ (2 * n + 2))) = zA7 (q ^ 4) / zA7 (q ^ 2) := by
    rw [hev_add]; exact (eq_div_iff he2).mpr (by rw [mul_comm]; exact h2_sq)
  refine ⟨hodd_eq, hadd_eq, ?_⟩
  have h3 := zEm hq
  rw [hodd_eq, hadd2_eq] at h3
  rw [eq_div_iff (mul_ne_zero he1 he4)]
  have h3' : zA7 q * zA7 (q ^ 4) * (∏' n : ℕ, (1 + q ^ (2 * n + 1))) =
      zA7 (q ^ 2) ^ 2 := by
    field_simp [he1, he2, he4] at h3; linear_combination h3
  linear_combination h3'

private lemma zAp {τ : ℂ} (hτ : 0 < τ.im) :
    let q := Complex.exp (pi * Complex.I * τ)
    zA0 0 τ = zA7 q ^ 2 / zA7 (q ^ 2) ∧
      zA2 0 τ = zA7 (q ^ 2) ^ 5 / (zA7 q ^ 2 * zA7 (q ^ 4) ^ 2) ∧
      zA1 0 τ =
        2 * Complex.exp (pi * Complex.I * τ / 4) *
          zA7 (q ^ 4) ^ 2 / zA7 (q ^ 2) := by
  dsimp only
  set q := exp (↑pi * I * τ)
  have hq : ‖q‖ < 1 := zAq hτ
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have he1 := zA8 hq
  have he2 := zA8 hq2
  have he4 := zA8 hq4
  obtain ⟨hodd_sub, _, hodd_add⟩ := zB1 hq
  have ⟨_, hadd_q2, _⟩ := zB1 hq2
  have hev : (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) = zA7 (q ^ 2) := by
    rw [zA7]; exact tprod_congr fun n => by rw [← pow_mul]
  have hev_add : (∏' n : ℕ, (1 + q ^ (2 * (n + 1)))) = zA7 (q ^ 4) / zA7 (q ^ 2) := by
    rw [show (fun n : ℕ => 1 + q ^ (2 * (n + 1))) = fun n : ℕ => 1 + (q ^ 2) ^ (n + 1) by
      ext n; rw [← pow_mul], hadd_q2, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  have hm_ev : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hq 2 2 (by omega)
  have hm_os : Multipliable (fun n : ℕ => 1 - q ^ (2 * n + 1)) := zB9 hq 2 1 (by omega)
  have hm_oa : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + 1)) := zCd hq 2 1 (by omega)
  have hm_ea : Multipliable (fun n : ℕ => 1 + q ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zCd hq 2 2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h := zAy 0 τ hτ
    dsimp only at h
    simp only [mul_zero, exp_zero, inv_one, mul_one] at h
    rw [h, ((hm_ev.hasProd.mul hm_os.hasProd).mul hm_os.hasProd).tprod_eq, hev, hodd_sub]
    field_simp [he2]
  · have h := zAv 0 τ hτ
    dsimp only at h
    simp only [mul_zero, exp_zero, inv_one, mul_one] at h
    rw [h, ((hm_ev.hasProd.mul hm_oa.hasProd).mul hm_oa.hasProd).tprod_eq, hev, hodd_add]
    field_simp [he1, he4]
  · have h := zAz 0 τ hτ
    dsimp only at h
    simp only [mul_zero, exp_zero, inv_one, mul_one, Complex.cos_zero] at h
    rw [h, ((hm_ev.hasProd.mul hm_ea.hasProd).mul hm_ea.hasProd).tprod_eq, hev, hev_add]
    field_simp [he2]

private lemma zBf {q c : ℂ} (hq : ‖q‖ < 1) (hc : ‖c‖ = 1)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∏' n : ℕ, (1 + q ^ (a * n + b) * c)) ≠ 0 := by
  have h1 := (zAx (c := c) hq a b ha).2
  have hne : ∀ n : ℕ, 1 + c * q ^ (a * n + b) ≠ 0 := by
    intro n h0
    have hn : ‖c * q ^ (a * n + b)‖ < 1 := by
      rw [norm_mul, hc, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have h1' : ‖c * q ^ (a * n + b)‖ = 1 := by
      rw [show c * q ^ (a * n + b) = -1 by linear_combination h0, norm_neg, norm_one]
    linarith
  simpa only [mul_comm c] using h1 hne

private lemma zA6 (r : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    zA2 (r : ℂ) τ ≠ 0 ∧ zA0 (r : ℂ) τ ≠ 0 ∧
      zA1 0 τ ≠ 0 ∧
      ((∀ n : ℤ, r ≠ (n : ℝ) + 1 / 2) → zA1 (r : ℂ) τ ≠ 0) ∧
      ((∀ n : ℤ, r ≠ (n : ℝ)) → zA3 (r : ℂ) τ ≠ 0) := by
  set q := exp (↑pi * I * τ)
  have hq : ‖q‖ < 1 := zAq hτ
  set w := exp (2 * ↑pi * I * (r : ℂ))
  have hw : ‖w‖ = 1 := by
    dsimp only [w]
    rw [show 2 * ↑pi * I * (r : ℂ) = ↑(2 * pi * r) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hwi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hnw : ‖-w‖ = 1 := by rw [norm_neg, hw]
  have hnwi : ‖-w⁻¹‖ = 1 := by rw [norm_neg, hwi]
  have hm_ev : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hq 2 2 (by omega)
  have hev_ne : (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) ≠ 0 := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
      zBr hq 2 2 (by omega) (by omega)
  have hprod_ne : ∀ (c : ℂ) (hc : ‖c‖ = 1) (b : ℕ) (hb : 0 < b),
      (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + b) * c) *
        (1 + q ^ (2 * n + b) * c⁻¹)) ≠ 0 := by
    intro c hc b hb
    have hci : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
    have hm1 : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + b) * c) := by
      simpa only [mul_comm c] using (zAx (c := c) hq 2 b (by omega)).1
    have hm2 : Multipliable (fun n : ℕ => 1 + q ^ (2 * n + b) * c⁻¹) := by
      simpa only [mul_comm c⁻¹] using (zAx (c := c⁻¹) hq 2 b (by omega)).1
    rw [((hm_ev.hasProd.mul hm1.hasProd).mul hm2.hasProd).tprod_eq]
    exact mul_ne_zero (mul_ne_zero hev_ne (zBf hq hc 2 b (by omega) hb))
      (zBf hq hci 2 b (by omega) hb)
  have h10_0 : zA1 0 τ ≠ 0 := by
    rw [(zAp hτ).2.2]
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _))
      (pow_ne_zero 2 (zA8 hq4))) (zA8 hq2)
  refine ⟨?_, ?_, h10_0, ?_, ?_⟩
  · rw [zAv (r : ℂ) τ hτ]; exact hprod_ne w hw 1 (by omega)
  · rw [zAy (r : ℂ) τ hτ]
    have heq : (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * n + 1) * w) *
        (1 - q ^ (2 * n + 1) * w⁻¹)) =
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 1) * (-w)) *
          (1 + q ^ (2 * n + 1) * (-w)⁻¹) :=
      tprod_congr fun n => by rw [inv_neg]; ring
    rw [heq]; exact hprod_ne (-w) hnw 1 (by omega)
  · intro hr
    rw [zAz (r : ℂ) τ hτ]
    have hcos_ne : Complex.cos (↑pi * (r : ℂ)) ≠ 0 := by
      rw [show (↑pi : ℂ) * (r : ℂ) = ↑(pi * r) by push_cast; ring, ← ofReal_cos,
        ofReal_ne_zero]
      intro hc
      rw [Real.cos_eq_zero_iff] at hc
      rcases hc with ⟨n, hn⟩
      have hpi : pi ≠ 0 := Real.pi_ne_zero
      exact hr n (by
        apply mul_left_cancel₀ hpi
        linarith)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) hcos_ne) ?_
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using hprod_ne w hw 2 (by omega)
  · intro hr
    rw [zAr (r : ℂ) τ hτ]
    have hsin_ne : Complex.sin (↑pi * (r : ℂ)) ≠ 0 := by
      rw [show (↑pi : ℂ) * (r : ℂ) = ↑(pi * r) by push_cast; ring, ← ofReal_sin,
        ofReal_ne_zero]
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      rcases hs with ⟨n, hn⟩
      have hpi : pi ≠ 0 := Real.pi_ne_zero
      exact hr n (by apply mul_left_cancel₀ hpi; linarith)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) hsin_ne) ?_
    have heq : (∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1)) * w) *
        (1 - q ^ (2 * (n + 1)) * w⁻¹)) =
        ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * n + 2) * (-w)) *
          (1 + q ^ (2 * n + 2) * (-w)⁻¹) :=
      tprod_congr fun n => by
        rw [inv_neg, show 2 * (n + 1) = 2 * n + 2 by omega]; ring
    rw [heq]; exact hprod_ne (-w) hnw 2 (by omega)

private lemma zB2 {f : ℕ → ℝ} {a : ℂ}
    (h : HasProd (fun n : ℕ => ((f n : ℝ) : ℂ)) a) :
    HasProd f a.re ∧ ((∏' n : ℕ, f n : ℝ) : ℂ) = a := by
  have hre : HasProd f a.re := by
    rw [HasProd] at h ⊢
    have ht := (Complex.continuous_re.tendsto a).comp h
    refine ht.congr fun s => ?_
    rw [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  have him : a.im = 0 := by
    have ht := (Complex.continuous_im.tendsto a).comp h
    have h0 : (fun s : Finset ℕ => (∏ i ∈ s, ((f i : ℝ) : ℂ)).im) = fun _ => 0 := by
      ext s; rw [← Complex.ofReal_prod, Complex.ofReal_im]
    change Tendsto (fun s : Finset ℕ => (∏ i ∈ s, (f i : ℂ)).im) _ _ at ht
    rw [h0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hre, ?_⟩
  rw [hre.tprod_eq]
  exact Complex.ext rfl him.symm

private lemma zBc {w : ℝ} (hw : |w| < 1) :
    thetaNull00 w = 1 + 2 * ∑' n : ℕ, w ^ ((n + 1) ^ 2) := by
  have hwc : ‖(w : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hj := zE4 (w : ℂ) 1 hwc one_ne_zero
  have hfun : (fun k : ℕ => (1 - (w : ℂ) ^ (2 * k + 2)) * (1 + 1 * (w : ℂ) ^ (2 * k + 1)) *
      (1 + 1⁻¹ * (w : ℂ) ^ (2 * k + 1))) =
      fun k : ℕ => (((1 - w ^ (2 * (k + 1))) * (1 + w ^ (2 * k + 1)) ^ 2 : ℝ) : ℂ) := by
    ext k; push_cast; rw [show 2 * k + 2 = 2 * (k + 1) by omega]; ring
  rw [hfun] at hj
  have hpr := (zB2 hj).2
  rw [← thetaNull00] at hpr
  have hsum : (∑' n : ℤ, (1 : ℂ) ^ n * (w : ℂ) ^ (n ^ 2)) =
      (((1 + 2 * ∑' n : ℕ, w ^ ((n + 1) ^ 2)) : ℝ) : ℂ) := by
    have hs : Summable (fun n : ℤ => (w : ℂ) ^ (n ^ 2)) := zFb hwc
    simp only [one_zpow, one_mul]
    have hsm : Summable (fun m : ℕ => (w : ℂ) ^ ((m : ℤ) ^ 2)) :=
      hs.comp_injective Nat.cast_injective
    rw [zD5 hs, hsm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zpow_zero]
    have hpos : (∑' m : ℕ, (w : ℂ) ^ ((m + 1 : ℕ) : ℤ) ^ 2) =
        ∑' m : ℕ, (w : ℂ) ^ ((m + 1) ^ 2) :=
      tsum_congr fun m => by rw [← Nat.cast_pow, zpow_natCast]
    have hneg : (∑' m : ℕ, (w : ℂ) ^ (-(m + 1 : ℕ) : ℤ) ^ 2) =
        ∑' m : ℕ, (w : ℂ) ^ ((m + 1) ^ 2) :=
      tsum_congr fun m => by rw [neg_sq, ← Nat.cast_pow, zpow_natCast]
    rw [hpos, hneg]; push_cast; ring
  exact ofReal_injective (hpr.trans hsum)

private lemma zBx {w : ℝ} (hw : |w| < 1) :
    thetaNull01 w = 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * w ^ ((n + 1) ^ 2) := by
  have hwc : ‖(w : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hj := zE4 (w : ℂ) (-1) hwc (by norm_num)
  have hfun : (fun k : ℕ => (1 - (w : ℂ) ^ (2 * k + 2)) * (1 + (-1) * (w : ℂ) ^ (2 * k + 1)) *
      (1 + (-1 : ℂ)⁻¹ * (w : ℂ) ^ (2 * k + 1))) =
      fun k : ℕ => (((1 - w ^ (2 * (k + 1))) * (1 - w ^ (2 * k + 1)) ^ 2 : ℝ) : ℂ) := by
    ext k; norm_num; rw [show 2 * k + 2 = 2 * (k + 1) by omega]; ring
  rw [hfun] at hj
  have hpr := (zB2 hj).2
  rw [← thetaNull01] at hpr
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n * (w : ℂ) ^ (n ^ 2)) =
      (((1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * w ^ ((n + 1) ^ 2)) : ℝ) : ℂ) := by
    have hs := zFc hwc
    rw [zD5 hs]
    have hsm : Summable (fun m : ℕ => (-1 : ℂ) ^ (m : ℤ) * (w : ℂ) ^ ((m : ℤ) ^ 2)) :=
      hs.comp_injective Nat.cast_injective
    rw [hsm.tsum_eq_zero_add]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zpow_zero, mul_one]
    have hpos : (∑' m : ℕ, (-1 : ℂ) ^ ((m + 1 : ℕ) : ℤ) * (w : ℂ) ^ (((m + 1 : ℕ) : ℤ) ^ 2)) =
        ∑' m : ℕ, (((-1 : ℝ) ^ (m + 1) * w ^ ((m + 1) ^ 2) : ℝ) : ℂ) :=
      tsum_congr fun m => by rw [zpow_natCast, ← Nat.cast_pow, zpow_natCast]; push_cast; ring
    have hneg : (∑' m : ℕ, (-1 : ℂ) ^ (-(m + 1 : ℕ) : ℤ) * (w : ℂ) ^ ((-(m + 1 : ℕ) : ℤ) ^ 2)) =
        ∑' m : ℕ, (((-1 : ℝ) ^ (m + 1) * w ^ ((m + 1) ^ 2) : ℝ) : ℂ) :=
      tsum_congr fun m => by
        rw [zpow_neg, zpow_natCast, inv_eq_one_div, neg_sq, ← Nat.cast_pow, zpow_natCast]
        have hm1 : (1 : ℂ) / (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m + 1) := by
          rw [div_eq_iff (pow_ne_zero _ (by norm_num)), ← pow_add,
            show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
        rw [hm1]; push_cast; ring
    rw [hpos, hneg, ← Complex.ofReal_tsum]; push_cast; ring
  exact ofReal_injective (hpr.trans hsum)

private lemma zB6 (y : ℝ) :
    exp (↑pi * I * (I * (y : ℂ))) = ((Real.exp (-pi * y) : ℝ) : ℂ) := by
  rw [ofReal_exp]; congr 1
  rw [show ↑pi * I * (I * (y : ℂ)) = (I * I) * (↑pi * (y : ℂ)) by ring, I_mul_I]
  push_cast; ring

private lemma zAd {y : ℝ} (hy : 0 < y) :
    ((thetaNull00 (Real.exp (-pi * y)) : ℝ) : ℂ) = zA2 0 (Complex.I * (y : ℂ)) := by
  have him : 0 < (I * (y : ℂ)).im := by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have h := zAv 0 (I * (y : ℂ)) him
  dsimp only at h
  simp only [mul_zero, exp_zero, inv_one, mul_one] at h
  rw [zB6] at h
  set w := Real.exp (-pi * y)
  have hwc : ‖(w : ℂ)‖ < 1 := by
    rw [← zB6]; exact zAq him
  have hm1 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hwc 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 + (w : ℂ) ^ (2 * n + 1)) := zCd hwc 2 1 (by omega)
  have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd
  have hfun : (fun n : ℕ => (1 - (w : ℂ) ^ (2 * (n + 1))) * (1 + (w : ℂ) ^ (2 * n + 1)) *
      (1 + (w : ℂ) ^ (2 * n + 1))) =
      fun n : ℕ => (((1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  rw [h, hfun]
  rw [hfun] at hhp
  exact (zB2 hhp).2.trans hhp.tprod_eq.symm

private lemma zAk {y : ℝ} (hy : 0 < y) :
    ((thetaNull01 (Real.exp (-pi * y)) : ℝ) : ℂ) = zA0 0 (Complex.I * (y : ℂ)) := by
  have him : 0 < (I * (y : ℂ)).im := by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have h := zAy 0 (I * (y : ℂ)) him
  dsimp only at h
  simp only [mul_zero, exp_zero, inv_one, mul_one] at h
  rw [zB6] at h
  set w := Real.exp (-pi * y)
  have hwc : ‖(w : ℂ)‖ < 1 := by
    rw [← zB6]; exact zAq him
  have hm1 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hwc 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * n + 1)) := zB9 hwc 2 1 (by omega)
  have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd
  have hfun : (fun n : ℕ => (1 - (w : ℂ) ^ (2 * (n + 1))) * (1 - (w : ℂ) ^ (2 * n + 1)) *
      (1 - (w : ℂ) ^ (2 * n + 1))) =
      fun n : ℕ => (((1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  rw [h, hfun]
  rw [hfun] at hhp
  exact (zB2 hhp).2.trans hhp.tprod_eq.symm

private lemma zAs {y : ℝ} (hy : 0 < y) :
    ((thetaNull10 (Real.exp (-pi * y)) : ℝ) : ℂ) = zA1 0 (Complex.I * (y : ℂ)) := by
  have him : 0 < (I * (y : ℂ)).im := by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have h := zAz 0 (I * (y : ℂ)) him
  dsimp only at h
  simp only [mul_zero, exp_zero, inv_one, mul_one, Complex.cos_zero] at h
  rw [zB6] at h
  set w := Real.exp (-pi * y)
  have hwc : ‖(w : ℂ)‖ < 1 := by
    rw [← zB6]; exact zAq him
  have hm1 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hwc 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 + (w : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zCd hwc 2 2 (by omega)
  have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd
  have hfun : (fun n : ℕ => (1 - (w : ℂ) ^ (2 * (n + 1))) * (1 + (w : ℂ) ^ (2 * (n + 1))) *
      (1 + (w : ℂ) ^ (2 * (n + 1)))) =
      fun n : ℕ => (((1 - w ^ (2 * (n + 1))) * (1 + w ^ (2 * (n + 1))) ^ 2 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  have hq4 : exp (↑pi * I * (I * (y : ℂ)) / 4) = ((w ^ ((1 : ℝ) / 4) : ℝ) : ℂ) := by
    dsimp only [w]
    rw [← Real.exp_mul, ofReal_exp]; congr 1
    rw [show ↑pi * I * (I * (y : ℂ)) / 4 = (I * I) * (↑pi * (y : ℂ)) / 4 by ring,
      I_mul_I]
    push_cast; ring
  rw [h, hq4, hfun, thetaNull10, ofReal_mul, ofReal_mul, ofReal_ofNat]
  congr 1
  rw [hfun] at hhp
  exact (zB2 hhp).2.trans hhp.tprod_eq.symm

private lemma zBy {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    ∃ y : ℝ, 0 < y ∧ w = Real.exp (-pi * y) := by
  refine ⟨-Real.log w / pi, div_pos (neg_pos.mpr (Real.log_neg hw.1 hw.2)) Real.pi_pos, ?_⟩
  have hpi : pi ≠ 0 := Real.pi_ne_zero
  rw [show -pi * (-Real.log w / pi) = Real.log w by field_simp [hpi],
    Real.exp_log hw.1]

private lemma zC1 {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    HasProd (fun n : ℕ => (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2)
      (thetaNull01 w) := by
  have hwc : ‖(w : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw.1]; exact hw.2
  have hm1 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hwc 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 - (w : ℂ) ^ (2 * n + 1)) := zB9 hwc 2 1 (by omega)
  have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd
  have hfun : (fun n : ℕ => (1 - (w : ℂ) ^ (2 * (n + 1))) * (1 - (w : ℂ) ^ (2 * n + 1)) *
      (1 - (w : ℂ) ^ (2 * n + 1))) =
      fun n : ℕ => (((1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  rw [hfun] at hhp
  have hr := (zB2 hhp).1
  rwa [← hr.tprod_eq] at hr

private lemma zAt {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < thetaNull00 w := by
  rw [zBc (by rw [abs_of_pos hw.1]; exact hw.2)]
  have hnn : 0 ≤ ∑' n : ℕ, w ^ ((n + 1) ^ 2) :=
    tsum_nonneg fun n => pow_nonneg hw.1.le _
  linarith

private lemma zB3 {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < thetaNull01 w := by
  obtain ⟨y, hy, rfl⟩ := zBy hw
  have him : 0 < (I * (y : ℂ)).im := by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have hne : thetaNull01 (Real.exp (-pi * y)) ≠ 0 := by
    intro h0
    have hc := zAk hy
    rw [h0, ofReal_zero] at hc
    exact (zA6 0 him).2.1 (by simpa only [ofReal_zero] using hc.symm)
  have hnn : 0 ≤ thetaNull01 (Real.exp (-pi * y)) := by
    have hhp := zC1 ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)⟩
    refine ge_of_tendsto hhp.tendsto_prod_nat (Eventually.of_forall fun N =>
      Finset.prod_nonneg fun n _ => mul_nonneg ?_ (sq_nonneg _))
    have hlt : Real.exp (-pi * y) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)
    linarith [pow_lt_one₀ (Real.exp_pos _).le hlt (by omega : 2 * (n + 1) ≠ 0)]
  exact lt_of_le_of_ne hnn hne.symm

private lemma zCe {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) : 0 < thetaNull10 w := by
  obtain ⟨y, hy, rfl⟩ := zBy hw
  set q := Real.exp (-pi * y)
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)⟩
  have him : 0 < (I * (y : ℂ)).im := by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have hne : thetaNull10 q ≠ 0 := by
    intro h0
    have hc := zAs hy
    rw [h0, ofReal_zero] at hc
    exact (zA6 0 him).2.2.1 hc.symm
  have hwc : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1]; exact hq.2
  have hm1 : Multipliable (fun n : ℕ => 1 - (q : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zB9 hwc 2 2 (by omega)
  have hm2 : Multipliable (fun n : ℕ => 1 + (q : ℂ) ^ (2 * (n + 1))) := by
    simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using zCd hwc 2 2 (by omega)
  have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm2.hasProd
  have hfun : (fun n : ℕ => (1 - (q : ℂ) ^ (2 * (n + 1))) * (1 + (q : ℂ) ^ (2 * (n + 1))) *
      (1 + (q : ℂ) ^ (2 * (n + 1)))) =
      fun n : ℕ => (((1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 1))) ^ 2 : ℝ) : ℂ) := by
    ext n; push_cast; ring
  rw [hfun] at hhp
  have hr := (zB2 hhp).1
  have hp_nn : 0 ≤ ∏' n : ℕ, (1 - q ^ (2 * (n + 1))) * (1 + q ^ (2 * (n + 1))) ^ 2 := by
    rw [hr.tprod_eq]
    exact ge_of_tendsto hr.tendsto_prod_nat (Eventually.of_forall fun N =>
      Finset.prod_nonneg fun n _ => mul_nonneg
        (by linarith [pow_lt_one₀ hq.1.le hq.2 (by omega : 2 * (n + 1) ≠ 0)]) (sq_nonneg _))
  have hnn : 0 ≤ thetaNull10 q :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq.1.le _)) hp_nn
  exact lt_of_le_of_ne hnn hne.symm

private lemma zDv : StrictAntiOn thetaNull01 (Ioo (0 : ℝ) 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  set f : ℝ → ℕ → ℝ := fun w n => (1 - w ^ (2 * (n + 1))) * (1 - w ^ (2 * n + 1)) ^ 2
  have hf_pos : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ n : ℕ, 0 < f w n := fun w hw n =>
    mul_pos (by linarith [pow_lt_one₀ hw.1.le hw.2 (by omega : 2 * (n + 1) ≠ 0)])
      (sq_pos_of_pos (by linarith [pow_lt_one₀ hw.1.le hw.2 (by omega : 2 * n + 1 ≠ 0)]))
  have hf_lt : ∀ n : ℕ, f w₂ n < f w₁ n := by
    intro n
    have hp1 : w₁ ^ (2 * (n + 1)) < w₂ ^ (2 * (n + 1)) :=
      pow_lt_pow_left₀ hlt hw₁.1.le (by omega)
    have hp2 : w₁ ^ (2 * n + 1) < w₂ ^ (2 * n + 1) :=
      pow_lt_pow_left₀ hlt hw₁.1.le (by omega)
    have hb2 : 0 < 1 - w₂ ^ (2 * n + 1) := by
      linarith [pow_lt_one₀ hw₂.1.le hw₂.2 (by omega : 2 * n + 1 ≠ 0)]
    have ha2 : 0 < 1 - w₂ ^ (2 * (n + 1)) := by
      linarith [pow_lt_one₀ hw₂.1.le hw₂.2 (by omega : 2 * (n + 1) ≠ 0)]
    have hsq : (1 - w₂ ^ (2 * n + 1)) ^ 2 < (1 - w₁ ^ (2 * n + 1)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hb2.le (by omega)
    exact mul_lt_mul (by linarith) hsq.le (sq_pos_of_pos hb2) (by linarith)
  have hp1 := (zC1 hw₁).tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have hp2 := (zC1 hw₂).tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  have h1pos : 0 < f w₁ 0 := hf_pos w₁ hw₁ 0
  have hratio : ∀ N : ℕ,
      (∏ n ∈ range (N + 1), f w₂ n) ≤
        (f w₂ 0 / f w₁ 0) * (∏ n ∈ range (N + 1), f w₁ n) := by
    intro N
    rw [Finset.prod_range_succ' (f w₂), Finset.prod_range_succ' (f w₁)]
    have htail : (∏ k ∈ range N, f w₂ (k + 1)) ≤ ∏ k ∈ range N, f w₁ (k + 1) :=
      Finset.prod_le_prod (fun k _ => (hf_pos w₂ hw₂ (k + 1)).le)
        fun k _ => (hf_lt (k + 1)).le
    have hcancel : f w₂ 0 / f w₁ 0 * ((∏ k ∈ range N, f w₁ (k + 1)) * f w₁ 0) =
        (∏ k ∈ range N, f w₁ (k + 1)) * f w₂ 0 := by
      field_simp [h1pos.ne']
    rw [hcancel]
    exact mul_le_mul_of_nonneg_right htail (hf_pos w₂ hw₂ 0).le
  have hle : thetaNull01 w₂ ≤ (f w₂ 0 / f w₁ 0) * thetaNull01 w₁ :=
    le_of_tendsto_of_tendsto hp2 (hp1.const_mul _) (Eventually.of_forall hratio)
  have hlt_ratio : f w₂ 0 / f w₁ 0 < 1 := (div_lt_one h1pos).mpr (hf_lt 0)
  have ht1_pos : 0 < thetaNull01 w₁ := zB3 hw₁
  nlinarith

private lemma zC3 (z τ : ℂ) (hτ : 0 < τ.im) :
    zA1 z τ = ∑' n : ℤ,
      exp (↑pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + ↑pi * I * (2 * (n : ℂ) + 1) * z) := by
  have hs := (hasSum_jacobiTheta₂_term (z + τ / 2) hτ).summable
  rw [zA1, jacobiTheta₂, ← hs.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]; congr 1; ring

private lemma zCa (z τ : ℂ) (hτ : 0 < τ.im) :
    zA3 z τ = -I * ∑' n : ℤ, (-1 : ℂ) ^ n *
      exp (↑pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + ↑pi * I * (2 * (n : ℂ) + 1) * z) := by
  have hs := (hasSum_jacobiTheta₂_term (z + 1 / 2 + τ / 2) hτ).summable
  rw [zA3, mul_assoc, jacobiTheta₂, ← hs.tsum_mul_left]
  congr 1; refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add,
    show ↑pi * I * τ / 4 + ↑pi * I * z +
      (2 * ↑pi * I * (n : ℂ) * (z + 1 / 2 + τ / 2) + ↑pi * I * (n : ℂ) ^ 2 * τ) =
      (n : ℂ) * (↑pi * I) +
        (↑pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + ↑pi * I * (2 * (n : ℂ) + 1) * z) by
      ring,
    exp_add, exp_int_mul, exp_pi_mul_I]

private lemma zCc {α β : Type*} {f : α ⊕ β → ℂ} (hf : Summable f) :
    (∑' s : α ⊕ β, f s) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  have h1 : HasSum (fun s : α ⊕ β => Sum.elim (fun a => f (Sum.inl a)) (fun _ => 0) s)
      (∑' a : α, f (Sum.inl a)) :=
    (Function.Injective.hasSum_iff Sum.inl_injective
      (fun s hs => by cases s with | inl a => exact (hs ⟨a, rfl⟩).elim | inr _ => rfl)).mp
      (hf.comp_injective Sum.inl_injective).hasSum
  have h2 : HasSum (fun s : α ⊕ β => Sum.elim (fun _ => 0) (fun b => f (Sum.inr b)) s)
      (∑' b : β, f (Sum.inr b)) :=
    (Function.Injective.hasSum_iff Sum.inr_injective
      (fun s hs => by cases s with | inl _ => rfl | inr b => exact (hs ⟨b, rfl⟩).elim)).mp
      (hf.comp_injective Sum.inr_injective).hasSum
  exact ((h1.add h2).congr_fun fun s => by cases s <;> simp only [Sum.elim_inl, Sum.elim_inr,
    add_zero, zero_add]).tsum_eq

private lemma zB7 (z τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun n : ℤ =>
      exp (↑pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + ↑pi * I * (2 * (n : ℂ) + 1) * z)) := by
  have hs := ((hasSum_jacobiTheta₂_term (z + τ / 2) hτ).summable).mul_left
    (exp (↑pi * I * τ / 4 + ↑pi * I * z))
  refine hs.congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]; congr 1; ring

private lemma zBg (z τ : ℂ) (hτ : 0 < τ.im) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n *
      exp (↑pi * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + ↑pi * I * (2 * (n : ℂ) + 1) * z)) := by
  refine Summable.of_norm_bounded (zB7 z τ hτ).norm fun n => ?_
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma zBd (x y τ : ℂ) (hτ : 0 < τ.im) :
    zA3 (x + y) τ * zA0 (x - y) τ + zA3 (x - y) τ * zA0 (x + y) τ =
      zA3 x (τ / 2) * zA1 y (τ / 2) := by
  have hτ2 : 0 < (τ / 2).im := by rw [div_ofNat_im]; linarith
  set f : ℤ → ℂ := fun r => (-1 : ℂ) ^ r *
    exp (↑pi * I * ((r : ℂ) + 1 / 2) ^ 2 * (τ / 2) + ↑pi * I * (2 * (r : ℂ) + 1) * x)
  set g : ℤ → ℂ := fun s =>
    exp (↑pi * I * ((s : ℂ) + 1 / 2) ^ 2 * (τ / 2) + ↑pi * I * (2 * (s : ℂ) + 1) * y)
  have hf : Summable f := zBg x (τ / 2) hτ2
  have hg : Summable g := zB7 y (τ / 2) hτ2
  have hfg : Summable (fun p : ℤ × ℤ => f p.1 * g p.2) :=
    (Summable.mul_of_nonneg hf.norm hg.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul (f p.1) (g p.2)).le
  have hev_sum : Summable (fun p : ℤ × ℤ =>
      if Even (p.1 + p.2) then f p.1 * g p.2 else 0) :=
    Summable.of_norm_bounded hfg.norm fun p => by
      split_ifs <;> [exact le_rfl; simp only [norm_zero, norm_nonneg]]
  have hod_sum : Summable (fun p : ℤ × ℤ =>
      if Even (p.1 + p.2) then 0 else f p.1 * g p.2) :=
    Summable.of_norm_bounded hfg.norm fun p => by
      split_ifs <;> [simp only [norm_zero, norm_nonneg]; exact le_rfl]
  have hsplit : (∑' p : ℤ × ℤ, f p.1 * g p.2) =
      (∑' p : ℤ × ℤ, if Even (p.1 + p.2) then f p.1 * g p.2 else 0) +
        (∑' p : ℤ × ℤ, if Even (p.1 + p.2) then 0 else f p.1 * g p.2) := by
    rw [← hev_sum.tsum_add hod_sum]
    exact tsum_congr fun p => by split_ifs <;> simp only [add_zero, zero_add]
  set φ : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2))
        (fun p => (p.1 - p.2, -1 - p.1 - p.2))
      invFun := fun q =>
        if Even (q.1 + q.2) then Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
        else Sum.inr ((q.1 - q.2 - 1) / 2, (-1 - q.1 - q.2) / 2)
      left_inv := fun s => by
        rcases s with ⟨m, n⟩ | ⟨m, n⟩
        · have he : Even ((m + n) + (m - n)) := ⟨m, by omega⟩
          simp only [Sum.elim_inl, he, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
        · have ho : ¬Even ((m - n) + (-1 - m - n)) := by
            rintro ⟨k, hk⟩; omega
          simp only [Sum.elim_inr, ho, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
      right_inv := fun ⟨r, s⟩ => by
        by_cases he : Even (r + s)
        · have ⟨k, hk⟩ := he
          simp only [he, ↓reduceIte, Sum.elim_inl, Prod.mk.injEq]; omega
        · obtain ⟨k, hk⟩ : Odd (r + s) := Int.not_even_iff_odd.mp he
          simp only [he, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]; omega }
  have hterm1 : ∀ m n : ℤ, f (m + n) * g (m - n) =
      ((-1 : ℂ) ^ m * exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        ↑pi * I * (2 * (m : ℂ) + 1) * (x + y))) *
        jacobiTheta₂_term n (x - y + 1 / 2) τ := by
    intro m n
    dsimp only [f, g]
    rw [jacobiTheta₂_term, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show 2 * ↑pi * I * (n : ℂ) * (x - y + 1 / 2) + ↑pi * I * (n : ℂ) ^ 2 * τ =
        (n : ℂ) * (↑pi * I) +
          (2 * ↑pi * I * (n : ℂ) * (x - y) + ↑pi * I * (n : ℂ) ^ 2 * τ) by ring,
      Complex.exp_add ((n : ℂ) * (↑pi * I)), exp_int_mul, exp_pi_mul_I]
    have hmul : (-1 : ℂ) ^ m * (-1 : ℂ) ^ n *
        exp (↑pi * I * ((↑(m + n) : ℂ) + 1 / 2) ^ 2 * (τ / 2) +
          ↑pi * I * (2 * (↑(m + n) : ℂ) + 1) * x) *
        exp (↑pi * I * ((↑(m - n) : ℂ) + 1 / 2) ^ 2 * (τ / 2) +
          ↑pi * I * (2 * (↑(m - n) : ℂ) + 1) * y) =
        (-1 : ℂ) ^ m * (-1 : ℂ) ^ n *
          (exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
            ↑pi * I * (2 * (m : ℂ) + 1) * (x + y)) *
          exp (2 * ↑pi * I * (n : ℂ) * (x - y) + ↑pi * I * (n : ℂ) ^ 2 * τ)) := by
      rw [mul_assoc (_ * _), ← exp_add]; congr 1; rw [← exp_add]; congr 1; push_cast; ring
    rw [hmul]; ring
  have hterm2 : ∀ m n : ℤ, f (m - n) * g (-1 - m - n) =
      ((-1 : ℂ) ^ m * exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        ↑pi * I * (2 * (m : ℂ) + 1) * (x - y))) *
        jacobiTheta₂_term (-n) (x + y + 1 / 2) τ := by
    intro m n
    dsimp only [f, g]
    have hmn : (-1 : ℂ) ^ (m - n) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (-n) :=
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) m (-n)
    rw [jacobiTheta₂_term, hmn, Int.cast_neg,
      show 2 * ↑pi * I * -(n : ℂ) * (x + y + 1 / 2) + ↑pi * I * (-(n : ℂ)) ^ 2 * τ =
        ((-n : ℤ) : ℂ) * (↑pi * I) +
          (-2 * ↑pi * I * (n : ℂ) * (x + y) + ↑pi * I * (n : ℂ) ^ 2 * τ) by
        push_cast; ring,
      Complex.exp_add (((-n : ℤ) : ℂ) * (↑pi * I)), exp_int_mul, exp_pi_mul_I]
    have hmul : (-1 : ℂ) ^ m * (-1 : ℂ) ^ (-n) *
        exp (↑pi * I * ((↑(m - n) : ℂ) + 1 / 2) ^ 2 * (τ / 2) +
          ↑pi * I * (2 * (↑(m - n) : ℂ) + 1) * x) *
        exp (↑pi * I * ((↑(-1 - m - n) : ℂ) + 1 / 2) ^ 2 * (τ / 2) +
          ↑pi * I * (2 * (↑(-1 - m - n) : ℂ) + 1) * y) =
        (-1 : ℂ) ^ m * (-1 : ℂ) ^ (-n) *
          (exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
            ↑pi * I * (2 * (m : ℂ) + 1) * (x - y)) *
          exp (-2 * ↑pi * I * (n : ℂ) * (x + y) + ↑pi * I * (n : ℂ) ^ 2 * τ)) := by
      rw [mul_assoc (_ * _), ← exp_add]; congr 1; rw [← exp_add]; congr 1; push_cast; ring
    rw [hmul]; ring
  have hsum_phi : Summable (fun s : (ℤ × ℤ) ⊕ (ℤ × ℤ) => f (φ s).1 * g (φ s).2) :=
    hfg.comp_injective φ.injective
  have htot := φ.tsum_eq (fun q : ℤ × ℤ => f q.1 * g q.2)
  rw [zCc hsum_phi] at htot
  have hprod_tsum : (∑' q : ℤ × ℤ, f q.1 * g q.2) = (∑' r : ℤ, f r) * (∑' s : ℤ, g s) :=
    (Summable.tsum_mul_tsum hf hg hfg).symm
  have hl1 : (∑' p : ℤ × ℤ, f (φ (Sum.inl p)).1 * g (φ (Sum.inl p)).2) =
      (∑' m : ℤ, (-1 : ℂ) ^ m * exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        ↑pi * I * (2 * (m : ℂ) + 1) * (x + y))) * zA0 (x - y) τ := by
    have hs1 := zBg (x + y) τ hτ
    have hs2 := (hasSum_jacobiTheta₂_term (x - y + 1 / 2) hτ).summable
    have hsp : Summable (fun p : ℤ × ℤ => f (φ (Sum.inl p)).1 * g (φ (Sum.inl p)).2) :=
      hsum_phi.comp_injective Sum.inl_injective
    simp only [φ, Equiv.coe_fn_mk, Sum.elim_inl, hterm1] at hsp ⊢
    rw [zA0, jacobiTheta₂, Summable.tsum_mul_tsum hs1 hs2 hsp]
  have hl2 : (∑' p : ℤ × ℤ, f (φ (Sum.inr p)).1 * g (φ (Sum.inr p)).2) =
      (∑' m : ℤ, (-1 : ℂ) ^ m * exp (↑pi * I * ((m : ℂ) + 1 / 2) ^ 2 * τ +
        ↑pi * I * (2 * (m : ℂ) + 1) * (x - y))) * zA0 (x + y) τ := by
    have hs1 := zBg (x - y) τ hτ
    have hs2 : Summable (fun n : ℤ => jacobiTheta₂_term (-n) (x + y + 1 / 2) τ) :=
      (hasSum_jacobiTheta₂_term (x + y + 1 / 2) hτ).summable.comp_injective neg_injective
    have hsp : Summable (fun p : ℤ × ℤ => f (φ (Sum.inr p)).1 * g (φ (Sum.inr p)).2) :=
      hsum_phi.comp_injective Sum.inr_injective
    simp only [φ, Equiv.coe_fn_mk, Sum.elim_inr, hterm2] at hsp ⊢
    rw [← (Summable.tsum_mul_tsum hs1 hs2 hsp), zA0, jacobiTheta₂,
      ← (Equiv.neg ℤ).tsum_eq (fun n => jacobiTheta₂_term n (x + y + 1 / 2) τ)]; rfl
  clear hsplit hev_sum hod_sum
  rw [zCa (x + y) τ hτ, zCa (x - y) τ hτ,
    zCa x (τ / 2) hτ2, zC3 y (τ / 2) hτ2]
  dsimp only [f, g] at htot hprod_tsum hl1 hl2
  rw [hl1, hl2, hprod_tsum] at htot
  linear_combination (-I) * htot

private lemma zA4 (z τ : ℂ) :
    zA0 (z + 1 / 2) τ = zA2 z τ ∧
      zA2 (z + 1 / 2) τ = zA0 z τ ∧
      zA3 (z + 1 / 2) τ = zA1 z τ ∧
      zA1 (z + 1 / 2) τ = -zA3 z τ ∧
      zA2 (-z) τ = zA2 z τ ∧
      zA0 (-z) τ = zA0 z τ ∧
      zA3 (-z) τ = -zA3 z τ ∧
      zA1 (-z) τ = zA1 z τ := by
  have hper : ∀ w : ℂ, jacobiTheta₂ (w + 1) τ = jacobiTheta₂ w τ := fun w =>
    jacobiTheta₂_add_left w τ
  have h01 : zA0 (z + 1 / 2) τ = zA2 z τ := by
    rw [zA0, zA2, show z + 1 / 2 + 1 / 2 = z + 1 by ring, hper]
  have hexp_half : ∀ w : ℂ, exp (↑pi * I * τ / 4 + ↑pi * I * (w + 1 / 2)) =
      I * exp (↑pi * I * τ / 4 + ↑pi * I * w) := fun w => by
    rw [show ↑pi * I * τ / 4 + ↑pi * I * (w + 1 / 2) =
        (↑pi * I * τ / 4 + ↑pi * I * w) + ↑(pi / 2) * I by push_cast; ring,
      exp_add, exp_mul_I,
      show (↑(pi / 2) : ℂ).cos = 0 by rw [← ofReal_cos, Real.cos_pi_div_two, ofReal_zero],
      show (↑(pi / 2) : ℂ).sin = 1 by rw [← ofReal_sin, Real.sin_pi_div_two, ofReal_one]]
    ring
  have h11 : zA3 (z + 1 / 2) τ = zA1 z τ := by
    rw [zA3, zA1, hexp_half z,
      show z + 1 / 2 + 1 / 2 + τ / 2 = (z + τ / 2) + 1 by ring, hper]
    set a := exp (↑pi * I * τ / 4 + ↑pi * I * z)
    set b := jacobiTheta₂ (z + τ / 2) τ
    rw [show -I * (I * a) * b = -(I * I) * a * b by ring, I_mul_I]; ring
  have h10_all : ∀ w : ℂ, zA1 (w + 1 / 2) τ = -zA3 w τ := fun w => by
    rw [zA1, zA3, hexp_half w]; ring
  have h10 : zA1 (z + 1 / 2) τ = -zA3 z τ := h10_all z
  have h00n : zA2 (-z) τ = zA2 z τ := jacobiTheta₂_neg_left z τ
  have h01n : zA0 (-z) τ = zA0 z τ := by
    rw [zA0, zA0, ← jacobiTheta₂_neg_left (-z + 1 / 2),
      show -(-z + 1 / 2) = (z + 1 / 2) - 1 by ring,
      show z + 1 / 2 - 1 = (z - 1 / 2) from by ring]
    simpa only [show z - 1 / 2 + 1 = z + 1 / 2 by ring] using (hper (z - 1 / 2)).symm
  have hquasi : ∀ w : ℂ, jacobiTheta₂ (w + τ) τ =
      exp (-↑pi * I * τ - 2 * ↑pi * I * w) * jacobiTheta₂ w τ := by
    intro w
    rw [jacobiTheta₂, jacobiTheta₂]
    by_cases hτ : 0 < τ.im
    · have hs := (hasSum_jacobiTheta₂_term w hτ).summable
      rw [← hs.tsum_mul_left]
      have hshift : (∑' n : ℤ, jacobiTheta₂_term n (w + τ) τ) =
          ∑' n : ℤ, jacobiTheta₂_term (n - 1) (w + τ) τ :=
        ((Equiv.subRight (1 : ℤ)).tsum_eq _).symm
      rw [hshift]
      refine tsum_congr fun n => ?_
      rw [jacobiTheta₂_term, jacobiTheta₂_term, ← exp_add]; congr 1; push_cast; ring
    · have h0 : ∀ u : ℂ, jacobiTheta₂ u τ = 0 := fun u => by
        rw [jacobiTheta₂]
        exact tsum_eq_zero_of_not_summable fun h => by
          rw [summable_jacobiTheta₂_term_iff] at h; exact hτ h
      simp only [jacobiTheta₂] at h0; rw [h0, h0, mul_zero]
  have h10n_all : ∀ z : ℂ, zA1 (-z) τ = zA1 z τ := fun z => by
    rw [zA1, zA1, ← jacobiTheta₂_neg_left (-z + τ / 2),
      show -(-z + τ / 2) = z - τ / 2 by ring]
    have hq := hquasi (z - τ / 2)
    rw [show z - τ / 2 + τ = z + τ / 2 by ring] at hq
    have hne : exp (-↑pi * I * τ - 2 * ↑pi * I * (z - τ / 2)) ≠ 0 := exp_ne_zero _
    have heq : jacobiTheta₂ (z - τ / 2) τ =
        exp (2 * ↑pi * I * z) * jacobiTheta₂ (z + τ / 2) τ := by
      apply mul_left_cancel₀ hne
      rw [← hq, ← mul_assoc, ← exp_add,
        show -↑pi * I * τ - 2 * ↑pi * I * (z - τ / 2) + 2 * ↑pi * I * z = 0 by
          ring,
        exp_zero, one_mul]
    rw [heq, ← mul_assoc, ← exp_add,
      show ↑pi * I * τ / 4 + ↑pi * I * -z + 2 * ↑pi * I * z =
        ↑pi * I * τ / 4 + ↑pi * I * z by ring]
  have h10n : zA1 (-z) τ = zA1 z τ := h10n_all z
  have h11n : zA3 (-z) τ = -zA3 z τ := by
    have ha := h10_all (-z)
    rw [show -z + 1 / 2 = -(z - 1 / 2) by ring, h10n_all,
      show z - 1 / 2 = (z - 1) + 1 / 2 by ring, h10_all] at ha
    have hper11 : zA3 (z - 1) τ = -zA3 z τ := by
      rw [zA3, zA3,
        show ↑pi * I * τ / 4 + ↑pi * I * (z - 1) =
          (↑pi * I * τ / 4 + ↑pi * I * z) - ↑pi * I by ring,
        sub_eq_add_neg, exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one]
      have hp := hper (z - 1 + 1 / 2 + τ / 2)
      rw [show z - 1 + 1 / 2 + τ / 2 + 1 = z + 1 / 2 + τ / 2 by ring] at hp
      rw [← hp]; ring
    rw [hper11] at ha; linear_combination ha
  exact ⟨h01, rfl, h11, h10, h00n, h01n, h11n, h10n⟩

private lemma zBh (x y τ : ℂ) (hτ : 0 < τ.im) :
    (zA3 (x + y) τ * zA0 (x - y) τ - zA3 (x - y) τ * zA0 (x + y) τ) *
        (zA2 0 τ * zA1 0 τ) =
      2 * zA2 x τ * zA1 x τ * zA3 y τ * zA0 y τ ∧
    (zA3 (x + y) τ * zA0 (x - y) τ + zA3 (x - y) τ * zA0 (x + y) τ) *
        (zA2 0 τ * zA1 0 τ) =
      2 * zA3 x τ * zA0 x τ * zA2 y τ * zA1 y τ := by
  have hadd : ∀ u v : ℂ,
      (zA3 (u + v) τ * zA0 (u - v) τ + zA3 (u - v) τ * zA0 (u + v) τ) *
          (zA2 0 τ * zA1 0 τ) =
        2 * zA3 u τ * zA0 u τ * zA2 v τ * zA1 v τ := by
    intro u v
    have h1 := zBd u v τ hτ
    have h2 : 2 * zA3 u τ * zA0 u τ = zA3 u (τ / 2) * zA1 0 (τ / 2) := by
      have := zBd u 0 τ hτ
      simp only [add_zero, sub_zero] at this; linear_combination this
    have h3 : 2 * zA1 v τ * zA2 v τ = zA1 v (τ / 2) * zA1 0 (τ / 2) := by
      have := zBd (v + 1 / 2) 0 τ hτ
      simp only [add_zero, sub_zero] at this
      rw [(zA4 v τ).2.2.1, (zA4 v τ).1,
        (zA4 v (τ / 2)).2.2.1] at this
      linear_combination this
    have h4 : 2 * zA1 0 τ * zA2 0 τ = zA1 0 (τ / 2) ^ 2 := by
      have := h3; clear this
      have := zBd (0 + 1 / 2) 0 τ hτ
      simp only [add_zero, sub_zero] at this
      rw [(zA4 0 τ).2.2.1, (zA4 0 τ).1,
        (zA4 0 (τ / 2)).2.2.1] at this
      rw [sq]; linear_combination this
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    calc 2 * ((zA3 (u + v) τ * zA0 (u - v) τ +
            zA3 (u - v) τ * zA0 (u + v) τ) * (zA2 0 τ * zA1 0 τ))
        = (zA3 u (τ / 2) * zA1 v (τ / 2)) * (2 * zA1 0 τ * zA2 0 τ) := by
          rw [h1]; ring
      _ = (zA3 u (τ / 2) * zA1 0 (τ / 2)) *
            (zA1 v (τ / 2) * zA1 0 (τ / 2)) := by rw [h4]; ring
      _ = 2 * (2 * zA3 u τ * zA0 u τ * zA2 v τ * zA1 v τ) := by
          rw [← h2, ← h3]; ring
  refine ⟨?_, hadd x y⟩
  have hswap := hadd y x
  rw [add_comm y x, show y - x = -(x - y) by ring,
    (zA4 (x - y) τ).2.2.2.2.2.2.1,
    (zA4 (x - y) τ).2.2.2.2.2.1] at hswap
  linear_combination hswap

private lemma zAf (z τ : ℂ) (hτ : 0 < τ.im) :
    let e := exp (-↑pi * I * τ / 4 - ↑pi * I * z)
    zA2 (z + τ / 2) τ = e * zA1 z τ ∧
      zA0 (z + τ / 2) τ = I * e * zA3 z τ ∧
      zA1 (z + τ / 2) τ = e * zA2 z τ ∧
      zA3 (z + τ / 2) τ = I * e * zA0 z τ := by
  dsimp only
  set e := exp (-↑pi * I * τ / 4 - ↑pi * I * z)
  have hinv : e * exp (↑pi * I * τ / 4 + ↑pi * I * z) = 1 := by
    dsimp only [e]; rw [← exp_add]; simp only [show
      -↑pi * I * τ / 4 - ↑pi * I * z +
        (↑pi * I * τ / 4 + ↑pi * I * z) = 0 by ring, exp_zero]
  have hquasi : ∀ w : ℂ, jacobiTheta₂ (w + τ) τ =
      exp (-↑pi * I * τ - 2 * ↑pi * I * w) * jacobiTheta₂ w τ := by
    intro w
    have hs := (hasSum_jacobiTheta₂_term w hτ).summable
    have hsh : (∑' n : ℤ, jacobiTheta₂_term n (w + τ) τ) =
        ∑' n : ℤ, jacobiTheta₂_term (n - 1) (w + τ) τ :=
      ((Equiv.subRight (1 : ℤ)).tsum_eq (fun n => jacobiTheta₂_term n (w + τ) τ)).symm
    rw [jacobiTheta₂, jacobiTheta₂, hsh, ← hs.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← exp_add]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zA1, zA2, ← mul_assoc, hinv, one_mul]
  · rw [zA3, zA0, show z + τ / 2 + 1 / 2 = z + 1 / 2 + τ / 2 by ring]
    calc jacobiTheta₂ (z + 1 / 2 + τ / 2) τ
        = 1 * (e * exp (↑pi * I * τ / 4 + ↑pi * I * z)) *
            jacobiTheta₂ (z + 1 / 2 + τ / 2) τ := by rw [hinv, mul_one, one_mul]
      _ = I * e * (-I * exp (↑pi * I * τ / 4 + ↑pi * I * z) *
            jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) := by
          rw [show I * e * (-I * exp (↑pi * I * τ / 4 + ↑pi * I * z) *
            jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) =
            -(I * I) * (e * exp (↑pi * I * τ / 4 + ↑pi * I * z)) *
              jacobiTheta₂ (z + 1 / 2 + τ / 2) τ by ring, I_mul_I, neg_neg]
  · rw [zA1, zA2, show z + τ / 2 + τ / 2 = z + τ by ring, hquasi z, ← mul_assoc,
      ← exp_add]
    congr 1; dsimp only [e]; congr 1; ring
  · rw [zA3, zA0, show z + τ / 2 + 1 / 2 + τ / 2 = (z + 1 / 2) + τ by ring,
      hquasi (z + 1 / 2)]
    have hexp : exp (↑pi * I * τ / 4 + ↑pi * I * (z + τ / 2)) *
        exp (-↑pi * I * τ - 2 * ↑pi * I * (z + 1 / 2)) = -e := by
      rw [← exp_add,
        show ↑pi * I * τ / 4 + ↑pi * I * (z + τ / 2) +
          (-↑pi * I * τ - 2 * ↑pi * I * (z + 1 / 2)) =
          (-↑pi * I * τ / 4 - ↑pi * I * z) - ↑pi * I by ring,
        sub_eq_add_neg, exp_add, exp_neg, exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
    calc -I * exp (↑pi * I * τ / 4 + ↑pi * I * (z + τ / 2)) *
            (exp (-↑pi * I * τ - 2 * ↑pi * I * (z + 1 / 2)) *
              jacobiTheta₂ (z + 1 / 2) τ)
        = -I * (exp (↑pi * I * τ / 4 + ↑pi * I * (z + τ / 2)) *
            exp (-↑pi * I * τ - 2 * ↑pi * I * (z + 1 / 2))) *
            jacobiTheta₂ (z + 1 / 2) τ := by ring
      _ = I * e * jacobiTheta₂ (z + 1 / 2) τ := by rw [hexp]; ring

private lemma zCs (u v τ : ℂ) (hτ : 0 < τ.im) :
    zA0 (u + v) τ * zA0 (u - v) τ * zA0 0 τ ^ 2 =
      zA0 u τ ^ 2 * zA0 v τ ^ 2 - zA3 u τ ^ 2 * zA3 v τ ^ 2 := by
  have hpar : ∀ a b : ℂ,
      zA0 (a + b) τ * zA0 (a - b) τ =
        zA2 (2 * a) (2 * τ) * zA2 (2 * b) (2 * τ) -
          zA1 (2 * a) (2 * τ) * zA1 (2 * b) (2 * τ) := by
    intro a b
    have h2im : 0 < (2 * τ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    have hsa := (hasSum_jacobiTheta₂_term (a + b + 1 / 2) hτ).summable
    have hsb := (hasSum_jacobiTheta₂_term (a - b + 1 / 2) hτ).summable
    have hsab : Summable (fun p : ℤ × ℤ =>
        jacobiTheta₂_term p.1 (a + b + 1 / 2) τ * jacobiTheta₂_term p.2 (a - b + 1 / 2) τ) :=
      (Summable.mul_of_nonneg hsa.norm hsb.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
    set ψ : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2))
          (fun p => (p.1 + p.2 + 1, p.1 - p.2))
        invFun := fun q =>
          if Even (q.1 + q.2) then Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
          else Sum.inr ((q.1 + q.2 - 1) / 2, (q.1 - q.2 - 1) / 2)
        left_inv := fun s => by
          rcases s with ⟨r, t⟩ | ⟨r, t⟩
          · have he : Even ((r + t) + (r - t)) := ⟨r, by omega⟩
            simp only [Sum.elim_inl, he, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
          · have ho : ¬Even ((r + t + 1) + (r - t)) := by rintro ⟨k, hk⟩; omega
            simp only [Sum.elim_inr, ho, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
        right_inv := fun ⟨m, n⟩ => by
          by_cases he : Even (m + n)
          · have ⟨k, hk⟩ := he
            simp only [he, ↓reduceIte, Sum.elim_inl, Prod.mk.injEq]; omega
          · rcases Int.not_even_iff_odd.mp he with ⟨k, hk⟩
            simp only [he, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]; omega }
    have hsp : Summable (fun c : (ℤ × ℤ) ⊕ (ℤ × ℤ) =>
        jacobiTheta₂_term (ψ c).1 (a + b + 1 / 2) τ *
          jacobiTheta₂_term (ψ c).2 (a - b + 1 / 2) τ) := hsab.comp_injective ψ.injective
    have htot := (ψ.tsum_eq (fun q : ℤ × ℤ =>
      jacobiTheta₂_term q.1 (a + b + 1 / 2) τ *
        jacobiTheta₂_term q.2 (a - b + 1 / 2) τ)).symm
    rw [zA0, zA0, jacobiTheta₂, jacobiTheta₂, Summable.tsum_mul_tsum hsa hsb hsab,
      htot, zCc hsp]
    have hev : (∑' p : ℤ × ℤ, jacobiTheta₂_term (p.1 + p.2) (a + b + 1 / 2) τ *
        jacobiTheta₂_term (p.1 - p.2) (a - b + 1 / 2) τ) =
        zA2 (2 * a) (2 * τ) * zA2 (2 * b) (2 * τ) := by
      have ht : ∀ p : ℤ × ℤ, jacobiTheta₂_term (p.1 + p.2) (a + b + 1 / 2) τ *
          jacobiTheta₂_term (p.1 - p.2) (a - b + 1 / 2) τ =
          jacobiTheta₂_term p.1 (2 * a) (2 * τ) * jacobiTheta₂_term p.2 (2 * b) (2 * τ) := by
        intro ⟨r, t⟩
        simp only [jacobiTheta₂_term, ← exp_add]
        rw [show 2 * ↑pi * I * (↑(r + t) : ℂ) * (a + b + 1 / 2) +
            ↑pi * I * (↑(r + t) : ℂ) ^ 2 * τ +
            (2 * ↑pi * I * (↑(r - t) : ℂ) * (a - b + 1 / 2) +
              ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) =
            (r : ℂ) * (2 * ↑pi * I) +
              (2 * ↑pi * I * (r : ℂ) * (2 * a) + ↑pi * I * (r : ℂ) ^ 2 * (2 * τ) +
              (2 * ↑pi * I * (t : ℂ) * (2 * b) + ↑pi * I * (t : ℂ) ^ 2 * (2 * τ))) by
            push_cast; ring,
          exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul]
      have hs1 := (hasSum_jacobiTheta₂_term (2 * a) h2im).summable
      have hs2 := (hasSum_jacobiTheta₂_term (2 * b) h2im).summable
      have hsp1 : Summable (fun x : ℤ × ℤ =>
          jacobiTheta₂_term x.1 (2 * a) (2 * τ) * jacobiTheta₂_term x.2 (2 * b) (2 * τ)) :=
        (Summable.mul_of_nonneg hs1.norm hs2.norm (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
      simp_rw [ht]; rw [zA2, zA2, jacobiTheta₂, jacobiTheta₂,
        Summable.tsum_mul_tsum hs1 hs2 hsp1]
    have hod : (∑' p : ℤ × ℤ, jacobiTheta₂_term (p.1 + p.2 + 1) (a + b + 1 / 2) τ *
        jacobiTheta₂_term (p.1 - p.2) (a - b + 1 / 2) τ) =
        -(zA1 (2 * a) (2 * τ) * zA1 (2 * b) (2 * τ)) := by
      set fa : ℤ → ℂ := fun r =>
        exp (↑pi * I * ((r : ℂ) + 1 / 2) ^ 2 * (2 * τ) +
          ↑pi * I * (2 * (r : ℂ) + 1) * (2 * a))
      set fb : ℤ → ℂ := fun t =>
        exp (↑pi * I * ((t : ℂ) + 1 / 2) ^ 2 * (2 * τ) +
          ↑pi * I * (2 * (t : ℂ) + 1) * (2 * b))
      have ht : ∀ p : ℤ × ℤ, jacobiTheta₂_term (p.1 + p.2 + 1) (a + b + 1 / 2) τ *
          jacobiTheta₂_term (p.1 - p.2) (a - b + 1 / 2) τ = -(fa p.1 * fb p.2) := by
        intro ⟨r, t⟩
        dsimp only [fa, fb]; simp only [jacobiTheta₂_term, ← exp_add]
        rw [show 2 * ↑pi * I * (↑(r + t + 1) : ℂ) * (a + b + 1 / 2) +
            ↑pi * I * (↑(r + t + 1) : ℂ) ^ 2 * τ +
            (2 * ↑pi * I * (↑(r - t) : ℂ) * (a - b + 1 / 2) +
              ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) =
            (r : ℂ) * (2 * ↑pi * I) + ↑pi * I +
              (↑pi * I * ((r : ℂ) + 1 / 2) ^ 2 * (2 * τ) +
                ↑pi * I * (2 * (r : ℂ) + 1) * (2 * a) +
              (↑pi * I * ((t : ℂ) + 1 / 2) ^ 2 * (2 * τ) +
                ↑pi * I * (2 * (t : ℂ) + 1) * (2 * b))) by
            push_cast; ring,
          exp_add, exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul,
          exp_pi_mul_I, neg_one_mul]
      have hs1 : Summable fa := zB7 (2 * a) (2 * τ) h2im
      have hs2 : Summable fb := zB7 (2 * b) (2 * τ) h2im
      have hsp2 : Summable (fun p : ℤ × ℤ => fa p.1 * fb p.2) :=
        (Summable.mul_of_nonneg hs1.norm hs2.norm (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
      simp_rw [ht, tsum_neg, ← Summable.tsum_mul_tsum hs1 hs2 hsp2,
        zC3 (2 * a) (2 * τ) h2im, zC3 (2 * b) (2 * τ) h2im]; rfl
    simp only [ψ, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hev, hod, sub_eq_add_neg]
  have hpar_plus : ∀ a b : ℂ,
      zA2 (a + b) τ * zA2 (a - b) τ =
        zA2 (2 * a) (2 * τ) * zA2 (2 * b) (2 * τ) +
          zA1 (2 * a) (2 * τ) * zA1 (2 * b) (2 * τ) := by
    intro a b
    have hp := hpar (a + 1 / 2) b
    rw [show a + 1 / 2 + b = (a + b) + 1 / 2 by ring,
      show a + 1 / 2 - b = (a - b) + 1 / 2 by ring,
      (zA4 (a + b) τ).1, (zA4 (a - b) τ).1,
      show 2 * (a + 1 / 2) = 2 * a + 1 by ring] at hp
    have h00_1 : zA2 (2 * a + 1) (2 * τ) = zA2 (2 * a) (2 * τ) :=
      jacobiTheta₂_add_left (2 * a) (2 * τ)
    have h10_1 : zA1 (2 * a + 1) (2 * τ) = -zA1 (2 * a) (2 * τ) := by
      rw [show 2 * a + 1 = (2 * a + 1 / 2) + 1 / 2 by ring,
        (zA4 (2 * a + 1 / 2) (2 * τ)).2.2.2.1,
        (zA4 (2 * a) (2 * τ)).2.2.1]
    rw [h00_1, h10_1] at hp; linear_combination hp
  set A := fun z : ℂ => zA2 (2 * z) (2 * τ)
  set B := fun z : ℂ => zA1 (2 * z) (2 * τ)
  have hsq01 : ∀ z : ℂ, zA0 z τ ^ 2 = A z * A 0 - B z * B 0 := fun z => by
    have := hpar z 0; simp only [add_zero, sub_zero] at this
    rw [sq]; exact this
  have hsq11 : ∀ z : ℂ, zA3 z τ ^ 2 = A z * B 0 - B z * A 0 := fun z => by
    have hp := hpar (z + τ / 2) 0
    simp only [add_zero, sub_zero, mul_zero] at hp
    have h2im : 0 < (2 * τ).im := by
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]; linarith
    rw [(zAf z τ hτ).2.1,
      show 2 * (z + τ / 2) = 2 * z + (2 * τ) / 2 by ring] at hp
    have hs2 := zAf (2 * z) (2 * τ) h2im
    dsimp only [A, B]; rw [hs2.1, hs2.2.2.1] at hp
    set e := exp (-↑pi * I * τ / 4 - ↑pi * I * z)
    have he2 : exp (-↑pi * I * (2 * τ) / 4 - ↑pi * I * (2 * z)) = e ^ 2 := by
      dsimp only [e]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [he2] at hp
    have hne : e ^ 2 ≠ 0 := pow_ne_zero 2 (exp_ne_zero _)
    have hI : (I * e * zA3 z τ) * (I * e * zA3 z τ) = -e ^ 2 * zA3 z τ ^ 2 := by
      rw [show (I * e * zA3 z τ) * (I * e * zA3 z τ) =
        (I * I) * e ^ 2 * zA3 z τ ^ 2 by ring, I_mul_I]; ring
    rw [hI] at hp
    simp only [mul_zero] at hp ⊢
    apply mul_left_cancel₀ hne
    linear_combination -hp
  have h01_0 : zA0 0 τ ^ 2 = A 0 ^ 2 - B 0 ^ 2 := by
    rw [hsq01 0, sq, sq]
  rw [hpar u v, h01_0, hsq01 u, hsq01 v, hsq11 u, hsq11 v]; ring

private lemma zC2p (z τ : ℂ) (hτ : 0 < τ.im) :
    zA2 z τ ^ 2 * zA0 0 τ ^ 2 =
        zA0 z τ ^ 2 * zA2 0 τ ^ 2 - zA3 z τ ^ 2 * zA1 0 τ ^ 2 ∧
      zA1 z τ ^ 2 * zA0 0 τ ^ 2 =
        zA0 z τ ^ 2 * zA1 0 τ ^ 2 - zA3 z τ ^ 2 * zA2 0 τ ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h := zCs z (1 / 2) τ hτ
    have hs := zA4 z τ
    have hs0 := zA4 0 τ
    rw [hs.1, show z - 1 / 2 = (z - 1) + 1 / 2 by ring, (zA4 (z - 1) τ).1,
      show zA2 (z - 1) τ = zA2 z τ by
        rw [zA2, zA2]
        simpa only [sub_add_cancel] using (jacobiTheta₂_add_left (z - 1) τ).symm,
      show (1 / 2 : ℂ) = 0 + 1 / 2 by ring, hs0.1, hs0.2.2.1] at h
    linear_combination h
  · have hst := zAf z τ hτ
    have h3 := zCs z (1 / 2 + τ / 2) τ hτ
    have ha1 : zA0 (z + (1 / 2 + τ / 2)) τ =
        exp (-↑pi * I * τ / 4 - ↑pi * I * z) * zA1 z τ := by
      rw [show z + (1 / 2 + τ / 2) = (z + τ / 2) + 1 / 2 by ring,
        (zA4 (z + τ / 2) τ).1, hst.1]
    have ha2 : zA0 (z - (1 / 2 + τ / 2)) τ =
        exp (-↑pi * I * τ / 4 + ↑pi * I * z) * zA1 z τ := by
      rw [show z - (1 / 2 + τ / 2) = (-(-z + τ / 2) - 1) + 1 / 2 by ring,
        (zA4 (-(-z + τ / 2) - 1) τ).1,
        show zA2 (-(-z + τ / 2) - 1) τ = zA2 (-(-z + τ / 2)) τ by
          rw [zA2, zA2]; simpa only [sub_add_cancel] using
            (jacobiTheta₂_add_left (-(-z + τ / 2) - 1) τ).symm,
        (zA4 (-z + τ / 2) τ).2.2.2.2.1, (zAf (-z) τ hτ).1,
        (zA4 z τ).2.2.2.2.2.2.2]
      simp only [mul_neg, sub_neg_eq_add]
    have hb1 : zA0 (1 / 2 + τ / 2) τ = exp (-↑pi * I * τ / 4) * zA1 0 τ := by
      rw [show (1 / 2 : ℂ) + τ / 2 = (0 + τ / 2) + 1 / 2 by ring,
        (zA4 (0 + τ / 2) τ).1, (zAf 0 τ hτ).1]
      simp only [mul_zero, sub_zero]
    have hb2 : zA3 (1 / 2 + τ / 2) τ = exp (-↑pi * I * τ / 4) * zA2 0 τ := by
      rw [show (1 / 2 : ℂ) + τ / 2 = (0 + τ / 2) + 1 / 2 by ring,
        (zA4 (0 + τ / 2) τ).2.2.1, (zAf 0 τ hτ).2.2.1]
      simp only [mul_zero, sub_zero]
    rw [ha1, ha2, hb1, hb2] at h3
    set e0 := exp (-↑pi * I * τ / 4)
    have hep : exp (-↑pi * I * τ / 4 - ↑pi * I * z) *
        exp (-↑pi * I * τ / 4 + ↑pi * I * z) = e0 ^ 2 := by
      dsimp only [e0]; rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
    apply mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero _ : e0 ≠ 0))
    have hl : exp (-↑pi * I * τ / 4 - ↑pi * I * z) * zA1 z τ *
        (exp (-↑pi * I * τ / 4 + ↑pi * I * z) * zA1 z τ) *
        zA0 0 τ ^ 2 = e0 ^ 2 * (zA1 z τ ^ 2 * zA0 0 τ ^ 2) := by
      rw [← hep]; ring
    rw [hl] at h3; linear_combination h3

private lemma zC2s {t0 a0 b0 tu tv su sv au av bu bv r0 r1 r2 : ℂ}
    (hr2 : t0 ^ 4 * r2 ^ 2 = a0 ^ 4 * r0 ^ 2 - t0 ^ 4 * r1 ^ 2)
    (hr0 : r0 = tu ^ 2 * tv ^ 2 - su ^ 2 * sv ^ 2)
    (hr1 : r1 = su * tu * av * bv + au * bu * sv * tv)
    (hau : au ^ 2 * t0 ^ 2 = tu ^ 2 * a0 ^ 2 - su ^ 2 * b0 ^ 2)
    (hav : av ^ 2 * t0 ^ 2 = tv ^ 2 * a0 ^ 2 - sv ^ 2 * b0 ^ 2)
    (hbu : bu ^ 2 * t0 ^ 2 = tu ^ 2 * b0 ^ 2 - su ^ 2 * a0 ^ 2)
    (hbv : bv ^ 2 * t0 ^ 2 = tv ^ 2 * b0 ^ 2 - sv ^ 2 * a0 ^ 2)
    (ht0 : t0 ≠ 0) :
    r2 ^ 2 = (au * tu * av * tv - su * bu * sv * bv) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 ht0)
  rw [hr2, hr0, hr1]
  linear_combination
    -(bu ^ 2 * t0 ^ 2 * sv ^ 2 * tv ^ 2 + tu ^ 2 * (av ^ 2 * t0 ^ 2) * tv ^ 2) * hau -
      (su ^ 2 * tu ^ 2 * (bv ^ 2 * t0 ^ 2) +
        (tu ^ 2 * a0 ^ 2 - su ^ 2 * b0 ^ 2) * tu ^ 2 * tv ^ 2) * hav -
      ((tu ^ 2 * a0 ^ 2 - su ^ 2 * b0 ^ 2) * sv ^ 2 * tv ^ 2 +
        su ^ 2 * sv ^ 2 * (bv ^ 2 * t0 ^ 2)) * hbu -
      (su ^ 2 * tu ^ 2 * (tv ^ 2 * a0 ^ 2 - sv ^ 2 * b0 ^ 2) +
        su ^ 2 * sv ^ 2 * (tu ^ 2 * b0 ^ 2 - su ^ 2 * a0 ^ 2)) * hbv

private lemma zC2e (a b : ℂ) : Differentiable ℂ (fun z : ℂ => exp (a + b * z)) :=
  ((differentiable_fun_id.const_mul b).const_add a).cexp

private lemma zC2f (τ c : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ => jacobiTheta₂ (z + c) τ) :=
  (show Differentiable ℂ (fun z : ℂ => jacobiTheta₂ z τ) from
    fun z => differentiableAt_jacobiTheta₂_fst z hτ).comp (differentiable_fun_id.add_const c)

private lemma zC2d (τ : ℂ) (hτ : 0 < τ.im) :
    Differentiable ℂ (fun z : ℂ => zA2 z τ) ∧
      Differentiable ℂ (fun z : ℂ => zA0 z τ) ∧
      Differentiable ℂ (fun z : ℂ => zA1 z τ) ∧
      Differentiable ℂ (fun z : ℂ => zA3 z τ) := by
  have he := zC2e (↑pi * I * τ / 4) (↑pi * I)
  refine ⟨fun z => differentiableAt_jacobiTheta₂_fst z hτ, zC2f τ (1 / 2) hτ,
    he.mul (zC2f τ (τ / 2) hτ), ?_⟩
  have h3 : (fun z : ℂ => zA3 z τ) = fun z : ℂ =>
      (-I * exp (↑pi * I * τ / 4 + ↑pi * I * z)) *
        jacobiTheta₂ (z + (1 / 2 + τ / 2)) τ := by
    ext z; dsimp only [zA3]; rw [add_assoc]
  rw [h3]
  exact (he.const_mul (-I)).mul (zC2f τ (1 / 2 + τ / 2) hτ)

private lemma zC2q {A B : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hdA : Differentiable ℂ A) (hdB : Differentiable ℂ B)
    (hd01 : Differentiable ℂ (fun z : ℂ => zA0 z τ))
    (hd11 : Differentiable ℂ (fun z : ℂ => zA3 z τ))
    (hA0 : A 0 ≠ 0)
    (hpyA : ∀ z : ℂ, A z ^ 2 * zA0 0 τ ^ 2 = zA0 z τ ^ 2 * A 0 ^ 2 - zA3 z τ ^ 2 * B 0 ^ 2)
    (hpyB : ∀ z : ℂ, B z ^ 2 * zA0 0 τ ^ 2 = zA0 z τ ^ 2 * B 0 ^ 2 - zA3 z τ ^ 2 * A 0 ^ 2)
    (h11 : ∀ u v : ℂ, zA3 (u + v) τ * zA0 (u - v) τ * (A 0 * B 0) =
      zA3 u τ * zA0 u τ * A v * B v + A u * B u * zA3 v τ * zA0 v τ)
    (x y : ℂ) :
    A (x + y) * zA0 (x - y) τ * (zA0 0 τ * A 0) =
      A x * zA0 x τ * A y * zA0 y τ - zA3 x τ * B x * zA3 y τ * B y := by
  have ht0 : zA0 0 τ ≠ 0 := by simpa only [ofReal_zero] using (zA6 0 hτ).2.1
  have h11_0 : zA3 0 τ = 0 := by
    have hn := (zA4 0 τ).2.2.2.2.2.2.1
    rw [neg_zero] at hn
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    linear_combination hn
  have hsq : ∀ u v : ℂ,
      (A (u + v) * zA0 (u - v) τ * (zA0 0 τ * A 0)) ^ 2 =
        (A u * zA0 u τ * A v * zA0 v τ - zA3 u τ * B u * zA3 v τ * B v) ^ 2 := by
    intro u v
    have hr2 : zA0 0 τ ^ 4 * (A (u + v) * zA0 (u - v) τ * (zA0 0 τ * A 0)) ^ 2 =
        A 0 ^ 4 * (zA0 (u + v) τ * zA0 (u - v) τ * zA0 0 τ ^ 2) ^ 2 -
          zA0 0 τ ^ 4 * (zA3 (u + v) τ * zA0 (u - v) τ * (A 0 * B 0)) ^ 2 := by
      linear_combination
        zA0 0 τ ^ 4 * A 0 ^ 2 * zA0 (u - v) τ ^ 2 * hpyA (u + v)
    exact zC2s hr2 (zCs u v τ hτ) (h11 u v) (hpyA u) (hpyA v) (hpyB u) (hpyB v) ht0
  have h0v : ∀ u : ℂ, A u ≠ 0 → zA0 u τ ≠ 0 → ∀ v : ℂ,
      A (u + v) * zA0 (u - v) τ * (zA0 0 τ * A 0) =
        A u * zA0 u τ * A v * zA0 v τ - zA3 u τ * B u * zA3 v τ * B v := by
    intro u hau htu v
    set L : ℂ → ℂ := fun w => A (u + w) * zA0 (u - w) τ * (zA0 0 τ * A 0)
    set R : ℂ → ℂ := fun w =>
      A u * zA0 u τ * A w * zA0 w τ - zA3 u τ * B u * zA3 w τ * B w
    have hL : Differentiable ℂ L :=
      ((hdA.comp (differentiable_fun_id.const_add u)).mul
        (hd01.comp ((differentiable_const u).sub differentiable_fun_id))).mul_const _
    have hR : Differentiable ℂ R :=
      ((hdA.const_mul _).mul hd01).sub ((hd11.const_mul _).mul hdB)
    have h0 : L 0 = R 0 := by simp only [L, R, add_zero, sub_zero, h11_0]; ring
    have hsum : L 0 + R 0 ≠ 0 := by
      rw [← h0, ← two_mul]
      refine mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ?_
      simp only [L, add_zero, sub_zero]
      exact mul_ne_zero (mul_ne_zero hau htu) (mul_ne_zero ht0 hA0)
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), L z - R z = 0 :=
      ((hL.continuous.add hR.continuous).continuousAt.eventually_ne hsum).mono fun z hz =>
        (mul_eq_zero.mp (by linear_combination hsq u z : (L z - R z) * (L z + R z) = 0)
          |>.resolve_right hz)
    exact sub_eq_zero.mp (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun z _ => (hL.sub hR).analyticAt z) isPreconnected_univ (Set.mem_univ 0) hev
      (Set.mem_univ v))
  have hd : Differentiable ℂ (fun u : ℂ =>
      A (u + y) * zA0 (u - y) τ * (zA0 0 τ * A 0) -
        (A u * zA0 u τ * A y * zA0 y τ - zA3 u τ * B u * zA3 y τ * B y)) :=
    (((hdA.comp (differentiable_fun_id.add_const y)).mul
      (hd01.comp (differentiable_fun_id.sub_const y))).mul_const _).sub
      ((((hdA.mul hd01).mul_const _).mul_const _).sub
        (((hd11.mul hdB).mul_const _).mul_const _))
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), A u ≠ 0 ∧ zA0 u τ ≠ 0 :=
    ((hdA.continuous.continuousAt (x := 0)).eventually_ne hA0).and
      ((hd01.continuous.continuousAt (x := 0)).eventually_ne ht0)
  exact sub_eq_zero.mp (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun z _ => hd.analyticAt z) isPreconnected_univ (Set.mem_univ 0)
    (hev.mono fun z hz => sub_eq_zero.mpr (h0v z hz.1 hz.2 y)) (Set.mem_univ x))

private lemma zC2 (x y τ : ℂ) (hτ : 0 < τ.im) :
    zA3 (x + y) τ * zA0 (x - y) τ * (zA2 0 τ * zA1 0 τ) =
        zA3 x τ * zA0 x τ * zA2 y τ * zA1 y τ +
          zA2 x τ * zA1 x τ * zA3 y τ * zA0 y τ ∧
      zA1 (x + y) τ * zA0 (x - y) τ * (zA0 0 τ * zA1 0 τ) =
        zA1 x τ * zA0 x τ * zA1 y τ * zA0 y τ -
          zA3 x τ * zA2 x τ * zA3 y τ * zA2 y τ ∧
      zA2 (x + y) τ * zA0 (x - y) τ * (zA0 0 τ * zA2 0 τ) =
        zA2 x τ * zA0 x τ * zA2 y τ * zA0 y τ -
          zA3 x τ * zA1 x τ * zA3 y τ * zA1 y τ ∧
      zA0 (x + y) τ * zA0 (x - y) τ * zA0 0 τ ^ 2 =
        zA0 x τ ^ 2 * zA0 y τ ^ 2 - zA3 x τ ^ 2 * zA3 y τ ^ 2 := by
  have h11 : ∀ u v : ℂ,
      zA3 (u + v) τ * zA0 (u - v) τ * (zA2 0 τ * zA1 0 τ) =
        zA3 u τ * zA0 u τ * zA2 v τ * zA1 v τ +
          zA2 u τ * zA1 u τ * zA3 v τ * zA0 v τ := fun u v => by
    obtain ⟨hm, hp⟩ := zBh u v τ hτ
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    linear_combination hm + hp
  obtain ⟨hd2, hd0, hd1, hd3⟩ := zC2d τ hτ
  exact ⟨h11 x y,
    zC2q hτ hd1 hd2 hd0 hd3 (zA6 0 hτ).2.2.1 (fun z => (zC2p z τ hτ).2)
      (fun z => (zC2p z τ hτ).1) (fun u v => by linear_combination h11 u v) x y,
    zC2q hτ hd2 hd1 hd0 hd3 (by simpa only [ofReal_zero] using (zA6 0 hτ).1)
      (fun z => (zC2p z τ hτ).1) (fun z => (zC2p z τ hτ).2) h11 x y,
    zCs x y τ hτ⟩

private lemma zCf {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) := by
  let e : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun s => by
        cases s with
        | inl k => simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceIte]; congr 1; omega
        | inr k =>
          have hm : (2 * k + 1) % 2 ≠ 0 := by omega
          simp only [Sum.elim_inr, hm, ↓reduceIte]; congr 1; omega
      right_inv := fun n => by
        by_cases hm : n % 2 = 0 <;> simp only [hm, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] <;>
          omega }
  have hfc : Summable (fun s : ℕ ⊕ ℕ => ((f (e s) : ℝ) : ℂ)) :=
    (Complex.summable_ofReal.mpr hf).comp_injective e.injective
  apply ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_tsum, Complex.ofReal_tsum, Complex.ofReal_tsum,
    ← e.tsum_eq (fun n => ((f n : ℝ) : ℂ)), zCc hfc]; rfl

private lemma zBe {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) :
    thetaNull00 w * thetaNull01 w = thetaNull01 (w ^ 2) ^ 2 ∧
      thetaNull00 w ^ 2 + thetaNull01 w ^ 2 = 2 * thetaNull00 (w ^ 2) ^ 2 ∧
      thetaNull00 w ^ 2 - thetaNull01 w ^ 2 = 2 * thetaNull10 (w ^ 2) ^ 2 ∧
      thetaNull00 w + thetaNull01 w = 2 * thetaNull00 (w ^ 4) ∧
      thetaNull00 w - thetaNull01 w = 2 * thetaNull10 (w ^ 4) ∧
      thetaNull00 w ^ 4 = thetaNull01 w ^ 4 + thetaNull10 w ^ 4 := by
  obtain ⟨y, hy, rfl⟩ := zBy hw
  set w := Real.exp (-pi * y)
  have hw2_eq : w ^ 2 = Real.exp (-pi * (2 * y)) := by
    dsimp only [w]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hw4_eq : w ^ 4 = Real.exp (-pi * (4 * y)) := by
    dsimp only [w]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have him : ∀ c : ℝ, 0 < c → 0 < (I * (c : ℂ)).im := fun c hc => by
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hc
  have h1 : thetaNull00 w * thetaNull01 w = thetaNull01 (w ^ 2) ^ 2 := by
    apply ofReal_injective
    push_cast
    rw [zAd hy, zAk hy, hw2_eq,
      zAk (by linarith : 0 < 2 * y)]
    have he1 := zAp (him y hy)
    have he2 := zAp (him (2 * y) (by linarith))
    dsimp only at he1 he2
    have hq2 : exp (↑pi * I * (I * ((2 * y : ℝ) : ℂ))) =
        exp (↑pi * I * (I * (y : ℂ))) ^ 2 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [he1.2.1, he1.1, he2.1, hq2,
      show (exp (↑pi * I * (I * (y : ℂ))) ^ 2) ^ 2 =
        exp (↑pi * I * (I * (y : ℂ))) ^ 4 by ring]
    set q := exp (↑pi * I * (I * (y : ℂ)))
    have hq : ‖q‖ < 1 := zAq (him y hy)
    have hp1 := zA8 hq
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hp2 := zA8 hq2
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hp4 := zA8 hq4
    field_simp [hp1, hp2, hp4]
  have h45_gen : ∀ u : ℝ, 0 < u →
      let q := Real.exp (-pi * u)
      thetaNull00 q + thetaNull01 q = 2 * thetaNull00 (q ^ 4) ∧
        thetaNull00 q - thetaNull01 q = 2 * thetaNull10 (q ^ 4) := by
    intro u hu; dsimp only
    set q := Real.exp (-pi * u)
    have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hu)⟩
    have hqa : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
    have hq4a : |q ^ 4| < 1 := by
      rw [abs_of_pos (pow_pos hq.1 4)]; exact pow_lt_one₀ hq.1.le hq.2 (by omega)
    have hs1 : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => pow_nonneg hq.1.le _)
        (fun n => pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith : n + 1 ≤ (n + 1) ^ 2))
        ((summable_geometric_of_lt_one hq.1.le hq.2).comp_injective (add_left_injective 1))
    have hs2 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) :=
      Summable.of_norm_bounded hs1 fun n => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg
          (pow_nonneg hq.1.le _)]
    have hadd : thetaNull00 q + thetaNull01 q = 2 * thetaNull00 (q ^ 4) := by
      rw [zBc hqa, zBx hqa, zBc hq4a]
      have hcomb : (∑' n : ℕ, q ^ ((n + 1) ^ 2)) +
          (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) =
          2 * ∑' k : ℕ, (q ^ 4) ^ ((k + 1) ^ 2) := by
        have hss : Summable (fun n : ℕ =>
            q ^ ((n + 1) ^ 2) + (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := hs1.add hs2
        rw [← hs1.tsum_add hs2, zCf hss]
        have hev0 : (∑' k : ℕ, (q ^ ((2 * k + 1) ^ 2) +
            (-1 : ℝ) ^ (2 * k + 1) * q ^ ((2 * k + 1) ^ 2))) = 0 := by
          convert tsum_zero with k
          rw [Odd.neg_one_pow ⟨k, rfl⟩]; ring
        have hod2 : (∑' k : ℕ, (q ^ ((2 * k + 1 + 1) ^ 2) +
            (-1 : ℝ) ^ (2 * k + 1 + 1) * q ^ ((2 * k + 1 + 1) ^ 2))) =
            2 * ∑' k : ℕ, (q ^ 4) ^ ((k + 1) ^ 2) := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k => ?_
          rw [Even.neg_one_pow ⟨k + 1, by omega⟩, ← pow_mul,
            show 4 * (k + 1) ^ 2 = (2 * k + 1 + 1) ^ 2 by ring]; ring
        rw [hev0, zero_add, hod2]
      linarith
    have hsub : thetaNull00 q - thetaNull01 q = 2 * thetaNull10 (q ^ 4) := by
      rw [zBc hqa, zBx hqa]
      have hq4_eq : q ^ 4 = Real.exp (-pi * (4 * u)) := by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      apply ofReal_injective
      have hcomb : (∑' n : ℕ, q ^ ((n + 1) ^ 2)) -
          (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) =
          2 * ∑' k : ℕ, q ^ ((2 * k + 1) ^ 2) := by
        have hss : Summable (fun n : ℕ =>
            q ^ ((n + 1) ^ 2) - (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := hs1.sub hs2
        rw [← hs1.tsum_sub hs2, zCf hss]
        have hod0 : (∑' k : ℕ, (q ^ ((2 * k + 1 + 1) ^ 2) -
            (-1 : ℝ) ^ (2 * k + 1 + 1) * q ^ ((2 * k + 1 + 1) ^ 2))) = 0 := by
          convert tsum_zero with k; rw [Even.neg_one_pow ⟨k + 1, by omega⟩]; ring
        have hev2 : (∑' k : ℕ, (q ^ ((2 * k + 1) ^ 2) -
            (-1 : ℝ) ^ (2 * k + 1) * q ^ ((2 * k + 1) ^ 2))) =
            2 * ∑' k : ℕ, q ^ ((2 * k + 1) ^ 2) := by
          rw [← tsum_mul_left]; refine tsum_congr fun k => ?_
          rw [Odd.neg_one_pow ⟨k, rfl⟩]; ring
        rw [hod0, add_zero, hev2]
      have hlhs : thetaNull00 q - thetaNull01 q = 4 * ∑' k : ℕ, q ^ ((2 * k + 1) ^ 2) := by
        rw [zBc hqa, zBx hqa]; linarith
      have hrhs : ((thetaNull10 (q ^ 4) : ℝ) : ℂ) =
          2 * ∑' k : ℕ, (q : ℂ) ^ ((2 * k + 1) ^ 2) := by
        rw [hq4_eq, zAs (by linarith : 0 < 4 * u),
          zC3 0 (I * ((4 * u : ℝ) : ℂ)) (him (4 * u) (by linarith))]
        have hsm := zB7 0 (I * ((4 * u : ℝ) : ℂ)) (him (4 * u) (by linarith))
        rw [zD5 hsm]
        have hterm : ∀ k : ℕ,
            exp (↑pi * I * ((k : ℂ) + 1 / 2) ^ 2 * (I * ((4 * u : ℝ) : ℂ)) +
              ↑pi * I * (2 * (k : ℂ) + 1) * 0) = (q : ℂ) ^ ((2 * k + 1) ^ 2) := by
          intro k
          dsimp only [q]; rw [ofReal_exp, ← exp_nat_mul]; congr 1
          rw [mul_zero, add_zero,
            show ↑pi * I * ((k : ℂ) + 1 / 2) ^ 2 * (I * ((4 * u : ℝ) : ℂ)) =
              (I * I) * (4 * ((k : ℂ) + 1 / 2) ^ 2 * ↑pi * (u : ℂ)) by push_cast; ring,
            I_mul_I]
          push_cast; ring
        have htermn : ∀ k : ℕ,
            exp (↑pi * I * ((-(k + 1 : ℕ) : ℤ) + (1 / 2 : ℂ)) ^ 2 *
              (I * ((4 * u : ℝ) : ℂ)) +
              ↑pi * I * (2 * ((-(k + 1 : ℕ) : ℤ) : ℂ) + 1) * 0) =
              (q : ℂ) ^ ((2 * k + 1) ^ 2) := by
          intro k; rw [← hterm k]; congr 1
          simp only [mul_zero, add_zero]; congr 2; push_cast; ring
        have hterm' : ∀ m : ℕ,
            exp (↑pi * I * (((m : ℤ) : ℂ) + 1 / 2) ^ 2 * (I * ((4 * u : ℝ) : ℂ)) +
              ↑pi * I * (2 * ((m : ℤ) : ℂ) + 1) * 0) = (q : ℂ) ^ ((2 * m + 1) ^ 2) :=
          fun m => by simpa only [Int.cast_natCast] using hterm m
        rw [tsum_congr hterm', tsum_congr htermn]; ring
      calc (((1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) -
              (1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2))) : ℝ) : ℂ)
          = (((4 * ∑' k : ℕ, q ^ ((2 * k + 1) ^ 2)) : ℝ) : ℂ) := by congr 1; linarith
        _ = 4 * ∑' k : ℕ, (q : ℂ) ^ ((2 * k + 1) ^ 2) := by
            push_cast; rfl
        _ = ((2 * thetaNull10 (q ^ 4) : ℝ) : ℂ) := by push_cast; rw [hrhs]; ring
    exact ⟨hadd, hsub⟩
  obtain ⟨h4, h5⟩ := h45_gen y hy
  obtain ⟨h4h, h5h⟩ := h45_gen (y / 2) (by linarith)
  have hqh4 : Real.exp (-pi * (y / 2)) ^ 4 = w ^ 2 := by
    rw [hw2_eq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hqh2 : Real.exp (-pi * (y / 2)) ^ 2 = w := by
    dsimp only [w]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hqh4] at h4h h5h
  have h2 : thetaNull00 w ^ 2 + thetaNull01 w ^ 2 = 2 * thetaNull00 (w ^ 2) ^ 2 := by
    have hq2p : w ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos hw.1 2, pow_lt_one₀ hw.1.le hw.2 (by omega)⟩
    apply ofReal_injective; push_cast
    rw [zAd hy, zAk hy, hw2_eq,
      zAd (by linarith : 0 < 2 * y)]
    set τ := I * (y : ℂ)
    have hτ := him y hy
    have h2τ : I * ((2 * y : ℝ) : ℂ) = 2 * τ := by dsimp only [τ]; push_cast; ring
    rw [h2τ]
    have hs1 := (hasSum_jacobiTheta₂_term 0 hτ).summable
    have hs11 : Summable (fun p : ℤ × ℤ => jacobiTheta₂_term p.1 0 τ * jacobiTheta₂_term p.2 0 τ) :=
      (Summable.mul_of_nonneg hs1.norm hs1.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
    have hs2 := (hasSum_jacobiTheta₂_term (1 / 2) hτ).summable
    have hs22 : Summable (fun p : ℤ × ℤ =>
        jacobiTheta₂_term p.1 (1 / 2) τ * jacobiTheta₂_term p.2 (1 / 2) τ) :=
      (Summable.mul_of_nonneg hs2.norm hs2.norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
    rw [zA2, zA0, zA2, sq, sq, sq, jacobiTheta₂, jacobiTheta₂, jacobiTheta₂,
      zero_add, Summable.tsum_mul_tsum hs1 hs1 hs11,
      Summable.tsum_mul_tsum hs2 hs2 hs22, ← hs11.tsum_add hs22]
    set ψ : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
      { toFun := Sum.elim (fun p => (p.1 + p.2, p.1 - p.2))
          (fun p => (p.1 + p.2 + 1, p.1 - p.2))
        invFun := fun q =>
          if Even (q.1 + q.2) then Sum.inl ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
          else Sum.inr ((q.1 + q.2 - 1) / 2, (q.1 - q.2 - 1) / 2)
        left_inv := fun s => by
          rcases s with ⟨r, t⟩ | ⟨r, t⟩
          · have he : Even ((r + t) + (r - t)) := ⟨r, by omega⟩
            simp only [Sum.elim_inl, he, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
          · have ho : ¬Even ((r + t + 1) + (r - t)) := by rintro ⟨k, hk⟩; omega
            simp only [Sum.elim_inr, ho, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
        right_inv := fun ⟨m, n⟩ => by
          by_cases he : Even (m + n)
          · have ⟨k, hk⟩ := he
            simp only [he, ↓reduceIte, Sum.elim_inl, Prod.mk.injEq]; omega
          · rcases Int.not_even_iff_odd.mp he with ⟨k, hk⟩
            simp only [he, ↓reduceIte, Sum.elim_inr, Prod.mk.injEq]; omega }
    have hsp := (hs11.add hs22).comp_injective ψ.injective
    rw [← ψ.tsum_eq]; refine (zCc hsp).trans ?_
    have hodd0 : (∑' p : ℤ × ℤ,
        (jacobiTheta₂_term (p.1 + p.2 + 1) 0 τ * jacobiTheta₂_term (p.1 - p.2) 0 τ +
          jacobiTheta₂_term (p.1 + p.2 + 1) (1 / 2) τ *
            jacobiTheta₂_term (p.1 - p.2) (1 / 2) τ)) = 0 := by
      convert tsum_zero with p
      rcases p with ⟨r, t⟩
      simp only [jacobiTheta₂_term, mul_zero, zero_add, ← exp_add]
      have he : exp (2 * ↑pi * I * (↑(r + t + 1) : ℂ) * (1 / 2) +
          ↑pi * I * (↑(r + t + 1) : ℂ) ^ 2 * τ +
          (2 * ↑pi * I * (↑(r - t) : ℂ) * (1 / 2) +
            ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ)) =
          -exp (↑pi * I * (↑(r + t + 1) : ℂ) ^ 2 * τ +
            ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) := by
        rw [show 2 * ↑pi * I * (↑(r + t + 1) : ℂ) * (1 / 2) +
            ↑pi * I * (↑(r + t + 1) : ℂ) ^ 2 * τ +
            (2 * ↑pi * I * (↑(r - t) : ℂ) * (1 / 2) +
              ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) =
            (r : ℂ) * (2 * ↑pi * I) + ↑pi * I +
              (↑pi * I * (↑(r + t + 1) : ℂ) ^ 2 * τ +
                ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) by push_cast; ring,
          exp_add, exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul,
          exp_pi_mul_I, neg_one_mul]
      rw [he, add_neg_cancel]
    have hev2 : (∑' p : ℤ × ℤ,
        (jacobiTheta₂_term (p.1 + p.2) 0 τ * jacobiTheta₂_term (p.1 - p.2) 0 τ +
          jacobiTheta₂_term (p.1 + p.2) (1 / 2) τ * jacobiTheta₂_term (p.1 - p.2) (1 / 2) τ)) =
        2 * ((∑' n : ℤ, jacobiTheta₂_term n 0 (2 * τ)) *
          (∑' n : ℤ, jacobiTheta₂_term n 0 (2 * τ))) := by
      have h2im : 0 < (2 * τ).im := by dsimp only [τ]; simp only [mul_im, re_ofNat, im_ofNat,
        I_re, I_im, ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero, one_mul]; linarith
      have hs2t := (hasSum_jacobiTheta₂_term 0 h2im).summable
      have hs2p : Summable (fun p : ℤ × ℤ =>
          jacobiTheta₂_term p.1 0 (2 * τ) * jacobiTheta₂_term p.2 0 (2 * τ)) :=
        (Summable.mul_of_nonneg hs2t.norm hs2t.norm (fun _ => norm_nonneg _)
          (fun _ => norm_nonneg _)).of_norm_bounded fun p => (norm_mul _ _).le
      rw [Summable.tsum_mul_tsum hs2t hs2t hs2p, ← tsum_mul_left]
      refine tsum_congr fun ⟨r, t⟩ => ?_
      simp only [jacobiTheta₂_term, mul_zero, zero_add, ← exp_add]
      have h1e : exp (↑pi * I * (↑(r + t) : ℂ) ^ 2 * τ +
          ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) =
          exp (↑pi * I * (r : ℂ) ^ 2 * (2 * τ) + ↑pi * I * (t : ℂ) ^ 2 * (2 * τ)) := by
        congr 1; push_cast; ring
      have h2e : exp (2 * ↑pi * I * (↑(r + t) : ℂ) * (1 / 2) +
          ↑pi * I * (↑(r + t) : ℂ) ^ 2 * τ +
          (2 * ↑pi * I * (↑(r - t) : ℂ) * (1 / 2) +
            ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ)) =
          exp (↑pi * I * (r : ℂ) ^ 2 * (2 * τ) + ↑pi * I * (t : ℂ) ^ 2 * (2 * τ)) := by
        rw [show 2 * ↑pi * I * (↑(r + t) : ℂ) * (1 / 2) +
            ↑pi * I * (↑(r + t) : ℂ) ^ 2 * τ +
            (2 * ↑pi * I * (↑(r - t) : ℂ) * (1 / 2) +
              ↑pi * I * (↑(r - t) : ℂ) ^ 2 * τ) =
            (r : ℂ) * (2 * ↑pi * I) +
              (↑pi * I * (r : ℂ) ^ 2 * (2 * τ) + ↑pi * I * (t : ℂ) ^ 2 * (2 * τ)) by
            push_cast; ring,
          exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, one_mul]
      rw [h1e, h2e]; ring
    simp only [ψ, Function.comp_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hodd0, add_zero, hev2]
  have hs_sq : ∀ u : ℝ, 0 < u →
      thetaNull10 (Real.exp (-pi * u)) ^ 2 =
        2 * thetaNull00 (Real.exp (-pi * (2 * u))) *
          thetaNull10 (Real.exp (-pi * (2 * u))) := by
    intro u hu
    apply ofReal_injective; push_cast
    rw [zAs hu, zAd (by linarith : 0 < 2 * u),
      zAs (by linarith : 0 < 2 * u),
      (zAp (him u hu)).2.2,
      (zAp (him (2 * u) (by linarith))).2.1,
      (zAp (him (2 * u) (by linarith))).2.2]
    set q := exp (↑pi * I * (I * (u : ℂ)))
    have hq2e : exp (↑pi * I * (I * ((2 * u : ℝ) : ℂ))) = q ^ 2 := by
      dsimp only [q]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have he4 : exp (↑pi * I * (I * (u : ℂ)) / 4) ^ 2 =
        exp (↑pi * I * (I * ((2 * u : ℝ) : ℂ)) / 4) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [hq2e, show (q ^ 2) ^ 2 = q ^ 4 by ring]
    rw [show (q ^ 2) ^ 4 = q ^ 8 by ring]
    have hq : ‖q‖ < 1 := zAq (him u hu)
    have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hq8 : ‖q ^ 8‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hp2 := zA8 hq2
    have hp4 := zA8 hq4
    have hp8 := zA8 hq8
    rw [← he4]; field_simp [hp2, hp4, hp8]
  have hw4_eq : w ^ 4 = Real.exp (-pi * (4 * y)) := by
    dsimp only [w]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : thetaNull00 w ^ 2 - thetaNull01 w ^ 2 = 2 * thetaNull10 (w ^ 2) ^ 2 := by
    have hs2 := hs_sq (2 * y) (by linarith)
    rw [show 2 * (2 * y) = 4 * y by ring, ← hw2_eq, ← hw4_eq] at hs2
    calc thetaNull00 w ^ 2 - thetaNull01 w ^ 2
        = (thetaNull00 w + thetaNull01 w) * (thetaNull00 w - thetaNull01 w) := by ring
      _ = 2 * thetaNull00 (w ^ 4) * (2 * thetaNull10 (w ^ 4)) := by rw [h4, h5]
      _ = 2 * (2 * thetaNull00 (w ^ 4) * thetaNull10 (w ^ 4)) := by ring
      _ = 2 * thetaNull10 (w ^ 2) ^ 2 := by rw [hs2]
  have h6 : thetaNull00 w ^ 4 = thetaNull01 w ^ 4 + thetaNull10 w ^ 4 := by
    have hs1 := hs_sq y hy
    rw [← hw2_eq] at hs1
    have hd : thetaNull00 w ^ 4 - thetaNull01 w ^ 4 = thetaNull10 w ^ 4 := by
      calc thetaNull00 w ^ 4 - thetaNull01 w ^ 4
          = (thetaNull00 w ^ 2 + thetaNull01 w ^ 2) *
              (thetaNull00 w ^ 2 - thetaNull01 w ^ 2) := by ring
        _ = 2 * thetaNull00 (w ^ 2) ^ 2 * (2 * thetaNull10 (w ^ 2) ^ 2) := by rw [h2, h3]
        _ = (2 * thetaNull00 (w ^ 2) * thetaNull10 (w ^ 2)) ^ 2 := by ring
        _ = thetaNull10 w ^ 4 := by rw [← hs1]; ring
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private lemma zAg {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    1 - k ^ 2 ≤ 1 - k ^ 2 * Real.sin x ^ 2 ∧ 0 < 1 - k ^ 2 * Real.sin x ^ 2 ∧
      0 < Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2) := by
  have hs : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
  have hk2_lt : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
  have h1 : 1 - k ^ 2 ≤ 1 - k ^ 2 * Real.sin x ^ 2 := by nlinarith
  have h2 : 0 < 1 - k ^ 2 * Real.sin x ^ 2 := by linarith
  exact ⟨h1, h2, Real.sqrt_pos.mpr h2⟩

private lemma zAu {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun x : ℝ => 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)) :=
  continuous_const.div
    ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).sqrt)
    fun x => (zAg hk x).2.2.ne'

private lemma zAn {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun t : ℝ => ellipticF t k) (1 / Real.sqrt (1 - k ^ 2 * Real.sin φ ^ 2)) φ := by
  simpa only [ellipticF] using intervalIntegral.integral_hasDerivAt_right
    ((zAu hk).intervalIntegrable 0 φ)
    ((zAu hk).stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 φ))
    (zAu hk).continuousAt

private lemma zAb {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictMono (fun φ : ℝ => ellipticF φ k) :=
  strictMono_of_deriv_pos fun φ => by
    rw [(zAn hk φ).deriv]
    exact div_pos one_pos (zAg hk φ).2.2

private lemma zCt {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    1 ≤ 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2) := by
  have hpos := (zAg hk x).2.2
  rw [le_div_iff₀ hpos, one_mul]
  have hle : 1 - k ^ 2 * Real.sin x ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg k, sq_nonneg (Real.sin x)]
  exact Real.sqrt_le_one.mpr hle

private lemma zAc {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    ellipticF 0 k = 0 ∧ ellipticF (pi / 2) k = ellipticK k ∧
      (∀ φ : ℝ, ellipticF (-φ) k = -ellipticF φ k) ∧
      (∀ φ : ℝ, ellipticF (φ + pi) k = ellipticF φ k + 2 * ellipticK k) ∧
      (∀ φ : ℝ, ellipticF (pi - φ) k = 2 * ellipticK k - ellipticF φ k) ∧
      (∀ u : ℝ, ellipticF (jacobiAm u k) k = u) ∧
      (∀ φ : ℝ, jacobiAm (ellipticF φ k) k = φ) := by
  set g : ℝ → ℝ := fun x => 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)
  have hgc : Continuous g := zAu hk
  have h0 : ellipticF 0 k = 0 := intervalIntegral.integral_same
  have hK : ellipticF (pi / 2) k = ellipticK k := rfl
  have hodd : ∀ φ : ℝ, ellipticF (-φ) k = -ellipticF φ k := fun φ => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s => ellipticF (-s) k + ellipticF s k) 0 t := fun t => by
      have h1 := (zAn hk (-t)).comp t (hasDerivAt_id t).neg
      have h2 := zAn hk t
      have h3 : HasDerivAt (fun s => ellipticF (-s) k + ellipticF s k) _ t := h1.add h2
      simpa only [Real.sin_neg, neg_sq, mul_neg_one, neg_add_cancel] using h3
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) φ 0
    simp only [neg_zero, h0, add_zero] at hconst
    linarith
  have hpi_val : ellipticF pi k = 2 * ellipticK k := by
    have hsp : ellipticF pi k =
        ellipticF (pi / 2) k + ∫ x in (pi / 2)..pi, g x := by
      simpa only [ellipticF] using (intervalIntegral.integral_add_adjacent_intervals
        (hgc.intervalIntegrable 0 (pi / 2))
        (hgc.intervalIntegrable (pi / 2) pi)).symm
    have h2 : (∫ x in (pi / 2)..pi, g x) = ellipticK k := by
      have hsub := intervalIntegral.integral_comp_sub_left g pi (a := 0) (b := pi / 2)
      rw [show pi - pi / 2 = pi / 2 by ring, sub_zero] at hsub
      rw [← hsub, ellipticK]
      exact intervalIntegral.integral_congr fun x _ => by
        dsimp only [g]; rw [Real.sin_pi_sub]
    rw [hsp, hK, h2]; ring
  have hper : ∀ φ : ℝ, ellipticF (φ + pi) k = ellipticF φ k + 2 * ellipticK k := fun φ => by
    have hd : ∀ t : ℝ, HasDerivAt (fun s => ellipticF (s + pi) k - ellipticF s k) 0 t :=
      fun t => by
        have h1 := (zAn hk (t + pi)).comp t
          ((hasDerivAt_id t).add_const pi)
        have h2 := zAn hk t
        have h3 : HasDerivAt (fun s => ellipticF (s + pi) k - ellipticF s k) _ t := h1.sub h2
        simpa only [id_eq, Real.sin_add_pi, neg_sq, mul_one, sub_self] using h3
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) φ 0
    rw [zero_add, h0, sub_zero, hpi_val] at hconst; linarith
  have hrefl : ∀ φ : ℝ, ellipticF (pi - φ) k = 2 * ellipticK k - ellipticF φ k := fun φ => by
    rw [show pi - φ = (-φ) + pi by ring, hper, hodd]; ring
  have hsurj : ∀ u : ℝ, ∃ φ : ℝ, ellipticF φ k = u := by
    intro u
    have hge : ∀ t : ℝ, 0 ≤ t → t ≤ ellipticF t k := fun t ht => by
      have hi : (∫ _ in (0 : ℝ)..t, (1 : ℝ)) ≤ ∫ x in (0 : ℝ)..t, g x :=
        intervalIntegral.integral_mono_on ht (continuous_const.intervalIntegrable 0 t)
          (hgc.intervalIntegrable 0 t) fun x _ => zCt hk x
      rw [ellipticF]
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hi
    set M := |u| + 1
    have hM : 0 ≤ M := by positivity
    have hhi : u ≤ ellipticF M k := le_trans (by dsimp only [M]; linarith [le_abs_self u])
      (hge M hM)
    have hlo : ellipticF (-M) k ≤ u := by
      rw [hodd]; linarith [hge M hM, neg_abs_le u]
    have hfc : Continuous (fun t : ℝ => ellipticF t k) :=
      continuous_iff_continuousAt.mpr fun t => (zAn hk t).continuousAt
    obtain ⟨φ, _, hφ⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hfc.continuousOn ⟨hlo, hhi⟩
    exact ⟨φ, hφ⟩
  have ham_inv : ∀ φ : ℝ, jacobiAm (ellipticF φ k) k = φ := by
    intro φ
    have hset : {t : ℝ | ellipticF φ k ≤ ellipticF t k} = Set.Ici φ := by
      ext t; exact (zAb hk).le_iff_le
    rw [jacobiAm, hset, csInf_Ici]
  have hf_am : ∀ u : ℝ, ellipticF (jacobiAm u k) k = u := by
    intro u; obtain ⟨φ, rfl⟩ := hsurj u; rw [ham_inv]
  exact ⟨h0, hK, hodd, hper, hrefl, hf_am, ham_inv⟩

private lemma zB0 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : 0 < ellipticK k := by
  have hp := zAc hk
  rw [← hp.2.1, ← hp.1]
  exact zAb hk Real.pi_div_two_pos

private lemma zC8 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - k ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk.1
  have hk2_lt : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  calc Real.sqrt (1 - k ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

private lemma zA9 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    ellipticNome k ∈ Ioo (0 : ℝ) 1 := by
  rw [ellipticNome]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (zB0 (zC8 hk)))
    (zB0 hk)

private lemma zC4 : StrictMonoOn ellipticK (Ioo (0 : ℝ) 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [ellipticK, ellipticK]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos (zAu hk₁).continuousOn
    (zAu hk₂).continuousOn (fun x _ => ?_) ⟨pi / 4, ?_, ?_⟩
  · have hp1 := (zAg hk₁ x).2.2
    have hp2 := (zAg hk₂ x).2.2
    refine one_div_le_one_div_of_le hp2 (Real.sqrt_le_sqrt ?_)
    have : k₁ ^ 2 ≤ k₂ ^ 2 := pow_le_pow_left₀ hk₁.1.le hlt.le 2
    nlinarith [sq_nonneg (Real.sin x)]
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have hp2 := (zAg hk₂ (pi / 4)).2.2
    refine one_div_lt_one_div_of_lt hp2
      (Real.sqrt_lt_sqrt (zAg hk₂ _).2.1.le ?_)
    have hs : 0 < Real.sin (pi / 4) ^ 2 := by rw [Real.sin_pi_div_four]; norm_num
    have hsq : k₁ ^ 2 < k₂ ^ 2 := pow_lt_pow_left₀ hlt hk₁.1.le (by omega)
    nlinarith

private lemma zBz : StrictMonoOn ellipticNome (Ioo (0 : ℝ) 1) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  rw [ellipticNome, ellipticNome]
  refine Real.exp_lt_exp.mpr ?_
  have hK1 := zB0 hk₁
  have hK2 := zB0 hk₂
  have hKl : ellipticK k₁ < ellipticK k₂ := zC4 hk₁ hk₂ hlt
  have hkp : Real.sqrt (1 - k₂ ^ 2) < Real.sqrt (1 - k₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by nlinarith [hk₂.1, hk₂.2])
      (by linarith [pow_lt_pow_left₀ hlt hk₁.1.le (by omega : 2 ≠ 0)])
  have hKpl : ellipticK (Real.sqrt (1 - k₂ ^ 2)) < ellipticK (Real.sqrt (1 - k₁ ^ 2)) :=
    zC4 (zC8 hk₂) (zC8 hk₁) hkp
  have hKp1 := zB0 (zC8 hk₁)
  have hratio : ellipticK (Real.sqrt (1 - k₂ ^ 2)) / ellipticK k₂ <
      ellipticK (Real.sqrt (1 - k₁ ^ 2)) / ellipticK k₁ :=
    div_lt_div₀ hKpl hKl.le hKp1.le hK1
  simp only [neg_mul, neg_div, neg_lt_neg_iff, mul_div_assoc]
  exact mul_lt_mul_of_pos_left hratio Real.pi_pos

private lemma zCk {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun z : ℂ => zA3 z τ)
      (↑pi * zA2 0 τ * zA0 0 τ * zA1 0 τ) 0 := by
  set q := exp (↑pi * I * τ)
  have hq : ‖q‖ < 1 := zAq hτ
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hdiff : DifferentiableAt ℂ (fun z : ℂ => zA3 z τ) 0 := by
    have h1 : DifferentiableAt ℂ (fun z : ℂ =>
        -I * exp (↑pi * I * τ / 4 + ↑pi * I * z)) 0 :=
      (((differentiableAt_id.const_mul (↑pi * I)).const_add
        (↑pi * I * τ / 4)).cexp).const_mul (-I)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta₂ (z + 1 / 2 + τ / 2) τ) 0 :=
      by
        change DifferentiableAt ℂ ((fun w => jacobiTheta₂ w τ) ∘ fun z => z + 1 / 2 + τ / 2) 0
        refine DifferentiableAt.comp 0 (differentiableAt_jacobiTheta₂_fst _ hτ) ?_
        exact (differentiableAt_id.add_const (1 / 2)).add_const (τ / 2)
    exact h1.mul h2
  have hda := hdiff.hasDerivAt
  suffices hval : deriv (fun z : ℂ => zA3 z τ) 0 =
      ↑pi * zA2 0 τ * zA0 0 τ * zA1 0 τ by rwa [← hval]
  have h11_0 : zA3 0 τ = 0 := by
    have h := zAr 0 τ hτ; dsimp only at h
    simp only [mul_zero, Complex.sin_zero, zero_mul] at h; exact h
  have hseq : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hr : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 2) : ℝ)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun m => by simp only [Function.comp_apply]; push_cast; ring
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
    rw [ofReal_zero] at hc; exact hc
  have hseq_ne : ∀ m : ℕ, ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) ≠ 0 := fun m =>
    ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))
  have hsl : Tendsto (fun m : ℕ =>
      (zA3 ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) τ - zA3 0 τ) /
        ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)) atTop (𝓝 (deriv (fun z : ℂ => zA3 z τ) 0)) := by
    rw [hasDerivAt_iff_tendsto_slope] at hda
    refine hda.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Eventually.of_forall fun m => Set.mem_compl_singleton_iff.mpr (hseq_ne m)))
      |>.congr fun m => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero]
  set zseq : ℕ → ℂ := fun m => ((1 / ((m : ℝ) + 2) : ℝ) : ℂ)
  have hsin_sl : Tendsto (fun m : ℕ => Complex.sin (↑pi * zseq m) / zseq m)
      atTop (𝓝 (↑pi)) := by
    have hds : HasDerivAt (fun z : ℂ => Complex.sin (↑pi * z)) (↑pi) 0 := by
      have h1 : HasDerivAt (fun z : ℂ => ↑pi * z) (↑pi * 1) 0 :=
        (hasDerivAt_id (0 : ℂ)).const_mul (↑pi)
      have hh := h1.csin
      simpa only [mul_zero, Complex.cos_zero, one_mul, mul_one] using hh
    rw [hasDerivAt_iff_tendsto_slope] at hds
    refine (hds.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
      (Eventually.of_forall fun m => Set.mem_compl_singleton_iff.mpr (hseq_ne m)))).congr
      fun m => ?_
    simp only [Function.comp_apply, slope_def_field, sub_zero, mul_zero, Complex.sin_zero]
  set F : ℕ → ℕ → ℂ := fun m n =>
    (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1)) * exp (2 * ↑pi * I * zseq m)) *
      (1 - q ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * zseq m))⁻¹)
  have hnorm_w : ∀ m : ℕ, ‖exp (2 * ↑pi * I * zseq m)‖ = 1 := fun m => by
    dsimp only [zseq]
    rw [show 2 * ↑pi * I * ((1 / ((m : ℝ) + 2) : ℝ) : ℂ) =
      ↑(2 * pi * (1 / ((m : ℝ) + 2))) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hF_prod : Tendsto (fun m : ℕ => ∏' n : ℕ, F m n) atTop
      (𝓝 (zA7 (q ^ 2) ^ 3)) := by
    set f0 : ℕ → ℂ := fun n => (1 - q ^ (2 * (n + 1))) ^ 3
    have hf0_tprod : (∏' n : ℕ, f0 n) = zA7 (q ^ 2) ^ 3 := by
      have hm : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
        simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
          zB9 hq 2 2 (by omega)
      have hev : (∏' n : ℕ, (1 - q ^ (2 * (n + 1)))) = zA7 (q ^ 2) := by
        rw [zA7]; exact tprod_congr fun n => by rw [← pow_mul]
      rw [show f0 = fun n : ℕ => (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1))) *
        (1 - q ^ (2 * (n + 1))) by ext n; dsimp only [f0]; ring,
        ((hm.hasProd.mul hm.hasProd).mul hm.hasProd).tprod_eq, hev]; ring
    rw [← hf0_tprod, Metric.tendsto_atTop]
    intro ε hε
    set r := ‖q ^ 2‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr1 : r < 1 := hq2
    have hF_bd : ∀ m n : ℕ, ‖F m n - 1‖ ≤ 7 * r ^ (n + 1) := by
      intro m n
      set a := q ^ (2 * (n + 1))
      set u := exp (2 * ↑pi * I * zseq m)
      have ha : ‖a‖ = r ^ (n + 1) := by
        dsimp only [a, r]; rw [← norm_pow, ← pow_mul]
      have ha1 : ‖a‖ ≤ 1 := by rw [ha]; exact pow_le_one₀ hr0 hr1.le
      have hu : ‖u‖ = 1 := hnorm_w m
      have hui : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
      have hexp : F m n - 1 = -a * (1 + u + u⁻¹) + a ^ 2 * (u + u⁻¹ + 1) - a ^ 3 := by
        dsimp only [F, a, u]
        have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ (exp_ne_zero _)
        linear_combination (a ^ 2 - a ^ 3) * huu
      rw [hexp]
      calc ‖-a * (1 + u + u⁻¹) + a ^ 2 * (u + u⁻¹ + 1) - a ^ 3‖
          ≤ ‖-a * (1 + u + u⁻¹)‖ + ‖a ^ 2 * (u + u⁻¹ + 1)‖ + ‖a ^ 3‖ := by
            linarith [norm_sub_le (-a * (1 + u + u⁻¹) + a ^ 2 * (u + u⁻¹ + 1)) (a ^ 3),
              norm_add_le (-a * (1 + u + u⁻¹)) (a ^ 2 * (u + u⁻¹ + 1))]
        _ ≤ ‖a‖ * 3 + ‖a‖ ^ 2 * 3 + ‖a‖ ^ 3 := by
            rw [norm_mul, norm_neg, norm_mul, norm_pow a 2, norm_pow a 3]
            have h3a : ‖1 + u + u⁻¹‖ ≤ 3 := by
              linarith [norm_add_le (1 + u) u⁻¹, norm_add_le (1 : ℂ) u,
                (norm_one : ‖(1 : ℂ)‖ = 1), hu, hui]
            have h3b : ‖u + u⁻¹ + 1‖ ≤ 3 := by
              rw [show u + u⁻¹ + 1 = 1 + u + u⁻¹ by ring]; exact h3a
            exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3a (norm_nonneg a))
              (mul_le_mul_of_nonneg_left h3b (sq_nonneg ‖a‖))) le_rfl
        _ ≤ 7 * ‖a‖ := by nlinarith [norm_nonneg a, sq_nonneg ‖a‖]
        _ = 7 * r ^ (n + 1) := by rw [ha]
    have hf0_bd : ∀ n : ℕ, ‖f0 n - 1‖ ≤ 7 * r ^ (n + 1) := by
      intro n
      set a := q ^ (2 * (n + 1))
      have ha : ‖a‖ = r ^ (n + 1) := by dsimp only [a, r]; rw [← norm_pow, ← pow_mul]
      have ha1 : ‖a‖ ≤ 1 := by rw [ha]; exact pow_le_one₀ hr0 hr1.le
      rw [show f0 n - 1 = -3 * a + 3 * a ^ 2 - a ^ 3 by dsimp only [f0, a]; ring]
      calc ‖-3 * a + 3 * a ^ 2 - a ^ 3‖
          ≤ ‖-3 * a‖ + ‖3 * a ^ 2‖ + ‖a ^ 3‖ := by
            linarith [norm_sub_le (-3 * a + 3 * a ^ 2) (a ^ 3), norm_add_le (-3 * a) (3 * a ^ 2)]
        _ = 3 * ‖a‖ + 3 * ‖a‖ ^ 2 + ‖a‖ ^ 3 := by
            simp only [norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
        _ ≤ 7 * ‖a‖ := by nlinarith [norm_nonneg a]
        _ = 7 * r ^ (n + 1) := by rw [ha]
    have htail_sum : Summable (fun n : ℕ => 7 * r ^ (n + 1)) :=
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)).mul_left 7
    set M := Real.exp (7 * r / (1 - r))
    have hM_pos : 0 < M := Real.exp_pos _
    have hfin_tail : ∀ (g : ℕ → ℂ), (∀ n : ℕ, ‖g n - 1‖ ≤ 7 * r ^ (n + 1)) →
        ∀ K d : ℕ, ‖(∏ n ∈ range (K + d), g n) - ∏ n ∈ range K, g n‖ ≤
          M * (7 * r ^ (K + 1) / (1 - r)) := by
      intro g hgb K d
      have hprod_le : ∀ L : ℕ, ‖∏ n ∈ range L, g n‖ ≤ M := by
        intro L
        calc ‖∏ n ∈ range L, g n‖
            = ∏ n ∈ range L, ‖g n‖ := norm_prod _ _
          _ ≤ ∏ n ∈ range L, Real.exp (7 * r ^ (n + 1)) :=
              Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun n _ => by
                calc ‖g n‖ = ‖1 + (g n - 1)‖ := by ring_nf
                  _ ≤ 1 + ‖g n - 1‖ := by linarith [norm_add_le (1 : ℂ) (g n - 1),
                      (norm_one : ‖(1 : ℂ)‖ = 1)]
                  _ ≤ 1 + 7 * r ^ (n + 1) := by linarith [hgb n]
                  _ ≤ Real.exp (7 * r ^ (n + 1)) := by
                      linarith [Real.add_one_le_exp (7 * r ^ (n + 1))]
          _ = Real.exp (∑ n ∈ range L, 7 * r ^ (n + 1)) := (Real.exp_sum _ _).symm
          _ ≤ M := Real.exp_le_exp.mpr (by
              have hs : (∑ n ∈ range L, 7 * r ^ (n + 1)) ≤ ∑' n : ℕ, 7 * r ^ (n + 1) :=
                htail_sum.sum_le_tsum _ fun _ _ => by positivity
              have hts : (∑' n : ℕ, 7 * r ^ (n + 1)) = 7 * r / (1 - r) := by
                have : (fun n : ℕ => 7 * r ^ (n + 1)) = fun n : ℕ => (7 * r) * r ^ n := by
                  ext n; rw [pow_succ]; ring
                rw [this, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
              linarith)
      induction d with
      | zero => simp only [add_zero, sub_self, norm_zero]; positivity
      | succ d ih =>
        have hstep : (∏ n ∈ range (K + (d + 1)), g n) - (∏ n ∈ range K, g n) =
            ((∏ n ∈ range (K + d), g n) - ∏ n ∈ range K, g n) +
              (∏ n ∈ range (K + d), g n) * (g (K + d) - 1) := by
          rw [show K + (d + 1) = (K + d) + 1 by omega, Finset.prod_range_succ]; ring
        clear ih hstep
        have htel : ∀ t : ℕ,
            ‖(∏ n ∈ range (K + t), g n) - ∏ n ∈ range K, g n‖ ≤
              M * ∑ j ∈ range t, 7 * r ^ (K + j + 1) := by
          intro t; induction t with
          | zero => simp only [add_zero, sub_self, norm_zero, Finset.range_zero,
              Finset.sum_empty, mul_zero, le_refl]
          | succ t iht =>
            rw [show K + (t + 1) = (K + t) + 1 by omega, Finset.prod_range_succ,
              Finset.sum_range_succ, mul_add]
            calc ‖(∏ x ∈ range (K + t), g x) * g (K + t) - ∏ n ∈ range K, g n‖
                = ‖((∏ x ∈ range (K + t), g x) - ∏ n ∈ range K, g n) +
                    (∏ x ∈ range (K + t), g x) * (g (K + t) - 1)‖ := by congr 1; ring
              _ ≤ ‖(∏ x ∈ range (K + t), g x) - ∏ n ∈ range K, g n‖ +
                    ‖∏ x ∈ range (K + t), g x‖ * ‖g (K + t) - 1‖ := by
                  rw [← norm_mul]; exact norm_add_le _ _
              _ ≤ M * (∑ j ∈ range t, 7 * r ^ (K + j + 1)) +
                    M * (7 * r ^ (K + t + 1)) :=
                  add_le_add iht (mul_le_mul (hprod_le _) (hgb _) (norm_nonneg _) hM_pos.le)
        refine le_trans (htel (d + 1)) (mul_le_mul_of_nonneg_left ?_ hM_pos.le)
        have hgs : Summable (fun j : ℕ => 7 * r ^ (K + 1) * r ^ j) :=
          (summable_geometric_of_lt_one hr0 hr1).mul_left _
        calc (∑ j ∈ range (d + 1), 7 * r ^ (K + j + 1))
            = ∑ j ∈ range (d + 1), 7 * r ^ (K + 1) * r ^ j :=
              Finset.sum_congr rfl fun j _ => by
                rw [show K + j + 1 = (K + 1) + j by omega, pow_add]; ring
          _ ≤ ∑' j : ℕ, 7 * r ^ (K + 1) * r ^ j :=
              hgs.sum_le_tsum _ fun _ _ => by positivity
          _ = 7 * r ^ (K + 1) / (1 - r) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
    have hK_tend : Tendsto (fun K : ℕ => M * (7 * r ^ (K + 1) / (1 - r))) atTop (𝓝 0) := by
      have hrp : Tendsto (fun K : ℕ => r ^ (K + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero, zero_div] using ((hrp.const_mul 7).div_const (1 - r)).const_mul M
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hK_tend (ε / 3) (by linarith))
    have hKK := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hKK
    have hfin_tend : Tendsto (fun m : ℕ => ∏ n ∈ range K, F m n) atTop
        (𝓝 (∏ n ∈ range K, f0 n)) := by
      refine tendsto_finsetProd _ fun n _ => ?_
      dsimp only [F, f0]
      have hw1 : Tendsto (fun m : ℕ => exp (2 * ↑pi * I * zseq m)) atTop (𝓝 1) := by
        have hz0 : Tendsto (fun m : ℕ => 2 * ↑pi * I * zseq m) atTop (𝓝 0) := by
          simpa only [mul_zero] using hseq.const_mul (2 * ↑pi * I)
        simpa only [exp_zero] using hz0.cexp
      have hwi1 : Tendsto (fun m : ℕ => (exp (2 * ↑pi * I * zseq m))⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using hw1.inv₀ one_ne_zero
      simpa only [mul_one, show (1 - q ^ (2 * (n + 1))) ^ 3 =
        (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1))) * (1 - q ^ (2 * (n + 1))) by ring] using
        ((tendsto_const_nhds.sub (hw1.const_mul (q ^ (2 * (n + 1))))).const_mul
          (1 - q ^ (2 * (n + 1)))).mul
          (tendsto_const_nhds.sub (hwi1.const_mul (q ^ (2 * (n + 1)))))
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfin_tend (ε / 3) (by linarith)
    refine ⟨N0, fun m hm => ?_⟩
    have hmF : Multipliable (F m) := by
      have hm1 : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
        simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
          zB9 hq 2 2 (by omega)
      have hm2 : Multipliable (fun n : ℕ =>
          1 - q ^ (2 * (n + 1)) * exp (2 * ↑pi * I * zseq m)) := by
        simpa only [sub_eq_add_neg, ← neg_mul_eq_mul_neg,
          show ∀ n : ℕ, 1 + -(q ^ (2 * (n + 1)) * exp (2 * ↑pi * I * zseq m)) =
            1 + (-exp (2 * ↑pi * I * zseq m)) * q ^ (2 * n + 2) by
            intro n; rw [show 2 * (n + 1) = 2 * n + 2 by omega]; ring] using
          (zAx (c := -exp (2 * ↑pi * I * zseq m)) hq 2 2 (by omega)).1
      have hm3 : Multipliable (fun n : ℕ =>
          1 - q ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * zseq m))⁻¹) := by
        simpa only [sub_eq_add_neg,
          show ∀ n : ℕ, 1 + -(q ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * zseq m))⁻¹) =
            1 + (-(exp (2 * ↑pi * I * zseq m))⁻¹) * q ^ (2 * n + 2) by
            intro n; rw [show 2 * (n + 1) = 2 * n + 2 by omega]; ring] using
          (zAx (c := -(exp (2 * ↑pi * I * zseq m))⁻¹) hq 2 2 (by omega)).1
      exact (hm1.mul hm2).mul hm3
    have hmf0 : Multipliable f0 := by
      have hm1 : Multipliable (fun n : ℕ => 1 - q ^ (2 * (n + 1))) := by
        simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
          zB9 hq 2 2 (by omega)
      exact ((hm1.mul hm1).mul hm1).congr fun n => by dsimp only [f0]; ring
    have htF : ‖(∏' n : ℕ, F m n) - ∏ n ∈ range K, F m n‖ ≤
        M * (7 * r ^ (K + 1) / (1 - r)) :=
      le_of_tendsto (((hmF.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat K)).sub_const
        _).norm) (Eventually.of_forall fun d => by
          simpa only [Function.comp_apply, add_comm d K] using hfin_tail (F m) (hF_bd m) K d)
    have htf0 : ‖(∏' n : ℕ, f0 n) - ∏ n ∈ range K, f0 n‖ ≤
        M * (7 * r ^ (K + 1) / (1 - r)) :=
      le_of_tendsto (((hmf0.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat K)).sub_const
        _).norm) (Eventually.of_forall fun d => by
          simpa only [Function.comp_apply, add_comm d K] using hfin_tail f0 hf0_bd K d)
    have hmid := hN0 m hm
    rw [dist_eq_norm] at hmid ⊢
    calc ‖(∏' n : ℕ, F m n) - ∏' n : ℕ, f0 n‖
        ≤ ‖(∏' n : ℕ, F m n) - ∏ n ∈ range K, F m n‖ +
            ‖(∏ n ∈ range K, F m n) - ∏ n ∈ range K, f0 n‖ +
            ‖(∏' n : ℕ, f0 n) - ∏ n ∈ range K, f0 n‖ := by
          have h1 := norm_add_le ((∏' n : ℕ, F m n) - ∏ n ∈ range K, F m n)
            (((∏ n ∈ range K, F m n) - ∏ n ∈ range K, f0 n) -
              ((∏' n : ℕ, f0 n) - ∏ n ∈ range K, f0 n))
          have h2 := norm_sub_le ((∏ n ∈ range K, F m n) - ∏ n ∈ range K, f0 n)
            ((∏' n : ℕ, f0 n) - ∏ n ∈ range K, f0 n)
          rw [show ((∏' n : ℕ, F m n) - ∏ n ∈ range K, F m n) +
            (((∏ n ∈ range K, F m n) - ∏ n ∈ range K, f0 n) -
              ((∏' n : ℕ, f0 n) - ∏ n ∈ range K, f0 n)) =
            (∏' n : ℕ, F m n) - ∏' n : ℕ, f0 n by ring] at h1
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hlim2 : Tendsto (fun m : ℕ => (zA3 (zseq m) τ - zA3 0 τ) / zseq m) atTop
      (𝓝 (2 * exp (↑pi * I * τ / 4) * ↑pi * zA7 (q ^ 2) ^ 3)) := by
    refine ((hsin_sl.const_mul (2 * exp (↑pi * I * τ / 4))).mul hF_prod).congr fun m => ?_
    rw [h11_0, sub_zero, zAr (zseq m) τ hτ]
    dsimp only [F, q]; ring
  have heq := tendsto_nhds_unique hsl hlim2
  rw [heq]
  obtain ⟨he01, he00, he10⟩ := zAp hτ
  rw [he00, he01, he10]
  have hp1 := zA8 hq
  have hp2 := zA8 hq2
  have hp4 := zA8 hq4
  dsimp only [q] at hp1 hp2 hp4 ⊢; field_simp [hp1, hp2, hp4]

private lemma zC5 {y : ℝ} (hy : 0 < y) (r : ℝ) :
    let τ : ℂ := I * (y : ℂ)
    (zA2 (r : ℂ) τ).im = 0 ∧ (zA0 (r : ℂ) τ).im = 0 ∧
      (zA1 (r : ℂ) τ).im = 0 ∧ (zA3 (r : ℂ) τ).im = 0 ∧
      0 < (zA2 (r : ℂ) τ).re ∧ 0 < (zA0 (r : ℂ) τ).re ∧
      (0 ≤ r → r < 1 / 2 → 0 < (zA1 (r : ℂ) τ).re) ∧
      (0 < r → r ≤ 1 / 2 → 0 < (zA3 (r : ℂ) τ).re) := by
  dsimp only
  set τ : ℂ := I * (y : ℂ)
  set q : ℝ := Real.exp (-pi * y)
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have hq_eq : exp (↑pi * I * τ) = (q : ℂ) := zB6 y
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)⟩
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [← hq_eq]; exact zAq hτ
  have hpair1 : ∀ (s : ℝ), s = 1 ∨ s = -1 → ∀ (b : ℕ), 0 < b →
      ∃ P : ℝ, 0 < P ∧
        (∏' n : ℕ, (1 - (q : ℂ) ^ (2 * (n + 1))) *
          (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * exp (2 * ↑pi * I * (r : ℂ))) *
          (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * (exp (2 * ↑pi * I * (r : ℂ)))⁻¹)) =
          (P : ℂ) := by
    intro s hs1 b hb
    set w := exp (2 * ↑pi * I * (r : ℂ))
    have hw : ‖w‖ = 1 := by
      dsimp only [w]
      rw [show 2 * ↑pi * I * (r : ℂ) = ↑(2 * pi * r) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
    have hsc : ‖(s : ℂ) * w‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show |s| = 1 by rcases hs1 with rfl | rfl <;> norm_num, one_mul, hw]
    have hsci : ‖(s : ℂ) * w⁻¹‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        show |s| = 1 by rcases hs1 with rfl | rfl <;> norm_num, one_mul, hw, inv_one]
    set fr : ℕ → ℝ := fun n => (1 - q ^ (2 * (n + 1))) *
      (1 + 2 * s * q ^ (2 * n + b) * Real.cos (2 * pi * r) + q ^ (2 * (2 * n + b)))
    have hfr_eq : ∀ n : ℕ, ((fr n : ℝ) : ℂ) =
        (1 - (q : ℂ) ^ (2 * (n + 1))) * (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w) *
          (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w⁻¹) := by
      intro n; dsimp only [fr, w]
      have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have hwsum : exp (2 * ↑pi * I * (r : ℂ)) + (exp (2 * ↑pi * I * (r : ℂ)))⁻¹ =
          2 * ((Real.cos (2 * pi * r) : ℝ) : ℂ) := by
        rw [ofReal_cos, Complex.cos, ← exp_neg,
          show 2 * ↑pi * I * (r : ℂ) = ↑(2 * pi * r) * I by push_cast; ring,
          show -(↑(2 * pi * r) * I) = -↑(2 * pi * r) * I by ring]; ring
      have hwmul : exp (2 * ↑pi * I * (r : ℂ)) * (exp (2 * ↑pi * I * (r : ℂ)))⁻¹ =
          1 := mul_inv_cancel₀ (exp_ne_zero _)
      set e := exp (2 * ↑pi * I * (r : ℂ))
      have hss : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
      rw [ofReal_mul, ofReal_sub, ofReal_one, ofReal_pow, ofReal_add, ofReal_add, ofReal_one,
        ofReal_pow, ofReal_mul, ofReal_mul, ofReal_mul, ofReal_ofNat, ofReal_pow]
      calc (1 - (q : ℂ) ^ (2 * (n + 1))) *
              (1 + 2 * (s : ℂ) * (q : ℂ) ^ (2 * n + b) * ↑(Real.cos (2 * pi * r)) +
                (q : ℂ) ^ (2 * (2 * n + b)))
          = (1 - (q : ℂ) ^ (2 * (n + 1))) *
              (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * (e + e⁻¹) +
                (s : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n + b)) ^ 2 * (e * e⁻¹)) := by
            rw [hwsum, hwmul, hss, pow_mul']; ring
        _ = (1 - (q : ℂ) ^ (2 * (n + 1))) * (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * e) *
              (1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * e⁻¹) := by ring
    have hm1 : Multipliable (fun n : ℕ => 1 - (q : ℂ) ^ (2 * (n + 1))) := by
      simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
        zB9 hqc 2 2 (by omega)
    have hm2 : Multipliable (fun n : ℕ => 1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w) := by
      simpa only [show ∀ n : ℕ, (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w =
        ((s : ℂ) * w) * (q : ℂ) ^ (2 * n + b) by intro n; ring] using
        (zAx (c := (s : ℂ) * w) hqc 2 b (by omega)).1
    have hm3 : Multipliable (fun n : ℕ => 1 + (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w⁻¹) := by
      simpa only [show ∀ n : ℕ, (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w⁻¹ =
        ((s : ℂ) * w⁻¹) * (q : ℂ) ^ (2 * n + b) by intro n; ring] using
        (zAx (c := (s : ℂ) * w⁻¹) hqc 2 b (by omega)).1
    have hhp := (hm1.hasProd.mul hm2.hasProd).mul hm3.hasProd
    have hne : (∏' n : ℕ, ((fr n : ℝ) : ℂ)) ≠ 0 := by
      simp_rw [hfr_eq]; rw [hhp.tprod_eq]
      exact mul_ne_zero (mul_ne_zero
        (by simpa only [show ∀ n : ℕ, 2 * n + 2 = 2 * (n + 1) by omega] using
          zBr hqc 2 2 (by omega) (by omega))
        (by simpa only [show ∀ n : ℕ, (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w =
          (q : ℂ) ^ (2 * n + b) * ((s : ℂ) * w) by intro n; ring] using
          zBf hqc hsc 2 b (by omega) hb))
        (by simpa only [show ∀ n : ℕ, (s : ℂ) * (q : ℂ) ^ (2 * n + b) * w⁻¹ =
          (q : ℂ) ^ (2 * n + b) * ((s : ℂ) * w⁻¹) by intro n; ring] using
          zBf hqc hsci 2 b (by omega) hb)
    have hhp' : HasProd (fun n : ℕ => ((fr n : ℝ) : ℂ)) (∏' n : ℕ, ((fr n : ℝ) : ℂ)) := by
      have h := hhp
      rw [← funext hfr_eq] at h
      rwa [← h.tprod_eq] at h
    obtain ⟨hrr, hcr⟩ := zB2 hhp'
    have hP_nn : 0 ≤ ∏' n : ℕ, fr n := by
      rw [hrr.tprod_eq]
      refine ge_of_tendsto hrr.tendsto_prod_nat (Eventually.of_forall fun N =>
        Finset.prod_nonneg fun n _ => mul_nonneg
          (by linarith [pow_lt_one₀ hq.1.le hq.2 (by omega : 2 * (n + 1) ≠ 0)]) ?_)
      have hc : -1 ≤ s * Real.cos (2 * pi * r) := by
        rcases hs1 with rfl | rfl
        · simpa only [one_mul] using Real.neg_one_le_cos (2 * pi * r)
        · linarith [Real.cos_le_one (2 * pi * r)]
      have hqn : 0 ≤ q ^ (2 * n + b) := pow_nonneg hq.1.le _
      rw [pow_mul']; nlinarith [sq_nonneg (1 - q ^ (2 * n + b))]
    refine ⟨∏' n : ℕ, fr n, lt_of_le_of_ne hP_nn fun h0 =>
      hne (by rw [← hcr]; exact ofReal_eq_zero.mpr h0.symm), ?_⟩
    rw [hcr]; exact tprod_congr fun n => (hfr_eq n).symm
  obtain ⟨P00, hP00, he00⟩ := hpair1 1 (Or.inl rfl) 1 (by omega)
  obtain ⟨P01, hP01, he01⟩ := hpair1 (-1) (Or.inr rfl) 1 (by omega)
  obtain ⟨P10, hP10, he10⟩ := hpair1 1 (Or.inl rfl) 2 (by omega)
  obtain ⟨P11, hP11, he11⟩ := hpair1 (-1) (Or.inr rfl) 2 (by omega)
  have hc00 : zA2 (r : ℂ) τ = (P00 : ℂ) := by
    rw [zAv (r : ℂ) τ hτ]; rw [hq_eq, ← he00]
    exact tprod_congr fun n => by push_cast; ring
  have hc01 : zA0 (r : ℂ) τ = (P01 : ℂ) := by
    rw [zAy (r : ℂ) τ hτ]; rw [hq_eq, ← he01]
    exact tprod_congr fun n => by push_cast; ring
  have hq4 : exp (↑pi * I * τ / 4) = ((Real.exp (-pi * y / 4) : ℝ) : ℂ) := by
    dsimp only [τ]; rw [ofReal_exp]; congr 1
    rw [show ↑pi * I * (I * (y : ℂ)) / 4 = (I * I) * (↑pi * (y : ℂ)) / 4 by ring,
      I_mul_I]
    push_cast; ring
  have hc10 : zA1 (r : ℂ) τ =
      (((2 * Real.exp (-pi * y / 4) * Real.cos (pi * r) * P10) : ℝ) : ℂ) := by
    rw [zAz (r : ℂ) τ hτ]
    rw [hq_eq, hq4, show (↑pi : ℂ) * (r : ℂ) = ↑(pi * r) by push_cast; ring,
      ← ofReal_cos]
    have hp : (∏' n : ℕ, (1 - (q : ℂ) ^ (2 * (n + 1))) *
        (1 + (q : ℂ) ^ (2 * (n + 1)) * exp (2 * ↑pi * I * (r : ℂ))) *
        (1 + (q : ℂ) ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * (r : ℂ)))⁻¹)) = (P10 : ℂ) := by
      rw [← he10]; exact tprod_congr fun n => by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]; push_cast; ring
    rw [hp]; push_cast; rfl
  have hc11 : zA3 (r : ℂ) τ =
      (((2 * Real.exp (-pi * y / 4) * Real.sin (pi * r) * P11) : ℝ) : ℂ) := by
    rw [zAr (r : ℂ) τ hτ]
    rw [hq_eq, hq4, show (↑pi : ℂ) * (r : ℂ) = ↑(pi * r) by push_cast; ring,
      ← ofReal_sin]
    have hp : (∏' n : ℕ, (1 - (q : ℂ) ^ (2 * (n + 1))) *
        (1 - (q : ℂ) ^ (2 * (n + 1)) * exp (2 * ↑pi * I * (r : ℂ))) *
        (1 - (q : ℂ) ^ (2 * (n + 1)) * (exp (2 * ↑pi * I * (r : ℂ)))⁻¹)) = (P11 : ℂ) := by
      rw [← he11]; exact tprod_congr fun n => by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega]; push_cast; ring
    rw [hp]; push_cast; rfl
  rw [hc00, hc01, hc10, hc11]
  simp only [ofReal_im, ofReal_re, true_and, hP00, hP01]
  refine ⟨fun hr0 hr1 => ?_, fun hr0 hr1 => ?_⟩
  · have hc : 0 < Real.cos (pi * r) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    positivity
  · have hs : 0 < Real.sin (pi * r) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr0) (by nlinarith [Real.pi_pos])
    positivity

private lemma zBm {y : ℝ} (hy : 0 < y) :
    let q := Real.exp (-pi * y)
    let k := thetaNull10 q ^ 2 / thetaNull00 q ^ 2
    let τ : ℂ := I * (y : ℂ)
    k ∈ Ioo (0 : ℝ) 1 ∧
      Real.sqrt (1 - k ^ 2) = thetaNull01 q ^ 2 / thetaNull00 q ^ 2 ∧
      ellipticK k = pi / 2 * thetaNull00 q ^ 2 ∧
      ellipticNome k = q ∧
      ∀ r : ℝ,
        ((jacobiSn (r * ellipticK k) k : ℝ) : ℂ) =
            (zA2 0 τ / zA1 0 τ) * (zA3 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) ∧
          ((jacobiCn (r * ellipticK k) k : ℝ) : ℂ) =
            (zA0 0 τ / zA1 0 τ) * (zA1 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) ∧
          ((jacobiDn (r * ellipticK k) k : ℝ) : ℂ) =
            (zA0 0 τ / zA2 0 τ) *
              (zA2 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) := by
  have hK_formula : ∀ u : ℝ, 0 < u →
      let qu := Real.exp (-pi * u)
      let ku := thetaNull10 qu ^ 2 / thetaNull00 qu ^ 2
      let τu : ℂ := I * (u : ℂ)
      ku ∈ Ioo (0 : ℝ) 1 ∧
        Real.sqrt (1 - ku ^ 2) = thetaNull01 qu ^ 2 / thetaNull00 qu ^ 2 ∧
        ellipticK ku = pi / 2 * thetaNull00 qu ^ 2 ∧
        ∀ r : ℝ,
          ((jacobiSn (r * ellipticK ku) ku : ℝ) : ℂ) =
              (zA2 0 τu / zA1 0 τu) *
                (zA3 ((r : ℂ) / 2) τu / zA0 ((r : ℂ) / 2) τu) ∧
            ((jacobiCn (r * ellipticK ku) ku : ℝ) : ℂ) =
              (zA0 0 τu / zA1 0 τu) *
                (zA1 ((r : ℂ) / 2) τu / zA0 ((r : ℂ) / 2) τu) ∧
            ((jacobiDn (r * ellipticK ku) ku : ℝ) : ℂ) =
              (zA0 0 τu / zA2 0 τu) *
                (zA2 ((r : ℂ) / 2) τu / zA0 ((r : ℂ) / 2) τu) := by
    intro u hu; dsimp only
    set q := Real.exp (-pi * u)
    have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hu)⟩
    set u0 := thetaNull00 q; set t0 := thetaNull01 q; set s0 := thetaNull10 q
    have hu0 := zAt hq; have ht0 := zB3 hq; have hs0 := zCe hq
    have h4 := (zBe hq).2.2.2.2.2
    set k := s0 ^ 2 / u0 ^ 2
    have hk : k ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos (sq_pos_of_pos hs0) (sq_pos_of_pos hu0),
        (div_lt_one (sq_pos_of_pos hu0)).mpr ?_⟩
      have : s0 ^ 4 < u0 ^ 4 := by linarith [pow_pos ht0 4]
      nlinarith [sq_nonneg s0, sq_nonneg u0]
    have hkp : Real.sqrt (1 - k ^ 2) = t0 ^ 2 / u0 ^ 2 := by
      have h1 : 1 - k ^ 2 = (t0 ^ 2 / u0 ^ 2) ^ 2 := by
        dsimp only [k]
        rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 (sq_pos_of_pos hu0).ne')]
        congr 1; linear_combination h4
      rw [h1, Real.sqrt_sq (by positivity)]
    set τ : ℂ := I * (u : ℂ)
    have hτ : 0 < τ.im := by
      simp only [τ, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hu
    have hcu0 : (u0 : ℂ) = zA2 0 τ := zAd hu
    have hct0 : (t0 : ℂ) = zA0 0 τ := zAk hu
    have hcs0 : (s0 : ℂ) = zA1 0 τ := zAs hu
    set Sc : ℂ → ℂ := fun z => (zA2 0 τ / zA1 0 τ) * (zA3 z τ / zA0 z τ)
    set Cc : ℂ → ℂ := fun z => (zA0 0 τ / zA1 0 τ) * (zA1 z τ / zA0 z τ)
    set Dc : ℂ → ℂ := fun z => (zA0 0 τ / zA2 0 τ) * (zA2 z τ / zA0 z τ)
    set S : ℝ → ℝ := fun x => (Sc (x : ℂ)).re
    set C : ℝ → ℝ := fun x => (Cc (x : ℂ)).re
    set D : ℝ → ℝ := fun x => (Dc (x : ℂ)).re
    have hreal : ∀ x : ℝ, ((S x : ℝ) : ℂ) = Sc (x : ℂ) ∧
        ((C x : ℝ) : ℂ) = Cc (x : ℂ) ∧ ((D x : ℝ) : ℂ) = Dc (x : ℂ) := by
      intro x
      obtain ⟨hi00, hi01, hi10, hi11, _, _, _, _⟩ := zC5 hu x
      have hr00 : zA2 (x : ℂ) τ = (((zA2 (x : ℂ) τ).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [ofReal_im]; exact hi00)
      have hr01 : zA0 (x : ℂ) τ = (((zA0 (x : ℂ) τ).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [ofReal_im]; exact hi01)
      have hr10 : zA1 (x : ℂ) τ = (((zA1 (x : ℂ) τ).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [ofReal_im]; exact hi10)
      have hr11 : zA3 (x : ℂ) τ = (((zA3 (x : ℂ) τ).re : ℝ) : ℂ) :=
        Complex.ext rfl (by rw [ofReal_im]; exact hi11)
      have hsc : Sc (x : ℂ) =
          (((u0 / s0 * ((zA3 (x : ℂ) τ).re / (zA0 (x : ℂ) τ).re)) : ℝ) : ℂ) := by
        dsimp only [Sc]; rw [← hcu0, ← hcs0, hr11, hr01]; push_cast; rfl
      have hcc : Cc (x : ℂ) =
          (((t0 / s0 * ((zA1 (x : ℂ) τ).re / (zA0 (x : ℂ) τ).re)) : ℝ) : ℂ) := by
        dsimp only [Cc]; rw [← hct0, ← hcs0, hr10, hr01]; push_cast; rfl
      have hdc : Dc (x : ℂ) =
          (((t0 / u0 * ((zA2 (x : ℂ) τ).re / (zA0 (x : ℂ) τ).re)) : ℝ) : ℂ) := by
        dsimp only [Dc]; rw [← hct0, ← hcu0, hr00, hr01]; push_cast; rfl
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S]; rw [hsc, ofReal_re]
      · dsimp only [C]; rw [hcc, ofReal_re]
      · dsimp only [D]; rw [hdc, ofReal_re]
    have hpyth : ∀ x : ℝ, S x ^ 2 + C x ^ 2 = 1 ∧ D x ^ 2 + k ^ 2 * S x ^ 2 = 1 := by
      intro x
      have ht_ne : zA0 (x : ℂ) τ ≠ 0 := (zA6 x hτ).2.1
      have hu0c : zA2 0 τ ≠ 0 := by rw [← hcu0]; exact ofReal_ne_zero.mpr hu0.ne'
      have ht0c : zA0 0 τ ≠ 0 := by rw [← hct0]; exact ofReal_ne_zero.mpr ht0.ne'
      have hs0c : zA1 0 τ ≠ 0 := by rw [← hcs0]; exact ofReal_ne_zero.mpr hs0.ne'
      have hp00 : zA2 (x : ℂ) τ ^ 2 * zA0 0 τ ^ 2 =
          zA0 (x : ℂ) τ ^ 2 * zA2 0 τ ^ 2 -
            zA3 (x : ℂ) τ ^ 2 * zA1 0 τ ^ 2 := by
        have h := (zC2 (x : ℂ) (1 / 2) τ hτ).2.2.2
        have hs := zA4 (x : ℂ) τ
        have hs0' := zA4 0 τ
        rw [hs.1, show (x : ℂ) - 1 / 2 = ((x : ℂ) - 1) + 1 / 2 by ring,
          (zA4 ((x : ℂ) - 1) τ).1,
          show zA2 ((x : ℂ) - 1) τ = zA2 (x : ℂ) τ by
            rw [zA2, zA2]
            simpa only [sub_add_cancel] using (jacobiTheta₂_add_left ((x : ℂ) - 1) τ).symm,
          show (1 / 2 : ℂ) = 0 + 1 / 2 by ring, hs0'.1, hs0'.2.2.1] at h
        linear_combination h
      have hp10 : zA1 (x : ℂ) τ ^ 2 * zA0 0 τ ^ 2 =
          zA0 (x : ℂ) τ ^ 2 * zA1 0 τ ^ 2 -
            zA3 (x : ℂ) τ ^ 2 * zA2 0 τ ^ 2 := by
        have h := (zC2 (x : ℂ) (1 / 2 + τ / 2) τ hτ).2.2.2
        have hst := zAf (x : ℂ) τ hτ
        have hst0 := zAf 0 τ hτ
        have ha1 : zA0 ((x : ℂ) + (1 / 2 + τ / 2)) τ =
            exp (-↑pi * I * τ / 4 - ↑pi * I * (x : ℂ)) * zA1 (x : ℂ) τ := by
          rw [show (x : ℂ) + (1 / 2 + τ / 2) = ((x : ℂ) + τ / 2) + 1 / 2 by ring,
            (zA4 ((x : ℂ) + τ / 2) τ).1, hst.1]
        have ha2 : zA0 ((x : ℂ) - (1 / 2 + τ / 2)) τ =
            exp (-↑pi * I * τ / 4 + ↑pi * I * (x : ℂ)) * zA1 (x : ℂ) τ := by
          rw [show (x : ℂ) - (1 / 2 + τ / 2) = (-(-(x : ℂ) + τ / 2) - 1) + 1 / 2 by ring,
            (zA4 (-(-(x : ℂ) + τ / 2) - 1) τ).1,
            show zA2 (-(-(x : ℂ) + τ / 2) - 1) τ = zA2 (-(-(x : ℂ) + τ / 2)) τ by
              rw [zA2, zA2]; simpa only [sub_add_cancel] using
                (jacobiTheta₂_add_left (-(-(x : ℂ) + τ / 2) - 1) τ).symm,
            (zA4 (-(x : ℂ) + τ / 2) τ).2.2.2.2.1,
            (zAf (-(x : ℂ)) τ hτ).1,
            (zA4 (x : ℂ) τ).2.2.2.2.2.2.2]
          simp only [mul_neg, sub_neg_eq_add]
        have hb1 : zA0 (1 / 2 + τ / 2) τ = exp (-↑pi * I * τ / 4) * zA1 0 τ := by
          rw [show (1 / 2 : ℂ) + τ / 2 = (0 + τ / 2) + 1 / 2 by ring,
            (zA4 (0 + τ / 2) τ).1, hst0.1]; simp only [mul_zero, sub_zero]
        have hb2 : zA3 (1 / 2 + τ / 2) τ = exp (-↑pi * I * τ / 4) * zA2 0 τ := by
          rw [show (1 / 2 : ℂ) + τ / 2 = (0 + τ / 2) + 1 / 2 by ring,
            (zA4 (0 + τ / 2) τ).2.2.1, hst0.2.2.1]
          simp only [mul_zero, sub_zero]
        rw [ha1, ha2, hb1, hb2] at h
        set e0 := exp (-↑pi * I * τ / 4)
        have hep : exp (-↑pi * I * τ / 4 - ↑pi * I * (x : ℂ)) *
            exp (-↑pi * I * τ / 4 + ↑pi * I * (x : ℂ)) = e0 ^ 2 := by
          dsimp only [e0]; rw [← exp_add, ← exp_nat_mul]; congr 1; push_cast; ring
        apply mul_left_cancel₀ (pow_ne_zero 2 (exp_ne_zero _ : e0 ≠ 0))
        have hl : exp (-↑pi * I * τ / 4 - ↑pi * I * (x : ℂ)) * zA1 (x : ℂ) τ *
            (exp (-↑pi * I * τ / 4 + ↑pi * I * (x : ℂ)) * zA1 (x : ℂ) τ) *
            zA0 0 τ ^ 2 = e0 ^ 2 * (zA1 (x : ℂ) τ ^ 2 * zA0 0 τ ^ 2) := by
          rw [← hep]; ring
        rw [hl] at h; linear_combination h
      refine ⟨?_, ?_⟩
      · apply ofReal_injective; push_cast
        rw [(hreal x).1, (hreal x).2.1]; dsimp only [Sc, Cc]
        field_simp [hs0c, ht_ne]
        apply mul_left_cancel₀ (pow_ne_zero 2 ht0c)
        linear_combination zA0 0 τ ^ 2 * hp10
      · apply ofReal_injective; push_cast
        rw [(hreal x).2.2, (hreal x).1]; dsimp only [Dc, Sc, k]
        push_cast; rw [hcs0, hcu0]
        field_simp [hu0c, hs0c, ht_ne]
        apply mul_left_cancel₀ (pow_ne_zero 2 ht0c)
        linear_combination zA0 0 τ ^ 2 * hp00
    have hD_pos : ∀ x : ℝ, 0 < D x := fun x => by
      have hr := zC5 hu x
      have hde : D x = t0 / u0 * ((zA2 (x : ℂ) τ).re / (zA0 (x : ℂ) τ).re) := by
        have h := (hreal x).2.2; dsimp only [Dc] at h
        have e1 : zA2 (x : ℂ) τ = ↑(zA2 (x : ℂ) τ).re :=
          Complex.ext rfl (by rw [ofReal_im]; exact hr.1)
        have e2 : zA0 (x : ℂ) τ = ↑(zA0 (x : ℂ) τ).re :=
          Complex.ext rfl (by rw [ofReal_im]; exact hr.2.1)
        rw [← hct0, ← hcu0, e1, e2] at h
        exact ofReal_injective (by push_cast at h ⊢; exact h)
      rw [hde]; exact mul_pos (div_pos ht0 hu0) (div_pos hr.2.2.2.2.1 hr.2.2.2.2.2.1)
    have hC_pos : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → 0 < C x := fun x hx0 hx1 => by
      have hr := zC5 hu x
      have hce : C x = t0 / s0 * ((zA1 (x : ℂ) τ).re / (zA0 (x : ℂ) τ).re) := by
        have h := (hreal x).2.1; dsimp only [Cc] at h
        have e1 : zA1 (x : ℂ) τ = ↑(zA1 (x : ℂ) τ).re :=
          Complex.ext rfl (by rw [ofReal_im]; exact hr.2.2.1)
        have e2 : zA0 (x : ℂ) τ = ↑(zA0 (x : ℂ) τ).re :=
          Complex.ext rfl (by rw [ofReal_im]; exact hr.2.1)
        rw [← hct0, ← hcs0, e1, e2] at h
        exact ofReal_injective (by push_cast at h ⊢; exact h)
      rw [hce]; exact mul_pos (div_pos ht0 hs0) (div_pos (hr.2.2.2.2.2.2.1 hx0 hx1) hr.2.2.2.2.2.1)
    have hS_deriv : ∀ x : ℝ, HasDerivAt S (pi * u0 ^ 2 * C x * D x) x := by
      intro x
      have ht_ne : zA0 (x : ℂ) τ ≠ 0 := (zA6 x hτ).2.1
      have hu0c : zA2 0 τ ≠ 0 := by rw [← hcu0]; exact ofReal_ne_zero.mpr hu0.ne'
      have hs0c : zA1 0 τ ≠ 0 := by rw [← hcs0]; exact ofReal_ne_zero.mpr hs0.ne'
      have hd11 : DifferentiableAt ℂ (fun z : ℂ => zA3 z τ) (x : ℂ) := by
        refine ((((differentiableAt_id.const_mul (↑pi * I)).const_add
          (↑pi * I * τ / 4)).cexp).const_mul (-I)).mul ?_
        change DifferentiableAt ℂ ((fun w => jacobiTheta₂ w τ) ∘ fun z => z + 1 / 2 + τ / 2) ↑x
        exact DifferentiableAt.comp (x : ℂ) (differentiableAt_jacobiTheta₂_fst _ hτ)
          ((differentiableAt_id.add_const (1 / 2)).add_const (τ / 2))
      have hd01 : DifferentiableAt ℂ (fun z : ℂ => zA0 z τ) (x : ℂ) := by
        change DifferentiableAt ℂ ((fun w => jacobiTheta₂ w τ) ∘ fun z => z + 1 / 2) ↑x
        exact DifferentiableAt.comp (x : ℂ) (differentiableAt_jacobiTheta₂_fst _ hτ)
          (differentiableAt_id.add_const (1 / 2))
      have hwronsk : deriv (fun z => zA3 z τ) (x : ℂ) * zA0 (x : ℂ) τ -
          zA3 (x : ℂ) τ * deriv (fun z => zA0 z τ) (x : ℂ) =
          ↑pi * zA0 0 τ ^ 2 * zA2 (x : ℂ) τ * zA1 (x : ℂ) τ := by
        have hL : HasDerivAt (fun w : ℂ =>
            (zA3 ((x : ℂ) + w) τ * zA0 ((x : ℂ) - w) τ -
              zA3 ((x : ℂ) - w) τ * zA0 ((x : ℂ) + w) τ) *
              (zA2 0 τ * zA1 0 τ))
            (2 * (deriv (fun z => zA3 z τ) (x : ℂ) * zA0 (x : ℂ) τ -
              zA3 (x : ℂ) τ * deriv (fun z => zA0 z τ) (x : ℂ)) *
              (zA2 0 τ * zA1 0 τ)) 0 := by
          have hadd : HasDerivAt (fun w : ℂ => (x : ℂ) + w) 1 0 :=
            (hasDerivAt_id (0 : ℂ)).const_add (x : ℂ)
          have hsub : HasDerivAt (fun w : ℂ => (x : ℂ) - w) (-1) 0 :=
            (hasDerivAt_id (0 : ℂ)).const_sub (x : ℂ)
          have hsh_p : ∀ (f : ℂ → ℂ) (d : ℂ), HasDerivAt f d (x : ℂ) →
              HasDerivAt (fun w : ℂ => f ((x : ℂ) + w)) d 0 := fun f d hf => by
            have h1 : HasDerivAt f d ((x : ℂ) + 0) := by rwa [add_zero]
            have h2 := HasDerivAt.comp (0 : ℂ) h1 hadd
            rw [mul_one] at h2; exact h2
          have hsh_m : ∀ (f : ℂ → ℂ) (d : ℂ), HasDerivAt f d (x : ℂ) →
              HasDerivAt (fun w : ℂ => f ((x : ℂ) - w)) (-d) 0 := fun f d hf => by
            have h1 : HasDerivAt f d ((x : ℂ) - 0) := by rwa [sub_zero]
            have h2 := HasDerivAt.comp (0 : ℂ) h1 hsub
            rw [mul_neg_one] at h2; exact h2
          have hp11 := hsh_p _ _ hd11.hasDerivAt
          have hm11 := hsh_m _ _ hd11.hasDerivAt
          have hp01 := hsh_p _ _ hd01.hasDerivAt
          have hm01 := hsh_m _ _ hd01.hasDerivAt
          have h := ((hp11.mul hm01).sub (hm11.mul hp01)).mul_const (zA2 0 τ * zA1 0 τ)
          simp only [add_zero, sub_zero] at h
          exact h.congr_deriv (by ring)
        have hR : HasDerivAt (fun w : ℂ =>
            2 * zA2 (x : ℂ) τ * zA1 (x : ℂ) τ * zA3 w τ * zA0 w τ)
            (2 * zA2 (x : ℂ) τ * zA1 (x : ℂ) τ *
              (↑pi * zA2 0 τ * zA0 0 τ * zA1 0 τ) * zA0 0 τ) 0 := by
          have hd0 := zCk hτ
          have hd01_0 : DifferentiableAt ℂ (fun w : ℂ => zA0 w τ) 0 := by
            change DifferentiableAt ℂ ((fun z => jacobiTheta₂ z τ) ∘ fun u => u + 1 / 2) 0
            exact DifferentiableAt.comp 0 (differentiableAt_jacobiTheta₂_fst _ hτ)
              (differentiableAt_id.add_const (1 / 2))
          have h11_0 : zA3 0 τ = 0 := by
            have := zAr 0 τ hτ; dsimp only at this
            simp only [mul_zero, Complex.sin_zero, zero_mul] at this; exact this
          have h := (hd0.const_mul (2 * zA2 (x : ℂ) τ * zA1 (x : ℂ) τ)).mul
            hd01_0.hasDerivAt
          rw [h11_0, mul_zero, zero_mul, add_zero] at h; exact h
        have hfun : (fun w : ℂ =>
            (zA3 ((x : ℂ) + w) τ * zA0 ((x : ℂ) - w) τ -
              zA3 ((x : ℂ) - w) τ * zA0 ((x : ℂ) + w) τ) *
              (zA2 0 τ * zA1 0 τ)) =
            fun w : ℂ => 2 * zA2 (x : ℂ) τ * zA1 (x : ℂ) τ * zA3 w τ *
              zA0 w τ :=
          funext fun w => (zBh (x : ℂ) w τ hτ).1
        rw [hfun] at hL
        have heq := hL.unique hR
        apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hu0c hs0c))
        linear_combination heq
      have hSc : HasDerivAt Sc ((((pi * u0 ^ 2 * C x * D x) : ℝ) : ℂ)) (x : ℂ) := by
        refine ((hd11.hasDerivAt.div hd01.hasDerivAt ht_ne).const_mul
          (zA2 0 τ / zA1 0 τ)).congr_deriv ?_
        push_cast; rw [hcu0, (hreal x).2.1, (hreal x).2.2, hwronsk]
        dsimp only [Cc, Dc]; field_simp [hu0c, hs0c, ht_ne]
      have hcomp : HasDerivAt (fun t : ℝ => Sc (t : ℂ))
          ((((pi * u0 ^ 2 * C x * D x) : ℝ) : ℂ)) x := by
        have hh := HasDerivAt.comp x hSc (Complex.ofRealCLM.hasDerivAt (x := x))
        rw [Complex.ofRealCLM_apply, ofReal_one, mul_one] at hh; exact hh
      have hre : HasDerivAt (fun t : ℝ => (Sc (t : ℂ)).re) _ x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp
      simpa only [Complex.reCLM_apply, ofReal_re] using hre
    set K0 := pi / 2 * u0 ^ 2
    have hK0_pos : 0 < K0 := by positivity
    set Φ : ℝ → ℝ := fun x => Real.arcsin (S x)
    have hS0 : S 0 = 0 := by
      have h11_0 : zA3 0 τ = 0 := by
        have := zAr 0 τ hτ; dsimp only at this
        simp only [mul_zero, Complex.sin_zero, zero_mul] at this; exact this
      dsimp only [S, Sc]; simp only [ofReal_zero, h11_0, zero_div, mul_zero, zero_re]
    have hS_half : S (1 / 2) = 1 := by
      apply ofReal_injective; rw [(hreal (1 / 2)).1]
      dsimp only [Sc]; push_cast
      have hs0' := zA4 0 τ
      rw [show (1 / 2 : ℂ) = 0 + 1 / 2 by ring, hs0'.2.2.1, hs0'.1]
      have hu0c : zA2 0 τ ≠ 0 := by rw [← hcu0]; exact ofReal_ne_zero.mpr hu0.ne'
      have hs0c : zA1 0 τ ≠ 0 := by rw [← hcs0]; exact ofReal_ne_zero.mpr hs0.ne'
      field_simp [hu0c, hs0c]
    have hF_Phi : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → ellipticF (Φ x) k = 2 * K0 * x := by
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
          HasDerivAt (fun t : ℝ => ellipticF (Φ t) k - 2 * K0 * t) 0 x := by
        intro x hx
        have hCx : 0 < C x := hC_pos x hx.1.le hx.2
        have hSx_sq : 1 - S x ^ 2 = C x ^ 2 := by linarith [(hpyth x).1]
        have hSx_ne : S x ≠ -1 ∧ S x ≠ 1 := by
          constructor <;> intro hs <;> (rw [hs] at hSx_sq; nlinarith)
        have hPhi_d : HasDerivAt Φ (2 * K0 * D x) x := by
          have hSx_in : -1 < S x ∧ S x < 1 := by
            constructor <;> nlinarith [hSx_sq, sq_pos_of_pos hCx]
          have hda_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - S x ^ 2)) (S x) := by
            have hca : Real.cos (Real.arcsin (S x)) = Real.sqrt (1 - S x ^ 2) :=
              Real.cos_arcsin (S x)
            have hcp : 0 < Real.cos (Real.arcsin (S x)) := by
              rw [hca]; exact Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hCx, hSx_sq])
            have hsd := (Real.hasStrictDerivAt_sin (Real.arcsin (S x))).of_local_left_inverse
              Real.continuous_arcsin.continuousAt hcp.ne'
              (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hSx_in) fun z hz =>
                Real.sin_arcsin hz.1.le hz.2.le)
            rw [hca, inv_eq_one_div] at hsd; exact hsd.hasDerivAt
          have ha := HasDerivAt.comp x hda_asin (hS_deriv x)
          rw [hSx_sq, Real.sqrt_sq hCx.le] at ha
          refine ha.congr_deriv ?_
          dsimp only [K0]; field_simp [hCx.ne']
        have hsin_Phi : Real.sin (Φ x) = S x := by
          refine Real.sin_arcsin ?_ ?_ <;> nlinarith [(hpyth x).1, sq_nonneg (C x)]
        have hsqrt_D : Real.sqrt (1 - k ^ 2 * Real.sin (Φ x) ^ 2) = D x := by
          rw [hsin_Phi, show 1 - k ^ 2 * S x ^ 2 = D x ^ 2 by linarith [(hpyth x).2],
            Real.sqrt_sq (hD_pos x).le]
        have hFd := (zAn hk (Φ x)).comp x hPhi_d
        rw [hsqrt_D] at hFd
        have hDx := (hD_pos x).ne'
        have h1 : 1 / D x * (2 * K0 * D x) = 2 * K0 := by field_simp [hDx]
        rw [h1] at hFd
        have hhh : HasDerivAt (fun t : ℝ => ellipticF (Φ t) k - 2 * K0 * t) _ x :=
          hFd.sub ((hasDerivAt_id x).const_mul (2 * K0))
        simpa only [mul_one, sub_self] using hhh
      have hSc_cont : Continuous S :=
        continuous_iff_continuousAt.mpr fun x => (hS_deriv x).continuousAt
      have hFc : Continuous (fun t : ℝ => ellipticF (Φ t) k - 2 * K0 * t) :=
        ((continuous_iff_continuousAt.mpr fun φ =>
          (zAn hk φ).continuousAt).comp
            (Real.continuous_arcsin.comp hSc_cont)).sub
          (continuous_const.mul continuous_id)
      intro x hx0 hx1
      have hF0 : ellipticF (Φ 0) k - 2 * K0 * 0 = 0 := by
        simp only [Φ, hS0, Real.arcsin_zero, (zAc hk).1, mul_zero, sub_zero]
      have hx : ellipticF (Φ x) k - 2 * K0 * x = 0 := by
        rcases eq_or_lt_of_le hx0 with rfl | hxp
        · exact hF0
        · obtain ⟨c, _, hcd⟩ := exists_hasDerivAt_eq_slope
            (fun t => ellipticF (Φ t) k - 2 * K0 * t) (fun _ => (0 : ℝ)) hxp hFc.continuousOn
            fun t ht => hderiv t ⟨ht.1, lt_of_lt_of_le ht.2 hx1⟩
          have h0c : (ellipticF (Φ x) k - 2 * K0 * x - (ellipticF (Φ 0) k - 2 * K0 * 0)) /
              (x - 0) = 0 := hcd.symm
          rw [hF0, sub_zero, sub_zero, div_eq_zero_iff] at h0c
          exact h0c.resolve_right hxp.ne'
      linarith
    have hK_eq : ellipticK k = K0 := by
      have h := hF_Phi (1 / 2) (by norm_num) le_rfl
      simp only [Φ, hS_half, Real.arcsin_one, (zAc hk).2.1] at h
      linarith
    have hrep_Icc : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        jacobiSn (r * ellipticK k) k = S (r / 2) ∧
          jacobiCn (r * ellipticK k) k = C (r / 2) := by
      intro r hr0 hr1
      have hf := hF_Phi (r / 2) (by linarith) (by linarith)
      rw [show 2 * K0 * (r / 2) = r * ellipticK k by rw [hK_eq]; ring] at hf
      have ham : jacobiAm (r * ellipticK k) k = Φ (r / 2) := by
        rw [← hf, (zAc hk).2.2.2.2.2.2]
      have hsn : jacobiSn (r * ellipticK k) k = S (r / 2) := by
        rw [jacobiSn, ← jacobiAm, ham]
        exact Real.sin_arcsin (by nlinarith [(hpyth (r / 2)).1, sq_nonneg (C (r / 2))])
          (by nlinarith [(hpyth (r / 2)).1, sq_nonneg (C (r / 2))])
      have hcn : jacobiCn (r * ellipticK k) k = C (r / 2) := by
        rw [jacobiCn, ← jacobiAm, ham, Real.cos_arcsin]
        have hCnn : 0 ≤ C (r / 2) := by
          by_cases hr1' : r < 1
          · exact (hC_pos (r / 2) (by linarith) (by linarith)).le
          · have : r = 1 := by linarith
            subst this; norm_num
            have h := (hpyth (1 / 2)).1; rw [hS_half] at h
            have : C (1 / 2) = 0 := by nlinarith
            linarith
        rw [show 1 - S (r / 2) ^ 2 = C (r / 2) ^ 2 by linarith [(hpyth (r / 2)).1],
          Real.sqrt_sq hCnn]
      exact ⟨hsn, hcn⟩
    have hrep_neg1 : ∀ r : ℝ, -1 ≤ r → r ≤ 1 →
        jacobiSn (r * ellipticK k) k = S (r / 2) ∧
          jacobiCn (r * ellipticK k) k = C (r / 2) := by
      intro r hr0 hr1
      by_cases hnn : 0 ≤ r
      · exact hrep_Icc r hnn hr1
      · obtain ⟨hs, hc⟩ := hrep_Icc (-r) (by linarith) (by linarith)
        have hp := zAc hk
        have ham_neg : jacobiAm (r * ellipticK k) k = -jacobiAm ((-r) * ellipticK k) k := by
          apply (zAb hk).injective
          dsimp only; rw [hp.2.2.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2.1]; ring
        have hS_neg : S (r / 2) = -S ((-r) / 2) := by
          apply ofReal_injective; push_cast
          rw [(hreal (r / 2)).1, (hreal ((-r) / 2)).1]; dsimp only [Sc]
          have hsh := zA4 (((-r) / 2 : ℝ) : ℂ) τ
          rw [show ((r / 2 : ℝ) : ℂ) = -(((-r) / 2 : ℝ) : ℂ) by push_cast; ring,
            hsh.2.2.2.2.2.2.1, hsh.2.2.2.2.2.1]; ring
        have hC_neg : C (r / 2) = C ((-r) / 2) := by
          apply ofReal_injective
          rw [(hreal (r / 2)).2.1, (hreal ((-r) / 2)).2.1]; dsimp only [Cc]
          have hsh := zA4 (((-r) / 2 : ℝ) : ℂ) τ
          rw [show ((r / 2 : ℝ) : ℂ) = -(((-r) / 2 : ℝ) : ℂ) by push_cast; ring,
            hsh.2.2.2.2.2.2.2, hsh.2.2.2.2.2.1]
        refine ⟨?_, ?_⟩
        · change Real.sin (jacobiAm (r * ellipticK k) k) = S (r / 2)
          rw [ham_neg, Real.sin_neg, hS_neg]
          change -jacobiSn (-r * ellipticK k) k = -S (-r / 2); linarith
        · change Real.cos (jacobiAm (r * ellipticK k) k) = C (r / 2)
          rw [ham_neg, Real.cos_neg, hC_neg]; exact hc
    have hshift2 : ∀ r : ℝ,
        jacobiSn ((r + 2) * ellipticK k) k = -jacobiSn (r * ellipticK k) k ∧
          jacobiCn ((r + 2) * ellipticK k) k = -jacobiCn (r * ellipticK k) k ∧
          S ((r + 2) / 2) = -S (r / 2) ∧ C ((r + 2) / 2) = -C (r / 2) := by
      intro r
      have hp := zAc hk
      have ham2 : jacobiAm ((r + 2) * ellipticK k) k = jacobiAm (r * ellipticK k) k + pi := by
        apply (zAb hk).injective
        dsimp only; rw [hp.2.2.2.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1]; ring
      have hsh1 : ∀ z : ℂ, zA3 (z + 1) τ = -zA3 z τ ∧
          zA1 (z + 1) τ = -zA1 z τ ∧ zA0 (z + 1) τ = zA0 z τ := fun z => by
        have ha := zA4 (z + 1 / 2) τ
        have hb := zA4 z τ
        rw [show z + 1 / 2 + 1 / 2 = z + 1 by ring] at ha
        exact ⟨by rw [ha.2.2.1, hb.2.2.2.1], by rw [ha.2.2.2.1, hb.2.2.1],
          by rw [ha.1, hb.2.1]⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [jacobiSn, ← jacobiAm, ham2, Real.sin_add_pi]; rfl
      · rw [jacobiCn, ← jacobiAm, ham2, Real.cos_add_pi]; rfl
      · apply ofReal_injective; push_cast
        rw [(hreal ((r + 2) / 2)).1, (hreal (r / 2)).1]; dsimp only [Sc]
        rw [show (((r + 2) / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) + 1 by push_cast; ring,
          (hsh1 _).1, (hsh1 _).2.2]; ring
      · apply ofReal_injective; push_cast
        rw [(hreal ((r + 2) / 2)).2.1, (hreal (r / 2)).2.1]; dsimp only [Cc]
        rw [show (((r + 2) / 2 : ℝ) : ℂ) = ((r / 2 : ℝ) : ℂ) + 1 by push_cast; ring,
          (hsh1 _).2.1, (hsh1 _).2.2]; ring
    have hshift2_int : ∀ (m : ℤ) (r : ℝ),
        (jacobiSn (r * ellipticK k) k = S (r / 2) ∧ jacobiCn (r * ellipticK k) k = C (r / 2)) →
          jacobiSn ((r + 2 * (m : ℝ)) * ellipticK k) k = S ((r + 2 * (m : ℝ)) / 2) ∧
            jacobiCn ((r + 2 * (m : ℝ)) * ellipticK k) k = C ((r + 2 * (m : ℝ)) / 2) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro r hr; simpa only [Int.cast_zero, mul_zero, add_zero] using hr
      | succ n ih =>
        intro r hr
        obtain ⟨h1, h2⟩ := ih r hr
        have hs := hshift2 (r + 2 * ((n : ℤ) : ℝ))
        rw [show r + 2 * (((n : ℤ) + 1 : ℤ) : ℝ) = (r + 2 * ((n : ℤ) : ℝ)) + 2 by push_cast; ring]
        exact ⟨by rw [hs.1, hs.2.2.1, h1], by rw [hs.2.1, hs.2.2.2, h2]⟩
      | pred n ih =>
        intro r hr
        obtain ⟨h1, h2⟩ := ih r hr
        have hs := hshift2 (r + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
        rw [show r + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = r + 2 * ((-(n : ℤ) : ℤ) : ℝ) by
          push_cast; ring] at hs
        have e1 := hs.1; have e2 := hs.2.2.1; rw [h1, e2] at e1
        have f1 := hs.2.1; have f2 := hs.2.2.2; rw [h2, f2] at f1
        exact ⟨by linarith, by linarith⟩
    refine ⟨hk, hkp, hK_eq, fun r => ?_⟩
    set m : ℤ := ⌊(r + 1) / 2⌋
    set r0 : ℝ := r - 2 * (m : ℝ)
    have hr0_lo : -1 ≤ r0 := by
      have := Int.floor_le ((r + 1) / 2); dsimp only [r0, m]; linarith
    have hr0_hi : r0 ≤ 1 := by
      have := Int.lt_floor_add_one ((r + 1) / 2); dsimp only [r0, m]; linarith
    obtain ⟨hsn, hcn⟩ := hshift2_int m r0 (hrep_neg1 r0 hr0_lo hr0_hi)
    rw [show r0 + 2 * (m : ℝ) = r by dsimp only [r0]; ring] at hsn hcn
    have hdn : jacobiDn (r * ellipticK k) k = D (r / 2) := by
      rw [jacobiDn, hsn, show 1 - k ^ 2 * S (r / 2) ^ 2 = D (r / 2) ^ 2 by
        linarith [(hpyth (r / 2)).2], Real.sqrt_sq (hD_pos (r / 2)).le]
    have hrc : ((r / 2 : ℝ) : ℂ) = (r : ℂ) / 2 := by push_cast; ring
    exact ⟨by rw [hsn, (hreal (r / 2)).1]; dsimp only [Sc]; rw [hrc],
      by rw [hcn, (hreal (r / 2)).2.1]; dsimp only [Cc]; rw [hrc],
      by rw [hdn, (hreal (r / 2)).2.2]; dsimp only [Dc]; rw [hrc]⟩
  obtain ⟨hk, hkp, hK, hrep⟩ := hK_formula y hy
  have hyi : 0 < 1 / y := one_div_pos.mpr hy
  obtain ⟨_, _, hKi, _⟩ := hK_formula (1 / y) hyi
  set τ : ℂ := I * (y : ℂ)
  set τi : ℂ := I * ((1 / y : ℝ) : ℂ)
  have hinv_tau : -1 / τ = τi := by
    dsimp only [τ, τi]; have hyn : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    push_cast; field_simp [hyn, I_ne_zero]
    rw [show -1 = I * I by rw [I_mul_I]]; ring
  have hsqrt_y : (-I * τ) ^ ((1 : ℂ) / 2) = ((Real.sqrt y : ℝ) : ℂ) := by
    have h1 : -I * τ = (y : ℂ) := by
      dsimp only [τ]; rw [show -I * (I * (y : ℂ)) = -(I * I) * (y : ℂ) by ring, I_mul_I]; ring
    rw [h1, Real.sqrt_eq_rpow, ofReal_cpow hy.le]; push_cast; rfl
  have hsy_ne : ((Real.sqrt y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne'
  have hS00 : thetaNull00 (Real.exp (-pi * (1 / y))) =
      Real.sqrt y * thetaNull00 (Real.exp (-pi * y)) := by
    apply ofReal_injective; push_cast
    rw [zAd hyi, zAd hy]
    have hfe := jacobiTheta₂_functional_equation 0 τ
    simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, zero_div, exp_zero, mul_one,
      hinv_tau, hsqrt_y] at hfe
    rw [zA2, zA2, hfe]; dsimp only [τi]; field_simp [hsy_ne]
  have hS10 : thetaNull10 (Real.exp (-pi * (1 / y))) =
      Real.sqrt y * thetaNull01 (Real.exp (-pi * y)) := by
    apply ofReal_injective; push_cast
    rw [zAs hyi, zAk hy]
    have hfe := jacobiTheta₂_functional_equation (1 / 2) τ
    have htn : τ ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hy.ne')
    rw [show (1 / 2 : ℂ) / τ = -(τi / 2) by rw [← hinv_tau]; field_simp [htn],
      jacobiTheta₂_neg_left,
      show exp (-↑pi * I * (1 / 2 : ℂ) ^ 2 / τ) = exp (↑pi * I * τi / 4) by
        rw [← hinv_tau]; congr 1; ring,
      hinv_tau, hsqrt_y] at hfe
    rw [zA0, zero_add, hfe, zA1, mul_zero, add_zero, zero_add]
    dsimp only [τi]; field_simp [hsy_ne]
  have hki_eq : thetaNull10 (Real.exp (-pi * (1 / y))) ^ 2 /
      thetaNull00 (Real.exp (-pi * (1 / y))) ^ 2 =
      Real.sqrt (1 - (thetaNull10 (Real.exp (-pi * y)) ^ 2 /
        thetaNull00 (Real.exp (-pi * y)) ^ 2) ^ 2) := by
    rw [hS10, hS00, hkp]
    have hsy : Real.sqrt y ^ 2 ≠ 0 := (sq_pos_of_pos (Real.sqrt_pos.mpr hy)).ne'
    have hu0 : thetaNull00 (Real.exp (-pi * y)) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (zAt ⟨Real.exp_pos _,
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)⟩)).ne'
    field_simp [hsy, hu0]
  have hnome : ellipticNome (thetaNull10 (Real.exp (-pi * y)) ^ 2 /
      thetaNull00 (Real.exp (-pi * y)) ^ 2) = Real.exp (-pi * y) := by
    rw [ellipticNome, ← hki_eq, hKi, hK, hS00, mul_pow, Real.sq_sqrt hy.le]
    congr 1
    have hu0 : thetaNull00 (Real.exp (-pi * y)) ≠ 0 :=
      (zAt ⟨Real.exp_pos _,
        Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hy)⟩).ne'
    have hpi : pi ≠ 0 := Real.pi_ne_zero
    simp only [neg_mul] at hu0 ⊢; field_simp [hu0, hpi]
  exact ⟨hk, hkp, hK, hnome, hrep⟩

private lemma zBs {y : ℝ} (hy : 0 < y) :
    ∃ k ∈ Ioo (0 : ℝ) 1, ellipticNome k = Real.exp (-pi * y) := by
  have h := zBm hy
  exact ⟨_, h.1, h.2.2.2.1⟩

private lemma zBp {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∃ y : ℝ, 0 < y ∧ ellipticNome k = Real.exp (-pi * y) :=
  zBy (zA9 hk)

private lemma zAm {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    k = thetaNull10 (ellipticNome k) ^ 2 / thetaNull00 (ellipticNome k) ^ 2 ∧
      Real.sqrt (1 - k ^ 2) =
        thetaNull01 (ellipticNome k) ^ 2 / thetaNull00 (ellipticNome k) ^ 2 ∧
      ellipticK k = pi / 2 * thetaNull00 (ellipticNome k) ^ 2 := by
  obtain ⟨y, hy, hq⟩ := zBp hk
  obtain ⟨hky, hkp, hK, hnome, _⟩ := zBm hy
  have hkeq : k = thetaNull10 (Real.exp (-pi * y)) ^ 2 /
      thetaNull00 (Real.exp (-pi * y)) ^ 2 :=
    zBz.injOn hk hky (hq.trans hnome.symm)
  rw [hq]
  exact ⟨hkeq, by rw [← hkeq] at hkp; exact hkp, by rw [← hkeq] at hK; exact hK⟩

private lemma zAa {k y : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hy : 0 < y)
    (hq : ellipticNome k = Real.exp (-pi * y)) (r : ℝ) :
    let τ : ℂ := Complex.I * (y : ℂ)
    ((jacobiSn (r * ellipticK k) k : ℝ) : ℂ) =
        (zA2 0 τ / zA1 0 τ) * (zA3 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) ∧
      ((jacobiCn (r * ellipticK k) k : ℝ) : ℂ) =
        (zA0 0 τ / zA1 0 τ) * (zA1 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) ∧
      ((jacobiDn (r * ellipticK k) k : ℝ) : ℂ) =
        (zA0 0 τ / zA2 0 τ) * (zA2 ((r : ℂ) / 2) τ / zA0 ((r : ℂ) / 2) τ) := by
  obtain ⟨hky, _, _, hnome, hrep⟩ := zBm hy
  have hkeq : k = thetaNull10 (Real.exp (-pi * y)) ^ 2 /
      thetaNull00 (Real.exp (-pi * y)) ^ 2 :=
    zBz.injOn hk hky (hq.trans hnome.symm)
  rw [hkeq]; exact hrep r

private lemma zA5 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    jacobiSn u k ^ 2 + jacobiCn u k ^ 2 = 1 ∧
      jacobiDn u k ^ 2 + k ^ 2 * jacobiSn u k ^ 2 = 1 ∧
      0 < jacobiDn u k ∧
      |jacobiSn u k| ≤ 1 ∧ |jacobiCn u k| ≤ 1 ∧
      jacobiSc u k = jacobiSn u k / jacobiCn u k := by
  have hs : jacobiSn u k = Real.sin (jacobiAm u k) := rfl
  have hc : jacobiCn u k = Real.cos (jacobiAm u k) := rfl
  have h1 : jacobiSn u k ^ 2 + jacobiCn u k ^ 2 = 1 := Real.sin_sq_add_cos_sq (jacobiAm u k)
  have hdp := (zAg hk (jacobiAm u k)).2
  have h2 : jacobiDn u k ^ 2 + k ^ 2 * jacobiSn u k ^ 2 = 1 := by
    rw [jacobiDn, hs, Real.sq_sqrt hdp.1.le]; ring
  exact ⟨h1, h2, by rw [jacobiDn, hs]; exact hdp.2,
    by rw [hs]; exact Real.abs_sin_le_one _, by rw [hc]; exact Real.abs_cos_le_one _, rfl⟩

private lemma zAe {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (u : ℝ) :
    let K := ellipticK k
    let kp := Real.sqrt (1 - k ^ 2)
    jacobiSn 0 k = 0 ∧ jacobiCn 0 k = 1 ∧ jacobiDn 0 k = 1 ∧
      jacobiSn K k = 1 ∧ jacobiCn K k = 0 ∧ jacobiDn K k = kp ∧
      jacobiSn (-u) k = -jacobiSn u k ∧ jacobiCn (-u) k = jacobiCn u k ∧
      jacobiDn (-u) k = jacobiDn u k ∧
      jacobiSn (u + 2 * K) k = -jacobiSn u k ∧ jacobiCn (u + 2 * K) k = -jacobiCn u k ∧
      jacobiDn (u + 2 * K) k = jacobiDn u k ∧
      jacobiSn (K - u) k = jacobiCn u k / jacobiDn u k ∧
      jacobiCn (K - u) k = kp * jacobiSn u k / jacobiDn u k ∧
      jacobiDn (K - u) k = kp / jacobiDn u k := by
  dsimp only
  set K := ellipticK k
  set kp := Real.sqrt (1 - k ^ 2)
  obtain ⟨h0, hK, hodd, hper, _, hf_am, ham_inv⟩ := zAc hk
  have ham0 : jacobiAm 0 k = 0 := by have h := ham_inv 0; rwa [h0] at h
  have hamK : jacobiAm K k = pi / 2 := by dsimp only [K]; rw [← hK, ham_inv]
  have hamn : jacobiAm (-u) k = -jacobiAm u k :=
    (zAb hk).injective (by rw [hf_am, hodd, hf_am])
  have ham2 : jacobiAm (u + 2 * K) k = jacobiAm u k + pi :=
    (zAb hk).injective (by rw [hf_am, hper, hf_am])
  have hs0 : jacobiSn 0 k = 0 := by rw [jacobiSn, ← jacobiAm, ham0, Real.sin_zero]
  have hc0 : jacobiCn 0 k = 1 := by rw [jacobiCn, ← jacobiAm, ham0, Real.cos_zero]
  have hd0 : jacobiDn 0 k = 1 := by rw [jacobiDn, hs0]; norm_num
  have hsK : jacobiSn K k = 1 := by rw [jacobiSn, ← jacobiAm, hamK, Real.sin_pi_div_two]
  have hcK : jacobiCn K k = 0 := by rw [jacobiCn, ← jacobiAm, hamK, Real.cos_pi_div_two]
  have hdK : jacobiDn K k = kp := by rw [jacobiDn, hsK, one_pow, mul_one]
  have hsn : jacobiSn (-u) k = -jacobiSn u k := by
    rw [jacobiSn, ← jacobiAm, hamn, Real.sin_neg]; rfl
  have hcn : jacobiCn (-u) k = jacobiCn u k := by rw [jacobiCn, ← jacobiAm, hamn, Real.cos_neg]; rfl
  have hdn : jacobiDn (-u) k = jacobiDn u k := by rw [jacobiDn, hsn, neg_sq]; rfl
  have hs2 : jacobiSn (u + 2 * K) k = -jacobiSn u k := by
    rw [jacobiSn, ← jacobiAm, ham2, Real.sin_add_pi]; rfl
  have hc2 : jacobiCn (u + 2 * K) k = -jacobiCn u k := by
    rw [jacobiCn, ← jacobiAm, ham2, Real.cos_add_pi]; rfl
  have hd2 : jacobiDn (u + 2 * K) k = jacobiDn u k := by rw [jacobiDn, hs2, neg_sq]; rfl
  obtain ⟨y, hy, hq⟩ := zBp hk
  have hK_ne : K ≠ 0 := (zB0 hk).ne'
  set r := u / K
  have hu_eq : u = r * K := by dsimp only [r]; field_simp [hK_ne]
  have hKu_eq : K - u = (1 - r) * K := by rw [hu_eq]; ring
  obtain ⟨hrs, hrc, hrd⟩ := zAa hk hy hq r
  obtain ⟨h1s, h1c, h1d⟩ := zAa hk hy hq (1 - r)
  set τ : ℂ := I * (y : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  have hsh := zA4 (-((r : ℂ) / 2)) τ
  have hshn := zA4 ((r : ℂ) / 2) τ
  have hz : (((1 - r : ℝ) : ℂ) / 2) = -((r : ℂ) / 2) + 1 / 2 := by push_cast; ring
  have hu0c : zA2 0 τ ≠ 0 := by simpa only [ofReal_zero] using (zA6 0 hτ).1
  have ht0c : zA0 0 τ ≠ 0 := by
    simpa only [ofReal_zero] using (zA6 0 hτ).2.1
  have hs0c : zA1 0 τ ≠ 0 := (zA6 0 hτ).2.2.1
  have htz : zA0 ((r : ℂ) / 2) τ ≠ 0 := by
    simpa only [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring] using
      (zA6 (r / 2) hτ).2.1
  have huz : zA2 ((r : ℂ) / 2) τ ≠ 0 := by
    simpa only [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; ring] using
      (zA6 (r / 2) hτ).1
  have hkpc : (kp : ℂ) = zA0 0 τ ^ 2 / zA2 0 τ ^ 2 := by
    dsimp only [kp]; rw [(zAm hk).2.1, hq]; push_cast
    rw [zAk hy, zAd hy]
  have hcs : jacobiSn (K - u) k = jacobiCn u k / jacobiDn u k := by
    apply ofReal_injective; push_cast
    rw [hKu_eq, hu_eq, h1s, hrc, hrd, hz, hsh.2.2.1, hsh.1, hshn.2.2.2.2.2.2.2, hshn.2.2.2.2.1]
    field_simp [hu0c, ht0c, hs0c, htz, huz]
  have hcc : jacobiCn (K - u) k = kp * jacobiSn u k / jacobiDn u k := by
    apply ofReal_injective; push_cast
    rw [hKu_eq, hu_eq, h1c, hrs, hrd, hkpc, hz, hsh.2.2.2.1, hsh.1, hshn.2.2.2.2.2.2.1,
      hshn.2.2.2.2.1, neg_neg]
    field_simp [hu0c, ht0c, hs0c, htz, huz]
  have hcd : jacobiDn (K - u) k = kp / jacobiDn u k := by
    apply ofReal_injective; push_cast
    rw [hKu_eq, hu_eq, h1d, hrd, hkpc, hz, hsh.2.1, hsh.1, hshn.2.2.2.2.2.1, hshn.2.2.2.2.1]
    field_simp [hu0c, ht0c, htz, huz]
  exact ⟨hs0, hc0, hd0, hsK, hcK, hdK, hsn, hcn, hdn, hs2, hc2, hd2, hcs, hcc, hcd⟩

private lemma zBt {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    StrictMono (fun u : ℝ => jacobiAm u k) := by
  intro u₁ u₂ h
  have hf := (zAc hk).2.2.2.2.2.1
  by_contra hle
  have := (zAb hk).monotone (le_of_not_gt hle)
  rw [hf, hf] at this; linarith

private lemma zAh {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) {u : ℝ}
    (hu0 : 0 < u) (huK : u < ellipticK k) :
    0 < jacobiSn u k ∧ 0 < jacobiCn u k := by
  obtain ⟨h0, hK, _, _, _, _, ham_inv⟩ := zAc hk
  have hlo : 0 < jacobiAm u k := by
    have h0' : jacobiAm 0 k = 0 := by have h := ham_inv 0; rwa [h0] at h
    rw [← h0']; exact zBt hk hu0
  have hhi : jacobiAm u k < pi / 2 := by
    rw [show pi / 2 = jacobiAm (ellipticK k) k by rw [← hK, ham_inv]]
    exact zBt hk huK
  have hpi : 0 < pi := Real.pi_pos
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hlo (lt_trans hhi (by linarith)),
    Real.cos_pos_of_mem_Ioo ⟨lt_trans (by linarith) hlo, hhi⟩⟩

private lemma zAj {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (u v : ℝ) :
    let den := 1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2
    0 < den ∧
      jacobiSn (u + v) k =
        (jacobiSn u k * jacobiCn v k * jacobiDn v k +
          jacobiCn u k * jacobiDn u k * jacobiSn v k) / den ∧
      jacobiCn (u + v) k =
        (jacobiCn u k * jacobiCn v k -
          jacobiSn u k * jacobiDn u k * jacobiSn v k * jacobiDn v k) / den ∧
      jacobiDn (u + v) k =
        (jacobiDn u k * jacobiDn v k -
          k ^ 2 * jacobiSn u k * jacobiCn u k * jacobiSn v k * jacobiCn v k) / den := by
  dsimp only
  have hsu : jacobiSn u k ^ 2 ≤ 1 := by nlinarith [(zA5 hk u).1, sq_nonneg (jacobiCn u k)]
  have hsv : jacobiSn v k ^ 2 ≤ 1 := by nlinarith [(zA5 hk v).1, sq_nonneg (jacobiCn v k)]
  have hk2 : k ^ 2 < 1 := pow_lt_one₀ hk.1.le hk.2 (by omega)
  have hprod : jacobiSn u k ^ 2 * jacobiSn v k ^ 2 ≤ 1 :=
    mul_le_one₀ hsu (sq_nonneg _) hsv
  have hden : 0 < 1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 := by
    have : k ^ 2 * (jacobiSn u k ^ 2 * jacobiSn v k ^ 2) ≤ k ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg k)
    linarith
  obtain ⟨y, hy, hq⟩ := zBp hk
  set K := ellipticK k
  have hKn : K ≠ 0 := (zB0 hk).ne'
  set r₁ := u / K; set r₂ := v / K
  have hu : u = r₁ * K := by dsimp only [r₁]; field_simp [hKn]
  have hv : v = r₂ * K := by dsimp only [r₂]; field_simp [hKn]
  have huv : u + v = (r₁ + r₂) * K := by rw [hu, hv]; ring
  obtain ⟨hs1, hc1, hd1⟩ := zAa hk hy hq r₁
  obtain ⟨hs2, hc2, hd2⟩ := zAa hk hy hq r₂
  obtain ⟨hsp, hcp, hdp⟩ := zAa hk hy hq (r₁ + r₂)
  set τ : ℂ := I * (y : ℂ)
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, zero_add]; exact hy
  set z₁ : ℂ := (r₁ : ℂ) / 2; set z₂ : ℂ := (r₂ : ℂ) / 2
  have hzp : (((r₁ + r₂ : ℝ) : ℂ) / 2) = z₁ + z₂ := by dsimp only [z₁, z₂]; push_cast; ring
  obtain ⟨hr11, hr10, hr00, hr01⟩ := zC2 z₁ z₂ τ hτ
  have hu0 : zA2 0 τ ≠ 0 := by simpa only [ofReal_zero] using (zA6 0 hτ).1
  have ht0 : zA0 0 τ ≠ 0 := by simpa only [ofReal_zero] using (zA6 0 hτ).2.1
  have hs0 : zA1 0 τ ≠ 0 := (zA6 0 hτ).2.2.1
  have htz : ∀ a : ℝ, zA0 ((a : ℂ) / 2) τ ≠ 0 := fun a => by
    simpa only [show (a : ℂ) / 2 = ((a / 2 : ℝ) : ℂ) by push_cast; ring] using
      (zA6 (a / 2) hτ).2.1
  have ht1 := htz r₁; have ht2 := htz r₂
  have htp : zA0 (z₁ + z₂) τ ≠ 0 := by rw [← hzp]; exact htz (r₁ + r₂)
  have htm : zA0 (z₁ - z₂) τ ≠ 0 := by
    simpa only [show z₁ - z₂ = ((r₁ - r₂ : ℝ) : ℂ) / 2 by dsimp only [z₁, z₂]; push_cast; ring]
      using htz (r₁ - r₂)
  have hkc : (k : ℂ) = zA1 0 τ ^ 2 / zA2 0 τ ^ 2 := by
    rw [(zAm hk).1, hq]; push_cast
    rw [zAs hy, zAd hy]
  have hdenc : (((1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 : ℝ) : ℂ)) =
      zA0 (z₁ + z₂) τ * zA0 (z₁ - z₂) τ * zA0 0 τ ^ 2 /
        (zA0 z₁ τ ^ 2 * zA0 z₂ τ ^ 2) := by
    push_cast; rw [hu, hv, hs1, hs2, hkc, hr01]
    dsimp only [z₁, z₂] at ht1 ht2 ⊢
    field_simp [hu0, hs0, ht1, ht2]
  have hdenc_ne : (((1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    ofReal_ne_zero.mpr hden.ne'
  have hdenc_ne' : (1 : ℂ) - (k : ℂ) ^ 2 * (jacobiSn u k : ℂ) ^ 2 * (jacobiSn v k : ℂ) ^ 2 ≠ 0 := by
    simpa only [ofReal_sub, ofReal_one, ofReal_mul, ofReal_pow] using hdenc_ne
  refine ⟨hden, ?_, ?_, ?_⟩
  · apply ofReal_injective; push_cast
    rw [eq_div_iff hdenc_ne']
    rw [show (1 : ℂ) - (k : ℂ) ^ 2 * (jacobiSn u k : ℂ) ^ 2 * (jacobiSn v k : ℂ) ^ 2 =
        (((1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      hdenc, huv, hu, hv, hsp, hs1, hc1, hd1, hs2, hc2, hd2, hzp]
    dsimp only [z₁, z₂] at hr11 ht1 ht2 htp htm ⊢
    have hre : zA3 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ =
        (zA3 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ * zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ *
          (zA2 0 τ * zA1 0 τ)) /
          (zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ * (zA2 0 τ * zA1 0 τ)) := by
      field_simp [show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂), hu0, hs0]
    rw [hre, hr11]; field_simp [hu0, ht0, hs0, ht1, ht2,
      show zA0 (((r₁ : ℂ) + (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_add] using htz (r₁ + r₂),
      show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂)]
  · apply ofReal_injective; push_cast
    rw [eq_div_iff hdenc_ne']
    rw [show (1 : ℂ) - (k : ℂ) ^ 2 * (jacobiSn u k : ℂ) ^ 2 * (jacobiSn v k : ℂ) ^ 2 =
        (((1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      hdenc, huv, hu, hv, hcp, hs1, hc1, hd1, hs2, hc2, hd2, hzp]
    dsimp only [z₁, z₂] at hr10 ht1 ht2 htp htm ⊢
    have hre : zA1 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ =
        (zA1 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ * zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ *
          (zA0 0 τ * zA1 0 τ)) /
          (zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ * (zA0 0 τ * zA1 0 τ)) := by
      field_simp [show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂), ht0, hs0]
    rw [hre, hr10]; field_simp [hu0, ht0, hs0, ht1, ht2,
      show zA0 (((r₁ : ℂ) + (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_add] using htz (r₁ + r₂),
      show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂)]
  · apply ofReal_injective; push_cast
    rw [eq_div_iff hdenc_ne']
    rw [show (1 : ℂ) - (k : ℂ) ^ 2 * (jacobiSn u k : ℂ) ^ 2 * (jacobiSn v k : ℂ) ^ 2 =
        (((1 - k ^ 2 * jacobiSn u k ^ 2 * jacobiSn v k ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      hdenc, huv, hu, hv, hdp, hs1, hc1, hd1, hs2, hc2, hd2, hkc, hzp]
    dsimp only [z₁, z₂] at hr00 ht1 ht2 htp htm ⊢
    have hre : zA2 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ =
        (zA2 ((r₁ : ℂ) / 2 + (r₂ : ℂ) / 2) τ * zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ *
          (zA0 0 τ * zA2 0 τ)) /
          (zA0 ((r₁ : ℂ) / 2 - (r₂ : ℂ) / 2) τ * (zA0 0 τ * zA2 0 τ)) := by
      field_simp [show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂), ht0, hu0]
    rw [hre, hr00]; field_simp [hu0, ht0, hs0, ht1, ht2,
      show zA0 (((r₁ : ℂ) + (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_add] using htz (r₁ + r₂),
      show zA0 (((r₁ : ℂ) - (r₂ : ℂ)) / 2) τ ≠ 0 by
        simpa only [ofReal_sub] using htz (r₁ - r₂)]

private lemma zB5 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (r₁ r₂ : ℝ) :
    (jacobiSn (r₁ * ellipticK k) k = jacobiSn (r₂ * ellipticK k) k ↔
        (∃ m : ℤ, r₁ - r₂ = 4 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ - 2 = 4 * (m : ℝ))) ∧
      (jacobiCn (r₁ * ellipticK k) k = jacobiCn (r₂ * ellipticK k) k ↔
        (∃ m : ℤ, r₁ - r₂ = 4 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ = 4 * (m : ℝ))) ∧
      (jacobiDn (r₁ * ellipticK k) k = jacobiDn (r₂ * ellipticK k) k ↔
        (∃ m : ℤ, r₁ - r₂ = 2 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ = 2 * (m : ℝ))) ∧
      ((∀ n : ℤ, r₁ ≠ 2 * (n : ℝ) + 1) → (∀ n : ℤ, r₂ ≠ 2 * (n : ℝ) + 1) →
        (jacobiSc (r₁ * ellipticK k) k = jacobiSc (r₂ * ellipticK k) k ↔
          ∃ m : ℤ, r₁ - r₂ = 2 * (m : ℝ))) := by
  set K := ellipticK k
  have hK : 0 < K := zB0 hk
  obtain ⟨h0, hKF, hodd, hper, _, hf_am, ham_inv⟩ := zAc hk
  have ham_per : ∀ (m : ℤ) (r : ℝ),
      jacobiAm ((r + 2 * (m : ℝ)) * K) k = jacobiAm (r * K) k + (m : ℝ) * pi := by
    intro m
    induction m using Int.induction_on with
    | zero => intro r; simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
    | succ n ih =>
      intro r
      apply (zAb hk).injective; dsimp only
      rw [hf_am, show (r + 2 * (((n : ℤ) + 1 : ℤ) : ℝ)) * K =
        (r + 2 * ((n : ℤ) : ℝ)) * K + 2 * K by push_cast; ring,
        show jacobiAm (r * K) k + (((n : ℤ) + 1 : ℤ) : ℝ) * pi =
          (jacobiAm (r * K) k + ((n : ℤ) : ℝ) * pi) + pi by push_cast; ring,
        hper, ← ih r, hf_am]
    | pred n ih =>
      intro r
      apply (zAb hk).injective
      have h := hper (jacobiAm (r * K) k + ((-(n : ℤ) - 1 : ℤ) : ℝ) * pi)
      rw [show jacobiAm (r * K) k + ((-(n : ℤ) - 1 : ℤ) : ℝ) * pi + pi =
        jacobiAm (r * K) k + ((-(n : ℤ) : ℤ) : ℝ) * pi by push_cast; ring,
        ← ih r, hf_am] at h
      dsimp only; rw [hf_am]; dsimp only [K] at h ⊢; push_cast at h ⊢; linarith
  have ham_iff : ∀ a b : ℝ, ∀ m : ℤ,
      jacobiAm (a * K) k = jacobiAm (b * K) k + (m : ℝ) * pi ↔ a = b + 2 * (m : ℝ) := by
    intro a b m; rw [← ham_per m b]
    exact ⟨fun h => mul_right_cancel₀ hK.ne' ((zBt hk).injective h),
      fun h => by rw [h]⟩
  have ham_neg_iff : ∀ a b : ℝ, ∀ m : ℤ,
      jacobiAm (a * K) k = -jacobiAm (b * K) k + (m : ℝ) * pi ↔ a = -b + 2 * (m : ℝ) := by
    intro a b m
    have hnb : -jacobiAm (b * K) k = jacobiAm ((-b) * K) k :=
      (zAb hk).injective (by rw [hodd, hf_am, hf_am]; ring)
    rw [hnb, ham_iff]
  have hsn_iff : jacobiSn (r₁ * K) k = jacobiSn (r₂ * K) k ↔
      (∃ m : ℤ, r₁ - r₂ = 4 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ - 2 = 4 * (m : ℝ)) := by
    change Real.sin (jacobiAm (r₁ * K) k) = Real.sin (jacobiAm (r₂ * K) k) ↔ _
    rw [Real.sin_eq_sin_iff]
    constructor
    · rintro ⟨m, hm | hm⟩
      · left; refine ⟨-m, ?_⟩
        have := (ham_iff r₁ r₂ (-2 * m)).mp (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · right; refine ⟨m, ?_⟩
        have := (ham_neg_iff r₁ r₂ (2 * m + 1)).mp (by push_cast; linarith)
        push_cast at this ⊢; linarith
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · refine ⟨-m, Or.inl ?_⟩
        have := (ham_iff r₁ r₂ (2 * m)).mpr (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · refine ⟨m, Or.inr ?_⟩
        have := (ham_neg_iff r₁ r₂ (2 * m + 1)).mpr (by push_cast; linarith)
        push_cast at this ⊢; linarith
  have hcn_iff : jacobiCn (r₁ * K) k = jacobiCn (r₂ * K) k ↔
      (∃ m : ℤ, r₁ - r₂ = 4 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ = 4 * (m : ℝ)) := by
    change Real.cos (jacobiAm (r₁ * K) k) = Real.cos (jacobiAm (r₂ * K) k) ↔ _
    rw [Real.cos_eq_cos_iff]
    constructor
    · rintro ⟨m, hm | hm⟩
      · left; refine ⟨-m, ?_⟩
        have := (ham_iff r₁ r₂ (-2 * m)).mp (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · right; refine ⟨m, ?_⟩
        have := (ham_neg_iff r₁ r₂ (2 * m)).mp (by push_cast; linarith)
        push_cast at this ⊢; linarith
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · refine ⟨-m, Or.inl ?_⟩
        have := (ham_iff r₁ r₂ (2 * m)).mpr (by push_cast; linarith)
        push_cast at this ⊢; linarith
      · refine ⟨m, Or.inr ?_⟩
        have := (ham_neg_iff r₁ r₂ (2 * m)).mpr (by push_cast; linarith)
        push_cast at this ⊢; linarith
  have hdn_iff : jacobiDn (r₁ * K) k = jacobiDn (r₂ * K) k ↔
      (∃ m : ℤ, r₁ - r₂ = 2 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ + r₂ = 2 * (m : ℝ)) := by
    have hsq : jacobiDn (r₁ * K) k = jacobiDn (r₂ * K) k ↔
        jacobiSn (r₁ * K) k = jacobiSn (r₂ * K) k ∨
          jacobiSn (r₁ * K) k = jacobiSn ((-r₂) * K) k := by
      have hb1 := zA5 hk (r₁ * K); have hb2 := zA5 hk (r₂ * K)
      have hn2 : jacobiSn ((-r₂) * K) k = -jacobiSn (r₂ * K) k := by
        rw [neg_mul, (zAe hk (r₂ * K)).2.2.2.2.2.2.1]
      rw [hn2, ← sq_eq_sq_iff_eq_or_eq_neg]
      have hk2 : k ^ 2 ≠ 0 := (sq_pos_of_pos hk.1).ne'
      constructor
      · intro h
        have hd2 : jacobiDn (r₁ * K) k ^ 2 = jacobiDn (r₂ * K) k ^ 2 := by rw [h]
        apply mul_left_cancel₀ hk2; linarith [hb1.2.1, hb2.2.1]
      · intro h
        have hd2 : jacobiDn (r₁ * K) k ^ 2 = jacobiDn (r₂ * K) k ^ 2 := by
          linarith [hb1.2.1, hb2.2.1, congrArg (k ^ 2 * ·) h]
        nlinarith [hb1.2.2.1, hb2.2.2.1]
    have hsn_neg : jacobiSn (r₁ * K) k = jacobiSn ((-r₂) * K) k ↔
        (∃ m : ℤ, r₁ + r₂ = 4 * (m : ℝ)) ∨ (∃ m : ℤ, r₁ - r₂ - 2 = 4 * (m : ℝ)) := by
      change Real.sin (jacobiAm (r₁ * K) k) = Real.sin (jacobiAm ((-r₂) * K) k) ↔ _
      rw [Real.sin_eq_sin_iff]
      constructor
      · rintro ⟨m, hm | hm⟩
        · left; refine ⟨-m, ?_⟩
          have := (ham_iff r₁ (-r₂) (-2 * m)).mp (by push_cast; linarith)
          push_cast at this ⊢; linarith
        · right; refine ⟨m, ?_⟩
          have := (ham_neg_iff r₁ (-r₂) (2 * m + 1)).mp (by push_cast; linarith)
          push_cast at this ⊢; linarith
      · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · refine ⟨-m, Or.inl ?_⟩
          have := (ham_iff r₁ (-r₂) (2 * m)).mpr (by push_cast; linarith)
          push_cast at this ⊢; linarith
        · refine ⟨m, Or.inr ?_⟩
          have := (ham_neg_iff r₁ (-r₂) (2 * m + 1)).mpr (by push_cast; linarith)
          push_cast at this ⊢; linarith
    rw [hsq, hsn_iff, hsn_neg]
    constructor
    · rintro ((⟨m, hm⟩ | ⟨m, hm⟩) | (⟨m, hm⟩ | ⟨m, hm⟩))
      · exact Or.inl ⟨2 * m, by push_cast; linarith⟩
      · exact Or.inr ⟨2 * m + 1, by push_cast; linarith⟩
      · exact Or.inr ⟨2 * m, by push_cast; linarith⟩
      · exact Or.inl ⟨2 * m + 1, by push_cast; linarith⟩
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inl (Or.inl ⟨n, by push_cast at hm; linarith⟩)
        · exact Or.inr (Or.inr ⟨n, by push_cast at hm; linarith⟩)
      · rcases Int.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · exact Or.inr (Or.inl ⟨n, by push_cast at hm; linarith⟩)
        · exact Or.inl (Or.inr ⟨n, by push_cast at hm; linarith⟩)
  refine ⟨hsn_iff, hcn_iff, hdn_iff, fun hr1 hr2 => ?_⟩
  have hcos_ne : ∀ r : ℝ, (∀ n : ℤ, r ≠ 2 * (n : ℝ) + 1) → Real.cos (jacobiAm (r * K) k) ≠ 0 := by
    intro r hr hc
    rw [Real.cos_eq_zero_iff] at hc
    rcases hc with ⟨n, hn⟩
    have hamK : jacobiAm (1 * K) k = pi / 2 := by dsimp only [K]; rw [one_mul, ← hKF, ham_inv]
    have := (ham_iff r 1 n).mp (by rw [hamK]; linarith)
    exact hr n (by linarith)
  have hc1 := hcos_ne r₁ hr1; have hc2 := hcos_ne r₂ hr2
  change Real.sin (jacobiAm (r₁ * K) k) / Real.cos (jacobiAm (r₁ * K) k) =
    Real.sin (jacobiAm (r₂ * K) k) / Real.cos (jacobiAm (r₂ * K) k) ↔ _
  rw [div_eq_div_iff hc1 hc2, ← sub_eq_zero, mul_comm (Real.sin (jacobiAm (r₂ * K) k)),
    ← Real.sin_sub, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith [(ham_iff r₁ r₂ m).mp (by linarith)]⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by linarith [(ham_iff r₁ r₂ m).mpr (by linarith)]⟩

end CoreProofs

section
open MvPolynomial Set

private abbrev zBj (F : Subfield ℝ) (f : ℝ → ℝ) : Prop := IsThetanullRationalOverPos F f

private lemma zBn {F : Subfield ℝ} {f g : ℝ → ℝ}
    (hf : zBj F f) (hfg : ∀ k ∈ Ioo (0 : ℝ) 1, f k = g k) : zBj F g := by
  rcases hf with ⟨m, d, P, Q, hd, h⟩
  exact ⟨m, d, P, Q, hd, fun k hk => ⟨(h k hk).1, (hfg k hk).symm.trans (h k hk).2⟩⟩

private lemma zCu {F₁ F₂ : Subfield ℝ} {f : ℝ → ℝ}
    (hF : F₁ ≤ F₂) (hf : zBj F₁ f) : zBj F₂ f := by
  rcases hf with ⟨m, d, P, Q, hd, h⟩
  refine ⟨m, d, map (Subfield.inclusion hF) P, map (Subfield.inclusion hF) Q, hd, fun k hk => ?_⟩
  simp only [eval₂_map]; exact h k hk

private lemma zDa {F : Subfield ℝ} {c : ℝ} (hc : c ∈ F) : zBj F (fun _ => c) :=
  ⟨0, Fin.elim0, C ⟨c, hc⟩, 1, fun j => j.elim0, fun _ _ => by
    simp only [eval₂_C, eval₂_one, Subfield.coe_subtype, ne_eq, one_ne_zero, not_false_eq_true,
      div_one, and_self]⟩

private lemma zG2 (F : Subfield ℝ) {n : ℕ} (hn : 0 < n) :
    zBj F (fun k => thetaNull00 (ellipticNome k ^ n)) :=
  ⟨1, fun _ => n, X (.inl 0), 1, fun _ => hn, fun _ _ => by
    simp only [eval₂_X, eval₂_one, thetanullVec, Sum.elim_inl, ne_eq, one_ne_zero,
      not_false_eq_true, div_one, and_self]⟩

private lemma zG3 (F : Subfield ℝ) {n : ℕ} (hn : 0 < n) :
    zBj F (fun k => thetaNull01 (ellipticNome k ^ n)) :=
  ⟨1, fun _ => n, X (.inr 0), 1, fun _ => hn, fun _ _ => by
    simp only [eval₂_X, eval₂_one, thetanullVec, Sum.elim_inr, ne_eq, one_ne_zero,
      not_false_eq_true, div_one, and_self]⟩

private lemma zG4 (F : Subfield ℝ) : zBj F (fun k => thetaNull00 (ellipticNome k)) :=
  zBn (zG2 F (Nat.succ_pos 0)) fun _ _ => congrArg thetaNull00 (pow_one _)

private lemma zG5 (F : Subfield ℝ) : zBj F (fun k => thetaNull01 (ellipticNome k)) :=
  zBn (zG3 F (Nat.succ_pos 0)) fun _ _ => congrArg thetaNull01 (pow_one _)

private lemma zFf {F : Subfield ℝ} {f : ℝ → ℝ} (hf : zBj F f) : zBj F (fun k => -f k) := by
  rcases hf with ⟨m, d, P, Q, hd, h⟩
  exact ⟨m, d, -P, Q, hd, fun k hk => ⟨(h k hk).1, by
    change -f k = _; rw [(h k hk).2, eval₂_neg, neg_div]⟩⟩

private lemma zG6 {F : Subfield ℝ} {f g : ℝ → ℝ}
    (hf : zBj F f) (hg : zBj F g) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (P₁ Q₁ P₂ Q₂ : MvPolynomial (Fin m ⊕ Fin m) F), (∀ j, 0 < d j) ∧
      ∀ k ∈ Ioo (0 : ℝ) 1, let ev := eval₂ F.subtype (thetanullVec d k)
        ev Q₁ ≠ 0 ∧ f k = ev P₁ / ev Q₁ ∧ ev Q₂ ≠ 0 ∧ g k = ev P₂ / ev Q₂ := by
  rcases hf with ⟨m₁, d₁, P₁, Q₁, hd₁, h₁⟩; rcases hg with ⟨m₂, d₂, P₂, Q₂, hd₂, h₂⟩
  let f₁ : Fin m₁ ⊕ Fin m₁ → _ := Sum.map (Fin.castAdd m₂) (Fin.castAdd m₂)
  let f₂ : Fin m₂ ⊕ Fin m₂ → _ := Sum.map (Fin.natAdd m₁) (Fin.natAdd m₁)
  refine ⟨m₁ + m₂, Fin.addCases d₁ d₂, rename f₁ P₁, rename f₁ Q₁, rename f₂ P₂, rename f₂ Q₂,
    fun j => Fin.addCases (motive := fun i => 0 < Fin.addCases d₁ d₂ i)
      (fun i => by simpa only [Fin.addCases_left] using hd₁ i)
      (fun i => by simpa only [Fin.addCases_right] using hd₂ i) j, fun k hk => ?_⟩
  have e₁ (R : MvPolynomial _ F) : eval₂ F.subtype (thetanullVec (Fin.addCases d₁ d₂) k)
      (rename f₁ R) = eval₂ F.subtype (thetanullVec d₁ k) R := by
    rw [eval₂_rename]; congr 1; ext (j | j) <;> simp only [f₁, Function.comp_apply, thetanullVec,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.addCases_left]
  have e₂ (R : MvPolynomial _ F) : eval₂ F.subtype (thetanullVec (Fin.addCases d₁ d₂) k)
      (rename f₂ R) = eval₂ F.subtype (thetanullVec d₂ k) R := by
    rw [eval₂_rename]; congr 1; ext (j | j) <;> simp only [f₂, Function.comp_apply, thetanullVec,
      Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.addCases_right]
  simp only [e₁, e₂]; exact ⟨(h₁ k hk).1, (h₁ k hk).2, (h₂ k hk).1, (h₂ k hk).2⟩

private lemma zG7 {F : Subfield ℝ} {f g : ℝ → ℝ}
    (hf : zBj F f) (hg : zBj F g) : zBj F (fun k => f k + g k) := by
  rcases zG6 hf hg with ⟨m, d, P₁, Q₁, P₂, Q₂, hd, h⟩
  refine ⟨m, d, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, hd, fun k hk => ?_⟩
  rcases h k hk with ⟨q₁, e₁, q₂, e₂⟩; simp only [eval₂_add, eval₂_mul]
  exact ⟨mul_ne_zero q₁ q₂, by rw [e₁, e₂, div_add_div _ _ q₁ q₂]; ring⟩

private lemma zH4 {F : Subfield ℝ} {f g : ℝ → ℝ}
    (hf : zBj F f) (hg : zBj F g) : zBj F (fun k => f k - g k) :=
  zBn (zG7 hf (zFf hg)) fun _ _ => (sub_eq_add_neg _ _).symm

private lemma zFg {F : Subfield ℝ} {f g : ℝ → ℝ}
    (hf : zBj F f) (hg : zBj F g) : zBj F (fun k => f k * g k) := by
  rcases zG6 hf hg with ⟨m, d, P₁, Q₁, P₂, Q₂, hd, h⟩
  refine ⟨m, d, P₁ * P₂, Q₁ * Q₂, hd, fun k hk => ?_⟩
  rcases h k hk with ⟨q₁, e₁, q₂, e₂⟩; simp only [eval₂_mul]
  exact ⟨mul_ne_zero q₁ q₂, by rw [e₁, e₂, div_mul_div_comm]⟩

private lemma zH5 {F : Subfield ℝ} {f : ℝ → ℝ}
    (hf : zBj F f) (hne : ∀ k ∈ Ioo (0 : ℝ) 1, f k ≠ 0) : zBj F (fun k => (f k)⁻¹) := by
  rcases hf with ⟨m, d, P, Q, hd, h⟩
  refine ⟨m, d, Q, P, hd, fun k hk => ⟨fun h0 => hne k hk (by rw [(h k hk).2, h0, zero_div]), ?_⟩⟩
  change (f k)⁻¹ = _; rw [(h k hk).2, inv_div]

private lemma zCb {F : Subfield ℝ} {f g : ℝ → ℝ} (hf : zBj F f)
    (hg : zBj F g) (hne : ∀ k ∈ Ioo (0 : ℝ) 1, g k ≠ 0) : zBj F (fun k => f k / g k) :=
  zBn (zFg hf (zH5 hg hne)) fun _ _ => (div_eq_mul_inv _ _).symm

private lemma zEv {F : Subfield ℝ} {f : ℝ → ℝ}
    (hf : zBj F f) (n : ℕ) : zBj F (fun k => f k ^ n) := by
  induction n with
  | zero => exact zBn (zDa F.one_mem) fun _ _ => (pow_zero _).symm
  | succ n ih => exact zBn (zFg ih hf) fun _ _ => (pow_succ _ _).symm

private lemma zCy {k : ℝ} (hk : k ∈ Ioo 0 1) {n : ℕ} (hn : 0 < n) :
    ellipticNome k ^ n ∈ Ioo (0 : ℝ) 1 :=
  ⟨pow_pos (zA9 hk).1 n,
    pow_lt_one₀ (zA9 hk).1.le (zA9 hk).2 hn.ne'⟩

private lemma zG8 {k : ℝ} (hk : k ∈ Ioo 0 1) : 0 < Real.sqrt (1 - k ^ 2) :=
  Real.sqrt_pos.mpr (by nlinarith [hk.1, hk.2])

private lemma zFh : zBj ⊥ (fun k => Real.sqrt (1 - k ^ 2)) :=
  zBn (zCb (zEv (zG5 ⊥) 2)
    (zEv (zG4 ⊥) 2)
    fun _ hk => pow_ne_zero 2 (zAt (zA9 hk)).ne')
    fun _ hk => (zAm hk).2.1.symm

private lemma zFj : zBj ⊥ (fun k => k ^ 2) :=
  zBn (zH4 (zDa (⊥ : Subfield ℝ).one_mem) (zEv zFh 2))
    fun k hk => by rw [Real.sq_sqrt (by nlinarith [hk.1, hk.2])]; ring

private lemma zC6 :
    (∀ (F : Subfield ℝ) (f : ℝ → ℝ), IsThetanullRationalOverPos F f → IsThetanullRationalOver F f) ∧
    (∀ (F₁ F₂ : Subfield ℝ) (f : ℝ → ℝ),
      F₁ ≤ F₂ → IsThetanullRationalOverPos F₁ f → IsThetanullRationalOverPos F₂ f) ∧
    (∀ (F : Subfield ℝ) (f : ℝ → ℝ), IsThetanullRationalOverPos F f → IsThetanullRationalPos f) ∧
    (∀ f : ℝ → ℝ, IsThetanullRationalPos f → IsThetanullRational f) ∧
    (∀ f : ℝ → ℝ, IsThetanullRational f → IsComplexFractionalThetanullRational f) := by
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, fun _ _ _ => zCu, ?_, ?_, ?_⟩
  · rintro F f ⟨m, d, P, Q, hd, h⟩
    exact ⟨m, d, P, Q, hd, ⟨1 / 2, hh, (h _ hh).1⟩,
      fun k hk => by rw [(h k hk).2, mul_div_cancel₀ _ (h k hk).1]⟩
  · rintro F f ⟨m, d, P, Q, hd, h⟩
    refine ⟨m, d, map F.subtype P, map F.subtype Q, hd, fun k hk => ?_⟩
    simp only [eval_map]; exact h k hk
  · rintro f ⟨m, d, P, Q, hd, h⟩
    exact ⟨m, d, P, Q, hd, ⟨1 / 2, hh, (h _ hh).1⟩,
      fun k hk => by rw [(h k hk).2, mul_div_cancel₀ _ (h k hk).1]⟩
  · rintro f ⟨m, d, P, Q, hd, ⟨k₀, hk₀, hQ₀⟩, eQ⟩
    let s : Fin m → ℚ := fun j => d j
    let lf (R : MvPolynomial (Fin m ⊕ Fin m) ℝ) : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℂ :=
      rename (Sum.elim .inl (.inr ∘ .inl)) (map Complex.ofRealHom R)
    have hev (k : ℝ) (R) : eval (fracThetanullVec s k) (lf R) = ↑(eval (thetanullVec d k) R) := by
      change _ = Complex.ofRealHom _; rw [map_eval Complex.ofRealHom]
      simp only [lf, eval_rename, eval_map]; congr 1; ext (j | j) <;>
        simp only [Function.comp_apply, s, fracThetanullVec, thetanullVec, Sum.elim_inl,
          Sum.elim_inr, Rat.cast_natCast, Real.rpow_natCast, Complex.ofRealHom_eq_coe]
    exact ⟨m, s, lf P, lf Q, fun j => Nat.cast_pos.mpr (hd j),
      ⟨k₀, hk₀, fun h => hQ₀ (Complex.ofReal_eq_zero.mp ((hev k₀ Q).symm.trans h))⟩,
      fun k hk => by rw [hev, hev, ← Complex.ofReal_mul, eQ k hk]⟩

end

private lemma zCm {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    jacobiSn (ellipticK k - u) k = jacobiCn u k / jacobiDn u k ∧
      jacobiCn (ellipticK k - u) k = Real.sqrt (1 - k ^ 2) * jacobiSn u k / jacobiDn u k ∧
      jacobiDn (ellipticK k - u) k = Real.sqrt (1 - k ^ 2) / jacobiDn u k :=
  (zAe hk u).2.2.2.2.2.2.2.2.2.2.2.2

private lemma zCz {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    jacobiSn (-u) k = -jacobiSn u k ∧ jacobiCn (-u) k = jacobiCn u k ∧
      jacobiDn (-u) k = jacobiDn u k := by
  have h := (zAe hk u).2.2.2.2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

private lemma zG9 {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) :
    jacobiSn (u + 2 * ellipticK k) k = -jacobiSn u k ∧
      jacobiCn (u + 2 * ellipticK k) k = -jacobiCn u k ∧
      jacobiDn (u + 2 * ellipticK k) k = jacobiDn u k := by
  have h := (zAe hk u).2.2.2.2.2.2.2.2.2; exact ⟨h.1, h.2.1, h.2.2.1⟩

section
open Complex Set

private lemma zDw {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (Real.pi * I * τ)‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff, show (Real.pi * I * τ).re = -Real.pi * τ.im by
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one,
      add_zero, sub_zero, zero_sub, neg_mul]]; nlinarith [Real.pi_pos, hτ]

private lemma zEb {q : ℂ} (hq : ‖q‖ < 1) {n : ℕ} (hn : 0 < n) : zA7 (q ^ n) ≠ 0 :=
  zA8 (norm_pow q n ▸ pow_lt_one₀ (norm_nonneg q) hq hn.ne')

private lemma zEw {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) : 0 < ((m : ℂ) * τ).im := by
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  exact mul_pos (Nat.cast_pos.mpr hm) hτ

private lemma zFk (m : ℕ) (τ : ℂ) :
    exp (Real.pi * I * ((m : ℂ) * τ)) = exp (Real.pi * I * τ) ^ m := by
  rw [← exp_nat_mul]; congr 1; ring

private lemma zEc {f : ℕ → ℂ} {c r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hf : ∀ n, ‖f n‖ ≤ c * r ^ n) : Multipliable (fun n => 1 + f n) := by
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf
    ((summable_geometric_of_lt_one hr0 hr1).mul_left c)
  refine multipliable_one_add_of_summable_prod (Summable.of_norm <|
    summable_of_sum_le (c := Real.exp (∑' n, ‖f n‖)) (fun _ => norm_nonneg _) fun T => ?_)
  let B := T.biUnion id
  calc ∑ s ∈ T, ‖∏ i ∈ s, f i‖ = ∑ s ∈ T, ∏ i ∈ s, ‖f i‖ := by simp only [norm_prod]
    _ ≤ ∑ s ∈ B.powerset, ∏ i ∈ s, ‖f i‖ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ h => Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id h))
        fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
    _ ≤ ∏ i ∈ B, Real.exp ‖f i‖ := by
        rw [← Finset.prod_one_add]; exact Finset.prod_le_prod (fun _ _ => by positivity)
          fun _ _ => (add_comm 1 _).trans_le (Real.add_one_le_exp _)
    _ ≤ Real.exp (∑' n, ‖f n‖) := (Real.exp_sum _ _) ▸
        Real.exp_le_exp.mpr (hs.sum_le_tsum _ fun _ _ => norm_nonneg _)

private lemma zGa {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    Multipliable (fun n => 1 + a * q ^ (m * n + r)) :=
  zEc (c := ‖a‖ * ‖q‖ ^ r) (pow_nonneg (norm_nonneg q) m)
    (pow_lt_one₀ (norm_nonneg q) hq hm.ne')
    fun n => by rw [norm_mul, norm_pow, pow_add, pow_mul]; exact le_of_eq (by ring)

private lemma zH6 {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    Multipliable (fun n => 1 - q ^ (m * n + r)) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using zGa hq (-1) hm r

private lemma zCn {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    Multipliable (fun n => 1 - a * q ^ (m * n + r) + (q ^ (m * n + r)) ^ 2) := by
  simpa only [← add_assoc, ← sub_eq_add_neg] using zEc
    (f := fun n => -(a * q ^ (m * n + r)) + (q ^ (m * n + r)) ^ 2) (c := (‖a‖ + 1) * ‖q‖ ^ r)
    (pow_nonneg (norm_nonneg q) m) (pow_lt_one₀ (norm_nonneg q) hq hm.ne') fun n =>
      (norm_add_le _ _).trans <| by
        have hu : ‖q ^ (m * n + r)‖ ≤ 1 := norm_pow q _ ▸ pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_neg, norm_mul, sq, norm_mul, show (‖a‖ + 1) * ‖q‖ ^ r * (‖q‖ ^ m) ^ n =
          (‖a‖ + 1) * ‖q ^ (m * n + r)‖ by rw [norm_pow, pow_add, pow_mul]; ring]
        nlinarith [norm_nonneg (q ^ (m * n + r))]

private lemma zGb (u z : ℂ) :
    (1 - u * exp (2 * Real.pi * I * z)) * (1 - u * (exp (2 * Real.pi * I * z))⁻¹) =
      1 - 2 * cos (2 * Real.pi * z) * u + u ^ 2 := by
  have hc : exp (2 * Real.pi * I * z) + (exp (2 * Real.pi * I * z))⁻¹ =
      2 * cos (2 * Real.pi * z) := by
    rw [cos, ← exp_neg, neg_mul, show 2 * Real.pi * z * I = 2 * Real.pi * I * z by ring]; ring
  linear_combination -u * hc + u ^ 2 * mul_inv_cancel₀ (exp_ne_zero _)

private lemma zDx (z τ : ℂ) (hτ : 0 < τ.im) :
    let q := exp (Real.pi * I * τ)
    zA0 z τ = zA7 (q ^ 2) *
        (∏' n, (1 - 2 * cos (2 * Real.pi * z) * q ^ (2 * n + 1) + (q ^ (2 * n + 1)) ^ 2)) ∧
      zA3 z τ = 2 * exp (Real.pi * I * τ / 4) * sin (Real.pi * z) * zA7 (q ^ 2) *
        (∏' n, (1 - 2 * cos (2 * Real.pi * z) * q ^ (2 * n + 2) + (q ^ (2 * n + 2)) ^ 2)) := by
  intro q; have hq := zDw hτ
  have m0 : Multipliable (fun n : ℕ => 1 - (q ^ 2) ^ (n + 1)) := by
    have hq2 : ‖q ^ 2‖ < 1 := norm_pow q 2 ▸ pow_lt_one₀ (norm_nonneg q) hq (by omega)
    simpa only [← sub_eq_add_neg] using zEc (c := ‖q ^ 2‖) (norm_nonneg _) hq2
      (f := fun n => -((q ^ 2) ^ (n + 1))) fun _ =>
        le_of_eq (by rw [norm_neg, norm_pow, pow_succ', mul_comm])
  refine ⟨?_, ?_⟩
  · rw [zAy z τ hτ]
    change (∏' n, _) = (∏' n, (1 - (q ^ 2) ^ (n + 1))) * _
    rw [← m0.tprod_mul (zCn hq _ zero_lt_two 1)]
    refine tprod_congr fun n => ?_
    change (1 - q ^ (2 * (n + 1))) * _ * _ = _
    rw [mul_assoc, zGb]
    nth_rw 1 [show q ^ (2 * (n + 1)) = (q ^ 2) ^ (n + 1) by rw [← pow_mul]]
  · rw [zAr z τ hτ, mul_assoc (_ * _ * _)]
    change _ * (∏' n, _) = _ * ((∏' n, (1 - (q ^ 2) ^ (n + 1))) * _)
    rw [← m0.tprod_mul (zCn hq _ zero_lt_two 2)]; congr 1
    refine tprod_congr fun n => ?_
    change (1 - q ^ (2 * (n + 1))) * _ * _ = _
    rw [mul_assoc, zGb]
    nth_rw 1 [show q ^ (2 * (n + 1)) = (q ^ 2) ^ (n + 1) by rw [← pow_mul]]; rfl

private lemma zDk (z τ : ℂ) (hτ : 0 < τ.im) :
    zA2 z τ = zA0 (1 / 2 - z) τ ∧ zA1 z τ = zA3 (1 / 2 - z) τ := by
  have hw : exp (2 * Real.pi * I * (1 / 2 - z)) = -(exp (2 * Real.pi * I * z))⁻¹ := by
    rw [show 2 * Real.pi * I * (1 / 2 - z) = Real.pi * I + -(2 * Real.pi * I * z) by ring,
      exp_add, exp_pi_mul_I, exp_neg]; ring
  have wi : (exp (2 * Real.pi * I * (1 / 2 - z)))⁻¹ = -exp (2 * Real.pi * I * z) := by
    rw [hw, inv_neg, inv_inv]
  refine ⟨by rw [zAv z τ hτ, zAy _ τ hτ]
             exact tprod_congr fun _ => by rw [wi, hw]; ring, ?_⟩
  rw [zAz z τ hτ, zAr _ τ hτ,
    show Real.pi * (1 / 2 - z) = Real.pi / 2 - Real.pi * z by ring, sin_pi_div_two_sub]
  congr 1; exact tprod_congr fun _ => by rw [wi, hw]; ring

private lemma zDm (z τ : ℂ) (hτ : 0 < τ.im) :
    zA2 z (τ + 1) = zA0 z τ ∧ zA0 z (τ + 1) = zA2 z τ ∧
      zA1 z (τ + 1) = exp (Real.pi * I / 4) * zA1 z τ ∧
      zA3 z (τ + 1) = exp (Real.pi * I / 4) * zA3 z τ := by
  have h1 : 0 < (τ + 1).im := by simpa only [add_im, one_im, add_zero] using hτ
  set q := exp (Real.pi * I * τ)
  have hq : exp (Real.pi * I * (τ + 1)) = -q := by
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I]; ring
  have h4 : exp (Real.pi * I * (τ + 1) / 4) = exp (Real.pi * I / 4) * exp (Real.pi * I * τ / 4) :=
    by rw [← exp_add]; congr 1; ring
  have he (n : ℕ) : (-q) ^ (2 * (n + 1)) = q ^ (2 * (n + 1)) := Even.neg_pow ⟨n + 1, by ring⟩ q
  have ho (n : ℕ) : (-q) ^ (2 * n + 1) = -q ^ (2 * n + 1) := Odd.neg_pow ⟨n, rfl⟩ q
  exact ⟨by rw [zAv _ _ h1, zAy _ _ hτ]
            exact tprod_congr fun _ => by rw [hq, he, ho]; ring,
    by rw [zAy _ _ h1, zAv _ _ hτ]
       exact tprod_congr fun _ => by rw [hq, he, ho]; ring,
    by rw [zAz _ _ h1, zAz _ _ hτ]; simp only [hq, h4, he]; ring,
    by rw [zAr _ _ h1, zAr _ _ hτ]; simp only [hq, h4, he]; ring⟩

private lemma zH7 (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    zA0 0 (((2 * m + 1 : ℕ) : ℂ) * (τ + 1)) = zA2 0 (((2 * m + 1 : ℕ) : ℂ) * τ) := by
  have hp : ∀ (j : ℕ) {σ : ℂ}, 0 < σ.im → zA0 0 (σ + 2 * j) = zA0 0 σ := fun j => by
    induction j with
    | zero => intro _ _; simp only [Nat.cast_zero, mul_zero, add_zero]
    | succ j ih =>
      intro σ hσ
      have h1 : 0 < (σ + 2 * j).im := by rwa [add_im, ← Nat.cast_ofNat, ← Nat.cast_mul,
        natCast_im, add_zero]
      rw [show σ + 2 * ((j + 1 : ℕ) : ℂ) = σ + 2 * j + 1 + 1 by push_cast; ring,
        (zDm 0 _ (by simpa only [add_im, one_im, add_zero] using h1)).2.1,
        (zDm 0 _ h1).1, ih hσ]
  have hm := zEw (show 0 < 2 * m + 1 by omega) hτ
  rw [show ((2 * m + 1 : ℕ) : ℂ) * (τ + 1) = ((2 * m + 1 : ℕ) : ℂ) * τ + 1 + 2 * m by
      push_cast; ring,
    hp m (by simpa only [add_im, one_im, add_zero] using hm), (zDm 0 _ hm).2.1]

private lemma zFm {k y : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hy : 0 < y)
    (hq : ellipticNome k = Real.exp (-Real.pi * y)) (r : ℝ) :
    let τ : ℂ := I * (y : ℂ)
    ((jacobiCn ((1 - r) * ellipticK k) k : ℝ) : ℂ) = (zA2 0 (τ + 1) / zA1 0 (τ + 1)) *
        (zA3 ((r : ℂ) / 2) (τ + 1) / zA0 ((r : ℂ) / 2) (τ + 1)) ∧
      ((jacobiSn ((1 - r) * ellipticK k) k : ℝ) : ℂ) = (zA0 0 (τ + 1) / zA1 0 (τ + 1)) *
        (zA1 ((r : ℂ) / 2) (τ + 1) / zA0 ((r : ℂ) / 2) (τ + 1)) := by
  intro τ
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]; exact hy
  have rp := zAa hk hy hq (1 - r)
  have ha0 := zDm 0 τ hτ; have har := zDm ((r : ℂ) / 2) τ hτ
  have wh := zDk ((r : ℂ) / 2) τ hτ
  have ag : (((1 - r : ℝ) : ℂ)) / 2 = 1 / 2 - (r : ℂ) / 2 := by push_cast; ring
  have w1 := (zDk (1 / 2 - (r : ℂ) / 2) τ hτ).2
  rw [show (1 / 2 : ℂ) - (1 / 2 - (r : ℂ) / 2) = (r : ℂ) / 2 by ring] at w1
  have he : exp (Real.pi * I / 4) ≠ 0 := exp_ne_zero _
  exact ⟨by rw [rp.2.1, ag, ha0.1, ha0.2.2.1, har.2.2.2, har.2.1, ← wh.1, ← w1]
            dsimp only [τ]; field_simp [he],
    by rw [rp.1, ag, ha0.2.1, ha0.2.2.1, har.2.2.1, har.2.1, ← wh.1, ← wh.2]
       dsimp only [τ]; field_simp [he]⟩

private lemma zGc {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 0 < m) :
    ((thetaNull00 (Real.exp (-Real.pi * y) ^ m) : ℝ) : ℂ) = zA2 0 ((m : ℂ) * (I * (y : ℂ))) ∧
      ((thetaNull01 (Real.exp (-Real.pi * y) ^ m) : ℝ) : ℂ) =
        zA0 0 ((m : ℂ) * (I * (y : ℂ))) := by
  have my : 0 < (m : ℝ) * y := mul_pos (Nat.cast_pos.mpr hm) hy
  rw [show Real.exp (-Real.pi * y) ^ m = Real.exp (-Real.pi * ((m : ℝ) * y)) by
      rw [← Real.exp_nat_mul]; congr 1; ring, zAd my,
    zAk my,
    show I * (((m : ℝ) * y : ℝ) : ℂ) = (m : ℂ) * (I * (y : ℂ)) by push_cast; ring]
  exact ⟨rfl, rfl⟩

private lemma zGd {q : ℝ} (hq : q ∈ Ioo 0 1) :
    ∃ y : ℝ, 0 < y ∧ q = Real.exp (-Real.pi * y) ∧
      0 < (I * (y : ℂ)).im ∧ 0 < (I * (y : ℂ) + 1).im := by
  let y := -Real.log q / Real.pi
  have hy : 0 < y := div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) Real.pi_pos
  have h : 0 < (I * (y : ℂ)).im := by
    simpa only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add] using hy
  exact ⟨y, hy, by rw [show -Real.pi * y = Real.log q by
    simp only [y]; field_simp [Real.pi_ne_zero], Real.exp_log hq.1], h,
    by simpa only [add_im, one_im, add_zero] using h⟩

private lemma zEx {y : ℝ} (hy : 0 < y) (m : ℕ) :
    let q := Real.exp (-Real.pi * y); let τ : ℂ := I * (y : ℂ); let n := 2 * m + 1
    ((thetaNull01 (q ^ n) : ℝ) : ℂ) = zA0 0 ((n : ℂ) * τ) ∧
      ((thetaNull00 (q ^ n) : ℝ) : ℂ) = zA0 0 ((n : ℂ) * (τ + 1)) := by
  intro q τ n
  have hτ : 0 < τ.im := by
    simp only [τ, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]; exact hy
  have h := zGc hy (show 0 < n by omega)
  exact ⟨h.2, h.1.trans (zH7 m hτ).symm⟩

private lemma zEy {q : ℂ} (hq : ‖q‖ < 1) {p : ℕ} (hp : 0 < p) {F : ℂ → ℂ}
    (m1 : Multipliable (fun n => F (q ^ (2 * n + 1))))
    (m2 : Multipliable (fun n => F (q ^ (2 * n + 2)))) :
    let E := zA7
    ((∀ u, F u * (1 + u) = 1 + u ^ p) → (∏' n, F (q ^ (2 * n + 1))) =
          E q * E (q ^ 4) * E (q ^ (2 * p)) ^ 2 / (E (q ^ 2) ^ 2 * E (q ^ p) * E (q ^ (4 * p))) ∧
      (∏' n, F (q ^ (2 * n + 2))) = E (q ^ 2) * E (q ^ (4 * p)) / (E (q ^ 4) * E (q ^ (2 * p)))) ∧
    ((∀ u, F u * (1 - u) = 1 - u ^ p) →
      (∏' n, F (q ^ (2 * n + 1))) = E (q ^ 2) * E (q ^ p) / (E q * E (q ^ (2 * p))) ∧
      (∏' n, F (q ^ (2 * n + 2))) = E (q ^ (2 * p)) / E (q ^ 2)) := by
  intro E
  have qp : ∀ {n : ℕ}, 0 < n → ‖q ^ n‖ < 1 := fun hn =>
    norm_pow q _ ▸ pow_lt_one₀ (norm_nonneg q) hq hn.ne'
  have hE : ∀ {n : ℕ}, 0 < n → E (q ^ n) ≠ 0 := fun hn => zA8 (qp hn)
  have E1 : E q ≠ 0 := zA8 hq; have E2 := hE zero_lt_two
  have E4 := hE (Nat.succ_pos 3); have Ep := hE hp
  have E6 := hE (by omega : 0 < 2 * p); have E8 := hE (by omega : 0 < 4 * p)
  have ho1 := zB1 hq; have hop := zB1 (qp hp)
  have ho2 := (zB1 (qp zero_lt_two)).2.1
  have o8 := (zB1 (qp (by omega : 0 < 2 * p))).2.1
  rw [← pow_mul, mul_comm p 2, ← pow_mul, mul_comm p 4] at hop
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at ho2
  rw [← pow_mul, show 2 * p * 2 = 4 * p by omega] at o8
  have po : ∀ n, (q ^ (2 * n + 1)) ^ p = (q ^ p) ^ (2 * n + 1) := fun _ => by
    rw [← pow_mul, mul_comm, pow_mul]
  have pe : ∀ n, (q ^ (2 * n + 2)) ^ p = (q ^ (2 * p)) ^ (n + 1) := fun n => by
    rw [← pow_mul, ← pow_mul, show (2 * n + 2) * p = 2 * p * (n + 1) by ring]
  have h2e : ∀ n, q ^ (2 * n + 2) = (q ^ 2) ^ (n + 1) := fun _ => by rw [← pow_mul]; rfl
  have p1 : Multipliable (fun n => 1 + q ^ (2 * n + 1)) := by
    simpa only [one_mul] using zGa hq 1 zero_lt_two 1
  have hq2 := qp zero_lt_two
  have p2 : Multipliable (fun n => 1 + (q ^ 2) ^ (n + 1)) := zEc (c := ‖q ^ 2‖)
    (norm_nonneg _) hq2 fun _ => le_of_eq (by rw [norm_pow, pow_succ', mul_comm])
  have ms2 : Multipliable (fun n => 1 - (q ^ 2) ^ (n + 1)) := by
    simpa only [← sub_eq_add_neg] using zEc (c := ‖q ^ 2‖) (norm_nonneg _) hq2
      (f := fun n => -((q ^ 2) ^ (n + 1))) fun _ =>
        le_of_eq (by rw [norm_neg, norm_pow, pow_succ', mul_comm])
  refine ⟨fun hc => ⟨?_, ?_⟩, fun hc => ⟨?_, ?_⟩⟩
  · have hm := (m1.tprod_mul p1).symm.trans (tprod_congr fun n => by rw [hc, po])
    rw [ho1.2.2, hop.2.2, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero E1 E4) (mul_ne_zero Ep E8)] at hm
    exact (eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 E2) Ep) E8)).mpr
      (by linear_combination hm)
  · have hm := (m2.tprod_mul p2).symm.trans (tprod_congr fun n => by rw [← h2e, hc, pe])
    rw [ho2, o8, mul_div_assoc', div_eq_div_iff E2 E6] at hm
    exact (eq_div_iff (mul_ne_zero E4 E6)).mpr (by linear_combination hm)
  · have hm := (m1.tprod_mul (zH6 hq zero_lt_two 1)).symm.trans
      (tprod_congr fun n => by rw [hc, po])
    rw [ho1.1, hop.1, mul_div_assoc', div_eq_div_iff E2 E6] at hm
    exact (eq_div_iff (mul_ne_zero E1 E6)).mpr (by linear_combination hm)
  · rw [eq_div_iff E2]; exact (m2.tprod_mul ms2).symm.trans
      (tprod_congr fun n => by rw [← h2e, hc, pe])

private lemma zGe {τ : ℂ} (hτ : 0 < τ.im) :
    let q := exp (Real.pi * I * τ); let E := zA7
    zA0 (1 / 6) τ = E q * E (q ^ 4) * E (q ^ 6) ^ 2 / (E (q ^ 2) * E (q ^ 3) * E (q ^ 12)) ∧
      zA2 (1 / 6) τ = E (q ^ 2) ^ 2 * E (q ^ 3) / (E q * E (q ^ 6)) ∧
      zA3 (1 / 6) τ = exp (Real.pi * I * τ / 4) * E (q ^ 2) ^ 2 * E (q ^ 12) /
        (E (q ^ 4) * E (q ^ 6)) ∧
      zA1 (1 / 6) τ = ((Real.sqrt 3 : ℝ) : ℂ) * exp (Real.pi * I * τ / 4) * E (q ^ 6) := by
  intro q E; have hq := zDw hτ; have E2 := zEb hq zero_lt_two
  rcases (zEy hq (Nat.succ_pos 2) (F := fun u => 1 - (1 : ℂ) * u + u ^ 2)
    (zCn hq 1 zero_lt_two 1) (zCn hq 1 zero_lt_two 2)).1
    (fun _ => by ring) with ⟨hp1, hp3⟩
  rcases (zEy hq (Nat.succ_pos 2) (F := fun u => 1 - (-1 : ℂ) * u + u ^ 2)
    (zCn hq (-1) zero_lt_two 1) (zCn hq (-1) zero_lt_two 2)).2
    (fun _ => by ring) with ⟨hp2, hp4⟩
  rw [show 2 * 3 = 6 from rfl] at hp1 hp2 hp3 hp4; rw [show 4 * 3 = 12 from rfl] at hp1 hp3
  have hc1 : 2 * cos (2 * Real.pi * (1 / 6 : ℂ)) = 1 := by
    rw [show 2 * Real.pi * (1 / 6 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cos, Real.cos_pi_div_three]; push_cast; ring
  have hc2 : 2 * cos (2 * Real.pi * (1 / 3 : ℂ)) = -1 := by
    rw [show 2 * Real.pi * (1 / 3 : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]; push_cast; ring
  have hs1 : sin (Real.pi * (1 / 6 : ℂ)) = 1 / 2 := by
    rw [show Real.pi * (1 / 6 : ℂ) = ((Real.pi / 6 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin, Real.sin_pi_div_six]; push_cast; ring
  have x8 : sin (Real.pi * (1 / 3 : ℂ)) = ((Real.sqrt 3 : ℝ) : ℂ) / 2 := by
    rw [show Real.pi * (1 / 3 : ℂ) = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_sin, Real.sin_pi_div_three]; push_cast; ring
  have i6 := zDx (1 / 6 : ℂ) τ hτ; have h13 := zDx (1 / 3 : ℂ) τ hτ
  have wh := zDk (1 / 6 : ℂ) τ hτ
  rw [show (1 / 2 : ℂ) - 1 / 6 = 1 / 3 by norm_num] at wh
  dsimp only [q, E]
  exact ⟨by rw [i6.1, hc1, hp1]; field_simp [E2], by rw [wh.1, h13.1, hc2, hp2]; ring,
    by rw [i6.2, hc1, hp3, hs1]; ring, by rw [wh.2, h13.2, hc2, hp4, x8]; field_simp [E2]⟩

private lemma zGf {τ : ℂ} (hτ : 0 < τ.im) :
    (zA0 0 τ / zA1 0 τ) * (zA1 (1 / 6) τ / zA0 (1 / 6) τ) =
      ((Real.sqrt 3 : ℝ) : ℂ) * (zA0 0 (3 * τ) / zA0 0 τ) * (1 -
        (zA2 0 τ / zA1 0 τ) * (zA3 (1 / 6) τ / zA0 (1 / 6) τ)) := by
  have h3τ : 0 < (3 * τ).im := by
    simpa only [Nat.cast_ofNat] using zEw (by omega : 0 < 3) hτ
  set q := exp (Real.pi * I * τ); have qd : exp (Real.pi * I * τ) = q := rfl
  have hq := zDw hτ; have hE (n : ℕ) (h : 0 < n) := zEb hq h
  have hr := (zBh (1 / 3 : ℂ) (1 / 6 : ℂ) τ hτ).1
  have hh0 := zDk 0 τ hτ; rw [sub_zero] at hh0
  have hh3 := zDk (1 / 3 : ℂ) τ hτ
  rw [show (1 / 3 : ℂ) + 1 / 6 = 1 / 2 by norm_num, show (1 / 3 : ℂ) - 1 / 6 = 1 / 6 by norm_num,
    ← hh0.2, ← hh0.1, hh3.1, hh3.2, show (1 / 2 : ℂ) - 1 / 3 = 1 / 6 by norm_num] at hr
  have hz0 := zA6 0 hτ; simp only [ofReal_zero] at hz0
  have hz6 : zA0 (1 / 6) τ ≠ 0 := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using (zA6 (1 / 6) hτ).2.1
  have hz := zAp hτ; have hl := zGe hτ
  rw [show 1 - (zA2 0 τ / zA1 0 τ) * (zA3 (1 / 6) τ / zA0 (1 / 6) τ) =
      2 * zA0 (1 / 6) τ * zA3 (1 / 6) τ ^ 2 / (zA2 0 τ * zA1 0 τ ^ 2) by
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hz0.2.2.1 hz6), div_eq_div_iff
      (mul_ne_zero hz0.2.2.1 hz6) (mul_ne_zero hz0.1 (pow_ne_zero 2 hz0.2.2.1))]
    linear_combination zA1 0 τ * hr, hz.1, hz.2.1, hz.2.2, (zAp h3τ).1,
    show exp (Real.pi * I * (3 * τ)) = q ^ 3 by simpa only [Nat.cast_ofNat] using zFk 3 τ,
    show (q ^ 3) ^ 2 = q ^ 6 by ring, hl.1, hl.2.2.1, hl.2.2.2]; simp only [qd]
  field_simp [exp_ne_zero (Real.pi * I * τ / 4), zA8 hq, hE 2 (by omega),
    hE 3 (by omega), hE 4 (by omega), hE 6 (by omega), hE 12 (by omega)]

private lemma zDn {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let q := ellipticNome k; let K := ellipticK k
    let u1 := thetaNull00 q; let u3 := thetaNull00 (q ^ 3)
    let t1 := thetaNull01 q; let t3 := thetaNull01 (q ^ 3)
    let du := 3 * u3 ^ 2 + u1 ^ 2; let dt := 3 * t3 ^ 2 + t1 ^ 2
    0 < du ∧ 0 < dt ∧ jacobiSn (K / 3) k = 2 * u1 ^ 2 / du ∧
      jacobiSn (K / 3) k = (3 * t3 ^ 2 - t1 ^ 2) / dt ∧
      jacobiCn (2 * K / 3) k = (3 * u3 ^ 2 - u1 ^ 2) / du ∧
      jacobiCn (2 * K / 3) k = 2 * t1 ^ 2 / dt ∧
      jacobiCn (K / 3) k = 2 * Real.sqrt 3 * t1 * t3 / dt ∧
      jacobiSn (2 * K / 3) k = 2 * Real.sqrt 3 * u1 * u3 / du ∧
      jacobiDn (K / 3) k = t1 * t3 / (thetaNull01 (q ^ 2) * thetaNull01 (q ^ 6)) ∧
      jacobiDn (2 * K / 3) k = t1 ^ 3 * thetaNull01 (q ^ 6) / (thetaNull01 (q ^ 2) ^ 3 * t3) := by
  intro q K u1 u3 t1 t3 du dt; have qI := zA9 hk; have hK := zB0 hk
  have x1 : 0 < u1 := zAt qI; have x2 : 0 < t1 := zB3 qI
  have x5 : 0 < u3 := zAt (zCy hk (by omega))
  have x6 : 0 < t3 := zB3 (zCy hk (by omega))
  have y6 : 0 < du := by positivity
  have y7 : 0 < dt := by positivity
  rcases zGd qI with ⟨y, hy, qy, hτ, hτ1⟩; set τ : ℂ := I * (y : ℂ)
  have sl {s c a b : ℝ} (z8 : s ^ 2 + c ^ 2 = 1) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b)
      (hrel : c = Real.sqrt 3 * (b / a) * (1 - s)) :
      s = (3 * b ^ 2 - a ^ 2) / (3 * b ^ 2 + a ^ 2) ∧
        c = 2 * Real.sqrt 3 * a * b / (3 * b ^ 2 + a ^ 2) := by
    have hd : (3 * b ^ 2 + a ^ 2 : ℝ) ≠ 0 := by positivity
    have hac : a * c = Real.sqrt 3 * b * (1 - s) := by field_simp [ha.ne'] at hrel ⊢; linarith
    have hc2 : a ^ 2 * c ^ 2 = 3 * b ^ 2 * (1 - s) ^ 2 := by
      rw [show a ^ 2 * c ^ 2 = (a * c) ^ 2 by ring, hac, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num)]
    have hf : (1 - s) * ((3 * b ^ 2 + a ^ 2) * s - (3 * b ^ 2 - a ^ 2)) = 0 := by
      linear_combination hc2 - a ^ 2 * z8
    have hs : s = (3 * b ^ 2 - a ^ 2) / (3 * b ^ 2 + a ^ 2) := (eq_div_iff hd).mpr
      (by linarith [(mul_eq_zero.mp hf).resolve_left fun h0 => by nlinarith [hc, z8]])
    exact ⟨hs, by rw [hrel, hs]; field_simp [ha.ne', hd]; ring⟩
  have i6 : (((1 / 3 : ℝ) : ℂ)) / 2 = (1 / 6 : ℂ) := by push_cast; norm_num
  have ho0 := zEx hy 0; have ho1 := zEx hy 1
  dsimp only at ho0 ho1
  simp only [← qy, Nat.mul_zero, zero_add, pow_one, Nat.cast_one, one_mul] at ho0
  rw [← qy, show ((2 * 1 + 1 : ℕ) : ℂ) = 3 by norm_num] at ho1
  have hr1 : jacobiCn (K / 3) k = Real.sqrt 3 * (t3 / t1) * (1 - jacobiSn (K / 3) k) :=
    ofReal_injective <| by
      have hr := zAa hk hy qy (1 / 3)
      push_cast; rw [show K / 3 = (1 / 3 : ℝ) * K by ring, hr.1, hr.2.1, i6, ho0.1, ho1.1]
      exact zGf hτ
  have hr2 : jacobiSn (2 * K / 3) k = Real.sqrt 3 * (u3 / u1) * (1 - jacobiCn (2 * K / 3) k) :=
    ofReal_injective <| by
      have hr := zFm hk hy qy (1 / 3)
      push_cast; rw [show 2 * K / 3 = (1 - (1 / 3 : ℝ)) * K by ring, hr.1, hr.2, i6, ho0.2, ho1.2]
      exact zGf hτ1
  have hp1 := zAh hk (by linarith) (by linarith : K / 3 < K)
  have hp2 := zAh hk (by linarith) (by linarith : 2 * K / 3 < K)
  have hb1 := zA5 hk (K / 3); have hb2 := zA5 hk (2 * K / 3)
  rcases sl hb1.1 hp1.2 x2 x6 hr1 with ⟨st, ct⟩
  rcases sl (by linarith [hb2.1]) hp2.1 x1 x5 hr2 with ⟨cu, su⟩
  have sm : jacobiSn (K / 3) k + jacobiCn (2 * K / 3) k = 1 := by
    have ha := zAj hk (K / 3) (K / 3); have cf := (zCm hk (K / 3)).1
    rw [show ellipticK k - K / 3 = 2 * K / 3 by change K - _ = _; ring] at cf
    have h23 : K / 3 + K / 3 = 2 * K / 3 := by ring
    have h1 := ha.2.1; rw [h23, cf, div_eq_div_iff hb1.2.2.1.ne' ha.1.ne'] at h1
    have x0 : 2 * jacobiSn (K / 3) k * jacobiDn (K / 3) k ^ 2 =
        1 - k ^ 2 * jacobiSn (K / 3) k ^ 2 * jacobiSn (K / 3) k ^ 2 :=
      mul_left_cancel₀ hp1.2.ne' (by linear_combination -h1)
    have hc2 := ha.2.2.1; rw [h23] at hc2
    rw [hc2, add_div' _ _ _ ha.1.ne', div_eq_one_iff_eq ha.1.ne']
    linear_combination -jacobiSn (K / 3) k * x0 + hb1.1 + jacobiSn (K / 3) k ^ 2 * hb1.2.1
  set qc := exp (Real.pi * I * τ); have qd : exp (Real.pi * I * τ) = qc := rfl
  have y8 := zDw hτ
  have hte (m : ℕ) (hm : 0 < m) : ↑(thetaNull01 (q ^ m)) =
      zA7 (qc ^ m) ^ 2 / zA7 (qc ^ (2 * m)) := by
    rw [show q = _ from qy, (zGc hy hm).2,
      (zAp (zEw hm hτ)).1, zFk, qd, ← pow_mul, mul_comm m 2]
  have hz := zAp hτ; have hl := zGe hτ
  have hE (n : ℕ) (h : 0 < n) := zEb y8 h
  have l8 : jacobiDn (K / 3) k = t1 * t3 / (thetaNull01 (q ^ 2) * thetaNull01 (q ^ 6)) :=
    ofReal_injective <| by
      have e1 := hte 1 (by omega); simp only [pow_one, mul_one] at e1
      have e2 := hte 2 (by omega); have e3 := hte 3 (by omega); have e6 := hte 6 (by omega)
      norm_num at e2 e3 e6; push_cast
      rw [show K / 3 = (1 / 3 : ℝ) * K by ring,
        (zAa hk hy qy (1 / 3)).2.2, i6, hz.1, hz.2.1, hl.1, hl.2.1,
        show (t1 : ℂ) = _ from e1, e2, show (t3 : ℂ) = _ from e3, e6]; simp only [qd]
      field_simp [zA8 y8, hE 2 (by omega), hE 3 (by omega), hE 4 (by omega),
        hE 6 (by omega), hE 12 (by omega)]
  have x4 := zB3 (zCy hk zero_lt_two)
  have x7 := zB3 (zCy hk (Nat.succ_pos 5))
  refine ⟨y6, y7, by rw [show jacobiSn (K / 3) k = 1 - jacobiCn (2 * K / 3) k by linarith, cu,
         one_sub_div y6.ne']; congr 1; dsimp only [du]; ring,
    st, cu, by rw [show jacobiCn (2 * K / 3) k = 1 - jacobiSn (K / 3) k by linarith, st,
         one_sub_div y7.ne']; congr 1; dsimp only [dt]; ring,
    ct, su, l8, ?_⟩
  rw [show 2 * K / 3 = ellipticK k - K / 3 by change _ = K - _; ring, (zCm hk _).2.2,
    (zAm hk).2.1, l8]
  have hl1 : u1 * t1 = thetaNull01 (q ^ 2) ^ 2 := (zBe qI).1
  rw [div_eq_mul_inv (_ / _), inv_div, div_mul_div_comm,
    div_eq_div_iff (by positivity) (by positivity)]
  dsimp only [u1, t1, t3, q] at hl1 ⊢
  linear_combination -t1 ^ 2 * t3 * thetaNull01 (q ^ 6) * (u1 * t1 + thetaNull01 (q ^ 2) ^ 2) * hl1

private lemma zH8 :
    2 * Real.cos (Real.pi / 5) + 2 * Real.cos (3 * Real.pi / 5) = 1 ∧
      2 * Real.cos (Real.pi / 5) * (2 * Real.cos (3 * Real.pi / 5)) = -1 ∧
      2 * Real.cos (2 * Real.pi / 5) + 2 * Real.cos (4 * Real.pi / 5) = -1 ∧
      2 * Real.cos (2 * Real.pi / 5) * (2 * Real.cos (4 * Real.pi / 5)) = -1 ∧
      4 * Real.sin (Real.pi / 10) * Real.sin (3 * Real.pi / 10) = 1 ∧
      4 * Real.sin (Real.pi / 5) * Real.sin (2 * Real.pi / 5) = Real.sqrt 5 := by
  set p := Real.pi; set c := Real.cos (p / 5); have hp := Real.pi_pos
  have hc2 : Real.cos (2 * p / 5) = 2 * c ^ 2 - 1 := by
    rw [show 2 * p / 5 = 2 * (p / 5) by ring, Real.cos_two_mul]
  have c8 : Real.cos (3 * p / 5) = 4 * c ^ 3 - 3 * c := by
    rw [show 3 * p / 5 = 3 * (p / 5) by ring, Real.cos_three_mul]
  have c9 : Real.cos (3 * p / 5) = -Real.cos (2 * p / 5) := by
    rw [show 3 * p / 5 = p - 2 * p / 5 by ring, Real.cos_pi_sub]
  have hc4 : Real.cos (4 * p / 5) = -c := by
    rw [show 4 * p / 5 = p - p / 5 by ring, Real.cos_pi_sub]
  have cp : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hq : 4 * c ^ 2 - 2 * c - 1 = 0 := (mul_eq_zero.mp
    (show (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 by linarith)).resolve_left (by linarith)
  have gt : (1 : ℝ) / 2 < c := Real.cos_pi_div_three ▸
    Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have cv : c = (1 + Real.sqrt 5) / 4 := by
    have hs := congrArg Real.sqrt (show (4 * c - 1) ^ 2 = 5 by linarith)
    rw [Real.sqrt_sq (by linarith)] at hs; linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have v8 : Real.cos (2 * p / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [hc2, cv]; linear_combination (1 / 8 : ℝ) * h5
  have v9 : Real.cos (3 * p / 5) = (1 - Real.sqrt 5) / 4 := by rw [c9, v8]; ring
  refine ⟨by linarith, by rw [cv, v9]; linear_combination -(1 / 4 : ℝ) * h5,
    by linarith, by rw [v8, hc4, cv]; linear_combination -(1 / 4 : ℝ) * h5,
    by rw [show p / 10 = p / 2 - 2 * p / 5 by ring, show 3 * p / 10 = p / 2 - p / 5 by ring,
         Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub, v8, show Real.cos (p / 5) = _ from cv]
       linear_combination (1 / 4 : ℝ) * h5, ?_⟩
  have hs1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < p / 5) (by linarith)
  have x8 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * p / 5) (by linarith)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.sin (p / 5) * Real.sin (2 * p / 5))]; congr 1
  have s1 := Real.sin_sq_add_cos_sq (p / 5); have s2 := Real.sin_sq_add_cos_sq (2 * p / 5)
  rw [show (4 * Real.sin (p / 5) * Real.sin (2 * p / 5)) ^ 2 =
    16 * (1 - c ^ 2) * (1 - Real.cos (2 * p / 5) ^ 2) by
    rw [show 1 - c ^ 2 = Real.sin (p / 5) ^ 2 by linarith,
      show 1 - Real.cos (2 * p / 5) ^ 2 = Real.sin (2 * p / 5) ^ 2 by linarith]; ring, cv, v8]
  linear_combination (1 / 16 : ℝ) * (Real.sqrt 5 ^ 2 - 29) * h5

private lemma zH9 {τ : ℂ} (hτ : 0 < τ.im) :
    let q := exp (Real.pi * I * τ); let e := exp (Real.pi * I * τ / 4); let E := zA7
    zA0 (1 / 10) τ * zA0 (3 / 10) τ =
        E q * E (q ^ 4) * E (q ^ 10) ^ 2 / (E (q ^ 5) * E (q ^ 20)) ∧
      zA3 (1 / 10) τ * zA3 (3 / 10) τ =
        e ^ 2 * E (q ^ 2) ^ 3 * E (q ^ 20) / (E (q ^ 4) * E (q ^ 10)) ∧
      zA0 (1 / 5) τ * zA0 (2 / 5) τ = E (q ^ 2) ^ 3 * E (q ^ 5) / (E q * E (q ^ 10)) ∧
      zA3 (1 / 5) τ * zA3 (2 / 5) τ =
        ((Real.sqrt 5 : ℝ) : ℂ) * e ^ 2 * E (q ^ 2) * E (q ^ 10) := by
  intro q e E; have hq := zDw hτ; have E2 : zA7 (exp (Real.pi * I * τ) ^ 2) ≠ 0 :=
    zEb hq zero_lt_two
  rcases zH8 with ⟨hs13, v1, hs24, v2, j1, j2⟩
  have kR : ∀ (r s : ℝ), 2 * Real.pi * (r : ℂ) = ((s * Real.pi / 5 : ℝ) : ℂ) →
      2 * cos (2 * Real.pi * (r : ℂ)) = ((2 * Real.cos (s * Real.pi / 5) : ℝ) : ℂ) :=
    fun r s h => by rw [h, ← ofReal_cos]; push_cast; rfl
  have nR : ∀ r1 r2 s1 s2 t : ℝ, Real.pi * (r1 : ℂ) = (s1 : ℂ) → Real.pi * (r2 : ℂ) = (s2 : ℂ) →
      4 * Real.sin s1 * Real.sin s2 = t →
      4 * sin (Real.pi * (r1 : ℂ)) * sin (Real.pi * (r2 : ℂ)) = (t : ℂ) :=
    fun _ _ _ _ _ e1 e2 h => by rw [e1, e2, ← ofReal_sin, ← ofReal_sin]; exact_mod_cast h
  let F (a b u : ℂ) := (1 - a * u + u ^ 2) * (1 - b * u + u ^ 2)
  have qm (a b : ℂ) (r : ℕ) : Multipliable (fun n => F a b (q ^ (2 * n + r))) :=
    (zCn hq a zero_lt_two r).mul (zCn hq b zero_lt_two r)
  have g3 (z w : ℂ) : zA0 z τ * zA0 w τ = E (q ^ 2) ^ 2 *
      ∏' n, F (2 * cos (2 * Real.pi * z)) (2 * cos (2 * Real.pi * w)) (q ^ (2 * n + 1)) := by
    rw [(zDx z τ hτ).1, (zDx w τ hτ).1, mul_mul_mul_comm]; dsimp only [q, E, F]
    rw [← (zCn hq _ zero_lt_two 1).tprod_mul (zCn hq _ zero_lt_two 1)]; ring
  have g4 (z w : ℂ) : zA3 z τ * zA3 w τ =
      (4 * sin (Real.pi * z) * sin (Real.pi * w)) * e ^ 2 * E (q ^ 2) ^ 2 *
      ∏' n, F (2 * cos (2 * Real.pi * z)) (2 * cos (2 * Real.pi * w)) (q ^ (2 * n + 2)) := by
    rw [(zDx z τ hτ).2, (zDx w τ hτ).2, mul_mul_mul_comm]; dsimp only [q, e, E, F]
    rw [← (zCn hq _ zero_lt_two 2).tprod_mul (zCn hq _ zero_lt_two 2)]; ring
  set a1 := 2 * cos (2 * Real.pi * (1 / 10 : ℂ)); set b1 := 2 * cos (2 * Real.pi * (3 / 10 : ℂ))
  set a2 := 2 * cos (2 * Real.pi * (1 / 5 : ℂ)); set b2 := 2 * cos (2 * Real.pi * (2 / 5 : ℂ))
  have v3 := kR (1 / 10) 1 (by push_cast; ring); have v4 := kR (3 / 10) 3 (by push_cast; ring)
  have v5 := kR (1 / 5) 2 (by push_cast; ring); have v6 := kR (2 / 5) 4 (by push_cast; ring)
  simp only [ofReal_div, ofReal_one, ofReal_ofNat, one_mul] at v3 v4 v5 v6
  have h1 : a1 + b1 = 1 ∧ a1 * b1 = -1 := by
    simp only [a1, b1, v3, v4]; exact ⟨by exact_mod_cast hs13, by exact_mod_cast v1⟩
  have h2 : a2 + b2 = -1 ∧ a2 * b2 = -1 := by
    simp only [a2, b2, v5, v6]; exact ⟨by exact_mod_cast hs24, by exact_mod_cast v2⟩
  rcases (zEy hq (Nat.succ_pos 4) (F := F a1 b1) (qm a1 b1 1) (qm a1 b1 2)).1 (fun u => by
    linear_combination (-u - u ^ 2 - u ^ 3 - u ^ 4) * h1.1 + (u ^ 2 + u ^ 3) * h1.2) with ⟨n3, n4⟩
  rcases (zEy hq (Nat.succ_pos 4) (F := F a2 b2) (qm a2 b2 1) (qm a2 b2 2)).2 (fun u => by
    linear_combination (-u + u ^ 2 - u ^ 3 + u ^ 4) * h2.1 + (u ^ 2 - u ^ 3) * h2.2) with ⟨n5, n6⟩
  rw [show 2 * 5 = 10 from rfl] at n3 n4 n5 n6; rw [show 4 * 5 = 20 from rfl] at n3 n4
  rw [show Nat.succ 4 = 5 from rfl] at n3 n5
  have hs1 := nR (1 / 10) (3 / 10) _ _ 1 (by push_cast; ring) (by push_cast; ring) j1
  have x8 := nR (1 / 5) (2 / 5) _ _ _ (by push_cast; ring) (by push_cast; ring) j2
  simp only [ofReal_div, ofReal_one, ofReal_ofNat] at hs1 x8
  exact ⟨by rw [g3, show ∏' n, F _ _ _ = _ from n3]; dsimp only [q, E]; field_simp [E2],
    by rw [g4, hs1, one_mul, show ∏' n, F _ _ _ = _ from n4]; dsimp only [q, E]; field_simp [E2],
    by rw [g3, show ∏' n, F _ _ _ = _ from n5]; dsimp only [q, E]; field_simp [E2],
    by rw [g4, x8, show ∏' n, F _ _ _ = _ from n6]; dsimp only [q, E]; field_simp [E2]⟩

private lemma zGg {τ : ℂ} (hτ : 0 < τ.im) :
    let q := exp (Real.pi * I * τ)
    let S₁ := (zA2 0 τ / zA1 0 τ) * (zA3 (1 / 10) τ / zA0 (1 / 10) τ)
    let S₃ := (zA2 0 τ / zA1 0 τ) * (zA3 (3 / 10) τ / zA0 (3 / 10) τ)
    S₃ - S₁ = zA7 (q ^ 2) ^ 5 * zA7 (q ^ 20) /
        (2 * zA7 (q ^ 4) ^ 5 * zA7 (q ^ 10)) ∧
      S₃ + S₁ = ((Real.sqrt 5 : ℝ) : ℂ) * (zA0 0 (5 * τ) / zA0 0 τ) * (S₃ - S₁) := by
  intro q S₁ S₃; have qd : exp (Real.pi * I * τ) = q := rfl
  have h5τ : 0 < (5 * τ).im := by
    simpa only [Nat.cast_ofNat] using zEw (by omega : 0 < 5) hτ
  have hq := zDw hτ; have hz := zAp hτ; have hp5 := zH9 hτ
  have hr := zBh (1 / 5 : ℂ) (1 / 10 : ℂ) τ hτ
  have hh1 := zDk (1 / 5 : ℂ) τ hτ
  have hh2 := zDk (1 / 10 : ℂ) τ hτ
  rw [show (1 / 5 : ℂ) + 1 / 10 = 3 / 10 by norm_num,
    show (1 / 5 : ℂ) - 1 / 10 = 1 / 10 by norm_num, hh1.1, hh1.2, hh2.1, hh2.2,
    show (1 / 2 : ℂ) - 1 / 5 = 3 / 10 by norm_num,
    show (1 / 2 : ℂ) - 1 / 10 = 2 / 5 by norm_num] at hr
  have hz0 := zA6 0 hτ; simp only [ofReal_zero] at hz0
  have hz1 : zA0 (1 / 10) τ ≠ 0 := by
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using (zA6 (1 / 10) hτ).2.1
  have hz3 : zA0 (3 / 10) τ ≠ 0 := by
    simpa only [ofReal_div, ofReal_ofNat] using (zA6 (3 / 10) hτ).2.1
  have he : exp (Real.pi * I * τ / 4) ≠ 0 := exp_ne_zero _
  have hE (n : ℕ) (h : 0 < n) := zEb hq h
  have hd : S₃ - S₁ = zA7 (q ^ 2) ^ 5 * zA7 (q ^ 20) /
      (2 * zA7 (q ^ 4) ^ 5 * zA7 (q ^ 10)) := by
    rw [show S₃ - S₁ = 2 * (zA3 (1 / 10) τ * zA3 (3 / 10) τ) / zA1 0 τ ^ 2 by
      change _ * _ - _ * _ = _; rw [← mul_sub, div_sub_div _ _ hz3 hz1, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hz0.2.2.1 (mul_ne_zero hz3 hz1)) (pow_ne_zero 2 hz0.2.2.1)]
      linear_combination zA1 0 τ * hr.1, hp5.2.1, hz.2.2]; simp only [qd]
    field_simp [he, hE 2 (by omega), hE 4 (by omega), hE 10 (by omega)]
  refine ⟨hd, ?_⟩
  rw [show S₃ + S₁ = 2 * (zA0 (1 / 5) τ * zA0 (2 / 5) τ) *
      (zA3 (1 / 5) τ * zA3 (2 / 5) τ) /
      (zA1 0 τ ^ 2 * (zA0 (1 / 10) τ * zA0 (3 / 10) τ)) by
    change _ * _ + _ * _ = _; rw [← mul_add, div_add_div _ _ hz3 hz1, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hz0.2.2.1 (mul_ne_zero hz3 hz1))
        (mul_ne_zero (pow_ne_zero 2 hz0.2.2.1) (mul_ne_zero hz1 hz3))]
    linear_combination zA1 0 τ * zA0 (1 / 10) τ * zA0 (3 / 10) τ * hr.2,
    hd, hp5.1, hp5.2.2.1, hp5.2.2.2, hz.1, hz.2.2, (zAp h5τ).1,
    show exp (Real.pi * I * (5 * τ)) = q ^ 5 by simpa only [Nat.cast_ofNat] using zFk 5 τ,
    show (q ^ 5) ^ 2 = q ^ 10 by ring]; simp only [qd]
  field_simp [he, zA8 hq, hE 2 (by omega), hE 4 (by omega), hE 5 (by omega),
    hE 10 (by omega), hE 20 (by omega)]

private lemma zHa {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let K := ellipticK k
    jacobiSn (3 * K / 5) k * jacobiCn (4 * K / 5) k + jacobiSn (K / 5) k * jacobiCn (2 * K / 5) k =
      jacobiSn (3 * K / 5) k - jacobiSn (K / 5) k := by
  intro K; set u := K / 5; set v := 2 * K / 5
  have ap := zAj hk v u; have am := zAj hk v (-u)
  have hn := zCz hk u; have hc1 := zCm hk u; have hc2 := zCm hk v
  rw [show ellipticK k - u = 4 * K / 5 by change K - _ = _; ring] at hc1
  rw [show ellipticK k - v = 3 * K / 5 by change K - _ = _; ring] at hc2
  have hd1 := (zA5 hk u).2.2.1; have hd2 := (zA5 hk v).2.2.1
  set g0 := 1 - k ^ 2 * jacobiSn v k ^ 2 * jacobiSn u k ^ 2
  have dm : 1 - k ^ 2 * jacobiSn v k ^ 2 * jacobiSn (-u) k ^ 2 = g0 := by rw [hn.1, neg_sq]
  have h3 : v + u = 3 * K / 5 := by simp only [u, v]; ring
  have h1 : v + -u = u := by simp only [u, v]; ring
  have ss : (jacobiSn (3 * K / 5) k - jacobiSn u k) * g0 =
      2 * jacobiCn v k * jacobiDn v k * jacobiSn u k := by
    have p := (eq_div_iff ap.1.ne').mp ap.2.1; rw [h3] at p
    have m := am.2.1; rw [h1, dm, hn.1, hn.2.1, hn.2.2, eq_div_iff ap.1.ne'] at m
    rw [sub_mul, p, m]; ring
  have da : (jacobiDn (3 * K / 5) k + jacobiDn u k) * g0 = 2 * jacobiDn v k * jacobiDn u k := by
    have p := (eq_div_iff ap.1.ne').mp ap.2.2.2; rw [h3] at p
    have m := am.2.2.2; rw [h1, dm, hn.1, hn.2.1, hn.2.2, eq_div_iff ap.1.ne'] at m
    rw [add_mul, p, m]; ring
  have hs3 : jacobiCn v k = jacobiSn (3 * K / 5) k * jacobiDn v k := by
    rw [hc2.1, div_mul_cancel₀ _ hd2.ne']
  apply mul_right_cancel₀ ap.1.ne'; apply mul_right_cancel₀ hd1.ne'
  rw [hc1.2.1, show Real.sqrt (1 - k ^ 2) = jacobiDn (3 * K / 5) k * jacobiDn v k by
    rw [hc2.2.2, div_mul_cancel₀ _ hd2.ne']]; field_simp [hd1.ne']
  linear_combination jacobiSn (3 * K / 5) k * jacobiSn u k * jacobiDn v k * da -
    jacobiDn u k * ss + jacobiSn u k * jacobiDn u k * (g0 - 2 * jacobiDn v k) * hs3

private lemma zD0 {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let q := ellipticNome k; let K := ellipticK k; let kp := Real.sqrt (1 - k ^ 2)
    let x := Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q
    let y := Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q
    let D := 5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1
    0 < D ∧ 1 < x ∧ 1 < y ∧
      jacobiSn (K / 5) k = (x - 1) / D ∧ jacobiSn (3 * K / 5) k = (x + 1) / D ∧
      jacobiCn (2 * K / 5) k = (y + 1) / D ∧ jacobiCn (4 * K / 5) k = (y - 1) / D ∧
      jacobiDn (K / 5) k = kp * (x - 1) / (y - 1) ∧ jacobiDn (2 * K / 5) k = (y + 1) / (x + 1) ∧
      jacobiDn (3 * K / 5) k = kp * (x + 1) / (y + 1) ∧
      jacobiDn (4 * K / 5) k = (y - 1) / (x - 1) := by
  intro q K kp x y D; have qI := zA9 hk; have hK := zB0 hk
  rcases zGd qI with ⟨t, ht, qt, hτ, hτ1⟩; set τ : ℂ := I * (t : ℂ)
  have hl0 := zGg hτ; have hl1 := zGg hτ1
  have hr1 := (zAa hk ht qt (1 / 5)).1
  have hr3 := (zAa hk ht qt (3 / 5)).1
  have ha1 := (zFm hk ht qt (1 / 5)).1
  have ha3 := (zFm hk ht qt (3 / 5)).1
  have i1 : (((1 / 5 : ℝ) : ℂ)) / 2 = (1 / 10 : ℂ) := by push_cast; norm_num
  have i3 : (((3 / 5 : ℝ) : ℂ)) / 2 = (3 / 10 : ℂ) := by push_cast; norm_num
  rw [show (1 / 5 : ℝ) * K = K / 5 by ring, i1] at hr1
  rw [show (3 / 5 : ℝ) * K = 3 * K / 5 by ring, i3] at hr3
  rw [show (1 - (1 / 5 : ℝ)) * K = 4 * K / 5 by ring, i1] at ha1
  rw [show (1 - (3 / 5 : ℝ)) * K = 2 * K / 5 by ring, i3] at ha3
  have de : jacobiCn (2 * K / 5) k - jacobiCn (4 * K / 5) k =
      jacobiSn (3 * K / 5) k - jacobiSn (K / 5) k := ofReal_injective <| by
    push_cast; rw [hr1, hr3, ha1, ha3, hl0.1, hl1.1]
    have hp (m : ℕ) : exp (Real.pi * I * (τ + 1)) ^ (2 * m) = exp (Real.pi * I * τ) ^ (2 * m) := by
      rw [pow_mul, pow_mul (exp (Real.pi * I * τ)), show exp (Real.pi * I * (τ + 1)) =
        -exp (Real.pi * I * τ) by rw [mul_add, mul_one, exp_add, exp_pi_mul_I]; ring, neg_sq]
    rw [hp 1, hp 2, hp 5, hp 10]
  have ho0 := zEx ht 0; have ho2 := zEx ht 2
  dsimp only at ho0 ho2
  simp only [← qt, Nat.mul_zero, zero_add, pow_one, Nat.cast_one, one_mul] at ho0
  rw [← qt, show ((2 * 2 + 1 : ℕ) : ℂ) = 5 by norm_num] at ho2
  have ss : jacobiSn (3 * K / 5) k + jacobiSn (K / 5) k =
      x * (jacobiSn (3 * K / 5) k - jacobiSn (K / 5) k) := ofReal_injective <| by
    simp only [x]; push_cast; rw [hr1, hr3, ho0.1, ho2.1, mul_div_assoc]; exact hl0.2
  have z8 : jacobiCn (2 * K / 5) k + jacobiCn (4 * K / 5) k =
      y * (jacobiCn (2 * K / 5) k - jacobiCn (4 * K / 5) k) := ofReal_injective <| by
    simp only [y]; push_cast; rw [ha1, ha3, ho0.2, ho2.2, mul_div_assoc]; exact hl1.2
  have eD : D = x * y - 1 := by
    have hl5 := (zBe (zCy hk (Nat.succ_pos 4))).1
    simp only [D, x, y]; rw [div_mul_div_comm, mul_comm (thetaNull01 q), (zBe qI).1,
      show Real.sqrt 5 * thetaNull01 (q ^ 5) * (Real.sqrt 5 * thetaNull00 (q ^ 5)) =
        Real.sqrt 5 ^ 2 * (thetaNull00 (q ^ 5) * thetaNull01 (q ^ 5)) by ring,
      Real.sq_sqrt (by norm_num), hl5, ← pow_mul]
  have hbil := zHa hk; dsimp only at hbil
  have z0 : 0 < jacobiSn (K / 5) k ∧ 0 < jacobiSn (3 * K / 5) k ∧
      0 < jacobiCn (2 * K / 5) k ∧ 0 < jacobiCn (4 * K / 5) k :=
    ⟨(zAh hk (by linarith) (by linarith)).1,
     (zAh hk (by linarith) (by linarith)).1,
     (zAh hk (by linarith) (by linarith)).2,
     (zAh hk (by linarith) (by linarith)).2⟩
  have k2 := zCm hk (2 * K / 5); have k4 := zCm hk (4 * K / 5)
  rw [show ellipticK k - 2 * K / 5 = 3 * K / 5 by change K - _ = _; ring] at k2
  rw [show ellipticK k - 4 * K / 5 = K / 5 by change K - _ = _; ring] at k4
  generalize jacobiSn (K / 5) k = s₁ at de ss hbil z0 k4 ⊢
  generalize jacobiSn (3 * K / 5) k = s₃ at de ss hbil z0 k2 ⊢
  generalize jacobiCn (2 * K / 5) k = c₂ at de z8 hbil z0 k2 ⊢
  generalize jacobiCn (4 * K / 5) k = c₄ at de z8 hbil z0 k4 ⊢
  have hΔ : 0 < s₃ - s₁ := by rw [← hbil]; nlinarith [z0.1, z0.2.1, z0.2.2.1, z0.2.2.2]
  have dD : D * (s₃ - s₁) = 2 := mul_right_cancel₀ hΔ.ne' <| by
    rw [eD, show (x * y - 1) * (s₃ - s₁) * (s₃ - s₁) =
      x * (s₃ - s₁) * (y * (c₂ - c₄)) - (s₃ - s₁) * (c₂ - c₄) by rw [de]; ring, ← ss, ← z8]
    linear_combination 2 * hbil
  have Dp : 0 < D := pos_of_mul_pos_left (by linarith) hΔ.le
  have hl {u a : ℝ} (hu : a * (s₃ - s₁) = 2 * u) : u = a / D :=
    (eq_div_iff Dp.ne').mpr (by linear_combination (a * dD - D * hu) / 2)
  have hs1e := hl (u := s₁) (a := x - 1) (by linarith)
  have hs3e := hl (u := s₃) (a := x + 1) (by linarith)
  rw [de] at z8
  have hc2e := hl (u := c₂) (a := y + 1) (by linarith)
  have e4 := hl (u := c₄) (a := y - 1) (by linarith)
  have z9 {d s c a b : ℝ} (hd : 0 < d) (hs : 0 < s) (h : s = c / d) (es : s = a / D)
      (ec : c = b / D) : d = b / a := by
    rw [show d = c / s by rw [eq_div_iff hs.ne']; linarith [(eq_div_iff hd.ne').mp h], ec, es,
      div_div_div_cancel_right₀ Dp.ne']
  have hd2 := z9 (zA5 hk _).2.2.1 z0.2.1 k2.1 hs3e hc2e
  have hd4 := z9 (zA5 hk _).2.2.1 z0.1 k4.1 hs1e e4
  exact ⟨Dp, by nlinarith [z0.1], by nlinarith [z0.2.2.2], hs1e, hs3e, hc2e, e4,
    by rw [k4.2.2, hd4, div_div_eq_mul_div], hd2, by rw [k2.2.2, hd2, div_div_eq_mul_div], hd4⟩

end

private lemma zCg {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k; let K := ellipticK k
    0 < 3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2 ∧
      0 < 3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2 ∧
      0 < 5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1 ∧ jacobiSn (K / 3) k =
        2 * thetaNull00 q ^ 2 / (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiSn (K / 3) k = (3 * thetaNull01 (q ^ 3) ^ 2 - thetaNull01 q ^ 2) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiCn (2 * K / 3) k = (3 * thetaNull00 (q ^ 3) ^ 2 - thetaNull00 q ^ 2) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiCn (2 * K / 3) k =
        2 * thetaNull01 q ^ 2 / (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiSn (3 * K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (2 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (4 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) := by
  have h3 := zDn hk; have h5 := zD0 hk
  exact ⟨h3.1, h3.2.1, h5.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
    h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1⟩

section
open Real Set

private lemma zD4 {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let q := ellipticNome k; let K := ellipticK k
    jacobiSn (K / 2) k = thetaNull00 q / (sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiCn (K / 2) k = thetaNull01 q / (sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiDn (K / 2) k = thetaNull01 q / thetaNull00 q ∧
      jacobiSc (K / 2) k = thetaNull00 q / thetaNull01 q := by
  intro q K; have qI := zA9 hk; have hK := zB0 hk
  have x1 := zAt qI; have x2 := zB3 qI
  have x3 := zAt (zCy hk zero_lt_two)
  have x8 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have cf := zCm hk (K / 2)
  rw [show ellipticK k - K / 2 = K / 2 by change K - _ = _; ring] at cf
  have hp := zAh hk (by linarith) (by linarith : K / 2 < K)
  have hb := zA5 hk (K / 2)
  have y0 : jacobiDn (K / 2) k = thetaNull01 q / thetaNull00 q := by
    have h := cf.2.2
    rw [(zAm hk).2.1, eq_div_iff hb.2.2.1.ne', ← sq] at h
    have he := congrArg sqrt (h.trans (div_pow _ _ 2).symm)
    rwa [sqrt_sq hb.2.2.1.le, sqrt_sq (by positivity)] at he
  have cr : jacobiCn (K / 2) k = jacobiSn (K / 2) k * (thetaNull01 q / thetaNull00 q) :=
    ((eq_div_iff (div_pos x2 x1).ne').mp (y0 ▸ cf.1)).symm
  have z6 : jacobiSn (K / 2) k = thetaNull00 q / (sqrt 2 * thetaNull00 (q ^ 2)) := by
    have h1 := hb.1; rw [cr] at h1
    have x9 : jacobiSn (K / 2) k ^ 2 = (thetaNull00 q / (sqrt 2 * thetaNull00 (q ^ 2))) ^ 2 := by
      have hu0 : thetaNull00 q ^ 2 ≠ 0 := pow_ne_zero 2 x1.ne'
      rw [mul_pow, div_pow, mul_div_assoc', add_div' _ _ _ hu0, div_eq_one_iff_eq hu0] at h1
      rw [div_pow, mul_pow, sq_sqrt (by norm_num), eq_div_iff (by positivity)]
      linear_combination h1 - jacobiSn (K / 2) k ^ 2 * (zBe qI).2.1
    have he := congrArg sqrt x9; rwa [sqrt_sq hp.1.le, sqrt_sq (by positivity)] at he
  exact ⟨z6, by rw [cr, z6, div_mul_div_comm, mul_comm (thetaNull00 q),
                   mul_div_mul_right _ _ x1.ne'],
    y0, by rw [hb.2.2.2.2.2, cr]; field_simp [hp.1.ne', x1.ne', x2.ne']⟩

private lemma zHb {k : ℝ} (hk : k ∈ Ioo 0 1) {v : ℝ} (hc : 0 < jacobiCn v k) :
    jacobiDn v k ^ 2 = (jacobiDn (2 * v) k + jacobiCn (2 * v) k) / (1 + jacobiCn (2 * v) k) ∧
      (jacobiSc v k * jacobiDn v k) ^ 2 = (1 - jacobiCn (2 * v) k) / (1 + jacobiCn (2 * v) k) := by
  have hb := zA5 hk v; have ha := zAj hk v v
  set s := jacobiSn v k; set c := jacobiCn v k; set d := jacobiDn v k
  set g0 := 1 - k ^ 2 * s ^ 2 * s ^ 2; have hd0 : g0 ≠ 0 := ha.1.ne'
  have df' : g0 = 1 - k ^ 2 * s ^ 2 * s ^ 2 := rfl
  have z7 : jacobiCn (2 * v) k = (c ^ 2 - s ^ 2 * d ^ 2) / g0 := by
    rw [show 2 * v = v + v by ring, ha.2.2.1]; congr 1; ring
  have y0 : jacobiDn (2 * v) k = (d ^ 2 - k ^ 2 * s ^ 2 * c ^ 2) / g0 := by
    rw [show 2 * v = v + v by ring, ha.2.2.2]; congr 1; ring
  have hp : 1 + jacobiCn (2 * v) k = 2 * c ^ 2 / g0 := by
    rw [z7, one_add_div hd0]; congr 1; linear_combination df' - hb.1 - s ^ 2 * hb.2.1
  have hm : 1 - jacobiCn (2 * v) k = 2 * s ^ 2 * d ^ 2 / g0 := by
    rw [z7, one_sub_div hd0]; congr 1; linear_combination df' - hb.1 - s ^ 2 * hb.2.1
  have hdc : jacobiDn (2 * v) k + jacobiCn (2 * v) k = 2 * c ^ 2 * d ^ 2 / g0 := by
    rw [y0, z7, ← add_div]; congr 1; linear_combination -d ^ 2 * hb.1 - c ^ 2 * hb.2.1
  exact ⟨by rw [hdc, hp, div_div_div_cancel_right₀ hd0]; field_simp [hc.ne'],
    by rw [hb.2.2.2.2.2, hm, hp, div_div_div_cancel_right₀ hd0]; field_simp [hc.ne']⟩

private lemma zEd {k : ℝ} (hk : k ∈ Ioo 0 1) :
    let q := ellipticNome k; let K := ellipticK k
    let α := thetaNull00 q - thetaNull01 q - sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let β := thetaNull00 q - thetaNull01 q + sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    0 < α ∧ 0 < β ∧ jacobiDn (K / 4) k = thetaNull01 q * β / (thetaNull00 q * α) ∧
      jacobiDn (3 * K / 4) k = thetaNull01 q * α / (thetaNull00 q * β) ∧
      jacobiSc (K / 4) k = (sqrt 2 * thetaNull00 (q ^ 2) - thetaNull01 q) * α /
        (thetaNull01 q * β) ∧
      jacobiSc (3 * K / 4) k = (sqrt 2 * thetaNull00 (q ^ 2) + thetaNull01 q) * β /
        (thetaNull01 q * α) := by
  intro q K α β; have qI := zA9 hk; have hK := zB0 hk
  have hq2 := zCy hk zero_lt_two
  set u1 := thetaNull00 q; set t1 := thetaNull01 q
  set u2 := thetaNull00 (q ^ 2); set t2 := thetaNull01 (q ^ 2)
  have x1 := zAt qI; have x2 := zB3 qI
  have x3 := zAt hq2; have x4 := zB3 hq2
  have x8 : 0 < sqrt 2 := sqrt_pos.mpr (by norm_num)
  have h2 : sqrt 2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hl1 := zBe qI; have lu : u1 ^ 2 + t1 ^ 2 = 2 * u2 ^ 2 := hl1.2.1
  have y9 : sqrt (1 - k ^ 2) = t1 ^ 2 / u1 ^ 2 := (zAm hk).2.1
  have ug : t2 < u2 := by
    nlinarith [(zBe hq2).2.2.1, sq_pos_of_pos (zCe (show (q ^ 2) ^ 2 ∈ _ by
      rw [← pow_mul]; exact zCy hk (by omega)))]
  have hβ : 0 < β := add_pos (sub_pos.mpr (by
    nlinarith [hl1.2.2.1, sq_pos_of_pos (zCe hq2)])) (mul_pos x8 (sub_pos.mpr ug))
  have hα : 0 < α := pos_of_mul_pos_left (by
    rw [show α * β = 4 * t2 * (u2 - t2) by
      simp only [α, β]; linear_combination lu - 2 * hl1.1 - (u2 - t2) ^ 2 * h2]
    exact mul_pos (by positivity) (by linarith)) hβ.le
  have hp4 := zAh hk (by linarith) (by linarith : K / 4 < K)
  have hb4 := zA5 hk (K / 4); have bi := zHb hk hp4.2
  have f2 := zD4 hk
  rw [show 2 * (K / 4) = K / 2 by ring, show jacobiCn (K / 2) k = t1 / (sqrt 2 * u2) from f2.2.1,
    show jacobiDn (K / 2) k = t1 / u1 from f2.2.2.1] at bi
  have hd1 : 0 < sqrt 2 * u2 + t1 := by positivity
  have hr2u : sqrt 2 * u2 ≠ 0 := mul_ne_zero x8.ne' x3.ne'
  have w6 : u1 ≠ 0 := x1.ne'; have w7 : t1 ≠ 0 := x2.ne'; have w8 : u2 ≠ 0 := x3.ne'
  have d4 : jacobiDn (K / 4) k = t1 * β / (u1 * α) := by
    have x9 := congrArg sqrt (show jacobiDn (K / 4) k ^ 2 = (t1 * β / (u1 * α)) ^ 2 by
      rw [bi.1, one_add_div hr2u]; field_simp [w6, w7, x8.ne', w8, hd1.ne', hα.ne']
      rw [show α ^ 2 = 2 * (u2 - t2) * (2 * u2 - sqrt 2 * (u1 - t1)) by
          simp only [α]; linear_combination lu - 2 * hl1.1 + (u2 - t2) ^ 2 * h2,
        show β ^ 2 = 2 * (u2 - t2) * (2 * u2 + sqrt 2 * (u1 - t1)) by
          simp only [β]; linear_combination lu - 2 * hl1.1 + (u2 - t2) ^ 2 * h2]
      linear_combination 2 * (u2 - t2) * (t1 - u1) * (sqrt 2 * lu + u2 * (u1 + t1) * h2))
    rwa [sqrt_sq hb4.2.2.1.le, sqrt_sq (by positivity)] at x9
  have cf := zCm hk (K / 4)
  rw [show ellipticK k - K / 4 = 3 * K / 4 by change K - _ = _; ring] at cf
  have df : (sqrt 2 * u2 - t1) * (sqrt 2 * u2 + t1) = u1 ^ 2 := by
    linear_combination u2 ^ 2 * h2 - lu
  have sb : 0 < sqrt 2 * u2 - t1 := pos_of_mul_pos_left (by rw [df]; positivity) hd1.le
  have t4 : jacobiSc (K / 4) k = (sqrt 2 * u2 - t1) * α / (t1 * β) := by
    have sp : 0 < jacobiSc (K / 4) k := hb4.2.2.2.2.2 ▸ div_pos hp4.1 hp4.2
    have x0 := congrArg sqrt (show (jacobiSc (K / 4) k * jacobiDn (K / 4) k) ^ 2 =
        ((sqrt 2 * u2 - t1) / u1) ^ 2 by
      rw [bi.2, one_sub_div hr2u, one_add_div hr2u, div_div_div_cancel_right₀ hr2u, div_pow,
        div_eq_div_iff hd1.ne' (pow_ne_zero 2 w6)]
      linear_combination -(sqrt 2 * u2 - t1) * df)
    rw [sqrt_sq (mul_nonneg sp.le hb4.2.2.1.le), sqrt_sq (div_nonneg sb.le x1.le), d4,
      mul_div_assoc', div_eq_div_iff (mul_ne_zero w6 hα.ne') w6] at x0
    exact (eq_div_iff (mul_ne_zero w7 hβ.ne')).mpr (mul_right_cancel₀ w6
      (by linear_combination x0))
  refine ⟨hα, hβ, d4, by rw [cf.2.2, y9, d4]; field_simp [w6, w7, hβ.ne'], t4, ?_⟩
  rw [(zA5 hk _).2.2.2.2.2, cf.1, cf.2.1, div_div_div_cancel_right₀ hb4.2.2.1.ne',
    show jacobiCn (K / 4) k / (sqrt (1 - k ^ 2) * jacobiSn (K / 4) k) =
      (sqrt (1 - k ^ 2) * jacobiSc (K / 4) k)⁻¹ by rw [hb4.2.2.2.2.2]; field_simp,
    y9, t4, div_mul_div_comm, inv_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -t1 ^ 2 * α * β * df

end

private lemma zCq {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k; let K := ellipticK k; let kp := Real.sqrt (1 - k ^ 2)
    let α := thetaNull00 q - thetaNull01 q -
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let β := thetaNull00 q - thetaNull01 q +
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let x := Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q
    let y := Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q
    jacobiSn (K / 2) k = thetaNull00 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiCn (K / 2) k = thetaNull01 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiDn (K / 2) k = thetaNull01 q / thetaNull00 q ∧
      jacobiSc (K / 2) k = thetaNull00 q / thetaNull01 q ∧
      jacobiCn (K / 3) k = 2 * Real.sqrt 3 * thetaNull01 q * thetaNull01 (q ^ 3) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (2 * K / 3) k = 2 * Real.sqrt 3 * thetaNull00 q * thetaNull00 (q ^ 3) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiDn (K / 3) k =
        thetaNull01 q * thetaNull01 (q ^ 3) / (thetaNull01 (q ^ 2) * thetaNull01 (q ^ 6)) ∧
      jacobiDn (2 * K / 3) k =
        thetaNull01 q ^ 3 * thetaNull01 (q ^ 6) / (thetaNull01 (q ^ 2) ^ 3 * thetaNull01 (q ^ 3)) ∧
      0 < α ∧ 0 < β ∧ jacobiDn (K / 4) k = thetaNull01 q * β / (thetaNull00 q * α) ∧
      jacobiDn (3 * K / 4) k = thetaNull01 q * α / (thetaNull00 q * β) ∧ jacobiSc (K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) - thetaNull01 q) * α / (thetaNull01 q * β) ∧
      jacobiSc (3 * K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) + thetaNull01 q) * β / (thetaNull01 q * α) ∧
      1 < x ∧ 1 < y ∧ jacobiDn (K / 5) k = kp * (x - 1) / (y - 1) ∧
      jacobiDn (2 * K / 5) k = (y + 1) / (x + 1) ∧ jacobiDn (3 * K / 5) k = kp * (x + 1) / (y + 1) ∧
      jacobiDn (4 * K / 5) k = (y - 1) / (x - 1) := by
  have h2 := zD4 hk; have h3 := zDn hk
  have h4 := zEd hk; have h5 := zD0 hk
  exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, h3.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.1,
    h3.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1,
    h4.2.2.2.2.1, h4.2.2.2.2.2, h5.2.1, h5.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1,
    h5.2.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2.2⟩

section
open Set

private lemma zGh (d : ℝ) : Real.sqrt d ∈ realQuadField d :=
  Subfield.subset_closure (mem_singleton _)

private lemma zFn : realQuadField 2 ≤ realBiquadField23 :=
  Subfield.closure_mono fun _ h => mem_singleton_iff.mp h ▸ .inl rfl

private lemma zDy : realQuadField 3 ≤ realBiquadField23 :=
  Subfield.closure_mono fun _ h => mem_singleton_iff.mp h ▸ .inr rfl

private lemma zFp : realBiquadField23 ≤ realTriquadField235 :=
  Subfield.closure_mono <| by rintro _ (rfl | rfl); exacts [.inl rfl, .inr (.inl rfl)]

private lemma zHc : realQuadField 5 ≤ realTriquadField235 :=
  Subfield.closure_mono fun _ h => mem_singleton_iff.mp h ▸ .inr (.inr rfl)

private lemma zFd (g : JacobiFunc) (a : ℤ) (b : ℕ) :
    g.minCoeffField a b ≤ realTriquadField235 := by
  have h2 := zFn.trans zFp; have h3 := zDy.trans zFp
  cases g <;> simp only [JacobiFunc.minCoeffField] <;> repeat (split_ifs <;>
    first | exact bot_le | exact h2 | exact h3 | exact zHc | exact zFp)

private lemma zHd {p : ℕ} (hp : Nat.Prime p) :
    Real.sqrt (p : ℝ) ∉ (⊥ : Subfield ℝ) := fun hm => by
  rcases (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hm with ⟨q, hq⟩
  have h1 : (q.num : ℝ) = Real.sqrt (p : ℝ) * (q.den : ℝ) := by
    change (q : ℝ) = _ at hq; rwa [Rat.cast_def, div_eq_iff (Nat.cast_ne_zero.mpr q.pos.ne')] at hq
  have h3 : ((q.num.natAbs : ℕ) : ℝ) ^ 2 = (q.num : ℝ) ^ 2 := by
    simpa only [Int.cast_pow, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq q.num)
  have hsq : q.num.natAbs ^ 2 = p * q.den ^ 2 := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_pow, h3, h1, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Nat.cast_mul, Nat.cast_pow]
  rcases hp.dvd_of_dvd_pow ⟨q.den ^ 2, hsq⟩ with ⟨c, hc⟩
  exact hp.not_dvd_one <| q.reduced ▸ Nat.dvd_gcd ⟨c, hc⟩ (hp.dvd_of_dvd_pow ⟨c ^ 2,
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hsq, hc]; ring)⟩)

private lemma zH2 (g : JacobiFunc) (a : ℤ) (b : ℕ) :
    g.IsRatAdmissible a b ↔ g.IsAdmissible a b ∧ g.minCoeffField a b = ⊥ := by
  have hne {p : ℕ} (hp : Nat.Prime p) : realQuadField (p : ℝ) ≠ ⊥ := fun h =>
    zHd hp (h ▸ zGh _)
  have h2 : realQuadField 2 ≠ ⊥ := by simpa only [Nat.cast_ofNat] using hne Nat.prime_two
  have h3 : realQuadField 3 ≠ ⊥ := by simpa only [Nat.cast_ofNat] using hne Nat.prime_three
  have h5 : realQuadField 5 ≠ ⊥ := by simpa only [Nat.cast_ofNat] using hne Nat.prime_five
  have h23 : realBiquadField23 ≠ ⊥ := fun h => h2 (le_bot_iff.mp (h ▸ zFn))
  have j0 {q : Prop} {F : Subfield ℝ} (hq : q ↔ F = ⊥) :
      (b = 1 ∨ b = 3 ∧ q) ↔ (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 5 ∧ q) ∧
        (if b = 2 then realQuadField 2 else if b = 3 then F else if b = 5 then realQuadField 5
          else if b = 6 then realBiquadField23 else ⊥) = ⊥ := by
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨rfl, h⟩); exacts [⟨.inl rfl, rfl⟩, ⟨.inr (.inr (.inl rfl)), hq.mp h⟩]
    · rintro ⟨rfl | rfl | rfl | rfl | ⟨rfl, _⟩, hF⟩
      exacts [.inl rfl, (h2 hF).elim, .inr ⟨rfl, hq.mpr hF⟩, (h23 hF).elim, (h5 hF).elim]
  have hs := j0 (q := Odd a) (F := if a % 2 = 0 then realQuadField 3 else ⊥) (by
    rw [Int.odd_iff]; by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte, h3, iff_false]; omega
    · simp only [ha, ↓reduceIte, iff_true]; omega)
  have hc := j0 (q := Even a) (F := if a % 2 = 0 then ⊥ else realQuadField 3) (by
    rw [Int.even_iff]; by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte]
    · simp only [ha, ↓reduceIte, h3])
  have hd : (b = 1 ∨ b = 2 ∨ b = 3) ↔ IsAdmissibleDn b ∧ JacobiFunc.dn.minCoeffField a b = ⊥ := by
    simp only [IsAdmissibleDn, JacobiFunc.minCoeffField]; refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | rfl) <;> exact ⟨by omega, rfl⟩
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl, hF⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl), (h2 hF).elim, (h5 hF).elim,
        (h3 hF).elim, (h23 hF).elim]
  have ht : (b = 1 ∨ b = 2) ↔ IsAdmissibleSc b ∧ JacobiFunc.sc.minCoeffField a b = ⊥ := by
    simp only [IsAdmissibleSc, JacobiFunc.minCoeffField]; refine ⟨?_, ?_⟩
    · rintro (rfl | rfl) <;> exact ⟨by omega, rfl⟩
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hF⟩
      exacts [.inl rfl, .inr rfl, (h3 hF).elim, (h2 hF).elim, (h3 hF).elim, (h23 hF).elim]
  cases g with
  | sn | ns | sd | ds => exact hs | cn | nc | cd | dc => exact hc
  | dn | nd => exact hd | sc | cs => exact ht

private lemma zEe {k : ℝ} (hk : k ∈ Ioo 0 1) (u : ℝ) (m : ℤ) :
    let K := ellipticK k; let ε : ℝ := (-1 : ℝ) ^ m.natAbs
    jacobiSn (u + 2 * (m : ℝ) * K) k = ε * jacobiSn u k ∧
      jacobiCn (u + 2 * (m : ℝ) * K) k = ε * jacobiCn u k ∧
      jacobiDn (u + 2 * (m : ℝ) * K) k = jacobiDn u k ∧
      jacobiSc (u + 2 * (m : ℝ) * K) k = jacobiSc u k := by
  intro K
  have h1 : ∀ (v : ℝ) (n : ℕ), jacobiSn (v + 2 * (n : ℝ) * K) k = (-1 : ℝ) ^ n * jacobiSn v k ∧
      jacobiCn (v + 2 * (n : ℝ) * K) k = (-1 : ℝ) ^ n * jacobiCn v k ∧
      jacobiDn (v + 2 * (n : ℝ) * K) k = jacobiDn v k := fun v n => by
    induction n with
    | zero => simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, one_mul, and_self]
    | succ n ih =>
      have hs := zG9 hk (v + 2 * (n : ℝ) * K)
      rw [show v + 2 * ((n + 1 : ℕ) : ℝ) * K = v + 2 * (n : ℝ) * K + 2 * K by push_cast; ring,
        hs.1, hs.2.1, hs.2.2, ih.1, ih.2.1, ih.2.2, pow_succ]; exact ⟨by ring, by ring, rfl⟩
  have h : jacobiSn (u + 2 * (m : ℝ) * K) k = (-1 : ℝ) ^ m.natAbs * jacobiSn u k ∧
      jacobiCn (u + 2 * (m : ℝ) * K) k = (-1 : ℝ) ^ m.natAbs * jacobiCn u k ∧
      jacobiDn (u + 2 * (m : ℝ) * K) k = jacobiDn u k := by
    rcases Int.natAbs_eq m with hm | hm
    · rw [hm, Int.cast_natCast]; exact h1 u m.natAbs
    · have g := h1 (u + 2 * (m : ℝ) * K) m.natAbs
      rw [show u + 2 * (m : ℝ) * K + 2 * (m.natAbs : ℝ) * K = u by
        rw [show (m : ℝ) = -(m.natAbs : ℝ) by exact_mod_cast hm]; ring] at g
      have hε (x : ℝ) : (-1 : ℝ) ^ m.natAbs * ((-1 : ℝ) ^ m.natAbs * x) = x := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      exact ⟨by rw [g.1, hε], by rw [g.2.1, hε], g.2.2.symm⟩
  exact ⟨h.1, h.2.1, h.2.2, by rw [(zA5 hk _).2.2.2.2.2, (zA5 hk u).2.2.2.2.2,
    h.1, h.2.1, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]⟩

private lemma zDz {k : ℝ} (hk : k ∈ Ioo 0 1) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (cp : Int.gcd a b = 1) :
    (¬ (b = 1 ∧ Even a) → jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k ≠ 0) ∧
      (¬ (b = 1 ∧ Odd a) → jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k ≠ 0) := by
  have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hi (t : ℤ) (ht : (a : ℝ) / b = t) : b = 1 ∧ a = t := by
    have hm : a = b * t := by
      exact_mod_cast show (a : ℝ) = b * t by field_simp [b0] at ht; linarith
    obtain rfl := Nat.dvd_one.mp (cp ▸ Int.dvd_gcd ⟨t, hm⟩ (dvd_refl _))
    exact ⟨rfl, by omega⟩
  have h0 := zAe hk 0; have he := zB5 hk ((a : ℝ) / b)
  rw [show (a : ℝ) * ellipticK k / b = (a : ℝ) / b * ellipticK k by ring]
  refine ⟨fun hn h => hn ?_, fun hn h => hn ?_⟩
  · rcases (he 0).1.mp (by rwa [zero_mul, h0.1]) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rcases hi (4 * m) (by push_cast; linarith) with ⟨e, rfl⟩; exact ⟨e, 2 * m, by ring⟩
    · rcases hi (4 * m + 2) (by push_cast; linarith) with ⟨e, rfl⟩; exact ⟨e, 2 * m + 1, by ring⟩
  · rcases (he 1).2.1.mp (by rwa [one_mul, h0.2.2.2.2.1]) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rcases hi (4 * m + 1) (by push_cast; linarith) with ⟨e, rfl⟩; exact ⟨e, 2 * m, by ring⟩
    · rcases hi (4 * m - 1) (by push_cast; linarith) with ⟨e, rfl⟩; exact ⟨e, 2 * m - 1, by ring⟩

private lemma zEz {F : Subfield ℝ} {f g : ℝ → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hf : zBj F f) (fg : ∀ k ∈ Ioo (0 : ℝ) 1, g k = ε * f k) : zBj F g :=
  hε.elim (fun h => zBn hf fun k hk => by rw [fg k hk, h, one_mul])
    fun h => zBn (zFf hf) fun k hk => by rw [fg k hk, h, neg_one_mul]

private lemma zHe (a : ℤ) {b : ℕ} (hb : 2 ≤ b) (cp : Int.gcd a b = 1) :
    ∃ (r : ℕ) (e8 e9 : ℝ), 0 < r ∧ r < b ∧ Nat.Coprime r b ∧ (r : ℤ) % 2 = a % 2 ∧
      (e8 = 1 ∨ e8 = -1) ∧ (e9 = 1 ∨ e9 = -1) ∧ ∀ k ∈ Ioo (0 : ℝ) 1,
        let u := (a : ℝ) * ellipticK k / (b : ℝ); let v := (r : ℝ) * ellipticK k / (b : ℝ)
        jacobiSn u k = e8 * jacobiSn v k ∧ jacobiCn u k = e8 * e9 * jacobiCn v k ∧
          jacobiDn u k = jacobiDn v k ∧ jacobiSc u k = e9 * jacobiSc v k := by
  have b2 : (0 : ℤ) < 2 * (b : ℤ) := by omega
  set q := a / (2 * (b : ℤ)); set r8 := a % (2 * (b : ℤ))
  have nn := Int.emod_nonneg a b2.ne'; have l2 := Int.emod_lt_of_pos a b2
  have hd : a = r8 + 2 * (b : ℤ) * q := by linarith [Int.emod_add_mul_ediv a (2 * (b : ℤ))]
  have hg : Int.gcd r8 b = 1 := by
    rwa [show r8 = a + (-2 * q) * (b : ℤ) by linear_combination -hd, Int.gcd_add_mul_right_left]
  have h0 : r8 ≠ 0 := fun h => by rw [h, Int.gcd_zero_left] at hg; omega
  have nb : r8 ≠ (b : ℤ) := fun h => by rw [h, Int.gcd_self] at hg; omega
  have hp : r8 % 2 = a % 2 := by
    rw [show a = r8 + 2 * ((b : ℤ) * q) by linear_combination hd, Int.add_mul_emod_self_left]
  have hε := neg_one_pow_eq_or ℝ q.natAbs; have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : ∀ K : ℝ, (a : ℝ) * K / (b : ℝ) = (r8 : ℝ) * K / (b : ℝ) + 2 * (q : ℝ) * K := fun _ => by
    rw [show (a : ℝ) = (r8 : ℝ) + 2 * (b : ℝ) * (q : ℝ) by exact_mod_cast hd]; field_simp [b0]
  by_cases lt : r8 < (b : ℤ)
  · set r := r8.toNat; have rZ : (r : ℤ) = r8 := Int.toNat_of_nonneg nn
    refine ⟨r, _, 1, by omega, by omega, Nat.coprime_iff_gcd_eq_one.mpr
      (by rwa [← Int.gcd_natCast_natCast, rZ]), by omega, hε, .inl rfl, fun k hk => ?_⟩
    have hs := zEe hk ((r : ℝ) * ellipticK k / (b : ℝ)) q
    simp only [hu, show (r8 : ℝ) = (r : ℝ) by exact_mod_cast rZ.symm, mul_one, one_mul]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  · set r := (2 * (b : ℤ) - r8).toNat
    have rZ : (r : ℤ) = 2 * (b : ℤ) - r8 := Int.toNat_of_nonneg (by omega)
    refine ⟨r, _, -1, by omega, by omega, Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [← Int.gcd_natCast_natCast, rZ, show 2 * (b : ℤ) - r8 = -r8 + 2 * (b : ℤ) by ring,
        Int.gcd_add_mul_right_left]; simpa only [Int.gcd, Int.natAbs_neg] using hg),
      by rw [← hp]; omega, hε, .inr rfl, fun k hk => ?_⟩
    dsimp only; have hs := zEe hk ((r8 : ℝ) * ellipticK k / (b : ℝ)) q
    have hr : (r8 : ℝ) * ellipticK k / (b : ℝ) = -((r : ℝ) * ellipticK k / (b : ℝ)) +
        2 * ellipticK k := by
      rw [show (r8 : ℝ) = 2 * (b : ℝ) - (r : ℝ) by
        exact_mod_cast (show r8 = 2 * (b : ℤ) - (r : ℤ) by omega)]; field_simp [b0]; ring
    have ha := zG9 hk (-((r : ℝ) * ellipticK k / (b : ℝ)))
    have hn := zCz hk ((r : ℝ) * ellipticK k / (b : ℝ))
    rw [hu, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, hr, (zA5 hk _).2.2.2.2.2, ha.1, ha.2.1,
      ha.2.2, hn.1, hn.2.1, hn.2.2, (zA5 hk _).2.2.2.2.2]
    exact ⟨by ring, by ring, rfl, by ring⟩

private noncomputable def zB4 (F : Subfield ℝ) : Subring (ℝ → ℝ) where
  carrier := IsThetanullRationalOverPos F
  mul_mem' := zFg
  one_mem' := zDa F.one_mem
  add_mem' := zG7
  zero_mem' := zDa F.zero_mem
  neg_mem' := zFf

private lemma zGj {F : Subfield ℝ} {u v : ℝ → ℝ}
    (tu : (fun k => jacobiSc (u k) k) ∈ zB4 F) (du : (fun k => jacobiDn (u k) k) ∈ zB4 F)
    (sv : (fun k => jacobiSn (v k) k) ∈ zB4 F) (cv : (fun k => jacobiCn (v k) k) ∈ zB4 F)
    (dv : (fun k => jacobiDn (v k) k) ∈ zB4 F)
    (cu : ∀ k ∈ Ioo (0 : ℝ) 1, jacobiCn (u k) k ≠ 0)
    (c2 : ∀ k ∈ Ioo (0 : ℝ) 1, jacobiCn (u k + v k) k ≠ 0) :
    (fun k => jacobiSc (u k + v k) k) ∈ zB4 F := by
  have cf : ∀ k ∈ Ioo (0 : ℝ) 1, jacobiCn (u k) k * (jacobiCn (v k) k -
      jacobiSc (u k) k * jacobiDn (u k) k * jacobiSn (v k) k * jacobiDn (v k) k) =
      jacobiCn (u k) k * jacobiCn (v k) k -
        jacobiSn (u k) k * jacobiDn (u k) k * jacobiSn (v k) k * jacobiDn (v k) k := fun k hk =>
    by rw [(zA5 hk _).2.2.2.2.2]; field_simp [cu k hk]
  refine zBn (zCb
    (add_mem (mul_mem (mul_mem tu cv) dv) (mul_mem du sv))
    (sub_mem cv (mul_mem (mul_mem (mul_mem tu du) sv) dv))
    fun k hk h0 => c2 k hk (by
      simp only [Pi.sub_apply, Pi.mul_apply] at h0
      rw [(zAj hk (u k) (v k)).2.2.1, ← cf k hk, h0, mul_zero, zero_div]))
    fun k hk => ?_
  have ha := zAj hk (u k) (v k); symm
  rw [(zA5 hk _).2.2.2.2.2, ha.2.1, ha.2.2.1, div_div_div_cancel_right₀ ha.1.ne',
    ← cf k hk, show jacobiSn (u k) k * jacobiCn (v k) k * jacobiDn (v k) k +
      jacobiCn (u k) k * jacobiDn (u k) k * jacobiSn (v k) k = jacobiCn (u k) k *
        (jacobiSc (u k) k * jacobiCn (v k) k * jacobiDn (v k) k +
          jacobiDn (u k) k * jacobiSn (v k) k) by
      rw [(zA5 hk _).2.2.2.2.2]; field_simp [cu k hk],
    mul_div_mul_left _ _ (cu k hk)]; rfl

private lemma zGk {F : Subfield ℝ} {u v : ℝ → ℝ}
    (u2 : (fun k => jacobiSn (u k) k ^ 2) ∈ zB4 F)
    (uc : (fun k => jacobiSn (u k) k * jacobiCn (u k) k) ∈ zB4 F)
    (du : (fun k => jacobiDn (u k) k) ∈ zB4 F) (sv : (fun k => jacobiSn (v k) k) ∈ zB4 F)
    (cv : (fun k => jacobiCn (v k) k) ∈ zB4 F) (dv : (fun k => jacobiDn (v k) k) ∈ zB4 F) :
    (fun k => jacobiDn (u k - v k) k) ∈ zB4 F ∧ (fun k => jacobiDn (u k + v k) k) ∈ zB4 F := by
  have ks : (fun k => k ^ 2) ∈ zB4 F := zCu bot_le zFj
  have hd := sub_mem (one_mem (zB4 F)) (mul_mem (mul_mem ks u2) (pow_mem sv 2))
  have hd0 : ∀ k ∈ Ioo (0 : ℝ) 1, 1 - k ^ 2 * jacobiSn (u k) k ^ 2 * jacobiSn (v k) k ^ 2 ≠ 0 :=
    fun k hk => (zAj hk (u k) (v k)).1.ne'
  have h1 := mul_mem du dv; have h2 := mul_mem (mul_mem (mul_mem ks uc) sv) cv
  exact ⟨zBn (zCb (add_mem h1 h2) hd hd0) fun k hk => by
      have hn := zCz hk (v k); symm
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply]
      rw [sub_eq_add_neg, (zAj hk (u k) (-v k)).2.2.2, hn.1, hn.2.1, hn.2.2, neg_sq]
      congr 1; ring,
    zBn (zCb (sub_mem h1 h2) hd hd0) fun k hk => by
      symm; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply]
      rw [(zAj hk (u k) (v k)).2.2.2]; congr 1; ring⟩

private lemma zF0 {F : Subfield ℝ} {f : ℝ → ℝ} (hf : zBj ⊥ f) : zBj F f := zCu bot_le hf

private lemma zEf {a : ℤ} {b : ℕ} (hb : 2 ≤ b) (cp : Int.gcd a b = 1) :
    (IsAdmissibleDn b → (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∈
        zB4 (JacobiFunc.dn.minCoeffField a b)) ∧
    (IsAdmissibleSn a b → (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∈
        zB4 (JacobiFunc.sn.minCoeffField a b)) ∧
    (IsAdmissibleCn a b → (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∈
        zB4 (JacobiFunc.cn.minCoeffField a b)) ∧
    (IsAdmissibleSc b → (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∈
        zB4 (JacobiFunc.sc.minCoeffField a b)) := by
  have u1 := zG4; have t1 := zG5
  have uN := @zG2; have tN := @zG3
  have cN : ∀ {F} (n : ℕ) [n.AtLeastTwo], (OfNat.ofNat n : ℝ → ℝ) ∈ zB4 F :=
    fun n => ofNat_mem (zB4 _) n
  have sQ : ∀ d, (fun _ : ℝ => Real.sqrt d) ∈ zB4 (realQuadField d) := fun d => zDa (zGh d)
  have rd : ∀ {F} {f g h : ℝ → ℝ}, f ∈ zB4 F → g ∈ zB4 F → (∀ k ∈ Ioo (0 : ℝ) 1, g k ≠ 0) →
      (∀ k ∈ Ioo (0 : ℝ) 1, h k = f k / g k) → h ∈ zB4 F :=
    fun hf hg h0 he => zBn (zCb hf hg h0) fun k hk => (he k hk).symm
  have U0 {n} (hn : 0 < n) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zAt (zCy hk hn)).ne'
  have T0 {n} (hn : 0 < n) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zB3 (zCy hk hn)).ne'
  have u0 (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zAt (zA9 hk)).ne'
  have t0 (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zB3 (zA9 hk)).ne'
  have hI {p q : ℝ} (hp : 0 < p) (pq : p < q) (k) (hk : k ∈ Ioo (0 : ℝ) 1) :
      0 < p * ellipticK k / q ∧ p * ellipticK k / q < ellipticK k :=
    ⟨div_pos (mul_pos hp (zB0 hk)) (hp.trans pq),
      (div_lt_iff₀ (hp.trans pq)).mpr (by nlinarith [zB0 hk])⟩
  have I1 {q : ℝ} (hq : 1 < q) (k) (hk : k ∈ Ioo (0 : ℝ) 1) :
      0 < ellipticK k / q ∧ ellipticK k / q < ellipticK k := by
    simpa only [one_mul] using hI zero_lt_one hq k hk
  have cI {u : ℝ → ℝ} (hu : ∀ k ∈ Ioo (0 : ℝ) 1, 0 < u k ∧ u k < ellipticK k) (k)
      (hk : k ∈ Ioo (0 : ℝ) 1) := (zAh hk (hu k hk).1 (hu k hk).2).2.ne'
  have mc {F} {r n : ℕ} {u : ℝ → ℝ} {f : ℝ → ℝ → ℝ} (h : (fun k => f (u k) k) ∈ zB4 F)
      (e : ∀ k, u k = (r : ℝ) * ellipticK k / (n : ℝ) := by intro; push_cast; ring) :
      (fun k => f ((r : ℝ) * ellipticK k / (n : ℝ)) k) ∈ zB4 F :=
    zBn h fun k _ => congrArg (f · k) (e k)
  have mb {F f} (h : f ∈ zB4 ⊥) : f ∈ zB4 F := zF0 h
  have m2 {f} (h : f ∈ zB4 (realQuadField 2)) : f ∈ zB4 realBiquadField23 := zCu zFn h
  have m3 {f} (h : f ∈ zB4 (realQuadField 3)) : f ∈ zB4 realBiquadField23 := zCu zDy h
  have kP : ∀ {F}, (fun k => Real.sqrt (1 - k ^ 2)) ∈ zB4 F := mb zFh
  have kS : ∀ {F}, (fun k => k ^ 2) ∈ zB4 F := mb zFj
  have df {F} {r n : ℕ} {u : ℝ → ℝ} (du : (fun k => jacobiDn (u k) k) ∈ zB4 F)
      (uv : ∀ k, (r : ℝ) * ellipticK k / (n : ℝ) = ellipticK k - u k := by
        intro; push_cast; ring) :
      (fun k => jacobiDn ((r : ℝ) * ellipticK k / (n : ℝ)) k) ∈ zB4 F :=
    rd kP du (fun k hk => (zA5 hk _).2.2.1.ne')
      fun k hk => by rw [uv k, (zCm hk _).2.2]
  have tf {F} {r n : ℕ} {u : ℝ → ℝ} (tu : (fun k => jacobiSc (u k) k) ∈ zB4 F)
      (uI : ∀ k ∈ Ioo (0 : ℝ) 1, 0 < u k ∧ u k < ellipticK k)
      (uv : ∀ k, (r : ℝ) * ellipticK k / (n : ℝ) = ellipticK k - u k := by
        intro; push_cast; ring) :
      (fun k => jacobiSc ((r : ℝ) * ellipticK k / (n : ℝ)) k) ∈ zB4 F :=
    rd (one_mem _) (mul_mem kP tu) (fun k hk => by
      rcases zAh hk (uI k hk).1 (uI k hk).2 with ⟨hs, hc⟩
      rw [Pi.mul_apply, (zA5 hk _).2.2.2.2.2]
      exact mul_ne_zero (zG8 hk).ne' (div_pos hs hc).ne')
      fun k hk => by
        rcases zAh hk (uI k hk).1 (uI k hk).2 with ⟨hs, hc⟩
        rw [uv k, (zA5 hk _).2.2.2.2.2, (zCm hk _).1,
          (zCm hk _).2.1, div_div_div_cancel_right₀ (zA5 hk _).2.2.1.ne']
        simp only [Pi.one_apply, Pi.mul_apply]; rw [(zA5 hk (u k)).2.2.2.2.2]
        field_simp [hs.ne', hc.ne', (zG8 hk).ne']
  have r2 := mul_mem (sQ 2) (uN _ zero_lt_two)
  have n2 : ∀ k ∈ Ioo (0 : ℝ) 1, Real.sqrt 2 * thetaNull00 (ellipticNome k ^ 2) ≠ 0 :=
    fun k hk => mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (U0 zero_lt_two k hk)
  have l7 := rd (u1 _) r2 n2 fun _ hk => (zD4 hk).1
  have l6 := rd (t1 _) r2 n2 fun _ hk => (zD4 hk).2.1
  have l5 := rd (t1 ⊥) (u1 ⊥) u0 fun _ hk => (zD4 hk).2.2.1
  have l4 := rd (u1 ⊥) (t1 ⊥) t0 fun _ hk => (zD4 hk).2.2.2
  have l3 := rd (mul_mem (cN 2) (pow_mem (u1 ⊥) 2))
    (add_mem (mul_mem (cN 3) (pow_mem (uN ⊥ (Nat.succ_pos 2)) 2)) (pow_mem (u1 ⊥) 2))
    (fun _ hk => (zDn hk).1.ne') fun _ hk => (zDn hk).2.2.1
  have v0 := rd (mul_mem (mul_mem (mul_mem (cN 2) (sQ 3)) (t1 _)) (tN _ (Nat.succ_pos 2)))
    (add_mem (mul_mem (cN 3) (pow_mem (tN _ (Nat.succ_pos 2)) 2)) (pow_mem (t1 _) 2))
    (fun _ hk => (zDn hk).2.1.ne') fun _ hk => (zDn hk).2.2.2.2.2.2.1
  have v9 := rd (mul_mem (t1 ⊥) (tN ⊥ (Nat.succ_pos 2)))
    (mul_mem (tN ⊥ zero_lt_two) (tN ⊥ (Nat.succ_pos 5)))
    (fun k hk => mul_ne_zero (T0 zero_lt_two k hk) (T0 (Nat.succ_pos 5) k hk))
    fun _ hk => (zDn hk).2.2.2.2.2.2.2.2.1
  have v8 : (fun k => jacobiSn (2 * ellipticK k / 3) k) ∈ zB4 _ := rd v0 (mb v9)
    (fun k hk => (zA5 hk _).2.2.1.ne') fun k hk => by
      rw [show 2 * ellipticK k / 3 = ellipticK k - ellipticK k / 3 by ring, (zCm hk _).1]
  have v7 := rd (mb l3) v0 (cI (I1 (by norm_num))) fun k hk => (zA5 hk _).2.2.2.2.2
  have g1 : _ ∈ zB4 (realQuadField 2) := sub_mem (u1 _) (t1 _)
  have g2 := mul_mem (sQ 2) (sub_mem (uN _ zero_lt_two) (tN _ zero_lt_two))
  have hα := sub_mem g1 g2; have hβ := add_mem g1 g2
  have v6 := rd (mul_mem (t1 _) hβ) (mul_mem (u1 _) hα)
    (fun k hk => mul_ne_zero (u0 k hk) (zEd hk).1.ne')
    fun _ hk => (zEd hk).2.2.1
  have v5 := rd (mul_mem (sub_mem r2 (t1 _)) hα) (mul_mem (t1 _) hβ)
    (fun k hk => mul_ne_zero (t0 k hk) (zEd hk).2.1.ne')
    fun _ hk => (zEd hk).2.2.2.2.1
  have hx : _ ∈ zB4 (realQuadField 5) :=
    zCb (mul_mem (sQ 5) (tN _ (Nat.succ_pos 4))) (t1 _) t0
  have hy : _ ∈ zB4 (realQuadField 5) :=
    zCb (mul_mem (sQ 5) (uN _ (Nat.succ_pos 4))) (u1 _) u0
  have hD : _ ∈ zB4 (realQuadField 5) := sub_mem (zCb
    (mul_mem (cN 5) (pow_mem (tN (realQuadField 5) (Nat.succ_pos 9)) 2))
    (zEv (tN _ zero_lt_two) 2) fun k hk => pow_ne_zero 2 (T0 zero_lt_two k hk)) (one_mem _)
  have xm := sub_mem hx (one_mem _); have xp := add_mem hx (one_mem _)
  have v4 := rd xm hD (fun _ hk => (zD0 hk).1.ne') fun _ hk => (zD0 hk).2.2.2.1
  have v3 := rd xp hD (fun _ hk => (zD0 hk).1.ne') fun _ hk => (zD0 hk).2.2.2.2.1
  have o0 := rd (add_mem hy (one_mem _)) xp
    (fun _ hk => (add_pos (one_pos.trans (zD0 hk).2.1) one_pos).ne')
    fun _ hk => (zD0 hk).2.2.2.2.2.2.2.2.1
  have o9 := rd (sub_mem hy (one_mem _)) xm
    (fun _ hk => sub_ne_zero.mpr (zD0 hk).2.1.ne')
    fun _ hk => (zD0 hk).2.2.2.2.2.2.2.2.2.2
  have m6 := sub_mem (one_mem _) (mul_mem (mul_mem kS (pow_mem (m2 l7) 2)) (pow_mem (mb l3) 2))
  have a6 := mul_mem (mul_mem (m2 l7) (m3 v0)) (mb v9)
  have b6 := mul_mem (mul_mem (m2 l6) (mb l5)) (mb l3)
  have o8 : (fun k => jacobiSn (ellipticK k / 6) k) ∈ zB4 _ := rd (sub_mem a6 b6) m6
    (fun k hk => (zAj hk _ _).1.ne') fun k hk => by
      have hn := zCz hk (ellipticK k / 3)
      rw [show ellipticK k / 6 = ellipticK k / 2 + -(ellipticK k / 3) by ring,
        (zAj hk _ _).2.1, hn.1, hn.2.1, hn.2.2, neg_sq]
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply]; ring
  have o7 : (fun k => jacobiSn (5 * ellipticK k / 6) k) ∈ zB4 _ := rd (add_mem a6 b6) m6
    (fun k hk => (zAj hk _ _).1.ne') fun k hk => by
      rw [show 5 * ellipticK k / 6 = ellipticK k / 2 + ellipticK k / 3 by ring,
        (zAj hk _ _).2.1]; rfl
  have o4 : _ ∈ zB4 (realQuadField 3) := mul_mem (cN 2) (pow_mem (uN _ zero_lt_two) 2)
  have m0 : ∀ k ∈ Ioo (0 : ℝ) 1, (2 : ℝ) * thetaNull00 (ellipticNome k ^ 2) ^ 2 ≠ 0 :=
    fun k hk => mul_ne_zero (by norm_num) (pow_ne_zero 2 (U0 zero_lt_two k hk))
  have q2 : (fun k => jacobiSn (ellipticK k / 2) k ^ 2) ∈ zB4 _ := rd (pow_mem (u1 _) 2) o4 m0
    fun _ hk => by rw [(zD4 hk).1, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; rfl
  have f2 : (fun k => jacobiSn (ellipticK k / 2) k * jacobiCn (ellipticK k / 2) k) ∈ zB4 _ :=
    rd (mul_mem (u1 _) (t1 _)) o4 m0 fun _ hk => by
      rw [(zD4 hk).1, (zD4 hk).2.1, div_mul_div_comm, ← sq, mul_pow,
        Real.sq_sqrt (by norm_num)]; rfl
  have o6 : (fun k => jacobiDn (ellipticK k / 6) k) ∈ zB4 (realQuadField 3) := zBn
    (zGk q2 f2 (mb l5) (mb l3) v0 (mb v9)).1
    fun k _ => congrArg (jacobiDn · k) (by ring)
  have tS {F p} (a q : ℝ) (hF : realQuadField 3 ≤ F)
      (ht : (fun k => jacobiSc (ellipticK k / p) k) ∈ zB4 F)
      (hd : (fun k => jacobiDn (ellipticK k / p) k) ∈ zB4 F)
      (hp : 1 < p) (ha : 0 < a) (hq : a < q) (he : ∀ K : ℝ, K / p + K / 3 = a * K / q) :
      (fun k => jacobiSc (a * ellipticK k / q) k) ∈ zB4 F :=
    zBn (zGj ht hd (mb l3) (zCu hF v0) (mb v9) (cI (I1 hp))
      fun k hk => by rw [he]; exact cI (hI ha hq) k hk)
      fun k _ => congrArg (jacobiSc · k) (he _)
  have o5 := tS 5 6 le_rfl (mb l4) (mb l5) (by norm_num) (by norm_num) (by norm_num)
    fun _ => by ring
  have q4 : (fun k => jacobiSn (ellipticK k / 4) k ^ 2) ∈ zB4 _ :=
    rd (sub_mem (one_mem _) (pow_mem v6 2)) kS (fun _ hk => pow_ne_zero 2 hk.1.ne')
      fun k hk => (eq_div_iff (pow_ne_zero 2 hk.1.ne')).mpr (by
        simp only [Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
        linear_combination (zA5 hk (ellipticK k / 4)).2.1)
  have f4 : (fun k => jacobiSn (ellipticK k / 4) k * jacobiCn (ellipticK k / 4) k) ∈ zB4 _ :=
    rd (mul_mem l7 (sub_mem (one_mem _) (mul_mem kS (pow_mem q4 2))))
      (mul_mem (cN 2) v6) (fun k hk => mul_ne_zero (by norm_num) (zA5 hk _).2.2.1.ne')
      fun k hk => by
        have ha := zAj hk (ellipticK k / 4) (ellipticK k / 4); have hs := ha.2.1
        rw [show ellipticK k / 4 + ellipticK k / 4 = ellipticK k / 2 by ring] at hs
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
        change _ = _ / (2 * jacobiDn (ellipticK k / 4) k)
        rw [eq_div_iff (mul_ne_zero (by norm_num) (zA5 hk _).2.2.1.ne'), hs,
          sq (jacobiSn _ k ^ 2), ← mul_assoc (k ^ 2), div_mul_cancel₀ _ ha.1.ne']; ring
  rcases zGk (m2 q4) (m2 f4) (m2 v6) (mb l3) (m3 v0) (mb v9) with ⟨y1', y7'⟩
  have y1 : (fun k => jacobiDn (ellipticK k / 12) k) ∈ zB4 realBiquadField23 :=
    zBn y1' fun k hk => by
      rw [show ellipticK k / 4 - ellipticK k / 3 = -(ellipticK k / 12) by ring, (zCz hk _).2.2]
  have y7 : (fun k => jacobiDn (7 * ellipticK k / 12) k) ∈ zB4 realBiquadField23 :=
    zBn y7' fun k _ => congrArg (jacobiDn · k) (by ring)
  have z7 := tS 7 12 zDy (m2 v5) (m2 v6) (by norm_num) (by norm_num) (by norm_num)
    fun _ => by ring
  have o1 : (fun k => jacobiSc (ellipticK k / 12) k) ∈ zB4 realBiquadField23 := zBn
    (neg_mem (zGj (v := fun k => -(ellipticK k / 3)) (m2 v5) (m2 v6)
      (zBn (neg_mem (mb l3)) fun k hk => (zCz hk _).1.symm)
      (zBn (m3 v0) fun k hk => (zCz hk _).2.1.symm)
      (zBn (mb v9) fun k hk => (zCz hk _).2.2.symm) (cI (I1 (by norm_num)))
      fun k hk => by rw [show ellipticK k / 4 + -(ellipticK k / 3) = -(ellipticK k / 12) by ring,
                       (zCz hk _).2.1]; exact cI (I1 (by norm_num)) k hk))
    fun k hk => by
      have hn := zCz hk (ellipticK k / 12); rw [Pi.neg_apply]
      rw [show ellipticK k / 4 + -(ellipticK k / 3) = -(ellipticK k / 12) by ring,
        (zA5 hk _).2.2.2.2.2, hn.1, hn.2.1, (zA5 hk _).2.2.2.2.2]; ring
  have nD {r n p : ℕ} (c : Nat.Coprime r n) (_ : 1 < p) (h : p ∣ n) : r % p ≠ 0 := fun d => by
    have := Nat.le_of_dvd one_pos (c.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero d) h); omega
  have k6 {r} (_ : 0 < r) (_ : r < 6) (c : Nat.Coprime r 6) : r = 1 ∨ r = 5 := by
    have := nD c one_lt_two ⟨3, rfl⟩; have := nD c (by omega : 1 < 3) ⟨2, rfl⟩; omega
  have k9 {r} (_ : 0 < r) (_ : r < 12) (c : Nat.Coprime r 12) : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 := by
    have := nD c one_lt_two ⟨6, rfl⟩; have := nD c (by omega : 1 < 3) ⟨4, rfl⟩; omega
  have dR : ∀ {r n : ℕ}, 0 < r → r < n → Nat.Coprime r n → 2 ≤ n → IsAdmissibleDn n →
      (fun k => jacobiDn ((r : ℝ) * ellipticK k / (n : ℝ)) k) ∈
        zB4 (JacobiFunc.dn.minCoeffField (r : ℤ) n) := by
    rintro r n hr0 rb rC _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · omega
    · obtain rfl : r = 1 := by omega
      exact mc l5
    · rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl; exacts [mc v9, df v9]
    · have := nD rC one_lt_two ⟨2, rfl⟩
      rcases (show r = 1 ∨ r = 3 by omega) with rfl | rfl; exacts [mc v6, df v6]
    · rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
      exacts [df o9, mc o0, df o0, mc o9]
    · rcases k6 hr0 rb rC with rfl | rfl; exacts [mc o6, df o6]
    · rcases k9 hr0 rb rC with rfl | rfl | rfl | rfl; exacts [mc y1, df y7, mc y7, df y1]
  have sR : ∀ {r n : ℕ}, 0 < r → r < n → Nat.Coprime r n → 2 ≤ n → IsAdmissibleSn (r : ℤ) n →
      (fun k => jacobiSn ((r : ℝ) * ellipticK k / (n : ℝ)) k) ∈
        zB4 (JacobiFunc.sn.minCoeffField (r : ℤ) n) := by
    rintro r n hr0 rb rC _ (rfl | rfl | rfl | rfl | ⟨rfl, ho⟩)
    · omega
    · obtain rfl : r = 1 := by omega
      exact mc l7
    · rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl; exacts [mc l3, mc v8]
    · rcases k6 hr0 rb rC with rfl | rfl; exacts [mc o8, mc o7]
    · have := Int.odd_iff.mp ho
      rcases (show r = 1 ∨ r = 3 by omega) with rfl | rfl; exacts [mc v4, mc v3]
  rcases zHe a hb cp with ⟨r, e8, e9, hr0, rb, rC, kp, j1, j2, kr⟩
  have ec : e8 * e9 = 1 ∨ e8 * e9 = -1 := by
    rcases j1 with rfl | rfl <;> rcases j2 with rfl | rfl <;> norm_num
  refine ⟨fun h => zBn (dR hr0 rb rC hb h) fun k hk => (kr k hk).2.2.1.symm,
    fun h => ?_, fun h => ?_, fun h => zEz j2 ?_ fun k hk => (kr k hk).2.2.2⟩
  · have hF : JacobiFunc.sn.minCoeffField (r : ℤ) b = JacobiFunc.sn.minCoeffField a b := by
      simp only [JacobiFunc.minCoeffField, kp]
    exact hF ▸ zEz j1 (sR hr0 rb rC hb
      (by simp only [IsAdmissibleSn, Int.odd_iff] at h ⊢; omega)) fun k hk => (kr k hk).1
  · set r' := b - r
    have rc : Nat.Coprime r' b := Nat.coprime_iff_gcd_eq_one.mpr (by
      rw [← Int.gcd_natCast_natCast, show (r' : ℤ) = -(r : ℤ) + 1 * (b : ℤ) by omega,
        Int.gcd_add_mul_right_left]
      simpa only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast] using rC.gcd_eq_one)
    have hm : ∃ F, IsAdmissibleSn (r' : ℤ) b ∧ IsAdmissibleDn b ∧
        JacobiFunc.sn.minCoeffField (r' : ℤ) b = F ∧ JacobiFunc.cn.minCoeffField a b = F ∧
        JacobiFunc.dn.minCoeffField (r' : ℤ) b ≤ F := by
      rcases h with rfl | rfl | rfl | rfl | ⟨rfl, he⟩
      · omega
      · exact ⟨realQuadField 2, .inr (.inl rfl), .inr (.inl rfl), rfl, rfl, bot_le⟩
      · by_cases ha : a % 2 = 0
        · exact ⟨⊥, .inr (.inr (.inl rfl)), .inr (.inr (.inl rfl)),
            if_neg (by omega : (r' : ℤ) % 2 ≠ 0), if_pos ha, le_rfl⟩
        · exact ⟨realQuadField 3, .inr (.inr (.inl rfl)), .inr (.inr (.inl rfl)),
            if_pos (by omega : (r' : ℤ) % 2 = 0), if_neg ha, bot_le⟩
      · exact ⟨realBiquadField23, .inr (.inr (.inr (.inl rfl))),
          .inr (.inr (.inr (.inr (.inr (.inl rfl))))), rfl, rfl, zDy⟩
      · have := Int.even_iff.mp he
        exact ⟨realQuadField 5, .inr (.inr (.inr (.inr ⟨rfl, Int.odd_iff.mpr (by omega)⟩))),
          .inr (.inr (.inr (.inr (.inl rfl)))), rfl, rfl, le_rfl⟩
    rcases hm with ⟨F, ms, md, es, ec', ed⟩; rw [ec']
    have hs' : _ ∈ zB4 F := es ▸ sR (by omega) (by omega) rc hb ms
    refine zEz ec (rd (mul_mem kP hs') (zCu ed (dR (by omega) (by omega) rc hb md))
      (fun k hk => (zA5 hk _).2.2.1.ne') fun k hk => ?_) fun k hk => (kr k hk).2.1
    rw [show (r : ℝ) * ellipticK k / (b : ℝ) = ellipticK k - (r' : ℝ) * ellipticK k / (b : ℝ) by
      dsimp only [r']; rw [Nat.cast_sub rb.le, sub_mul, sub_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring, (zCm hk _).2.1]; rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · obtain rfl : r = 1 := by omega
      exact mc l4
    · rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      exacts [mc v7, tf v7 (I1 (by norm_num))]
    · have := nD rC one_lt_two ⟨2, rfl⟩
      rcases (show r = 1 ∨ r = 3 by omega) with rfl | rfl
      exacts [mc v5, tf v5 (I1 (by norm_num))]
    · rcases k6 hr0 rb rC with rfl | rfl
      exacts [tf o5 (hI (by norm_num) (by norm_num)), mc o5]
    · rcases k9 hr0 rb rC with rfl | rfl | rfl | rfl
      exacts [mc o1, tf z7 (hI (by norm_num) (by norm_num)), mc z7, tf o1 (I1 (by norm_num))]

private lemma zF1 (a : ℤ) :
    let u (k : ℝ) := (a : ℝ) * ellipticK k / ((1 : ℕ) : ℝ)
    zBj ⊥ (fun k => jacobiDn (u k) k) ∧ zBj ⊥ (fun k => jacobiSn (u k) k) ∧
      zBj ⊥ (fun k => jacobiCn (u k) k) ∧ (¬ Odd a → zBj ⊥ (fun k => jacobiSc (u k) k)) := by
  intro u; have r1 := zDa (⊥ : Subfield ℝ).one_mem; have r0 := zDa (⊥ : Subfield ℝ).zero_mem
  have hsgn (m : ℤ) := zEz (neg_one_pow_eq_or ℝ m.natAbs) r1 fun _ _ => (mul_one _).symm
  have cg {f g : ℝ → ℝ} (hf : zBj ⊥ f) (h : ∀ k ∈ Ioo (0 : ℝ) 1, g k = f k) :=
    zBn hf fun k hk => (h k hk).symm
  rcases Int.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hv (k) (hk : k ∈ Ioo (0 : ℝ) 1) : jacobiSn (u k) k = 0 ∧
        jacobiCn (u k) k = (-1 : ℝ) ^ m.natAbs ∧ jacobiDn (u k) k = 1 ∧ jacobiSc (u k) k = 0 := by
      have hs := zEe hk 0 m; have h0 := zAe hk 0
      have hu : u k = 0 + 2 * (m : ℝ) * ellipticK k := by
        dsimp only [u]; rw [Nat.cast_one, div_one, hm]; push_cast; ring
      rw [(zA5 hk _).2.2.2.2.2, hu, hs.1, hs.2.1, hs.2.2.1, h0.1, h0.2.1, h0.2.2.1,
        mul_zero, mul_one, zero_div]; exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨cg r1 fun k hk => (hv k hk).2.2.1, cg r0 fun k hk => (hv k hk).1,
      cg (hsgn m) fun k hk => (hv k hk).2.1, fun _ => cg r0 fun k hk => (hv k hk).2.2.2⟩
  · have hv (k) (hk : k ∈ Ioo (0 : ℝ) 1) : jacobiSn (u k) k = (-1 : ℝ) ^ m.natAbs ∧
        jacobiCn (u k) k = 0 ∧ jacobiDn (u k) k = Real.sqrt (1 - k ^ 2) := by
      have hs := zEe hk (ellipticK k) m; have h0 := zAe hk 0
      rw [show u k = ellipticK k + 2 * (m : ℝ) * ellipticK k by
        dsimp only [u]; rw [Nat.cast_one, div_one, hm]; push_cast; ring, hs.1, hs.2.1, hs.2.2.1,
        h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, mul_one, mul_zero]; exact ⟨rfl, rfl, rfl⟩
    exact ⟨cg zFh fun k hk => (hv k hk).2.2, cg (hsgn m) fun k hk => (hv k hk).1,
      cg r0 fun k hk => (hv k hk).2.1, fun hn => (hn ⟨m, hm⟩).elim⟩

private lemma zF2 {F : Subfield ℝ} {f : ℝ → ℝ} (hf : zBj F f)
    (h0 : ∀ k ∈ Ioo (0 : ℝ) 1, f k ≠ 0) : zBj F (fun k => 1 / f k) :=
  zCb (zDa F.one_mem) hf h0

private lemma zHf {a : ℤ} {b : ℕ} (hb : 0 < b) (cp : Int.gcd a b = 1) :
    let u (k : ℝ) := (a : ℝ) * ellipticK k / (b : ℝ)
    (IsAdmissibleDn b → zBj (JacobiFunc.dn.minCoeffField a b) (fun k => jacobiDn (u k) k)) ∧
      (IsAdmissibleSn a b → zBj (JacobiFunc.sn.minCoeffField a b) (fun k => jacobiSn (u k) k)) ∧
      (IsAdmissibleCn a b → zBj (JacobiFunc.cn.minCoeffField a b) (fun k => jacobiCn (u k) k)) ∧
      (¬ (b = 1 ∧ Odd a) → IsAdmissibleSc b →
        zBj (JacobiFunc.sc.minCoeffField a b) (fun k => jacobiSc (u k) k)) := by
  by_cases b1 : b = 1
  · subst b1; rcases zF1 a with ⟨d, s, c, t⟩
    exact ⟨fun _ => d, fun _ => s, fun _ => c, fun h _ => t fun ho => h ⟨rfl, ho⟩⟩
  · rcases zEf (Nat.succ_le_of_lt (lt_of_le_of_ne hb (Ne.symm b1))) cp with ⟨d, s, c, t⟩
    exact ⟨d, s, c, fun _ => t⟩

private lemma zGm {F : Subfield ℝ} {a : ℤ} {b : ℕ} {P : Prop} (cp : Int.gcd a b = 1)
    (h : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 5 ∧ P)
    (h6 : b = 6 → realQuadField 3 ≤ F) (h5 : b = 5 → realQuadField 5 ≤ F) :
    zBj F (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨rfl, _⟩
  exacts [zF0 (zF1 a).1, zF0 ((zEf (le_refl 2) cp).1 (.inr (.inl rfl))),
    zF0 ((zEf (Nat.le_succ 2) cp).1 (.inr (.inr (.inl rfl)))),
    zCu (h6 rfl) ((zEf (Nat.le_add_right 2 4) cp).1
      (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),
    zCu (h5 rfl) ((zEf (Nat.le_add_right 2 3) cp).1 (.inr (.inr (.inr (.inr (.inl rfl))))))]

private lemma zAw :
    ∀ (g : JacobiFunc) (a : ℤ) (b : ℕ),
      0 < b → Int.gcd a b = 1 → g.HasNoPole a b → g.IsAdmissible a b →
      IsThetanullRationalOverPos (g.minCoeffField a b)
        (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) := by
  intro g a b hb cp pl am; have hc := zHf hb cp
  have hs0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zDz hk hb cp).1 h
  have hc0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zDz hk hb cp).2 h
  have hd0 (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zA5 hk ((a : ℝ) * ellipticK k / b)).2.2.1.ne'
  have ds (h : IsAdmissibleSn a b) : zBj (JacobiFunc.sn.minCoeffField a b) _ :=
    zGm cp h (by rintro rfl; exact zDy) (by rintro rfl; exact le_rfl)
  have dc (h : IsAdmissibleCn a b) : zBj (JacobiFunc.cn.minCoeffField a b) _ :=
    zGm cp h (by rintro rfl; exact zDy) (by rintro rfl; exact le_rfl)
  cases g with
  | sn => exact hc.2.1 am | ns => exact zF2 (hc.2.1 am) (hs0 pl)
  | sd => exact zCb (hc.2.1 am) (ds am) hd0
  | ds => exact zCb (ds am) (hc.2.1 am) (hs0 pl)
  | cn => exact hc.2.2.1 am | nc => exact zF2 (hc.2.2.1 am) (hc0 pl)
  | cd => exact zCb (hc.2.2.1 am) (dc am) hd0
  | dc => exact zCb (dc am) (hc.2.2.1 am) (hc0 pl)
  | dn => exact hc.1 am | nd => exact zF2 (hc.1 am) hd0
  | sc => exact zBn (hc.2.2.2 pl am) fun k hk => (zA5 hk _).2.2.2.2.2
  | cs =>
    by_cases ho : b = 1 ∧ Odd a
    · rcases ho with ⟨rfl, _⟩; exact zCb (zF1 a).2.2.1 (zF1 a).2.1 (hs0 pl)
    · exact zBn (zF2 (hc.2.2.2 ho am) fun k hk =>
        (zA5 hk _).2.2.2.2.2 ▸ div_ne_zero (hs0 pl k hk) (hc0 ho k hk)) fun k hk => by
          simp only [JacobiFunc.eval, (zA5 hk _).2.2.2.2.2, one_div_div]

private lemma zBk :
    ∀ (g : JacobiFunc) (a : ℤ) (b : ℕ),
      0 < b → Int.gcd a b = 1 → g.HasNoPole a b → IsAdmissibleDn b →
      IsThetanullRationalOverPos realTriquadField235
        (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ 2) := by
  intro g a b hb cp pl am; let u (k : ℝ) := (a : ℝ) * ellipticK k / b
  have hd : (fun k => jacobiDn (u k) k ^ 2) ∈ zB4 realTriquadField235 := pow_mem (zCu
    (zFd .dn a b)
    (zAw .dn a b hb cp trivial am)) 2
  have hs : (fun k => jacobiSn (u k) k ^ 2) ∈ zB4 realTriquadField235 := zBn
    (zCb (sub_mem (one_mem _) hd) (zCu bot_le zFj)
      fun _ hk => pow_ne_zero 2 hk.1.ne') fun k hk => (div_eq_iff (pow_ne_zero 2 hk.1.ne')).mpr
        (by simp only [Pi.sub_apply, Pi.one_apply]; linear_combination -(zA5 hk (u k)).2.1)
  have hc : (fun k => jacobiCn (u k) k ^ 2) ∈ zB4 realTriquadField235 := zBn
    (sub_mem (one_mem _) hs) fun k hk => by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [(zA5 hk (u k)).1]
  have hd0 : ∀ k ∈ Ioo (0 : ℝ) 1, jacobiDn (u k) k ^ 2 ≠ 0 :=
    fun k hk => pow_ne_zero 2 (zA5 hk _).2.2.1.ne'
  have hs0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := pow_ne_zero 2 ((zDz hk hb cp).1 h)
  have hc0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := pow_ne_zero 2 ((zDz hk hb cp).2 h)
  have hq {p q : ℝ → ℝ} (h1 : (fun k => p k ^ 2) ∈ zB4 realTriquadField235)
      (h2 : (fun k => q k ^ 2) ∈ zB4 realTriquadField235) (h0) :
      (fun k => (p k / q k) ^ 2) ∈ zB4 realTriquadField235 :=
    zBn (zCb h1 h2 h0) fun _ _ => (div_pow _ _ 2).symm
  have h1 : (fun _ => (1 : ℝ) ^ 2) ∈ zB4 realTriquadField235 := pow_mem (one_mem _) 2
  cases g with
  | sn => exact hs | cn => exact hc | dn => exact hd
  | ns => exact hq h1 hs (hs0 pl) | nc => exact hq h1 hc (hc0 pl) | nd => exact hq h1 hd hd0
  | sc => exact hq hs hc (hc0 pl) | cs => exact hq hc hs (hs0 pl) | sd => exact hq hs hd hd0
  | ds => exact hq hd hs (hs0 pl) | cd => exact hq hc hd hd0 | dc => exact hq hd hc (hc0 pl)

end

section
open Polynomial Set Finset

private noncomputable def zB8 (m : ℝ) : Polynomial ℤ →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) m

private abbrev zD3 := Polynomial (Polynomial ℤ)

private noncomputable def zE0 :
    ℕ → zD3 × zD3 ×
      zD3 × zD3
  | 0 => (0, 1, 1, 1)
  | n + 1 =>
    let (U, C9, D, W) := zE0 n; let M : zD3 := C X
    let Q := X * (1 - X) * (1 - M * X); let W9 := 1 - M * X ^ 2
    let C8 := 1 - X - X * (1 - M * X); let D8 := 1 - M * X - M * X * (1 - X)
    (U * W * C8 * D8 + C9 * D * 2 * W9, C9 * W * C8 * W9 - Q * U * D * 2 * D8,
      D * W * D8 * W9 - M * Q * U * C9 * 2 * C8, W ^ 2 * W9 ^ 2 - M * Q ^ 2 * U ^ 2 * 4)

private lemma zGn (n : ℕ) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) (u : ℝ) :
    let (U, C9, D, W) := zE0 n; let s := jacobiSn u k
    let ev := eval₂RingHom (zB8 (k ^ 2)) (s ^ 2)
    0 < ev W ∧ jacobiSn (2 * (n : ℝ) * u) k = s * jacobiCn u k * jacobiDn u k * ev U / ev W ∧
      jacobiCn (2 * (n : ℝ) * u) k = ev C9 / ev W ∧ jacobiDn (2 * (n : ℝ) * u) k = ev D / ev W := by
  have hb := zA5 hk u; set s := jacobiSn u k; set c := jacobiCn u k; set d := jacobiDn u k
  set ev := eval₂RingHom (zB8 (k ^ 2)) (s ^ 2); have hT : ev X = s ^ 2 := eval₂_X _ _
  have hM : ev (C X) = k ^ 2 := by simp only [ev, zB8, coe_eval₂RingHom, eval₂_C, eval₂_X]
  have hc2 : 1 - s ^ 2 = c ^ 2 := by linarith [hb.1]
  have hd2 : 1 - k ^ 2 * s ^ 2 = d ^ 2 := by linarith [hb.2.1]
  have dp := zAj hk u u; have h2u : 2 * u = u + u := by ring
  induction n with
  | zero =>
    have h0 := zAe hk 0
    simp only [zE0, Nat.cast_zero, mul_zero, zero_mul, map_zero, map_one, div_one,
      zero_lt_one, true_and, h0.1, h0.2.1, h0.2.2.1]
  | succ n ih =>
    rcases hn : zE0 n with ⟨U, C9, D, W⟩; rw [hn] at ih; dsimp only at ih
    rcases ih with ⟨hW, hs_n, hc_n, hd_n⟩; simp only [zE0, hn]
    simp only [show eval₂RingHom (zB8 (k ^ 2)) (s ^ 2) = ev from rfl] at hW hs_n hc_n hd_n ⊢
    set Q : zD3 := X * (1 - X) * (1 - C X * X); set W9 : zD3 := 1 - C X * X ^ 2
    set C8 : zD3 := 1 - X - X * (1 - C X * X); set D8 : zD3 := 1 - C X * X - C X * X * (1 - X)
    have hQ : ev Q = s ^ 2 * c ^ 2 * d ^ 2 := by
      simp only [Q, map_sub, map_mul, map_one, hT, hM, hc2, hd2]
    have w1 : ev W9 = 1 - k ^ 2 * s ^ 2 * s ^ 2 := by
      simp only [W9, map_sub, map_mul, map_one, map_pow, hT, hM]; ring
    have w2 : 0 < ev W9 := w1 ▸ dp.1
    have hs1 : jacobiSn (2 * u) k = 2 * s * c * d / ev W9 := by
      rw [h2u, dp.2.1, w1]; congr 1; ring
    have hc1 : jacobiCn (2 * u) k = ev C8 / ev W9 := by
      rw [h2u, dp.2.2.1, w1]; simp only [C8, map_sub, map_mul, map_one, hT, hM, hc2, hd2]
      dsimp only [s, c, d]; ring
    have hd1 : jacobiDn (2 * u) k = ev D8 / ev W9 := by
      rw [h2u, dp.2.2.2, w1]; simp only [D8, map_sub, map_mul, map_one, hT, hM, hc2, hd2]
      dsimp only [s, c, d]; ring
    have ha := zAj hk (2 * (n : ℝ) * u) (2 * u)
    have wE : ev (W ^ 2 * W9 ^ 2 - C X * Q ^ 2 * U ^ 2 * 4) = ev W ^ 2 * ev W9 ^ 2 *
        (1 - k ^ 2 * jacobiSn (2 * (n : ℝ) * u) k ^ 2 * jacobiSn (2 * u) k ^ 2) := by
      rw [hs_n, hs1, map_sub]; simp only [map_mul, map_pow, map_ofNat, hM, hQ]
      field_simp [hW.ne', w2.ne']; ring
    have ag : 2 * ((n + 1 : ℕ) : ℝ) * u = 2 * (n : ℝ) * u + 2 * u := by push_cast; ring
    have w0 := hW.ne'; have z1 := w2.ne'; have a0 := ha.1.ne'
    have D2 : ev W ^ 2 * ev W9 ^ 2 ≠ 0 := by positivity
    have eD : ev W * ev W * ev W9 * ev W9 = ev W ^ 2 * ev W9 ^ 2 := by ring
    have cl (p q r t : ℝ) (h : p * ev W * ev W9 - q = r) :
        (p / (ev W * ev W9) - q / (ev W ^ 2 * ev W9 ^ 2)) / t = r / (ev W ^ 2 * ev W9 ^ 2 * t) := by
      rw [← mul_div_mul_left _ t D2]; congr 1
      rw [mul_sub, mul_div_cancel₀ _ D2, ← h, show ev W ^ 2 * ev W9 ^ 2 * (p / (ev W * ev W9)) =
        p * ev W * ev W9 * (ev W * ev W9 / (ev W * ev W9)) by ring,
        div_self (mul_ne_zero w0 z1), mul_one]
    refine ⟨wE ▸ mul_pos (mul_pos (sq_pos_of_pos hW) (sq_pos_of_pos w2)) ha.1, ?_, ?_, ?_⟩
    · rw [ag, ha.2.1, wE, hs_n, hc_n, hd_n, hs1, hc1, hd1, map_add]; repeat rw [map_mul]
      simp only [map_ofNat]; field_simp [w0, z1, a0]
    · rw [ag, ha.2.2.1, wE, hc_n, hc1, hs_n, hd_n, hs1, hd1]; simp only [div_mul_div_comm, eD]
      exact cl _ _ _ _ (by simp only [map_sub, map_mul, map_ofNat, hQ]; ring)
    · rw [ag, ha.2.2.2, wE, hd_n, hd1, hs_n, hc_n, hs1, hc1, mul_div_assoc' (k ^ 2)]
      simp only [div_mul_div_comm, eD]
      exact cl _ _ _ _ (by simp only [map_sub, map_mul, map_ofNat, hM, hQ]; ring)

private noncomputable def zDb (p : zD3) (α β γ δ : Polynomial ℤ) :
    zD3 :=
  ∑ i ∈ range (p.natDegree + 1),
    C (p.coeff i) * (C α * X + C β) ^ i * (C γ * X + C δ) ^ (p.natDegree - i)

private lemma zF3 (p : zD3) (α β γ δ : Polynomial ℤ) {m y t : ℝ}
    (hne : p.map (zB8 m) ≠ 0) (hrt : (p.map (zB8 m)).eval t = 0)
    (hΔ : zB8 m α * zB8 m δ - zB8 m β * zB8 m γ ≠ 0)
    (hd : zB8 m γ * y + zB8 m δ ≠ 0)
    (yt : t = (zB8 m α * y + zB8 m β) / (zB8 m γ * y + zB8 m δ)) :
    (zDb p α β γ δ).map (zB8 m) ≠ 0 ∧ ((zDb p α β γ δ).map (zB8 m)).eval y = 0 := by
  set pm := p.map (zB8 m); set N := p.natDegree
  set a := zB8 m α; set b := zB8 m β; set c := zB8 m γ; set d := zB8 m δ
  have hev : ∀ z : ℝ, c * z + d ≠ 0 → ((zDb p α β γ δ).map (zB8 m)).eval z =
      (c * z + d) ^ N * pm.eval ((a * z + b) / (c * z + d)) := fun z hz => by
    rw [eval_map, zDb, eval₂_finsetSum,
      eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_self N)), mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [coeff_map, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C, eval₂_X, div_pow]
    rw [show (c * z + d) ^ N = (c * z + d) ^ i * (c * z + d) ^ (N - i) by
        rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))],
      ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (pow_ne_zero i hz)]
    dsimp only [a, b, c, d, N]; ring
  refine ⟨fun hq => ?_, by rw [hev y hd, ← yt, hrt, mul_zero]⟩
  have f1 : Set.Finite {s : ℝ | pm.eval s = 0} := pm.roots.toFinset.finite_toSet.subset
    fun _ hs => Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hs)
  have hf : Set.Finite {s : ℝ | pm.eval s = 0 ∨ c * s - a = 0} := by
    by_cases hc : c = 0
    · exact f1.subset fun _ h => h.elim id fun h2 =>
        (hΔ (by rw [hc, zero_mul] at h2; rw [hc, show a = 0 by linarith]; ring)).elim
    · exact (f1.union (Set.finite_singleton (a / c))).subset fun _ => Or.imp_right fun h => by
        rw [Set.mem_singleton_iff, eq_div_iff hc]; linarith
  rcases hf.exists_notMem with ⟨s, hs⟩; have hs2 : c * s - a ≠ 0 := fun h => hs (.inr h)
  let z := (b - d * s) / (c * s - a)
  have hcz : c * z + d = -(a * d - b * c) / (c * s - a) := by
    simp only [z]; rw [eq_div_iff hs2, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs2]; ring
  have c0 : c * z + d ≠ 0 := hcz ▸ div_ne_zero (neg_ne_zero.mpr hΔ) hs2
  have hv := hev z c0; rw [hq, eval_zero, show (a * z + b) / (c * z + d) = s by
    rw [show a * z + b = -s * (a * d - b * c) / (c * s - a) by
        simp only [z]; rw [eq_div_iff hs2, add_mul, mul_div_assoc', div_mul_cancel₀ _ hs2]; ring,
      hcz, div_div_div_cancel_right₀ hs2]; field_simp [hΔ]] at hv
  exact mul_ne_zero (pow_ne_zero N c0) (fun h => hs (.inl h)) hv.symm

private lemma zHg (g : JacobiFunc) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (cp : Int.gcd a b = 1) (pl : g.HasNoPole a b) :
    ∃ Q : zD3, ∀ k ∈ Ioo (0 : ℝ) 1, Q.map (zB8 (k ^ 2)) ≠ 0 ∧
      (Q.map (zB8 (k ^ 2))).eval (g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ 2) = 0 := by
  let ok (f : ℝ → ℝ) (Q : zD3) := ∀ k ∈ Ioo (0 : ℝ) 1,
    Q.map (zB8 (k ^ 2)) ≠ 0 ∧ (Q.map (zB8 (k ^ 2))).eval (f k) = 0
  let u (k : ℝ) := (a : ℝ) * ellipticK k / (b : ℝ)
  rcases pb : zE0 b with ⟨_, Cb, _, Wb⟩
  let pS : zD3 := Cb - C (C ((-1 : ℤ) ^ a.natAbs)) * Wb
  have hpS : ok (fun k => jacobiSn (u k) k ^ 2) pS := fun k hk => by
    have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hε : zB8 (k ^ 2) (C ((-1 : ℤ) ^ a.natAbs)) = (-1 : ℝ) ^ a.natAbs := by
      simp only [map_pow, map_neg, map_one]
    have e0 : (-1 : ℝ) ^ a.natAbs ≠ 0 := pow_ne_zero a.natAbs (by norm_num)
    refine ⟨fun h0 => ?_, ?_⟩
    · have h0s := zGn b hk (ellipticK k / (2 * (b : ℝ))); rw [pb] at h0s
      have hc := h0s.2.2.1
      rw [show 2 * (b : ℝ) * (ellipticK k / (2 * (b : ℝ))) = ellipticK k by field_simp [b0],
        (zAe hk 0).2.2.2.2.1, eq_comm, div_eq_zero_iff,
        or_iff_left h0s.1.ne'] at hc
      have he : (pS.map (zB8 (k ^ 2))).eval
          (jacobiSn (ellipticK k / (2 * (b : ℝ))) k ^ 2) = 0 := by rw [h0, eval_zero]
      rw [eval_map] at he
      simp only [pS, eval₂_sub, eval₂_mul, eval₂_C, hε, ← coe_eval₂RingHom] at he
      exact mul_ne_zero e0 h0s.1.ne' (by linarith [hc, he])
    · have hsp := zGn b hk (u k); rw [pb] at hsp; have hc := hsp.2.2.1
      rw [show 2 * (b : ℝ) * u k = 0 + 2 * (a : ℝ) * ellipticK k by
          simp only [u, zero_add]; field_simp [b0],
        (zEe hk 0 a).2.1, (zAe hk 0).2.1, mul_one,
        eq_div_iff hsp.1.ne'] at hc
      rw [eval_map]; simp only [pS, eval₂_sub, eval₂_mul, eval₂_C, hε, ← coe_eval₂RingHom]; linarith
  have hX : ∀ m : ℝ, zB8 m X = m := eval₂_X _
  have iv : ∀ {f : ℝ → ℝ} {P}, ok (fun k => f k ^ 2) P → (∀ k ∈ Ioo (0 : ℝ) 1, f k ≠ 0) →
      ok (fun k => (1 / f k) ^ 2) (zDb P 0 1 1 0) := fun hP h0 k hk =>
    zF3 _ 0 1 1 0 (hP k hk).1 (hP k hk).2 (by simp only [map_zero, map_one]; norm_num)
      (by simp only [map_zero, map_one, one_mul, add_zero, div_pow, one_pow]
          exact one_div_ne_zero (pow_ne_zero 2 (h0 k hk)))
      (by simp only [map_zero, map_one, div_pow, one_pow, zero_mul, zero_add, one_mul, add_zero,
            one_div_one_div])
  have m1 : ∀ {f : ℝ → ℝ} (δ : Polynomial ℤ), (∀ k ∈ Ioo (0 : ℝ) 1, 0 < zB8 (k ^ 2) δ ∧
      f k ^ 2 + zB8 (k ^ 2) δ * jacobiSn (u k) k ^ 2 = 1) →
      ok (fun k => f k ^ 2) (zDb pS (-1) 1 0 δ) := fun δ h k hk =>
    zF3 pS (-1) 1 0 δ (hpS k hk).1 (hpS k hk).2
      (by simp only [map_neg, map_one, map_zero]; linarith [(h k hk).1])
      (by simpa only [map_zero, zero_mul, zero_add] using (h k hk).1.ne')
      (by simp only [map_neg, map_one, map_zero, zero_mul, zero_add]
          rw [eq_div_iff (h k hk).1.ne']; linear_combination (h k hk).2)
  have rt {p q : ℝ → ℝ} {P} (γ : Polynomial ℤ) (hP : ok (fun k => p k ^ 2) P)
      (h : ∀ k ∈ Ioo (0 : ℝ) 1, q k ≠ 0 ∧ 0 ≤ zB8 (k ^ 2) γ ∧
        q k ^ 2 + zB8 (k ^ 2) γ * p k ^ 2 = 1) :
      ok (fun k => (p k / q k) ^ 2) (zDb P 1 0 γ 1) := fun k hk => by
    have hp : 0 < zB8 (k ^ 2) γ * (p k / q k) ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (h k hk).2.1 (sq_nonneg _)) one_pos
    exact zF3 _ 1 0 γ 1 (hP k hk).1 (hP k hk).2
      (by simp only [map_one, map_zero]; norm_num) (by simpa only [map_one] using hp.ne')
      (by simp only [map_one, map_zero, one_mul, add_zero, div_pow] at hp ⊢
          rw [eq_div_iff hp.ne']; field_simp [(h k hk).1]
          linear_combination p k ^ 2 * (h k hk).2.2)
  have pC := m1 1 fun k hk => ⟨by rw [map_one]; exact one_pos,
    by rw [map_one, one_mul, add_comm]; exact (zA5 hk _).1⟩
  have pD := m1 X fun k hk => ⟨by rw [hX]; exact sq_pos_of_pos hk.1,
    by rw [hX]; exact (zA5 hk _).2.1⟩
  have hd0 (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zA5 hk (u k)).2.2.1.ne'
  have hs0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zDz hk hb cp).1 h
  have hc0 (h) (k) (hk : k ∈ Ioo (0 : ℝ) 1) := (zDz hk hb cp).2 h
  have p1 := rt X hpS fun k hk => ⟨hd0 k hk, by rw [hX]; exact sq_nonneg k,
    by rw [hX]; exact (zA5 hk _).2.1⟩
  have p2 : ok (fun k => (jacobiCn (u k) k / jacobiDn (u k) k) ^ 2)
      (zDb pS (-1) 1 (-X) 1) := fun k hk => by
    have hb' := zA5 hk (u k); have hd0' := hb'.2.2.1.ne'
    have h1 : 0 < (1 - k ^ 2) / jacobiDn (u k) k ^ 2 :=
      div_pos (by nlinarith [hk.1, hk.2]) (sq_pos_of_pos hb'.2.2.1)
    have hde : -k ^ 2 * (jacobiCn (u k) k ^ 2 / jacobiDn (u k) k ^ 2) + 1 =
        (1 - k ^ 2) / jacobiDn (u k) k ^ 2 := by
      field_simp [hd0']; linear_combination hb'.2.1 - k ^ 2 * hb'.1
    exact zF3 pS (-1) 1 (-X) 1 (hpS k hk).1 (hpS k hk).2
      (by simp only [map_neg, map_one, hX]; nlinarith [hk.1, hk.2])
      (by simpa only [map_neg, map_one, hX, div_pow, hde] using h1.ne')
      (by simp only [map_neg, map_one, hX, div_pow, hde]; rw [eq_div_iff h1.ne']
          field_simp [hd0']; linear_combination hb'.1 - hb'.2.1)
  cases g with
  | sn => exact ⟨_, hpS⟩ | cn => exact ⟨_, pC⟩ | dn => exact ⟨_, pD⟩
  | sd => exact ⟨_, p1⟩ | cd => exact ⟨_, p2⟩ | nd => exact ⟨_, iv pD hd0⟩
  | ns => exact ⟨_, iv hpS (hs0 pl)⟩ | nc => exact ⟨_, iv pC (hc0 pl)⟩
  | sc => exact ⟨_, rt 1 hpS fun k hk => ⟨hc0 pl k hk, by rw [map_one]; positivity,
      by rw [map_one, one_mul, add_comm]; exact (zA5 hk _).1⟩⟩
  | cs => exact ⟨_, rt 1 pC fun k hk => ⟨hs0 pl k hk, by rw [map_one]; positivity,
      by rw [map_one, one_mul]; exact (zA5 hk _).1⟩⟩
  | ds =>
    have h := iv (f := fun k => jacobiSn (u k) k / jacobiDn (u k) k) p1
      fun k hk => div_ne_zero (hs0 pl k hk) (hd0 k hk)
    exact ⟨_, fun k hk => by simpa only [JacobiFunc.eval, one_div_div] using h k hk⟩
  | dc =>
    have h := iv (f := fun k => jacobiCn (u k) k / jacobiDn (u k) k) p2
      fun k hk => div_ne_zero (hc0 pl k hk) (hd0 k hk)
    exact ⟨_, fun k hk => by simpa only [JacobiFunc.eval, one_div_div] using h k hk⟩

private noncomputable def zF4 (B : ℕ) (c : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ j ∈ range (B + 1), MvPolynomial.C (c.coeff j) *
    (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4) ^ j * (MvPolynomial.X 0 ^ 4) ^ (B - j)

private lemma zGp {B : ℕ} {c : Polynomial ℤ} (hB : c.natDegree ≤ B)
    {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    let u1 := thetaNull00 (ellipticNome k); let t1 := thetaNull01 (ellipticNome k)
    MvPolynomial.eval₂Hom (algebraMap ℤ ℝ) ![u1, t1] (zF4 B c) =
      (u1 ^ 4) ^ B * zB8 (k ^ 2) c := by
  intro u1 t1; have hu1 : u1 ≠ 0 := (zAt (zA9 hk)).ne'
  have kq : k ^ 2 = (u1 ^ 4 - t1 ^ 4) / u1 ^ 4 := by
    have h := congrArg (· ^ 2) (zAm hk).2.1
    rw [Real.sq_sqrt (by nlinarith [hk.1, hk.2])] at h; dsimp only [u1, t1] at hu1 ⊢
    field_simp [hu1] at h ⊢; linarith
  have hev : zB8 (k ^ 2) c = ∑ j ∈ range (B + 1), (c.coeff j : ℝ) * (k ^ 2) ^ j := by
    change eval₂ (Int.castRingHom ℝ) (k ^ 2) c = _
    rw [eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hB)]; rfl
  rw [zF4, map_sum, hev, mul_sum]; refine sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, map_sub, eq_intCast, map_intCast, MvPolynomial.eval₂Hom_X',
    show (![u1, t1] : Fin 2 → ℝ) 0 = u1 from rfl, show (![u1, t1] : Fin 2 → ℝ) 1 = t1 from rfl,
    kq, div_pow]
  rw [show (u1 ^ 4) ^ B = (u1 ^ 4) ^ j * (u1 ^ 4) ^ (B - j) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))]]
  dsimp only [u1] at hu1 ⊢; field_simp [hu1]

private lemma zC0 :
    ∀ (g : JacobiFunc) (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 → g.HasNoPole a b →
      ∃ P : Polynomial (MvPolynomial (Fin 2) ℤ), (∀ k ∈ Set.Ioo (0 : ℝ) 1,
          Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
            ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P ≠ 0) ∧
        (∀ k ∈ Set.Ioo (0 : ℝ) 1, Polynomial.aeval (g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k)
            (Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
              ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P) = 0) := by
  intro g a b hb cp pl; rcases zHg g a b hb cp pl with ⟨Q, hQ⟩
  let N := Q.natDegree; let B := (range (N + 1)).sup fun i => (Q.coeff i).natDegree
  let P : Polynomial (MvPolynomial (Fin 2) ℤ) :=
    ∑ i ∈ range (N + 1), C (zF4 B (Q.coeff i)) * X ^ (2 * i)
  have hB : ∀ i ∈ range (N + 1), (Q.coeff i).natDegree ≤ B :=
    fun _ => le_sup (f := fun j => (Q.coeff j).natDegree)
  refine ⟨P, fun k hk hP => ?_, fun k hk => ?_⟩
  · have ex : ∃ i ∈ range (N + 1), (Q.map (zB8 (k ^ 2))).coeff i ≠ 0 := by
      by_contra h; push Not at h; exact (hQ k hk).1 <| Polynomial.ext fun i => by
        rw [coeff_zero]; exact if hi : i < N + 1 then h i (mem_range.mpr hi)
          else coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (by omega))
    rcases ex with ⟨i, hi, ci⟩; have cP := congrArg (·.coeff (2 * i)) hP
    rw [coeff_zero, coeff_map, show P.coeff (2 * i) = zF4 B (Q.coeff i) by
      simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [sum_eq_single i (fun j _ hj => by rw [if_neg (by omega), mul_zero]) fun h => (h hi).elim,
        if_pos rfl, mul_one], zGp (hB i hi) hk] at cP
    rw [coeff_map] at ci
    exact mul_ne_zero (pow_ne_zero B (pow_ne_zero 4
      (zAt (zA9 hk)).ne')) ci cP
  · rw [aeval_def, eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id, eval_map]
    simp only [P, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    trans (thetaNull00 (ellipticNome k) ^ 4) ^ B * (Q.map (zB8 (k ^ 2))).eval
      (g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ 2)
    · rw [eval_eq_sum_range' (natDegree_map_le.trans_lt (Nat.lt_succ_self N)), mul_sum]
      exact sum_congr rfl fun i hi => by
        rw [zGp (hB i hi) hk, coeff_map, pow_mul]; ring
    · rw [(hQ k hk).2, mul_zero]

end

section
open Filter hiding pi
open Finset hiding pi
open MvPolynomial
open Function (Injective comp_def)
open Subfield (closure_le subset_closure closure_mono)
open Set (Ioo singleton_subset_iff)
open Real (pi pi_pos pi_ne_zero sqrt sq_sqrt mul_self_sqrt sin cos cos_add_int_mul_pi
  cos_pi_div_four cos_pi_div_six cos_pi_div_five cos_pi_div_three sin_pi_div_four sin_pi_div_three
  cos_pi_sub cos_pi_div_two_sub cos_add_pi_div_two cos_two_mul cos_two_mul' sin_two_mul cos_sub
  sin_sub cos_sq' sin_sq_add_cos_sq sin_int_mul_pi sin_pi sin_neg sin_nonneg_of_nonneg_of_le_pi
  sin_eq_zero_iff cos_eq_zero_iff norm_of_nonneg norm_eq_abs)
open Complex (I I_re I_im I_sq I_ne_zero ofReal_re ofReal_im ofReal_ne_zero ofReal_injective
  ofReal_zero ofReal_one ofReal_mul ofReal_add ofReal_neg ofReal_div ofReal_pow ofReal_exp
  ofReal_intCast ofReal_sin ofReal_cos add_re add_im mul_re mul_im intCast_re intCast_im
  natCast_re natCast_im inv_re inv_im zero_re zero_im one_re sub_re div_ofReal_re log_re log_im
  normSq normSq_pos cpow_def_of_ne_zero exp exp_add exp_zero exp_ne_zero exp_log exp_mul_I
  exp_int_mul_two_pi_mul_I exp_eq_exp_iff_exists_int norm_exp_ofReal_mul_I norm_mul_exp_arg_mul_I
  norm_real continuous_ofReal continuous_re continuous_im)

private lemma zHh {n : ℕ} (N1 : ∀ m, m * m ≠ n) (q : ℚ) : (q : ℝ) ≠ sqrt n := by
  intro hq
  have B7 : q ^ 2 = n := Rat.cast_injective (by push_cast; rw [hq, sq_sqrt (Nat.cast_nonneg n)])
  have hz : q.num ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast (show (q.num : ℚ) ^ 2 = n * (q.den : ℚ) ^ 2 by
      rw [← Rat.mul_den_eq_num q, mul_pow, B7])
  have D' : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using congr_arg Int.natAbs hz
  have F2 := Nat.dvd_one.mp
    ((q.reduced.symm.pow_right 2).dvd_of_dvd_mul_left ⟨n * q.den, by linarith [sq q.den]⟩)
  rw [F2, one_pow, mul_one, sq] at D'; exact N1 q.num.natAbs D'

private lemma zHj {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 15 ∨ n = 30) (m : ℕ) : m * m ≠ n := by
  rcases lt_or_ge m 6 with hm | hm
  · interval_cases m <;> omega
  · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith

private def zDp : Subfield ℝ where
  carrier := Set.range ((↑) : ℚ → ℝ)
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by push_cast; rfl⟩
  one_mem' := ⟨1, Rat.cast_one⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by push_cast; rfl⟩
  zero_mem' := ⟨0, Rat.cast_zero⟩
  neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨-a, by push_cast; rfl⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by push_cast; rfl⟩

private lemma zDq {n : ℕ}
    (hn : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 15 ∨ n = 30) :
    sqrt n ∉ zDp := by rintro ⟨q, hq⟩; exact zHh (zHj hn) q hq

private noncomputable def zEn (K : Subfield ℝ) {d : ℕ}
    (hN' : sqrt d ∉ K) : Subfield ℝ where
  carrier := {r : ℝ | ∃ u ∈ K, ∃ v ∈ K, r = u + v * sqrt d}
  mul_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ * u₂ + d * (v₁ * v₂),
      K.add_mem (K.mul_mem hu₁ hu₂) (K.mul_mem (natCast_mem K d) (K.mul_mem hv₁ hv₂)),
      u₁ * v₂ + v₁ * u₂, K.add_mem (K.mul_mem hu₁ hv₂) (K.mul_mem hv₁ hu₂),
      by linear_combination v₁ * v₂ * mul_self_sqrt (Nat.cast_nonneg d)⟩
  one_mem' := ⟨1, K.one_mem, 0, K.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    exact ⟨u₁ + u₂, K.add_mem hu₁ hu₂, v₁ + v₂, K.add_mem hv₁ hv₂, by ring⟩
  zero_mem' := ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
  neg_mem' := by rintro _ ⟨u, hu, v, hv, rfl⟩; exact ⟨-u, K.neg_mem hu, -v, K.neg_mem hv, by ring⟩
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    by_cases hv0 : v = 0
    · exact ⟨u⁻¹, K.inv_mem hu, 0, K.zero_mem, by rw [hv0]; ring⟩
    · have hr : ∀ s : ℝ, s = 1 ∨ s = -1 → u + s * v * sqrt d ≠ 0 := fun s hs h0 => hN' (by
        have h1 : s * v ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hv0
        rw [show sqrt d = -u * (s * v)⁻¹ by rw [eq_mul_inv_iff_mul_eq₀ h1]; linarith]
        have H7 : s ∈ K := by rcases hs with rfl | rfl; exacts [K.one_mem, K.neg_mem K.one_mem]
        exact K.mul_mem (K.neg_mem hu) (K.inv_mem (K.mul_mem H7 hv)))
      have r1 : u + v * sqrt d ≠ 0 := by simpa only [one_mul] using hr 1 (.inl rfl)
      have r2 : u - v * sqrt d ≠ 0 := by
        simpa only [neg_mul, one_mul, ← sub_eq_add_neg] using hr (-1) (.inr rfl)
      set δ := u ^ 2 - d * v ^ 2
      have hδm := K.sub_mem (K.pow_mem hu 2) (K.mul_mem (natCast_mem K d) (K.pow_mem hv 2))
      have hδe : (u + v * sqrt d) * (u - v * sqrt d) = δ := by
        dsimp only [δ]; linear_combination -v ^ 2 * sq_sqrt (Nat.cast_nonneg d)
      exact ⟨u * δ⁻¹, K.mul_mem hu (K.inv_mem hδm),
        -v * δ⁻¹, K.mul_mem (K.neg_mem hv) (K.inv_mem hδm), mul_left_cancel₀ r1 (by
          rw [mul_inv_cancel₀ r1, show (u + v * sqrt d) * (u * δ⁻¹ + -v * δ⁻¹ * sqrt d) =
            (u + v * sqrt d) * (u - v * sqrt d) * δ⁻¹ by ring, hδe,
            mul_inv_cancel₀ (hδe ▸ mul_ne_zero r1 r2)])⟩

private lemma zFq {K : Subfield ℝ} {d n : ℕ} (hd : sqrt d ∉ K) (hn : sqrt n ∉ K)
    (A2 : sqrt ((d * n : ℕ)) ∉ K) : sqrt n ∉ zEn K hd := by
  rintro ⟨u, hu, v, hv, H4⟩
  have B7 : (n : ℝ) = u ^ 2 + d * v ^ 2 + 2 * u * v * sqrt d := by
    have h1 := congr_arg (· ^ 2) H4; rw [sq_sqrt (Nat.cast_nonneg n)] at h1
    linear_combination h1 + v ^ 2 * sq_sqrt (Nat.cast_nonneg d)
  have H1 : u * v = 0 := by
    by_contra B8; have h2 : 2 * u * v ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero two_ne_zero B8
    refine hd ?_
    rw [show sqrt d = ((n : ℝ) - (u ^ 2 + d * v ^ 2)) * (2 * u * v)⁻¹ by
      rw [eq_mul_inv_iff_mul_eq₀ h2]; linarith]
    exact K.mul_mem (K.sub_mem (natCast_mem K n)
      (K.add_mem (K.pow_mem hu 2) (K.mul_mem (natCast_mem K d) (K.pow_mem hv 2))))
      (K.inv_mem (K.mul_mem (K.mul_mem (by norm_num) hu) hv))
  rcases mul_eq_zero.mp H1 with rfl | rfl
  · have A0 : sqrt ((d * n : ℕ)) ^ 2 = ((d : ℝ) * v) ^ 2 := by
      rw [sq_sqrt (Nat.cast_nonneg _)]; push_cast; linear_combination (d : ℝ) * B7
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp A0 with h | h <;> rw [h] at A2
    · exact A2 (K.mul_mem (natCast_mem K d) hv)
    · exact A2 (K.neg_mem (K.mul_mem (natCast_mem K d) hv))
  · rw [zero_mul, add_zero] at H4; exact hn (H4 ▸ hu)

private lemma zBq :
    let K0 : Subfield ℝ := ⊥
    let K2 := realQuadField 2
    let K3 := realQuadField 3
    let K5 := realQuadField 5
    let K23 := realBiquadField23
    let K235 := realTriquadField235
    Real.sqrt 2 ∉ K0 ∧ Real.sqrt 3 ∉ K0 ∧ Real.sqrt 5 ∉ K0 ∧
      Real.sqrt 3 ∉ K2 ∧ Real.sqrt 2 ∉ K3 ∧ Real.sqrt 5 ∉ K23 ∧
      K0 < K2 ∧ K0 < K3 ∧ K0 < K5 ∧
      K2 < K23 ∧ K3 < K23 ∧ K23 < K235 ∧
      K2 ≠ K3 ∧ K2 ≠ K5 ∧ K3 ≠ K5 := by
  have r2 := zDq (n := 2) (by omega); have r3 := zDq (n := 3) (by omega)
  have r5 := zDq (n := 5) (by omega); have r6 := zDq (n := 6) (by omega)
  have H5 : ∀ {d : ℕ} (h : sqrt d ∉ zDp), realQuadField d ≤ zEn zDp h := fun h =>
    closure_le.mpr <| singleton_subset_iff.mpr ⟨0, zDp.zero_mem, 1, zDp.one_mem, by ring⟩
  have C9 := zFq r2 r3 r6; have H2 := zFq r2 r5 (zDq (n := 10) (by omega))
  have mq : ∀ d : ℝ, sqrt d ∈ realQuadField d := fun _ => subset_closure (Set.mem_singleton _)
  have E0 : realBiquadField23 ≤ zEn (zEn zDp r2) C9 := closure_le.mpr (by
    rintro _ (rfl | rfl)
    · exact ⟨sqrt 2, by simpa only [Nat.cast_ofNat] using H5 r2 (mq 2),
        0, (zEn zDp r2).zero_mem, by ring⟩
    · exact ⟨0, (zEn zDp r2).zero_mem, 1, (zEn zDp r2).one_mem, by push_cast; ring⟩)
  have nb : ∀ {n : ℕ}, sqrt n ∉ zDp → sqrt (n : ℝ) ∉ (⊥ : Subfield ℝ) :=
    fun hr h => hr ((bot_le : (⊥ : Subfield ℝ) ≤ zDp) h)
  have I7 : sqrt 2 ∉ (⊥ : Subfield ℝ) := by simpa only [Nat.cast_ofNat] using nb r2
  have I8 : sqrt 3 ∉ (⊥ : Subfield ℝ) := by simpa only [Nat.cast_ofNat] using nb r3
  have I9 : sqrt 5 ∉ (⊥ : Subfield ℝ) := by simpa only [Nat.cast_ofNat] using nb r5
  have I' : sqrt 3 ∉ realQuadField 2 := fun h =>
    C9 (by simpa only [Nat.cast_ofNat] using H5 r2 (by simpa only [Nat.cast_ofNat] using h))
  have H6 : sqrt 2 ∉ realQuadField 3 := fun h => zFq r3 r2 r6
    (by simpa only [Nat.cast_ofNat] using H5 r3 (by simpa only [Nat.cast_ofNat] using h))
  have B4 : sqrt 5 ∉ realBiquadField23 := fun h =>
    zFq C9 H2 (zFq r2 (zDq (n := 15) (by omega)) (zDq (n := 30) (by omega)))
      (by simpa only [Nat.cast_ofNat] using E0 h)
  have l2 : realQuadField 2 ≤ realBiquadField23 :=
    closure_mono (singleton_subset_iff.mpr (.inl rfl))
  have l3 : realQuadField 3 ≤ realBiquadField23 :=
    closure_mono (singleton_subset_iff.mpr (.inr rfl))
  have N2 : realBiquadField23 ≤ realTriquadField235 :=
    closure_mono (by rintro _ (rfl | rfl); exacts [.inl rfl, .inr (.inl rfl)])
  have lt' : ∀ {A B : Subfield ℝ} {x : ℝ}, A ≤ B → x ∈ B → x ∉ A → A < B :=
    fun E1 hx hn => lt_of_le_not_ge E1 fun h => hn (h hx)
  exact ⟨I7, I8, I9, I', H6, B4, lt' bot_le (mq 2) I7, lt' bot_le (mq 3) I8,
    lt' bot_le (mq 5) I9, lt' l2 (l3 (mq 3)) I', lt' l3 (l2 (mq 2)) H6,
    lt' N2 (subset_closure (.inr (.inr rfl))) B4,
    fun h => H6 (h ▸ mq 2), fun h => B4 (l2 (h.symm ▸ mq 5)), fun h => B4 (l3 (h.symm ▸ mq 5))⟩

private def zFr (F : Subfield ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ r, c r ∈ F) ∧ ∀ q : ℝ, |q| < 1 → HasSum (fun r => c r * q ^ r) (h q)

private lemma zFs {c : ℕ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ q, |q| < 1 → HasSum (fun r => c r * q ^ r) (h q)) {q : ℝ} (hq : |q| < 1) :
    Summable (fun r => ‖c r * q ^ r‖) := by
  set s : ℝ := (|q| + 1) / 2; have A6 : 0 < s := by dsimp only [s]; linarith [abs_nonneg q]
  have ht : Tendsto (fun r => ‖c r * s ^ r‖) atTop (nhds 0) := by
    simpa only [norm_zero] using
      (hc s (by rw [abs_of_pos A6]; dsimp only [s]; linarith)).summable.tendsto_atTop_zero.norm
  refine (summable_geometric_of_lt_one (div_nonneg (abs_nonneg q) A6.le)
    ((div_lt_one A6).mpr (by dsimp only [s]; linarith))).of_norm_bounded_eventually
    (Nat.cofinite_eq_atTop ▸ ?_)
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with r hr
  rw [norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow, norm_eq_abs]
  rw [norm_mul, norm_pow, norm_of_nonneg A6.le] at hr
  calc ‖c r‖ * |q| ^ r = ‖c r‖ * s ^ r * (|q| / s) ^ r := by
        rw [div_pow |q| s, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero r A6.ne')]
    _ ≤ 1 * (|q| / s) ^ r :=
        mul_le_mul_of_nonneg_right hr (pow_nonneg (div_nonneg (abs_nonneg q) A6.le) r)
    _ = (|q| / s) ^ r := one_mul _

private lemma zHk {F : Subfield ℝ} {h₁ h₂ : ℝ → ℝ}
    (g₁ : zFr F h₁) (g₂ : zFr F h₂) : zFr F (fun q => h₁ q * h₂ q) := by
  obtain ⟨c₁, f₁, s₁⟩ := g₁; obtain ⟨c₂, f₂, s₂⟩ := g₂
  refine ⟨fun r => ∑ p ∈ antidiagonal r, c₁ p.1 * c₂ p.2,
    fun r => F.sum_mem fun p _ => F.mul_mem (f₁ p.1) (f₂ p.2), fun q hq => ?_⟩
  have n₁ := zFs s₁ hq; have n₂ := zFs s₂ hq
  have ht : (fun r => (∑ p ∈ antidiagonal r, c₁ p.1 * c₂ p.2) * q ^ r) =
      fun r => ∑ p ∈ antidiagonal r, (c₁ p.1 * q ^ p.1) * (c₂ p.2 * q ^ p.2) := funext fun r => by
    rw [sum_mul]; exact sum_congr rfl fun p hp => by rw [← mem_antidiagonal.mp hp, pow_add]; ring
  rw [ht]; dsimp only []; rw [← (s₁ q hq).tsum_eq, ← (s₂ q hq).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n₁ n₂]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n₁ n₂).of_norm.hasSum

private lemma zGq (F : Subfield ℝ) {d : ℕ} (hd : 0 < d) (s : ℝ)
    (hs1 : |s| = 1) (hsF : s ∈ F) :
    zFr F (fun q => 1 + 2 * ∑' n : ℕ, s ^ (n + 1) * (q ^ d) ^ ((n + 1) ^ 2)) := by
  let c : ℕ → ℝ := fun r =>
    if r = 0 then 1 else if d * Nat.sqrt (r / d) ^ 2 = r then 2 * s ^ Nat.sqrt (r / d) else 0
  refine ⟨c, fun r => by
    dsimp only [c]; split_ifs
    · exact F.one_mem
    · exact F.mul_mem (by norm_num) (F.pow_mem hsF _)
    · exact F.zero_mem, fun q hq => ?_⟩
  have J0 : |q ^ d| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq hd.ne'
  let f : ℕ → ℕ := fun n => d * (n + 1) ^ 2
  have F3 : ∀ n, f n - 1 + 1 = f n := fun n =>
    Nat.sub_add_cancel (Nat.mul_pos hd (pow_pos (Nat.succ_pos n) 2))
  have N3 : Injective (fun n => f n - 1) := fun a b h => by
    dsimp only [] at h; have hf : f a = f b := by rw [← F3 a, ← F3 b, h]
    have : (a + 1) * (a + 1) = (b + 1) * (b + 1) := by
      simpa only [f, sq] using Nat.eq_of_mul_eq_mul_left hd hf
    nlinarith
  have A3 : Summable (fun n : ℕ => s ^ (n + 1) * (q ^ d) ^ ((n + 1) ^ 2)) :=
    (summable_geometric_of_lt_one (abs_nonneg _) J0).of_norm_bounded fun n => by
      rw [norm_eq_abs, abs_mul, abs_pow, hs1, one_pow, one_mul, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg _) J0.le (by nlinarith)
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, c, ite_true, pow_zero, mul_one, add_sub_cancel_left]
  refine (N3.hasSum_iff fun r hr => ?_).mp ?_
  · rw [if_neg (Nat.succ_ne_zero r)]; split_ifs with F4
    · exfalso; set m := Nat.sqrt ((r + 1) / d)
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0] at F4; omega
      exact hr ⟨m - 1, Nat.succ_inj.mp
        ((F3 (m - 1)).trans (by dsimp only [f]; rw [Nat.sub_add_cancel hm, F4]))⟩
    · exact zero_mul _
  · have he : ((fun r => (if r + 1 = 0 then 1 else if d * Nat.sqrt ((r + 1) / d) ^ 2 = r + 1
        then 2 * s ^ Nat.sqrt ((r + 1) / d) else 0) * q ^ (r + 1)) ∘ fun n => f n - 1) =
        fun n => 2 * (s ^ (n + 1) * (q ^ d) ^ ((n + 1) ^ 2)) := funext fun n => by
      dsimp only [comp_def]; rw [F3 n]
      have B7 : Nat.sqrt (f n / d) = n + 1 := by rw [Nat.mul_div_cancel_left _ hd, sq, Nat.sqrt_eq]
      rw [if_neg (Nat.mul_ne_zero hd.ne' (by positivity)), if_pos (by rw [B7]), B7]
      dsimp only [f]; rw [pow_mul]; ring
    rw [he]; exact A3.hasSum.mul_left 2

private lemma zGr {F : Subfield ℝ} {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, 0 < d j)
    (P : MvPolynomial (Fin m ⊕ Fin m) F) :
    ∃ h, zFr F h ∧ ∀ q, |q| < 1 → h q = eval₂ F.subtype
      (Sum.elim (fun j => thetaNull00 (q ^ d j)) (fun j => thetaNull01 (q ^ d j))) P := by
  induction P using MvPolynomial.induction_on with
  | C x =>
      refine ⟨fun _ => x, ⟨fun r => if r = 0 then (x : ℝ) else 0,
        fun r => by dsimp only []; split_ifs; exacts [x.2, F.zero_mem], fun q _ => ?_⟩,
        fun _ _ => by simp only [eval₂_C, Subfield.coe_subtype]⟩
      have he : (fun r : ℕ => (if r = 0 then (x : ℝ) else 0) * q ^ r) =
          fun r => if r = 0 then (x : ℝ) else 0 := funext fun r => by
        by_cases hr : r = 0
        · rw [if_pos hr, hr, pow_zero, mul_one]
        · rw [if_neg hr, zero_mul]
      rw [he]; exact hasSum_ite_eq 0 (x : ℝ)
  | add p₁ p₂ i₁ i₂ =>
      obtain ⟨h₁, ⟨c₁, f₁, s₁⟩, e₁⟩ := i₁; obtain ⟨h₂, ⟨c₂, f₂, s₂⟩, e₂⟩ := i₂
      exact ⟨fun q => h₁ q + h₂ q, ⟨fun r => c₁ r + c₂ r, fun r => F.add_mem (f₁ r) (f₂ r),
        fun q hq => by simpa only [add_mul] using (s₁ q hq).add (s₂ q hq)⟩,
        fun q hq => by dsimp only []; rw [eval₂_add, e₁ q hq, e₂ q hq]⟩
  | mul_X p i ih =>
      obtain ⟨h₁, g₁, e₁⟩ := ih
      have D5 : ∀ (j : Fin m) {q : ℝ}, |q| < 1 → |q ^ d j| < 1 := fun j {q} hq => by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (hd j).ne'
      rcases i with j | j
      · exact ⟨_, zHk g₁ (zGq F (hd j) 1 (by norm_num) F.one_mem), fun q hq => by
          simp only [eval₂_mul, eval₂_X, Sum.elim_inl, ← e₁ q hq, zBc (D5 j hq),
            one_pow, one_mul]⟩
      · exact ⟨_, zHk g₁ (zGq F (hd j) (-1) (by norm_num)
          (F.neg_mem F.one_mem)), fun q hq => by
          simp only [eval₂_mul, eval₂_X, Sum.elim_inr, ← e₁ q hq, zBx (D5 j hq)]⟩

private lemma zEg {c : ℕ → ℝ} {h : ℝ → ℝ}
    (hc : ∀ q, |q| < 1 → HasSum (fun r => c r * q ^ r) (h q)) (N : ℕ) :
    (∀ q, |q| < 1 → (∀ r < N, c r = 0) → h q = q ^ N * ∑' k, c (k + N) * q ^ k) ∧
    (∀ q, |q| < 1 → (∑' k, c (k + N) * q ^ k) = c N + q * ∑' k, c (k + (N + 1)) * q ^ k) ∧
    Tendsto (fun q : ℝ => ∑' k, c (k + N) * q ^ k) (nhds 0) (nhds (c N)) := by
  have H7 : ∀ q, |q| < 1 → Summable (fun k => c (k + N) * q ^ k) := fun q hq => by
    by_cases h0 : q = 0
    · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
        rw [h0, zero_pow fun e => hk (mem_singleton.mpr e), mul_zero]
    · refine (((hc q hq).summable.comp_injective (add_left_injective N)).mul_left
        ((q ^ N)⁻¹)).congr fun k => ?_
      simp only [comp_def, pow_add]; have hN := pow_ne_zero N h0; field_simp [hN]
  have hS : ∀ q, |q| < 1 →
      (∑' k, c (k + N) * q ^ k) = c N + q * ∑' k, c (k + (N + 1)) * q ^ k := fun q hq => by
    rw [← (H7 q hq).sum_add_tsum_nat_add 1, sum_range_one, zero_add, pow_zero, mul_one,
      ← tsum_mul_left]
    exact congr_arg (c N + ·) (tsum_congr fun k => by
      rw [show k + 1 + N = k + (N + 1) by omega, pow_succ]; ring)
  refine ⟨fun q hq hz => ?_, hS, ?_⟩
  · have A6 := (hc q hq).summable.sum_add_tsum_nat_add N
    rw [(hc q hq).tsum_eq, sum_eq_zero fun r hr => by rw [hz r (mem_range.mp hr), zero_mul],
      zero_add] at A6
    rw [← A6, ← tsum_mul_left]; exact tsum_congr fun k => by rw [pow_add]; ring
  · have J1 : Summable (fun k : ℕ => ‖c (k + (N + 1))‖ * (1 / 2 : ℝ) ^ k) := by
      refine (((zFs hc (by norm_num : |(1 / 2 : ℝ)| < 1)).comp_injective
        (add_left_injective (N + 1))).mul_left ((2 : ℝ) ^ (N + 1))).congr fun k => ?_
      dsimp only [comp_def]
      rw [norm_mul, norm_pow, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        pow_add (1 / 2 : ℝ) k (N + 1)]
      have h1 : (2 : ℝ) ^ (N + 1) * (1 / 2) ^ (N + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (‖c (k + (N + 1))‖ * (1 / 2 : ℝ) ^ k) * h1
    set B : ℝ := ∑' k, ‖c (k + (N + 1))‖ * (1 / 2 : ℝ) ^ k
    rw [← tendsto_sub_nhds_zero_iff]
    have h0 : Tendsto (fun q : ℝ => |q| * B) (nhds 0) (nhds 0) := by
      simpa only [id_eq, abs_zero, zero_mul] using (tendsto_id (x := nhds (0 : ℝ))).abs.mul_const B
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
    rw [Metric.mem_ball, dist_zero_right, norm_eq_abs] at hq
    have E1 : ∀ k, ‖c (k + (N + 1)) * q ^ k‖ ≤ ‖c (k + (N + 1))‖ * (1 / 2 : ℝ) ^ k := fun k => by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg q) (by rw [norm_eq_abs]; exact hq.le) k) (norm_nonneg _)
    have hs1 := J1.of_nonneg_of_le (fun _ => norm_nonneg _) E1
    rw [hS q (by linarith), add_sub_cancel_left, norm_mul, norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm hs1).trans (Summable.tsum_le_tsum E1 hs1 J1)) (abs_nonneg q)

private lemma zCv : Tendsto (fun y : ℝ => Real.exp (-pi * y)) atTop (nhds 0) := by
  simpa only [comp_def, neg_mul, id_eq] using Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop pi_pos tendsto_id))

private lemma zHm {F : Subfield ℝ} {f φ : ℝ → ℝ} (hR' : IsThetanullRationalOver F f)
    (hφ : ∀ y > 0, ∀ k ∈ Ioo (0 : ℝ) 1, ellipticNome k = Real.exp (-pi * y) → f k = φ y)
    {L₀ : ℝ} (C0 : Tendsto φ atTop (nhds L₀)) :
    L₀ ∈ F ∧ ∀ L₁, Tendsto (fun y => (φ y - L₀) / Real.exp (-pi * y)) atTop (nhds L₁) → L₁ ∈ F := by
  obtain ⟨m, d, P, Q, hd, ⟨k₀, hk₀, hQ₀⟩, hE⟩ := hR'
  obtain ⟨hP, ⟨cP, hPF, hcP⟩, eP⟩ := zGr d hd P
  obtain ⟨hQ, ⟨cQ, hQF, hcQ⟩, eQ⟩ := zGr d hd Q
  let q : ℝ → ℝ := fun y => Real.exp (-pi * y)
  have B9 : ∀ y > 0, |q y| < 1 := fun y hy => by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by nlinarith [pi_pos])
  have hY : ∀ y > 0, hQ (q y) * φ y = hP (q y) := fun y hy => by
    obtain ⟨k, hk, hqk⟩ := zBs hy
    have h1 := hE k hk; rw [hφ y hy k hk hqk] at h1
    rw [eQ _ (B9 y hy), eP _ (B9 y hy)]; simpa only [thetanullVec, hqk, q] using h1
  have J2 : |ellipticNome k₀| < 1 := by
    rw [abs_of_pos (zA9 hk₀).1]; exact (zA9 hk₀).2
  have N4 : ∃ n, cQ n ≠ 0 := by_contra fun h => hQ₀ <| by
    push Not at h; have hs := hcQ _ J2; simp only [h, zero_mul] at hs
    exact eQ _ J2 ▸ hs.unique hasSum_zero
  have hL' : ∀ n, cQ n ≠ 0 → ∃ r₀, cQ r₀ ≠ 0 ∧ ∀ r < r₀, cQ r = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn; by_cases hx : ∃ r < n, cQ r ≠ 0
        · obtain ⟨r, hr, B5⟩ := hx; exact ih r hr B5
        · exact ⟨n, hn, fun r hr => by_contra fun h => hx ⟨r, hr, h⟩⟩
  obtain ⟨n₀, E2⟩ := N4; obtain ⟨r₀, B', hQ'⟩ := hL' n₀ E2
  obtain ⟨D9, G7, C7⟩ := zEg hcQ r₀
  have hM' : ∀ r < r₀, cP r = 0 := fun r => by
    induction r using Nat.strong_induction_on with
    | h r ih =>
        intro hr; obtain ⟨hPsr, _, hPtr⟩ := zEg hcP r
        have N5 : Tendsto (fun y => q y ^ (r₀ - r)) atTop (nhds 0) := by
          simpa only [zero_pow (show r₀ - r ≠ 0 by omega)] using zCv.pow (r₀ - r)
        have hR : Tendsto (fun y => q y ^ (r₀ - r) * (∑' k, cQ (k + r₀) * q y ^ k) * φ y)
            atTop (nhds 0) := by
          simpa only [comp_def, zero_mul] using (N5.mul (C7.comp zCv)).mul C0
        refine tendsto_nhds_unique (hPtr.comp zCv) (hR.congr' ?_)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        set qy := q y; have h1 := hY y hy
        rw [D9 qy (B9 y hy) hQ', hPsr qy (B9 y hy) fun j hj => ih j hj (hj.trans hr)] at h1
        refine mul_left_cancel₀ (pow_ne_zero r (Real.exp_pos (-pi * y)).ne') ?_
        dsimp only [comp_def]
        rw [← h1, show qy ^ r₀ = qy ^ r * qy ^ (r₀ - r) by
          rw [← pow_add, Nat.add_sub_of_le hr.le]]; ring
  obtain ⟨G8, G9, G'⟩ := zEg hcP r₀
  have hK' : ∀ y > 0, (∑' k, cQ (k + r₀) * q y ^ k) * φ y = ∑' k, cP (k + r₀) * q y ^ k :=
    fun y hy => by
      have h1 := hY y hy; rw [D9 _ (B9 y hy) hQ', G8 _ (B9 y hy) hM'] at h1
      exact mul_left_cancel₀ (pow_ne_zero r₀ (Real.exp_pos (-pi * y)).ne') (by linarith)
  have C8 : cQ r₀ * L₀ = cP r₀ := tendsto_nhds_unique (((C7.comp zCv).mul C0).congr'
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy using hK' y hy))
    (G'.comp zCv)
  have A' : L₀ ∈ F := by
    rw [show L₀ = cP r₀ / cQ r₀ by rw [eq_div_iff B']; linarith]
    exact F.div_mem (hPF r₀) (hQF r₀)
  refine ⟨A', fun L₁ E3 => ?_⟩
  have H0 : cQ r₀ * L₁ = cP (r₀ + 1) - L₀ * cQ (r₀ + 1) := by
    refine tendsto_nhds_unique ((C7.comp zCv).mul E3)
      ((((zEg hcP (r₀ + 1)).2.2.comp zCv).sub
        (((zEg hcQ (r₀ + 1)).2.2.comp zCv).const_mul L₀)).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have J3 := hK' y hy; have sP := G9 _ (B9 y hy); have sQ := G7 _ (B9 y hy)
    dsimp only [comp_def, q] at J3 sP sQ ⊢; set qy := Real.exp (-pi * y)
    set tQ := ∑' k, cQ (k + r₀) * qy ^ k; have J4 : qy ≠ 0 := (Real.exp_pos (-pi * y)).ne'
    refine mul_left_cancel₀ J4 ?_
    have h1 : qy * (tQ * ((φ y - L₀) / qy)) = tQ * φ y - L₀ * tQ := by field_simp [J4]
    rw [h1, J3, sP, sQ, ← C8]; ring
  rw [show L₁ = (cP (r₀ + 1) - L₀ * cQ (r₀ + 1)) / cQ r₀ by rw [eq_div_iff B']; linarith]
  exact F.div_mem (F.sub_mem (hPF (r₀ + 1)) (F.mul_mem A' (hQF (r₀ + 1)))) (hQF r₀)

private lemma zEh {y : ℝ} (hy : 0 < y) : 0 < (I * (y : ℂ)).im := by
  simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, zero_mul, zero_add]; exact hy

private lemma zE5 (z τ : ℂ) : zA3 z τ = -zA1 (z + 1 / 2) τ := by
  simp only [zA3, zA1]
  rw [show (pi : ℂ) * I * τ / 4 + pi * I * (z + 1 / 2) =
      (pi * I * τ / 4 + pi * I * z) + ((pi : ℂ) / 2) * I by ring,
    exp_add (_ + _), exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

private lemma zGs {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = f 0 + f (-1) + ∑' m : ℕ, (f ((m : ℤ) + 1) + f (-((m : ℤ) + 2))) ∧
    (∑' n : ℤ, f n) = f 0 + (f 1 + f (-1)) + ∑' m : ℕ, (f ((m : ℤ) + 2) + f (-((m : ℤ) + 2))) := by
  have h1 : Summable (fun m : ℕ => f m) := hf.comp_injective Nat.cast_injective
  have h2 : Summable (fun m : ℕ => f (-((m : ℤ) + 1))) := hf.comp_injective fun _ _ h => by omega
  have s1 : Summable (fun m : ℕ => f (((m + 1 : ℕ) : ℤ))) := hf.comp_injective fun _ _ h => by omega
  have s2 : Summable (fun m : ℕ => f (((m + 2 : ℕ) : ℤ))) := hf.comp_injective fun _ _ h => by omega
  have s3 : Summable (fun m : ℕ => f (-(((m + 1 : ℕ) : ℤ) + 1))) :=
    hf.comp_injective fun _ _ h => by omega
  have b1 := tsum_of_nat_of_neg_add_one h1 h2; refine ⟨?_, ?_⟩
  · rw [b1, ← h1.sum_add_tsum_nat_add 1, ← h2.sum_add_tsum_nat_add 1, sum_range_one, sum_range_one]
    have ht := (s1.tsum_add s3).symm.trans
      (tsum_congr fun m => by push_cast; rw [show -((m : ℤ) + 1 + 1) = -(m + 2) by ring])
    simp only [Nat.cast_zero, zero_add]; rw [← ht]; ring
  · rw [b1, ← h1.sum_add_tsum_nat_add 2, ← h2.sum_add_tsum_nat_add 1, sum_range_succ,
      sum_range_one, sum_range_one]
    have ht := (s2.tsum_add s3).symm.trans
      (tsum_congr fun m => by push_cast; rw [show -((m : ℤ) + 1 + 1) = -(m + 2) by ring])
    simp only [Nat.cast_zero, Nat.cast_one, zero_add]; rw [← ht]; ring

private lemma zGt {y : ℝ} (hy : 1 ≤ y) (c : ℝ) (hc : 0 ≤ c) {g : ℕ → ℂ}
    (hbd : ∀ m, ‖g m‖ ≤ c * Real.exp (-pi * y) ^ m) : ‖∑' m, g m‖ ≤ 2 * c := by
  set q := Real.exp (-pi * y); have B2 : 0 < q := Real.exp_pos _
  have R7 : q ≤ 1 / 2 := (Real.exp_le_exp.mpr (by nlinarith [Real.two_le_pi] : -pi * y ≤ -1)).trans
    (by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)])
  have hO := (summable_geometric_of_lt_one B2.le (by linarith)).mul_left c
  have A3 := hO.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
  refine ((norm_tsum_le_tsum_norm A3).trans (Summable.tsum_le_tsum hbd A3 hO)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one B2.le (by linarith)]
  have : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith

private lemma zEp (x : ℝ) :
    Tendsto (fun y : ℝ => zA2 x (I * y)) atTop (nhds 1) ∧
    Tendsto (fun y : ℝ => (zA2 x (I * y) - 1) / (Real.exp (-pi * y) : ℂ)) atTop
      (nhds (2 * Complex.cos (2 * pi * x))) := by
  have hM : Tendsto (fun y : ℝ => (zA2 x (I * y) - 1 -
      2 * Complex.cos (2 * pi * x) * Real.exp (-pi * y)) / Real.exp (-pi * y)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using zCv.const_mul 4)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    set q := Real.exp (-pi * y); have B2 : 0 < q := Real.exp_pos _
    have A6 := (zGs
      ((summable_jacobiTheta₂_term_iff (x : ℂ) (I * y)).mpr (zEh (by linarith)))).2
    have N6 : jacobiTheta₂_term 0 (x : ℂ) (I * y) = 1 := by
      simp only [jacobiTheta₂_term, Int.cast_zero, mul_zero, zero_mul, zero_pow two_ne_zero,
        add_zero, exp_zero]
    have N7 : jacobiTheta₂_term 1 (x : ℂ) (I * y) + jacobiTheta₂_term (-1) (x : ℂ) (I * y) =
        2 * Complex.cos (2 * pi * x) * q := by
      have e1 : ∀ s : ℂ, exp (2 * pi * I * s * x + pi * I * 1 * (I * y)) =
          exp (s * (2 * pi * x * I)) * q := fun s => by
        rw [show (2 : ℂ) * pi * I * s * x + pi * I * 1 * (I * y) =
          s * (2 * pi * x * I) + ((-pi * y : ℝ) : ℂ) by
            push_cast; linear_combination (pi : ℂ) * y * I_sq, exp_add, ofReal_exp]
      simp only [jacobiTheta₂_term, Int.cast_one, Int.cast_neg, one_pow, neg_sq, e1,
        one_mul, Complex.cos, neg_mul]; ring
    have E4 : ∀ n : ℤ, ‖jacobiTheta₂_term n (x : ℂ) (I * y)‖ = q ^ (n.natAbs ^ 2) := fun n => by
      rw [norm_jacobiTheta₂_term]
      simp only [ofReal_im, mul_zero, sub_zero, mul_im, I_re, I_im, ofReal_re, one_mul, zero_add,
        q, ← Real.exp_nat_mul]
      have hz := congr_arg ((↑) : ℤ → ℝ) (Int.natAbs_sq n)
      simp only [Int.cast_pow, Int.cast_natCast] at hz; rw [Nat.cast_pow, hz]; congr 1; ring
    rw [zA2, jacobiTheta₂, A6, N6, N7, sub_sub, add_sub_cancel_left, norm_div, norm_real,
      norm_of_nonneg B2.le, div_le_iff₀ B2]
    refine (zGt hy (2 * q ^ 2) (by positivity) fun m => ?_).trans (by linarith)
    have hp : q ^ ((m + 2) ^ 2) ≤ q ^ 2 * q ^ m := by
      rw [← pow_add]; exact pow_le_pow_of_le_one B2.le
        (Real.exp_le_one_iff.mpr (by nlinarith [pi_pos])) (by nlinarith)
    refine (norm_add_le _ _).trans ?_
    rw [E4, E4, show ((m : ℤ) + 2).natAbs = m + 2 by omega,
      show (-((m : ℤ) + 2)).natAbs = m + 2 by omega]; linarith
  have hd : Tendsto (fun y : ℝ => (zA2 x (I * y) - 1) / (Real.exp (-pi * y) : ℂ)) atTop
      (nhds (2 * Complex.cos (2 * pi * x))) := by
    simpa only [zero_add] using (hM.add tendsto_const_nhds).congr fun y => by
      have h0 : (Real.exp (-pi * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      field_simp [h0]; ring
  refine ⟨?_, hd⟩
  have N8 : Tendsto (fun y => (Real.exp (-pi * y) : ℂ)) atTop (nhds 0) := by
    simpa only [comp_def, ofReal_zero] using
      (continuous_ofReal.tendsto 0).comp zCv
  simpa only [mul_zero, zero_add] using ((hd.mul N8).add tendsto_const_nhds).congr fun y => by
    rw [div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), sub_add_cancel]

private lemma zEq (x : ℝ) :
    Tendsto (fun y : ℝ => exp (pi * y / 4) * zA1 x (I * y)) atTop
      (nhds (2 * Complex.cos (pi * x))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using zCv.const_mul 4)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  set q := Real.exp (-pi * y); have B2 : 0 < q := Real.exp_pos _; let z : ℂ := x + I * y / 2
  let p : ℂ := exp (pi * y / 4) * exp (pi * I * (I * y) / 4 + pi * I * x)
  have ht : ∀ n : ℤ, p * jacobiTheta₂_term n z (I * y) =
      exp (pi * I * (2 * n + 1) * x + (-pi * y * (n ^ 2 + n))) := fun n => by
    simp only [p, z, jacobiTheta₂_term, ← exp_add]; congr 1
    linear_combination (pi : ℂ) * y * ((n : ℂ) ^ 2 + n + 1 / 4) * I_sq
  have A6 := (zGs
    (((summable_jacobiTheta₂_term_iff z (I * y)).mpr (zEh (by linarith))).mul_left p)).1
  have hl : exp (pi * y / 4) * zA1 x (I * y) = ∑' n, p * jacobiTheta₂_term n z (I * y) := by
    simp only [zA1, p, z, jacobiTheta₂, ← mul_assoc, tsum_mul_left]
  have H8 : p * jacobiTheta₂_term 0 z (I * y) + p * jacobiTheta₂_term (-1) z (I * y) =
      2 * Complex.cos (pi * x) := by
    rw [ht 0, ht (-1), Complex.cos]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
    rw [show (pi : ℂ) * I * (2 * 0 + 1) * x + -pi * y * (0 ^ 2 + 0) = pi * x * I by ring,
      show (pi : ℂ) * I * (2 * -1 + 1) * x + -pi * y * ((-1) ^ 2 + -1) = -(pi * x) * I by ring]
    ring
  have E4 : ∀ (n : ℤ) (k : ℕ), (n : ℝ) ^ 2 + n = k →
      ‖p * jacobiTheta₂_term n z (I * y)‖ = q ^ k := fun n k hnk => by
    rw [ht n, exp_add, norm_mul,
      show (pi : ℂ) * I * (2 * n + 1) * x = ((pi * (2 * (n : ℝ) + 1) * x : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I, one_mul,
      show -(pi : ℂ) * y * (n ^ 2 + n) = ((-pi * y * ((n : ℝ) ^ 2 + n) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_exp, norm_real, norm_of_nonneg (Real.exp_pos _).le, hnk]
    simp only [q, ← Real.exp_nat_mul]; congr 1; ring
  rw [hl, A6, H8, add_sub_cancel_left]
  refine (zGt hy (2 * q) (by positivity) fun m => ?_).trans (by linarith)
  have hp : q ^ ((m + 1) * (m + 2)) ≤ q * q ^ m := by
    rw [← pow_succ']; exact pow_le_pow_of_le_one B2.le
      (Real.exp_le_one_iff.mpr (by nlinarith [pi_pos])) (by nlinarith)
  refine (norm_add_le _ _).trans ?_
  rw [E4 _ ((m + 1) * (m + 2)) (by push_cast; ring),
    E4 _ ((m + 1) * (m + 2)) (by push_cast; ring)]; linarith

private noncomputable def zCw (r : ℝ) (τ : ℂ) : ℂ :=
  (zA2 0 τ / zA1 0 τ) * (zA3 (r / 2) τ / zA0 (r / 2) τ)
private noncomputable def zCx (r : ℝ) (τ : ℂ) : ℂ :=
  (zA0 0 τ / zA1 0 τ) * (zA1 (r / 2) τ / zA0 (r / 2) τ)
private noncomputable def zCh (r : ℝ) (τ : ℂ) : ℂ :=
  (zA0 0 τ / zA2 0 τ) * (zA2 (r / 2) τ / zA0 (r / 2) τ)

private noncomputable def zDf : JacobiFunc → ℝ → ℂ → ℂ
  | .sn, r, τ => zCw r τ | .cn, r, τ => zCx r τ | .dn, r, τ => zCh r τ
  | .ns, r, τ => 1 / zCw r τ | .nc, r, τ => 1 / zCx r τ | .nd, r, τ => 1 / zCh r τ
  | .sc, r, τ => zCw r τ / zCx r τ | .cs, r, τ => zCx r τ / zCw r τ
  | .sd, r, τ => zCw r τ / zCh r τ | .ds, r, τ => zCh r τ / zCw r τ
  | .cd, r, τ => zCx r τ / zCh r τ | .dc, r, τ => zCh r τ / zCx r τ

private lemma zE1 (g : JacobiFunc) {k y : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hy : 0 < y)
    (hq : ellipticNome k = Real.exp (-pi * y)) (r : ℝ) :
    ((g.eval (r * ellipticK k) k : ℝ) : ℂ) = zDf g r (I * y) := by
  obtain ⟨hs, hc, hd⟩ := zAa hk hy hq r
  cases g <;> simp only [JacobiFunc.eval, zDf, zCw, zCx, zCh,
    ofReal_div, ofReal_one, hs, hc, hd]

private lemma zHn (r : ℝ) :
    Tendsto (fun y : ℝ => (zCw r (I * y)).re) atTop (nhds (sin (pi * r / 2))) ∧
    Tendsto (fun y : ℝ => (zCx r (I * y)).re) atTop (nhds (cos (pi * r / 2))) ∧
    Tendsto (fun y : ℝ => (zCh r (I * y)).re) atTop (nhds 1) ∧
    Tendsto (fun y : ℝ => ((zCh r (I * y)).re - 1) / Real.exp (-pi * y)) atTop
      (nhds (4 * (cos (pi * r) - 1))) := by
  have J5 : ∀ x : ℝ, Tendsto (fun y : ℝ => zA0 x (I * y)) atTop (nhds 1) ∧
      Tendsto (fun y : ℝ => (zA0 x (I * y) - 1) / (Real.exp (-pi * y) : ℂ)) atTop
        (nhds (-2 * Complex.cos (2 * pi * x))) := fun x => by
    obtain ⟨h0, hd⟩ := zEp (x + 1 / 2)
    have hc : ∀ y : ℝ, zA2 ((x + 1 / 2 : ℝ) : ℂ) (I * y) = zA0 x (I * y) :=
      fun _ => by simp only [zA0, zA2]; push_cast; rfl
    rw [show 2 * Complex.cos (2 * pi * ((x + 1 / 2 : ℝ) : ℂ)) = -2 * Complex.cos (2 * pi * x) by
      push_cast; rw [show (2 : ℂ) * pi * (x + 1 / 2) = 2 * pi * x + pi by ring,
        Complex.cos_add_pi]; ring] at hd
    simp only [hc] at h0 hd; exact ⟨h0, hd⟩
  obtain ⟨a0, J6⟩ := zEp 0; obtain ⟨b0, J7⟩ := J5 0
  obtain ⟨ar, J8⟩ := zEp (r / 2); obtain ⟨br, J9⟩ := J5 (r / 2)
  have c0 := zEq 0; have cr := zEq (r / 2)
  have dr : Tendsto (fun y : ℝ => exp (pi * y / 4) * zA3 ((r : ℂ) / 2) (I * y)) atTop
      (nhds (2 * Complex.sin (pi * ((r : ℂ) / 2)))) := by
    have h := (zEq (r / 2 + 1 / 2)).neg
    rw [show -(2 * Complex.cos (pi * ((r / 2 + 1 / 2 : ℝ) : ℂ))) =
      2 * Complex.sin (pi * ((r : ℂ) / 2)) by
        push_cast; rw [show (pi : ℂ) * (r / 2 + 1 / 2) = pi * (r / 2) + pi / 2 by ring,
          Complex.cos_add_pi_div_two]; ring] at h
    exact h.congr fun y => by rw [zE5]; push_cast; ring
  simp only [ofReal_zero, mul_zero, Complex.cos_zero, mul_one] at a0 J6 b0 J7 c0
  have B5 : ((r / 2 : ℝ) : ℂ) = (r : ℂ) / 2 := by push_cast; rfl
  have N9 : (2 : ℂ) * pi * ((r : ℂ) / 2) = pi * r := by ring
  simp only [B5, N9] at ar J8 br J9 cr
  have A3 : Tendsto (fun y : ℝ => zCw r (I * y)) atTop (nhds (sin (pi * r / 2))) := by
    have h1 := (a0.div c0 two_ne_zero).mul (dr.div br one_ne_zero)
    rw [show ((1 : ℂ) / 2) * (2 * Complex.sin (pi * (r / 2)) / 1) = (sin (pi * r / 2) : ℂ) by
      rw [ofReal_sin]; push_cast; rw [mul_div_assoc (pi : ℂ)]; ring] at h1
    exact h1.congr fun y => by
      have he := exp_ne_zero ((pi : ℂ) * y / 4); simp only [Pi.div_apply, zCw]; field_simp [he]
  have A7 : Tendsto (fun y : ℝ => zCx r (I * y)) atTop (nhds (cos (pi * r / 2))) := by
    have h1 := (b0.div c0 two_ne_zero).mul (cr.div br one_ne_zero)
    rw [show ((1 : ℂ) / 2) * (2 * Complex.cos (pi * (r / 2)) / 1) = (cos (pi * r / 2) : ℂ) by
      rw [ofReal_cos]; push_cast; rw [mul_div_assoc (pi : ℂ)]; ring] at h1
    exact h1.congr fun y => by
      have he := exp_ne_zero ((pi : ℂ) * y / 4); simp only [Pi.div_apply, zCx]; field_simp [he]
  have A2 : Tendsto (fun y : ℝ => zCh r (I * y)) atTop (nhds 1) := by
    have h1 := (b0.div a0 one_ne_zero).mul (ar.div br one_ne_zero)
    simp only [div_one, mul_one] at h1; exact h1.congr fun _ => rfl
  have hD' : Tendsto (fun y : ℝ => (zCh r (I * y) - 1) / (Real.exp (-pi * y) : ℂ)) atTop
      (nhds ((4 * (cos (pi * r) - 1) : ℝ) : ℂ)) := by
    have h1 := (((J7.mul ar).add J8).sub ((J6.mul br).add J9)).div (a0.mul br) (by norm_num)
    rw [show ((-2 * 1 + 2 * Complex.cos (pi * r)) - (2 * 1 + -2 * Complex.cos (pi * r))) / (1 * 1) =
      ((4 * (cos (pi * r) - 1) : ℝ) : ℂ) by push_cast; ring] at h1
    refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have F5 : zA2 0 (I * y) ≠ 0 := by
      simpa only [ofReal_zero] using (zA6 0 (zEh hy)).1
    have N' : zA0 ((r : ℂ) / 2) (I * y) ≠ 0 :=
      B5 ▸ (zA6 (r / 2) (zEh hy)).2.1
    have hq : (Real.exp (-pi * y) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    simp only [Pi.div_apply, zCh]; field_simp [F5, N', hq]; ring
  have F6 : ∀ {f : ℝ → ℂ} {x : ℝ}, Tendsto f atTop (nhds (x : ℂ)) →
      Tendsto (fun y => (f y).re) atTop (nhds x) := fun h => by
    simpa only [comp_def, ofReal_re] using (continuous_re.tendsto _).comp h
  exact ⟨F6 A3, F6 A7, F6 (by simpa only [ofReal_one] using A2),
    (F6 hD').congr fun _ => by simp only [div_ofReal_re, sub_re, one_re]⟩

private lemma zDr {a : ℤ} {p : ℕ} (hp : 1 < p) (h : Int.gcd a p = 1) : ¬ (p : ℤ) ∣ a :=
  fun hd => by
    have := Nat.le_of_dvd zero_lt_one (h ▸ Int.ofNat_dvd.mp (Int.dvd_coe_gcd hd dvd_rfl)); omega

private lemma zDc {a : ℤ} {b d : ℕ} (h : Int.gcd a b = 1) (hd : d ∣ b) : Int.gcd a d = 1 :=
  Nat.dvd_one.mp (h ▸ Int.ofNat_dvd.mp (Int.dvd_coe_gcd (Int.gcd_dvd_left a d)
    (dvd_trans (Int.gcd_dvd_right a d) (Int.ofNat_dvd.mpr hd))))

private lemma zCp {a : ℤ} {b : ℕ} (h : Int.gcd a b = 1) (hd : 2 ∣ b) : Odd a :=
  (Int.even_or_odd a).resolve_left fun ⟨t, ht⟩ =>
    zDr (by norm_num) (zDc h hd) ⟨t, by omega⟩

private lemma zGu {x : ℤ} (hn : ¬ (3 : ℤ) ∣ x) : Int.gcd x 3 = 1 :=
  ((Nat.dvd_prime Nat.prime_three).mp (Int.ofNat_dvd.mp (Int.gcd_dvd_right x 3))).resolve_right
    fun h => hn (by have d := Int.gcd_dvd_left x 3; rwa [h] at d)

private lemma zF5 {F : Subfield ℝ} (a : ℤ) {m : ℤ} (hm : 0 < m)
    (h : cos (pi * a / m) ∈ F) : cos (pi * ((a % m : ℤ) : ℝ) / m) ∈ F := by
  set q := a / m; set r := a % m; have H8 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm.ne'
  have ha : pi * (a : ℝ) / m = pi * r / m + q * pi := by
    conv_lhs => rw [(Int.mul_ediv_add_emod a m).symm]
    push_cast; field_simp [H8]; ring
  rw [ha, cos_add_int_mul_pi] at h
  set n := q.natAbs
  have hs : (-1 : ℝ) ^ q = (-1 : ℝ) ^ n := by
    rcases Int.natAbs_eq q with hq | hq
    · rw [hq, zpow_natCast]
    · rw [hq, zpow_neg, zpow_natCast]
      rcases neg_one_pow_eq_or ℝ n with p | p <;> rw [p] <;> norm_num
  rw [hs] at h; have h1 := F.mul_mem (F.pow_mem (F.neg_mem F.one_mem) n) h
  rwa [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h1

private lemma zF6 {F : Subfield ℝ} (c : ℝ) (hc : c ∈ F) {x y : ℝ} (hx : x ∈ F)
    (he : c * x = y) : y ∈ F := he ▸ F.mul_mem hc hx

private lemma zEr {F : Subfield ℝ} {a : ℤ} (ho : Odd a) (hm : cos (pi * a / 4) ∈ F) :
    sqrt 2 ∈ F := by
  have hc := zF5 a (m := 4) (by norm_num) (by simpa only [Int.cast_ofNat] using hm)
  rcases (show a % 4 = 1 ∨ a % 4 = 3 by obtain ⟨t, rfl⟩ := ho; omega) with h | h <;>
    rw [h] at hc <;> push_cast at hc
  · rw [mul_one, cos_pi_div_four] at hc; exact zF6 2 (by norm_num) hc (by ring)
  · rw [show pi * 3 / 4 = pi - pi / 4 by ring, cos_pi_sub, cos_pi_div_four] at hc
    exact zF6 (-2) (by norm_num) hc (by ring)

private lemma zE6 {F : Subfield ℝ} {a : ℤ} (ho : Odd a) (C1 : Int.gcd a 3 = 1)
    (hm : cos (pi * a / 6) ∈ F) : sqrt 3 ∈ F := by
  have hc := zF5 a (m := 6) (by norm_num) (by simpa only [Int.cast_ofNat] using hm)
  have h3 : a % 3 ≠ 0 := mt Int.dvd_of_emod_eq_zero (zDr (by norm_num) C1)
  rcases (show a % 6 = 1 ∨ a % 6 = 5 by obtain ⟨t, rfl⟩ := ho; omega) with h | h <;>
    rw [h] at hc <;> push_cast at hc
  · rw [mul_one, cos_pi_div_six] at hc; exact zF6 2 (by norm_num) hc (by ring)
  · rw [show pi * 5 / 6 = pi - pi / 6 by ring, cos_pi_sub, cos_pi_div_six] at hc
    exact zF6 (-2) (by norm_num) hc (by ring)

private lemma zFt {F : Subfield ℝ} {m : ℤ} (C1 : Int.gcd m 3 = 1)
    (hm : sin (pi * m / 3) ∈ F) : sqrt 3 ∈ F := by
  refine zE6 (a := 3 - 2 * m) ⟨1 - m, by ring⟩ (zGu fun ⟨q, hq⟩ =>
    zDr (by norm_num) C1 ⟨m + q - 1, by linear_combination hq⟩) ?_
  rwa [show pi * ((3 - 2 * m : ℤ) : ℝ) / 6 = pi / 2 - pi * m / 3 by push_cast; ring,
    cos_pi_div_two_sub]

private lemma zEs {F : Subfield ℝ} {a : ℤ} (O0 : Int.gcd a 5 = 1)
    (hm : cos (pi * a / 5) ∈ F) : sqrt 5 ∈ F := by
  have hc := zF5 a (m := 5) (by norm_num) (by simpa only [Int.cast_ofNat] using hm)
  have h5 : a % 5 ≠ 0 := mt Int.dvd_of_emod_eq_zero (zDr (by norm_num) O0)
  have D6 : cos (pi * 2 / 5) = (sqrt 5 - 1) / 4 := by
    rw [show pi * 2 / 5 = 2 * (pi / 5) by ring, cos_two_mul, cos_pi_div_five]
    linear_combination (1 : ℝ) / 8 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have mk : ∀ (c d : ℝ), c ∈ F → d ∈ F → ∀ x ∈ F, c * x + d = sqrt 5 → sqrt 5 ∈ F :=
    fun _ _ hc hd _ hx he => he ▸ F.add_mem (F.mul_mem hc hx) hd
  rcases (show a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 by omega) with h | h | h | h <;>
    rw [h] at hc <;> push_cast at hc
  · rw [mul_one, cos_pi_div_five] at hc; exact mk 4 (-1) (by norm_num) (by norm_num) _ hc (by ring)
  · rw [D6] at hc; exact mk 4 1 (by norm_num) F.one_mem _ hc (by ring)
  · rw [show pi * 3 / 5 = pi - pi * 2 / 5 by ring, cos_pi_sub, D6] at hc
    exact mk (-4) 1 (by norm_num) F.one_mem _ hc (by ring)
  · rw [show pi * 4 / 5 = pi - pi / 5 by ring, cos_pi_sub, cos_pi_div_five] at hc
    exact mk (-4) (-1) (by norm_num) (by norm_num) _ hc (by ring)

private lemma zEt {F : Subfield ℝ} {a : ℤ} (ho : Odd a) (C1 : Int.gcd a 3 = 1)
    (hm : cos (pi * a / 12) ∈ F) : realBiquadField23 ≤ F := by
  have J' : sqrt 3 ∈ F := zE6 ho C1 (by
    rw [show pi * (a : ℝ) / 6 = 2 * (pi * a / 12) by ring, cos_two_mul]
    exact F.sub_mem (F.mul_mem (by norm_num) (F.pow_mem hm 2)) F.one_mem)
  have hc := zF5 a (m := 12) (by norm_num) (by simpa only [Int.cast_ofNat] using hm)
  have h3 : a % 3 ≠ 0 := mt Int.dvd_of_emod_eq_zero (zDr (by norm_num) C1)
  have hp : ∀ (f : ℝ → ℝ) (s : ℝ), f = cos ∧ s = -1 ∨ f = sin ∧ s = 1 →
      f (pi / 12) * (2 * (sqrt 3 + s)) = sqrt 2 := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      rw [show pi / 12 = pi / 3 - pi / 4 by ring] <;>
      simp only [cos_sub, sin_sub, cos_pi_div_three, sin_pi_div_three, cos_pi_div_four,
        sin_pi_div_four] <;>
      linear_combination sqrt 2 / 2 * sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have mf : ∀ s : ℝ, s ∈ F → 2 * (sqrt 3 + s) ∈ F :=
    fun _ hs => F.mul_mem (by norm_num) (F.add_mem J' hs)
  have O1 : sqrt 2 ∈ F := by
    rcases (show a % 12 = 1 ∨ a % 12 = 5 ∨ a % 12 = 7 ∨ a % 12 = 11 by
      obtain ⟨t, rfl⟩ := ho; omega) with h | h | h | h <;> rw [h] at hc <;> push_cast at hc
    · rw [mul_one] at hc; exact hp cos (-1) (.inl ⟨rfl, rfl⟩) ▸ F.mul_mem hc (mf _ (by norm_num))
    · rw [show pi * 5 / 12 = pi / 2 - pi / 12 by ring, cos_pi_div_two_sub] at hc
      exact hp sin 1 (.inr ⟨rfl, rfl⟩) ▸ F.mul_mem hc (mf _ F.one_mem)
    · rw [show pi * 7 / 12 = pi / 12 + pi / 2 by ring, cos_add_pi_div_two] at hc
      exact hp sin 1 (.inr ⟨rfl, rfl⟩) ▸
        F.mul_mem (by simpa only [neg_neg] using F.neg_mem hc) (mf _ F.one_mem)
    · rw [show pi * 11 / 12 = pi - pi / 12 by ring, cos_pi_sub] at hc
      exact hp cos (-1) (.inl ⟨rfl, rfl⟩) ▸
        F.mul_mem (by simpa only [neg_neg] using F.neg_mem hc) (mf _ (by norm_num))
  rw [realBiquadField23, closure_le]; rintro _ (rfl | rfl); exacts [O1, J']

private lemma zFu {a z : ℤ} {b : ℕ} (hb : 0 < b) (hc : Int.gcd a b = 1)
    (he : pi * ((a : ℝ) / b) / 2 = z * (pi / 2)) : b = 1 ∧ a = z := by
  have D1 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'; have H9 := pi_ne_zero
  have hz : a = z * b := by exact_mod_cast (show (a : ℝ) = ((z * b : ℤ) : ℝ) by
    push_cast; field_simp [D1, H9] at he; linarith)
  have b1 := Nat.dvd_one.mp
    (hc ▸ Int.ofNat_dvd.mp (Int.dvd_coe_gcd ⟨z, by rw [hz, mul_comm]⟩ dvd_rfl))
  exact ⟨b1, by rw [b1] at hz; omega⟩

private lemma zE7 {a : ℤ} {b : ℕ} (hb : 0 < b) (hc : Int.gcd a b = 1)
    (hp : ¬ (b = 1 ∧ Even a)) : sin (pi * ((a : ℝ) / b) / 2) ≠ 0 := fun h0 => by
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.mp h0
  obtain ⟨b1, ha⟩ := zFu hb hc (z := 2 * m) (by push_cast; linarith)
  exact hp ⟨b1, ⟨m, by omega⟩⟩

private lemma zD9 {a : ℤ} {b : ℕ} (hb : 0 < b) (hc : Int.gcd a b = 1)
    (hp : ¬ (b = 1 ∧ Odd a)) : cos (pi * ((a : ℝ) / b) / 2) ≠ 0 := fun h0 => by
  obtain ⟨m, hm⟩ := cos_eq_zero_iff.mp h0
  obtain ⟨b1, ha⟩ := zFu hb hc (z := 2 * m + 1) (by push_cast; linarith)
  exact hp ⟨b1, ⟨m, ha⟩⟩

private lemma zCj {F : Subfield ℝ} {d : ℝ} (h : sqrt d ∈ F) : realQuadField d ≤ F := by
  rwa [realQuadField, closure_le, Set.singleton_subset_iff]

private lemma zE8 {F : Subfield ℝ} {a : ℤ} {b : ℕ} (hG : Int.gcd a b = 1)
    (hs : sin (pi * ((a : ℝ) / b) / 2) ∈ F) : JacobiFunc.sn.minCoeffField a b ≤ F := by
  simp only [JacobiFunc.minCoeffField]; split_ifs with h2 h3 ha h5 h6
  · subst h2; obtain ⟨t, rfl⟩ := zCp hG dvd_rfl
    refine zCj (zEr (a := 2 - (2 * t + 1)) ⟨-t, by ring⟩ ?_)
    rwa [show pi * ((2 - (2 * t + 1) : ℤ) : ℝ) / 4 =
      pi / 2 - pi * (((2 * t + 1 : ℤ) : ℝ) / (2 : ℕ)) / 2 by push_cast; ring,
      cos_pi_div_two_sub]
  · subst h3; obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
    have hm3 := Nat.dvd_one.mp (hG ▸ Int.ofNat_dvd.mp (Int.dvd_coe_gcd
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left m 3) 2) (Int.gcd_dvd_right m 3)))
    exact zCj (zFt hm3 (by convert hs using 2; push_cast; ring))
  · exact bot_le
  · subst h5; refine zCj (zEs hG ?_)
    rw [show pi * (a : ℝ) / 5 = 2 * (pi * ((a : ℝ) / (5 : ℕ)) / 2) by push_cast; ring,
      cos_two_mul', cos_sq', sub_sub, ← two_mul]
    exact F.sub_mem F.one_mem (F.mul_mem (by norm_num) (F.pow_mem hs 2))
  · subst h6; obtain ⟨t, ht⟩ := zCp hG ⟨3, rfl⟩
    have hn := zDr (by norm_num) (zDc (d := 3) hG ⟨2, rfl⟩)
    refine zEt (a := 6 - a) ⟨2 - t, by omega⟩
      (zGu fun ⟨q, hq⟩ => hn ⟨2 - q, by omega⟩) ?_
    rwa [show pi * ((6 - a : ℤ) : ℝ) / 12 = pi / 2 - pi * ((a : ℝ) / (6 : ℕ)) / 2 by
      push_cast; ring, cos_pi_div_two_sub]
  · exact bot_le

private lemma zE9 {F : Subfield ℝ} {a : ℤ} {b : ℕ} (hG : Int.gcd a b = 1)
    (hc : cos (pi * ((a : ℝ) / b) / 2) ∈ F) : JacobiFunc.cn.minCoeffField a b ≤ F := by
  simp only [JacobiFunc.minCoeffField]; split_ifs with h2 h3 ha h5 h6
  · subst h2; exact zCj (zEr (zCp hG dvd_rfl)
      (by convert hc using 2; push_cast; ring))
  · exact bot_le
  · subst h3; exact zCj (zE6 ⟨a / 2, by omega⟩ hG
      (by convert hc using 2; push_cast; ring))
  · subst h5; refine zCj (zEs hG ?_)
    rw [show pi * (a : ℝ) / 5 = 2 * (pi * ((a : ℝ) / (5 : ℕ)) / 2) by push_cast; ring, cos_two_mul]
    exact F.sub_mem (F.mul_mem (by norm_num) (F.pow_mem hc 2)) F.one_mem
  · subst h6; exact zEt (zCp hG ⟨3, rfl⟩) (zDc hG ⟨2, rfl⟩)
      (by convert hc using 2; push_cast; ring)
  · exact bot_le

private lemma zFv {F : Subfield ℝ} {a : ℤ} {b : ℕ} (hG : Int.gcd a b = 1)
    (hc : cos (pi * ((a : ℝ) / b)) ∈ F) : JacobiFunc.dn.minCoeffField a b ≤ F := by
  rw [← mul_div_assoc] at hc; simp only [JacobiFunc.minCoeffField]
  split_ifs with h4 h5 h6 h12 <;> first | (subst b; simp only [Nat.cast_ofNat] at hc) | skip
  · exact zCj (zEr (zCp hG ⟨2, rfl⟩) hc)
  · exact zCj (zEs hG hc)
  · exact zCj (zE6 (zCp hG ⟨3, rfl⟩) (zDc hG ⟨2, rfl⟩) hc)
  · exact zEt (zCp hG ⟨6, rfl⟩) (zDc hG ⟨4, rfl⟩) hc
  · exact bot_le

private lemma zFw {F : Subfield ℝ} {a : ℤ} {b : ℕ} (hb : 0 < b) (hG : Int.gcd a b = 1)
    (hp : ¬ (b = 1 ∧ Odd a))
    (ht : sin (pi * ((a : ℝ) / b) / 2) / cos (pi * ((a : ℝ) / b) / 2) ∈ F) :
    JacobiFunc.sc.minCoeffField a b ≤ F := by
  set θ := pi * ((a : ℝ) / b) / 2; set t := sin θ / cos θ
  have E5 : cos θ ≠ 0 := zD9 hb hG hp; have K1 := F.add_mem F.one_mem (F.pow_mem ht 2)
  have e2 : pi * ((a : ℝ) / b) = 2 * θ := by dsimp only [θ]; ring
  have F2 : 1 + t ^ 2 = (cos θ ^ 2)⁻¹ := by
    dsimp only [t]; field_simp [E5]; linear_combination sin_sq_add_cos_sq θ
  by_cases h3 : b = 3
  · subst h3; simp only [JacobiFunc.minCoeffField, ite_true]; refine zCj (zFt hG ?_)
    rw [show pi * (a : ℝ) / 3 = 2 * θ by push_cast at e2; linarith, show sin (2 * θ) =
      2 * t / (1 + t ^ 2) by rw [sin_two_mul, F2]; dsimp only [t]; field_simp [E5]]
    exact F.div_mem (F.mul_mem (by norm_num) ht) K1
  · have hd := zFv hG (by
      rw [e2, show cos (2 * θ) = (1 - t ^ 2) / (1 + t ^ 2) by
        rw [cos_two_mul', F2]; dsimp only [t]; field_simp [E5]]
      exact F.div_mem (F.sub_mem F.one_mem (F.pow_mem ht 2)) K1)
    simp only [JacobiFunc.minCoeffField] at hd ⊢
    rw [if_neg h3]; split_ifs <;> first | (subst b; norm_num at hd; exact hd) | exact bot_le

private lemma zBv (F : Subfield ℝ) (g : JacobiFunc)
    (a : ℤ) (b : ℕ) (hb : 0 < b) (hG : Int.gcd a b = 1) (hP' : g.HasNoPole a b)
    (_h : g.IsAdmissible a b)
    (hR' : IsThetanullRationalOver F (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k)) :
    g.minCoeffField a b ≤ F := by
  set r : ℝ := (a : ℝ) / b; obtain ⟨A3, A7, A2, hD'⟩ := zHn r
  have ha : ∀ k, (a : ℝ) * ellipticK k / b = r * ellipticK k := fun _ => by dsimp only [r]; ring
  have he : ∀ {y k : ℝ}, 0 < y → k ∈ Ioo (0 : ℝ) 1 → ellipticNome k = Real.exp (-pi * y) →
      jacobiSn (r * ellipticK k) k = (zCw r (I * y)).re ∧
      jacobiCn (r * ellipticK k) k = (zCx r (I * y)).re ∧
      jacobiDn (r * ellipticK k) k = (zCh r (I * y)).re := fun hy hk hq =>
    ⟨by simpa only [JacobiFunc.eval, zDf, ofReal_re] using
        congr_arg Complex.re (zE1 .sn hk hy hq r),
     by simpa only [JacobiFunc.eval, zDf, ofReal_re] using
        congr_arg Complex.re (zE1 .cn hk hy hq r),
     by simpa only [JacobiFunc.eval, zDf, ofReal_re] using
        congr_arg Complex.re (zE1 .dn hk hy hq r)⟩
  have ex : ∀ {φ : ℝ → ℝ} {L : ℝ}, (∀ y > 0, ∀ k ∈ Ioo (0 : ℝ) 1,
      ellipticNome k = Real.exp (-pi * y) → g.eval (r * ellipticK k) k = φ y) →
      Tendsto φ atTop (nhds L) → L ∈ F ∧
        ∀ L₁, Tendsto (fun y => (φ y - L) / Real.exp (-pi * y)) atTop (nhds L₁) → L₁ ∈ F :=
    fun hφ hL => zHm hR' (fun y hy k hk hq => by rw [ha, hφ y hy k hk hq]) hL
  have ed : ∀ {u v : ℝ → ℝ} {A B : ℝ}, (∀ y > 0, ∀ k ∈ Ioo (0 : ℝ) 1,
      ellipticNome k = Real.exp (-pi * y) → g.eval (r * ellipticK k) k = u y / v y) →
      Tendsto u atTop (nhds A) → Tendsto v atTop (nhds B) → B ≠ 0 → A / B ∈ F :=
    fun h hu hv h0 => (ex h (hu.div hv h0)).1
  have hi : ∀ {x : ℝ}, 1 / x ∈ F → x ∈ F := fun h => by
    simpa only [one_div, inv_inv] using F.inv_mem h
  have dc : ∀ c : ℝ, c ∈ F → c ≠ 0 → c * (cos (pi * r) - 1) ∈ F →
      JacobiFunc.dn.minCoeffField a b ≤ F := fun c hc h0 hL => zFv hG
    (by simpa only [mul_div_cancel_left₀ _ h0, sub_add_cancel] using
      F.add_mem (F.div_mem hL hc) F.one_mem)
  cases g with
  | sn => exact zE8 hG (ex (fun _ hy _ hk hq => (he hy hk hq).1) A3).1
  | cn => exact zE9 hG (ex (fun _ hy _ hk hq => (he hy hk hq).2.1) A7).1
  | dn =>
      exact dc 4 (by norm_num) (by norm_num)
        ((ex (fun _ hy _ hk hq => (he hy hk hq).2.2) A2).2 _ hD')
  | ns => exact zE8 hG (hi (ed (fun _ hy _ hk hq => congr_arg (1 / ·) (he hy hk hq).1)
      tendsto_const_nhds A3 (zE7 hb hG hP')))
  | nc => exact zE9 hG (hi (ed (fun _ hy _ hk hq => congr_arg (1 / ·) (he hy hk hq).2.1)
      tendsto_const_nhds A7 (zD9 hb hG hP')))
  | nd =>
      have h1 : Tendsto (fun y : ℝ => 1 / (zCh r (I * y)).re) atTop (nhds 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div A2 one_ne_zero; rwa [div_one] at h
      have h2 : Tendsto (fun y : ℝ => (1 / (zCh r (I * y)).re - 1) / Real.exp (-pi * y))
          atTop (nhds (-4 * (cos (pi * r) - 1))) :=
        (by simpa only [div_one, neg_mul] using hD'.neg.div A2 one_ne_zero :
          Tendsto _ atTop _).congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
          obtain ⟨k, hk, hq⟩ := zBs hy
          have O3 : (zCh r (I * y)).re ≠ 0 :=
            ((he hy hk hq).2.2 ▸ (zA5 hk _).2.2.1).ne'
          have B2 := (Real.exp_pos (-pi * y)).ne'
          simp only [Pi.div_apply]; field_simp [O3, B2]; ring)
      exact dc (-4) (by norm_num) (by norm_num)
        ((ex (fun _ hy _ hk hq => congr_arg (1 / ·) (he hy hk hq).2.2) h1).2 _ h2)
  | sc => exact zFw hb hG hP' (ed (fun _ hy _ hk hq =>
      congr_arg₂ (· / ·) (he hy hk hq).1 (he hy hk hq).2.1) A3 A7 (zD9 hb hG hP'))
  | cs =>
      by_cases D2 : b = 1 ∧ Odd a
      · rcases D2 with ⟨rfl, _⟩; exact bot_le
      · exact zFw hb hG D2 (by simpa only [inv_div] using F.inv_mem (ed (fun _ hy _ hk hq =>
          congr_arg₂ (· / ·) (he hy hk hq).2.1 (he hy hk hq).1) A7 A3 (zE7 hb hG hP')))
  | sd => exact zE8 hG (by simpa only [div_one] using ed (fun _ hy _ hk hq =>
      congr_arg₂ (· / ·) (he hy hk hq).1 (he hy hk hq).2.2) A3 A2 one_ne_zero)
  | ds => exact zE8 hG (hi (ed (fun _ hy _ hk hq =>
      congr_arg₂ (· / ·) (he hy hk hq).2.2 (he hy hk hq).1) A2 A3 (zE7 hb hG hP')))
  | cd => exact zE9 hG (by simpa only [div_one] using ed (fun _ hy _ hk hq =>
      congr_arg₂ (· / ·) (he hy hk hq).2.1 (he hy hk hq).2.2) A7 A2 one_ne_zero)
  | dc => exact zE9 hG (hi (ed (fun _ hy _ hk hq =>
      congr_arg₂ (· / ·) (he hy hk hq).2.2 (he hy hk hq).2.1) A2 A7 (zD9 hb hG hP')))

private lemma zDd {n : ℤ} (hn : 2 ∣ n) : exp ((pi : ℂ) * I * n) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (pi : ℂ) * I * ((2 * k : ℤ) : ℂ) = k * (2 * pi * I) by push_cast; ring,
    exp_int_mul_two_pi_mul_I]

private lemma zFx (z τ : ℂ) (k : ℤ) : jacobiTheta₂ (z + k) τ = jacobiTheta₂ z τ :=
  tsum_congr fun n => by
    simp only [jacobiTheta₂_term]
    rw [show (2 : ℂ) * pi * I * n * (z + k) + pi * I * n ^ 2 * τ =
      (2 * pi * I * n * z + pi * I * n ^ 2 * τ) + pi * I * ((2 * (n * k) : ℤ) : ℂ) by
        push_cast; ring, exp_add, zDd ⟨n * k, rfl⟩, mul_one]

private lemma zGv (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + k * τ) τ =
      exp (-(pi : ℂ) * I * (k ^ 2 * τ + 2 * k * z)) * jacobiTheta₂ z τ := by
  conv_rhs => rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.addRight k).tsum_eq]
  exact tsum_congr fun n => by
    simp only [jacobiTheta₂_term, ← exp_add, Equiv.coe_addRight, Int.cast_add]; congr 1; ring

private lemma zF7 {u : ℂ} (hu : u ≠ 0) : u ^ ((1 : ℂ) / 2) ≠ 0 := by
  rw [cpow_def_of_ne_zero hu]; exact exp_ne_zero _

private lemma zF8 {d : ℕ} (hd : 0 < d) {σ : ℂ} (hσ : 0 < σ.im) : 0 < ((d : ℂ) * σ).im := by
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero]
  exact mul_pos (Nat.cast_pos.mpr hd) hσ

private lemma zHp {c : ℝ} (hc : 0 < c) {u : ℂ} (hu : 0 < u.im) :
    1 / (I * c / u) ^ ((1 : ℂ) / 2) = u ^ ((1 : ℂ) / 2) / (I * c) ^ ((1 : ℂ) / 2) := by
  have A1 : u ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hu
  have F7 : I * (c : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hc.ne')
  set x : ℂ := I * c / u; have H' : x ≠ 0 := div_ne_zero F7 A1
  have F8 : x * u = I * c := div_mul_cancel₀ _ A1
  have K4 : 0 < x.re := by
    have : x.re = c * u.im / normSq u := by
      simp only [x, div_eq_mul_inv, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, inv_im]; ring
    rw [this]; exact div_pos (mul_pos hc hu) (normSq_pos.mpr A1)
  have R8 := Complex.neg_pi_div_two_lt_arg_iff.mpr (.inl K4)
  have R9 := Complex.arg_lt_pi_div_two_iff.mpr (.inl K4)
  have O4 : 0 < sin u.arg := by rw [Complex.sin_arg]; exact div_pos hu (norm_pos_iff.mpr A1)
  have R' : 0 < u.arg := by_contra fun h => by
    have := Complex.neg_pi_lt_arg u
    have := sin_nonneg_of_nonneg_of_le_pi (x := -u.arg) (by linarith) (by linarith)
    rw [sin_neg] at this; linarith
  have S0 : u.arg < pi :=
    lt_of_le_of_ne (Complex.arg_le_pi u) fun h => by rw [h, sin_pi] at O4; linarith
  have E6 : (I * (c : ℂ)).arg = pi / 2 := by
    rw [mul_comm, Complex.arg_real_mul I hc, Complex.arg_I]
  have hA' : x.arg + u.arg = pi / 2 := by
    have B6 : (‖x * u‖ : ℂ) * exp (((x.arg + u.arg : ℝ) : ℂ) * I) =
        (‖x * u‖ : ℂ) * exp (((pi / 2 : ℝ) : ℂ) * I) := by
      rw [norm_mul, ofReal_mul, ofReal_add, add_mul, exp_add,
        show (‖x‖ : ℂ) * ‖u‖ * (exp (x.arg * I) * exp (u.arg * I)) =
          (‖x‖ * exp (x.arg * I)) * (‖u‖ * exp (u.arg * I)) by ring,
        norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, ← norm_mul_exp_arg_mul_I (x * u),
        F8, E6, ← F8, norm_mul, ofReal_mul]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (F8.symm ▸ F7))) B6)
    have K6 : x.arg + u.arg = pi / 2 + 2 * (k : ℝ) * pi :=
      ofReal_injective (mul_right_cancel₀ I_ne_zero (hk.trans (by push_cast; ring)))
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [pi_pos])
    have hk2 : -1 < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [pi_pos])
    rw [show k = 0 by omega, Int.cast_zero, mul_zero, zero_mul, add_zero] at K6; exact K6
  have hI' : Complex.log x + Complex.log u = Complex.log (I * c) := Complex.ext
    (by simp only [add_re, log_re, ← F8, norm_mul]
        exact (Real.log_mul (norm_ne_zero_iff.mpr H') (norm_ne_zero_iff.mpr A1)).symm)
    (by simp only [add_im, log_im, E6, hA'])
  rw [div_eq_div_iff (zF7 H') (zF7 F7), one_mul, mul_comm (u ^ _),
    cpow_def_of_ne_zero H', cpow_def_of_ne_zero A1, cpow_def_of_ne_zero F7, ← exp_add,
    ← add_mul, hI']

private lemma zHq {C : ℕ} (hC : 0 < C) {f : ℤ → ℂ} (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ r ∈ range C, ∑' m : ℤ, f (C * m + r) := by
  have B3 : (0 : ℤ) < C := Int.natCast_pos.mpr hC
  let e : Fin C × ℤ ≃ ℤ :=
    { toFun := fun p => C * p.2 + p.1.1
      invFun := fun n => (⟨(n % (C : ℤ)).toNat, by
        have := Int.emod_nonneg n B3.ne'; have := Int.emod_lt_of_pos n B3; omega⟩, n / C)
      left_inv := fun ⟨⟨r, hr⟩, m⟩ => by
        have r0 := Int.natCast_nonneg r; have rC : (r : ℤ) < C := Int.ofNat_lt.mpr hr
        ext
        · simp only [add_comm ((C : ℤ) * m), Int.add_mul_emod_self_left,
            Int.emod_eq_of_lt r0 rC, Int.toNat_natCast]
        · simp only [add_comm ((C : ℤ) * m), Int.add_mul_ediv_left _ _ B3.ne',
            Int.ediv_eq_zero_of_lt r0 rC, zero_add]
      right_inv := fun n => by
        simp only [Int.toNat_of_nonneg (Int.emod_nonneg n B3.ne'), Int.mul_ediv_add_emod] }
  rw [← e.tsum_eq]
  have hp := (hf.comp_injective e.injective).tsum_prod' fun i => hf.comp_injective
    fun a b h => (Prod.mk.inj (e.injective (a₁ := (i, a)) (a₂ := (i, b)) h)).2
  dsimp only [comp_def] at hp
  rw [hp, tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun r => ∑' m : ℤ, f (C * m + r)) C]; rfl

private noncomputable def zDs (D : ℤ) (C : ℕ) : ℂ :=
  ∑ s ∈ range C, exp ((pi : ℂ) * I * D * s ^ 2 / C)

private lemma zGw {C : ℕ} (hC : 0 < C) (A8 : 2 ∣ (C : ℤ)) (M N x y : ℤ)
    (hxy : (C : ℤ) ∣ x - y) :
    exp ((pi : ℂ) * I * (M * x ^ 2 + 2 * N * x) / C) =
      exp ((pi : ℂ) * I * (M * y ^ 2 + 2 * N * y) / C) := by
  obtain ⟨q, hq⟩ := hxy; obtain ⟨c₂, hc₂⟩ := A8
  have A4 : (C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  set K : ℤ := M * q ^ 2 * c₂ + M * y * q + N * q
  have hd : (M : ℂ) * x ^ 2 + 2 * N * x = M * y ^ 2 + 2 * N * y + C * ((2 * K : ℤ) : ℂ) := by
    exact_mod_cast (show M * x ^ 2 + 2 * N * x = M * y ^ 2 + 2 * N * y + C * (2 * K) by
      rw [show x = y + C * q by linarith]; dsimp only [K]
      linear_combination M * q ^ 2 * (C : ℤ) * hc₂)
  rw [hd, show (pi : ℂ) * I * (M * y ^ 2 + 2 * N * y + C * ((2 * K : ℤ) : ℂ)) / C =
    pi * I * (M * y ^ 2 + 2 * N * y) / C + pi * I * ((2 * K : ℤ) : ℂ) by field_simp [A4],
    exp_add, zDd ⟨K, rfl⟩, mul_one]

private lemma zGx {C : ℕ} (hC : 0 < C) {g : ℤ} (hG : Int.gcd g C = 1) (s₀ : ℤ)
    {F : ℤ → ℂ} (hF : ∀ x y, (C : ℤ) ∣ x - y → F x = F y) :
    (∑ r ∈ range C, F r) = ∑ s ∈ range C, F (g * s + s₀) := by
  have B3 : (0 : ℤ) < C := Int.natCast_pos.mpr hC; set g' := Int.gcdA g C
  obtain ⟨t, ht⟩ : (C : ℤ) ∣ g * g' - 1 := ⟨-Int.gcdB g C, by
    have h1 := Int.gcd_eq_gcd_ab g C; rw [hG, Nat.cast_one] at h1; dsimp only [g']; linarith⟩
  have K7 : ∀ (a : ℤ) (n : ℕ), n < C → (C : ℤ) ∣ a - n → (a % (C : ℤ)).toNat = n :=
    fun a n hn ⟨q, hq⟩ => by
      rw [show a = n + q * C by linarith, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr hn), Int.toNat_natCast]
  have K8 : ∀ x : ℤ, (x % (C : ℤ)).toNat ∈ range C := fun x => mem_range.mpr (by
    have := Int.emod_nonneg x B3.ne'; have := Int.emod_lt_of_pos x B3; omega)
  refine sum_nbij' (fun r => ((g' * ((r : ℤ) - s₀)) % C).toNat)
    (fun s => ((g * (s : ℤ) + s₀) % C).toNat) (fun _ _ => K8 _) (fun _ _ => K8 _)
    (fun r hr => ?_) (fun s hs => ?_) fun r _ => ?_
  · set u := g' * ((r : ℤ) - s₀); refine K7 _ r (mem_range.mp hr) ⟨-g * (u / C) + t * (r - s₀), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u B3.ne'),
      show u % (C : ℤ) = u - C * (u / C) by linarith [Int.mul_ediv_add_emod u C]]
    linear_combination ((r : ℤ) - s₀) * ht
  · set v := g * (s : ℤ) + s₀; refine K7 _ s (mem_range.mp hs) ⟨-g' * (v / C) + t * s, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg v B3.ne'),
      show v % (C : ℤ) = v - C * (v / C) by linarith [Int.mul_ediv_add_emod v C]]
    linear_combination (s : ℤ) * ht
  · set u := g' * ((r : ℤ) - s₀); refine hF _ _ ⟨g * (u / C) - t * (r - s₀), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg u B3.ne'),
      show u % (C : ℤ) = u - C * (u / C) by linarith [Int.mul_ediv_add_emod u C]]
    linear_combination -((r : ℤ) - s₀) * ht

private lemma zHr {A B C D : ℤ} (hC : 0 < C) (C2 : 2 ∣ B) (A8 : 2 ∣ C)
    (hX' : A * D - B * C = 1) (k : ℤ) :
    (∑ r ∈ range C.toNat, exp ((pi : ℂ) * I * (A * r ^ 2 - 2 * k * r) / C)) *
      exp ((pi : ℂ) * I * D * k ^ 2 / C) = zDs D C.toNat := by
  set Cn := C.toNat; have D3 : 0 < Cn := by omega
  have C3 : (Cn : ℤ) = C := Int.toNat_of_nonneg hC.le
  have K9 : (Cn : ℂ) = C := by exact_mod_cast C3
  have hG : Int.gcd D Cn = 1 := Int.ofNat_inj.mp <| Int.eq_one_of_dvd_one (Nat.cast_nonneg _) <|
    hX' ▸ dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left D Cn) A)
      (dvd_mul_of_dvd_right (by simpa only [C3] using Int.gcd_dvd_right D Cn) B)
  let F : ℤ → ℂ := fun x => exp ((pi : ℂ) * I * (A * x ^ 2 + 2 * (-k) * x) / C)
  have O5 := zGx D3 hG (D * k) (F := F) fun x y hxy => by
    dsimp only [F]; rw [← K9, ← Int.cast_neg]; exact zGw D3 (C3.symm ▸ A8) A (-k) x y hxy
  rw [show (∑ r ∈ range Cn, exp ((pi : ℂ) * I * (A * r ^ 2 - 2 * k * r) / C)) =
    ∑ r ∈ range Cn, F r from sum_congr rfl fun r _ => by dsimp only [F]; push_cast; congr 2; ring,
    O5, sum_mul, zDs]
  have A4 : (C : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hC.ne'; obtain ⟨b₂, hb₂⟩ := C2
  refine sum_congr rfl fun s _ => ?_
  dsimp only [F]; rw [← exp_add, K9]; set K : ℤ := b₂ * D * (s + k) ^ 2
  have hn : (A : ℂ) * (D * (s + k)) ^ 2 + 2 * (-k) * (D * (s + k)) + D * k ^ 2 =
      D * s ^ 2 + C * ((2 * K : ℤ) : ℂ) := by
    exact_mod_cast (show A * (D * ((s : ℤ) + k)) ^ 2 + 2 * (-k) * (D * (s + k)) + D * k ^ 2 =
      D * s ^ 2 + C * (2 * K) by
      dsimp only [K]; linear_combination D * ((s : ℤ) + k) ^ 2 * hX' + C * D * (s + k) ^ 2 * hb₂)
  rw [show ((D * (s : ℤ) + D * k : ℤ) : ℂ) = D * (s + k) by push_cast; ring, ← add_div,
    show (pi : ℂ) * I * (A * (D * (s + k)) ^ 2 + 2 * (-k) * (D * (s + k))) + pi * I * D * k ^ 2 =
      pi * I * D * s ^ 2 + C * (pi * I * ((2 * K : ℤ) : ℂ)) by
        linear_combination (pi : ℂ) * I * hn,
    add_div, mul_div_cancel_left₀ _ A4, exp_add, zDd ⟨K, rfl⟩, mul_one]

private lemma zF9 {A B C D : ℤ} (hX' : A * D - B * C = 1) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (((A : ℂ) * τ + B) / (C * τ + D)).im ∧ (C : ℂ) * τ + D ≠ 0 := by
  have A1 : (C : ℂ) * τ + D ≠ 0 := fun h0 => by
    have hi : ((C : ℂ) * τ + D).im = C * τ.im := by
      simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    rw [h0, zero_im] at hi
    have A4 : C = 0 := by exact_mod_cast (mul_eq_zero.mp hi.symm).resolve_right hτ.ne'
    rw [A4, Int.cast_zero, zero_mul, zero_add] at h0
    rw [A4, (by exact_mod_cast h0 : D = 0)] at hX'; omega
  refine ⟨?_, A1⟩
  have hi : (((A : ℂ) * τ + B) / (C * τ + D)).im =
      ((A * D - B * C : ℤ) : ℝ) * τ.im / normSq ((C : ℂ) * τ + D) := by
    simp only [div_eq_mul_inv, mul_im, add_re, add_im, mul_re, intCast_re, intCast_im,
      inv_re, inv_im]; push_cast; ring
  rw [hi, hX', Int.cast_one, one_mul]; exact div_pos hτ (normSq_pos.mpr A1)

private lemma zGy {A B C D : ℤ} (hC : 0 < C) (C2 : 2 ∣ B) (A8 : 2 ∣ C)
    (hX' : A * D - B * C = 1) (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zA2 z ((A * τ + B) / (C * τ + D)) =
      (zDs D C.toNat / (I * C) ^ ((1 : ℂ) / 2)) * ((C : ℂ) * τ + D) ^ ((1 : ℂ) / 2) *
        exp ((pi : ℂ) * I * C * (C * τ + D) * z ^ 2) * zA2 (z * (C * τ + D)) τ := by
  set u : ℂ := C * τ + D; set γτ : ℂ := (A * τ + B) / u
  have A4 : (C : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hC.ne'
  have O6 : 0 < u.im := by
    simp only [u, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    exact mul_pos (Int.cast_pos.mpr hC) hτ
  obtain ⟨hγi, hu0'⟩ := zF9 hX' hτ; have A1 : u ≠ 0 := hu0'
  have hγe : γτ = (A : ℂ) / C - 1 / (C * u) := by
    have G0 : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hX'
    rw [div_sub_div _ _ A4 (mul_ne_zero A4 A1),
      div_eq_div_iff A1 (mul_ne_zero A4 (mul_ne_zero A4 A1))]
    dsimp only [u]; linear_combination -(C : ℂ) * u * G0
  set Cn := C.toNat; have D3 : 0 < Cn := by omega
  have C3 : (Cn : ℤ) = C := Int.toNat_of_nonneg hC.le
  rw [zA2, jacobiTheta₂, zHq D3 ((summable_jacobiTheta₂_term_iff z γτ).mpr hγi)]
  set τ₁ : ℂ := -C / u
  have I0 : 1 / (-I * τ₁) ^ ((1 : ℂ) / 2) = u ^ ((1 : ℂ) / 2) / (I * C) ^ ((1 : ℂ) / 2) := by
    rw [show -I * τ₁ = I * ((C : ℝ) : ℂ) / u by simp only [τ₁, ofReal_intCast]; ring,
      zHp (Int.cast_pos.mpr hC) O6, ofReal_intCast]
  set p : ℂ := (pi : ℂ) * I; set w : ℂ := u ^ ((1 : ℂ) / 2) / (I * C) ^ ((1 : ℂ) / 2)
  obtain ⟨c₂, hc₂⟩ := A8; have H3 : (C : ℂ) = 2 * c₂ := by exact_mod_cast hc₂
  have O7 : ∀ r : ℕ, (∑' m : ℤ, jacobiTheta₂_term (Cn * m + r) z γτ) =
      w * exp (p * C * u * z ^ 2) *
        (exp (p * A * r ^ 2 / C) * jacobiTheta₂ (-z * u + r / C) (τ + D / C)) := fun r => by
    set zr : ℂ := C * z - r / u
    set er : ℂ := p * A * r ^ 2 / C + 2 * p * r * z - p * r ^ 2 / (C * u)
    have O8 : ∀ m : ℤ, jacobiTheta₂_term (Cn * m + r) z γτ =
        exp er * jacobiTheta₂_term m zr τ₁ := fun m => by
      rw [C3, jacobiTheta₂_term, jacobiTheta₂_term, hγe, ← exp_add]
      set K : ℤ := c₂ * m ^ 2 * A + m * r * A
      rw [show (2 : ℂ) * pi * I * ((C * m + (r : ℤ) : ℤ) : ℂ) * z +
          pi * I * ((C * m + (r : ℤ) : ℤ) : ℂ) ^ 2 * (A / C - 1 / (C * u)) =
        (er + (2 * pi * I * m * zr + pi * I * m ^ 2 * τ₁)) + p * ((2 * K : ℤ) : ℂ) by
          dsimp only [er, zr, τ₁, K, p]; push_cast; field_simp [A4, A1]; rw [H3]; ring,
        exp_add, zDd ⟨K, rfl⟩, mul_one]
    simp_rw [O8, tsum_mul_left]; rw [← jacobiTheta₂, jacobiTheta₂_functional_equation zr τ₁, I0,
      show -1 / τ₁ = τ + (D : ℂ) / C by dsimp only [τ₁, u]; field_simp [A4, A1],
      show zr / τ₁ = -z * u + r / C by dsimp only [zr, τ₁]; field_simp [A4, A1]; ring]
    have F9 : exp er * exp (-(pi : ℂ) * I * zr ^ 2 / τ₁) =
        exp (p * C * u * z ^ 2) * exp (p * A * r ^ 2 / C) := by
      rw [← exp_add, ← exp_add]; congr 1; dsimp only [er, zr, τ₁, p]; field_simp [A4, A1]; ring
    linear_combination w * jacobiTheta₂ (-z * u + r / C) (τ + D / C) * F9
  simp_rw [O7, ← mul_sum]
  let gr : ℕ → ℤ → ℂ := fun r k =>
    exp (p * (A * r ^ 2 - 2 * k * r) / C) * exp (p * D * k ^ 2 / C) * jacobiTheta₂_term k (z * u) τ
  have O9 : ∀ r : ℕ, exp (p * A * r ^ 2 / C) * jacobiTheta₂ (-z * u + r / C) (τ + D / C) =
      ∑' k, gr r k := fun r => by
    rw [jacobiTheta₂, ← tsum_mul_left, ← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k => by
      simp only [gr, jacobiTheta₂_term, Equiv.neg_apply, Int.cast_neg, neg_sq, ← exp_add]
      dsimp only [p]; congr 1; field_simp [A4]; ring
  have K' : ∀ x : ℝ, ‖exp (p * x / C)‖ = 1 := fun x => by
    rw [show p * x / C = ((pi * x / C : ℝ) : ℂ) * I by dsimp only [p]; push_cast; ring,
      norm_exp_ofReal_mul_I]
  have I1 : ∀ r ∈ range Cn, Summable (gr r) := fun r _ =>
    ((summable_jacobiTheta₂_term_iff (z * u) τ).mpr hτ).norm.of_norm_bounded fun k => by
      dsimp only [gr]; rw [norm_mul, norm_mul,
        show (A : ℂ) * r ^ 2 - 2 * k * r = (((A : ℝ) * r ^ 2 - 2 * k * r : ℝ) : ℂ) by
          push_cast; rfl, K', show (pi : ℂ) * I * D * k ^ 2 =
          pi * I * (((D : ℝ) * k ^ 2 : ℝ) : ℂ) by push_cast; ring, K', one_mul, one_mul]
  simp_rw [O9]; rw [← Summable.tsum_finsetSum I1]
  simp_rw [show ∀ k, (∑ r ∈ range Cn, gr r k) = zDs D Cn * jacobiTheta₂_term k (z * u) τ from
    fun k => by dsimp only [gr]; rw [← sum_mul, ← sum_mul, zHr hC C2 ⟨c₂, hc₂⟩ hX' k],
    tsum_mul_left]; rw [← jacobiTheta₂, ← zA2]; dsimp only [w, p]; ring

private lemma zGz {A B C c : ℤ} (hC : 0 < C) (C2 : 2 ∣ B) (A8 : 2 ∣ C)
    (hX' : A * c ^ 2 - B * C = 1) (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    zA2 z ((A * τ + B) / (C * τ + ((c ^ 2 : ℤ) : ℂ))) =
      ((C : ℂ) * τ + ((c ^ 2 : ℤ) : ℂ)) ^ ((1 : ℂ) / 2) *
        exp ((pi : ℂ) * I * C * (C * τ + ((c ^ 2 : ℤ) : ℂ)) * z ^ 2) *
        zA2 (z * (C * τ + ((c ^ 2 : ℤ) : ℂ))) τ := by
  have C3 : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hC.le; have D3 : 0 < C.toNat := by omega
  have hG : Int.gcd c C.toNat = 1 := Int.ofNat_inj.mp <|
    Int.eq_one_of_dvd_one (Nat.cast_nonneg _) <| hX' ▸ dvd_sub
      (dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_of_dvd_left (Int.gcd_dvd_left c _) c) A)
      (dvd_mul_of_dvd_right (by simpa only [C3] using Int.gcd_dvd_right c C.toNat) B)
  have I1 : zDs (c ^ 2) C.toNat = zDs 1 C.toNat := by
    let F : ℤ → ℂ := fun x => exp ((pi : ℂ) * I * ((1 : ℤ) : ℂ) * x ^ 2 / C.toNat)
    refine (sum_congr rfl fun s _ => ?_).trans (zGx D3 hG 0 (F := F) fun x y hxy => by
      simpa only [F, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, add_zero, mul_assoc] using
        zGw D3 (C3.symm ▸ A8) 1 0 x y hxy).symm
    dsimp only [F]; push_cast; congr 1; ring
  have O' : zDs 1 C.toNat / (I * C) ^ ((1 : ℂ) / 2) = 1 := by
    have hIi : 0 < I.im := by simp only [I_im, zero_lt_one]
    have h1 := zGy (A := 1) (B := 0) (D := 1) hC ⟨0, by ring⟩ A8 (by ring) 0 hIi
    simp only [Int.cast_one, Int.cast_zero, one_mul, add_zero, zero_pow two_ne_zero, mul_zero,
      zero_mul, exp_zero, mul_one] at h1
    set u : ℂ := C * I + 1
    have A1 : u ≠ 0 := fun h => zero_ne_one <| by
      have hr : u.re = 1 := by
        simp only [u, add_re, mul_re, intCast_re, intCast_im, I_re, I_im, one_re]; ring
      rwa [h, zero_re] at hr
    have L0 := zF7 A1
    have P0 : zA2 0 I ≠ 0 := by
      simpa only [ofReal_zero] using (zA6 0 hIi).1
    have L1 := jacobiTheta₂_functional_equation 0 (I - C); obtain ⟨c₂, hc₂⟩ := A8
    have B6 : jacobiTheta₂ 0 (I - C) = zA2 0 I := tsum_congr fun n => by
      simp only [jacobiTheta₂_term, mul_zero, zero_add]
      rw [hc₂, show (pi : ℂ) * I * n ^ 2 * (I - ((2 * c₂ : ℤ) : ℂ)) =
        pi * I * n ^ 2 * I + pi * I * ((2 * (-c₂ * n ^ 2) : ℤ) : ℂ) by push_cast; ring,
        exp_add, zDd ⟨_, rfl⟩, mul_one]
    have L2 : -I * (I - C) = u := by dsimp only [u]; linear_combination -I_sq
    have P1 : -1 / (I - C) = I / u := by
      rw [div_eq_div_iff (fun h => A1 (by rw [← L2, h, mul_zero])) A1]
      dsimp only [u]; linear_combination -I_sq
    simp only [zero_pow two_ne_zero, mul_zero, zero_div, exp_zero, mul_one, B6, L2, P1] at L1
    rw [show zA2 0 (I / u) = u ^ ((1 : ℂ) / 2) * zA2 0 I by
      rw [zA2, L1]; field_simp [L0]] at h1
    exact mul_right_cancel₀ P0 (mul_right_cancel₀ L0 (by linear_combination -h1))
  have hg := zGy hC C2 A8 hX' z hτ; rwa [I1, O', one_mul] at hg

private lemma zH0 {A B C c : ℤ} (hC : 0 < C) (A9 : 8 ∣ B) (L3 : 8 ∣ C)
    (hX' : A * c ^ 2 - B * C = 1) {z : ℂ} {m : ℤ} (hz : (C : ℂ) * z = 2 * m)
    {τ : ℂ} (hτ : 0 < τ.im) :
    let u : ℂ := C * τ + ((c ^ 2 : ℤ) : ℂ); let γτ : ℂ := (A * τ + B) / u
    let μ : ℂ := u ^ ((1 : ℂ) / 2) * exp (-(pi : ℂ) * I * C * ((c ^ 2 : ℤ) : ℂ) * z ^ 2)
    zA2 z γτ = μ * zA2 (((c ^ 2 : ℤ) : ℂ) * z) τ ∧
    zA0 z γτ = μ * zA0 (((c ^ 2 : ℤ) : ℂ) * z) τ ∧
    zA1 z γτ = μ * zA1 (((c ^ 2 : ℤ) : ℂ) * z) τ ∧
    zA3 z γτ = μ * zA3 (((c ^ 2 : ℤ) : ℂ) * z) τ := by
  have C2 : 2 ∣ B := dvd_trans ⟨4, rfl⟩ A9; have A8 : 2 ∣ C := dvd_trans ⟨4, rfl⟩ L3
  obtain ⟨b₈, hb₈⟩ := A9; obtain ⟨c₈, hc₈⟩ := L3
  have E7 : Odd c := (Int.even_or_odd c).resolve_left fun ⟨t, ht⟩ => by
    have : (2 : ℤ) ∣ 1 := hX' ▸ ⟨2 * A * t ^ 2 - 4 * b₈ * C, by
      rw [show c = 2 * t by omega, hb₈]; ring⟩
    omega
  obtain ⟨s₈, hs₈⟩ : 8 ∣ c ^ 2 - 1 := by
    obtain ⟨n, rfl⟩ := E7; rcases Int.even_or_odd n with ⟨t, ht⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t + 1), by rw [show n = 2 * t by omega]; ring⟩
    · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
  set a₈ := b₈ * C - A * s₈
  have ha₈ : A - 1 = 8 * a₈ := by dsimp only [a₈]; linear_combination hX' - A * hs₈ + C * hb₈
  set u : ℂ := C * τ + ((c ^ 2 : ℤ) : ℂ); set γτ : ℂ := (A * τ + B) / u
  set c2 : ℂ := ((c ^ 2 : ℤ) : ℂ); set p : ℂ := (pi : ℂ) * I
  have A1 : u ≠ 0 := (zF9 hX' hτ).2; have L4 : (B : ℂ) = 8 * b₈ := by exact_mod_cast hb₈
  have D7 : (C : ℂ) = 8 * c₈ := by exact_mod_cast hc₈
  have F5 : ∀ (v : ℂ) (k : ℤ), (C : ℂ) * v = k →
      zA2 v γτ = u ^ ((1 : ℂ) / 2) * exp (-p * C * c2 * v ^ 2) * zA2 (c2 * v) τ :=
    fun v k F' => by
      rw [zGz hC C2 A8 hX' v hτ, zA2, show v * u = c2 * v + k * τ by
        rw [← F']; dsimp only [u, c2]; ring, zGv, ← zA2, ← mul_assoc,
        mul_assoc (u ^ _), ← exp_add, ← F']; dsimp only [u, p, c2]; congr 3; ring
  have h10 : ∀ (v : ℂ) (k : ℤ), (C : ℂ) * v = k →
      zA1 v γτ = u ^ ((1 : ℂ) / 2) * exp (-p * C * c2 * v ^ 2) * zA1 (c2 * v) τ :=
    fun v k F' => by
      rw [zA1, ← zA2, zGz hC C2 A8 hX' (v + γτ / 2) hτ]; set K : ℤ := k + 4 * a₈
      have L5 : (K : ℂ) = C * v + (A - 1) / 2 := by
        rw [show (K : ℂ) = k + 4 * a₈ by dsimp only [K]; push_cast; rfl, ← F',
          show (A : ℂ) - 1 = 8 * a₈ by exact_mod_cast ha₈]; ring
      rw [zA2, show (v + γτ / 2) * u = (c2 * v + τ / 2 + K * τ) + ((4 * b₈ : ℤ) : ℂ) by
          rw [L5, show (v + γτ / 2) * u = v * u + γτ * u / 2 by ring,
            show γτ * u = A * τ + B from div_mul_cancel₀ _ A1, L4]
          dsimp only [u, c2]; push_cast; ring, zFx, zGv, zA1]
      have G0 : (A : ℂ) * c ^ 2 - B * C = 1 := by exact_mod_cast hX'
      have P2 : γτ / 4 + C * u * (v + γτ / 2) ^ 2 =
          C * u * v ^ 2 + C * v * (A * τ + B) + A * (A * τ + B) / 4 :=
        mul_left_cancel₀ (mul_ne_zero (by norm_num) A1) <|
          (show (4 : ℂ) * u * _ = 4 * C * u ^ 2 * v ^ 2 + 4 * C * u * v * (A * τ + B) +
            (A * τ + B + C * (A * τ + B) ^ 2) by dsimp only [γτ]; field_simp [A1]; ring).trans
            (by dsimp only [u]; push_cast; linear_combination -((A : ℂ) * τ + B) * G0)
      have P3 : (A : ℂ) * B = 8 * (A * b₈) := by rw [L4]; ring
      have L6 : exp (p * γτ / 4 + p * v) * exp (p * C * u * (v + γτ / 2) ^ 2) *
          exp (-(pi : ℂ) * I * (K ^ 2 * τ + 2 * K * (c2 * v + τ / 2))) =
          exp (-p * C * c2 * v ^ 2) * exp (p * τ / 4 + p * (c2 * v)) := by
        rw [← exp_add, ← exp_add, ← exp_add, show p * γτ / 4 + p * v +
            p * C * u * (v + γτ / 2) ^ 2 + -(pi : ℂ) * I * (K ^ 2 * τ + 2 * K * (c2 * v + τ / 2)) =
          (-p * C * c2 * v ^ 2 + (p * τ / 4 + p * (c2 * v))) + p * ((2 * (A * b₈) : ℤ) : ℂ) by
            rw [L5, show p * γτ / 4 + p * v + p * C * u * (v + γτ / 2) ^ 2 =
              p * v + p * (γτ / 4 + C * u * (v + γτ / 2) ^ 2) by ring, P2]
            dsimp only [u, c2, p]; push_cast
            linear_combination ((1 : ℂ) / 4 * pi * I) * P3 - (pi * I * v) * G0,
          exp_add, zDd ⟨A * b₈, rfl⟩, mul_one]
      dsimp only [p] at L6
      linear_combination u ^ ((1 : ℂ) / 2) * jacobiTheta₂ (c2 * v + τ / 2) τ * L6
  have L7 : (C : ℂ) * (z + 1 / 2) = ((2 * m + 4 * c₈ : ℤ) : ℂ) := by
    push_cast; rw [mul_add, hz, D7]; ring
  have hμh : exp (-p * C * c2 * (z + 1 / 2) ^ 2) = exp (-p * C * c2 * z ^ 2) := by
    set M : ℤ := -(m + c₈) * c ^ 2
    rw [show -p * C * c2 * (z + 1 / 2) ^ 2 = -p * C * c2 * z ^ 2 + p * ((2 * M : ℤ) : ℂ) by
      dsimp only [M, c2]; push_cast
      linear_combination -(p * c ^ 2) * hz - ((1 : ℂ) / 4 * p * c ^ 2) * D7,
      exp_add, zDd ⟨M, rfl⟩, mul_one]
  have E8 : c2 * (z + 1 / 2) = (c2 * z + 1 / 2) + ((4 * s₈ : ℤ) : ℂ) := by
    have C4 : c2 - 1 = 8 * s₈ := by dsimp only [c2]; exact_mod_cast hs₈
    push_cast; linear_combination (1 : ℂ) / 2 * C4
  have A0 : -p = -(pi : ℂ) * I := by dsimp only [p]; ring
  refine ⟨by simpa only [A0] using F5 z (2 * m) (by push_cast; exact hz), ?_,
    by simpa only [A0] using h10 z (2 * m) (by push_cast; exact hz), ?_⟩
  · rw [zA0, ← zA2, F5 _ _ L7, hμh, A0, zA2, E8, zFx, ← zA0]
  · rw [zE5, h10 _ _ L7, hμh, A0, E8]
    have hp : zA1 ((c2 * z + 1 / 2) + ((4 * s₈ : ℤ) : ℂ)) τ = zA1 (c2 * z + 1 / 2) τ := by
      simp only [zA1]; rw [add_right_comm _ _ (τ / 2), zFx,
        show p * τ / 4 + p * ((c2 * z + 1 / 2) + ((4 * s₈ : ℤ) : ℂ)) =
          (p * τ / 4 + p * (c2 * z + 1 / 2)) + p * ((2 * (2 * s₈) : ℤ) : ℂ) by push_cast; ring,
        exp_add, zDd ⟨2 * s₈, rfl⟩, mul_one]
    rw [hp, zE5]; ring

private lemma zH1 {A B κ c : ℤ} {d : ℕ} (hd : 0 < d) (hκ : 0 < κ) (A9 : 8 ∣ B)
    (hdκ : 8 * (d : ℤ) ∣ κ) (hX' : A * c ^ 2 - B * κ = 1) {σ : ℂ} (hσ : 0 < σ.im) :
    let u : ℂ := κ * σ + ((c ^ 2 : ℤ) : ℂ)
    zA2 0 (d * ((A * σ + B) / u)) = u ^ ((1 : ℂ) / 2) * zA2 0 (d * σ) ∧
    zA0 0 (d * ((A * σ + B) / u)) = u ^ ((1 : ℂ) / 2) * zA0 0 (d * σ) ∧
    zA1 0 (d * ((A * σ + B) / u)) = u ^ ((1 : ℂ) / 2) * zA1 0 (d * σ) := by
  obtain ⟨q, hq⟩ := hdκ; have hκe : κ = d * (8 * q) := by linarith
  have hC' : 0 < 8 * q := by have := Int.natCast_pos.mpr hd; nlinarith
  have h4 := zH0 hC' (dvd_mul_of_dvd_right A9 _) ⟨q, rfl⟩
    (show A * c ^ 2 - d * B * (8 * q) = 1 by rw [← hX', hκe]; ring) (z := 0) (m := 0)
    (by simp only [mul_zero, Int.cast_zero]) (zF8 hd hσ)
  have hu' : ((8 * q : ℤ) : ℂ) * (d * σ) + ((c ^ 2 : ℤ) : ℂ) = κ * σ + ((c ^ 2 : ℤ) : ℂ) := by
    rw [show (κ : ℂ) = d * ((8 * q : ℤ) : ℂ) by exact_mod_cast hκe]; ring
  have hγ' : ((A : ℂ) * (d * σ) + (((d : ℤ) * B : ℤ) : ℂ)) /
      (((8 * q : ℤ) : ℂ) * (d * σ) + ((c ^ 2 : ℤ) : ℂ)) =
      d * ((A * σ + B) / (κ * σ + ((c ^ 2 : ℤ) : ℂ))) := by rw [hu']; push_cast; ring
  dsimp only [] at h4; rw [hγ', hu'] at h4
  simp only [zero_pow two_ne_zero, mul_zero, exp_zero, mul_one] at h4
  exact ⟨h4.1, h4.2.1, h4.2.2.1⟩

private lemma zHs (g : JacobiFunc) (a : ℤ) {b D : ℕ} (hb : 0 < b) (hD : 0 < D)
    {A B κ c : ℤ} (hκ : 0 < κ) (A9 : 8 ∣ B) (P4 : 8 * (b : ℤ) * D ∣ κ)
    (hX' : A * c ^ 2 - B * κ = 1) {σ : ℂ} (hσ : 0 < σ.im) :
    zDf g ((a : ℝ) / b) (D * ((A * σ + B) / (κ * σ + ((c ^ 2 : ℤ) : ℂ)))) =
      zDf g (((a * c ^ 2 : ℤ) : ℝ) / b) (D * σ) := by
  obtain ⟨q, hq⟩ := P4; set C' : ℤ := 8 * b * q
  have hκe : κ = D * C' := by dsimp only [C']; linarith
  have hC' : 0 < C' := by have := Int.natCast_pos.mpr hD; nlinarith
  set u : ℂ := κ * σ + ((c ^ 2 : ℤ) : ℂ); set z : ℂ := (((a : ℝ) / b : ℝ) : ℂ) / 2
  have hu' : (C' : ℂ) * (D * σ) + ((c ^ 2 : ℤ) : ℂ) = u := by
    dsimp only [u]; rw [show (κ : ℂ) = D * C' by exact_mod_cast hκe]; ring
  have C5 := zH0 hC' (dvd_mul_of_dvd_right A9 (D : ℤ))
    ⟨b * q, by dsimp only [C']; ring⟩ (show A * c ^ 2 - D * B * C' = 1 by rw [← hX', hκe]; ring)
    (z := z) (m := 2 * q * a) (by
      have D1 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      dsimp only [z, C']; push_cast; field_simp [D1]; ring) (zF8 hD hσ)
  dsimp only [] at C5
  rw [show ((A : ℂ) * (D * σ) + (((D : ℤ) * B : ℤ) : ℂ)) /
      (C' * (D * σ) + ((c ^ 2 : ℤ) : ℂ)) = D * ((A * σ + B) / u) by rw [hu']; push_cast; ring,
    hu', show ((c ^ 2 : ℤ) : ℂ) * z = ((((a * c ^ 2 : ℤ) : ℝ) / b : ℝ) : ℂ) / 2 by
      dsimp only [z]; push_cast; ring] at C5
  have D4 := zH1 hD hκ A9 ⟨b * q, by linarith⟩ hX' hσ; dsimp only [] at D4
  have G1 := zF7 (zF9 hX' hσ).2
  have hμ0 := mul_ne_zero G1 (exp_ne_zero (-(pi : ℂ) * I * C' * ((c ^ 2 : ℤ) : ℂ) * z ^ 2))
  set r₂ := ((a * c ^ 2 : ℤ) : ℝ) / b
  have hs : zCw ((a : ℝ) / b) (D * ((A * σ + B) / u)) = zCw r₂ (D * σ) := by
    dsimp only [zCw]
    rw [D4.1, D4.2.2, C5.2.2.2, C5.2.1, mul_div_mul_left _ _ G1, mul_div_mul_left _ _ hμ0]
  have hc : zCx ((a : ℝ) / b) (D * ((A * σ + B) / u)) = zCx r₂ (D * σ) := by
    dsimp only [zCx]
    rw [D4.2.1, D4.2.2, C5.2.2.1, C5.2.1, mul_div_mul_left _ _ G1, mul_div_mul_left _ _ hμ0]
  have hd : zCh ((a : ℝ) / b) (D * ((A * σ + B) / u)) = zCh r₂ (D * σ) := by
    dsimp only [zCh]
    rw [D4.2.1, D4.1, C5.1, C5.2.1, mul_div_mul_left _ _ G1, mul_div_mul_left _ _ hμ0]
  cases g <;> simp only [zDf, hs, hc, hd]

private noncomputable def zDt {m : ℕ} (u : Fin m → ℕ) (σ : ℂ) : Fin m ⊕ Fin m ⊕ Fin m → ℂ :=
  Sum.elim (fun j => zA2 0 (u j * σ))
    (Sum.elim (fun j => zA0 0 (u j * σ)) (fun j => zA1 0 (u j * σ)))

private lemma zFy (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (zA2 z) τ ∧ DifferentiableAt ℂ (zA0 z) τ ∧
    DifferentiableAt ℂ (zA1 z) τ ∧ DifferentiableAt ℂ (zA3 z) τ := by
  have h10 : ∀ v, DifferentiableAt ℂ (zA1 v) τ := fun v =>
    ((((differentiableAt_id.const_mul _).div_const _).add (differentiableAt_const _)).cexp).mul
      (DifferentiableAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (f := fun t => (v + t / 2, t)) τ (hasFDerivAt_jacobiTheta₂ (v + τ / 2) hτ).differentiableAt
        (((differentiableAt_const v).add (differentiableAt_id.div_const 2)).prodMk
          differentiableAt_id))
  refine ⟨differentiableAt_jacobiTheta₂_snd z hτ, differentiableAt_jacobiTheta₂_snd (z + 1 / 2) hτ,
    h10 z, ?_⟩
  rw [show zA3 z = fun t => -zA1 (z + 1 / 2) t from funext (zE5 z)]
  exact (h10 (z + 1 / 2)).neg

private lemma zHt (g : JacobiFunc) (a : ℤ) {b : ℕ} (hb : 0 < b)
    (hG : Int.gcd a b = 1) (hP' : g.HasNoPole a b) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (zDf g ((a : ℝ) / b)) τ := by
  set r : ℝ := (a : ℝ) / b; have B5 : ((r / 2 : ℝ) : ℂ) = (r : ℂ) / 2 := by push_cast; rfl
  have d0 := zFy 0 hτ; have dr := zFy (r / 2) hτ
  have z0 := zA6 0 hτ; simp only [ofReal_zero] at z0
  have zr := zA6 (r / 2) hτ
  have D8 : zA0 ((r : ℂ) / 2) τ ≠ 0 := B5 ▸ zr.2.1
  have sd : DifferentiableAt ℂ (zCw r) τ :=
    (d0.1.div d0.2.2.1 z0.2.2.1).mul (dr.2.2.2.div dr.2.1 D8)
  have cd : DifferentiableAt ℂ (zCx r) τ :=
    (d0.2.1.div d0.2.2.1 z0.2.2.1).mul (dr.2.2.1.div dr.2.1 D8)
  have dd : DifferentiableAt ℂ (zCh r) τ := (d0.2.1.div d0.1 z0.1).mul (dr.1.div dr.2.1 D8)
  have I2 : zCh r τ ≠ 0 := mul_ne_zero (div_ne_zero z0.2.1 z0.1) (div_ne_zero (B5 ▸ zr.1) D8)
  have I3 : ¬ (b = 1 ∧ Even a) → zCw r τ ≠ 0 := fun hp =>
    mul_ne_zero (div_ne_zero z0.1 z0.2.2.1) (div_ne_zero (B5 ▸ zr.2.2.2.2 fun m hm =>
      zE7 hb hG hp (by
        rw [show pi * r / 2 = pi * (r / 2) by ring, hm, mul_comm, sin_int_mul_pi])) D8)
  have I4 : ¬ (b = 1 ∧ Odd a) → zCx r τ ≠ 0 := fun hp =>
    mul_ne_zero (div_ne_zero z0.2.1 z0.2.2.1) (div_ne_zero (B5 ▸ zr.2.2.2.1 fun m hm =>
      zD9 hb hG hp (by
        rw [show pi * r / 2 = pi * (r / 2) by ring, hm,
          show pi * ((m : ℝ) + 1 / 2) = m * pi + pi / 2 by ring,
          cos_add_pi_div_two, sin_int_mul_pi, neg_zero])) D8)
  cases g with
  | sn => exact sd | cn => exact cd | dn => exact dd
  | ns => exact (differentiableAt_const 1).div sd (I3 hP')
  | nc => exact (differentiableAt_const 1).div cd (I4 hP')
  | nd => exact (differentiableAt_const 1).div dd I2
  | sc => exact sd.div cd (I4 hP') | cs => exact cd.div sd (I3 hP')
  | sd => exact sd.div dd I2 | ds => exact dd.div sd (I3 hP')
  | cd => exact cd.div dd I2 | dc => exact dd.div cd (I4 hP')

private noncomputable def zEu {ι : Type*} [Fintype ι] (e : ℕ) (V : ι → ℂ)
    (P : MvPolynomial ι ℂ) : ℂ :=
  ∑ x ∈ P.support with (∑ i, x i) = e, coeff x P * ∏ i, V i ^ x i

private lemma zFz {ι : Type*} [Fintype ι] (V : ι → ℂ) (P : MvPolynomial ι ℂ) (N : ℕ)
    (hN : ∀ x ∈ P.support, (∑ i, x i) < N) (w : ℂ) :
    eval (w • V) P = ∑ e ∈ range N, zEu e V P * w ^ e := by
  rw [eval_eq', show (∑ x ∈ P.support, coeff x P * ∏ i, (w • V) i ^ x i) =
    ∑ x ∈ P.support, (coeff x P * ∏ i, V i ^ x i) * w ^ (∑ i, x i) from sum_congr rfl fun x _ => by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]; ring]
  simp only [zEu, sum_mul]; symm
  refine (sum_congr rfl fun e _ => sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]).trans
    (sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (hN x hx))
      fun x => (coeff x P * ∏ i, V i ^ x i) * w ^ (∑ i, x i))

private lemma zHu {N : ℕ} (c : ℕ → ℂ) {w : ℕ → ℂ} (hw : Injective w)
    (hz : ∀ j, ∑ e ∈ range N, c e * w j ^ e = 0) {e : ℕ} (he : e ∈ range N) : c e = 0 := by
  let R : Polynomial ℂ := ∑ k ∈ range N, Polynomial.C (c k) * Polynomial.X ^ k
  have hR : R = 0 := by
    by_contra B8
    have P5 : R.natDegree ≤ N := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (mem_range.mp hk).le
    let S := (range (N + 1)).image w
    have hU : S.val ≤ R.roots := val_le_iff_val_subset.mpr fun z hz' => by
      obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_def.mpr hz')
      rw [Polynomial.mem_roots B8, Polynomial.IsRoot, Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] using hz j
    have E1 := (Multiset.card_le_card hU).trans (Polynomial.card_roots' R)
    have hc : S.val.card = N + 1 := by
      rw [← card_def, card_image_of_injective _ hw, card_range]
    omega
  have hc : R.coeff e = c e := by
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos he]
  rw [← hc, hR, Polynomial.coeff_zero]

private lemma zHv (g : JacobiFunc) (a : ℤ) {b n : ℕ} (hb : 0 < b)
    (hG : Int.gcd a b = 1) (hP' : g.HasNoPole a b)
    (hR' : IsComplexFractionalThetanullRational
      (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ n)) :
    ∃ (k₀ : ℝ) (L : ℕ), k₀ ∈ Ioo (0 : ℝ) 1 ∧ 0 < L ∧ 2 * b ∣ L ∧ ∀ c : ℤ, Int.gcd c L = 1 →
      g.eval (((a * c ^ 2 : ℤ) : ℝ) * ellipticK k₀ / b) k₀ ^ n =
        g.eval ((a : ℝ) * ellipticK k₀ / b) k₀ ^ n := by
  obtain ⟨m, s, P, Q, hs, ⟨k₀, hk₀, hQ₀⟩, hE⟩ := hR'; let D : ℕ := ∏ j : Fin m, (s j).den
  have hD : 0 < D := prod_pos fun j _ => (s j).pos
  let u : Fin m → ℕ := fun j => (s j).num.toNat * ∏ i ∈ univ.erase j, (s i).den
  have hu : ∀ j, 0 < u j := fun j => by
    have := Rat.num_pos.mpr (hs j); exact Nat.mul_pos (by omega) (prod_pos fun i _ => (s i).pos)
  have P6 : ∀ j, s j = (u j : ℚ) / D := fun j => by
    have P7 : (u j : ℚ) = (s j).num * ((∏ i ∈ univ.erase j, (s i).den : ℕ) : ℚ) := by
      simp only [u, Nat.cast_mul]; congr 1
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr (hs j)).le
    have B6 : ((∏ i ∈ univ.erase j, (s i).den : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (prod_pos fun i _ => (s i).pos).ne'
    rw [P7, show D = (s j).den * ∏ i ∈ univ.erase j, (s i).den from
        (mul_prod_erase univ (fun i => (s i).den) (mem_univ j)).symm,
      Nat.cast_mul, mul_div_mul_right _ _ B6, eq_div_iff (Nat.cast_ne_zero.mpr (s j).den_nz),
      Rat.mul_den_eq_num]
  have L8 : ∀ y > 0, ∀ k ∈ Ioo (0 : ℝ) 1, ellipticNome k = Real.exp (-pi * (D * y)) →
      fracThetanullVec s k = zDt u (I * y) := fun y hy k _ hqk => by
    have D5 : ∀ j, ellipticNome k ^ (s j : ℝ) = Real.exp (-pi * (u j * y)) := fun j => by
      rw [hqk, ← Real.exp_mul, P6 j]; push_cast
      have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'; congr 1; field_simp [hD0]
    have I5 : ∀ j, I * (((u j : ℝ) * y : ℝ) : ℂ) = u j * (I * y) := fun _ => by push_cast; ring
    have up := fun j => mul_pos (Nat.cast_pos.mpr (hu j)) hy
    ext (j | j | j)
    · simp only [fracThetanullVec, zDt, Sum.elim_inl, D5 j, zAd (up j), I5 j]
    · simp only [fracThetanullVec, zDt, Sum.elim_inr, Sum.elim_inl, D5 j,
        zAk (up j), I5 j]
    · simp only [fracThetanullVec, zDt, Sum.elim_inr, D5 j, zAs (up j), I5 j]
  let H : ℂ → ℂ := fun σ =>
    eval (zDt u σ) Q * zDf g ((a : ℝ) / b) (D * σ) ^ n - eval (zDt u σ) P
  have L9 : ∀ {σ : ℂ}, (∀ i, DifferentiableAt ℂ (fun t => zDt u t i) σ) →
      ∀ R, DifferentiableAt ℂ (fun t => eval (zDt u t) R) σ := fun hv R => by
    induction R using MvPolynomial.induction_on with
    | C c => simpa only [eval_C] using differentiableAt_const c
    | add p₁ p₂ i₁ i₂ => simp only [eval_add]; exact i₁.add i₂
    | mul_X p i ih => simp only [eval_mul, eval_X]; exact ih.mul (hv i)
  have P8 : DifferentiableOn ℂ H {σ | 0 < σ.im} := fun σ hσ => by
    have cm : ∀ c : ℂ, DifferentiableAt ℂ (fun x : ℂ => c * x) σ :=
      fun _ => differentiableAt_id.const_mul _
    have d := fun j => zFy 0 (zF8 (hu j) hσ)
    have hv : ∀ i, DifferentiableAt ℂ (fun t => zDt u t i) σ := by
      rintro (j | j | j); exacts [(d j).1.comp σ (cm _), (d j).2.1.comp σ (cm _),
        (d j).2.2.1.comp σ (cm _)]
    exact (((L9 hv Q).mul (((zHt g a hb hG hP' (zF8 hD hσ)).comp σ (cm _)).pow n)).sub
      (L9 hv P)).differentiableWithinAt
  have P9 : ∀ y : ℝ, 0 < y → H (I * y) = 0 := fun y hy => by
    have E' := mul_pos (Nat.cast_pos.mpr hD) hy
    obtain ⟨k, hk, hqk⟩ := zBs E'; have h1 := hE k hk
    rw [L8 y hy k hk hqk, ofReal_pow,
      show (a : ℝ) * ellipticK k / b = ((a : ℝ) / b) * ellipticK k by ring,
      zE1 g hk E' hqk _,
      show I * (((D : ℝ) * y : ℝ) : ℂ) = D * (I * y) by push_cast; ring] at h1
    exact sub_eq_zero.mpr h1
  have P' : ∀ {σ : ℂ}, 0 < σ.im → H σ = 0 := by
    have hJ := (Complex.analyticOnNhd_iff_differentiableOn
      (isOpen_lt continuous_const continuous_im)).mpr P8
    have B7 : Tendsto (fun t : ℕ => I * (((1 : ℝ) + 1 / (t + 1) : ℝ) : ℂ)) atTop
        (nhdsWithin I {I}ᶜ) := tendsto_nhdsWithin_iff.mpr ⟨by
      have h1 : Tendsto (fun t : ℕ => (1 : ℝ) + 1 / (t + 1)) atTop (nhds 1) := by
        simpa only [add_zero] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [comp_def, ofReal_one, mul_one] using
        ((continuous_ofReal.tendsto 1).comp h1).const_mul I,
      Eventually.of_forall fun t he => by
        have hi := congr_arg Complex.im he
        simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, one_mul, zero_mul, zero_add] at hi
        linarith [show (0 : ℝ) < 1 / (t + 1) by positivity]⟩
    exact fun {σ} hσ => hJ.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected (by change 0 < I.im; simp only [I_im, zero_lt_one])
      (B7.frequently (Frequently.of_forall fun t => P9 _ (by positivity))) hσ
  have B0 := zA9 hk₀; set y₀ : ℝ := -Real.log (ellipticNome k₀) / (pi * D)
  have B1 : 0 < y₀ :=
    div_pos (neg_pos.mpr (Real.log_neg B0.1 B0.2)) (mul_pos pi_pos (Nat.cast_pos.mpr hD))
  have A5 : ellipticNome k₀ = Real.exp (-pi * (D * y₀)) := by
    have H9 := pi_ne_zero; have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    rw [show -pi * ((D : ℝ) * y₀) = Real.log (ellipticNome k₀) by
      dsimp only [y₀]; field_simp [H9, hD0], Real.exp_log B0.1]
  set σ₀ : ℂ := I * y₀; have hσi : 0 < σ₀.im := zEh B1
  have hσ0 : σ₀ ≠ 0 := fun h => by simp only [h, zero_im, lt_self_iff_false] at hσi
  set V₀ := zDt u σ₀
  have Q0 : eval V₀ Q ≠ 0 := by simpa only [V₀, σ₀, L8 y₀ B1 k₀ hk₀ A5] using hQ₀
  let L : ℕ := 8 * b * D * ∏ j, u j
  have G2 : 0 < L :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hb) hD) (prod_pos fun j _ => hu j)
  have hB' : 2 * b ∣ L := ⟨4 * D * ∏ j, u j, by dsimp only [L]; ring⟩
  let sR (R : MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℂ) := ∑ x ∈ R.support, ∑ i, x i
  let N : ℕ := sR Q + sR P + 1
  have L' : ∀ R, sR R < N → ∀ x ∈ R.support, (∑ i, x i) < N := fun R hN x hx =>
    lt_of_le_of_lt (single_le_sum (f := fun y : _ →₀ ℕ => ∑ i, y i) (fun _ _ => Nat.zero_le _) hx)
      hN
  have M0 := L' Q (by dsimp only [N]; omega); have Q1 := L' P (by dsimp only [N]; omega)
  have M1 : ∀ c : ℤ, Int.gcd c L = 1 → ∀ e ∈ range N,
      zEu e V₀ Q * zDf g (((a * c ^ 2 : ℤ) : ℝ) / b) (D * σ₀) ^ n =
        zEu e V₀ P := fun c hcL => by
    set α := zDf g (((a * c ^ 2 : ℤ) : ℝ) / b) (D * σ₀)
    have E7 : Odd c := zCp hcL (dvd_trans (dvd_mul_right 2 b) hB')
    have E5 : c ≠ 0 := by rintro rfl; obtain ⟨t, ht⟩ := E7; omega
    let κ : ℕ → ℤ := fun j => L * (1 + j * (c.natAbs : ℤ))
    let z : ℕ → ℂ := fun j => (κ j : ℂ) * σ₀ + (c ^ 2 : ℤ)
    let w : ℕ → ℂ := fun j => z j ^ ((1 : ℂ) / 2)
    have M2 : ∀ j, w j ^ 2 = z j := fun j => by
      have B8 : z j ≠ 0 := fun h => by
        have hi : 0 < (z j).im := by
          simp only [z, add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
          exact mul_pos (Int.cast_pos.mpr (mul_pos (Int.natCast_pos.mpr G2) (by positivity))) hσi
        simp only [h, zero_im, lt_self_iff_false] at hi
      dsimp only [w]; rw [sq, cpow_def_of_ne_zero B8, ← exp_add,
        show Complex.log _ * ((1 : ℂ) / 2) + Complex.log _ * (1 / 2) = Complex.log _ by ring,
        exp_log B8]
    have Q2 : Injective w := fun j₁ j₂ hj => by
      have h1 : (κ j₁ : ℂ) = κ j₂ :=
        mul_right_cancel₀ hσ0 (add_right_cancel (show z j₁ = z j₂ by rw [← M2, ← M2, hj]))
      have h2 := mul_left_cancel₀ (Int.natCast_ne_zero.mpr G2.ne') (by exact_mod_cast h1)
      have hca : (c.natAbs : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Int.natAbs_ne_zero.mpr E5)
      exact_mod_cast mul_right_cancel₀ hca (by linarith : (j₁ : ℤ) * c.natAbs = j₂ * c.natAbs)
    refine fun e he => sub_eq_zero.mp
      (zHu (fun k => zEu k V₀ Q * α ^ n - zEu k V₀ P) Q2 (fun j => ?_) he)
    have hκp : 0 < κ j := mul_pos (Int.natCast_pos.mpr G2) (by positivity)
    have Q3 : Nat.Coprime c.natAbs (1 + (j : ℤ) * c.natAbs).natAbs :=
      Nat.coprime_of_dvd' fun p _ p1 p2 => Int.ofNat_dvd.mp (by
        rw [Nat.cast_one, show (1 : ℤ) = (1 + j * (c.natAbs : ℤ)) - j * c.natAbs by ring]
        exact dvd_sub (Int.ofNat_dvd_left.mpr p2) (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr p1) _))
    have D6 : Nat.Coprime c.natAbs 2 := zDc hcL (dvd_trans (dvd_mul_right 2 b) hB')
    have hO' : Int.gcd (c ^ 2) (8 * κ j) = 1 := by
      change Nat.Coprime (c ^ 2).natAbs (8 * κ j).natAbs
      simp only [κ, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast]
      exact ((D6.pow_right 3).mul_right
        ((show Nat.Coprime c.natAbs L from hcL).mul_right Q3)).pow_left 2
    set Aj := Int.gcdA (c ^ 2) (8 * κ j); set Bj := -8 * Int.gcdB (c ^ 2) (8 * κ j)
    have E9 : Aj * c ^ 2 - Bj * κ j = 1 := by
      have hb' := Int.gcd_eq_gcd_ab (c ^ 2) (8 * κ j); rw [hO', Nat.cast_one] at hb'
      dsimp only [Aj, Bj]; linarith
    have A9 : 8 ∣ Bj := ⟨-Int.gcdB _ _, by dsimp only [Bj]; ring⟩
    set γj : ℂ := (Aj * σ₀ + Bj) / (κ j * σ₀ + ((c ^ 2 : ℤ) : ℂ))
    have hLκ : (L : ℤ) ∣ κ j := ⟨_, rfl⟩
    have Q4 : zDt u γj = w j • V₀ := by
      have C4 : ∀ r, 8 * (u r : ℤ) ∣ κ j := fun r => by
        obtain ⟨q, hq⟩ := dvd_prod_of_mem u (mem_univ r)
        exact dvd_trans ⟨b * D * q, by simp only [L, hq]; push_cast; ring⟩ hLκ
      have d := fun r => zH1 (hu r) hκp A9 (C4 r) E9 hσi
      ext (r | r | r); exacts [(d r).1, (d r).2.1, (d r).2.2]
    have h0 : H γj = 0 := P' (zF9 E9 hσi).1; dsimp only [H] at h0; rw [Q4] at h0
    dsimp only [γj] at h0; rw [zHs g a hb hD hκp A9
        (dvd_trans ⟨((∏ i, u i : ℕ) : ℤ), by simp only [L]; push_cast; rfl⟩ hLκ) E9 hσi,
      zFz V₀ Q N M0 (w j), zFz V₀ P N Q1 (w j), sum_mul, ← sum_sub_distrib] at h0
    exact (sum_congr rfl fun _ _ => by dsimp only [α]; ring).trans h0
  have Q5 : ∃ e ∈ range N, zEu e V₀ Q ≠ 0 := by
    by_contra h; push Not at h; have h1 := zFz V₀ Q N M0 1
    rw [one_smul, sum_eq_zero fun e he => by rw [h e he, zero_mul]] at h1; exact Q0 h1
  obtain ⟨e₀, C6, Q6⟩ := Q5; refine ⟨k₀, L, hk₀, G2, hB', fun c hcL => ?_⟩
  have M3 := M1 1 (Int.gcd_one_left L) e₀ C6; simp only [one_pow, mul_one] at M3
  have F9 := mul_left_cancel₀ Q6 ((M1 c hcL e₀ C6).trans M3.symm)
  have E' := mul_pos (Nat.cast_pos.mpr hD) B1
  rw [show (D : ℂ) * σ₀ = I * (((D : ℝ) * y₀ : ℝ) : ℂ) by simp only [σ₀]; push_cast; ring,
    ← zE1 g hk₀ E' A5, ← zE1 g hk₀ E' A5,
    ← ofReal_pow, ← ofReal_pow] at F9
  simpa only [mul_div_right_comm] using ofReal_injective F9

private lemma zG0 {m L : ℕ} (hL : 0 < L) {c₀ : ℤ} (hG : Int.gcd c₀ m = 1) :
    ∃ c : ℤ, (m : ℤ) ∣ c - c₀ ∧ Int.gcd c L = 1 := by
  let _ : DecidablePred (fun p : ℕ => Nat.Prime p ∧ p ∣ L ∧ ¬ p ∣ m) := Classical.decPred _
  let S := (range (L + 1)).filter fun p => Nat.Prime p ∧ p ∣ L ∧ ¬ p ∣ m; let M : ℕ := ∏ p ∈ S, p
  have Q7 : Int.gcd (m : ℤ) M = 1 := Nat.coprime_prod_right_iff.mpr fun p hp =>
    ((mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2.2).symm
  have Q8 : (m : ℤ) * Int.gcdA m M + M * Int.gcdB m M = 1 := by
    have h := Int.gcd_eq_gcd_ab m M; rw [Q7, Nat.cast_one] at h; exact h.symm
  set c : ℤ := c₀ + (1 - c₀) * Int.gcdA m M * m
  have M4 : (m : ℤ) ∣ c - c₀ := ⟨(1 - c₀) * Int.gcdA m M, by dsimp only [c]; ring⟩
  have Q9 : (M : ℤ) ∣ c - 1 := ⟨-(1 - c₀) * Int.gcdB m M, by
    dsimp only [c]; linear_combination (1 - c₀) * Q8⟩
  refine ⟨c, M4, ?_⟩
  by_contra B8; obtain ⟨p, B6, M5⟩ := Nat.exists_prime_and_dvd B8
  have M6 : (p : ℤ) ∣ c := Int.ofNat_dvd_left.mpr (dvd_trans M5 (Nat.gcd_dvd_left _ _))
  have M7 : p ∣ L := dvd_trans M5 (Nat.gcd_dvd_right _ _)
  by_cases I6 : p ∣ m
  · have D0 : (p : ℤ) ∣ c₀ := by
      simpa only [sub_sub_cancel] using dvd_sub M6 (dvd_trans (Int.ofNat_dvd.mpr I6) M4)
    exact B6.not_dvd_one (hG ▸ Int.ofNat_dvd.mp (Int.dvd_coe_gcd D0 (Int.ofNat_dvd.mpr I6)))
  · have Q' : p ∈ S := mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hL M7)), B6, M7, I6⟩
    have R0 : (p : ℤ) ∣ 1 := by
      simpa only [sub_sub_cancel] using
        dvd_sub M6 (dvd_trans (Int.ofNat_dvd.mpr (dvd_prod_of_mem _ Q')) Q9)
    exact B6.not_dvd_one (Int.ofNat_dvd.mp R0)

private lemma zHw {b L : ℕ} (hb : 0 < b) (hL : 0 < L)
    (R1 : ∀ c : ℤ, Int.gcd c L = 1 → 2 * (b : ℤ) ∣ c ^ 2 - 1 ∨ 2 * (b : ℤ) ∣ c ^ 2 + 1) :
    IsAdmissibleDn b := by
  have M8 : ∀ {d : ℕ}, d ∣ b → ∀ c₀ : ℤ, Int.gcd c₀ (2 * d) = 1 →
      2 * (d : ℤ) ∣ c₀ ^ 2 - 1 ∨ 2 * (d : ℤ) ∣ c₀ ^ 2 + 1 := fun {d} R2 c₀ I0 => by
    obtain ⟨c, F4, hcL⟩ := zG0 hL I0
    have M9 : 2 * (d : ℤ) ∣ 2 * b := mul_dvd_mul_left 2 (Int.ofNat_dvd.mpr R2)
    have F0 : 2 * (d : ℤ) ∣ c ^ 2 - c₀ ^ 2 := by
      rw [show c ^ 2 - c₀ ^ 2 = (c - c₀) * (c + c₀) by ring]
      exact dvd_mul_of_dvd_left (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using F4) _
    refine (R1 c hcL).imp (fun h => ?_) fun h => ?_
    · rw [show c₀ ^ 2 - 1 = (c ^ 2 - 1) - (c ^ 2 - c₀ ^ 2) by ring]
      exact dvd_sub (dvd_trans M9 h) F0
    · rw [show c₀ ^ 2 + 1 = (c ^ 2 + 1) - (c ^ 2 - c₀ ^ 2) by ring]
      exact dvd_sub (dvd_trans M9 h) F0
  have p3 := Nat.prime_three; have p5 := Nat.prime_five
  have p7 : Nat.Prime 7 :=
    Nat.prime_def_lt.mpr ⟨by omega, fun m hm7 hmd => by interval_cases m <;> omega⟩
  have R3 : ∀ p, Nat.Prime p → p ∣ b → p = 2 ∨ p = 3 ∨ p = 5 := fun p hp R4 => by
    rcases lt_or_ge p 7 with S1 | S2
    · have := hp.two_le
      have n4 : p ≠ 4 := by
        rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 2) (by omega) (by omega) hp
      have n6 : p ≠ 6 := by
        rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 3) (by omega) (by omega) hp
      omega
    · exfalso
      have C1 : Int.gcd (3 : ℤ) (2 * p) = 1 := p3.coprime_iff_not_dvd.mpr fun h =>
        (p3.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num))
          fun h1 => by have := (hp.dvd_iff_eq p3.ne_one).mp h1; omega
      rcases M8 R4 3 C1 with d | d
      · have := Int.le_of_dvd (by norm_num) (show 2 * (p : ℤ) ∣ 8 by convert d using 1; ring); omega
      · have := Int.le_of_dvd (by norm_num) (show 2 * (p : ℤ) ∣ 10 by convert d using 1; ring)
        omega
  have nd : ∀ (d c₀ : ℕ), Nat.Prime c₀ → ¬ c₀ ∣ 2 * d →
      ¬ 2 * (d : ℤ) ∣ (c₀ : ℤ) ^ 2 - 1 → ¬ 2 * (d : ℤ) ∣ (c₀ : ℤ) ^ 2 + 1 → ¬ d ∣ b :=
    fun _ c₀ hp h0 h1 h2 hd => (M8 hd c₀ (hp.coprime_iff_not_dvd.mpr h0)).elim h1 h2
  have hK : ∀ k > 0, (∀ p, Nat.Prime p → p ∣ k → p = 2 ∨ p = 3 ∨ p = 5) →
      ∃ i j l : ℕ, k = 2 ^ i * 3 ^ j * 5 ^ l := fun k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk h; rcases eq_or_ne k 1 with rfl | h1
        · exact ⟨0, 0, 0, rfl⟩
        · obtain ⟨p, hp, q, rfl⟩ := Nat.exists_prime_and_dvd h1
          have hq : 0 < q := Nat.pos_of_ne_zero fun e => by simp only [e, mul_zero] at hk; omega
          obtain ⟨i, j, l, rfl⟩ := ih q (by nlinarith [hp.two_le]) hq fun r hr d =>
            h r hr (dvd_mul_of_dvd_right d p)
          rcases h p hp (dvd_mul_right p _) with rfl | rfl | rfl
          · exact ⟨i + 1, j, l, by ring⟩
          · exact ⟨i, j + 1, l, by ring⟩
          · exact ⟨i, j, l + 1, by ring⟩
  obtain ⟨i, j, l, rfl⟩ := hK b hb R3
  have : i ≤ 2 := by_contra fun h => nd 8 3 p3 (by omega) (by omega) (by omega)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ i)) _) _)
  have : j ≤ 1 := by_contra fun h => nd 9 5 p5 (by omega) (by omega) (by omega)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ j)) _) _)
  have : l ≤ 1 := by_contra fun h => nd 25 3 p3 (by omega) (by omega) (by omega)
    (dvd_mul_of_dvd_right (pow_dvd_pow 5 (by omega : 2 ≤ l)) _)
  have : ¬ (1 ≤ i ∧ 1 ≤ l) := fun ⟨a, c⟩ => nd 10 3 p3 (by omega) (by omega) (by omega)
    (mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow 2 a) _) (pow_dvd_pow 5 c))
  have : ¬ (1 ≤ j ∧ 1 ≤ l) := fun ⟨a, c⟩ => nd 15 7 p7 (by omega) (by omega) (by omega)
    (mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow 3 a) _) (pow_dvd_pow 5 c))
  simp only [IsAdmissibleDn]; interval_cases i <;> interval_cases j <;> interval_cases l <;> omega

private lemma zG1 {a : ℤ} {b : ℕ} (hG : Int.gcd a b = 1) {X : ℤ} (hX : 2 ∣ X)
    (hd : 2 * (b : ℤ) ∣ a * X) : 2 * (b : ℤ) ∣ X := by
  obtain ⟨y, rfl⟩ := hX; obtain ⟨q, hq⟩ := hd
  have hc : IsCoprime (b : ℤ) a := ⟨Int.gcdB a b, Int.gcdA a b, by
    have h := Int.gcd_eq_gcd_ab a b; rw [hG, Nat.cast_one] at h; linarith⟩
  obtain ⟨r, hr⟩ := hc.dvd_of_dvd_mul_left (show (b : ℤ) ∣ a * y from ⟨q, by linarith⟩)
  exact ⟨r, by linarith⟩

private lemma zEj {N : ℤ} {b : ℕ} (hb : 0 < b) (k : ℤ)
    (h : ∃ m : ℤ, (N : ℝ) / b = k * m) : k * (b : ℤ) ∣ N := by
  obtain ⟨m, hm⟩ := h; have D1 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  exact ⟨m, by exact_mod_cast (show (N : ℝ) = ((k * b * m : ℤ) : ℝ) by
    push_cast; field_simp [D1] at hm; linarith)⟩

private lemma zFa {a : ℤ} {b : ℕ} (hb : 0 < b) (hG : Int.gcd a b = 1)
    (hp : ¬ (b = 1 ∧ Odd a)) (m : ℤ) : (a : ℝ) / b ≠ 2 * m + 1 := fun hm =>
  zD9 hb hG hp (by
    rw [hm, show pi * (2 * (m : ℝ) + 1) / 2 = m * pi + pi / 2 by ring,
      cos_add_pi_div_two, sin_int_mul_pi, neg_zero])

private lemma zE2 {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (u v : ℝ) :
    ((jacobiSn u k / jacobiDn u k) ^ 2 = (jacobiSn v k / jacobiDn v k) ^ 2 →
      jacobiSn u k ^ 2 = jacobiSn v k ^ 2 ∧ jacobiDn u k = jacobiDn v k) ∧
    ((jacobiCn u k / jacobiDn u k) ^ 2 = (jacobiCn v k / jacobiDn v k) ^ 2 →
      jacobiCn u k ^ 2 = jacobiCn v k ^ 2 ∧ jacobiDn u k = jacobiDn v k) := by
  have bu := zA5 hk u; have bv := zA5 hk v; refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 bu.2.2.1.ne')
      (pow_ne_zero 2 bv.2.2.1.ne')] at h
    exact ⟨by nlinarith [bu.2.1, bv.2.1], by nlinarith [bu.2.1, bv.2.1, bu.2.2.1, bv.2.2.1]⟩
  · rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 bu.2.2.1.ne')
      (pow_ne_zero 2 bv.2.2.1.ne')] at h
    have hc := sub_eq_zero.mp ((mul_eq_zero.mp (show (jacobiCn u k ^ 2 - jacobiCn v k ^ 2) *
      (1 - k ^ 2) = 0 by nlinarith [bu.1, bv.1, bu.2.1, bv.2.1])).resolve_right
      (by nlinarith [hk.1, hk.2]))
    exact ⟨hc, by nlinarith [bu.1, bv.1, bu.2.1, bv.2.1, bu.2.2.1, bv.2.2.1]⟩

private lemma zHx (g : JacobiFunc) {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) {a c : ℤ} {b : ℕ}
    (hb : 0 < b) (hG : Int.gcd a b = 1) (E7 : Odd c) (R5 : Int.gcd c b = 1)
    (hP' : g.HasNoPole a b) (hW : ¬ (g = .cs ∧ b = 1 ∧ Odd a))
    (A0 : |g.eval (((a * c ^ 2 : ℤ) : ℝ) * ellipticK k / b) k| =
      |g.eval ((a : ℝ) * ellipticK k / b) k|) :
    2 * (b : ℤ) ∣ c ^ 2 - 1 ∨ 2 * (b : ℤ) ∣ c ^ 2 + 1 := by
  set r₁ : ℝ := ((a * c ^ 2 : ℤ) : ℝ) / b; set r₂ : ℝ := (a : ℝ) / b
  rw [show ((a * c ^ 2 : ℤ) : ℝ) * ellipticK k / b = r₁ * ellipticK k by ring,
    show (a : ℝ) * ellipticK k / b = r₂ * ellipticK k by ring] at A0
  have hc1 : Int.gcd (a * c ^ 2) b = 1 := by
    change Nat.Coprime (a * c ^ 2).natAbs b; rw [Int.natAbs_mul, Int.natAbs_pow]
    exact (show Nat.Coprime a.natAbs b from hG).mul_left
      ((show Nat.Coprime c.natAbs b from R5).pow_left 2)
  have D2 : ¬ (b = 1 ∧ Odd a) → ¬ (b = 1 ∧ Odd (a * c ^ 2)) := fun hp ⟨b1, ⟨t, ht⟩⟩ =>
    hp ⟨b1, (Int.even_or_odd a).resolve_left fun ⟨s, hs⟩ => by
      have : a * c ^ 2 = 2 * (s * c ^ 2) := by rw [show a = 2 * s by omega]; ring
      omega⟩
  have hZ : ((∃ m : ℤ, r₁ - r₂ = 2 * m) ∨ ∃ m : ℤ, r₁ + r₂ = 2 * m) →
      2 * (b : ℤ) ∣ c ^ 2 - 1 ∨ 2 * (b : ℤ) ∣ c ^ 2 + 1 := by
    obtain ⟨t, rfl⟩ := E7
    exact Or.imp (fun ⟨m, hm⟩ => zG1 hG ⟨2 * t ^ 2 + 2 * t, by ring⟩
        (zEj hb 2 ⟨m, by dsimp only [r₁, r₂] at hm; push_cast at hm ⊢; rw [← hm]; ring⟩))
      fun ⟨m, hm⟩ => zG1 hG ⟨2 * t ^ 2 + 2 * t + 1, by ring⟩
        (zEj hb 2 ⟨m, by dsimp only [r₁, r₂] at hm; push_cast at hm ⊢; rw [← hm]; ring⟩)
  set u₁ := r₁ * ellipticK k; set u₂ := r₂ * ellipticK k
  have sp := zAe hk u₂
  have b1 := zA5 hk u₁; have b2 := zA5 hk u₂
  have G3 : |jacobiSn u₁ k| = |jacobiSn u₂ k| → _ := fun hs => hZ <| (abs_eq_abs.mp hs).elim
    (fun h => ((zB5 hk r₁ r₂).1.mp h).elim
      (fun ⟨m, hm⟩ => .inl ⟨2 * m, by push_cast; linarith⟩)
      fun ⟨m, hm⟩ => .inr ⟨2 * m + 1, by push_cast; linarith⟩)
    fun h => by
      rw [← sp.2.2.2.2.2.2.1, show -u₂ = (-r₂) * ellipticK k by dsimp only [u₂]; ring] at h
      exact ((zB5 hk r₁ (-r₂)).1.mp h).elim
        (fun ⟨m, hm⟩ => .inr ⟨2 * m, by push_cast; linarith⟩)
        fun ⟨m, hm⟩ => .inl ⟨2 * m + 1, by push_cast; linarith⟩
  have G4 : |jacobiCn u₁ k| = |jacobiCn u₂ k| → _ := fun hc => hZ <| (abs_eq_abs.mp hc).elim
    (fun h => ((zB5 hk r₁ r₂).2.1.mp h).imp
      (fun ⟨m, hm⟩ => ⟨2 * m, by push_cast; linarith⟩)
      fun ⟨m, hm⟩ => ⟨2 * m, by push_cast; linarith⟩)
    fun h => by
      rw [← sp.2.2.2.2.2.2.2.2.2.2.1,
        show u₂ + 2 * ellipticK k = (r₂ + 2) * ellipticK k by dsimp only [u₂]; ring] at h
      exact ((zB5 hk r₁ (r₂ + 2)).2.1.mp h).imp
        (fun ⟨m, hm⟩ => ⟨2 * m + 1, by push_cast; linarith⟩)
        fun ⟨m, hm⟩ => ⟨2 * m - 1, by push_cast; linarith⟩
  have F1 : ¬ (b = 1 ∧ Odd a) → |jacobiSn u₁ k / jacobiCn u₁ k| =
      |jacobiSn u₂ k / jacobiCn u₂ k| → _ := fun hp hs => by
    have n1 := zFa hb hc1 (D2 hp); have n2 := zFa hb hG hp
    refine hZ ((abs_eq_abs.mp hs).elim (fun h => ?_) fun h => ?_)
    · rw [← b1.2.2.2.2.2, ← b2.2.2.2.2.2] at h
      exact .inl (((zB5 hk r₁ r₂).2.2.2 n1 n2).mp h)
    · rw [← b1.2.2.2.2.2, show -(jacobiSn u₂ k / jacobiCn u₂ k) =
        jacobiSc ((-r₂) * ellipticK k) k by
          rw [(zA5 hk _).2.2.2.2.2, neg_mul, sp.2.2.2.2.2.2.1, sp.2.2.2.2.2.2.2.1,
            neg_div]] at h
      obtain ⟨m, hm⟩ := ((zB5 hk r₁ (-r₂)).2.2.2 n1 fun m hm =>
        n2 (-m - 1) (by push_cast; linarith)).mp h
      exact .inr ⟨m, by linarith⟩
  have G5 : ∀ {x y : ℝ}, |x| = |y| → x ^ 2 = y ^ 2 := fun h => by rw [← sq_abs, h, sq_abs]
  have G6 : ∀ {x y : ℝ}, x ^ 2 = y ^ 2 → |x| = |y| :=
    fun h => abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp h)
  have ri : ∀ {v₁ w₁ v₂ w₂ : ℝ}, |w₁ / v₁| = |w₂ / v₂| → |v₁ / w₁| = |v₂ / w₂| := fun h => by
    simpa only [← abs_inv, inv_div] using congr_arg Inv.inv h
  cases g with
  | sn => exact G3 A0 | cn => exact G4 A0
  | dn => simp only [JacobiFunc.eval, abs_of_pos b1.2.2.1, abs_of_pos b2.2.2.1] at A0
          exact hZ ((zB5 hk r₁ r₂).2.2.1.mp A0)
  | ns => simp only [JacobiFunc.eval, one_div, abs_inv] at A0; exact G3 (inv_inj.mp A0)
  | nc => simp only [JacobiFunc.eval, one_div, abs_inv] at A0; exact G4 (inv_inj.mp A0)
  | nd => simp only [JacobiFunc.eval, one_div, abs_inv, abs_of_pos b1.2.2.1,
            abs_of_pos b2.2.2.1] at A0
          exact hZ ((zB5 hk r₁ r₂).2.2.1.mp (inv_inj.mp A0))
  | sc => exact F1 hP' A0 | cs => exact F1 (fun h => hW ⟨rfl, h⟩) (ri A0)
  | sd => exact G3 (G6 ((zE2 hk _ _).1 (G5 A0)).1)
  | ds => exact G3 (G6 ((zE2 hk _ _).1 (G5 (ri A0))).1)
  | cd => exact G4 (G6 ((zE2 hk _ _).2 (G5 A0)).1)
  | dc => exact G4 (G6 ((zE2 hk _ _).2 (G5 (ri A0))).1)

private lemma zHy (g : JacobiFunc) {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) {a : ℤ} {b L : ℕ}
    (hb : 0 < b) (hL : 0 < L) (hB' : 2 * b ∣ L) (hG : Int.gcd a b = 1)
    (hP' : g.HasNoPole a b) (A2 : IsAdmissibleDn b)
    (A0 : ∀ c : ℤ, Int.gcd c L = 1 →
      g.eval (((a * c ^ 2 : ℤ) : ℝ) * ellipticK k / b) k = g.eval ((a : ℝ) * ellipticK k / b) k) :
    g.IsAdmissible a b := by
  have p3 := Nat.prime_three; have p5 := Nat.prime_five
  have hT : ∀ (δ c₀ : ℤ), Int.gcd c₀ (4 * b) = 1 → (∀ c : ℤ, Int.gcd c L = 1 →
        (∃ m : ℤ, ((a * c ^ 2 : ℤ) : ℝ) / b - (a : ℝ) / b = 4 * m) ∨
        ∃ m : ℤ, ((a * c ^ 2 : ℤ) : ℝ) / b + (a : ℝ) / b - 2 * δ = 4 * m) →
      4 * (b : ℤ) ∣ a * (c₀ ^ 2 - 1) ∨ 4 * (b : ℤ) ∣ a * (c₀ ^ 2 + 1) - 2 * δ * b :=
    fun δ c₀ hc₀ h => by
      obtain ⟨c, D7, hcL⟩ := zG0 hL hc₀
      have F0 : 4 * (b : ℤ) ∣ a * (c ^ 2 - c₀ ^ 2) := by
        rw [show a * (c ^ 2 - c₀ ^ 2) = a * (c + c₀) * (c - c₀) by ring]
        exact dvd_mul_of_dvd_right (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using D7) _
      refine (h c hcL).imp (fun ⟨m, hm⟩ => ?_) fun ⟨m, hm⟩ => ?_
      · rw [show a * (c₀ ^ 2 - 1) = a * (c ^ 2 - 1) - a * (c ^ 2 - c₀ ^ 2) by ring]
        exact dvd_sub (zEj hb 4 ⟨m, by push_cast at hm ⊢; rw [← hm]; ring⟩) F0
      · have D1 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
        rw [show a * (c₀ ^ 2 + 1) - 2 * δ * b =
          (a * (c ^ 2 + 1) - 2 * δ * b) - a * (c ^ 2 - c₀ ^ 2) by ring]
        exact dvd_sub
          (zEj hb 4 ⟨m, by push_cast at hm ⊢; field_simp [D1] at hm ⊢; linarith⟩) F0
  have R6 : ∀ {δ : ℤ}, (δ = 0 ∨ δ = 1) → (∀ c₀ : ℤ, Int.gcd c₀ (4 * b) = 1 →
      4 * (b : ℤ) ∣ a * (c₀ ^ 2 - 1) ∨ 4 * (b : ℤ) ∣ a * (c₀ ^ 2 + 1) - 2 * δ * b) →
      b ≠ 4 ∧ b ≠ 12 := fun hδ hd =>
    ⟨by rintro rfl; obtain ⟨t, rfl⟩ := zCp hG ⟨2, rfl⟩
        rcases hd 3 (p3.coprime_iff_not_dvd.mpr (by omega)) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          rcases hδ with rfl | rfl <;> omega,
     by rintro rfl; obtain ⟨t, rfl⟩ := zCp hG ⟨6, rfl⟩
        rcases hd 5 (p5.coprime_iff_not_dvd.mpr (by omega)) with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
          rcases hδ with rfl | rfl <;> omega⟩
  have F1 : ∀ {f : ℝ → ℝ → ℝ} (δ : ℤ), (δ = 0 ∨ δ = 1) →
      (∀ c : ℤ, Int.gcd c L = 1 → f ((((a * c ^ 2 : ℤ) : ℝ) / b) * ellipticK k) k =
        f (((a : ℝ) / b) * ellipticK k) k) →
      (∀ r₁ r₂ : ℝ, f (r₁ * ellipticK k) k = f (r₂ * ellipticK k) k →
        (∃ m : ℤ, r₁ - r₂ = 4 * m) ∨ ∃ m : ℤ, r₁ + r₂ - 2 * δ = 4 * m) →
      b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 6 ∨ b = 5 ∧ (δ = 1 → Odd a) ∧ (δ = 0 → Even a) :=
    fun δ hδ hf hi => by
      have hd := fun c₀ hc => hT δ c₀ hc fun c h => hi _ _ (hf c h)
      have ⟨n4, n12⟩ := R6 hδ hd
      by_cases h5 : b = 5
      · subst h5; refine .inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))
        rcases hd 3 (p3.coprime_iff_not_dvd.mpr (by omega)) with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact (zDr (by norm_num) hG ⟨a - 2 * q, by omega⟩).elim
        · exact ⟨fun e => by subst e; exact ⟨q, by omega⟩, fun e => by subst e; exact ⟨q, by omega⟩⟩
      · rcases A2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have A3 : (∀ c : ℤ, Int.gcd c L = 1 → jacobiSn ((((a * c ^ 2 : ℤ) : ℝ) / b) * ellipticK k) k =
      jacobiSn (((a : ℝ) / b) * ellipticK k) k) → IsAdmissibleSn a b := fun hs =>
    (F1 1 (.inr rfl) hs fun r₁ r₂ h => by
      simpa only [Int.cast_one, mul_one] using (zB5 hk r₁ r₂).1.mp h).imp_right <|
      Or.imp_right <| Or.imp_right <| Or.imp_right fun ⟨h, p, _⟩ => ⟨h, p rfl⟩
  have A7 : (∀ c : ℤ, Int.gcd c L = 1 → jacobiCn ((((a * c ^ 2 : ℤ) : ℝ) / b) * ellipticK k) k =
      jacobiCn (((a : ℝ) / b) * ellipticK k) k) → IsAdmissibleCn a b := fun hc =>
    (F1 0 (.inl rfl) hc fun r₁ r₂ h => by
      simpa only [Int.cast_zero, mul_zero, sub_zero] using
        (zB5 hk r₁ r₂).2.1.mp h).imp_right <|
      Or.imp_right <| Or.imp_right <| Or.imp_right fun ⟨h, _, p⟩ => ⟨h, p rfl⟩
  have C4 : ¬ (b = 1 ∧ Odd a) → (∀ c : ℤ, Int.gcd c L = 1 →
      jacobiSn ((((a * c ^ 2 : ℤ) : ℝ) / b) * ellipticK k) k /
        jacobiCn ((((a * c ^ 2 : ℤ) : ℝ) / b) * ellipticK k) k =
      jacobiSn (((a : ℝ) / b) * ellipticK k) k / jacobiCn (((a : ℝ) / b) * ellipticK k) k) →
      IsAdmissibleSc b := fun hp hs => by
    simp only [IsAdmissibleSc]
    rcases A2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | skip
    exfalso
    obtain ⟨c, D7, hcL⟩ :=
      zG0 hL (show Int.gcd (3 : ℤ) 10 = 1 from p3.coprime_iff_not_dvd.mpr (by omega))
    have hc1 : Int.gcd (a * c ^ 2) 5 = 1 := by
      change Nat.Coprime (a * c ^ 2).natAbs 5; rw [Int.natAbs_mul, Int.natAbs_pow]
      exact (show Nat.Coprime a.natAbs 5 from hG).mul_left
        ((show Nat.Coprime c.natAbs 5 from zDc hcL (dvd_trans ⟨2, by ring⟩ hB')).pow_left 2)
    have he := hs c hcL; rw [← (zA5 hk _).2.2.2.2.2, ← (zA5 hk _).2.2.2.2.2] at he
    obtain ⟨m, hm⟩ := ((zB5 hk _ _).2.2.2
      (zFa (by norm_num) hc1 fun ⟨h, _⟩ => by norm_num at h)
      (zFa (by norm_num) hG hp)).mp he
    obtain ⟨t, rfl⟩ := zCp hcL (dvd_trans ⟨5, by ring⟩ hB')
    have d2 : (10 : ℤ) ∣ (2 * t + 1) ^ 2 - 1 := zG1 hG ⟨2 * t ^ 2 + 2 * t, by ring⟩
      (zEj (by norm_num : 0 < 5) 2 ⟨m, by push_cast at hm ⊢; rw [← hm]; ring⟩)
    have d3 : (10 : ℤ) ∣ (2 * t + 1) ^ 2 - 9 := by
      rw [show (2 * t + 1 : ℤ) ^ 2 - 9 = (2 * t + 1 - 3) * (2 * t + 1 + 3) by ring]
      exact dvd_mul_of_dvd_left (by exact_mod_cast D7) _
    have : (10 : ℤ) ∣ 8 := by
      rw [show (8 : ℤ) = ((2 * t + 1) ^ 2 - 1) - ((2 * t + 1) ^ 2 - 9) by ring]; exact dvd_sub d2 d3
    omega
  simp only [show ∀ x : ℝ, x * ellipticK k / b = (x / b) * ellipticK k from fun _ => by ring] at A0
  have M' : ∀ {u v : ℝ}, jacobiSn u k / jacobiDn u k = jacobiSn v k / jacobiDn v k →
      jacobiSn u k = jacobiSn v k := fun h => (div_left_inj' (zA5 hk _).2.2.1.ne').mp
    (((zE2 hk _ _).1 (congr_arg (· ^ 2) h)).2 ▸ h)
  have N0 : ∀ {u v : ℝ}, jacobiCn u k / jacobiDn u k = jacobiCn v k / jacobiDn v k →
      jacobiCn u k = jacobiCn v k := fun h => (div_left_inj' (zA5 hk _).2.2.1.ne').mp
    (((zE2 hk _ _).2 (congr_arg (· ^ 2) h)).2 ▸ h)
  have iv : ∀ {x y : ℝ}, 1 / x = 1 / y → x = y := fun h => by simpa only [one_div, inv_inj] using h
  have dv : ∀ {a₁ b₁ a₂ b₂ : ℝ}, b₁ / a₁ = b₂ / a₂ → a₁ / b₁ = a₂ / b₂ := fun h => by
    simpa only [inv_div] using congr_arg Inv.inv h
  cases g with
  | sn => exact A3 A0 | cn => exact A7 A0 | dn => exact A2 | nd => exact A2
  | ns => exact A3 fun c h => iv (A0 c h) | nc => exact A7 fun c h => iv (A0 c h)
  | sc => exact C4 hP' A0
  | cs => exact if D2 : b = 1 ∧ Odd a then .inl D2.1 else C4 D2 fun c h => dv (A0 c h)
  | sd => exact A3 fun c h => M' (A0 c h) | ds => exact A3 fun c h => M' (dv (A0 c h))
  | cd => exact A7 fun c h => N0 (A0 c h) | dc => exact A7 fun c h => N0 (dv (A0 c h))

private lemma zBa (g : JacobiFunc) (a : ℤ) (b n : ℕ)
    (hb : 0 < b) (hn : 0 < n) (hG : Int.gcd a b = 1) (hP' : g.HasNoPole a b)
    (hR' : IsComplexFractionalThetanullRational
      (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ n)) :
    (Odd n ∧ g.IsAdmissible a b) ∨ (Even n ∧ IsAdmissibleDn b) := by
  by_cases E8 : g = .cs ∧ b = 1 ∧ Odd a
  · rcases E8 with ⟨rfl, rfl, _⟩
    exact (Nat.even_or_odd n).elim (fun h => .inr ⟨h, .inl rfl⟩) fun h => .inl ⟨h, .inl rfl⟩
  obtain ⟨k₀, L, hk₀, hL, hB', hV⟩ := zHv g a hb hG hP' hR'
  have A2 : IsAdmissibleDn b := zHw hb hL fun c hcL =>
    zHx g hk₀ hb hG (zCp hcL (dvd_trans (dvd_mul_right 2 b) hB'))
      (zDc hcL (dvd_trans (dvd_mul_left b 2) hB')) hP' E8
      ((pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) hn.ne').mp
        (by rw [← abs_pow, ← abs_pow, hV c hcL]))
  rcases Nat.even_or_odd n with he | ho
  · exact .inr ⟨he, A2⟩
  · exact .inl ⟨ho, zHy g hk₀ hb hL hB' hG hP' A2 fun c hcL =>
      ho.strictMono_pow.injective (hV c hcL)⟩

private lemma zBb (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hG : Int.gcd a b = 1) (hP' : g.HasNoPole a b)
    (hR' : IsComplexFractionalThetanullRational
      (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k)) :
    g.IsAdmissible a b :=
  ((zBa g a b 1 hb one_pos hG hP'
    (by simpa only [pow_one] using hR')).resolve_right fun ⟨⟨t, ht⟩, _⟩ => by omega).2

end

/-- All eight level-3 and level-5 thetanull rational identities displayed in MathOverflow 459259,
together with strict positivity of their three denominators across all moduli `k in (0, 1)`. -/
theorem level_three_and_five_thetanull_identities {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k
    let K := ellipticK k
    0 < 3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2 ∧
      0 < 3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2 ∧
      0 < 5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1 ∧
      jacobiSn (K / 3) k =
        2 * thetaNull00 q ^ 2 / (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiSn (K / 3) k = (3 * thetaNull01 (q ^ 3) ^ 2 - thetaNull01 q ^ 2) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiCn (2 * K / 3) k = (3 * thetaNull00 (q ^ 3) ^ 2 - thetaNull00 q ^ 2) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiCn (2 * K / 3) k =
        2 * thetaNull01 q ^ 2 / (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiSn (3 * K / 5) k = (Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (2 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q + 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) ∧
      jacobiCn (4 * K / 5) k = (Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q - 1) /
        (5 * thetaNull01 (q ^ 10) ^ 2 / thetaNull01 (q ^ 2) ^ 2 - 1) :=
  zCg hk

/-- Explicit everywhere-positive-denominator thetanull rational identities for the sixteen
companion admissible division values at levels `2, 3, 4`, and `5` across all `k in (0, 1)`. -/
theorem companion_division_value_identities {k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    let q := ellipticNome k
    let K := ellipticK k
    let kp := Real.sqrt (1 - k ^ 2)
    let α := thetaNull00 q - thetaNull01 q -
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let β := thetaNull00 q - thetaNull01 q +
      Real.sqrt 2 * (thetaNull00 (q ^ 2) - thetaNull01 (q ^ 2))
    let x := Real.sqrt 5 * thetaNull01 (q ^ 5) / thetaNull01 q
    let y := Real.sqrt 5 * thetaNull00 (q ^ 5) / thetaNull00 q
    jacobiSn (K / 2) k = thetaNull00 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiCn (K / 2) k = thetaNull01 q / (Real.sqrt 2 * thetaNull00 (q ^ 2)) ∧
      jacobiDn (K / 2) k = thetaNull01 q / thetaNull00 q ∧
      jacobiSc (K / 2) k = thetaNull00 q / thetaNull01 q ∧
      jacobiCn (K / 3) k = 2 * Real.sqrt 3 * thetaNull01 q * thetaNull01 (q ^ 3) /
        (3 * thetaNull01 (q ^ 3) ^ 2 + thetaNull01 q ^ 2) ∧
      jacobiSn (2 * K / 3) k = 2 * Real.sqrt 3 * thetaNull00 q * thetaNull00 (q ^ 3) /
        (3 * thetaNull00 (q ^ 3) ^ 2 + thetaNull00 q ^ 2) ∧
      jacobiDn (K / 3) k =
        thetaNull01 q * thetaNull01 (q ^ 3) / (thetaNull01 (q ^ 2) * thetaNull01 (q ^ 6)) ∧
      jacobiDn (2 * K / 3) k =
        thetaNull01 q ^ 3 * thetaNull01 (q ^ 6) / (thetaNull01 (q ^ 2) ^ 3 * thetaNull01 (q ^ 3)) ∧
      0 < α ∧ 0 < β ∧
      jacobiDn (K / 4) k = thetaNull01 q * β / (thetaNull00 q * α) ∧
      jacobiDn (3 * K / 4) k = thetaNull01 q * α / (thetaNull00 q * β) ∧
      jacobiSc (K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) - thetaNull01 q) * α / (thetaNull01 q * β) ∧
      jacobiSc (3 * K / 4) k =
        (Real.sqrt 2 * thetaNull00 (q ^ 2) + thetaNull01 q) * β / (thetaNull01 q * α) ∧
      1 < x ∧ 1 < y ∧
      jacobiDn (K / 5) k = kp * (x - 1) / (y - 1) ∧
      jacobiDn (2 * K / 5) k = (y + 1) / (x + 1) ∧
      jacobiDn (3 * K / 5) k = kp * (x + 1) / (y + 1) ∧
      jacobiDn (4 * K / 5) k = (y - 1) / (x - 1) :=
  zCq hk

private lemma zC7 (g : JacobiFunc) (a : ℤ) (b : ℕ) :
    g.minCoeffField a b ≤ realTriquadField235 := by
  have h2 : realQuadField 2 ≤ realTriquadField235 :=
    Subfield.closure_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp)
  have h3 : realQuadField 3 ≤ realTriquadField235 :=
    Subfield.closure_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp)
  have h5 : realQuadField 5 ≤ realTriquadField235 :=
    Subfield.closure_mono (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; simp)
  have h23 : realBiquadField23 ≤ realTriquadField235 :=
    Subfield.closure_mono (by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp)
  cases g <;> dsimp only [JacobiFunc.minCoeffField] <;>
    repeat (first | split_ifs | exact bot_le | exact h2 | exact h3 | exact h5 | exact h23)

/-- Complete necessary and sufficient classification of thetanull-rational division values
`g(a K(k) / b; k)` across all twelve Glaisher-Jacobi elliptic functions `g`, all reduced
fractions `a / b` (`b >= 1`, `gcd(a, b) = 1`, non-pole), and all four rationality regimes from
everywhere-regular `Q(sqrt 2, sqrt 3, sqrt 5)`-thetanull ratios in `{theta_{00}, theta_{01}}` at
positive integer nome powers up to complex ratios in `{theta_{00}, theta_{01}, theta_{10}}` at
arbitrary positive rational nome powers. -/
theorem thetanull_rational_jacobi_iff (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos realTriquadField235 f ↔ g.IsAdmissible a b) ∧
      (IsThetanullRationalPos f ↔ g.IsAdmissible a b) ∧
      (IsThetanullRational f ↔ g.IsAdmissible a b) ∧
      (IsComplexFractionalThetanullRational f ↔ g.IsAdmissible a b) := by
  intro f
  obtain ⟨_, hmono, htopos, htorat, htofrac⟩ := zC6
  have hfwd : g.IsAdmissible a b → IsThetanullRationalOverPos realTriquadField235 f := fun ha =>
    hmono _ _ _ (zC7 g a b)
      (zAw g a b hb hcop hpole ha)
  have hbwd : IsComplexFractionalThetanullRational f → g.IsAdmissible a b :=
    zBb g a b hb hcop hpole
  exact ⟨⟨fun h => hbwd (htofrac _ (htorat _ (htopos _ _ h))), hfwd⟩,
    ⟨fun h => hbwd (htofrac _ (htorat _ h)), fun h => htopos _ _ (hfwd h)⟩,
    ⟨fun h => hbwd (htofrac _ h), fun h => htorat _ (htopos _ _ (hfwd h))⟩,
    ⟨hbwd, fun h => htofrac _ (htorat _ (htopos _ _ (hfwd h)))⟩⟩

/-- Exact criterion for thetanull-rationality of `sn(a K(k) / b; k)` (with `b >= 1`,
`gcd(a, b) = 1`): holds over `R` or over `C` with rational nome exponents if and only if
`b in {1, 2, 3, 6}` or `(b = 5 and a is odd)`. -/
theorem thetanull_rational_sn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSn a b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSn a b) := by
  have h := thetanull_rational_jacobi_iff .sn a b hb hcop trivial
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Exact criterion for thetanull-rationality of `cn(a K(k) / b; k)` (with `b >= 1`,
`gcd(a, b) = 1`): holds over `R` or over `C` with rational nome exponents if and only if
`b in {1, 2, 3, 6}` or `(b = 5 and a is even)`. -/
theorem thetanull_rational_cn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleCn a b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleCn a b) := by
  have h := thetanull_rational_jacobi_iff .cn a b hb hcop trivial
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Exact criterion for thetanull-rationality of `dn(a K(k) / b; k)` (with `b >= 1`,
`gcd(a, b) = 1`): holds over `R` or over `C` with rational nome exponents if and only if
`b in {1, 2, 3, 4, 5, 6, 12}`. -/
theorem thetanull_rational_dn_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1) :
    (IsThetanullRational (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleDn b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleDn b) := by
  have h := thetanull_rational_jacobi_iff .dn a b hb hcop trivial
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Exact criterion for thetanull-rationality of `sc(a K(k) / b; k)` (with `b >= 1`,
`gcd(a, b) = 1`, non-pole): holds over `R` or over `C` with rational nome exponents if and only
if `b in {1, 2, 3, 4, 6, 12}`. -/
theorem thetanull_rational_sc_iff (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : Int.gcd a b = 1)
    (hpole : ¬ (b = 1 ∧ Odd a)) :
    (IsThetanullRational (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSc b) ∧
    (IsComplexFractionalThetanullRational
        (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) ↔
      IsAdmissibleSc b) := by
  have h := thetanull_rational_jacobi_iff .sc a b hb hcop hpole
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- For every prime `b >= 7`, every integer `a` coprime to `b`, and every Glaisher-Jacobi elliptic
function `g`, the division value `g(a K(k) / b; k)` is not a rational function of zero-argument
thetanulls, even over `C` with all three thetanulls and arbitrary positive rational nome powers. -/
theorem not_thetanull_rational_prime_ge_seven (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hbp : b.Prime) (hb7 : 7 ≤ b) (hcop : Int.gcd a b = 1) :
    ¬ IsComplexFractionalThetanullRational
        (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) ∧
      ¬ IsThetanullRational (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) := by
  have hpole : g.HasNoPole a b := by
    cases g <;> simp only [JacobiFunc.HasNoPole] <;> rintro ⟨rfl, _⟩ <;> omega
  have h12 : b ≠ 12 := fun e => by
    subst e; exact Nat.not_prime_mul (by omega : 3 ≠ 1) (by omega : 4 ≠ 1) hbp
  have hns : ¬ IsAdmissibleSn a b := by
    rintro (rfl | rfl | rfl | rfl | ⟨rfl, _⟩) <;> omega
  have hnc : ¬ IsAdmissibleCn a b := by
    rintro (rfl | rfl | rfl | rfl | ⟨rfl, _⟩) <;> omega
  have hnd : ¬ IsAdmissibleDn b := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have hnsc : ¬ IsAdmissibleSc b := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  have hnadm : ¬ g.IsAdmissible a b := by
    cases g <;> exact id (by first | exact hns | exact hnc | exact hnd | exact hnsc)
  have hiff := thetanull_rational_jacobi_iff g a b hbp.pos hcop hpole
  exact ⟨fun h => hnadm (hiff.2.2.2.mp h), fun h => hnadm (hiff.2.2.1.mp h)⟩

/-- Negative resolution of the odd-prime-denominator question of MathOverflow 459259: it is not
true that `sn(a K(k) / b; k)` is a rational function of zero-argument thetanulls for every odd
prime `b` and every integer `a` coprime to `b`. -/
theorem not_thetanull_rational_all_odd_primes :
    ¬ (∀ (a : ℤ) (b : ℕ), b.Prime → Odd b → Int.gcd a b = 1 →
      IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) := by
  intro hall
  have hcop : Int.gcd (1 : ℤ) 7 = 1 := by norm_num
  have hp7 : Nat.Prime 7 :=
    Nat.prime_def_lt.mpr ⟨by omega, fun m h7 => by interval_cases m <;> omega⟩
  exact (not_thetanull_rational_prime_ge_seven .sn 1 7 hp7 (by omega) hcop).2
    (hall 1 7 hp7 ⟨3, by omega⟩ hcop)

/-- Negative resolution of the general rational-division question of MathOverflow 459259 over both
`R` and `C`: it is not true that `sn(a K(k) / b; k)` is a rational function of zero-argument
thetanulls for every reduced fraction `a / b`. -/
theorem not_thetanull_rational_all_rationals :
    ¬ (∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 →
      IsComplexFractionalThetanullRational
        (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) ∧
    ¬ (∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 →
      IsThetanullRational (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k)) := by
  have hcop : Int.gcd (1 : ℤ) 4 = 1 := by norm_num
  have h4 := thetanull_rational_sn_iff 1 4 (by omega) hcop
  have hna : ¬ IsAdmissibleSn 1 4 := by
    simp only [IsAdmissibleSn]; rintro (h | h | h | h | ⟨h, _⟩) <;> omega
  exact ⟨fun H => hna (h4.2.mp (H 1 4 (by omega) hcop)),
    fun H => hna (h4.1.mp (H 1 4 (by omega) hcop))⟩

private lemma zBw (g : JacobiFunc) (a : ℤ) (b : ℕ) (hb : 0 < b)
    (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) (hna : ¬ g.IsAdmissible a b) :
    ¬ IsComplexFractionalThetanullRational
      (fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k) :=
  fun h => hna ((thetanull_rational_jacobi_iff g a b hb hcop hpole).2.2.2.mp h)

/-- Explicit low-denominator failures of complex fractional-nome thetanull-rationality at levels
`4, 5, 7, 8, 9, 10, 12`, and `15`, including the even-numerator level-5 sine values `sn(2K/5)` and
`sn(4K/5)`, the odd-numerator level-5 cosine values `cn(K/5)` and `cn(3K/5)`, and `sc(K/5)`. -/
theorem non_thetanull_rational_witnesses :
    ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 4) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 4) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (4 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (3 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSc (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 7) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiDn (ellipticK k / 8) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 9) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 10) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 12) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiDn (ellipticK k / 15) k) := by
  have ns : ∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 → ¬ IsAdmissibleSn a b →
      ¬ IsComplexFractionalThetanullRational
        (fun k => jacobiSn ((a : ℝ) * ellipticK k / (b : ℝ)) k) :=
    fun a b hb hc hn => zBw .sn a b hb hc trivial hn
  have nc : ∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 → ¬ IsAdmissibleCn a b →
      ¬ IsComplexFractionalThetanullRational
        (fun k => jacobiCn ((a : ℝ) * ellipticK k / (b : ℝ)) k) :=
    fun a b hb hc hn => zBw .cn a b hb hc trivial hn
  have nd : ∀ (a : ℤ) (b : ℕ), 0 < b → Int.gcd a b = 1 → ¬ IsAdmissibleDn b →
      ¬ IsComplexFractionalThetanullRational
        (fun k => jacobiDn ((a : ℝ) * ellipticK k / (b : ℝ)) k) :=
    fun a b hb hc hn => zBw .dn a b hb hc trivial hn
  have nsc : ∀ (a : ℤ) (b : ℕ), 2 ≤ b → Int.gcd a b = 1 → ¬ IsAdmissibleSc b →
      ¬ IsComplexFractionalThetanullRational
        (fun k => jacobiSc ((a : ℝ) * ellipticK k / (b : ℝ)) k) :=
    fun a b hb hc hn => zBw .sc a b (by omega) hc (by rintro ⟨rfl, _⟩; omega) hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using ns 1 4 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using nc 1 4 (by omega) (by norm_num) (by simp [IsAdmissibleCn])
  · simpa using ns 2 5 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using ns 4 5 (by omega) (by norm_num)
      (by simp [IsAdmissibleSn, show ¬ Odd (4 : ℤ) from Int.not_odd_iff_even.mpr ⟨2, rfl⟩])
  · simpa using nc 1 5 (by omega) (by norm_num) (by simp [IsAdmissibleCn])
  · simpa using nc 3 5 (by omega) (by norm_num)
      (by simp [IsAdmissibleCn, show ¬ Even (3 : ℤ) from Int.not_even_iff_odd.mpr ⟨1, by omega⟩])
  · simpa using nsc 1 5 (by omega) (by norm_num) (by simp [IsAdmissibleSc])
  · simpa using ns 1 7 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using nd 1 8 (by omega) (by norm_num) (by simp [IsAdmissibleDn])
  · simpa using ns 1 9 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using ns 1 10 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using ns 1 12 (by omega) (by norm_num) (by simp [IsAdmissibleSn])
  · simpa using nd 1 15 (by omega) (by norm_num) (by simp [IsAdmissibleDn])

/-- Exact minimal real coefficient subfield theorem: over every subfield `F <= R`, a non-pole
reduced division value `g(a K(k) / b; k)` is `F`-thetanull-rational (with or without everywhere
nonvanishing denominator) if and only if `g.IsAdmissible a b` and `g.minCoeffField a b <= F`. -/
theorem thetanull_rational_over_subfield_iff (F : Subfield ℝ) (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos F f ↔ g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F) ∧
      (IsThetanullRationalOver F f ↔ g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F) := by
  intro f
  obtain ⟨hto, hmono, _, _, htofrac⟩ := zC6
  have hover_to_rat : IsThetanullRationalOver F f → IsThetanullRational f := by
    rintro ⟨m, d, P, Q, hd, ⟨k₀, hk₀, hQ₀⟩, heq⟩
    refine ⟨m, d, MvPolynomial.map F.subtype P, MvPolynomial.map F.subtype Q, hd,
      ⟨k₀, hk₀, by simpa only [MvPolynomial.eval_map] using hQ₀⟩, fun k hk => ?_⟩
    simpa only [MvPolynomial.eval_map] using heq k hk
  have hbwd : IsThetanullRationalOver F f → g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F :=
    fun h =>
      have ha := zBb g a b hb hcop hpole
        (htofrac _ (hover_to_rat h))
      ⟨ha, zBv F g a b hb hcop hpole ha h⟩
  have hfwd : g.IsAdmissible a b ∧ g.minCoeffField a b ≤ F → IsThetanullRationalOverPos F f :=
    fun ⟨ha, hle⟩ => hmono _ _ _ hle (zAw g a b hb hcop hpole ha)
  exact ⟨⟨fun h => hbwd (hto F f h), hfwd⟩, ⟨hbwd, fun h => hto F f (hfwd h)⟩⟩

/-- Strict lattice inclusions, quadratic irrationality separations, and pairwise distinctness of
all five minimal coefficient subfields `Q`, `Q(sqrt 2)`, `Q(sqrt 3)`, `Q(sqrt 5)`,
`Q(sqrt 2, sqrt 3)` and the universal triquadratic field `Q(sqrt 2, sqrt 3, sqrt 5)`. -/
theorem min_coeff_fields_distinct :
    Real.sqrt 2 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 3 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 5 ∉ (⊥ : Subfield ℝ) ∧
      Real.sqrt 3 ∉ realQuadField 2 ∧
      Real.sqrt 2 ∉ realQuadField 3 ∧
      Real.sqrt 5 ∉ realBiquadField23 ∧
      (⊥ : Subfield ℝ) < realQuadField 2 ∧
      (⊥ : Subfield ℝ) < realQuadField 3 ∧
      (⊥ : Subfield ℝ) < realQuadField 5 ∧
      realQuadField 2 < realBiquadField23 ∧
      realQuadField 3 < realBiquadField23 ∧
      realBiquadField23 < realTriquadField235 ∧
      realQuadField 2 ≠ realQuadField 3 ∧
      realQuadField 2 ≠ realQuadField 5 ∧
      realQuadField 3 ≠ realQuadField 5 :=
  zBq

/-- Complete classification of `Q`-coefficient thetanull-rational division values `g(a K(k) / b; k)`
across all twelve Glaisher-Jacobi elliptic functions and all reduced fractions `a / b`. -/
theorem thetanull_rational_over_rat_iff (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let f := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k
    (IsThetanullRationalOverPos ⊥ f ↔ g.IsRatAdmissible a b) ∧
      (IsThetanullRationalOver ⊥ f ↔ g.IsRatAdmissible a b) := by
  intro f
  obtain ⟨h1, h2⟩ := thetanull_rational_over_subfield_iff ⊥ g a b hb hcop hpole
  obtain ⟨_, _, _, _, _, _, hlt2, hlt3, hlt5, h2_23, _, _, _, _, _⟩ :=
    zBq
  have hn2 : ¬ realQuadField 2 ≤ ⊥ := not_le_of_gt hlt2
  have hn3 : ¬ realQuadField 3 ≤ ⊥ := not_le_of_gt hlt3
  have hn5 : ¬ realQuadField 5 ≤ ⊥ := not_le_of_gt hlt5
  have hn23 : ¬ realBiquadField23 ≤ ⊥ := not_le_of_gt (lt_trans hlt2 h2_23)
  have hkey : (g.IsAdmissible a b ∧ g.minCoeffField a b ≤ ⊥) ↔ g.IsRatAdmissible a b := by
    cases g <;>
      simp only [JacobiFunc.IsAdmissible, JacobiFunc.IsRatAdmissible, JacobiFunc.minCoeffField,
        IsAdmissibleSn, IsAdmissibleCn, IsAdmissibleDn, IsAdmissibleSc, Int.even_iff,
        Int.odd_iff] <;>
      refine ⟨fun ⟨ha, hm⟩ => by
          split_ifs at hm <;>
            first | exact absurd hm hn2 | exact absurd hm hn3 | exact absurd hm hn5
                  | exact absurd hm hn23 | omega,
        fun hr => by
          rcases hr with rfl | h
          · simp
          · rcases h with rfl | rfl | ⟨rfl, hp⟩ <;> split_ifs <;>
              first | exact le_rfl | omega | simp⟩
  exact ⟨h1.trans hkey, h2.trans hkey⟩

/-- Two-level parity dichotomy resolving Gerald Edgar's level-3 question and contrasting it with
level 5: `sn(K/3)` and `cn(2K/3)` are `Q`-thetanull-rational while `cn(K/3)` and `sn(2K/3)` fail
over `Q` yet become thetanull-rational over `Q(sqrt 3)`; at level 5, `sn(K/5), sn(3K/5), cn(2K/5),
cn(4K/5)` are `Q(sqrt 5)`-thetanull-rational (failing over `Q`) whereas `sn(2K/5), sn(4K/5),
cn(K/5), cn(3K/5)` fail even over `C` with arbitrary positive rational nome exponents. -/
theorem level_three_and_five_parity_dichotomy :
    IsThetanullRationalOverPos ⊥ (fun k => jacobiSn (ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos ⊥ (fun k => jacobiCn (2 * ellipticK k / 3) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiCn (ellipticK k / 3) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiSn (2 * ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 3) (fun k => jacobiCn (ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 3) (fun k => jacobiSn (2 * ellipticK k / 3) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiSn (ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiSn (3 * ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiCn (2 * ellipticK k / 5) k) ∧
      IsThetanullRationalOverPos (realQuadField 5) (fun k => jacobiCn (4 * ellipticK k / 5) k) ∧
      ¬ IsThetanullRationalOver ⊥ (fun k => jacobiSn (ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k) := by
  have hsub := thetanull_rational_over_subfield_iff
  have hrat := thetanull_rational_over_rat_iff
  have hw := non_thetanull_rational_witnesses
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hw.2.2.1, hw.2.2.2.2.1⟩
  · simpa [JacobiFunc.eval] using
      (hrat .sn 1 3 (by omega) (by norm_num) trivial).1.mpr
      (Or.inr ⟨rfl, ⟨0, by omega⟩⟩)
  · simpa [JacobiFunc.eval] using
      (hrat .cn 2 3 (by omega) (by norm_num) trivial).1.mpr
      (Or.inr ⟨rfl, ⟨1, by omega⟩⟩)
  · simpa [JacobiFunc.eval] using
      (hrat .cn 1 3 (by omega) (by norm_num) trivial).2.not.mpr
      (by simp [JacobiFunc.IsRatAdmissible])
  · simpa [JacobiFunc.eval] using
      (hrat .sn 2 3 (by omega) (by norm_num) trivial).2.not.mpr
      (by simp [JacobiFunc.IsRatAdmissible])
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 3) .cn 1 3 (by omega) (by norm_num) trivial).1.mpr
      ⟨by simp [JacobiFunc.IsAdmissible, IsAdmissibleCn], by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 3) .sn 2 3 (by omega) (by norm_num) trivial).1.mpr
      ⟨by simp [JacobiFunc.IsAdmissible, IsAdmissibleSn], by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 5) .sn 1 5 (by omega) (by norm_num) trivial).1.mpr
      ⟨by simp [JacobiFunc.IsAdmissible, IsAdmissibleSn], by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 5) .sn 3 5 (by omega) (by norm_num) trivial).1.mpr
      ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨1, by omega⟩⟩))),
        by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 5) .cn 2 5 (by omega) (by norm_num) trivial).1.mpr
      ⟨by simp [JacobiFunc.IsAdmissible, IsAdmissibleCn], by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hsub (realQuadField 5) .cn 4 5 (by omega) (by norm_num) trivial).1.mpr
      ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨2, by omega⟩⟩))),
        by simp [JacobiFunc.minCoeffField]⟩
  · simpa [JacobiFunc.eval] using
      (hrat .sn 1 5 (by omega) (by norm_num) trivial).2.not.mpr
      (by simp [JacobiFunc.IsRatAdmissible])

private lemma zBu {F : Subfield ℝ} {f : ℝ → ℝ}
    (hf : IsThetanullRationalOverPos F f) (r : ℕ) :
    IsThetanullRationalOverPos F (fun k => f k ^ r) := by
  rcases hf with ⟨m, d, P, Q, hd, hPQ⟩
  refine ⟨m, d, P ^ r, Q ^ r, hd, fun k hk => ?_⟩
  obtain ⟨hQ, hf⟩ := hPQ k hk
  simp only [MvPolynomial.eval₂_pow]
  exact ⟨pow_ne_zero r hQ, by rw [hf, div_pow]⟩

/-- Complete classification of thetanull-rational positive powers `g(a K(k) / b; k)^n` (`n >= 1`)
across all twelve Glaisher-Jacobi elliptic functions and all reduced fractions `a / b`: holds if
and only if `(n is odd and g.IsAdmissible a b)` or `(n is even and b in {1, 2, 3, 4, 5, 6, 12})`. -/
theorem thetanull_rational_pow_iff (g : JacobiFunc) (a : ℤ) (b n : ℕ)
    (hb : 0 < b) (hn : 0 < n) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    let fn := fun k => g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k ^ n
    let cond := (Odd n ∧ g.IsAdmissible a b) ∨ (Even n ∧ IsAdmissibleDn b)
    (IsThetanullRationalOverPos realTriquadField235 fn ↔ cond) ∧
      (IsThetanullRationalPos fn ↔ cond) ∧
      (IsThetanullRational fn ↔ cond) ∧
      (IsComplexFractionalThetanullRational fn ↔ cond) := by
  intro fn cond
  obtain ⟨_, hmono, htopos, htorat, htofrac⟩ := zC6
  have hfwd : cond → IsThetanullRationalOverPos realTriquadField235 fn := by
    rintro (⟨_, ha⟩ | ⟨⟨r, hr⟩, hd⟩)
    · exact zBu
        (hmono _ _ _ (zC7 g a b)
          (zAw g a b hb hcop hpole ha)) n
    · have h2 := zBu
        (zBk g a b hb hcop hpole hd) r
      convert h2 using 1; ext k; dsimp only [fn]; rw [← pow_mul, hr, two_mul]
  have hbwd : IsComplexFractionalThetanullRational fn → cond :=
    zBa g a b n hb hn hcop hpole
  exact ⟨⟨fun h => hbwd (htofrac _ (htorat _ (htopos _ _ h))), hfwd⟩,
    ⟨fun h => hbwd (htofrac _ (htorat _ h)), fun h => htopos _ _ (hfwd h)⟩,
    ⟨fun h => hbwd (htofrac _ h), fun h => htorat _ (htopos _ _ (hfwd h))⟩,
    ⟨hbwd, fun h => htofrac _ (htorat _ (htopos _ _ (hfwd h)))⟩⟩

/-- Strictly quadratic division values over the thetanull field: each of `sn(K/4), cn(K/4),
sn(2K/5), cn(K/5), sc(K/5), sn(K/12)`, and `cn(K/12)` has its square expressible as an
everywhere-regular `Q(sqrt 2, sqrt 3, sqrt 5)`-thetanull rational function while the value itself
is not even complex fractional-nome thetanull-rational. -/
theorem quadratic_thetanull_division_values :
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (ellipticK k / 4) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 4) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 4) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 4) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (2 * ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (2 * ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSc (ellipticK k / 5) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSc (ellipticK k / 5) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiSn (ellipticK k / 12) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiSn (ellipticK k / 12) k)) ∧
    (IsThetanullRationalOverPos realTriquadField235
        (fun k => jacobiCn (ellipticK k / 12) k ^ 2) ∧
      ¬ IsComplexFractionalThetanullRational (fun k => jacobiCn (ellipticK k / 12) k)) := by
  have hw := non_thetanull_rational_witnesses
  have hsq := zBk
  have h4 : IsAdmissibleDn 4 := by simp [IsAdmissibleDn]
  have h5 : IsAdmissibleDn 5 := by simp [IsAdmissibleDn]
  have h12 : IsAdmissibleDn 12 := by simp [IsAdmissibleDn]
  have hsc5 : JacobiFunc.HasNoPole .sc 1 5 := by rintro ⟨h, _⟩; omega
  exact ⟨⟨by simpa [JacobiFunc.eval] using
          hsq .sn 1 4 (by omega) (by norm_num) trivial h4, hw.1⟩,
    ⟨by simpa [JacobiFunc.eval] using
          hsq .cn 1 4 (by omega) (by norm_num) trivial h4, hw.2.1⟩,
    ⟨by simpa [JacobiFunc.eval] using
          hsq .sn 2 5 (by omega) (by norm_num) trivial h5, hw.2.2.1⟩,
    ⟨by simpa [JacobiFunc.eval] using
          hsq .cn 1 5 (by omega) (by norm_num) trivial h5, hw.2.2.2.2.1⟩,
    ⟨by simpa [JacobiFunc.eval, jacobiSc] using
          hsq .sc 1 5 (by omega) (by norm_num) hsc5 h5, hw.2.2.2.2.2.2.1⟩,
    ⟨by simpa [JacobiFunc.eval] using
          hsq .sn 1 12 (by omega) (by norm_num) trivial h12,
      hw.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨by simpa [JacobiFunc.eval] using
          hsq .cn 1 12 (by omega) (by norm_num) trivial h12,
      by simpa [JacobiFunc.eval] using
          zBw .cn 1 12 (by omega) (by norm_num) trivial (by simp [JacobiFunc.IsAdmissible,
        IsAdmissibleCn])⟩⟩

/-- Universal division-polynomial algebraicity over `Z[theta_{00}(q(k)), theta_{01}(q(k))]`: for
every Glaisher-Jacobi elliptic function `g` and every non-pole reduced fraction `a / b` (`b >= 1`,
`gcd(a, b) = 1`), including every non-admissible level `b >= 7`, there exists a polynomial `P`
with coefficients in `Z[X_0, X_1]` whose specialization at `(theta_{00}(q(k)), theta_{01}(q(k)))`
is nonzero and annihilates `g(a K(k) / b; k)` for every modulus `k in (0, 1)`. -/
theorem division_value_algebraic_over_int_thetanulls (g : JacobiFunc) (a : ℤ) (b : ℕ)
    (hb : 0 < b) (hcop : Int.gcd a b = 1) (hpole : g.HasNoPole a b) :
    ∃ P : Polynomial (MvPolynomial (Fin 2) ℤ),
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
          ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P ≠ 0) ∧
      (∀ k ∈ Set.Ioo (0 : ℝ) 1,
        Polynomial.aeval (g.eval ((a : ℝ) * ellipticK k / (b : ℝ)) k)
          (Polynomial.map (MvPolynomial.eval₂Hom (algebraMap ℤ ℝ)
            ![thetaNull00 (ellipticNome k), thetaNull01 (ellipticNome k)]) P) = 0) :=
  zC0 g a b hb hcop hpole

end Mathoverflow459259

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459259.main) :=
  Mathoverflow459259.not_thetanull_rational_all_odd_primes
