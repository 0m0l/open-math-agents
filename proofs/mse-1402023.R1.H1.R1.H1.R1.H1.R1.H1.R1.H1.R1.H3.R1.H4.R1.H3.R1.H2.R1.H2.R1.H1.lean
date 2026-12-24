import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Elliptic curve primality verifier copied from the merged proof proofs/oeis-a113890.R1.H1.R1.H3.lean;
-- certificate steps generated with PARI/GP primecert.
/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace EcppK0.ECPP

/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => EcppK0.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1

def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]

open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'

open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm

/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end EcppK0.ECPP

namespace EcppK0

/-- Repeated squaring for the terminal Lucas certificate. -/
private def modPower {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | fuel + 1, e =>
    let b := modPower a fuel (e / 2)
    if e % 2 = 0 then b * b else b * b * a

private theorem modPower_eq {n : ℕ} (a : ZMod n) (fuel e : ℕ) (h : e < 2 ^ fuel) :
    modPower a fuel e = a ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, modPower]
  | succ k ih =>
    rw [modPower, ih _ (by rw [pow_succ] at h; omega), ← pow_add]
    split <;> rename_i hpar
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega


set_option maxRecDepth 16000 in
private theorem terminalPrime : Nat.Prime 819223737334903 := by
  apply lucas_primality _ (3 : ZMod 819223737334903)
  · rw [← modPower_eq _ 51 _ (by decide)]
    decide +kernel
  · intro q hq hdiv
    have hf : 819223737334903 - 1 = (2 * 3 * 3 * 1931 * 29411 * 801379 : ℕ) := by decide
    have h1931 : Nat.Prime 1931 := by norm_num1
    have h29411 : Nat.Prime 29411 := by norm_num1
    have h801379 : Nat.Prime 801379 := by norm_num1
    simp only [hf, hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three, Nat.dvd_prime h1931, Nat.dvd_prime h29411, Nat.dvd_prime h801379,
      hq.ne_one, false_or, or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← modPower_eq _ 51 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep35 : Nat.Prime 1603860238428010577236927 :=
  ECPP.compact_sound _ 0
    477305553569695174606061
    1060669737040223715215629
    _ terminalPrime (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep34 : Nat.Prime 21989590309503887442709199420255801269 :=
  ECPP.compact_sound _ 0
    19837958627649692660099308916083090124
    14728847302001343370045396912719962648
    _ primeStep35 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep33 : Nat.Prime 27042316150808296451831283915627004486226810297 :=
  ECPP.compact_sound _ 1
    23091240640732853899814479848154326439576761689
    4184280569884700862744672204714759297688579774
    _ primeStep34 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep32 : Nat.Prime 6867742868990820246303067030173433250027198772051572293 :=
  ECPP.compact_sound _ 1
    3621018583351326682017198842783171884568984598925389293
    1825808693975895474748525643179070682808553892917888530
    _ primeStep33 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep31 : Nat.Prime 491388109724582158692592078546143987419080664478578506886026971674647 :=
  ECPP.compact_sound _ 0
    127498120443901093735914434203480242225100792362579439572168480460880
    341386111245644828351611852862403763234157026103541078530849888863997
    _ primeStep32 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep30 : Nat.Prime 7877442786994776586000943611173234258891001582639478870151812364572780059 :=
  ECPP.compact_sound _ 7877442786994776586000943611173234258891001582639478867803534409013356059
    7724631929700235065061569597478051716581568279409176829449085336717409536
    1964607496879338917573741807958948873112209754342470660394257471341690342
    _ primeStep31 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep29 : Nat.Prime 62220032638951890619853103060935252027692324788371993581086111816881345540672144569 :=
  ECPP.compact_sound _ 0
    52251431702121170673227800746918175211193776083755735130073937973732360007469495515
    57058639235420657492879704889822904873020654480966892460927447399863640102158637514
    _ primeStep30 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep28 : Nat.Prime 636973104298919975684621513162904255295354182690417133473437274309228208917922931461332847 :=
  ECPP.compact_sound _ 0
    342386674309424435345306394582859847001661852939048517695180550264171472275681780118804157
    618900864851196818211786724976579376718668408862313345650453100639353002254395286759404140
    _ primeStep29 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep27 : Nat.Prime 3732025418087372137536197445621456031775480156289436221621860377825763464795571036093143576501 :=
  ECPP.compact_sound _ 0
    405175832617392357994570269524928689022805088748424206753681151103635082197393972678822153127
    3398644026605518271209980411117987794510851701723634823888759821566296294598044260836459632560
    _ primeStep28 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep26 : Nat.Prime 40144092467430071980585776465606376753006945299712108969972300018830196441095666514235128780358066231149 :=
  ECPP.compact_sound _ 16744537384484366682015398289846065793682544322482314745918094973393777046139159647617082448440848671325
    5985328596241609679811589853691470868089548220857417684119047864216892947533688358866319056302651940565
    14099359135670433502277535418028256283332950368422947965567314212408994148860752995402699125505887446217
    _ primeStep27 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep25 : Nat.Prime 20072046233715035990292888232803188376503472649856054465369586921718022487287596711513375528158492186877841 :=
  ECPP.compact_sound _ 3343725034823019260541270396559419520503105054839916094205844075735038444643991506852149860953917646538441
    14046620496786768214713584690472856110505143381327813942507498215775398397639699592775196311598882700375168
    8843632500441156073562854945035590841054465971908175959996031939512846506762796988636467983640484147393506
    _ primeStep26 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep24 : Nat.Prime 292340862918502637738392023219055962955089818176222544176963394272254385845475141846353391764081108224340668576411 :=
  ECPP.compact_sound _ 292340862918502637738392023219055962955089818176222544176963394272254385845475141846353391764081108224337277481627
    259945897814585783897019054146294340544705259705860146824276694544510516341727820717236308785776319833703636293849
    3911448251172278782314745596563477732606058633092708522636932123796935294018484974881983461077248939407295875911
    _ primeStep25 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep23 : Nat.Prime 205807967494625856967827984346215397920383231996060671100556368297149598347503296122446896399946293969089325389184807 :=
  ECPP.compact_sound _ 205807967494625856967827984346215397920383231996060671100556368297149598347503296122446896399946293969089325337516932
    40021996199495621392096812831240278897125654690873892544136891847262948580187264162098512425777553750675916732972537
    94664392795462622818601950863105250549255457293610134876926084902761390737212651117103260063179051937881396106251242
    _ primeStep24 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep22 : Nat.Prime 14537231389979458800284719201373527442147554438358882930700522965264512044426367517254191034225624712278910550782520555158472551 :=
  ECPP.compact_sound _ 14537231389979458800284719201373527442147554438358882930700522965264512044426367517254191034225624712278910550782520551767377767
    8346436212733079647490070816357248418401489169833713734178391197725411350127472895843967124148119674501216798943635182472098860
    12243531282756524794613593662081793425518672234886279322128759789156516525070685483455666417338659786172456137281033001060434915
    _ primeStep23 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep21 : Nat.Prime 55046157040966179432641307478029749565448012324329965185605095041436995477340929124128181393396328913785295345282033239207023766240149 :=
  ECPP.compact_sound _ 3391094784
    37592836608326570419409621936917309559616297546515950896467946470836945724289459273014532232130697740930931998725806491548998440466157
    33831548848995223535893473143496611522809949849325602428008796423038704695279569563066294365240175190944106661273748794345979356841141
    _ primeStep22 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep20 : Nat.Prime 1431200083065120665248673994428773488701648320432579094825732471077291238175899247318161270724920411659416360846703804749349116900136561 :=
  ECPP.compact_sound _ 866120999445503383379245191028394974474838918402974057249601272942108110560778321957956801039075285507164117184897533561425236503882372
    1427002767240725089792726448285660093819842239654931361058788962919916666046772782204455560344532749037270336258450354350052443431120830
    171374768909312382425201796047581130819456392558153358148931171477481331040968163365458110593599843529938436776053954444424412013502218
    _ primeStep21 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep19 : Nat.Prime 1006216916558262830712505855910190254856338407915004475256650086677855074027254177132502272009510129710770859587505165595800695600230475866558861530057 :=
  ECPP.compact_sound _ 195539574345600283290772678664883537728508215924418740926423689877351376806090273691225978239870875078747166228079115786330703709119951530483029191777
    618471722609468725485332579130547303593063842845223382788372762063616451905765844184265031547663766765017321415306040430628024837411592416348357982152
    837682069382199572345828495328574762877766029041496839203367028039411101351709798521371040067672490626552153148299258615020592458760798815214361824690
    _ primeStep20 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep18 : Nat.Prime 26823110731989570651230262203246611136763277773738913658635019914204867004692951091571363006124479938232772293499819045814090751869355170694771581367128502733 :=
  ECPP.compact_sound _ 26823110731989570651230262203246611136763277773738913658635019914204867004692951091571363006124479938232772293499819045814090751869355170694771581367128502732
    1270813895892456062869507275437822626297443305360385361173346669230337170424380857016668807339535658602895391755021211626478029703302885261376595168441499626
    7851163955159616377773036964515846803343966350249627471399820702412396852247799163225565661937176851426094695376157143484147313843659445669612532587626779827
    _ primeStep19 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep17 : Nat.Prime 858339543423666260839368390503891556376424888759645237076320637254555744150174477189605621747415642285002554648850151550502246537446505347214313595831557871443 :=
  ECPP.compact_sound _ 314866876042462584328058494441778456040135253050437378330201772491437672458394970043494569352510919215097258393694054419391617537879086938677399295824527786050
    159315568441968950381910707333304429287797424336623820446661082934575216486899618494900177247406367907027801385541865330998966739985044916715147844806027428922
    172512481969982407641617166383065931295824294681493203592011080918786338204499833923679555669973570014104616894149271896445531317442653248247409364987315784885
    _ primeStep18 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep16 : Nat.Prime 76841343814123643738355464586440728766592666669802132950802247336457633013380618964311767220594666208125463243493620297561427024363329765022138149857605243153871674933 :=
  ECPP.compact_sound _ 28485819045705353166517338979293803838040288112792647487904740419316899276923878339604008953094147627169190932548176830882770020889568916782962124843411487231465816462
    43022662818348163886915955060250040507421436450545760353792112345032569569853028991585428285997013553663329014292126333215590166308482331985717000009547935901766136280
    76699573476381952092055151591685592319822093388305067539464077138475915144422444070833571384207742143906107280082515161454118090218179369348015046241384104086491630719
    _ primeStep17 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep15 : Nat.Prime 738879621636331018416499774714959824791707223515186885991856063008512501146209907558944888950589803878540437032797459428546203263587322981758221754587874301740021787350007709421 :=
  ECPP.compact_sound _ 1
    458448705495515052536306181117027329710026744657582694835716616109370248290119691106467839231444297375886605755485986512029151882634418532900510154828581309515777938108757626210
    333672470346630351181315431889513665179251785955462853527644561227955217440457884642072205076029246694386534717595115799232013118868125494828925801584670865123152906159229756584
    _ primeStep16 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep14 : Nat.Prime 25528046919424397232551563168125632936191694706154436849301444842219745724794896768516721153237777146793122355021556496573919565745513864242188487914052136283243322519535057433944350030413498552177913 :=
  ECPP.compact_sound _ 0
    89701563881808283834030331239487740904408880680909653943208423147833076305404925031034314209283104631268046447743708968225075740951964261636745638277137821111993616673738737627971467342139133019913
    2504611044564029901916930615839641507243679693300769802600342027594922635738085779590039525538393287256715310178735809093900643826539809230113871743541100996065109785661375097494968615922969387257260
    _ primeStep15 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep13 : Nat.Prime 689257266824458725278892205539392089277175757066169794931139010739933134569462212749951471137419982936996716781972300566590590934569788946109197644401101081368364418790723085789335635448885322192154807 :=
  ECPP.compact_sound _ 689257266824458725278892205539392089277175757066169794931139010739933134569462212749951471137419982936996716781972300566590590934569788946109197644401101081368364418790723085789335635448885318801060023
    626425415001919569856472968146193497766057369912248468861702054216615207264173135051701677189082117165167757872395447507896997339090793635615430916698974377283278665607703828788970175273509991198281528
    186365700267699863515523853238024587820394473478944573924455959782516857531805559186842078609301776170640454689484666041340342640789779502328017927731178873400334096155329997197432998582935610639087409
    _ primeStep14 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep12 : Nat.Prime 77196813884339377231235927020411913999043684791411017032287569202872511071779767827994564767391038088926441817858068959250194262843232311435666575785169452646806288597453584108698079612278291415057958797 :=
  ECPP.compact_sound _ 0
    74251025616029288074834671571159360249221189360330170223261985000269802563854953064476566621177082540837829000561200942793456184493863902280141516584119076239921198273185377634902090058776450615719426273
    24689169789829372664535901481049423259383365668464411351245124677866326216467333256772624429475756350953406225525083361082318625395358547510530346768559917404018900947373848233569778863496170122886679286
    _ primeStep13 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep11 : Nat.Prime 201878192891499888795211154568542479537124364788322746129547079023592013354193868360673265841264043959506389899503045053969417052767999449870725035848643608590450064949552245550111983144090083688582065800486537153149991 :=
  ECPP.compact_sound _ 12484767633964101915290540952946810335864285153222497315064638512243426968875621614442568112848299081014338942443005316776695306000713535757744343284161478520523089267504226148931635763962355941014577864157198625180154
    101557911345478748023023652922207216793510116376966787091882203383256399407272278964496295256985696787268449258889134119802602000621300342157491552402856963811507292265758148268043708333841493884605577585398111274105383
    135909509149958714427621961143923479093575622867214574782533628271906774506696766686650446371632086675764655620127509789118726255473237647329694493635961185207085695068443783301609915471597622375220887229064108981104184
    _ primeStep12 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep10 : Nat.Prime 10314056896985155340355146588638427898907042772335601915437332501591331138272667864251676415024142949321588043499994967009647166990168278667927156936005773567414693139902866025988765589625979212747394483367489297690000328669089622799 :=
  ECPP.compact_sound _ 2748547101509403892931808631409867316672335198930716443875897907068975024025186807962930955080813800486733287351523738740003059655458783151714112478368258578978969642502061109496705175948459160904840879737510528013033205965344703033
    5193388321477631970090549930906689476125574774671148484354086233345921917785540788253902367857631224188621768253037206206670667054061001237608253402101219531728541996974103061377432889134441493547059665826245629513639463515210813613
    9131437545555208109971458076905732498474316039084568150806716490716915431053959292257193927267673449432629888143628857547757804404140624726216467027352004674542586250390110808000106830965995308214812249457402160649393998580812239128
    _ primeStep11 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep9 : Nat.Prime 4021414169615509330601866182237800674494136961674025707664581710164098392036061640127151243902033248875693562517302819886166540126028209168081762644178796585006718759207285172207383563538856635856810008558778246675892140926242890471799382564435989 :=
  ECPP.compact_sound _ 893788618016840400901329274003339563468613823537119082366900411384396270488268106615928458212151447819453752644931961656101376871684135393943657094833538965901065217067068550104823670381737332818960859357746312215191169750233182282133296817270123
    955992085859175174901842721928901634275483874161569591743107707288107439205136207413518317688888880572348738444728617529281286275708471647227529951068604154867604545417397341673925755917184497116744777577095769885599174320522576035318445630142878
    3694118802918982732437623659468536806001255715070730246952563733925553873070958043730443326468971408587568737722322702922148752014853768162542299586387179561229988233329622044430499859573708373758913552857258610132827819936635000717190612458330252
    _ primeStep10 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep8 : Nat.Prime 2276120420002378281120656259146595181763681520307498550538153247952879689892410888311967604048550818863642556384793396055570273540119282088838676060370159631927585571311442134224309281960505577048444764131087523759259157733678371398389351439133482843 :=
  ECPP.compact_sound _ 2109477604249770964240461706425030282797317313453819504290045150076261521228416883657513472426095251508115407841259701273655984754585079133626261968341080958430620294113647476936630225895846597487733148570923267969470214611872039938605562102730033227
    1136364727527778254343555834324591447977217277062178769309168536335457622759862436668589450122472576015821265162199169810901726721514813780147928273077585783291126083603070812410784155473060772375495241913902707834452514963801247847984609693577796385
    1249115829371047629350395416159427610251844449919744533928449170320989706755533189947830999896419256959568017418718869871390760485914212783858639578099016074509704816805362620440308660840265958850000364968262452117108749890306541803476336989067169211
    _ primeStep9 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep7 : Nat.Prime 3800458750361751037391689841803402294347454907591113097320509321486154794130567491912487116188301739213993749178696996534550185936598238370479710101262744791365503734096026878767866494113478961702150225114271755562426588841634559498350060542430548233977947 :=
  ECPP.compact_sound _ 3800458750361751037391689841803402294347454907591113097320509321486154794130567491912487116188301739213993749178696996534550185936598238370479710101262744791365503734096026878767866494113478961702150225114271755562426588634856880390022031842236529020665947
    55677652618639553842788215612713726839452938603286547132961516101800126066984478626643688160799869097588301412022367411666373597427053509220048933342527490410032447235873183397991714796857108284678979766373029994411377184649997608954159874675222649720737
    2300799142451454279759845313308223682762373877481752848407273131982954579077032972008628790364698077088862792794941567709082830829165309142512289430301658796865923711916669450435374749139907310164269148068049113585893819492651884894051390716950412676251398
    _ primeStep8 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep6 : Nat.Prime 2450654633320463364983875321050030537151895180299309944366866117747994776175529303128581385691521554605865354329671868221253711718068592835194345111922654927078695875168089991773144779826856945236340688642229420085319552227285917293962335606904414675264548953158183939 :=
  ECPP.compact_sound _ 1381523410285098572299241068304761895270197201321510829923961713964000744541232851961894887958809549663989083229492181259264414479010529801839951126629588844051702762882924465533249203039277832205264177521988266148519264016488631136648243071249561369841593408503610716
    1259013232322586481076196271791847836232835203794305161227562748438601513516909622948839438175955970812718134740657799293724501129649555601252134997825122035796373442258736430466479124103100994689058182250360909300600128022088088881377412216099171209212365048144448927
    1725270111537345737431011519823247377403541598646038422061644956529439101593947029370172643371706868057795879370559299931198089700472863229328757745111168775025493962079662598330921324050304008240630641869275729447248047884611412881491562103202004621467911345047730365
    _ primeStep7 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep5 : Nat.Prime 6352180131824173937792614283922594853335975471771941552337025450650805891669361921705589323479537381271259597844556691273009143399432207109601983000206759288545818998837159633983725006212917756647588397422716074166489694394357802300127092048387371678135987667036034118103989 :=
  ECPP.compact_sound _ 4741657079983791850674517978153759729129262688577707372992869340380056087101103161882317991156173250247917049540743240043110348774542518737169627797087366434438645400065552261795881919013457152960590016685565736905037425591217763939375305890397642988668751060547397455209921
    5919698742622164937336180883037936007920255607403516015017398927632042186709710361499176696405095743237632465994678546246202823930505401346123736054310322770794351717113810537336329862567475952783438958771326354259507885936341011823657259716884986923587497486291340406357822
    5792586259936071233693646498635909609594345439913868350923290605988197970259722293600764143261132023286926919148749900241089856497549430862241534551968566166569790618339859968391591934047039527392896088263529002412222029499047038117178136847677260666538657378727644917587338
    _ primeStep6 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep4 : Nat.Prime 8973750280948537818615377369354585439687145892874108918752725202236196086384874264241172859636836376671433518913396615988145108916951476712426075335017655166777975212974190643197466425991750729368993902875732746010163136451322005708864015304301061266580014601512958040143470932433 :=
  ECPP.compact_sound _ 4437738027275058212763850282096541969161843498118107655544042523735157435826654595539113703815174799002496212372835428187005021560483320389383707796263828962723416491054782173062231632473235402370466490086715441700040621060966460187612975492465927260983496567194620635220472061409
    5022738022798822544260155287193682653575900664194697726315329403378655032600126444441987072509495700374751110515973250566119188431669268828731779232319509745740476175132100342605472198386934754743254924692054110503390187676075175068386520422774279952912594454424932461278667405180
    5333095993230154736029355486432767100177632319400630197726091207627765409581530860104649295655575906822912070827075521339829068525201210439810949913731680458539031094437768373538409377030789368866826771202710202836031626470822800712495523156416356558487614774710803651072615227610
    _ primeStep5 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep3 : Nat.Prime 131213243338000301335860911895456335422219719782432361702674797623676626610726647464810948471632419268706527084465718325730595015492337129535516272640839342367200719501817219344668359417285466851973554980709244845486434554232749322004331201775873043832742723702217148141144050378705411413 :=
  ECPP.compact_sound _ 131213243338000301335860911895456335422219719782432361702674797623676626610726647464810948471632419268706527084465718325730595015492337129535516272640839342367200719501817219344668359417285466851973554980709244845486434554232749322004331201775873043832742723702217148141144050378705411412
    19522246238254253026262049638916101663635960314074660837260425610497381085696347838734164509402328276697584615975348526245069240142967750546337428176112175585978659338320589665857665184148187856432463629399205724057991485144841694539338443507263451622978895464836825719707640399111190910
    38231533261069328365708501228044823230780415690696004776357632655392674037147480393726904357095701024736538346756285880549698868925655829742512859190544637037410424991489371792253546790253532260622165191856554612888555402561505973532491210009083996643313784126323502291843129567134690050
    _ primeStep4 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep2 : Nat.Prime 537580657955787234573022156035684606224834191948625385895858645864203139224147074663330455888278021743890641465056047980518247778472105219707010170475886762504234611119753405118613372978380023793917329279245072853654713719005947851849918805202737995896993897763809817869119781274035762113551001 :=
  ECPP.compact_sound _ 260724889825945003247417638591733504266121843552354729383092680060010851424390118092405910026199558768652195791072466383123443904930907416229749261262835972288091631941650557102438043099088283294514612229592739738428456108811308291808758118961964066669391249785722474773593798666320648657108455
    202539712316116324351749590309498124122680169113246083382733838343967476121064228942778642360499459765578897514164520928520704185469677021396781676698488466936231689305545317576653905476004224919926117473427624865939570561169971508708242101119036635164106089884161277043082219957411120722482358
    372504628117694737570587113192687536869955380497305886705819619146690069759043644361158856820670216965160235531682494776661320577584239518324620450907585765341609935200683926842395774225343783898501840092902077843334816033903142774472283923904035728475568016709860320181704560670278755974525281
    _ primeStep3 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep1 : Nat.Prime 69885485534252340494492880284638998809228444953321300166461623962346408099139119706232959265476142826705783390457286237467372211201373678561911322177966454808077410328359582503789553835578515205804447039507150086310872242284724754822888773136260413238550534062664235603577029862598801406686188253 :=
  ECPP.compact_sound _ 42386967977354748816932618463706708931929666311522526266701258746456617253084248949477837744898852603816775173657813222675606582767363705794367794880180900885493430642271724293546688954073128741578206510744514145743527446697288110717447636836076082436033395288520818898884635406292830875822534736
    21583991851330076356955953227591537133553630432331419449791259916825951835517251225151484056160242533423911885258820113570581797529767704199236872071728002517028910829989563163559137724209503054832547856272669077865081500767380527609399455883197346652898444162228174093164216999836725088006506079
    12839137451739138031580882864496083885164058089563884195763938213711034976450725390096981982714639514056623869591604613418247309645805536331455376034058319382814210647672875558303976977069491508119750731553220494323947770351472997714203010288966028420162843330786426402158146563362229311811566841
    _ primeStep2 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep0 : Nat.Prime 993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313 :=
  ECPP.compact_sound _ 186037109469016398049845380780890282144457456800392355185148975178477055932440398808857710144108885374538056777348881045562574722866890622787234019669348946670616671729934617200959150256906621068733531018894787962760584991322844699399335719399414650467203170738795580607565934603817936960723674499688076458
    447060085066095621111194135581714783126008675665576862119177072422317944827350936807741750960509791216265765808255159053147874529380425344643133416443702676000402977947268158279771814098125035565609197073756511510748067807109840837483875507761161695797669421679942194910951641368768207586282725405476396627
    54973183227015297618206490718586613903254501052032411579494809993466275291559837653939910145118061054182785410117906578496103436884261525899850312341153113391554611625709124207388348966894706712421610953996500784129104013343747695099907594671971154141432466576350860289445385699850487467673431559095450398
    _ primeStep1 (by decide +kernel)

theorem prime_P : Nat.Prime 993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313 := primeStep0

end EcppK0

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

/-- The filter hypothesis fails once the factorization of `2 ^ (2 * t) - 1` is given as an
explicit list of primes; the binomial coefficients are computed as descending factorials. -/
theorem filter_false (t : ℕ) (l : List ℕ) (hprod : l.prod = 2 ^ (2 * t) - 1)
    (hp : ∀ p ∈ l, p.Prime)
    (hc : (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm]
  simp only [← Nat.primeFactorsList_count_eq, ← hperm.count_eq,
    Nat.choose_eq_descFactorial_div_factorial]
  exact hc

theorem pr_2 : Nat.Prime 2 := Nat.prime_two

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_7 : Nat.Prime 7 := by norm_num

theorem pr_11 : Nat.Prime 11 := by norm_num

theorem pr_13 : Nat.Prime 13 := by norm_num

theorem pr_17 : Nat.Prime 17 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_29 : Nat.Prime 29 := by norm_num

theorem pr_47 : Nat.Prime 47 := by norm_num

theorem pr_67 : Nat.Prime 67 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_107 : Nat.Prime 107 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_1153 : Nat.Prime 1153 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_2729 : Nat.Prime 2729 := by norm_num

theorem pr_4139 : Nat.Prime 4139 := by norm_num

theorem pr_12889 : Nat.Prime 12889 :=
  lucas_cert 12889 13 2 [2, 2, 2, 3, 3, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20551 : Nat.Prime 20551 :=
  lucas_cert 20551 3 2 [2, 3, 5, 5, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54581 : Nat.Prime 54581 :=
  lucas_cert 54581 10 2 [2, 2, 5, 2729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142711 : Nat.Prime 142711 :=
  lucas_cert 142711 3 3 [2, 3, 5, 67, 71]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_67, pr_71])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_426011 : Nat.Prime 426011 :=
  lucas_cert 426011 6 3 [2, 5, 13, 29, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_29, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_706009 : Nat.Prime 706009 :=
  lucas_cert 706009 7 3 [2, 2, 2, 3, 23, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3107971 : Nat.Prime 3107971 :=
  lucas_cert 3107971 10 3 [2, 3, 3, 3, 3, 3, 5, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92726113 : Nat.Prime 92726113 :=
  lucas_cert 92726113 10 4 [2, 2, 2, 2, 2, 3, 47, 20551]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_47, pr_20551])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17322305347 : Nat.Prime 17322305347 :=
  lucas_cert 17322305347 3 5 [2, 3, 3, 17, 29, 1153, 1693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_17, pr_29, pr_1153, pr_1693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_964524083681 : Nat.Prime 964524083681 :=
  lucas_cert 964524083681 6 5 [2, 2, 2, 2, 2, 5, 113, 4139, 12889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_113, pr_4139, pr_12889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_334031542261099 : Nat.Prime 334031542261099 :=
  lucas_cert 334031542261099 2 7 [2, 3, 11, 54581, 92726113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_54581, pr_92726113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18970768920015252259 : Nat.Prime 18970768920015252259 :=
  lucas_cert 18970768920015252259 3 9 [2, 3, 1279, 142711, 17322305347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1279, pr_142711, pr_17322305347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284602222700386092179 : Nat.Prime 284602222700386092179 :=
  lucas_cert 284602222700386092179 2 9 [2, 426011, 334031542261099]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_426011, pr_334031542261099])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115217370846302143114697 : Nat.Prime 115217370846302143114697 :=
  lucas_cert 115217370846302143114697 3 10 [2, 2, 2, 7, 11, 13, 107, 109, 1279, 964524083681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_11, pr_13, pr_107, pr_109, pr_1279, pr_964524083681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_728012485667587623793883 : Nat.Prime 728012485667587623793883 :=
  lucas_cert 728012485667587623793883 5 10 [2, 1279, 284602222700386092179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1279, pr_284602222700386092179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313 : Nat.Prime 993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313 := EcppK0.prime_P

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro t ht hlt hto htp hqm hpm
  obtain rfl : t = 1279 := by omega
  intro B poly product r hf
  exfalso
  exact filter_false 1279 [3, 706009, 3107971, 18970768920015252259, 115217370846302143114697, 728012485667587623793883, 993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313, 2 ^ 1279 - 1]
    (by decide +kernel)
    (List.forall_mem_cons.2 ⟨pr_3, (List.forall_mem_cons.2 ⟨pr_706009, (List.forall_mem_cons.2 ⟨pr_3107971, (List.forall_mem_cons.2 ⟨pr_18970768920015252259, (List.forall_mem_cons.2 ⟨pr_115217370846302143114697, (List.forall_mem_cons.2 ⟨pr_728012485667587623793883, (List.forall_mem_cons.2 ⟨pr_993606175009756847472391899814986540430475219741214523758037853444326702794519221253698310818011397675216288870561456112583584428088532799849918530108210299393382273915481171832640932460649156171149976820183188772235159422178758127844554927754096501538179015384479228533295586732233666016869867824298350313, (List.forall_mem_cons.2 ⟨hqm, (fun _ h => by cases h)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
    (by decide +kernel) hf
