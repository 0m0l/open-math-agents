import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private theorem terminalPrime : Nat.Prime 1093713329864856091 := by
  apply lucas_primality _ (2 : ZMod 1093713329864856091)
  · rw [← modPower_eq _ 61 _ (by decide)]
    decide +kernel
  · intro q hq hdiv
    have hf : 1093713329864856091 - 1 = (2 * 3 * 5 * 13 * 101 * 157 * 457 * 386991719 : ℕ) := by decide
    have h5 : Nat.Prime 5 := by norm_num1
    have h13 : Nat.Prime 13 := by norm_num1
    have h101 : Nat.Prime 101 := by norm_num1
    have h157 : Nat.Prime 157 := by norm_num1
    have h457 : Nat.Prime 457 := by norm_num1
    have h386991719 : Nat.Prime 386991719 := by norm_num1
    simp only [hf, hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three, Nat.dvd_prime h5, Nat.dvd_prime h13, Nat.dvd_prime h101, Nat.dvd_prime h157, Nat.dvd_prime h457, Nat.dvd_prime h386991719,
      hq.ne_one, false_or, or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← modPower_eq _ 61 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep18 : Nat.Prime 552026647843557611200939 :=
  ECPP.compact_sound _ 0
    213944892587123150557636
    505754025820587724184100
    _ terminalPrime (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep17 : Nat.Prime 322763356674353731630182898813 :=
  ECPP.compact_sound _ 0
    31152624192919876682395006314
    50490258701680545547850983501
    _ primeStep18 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep16 : Nat.Prime 447995539064002978716026296092269 :=
  ECPP.compact_sound _ 447995539064002978716026244424394
    6454269734271576693327526712519
    165448243361709918022264969084206
    _ primeStep17 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep15 : Nat.Prime 396028056532578631997866965346339397 :=
  ECPP.compact_sound _ 1
    232689251072041064413662167788320260
    369231888351543341645598294607067321
    _ primeStep16 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep14 : Nat.Prime 4130860472330956366669500829557628059667065967 :=
  ECPP.compact_sound _ 4130860472330956366669500829557628059615398092
    1091462948050336974448556865364486023663887073
    1098542995970872209134130716205277664018447191
    _ primeStep15 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep13 : Nat.Prime 25215464072871993731772839176220073564498629571623577709 :=
  ECPP.compact_sound _ 0
    9753314488122531865195345268420360598954206888561863245
    21261656250137200089319425208985863745740278480965284255
    _ primeStep14 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep12 : Nat.Prime 5474125150541222275301693331391322173566081003208949997549894277 :=
  ECPP.compact_sound _ 0
    3071544541928928861713368659882523605260402079029715851719630000
    4745927405365664690433651841261345215595352074242334115989832358
    _ primeStep13 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep11 : Nat.Prime 7662089180211344488961577742401782508191506833562468487362236953438197 :=
  ECPP.compact_sound _ 0
    2027034131727527324985370600836616839132781512543543878069037629573753
    7295351276190795972401146974453857614075963725520515263280155672030182
    _ primeStep12 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep10 : Nat.Prime 265166293197759285668865439038793941775879810574387731454040559959114996738311923 :=
  ECPP.compact_sound _ 265166293197759285668865439038793941775879810574387731454040559959114993347217139
    6181231309136987498582114532447046142161573480294585221567690532663760254751408
    143650088737765887204191801863442528031052385311921067574071036942354777691779900
    _ primeStep11 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep9 : Nat.Prime 812279663292004855640864797560512861138984266316023208175512343053305175658106499969911 :=
  ECPP.compact_sound _ 812279663292004855640864797560512861138984266316023208175512343053305175655753640129399
    284753196186524993536060198737061147676201255640531809579412139620992212015848614580490
    788797451018310231353773462831374014612235864904734263579223289616938384755791880905711
    _ primeStep10 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep8 : Nat.Prime 3262927407443983505109353891800580163195299801402679501494951559796314851436275667929679673 :=
  ECPP.compact_sound _ 0
    442600861273583464071257152362456540979306227478111697762008250579636200405091517294495651
    249000272877250524931113222796122804613852921454108817098908158895022436611303159666188653
    _ primeStep9 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep7 : Nat.Prime 253137140635473362530405275418848534364895369060172519906840323295731769708945894230711966577749623754177 :=
  ECPP.compact_sound _ 253137140635473362530405275418848534364895369060172519906840323295731769708945894230711966577749473226177
    30059139641867285508175073829913638990877838535098475965959928359646942884528007768919272207833919448622
    195166183125346178669545957882217182334107270889809474427380427156432696588151363733095647525212523356858
    _ primeStep8 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep6 : Nat.Prime 2646624746486064647264146276086687081345290552134821747471361447736284697879002362280016553741877428251041619041 :=
  ECPP.compact_sound _ 30213505065014543750238227748132756032884294426271768037262682382464967196241738412518024059974130326949791167
    126704355570955081339161049604296115481203092141104344693681039591599386623370478075461862673062630096968974577
    2463993242063189935592508253937713421206670972425904173765643956045569421364095134968245349158779179978959276843
    _ primeStep7 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep5 : Nat.Prime 5682790309658934233571218657672917114071306348895055099022582538554470986741411185781701984334819270536536810894836333 :=
  ECPP.compact_sound _ 0
    749469140090362100857648306824147774726326630533662266499965079862927604197694231995689183264443881038935554903511587
    661955016372586291936477598271898165907395461294389847299412296775580961490986767953108382041993757912883367042168117
    _ primeStep6 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep4 : Nat.Prime 31528120637987767127853121112769344148867607623669765689377276872724409956567183381720324891848232397943626619065547275441 :=
  ECPP.compact_sound _ 10818784913267787724164989342734709774752536964711008113549379116246068394463780499537200417884147188559710477678997205281
    14750806039315299916935924465045258592158353134036535612154675736462486341564417595065982603312432556184146149033111762251
    4953007375367961350758573066038799935596500029019016086976506730029296195702913203851735044815435004957117134149979837577
    _ primeStep5 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep3 : Nat.Prime 504449930207804274045649937804309506381881721978716251030036468068932084103394084413662842115370289468039759242013935071889 :=
  ECPP.compact_sound _ 1
    28737018573602880779354540471231422028134874114848279271527439251734207073641951376082473773060868639313284261161517265676
    440170389494682712843867651231103489715816943686865137929007867392352702163826746350549549263746093903296020526418803874299
    _ primeStep4 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep2 : Nat.Prime 2017799720831217096182599751217238025527526887914865004120145935202884061655694069567212839472685688495111294176619084689921 :=
  ECPP.compact_sound _ 2017799720831217096182599751217238025527526887914865004120145935202884061655694069567212839472685688495111294176619033022046
    1756021076538985252780529370033188399435329440925402304717768343599983064558535683679719379565485568030733698633964025916357
    363321999528879189316756941434749801656738493529058329580222378004094906451092509457329413466042651061439405341146542724644
    _ primeStep3 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep1 : Nat.Prime 4196418079412682194930952702606489921689597668796544749068667501570978032176912189941473918645715341218916713058874853139650994081 :=
  ECPP.compact_sound _ 4196418079412682194930952702606489921689597668796544749068667501570978032176912189941473918645715341218916713058874850786791153569
    445133617508303689761539121476387428301090126988596329364221278305298333796432178400728357360870788120425863666980930703496670741
    3386469080325924105485164772765290073192871415731930473445440849686919789822715283502657944107145875395570907566743659716342978839
    _ primeStep2 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep0 : Nat.Prime 4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697 :=
  ECPP.compact_sound _ 351843184248752315123129099807520308068609866527452961342334362569451966870599619021524381251013319749351512273665908396430692360942899618
    2590075220490935404631252858994980081210198713862431099843532971381222510926715740626123826540961489647901620437884447865341249497036656525
    1382445280162500921078403185998890030649317425658965809211347735939756401352802839679787531386029705808447492004963517307147255571896844657
    _ primeStep1 (by decide +kernel)

theorem prime_P : Nat.Prime 4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697 := primeStep0

end EcppK0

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
namespace EcppK1.ECPP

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
  | .affine x y => EcppK1.ECPP.onCurve n a b x y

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

end EcppK1.ECPP

namespace EcppK1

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
private theorem terminalPrime : Nat.Prime 2728469407291 := by
  apply lucas_primality _ (14 : ZMod 2728469407291)
  · rw [← modPower_eq _ 43 _ (by decide)]
    decide +kernel
  · intro q hq hdiv
    have hf : 2728469407291 - 1 = (2 * 3 * 5 * 11 * 233 * 3463 * 10247 : ℕ) := by decide
    have h5 : Nat.Prime 5 := by norm_num1
    have h11 : Nat.Prime 11 := by norm_num1
    have h233 : Nat.Prime 233 := by norm_num1
    have h3463 : Nat.Prime 3463 := by norm_num1
    have h10247 : Nat.Prime 10247 := by norm_num1
    simp only [hf, hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three, Nat.dvd_prime h5, Nat.dvd_prime h11, Nat.dvd_prime h233, Nat.dvd_prime h3463, Nat.dvd_prime h10247,
      hq.ne_one, false_or, or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← modPower_eq _ 43 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep15 : Nat.Prime 7759585679482065388249 :=
  ECPP.compact_sound _ 0
    707886130816411025823
    3312728510833520439725
    _ terminalPrime (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep14 : Nat.Prime 2789028895598132780619205350683269 :=
  ECPP.compact_sound _ 0
    1495765535672485586010437479216345
    968657597255273187467793090980171
    _ primeStep15 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep13 : Nat.Prime 955093706246110827628858184106863407126137469 :=
  ECPP.compact_sound _ 0
    601733703047749600814316755893988624012575696
    201059712981616683384074123132149868587844286
    _ primeStep14 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep12 : Nat.Prime 5859450342184883792329468423443470769880661463966128919293 :=
  ECPP.compact_sound _ 5859450342184883792329468423443470769880661463966077251418
    2264948505377564307213804547138590925921563163590846881852
    692034075761618643457024295431370600057925498093478350433
    _ primeStep13 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep11 : Nat.Prime 11718900684369767584658936846910260446148661210216248144857 :=
  ECPP.compact_sound _ 8286702519258906028456904949565216402450706070498009029791
    10288709031669436622817644289569521611323011484188762300227
    10697502795774281454340763535716084458072365304831945476091
    _ primeStep12 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep10 : Nat.Prime 187502410949916281354542989550295972131864628004576560249843 :=
  ECPP.compact_sound _ 187502410949916281354542989550295972131864628004576508581968
    161366453631055367932103370962334055351343291222589351640571
    128719499785502429887616318026603076122164497273752689641971
    _ primeStep11 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep9 : Nat.Prime 8844113719685651158931083731108234961778206560537469170594131011 :=
  ECPP.compact_sound _ 8844113719685651158931083731108234961778206560537469170542463136
    1064504189768321731541566406110660684593202925824441873352072093
    3025161951115477546420747874041395647925832262903361455423916856
    _ primeStep10 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep8 : Nat.Prime 4231934947210743136502000358586483631157590288383722612776637036202999 :=
  ECPP.compact_sound _ 0
    1854833246713036743823422204544809409646065364643364031497191372160442
    1558901557712717902084571813013554044506954950550070749963754690980394
    _ primeStep9 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep7 : Nat.Prime 216166204511397639991196871828510088776645834221074356479731571787118553190217 :=
  ECPP.compact_sound _ 0
    1708470243870801692989852609763096149918949264111833140879511679427480918933
    159947340390799032396056593268577662633982727119046849684738089725007868660827
    _ primeStep8 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep6 : Nat.Prime 39847634752970206571404164282775998774620347010194023551001039704765233671263206018267221847 :=
  ECPP.compact_sound _ 39847634752970206571404164282775998774620347010194023551001039704765233668914928062707797847
    24530045426355162868603849666154876893115290103302420719062769384163444037461857985544237630
    38471786597703315198965075403391314392599570716775216337477136946713498558985837217714524675
    _ primeStep7 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep5 : Nat.Prime 1354711179975862139018874118011656601661697324830729781857817354212029585899405275235619116510163280129 :=
  ECPP.compact_sound _ 0
    433900962385756186050536676316677641725374836481359813109779439253062624739212066017589928589320954717
    107228921378006968730024271140615574462159197016953937894188038835316625384873181111276414422585361075
    _ primeStep6 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep4 : Nat.Prime 143310297207251496561979243963882407215841287217109777429635842551406007208620576375673318128331647164612812132277 :=
  ECPP.compact_sound _ 14994188407591778985982182697865365105516877345545632359238368898478884771018393716629285042146531954189748697125
    13800000416679203380770240823562100506771799577753717024527147133883085868652243242696285827974182742965922271001
    31901268533317885638699510107738224715068090384988522770798509324650825247544813620091581050711507711636996684941
    _ primeStep5 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep3 : Nat.Prime 119989877428135053507236070970605151479459261273547837228655083694840340947392671491536293417777381357277104510444254185394317 :=
  ECPP.compact_sound _ 1
    44377145276031226465779196635432712765540210959208989713917186807604206071282347290430662254389476301216806559159049057983790
    63299165357054054255492943970969168701213562658825621716899453183033382949384104327814787401326446399141258582601052391016914
    _ primeStep4 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep2 : Nat.Prime 287576499505320723094347995921333160211730066094257715694312465404426800111438888138059422768398362412791401039280826871380127480793 :=
  ECPP.compact_sound _ 7801070266514708979023610757142110922257306249865908350168215035050961473593238855799812747066793157979185525209057219115990658127
    274888476192547986283701901899794690920017598308155109612822983368684686162270980059487144509739012612531139422329791791113345269201
    61596551225283295677432379178196723518838950182814931735782842247904756187702661395193152780876174068250713276111110630477778632377
    _ primeStep3 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep1 : Nat.Prime 60910184544221780953314059915438777008210958533339203360120658437260942671817831122937824515083876686278824675791695360234856219265897599353793 :=
  ECPP.compact_sound _ 55274045315914975350436095157090745368776651948727362853385918269495609520402476478739397857909474827549191962070375695699887533396901408918458
    1235084902344555178565137899993071430637584961918165137791326723290832927222044636138406403283234077919581059527803046235844338379430084403107
    18992542964821494176610914564899056362666395931015955047608975372979276462082730969561007810247385146874078202496206193442313059537221739847763
    _ primeStep2 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep0 : Nat.Prime 36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329 :=
  ECPP.compact_sound _ 0
    21911688816491668258307468353594034935807717120400075557979665014662264849877248625962776746060998144274021557598377244436000197089811104384239951137730711
    34094759098077306882284760927343204526355369071716089507536871284769510365776339184340992234000901909476805597175142901997442881126676502752203348786763296
    _ primeStep1 (by decide +kernel)

theorem prime_P : Nat.Prime 36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329 := primeStep0

end EcppK1

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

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

theorem pr_19 : Nat.Prime 19 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_29 : Nat.Prime 29 := by norm_num

theorem pr_31 : Nat.Prime 31 := by norm_num

theorem pr_37 : Nat.Prime 37 := by norm_num

theorem pr_41 : Nat.Prime 41 := by norm_num

theorem pr_43 : Nat.Prime 43 := by norm_num

theorem pr_47 : Nat.Prime 47 := by norm_num

theorem pr_53 : Nat.Prime 53 := by norm_num

theorem pr_59 : Nat.Prime 59 := by norm_num

theorem pr_61 : Nat.Prime 61 := by norm_num

theorem pr_67 : Nat.Prime 67 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_73 : Nat.Prime 73 := by norm_num

theorem pr_79 : Nat.Prime 79 := by norm_num

theorem pr_83 : Nat.Prime 83 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_97 : Nat.Prime 97 := by norm_num

theorem pr_101 : Nat.Prime 101 := by norm_num

theorem pr_103 : Nat.Prime 103 := by norm_num

theorem pr_107 : Nat.Prime 107 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_113 : Nat.Prime 113 := by norm_num

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_131 : Nat.Prime 131 := by norm_num

theorem pr_137 : Nat.Prime 137 := by norm_num

theorem pr_139 : Nat.Prime 139 := by norm_num

theorem pr_149 : Nat.Prime 149 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_157 : Nat.Prime 157 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_269 : Nat.Prime 269 := by norm_num

theorem pr_271 : Nat.Prime 271 := by norm_num

theorem pr_277 : Nat.Prime 277 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_293 : Nat.Prime 293 := by norm_num

theorem pr_311 : Nat.Prime 311 := by norm_num

theorem pr_313 : Nat.Prime 313 := by norm_num

theorem pr_317 : Nat.Prime 317 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_347 : Nat.Prime 347 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_359 : Nat.Prime 359 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_373 : Nat.Prime 373 := by norm_num

theorem pr_389 : Nat.Prime 389 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_409 : Nat.Prime 409 := by norm_num

theorem pr_419 : Nat.Prime 419 := by norm_num

theorem pr_421 : Nat.Prime 421 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_439 : Nat.Prime 439 := by norm_num

theorem pr_443 : Nat.Prime 443 := by norm_num

theorem pr_449 : Nat.Prime 449 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_463 : Nat.Prime 463 := by norm_num

theorem pr_467 : Nat.Prime 467 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_487 : Nat.Prime 487 := by norm_num

theorem pr_491 : Nat.Prime 491 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_503 : Nat.Prime 503 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_521 : Nat.Prime 521 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_569 : Nat.Prime 569 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_577 : Nat.Prime 577 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_617 : Nat.Prime 617 := by norm_num

theorem pr_641 : Nat.Prime 641 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_653 : Nat.Prime 653 := by norm_num

theorem pr_659 : Nat.Prime 659 := by norm_num

theorem pr_661 : Nat.Prime 661 := by norm_num

theorem pr_673 : Nat.Prime 673 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_691 : Nat.Prime 691 := by norm_num

theorem pr_719 : Nat.Prime 719 := by norm_num

theorem pr_739 : Nat.Prime 739 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_757 : Nat.Prime 757 := by norm_num

theorem pr_761 : Nat.Prime 761 := by norm_num

theorem pr_787 : Nat.Prime 787 := by norm_num

theorem pr_823 : Nat.Prime 823 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_839 : Nat.Prime 839 := by norm_num

theorem pr_877 : Nat.Prime 877 := by norm_num

theorem pr_881 : Nat.Prime 881 := by norm_num

theorem pr_883 : Nat.Prime 883 := by norm_num

theorem pr_907 : Nat.Prime 907 := by norm_num

theorem pr_911 : Nat.Prime 911 := by norm_num

theorem pr_967 : Nat.Prime 967 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_1013 : Nat.Prime 1013 := by norm_num

theorem pr_1021 : Nat.Prime 1021 := by norm_num

theorem pr_1031 : Nat.Prime 1031 := by norm_num

theorem pr_1049 : Nat.Prime 1049 := by norm_num

theorem pr_1051 : Nat.Prime 1051 := by norm_num

theorem pr_1063 : Nat.Prime 1063 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1109 : Nat.Prime 1109 := by norm_num

theorem pr_1117 : Nat.Prime 1117 := by norm_num

theorem pr_1123 : Nat.Prime 1123 := by norm_num

theorem pr_1151 : Nat.Prime 1151 := by norm_num

theorem pr_1187 : Nat.Prime 1187 := by norm_num

theorem pr_1193 : Nat.Prime 1193 := by norm_num

theorem pr_1201 : Nat.Prime 1201 := by norm_num

theorem pr_1279 : Nat.Prime 1279 := by norm_num

theorem pr_1283 : Nat.Prime 1283 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1291 : Nat.Prime 1291 := by norm_num

theorem pr_1307 : Nat.Prime 1307 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1361 : Nat.Prime 1361 := by norm_num

theorem pr_1399 : Nat.Prime 1399 := by norm_num

theorem pr_1487 : Nat.Prime 1487 := by norm_num

theorem pr_1559 : Nat.Prime 1559 := by norm_num

theorem pr_1601 : Nat.Prime 1601 := by norm_num

theorem pr_1613 : Nat.Prime 1613 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1663 : Nat.Prime 1663 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_1831 : Nat.Prime 1831 := by norm_num

theorem pr_1847 : Nat.Prime 1847 := by norm_num

theorem pr_1873 : Nat.Prime 1873 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_2003 : Nat.Prime 2003 := by norm_num

theorem pr_2053 : Nat.Prime 2053 := by norm_num

theorem pr_2113 : Nat.Prime 2113 := by norm_num

theorem pr_2141 : Nat.Prime 2141 := by norm_num

theorem pr_2207 : Nat.Prime 2207 := by norm_num

theorem pr_2213 : Nat.Prime 2213 := by norm_num

theorem pr_2237 : Nat.Prime 2237 := by norm_num

theorem pr_2267 : Nat.Prime 2267 := by norm_num

theorem pr_2287 : Nat.Prime 2287 := by norm_num

theorem pr_2381 : Nat.Prime 2381 := by norm_num

theorem pr_2389 : Nat.Prime 2389 := by norm_num

theorem pr_2417 : Nat.Prime 2417 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2593 : Nat.Prime 2593 := by norm_num

theorem pr_2621 : Nat.Prime 2621 := by norm_num

theorem pr_2657 : Nat.Prime 2657 := by norm_num

theorem pr_2801 : Nat.Prime 2801 := by norm_num

theorem pr_2903 : Nat.Prime 2903 := by norm_num

theorem pr_2999 : Nat.Prime 2999 := by norm_num

theorem pr_3137 : Nat.Prime 3137 := by norm_num

theorem pr_3181 : Nat.Prime 3181 := by norm_num

theorem pr_3221 : Nat.Prime 3221 := by norm_num

theorem pr_3271 : Nat.Prime 3271 := by norm_num

theorem pr_3299 : Nat.Prime 3299 := by norm_num

theorem pr_3301 : Nat.Prime 3301 := by norm_num

theorem pr_3331 : Nat.Prime 3331 := by norm_num

theorem pr_3463 : Nat.Prime 3463 := by norm_num

theorem pr_3511 : Nat.Prime 3511 := by norm_num

theorem pr_3527 : Nat.Prime 3527 := by norm_num

theorem pr_3547 : Nat.Prime 3547 := by norm_num

theorem pr_3559 : Nat.Prime 3559 := by norm_num

theorem pr_3671 : Nat.Prime 3671 := by norm_num

theorem pr_3739 : Nat.Prime 3739 := by norm_num

theorem pr_3853 : Nat.Prime 3853 := by norm_num

theorem pr_4003 : Nat.Prime 4003 := by norm_num

theorem pr_4021 : Nat.Prime 4021 := by norm_num

theorem pr_4093 : Nat.Prime 4093 := by norm_num

theorem pr_4289 : Nat.Prime 4289 := by norm_num

theorem pr_4339 : Nat.Prime 4339 := by norm_num

theorem pr_4357 : Nat.Prime 4357 := by norm_num

theorem pr_4451 : Nat.Prime 4451 := by norm_num

theorem pr_4549 : Nat.Prime 4549 := by norm_num

theorem pr_4703 : Nat.Prime 4703 := by norm_num

theorem pr_4783 : Nat.Prime 4783 := by norm_num

theorem pr_5261 : Nat.Prime 5261 := by norm_num

theorem pr_5303 : Nat.Prime 5303 := by norm_num

theorem pr_5351 : Nat.Prime 5351 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_5477 : Nat.Prime 5477 := by norm_num

theorem pr_5507 : Nat.Prime 5507 := by norm_num

theorem pr_5527 : Nat.Prime 5527 := by norm_num

theorem pr_5573 : Nat.Prime 5573 := by norm_num

theorem pr_5657 : Nat.Prime 5657 := by norm_num

theorem pr_5867 : Nat.Prime 5867 := by norm_num

theorem pr_6029 : Nat.Prime 6029 := by norm_num

theorem pr_6101 : Nat.Prime 6101 := by norm_num

theorem pr_6199 : Nat.Prime 6199 := by norm_num

theorem pr_6323 : Nat.Prime 6323 := by norm_num

theorem pr_6337 : Nat.Prime 6337 := by norm_num

theorem pr_6353 : Nat.Prime 6353 := by norm_num

theorem pr_6373 : Nat.Prime 6373 := by norm_num

theorem pr_6691 : Nat.Prime 6691 := by norm_num

theorem pr_6761 : Nat.Prime 6761 := by norm_num

theorem pr_6833 : Nat.Prime 6833 := by norm_num

theorem pr_6899 : Nat.Prime 6899 := by norm_num

theorem pr_7039 : Nat.Prime 7039 := by norm_num

theorem pr_7043 : Nat.Prime 7043 := by norm_num

theorem pr_7129 : Nat.Prime 7129 := by norm_num

theorem pr_7603 : Nat.Prime 7603 := by norm_num

theorem pr_7643 : Nat.Prime 7643 := by norm_num

theorem pr_7703 : Nat.Prime 7703 := by norm_num

theorem pr_7823 : Nat.Prime 7823 := by norm_num

theorem pr_7853 : Nat.Prime 7853 := by norm_num

theorem pr_8053 : Nat.Prime 8053 := by norm_num

theorem pr_8329 : Nat.Prime 8329 := by norm_num

theorem pr_8581 : Nat.Prime 8581 := by norm_num

theorem pr_8863 : Nat.Prime 8863 := by norm_num

theorem pr_8929 : Nat.Prime 8929 := by norm_num

theorem pr_9013 : Nat.Prime 9013 := by norm_num

theorem pr_9679 : Nat.Prime 9679 := by norm_num

theorem pr_9697 : Nat.Prime 9697 := by norm_num

theorem pr_9817 : Nat.Prime 9817 := by norm_num

theorem pr_9839 : Nat.Prime 9839 := by norm_num

theorem pr_9871 : Nat.Prime 9871 := by norm_num

theorem pr_9887 : Nat.Prime 9887 := by norm_num

theorem pr_10067 : Nat.Prime 10067 :=
  lucas_cert 10067 2 2 [2, 7, 719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10303 : Nat.Prime 10303 :=
  lucas_cert 10303 3 2 [2, 3, 17, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10607 : Nat.Prime 10607 :=
  lucas_cert 10607 5 2 [2, 5303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_5303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10729 : Nat.Prime 10729 :=
  lucas_cert 10729 7 2 [2, 2, 2, 3, 3, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10771 : Nat.Prime 10771 :=
  lucas_cert 10771 3 2 [2, 3, 5, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11059 : Nat.Prime 11059 :=
  lucas_cert 11059 10 2 [2, 3, 19, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11317 : Nat.Prime 11317 :=
  lucas_cert 11317 2 2 [2, 2, 3, 23, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11657 : Nat.Prime 11657 :=
  lucas_cert 11657 3 2 [2, 2, 2, 31, 47]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_31, pr_47])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11783 : Nat.Prime 11783 :=
  lucas_cert 11783 5 2 [2, 43, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_43, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12119 : Nat.Prime 12119 :=
  lucas_cert 12119 7 2 [2, 73, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12203 : Nat.Prime 12203 :=
  lucas_cert 12203 2 2 [2, 6101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_6101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12473 : Nat.Prime 12473 :=
  lucas_cert 12473 3 2 [2, 2, 2, 1559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12809 : Nat.Prime 12809 :=
  lucas_cert 12809 3 2 [2, 2, 2, 1601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13183 : Nat.Prime 13183 :=
  lucas_cert 13183 3 2 [2, 3, 13, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13217 : Nat.Prime 13217 :=
  lucas_cert 13217 3 2 [2, 2, 2, 2, 2, 7, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13591 : Nat.Prime 13591 :=
  lucas_cert 13591 3 2 [2, 3, 3, 5, 151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14087 : Nat.Prime 14087 :=
  lucas_cert 14087 5 2 [2, 7043]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7043])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14197 : Nat.Prime 14197 :=
  lucas_cert 14197 11 2 [2, 2, 3, 7, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14293 : Nat.Prime 14293 :=
  lucas_cert 14293 6 2 [2, 2, 3, 3, 397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14389 : Nat.Prime 14389 :=
  lucas_cert 14389 2 2 [2, 2, 3, 11, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14723 : Nat.Prime 14723 :=
  lucas_cert 14723 2 2 [2, 17, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14813 : Nat.Prime 14813 :=
  lucas_cert 14813 2 2 [2, 2, 7, 23, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_23, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15217 : Nat.Prime 15217 :=
  lucas_cert 15217 10 2 [2, 2, 2, 2, 3, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15287 : Nat.Prime 15287 :=
  lucas_cert 15287 5 2 [2, 7643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_7643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15823 : Nat.Prime 15823 :=
  lucas_cert 15823 3 2 [2, 3, 3, 3, 293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15877 : Nat.Prime 15877 :=
  lucas_cert 15877 5 2 [2, 2, 3, 3, 3, 3, 7, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15959 : Nat.Prime 15959 :=
  lucas_cert 15959 11 2 [2, 79, 101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_79, pr_101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16481 : Nat.Prime 16481 :=
  lucas_cert 16481 6 2 [2, 2, 2, 2, 2, 5, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16619 : Nat.Prime 16619 :=
  lucas_cert 16619 2 2 [2, 7, 1187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_1187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16763 : Nat.Prime 16763 :=
  lucas_cert 16763 2 2 [2, 17, 17, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_17, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17881 : Nat.Prime 17881 :=
  lucas_cert 17881 7 2 [2, 2, 2, 3, 5, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18149 : Nat.Prime 18149 :=
  lucas_cert 18149 2 2 [2, 2, 13, 349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18311 : Nat.Prime 18311 :=
  lucas_cert 18311 13 2 [2, 5, 1831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19087 : Nat.Prime 19087 :=
  lucas_cert 19087 19 2 [2, 3, 3181]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3181])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19889 : Nat.Prime 19889 :=
  lucas_cert 19889 3 2 [2, 2, 2, 2, 11, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19919 : Nat.Prime 19919 :=
  lucas_cert 19919 7 2 [2, 23, 433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20047 : Nat.Prime 20047 :=
  lucas_cert 20047 3 2 [2, 3, 13, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20249 : Nat.Prime 20249 :=
  lucas_cert 20249 3 2 [2, 2, 2, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20549 : Nat.Prime 20549 :=
  lucas_cert 20549 2 2 [2, 2, 11, 467]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_467])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20921 : Nat.Prime 20921 :=
  lucas_cert 20921 3 2 [2, 2, 2, 5, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21067 : Nat.Prime 21067 :=
  lucas_cert 21067 2 2 [2, 3, 3511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21407 : Nat.Prime 21407 :=
  lucas_cert 21407 5 2 [2, 7, 11, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21863 : Nat.Prime 21863 :=
  lucas_cert 21863 5 2 [2, 17, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23567 : Nat.Prime 23567 :=
  lucas_cert 23567 5 2 [2, 11783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_11783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24407 : Nat.Prime 24407 :=
  lucas_cert 24407 5 2 [2, 12203]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_12203])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25931 : Nat.Prime 25931 :=
  lucas_cert 25931 2 2 [2, 5, 2593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_2593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28517 : Nat.Prime 28517 :=
  lucas_cert 28517 2 2 [2, 2, 7129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30697 : Nat.Prime 30697 :=
  lucas_cert 30697 10 2 [2, 2, 2, 3, 1279]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1279])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30983 : Nat.Prime 30983 :=
  lucas_cert 30983 5 2 [2, 7, 2213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_2213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31019 : Nat.Prime 31019 :=
  lucas_cert 31019 2 2 [2, 13, 1193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_1193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31271 : Nat.Prime 31271 :=
  lucas_cert 31271 7 2 [2, 5, 53, 59]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_59])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32051 : Nat.Prime 32051 :=
  lucas_cert 32051 10 2 [2, 5, 5, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32213 : Nat.Prime 32213 :=
  lucas_cert 32213 2 2 [2, 2, 8053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32801 : Nat.Prime 32801 :=
  lucas_cert 32801 3 2 [2, 2, 2, 2, 2, 5, 5, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33317 : Nat.Prime 33317 :=
  lucas_cert 33317 2 2 [2, 2, 8329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_8329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35897 : Nat.Prime 35897 :=
  lucas_cert 35897 3 2 [2, 2, 2, 7, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36587 : Nat.Prime 36587 :=
  lucas_cert 36587 2 2 [2, 11, 1663]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_1663])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36697 : Nat.Prime 36697 :=
  lucas_cert 36697 5 2 [2, 2, 2, 3, 11, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_11, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37057 : Nat.Prime 37057 :=
  lucas_cert 37057 5 2 [2, 2, 2, 2, 2, 2, 3, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38039 : Nat.Prime 38039 :=
  lucas_cert 38039 7 2 [2, 7, 11, 13, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_11, pr_13, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38083 : Nat.Prime 38083 :=
  lucas_cert 38083 3 2 [2, 3, 11, 577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38273 : Nat.Prime 38273 :=
  lucas_cert 38273 3 2 [2, 2, 2, 2, 2, 2, 2, 13, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38653 : Nat.Prime 38653 :=
  lucas_cert 38653 2 2 [2, 2, 3, 3221]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3221])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39779 : Nat.Prime 39779 :=
  lucas_cert 39779 2 2 [2, 19889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_19889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_39839 : Nat.Prime 39839 :=
  lucas_cert 39839 7 2 [2, 19919]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_19919])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41413 : Nat.Prime 41413 :=
  lucas_cert 41413 6 2 [2, 2, 3, 7, 17, 29]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_17, pr_29])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_42901 : Nat.Prime 42901 :=
  lucas_cert 42901 6 2 [2, 2, 3, 5, 5, 11, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43597 : Nat.Prime 43597 :=
  lucas_cert 43597 2 2 [2, 2, 3, 3, 7, 173]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_173])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44053 : Nat.Prime 44053 :=
  lucas_cert 44053 2 2 [2, 2, 3, 3671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45841 : Nat.Prime 45841 :=
  lucas_cert 45841 7 2 [2, 2, 2, 2, 3, 5, 191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47389 : Nat.Prime 47389 :=
  lucas_cert 47389 2 2 [2, 2, 3, 11, 359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11, pr_359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48371 : Nat.Prime 48371 :=
  lucas_cert 48371 2 2 [2, 5, 7, 691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48673 : Nat.Prime 48673 :=
  lucas_cert 48673 15 2 [2, 2, 2, 2, 2, 3, 3, 13, 13]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_13, pr_13])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_49999 : Nat.Prime 49999 :=
  lucas_cert 49999 3 2 [2, 3, 13, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51647 : Nat.Prime 51647 :=
  lucas_cert 51647 7 2 [2, 7, 7, 17, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_17, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52301 : Nat.Prime 52301 :=
  lucas_cert 52301 2 2 [2, 2, 5, 5, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54293 : Nat.Prime 54293 :=
  lucas_cert 54293 2 2 [2, 2, 7, 7, 277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56437 : Nat.Prime 56437 :=
  lucas_cert 56437 2 2 [2, 2, 3, 4703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57737 : Nat.Prime 57737 :=
  lucas_cert 57737 3 2 [2, 2, 2, 7, 1031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_1031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60793 : Nat.Prime 60793 :=
  lucas_cert 60793 5 2 [2, 2, 2, 3, 17, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_60869 : Nat.Prime 60869 :=
  lucas_cert 60869 2 2 [2, 2, 15217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_15217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_61967 : Nat.Prime 61967 :=
  lucas_cert 61967 5 2 [2, 30983]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_30983])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_64231 : Nat.Prime 64231 :=
  lucas_cert 64231 12 2 [2, 3, 5, 2141]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_2141])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67219 : Nat.Prime 67219 :=
  lucas_cert 67219 11 3 [2, 3, 17, 659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68041 : Nat.Prime 68041 :=
  lucas_cert 68041 22 3 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_3, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68147 : Nat.Prime 68147 :=
  lucas_cert 68147 2 3 [2, 13, 2621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_2621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71287 : Nat.Prime 71287 :=
  lucas_cert 71287 3 3 [2, 3, 109, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71849 : Nat.Prime 71849 :=
  lucas_cert 71849 3 3 [2, 2, 2, 7, 1283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_1283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72313 : Nat.Prime 72313 :=
  lucas_cert 72313 5 3 [2, 2, 2, 3, 23, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_76913 : Nat.Prime 76913 :=
  lucas_cert 76913 3 3 [2, 2, 2, 2, 11, 19, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_19, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77587 : Nat.Prime 77587 :=
  lucas_cert 77587 2 3 [2, 3, 67, 193]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_67, pr_193])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79559 : Nat.Prime 79559 :=
  lucas_cert 79559 7 3 [2, 39779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_39779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_79823 : Nat.Prime 79823 :=
  lucas_cert 79823 5 3 [2, 107, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_107, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_85931 : Nat.Prime 85931 :=
  lucas_cert 85931 2 3 [2, 5, 13, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_13, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92179 : Nat.Prime 92179 :=
  lucas_cert 92179 3 3 [2, 3, 3, 3, 3, 569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_95267 : Nat.Prime 95267 :=
  lucas_cert 95267 2 3 [2, 19, 23, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_23, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99317 : Nat.Prime 99317 :=
  lucas_cert 99317 2 3 [2, 2, 7, 3547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_3547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106541 : Nat.Prime 106541 :=
  lucas_cert 106541 3 3 [2, 2, 5, 7, 761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_107843 : Nat.Prime 107843 :=
  lucas_cert 107843 2 3 [2, 7, 7703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109097 : Nat.Prime 109097 :=
  lucas_cert 109097 3 3 [2, 2, 2, 13, 1049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13, pr_1049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_109229 : Nat.Prime 109229 :=
  lucas_cert 109229 2 3 [2, 2, 7, 47, 83]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_47, pr_83])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_110951 : Nat.Prime 110951 :=
  lucas_cert 110951 11 3 [2, 5, 5, 7, 317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119831 : Nat.Prime 119831 :=
  lucas_cert 119831 19 3 [2, 5, 23, 521]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_521])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_123601 : Nat.Prime 123601 :=
  lucas_cert 123601 17 3 [2, 2, 2, 2, 3, 5, 5, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_128749 : Nat.Prime 128749 :=
  lucas_cert 128749 2 3 [2, 2, 3, 10729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_10729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_131543 : Nat.Prime 131543 :=
  lucas_cert 131543 5 3 [2, 89, 739]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_739])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132647 : Nat.Prime 132647 :=
  lucas_cert 132647 5 3 [2, 29, 2287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_2287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132709 : Nat.Prime 132709 :=
  lucas_cert 132709 2 3 [2, 2, 3, 11059]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11059])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_133417 : Nat.Prime 133417 :=
  lucas_cert 133417 5 3 [2, 2, 2, 3, 3, 17, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_17, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_139739 : Nat.Prime 139739 :=
  lucas_cert 139739 6 3 [2, 109, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_109, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_142433 : Nat.Prime 142433 :=
  lucas_cert 142433 3 3 [2, 2, 2, 2, 2, 4451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_4451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143699 : Nat.Prime 143699 :=
  lucas_cert 143699 2 3 [2, 71849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_71849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154613 : Nat.Prime 154613 :=
  lucas_cert 154613 2 3 [2, 2, 38653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_38653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_157259 : Nat.Prime 157259 :=
  lucas_cert 157259 2 3 [2, 61, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_159937 : Nat.Prime 159937 :=
  lucas_cert 159937 10 3 [2, 2, 2, 2, 2, 2, 3, 7, 7, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_161761 : Nat.Prime 161761 :=
  lucas_cert 161761 11 3 [2, 2, 2, 2, 2, 3, 5, 337]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_337])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_163337 : Nat.Prime 163337 :=
  lucas_cert 163337 3 3 [2, 2, 2, 17, 1201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_1201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_165653 : Nat.Prime 165653 :=
  lucas_cert 165653 2 3 [2, 2, 41413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_41413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_169667 : Nat.Prime 169667 :=
  lucas_cert 169667 2 3 [2, 7, 12119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_12119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171023 : Nat.Prime 171023 :=
  lucas_cert 171023 5 3 [2, 233, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_233, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_171863 : Nat.Prime 171863 :=
  lucas_cert 171863 5 3 [2, 85931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_85931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174389 : Nat.Prime 174389 :=
  lucas_cert 174389 2 3 [2, 2, 43597]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43597])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175897 : Nat.Prime 175897 :=
  lucas_cert 175897 10 3 [2, 2, 2, 3, 3, 7, 349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_189877 : Nat.Prime 189877 :=
  lucas_cert 189877 6 3 [2, 2, 3, 15823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_15823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_206233 : Nat.Prime 206233 :=
  lucas_cert 206233 7 3 [2, 2, 2, 3, 13, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_210671 : Nat.Prime 210671 :=
  lucas_cert 210671 17 3 [2, 5, 21067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_21067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_214967 : Nat.Prime 214967 :=
  lucas_cert 214967 5 3 [2, 19, 5657]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_5657])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_218459 : Nat.Prime 218459 :=
  lucas_cert 218459 2 3 [2, 109229]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_109229])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_221101 : Nat.Prime 221101 :=
  lucas_cert 221101 22 3 [2, 2, 3, 5, 5, 11, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_228559 : Nat.Prime 228559 :=
  lucas_cert 228559 3 3 [2, 3, 11, 3463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_3463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_232871 : Nat.Prime 232871 :=
  lucas_cert 232871 7 3 [2, 5, 11, 29, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_29, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_241979 : Nat.Prime 241979 :=
  lucas_cert 241979 2 3 [2, 11, 17, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_17, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_263729 : Nat.Prime 263729 :=
  lucas_cert 263729 3 3 [2, 2, 2, 2, 53, 311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_53, pr_311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_281023 : Nat.Prime 281023 :=
  lucas_cert 281023 3 3 [2, 3, 7, 6691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_6691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_284689 : Nat.Prime 284689 :=
  lucas_cert 284689 7 3 [2, 2, 2, 2, 3, 3, 3, 659]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_659])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_287281 : Nat.Prime 287281 :=
  lucas_cert 287281 13 3 [2, 2, 2, 2, 3, 3, 3, 5, 7, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_7, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_289253 : Nat.Prime 289253 :=
  lucas_cert 289253 2 3 [2, 2, 72313]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_72313])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_293717 : Nat.Prime 293717 :=
  lucas_cert 293717 2 3 [2, 2, 97, 757]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_97, pr_757])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_294461 : Nat.Prime 294461 :=
  lucas_cert 294461 2 3 [2, 2, 5, 14723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_14723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_305741 : Nat.Prime 305741 :=
  lucas_cert 305741 2 3 [2, 2, 5, 15287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_15287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_306083 : Nat.Prime 306083 :=
  lucas_cert 306083 2 3 [2, 7, 21863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_21863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_324529 : Nat.Prime 324529 :=
  lucas_cert 324529 11 3 [2, 2, 2, 2, 3, 6761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_6761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_353833 : Nat.Prime 353833 :=
  lucas_cert 353833 5 3 [2, 2, 2, 3, 23, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_23, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_364759 : Nat.Prime 364759 :=
  lucas_cert 364759 6 3 [2, 3, 60793]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_60793])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_375707 : Nat.Prime 375707 :=
  lucas_cert 375707 2 3 [2, 19, 9887]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_9887])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_397517 : Nat.Prime 397517 :=
  lucas_cert 397517 2 3 [2, 2, 7, 14197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_14197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_427723 : Nat.Prime 427723 :=
  lucas_cert 427723 2 3 [2, 3, 71287]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_71287])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_462571 : Nat.Prime 462571 :=
  lucas_cert 462571 2 3 [2, 3, 5, 17, 907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_486223 : Nat.Prime 486223 :=
  lucas_cert 486223 11 3 [2, 3, 11, 53, 139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_53, pr_139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_487601 : Nat.Prime 487601 :=
  lucas_cert 487601 3 3 [2, 2, 2, 2, 5, 5, 23, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_23, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_592307 : Nat.Prime 592307 :=
  lucas_cert 592307 2 3 [2, 11, 13, 19, 109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_13, pr_19, pr_109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_611483 : Nat.Prime 611483 :=
  lucas_cert 611483 2 3 [2, 305741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_305741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_628783 : Nat.Prime 628783 :=
  lucas_cert 628783 3 3 [2, 3, 7, 11, 1361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_1361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_680411 : Nat.Prime 680411 :=
  lucas_cert 680411 2 3 [2, 5, 68041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_68041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_698021 : Nat.Prime 698021 :=
  lucas_cert 698021 2 3 [2, 2, 5, 17, 2053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_17, pr_2053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_700201 : Nat.Prime 700201 :=
  lucas_cert 700201 7 3 [2, 2, 2, 3, 3, 5, 5, 389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_801571 : Nat.Prime 801571 :=
  lucas_cert 801571 3 3 [2, 3, 5, 7, 11, 347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_11, pr_347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_977747 : Nat.Prime 977747 :=
  lucas_cert 977747 2 3 [2, 7, 7, 11, 907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_11, pr_907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1063561 : Nat.Prime 1063561 :=
  lucas_cert 1063561 39 3 [2, 2, 2, 3, 5, 8863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_5, pr_8863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1078163 : Nat.Prime 1078163 :=
  lucas_cert 1078163 5 3 [2, 29, 29, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_29, pr_29, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1222967 : Nat.Prime 1222967 :=
  lucas_cert 1222967 5 3 [2, 611483]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_611483])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1283549 : Nat.Prime 1283549 :=
  lucas_cert 1283549 2 3 [2, 2, 7, 45841]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_45841])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1289803 : Nat.Prime 1289803 :=
  lucas_cert 1289803 2 3 [2, 3, 214967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_214967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1366601 : Nat.Prime 1366601 :=
  lucas_cert 1366601 3 3 [2, 2, 2, 5, 5, 6833]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_6833])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1427501 : Nat.Prime 1427501 :=
  lucas_cert 1427501 2 3 [2, 2, 5, 5, 5, 5, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5, pr_5, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1658119 : Nat.Prime 1658119 :=
  lucas_cert 1658119 6 3 [2, 3, 7, 11, 37, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_37, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1826917 : Nat.Prime 1826917 :=
  lucas_cert 1826917 2 3 [2, 2, 3, 7, 7, 13, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_7, pr_13, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1845913 : Nat.Prime 1845913 :=
  lucas_cert 1845913 5 3 [2, 2, 2, 3, 76913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_76913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1926931 : Nat.Prime 1926931 :=
  lucas_cert 1926931 3 3 [2, 3, 5, 64231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_64231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1963747 : Nat.Prime 1963747 :=
  lucas_cert 1963747 3 3 [2, 3, 3, 109097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_109097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2045317 : Nat.Prime 2045317 :=
  lucas_cert 2045317 2 3 [2, 2, 3, 7, 13, 1873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_13, pr_1873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2122531 : Nat.Prime 2122531 :=
  lucas_cert 2122531 3 3 [2, 3, 5, 139, 509]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_139, pr_509])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2365547 : Nat.Prime 2365547 :=
  lucas_cert 2365547 2 3 [2, 59, 20047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_20047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2375339 : Nat.Prime 2375339 :=
  lucas_cert 2375339 2 3 [2, 7, 169667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_169667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2475383 : Nat.Prime 2475383 :=
  lucas_cert 2475383 5 3 [2, 7, 7, 13, 29, 67]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_13, pr_29, pr_67])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2566339 : Nat.Prime 2566339 :=
  lucas_cert 2566339 3 3 [2, 3, 427723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_427723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2587693 : Nat.Prime 2587693 :=
  lucas_cert 2587693 2 3 [2, 2, 3, 223, 967]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_223, pr_967])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3189281 : Nat.Prime 3189281 :=
  lucas_cert 3189281 3 3 [2, 2, 2, 2, 2, 5, 31, 643]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_31, pr_643])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3493759 : Nat.Prime 3493759 :=
  lucas_cert 3493759 6 3 [2, 3, 19, 19, 1613]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_19, pr_1613])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3832931 : Nat.Prime 3832931 :=
  lucas_cert 3832931 6 3 [2, 5, 29, 13217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_13217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4547507 : Nat.Prime 4547507 :=
  lucas_cert 4547507 2 3 [2, 53, 42901]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_42901])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4570409 : Nat.Prime 4570409 :=
  lucas_cert 4570409 3 3 [2, 2, 2, 647, 883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_647, pr_883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4596497 : Nat.Prime 4596497 :=
  lucas_cert 4596497 3 3 [2, 2, 2, 2, 287281]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_287281])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4611137 : Nat.Prime 4611137 :=
  lucas_cert 4611137 3 3 [2, 2, 2, 2, 2, 2, 109, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_109, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5179289 : Nat.Prime 5179289 :=
  lucas_cert 5179289 6 3 [2, 2, 2, 17, 38083]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_17, pr_38083])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5362213 : Nat.Prime 5362213 :=
  lucas_cert 5362213 5 3 [2, 2, 3, 149, 2999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_149, pr_2999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5899457 : Nat.Prime 5899457 :=
  lucas_cert 5899457 3 3 [2, 2, 2, 2, 2, 2, 92179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_92179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6530059 : Nat.Prime 6530059 :=
  lucas_cert 6530059 3 3 [2, 3, 3, 3, 3, 173, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_173, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6622019 : Nat.Prime 6622019 :=
  lucas_cert 6622019 2 3 [2, 13, 47, 5419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_47, pr_5419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8181269 : Nat.Prime 8181269 :=
  lucas_cert 8181269 2 3 [2, 2, 2045317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2045317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9021769 : Nat.Prime 9021769 :=
  lucas_cert 9021769 17 3 [2, 2, 2, 3, 7, 83, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_83, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9468523 : Nat.Prime 9468523 :=
  lucas_cert 9468523 2 3 [2, 3, 3, 3, 7, 37, 677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_37, pr_677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11075263 : Nat.Prime 11075263 :=
  lucas_cert 11075263 6 3 [2, 3, 11, 17, 9871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_17, pr_9871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11697733 : Nat.Prime 11697733 :=
  lucas_cert 11697733 2 3 [2, 2, 3, 3, 293, 1109]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_293, pr_1109])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11738897 : Nat.Prime 11738897 :=
  lucas_cert 11738897 3 3 [2, 2, 2, 2, 13, 56437]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_13, pr_56437])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12005167 : Nat.Prime 12005167 :=
  lucas_cert 12005167 3 3 [2, 3, 61, 32801]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_61, pr_32801])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14558491 : Nat.Prime 14558491 :=
  lucas_cert 14558491 2 3 [2, 3, 3, 5, 161761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_161761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16446737 : Nat.Prime 16446737 :=
  lucas_cert 16446737 3 3 [2, 2, 2, 2, 967, 1063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_967, pr_1063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16481791 : Nat.Prime 16481791 :=
  lucas_cert 16481791 6 3 [2, 3, 3, 5, 13, 14087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_13, pr_14087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16538419 : Nat.Prime 16538419 :=
  lucas_cert 16538419 2 3 [2, 3, 3, 3, 3, 13, 7853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_13, pr_7853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19456889 : Nat.Prime 19456889 :=
  lucas_cert 19456889 3 4 [2, 2, 2, 11, 221101]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_11, pr_221101])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20510353 : Nat.Prime 20510353 :=
  lucas_cert 20510353 5 4 [2, 2, 2, 2, 3, 3, 142433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_142433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21720877 : Nat.Prime 21720877 :=
  lucas_cert 21720877 6 4 [2, 2, 3, 19, 95267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_19, pr_95267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22997587 : Nat.Prime 22997587 :=
  lucas_cert 22997587 2 4 [2, 3, 3832931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3832931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24826589 : Nat.Prime 24826589 :=
  lucas_cert 24826589 2 4 [2, 2, 419, 14813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_419, pr_14813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36124423 : Nat.Prime 36124423 :=
  lucas_cert 36124423 3 4 [2, 3, 17, 17, 83, 251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_17, pr_83, pr_251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38922581 : Nat.Prime 38922581 :=
  lucas_cert 38922581 2 4 [2, 2, 5, 47, 47, 881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_47, pr_47, pr_881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43397099 : Nat.Prime 43397099 :=
  lucas_cert 43397099 2 4 [2, 151, 143699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_151, pr_143699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52031587 : Nat.Prime 52031587 :=
  lucas_cert 52031587 2 4 [2, 3, 109, 79559]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_79559])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_55743577 : Nat.Prime 55743577 :=
  lucas_cert 55743577 5 4 [2, 2, 2, 3, 7, 7, 107, 443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_107, pr_443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58137089 : Nat.Prime 58137089 :=
  lucas_cert 58137089 3 4 [2, 2, 2, 2, 2, 2, 2, 2, 2, 271, 419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_271, pr_419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58415221 : Nat.Prime 58415221 :=
  lucas_cert 58415221 10 4 [2, 2, 3, 3, 5, 324529]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_324529])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63419869 : Nat.Prime 63419869 :=
  lucas_cert 63419869 2 4 [2, 2, 3, 3, 3, 29, 20249]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_29, pr_20249])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65027411 : Nat.Prime 65027411 :=
  lucas_cert 65027411 2 4 [2, 5, 7, 7, 132709]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_132709])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69461009 : Nat.Prime 69461009 :=
  lucas_cert 69461009 3 4 [2, 2, 2, 2, 571, 7603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_571, pr_7603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71607251 : Nat.Prime 71607251 :=
  lucas_cert 71607251 2 4 [2, 5, 5, 5, 11, 13, 2003]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_11, pr_13, pr_2003])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71966177 : Nat.Prime 71966177 :=
  lucas_cert 71966177 3 4 [2, 2, 2, 2, 2, 43, 52301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_43, pr_52301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77969093 : Nat.Prime 77969093 :=
  lucas_cert 77969093 2 4 [2, 2, 31, 628783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_628783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78557207 : Nat.Prime 78557207 :=
  lucas_cert 78557207 5 4 [2, 7, 13, 653, 661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_653, pr_661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86492803 : Nat.Prime 86492803 :=
  lucas_cert 86492803 3 4 [2, 3, 11, 397, 3301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_397, pr_3301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_94089823 : Nat.Prime 94089823 :=
  lucas_cert 94089823 3 4 [2, 3, 877, 17881]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_877, pr_17881])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98175229 : Nat.Prime 98175229 :=
  lucas_cert 98175229 2 4 [2, 2, 3, 8181269]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_8181269])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105065377 : Nat.Prime 105065377 :=
  lucas_cert 105065377 5 4 [2, 2, 2, 2, 2, 3, 13, 29, 2903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_29, pr_2903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105409921 : Nat.Prime 105409921 :=
  lucas_cert 105409921 13 4 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 23, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_7, pr_11, pr_23, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_112156721 : Nat.Prime 112156721 :=
  lucas_cert 112156721 3 4 [2, 2, 2, 2, 5, 13, 107843]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_13, pr_107843])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_116377747 : Nat.Prime 116377747 :=
  lucas_cert 116377747 2 4 [2, 3, 23, 353, 2389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_23, pr_353, pr_2389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_138922019 : Nat.Prime 138922019 :=
  lucas_cert 138922019 2 4 [2, 69461009]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_69461009])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_143493893 : Nat.Prime 143493893 :=
  lucas_cert 143493893 2 4 [2, 2, 757, 47389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_757, pr_47389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_146280301 : Nat.Prime 146280301 :=
  lucas_cert 146280301 13 4 [2, 2, 3, 5, 5, 487601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_487601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_167425807 : Nat.Prime 167425807 :=
  lucas_cert 167425807 3 4 [2, 3, 79, 421, 839]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_79, pr_421, pr_839])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_184591301 : Nat.Prime 184591301 :=
  lucas_cert 184591301 2 4 [2, 2, 5, 5, 1845913]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_1845913])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_213825977 : Nat.Prime 213825977 :=
  lucas_cert 213825977 5 4 [2, 2, 2, 7, 13, 293717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_13, pr_293717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224313443 : Nat.Prime 224313443 :=
  lucas_cert 224313443 2 4 [2, 112156721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_112156721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_233535487 : Nat.Prime 233535487 :=
  lucas_cert 233535487 3 4 [2, 3, 38922581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_38922581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_237373349 : Nat.Prime 237373349 :=
  lucas_cert 237373349 2 4 [2, 2, 557, 106541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_557, pr_106541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_276031123 : Nat.Prime 276031123 :=
  lucas_cert 276031123 3 4 [2, 3, 269, 171023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_269, pr_171023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_286987787 : Nat.Prime 286987787 :=
  lucas_cert 286987787 2 4 [2, 143493893]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_143493893])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_289837969 : Nat.Prime 289837969 :=
  lucas_cert 289837969 13 4 [2, 2, 2, 2, 3, 7, 653, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_653, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_335533481 : Nat.Prime 335533481 :=
  lucas_cert 335533481 3 4 [2, 2, 2, 5, 29, 289253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_29, pr_289253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_402159421 : Nat.Prime 402159421 :=
  lucas_cert 402159421 7 4 [2, 2, 3, 3, 5, 13, 171863]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_13, pr_171863])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_429350813 : Nat.Prime 429350813 :=
  lucas_cert 429350813 2 4 [2, 2, 11, 37, 263729]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_37, pr_263729])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_504229093 : Nat.Prime 504229093 :=
  lucas_cert 504229093 14 4 [2, 2, 3, 23, 1826917]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_1826917])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_564538939 : Nat.Prime 564538939 :=
  lucas_cert 564538939 3 4 [2, 3, 94089823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_94089823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_584297041 : Nat.Prime 584297041 :=
  lucas_cert 584297041 17 4 [2, 2, 2, 2, 3, 5, 61, 107, 373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_61, pr_107, pr_373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_608415943 : Nat.Prime 608415943 :=
  lucas_cert 608415943 5 4 [2, 3, 1021, 99317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1021, pr_99317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_710749783 : Nat.Prime 710749783 :=
  lucas_cert 710749783 3 4 [2, 3, 3, 3, 829, 15877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_829, pr_15877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_712566241 : Nat.Prime 712566241 :=
  lucas_cert 712566241 11 4 [2, 2, 2, 2, 2, 3, 5, 173, 8581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_173, pr_8581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_742999949 : Nat.Prime 742999949 :=
  lucas_cert 742999949 2 4 [2, 2, 71, 293, 8929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_71, pr_293, pr_8929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_812478311 : Nat.Prime 812478311 :=
  lucas_cert 812478311 7 4 [2, 5, 7, 7, 1658119]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_7, pr_1658119])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_931970227 : Nat.Prime 931970227 :=
  lucas_cert 931970227 2 4 [2, 3, 11, 17, 421, 1973]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_17, pr_421, pr_1973])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1022387129 : Nat.Prime 1022387129 :=
  lucas_cert 1022387129 3 4 [2, 2, 2, 7, 499, 36587]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_499, pr_36587])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1173835097 : Nat.Prime 1173835097 :=
  lucas_cert 1173835097 3 4 [2, 2, 2, 7, 53, 617, 641]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_53, pr_617, pr_641])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1330270433 : Nat.Prime 1330270433 :=
  lucas_cert 1330270433 3 4 [2, 2, 2, 2, 2, 61, 661, 1031]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_61, pr_661, pr_1031])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1383774127 : Nat.Prime 1383774127 :=
  lucas_cert 1383774127 5 4 [2, 3, 7, 17, 503, 3853]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_17, pr_503, pr_3853])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1561593041 : Nat.Prime 1561593041 :=
  lucas_cert 1561593041 3 4 [2, 2, 2, 2, 5, 7, 277, 10067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_7, pr_277, pr_10067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1714635721 : Nat.Prime 1714635721 :=
  lucas_cert 1714635721 11 4 [2, 2, 2, 3, 3, 5, 7, 680411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_680411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1792045831 : Nat.Prime 1792045831 :=
  lucas_cert 1792045831 6 4 [2, 3, 5, 31, 1926931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_31, pr_1926931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1869431677 : Nat.Prime 1869431677 :=
  lucas_cert 1869431677 2 4 [2, 2, 3, 7, 2267, 9817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_2267, pr_9817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1932415201 : Nat.Prime 1932415201 :=
  lucas_cert 1932415201 7 4 [2, 2, 2, 2, 2, 3, 3, 5, 5, 59, 4549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_59, pr_4549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2384461927 : Nat.Prime 2384461927 :=
  lucas_cert 2384461927 17 4 [2, 3, 3, 7, 11, 73, 23567]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_11, pr_73, pr_23567])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2391735667 : Nat.Prime 2391735667 :=
  lucas_cert 2391735667 2 4 [2, 3, 673, 592307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_673, pr_592307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2404160197 : Nat.Prime 2404160197 :=
  lucas_cert 2404160197 6 4 [2, 2, 3, 17, 67, 175897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_67, pr_175897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2528792641 : Nat.Prime 2528792641 :=
  lucas_cert 2528792641 17 4 [2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 79823]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_11, pr_79823])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2542792139 : Nat.Prime 2542792139 :=
  lucas_cert 2542792139 2 4 [2, 599, 2122531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_599, pr_2122531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3097333087 : Nat.Prime 3097333087 :=
  lucas_cert 3097333087 5 4 [2, 3, 43, 12005167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_43, pr_12005167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3227174029 : Nat.Prime 3227174029 :=
  lucas_cert 3227174029 10 4 [2, 2, 3, 3, 3, 13, 31, 53, 1399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_13, pr_31, pr_53, pr_1399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3413445719 : Nat.Prime 3413445719 :=
  lucas_cert 3413445719 13 4 [2, 10303, 165653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_10303, pr_165653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3613344743 : Nat.Prime 3613344743 :=
  lucas_cert 3613344743 5 4 [2, 7, 37, 83, 229, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_37, pr_83, pr_229, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3641553199 : Nat.Prime 3641553199 :=
  lucas_cert 3641553199 3 4 [2, 3, 3, 31, 673, 9697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_673, pr_9697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4236148271 : Nat.Prime 4236148271 :=
  lucas_cert 4236148271 11 4 [2, 5, 79, 5362213]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_79, pr_5362213])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4275397447 : Nat.Prime 4275397447 :=
  lucas_cert 4275397447 3 4 [2, 3, 712566241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_712566241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4475138677 : Nat.Prime 4475138677 :=
  lucas_cert 4475138677 2 5 [2, 2, 3, 157, 2375339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_157, pr_2375339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5042290931 : Nat.Prime 5042290931 :=
  lucas_cert 5042290931 2 5 [2, 5, 504229093]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_504229093])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6112568837 : Nat.Prime 6112568837 :=
  lucas_cert 6112568837 2 5 [2, 2, 11, 138922019]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_138922019])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6938331727 : Nat.Prime 6938331727 :=
  lucas_cert 6938331727 3 5 [2, 3, 19, 197, 227, 1361]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_197, pr_227, pr_1361])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7178030177 : Nat.Prime 7178030177 :=
  lucas_cert 7178030177 3 5 [2, 2, 2, 2, 2, 224313443]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_224313443])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7701587123 : Nat.Prime 7701587123 :=
  lucas_cert 7701587123 2 5 [2, 23, 167425807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_167425807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10012037753 : Nat.Prime 10012037753 :=
  lucas_cert 10012037753 3 5 [2, 2, 2, 113, 11075263]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_113, pr_11075263])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11014597717 : Nat.Prime 11014597717 :=
  lucas_cert 11014597717 5 5 [2, 2, 3, 643, 1427501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_643, pr_1427501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12550478467 : Nat.Prime 12550478467 :=
  lucas_cert 12550478467 3 5 [2, 3, 59, 653, 54293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_653, pr_54293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13487001083 : Nat.Prime 13487001083 :=
  lucas_cert 13487001083 2 5 [2, 89, 2657, 28517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_2657, pr_28517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18739116493 : Nat.Prime 18739116493 :=
  lucas_cert 18739116493 2 5 [2, 2, 3, 1561593041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1561593041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20125616023 : Nat.Prime 20125616023 :=
  lucas_cert 20125616023 3 5 [2, 3, 3, 3, 17, 1663, 13183]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_17, pr_1663, pr_13183])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22665466063 : Nat.Prime 22665466063 :=
  lucas_cert 22665466063 5 5 [2, 3, 3, 3, 89, 347, 13591]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_89, pr_347, pr_13591])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_24185176129 : Nat.Prime 24185176129 :=
  lucas_cert 24185176129 17 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 89, 157259]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_89, pr_157259])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40623915551 : Nat.Prime 40623915551 :=
  lucas_cert 40623915551 7 5 [2, 5, 5, 812478311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_812478311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50039791253 : Nat.Prime 50039791253 :=
  lucas_cert 50039791253 2 5 [2, 2, 11, 67, 2381, 7129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_67, pr_2381, pr_7129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73359942311 : Nat.Prime 73359942311 :=
  lucas_cert 73359942311 13 5 [2, 5, 43, 3527, 48371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_43, pr_3527, pr_48371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_99881892203 : Nat.Prime 99881892203 :=
  lucas_cert 99881892203 2 5 [2, 823, 1051, 57737]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_823, pr_1051, pr_57737])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_119870983957 : Nat.Prime 119870983957 :=
  lucas_cert 119870983957 5 5 [2, 2, 3, 77587, 128749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_77587, pr_128749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_126208160857 : Nat.Prime 126208160857 :=
  lucas_cert 126208160857 5 5 [2, 2, 2, 3, 3, 3, 584297041]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_584297041])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_145140902573 : Nat.Prime 145140902573 :=
  lucas_cert 145140902573 2 5 [2, 2, 227, 229, 698021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_227, pr_229, pr_698021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_150314547347 : Nat.Prime 150314547347 :=
  lucas_cert 150314547347 2 5 [2, 23, 31, 105409921]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_31, pr_105409921])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_175170960277 : Nat.Prime 175170960277 :=
  lucas_cert 175170960277 2 5 [2, 2, 3, 13, 47, 137, 174389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_47, pr_137, pr_174389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_259635746413 : Nat.Prime 259635746413 :=
  lucas_cert 259635746413 14 5 [2, 2, 3, 3, 3, 7, 127, 149, 18149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_127, pr_149, pr_18149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_331704448429 : Nat.Prime 331704448429 :=
  lucas_cert 331704448429 6 5 [2, 2, 3, 10771, 2566339]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_10771, pr_2566339])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_383026034971 : Nat.Prime 383026034971 :=
  lucas_cert 383026034971 3 5 [2, 3, 3, 5, 97, 149, 294461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_97, pr_149, pr_294461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_932184694939 : Nat.Prime 932184694939 :=
  lucas_cert 932184694939 7 5 [2, 3, 7, 647, 1097, 31271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_647, pr_1097, pr_31271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_964979314477 : Nat.Prime 964979314477 :=
  lucas_cert 964979314477 5 5 [2, 2, 3, 1123, 71607251]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_1123, pr_71607251])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1038542985653 : Nat.Prime 1038542985653 :=
  lucas_cert 1038542985653 2 5 [2, 2, 259635746413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_259635746413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1180980609983 : Nat.Prime 1180980609983 :=
  lucas_cert 1180980609983 5 6 [2, 17, 123601, 281023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_123601, pr_281023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1501193737591 : Nat.Prime 1501193737591 :=
  lucas_cert 1501193737591 3 6 [2, 3, 5, 50039791253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_50039791253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1550916046231 : Nat.Prime 1550916046231 :=
  lucas_cert 1550916046231 3 6 [2, 3, 5, 53, 67, 14558491]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_53, pr_67, pr_14558491])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1837069185383 : Nat.Prime 1837069185383 :=
  lucas_cert 1837069185383 5 6 [2, 257, 32213, 110951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_257, pr_32213, pr_110951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2209710226907 : Nat.Prime 2209710226907 :=
  lucas_cert 2209710226907 5 6 [2, 7, 13, 83, 146280301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_13, pr_83, pr_146280301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2217111847817 : Nat.Prime 2217111847817 :=
  lucas_cert 2217111847817 3 6 [2, 2, 2, 373, 742999949]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_373, pr_742999949])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3731095614661 : Nat.Prime 3731095614661 :=
  lucas_cert 3731095614661 2 6 [2, 2, 3, 5, 71, 14389, 60869]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_71, pr_14389, pr_60869])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4193052811291 : Nat.Prime 4193052811291 :=
  lucas_cert 4193052811291 7 6 [2, 3, 3, 3, 3, 5, 7, 17, 97, 277, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_5, pr_7, pr_17, pr_97, pr_277, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5277648749239 : Nat.Prime 5277648749239 :=
  lucas_cert 5277648749239 3 6 [2, 3, 3, 3, 3, 19, 1714635721]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_19, pr_1714635721])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7087334959477 : Nat.Prime 7087334959477 :=
  lucas_cert 7087334959477 2 6 [2, 2, 3, 3, 3, 281, 233535487]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_281, pr_233535487])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8534262304151 : Nat.Prime 8534262304151 :=
  lucas_cert 8534262304151 11 6 [2, 5, 5, 11, 37, 11317, 37057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_37, pr_11317, pr_37057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13304099277283 : Nat.Prime 13304099277283 :=
  lucas_cert 13304099277283 3 6 [2, 3, 11, 2801, 71966177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_2801, pr_71966177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13458436505471 : Nat.Prime 13458436505471 :=
  lucas_cert 13458436505471 11 6 [2, 5, 11, 29, 3271, 1289803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_29, pr_3271, pr_1289803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_14330525250739 : Nat.Prime 14330525250739 :=
  lucas_cert 14330525250739 3 6 [2, 3, 661, 3613344743]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_661, pr_3613344743])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15509160462311 : Nat.Prime 15509160462311 :=
  lucas_cert 15509160462311 29 6 [2, 5, 1550916046231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_1550916046231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16972351273747 : Nat.Prime 16972351273747 :=
  lucas_cert 16972351273747 3 6 [2, 3, 3, 11, 17, 5042290931]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_17, pr_5042290931])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19287163975903 : Nat.Prime 19287163975903 :=
  lucas_cert 19287163975903 3 6 [2, 3, 17, 43, 36697, 119831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_43, pr_36697, pr_119831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19917353818493 : Nat.Prime 19917353818493 :=
  lucas_cert 19917353818493 2 6 [2, 2, 13, 383026034971]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_383026034971])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23759335874621 : Nat.Prime 23759335874621 :=
  lucas_cert 23759335874621 2 6 [2, 2, 5, 61, 18311, 1063561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_61, pr_18311, pr_1063561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26392255304837 : Nat.Prime 26392255304837 :=
  lucas_cert 26392255304837 2 6 [2, 2, 37, 509, 1663, 210671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_509, pr_1663, pr_210671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26916873010943 : Nat.Prime 26916873010943 :=
  lucas_cert 26916873010943 5 6 [2, 13458436505471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_13458436505471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27600362713463 : Nat.Prime 27600362713463 :=
  lucas_cert 27600362713463 5 6 [2, 7, 7, 11, 68147, 375707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_11, pr_68147, pr_375707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28497872288569 : Nat.Prime 28497872288569 :=
  lucas_cert 28497872288569 7 6 [2, 2, 2, 3, 59, 20125616023]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_59, pr_20125616023])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32820354744187 : Nat.Prime 32820354744187 :=
  lucas_cert 32820354744187 3 6 [2, 3, 59, 67, 1383774127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_59, pr_67, pr_1383774127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33359751814889 : Nat.Prime 33359751814889 :=
  lucas_cert 33359751814889 3 6 [2, 2, 2, 5867, 710749783]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5867, pr_710749783])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38248676672639 : Nat.Prime 38248676672639 :=
  lucas_cert 38248676672639 19 6 [2, 17, 43, 43, 608415943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_43, pr_43, pr_608415943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41334361149391 : Nat.Prime 41334361149391 :=
  lucas_cert 41334361149391 3 6 [2, 3, 5, 23, 31, 1932415201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_23, pr_31, pr_1932415201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45145911384851 : Nat.Prime 45145911384851 :=
  lucas_cert 45145911384851 2 6 [2, 5, 5, 364759, 2475383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_364759, pr_2475383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78189760431043 : Nat.Prime 78189760431043 :=
  lucas_cert 78189760431043 2 6 [2, 3, 13, 479, 599, 3493759]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_479, pr_599, pr_3493759])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90291822769703 : Nat.Prime 90291822769703 :=
  lucas_cert 90291822769703 5 6 [2, 45145911384851]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_45145911384851])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_101383440273803 : Nat.Prime 101383440273803 :=
  lucas_cert 101383440273803 2 6 [2, 691, 73359942311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_691, pr_73359942311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115722983855419 : Nat.Prime 115722983855419 :=
  lucas_cert 115722983855419 3 6 [2, 3, 19287163975903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19287163975903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_129840345563297 : Nat.Prime 129840345563297 :=
  lucas_cert 129840345563297 3 6 [2, 2, 2, 2, 2, 61, 48673, 1366601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_61, pr_48673, pr_1366601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_144239925470353 : Nat.Prime 144239925470353 :=
  lucas_cert 144239925470353 5 6 [2, 2, 2, 2, 3, 17, 2417, 3559, 20549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_2417, pr_3559, pr_20549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_149948195335373 : Nat.Prime 149948195335373 :=
  lucas_cert 149948195335373 2 6 [2, 2, 7, 12473, 429350813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_12473, pr_429350813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_278842953458903 : Nat.Prime 278842953458903 :=
  lucas_cert 278842953458903 5 6 [2, 7, 19917353818493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_19917353818493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_367435080554803 : Nat.Prime 367435080554803 :=
  lucas_cert 367435080554803 2 7 [2, 3, 13, 73, 101, 139, 4596497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_73, pr_101, pr_139, pr_4596497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_557685906917807 : Nat.Prime 557685906917807 :=
  lucas_cert 557685906917807 5 7 [2, 278842953458903]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_278842953458903])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_632366708656693 : Nat.Prime 632366708656693 :=
  lucas_cert 632366708656693 2 7 [2, 2, 3, 23, 241979, 9468523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_23, pr_241979, pr_9468523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_797699437321679 : Nat.Prime 797699437321679 :=
  lucas_cert 797699437321679 7 7 [2, 3137, 6199, 20510353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3137, pr_6199, pr_20510353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_911408113433357 : Nat.Prime 911408113433357 :=
  lucas_cert 911408113433357 2 7 [2, 2, 7, 11, 17, 73, 2384461927]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_11, pr_17, pr_73, pr_2384461927])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1081756861144651 : Nat.Prime 1081756861144651 :=
  lucas_cert 1081756861144651 14 7 [2, 3, 3, 5, 5, 53, 643, 5507, 12809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_5, pr_53, pr_643, pr_5507, pr_12809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1242893357046377 : Nat.Prime 1242893357046377 :=
  lucas_cert 1242893357046377 3 7 [2, 2, 2, 7, 23, 964979314477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_23, pr_964979314477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2636274286708693 : Nat.Prime 2636274286708693 :=
  lucas_cert 2636274286708693 2 7 [2, 2, 3, 7, 30697, 1022387129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_30697, pr_1022387129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3370159489168519 : Nat.Prime 3370159489168519 :=
  lucas_cert 3370159489168519 11 7 [2, 3, 661, 2113, 402159421]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_661, pr_2113, pr_402159421])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4027031058508877 : Nat.Prime 4027031058508877 :=
  lucas_cert 4027031058508877 2 7 [2, 2, 11, 21407, 4275397447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_21407, pr_4275397447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5006538380035399 : Nat.Prime 5006538380035399 :=
  lucas_cert 5006538380035399 3 7 [2, 3, 31, 26916873010943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_31, pr_26916873010943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5970642601035311 : Nat.Prime 5970642601035311 :=
  lucas_cert 5970642601035311 33 7 [2, 5, 11, 7823, 6938331727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_11, pr_7823, pr_6938331727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6980246733502943 : Nat.Prime 6980246733502943 :=
  lucas_cert 6980246733502943 5 7 [2, 486223, 7178030177]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_486223, pr_7178030177])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7807602696849299 : Nat.Prime 7807602696849299 :=
  lucas_cert 7807602696849299 2 7 [2, 7, 557685906917807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_557685906917807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15628625069836013 : Nat.Prime 15628625069836013 :=
  lucas_cert 15628625069836013 2 7 [2, 2, 13, 13, 13, 521, 3413445719]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_13, pr_13, pr_521, pr_3413445719])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25598604116127671 : Nat.Prime 25598604116127671 :=
  lucas_cert 25598604116127671 13 7 [2, 5, 349, 4093, 1792045831]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_349, pr_4093, pr_1792045831])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30642321552938093 : Nat.Prime 30642321552938093 :=
  lucas_cert 30642321552938093 2 7 [2, 2, 59, 129840345563297]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_59, pr_129840345563297])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34619768156157781 : Nat.Prime 34619768156157781 :=
  lucas_cert 34619768156157781 6 7 [2, 2, 3, 5, 41, 751, 18739116493]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_41, pr_751, pr_18739116493])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35755561816802389 : Nat.Prime 35755561816802389 :=
  lucas_cert 35755561816802389 2 7 [2, 2, 3, 3, 11, 90291822769703]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_11, pr_90291822769703])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83600779424792923 : Nat.Prime 83600779424792923 :=
  lucas_cert 83600779424792923 2 8 [2, 3, 3, 21720877, 213825977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_21720877, pr_213825977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87029217733994363 : Nat.Prime 87029217733994363 :=
  lucas_cert 87029217733994363 2 8 [2, 491, 20921, 4236148271]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_491, pr_20921, pr_4236148271])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_132143534322418687 : Nat.Prime 132143534322418687 :=
  lucas_cert 132143534322418687 5 8 [2, 3, 577, 15959, 2391735667]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_577, pr_15959, pr_2391735667])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_196396336949044861 : Nat.Prime 196396336949044861 :=
  lucas_cert 196396336949044861 6 8 [2, 2, 3, 3, 3, 5, 4003, 228559, 397517]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_5, pr_4003, pr_228559, pr_397517])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_291739990139668199 : Nat.Prime 291739990139668199 :=
  lucas_cert 291739990139668199 17 8 [2, 5527, 26392255304837]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_5527, pr_26392255304837])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_334403117699171693 : Nat.Prime 334403117699171693 :=
  lucas_cert 334403117699171693 2 8 [2, 2, 83600779424792923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_83600779424792923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_686528813578581821 : Nat.Prime 686528813578581821 :=
  lucas_cert 686528813578581821 2 8 [2, 2, 5, 7, 11, 1907, 4021, 58137089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_11, pr_1907, pr_4021, pr_58137089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1097766410694207013 : Nat.Prime 1097766410694207013 :=
  lucas_cert 1097766410694207013 2 8 [2, 2, 3, 3, 3, 11, 503, 1837069185383]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_11, pr_503, pr_1837069185383])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1628140439590524109 : Nat.Prime 1628140439590524109 :=
  lucas_cert 1628140439590524109 2 8 [2, 2, 3, 3, 3, 23, 23, 28497872288569]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_23, pr_23, pr_28497872288569])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2048909908024561537 : Nat.Prime 2048909908024561537 :=
  lucas_cert 2048909908024561537 5 8 [2, 2, 2, 2, 2, 2, 2, 3, 3, 337, 5277648749239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_337, pr_5277648749239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2617803626665741781 : Nat.Prime 2617803626665741781 :=
  lucas_cert 2617803626665741781 2 8 [2, 2, 5, 7, 787, 23759335874621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_787, pr_23759335874621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4531096565577704069 : Nat.Prime 4531096565577704069 :=
  lucas_cert 4531096565577704069 2 8 [2, 2, 359, 977747, 3227174029]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_359, pr_977747, pr_3227174029])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6993193167543871763 : Nat.Prime 6993193167543871763 :=
  lucas_cert 6993193167543871763 2 8 [2, 101, 34619768156157781]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_101, pr_34619768156157781])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10081423045618029229 : Nat.Prime 10081423045618029229 :=
  lucas_cert 10081423045618029229 6 8 [2, 2, 3, 9839, 462571, 184591301]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_9839, pr_462571, pr_184591301])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11527429277532648241 : Nat.Prime 11527429277532648241 :=
  lucas_cert 11527429277532648241 7 8 [2, 2, 2, 2, 3, 3, 5, 37, 659, 39839, 16481791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_37, pr_659, pr_39839, pr_16481791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11817157031683323791 : Nat.Prime 11817157031683323791 :=
  lucas_cert 11817157031683323791 7 8 [2, 5, 29, 29, 37, 61, 71, 1693, 5179289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_29, pr_29, pr_37, pr_61, pr_71, pr_1693, pr_5179289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13626788763570962713 : Nat.Prime 13626788763570962713 :=
  lucas_cert 13626788763570962713 5 8 [2, 2, 2, 3, 17, 116377747, 286987787]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_116377747, pr_286987787])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_27509005533243573629 : Nat.Prime 27509005533243573629 :=
  lucas_cert 27509005533243573629 2 9 [2, 2, 6622019, 1038542985653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6622019, pr_1038542985653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33575018585669887819 : Nat.Prime 33575018585669887819 :=
  lucas_cert 33575018585669887819 11 9 [2, 3, 41, 67, 2237, 3299, 276031123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_41, pr_67, pr_2237, pr_3299, pr_276031123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40681748675352623737 : Nat.Prime 40681748675352623737 :=
  lucas_cert 40681748675352623737 5 9 [2, 2, 2, 3, 51647, 32820354744187]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_51647, pr_32820354744187])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41959159005263230579 : Nat.Prime 41959159005263230579 :=
  lucas_cert 41959159005263230579 2 9 [2, 3, 6993193167543871763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_6993193167543871763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_48141085313247834683 : Nat.Prime 48141085313247834683 :=
  lucas_cert 48141085313247834683 2 9 [2, 2404160197, 10012037753]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2404160197, pr_10012037753])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_51213937401964067981 : Nat.Prime 51213937401964067981 :=
  lucas_cert 51213937401964067981 2 9 [2, 2, 5, 31, 9679, 8534262304151]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_31, pr_9679, pr_8534262304151])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_74424037391038514089 : Nat.Prime 74424037391038514089 :=
  lucas_cert 74424037391038514089 19 9 [2, 2, 2, 3, 3, 3, 3, 7, 7, 13, 43, 4193052811291]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_7, pr_13, pr_43, pr_4193052811291])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_78130810440315274711 : Nat.Prime 78130810440315274711 :=
  lucas_cert 78130810440315274711 6 9 [2, 3, 5, 19087, 44053, 3097333087]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_19087, pr_44053, pr_3097333087])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_134300074342679551277 : Nat.Prime 134300074342679551277 :=
  lucas_cert 134300074342679551277 2 9 [2, 2, 33575018585669887819]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_33575018585669887819])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_148474984258432231693 : Nat.Prime 148474984258432231693 :=
  lucas_cert 148474984258432231693 2 9 [2, 2, 3, 37, 334403117699171693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_37, pr_334403117699171693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185852981957562409687 : Nat.Prime 185852981957562409687 :=
  lucas_cert 185852981957562409687 7 9 [2, 3, 7, 132647, 33359751814889]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_132647, pr_33359751814889])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_303497050400809667377 : Nat.Prime 303497050400809667377 :=
  lucas_cert 303497050400809667377 7 9 [2, 2, 2, 2, 3, 13, 19, 25598604116127671]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_13, pr_19, pr_25598604116127671])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_308777752755142143677 : Nat.Prime 308777752755142143677 :=
  lucas_cert 308777752755142143677 2 9 [2, 2, 7, 1847, 5970642601035311]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_1847, pr_5970642601035311])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_446864752516474592957 : Nat.Prime 446864752516474592957 :=
  lucas_cert 446864752516474592957 2 9 [2, 2, 931970227, 119870983957]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_931970227, pr_119870983957])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_585247035817421503153 : Nat.Prime 585247035817421503153 :=
  lucas_cert 585247035817421503153 5 9 [2, 2, 2, 2, 3, 11, 31, 35755561816802389]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_31, pr_35755561816802389])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1695495800816166407441 : Nat.Prime 1695495800816166407441 :=
  lucas_cert 1695495800816166407441 7 9 [2, 2, 2, 2, 5, 181, 6899, 16972351273747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_181, pr_6899, pr_16972351273747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5202935716652640591797 : Nat.Prime 5202935716652640591797 :=
  lucas_cert 5202935716652640591797 2 10 [2, 2, 31, 41959159005263230579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_31, pr_41959159005263230579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16008527538753578495897 : Nat.Prime 16008527538753578495897 :=
  lucas_cert 16008527538753578495897 3 10 [2, 2, 2, 37, 37, 653, 1013, 2209710226907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_37, pr_37, pr_653, pr_1013, pr_2209710226907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_33570980126524125140719 : Nat.Prime 33570980126524125140719 :=
  lucas_cert 33570980126524125140719 6 10 [2, 3, 801571, 6980246733502943]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_801571, pr_6980246733502943])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_35277821374069036569769 : Nat.Prime 35277821374069036569769 :=
  lucas_cert 35277821374069036569769 11 10 [2, 2, 2, 3, 13, 103, 1097766410694207013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_13, pr_103, pr_1097766410694207013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68860106529562724411549 : Nat.Prime 68860106529562724411549 :=
  lucas_cert 68860106529562724411549 2 10 [2, 2, 6530059, 2636274286708693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_6530059, pr_2636274286708693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154982285791452202173659 : Nat.Prime 154982285791452202173659 :=
  lucas_cert 154982285791452202173659 2 10 [2, 577, 134300074342679551277]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_577, pr_134300074342679551277])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_224941107096268095017669 : Nat.Prime 224941107096268095017669 :=
  lucas_cert 224941107096268095017669 2 10 [2, 2, 5351, 16619, 632366708656693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5351, pr_16619, pr_632366708656693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_303303806129303896428103 : Nat.Prime 303303806129303896428103 :=
  lucas_cert 303303806129303896428103 3 10 [2, 3, 647, 78130810440315274711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_647, pr_78130810440315274711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_314988473368861698951373 : Nat.Prime 314988473368861698951373 :=
  lucas_cert 314988473368861698951373 2 10 [2, 2, 3, 17, 281, 6029, 911408113433357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_281, pr_6029, pr_911408113433357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_393286008069307250118817 : Nat.Prime 393286008069307250118817 :=
  lucas_cert 393286008069307250118817 5 10 [2, 2, 2, 2, 2, 3, 7, 585247035817421503153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_585247035817421503153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_426899891703527142886541 : Nat.Prime 426899891703527142886541 :=
  lucas_cert 426899891703527142886541 2 10 [2, 2, 5, 19, 23, 911, 2365547, 22665466063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_19, pr_23, pr_911, pr_2365547, pr_22665466063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_451326691214162360012777 : Nat.Prime 451326691214162360012777 :=
  lucas_cert 451326691214162360012777 3 10 [2, 2, 2, 1117, 1201, 16538419, 2542792139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_1117, pr_1201, pr_16538419, pr_2542792139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1009157848082361225065617 : Nat.Prime 1009157848082361225065617 :=
  lucas_cert 1009157848082361225065617 5 10 [2, 2, 2, 2, 3, 661, 6353, 5006538380035399]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_661, pr_6353, pr_5006538380035399])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1710275467326701057840363 : Nat.Prime 1710275467326701057840363 :=
  lucas_cert 1710275467326701057840363 2 11 [2, 17, 17, 463, 154613, 41334361149391]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_17, pr_17, pr_463, pr_154613, pr_41334361149391])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3303238100018538990286883 : Nat.Prime 3303238100018538990286883 :=
  lucas_cert 3303238100018538990286883 2 11 [2, 11014597717, 149948195335373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_11014597717, pr_149948195335373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8341856770240181960166359 : Nat.Prime 8341856770240181960166359 :=
  lucas_cert 8341856770240181960166359 17 11 [2, 306083, 13626788763570962713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_306083, pr_13626788763570962713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15731440322772290004752681 : Nat.Prime 15731440322772290004752681 :=
  lucas_cert 15731440322772290004752681 3 11 [2, 2, 2, 5, 393286008069307250118817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_393286008069307250118817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36640709883877569115302731 : Nat.Prime 36640709883877569115302731 :=
  lucas_cert 36640709883877569115302731 6 11 [2, 5, 457, 661, 131543, 163337, 564538939]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_457, pr_661, pr_131543, pr_163337, pr_564538939])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_185453320581850752144685397 : Nat.Prime 185453320581850752144685397 :=
  lucas_cert 185453320581850752144685397 2 11 [2, 2, 37, 4783, 16763, 15628625069836013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_37, pr_4783, pr_16763, pr_15628625069836013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_369938222278983538200855449 : Nat.Prime 369938222278983538200855449 :=
  lucas_cert 369938222278983538200855449 3 12 [2, 2, 2, 19, 29, 331, 1291, 196396336949044861]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_29, pr_331, pr_1291, pr_196396336949044861])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_744039464729511647825450717 : Nat.Prime 744039464729511647825450717 :=
  lucas_cert 744039464729511647825450717 2 12 [2, 2, 1151, 1222967, 132143534322418687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_1151, pr_1222967, pr_132143534322418687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2401258891949526685926151441 : Nat.Prime 2401258891949526685926151441 :=
  lucas_cert 2401258891949526685926151441 7 12 [2, 2, 2, 2, 3, 3, 5, 641, 5202935716652640591797]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_641, pr_5202935716652640591797])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3044938125828889184039273431 : Nat.Prime 3044938125828889184039273431 :=
  lucas_cert 3044938125828889184039273431 3 12 [2, 3, 3, 3, 5, 653, 11657, 11738897, 126208160857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_653, pr_11657, pr_11738897, pr_126208160857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3786707123184812723340717607 : Nat.Prime 3786707123184812723340717607 :=
  lucas_cert 3786707123184812723340717607 5 12 [2, 3, 17, 17, 283, 653, 11817157031683323791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_17, pr_283, pr_653, pr_11817157031683323791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7902566016641759084081453951 : Nat.Prime 7902566016641759084081453951 :=
  lucas_cert 7902566016641759084081453951 11 12 [2, 5, 5, 11, 31019, 232871, 22997587, 86492803]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_11, pr_31019, pr_232871, pr_22997587, pr_86492803])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_9515261778376973290486462471 : Nat.Prime 9515261778376973290486462471 :=
  lucas_cert 9515261778376973290486462471 6 12 [2, 3, 5, 40623915551, 7807602696849299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_40623915551, pr_7807602696849299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_345673616399011060598921389069 : Nat.Prime 345673616399011060598921389069 :=
  lucas_cert 345673616399011060598921389069 2 13 [2, 2, 3, 25931, 7701587123, 144239925470353]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_25931, pr_7701587123, pr_144239925470353])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_351280849773269392246474226317 : Nat.Prime 351280849773269392246474226317 :=
  lucas_cert 351280849773269392246474226317 2 13 [2, 2, 3, 3, 7, 179, 4339, 65027411, 27600362713463]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_7, pr_179, pr_4339, pr_65027411, pr_27600362713463])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_542418427862943809973950148749 : Nat.Prime 542418427862943809973950148749 :=
  lucas_cert 542418427862943809973950148749 2 13 [2, 2, 13, 47, 71, 439, 24407, 291739990139668199]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_13, pr_47, pr_71, pr_439, pr_24407, pr_291739990139668199])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_739629398215461986863452049897 : Nat.Prime 739629398215461986863452049897 :=
  lucas_cert 739629398215461986863452049897 5 13 [2, 2, 2, 3, 3, 653, 15731440322772290004752681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_653, pr_15731440322772290004752681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_760019462502976282864376868449 : Nat.Prime 760019462502976282864376868449 :=
  lucas_cert 760019462502976282864376868449 3 13 [2, 2, 2, 2, 2, 7, 7, 7039, 68860106529562724411549]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_7, pr_7039, pr_68860106529562724411549])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10101001844685922882306794093137 : Nat.Prime 10101001844685922882306794093137 :=
  lucas_cert 10101001844685922882306794093137 3 13 [2, 2, 2, 2, 11, 17, 331, 4289, 335533481, 7087334959477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_17, pr_331, pr_4289, pr_335533481, pr_7087334959477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11502383762931955619183430785983 : Nat.Prime 11502383762931955619183430785983 :=
  lucas_cert 11502383762931955619183430785983 3 13 [2, 3, 3, 13, 23, 647, 3303238100018538990286883]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_23, pr_647, pr_3303238100018538990286883])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63526848614710180852297826820941 : Nat.Prime 63526848614710180852297826820941 :=
  lucas_cert 63526848614710180852297826820941 3 14 [2, 2, 5, 3331, 189877, 43397099, 115722983855419]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_3331, pr_189877, pr_43397099, pr_115722983855419])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_318171323345369232887286332105299 : Nat.Prime 318171323345369232887286332105299 :=
  lucas_cert 318171323345369232887286332105299 10 14 [2, 3, 5573, 9515261778376973290486462471]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5573, pr_9515261778376973290486462471])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_376444784058421516088415911426477 : Nat.Prime 376444784058421516088415911426477 :=
  lucas_cert 376444784058421516088415911426477 2 14 [2, 2, 7, 24826589, 145140902573, 3731095614661]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_24826589, pr_145140902573, pr_3731095614661])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_626564962613678012662146877852049 : Nat.Prime 626564962613678012662146877852049 :=
  lucas_cert 626564962613678012662146877852049 3 14 [2, 2, 2, 2, 7, 347, 659, 52031587, 105065377, 4475138677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_7, pr_347, pr_659, pr_52031587, pr_105065377, pr_4475138677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1291522231300871047488490377568351 : Nat.Prime 1291522231300871047488490377568351 :=
  lucas_cert 1291522231300871047488490377568351 3 14 [2, 3, 3, 3, 5, 5, 29, 19456889, 1695495800816166407441]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_5, pr_29, pr_19456889, pr_1695495800816166407441])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2916546148302987502517034393472307 : Nat.Prime 2916546148302987502517034393472307 :=
  lucas_cert 2916546148302987502517034393472307 2 14 [2, 10607, 16481, 8341856770240181960166359]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_10607, pr_16481, pr_8341856770240181960166359])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6403944696769047834787063019416133 : Nat.Prime 6403944696769047834787063019416133 :=
  lucas_cert 6403944696769047834787063019416133 2 15 [2, 2, 409, 5261, 744039464729511647825450717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_409, pr_5261, pr_744039464729511647825450717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36999274377418301479471549107607363 : Nat.Prime 36999274377418301479471549107607363 :=
  lucas_cert 36999274377418301479471549107607363 2 15 [2, 3, 269, 61967, 369938222278983538200855449]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_269, pr_61967, pr_369938222278983538200855449])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_118420287267066844820208926433723871 : Nat.Prime 118420287267066844820208926433723871 :=
  lucas_cert 118420287267066844820208926433723871 11 15 [2, 3, 5, 17, 661, 351280849773269392246474226317]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_661, pr_351280849773269392246474226317])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40183584489481256179477964916639631697 : Nat.Prime 40183584489481256179477964916639631697 :=
  lucas_cert 40183584489481256179477964916639631697 3 16 [2, 2, 2, 2, 191, 38039, 345673616399011060598921389069]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_191, pr_38039, pr_345673616399011060598921389069])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_723304520810662611230603368499513370547 : Nat.Prime 723304520810662611230603368499513370547 :=
  lucas_cert 723304520810662611230603368499513370547 3 17 [2, 3, 3, 40183584489481256179477964916639631697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_40183584489481256179477964916639631697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30780239930783772384668080424772881477687 : Nat.Prime 30780239930783772384668080424772881477687 :=
  lucas_cert 30780239930783772384668080424772881477687 5 17 [2, 11, 4531096565577704069, 308777752755142143677]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_4531096565577704069, pr_308777752755142143677])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_534303314987096502137268747865778259455701 : Nat.Prime 534303314987096502137268747865778259455701 :=
  lucas_cert 534303314987096502137268747865778259455701 6 18 [2, 2, 3, 5, 5, 269, 15509160462311, 426899891703527142886541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_269, pr_15509160462311, pr_426899891703527142886541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6018423257538053150021329431767245626561559 : Nat.Prime 6018423257538053150021329431767245626561559 :=
  lucas_cert 6018423257538053150021329431767245626561559 13 18 [2, 3, 17, 29, 103, 373, 1501193737591, 35277821374069036569769]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_29, pr_103, pr_373, pr_1501193737591, pr_35277821374069036569769])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_913469430998186044617897818214128205342802873 : Nat.Prime 913469430998186044617897818214128205342802873 :=
  lucas_cert 913469430998186044617897818214128205342802873 5 19 [2, 2, 2, 3, 463, 133417, 77969093, 7902566016641759084081453951]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_463, pr_133417, pr_77969093, pr_7902566016641759084081453951])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1791684048106510330511205709811805462965584693 : Nat.Prime 1791684048106510330511205709811805462965584693 :=
  lucas_cert 1791684048106510330511205709811805462965584693 6 19 [2, 2, 3, 7, 11, 37, 30642321552938093, 1710275467326701057840363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_11, pr_37, pr_30642321552938093, pr_1710275467326701057840363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4549847470444977703551597570152084984894481617 : Nat.Prime 4549847470444977703551597570152084984894481617 :=
  lucas_cert 4549847470444977703551597570152084984894481617 3 19 [2, 2, 2, 2, 617, 2048909908024561537, 224941107096268095017669]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_617, pr_2048909908024561537, pr_224941107096268095017669])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1226072480123956525775633973117938497189312032563 : Nat.Prime 1226072480123956525775633973117938497189312032563 :=
  lucas_cert 1226072480123956525775633973117938497189312032563 5 20 [2, 11, 29, 977, 1869431677, 38248676672639, 27509005533243573629]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_29, pr_977, pr_1869431677, pr_38248676672639, pr_27509005533243573629])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2866403906380335953237506469195813540483523418711 : Nat.Prime 2866403906380335953237506469195813540483523418711 :=
  lucas_cert 2866403906380335953237506469195813540483523418711 3 21 [2, 3, 3, 5, 7, 4549847470444977703551597570152084984894481617]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_4549847470444977703551597570152084984894481617])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8639935454794773125522076726425284776822885649969 : Nat.Prime 8639935454794773125522076726425284776822885649969 :=
  lucas_cert 8639935454794773125522076726425284776822885649969 21 21 [2, 2, 2, 2, 3, 17, 659, 6337, 1283549, 13304099277283, 148474984258432231693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_659, pr_6337, pr_1283549, pr_13304099277283, pr_148474984258432231693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1886864123917255173433910714184622734600081623543507 : Nat.Prime 1886864123917255173433910714184622734600081623543507 :=
  lucas_cert 1886864123917255173433910714184622734600081623543507 2 22 [2, 89, 103, 449, 11697733, 36124423, 542418427862943809973950148749]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_89, pr_103, pr_449, pr_11697733, pr_36124423, pr_542418427862943809973950148749])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_47125791175530065246394954316793530931317846974648817 : Nat.Prime 47125791175530065246394954316793530931317846974648817 :=
  lucas_cert 47125791175530065246394954316793530931317846974648817 5 22 [2, 2, 2, 2, 3, 661, 829, 1791684048106510330511205709811805462965584693]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_661, pr_829, pr_1791684048106510330511205709811805462965584693])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_73819843823154749726309925820314356063695778208135055585507 : Nat.Prime 73819843823154749726309925820314356063695778208135055585507 :=
  lucas_cert 73819843823154749726309925820314356063695778208135055585507 19 25 [2, 3, 3, 3, 641, 33570980126524125140719, 63526848614710180852297826820941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_641, pr_33570980126524125140719, pr_63526848614710180852297826820941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5069828983741771747970124996038496133838103191690974678133388347 : Nat.Prime 5069828983741771747970124996038496133838103191690974678133388347 :=
  lucas_cert 5069828983741771747970124996038496133838103191690974678133388347 2 27 [2, 109, 173, 185852981957562409687, 723304520810662611230603368499513370547]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_109, pr_173, pr_185852981957562409687, pr_723304520810662611230603368499513370547])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_745276300734440606226386924312213175677903182797334854064486587296999 : Nat.Prime 745276300734440606226386924312213175677903182797334854064486587296999 :=
  lucas_cert 745276300734440606226386924312213175677903182797334854064486587296999 11 29 [2, 109, 617, 641, 4357, 24185176129, 2217111847817, 36999274377418301479471549107607363]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_109, pr_617, pr_641, pr_4357, pr_24185176129, pr_2217111847817, pr_36999274377418301479471549107607363])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22532429052605670225026391054393428833168207234802434915090881303620353 : Nat.Prime 22532429052605670225026391054393428833168207234802434915090881303620353 :=
  lucas_cert 22532429052605670225026391054393428833168207234802434915090881303620353 5 30 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 643, 5069828983741771747970124996038496133838103191690974678133388347]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_643, pr_5069828983741771747970124996038496133838103191690974678133388347])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1025036797911626106395517257052900895571510278920191436836561586088140307 : Nat.Prime 1025036797911626106395517257052900895571510278920191436836561586088140307 :=
  lucas_cert 1025036797911626106395517257052900895571510278920191436836561586088140307 3 30 [2, 3, 653, 797699437321679, 51213937401964067981, 6403944696769047834787063019416133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_653, pr_797699437321679, pr_51213937401964067981, pr_6403944696769047834787063019416133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_172803353799572189249788598530203678893171252012604993715049463781995845099 : Nat.Prime 172803353799572189249788598530203678893171252012604993715049463781995845099 :=
  lucas_cert 172803353799572189249788598530203678893171252012604993715049463781995845099 6 31 [2, 647, 38273, 1963747, 63419869, 74424037391038514089, 376444784058421516088415911426477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_647, pr_38273, pr_1963747, pr_63419869, pr_74424037391038514089, pr_376444784058421516088415911426477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2420161564200739329410254310444778820196576654139080232429544162649795567983079 : Nat.Prime 2420161564200739329410254310444778820196576654139080232429544162649795567983079 :=
  lucas_cert 2420161564200739329410254310444778820196576654139080232429544162649795567983079 7 33 [2, 641, 9013, 78189760431043, 87029217733994363, 30780239930783772384668080424772881477687]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_641, pr_9013, pr_78189760431043, pr_87029217733994363, pr_30780239930783772384668080424772881477687])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1001789376918765734870011421520776990659071341351344074026389475051521292968710481 : Nat.Prime 1001789376918765734870011421520776990659071341351344074026389475051521292968710481 :=
  lucas_cert 1001789376918765734870011421520776990659071341351344074026389475051521292968710481 29 34 [2, 2, 2, 2, 3, 3, 5, 11, 83, 487, 653, 6323, 33317, 175170960277, 331704448429, 1242893357046377, 314988473368861698951373]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_11, pr_83, pr_487, pr_653, pr_6323, pr_33317, pr_175170960277, pr_331704448429, pr_1242893357046377, pr_314988473368861698951373])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72888398047454436295895596202575728487869947934459326499076024757371571461476663821 : Nat.Prime 72888398047454436295895596202575728487869947934459326499076024757371571461476663821 :=
  lucas_cert 72888398047454436295895596202575728487869947934459326499076024757371571461476663821 2 35 [2, 2, 5, 2528792641, 1628140439590524109, 303497050400809667377, 2916546148302987502517034393472307]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_2528792641, pr_1628140439590524109, pr_303497050400809667377, pr_2916546148302987502517034393472307])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26457604280551613288111657150908362729711428622151790685678885819039384079584812334577 : Nat.Prime 26457604280551613288111657150908362729711428622151790685678885819039384079584812334577 :=
  lucas_cert 26457604280551613288111657150908362729711428622151790685678885819039384079584812334577 7 36 [2, 2, 2, 2, 3, 109, 101383440273803, 40681748675352623737, 1226072480123956525775633973117938497189312032563]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_109, pr_101383440273803, pr_40681748675352623737, pr_1226072480123956525775633973117938497189312032563])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19311828686043111364805308340962428490220047134166546450127989621489951069834227880005105533 : Nat.Prime 19311828686043111364805308340962428490220047134166546450127989621489951069834227880005105533 :=
  lucas_cert 19311828686043111364805308340962428490220047134166546450127989621489951069834227880005105533 2 38 [2, 2, 11, 53, 313, 26457604280551613288111657150908362729711428622151790685678885819039384079584812334577]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_53, pr_313, pr_26457604280551613288111657150908362729711428622151790685678885819039384079584812334577])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29307922565312016177602876538535303242036351301379160379360815405433230596154977919605727982403 : Nat.Prime 29307922565312016177602876538535303242036351301379160379360815405433230596154977919605727982403 :=
  lucas_cert 29307922565312016177602876538535303242036351301379160379360815405433230596154977919605727982403 5 40 [2, 11, 647, 218459, 700201, 6112568837, 686528813578581821, 10081423045618029229, 318171323345369232887286332105299]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_647, pr_218459, pr_700201, pr_6112568837, pr_686528813578581821, pr_10081423045618029229, pr_318171323345369232887286332105299])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627 : Nat.Prime 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627 :=
  lucas_cert 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627 5 40 [2, 3, 3, 3, 7, 7, 661, 3641553199, 150314547347, 154982285791452202173659, 913469430998186044617897818214128205342802873]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_7, pr_7, pr_661, pr_3641553199, pr_150314547347, pr_154982285791452202173659, pr_913469430998186044617897818214128205342802873])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32640618358300743744009927558069206367365794772056659052619148731820468445371863593521984484970628179 : Nat.Prime 32640618358300743744009927558069206367365794772056659052619148731820468445371863593521984484970628179 :=
  lucas_cert 32640618358300743744009927558069206367365794772056659052619148731820468445371863593521984484970628179 2 42 [2, 23, 1063, 1487, 3739, 5477, 99881892203, 48141085313247834683, 451326691214162360012777, 10101001844685922882306794093137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_1063, pr_1487, pr_3739, pr_5477, pr_99881892203, pr_48141085313247834683, pr_451326691214162360012777, pr_10101001844685922882306794093137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8893122618977158614989714180722964331426004820169213558574794542353622623988934429093001259164784553073 : Nat.Prime 8893122618977158614989714180722964331426004820169213558574794542353622623988934429093001259164784553073 :=
  lucas_cert 8893122618977158614989714180722964331426004820169213558574794542353622623988934429093001259164784553073 11 43 [2, 2, 2, 2, 3, 653, 16446737, 6018423257538053150021329431767245626561559, 2866403906380335953237506469195813540483523418711]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_653, pr_16446737, pr_6018423257538053150021329431767245626561559, pr_2866403906380335953237506469195813540483523418711])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841 : Nat.Prime 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841 :=
  lucas_cert 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841 3 46 [2, 2, 2, 5, 641, 4027031058508877, 185453320581850752144685397, 760019462502976282864376868449, 1291522231300871047488490377568351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_641, pr_4027031058508877, pr_185453320581850752144685397, pr_760019462502976282864376868449, pr_1291522231300871047488490377568351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559 : Nat.Prime 17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559 :=
  lucas_cert 17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559 7 48 [2, 661, 159937, 2587693, 32640618358300743744009927558069206367365794772056659052619148731820468445371863593521984484970628179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_661, pr_159937, pr_2587693, pr_32640618358300743744009927558069206367365794772056659052619148731820468445371863593521984484970628179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_507909591297683949138862971271266635431758872031092542127980551589004038646657157217329569167343063743426799521984799 : Nat.Prime 507909591297683949138862971271266635431758872031092542127980551589004038646657157217329569167343063743426799521984799 :=
  lucas_cert 507909591297683949138862971271266635431758872031092542127980551589004038646657157217329569167343063743426799521984799 13 49 [2, 643, 4547507, 237373349, 1180980609983, 367435080554803, 446864752516474592957, 1886864123917255173433910714184622734600081623543507]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_643, pr_4547507, pr_237373349, pr_1180980609983, pr_367435080554803, pr_446864752516474592957, pr_1886864123917255173433910714184622734600081623543507])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104287202523041094076219122035760267053460140322296941675876310943244408836985341555276455089670654466026456347418520669619369 : Nat.Prime 104287202523041094076219122035760267053460140322296941675876310943244408836985341555276455089670654466026456347418520669619369 :=
  lucas_cert 104287202523041094076219122035760267053460140322296941675876310943244408836985341555276455089670654466026456347418520669619369 7 52 [2, 2, 2, 3, 6373, 13487001083, 2617803626665741781, 19311828686043111364805308340962428490220047134166546450127989621489951069834227880005105533]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_6373, pr_13487001083, pr_2617803626665741781, pr_19311828686043111364805308340962428490220047134166546450127989621489951069834227880005105533])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_26415123572829857943345857860902452850252479657765181021974305554522822668594901708227803912780510654897611785673097409999276427579092581 : Nat.Prime 26415123572829857943345857860902452850252479657765181021974305554522822668594901708227803912780510654897611785673097409999276427579092581 :=
  lucas_cert 26415123572829857943345857860902452850252479657765181021974305554522822668594901708227803912780510654897611785673097409999276427579092581 2 57 [2, 2, 3, 5, 43, 98175229, 104287202523041094076219122035760267053460140322296941675876310943244408836985341555276455089670654466026456347418520669619369]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_43, pr_98175229, pr_104287202523041094076219122035760267053460140322296941675876310943244408836985341555276455089670654466026456347418520669619369])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697 : Nat.Prime 4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697 := EcppK0.prime_P

theorem pr_167394614336255622287892974563562062279515450939194955645810372698957070837766887487273372150456980944216508605805295762403884169162369962423 : Nat.Prime 167394614336255622287892974563562062279515450939194955645810372698957070837766887487273372150456980944216508605805295762403884169162369962423 :=
  lucas_cert 167394614336255622287892974563562062279515450939194955645810372698957070837766887487273372150456980944216508605805295762403884169162369962423 19 59 [2, 3, 3, 3, 647, 2207, 55743577, 534303314987096502137268747865778259455701, 72888398047454436295895596202575728487869947934459326499076024757371571461476663821]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_647, pr_2207, pr_55743577, pr_534303314987096502137268747865778259455701, pr_72888398047454436295895596202575728487869947934459326499076024757371571461476663821])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_251086738251154096972406810844747949762035524178595675929170915606850110959224676215815898957406470467234237429325630890565682143133147884918697 : Nat.Prime 251086738251154096972406810844747949762035524178595675929170915606850110959224676215815898957406470467234237429325630890565682143133147884918697 :=
  lucas_cert 251086738251154096972406810844747949762035524178595675929170915606850110959224676215815898957406470467234237429325630890565682143133147884918697 5 60 [2, 2, 2, 3, 601, 659, 26415123572829857943345857860902452850252479657765181021974305554522822668594901708227803912780510654897611785673097409999276427579092581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_601, pr_659, pr_26415123572829857943345857860902452850252479657765181021974305554522822668594901708227803912780510654897611785673097409999276427579092581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329 : Nat.Prime 36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329 := EcppK1.prime_P

theorem pr_11246989735554169910157052118627590986643787374620111293830755124711418757847078660011780338129937402867290511782353261797653343087702232067804018869158792761807711427900179441953 : Nat.Prime 11246989735554169910157052118627590986643787374620111293830755124711418757847078660011780338129937402867290511782353261797653343087702232067804018869158792761807711427900179441953 :=
  lucas_cert 11246989735554169910157052118627590986643787374620111293830755124711418757847078660011780338129937402867290511782353261797653343087702232067804018869158792761807711427900179441953 7 74 [2, 2, 2, 2, 2, 3, 643, 14293, 5899457, 58415221, 36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_643, pr_14293, pr_5899457, pr_58415221, pr_36990707256957343530713374339836315440775328922390644063593087649907232872576410998591836286388937580787950802511320816132848514579135043959199950268036329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro t ht hlt hto htp hmc
  have key : ∀ l : List ℕ, l.prod = 2 ^ (2 * t) - 1 → (∀ p ∈ l, p.Prime) →
      (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
          2 ^ min 16 (2 * t + 1) ≠ 1 →
      (let A := 2 ^ t - 1
      let B := (2 ^ t + 1) / 3
      let poly (p e r : ℕ) :=
        1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
      let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
      let r := (2 * t + 2) / 3
      product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
      (poly 3 t r * product A r * product B r) % 2 ^ (2 * t + 1) ≠ 1) := by
    intro l h1 h2 h3 _ _ _ _ _ hf
    exact absurd hf (filter_false t l h1 h2 h3)
  interval_cases t <;>
    first
    | (exfalso; revert hto; decide)
    | (exfalso; revert htp; norm_num; done)
    | skip
  · exact key [3, 1283, 32051, 35897, 49999, 139739, 353833, 1078163, 1173835097, 2401258891949526685926151441, 73819843823154749726309925820314356063695778208135055585507, 745276300734440606226386924312213175677903182797334854064486587296999, 2420161564200739329410254310444778820196576654139080232429544162649795567983079, 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1283, pr_32051, pr_35897, pr_49999, pr_139739, pr_353833, pr_1078163, pr_1173835097, pr_2401258891949526685926151441, pr_73819843823154749726309925820314356063695778208135055585507, pr_745276300734440606226386924312213175677903182797334854064486587296999, pr_2420161564200739329410254310444778820196576654139080232429544162649795567983079, pr_18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841])
      (by decide +kernel)
  · exact key [3, 3189281, 1081756861144651, 22532429052605670225026391054393428833168207234802434915090881303620353, 507909591297683949138862971271266635431758872031092542127980551589004038646657157217329569167343063743426799521984799, 11246989735554169910157052118627590986643787374620111293830755124711418757847078660011780338129937402867290511782353261797653343087702232067804018869158792761807711427900179441953]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3189281, pr_1081756861144651, pr_22532429052605670225026391054393428833168207234802434915090881303620353, pr_507909591297683949138862971271266635431758872031092542127980551589004038646657157217329569167343063743426799521984799, pr_11246989735554169910157052118627590986643787374620111293830755124711418757847078660011780338129937402867290511782353261797653343087702232067804018869158792761807711427900179441953])
      (by decide +kernel)
  · exact key [3, 4570409, 9021769, 932184694939, 303303806129303896428103, 11502383762931955619183430785983, 172803353799572189249788598530203678893171252012604993715049463781995845099, 29307922565312016177602876538535303242036351301379160379360815405433230596154977919605727982403, 167394614336255622287892974563562062279515450939194955645810372698957070837766887487273372150456980944216508605805295762403884169162369962423]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_4570409, pr_9021769, pr_932184694939, pr_303303806129303896428103, pr_11502383762931955619183430785983, pr_172803353799572189249788598530203678893171252012604993715049463781995845099, pr_29307922565312016177602876538535303242036351301379160379360815405433230596154977919605727982403, pr_167394614336255622287892974563562062279515450939194955645810372698957070837766887487273372150456980944216508605805295762403884169162369962423])
      (by decide +kernel)
  · exact key [3, 1307, 78557207, 289837969, 12550478467, 16008527538753578495897, 3044938125828889184039273431, 3786707123184812723340717607, 739629398215461986863452049897, 1025036797911626106395517257052900895571510278920191436836561586088140307, 1001789376918765734870011421520776990659071341351344074026389475051521292968710481, 8893122618977158614989714180722964331426004820169213558574794542353622623988934429093001259164784553073]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1307, pr_78557207, pr_289837969, pr_12550478467, pr_16008527538753578495897, pr_3044938125828889184039273431, pr_3786707123184812723340717607, pr_739629398215461986863452049897, pr_1025036797911626106395517257052900895571510278920191436836561586088140307, pr_1001789376918765734870011421520776990659071341351344074026389475051521292968710481, pr_8893122618977158614989714180722964331426004820169213558574794542353622623988934429093001259164784553073])
      (by decide +kernel)
  · exact key [3, 1319, 67219, 284689, 11527429277532648241, 626564962613678012662146877852049, 8639935454794773125522076726425284776822885649969, 4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697, 251086738251154096972406810844747949762035524178595675929170915606850110959224676215815898957406470467234237429325630890565682143133147884918697]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_1319, pr_67219, pr_284689, pr_11527429277532648241, pr_626564962613678012662146877852049, pr_8639935454794773125522076726425284776822885649969, pr_4822504655479990797789672198481540815819320230482744914875088909878916511515671184684197332078533207315594348168038893080304779552546938697, pr_251086738251154096972406810844747949762035524178595675929170915606850110959224676215815898957406470467234237429325630890565682143133147884918697])
      (by decide +kernel)
  · exact key [3, 206233, 4611137, 1330270433, 14330525250739, 3370159489168519, 1009157848082361225065617, 36640709883877569115302731, 118420287267066844820208926433723871, 47125791175530065246394954316793530931317846974648817, 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627, 17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_206233, pr_4611137, pr_1330270433, pr_14330525250739, pr_3370159489168519, pr_1009157848082361225065617, pr_36640709883877569115302731, pr_118420287267066844820208926433723871, pr_47125791175530065246394954316793530931317846974648817, pr_135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627, pr_17858769391813189478549404315577297646468853412925918136831275019859096428810527270736800933577430978666397275839559])
      (by decide +kernel)
