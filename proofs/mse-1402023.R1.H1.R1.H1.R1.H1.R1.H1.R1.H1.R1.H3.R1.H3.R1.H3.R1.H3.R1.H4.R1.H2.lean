import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private theorem terminalPrime : Nat.Prime 42219463127967091 := by
  apply lucas_primality _ (2 : ZMod 42219463127967091)
  · rw [← modPower_eq _ 57 _ (by decide)]
    decide +kernel
  · intro q hq hdiv
    have hf : 42219463127967091 - 1 = (2 * 3 * 3 * 5 * 7 * 19 * 10211 * 345422227 : ℕ) := by decide
    have h5 : Nat.Prime 5 := by norm_num1
    have h7 : Nat.Prime 7 := by norm_num1
    have h19 : Nat.Prime 19 := by norm_num1
    have h10211 : Nat.Prime 10211 := by norm_num1
    have h345422227 : Nat.Prime 345422227 := by norm_num1
    simp only [hf, hq.dvd_mul, Nat.dvd_prime Nat.prime_two, Nat.dvd_prime Nat.prime_three, Nat.dvd_prime h5, Nat.dvd_prime h7, Nat.dvd_prime h19, Nat.dvd_prime h10211, Nat.dvd_prime h345422227,
      hq.ne_one, false_or, or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [← modPower_eq _ 57 _ (by decide)] <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep18 : Nat.Prime 33609522981747473277629355289 :=
  ECPP.compact_sound _ 0
    22865397350275009365043695651
    27217648240269822144949565810
    _ terminalPrime (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep17 : Nat.Prime 755941958028786813232588031230178620409 :=
  ECPP.compact_sound _ 243209451343291988565813809927125016040
    95436691222860620400594704856837860279
    448770996746071737854154354772561435040
    _ primeStep18 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep16 : Nat.Prime 4762014893626525070714113306525616181204758294729 :=
  ECPP.compact_sound _ 464217474089799650056067718653214546089925566694
    2801473305195642748502533336835690052949502318584
    1193872647351830415451684131655108557381466448809
    _ primeStep17 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep15 : Nat.Prime 214290670213193628182135069530545581385687918390169 :=
  ECPP.compact_sound _ 214290670213193628182135069530545581385684527295385
    94651254890212155671859142491333462957414719646586
    41368706491769344239620083859961196822681391276635
    _ primeStep16 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep14 : Nat.Prime 3529581629081512249787946733753985760407743149549819061 :=
  ECPP.compact_sound _ 0
    1300736488834554849230577255019526082875670475627935864
    442319218953991223655129317865408092326568277819616424
    _ primeStep15 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep13 : Nat.Prime 476051175108339513198668134632417483850405838671158713183235517 :=
  ECPP.compact_sound _ 3391094784
    225497313638363643539745709068252281350939355641089206118805195
    85861339780049388219810948485427563284179203950481750683719003
    _ primeStep14 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep12 : Nat.Prime 46056046987031414543918347353147865263591693524692981145282152357081 :=
  ECPP.compact_sound _ 38424032392956729009207423310127380355004947896249085005504157549339
    36026823620680833217711499745996382153727060590813386421371999172769
    41142475909615790608992942220939813303573692800180686845532458501310
    _ primeStep13 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep11 : Nat.Prime 220487614000586505233605642078123614639809885106785510554836544856497049081 :=
  ECPP.compact_sound _ 98669581017932625552005949442829293265594237839979530284204532141509196155
    145334839055454355231987715969786742342014616184116532400784233861528079887
    22422607080627609831131409056807168808353121138690266267773280121764784755
    _ primeStep12 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep10 : Nat.Prime 32191191644085629764106423743406047737125504710765604315032669747834731910651 :=
  ECPP.compact_sound _ 32191191644085629764106423743406047737125504710765604315032669747834581382651
    23287404003508887608325434846240383322210237065476364409261833378988780253885
    27095427600090718806298905406994457416256623941798916568151775597399378223083
    _ primeStep11 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep9 : Nat.Prime 169744153539263525746133172398980089717880218122158207402342767009243578550705157 :=
  ECPP.compact_sound _ 169744153539263525746133172398980089717880218122158207402277765297261521455537157
    126144262611787319670504773848942331681408263549711700159499339289893193195198167
    77122732144847584145693934762791674332407965026030555956399853538751258171086610
    _ primeStep10 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep8 : Nat.Prime 261236252296926566123298952322030358075816982634516540285494145081829705907201911769 :=
  ECPP.compact_sound _ 0
    146149650017319188611205439534576046933565778977331068151925425687974765264605622096
    29902067633079468341646895246625725034510233183671259386786593841808491607461048791
    _ primeStep9 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep7 : Nat.Prime 2612362522969265661232989523220303580758169939090826507206231831697472543047788860477 :=
  ECPP.compact_sound _ 2551937655850280034269832247829317579807289226546357741077819914686132422382990378570
    259831194494885461994984296440947752560913740012458713247731850274823399214297068201
    1893585260665746020585300529878448218623326605553579623656652581056772284498237269568
    _ primeStep8 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep6 : Nat.Prime 2584551311549734859003503116756100228837418459145824392007595710766928830797130514434401333 :=
  ECPP.compact_sound _ 626919904395143372090900681424266640832926129636671576309016674585520269779342958434382726
    1257887075335381175464868241068172861788058443130324642291920057921266525520847045904403968
    439795091074414693660269263062136015845636855234361508447761853421343267438735834991730996
    _ primeStep7 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep5 : Nat.Prime 4789524113502987216950241783356912406064617483342992922849664300720247513723177125056601902905772664009 :=
  ECPP.compact_sound _ 4789524113502987216950241783356912406064617483342992922849664300720247513723177125056601900552912823497
    1001078499934380860551469275283934432791353604353188412759548583049557587070166263824934183156288586207
    582952178557409114067933816477983826189761391117797839835334337796057768064705051393844741492191888298
    _ primeStep6 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep4 : Nat.Prime 19773817131774970090099916717509005465384827545886160803276993462077407835011810222507742034651300552252882855653 :=
  ECPP.compact_sound _ 0
    4254776333295156232455743278355364774096311737801535279810352983850996562159731381446942271669422480463184952903
    10391726470425282805588819985057816749971429732878424438661297318146235392893147302966831069696766275697699777843
    _ primeStep5 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep3 : Nat.Prime 2303468571147274954831234748120152179791345440517762236878889873136535588535520761648815128654251378925869084191432928337041 :=
  ECPP.compact_sound _ 0
    2236769443904934079076688024577948371350490079056868798151531669296386042376986921133180265778965611031308870555452628486267
    1348438813977583235341193081771200125077560136481531664047700828048708266994686585501334680563751353678369707198064094759152
    _ primeStep4 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep2 : Nat.Prime 16008275312432859699493812811804288499522482954222224436954915841267412004052442213722417536767646945126554552407207696755843079679126469 :=
  ECPP.compact_sound _ 0
    9825041825975770485047723787005859458698136201195539332134414088574708890450059143850733270525314178146948440025136752269963643367983617
    194770639260675102042965954354654525515434508374156864933398540651739856620281923476424957805976351991026182967626861723595855215977485
    _ primeStep3 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep1 : Nat.Prime 46742419010294895140814688584872035751159202275686885133444726170674145311655654432672073222967453061404089286879705264124879980890818316157913 :=
  ECPP.compact_sound _ 0
    27553470817347317741505670704862434718128689596239009412767259348545991021071287488791205185582836386471586502326802478615536028357163321061686
    4735128845474928472206065316665247927046278150055737084093756777133207247500278969130016347744577462536856293434197410156240828579058293629791
    _ primeStep2 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem primeStep0 : Nat.Prime 282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227 :=
  ECPP.compact_sound _ 282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594235731862933715
    101069277391878151949802382240783961902595336979873013501427826013138361078759253855581205522006076541498095239096514019611621552268043591720413300565190018816
    73687129654296302473198485671599192886413656170544684905717800325037754767446008582157809516316088712747077358493092374187920830518197445422057061324485750130
    _ primeStep1 (by decide +kernel)

theorem prime_P : Nat.Prime 282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227 := primeStep0

end EcppK0

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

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

theorem pr_149 : Nat.Prime 149 := by norm_num

theorem pr_163 : Nat.Prime 163 := by norm_num

theorem pr_167 : Nat.Prime 167 := by norm_num

theorem pr_173 : Nat.Prime 173 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_181 : Nat.Prime 181 := by norm_num

theorem pr_191 : Nat.Prime 191 := by norm_num

theorem pr_193 : Nat.Prime 193 := by norm_num

theorem pr_223 : Nat.Prime 223 := by norm_num

theorem pr_227 : Nat.Prime 227 := by norm_num

theorem pr_233 : Nat.Prime 233 := by norm_num

theorem pr_239 : Nat.Prime 239 := by norm_num

theorem pr_241 : Nat.Prime 241 := by norm_num

theorem pr_251 : Nat.Prime 251 := by norm_num

theorem pr_281 : Nat.Prime 281 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_349 : Nat.Prime 349 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_367 : Nat.Prime 367 := by norm_num

theorem pr_379 : Nat.Prime 379 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_401 : Nat.Prime 401 := by norm_num

theorem pr_433 : Nat.Prime 433 := by norm_num

theorem pr_457 : Nat.Prime 457 := by norm_num

theorem pr_461 : Nat.Prime 461 := by norm_num

theorem pr_479 : Nat.Prime 479 := by norm_num

theorem pr_499 : Nat.Prime 499 := by norm_num

theorem pr_509 : Nat.Prime 509 := by norm_num

theorem pr_523 : Nat.Prime 523 := by norm_num

theorem pr_541 : Nat.Prime 541 := by norm_num

theorem pr_547 : Nat.Prime 547 := by norm_num

theorem pr_557 : Nat.Prime 557 := by norm_num

theorem pr_571 : Nat.Prime 571 := by norm_num

theorem pr_593 : Nat.Prime 593 := by norm_num

theorem pr_599 : Nat.Prime 599 := by norm_num

theorem pr_601 : Nat.Prime 601 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_647 : Nat.Prime 647 := by norm_num

theorem pr_677 : Nat.Prime 677 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_743 : Nat.Prime 743 := by norm_num

theorem pr_751 : Nat.Prime 751 := by norm_num

theorem pr_809 : Nat.Prime 809 := by norm_num

theorem pr_811 : Nat.Prime 811 := by norm_num

theorem pr_829 : Nat.Prime 829 := by norm_num

theorem pr_857 : Nat.Prime 857 := by norm_num

theorem pr_977 : Nat.Prime 977 := by norm_num

theorem pr_1019 : Nat.Prime 1019 := by norm_num

theorem pr_1283 : Nat.Prime 1283 := by norm_num

theorem pr_1319 : Nat.Prime 1319 := by norm_num

theorem pr_1579 : Nat.Prime 1579 := by norm_num

theorem pr_1619 : Nat.Prime 1619 := by norm_num

theorem pr_1637 : Nat.Prime 1637 := by norm_num

theorem pr_1693 : Nat.Prime 1693 := by norm_num

theorem pr_1699 : Nat.Prime 1699 := by norm_num

theorem pr_1759 : Nat.Prime 1759 := by norm_num

theorem pr_1907 : Nat.Prime 1907 := by norm_num

theorem pr_1973 : Nat.Prime 1973 := by norm_num

theorem pr_2089 : Nat.Prime 2089 := by norm_num

theorem pr_2129 : Nat.Prime 2129 := by norm_num

theorem pr_2143 : Nat.Prime 2143 := by norm_num

theorem pr_2239 : Nat.Prime 2239 := by norm_num

theorem pr_2267 : Nat.Prime 2267 := by norm_num

theorem pr_2293 : Nat.Prime 2293 := by norm_num

theorem pr_2381 : Nat.Prime 2381 := by norm_num

theorem pr_2531 : Nat.Prime 2531 := by norm_num

theorem pr_2677 : Nat.Prime 2677 := by norm_num

theorem pr_2689 : Nat.Prime 2689 := by norm_num

theorem pr_2713 : Nat.Prime 2713 := by norm_num

theorem pr_2741 : Nat.Prime 2741 := by norm_num

theorem pr_2939 : Nat.Prime 2939 := by norm_num

theorem pr_3343 : Nat.Prime 3343 := by norm_num

theorem pr_3517 : Nat.Prime 3517 := by norm_num

theorem pr_3691 : Nat.Prime 3691 := by norm_num

theorem pr_4217 : Nat.Prime 4217 := by norm_num

theorem pr_4457 : Nat.Prime 4457 := by norm_num

theorem pr_4547 : Nat.Prime 4547 := by norm_num

theorem pr_4871 : Nat.Prime 4871 := by norm_num

theorem pr_5009 : Nat.Prime 5009 := by norm_num

theorem pr_5021 : Nat.Prime 5021 := by norm_num

theorem pr_5179 : Nat.Prime 5179 := by norm_num

theorem pr_5297 : Nat.Prime 5297 := by norm_num

theorem pr_5471 : Nat.Prime 5471 := by norm_num

theorem pr_5683 : Nat.Prime 5683 := by norm_num

theorem pr_5857 : Nat.Prime 5857 := by norm_num

theorem pr_6247 : Nat.Prime 6247 := by norm_num

theorem pr_6581 : Nat.Prime 6581 := by norm_num

theorem pr_6803 : Nat.Prime 6803 := by norm_num

theorem pr_6997 : Nat.Prime 6997 := by norm_num

theorem pr_7523 : Nat.Prime 7523 := by norm_num

theorem pr_8867 : Nat.Prime 8867 := by norm_num

theorem pr_9127 : Nat.Prime 9127 := by norm_num

theorem pr_9697 : Nat.Prime 9697 := by norm_num

theorem pr_9817 : Nat.Prime 9817 := by norm_num

theorem pr_10477 : Nat.Prime 10477 :=
  lucas_cert 10477 2 2 [2, 2, 3, 3, 3, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10513 : Nat.Prime 10513 :=
  lucas_cert 10513 7 2 [2, 2, 2, 2, 3, 3, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11087 : Nat.Prime 11087 :=
  lucas_cert 11087 5 2 [2, 23, 241]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_241])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11443 : Nat.Prime 11443 :=
  lucas_cert 11443 2 2 [2, 3, 1907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11447 : Nat.Prime 11447 :=
  lucas_cert 11447 5 2 [2, 59, 97]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_59, pr_97])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11497 : Nat.Prime 11497 :=
  lucas_cert 11497 7 2 [2, 2, 2, 3, 479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12211 : Nat.Prime 12211 :=
  lucas_cert 12211 2 2 [2, 3, 5, 11, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_11, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_12601 : Nat.Prime 12601 :=
  lucas_cert 12601 11 2 [2, 2, 2, 3, 3, 5, 5, 7]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_7])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13049 : Nat.Prime 13049 :=
  lucas_cert 13049 3 2 [2, 2, 2, 7, 233]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_233])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15199 : Nat.Prime 15199 :=
  lucas_cert 15199 6 2 [2, 3, 17, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16447 : Nat.Prime 16447 :=
  lucas_cert 16447 3 2 [2, 3, 2741]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_2741])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_16699 : Nat.Prime 16699 :=
  lucas_cert 16699 3 2 [2, 3, 11, 11, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11, pr_11, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17519 : Nat.Prime 17519 :=
  lucas_cert 17519 13 2 [2, 19, 461]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_461])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_17791 : Nat.Prime 17791 :=
  lucas_cert 17791 3 2 [2, 3, 5, 593]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_593])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18191 : Nat.Prime 18191 :=
  lucas_cert 18191 29 2 [2, 5, 17, 107]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_107])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_19819 : Nat.Prime 19819 :=
  lucas_cert 19819 3 2 [2, 3, 3, 3, 367]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_367])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22247 : Nat.Prime 22247 :=
  lucas_cert 22247 5 2 [2, 7, 7, 227]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_7, pr_227])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22709 : Nat.Prime 22709 :=
  lucas_cert 22709 2 2 [2, 2, 7, 811]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_811])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_23057 : Nat.Prime 23057 :=
  lucas_cert 23057 5 2 [2, 2, 2, 2, 11, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25303 : Nat.Prime 25303 :=
  lucas_cert 25303 3 2 [2, 3, 4217]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_4217])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_25717 : Nat.Prime 25717 :=
  lucas_cert 25717 2 2 [2, 2, 3, 2143]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_2143])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28619 : Nat.Prime 28619 :=
  lucas_cert 28619 2 2 [2, 41, 349]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_41, pr_349])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31751 : Nat.Prime 31751 :=
  lucas_cert 31751 11 2 [2, 5, 5, 5, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_5, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_32561 : Nat.Prime 32561 :=
  lucas_cert 32561 6 2 [2, 2, 2, 2, 5, 11, 37]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_11, pr_37])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_34939 : Nat.Prime 34939 :=
  lucas_cert 34939 2 2 [2, 3, 3, 3, 647]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_647])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_36383 : Nat.Prime 36383 :=
  lucas_cert 36383 5 2 [2, 18191]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_18191])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_37897 : Nat.Prime 37897 :=
  lucas_cert 37897 5 2 [2, 2, 2, 3, 1579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_1579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41603 : Nat.Prime 41603 :=
  lucas_cert 41603 2 2 [2, 11, 31, 61]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_31, pr_61])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_44773 : Nat.Prime 44773 :=
  lucas_cert 44773 5 2 [2, 2, 3, 7, 13, 41]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_7, pr_13, pr_41])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45139 : Nat.Prime 45139 :=
  lucas_cert 45139 2 2 [2, 3, 7523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45989 : Nat.Prime 45989 :=
  lucas_cert 45989 2 2 [2, 2, 11497]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11497])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_50543 : Nat.Prime 50543 :=
  lucas_cert 50543 5 2 [2, 37, 683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_37, pr_683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52301 : Nat.Prime 52301 :=
  lucas_cert 52301 2 2 [2, 2, 5, 5, 523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_54713 : Nat.Prime 54713 :=
  lucas_cert 54713 5 2 [2, 2, 2, 7, 977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_7, pr_977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58451 : Nat.Prime 58451 :=
  lucas_cert 58451 10 2 [2, 5, 5, 7, 167]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_5, pr_7, pr_167])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68501 : Nat.Prime 68501 :=
  lucas_cert 68501 3 3 [2, 2, 5, 5, 5, 137]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_5, pr_5, pr_137])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_68683 : Nat.Prime 68683 :=
  lucas_cert 68683 2 3 [2, 3, 11447]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_11447])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_71807 : Nat.Prime 71807 :=
  lucas_cert 71807 5 3 [2, 7, 23, 223]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_223])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_83207 : Nat.Prime 83207 :=
  lucas_cert 83207 5 3 [2, 41603]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_41603])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_86561 : Nat.Prime 86561 :=
  lucas_cert 86561 3 3 [2, 2, 2, 2, 2, 5, 541]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_541])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_98213 : Nat.Prime 98213 :=
  lucas_cert 98213 2 3 [2, 2, 43, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_43, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104393 : Nat.Prime 104393 :=
  lucas_cert 104393 3 3 [2, 2, 2, 13049]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_13049])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104717 : Nat.Prime 104717 :=
  lucas_cert 104717 2 3 [2, 2, 47, 557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_47, pr_557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_106747 : Nat.Prime 106747 :=
  lucas_cert 106747 2 3 [2, 3, 17791]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_17791])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_115343 : Nat.Prime 115343 :=
  lucas_cert 115343 5 3 [2, 101, 571]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_101, pr_571])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_124769 : Nat.Prime 124769 :=
  lucas_cert 124769 3 3 [2, 2, 2, 2, 2, 7, 557]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_7, pr_557])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154303 : Nat.Prime 154303 :=
  lucas_cert 154303 5 3 [2, 3, 25717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_25717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_248593 : Nat.Prime 248593 :=
  lucas_cert 248593 5 3 [2, 2, 2, 2, 3, 5179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_346963 : Nat.Prime 346963 :=
  lucas_cert 346963 2 3 [2, 3, 7, 11, 751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_448057 : Nat.Prime 448057 :=
  lucas_cert 448057 15 3 [2, 2, 2, 3, 3, 7, 7, 127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_7, pr_127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_485701 : Nat.Prime 485701 :=
  lucas_cert 485701 6 3 [2, 2, 3, 5, 5, 1619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_5, pr_1619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_488827 : Nat.Prime 488827 :=
  lucas_cert 488827 2 3 [2, 3, 3, 13, 2089]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_13, pr_2089])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_602929 : Nat.Prime 602929 :=
  lucas_cert 602929 7 3 [2, 2, 2, 2, 3, 3, 53, 79]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_53, pr_79])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_628289 : Nat.Prime 628289 :=
  lucas_cert 628289 3 3 [2, 2, 2, 2, 2, 2, 9817]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_9817])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_635021 : Nat.Prime 635021 :=
  lucas_cert 635021 2 3 [2, 2, 5, 31751]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_31751])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_701413 : Nat.Prime 701413 :=
  lucas_cert 701413 2 3 [2, 2, 3, 58451]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_58451])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_821941 : Nat.Prime 821941 :=
  lucas_cert 821941 10 3 [2, 2, 3, 5, 7, 19, 103]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_7, pr_19, pr_103])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_822013 : Nat.Prime 822013 :=
  lucas_cert 822013 2 3 [2, 2, 3, 68501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_68501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_847727 : Nat.Prime 847727 :=
  lucas_cert 847727 5 3 [2, 11, 11, 31, 113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_11, pr_11, pr_31, pr_113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_994501 : Nat.Prime 994501 :=
  lucas_cert 994501 2 3 [2, 2, 3, 3, 5, 5, 5, 13, 17]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_5, pr_5, pr_5, pr_13, pr_17])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1076237 : Nat.Prime 1076237 :=
  lucas_cert 1076237 2 3 [2, 2, 7, 7, 17, 17, 19]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_7, pr_17, pr_17, pr_19])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1795847 : Nat.Prime 1795847 :=
  lucas_cert 1795847 5 3 [2, 13, 17, 17, 239]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_17, pr_17, pr_239])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1851637 : Nat.Prime 1851637 :=
  lucas_cert 1851637 2 3 [2, 2, 3, 154303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_154303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2144063 : Nat.Prime 2144063 :=
  lucas_cert 2144063 5 3 [2, 53, 113, 179]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_53, pr_113, pr_179])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2191523 : Nat.Prime 2191523 :=
  lucas_cert 2191523 2 3 [2, 113, 9697]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_113, pr_9697])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2258621 : Nat.Prime 2258621 :=
  lucas_cert 2258621 2 3 [2, 2, 5, 7, 13, 17, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_7, pr_13, pr_17, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3909761 : Nat.Prime 3909761 :=
  lucas_cert 3909761 3 3 [2, 2, 2, 2, 2, 2, 2, 5, 41, 149]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_41, pr_149])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4243067 : Nat.Prime 4243067 :=
  lucas_cert 4243067 2 3 [2, 47, 45139]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_47, pr_45139])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4593293 : Nat.Prime 4593293 :=
  lucas_cert 4593293 2 3 [2, 2, 11, 104393]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11, pr_104393])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4932079 : Nat.Prime 4932079 :=
  lucas_cert 4932079 3 3 [2, 3, 822013]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_822013])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10425377 : Nat.Prime 10425377 :=
  lucas_cert 10425377 3 3 [2, 2, 2, 2, 2, 13, 19, 1319]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_13, pr_19, pr_1319])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11191717 : Nat.Prime 11191717 :=
  lucas_cert 11191717 2 3 [2, 2, 3, 3, 3, 173, 599]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_3, pr_173, pr_599])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18087871 : Nat.Prime 18087871 :=
  lucas_cert 18087871 6 4 [2, 3, 5, 602929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_602929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_21993703 : Nat.Prime 21993703 :=
  lucas_cert 21993703 3 4 [2, 3, 557, 6581]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_557, pr_6581])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22205633 : Nat.Prime 22205633 :=
  lucas_cert 22205633 3 4 [2, 2, 2, 2, 2, 2, 346963]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_346963])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45747047 : Nat.Prime 45747047 :=
  lucas_cert 45747047 5 4 [2, 23, 994501]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_23, pr_994501])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46917133 : Nat.Prime 46917133 :=
  lucas_cert 46917133 5 4 [2, 2, 3, 3909761]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3909761])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_58421933 : Nat.Prime 58421933 :=
  lucas_cert 58421933 3 4 [2, 2, 23, 635021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_635021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59199467 : Nat.Prime 59199467 :=
  lucas_cert 59199467 5 4 [2, 541, 54713]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_541, pr_54713])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_70566113 : Nat.Prime 70566113 :=
  lucas_cert 70566113 3 4 [2, 2, 2, 2, 2, 353, 6247]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_353, pr_6247])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_104967547 : Nat.Prime 104967547 :=
  lucas_cert 104967547 3 4 [2, 3, 1973, 8867]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_1973, pr_8867])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_141132227 : Nat.Prime 141132227 :=
  lucas_cert 141132227 2 4 [2, 70566113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_70566113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_219635431 : Nat.Prime 219635431 :=
  lucas_cert 219635431 6 4 [2, 3, 5, 7, 83, 12601]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_83, pr_12601])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_244262999 : Nat.Prime 244262999 :=
  lucas_cert 244262999 7 4 [2, 7, 29, 163, 3691]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_29, pr_163, pr_3691])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_347338207 : Nat.Prime 347338207 :=
  lucas_cert 347338207 6 4 [2, 3, 3, 3, 3, 2144063]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_2144063])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_396588707 : Nat.Prime 396588707 :=
  lucas_cert 396588707 5 4 [2, 73, 541, 5021]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_73, pr_541, pr_5021])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_448904321 : Nat.Prime 448904321 :=
  lucas_cert 448904321 3 4 [2, 2, 2, 2, 2, 2, 2, 5, 701413]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_701413])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_498358253 : Nat.Prime 498358253 :=
  lucas_cert 498358253 3 4 [2, 2, 7, 1693, 10513]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_1693, pr_10513])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_907290523 : Nat.Prime 907290523 :=
  lucas_cert 907290523 2 4 [2, 3, 3, 23, 2191523]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_23, pr_2191523])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_937031773 : Nat.Prime 937031773 :=
  lucas_cert 937031773 6 4 [2, 2, 3, 17, 4593293]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_17, pr_4593293])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1080920123 : Nat.Prime 1080920123 :=
  lucas_cert 1080920123 2 4 [2, 61, 83, 106747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_61, pr_83, pr_106747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1200825091 : Nat.Prime 1200825091 :=
  lucas_cert 1200825091 10 4 [2, 3, 3, 5, 17, 47, 16699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_17, pr_47, pr_16699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1894346371 : Nat.Prime 1894346371 :=
  lucas_cert 1894346371 2 4 [2, 3, 3, 5, 7, 7, 41, 10477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_5, pr_7, pr_7, pr_41, pr_10477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2433970073 : Nat.Prime 2433970073 :=
  lucas_cert 2433970073 3 4 [2, 2, 2, 19, 223, 71807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_19, pr_223, pr_71807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2634617281 : Nat.Prime 2634617281 :=
  lucas_cert 2634617281 19 4 [2, 2, 2, 2, 2, 2, 3, 5, 53, 53, 977]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_53, pr_53, pr_977])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3608703773 : Nat.Prime 3608703773 :=
  lucas_cert 3608703773 2 4 [2, 2, 23, 2239, 17519]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_23, pr_2239, pr_17519])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4312790327 : Nat.Prime 4312790327 :=
  lucas_cert 4312790327 5 5 [2, 13, 379, 541, 809]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_379, pr_541, pr_809])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7525224127 : Nat.Prime 7525224127 :=
  lucas_cert 7525224127 5 5 [2, 3, 3, 7, 67, 73, 12211]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_67, pr_73, pr_12211])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_15153584819 : Nat.Prime 15153584819 :=
  lucas_cert 15153584819 2 5 [2, 677, 11191717]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_677, pr_11191717])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_31827199403 : Nat.Prime 31827199403 :=
  lucas_cert 31827199403 2 5 [2, 19, 1019, 821941]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_1019, pr_821941])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_46210666477 : Nat.Prime 46210666477 :=
  lucas_cert 46210666477 5 5 [2, 2, 3, 13, 23, 509, 25303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_13, pr_23, pr_509, pr_25303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_57630669007 : Nat.Prime 57630669007 :=
  lucas_cert 57630669007 3 5 [2, 3, 109, 1283, 68683]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_109, pr_1283, pr_68683])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63654398807 : Nat.Prime 63654398807 :=
  lucas_cert 63654398807 5 5 [2, 31827199403]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_31827199403])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_65621398121 : Nat.Prime 65621398121 :=
  lucas_cert 65621398121 3 5 [2, 2, 2, 5, 47, 89, 173, 2267]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_47, pr_89, pr_173, pr_2267])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_90833695583 : Nat.Prime 90833695583 :=
  lucas_cert 90833695583 5 5 [2, 7, 113, 149, 181, 2129]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_113, pr_149, pr_181, pr_2129])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_105897225799 : Nat.Prime 105897225799 :=
  lucas_cert 105897225799 3 5 [2, 3, 3, 3, 3, 7, 13, 251, 28619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_7, pr_13, pr_251, pr_28619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_208406441821 : Nat.Prime 208406441821 :=
  lucas_cert 208406441821 2 5 [2, 2, 3, 5, 17, 241, 499, 1699]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_5, pr_17, pr_241, pr_499, pr_1699])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_393728388727 : Nat.Prime 393728388727 :=
  lucas_cert 393728388727 6 5 [2, 3, 65621398121]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_65621398121])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_423588903197 : Nat.Prime 423588903197 :=
  lucas_cert 423588903197 2 5 [2, 2, 105897225799]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_105897225799])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_512917469041 : Nat.Prime 512917469041 :=
  lucas_cert 512917469041 7 5 [2, 2, 2, 2, 3, 5, 541, 811, 4871]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_541, pr_811, pr_4871])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1431571068133 : Nat.Prime 1431571068133 :=
  lucas_cert 1431571068133 2 6 [2, 2, 3, 11443, 10425377]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_11443, pr_10425377])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1533926272849 : Nat.Prime 1533926272849 :=
  lucas_cert 1533926272849 7 6 [2, 2, 2, 2, 3, 547, 58421933]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_547, pr_58421933])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2028790040357 : Nat.Prime 2028790040357 :=
  lucas_cert 2028790040357 2 6 [2, 2, 11087, 45747047]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_11087, pr_45747047])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2342622377779 : Nat.Prime 2342622377779 :=
  lucas_cert 2342622377779 3 6 [2, 3, 457, 1759, 485701]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_457, pr_1759, pr_485701])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2903798532113 : Nat.Prime 2903798532113 :=
  lucas_cert 2903798532113 3 6 [2, 2, 2, 2, 743, 244262999]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_743, pr_244262999])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5662467950479 : Nat.Prime 5662467950479 :=
  lucas_cert 5662467950479 6 6 [2, 3, 379, 601, 1637, 2531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_379, pr_601, pr_1637, pr_2531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6115209994009 : Nat.Prime 6115209994009 :=
  lucas_cert 6115209994009 11 6 [2, 2, 2, 3, 3, 37, 541, 4243067]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_37, pr_541, pr_4243067])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13156657879201 : Nat.Prime 13156657879201 :=
  lucas_cert 13156657879201 38 6 [2, 2, 2, 2, 2, 3, 5, 5, 11, 498358253]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_5, pr_11, pr_498358253])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_30105879737707 : Nat.Prime 30105879737707 :=
  lucas_cert 30105879737707 13 6 [2, 3, 3, 3, 3, 17, 233, 46917133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_3, pr_17, pr_233, pr_46917133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_40248772304887 : Nat.Prime 40248772304887 :=
  lucas_cert 40248772304887 3 6 [2, 3, 3, 31, 2689, 2939, 9127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_31, pr_2689, pr_2939, pr_9127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_52330499451371 : Nat.Prime 52330499451371 :=
  lucas_cert 52330499451371 2 6 [2, 5, 7, 17, 19, 37, 2713, 23057]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_17, pr_19, pr_37, pr_2713, pr_23057])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_72121954292903 : Nat.Prime 72121954292903 :=
  lucas_cert 72121954292903 5 6 [2, 397, 90833695583]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_397, pr_90833695583])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87134270253143 : Nat.Prime 87134270253143 :=
  lucas_cert 87134270253143 5 6 [2, 7, 71, 73, 1200825091]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_71, pr_73, pr_1200825091])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_301118908380643 : Nat.Prime 301118908380643 :=
  lucas_cert 301118908380643 3 7 [2, 3, 3, 3, 11, 541, 937031773]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_11, pr_541, pr_937031773])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_405758008071401 : Nat.Prime 405758008071401 :=
  lucas_cert 405758008071401 6 7 [2, 2, 2, 5, 5, 2028790040357]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_2028790040357])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_510242882283283 : Nat.Prime 510242882283283 :=
  lucas_cert 510242882283283 2 7 [2, 3, 34939, 2433970073]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_34939, pr_2433970073])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_859363067697923 : Nat.Prime 859363067697923 :=
  lucas_cert 859363067697923 2 7 [2, 5297, 16447, 4932079]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5297, pr_16447, pr_4932079])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1252302647870579 : Nat.Prime 1252302647870579 :=
  lucas_cert 1252302647870579 2 7 [2, 83207, 7525224127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_83207, pr_7525224127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3473238616505149 : Nat.Prime 3473238616505149 :=
  lucas_cert 3473238616505149 2 7 [2, 2, 3, 4547, 63654398807]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_4547, pr_63654398807])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3823159720535329 : Nat.Prime 3823159720535329 :=
  lucas_cert 3823159720535329 7 7 [2, 2, 2, 2, 2, 3, 17, 2342622377779]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_17, pr_2342622377779])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7192181298960769 : Nat.Prime 7192181298960769 :=
  lucas_cert 7192181298960769 21 7 [2, 2, 2, 2, 2, 2, 2, 3, 11, 53, 37897, 847727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_11, pr_53, pr_37897, pr_847727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63811327735324723 : Nat.Prime 63811327735324723 :=
  lucas_cert 63811327735324723 2 7 [2, 3, 7, 41, 643, 57630669007]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_41, pr_643, pr_57630669007])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_87253960624574857 : Nat.Prime 87253960624574857 :=
  lucas_cert 87253960624574857 5 8 [2, 2, 2, 3, 7, 71, 103, 227, 6803, 45989]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_71, pr_103, pr_227, pr_6803, pr_45989])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_172720604638150729 : Nat.Prime 172720604638150729 :=
  lucas_cert 172720604638150729 23 8 [2, 2, 2, 3, 547, 13156657879201]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_547, pr_13156657879201])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_177885474602653619 : Nat.Prime 177885474602653619 :=
  lucas_cert 177885474602653619 2 8 [2, 331, 248593, 1080920123]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_331, pr_248593, pr_1080920123])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_317748752101072147 : Nat.Prime 317748752101072147 :=
  lucas_cert 317748752101072147 7 8 [2, 3, 127, 2293, 98213, 1851637]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_127, pr_2293, pr_98213, pr_1851637])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_349015842498299429 : Nat.Prime 349015842498299429 :=
  lucas_cert 349015842498299429 2 8 [2, 2, 87253960624574857]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_87253960624574857])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3557709492053072381 : Nat.Prime 3557709492053072381 :=
  lucas_cert 3557709492053072381 2 8 [2, 2, 5, 177885474602653619]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_5, pr_177885474602653619])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_5247337801401282373 : Nat.Prime 5247337801401282373 :=
  lucas_cert 5247337801401282373 2 8 [2, 2, 3, 857, 510242882283283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_857, pr_510242882283283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_6463880250649967813 : Nat.Prime 6463880250649967813 :=
  lucas_cert 6463880250649967813 2 8 [2, 2, 251, 15199, 423588903197]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_251, pr_15199, pr_423588903197])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_7115418984106144763 : Nat.Prime 7115418984106144763 :=
  lucas_cert 7115418984106144763 2 8 [2, 3557709492053072381]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [pr_2, pr_3557709492053072381])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_13611693099103616849 : Nat.Prime 13611693099103616849 :=
  lucas_cert 13611693099103616849 3 8 [2, 2, 2, 2, 59, 61, 1076237, 219635431]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_59, pr_61, pr_1076237, pr_219635431])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_157552196128597543991 : Nat.Prime 157552196128597543991 :=
  lucas_cert 157552196128597543991 7 9 [2, 5, 23, 547, 1252302647870579]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_547, pr_1252302647870579])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_456945734769415462321 : Nat.Prime 456945734769415462321 :=
  lucas_cert 456945734769415462321 17 9 [2, 2, 2, 2, 3, 5, 36383, 52330499451371]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_3, pr_5, pr_36383, pr_52330499451371])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4565508951414453792719 : Nat.Prime 4565508951414453792719 :=
  lucas_cert 4565508951414453792719 7 9 [2, 19, 251, 557, 859363067697923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_19, pr_251, pr_557, pr_859363067697923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59673743661762502510397 : Nat.Prime 59673743661762502510397 :=
  lucas_cert 59673743661762502510397 2 10 [2, 2, 2634617281, 5662467950479]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2634617281, pr_5662467950479])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84163674336698854450433 : Nat.Prime 84163674336698854450433 :=
  lucas_cert 84163674336698854450433 3 10 [2, 2, 2, 2, 2, 2, 2, 2, 11, 31, 193, 281, 541, 52301, 628289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_11, pr_31, pr_193, pr_281, pr_541, pr_52301, pr_628289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_149598766252073398003417 : Nat.Prime 149598766252073398003417 :=
  lucas_cert 149598766252073398003417 5 10 [2, 2, 2, 3, 3, 32561, 63811327735324723]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_32561, pr_63811327735324723])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_880159299174238072690039 : Nat.Prime 880159299174238072690039 :=
  lucas_cert 880159299174238072690039 6 10 [2, 3, 13, 829, 13611693099103616849]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_13, pr_829, pr_13611693099103616849])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2850346656494970285120739 : Nat.Prime 2850346656494970285120739 :=
  lucas_cert 2850346656494970285120739 3 11 [2, 3, 19, 50543, 448057, 488827, 2258621]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_19, pr_50543, pr_448057, pr_488827, pr_2258621])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10046741081401450227172411 : Nat.Prime 10046741081401450227172411 :=
  lucas_cert 10046741081401450227172411 2 11 [2, 3, 3, 3, 5, 13, 107, 6997, 3823159720535329]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_5, pr_13, pr_107, pr_6997, pr_3823159720535329])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_154896098297026958737482653 : Nat.Prime 154896098297026958737482653 :=
  lucas_cert 154896098297026958737482653 2 11 [2, 2, 7, 97, 1894346371, 30105879737707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_97, pr_1894346371, pr_30105879737707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_252481503403478532216243337 : Nat.Prime 252481503403478532216243337 :=
  lucas_cert 252481503403478532216243337 5 11 [2, 2, 2, 3, 7, 127, 457, 18087871, 1431571068133]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_127, pr_457, pr_18087871, pr_1431571068133])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_11514895455487400649824422273 : Nat.Prime 11514895455487400649824422273 :=
  lucas_cert 11514895455487400649824422273 11 12 [2, 2, 2, 2, 2, 2, 2, 3, 31, 41, 61, 547, 1795847, 393728388727]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_31, pr_41, pr_61, pr_547, pr_1795847, pr_393728388727])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_41558456785505078782801866611 : Nat.Prime 41558456785505078782801866611 :=
  lucas_cert 41558456785505078782801866611 2 12 [2, 5, 7, 13, 2677, 3517, 104967547, 46210666477]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_13, pr_2677, pr_3517, pr_104967547, pr_46210666477])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1888337354794721839509771697561 : Nat.Prime 1888337354794721839509771697561 :=
  lucas_cert 1888337354794721839509771697561 11 13 [2, 2, 2, 3, 3, 5, 7, 5009, 149598766252073398003417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_5, pr_7, pr_5009, pr_149598766252073398003417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_29174036663424565305526910360923 : Nat.Prime 29174036663424565305526910360923 :=
  lucas_cert 29174036663424565305526910360923 2 14 [2, 3, 3, 3, 13, 41558456785505078782801866611]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_3, pr_13, pr_41558456785505078782801866611])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77146448294831869472151022106713 : Nat.Prime 77146448294831869472151022106713 :=
  lucas_cert 77146448294831869472151022106713 5 14 [2, 2, 2, 3, 17, 541, 5857, 59673743661762502510397]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_17, pr_541, pr_5857, pr_59673743661762502510397])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_22053236096920219270632521586535711 : Nat.Prime 22053236096920219270632521586535711 :=
  lucas_cert 22053236096920219270632521586535711 3 15 [2, 3, 5, 13, 557, 115343, 880159299174238072690039]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_13, pr_557, pr_115343, pr_880159299174238072690039])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_45439475697097533648429742239473681 : Nat.Prime 45439475697097533648429742239473681 :=
  lucas_cert 45439475697097533648429742239473681 3 15 [2, 2, 2, 2, 5, 59, 79, 19819, 15153584819, 405758008071401]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_5, pr_59, pr_79, pr_19819, pr_15153584819, pr_405758008071401])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_904106555381898703253733254107256591 : Nat.Prime 904106555381898703253733254107256591 :=
  lucas_cert 904106555381898703253733254107256591 13 15 [2, 5, 113, 541, 141132227, 3608703773, 2903798532113]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_113, pr_541, pr_141132227, pr_3608703773, pr_2903798532113])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_901912542742250747662095103224539896393 : Nat.Prime 901912542742250747662095103224539896393 :=
  lucas_cert 901912542742250747662095103224539896393 5 17 [2, 2, 2, 3, 541, 2381, 29174036663424565305526910360923]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_541, pr_2381, pr_29174036663424565305526910360923])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_4229304166249988350063009244458710010907 : Nat.Prime 4229304166249988350063009244458710010907 :=
  lucas_cert 4229304166249988350063009244458710010907 2 17 [2, 22205633, 208406441821, 456945734769415462321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_22205633, pr_208406441821, pr_456945734769415462321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_125156986715637850566652881102275438051678362816897 : Nat.Prime 125156986715637850566652881102275438051678362816897 :=
  lucas_cert 125156986715637850566652881102275438051678362816897 10 21 [2, 2, 2, 2, 2, 2, 2, 3, 401, 5247337801401282373, 154896098297026958737482653]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_401, pr_5247337801401282373, pr_154896098297026958737482653])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_500627946862551402266611524409101752206713451267589 : Nat.Prime 500627946862551402266611524409101752206713451267589 :=
  lucas_cert 500627946862551402266611524409101752206713451267589 2 22 [2, 2, 125156986715637850566652881102275438051678362816897]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_125156986715637850566652881102275438051678362816897])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_100705076277028140414573036353559088974376377685400737 : Nat.Prime 100705076277028140414573036353559088974376377685400737 :=
  lucas_cert 100705076277028140414573036353559088974376377685400737 11 23 [2, 2, 2, 2, 2, 3, 397, 541, 22709, 104717, 317748752101072147, 6463880250649967813]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_397, pr_541, pr_22709, pr_104717, pr_317748752101072147, pr_6463880250649967813])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_38271433963051326851742890548418547056155687147593745222711511 : Nat.Prime 38271433963051326851742890548418547056155687147593745222711511 :=
  lucas_cert 38271433963051326851742890548418547056155687147593745222711511 7 26 [2, 5, 7, 347338207, 448904321, 349015842498299429, 10046741081401450227172411]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_347338207, pr_448904321, pr_349015842498299429, pr_10046741081401450227172411])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_10716053308512354031685977018044324116046579329896485731827592231 : Nat.Prime 10716053308512354031685977018044324116046579329896485731827592231 :=
  lucas_cert 10716053308512354031685977018044324116046579329896485731827592231 19 27 [2, 5, 23, 5683, 22247, 87134270253143, 4229304166249988350063009244458710010907]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_23, pr_5683, pr_22247, pr_87134270253143, pr_4229304166249988350063009244458710010907])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3098783295240262028366484646862949653901947886376701667487997615514531 : Nat.Prime 3098783295240262028366484646862949653901947886376701667487997615514531 :=
  lucas_cert 3098783295240262028366484646862949653901947886376701667487997615514531 2 29 [2, 3, 5, 7, 13, 3473238616505149, 7192181298960769, 45439475697097533648429742239473681]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_7, pr_13, pr_3473238616505149, pr_7192181298960769, pr_45439475697097533648429742239473681])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3913112911835820709255943886069525362580351752909309688547154382752707879 : Nat.Prime 3913112911835820709255943886069525362580351752909309688547154382752707879 :=
  lucas_cert 3913112911835820709255943886069525362580351752909309688547154382752707879 3 31 [2, 3, 101, 109, 113, 541, 72121954292903, 7115418984106144763, 1888337354794721839509771697561]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_101, pr_109, pr_113, pr_541, pr_72121954292903, pr_7115418984106144763, pr_1888337354794721839509771697561])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_63725217520100446091019213316114800470054259870518161822841838235099774015887061706672583915057828311 : Nat.Prime 63725217520100446091019213316114800470054259870518161822841838235099774015887061706672583915057828311 :=
  lucas_cert 63725217520100446091019213316114800470054259870518161822841838235099774015887061706672583915057828311 7 42 [2, 5, 7, 191, 433, 557, 647, 2850346656494970285120739, 10716053308512354031685977018044324116046579329896485731827592231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_7, pr_191, pr_433, pr_557, pr_647, pr_2850346656494970285120739, pr_10716053308512354031685977018044324116046579329896485731827592231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_59165306173164227270203203752376159905939976264502161618069421419888741039266600083639328279241529254087680364431153 : Nat.Prime 59165306173164227270203203752376159905939976264502161618069421419888741039266600083639328279241529254087680364431153 :=
  lucas_cert 59165306173164227270203203752376159905939976264502161618069421419888741039266600083639328279241529254087680364431153 3 49 [2, 2, 2, 2, 193, 500627946862551402266611524409101752206713451267589, 38271433963051326851742890548418547056155687147593745222711511]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_193, pr_500627946862551402266611524409101752206713451267589, pr_38271433963051326851742890548418547056155687147593745222711511])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3094370432032805355177230433270065636934209000089709476056046201975893944504526523646181882472019182454441940262575164313583 : Nat.Prime 3094370432032805355177230433270065636934209000089709476056046201975893944504526523646181882472019182454441940262575164313583 :=
  lucas_cert 3094370432032805355177230433270065636934209000089709476056046201975893944504526523646181882472019182454441940262575164313583 3 52 [2, 3, 3, 11, 547, 907290523, 40248772304887, 252481503403478532216243337, 3098783295240262028366484646862949653901947886376701667487997615514531]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_11, pr_547, pr_907290523, pr_40248772304887, pr_252481503403478532216243337, pr_3098783295240262028366484646862949653901947886376701667487997615514531])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_8694045087301330951920827992548062284112111129027602435936948477573651173572655999557979923042550606860504633923810675548859 : Nat.Prime 8694045087301330951920827992548062284112111129027602435936948477573651173572655999557979923042550606860504633923810675548859 :=
  lucas_cert 8694045087301330951920827992548062284112111129027602435936948477573651173572655999557979923042550606860504633923810675548859 10 52 [2, 3, 547, 44773, 59165306173164227270203203752376159905939976264502161618069421419888741039266600083639328279241529254087680364431153]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_547, pr_44773, pr_59165306173164227270203203752376159905939976264502161618069421419888741039266600083639328279241529254087680364431153])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227 : Nat.Prime 282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227 := EcppK0.prime_P

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  · exact key [3, 86561, 59199467, 396588707, 4312790327, 512917469041, 6115209994009, 301118908380643, 84163674336698854450433, 77146448294831869472151022106713, 904106555381898703253733254107256591, 901912542742250747662095103224539896393, 100705076277028140414573036353559088974376377685400737, 3913112911835820709255943886069525362580351752909309688547154382752707879]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_86561, pr_59199467, pr_396588707, pr_4312790327, pr_512917469041, pr_6115209994009, pr_301118908380643, pr_84163674336698854450433, pr_77146448294831869472151022106713, pr_904106555381898703253733254107256591, pr_901912542742250747662095103224539896393, pr_100705076277028140414573036353559088974376377685400737, pr_3913112911835820709255943886069525362580351752909309688547154382752707879])
      (by decide +kernel)
  · exact key [3, 5471, 1533926272849, 172720604638150729, 157552196128597543991, 11514895455487400649824422273, 3094370432032805355177230433270065636934209000089709476056046201975893944504526523646181882472019182454441940262575164313583, 8694045087301330951920827992548062284112111129027602435936948477573651173572655999557979923042550606860504633923810675548859]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_5471, pr_1533926272849, pr_172720604638150729, pr_157552196128597543991, pr_11514895455487400649824422273, pr_3094370432032805355177230433270065636934209000089709476056046201975893944504526523646181882472019182454441940262575164313583, pr_8694045087301330951920827992548062284112111129027602435936948477573651173572655999557979923042550606860504633923810675548859])
      (by decide +kernel)
  · exact key [3, 3343, 4457, 124769, 21993703, 4565508951414453792719, 22053236096920219270632521586535711, 63725217520100446091019213316114800470054259870518161822841838235099774015887061706672583915057828311, 282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_3343, pr_4457, pr_124769, pr_21993703, pr_4565508951414453792719, pr_22053236096920219270632521586535711, pr_63725217520100446091019213316114800470054259870518161822841838235099774015887061706672583915057828311, pr_282772389478631490595364724399462092186501348562627650967135220434189407857157380221801989783773525998779150124067212406250974718782725601626594238084722774227])
      (by decide +kernel)
