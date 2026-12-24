import OMAReductions.R_oeis_a295741_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A295741, indices 1 through 100. The Pocklington verifier and short-curve bounds
are adapted from the Apache-2.0 formalization in the accepted proof
OeisA38771.conjecture2.R1.H1.R1.H4 (open-math-agents); the Pocklington
argument was originally contributed there by LostBee. The elliptic helpers
originate with Kim Morrison, copyright 2026 Lean FRO, LLC (Apache 2.0),
https://github.com/kim-em/hex-dev (commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854).
The Jacobian replay below uses the homogeneous formulas proved in Mathlib.
-/
namespace Hex.ECPP

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n
/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1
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
  letI : Fact p.Prime := ⟨prime⟩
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
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)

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
end Hex.ECPP

namespace PrimorialPock

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PrimorialPock

namespace A283Jac

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

structure Triple where
  x : ℤ
  y : ℤ
  z : ℤ

def view (p : ℕ) (P : Triple) : Fin 3 → ZMod p := ![P.x, P.y, P.z]

-- These homogeneous formulas reduce each output coordinate modulo the candidate.
def twice (n a : ℤ) (P : Triple) : Triple :=
  let x := P.x
  let y := P.y
  let z := P.z
  let v := 2*y
  let u := -(3*x*x+a*z^4)
  let X := (u*u-2*x*v*v) % n
  ⟨X, (u*(X-x*v*v)-y*v^3) % n, z*v % n⟩

def plusSeed (n a b c e : ℤ) (P : Triple) : Triple :=
  let x := P.x
  let y := P.y
  let z := P.z
  let X := x*c^2*z^2-2*y*e*z+x^2*c+a*c*z^4+a*x*z^2+2*b*z^4
  let Y := -y*c^3*z^3+2*y*e^2*z^3-3*x^2*c*e*z^2+3*x*y*c^2*z+x^3*e-2*y^2*e
          -a*c*e*z^6-a*x*e*z^4+a*y*c*z^3+a*x*y*z-2*b*e*z^6+2*b*y*z^3
  ⟨X % n, (-Y) % n, (x-c*z^2) % n⟩

theorem reduce_cast {n p : ℕ} (hp : p ∣ n) (a : ℤ) :
    ((a % (n : ℤ) : ℤ) : ZMod p) = (a : ZMod p) := by
  have h : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hp
  have hh := congrArg (fun z : ℤ => (z : ZMod p)) (Int.emod_add_mul_ediv a n)
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, h, zero_mul, add_zero] using hh

abbrev W (p a b : ℕ) := Hex.ECPP.shortCurve p a b

theorem twice_view {n p : ℕ} (hp : p ∣ n) (a b : ℕ) (P : Triple) :
    view p (twice n a P) = (W p a b).toJacobian.dblXYZ (view p P) := by
  ext i
  fin_cases i <;>
    simp [view, twice, Jacobian.dblXYZ, Jacobian.dblX, Jacobian.dblY,
      Jacobian.negDblY, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY, W,
      Hex.ECPP.shortCurve, reduce_cast hp] <;> ring

theorem plus_view {n p : ℕ} (hp : p ∣ n) (a b c e : ℕ) (P : Triple) :
    view p (plusSeed n a b c e P) =
      (W p a b).toJacobian.addXYZ (view p P) ![(c : ZMod p), (e : ZMod p), 1] := by
  ext i
  fin_cases i <;>
    simp [view, plusSeed, Jacobian.addXYZ, Jacobian.addX, Jacobian.addY,
      Jacobian.negAddY, Jacobian.addZ, Jacobian.negY, W, Hex.ECPP.shortCurve,
      reduce_cast hp] <;> ring

end A283Jac

namespace A283Jac
open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

variable {F : Type} [Field F] [DecidableEq F]

def Good (C : Jacobian F) (P : Fin 3 → F) (S : C.toAffine.Point) : Prop :=
  P = ![0,0,0] ∨ C.Nonsingular P ∧ Jacobian.Point.toAffine C P = S

theorem zero_coordinates (P : Fin 3 → F) : (0 : F) • P = ![0,0,0] := by
  simp [Jacobian.smul_fin3]

theorem scale_zero (u : F) : u • (![0,0,0] : Fin 3 → F) = ![0,0,0] := by
  simp [Jacobian.smul_fin3]

theorem good_double {C : Jacobian F} {P : Fin 3 → F} {S : C.toAffine.Point}
    (h : Good C P S) : Good C (C.dblXYZ P) (S + S) := by
  rcases h with h | ⟨hn, hs⟩
  · left
    subst P
    simpa only [zero_coordinates, zero_pow (by decide : 4 ≠ 0)] using C.dblXYZ_smul (![0,0,0] : Fin 3 → F) 0
  · right
    rw [← C.add_self P]
    exact ⟨C.nonsingular_add hn hn, by rw [Jacobian.Point.toAffine_add hn hn, hs]⟩

theorem good_add {C : Jacobian F} {P Q : Fin 3 → F} {U V : C.toAffine.Point}
    (h : Good C P U) (hn : C.Nonsingular Q) (hs : Jacobian.Point.toAffine C Q = V) :
    Good C (C.addXYZ P Q) (U+V) := by
  rcases h with hz | ⟨hP, hU⟩
  · left
    subst P
    simpa only [zero_coordinates, one_smul, zero_mul, zero_pow (by decide : 2 ≠ 0)] using
      C.addXYZ_smul (![0,0,0] : Fin 3 → F) Q 0 1
  · by_cases he : P ≈ Q
    · left
      obtain ⟨u,hu⟩ := he
      change (u : F) • Q = P at hu
      subst P
      have eq := C.addXYZ_smul Q Q (u : F) 1
      rw [one_smul, C.addXYZ_self hn.1, scale_zero] at eq
      exact eq
    · right
      rw [← C.add_of_not_equiv he]
      exact ⟨C.nonsingular_add hP hn, by rw [Jacobian.Point.toAffine_add hP hn,hU,hs]⟩

def loop (n a b c e k : ℕ) : ℕ → Triple → Triple
  | 0, P => P
  | t+1, P =>
    let D := twice n a P
    loop n a b c e k t (bif k.testBit t then plusSeed n a b c e D else D)

def multiple (n a b c e k : ℕ) : Triple :=
  loop n a b c e k (k.log2+1) ⟨1,1,0⟩

theorem loop_good {p n a b c e k : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (V : (W p a b).toAffine.Point)
    (hn : (W p a b).toJacobian.Nonsingular ![(c : ZMod p), (e : ZMod p), 1])
    (hs : Jacobian.Point.toAffine (W p a b) ![(c : ZMod p), (e : ZMod p), 1] = V) :
    ∀ t (P : Triple) (U : (W p a b).toAffine.Point), Good (W p a b) (view p P) U →
      Good (W p a b) (view p (loop n a b c e k t P)) ((2^t) • U + (k % 2^t) • V)
  | 0, P, U, h => by simpa [loop,Nat.mod_one] using h
  | t+1, P, U, h => by
    have hd := good_double h
    rw [← twice_view hp a b P] at hd
    cases hb : k.testBit t with
    | false =>
      have hrec := loop_good (k:=k) hp V hn hs t _ (U+U) hd
      have eq : (2 ^ t) • (U+U) + (k % 2 ^ t) • V =
          (2 ^ (t+1)) • U + (k % 2 ^ (t+1)) • V := by
        rw [Hex.ECPP.bit_mod_succ]
        simp [hb,pow_succ,mul_nsmul,nsmul_add,two_nsmul]
      rw [←eq]
      simpa [loop,hb] using hrec
    | true =>
      have ha := good_add hd hn hs
      rw [← plus_view hp a b c e _] at ha
      have hrec := loop_good (k:=k) hp V hn hs t _ ((U+U)+V) ha
      have eq : (2 ^ t) • ((U+U)+V) + (k % 2 ^ t) • V =
          (2 ^ (t+1)) • U + (k % 2 ^ (t+1)) • V := by
        rw [Hex.ECPP.bit_mod_succ]
        simp [hb,pow_succ,mul_nsmul,nsmul_add,two_nsmul,add_nsmul]
        abel
      rw [←eq]
      simpa [loop,hb] using hrec

theorem multiple_good {p n a b c e : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (V : (W p a b).toAffine.Point)
    (hn : (W p a b).toJacobian.Nonsingular ![(c : ZMod p), (e : ZMod p), 1])
    (hs : Jacobian.Point.toAffine (W p a b) ![(c : ZMod p), (e : ZMod p), 1] = V) (k : ℕ) :
    Good (W p a b) (view p (multiple n a b c e k)) (k • V) := by
  have hi : Good (W p a b) (view p ⟨1,1,0⟩) 0 := by
    right
    simpa [view] using And.intro (Jacobian.nonsingular_zero (W':=W p a b)) (Jacobian.Point.toAffine_zero (W:=W p a b))
  have hr := loop_good (k:=k) hp V hn hs (k.log2+1) _ 0 hi
  simpa [multiple, Nat.mod_eq_of_lt (Nat.lt_log2_self (n := k))] using hr

end A283Jac

namespace A283Jac
open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

def check (n a b c e s q : ℕ) : Bool :=
  let d := 4*a*a*a+27*b*b
  let U := multiple n a b c e s
  let T := multiple n a b c e (s*q)
  3 < n && (n%6 == 1 || n%6 == 5) && Hex.ECPP.onCurve n a b c e &&
    d * Hex.ECPP.invCandidate n (d%n) % n == 1 && 2*Nat.sqrt n+1 < q &&
    Nat.gcd U.z.natAbs n == 1 && T.z == 0 && Nat.gcd T.x.natAbs n == 1

theorem coprime_nonzero {n p : ℕ} (hp : p ∣ n) (hprime : p.Prime)
    {z : ℤ} (hunit : Nat.gcd z.natAbs n = 1) : (z : ZMod p) ≠ 0 := by
  intro h
  have hz := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  have hboth := Nat.dvd_gcd hz hp
  rw [hunit] at hboth
  exact hprime.ne_one (Nat.dvd_one.mp hboth)

theorem sound {n a b c e s q : ℕ} (hq : q.Prime) (h : check n a b c e s q = true) :
    n.Prime := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn,hm⟩,hc⟩,hd⟩,hsize⟩,hU⟩,hTz⟩,hTx⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hsmall : p ≤ n.sqrt := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  letI : Fact p.Prime := ⟨hp⟩
  have h3 := Hex.ECPP.prime_divisor_gt_three hp hdvd hm
  letI : (W p a b).toAffine.IsElliptic := Hex.ECPP.shortCurve_elliptic hp h3 hdvd hd
  have hc' : (W p a b).toAffine.Equation (c : ZMod p) (e : ZMod p) :=
    Hex.ECPP.onCurve_reduced hdvd hc
  let P : Fin 3 → ZMod p := ![c,e,1]
  have hns : (W p a b).toJacobian.Nonsingular P :=
    (Jacobian.nonsingular_some ..).mpr (Affine.equation_iff_nonsingular.mp hc')
  let V := Jacobian.Point.toAffine (W p a b) P
  have hu := multiple_good hdvd V hns rfl s
  have ht := multiple_good hdvd V hns rfl (s*q)
  let U := multiple n a b c e s
  let T := multiple n a b c e (s*q)
  have uz : view p U 2 ≠ 0 := coprime_nonzero hdvd hp hU
  have tx : view p T 0 ≠ 0 := coprime_nonzero hdvd hp hTx
  have tz : view p T 2 = 0 := by
    change (T.z : ZMod p) = 0
    change T.z = 0 at hTz
    rw [hTz,Int.cast_zero]
  have hu' : s • V ≠ 0 := by
    rcases hu with bad | ⟨hnU,he⟩
    · exact (uz (congrFun bad 2)).elim
    · rw [← he, Jacobian.Point.toAffine_of_Z_ne_zero hnU uz]
      exact Affine.Point.some_ne_zero _
  have ht' : (s*q) • V = 0 := by
    rcases ht with bad | ⟨_,he⟩
    · exact (tx (congrFun bad 0)).elim
    · exact he.symm.trans (Jacobian.Point.toAffine_of_Z_eq_zero tz)
  have hz : q • (s • V) = 0 := by rw [← mul_smul, Nat.mul_comm, ht']
  have hl := Hex.ECPP.prime_order_le_card hq hu' hz
  have bound : q ≤ 2*p+1 := hl.trans (Hex.ECPP.card_short_le p a b)
  omega

theorem step {n q : ℕ} (a c e s : ℕ) (hq : q.Prime)
    (h : check n a (Hex.ECPP.modSub n (e*e) (c*c*c+a*c)) c e s q = true) : n.Prime :=
  sound hq h

end A283Jac

namespace PrimorialCertificates
/- Each Pocklington row certifies part of the multiplicative group order.
Each elliptic row verifies a point of previously certified prime order.
The divisor witnesses form a literal table; primorials and prime indices are checked below.
The numeric witnesses were generated using PARI/GP and are replayed in the Lean kernel. -/

private theorem base2 : Nat.Prime 2 := by norm_num1
private theorem base3 : Nat.Prime 3 := by norm_num1
private theorem base5 : Nat.Prime 5 := by norm_num1
private theorem base7 : Nat.Prime 7 := by norm_num1
private theorem base11 : Nat.Prime 11 := by norm_num1
private theorem base13 : Nat.Prime 13 := by norm_num1
private theorem base17 : Nat.Prime 17 := by norm_num1
private theorem base19 : Nat.Prime 19 := by norm_num1
private theorem base23 : Nat.Prime 23 := by norm_num1
private theorem base29 : Nat.Prime 29 := by norm_num1
private theorem base31 : Nat.Prime 31 := by norm_num1
private theorem base37 : Nat.Prime 37 := by norm_num1
private theorem base41 : Nat.Prime 41 := by norm_num1
private theorem base43 : Nat.Prime 43 := by norm_num1
private theorem base47 : Nat.Prime 47 := by norm_num1
private theorem base53 : Nat.Prime 53 := by norm_num1
private theorem base59 : Nat.Prime 59 := by norm_num1
private theorem base61 : Nat.Prime 61 := by norm_num1
private theorem base67 : Nat.Prime 67 := by norm_num1
private theorem base71 : Nat.Prime 71 := by norm_num1
private theorem base73 : Nat.Prime 73 := by norm_num1
private theorem base79 : Nat.Prime 79 := by norm_num1
private theorem base83 : Nat.Prime 83 := by norm_num1
private theorem base89 : Nat.Prime 89 := by norm_num1
private theorem base97 : Nat.Prime 97 := by norm_num1
private theorem base101 : Nat.Prime 101 := by norm_num1
private theorem base103 : Nat.Prime 103 := by norm_num1
private theorem base107 : Nat.Prime 107 := by norm_num1
private theorem base109 : Nat.Prime 109 := by norm_num1
private theorem base113 : Nat.Prime 113 := by norm_num1
private theorem base127 : Nat.Prime 127 := by norm_num1
private theorem base131 : Nat.Prime 131 := by norm_num1
private theorem base137 : Nat.Prime 137 := by norm_num1
private theorem base139 : Nat.Prime 139 := by norm_num1
private theorem base149 : Nat.Prime 149 := by norm_num1
private theorem base151 : Nat.Prime 151 := by norm_num1
private theorem base157 : Nat.Prime 157 := by norm_num1
private theorem base163 : Nat.Prime 163 := by norm_num1
private theorem base167 : Nat.Prime 167 := by norm_num1
private theorem base173 : Nat.Prime 173 := by norm_num1
private theorem base179 : Nat.Prime 179 := by norm_num1
private theorem base181 : Nat.Prime 181 := by norm_num1
private theorem base191 : Nat.Prime 191 := by norm_num1
private theorem base193 : Nat.Prime 193 := by norm_num1
private theorem base197 : Nat.Prime 197 := by norm_num1
private theorem base211 : Nat.Prime 211 := by norm_num1
private theorem base227 : Nat.Prime 227 := by norm_num1
private theorem base229 : Nat.Prime 229 := by norm_num1
private theorem base241 : Nat.Prime 241 := by norm_num1
private theorem base251 : Nat.Prime 251 := by norm_num1
private theorem base271 : Nat.Prime 271 := by norm_num1
private theorem base283 : Nat.Prime 283 := by norm_num1
private theorem base293 : Nat.Prime 293 := by norm_num1
private theorem base313 : Nat.Prime 313 := by norm_num1
private theorem base317 : Nat.Prime 317 := by norm_num1
private theorem base331 : Nat.Prime 331 := by norm_num1
private theorem base337 : Nat.Prime 337 := by norm_num1
private theorem base353 : Nat.Prime 353 := by norm_num1
private theorem base359 : Nat.Prime 359 := by norm_num1
private theorem base401 : Nat.Prime 401 := by norm_num1
private theorem base409 : Nat.Prime 409 := by norm_num1
private theorem base421 : Nat.Prime 421 := by norm_num1
private theorem base431 : Nat.Prime 431 := by norm_num1
private theorem base457 : Nat.Prime 457 := by norm_num1
private theorem base467 : Nat.Prime 467 := by norm_num1
private theorem base479 : Nat.Prime 479 := by norm_num1
private theorem base487 : Nat.Prime 487 := by norm_num1
private theorem base503 : Nat.Prime 503 := by norm_num1
private theorem base521 : Nat.Prime 521 := by norm_num1
private theorem base557 : Nat.Prime 557 := by norm_num1
private theorem base593 : Nat.Prime 593 := by norm_num1
private theorem base607 : Nat.Prime 607 := by norm_num1
private theorem base613 : Nat.Prime 613 := by norm_num1
private theorem base673 : Nat.Prime 673 := by norm_num1
private theorem base751 : Nat.Prime 751 := by norm_num1
private theorem base773 : Nat.Prime 773 := by norm_num1
private theorem base797 : Nat.Prime 797 := by norm_num1
private theorem base811 : Nat.Prime 811 := by norm_num1
private theorem base839 : Nat.Prime 839 := by norm_num1
private theorem base863 : Nat.Prime 863 := by norm_num1
private theorem base947 : Nat.Prime 947 := by norm_num1
private theorem base953 : Nat.Prime 953 := by norm_num1
private theorem base971 : Nat.Prime 971 := by norm_num1
private theorem base1093 : Nat.Prime 1093 := by norm_num1
private theorem base1097 : Nat.Prime 1097 := by norm_num1
private theorem base1109 : Nat.Prime 1109 := by norm_num1
private theorem base1201 : Nat.Prime 1201 := by norm_num1
private theorem base1249 : Nat.Prime 1249 := by norm_num1
private theorem base1259 : Nat.Prime 1259 := by norm_num1
private theorem base1409 : Nat.Prime 1409 := by norm_num1
private theorem base1451 : Nat.Prime 1451 := by norm_num1
private theorem base1481 : Nat.Prime 1481 := by norm_num1
private theorem base1493 : Nat.Prime 1493 := by norm_num1
private theorem base1621 : Nat.Prime 1621 := by norm_num1
private theorem base1637 : Nat.Prime 1637 := by norm_num1
private theorem base1747 : Nat.Prime 1747 := by norm_num1
private theorem base1777 : Nat.Prime 1777 := by norm_num1
private theorem base1861 : Nat.Prime 1861 := by norm_num1
private theorem base1877 : Nat.Prime 1877 := by norm_num1
private theorem base1907 : Nat.Prime 1907 := by norm_num1
private theorem base1931 : Nat.Prime 1931 := by norm_num1
private theorem base2017 : Nat.Prime 2017 := by norm_num1
private theorem base2081 : Nat.Prime 2081 := by norm_num1
private theorem base2113 : Nat.Prime 2113 := by norm_num1
private theorem base2251 : Nat.Prime 2251 := by norm_num1
private theorem base2287 : Nat.Prime 2287 := by norm_num1
private theorem base2293 : Nat.Prime 2293 := by norm_num1
private theorem base2309 : Nat.Prime 2309 := by norm_num1
private theorem base2467 : Nat.Prime 2467 := by norm_num1
private theorem base2579 : Nat.Prime 2579 := by norm_num1
private theorem base2657 : Nat.Prime 2657 := by norm_num1
private theorem base2677 : Nat.Prime 2677 := by norm_num1
private theorem base2789 : Nat.Prime 2789 := by norm_num1
private theorem base2897 : Nat.Prime 2897 := by norm_num1
private theorem base2917 : Nat.Prime 2917 := by norm_num1
private theorem base3037 : Nat.Prime 3037 := by norm_num1
private theorem base3079 : Nat.Prime 3079 := by norm_num1
private theorem base3191 : Nat.Prime 3191 := by norm_num1
private theorem base3373 : Nat.Prime 3373 := by norm_num1
private theorem base3457 : Nat.Prime 3457 := by norm_num1
private theorem base3463 : Nat.Prime 3463 := by norm_num1
private theorem base3469 : Nat.Prime 3469 := by norm_num1
private theorem base3491 : Nat.Prime 3491 := by norm_num1
private theorem base3593 : Nat.Prime 3593 := by norm_num1
private theorem base3607 : Nat.Prime 3607 := by norm_num1
private theorem base3727 : Nat.Prime 3727 := by norm_num1
private theorem base3823 : Nat.Prime 3823 := by norm_num1
private theorem base4027 : Nat.Prime 4027 := by norm_num1
private theorem base4447 : Nat.Prime 4447 := by norm_num1
private theorem base4597 : Nat.Prime 4597 := by norm_num1
private theorem base4831 : Nat.Prime 4831 := by norm_num1
private theorem base4967 : Nat.Prime 4967 := by norm_num1
private theorem base4987 : Nat.Prime 4987 := by norm_num1
private theorem base5209 : Nat.Prime 5209 := by norm_num1
private theorem base5323 : Nat.Prime 5323 := by norm_num1
private theorem base5393 : Nat.Prime 5393 := by norm_num1
private theorem base5431 : Nat.Prime 5431 := by norm_num1
private theorem base5519 : Nat.Prime 5519 := by norm_num1
private theorem base5581 : Nat.Prime 5581 := by norm_num1
private theorem base6163 : Nat.Prime 6163 := by norm_num1
private theorem base6569 : Nat.Prime 6569 := by norm_num1
private theorem base6791 : Nat.Prime 6791 := by norm_num1
private theorem base7057 : Nat.Prime 7057 := by norm_num1
private theorem base7307 : Nat.Prime 7307 := by norm_num1
private theorem base7559 : Nat.Prime 7559 := by norm_num1
private theorem base7561 : Nat.Prime 7561 := by norm_num1
private theorem base7741 : Nat.Prime 7741 := by norm_num1
private theorem base8161 : Nat.Prime 8161 := by norm_num1
private theorem base9397 : Nat.Prime 9397 := by norm_num1
private theorem base9439 : Nat.Prime 9439 := by norm_num1
private theorem base9587 : Nat.Prime 9587 := by norm_num1
private theorem base10271 : Nat.Prime 10271 := by norm_num1
private theorem base10651 : Nat.Prime 10651 := by norm_num1
private theorem base10831 : Nat.Prime 10831 := by norm_num1
private theorem base10993 : Nat.Prime 10993 := by norm_num1
private theorem base11287 : Nat.Prime 11287 := by norm_num1
private theorem base11969 : Nat.Prime 11969 := by norm_num1
private theorem base12107 : Nat.Prime 12107 := by norm_num1
private theorem base12821 : Nat.Prime 12821 := by norm_num1
private theorem base12893 : Nat.Prime 12893 := by norm_num1
private theorem base12979 : Nat.Prime 12979 := by norm_num1
private theorem base14401 : Nat.Prime 14401 := by norm_num1
private theorem base15073 : Nat.Prime 15073 := by norm_num1
private theorem base16057 : Nat.Prime 16057 := by norm_num1
private theorem base16141 : Nat.Prime 16141 := by norm_num1
private theorem base16333 : Nat.Prime 16333 := by norm_num1
private theorem base16529 : Nat.Prime 16529 := by norm_num1
private theorem base16561 : Nat.Prime 16561 := by norm_num1
private theorem base16901 : Nat.Prime 16901 := by norm_num1
private theorem base18307 : Nat.Prime 18307 := by norm_num1
private theorem base18743 : Nat.Prime 18743 := by norm_num1
private theorem base18749 : Nat.Prime 18749 := by norm_num1
private theorem base19441 : Nat.Prime 19441 := by norm_num1
private theorem base19469 : Nat.Prime 19469 := by norm_num1
private theorem base19963 : Nat.Prime 19963 := by norm_num1
private theorem base21023 : Nat.Prime 21023 := by norm_num1
private theorem base21701 : Nat.Prime 21701 := by norm_num1
private theorem base22027 : Nat.Prime 22027 := by norm_num1
private theorem base22787 : Nat.Prime 22787 := by norm_num1
private theorem base23627 : Nat.Prime 23627 := by norm_num1
private theorem base23663 : Nat.Prime 23663 := by norm_num1
private theorem base24781 : Nat.Prime 24781 := by norm_num1
private theorem base25903 : Nat.Prime 25903 := by norm_num1
private theorem base27919 : Nat.Prime 27919 := by norm_num1
private theorem base29501 : Nat.Prime 29501 := by norm_num1
private theorem base29663 : Nat.Prime 29663 := by norm_num1
private theorem base30097 : Nat.Prime 30097 := by norm_num1
private theorem base30203 : Nat.Prime 30203 := by norm_num1
private theorem base30529 : Nat.Prime 30529 := by norm_num1
private theorem base32833 : Nat.Prime 32833 := by norm_num1
private theorem base33329 : Nat.Prime 33329 := by norm_num1
private theorem base34729 : Nat.Prime 34729 := by norm_num1
private theorem base36749 : Nat.Prime 36749 := by norm_num1
private theorem base37447 : Nat.Prime 37447 := by norm_num1
private theorem base39157 : Nat.Prime 39157 := by norm_num1
private theorem base39857 : Nat.Prime 39857 := by norm_num1
private theorem base40037 : Nat.Prime 40037 := by norm_num1
private theorem base40543 : Nat.Prime 40543 := by norm_num1
private theorem base40993 : Nat.Prime 40993 := by norm_num1
private theorem base41113 : Nat.Prime 41113 := by norm_num1
private theorem base41117 : Nat.Prime 41117 := by norm_num1
private theorem base42101 : Nat.Prime 42101 := by norm_num1
private theorem base42461 : Nat.Prime 42461 := by norm_num1
private theorem base42677 : Nat.Prime 42677 := by norm_num1
private theorem base44927 : Nat.Prime 44927 := by norm_num1
private theorem base45869 : Nat.Prime 45869 := by norm_num1
private theorem base46103 : Nat.Prime 46103 := by norm_num1
private theorem base46993 : Nat.Prime 46993 := by norm_num1
private theorem base50021 : Nat.Prime 50021 := by norm_num1
private theorem base50101 : Nat.Prime 50101 := by norm_num1
private theorem base52177 : Nat.Prime 52177 := by norm_num1
private theorem base53899 : Nat.Prime 53899 := by norm_num1
private theorem base56041 : Nat.Prime 56041 := by norm_num1
private theorem base60509 : Nat.Prime 60509 := by norm_num1
private theorem base68111 : Nat.Prime 68111 := by norm_num1
private theorem base69439 : Nat.Prime 69439 := by norm_num1
private theorem base72101 : Nat.Prime 72101 := by norm_num1
private theorem base72503 : Nat.Prime 72503 := by norm_num1
private theorem base87293 : Nat.Prime 87293 := by norm_num1
private theorem base90127 : Nat.Prime 90127 := by norm_num1
private theorem base93497 : Nat.Prime 93497 := by norm_num1
private theorem base98669 : Nat.Prime 98669 := by norm_num1
private theorem base99409 : Nat.Prime 99409 := by norm_num1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1 : Nat.Prime 3 := by
  exact base3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness2 : Nat.Prime 5 := by
  exact base5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness3 : Nat.Prime 13 := by
  exact base13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness4 : Nat.Prime 31 := by
  exact base31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness5 : Nat.Prime 97 := by
  exact base97

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness6 : Nat.Prime 353 := by
  exact base353

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness7 : Nat.Prime 2917 := by
  exact base2917

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness8 : Nat.Prime 0xa021 := by
  exact base40993

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness9 : Nat.Prime 0x8b651 := by
  exact PrimorialPock.pock_of _ 61 7 20 [(13, 1), (5, 1), (3, 2), (2, 4)] ⟨base13, base5, base3, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness10 : Nat.Prime 0x19b55001 := by
  exact PrimorialPock.pock_of _ 307 3 29 [(7, 3), (2, 12)] ⟨base7, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness11 : Nat.Prime 0x2eb2563693 := by
  exact PrimorialPock.pock_of _ 0x5fe9f 3 38 [(17, 1), (13, 1), (11, 1), (7, 1), (5, 1), (3, 1), (2, 1)] ⟨base17, base13, base11, base7, base5, base3, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness12 : Nat.Prime 0x83a3d8457 := by
  exact PrimorialPock.pock_of _ 0x23bd2 3 36 [(19, 1), (11, 2), (7, 1), (5, 1), (3, 1)] ⟨base19, base11, base7, base5, base3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness13 : Nat.Prime 0x345b58ed23 := by
  exact PrimorialPock.pock_of _ 0x266d2 2 38 [(103, 1), (97, 1), (13, 1), (11, 1)] ⟨base103, base97, base13, base11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness14 : Nat.Prime 0x85817a697e1 := by
  exact PrimorialPock.pock_of _ 0x8a857 7 44 [(197, 1), (19, 1), (5, 1), (3, 3), (2, 5)] ⟨base197, base19, base5, base3, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness15 : Nat.Prime 0x1838d925619e9 := by
  exact PrimorialPock.pock_of _ 0x33eb38 2 49 [(83, 2), (53, 1), (7, 3)] ⟨base83, base53, base7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness16 : Nat.Prime 0x1d6a6737b31c53d := by
  exact PrimorialPock.pock_of _ 0x1052f111 2 57 [(211, 1), (131, 1), (7, 1), (5, 4), (2, 2)] ⟨base211, base131, base7, base5, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness17 : Nat.Prime 0xd5418adcf3900a9 := by
  exact PrimorialPock.pock_of _ 0x9168887 10 60 [(839, 1), (67, 1), (29, 1), (23, 1), (7, 1), (3, 1), (2, 3)] ⟨base839, base67, base29, base23, base7, base3, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness18 : Nat.Prime 0x2141a6251560d4275 := by
  exact PrimorialPock.pock_of _ 0x1143b2415 2 66 [(3079, 1), (353, 1), (173, 1), (11, 1), (2, 2)] ⟨base3079, base353, base173, base11, base2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness19 : Nat.Prime 0xfd925b4726efce0e04b := by
  exact PrimorialPock.pock_of _ 0x177b676f62 2 76 [(2897, 1), (2467, 1), (163, 1), (13, 1), (7, 2)] ⟨base2897, base2467, base163, base13, base7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness20 : Nat.Prime 0x1a7482c07a017ecd5099 := by
  exact PrimorialPock.pock_of _ 0x359133ca88 5 77 [(5581, 1), (283, 1), (47, 1), (19, 1), (11, 1), (7, 1), (5, 1)] ⟨base5581, base283, base47, base19, base11, base7, base5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness21 : Nat.Prime 0xa3d8896238413a1c57a7d := by
  have h1 : Nat.Prime 0x17e86d3 := PrimorialPock.pock_of _ 558 2 25 [(0xaf7f, 1)] ⟨base44927, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x8f728f21 := PrimorialPock.pock_of _ 96 2 32 [(0x17e86d3, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x34ac108e1f := PrimorialPock.pock_of _ 94 2 38 [(0x8f728f21, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x23d388c2aad5f := PrimorialPock.pock_of _ 2786 2 50 [(0x34ac108e1f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x492c65b04 2 84 [(0x23d388c2aad5f, 1)] ⟨h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness22 : Nat.Prime 0x2fbb8fe5b398b7e1c0fbfd7 := by
  exact PrimorialPock.pock_of _ 0x1e838f64656 2 90 [(0x2af1, 1), (1409, 1), (1259, 1), (337, 1), (67, 1)] ⟨base10993, base1409, base1259, base337, base67, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness23 : Nat.Prime 0x99d20071120788cf03f31689 := by
  have h1 : Nat.Prime 0x2cf09 := PrimorialPock.pock_of _ 56 2 18 [(173, 1), (19, 1)] ⟨base173, base19, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc1cd6d1 := PrimorialPock.pock_of _ 1104 2 28 [(0x2cf09, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4f102b10b3fe2d := PrimorialPock.pock_of _ 0x686fe6c 2 55 [(0xc1cd6d1, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1da61026437f50f := PrimorialPock.pock_of _ 6 2 57 [(0x4f102b10b3fe2d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xc1a49979e8d7889f81 := PrimorialPock.pock_of _ 0x6880 2 72 [(0x1da61026437f50f, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xcb5a88 2 96 [(0xc1a49979e8d7889f81, 1)] ⟨h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness24 : Nat.Prime 0x3a071d9224fe343a2e3123bd1d := by
  have h1 : Nat.Prime 0x2611f93 := PrimorialPock.pock_of _ 2046 2 26 [(179, 1), (109, 1)] ⟨base179, base109, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x62477 := PrimorialPock.pock_of _ 50 2 19 [(97, 1), (83, 1)] ⟨base97, base83, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3123b9 := PrimorialPock.pock_of _ 8 2 22 [(0x62477, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x89c29c0960d9c3f := PrimorialPock.pock_of _ 4826 2 60 [(0x2611f93, 1), (0x3123b9, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1472e32964605315b := PrimorialPock.pock_of _ 38 2 65 [(0x89c29c0960d9c3f, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x2d67474614 2 102 [(0x1472e32964605315b, 1)] ⟨h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness25 : Nat.Prime 0xeb22aa86298d03bea9037a44c41 := by
  have h1 : Nat.Prime 0x10bcfd := PrimorialPock.pock_of _ 756 2 21 [(1451, 1)] ⟨base1451, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x8369c2d27 := PrimorialPock.pock_of _ 0x7d9e 2 36 [(0x10bcfd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xc5ca01a1a911f4d := PrimorialPock.pock_of _ 0x1814dd4 2 60 [(0x8369c2d27, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x32d7ebfa134323ac6bc7c3 := PrimorialPock.pock_of _ 0x41ce9ca 2 86 [(0xc5ca01a1a911f4d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x49fec0 2 108 [(0x32d7ebfa134323ac6bc7c3, 1)] ⟨h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness26 : Nat.Prime 0x4ef97aa97360b74947eb9e63575bf := by
  have h1 : Nat.Prime 0x1aa86433d3 := PrimorialPock.pock_of _ 0x11e86 2 37 [(4987, 1), (313, 1)] ⟨base4987, base313, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x307b71 := PrimorialPock.pock_of _ 1232 2 22 [(2579, 1)] ⟨base2579, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1e99b7cab077b4e0c1d0005 := PrimorialPock.pock_of _ 0x60fada2c 2 89 [(0x1aa86433d3, 1), (0x307b71, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x294b126 2 115 [(0x1e99b7cab077b4e0c1d0005, 1)] ⟨h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness27 : Nat.Prime 0x21713649daefa9b5e2f673b6d321c7b := by
  have h1 : Nat.Prime 0x258a75 := PrimorialPock.pock_of _ 252 2 22 [(751, 1), (13, 1)] ⟨base751, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xce79839 := PrimorialPock.pock_of _ 88 2 28 [(0x258a75, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xae5866f115b := PrimorialPock.pock_of _ 0xd82a 2 44 [(0xce79839, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4202aadb := PrimorialPock.pock_of _ 78 2 31 [(9587, 1), (1481, 1)] ⟨base9587, base1481, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5051857a90e6ea7f693f261 := PrimorialPock.pock_of _ 0x1c960 2 91 [(0xae5866f115b, 1), (0x4202aadb, 1)] ⟨h3, h4, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x6a9742ba 2 122 [(0x5051857a90e6ea7f693f261, 1)] ⟨h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness28 : Nat.Prime 0x1150b86f946d4f962fdac09678683714f := by
  have h1 : Nat.Prime 0x48afdcb := PrimorialPock.pock_of _ 4722 2 27 [(0x3f0d, 1)] ⟨base16141, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x264c885655f8395 := PrimorialPock.pock_of _ 0x1d7a4 2 58 [(0x48afdcb, 1), (0x4937, 1)] ⟨h1, base18743, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1c2122b20de82dd2009aa50fb := PrimorialPock.pock_of _ 0xbc063aae92 2 97 [(0x264c885655f8395, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x9d953e8a 2 129 [(0x1c2122b20de82dd2009aa50fb, 1)] ⟨h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness29 : Nat.Prime 0x53ef90e58f51fb3c861519ad7043012559 := by
  have h1 : Nat.Prime 0xe15da6d := PrimorialPock.pock_of _ 28 2 28 [(4831, 1), (1747, 1)] ⟨base4831, base1747, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x638a2f378ab := PrimorialPock.pock_of _ 0x7112 2 43 [(0xe15da6d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x8d56b60b5d6ce9 := PrimorialPock.pock_of _ 5816 2 56 [(0x638a2f378ab, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x8508d7076dcde36e0914846b9 := PrimorialPock.pock_of _ 0xf0f58317df8 2 100 [(0x8d56b60b5d6ce9, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa184ca418 2 135 [(0x8508d7076dcde36e0914846b9, 1)] ⟨h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness30 : Nat.Prime 0x2094fd59346cd3e638002fcc5abec017908f := by
  have h1 : Nat.Prime 0xa17f35 := PrimorialPock.pock_of _ 2380 2 24 [(4447, 1)] ⟨base4447, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1a7edeb3 := PrimorialPock.pock_of _ 42 2 29 [(0xa17f35, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x184886dacdf := PrimorialPock.pock_of _ 3754 2 41 [(0x1a7edeb3, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x18cb5ea46d25610b := PrimorialPock.pock_of _ 0x105636 2 61 [(0x184886dacdf, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2c2d6429a79b92113e9a1a1621d189 := PrimorialPock.pock_of _ 0x1c82068e6767998 2 118 [(0x18cb5ea46d25610b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xbcce9e 2 142 [(0x2c2d6429a79b92113e9a1a1621d189, 1)] ⟨h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness31 : Nat.Prime 0xb35aa000d2f5261823407742ec83a7ceb3771 := by
  have h1 : Nat.Prime 0x2853e5f := PrimorialPock.pock_of _ 78 2 26 [(193, 1), (53, 2)] ⟨base193, base53, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x18c1a680bab491 := PrimorialPock.pock_of _ 5456 2 53 [(0x2853e5f, 1), (0x75fb, 1)] ⟨h1, base30203, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7d20c4a96a34d09c58259 := PrimorialPock.pock_of _ 0x50dea8d8 2 83 [(0x18c1a680bab491, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x7f348fed3a383112f09c2fa5 := PrimorialPock.pock_of _ 4164 2 95 [(0x7d20c4a96a34d09c58259, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x4098b116779088eb9e2f5031cb := PrimorialPock.pock_of _ 130 2 103 [(0x7f348fed3a383112f09c2fa5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x2c6caafdf850 2 148 [(0x4098b116779088eb9e2f5031cb, 1)] ⟨h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness32 : Nat.Prime 0x5b78a23c8490967a1d7da249858ccda7d340427 := by
  have h1 : Nat.Prime 0x266f724539 := PrimorialPock.pock_of _ 3544 2 38 [(0xa5dd, 1), (1097, 1)] ⟨base42461, base1097, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x19ad811dcedcfe505 := PrimorialPock.pock_of _ 0xab07124 2 65 [(0x266f724539, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x116d4f06f8eadfe105ab7 := PrimorialPock.pock_of _ 0xadbe 2 81 [(0x19ad811dcedcfe505, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x81c3f0aee2779f3d2a7b5c8e73d061c933 := PrimorialPock.pock_of _ 0x7723c44c51565e 2 136 [(0x116d4f06f8eadfe105ab7, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xb4742 2 155 [(0x81c3f0aee2779f3d2a7b5c8e73d061c933, 1)] ⟨h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness33 : Nat.Prime 0x2e592470a43b7d22fa29e11ddc56fea6d4a7bf679 := by
  have h1 : Nat.Prime 0xf22b7 := PrimorialPock.pock_of _ 486 2 20 [(157, 1), (13, 1)] ⟨base157, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x11070df := PrimorialPock.pock_of _ 18 2 25 [(0xf22b7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2ffd1 := PrimorialPock.pock_of _ 432 2 18 [(13, 1), (7, 1), (5, 1)] ⟨base13, base7, base5, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xbf83a3b0a7841 := PrimorialPock.pock_of _ 960 2 52 [(0x11070df, 1), (0x2ffd1, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x77b2464e68b28b := PrimorialPock.pock_of _ 10 2 55 [(0xbf83a3b0a7841, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xef648c9cd16517 := PrimorialPock.pock_of _ 2 2 56 [(0x77b2464e68b28b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x82eafce5c2834895 := PrimorialPock.pock_of _ 140 2 64 [(0xef648c9cd16517, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x105d5f9cb8506912b := PrimorialPock.pock_of _ 2 2 65 [(0x82eafce5c2834895, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x658037 := PrimorialPock.pock_of _ 158 2 23 [(0xa475, 1)] ⟨base42101, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x28b25 := PrimorialPock.pock_of _ 348 2 18 [(479, 1)] ⟨base479, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x2c8d8c9cef6e2c93 := PrimorialPock.pock_of _ 0x2c2da6 2 62 [(0x658037, 1), (0x28b25, 1)] ⟨h9, h10, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0xb09404b8fc666c8b6f22273723a4a6cdf := PrimorialPock.pock_of _ 62 2 132 [(0x105d5f9cb8506912b, 1), (0x2c8d8c9cef6e2c93, 1)] ⟨h8, h11, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x4331e088 2 162 [(0xb09404b8fc666c8b6f22273723a4a6cdf, 1)] ⟨h12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness34 : Nat.Prime 0x174c5b179935368d32ff31d26889077144c4d55ccc5 := by
  have h1 : Nat.Prime 0x7f8c7 := PrimorialPock.pock_of _ 294 2 19 [(1777, 1)] ⟨base1777, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x707a17c5 := PrimorialPock.pock_of _ 3612 2 31 [(0x7f8c7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x311f25977710a5c43 := PrimorialPock.pock_of _ 0x127ac2 2 66 [(0x707a17c5, 1), (0x60cd, 1)] ⟨h2, base24781, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2968a653 := PrimorialPock.pock_of _ 786 2 30 [(1109, 1), (797, 1)] ⟨base1109, base797, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x33287 := PrimorialPock.pock_of _ 34 2 18 [(6163, 1)] ⟨base6163, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x325bce5 := PrimorialPock.pock_of _ 252 2 26 [(0x33287, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x145d3924361d69d9 := PrimorialPock.pock_of _ 40 2 61 [(0x2968a653, 1), (0x325bce5, 1)] ⟨h4, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x255d923180d644739a5d5292fdefaf10531 := PrimorialPock.pock_of _ 2448 2 138 [(0x311f25977710a5c43, 1), (0x145d3924361d69d9, 1)] ⟨h3, h7, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x9f9f3804 2 169 [(0x255d923180d644739a5d5292fdefaf10531, 1)] ⟨h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness35 : Nat.Prime 0xc78ad569f6850d6de04e514a0d085c591c40c32a37c1 := by
  have h1 : Nat.Prime 0x1078ff61 := PrimorialPock.pock_of _ 0x3fe0 2 29 [(0x4205, 1)] ⟨base16901, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3dc5bdabd := PrimorialPock.pock_of _ 60 2 34 [(0x1078ff61, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x249e9 := PrimorialPock.pock_of _ 8 2 18 [(0x493d, 1)] ⟨base18749, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x30470ad9 := PrimorialPock.pock_of _ 5400 2 30 [(0x249e9, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x121aa4117 := PrimorialPock.pock_of _ 6 2 33 [(0x30470ad9, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x17f4b798919131a85d839223 := PrimorialPock.pock_of _ 0x57bdac6 2 93 [(0x3dc5bdabd, 1), (0x121aa4117, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x188264de5dde16580b3c9e4142ff := PrimorialPock.pock_of _ 0x105ea 2 109 [(0x17f4b798919131a85d839223, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x9994e476609797d4667d80ea7fed5314ef984f := PrimorialPock.pock_of _ 0x64428a7fdb2 2 152 [(0x188264de5dde16580b3c9e4142ff, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x14c9c40 2 176 [(0x9994e476609797d4667d80ea7fed5314ef984f, 1)] ⟨h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness36 : Nat.Prime 0x890252536af7c20cb6872c021dbcc48fb5efad4b2390bd := by
  have h1 : Nat.Prime 0x88d1b := PrimorialPock.pock_of _ 10 2 20 [(0xdae9, 1)] ⟨base56041, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2306feb8f := PrimorialPock.pock_of _ 0x418a 2 34 [(0x88d1b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2bc8be672d := PrimorialPock.pock_of _ 20 2 38 [(0x2306feb8f, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x67fcc4350ae1 := PrimorialPock.pock_of _ 608 2 47 [(0x2bc8be672d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x33fe621a85709 := PrimorialPock.pock_of _ 8 2 50 [(0x67fcc4350ae1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xa673b := PrimorialPock.pock_of _ 18 2 20 [(773, 1), (7, 2)] ⟨base773, base7, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xa045daa35b7d := PrimorialPock.pock_of _ 0xc1d4 2 48 [(0xa673b, 1), (5209, 1)] ⟨h6, base5209, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x6b1056f18185ff1a880dd2cc033 := PrimorialPock.pock_of _ 842 2 107 [(0x33fe621a85709, 1), (0xa045daa35b7d, 1)] ⟨h5, h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x2826209a90923fa9f3052f0c8133 := PrimorialPock.pock_of _ 6 2 110 [(0x6b1056f18185ff1a880dd2cc033, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x1f8bdc3efc1f4c172775c8c648ed4f337390ea93 := A283Jac.step 0 1 0xdede55c927b4f27ff1aea429e1956627d870667 0xc925c6889e21 h9 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x457d5d4 2 184 [(0x1f8bdc3efc1f4c172775c8c648ed4f337390ea93, 1)] ⟨h10, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness37 : Nat.Prime 0x48f1fae11894f889ace8183fdfbc1ea1931b628507012839 := by
  have h1 : Nat.Prime 0xa9877 := PrimorialPock.pock_of _ 10 2 20 [(0x10f3f, 1)] ⟨base69439, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xb41fe71 := PrimorialPock.pock_of _ 272 2 28 [(0xa9877, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x9c33aa5ff := PrimorialPock.pock_of _ 222 2 36 [(0xb41fe71, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xae428f := PrimorialPock.pock_of _ 166 2 24 [(773, 1), (89, 1)] ⟨base773, base89, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x11b2c287 := PrimorialPock.pock_of _ 26 2 29 [(0xae428f, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xb580b80640d41f128f8d := PrimorialPock.pock_of _ 0x10cec 2 80 [(0x9c33aa5ff, 1), (0x11b2c287, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x3c663ab10d302ebf4e3958e4574f926e8223b135 := PrimorialPock.pock_of _ 0x5530a5a9f81b574cff04 2 158 [(0xb580b80640d41f128f8d, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x10ae3ea10213a8c50ad734148d4274ff1a3523e7fedb9 := A283Jac.step 1 0 0x7a6e1e4fddfb2c59caf53672b37cfc95c4c36b0c57c4 0x46b34 h7 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x45f8 2 191 [(0x10ae3ea10213a8c50ad734148d4274ff1a3523e7fedb9, 1)] ⟨h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness38 : Nat.Prime 0xa95bcd346bc68b64ebe1c07c895c52ef84c69616302bc374a21 := by
  have h1 : Nat.Prime 0x4ff13 := PrimorialPock.pock_of _ 202 2 19 [(1621, 1)] ⟨base1621, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xf4bea6b41 := PrimorialPock.pock_of _ 0x30fc0 2 36 [(0x4ff13, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x802252f39706cf20f964b354c17b := PrimorialPock.pock_of _ 0x1125d024abef2 2 112 [(0xf4bea6b41, 1), (0x2f4b, 1), (0x2a4f, 1)] ⟨h2, base12107, base10831, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x40112979cb8367907cb259aa60bd9 := PrimorialPock.pock_of _ 8 2 115 [(0x802252f39706cf20f964b354c17b, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1785bfe1c6271aac768a7e45b9f6dfda0b3191b := PrimorialPock.pock_of _ 0x5dfdcb33aa 2 153 [(0x40112979cb8367907cb259aa60bd9, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x586c23e5e0f06ac2a0b26b8d219aef987cf25ccb3bb := A283Jac.step 1 2 0xd36ec982dd3e8b0670f4829a7029da4fb82b221f8f 0x3c252 h5 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1ea536c60 2 204 [(0x586c23e5e0f06ac2a0b26b8d219aef987cf25ccb3bb, 1)] ⟨h6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness39 : Nat.Prime 0x1876406177245f9ab830e76075796e402fdc52af84918cc95f57 := by
  have h1 : Nat.Prime 0xba681857 := PrimorialPock.pock_of _ 50 2 32 [(0xb791, 1), (11, 3)] ⟨base46993, base11, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x802790bbd1 := PrimorialPock.pock_of _ 176 2 40 [(0xba681857, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x103500edc08e7 := PrimorialPock.pock_of _ 518 2 49 [(0x802790bbd1, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x28f279d := PrimorialPock.pock_of _ 340 2 26 [(431, 1), (293, 1)] ⟨base431, base293, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x51e4f3b := PrimorialPock.pock_of _ 2 2 27 [(0x28f279d, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x3d6bb6c5 := PrimorialPock.pock_of _ 12 2 30 [(0x51e4f3b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xa4a5feb1975 := PrimorialPock.pock_of _ 0x2ae4 2 44 [(0x3d6bb6c5, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x3d36d8eee425f4289c09fd1812ffcecc2ce47 := PrimorialPock.pock_of _ 0x5df634a3671262 2 146 [(0x103500edc08e7, 1), (0xa4a5feb1975, 1)] ⟨h3, h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x5f9e0c1a269ec8c0eebc1a35faad53252c9f5273 := PrimorialPock.pock_of _ 6398 2 159 [(0x3d36d8eee425f4289c09fd1812ffcecc2ce47, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0xd94f91b034f2d1f05ef35825be2669f55b4b3cc9d4c2f := A283Jac.step 5 0 0x200ad16f41143ea404a9a7b8228e834cc8f329f431a8d 0x245d08 h9 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1cd128a 2 205 [(0xd94f91b034f2d1f05ef35825be2669f55b4b3cc9d4c2f, 1)] ⟨h10, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness40 : Nat.Prime 0x112241707be3aa997f0bc99fae0e2b8cd4fdb24e2f76bf08889a8d := by
  have h1 : Nat.Prime 0x13d0d2b := PrimorialPock.pock_of _ 1134 2 25 [(251, 1), (73, 1)] ⟨base251, base73, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x17926241dd03e65 := PrimorialPock.pock_of _ 0x3e6aac 2 57 [(0x13d0d2b, 1), (1249, 1)] ⟨h1, base1249, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x198b45 := PrimorialPock.pock_of _ 76 2 21 [(0x560b, 1)] ⟨base22027, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xca155aa2e05 := PrimorialPock.pock_of _ 0x406c 2 44 [(0x198b45, 1), (503, 1)] ⟨h3, base503, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x9a27e5e8dcf34cadd2424e9f6c207ef9186b8721 := PrimorialPock.pock_of _ 0x848e18c28d00820 2 160 [(0x17926241dd03e65, 1), (0xca155aa2e05, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x4d1f66968fce45ba11ac058c376f9da061fbf2106c35d39 := A283Jac.step 3 2 0x219eb2e0bef77fdf8f5f6a114e00d4a6d87b1a2a92fa084 0x8013047 h5 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x38dfaec 2 213 [(0x4d1f66968fce45ba11ac058c376f9da061fbf2106c35d39, 1)] ⟨h6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness41 : Nat.Prime 0x95e2e4cbb2a27c18b7bacf0d74d280247057a5cc78c6f8df1f6842f := by
  have h1 : Nat.Prime 0x5137a04acf := PrimorialPock.pock_of _ 1626 2 39 [(0x4091, 1), (0x32b3, 1)] ⟨base16529, base12979, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2f4f873f93d4f := PrimorialPock.pock_of _ 2386 2 50 [(0x5137a04acf, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x75aa34d := PrimorialPock.pock_of _ 3588 2 27 [(251, 1), (137, 1)] ⟨base251, base137, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1cdf1c9faa03 := PrimorialPock.pock_of _ 0x3ed0a 2 45 [(0x75aa34d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x439233cd1a6ddacd013a45130044b53 := PrimorialPock.pock_of _ 0xca9fe5a 2 123 [(0x2f4f873f93d4f, 1), (0x1cdf1c9faa03, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xddde13964a142bafc5e232050578ab0bb18d0164e7 := A283Jac.step 1 0 0x353d544d4f9156c4a40e0b0cd79b6c95a79d06aa11 0x348914b08094 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1011a59818d8c76d3e80ca3136debd57af570d0ccf5514a58b := A283Jac.step 0 1 0xb827df1652ae77c7e114da7a3dbf1b5ab7b1d01d33d7e564 0x128a7f81 h6 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x953e4a 2 220 [(0x1011a59818d8c76d3e80ca3136debd57af570d0ccf5514a58b, 1)] ⟨h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness42 : Nat.Prime 0x67cdc921162a5f2eb82a41da2aebdd0177aebfe34df03f7a3868b5eff := by
  have h1 : Nat.Prime 0x566ab := PrimorialPock.pock_of _ 14 2 19 [(193, 1), (131, 1)] ⟨base193, base131, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x403bceff2fd := PrimorialPock.pock_of _ 172 2 43 [(0x566ab, 1), (0x11b37, 1)] ⟨h1, base72503, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x988e0b9e118f := PrimorialPock.pock_of _ 38 2 48 [(0x403bceff2fd, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x184e91e5dd7832d7 := PrimorialPock.pock_of _ 0x28ca 2 61 [(0x988e0b9e118f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xbc38edc26fad9866479b2e7 := PrimorialPock.pock_of _ 0x7be5ad8a 2 92 [(0x184e91e5dd7832d7, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xfb117661251f128b03b7cc3073df3f5ff3f36b65 := PrimorialPock.pock_of _ 0x15579e842e390430fc 2 160 [(0xbc38edc26fad9866479b2e7, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2ee3393d5e234c00c1e82c9fe70cb52b05c3a04b7989107aed := A283Jac.step 4 1 0x2279b8bab2930451b7acdbd693f40068a0554f852fe326d54 0x2fcf0169c8 h6 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x236c1536 2 227 [(0x2ee3393d5e234c00c1e82c9fe70cb52b05c3a04b7989107aed, 1)] ⟨h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness43 : Nat.Prime 0x4607e440d977180db47324b3f4d58efe2fec6c121f5a2fcf7f107d6783f := by
  have h1 : Nat.Prime 0x2ac77b := PrimorialPock.pock_of _ 186 2 22 [(0x3ae1, 1)] ⟨base15073, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x99675313 := PrimorialPock.pock_of _ 918 2 32 [(0x2ac77b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3fcd1 := PrimorialPock.pock_of _ 16 2 18 [(0x3fcd, 1)] ⟨base16333, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x10bf9f442b0494773 := PrimorialPock.pock_of _ 0x7026 2 65 [(0x99675313, 1), (0x3fcd1, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x7360e812c327aeed9e2be7049f2ff := PrimorialPock.pock_of _ 0x6e38d851f158a 2 115 [(0x10bf9f442b0494773, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x12a646323a17109c821352ed811af61226359 := PrimorialPock.pock_of _ 0x296114a8 2 145 [(0x7360e812c327aeed9e2be7049f2ff, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x5cbaa1640cc000179c887ffa26742095899c540ee3d := A283Jac.step 6 2 0x1cf63b2c2b8eb29f036144e256367f821c215b8c970 0x4f8e1e2 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x7119bc684911ee8bad72aff2b41d25d8a2135e0805aa6100a5f := A283Jac.step 5 4 0x117ff9850c862a91af724e330aa73d046e8979f80d3fd85923e 0x1383d826c h7 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x9e834c82 2 235 [(0x7119bc684911ee8bad72aff2b41d25d8a2135e0805aa6100a5f, 1)] ⟨h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness44 : Nat.Prime 0x3452aa46465cd030e0ba52c27fd865696cc6b26a4c0c52cc5e802b95b427d := by
  have h1 : Nat.Prime 0x363efb := PrimorialPock.pock_of _ 1338 2 22 [(2657, 1)] ⟨base2657, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc4a44df := PrimorialPock.pock_of _ 58 2 28 [(0x363efb, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xac0fc433 := PrimorialPock.pock_of _ 14 2 32 [(0xc4a44df, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2334b := PrimorialPock.pock_of _ 2 2 18 [(0x119a5, 1)] ⟨base72101, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x906619f := PrimorialPock.pock_of _ 1050 2 28 [(0x2334b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x906619f1 := PrimorialPock.pock_of _ 16 2 32 [(0x906619f, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x17f1d10e857463256e9ab := PrimorialPock.pock_of _ 0x3f28e 2 81 [(0xac0fc433, 1), (0x906619f1, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x18c5ee6db50909014bbd91a7e7bc333eaa883db := PrimorialPock.pock_of _ 0x108dbcad6b486b7b58e 2 153 [(0x17f1d10e857463256e9ab, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x21f74130bc816d414e5dade95405510e686e3a10830f1c375 := A283Jac.step 0 3 0xc7bd71c937024118b9a4ed8e7f342dfa276fdd49fde513e2 0x15efeade7b4 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x87dd04c2f205b5053976b7a5477e0b92de8f7a34f13e568e0d := A283Jac.step 5 3 0x251a94db36653062726aef2fc6416e374edbe03d0b76aa0366 64 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x202f670f92ab833b4126302685c0ed3928ec82627a8d5bb369ad303 := A283Jac.step 0 1 0x6c1faef652d7fbbf5feee28076581f10ee6ab5eac7de140fb466d6 0x3ca51 h10 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1a02cd4 2 242 [(0x202f670f92ab833b4126302685c0ed3928ec82627a8d5bb369ad303, 1)] ⟨h11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness45 : Nat.Prime 0x2a0235801c27aa23d8c9d193d685514946ed877b378a383468782f89f54a9eb := by
  have h1 : Nat.Prime 0x14d46e5 := PrimorialPock.pock_of _ 548 2 25 [(0x9bb1, 1)] ⟨base39857, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x7b42b7ee82b := PrimorialPock.pock_of _ 0x5eae2 2 43 [(0x14d46e5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3b371d := PrimorialPock.pock_of _ 164 2 22 [(0x5c6f, 1)] ⟨base23663, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1634aaf := PrimorialPock.pock_of _ 6 2 25 [(0x3b371d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5236b8a1c4d7c975f701c6212982b5 := PrimorialPock.pock_of _ 0x7b07f74911ea4 2 119 [(0x7b42b7ee82b, 1), (0x1634aaf, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x26181eb6213dd4aa431d13c43711fc11e020ccaa527d := A283Jac.step 0 1 0x251d52f7c93731ccfb91cb22179d0b650785bd60ade 0x769e7c09ac3bfc h5 (by decide +kernel)
  have h7 : Nat.Prime 0x6d3df7d38f5bd8d04ca17407172e1de3f1f8d4abf2366fc940b3d57909 := A283Jac.step 3 1 2 0x2de2055b8e2cd72 h6 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x6271a 2 250 [(0x6d3df7d38f5bd8d04ca17407172e1de3f1f8d4abf2366fc940b3d57909, 1)] ⟨h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness46 : Nat.Prime 0x12f6e0f02675d3bfd755eead18b897793b5a29c6ee8e759c6495c51df7db9d28c69 := by
  have h1 : Nat.Prime 0x18d75 := PrimorialPock.pock_of _ 12 2 17 [(139, 1), (61, 1)] ⟨base139, base61, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1bf23b := PrimorialPock.pock_of _ 18 2 21 [(0x18d75, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x8f47eedacdc9 := PrimorialPock.pock_of _ 920 2 48 [(0x1bf23b, 1), (0x16d39, 1)] ⟨h2, base93497, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x61031 := PrimorialPock.pock_of _ 80 2 19 [(4967, 1)] ⟨base4967, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x26a7387 := PrimorialPock.pock_of _ 102 2 26 [(0x61031, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xb79a4c15 := PrimorialPock.pock_of _ 76 2 32 [(0x26a7387, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x92bbe91a97b187667b78995d := PrimorialPock.pock_of _ 0x16d8c 2 96 [(0x8f47eedacdc9, 1), (0xb79a4c15, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x2084340a55c2cfa17736b86eed141ff41b21f2b9 := A283Jac.step 7 1 0x361db66c7bf108d438b2c357f97ea626b802634 0x38bad93e94910862 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3731bf3c3383df0d75e41a0725d5aae0b92cdad16f6973419e95 := A283Jac.step 0 2 0x18407ed80e2a2239e0df672795c2670e2b7d9a224da9dff0a5b4 0x1b28abaf0b383 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2959e24adf4648a2a4aced3ca67842fdd91c5c74c75cec012118c738f6a0a61 := A283Jac.step 1 2 0x129b4d29a8e423efdbad058858dda6b13396ce23989c601829ae369258b679c 0xbfcb00c4410 h9 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x7568 2 265 [(0x2959e24adf4648a2a4aced3ca67842fdd91c5c74c75cec012118c738f6a0a61, 1)] ⟨h10, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness47 : Nat.Prime 0x15e31498a6da4c46e5fa5895230f2199b5ac6cc453120cdad4ee52a04e7a70feb85 := by
  have h1 : Nat.Prime 0x38c54619903ffb := PrimorialPock.pock_of _ 0x13cdae2 2 54 [(0x18451, 1), (7741, 1)] ⟨base99409, base7741, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x5ea97c7d := PrimorialPock.pock_of _ 316 2 31 [(0x3eb9, 1), (313, 1)] ⟨base16057, base313, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x26f44e496bdb4205fd17f2266545b264b7 := PrimorialPock.pock_of _ 0x1db0be7f9a8ea 2 134 [(0x38c54619903ffb, 1), (0x5ea97c7d, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x736c64065d61e25c65e966e779f92a26eec945aef71 := A283Jac.step 0 5 0x24659d8fa4ff2071f02abc4224d78a01b39ada717ea 0x2f68a1dbf3 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x3297b9772786e826f5712d669eb264abd8529e33a3ce01fe23 := A283Jac.step 0 2 0x9f5dd572d6d3d800c40a7b79d88a4d0c5a3911cb7572c7024 0x7035e74 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xa01a08968e1a167b67cb8b5797b84764ec816c8e01561c5d55319885b164f := A283Jac.step 1 0 0x210e4e5d7166c05ce79490a495489250f0e2d56d34cc382b482c6e32cc5be 0x32a1e3284727 h5 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x22ff3c 2 265 [(0xa01a08968e1a167b67cb8b5797b84764ec816c8e01561c5d55319885b164f, 1)] ⟨h6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness48 : Nat.Prime 0x105fea779802b52998d46dff5970300c6bcb89d7bddec64498ee94401b6018c72a26b := by
  have h1 : Nat.Prime 0x15a0b7 := PrimorialPock.pock_of _ 138 2 21 [(0x281f, 1)] ⟨base10271, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x82ff3 := PrimorialPock.pock_of _ 234 2 20 [(2293, 1)] ⟨base2293, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2c44b049ad5 := PrimorialPock.pock_of _ 4 2 42 [(0x15a0b7, 1), (0x82ff3, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xa935763 := PrimorialPock.pock_of _ 522 2 28 [(2251, 1), (151, 1)] ⟨base2251, base151, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x3f740c53 := PrimorialPock.pock_of _ 6 2 30 [(0xa935763, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2f206e8ab192dec9321acfaa8d := PrimorialPock.pock_of _ 0x44b82cb4 2 102 [(0x2c44b049ad5, 1), (0x3f740c53, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xc615c5a37ca2fc15db95046303fc397a99ad := PrimorialPock.pock_of _ 0x43407ea4b5c 2 144 [(0x2f206e8ab192dec9321acfaa8d, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x7ee3ec2fc096894b70ea57e7b9c0999af2ae438549 := A283Jac.step 7 1 0x11c5f2090ade9c49acd6947fe57264606dff69b7b3 0xa3fd62 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1c900e0a3fb9e2a79b4ac02dc7eaf129746ee8a6071f1 := A283Jac.step 3 1 2 922 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x19372c650c421a17f717fda7e83d97084333a8158b0141c9 := A283Jac.step 1 3 0x494ac6abfb2a39daf82e7e1a159ce47e8470b7af502b02f 3616 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x365f075c0b19639e99d6cc08faaa4c10bc061c8e3c2724dc15a8d7b669eed5 := A283Jac.step 4 10 0xe07554ca298cb1d4cc35f0d540354c7e59a5225db45b69d343b1f574e030c 0x228009eb7d37288 h10 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x4d191c2 2 273 [(0x365f075c0b19639e99d6cc08faaa4c10bc061c8e3c2724dc15a8d7b669eed5, 1)] ⟨h11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness49 : Nat.Prime 0xd57737d1a92bfdd216339d7f1dfc7a588520e51856271cdca0100f181aa871900f09f7 := by
  have h1 : Nat.Prime 0x1f499 := PrimorialPock.pock_of _ 8 2 17 [(193, 1), (83, 1)] ⟨base193, base83, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3dcca16d4f := PrimorialPock.pock_of _ 274 2 38 [(0x1f499, 1), (7559, 1)] ⟨h1, base7559, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x9d305d677ad5eafe7 := PrimorialPock.pock_of _ 0x28b2543a 2 68 [(0x3dcca16d4f, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x36ccd := PrimorialPock.pock_of _ 180 3 18 [(43, 1), (29, 1)] ⟨base43, base29, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x224003 := PrimorialPock.pock_of _ 10 2 22 [(0x36ccd, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x5eec68509 := PrimorialPock.pock_of _ 0x2c58 2 35 [(0x224003, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x95f4c16ebcec31 := PrimorialPock.pock_of _ 0x1946b0 2 56 [(0x5eec68509, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x4a574ca163febe76f1a6c25b969d2ec87fbaff := PrimorialPock.pock_of _ 0xceb0ff2 2 151 [(0x9d305d677ad5eafe7, 1), (0x95f4c16ebcec31, 1)] ⟨h3, h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x1d3eedd86c24fe0b39917881accfb5cde1a84a952a8df := A283Jac.step 0 3 0x1f4b82fc2c393977a5b94953945d46a5b5237575d01 0x64b5ead h8 (by decide +kernel)
  have h10 : Nat.Prime 0xc71125f81309280091432137a13332f0f97ada34117c6341c9f27 := A283Jac.step 0 4 0x3ad3632f01b8ce80333888686793dde868f12063c5e9369488f8b 0x6ce82bca1 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x19db2a3bd2df44de23c5b060f6012886da25c8fde701b705264d5dfa28bfb15 := A283Jac.step 1 1 0x67cc0876141f25c6928a8a274170c796426f994029cad2d0ed2736b00cd822 0x21403dcb88 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x4d917eb3789dce9a6b511122e2037990dcd66b7c23aace44e0b3ad9463d209b := A283Jac.step 2 0 0x167bf54e4be161a22fb7398e07f2839e1374897e5f7aeb1787aa0d0fcf3b5ef 3 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x67a05f43c322d2024b5e4ce499f0a4679b3b40a6d6be3a3c86eae970fb3d31fa3 := A283Jac.step 2 2 0x1948d8d6cb7de37d54e6f24e37d18869ecadfc1587ab725318303c3b40dced645 342 h12 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x20f592 2 280 [(0x67a05f43c322d2024b5e4ce499f0a4679b3b40a6d6be3a3c86eae970fb3d31fa3, 1)] ⟨h13, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness50 : Nat.Prime 0xd57ba9db72f05a1ff37476def425a6174f0b3f8b0c942201828b4309c57e2327763a5199 := by
  have h1 : Nat.Prime 0x5b769dd := PrimorialPock.pock_of _ 972 2 27 [(0x1816d, 1)] ⟨base98669, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4f00d5104b := PrimorialPock.pock_of _ 3538 2 39 [(0x5b769dd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x35b290d112fb := PrimorialPock.pock_of _ 174 2 46 [(0x4f00d5104b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x35b290d112fb1 := PrimorialPock.pock_of _ 16 2 50 [(0x35b290d112fb, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x75ee39cc6f3dbac065 := PrimorialPock.pock_of _ 0x2323a4 2 71 [(0x35b290d112fb1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x11f1a1 := PrimorialPock.pock_of _ 32 2 21 [(0x8f8d, 1)] ⟨base36749, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2d2a93a07 := PrimorialPock.pock_of _ 0x2846 2 34 [(0x11f1a1, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x5a552740f := PrimorialPock.pock_of _ 2 2 35 [(0x2d2a93a07, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x9f9bfd3f890ed := PrimorialPock.pock_of _ 0x1c454 2 52 [(0x5a552740f, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x7d2992d792ba5d9d := PrimorialPock.pock_of _ 3212 2 63 [(0x9f9bfd3f890ed, 1)] ⟨h9, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x3e94c96bc95d2ece9 := PrimorialPock.pock_of _ 8 2 66 [(0x7d2992d792ba5d9d, 1)] ⟨h10, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x7d2992d792ba5d9d3 := PrimorialPock.pock_of _ 2 2 67 [(0x3e94c96bc95d2ece9, 1)] ⟨h11, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x13c37f7b8c9482fe197112ecb85594fd1c9985 := PrimorialPock.pock_of _ 1404 2 149 [(0x75ee39cc6f3dbac065, 1), (0x7d2992d792ba5d9d3, 1)] ⟨h5, h12, trivial⟩ (by decide +kernel)
  have h14 : Nat.Prime 0x1df10701be328b2dff73dc8a41c6a93741aa85f73fc9d := A283Jac.step 8 1 3 0x183d596a h13 (by decide +kernel)
  have h15 : Nat.Prime 0x26bb3d409566e0d5ab5646a103c47f3c4ba3c4d0c0c47347389 := A283Jac.step 0 1 0xc85139557901332ce143e4e3683ff9e071fba22b0cb8930af5 0x14b2751 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x11424882ee28e05069277ea675588ec3bd1bf2946f6300fa92670d2e52f := A283Jac.step 0 2 0x4060018af8742407e2a5c0c9f2f9a3605ea07ee90029b643b685f24913 0x72133081 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x74d1644c357f2c4843be127d2ec32839e9ee69b1db61f0dc57fbc30d24fe71 := A283Jac.step 6 1 0x1708819b4a282f66550248d104cfaf9f08899874cb925a4e6c5ae11f79b221 0x6c4c h16 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1d3d6136718 2 288 [(0x74d1644c357f2c4843be127d2ec32839e9ee69b1db61f0dc57fbc30d24fe71, 1)] ⟨h17, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness51 : Nat.Prime 0xad461159cbf25b1d3a0f962342c103fe387fe27d713350d9ed68608e1c1320cf86a35d9b4f := by
  have h1 : Nat.Prime 0x387577 := PrimorialPock.pock_of _ 1014 2 22 [(89, 1), (41, 1)] ⟨base89, base41, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xcca9cf7 := PrimorialPock.pock_of _ 58 2 28 [(0x387577, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x50befed731 := PrimorialPock.pock_of _ 1616 2 39 [(0xcca9cf7, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xc5aa238ff681ad5c1b1 := PrimorialPock.pock_of _ 0x272aead0b0 2 76 [(0x50befed731, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x47f544cb993cdf32e60f0e6bf914752089 := PrimorialPock.pock_of _ 0x5d31cf9f3220308 2 135 [(0xc5aa238ff681ad5c1b1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2f38f5259c8ff27966f9e176db756cdd59e9 := PrimorialPock.pock_of _ 168 2 142 [(0x47f544cb993cdf32e60f0e6bf914752089, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x126baa090285c7051e0fbc08fad7eaad17028698889 := A283Jac.step 0 1 0x3472e74eefa9fb610d49db7a11f2e6902c7a064763 0x63dc4d7 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x14f08871331ade52ea15842f334635b6a13f1750e0c6465cd0878329 := A283Jac.step 0 1 0x6214ab11d7e7818c9a73e0041db132d48279841e203654f8d46a5e4 0x12302125435fb1 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3ed1995399509af8be408c8d99d39a12c59d45d6a664e669426ccad7 := A283Jac.step 0 2 0x794b5c38aab93f372f2c9dae2c7cb2105b0ec568ea7c81d91d29c4e 3 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1084537dc8ebb999aa1d9d04e55f93f99a062e360d860d2b2c06c9f976e7a99a0ff9a9 := A283Jac.step 7 1 0x67502ac1de3ef2e1a709bec2fc3aca09a8b45338dd3752c9e2cf298882497c88fd291 0x434f585bdb2ff9 h9 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa7d9e 2 296 [(0x1084537dc8ebb999aa1d9d04e55f93f99a062e360d860d2b2c06c9f976e7a99a0ff9a9, 1)] ⟨h10, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness52 : Nat.Prime 0x96a6e79bd35f053f90b4ae8abd847dba52cd57d5cf9fafe5b26f06438a39cd32655e62ba574d := by
  have h1 : Nat.Prime 0x13f68785 := PrimorialPock.pock_of _ 28 2 29 [(7307, 1), (1637, 1)] ⟨base7307, base1637, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc7e3a1 := PrimorialPock.pock_of _ 32 2 24 [(2287, 1), (179, 1)] ⟨base2287, base179, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x947fdb31c3289dce7 := PrimorialPock.pock_of _ 0x986e 2 68 [(0x13f68785, 1), (0xc7e3a1, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x7312937aaf9a9948d80b := PrimorialPock.pock_of _ 3174 2 79 [(0x947fdb31c3289dce7, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1408935059fab6e960b841112365 := PrimorialPock.pock_of _ 0x2c9174ac 2 109 [(0x7312937aaf9a9948d80b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2e685f145839677b61824387ead95319edc0d0a1 := PrimorialPock.pock_of _ 0x251067b2e9420 2 158 [(0x1408935059fab6e960b841112365, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xb9a17c5160e59ded86090e1fab654c67b7034285 := PrimorialPock.pock_of _ 4 2 160 [(0x2e685f145839677b61824387ead95319edc0d0a1, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x17bd0be7522442481665d9e6f3cce312dd6981797a21c7 := A283Jac.step 3 1 0x52d6e1b8c00b3cda2ecaaa6174d5288a9a482bee89e76 0x20bcbe h7 (by decide +kernel)
  have h9 : Nat.Prime 0xd595410f2d7f6168a86aeabd7143c54433924350d20efa88ea4f5 := A283Jac.step 0 3 0x62ed32fec945dac658f4a6a4ca6e90d6797de9c6094cc68a2f13d 0x8ff51ae4 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2245ef8450693d641d7b9daef32326fe3278110ee855446edda5abbe2f5 := A283Jac.step 2 3 0x836551054c12b7afa341e2313b6ca8152e298f2f60c1f1309228a5bdff 0x29146a h9 (by decide +kernel)
  have h11 : Nat.Prime 0x95cb903770e4b764349af4368da3f2adf1110737f6f1d85085359c1de76334cb3f139 := A283Jac.step 1 3 0x233960bec2746da2cb50a58afce43777682adf723b313eb6820865d76b2a0107ab12c 0x45ee1235d90 h10 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x10176dac 2 304 [(0x95cb903770e4b764349af4368da3f2adf1110737f6f1d85085359c1de76334cb3f139, 1)] ⟨h11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness53 : Nat.Prime 0x9320599a9b1279b90846521608e78e2bad705768c2f39ecc142b98b1a89fd4b84f37bf5e0565d9 := by
  have h1 : Nat.Prime 0x76a05 := PrimorialPock.pock_of _ 108 2 19 [(409, 1), (11, 1)] ⟨base409, base11, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xcfa7600b := PrimorialPock.pock_of _ 7170 2 32 [(0x76a05, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1ad72b88e3e36f9ab9 := PrimorialPock.pock_of _ 0x6ca0f8 2 69 [(0xcfa7600b, 1), (0x4dfb, 1)] ⟨h2, base19963, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6c4709 := PrimorialPock.pock_of _ 136 2 23 [(0xcbd1, 1)] ⟨base52177, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x8553d := PrimorialPock.pock_of _ 204 2 20 [(2677, 1)] ⟨base2677, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x5ba3135bc7c3 := PrimorialPock.pock_of _ 26 2 47 [(0x6c4709, 1), (0x8553d, 1)] ⟨h4, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x28b18a966a08e4ea5ee7ed1a3fc3bab6aaad := PrimorialPock.pock_of _ 0x43c4904 2 142 [(0x1ad72b88e3e36f9ab9, 1), (0x5ba3135bc7c3, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x4ae964fe9d7f3b16db8cad2c9c207e9f3319efac8e9 := A283Jac.step 0 1 0x9494f4c1d704b8c6e1f43b584970a8f606472d1256 0x1d7439a7 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x2dbda27ab78abfc464ee5579efb20838f949e217e31f341 := A283Jac.step 1 5 0x11df5b7b990b5f4b19e156bba002729625632fe0573988c 0x9c50 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x9f6dc808711de3f646f5fa5c3ee4c3d915a73ce04581668f951b3 := A283Jac.step 0 2 0x149859407719248935e78fb851114cf79f011fae996ef69af3943 0x37c48e3 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x36b1c6c3ea03691481822a522811f581a0618506ed221c0c9d45e030b6f45 := A283Jac.step 0 2 0x19a8f71a8814b389757fa93581cbd160a50c943808ea1c077e00a8874c605 0x57d31a2d h10 (by decide +kernel)
  have h12 : Nat.Prime 0x17c2f303a7cd4197b2ff9e5196e93059d6802e48c132f7304230383b4a4f554531722f1 := A283Jac.step 0 1 0x6ab6712da3a4366c4ae9d95bbc28d2067bf83099b40cffbe9a0db7d3eb9c8ad3746f25 0x6f378ab759 h11 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x63119358 2 312 [(0x17c2f303a7cd4197b2ff9e5196e93059d6802e48c132f7304230383b4a4f554531722f1, 1)] ⟨h12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness54 : Nat.Prime 0x87795cfd7c23c9d0364e956cace4a5adf553fc1f277083e3d69dcf73335b0ef87e20d173489eaa01 := by
  have h1 : Nat.Prime 0x24e33 := PrimorialPock.pock_of _ 290 2 18 [(521, 1)] ⟨base521, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x21241d3 := PrimorialPock.pock_of _ 230 2 26 [(0x24e33, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x99d73e2502f := PrimorialPock.pock_of _ 0x4a45a 2 44 [(0x21241d3, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xcfb33946b81747 := PrimorialPock.pock_of _ 5530 2 56 [(0x99d73e2502f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x6e4eacb := PrimorialPock.pock_of _ 530 2 27 [(953, 1), (229, 1)] ⟨base953, base229, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2a89abf7af2a895c27a7e00326293 := PrimorialPock.pock_of _ 0x79adafda 2 114 [(0xcfb33946b81747, 1), (0x6e4eacb, 1)] ⟨h4, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x6cfb777531e71aaafa19390c1164c5db := PrimorialPock.pock_of _ 0x28fe 2 127 [(0x2a89abf7af2a895c27a7e00326293, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xeea020d5e4b647dd21cc6c5ef1e41cefd2a401f639f604f := A283Jac.step 0 2 0x2e43675537b060ab6a2358c42eceec14f769f0ab3c38a86 0x2308859190079b9d h7 (by decide +kernel)
  have h9 : Nat.Prime 0x10ec5da785379cc1e32c54177b1b62c4e265f1abaa09c0f43e8c2d := A283Jac.step 0 4 0x1e56ffc86d989d2b38b0e3110d709aae57cce06e23ecf7a05681e 0x1227cf0 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x158d4105c88f8284bfa8d89266871d877eb9122af0b0e31924389c20da9d5 := A283Jac.step 0 3 0x523708661621e5d3a4a775d472bbdbe9c054a5b8f5ec3ab05778e5f56e62 0x14603e2c h9 (by decide +kernel)
  have h11 : Nat.Prime 0x4f043e307ab66583bd9127b5087c0754f749e359ec25359c99d15db463be11c23fb6f := A283Jac.step 1 0 0x697fdb2795208277d3577c087f57f287052ddef5dcd14363bd74d92d7f8789484558 0x3aa969c84 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x4f043e307ab66583bd9127b5087c0754f745b06b07371e186b72dbc4ecca11435983881 := A283Jac.step 1 3 0x1bcc9b78810cf8733ecaf1964912a73ff34100ccd3fb36d90109727f4c28f5b6326579 256 h11 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1b6e99aa00 2 320 [(0x4f043e307ab66583bd9127b5087c0754f745b06b07371e186b72dbc4ecca11435983881, 1)] ⟨h12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness55 : Nat.Prime 0x7a363bccceaa1c8013abdf5547e5a0b2c2ba1fd15d0b56ecffe6d8a8888c9ac3495d9b94e7939b46b1 := by
  have h1 : Nat.Prime 0xca1cb := PrimorialPock.pock_of _ 150 2 20 [(5519, 1)] ⟨base5519, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x290dd3d := PrimorialPock.pock_of _ 52 2 26 [(0xca1cb, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3cc95679e5a15 := PrimorialPock.pock_of _ 0x17b0ba4 2 50 [(0x290dd3d, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x401c59349030227 := PrimorialPock.pock_of _ 270 2 59 [(0x3cc95679e5a15, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xa84d97b1b475da10ccfe39 := PrimorialPock.pock_of _ 0x2a00cb08 2 88 [(0x401c59349030227, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x115af0527d21df1a97837f14b7 := PrimorialPock.pock_of _ 6758 2 101 [(0xa84d97b1b475da10ccfe39, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x3e2cec60e294480a5ff0499585fc76f := PrimorialPock.pock_of _ 0x395202 2 122 [(0x115af0527d21df1a97837f14b7, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xd34cab514203ecd3420a9a122557fc33b := PrimorialPock.pock_of _ 870 2 132 [(0x3e2cec60e294480a5ff0499585fc76f, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x1818fafa0ca8ff123e3b188b7ac7a3522348965baf := A283Jac.step 0 1 0x7371b3d58054b21b1571948c72073805419a28266 0x1d3207fd9 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2886982b1bbf5f4df09d45f13d7e49f3678dbb24d39abc5f19 := A283Jac.step 0 1 0x3f27720c350f90b17836f9af3e4883936b6692b6ad36b66dc 0x1ae863ac0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xe922a153ef172cb64d60ab988f68ad406a7a01d5ef5ae6c5f06c2d7 := A283Jac.step 3 0 0x309506d439886e25771f10181bb8d5aa01532e33dc23b9b587cacbb 0x5c0b56 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x58ceae3b3ea1316b006f507c4ab102b3d13994899cbaaf8e9fd3f28c30ec5 := A283Jac.step 7 1 0x1e941381949576444252c51787f399abf61c30ff9fc0da96ecc99a87e7ed8 0x618462 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3d2bee7ebd1856971ca4e74c179393a5f4799df51121b0650df5dbc751ee9a1f03af := A283Jac.step 0 1 0x1ac786941c4d665cd4416d6a38eafaf2214c29b1687fe0b1ed4678480a1efe61b183 0xb05603b h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2f78874a557855d7e0371b89bc215b8733c6133481a7e8dc0bb63c51190c72341cc9edba18105b := A283Jac.step 0 1 0x492dd3eb21ef19df6e3659b9d53475f95134ff1d441c735c9654264831e6ac1a41c10a5f9c795 0xc6a9b33b35 h13 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x29310 2 327 [(0x2f78874a557855d7e0371b89bc215b8733c6133481a7e8dc0bb63c51190c72341cc9edba18105b, 1)] ⟨h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness56 : Nat.Prime 0x60ab5a93e2fca9a4ef2cdfa9d6ee7c14dff412f69cce6403434b987faa732f0b51c39763ac09fe9504ceeb := by
  have h1 : Nat.Prime 0x19fdc293 := PrimorialPock.pock_of _ 0x3222 2 29 [(557, 1), (61, 1)] ⟨base557, base61, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x79ab9d23ec0390b := PrimorialPock.pock_of _ 0x38e2e 2 59 [(0x19fdc293, 1), (5393, 1)] ⟨h1, base5393, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5293319d9caaeadaf303d34c97937 := PrimorialPock.pock_of _ 0xadbdd3ed7ec962 2 115 [(0x79ab9d23ec0390b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3c6a1af0492fc28d392c212b26e7882eb68d5 := PrimorialPock.pock_of _ 0xbb4c37cc 2 146 [(0x5293319d9caaeadaf303d34c97937, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2bcf23878ac738b0a7421b3435f31ffd587f53ff48cd39 := A283Jac.step 5 0 0x3589e81c31b1aa7b4f4a932ae794a1df4f7694bf0ac0c 0xb9a2f9a80 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x20db5aa5a8156a847d71946784877a7b9a95ac86fee9b17 := A283Jac.step 3 0 0xd824b49966b58346c47b747b2f5153a9046fe87d2789db 12 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x6837f6b30eb8eb2db6a5182d1d5a5589c3766f8c1f7fe823401c3c64d := A283Jac.step 0 1 0x1a808e495bfdeba7d2b621b538a5330dbf156808573530441a662c9f2 0x32c018ebf94 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x634714a267ce57785c67227a2e25da64c110ddf33010a370ebff068ea5bbbc1 := A283Jac.step 0 1 0x2a9d37dd8c4edc142eb9ca4c5a5ca87e7026a6842283470ae51944d93d365c7 0xf3dcf9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1fda8f2bd30fa39e94415f1edce129166d26447270c05438ac443f8a71aca932490f := A283Jac.step 0 1 0x952506d386f2b70683eefc98aab177584223f89eaffc7e81dafdf9fac46908b3713 0x52239 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x7800351696fe8b8addb2148f9aa4fe96cbf012aae24dacd8475862d1012cfcd22b49073274f := A283Jac.step 0 2 0xcceebbd0ac3be9722b8b8756b123fbd1d3cc76d815480bb8b2118138baa27c0bab054e4301 0x3c46a0bc h9 (by decide +kernel)
  have h11 : Nat.Prime 0x375db07e6d286f27d0eb32a6858c920a5915c2cab191946a4b8287c0418d4660cfa6e7d497be035 := A283Jac.step 4 0 0xeb0f0f4827310ddfb635e25fdb2475656078e0c74ba414f1bc1cffea7f2e4031b57ece50e06ea5 0x761d h10 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1befa482 2 343 [(0x375db07e6d286f27d0eb32a6858c920a5915c2cab191946a4b8287c0418d4660cfa6e7d497be035, 1)] ⟨h11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness57 : Nat.Prime 0x3bf04e034204a6444ddd2e8e0c3eddae7ea1b91e47cf7676c4085b0d9d12c663516e26a50e54a901c2e452323 := by
  have h1 : Nat.Prime 0x186cb := PrimorialPock.pock_of _ 2 2 17 [(0xc365, 1)] ⟨base50021, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x30d97 := PrimorialPock.pock_of _ 2 2 18 [(0x186cb, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x494629 := PrimorialPock.pock_of _ 24 2 23 [(0x30d97, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x5f28b4c5db4cd3 := PrimorialPock.pock_of _ 0x8c36be 2 55 [(0x494629, 1), (607, 1)] ⟨h3, base607, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5e3882683a5cb61f28cf780f := PrimorialPock.pock_of _ 0xfd79d086fa 2 95 [(0x5f28b4c5db4cd3, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x37b1974e3409722f4a2549ed0fa9a9960da10f29418b := A283Jac.step 0 2 0x953574226f96f54d6794d93e02cbf09a519adb15bd1 0x9752371d614ab087de29 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x72e65b533ff23282ba26d8fed94ca6ab28aa27f0005aa61c0bf97 := A283Jac.step 0 1 0x109c794445610d4118cde009f4300ed4f14e616b68ae2de2170aa 0x210251e4ad h6 (by decide +kernel)
  have h8 : Nat.Prime 0xe5f2630e11802c7ee40a9b1a78a8ad834394f53036e149ba38b4122394d := A283Jac.step 8 0 0x1e0f135b862a05eb4edaecacb06637986a22c5dae25b2507b051c5b040e 0x20053f0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x56c43a1d89413b63260913be7e20b33ae04400d2aa524f67c0677e7e363ef0b305f := A283Jac.step 0 2 0x1eeed988aab37ab47a5638379870d6a14d89d4fd1277fda73e56d21d865cabe327b 0x6098e449 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x7851184a46fcd996cb952445edabde288b4a6e45148b169432277fc1a5bc090000cc04b := A283Jac.step 0 1 0xd104917a83df6cf45393b2eea7f9d7094f290dcc8f8a7e7bdae6eb841ce2eee26e09b0 0x162fd h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1e14461291bf3665b2e549117b6af78a22d254dd7d1f851fb554414ab2e9a185642629cd := A283Jac.step 0 1 0xe3fb8b7eb914ac1dbe353676e99a283cc092a58560906f7f90e9739d3fb9f1bf83fa9ab 4 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x8b5c463780ab3cf366bc366cb32333294c1d2423e608fafb8265fcbbfd0bc76523d8922dff29 := A283Jac.step 0 1 0x66b6e8381928797f7fd9247ebd502c7aa850b5656c3c34ed85099f97c8299444d43ed994cea 0x4a214 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xf96d06d07bdd121bc64576117394c9ca33210678690f3740f3703fa05c61b1ee16df0fd3fd9a90b6aad := A283Jac.step 2 1 0x186fdb00a256156b06ae797dc722b22c68fb103836c624cd8c0df0f628598e83b363fd50a99c4ebfe 0x1ca2fa7a h12 (by decide +kernel)
  have h14 : Nat.Prime 0x5d88e28e2e72e6ca6a5a0c468b57cbabd32c626d274d1c8b4a66bae8086606ccd9e0a24015baacc31bbd := A283Jac.step 4 0 0x28cc4b5dc18a5f507e5b7db2cb0753d961de39abd8024f359e563f5e93218a3862bd0bf505f45a1d96f5 6 h13 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa40ca 2 354 [(0x5d88e28e2e72e6ca6a5a0c468b57cbabd32c626d274d1c8b4a66bae8086606ccd9e0a24015baacc31bbd, 1)] ⟨h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness58 : Nat.Prime 0x790961bbbfaef299e091222735abcf8ae0b35ac9d0dd395c9db819d1d6b015e78187fb483677621dd3ecb507 := by
  have h1 : Nat.Prime 0x88868323 := PrimorialPock.pock_of _ 30 2 32 [(0x9c65, 1), (1907, 1)] ⟨base40037, base1907, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x16661183bf := PrimorialPock.pock_of _ 42 2 37 [(0x88868323, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4aebb040483e25829 := PrimorialPock.pock_of _ 0x358491d8 2 67 [(0x16661183bf, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xbc579c3a62afb2419c8ee5a54157 := PrimorialPock.pock_of _ 0x2838e3cd3966 2 112 [(0x4aebb040483e25829, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x12b672df8035b25d7453964b77853c050a797ade1 := PrimorialPock.pock_of _ 0x196f4fb0bb520 2 161 [(0xbc579c3a62afb2419c8ee5a54157, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x150d413b703c68a922de0914e675e385abc8aa39d3 := PrimorialPock.pock_of _ 18 2 165 [(0x12b672df8035b25d7453964b77853c050a797ade1, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x479c2674ffb87cc3d5eae780d1820a80a49c9fb427b71 := A283Jac.step 0 1 0x1e31bbc1e6334b3a4f34205deebfd871621b6ab47416c 0x366d h6 (by decide +kernel)
  have h8 : Nat.Prime 0x309f8bb0c33e715f2cf90f0ec3be817dcae040540e588184b := A283Jac.step 0 2 0x3ffd7439087805008090a08821f9fac708c8e85ebf031c0a 0xadd3 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1f0f6dbdbaf3878fbb486bb5f761d8549b13419e7e71ef5fe8f025 := A283Jac.step 0 2 0xf56c8f1063e0843c7e2b256ddce24014b81555dcd494baed1930e 0xa3881 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x3c2de49f9a37d6a67adc50b08f50b5517e8228f6b8c8c3350bcff1b := A283Jac.step 0 1 0x173ac2ee79404a2b6d9fc22f1dc98cb1797b7768c399dd7fa5eb5e9 31 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xa9411300e1bd0bb4398ba2f09312cfbb2318b8da1cb713f00d2352e7 := A283Jac.step 1 0 0x329e7bf6430c23c437ea5f9263f1e9babf4677e9c9fa37832d0adecc 45 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1067e812ac2b689df4c38a212f7335ce106f70bda717165ed8c23660480aed07 := A283Jac.step 0 2 0x7199c6e34f1c409159421ae56481bdded5a4bdbe0bfc00b3f68b4257a3baab3 0x18d06f0c h11 (by decide +kernel)
  have h13 : Nat.Prime 0x91dff5a7ef6fa521e4359db51c49569cb3be8b82cc1874e64dcd4c1e11b6c67f8e71 := A283Jac.step 13 1 0xe92f63d9e36f6647b1c5a1ef0283cf7d80c0109b9c42c082e6c50cdc2a366e706f3 0x8e441 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1a5a0de40aeffcafdc47594b22391f063a54f20c7eb295b247b7a5c8d1943722f9793d89ab1 := A283Jac.step 2 2 0x999bdf0fe6812159b99140a235339a73317d51d053a4a10a4c887f7a982cd10f6240e2791f 0x2e3ed8c h13 (by decide +kernel)
  have h15 : Nat.Prime 0xadd8861e8f7817c2958f789148b3374cf702a5cfff1ed255864d910bb7d15059e6b62da7e5431c600e3 := A283Jac.step 2 4 0x4671e97ab1a61a0d0c6967f9012a63b973794d6a2c4d200f1dea7754e7866f4b2cdbe6c249bcf3fe212 0x698dccd56 h14 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xb23c2 2 351 [(0xadd8861e8f7817c2958f789148b3374cf702a5cfff1ed255864d910bb7d15059e6b62da7e5431c600e3, 1)] ⟨h15, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness59 : Nat.Prime 0x7e63ca6d3c16559cc7398b53e97eaf9b33f243e3728b6969fb425ba539dda954f21fb1f9a5fab7097fa2565657 := by
  have h1 : Nat.Prime 0x35bdb := PrimorialPock.pock_of _ 126 2 18 [(1747, 1)] ⟨base1747, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3ba4a09bc9 := PrimorialPock.pock_of _ 504 2 38 [(0x35bdb, 1), (2309, 1)] ⟨h1, base2309, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x10c64d2bd089 := PrimorialPock.pock_of _ 72 2 45 [(0x3ba4a09bc9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2092aff5e64d26eb := PrimorialPock.pock_of _ 0x1f11a 2 62 [(0x10c64d2bd089, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x218ec8a1076eb7a65657271aec502d := PrimorialPock.pock_of _ 0x107bd4b238afd84 2 118 [(0x2092aff5e64d26eb, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x29f27ac9494a658febecf0e1a764385 := PrimorialPock.pock_of _ 20 2 122 [(0x218ec8a1076eb7a65657271aec502d, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xd4c9fe0248fb9807ff4aa948918612f142b := PrimorialPock.pock_of _ 0x512a2 2 140 [(0x29f27ac9494a658febecf0e1a764385, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xc81cf5a0a6229b39855576b2fedad650637705 := PrimorialPock.pock_of _ 3852 2 152 [(0xd4c9fe0248fb9807ff4aa948918612f142b, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x15948aef3f0654a45d47ae14ff8769c58393489be7313 := A283Jac.step 0 2 0xa5c6e684b662450dde417fefb955295a01472310147b 0x1b9b6ad h8 (by decide +kernel)
  have h10 : Nat.Prime 0x3d90748d160fa3be5b05228ecc336ca8575a018f8bb7ecdebbd1 := A283Jac.step 7 0 0x8d9847869085d16b48e76e7af989ffc405e116e1e1bb6aaed94 0x2da5192c h9 (by decide +kernel)
  have h11 : Nat.Prime 0xa5b7b1dbe729859378ec6db07469cd13a19e70ccc96149921857bcacb := A283Jac.step 1 4 0x123a72679adbe8e17f915c04802548868f93164284c6d5ef6b03aecd9 0x2b1189 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x454e0a814353f951f518ed316ad74b3ee33e1f0d58a8717c51ffcc5306533639 := A283Jac.step 5 0 0x22681173eac9b291923849cea646c2deeec696a36fdf5266cd1f56210d1d8a2f 0x6b0fda7 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x50b7af65a71bb3b92dd7e992c8fda73df61030e0ec326c5d65c1e6ac942ce33d80c78ad7 := A283Jac.step 7 1 0x20e18c3f20640bf699bbf2ab3251a89c6d77c244c077c22170a7bc95a9b05c4a18a673f6 0x12a280afd h12 (by decide +kernel)
  have h14 : Nat.Prime 0xc97262be61f36cb7316dc2fa705b58ffebd2bbdbb2f0660872eca4043efe3a5c49a6e8d7369a7eeff := A283Jac.step 1 1 0x1f362ccf89fd09c79520fb219d5c5a474efa64d89d298d997e7cf7409cec0b69003393d3ce30feca4 0x27ee647a69 h13 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa09df5faa 2 359 [(0xc97262be61f36cb7316dc2fa705b58ffebd2bbdbb2f0660872eca4043efe3a5c49a6e8d7369a7eeff, 1)] ⟨h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness60 : Nat.Prime 0x92f1fe8fb5a654a2e4fd1265bd2459b24900d313c03e34f232660b3166bc5d5f5dda60420e9d35f367dd5470f05b := by
  have h1 : Nat.Prime 0xb7cd441 := PrimorialPock.pock_of _ 576 2 28 [(8161, 1), (41, 1)] ⟨base8161, base41, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1cb812a281 := PrimorialPock.pock_of _ 640 2 37 [(0xb7cd441, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7379558acce3e347b := PrimorialPock.pock_of _ 0x4055437a 2 67 [(0x1cb812a281, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2ba41b1434ef202557c5 := PrimorialPock.pock_of _ 1548 2 78 [(0x7379558acce3e347b, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1ae4571de6c482b590bb3b0d77cbc387c69 := PrimorialPock.pock_of _ 0x9dbfcdbb1586948 2 137 [(0x2ba41b1434ef202557c5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xaaf6a7d698964cf9499e4dec1f17e991aed879 := PrimorialPock.pock_of _ 0x65b8 2 152 [(0x1ae4571de6c482b590bb3b0d77cbc387c69, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x33f1103557cf469f8838134d0352834153aba0ae131d := A283Jac.step 0 1 0x13575913450c845d8f27904b075c3e84fad1476032bd 0x4dc6f7 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x260a336e512e706829398d557cd76ea0874a9246d001d2851d := A283Jac.step 1 4 0x25ac869650bcfd1587d2cb21c8f14e90afcb2c782d2ac797a 0xbb7bc4 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x8c132d53e6026bfff37ab38b5c702aae70655ce97d528a817ccfd23ee99 := A283Jac.step 0 1 0x277a12d060bae908d0d9d2943209a333e2a84f9b1d89e9fd83380f0f4f0 0x3aeac8ed5b h8 (by decide +kernel)
  have h10 : Nat.Prime 0x916bb3dcced259d7d2355febf9e499c493a62e7d85a88f507649c127bad9c158b5 := A283Jac.step 0 4 0x273d082218a9f90496cdb498e5618244ee700173dfe036d19844ce999853305420 0x109c51bc h9 (by decide +kernel)
  have h11 : Nat.Prime 0x91716211d5726e0f54a39601b91c5cb2953e747447c7385fab6e381b3eedd636cf4631 := A283Jac.step 5 2 0x35ef148230fbe687a2927d2c6c4e71710275068db882fff5784b5abace7a66883c6c0a 0x1000a h10 (by decide +kernel)
  have h12 : Nat.Prime 0xada48b421bfdcd6be5daa053bb9a0d071a0cffc40ef3adbcfae54922dd9849393fb6d609e9e430cce64dfd := A283Jac.step 2 5 0x34a04bab72655ce8769e14522785149b890341d031a71f9f0328a1df32d66231589ae48c492e40336b10f 0x131a2bd826a5a9e04 h11 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xd8a3e2 2 368 [(0xada48b421bfdcd6be5daa053bb9a0d071a0cffc40ef3adbcfae54922dd9849393fb6d609e9e430cce64dfd, 1)] ⟨h12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness61 : Nat.Prime 0x4c2af1ca8909d5ee88087f8e6430fd0a62a5228108781fae182a99126858005b20a3ad31267f7b37436919f954cf43c9 := by
  have h1 : Nat.Prime 0x194bd := PrimorialPock.pock_of _ 4 2 17 [(0x652f, 1)] ⟨base25903, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3297b := PrimorialPock.pock_of _ 2 2 18 [(0x194bd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x11bc9e3de4d9 := PrimorialPock.pock_of _ 0x1a9f8 2 45 [(0x3297b, 1), (863, 1)] ⟨h2, base863, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x483cd1fad42a49b := PrimorialPock.pock_of _ 0x412a 2 59 [(0x11bc9e3de4d9, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xfdf77154e488d77deb08197 := PrimorialPock.pock_of _ 0x38405bf22 2 92 [(0x483cd1fad42a49b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x104a2edbbefcecc5d1c6aaf1707efdd := PrimorialPock.pock_of _ 0x106b9284 2 121 [(0xfdf77154e488d77deb08197, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1b3baa7ae2d8b07c8d80699bc11f4cebed4f26e791 := PrimorialPock.pock_of _ 0x1abfa5c5d4d0 2 165 [(0x104a2edbbefcecc5d1c6aaf1707efdd, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x525b809f80e5ae39ab2cc78579b11534f4c1fc6426a81 := A283Jac.step 0 2 0x284f11e9a7e29840b17369060b6f7ecdd5bc86a5f0ab1 0x3063 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6c1818d1592d74abb0aac5e448a823c38633bc07788bd6d := A283Jac.step 0 4 0x1a7e28f9b918461d75c19bf97b4deda9fd72ef51d364dd3 336 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1d7318001e5240e8ff0ab80c29be7f2d68fc13b16e5bc75cb07fb9 := A283Jac.step 1 3 0x8c0078cc2cb9397ae3d5d7997e2906c6da252cbbaa2fc0a2367ac 0x45bee20 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1025145eb39f6b9003aea83742040deee62a80ea0bd80118eb87396d571 := A283Jac.step 3 1 2 0x8c582 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xa4a3d557fd923ed76e73f741c87c0c1771346192bb2a2b88dde002b97629d98640a50094b1 := A283Jac.step 1 0 0x212e12416f6af5a1b65fd86edde7f14c4a89eac4d48d26a7c4f1f37a52664a63df670a46a7 0xa329b52b2a8545b7 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x6866576784adbd53316d0ef8b9b610d6d96bbc1ca977bc45cb9647cb60406b1186fbc5960b4069 := A283Jac.step 3 0 0x58e60acd7199caa446163d20c85c5eff5babaac448bc86da66b1acc65dd93eace3067d56082ed 0xa255 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2d0c18bac4b9cf6f0395a4b3c671d5281474827cfd2afc51e5bb6dfed4b7e8e40bb73e4aa68f42c685 := A283Jac.step 2 0 0x5dc8954c74d3014458c487d50c9e236e5e6770d71af898a085196e264294daceb9ad7256180dff6b2 0x6e76 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xa68a10afc6f30b0728236e30fc058d930eccb6ceaf42fd9396687af71b53b75d14a3acc4cd280b71e9c90c8951 := A283Jac.step 0 1 0x455b11c5dd2814d2881c39d9ca92bdc36db6664dfdfe4f6c25825e1a8fe479eb5ef18728002041af272c94a014 0x3b26e0bf7 h14 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x751548 2 383 [(0xa68a10afc6f30b0728236e30fc058d930eccb6ceaf42fd9396687af71b53b75d14a3acc4cd280b71e9c90c8951, 1)] ⟨h15, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness62 : Nat.Prime 0xe08b9252edfe7b12807c3467617d259bdbd6e23bf84547d172d1b3907a7520ce96218df0904fc23ea53e6b25db058ae4cd := by
  have h1 : Nat.Prime 0x6423bd7 := PrimorialPock.pock_of _ 8190 2 27 [(0x3215, 1)] ⟨base12821, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xaf3e8b85 := PrimorialPock.pock_of _ 28 2 32 [(0x6423bd7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x106ddd1479 := PrimorialPock.pock_of _ 24 2 37 [(0xaf3e8b85, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xb361c9079 := PrimorialPock.pock_of _ 3672 2 36 [(6791, 1), (1931, 1)] ⟨base6791, base1931, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xb2f2eeb2aceff19443eebf89 := PrimorialPock.pock_of _ 0xf8b608 2 96 [(0x106ddd1479, 1), (0xb361c9079, 1)] ⟨h3, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x6fd7d52fac15f6fcaa7537b5b := PrimorialPock.pock_of _ 10 2 99 [(0xb2f2eeb2aceff19443eebf89, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xa265b435b7ddd0d4129ed0de03ab31a29ed5d9 := PrimorialPock.pock_of _ 0x173b6eb548e108 2 152 [(0x6fd7d52fac15f6fcaa7537b5b, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x5218037d030868751ac1dae50a2f044e53e9dc840567 := A283Jac.step 0 1 0x20ea16f8bb3692190b379c65ebb69cde88d991340794 0x81693f h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3618403590ccfbb60f207aafd6030a99f0c99a4fde73a9d04b459 := A283Jac.step 0 1 0xcd9f245f33583d408ec9a4115f04990df2de53cbcff4854984fc 0xa8b029d1d h8 (by decide +kernel)
  have h10 : Nat.Prime 0x307bd6aceba0e42357ab44552ac090caf7d3d9251d5b0ebc68be6c71c28ebd51ad := A283Jac.step 0 4 0xdd01f9f6e12a6a439fd8a5de7d97db3268f1041f938f403d55f090e4f681b5502 0xe57244550a1f0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x5209ef4d6a21303fb62981719a3e9e19cdf3ef4edeb8df7c288b2af46e0a44ec3d878d0a1dc3 := A283Jac.step 1 0 0x20dce72c963bb2591f0a19a8fcc0605eeebe3770a6611a131107bd13e23ea8ee7058b82e05b6 0x1b12cbda1a1 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x8cff45b6689bd8eb053edded796c1182492ed3263539fbbc2a22dabc4bcc8ae7f79c97f14b06a2da81f := A283Jac.step 1 1 0x1e57ef7db9ae03b7fc312ae11c9164d5c158e91c65819519c0340c7cdab84bce6b6f6121b0feed9a06f 0x1b7fa5fa h11 (by decide +kernel)
  have h13 : Nat.Prime 0x7b4e20c761054248b79485097f7848a93820f0a52515ddab1acbcb4f79f4182474e8e73cf4dbb783275a834dd := A283Jac.step 6 0 0x1990ab9e96a133d5e4f6eaef6a3016473eb7d9ece725f5e3cb3e6af28e9d60ece20092afd987331aae4858f29 0xdfe0b5 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x13c8b976216ef72239158046f5bfe97f87a198006d46e5be3e1ba5ccdefd8c64f91e57b6bbbcc4f53e3a050f5762f1 := A283Jac.step 3 1 2 0x29132 h13 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xb598c 2 392 [(0x13c8b976216ef72239158046f5bfe97f87a198006d46e5be3e1ba5ccdefd8c64f91e57b6bbbcc4f53e3a050f5762f1, 1)] ⟨h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness63 : Nat.Prime 0xab9f93876782581e132c280d94de7bb595c18e88c37e3f2d5cdb56ae5fb87cb68a8aab28ad2f26d74a3fa41cb89c2466cf := by
  have h1 : Nat.Prime 0x5be66b := PrimorialPock.pock_of _ 2 2 23 [(2017, 1), (1493, 1)] ⟨base2017, base1493, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xac5008b := PrimorialPock.pock_of _ 30 2 28 [(0x5be66b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xb3c75ff25d3f := PrimorialPock.pock_of _ 0x10b17a 2 48 [(0xac5008b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2da87f3 := PrimorialPock.pock_of _ 1614 2 26 [(0x73df, 1)] ⟨base29663, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xb6a1fcd := PrimorialPock.pock_of _ 4 2 28 [(0x2da87f3, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xff1fb23a5a49d4080fe4d18bb6d5 := PrimorialPock.pock_of _ 0x1fd3acecdc 2 112 [(0xb3c75ff25d3f, 1), (0xb6a1fcd, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x5e9d23f4b7c8b284ee4b8ed3e2640c70d1f6680d := A283Jac.step 6 1 0x2b53c0942c77ca5125ccaf96b627d9eca82f497d 0x5ef05314ff8a h6 (by decide +kernel)
  have h8 : Nat.Prime 0x1e382ef864e6765911072de830a105b0db4754d27f0d57 := A283Jac.step 3 0 0x261cf5dca98634aa36cd23077ace66b504525a04dc375 0x51c411 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x16576361ad808db0bae1c1c5684356d1ae67fe97cde797eedb := A283Jac.step 0 1 0x41971d62670b6aad43cb06feb83c7092359fd9b4849c39567 0xbd43 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x37c4ed06c0db4718a181b2f4e9372b335fc5c25a4a549feeed5ab06815 := A283Jac.step 0 2 0x161940f78e20274e526d5ee90fb913417f23d47b5c4e861f41eae75fb5 0x27f092119 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x44f73a3fbd58931a30b1311f092586609d5c562cbf605596ae491eb2c74fe0ab67cbf := A283Jac.step 0 1 0x1bd4739699d6efeb5c02cfc915904f19c4aac180feaedbab21bf55c95e317027e5aae 0x13c9391037b4 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x13b76df718f1c28e0ccba83b0f6d6a5abefd20a9992e4d1b2ed5a98a2d314ce00573dc15 := A283Jac.step 0 1 0x493e5b9083b5216552fc4c97346d0e233fe1a50a352c4701d1becc7c384faaa328b4636 1171 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x2cac1d9fa4d048fc37e1809d62803025e0fde75668550ff4ad66020794a64d744e20c573e10be86fd := A283Jac.step 0 4 0x5c939ef00a8a3bbe8e655a617bd7b6779741f5261f03296d14f75dc3b34f01e270601211c393ad36 0x24406ec1bc h12 (by decide +kernel)
  have h14 : Nat.Prime 0x295217caa987b47263843262139b480919737a9a19e57550f4dbeac927d4a5fc781b301763bb6b33ba4ad := A283Jac.step 0 7 0xc290917db5ca78cb1b44cb5f1f0a72f2da03ba7938eb85ddc5f19ba819cb376ba9f2ab54f74833a67292 0xeccb h13 (by decide +kernel)
  have h15 : Nat.Prime 0xad07c3a0a5e8439f00b992fab21a3da61a9391654c716d2e4065c19a4a055526ad0483521b0d383617fe89 := A283Jac.step 2 0 0x4faa49872dc55f5b8de9db9156b43514dd89c3c43cf6ceb2b410b74e19da862e55a34593f5a46f444641f 67 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x3b88866d6896aab51961e01ae9683b9028d8fecc3b7cf6b23851ea1e4c9d36bb9154cce67b6d2e07ae59865fdd0bb90f := A283Jac.step 1 0 0x18e0e1d8026d5bf9f2a8c6d175d83b924557cf8b918cc55214bd252ba8e4e1db7a02cc81e8c825254da6f521abed7f 0x5814801639 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x988dd8785c021570110ace44f61b18a168ac0ceb58703828528a142938a3fd14095ed107b662cd31258de735f96e593ef := A283Jac.step 1 1 0x2977d03be00f06576886de1404d7121029b469cdcc0e0207ff2511acf7f5de52347482b73312370b3cda636a74d76b2d5 41 h16 (by decide +kernel)
  exact PrimorialPock.pock_of _ 18 2 392 [(0x988dd8785c021570110ace44f61b18a168ac0ceb58703828528a142938a3fd14095ed107b662cd31258de735f96e593ef, 1)] ⟨h17, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness64 : Nat.Prime 0xdc693c09723a293b32857bfc25c072db09c893a160858f620305bc4d99e4b51e9748f76ce199d9c53d1b1a71366d67e2803b := by
  have h1 : Nat.Prime 0xa48fe1 := PrimorialPock.pock_of _ 288 2 24 [(0x9247, 1)] ⟨base37447, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2cff5787 := PrimorialPock.pock_of _ 70 2 30 [(0xa48fe1, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1ef3cd := PrimorialPock.pock_of _ 36 2 21 [(67, 1), (29, 2)] ⟨base67, base29, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x22fb1d5b76c2759b := PrimorialPock.pock_of _ 1646 2 62 [(0x2cff5787, 1), (0x1ef3cd, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x35c803bc1fd9175c414f83e7f := PrimorialPock.pock_of _ 0x189962125a 2 98 [(0x22fb1d5b76c2759b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1032550965d4d61c327c82be828a11b27 := PrimorialPock.pock_of _ 0x4d189dda 2 129 [(0x35c803bc1fd9175c414f83e7f, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1e584c91bb68e1a4941686742d51ed67ef17 := PrimorialPock.pock_of _ 7674 2 141 [(0x1032550965d4d61c327c82be828a11b27, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x8e73747fe8b12bd6dfb585ca29224358d601e55b0a198e295 := A283Jac.step 0 2 0x32fab06f36ed42a1d3a3200804f02e7ce553a8b7d87730b7f 0x4b1c3caaa9b5d7 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x63a0d96b7132e14420a789591ac100ae97f11496af19d4d77a577 := A283Jac.step 3 0 0x206431c14c0f5f2505bc58a1176de9dd1e564b838a0414418c1a8 0xb30b h8 (by decide +kernel)
  have h10 : Nat.Prime 0x155f386250af6a5911139e28a6a5bb902f0880d8e97f884c61aea9bfb635d := A283Jac.step 0 3 0x182d2cf44da7081ef2f30316152a72e573d79b97dd79b84aff6896dc77ab 0x36ea93bd h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1aebc5e1456b87b81456c514f69c57096a3e77e07ca7d5e3f29a16e9d8af9a4a3990c35d3ef := A283Jac.step 0 4 0xb7b055acdf6573f0f9bd3f7451b35ef521dc220a4e6fdd638c5590eea3cda241fd36e4d16f 0x14277d3fa8cfe1f h10 (by decide +kernel)
  have h12 : Nat.Prime 0xe0c38895ef53283beaeff1b527404fe370dc6c3c72896e8ef635b0a08df4e139f082da4a3be5dd9db := A283Jac.step 0 1 0x1bf29d9f8f26f0bc75a922a8ff98b6ec4aceb3eff638b533262a59e6617c74a296ceeb9a04c179b3d 0x8595937 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xaa6239ba28bbf9afebc8842a6311308f59be17cc910bfba7795f148eb2fd9d98088d270c9a0cdc18cc63 := A283Jac.step 2 2 0x4849bf9377f5681bb3afc3520cbca450b2935918201f420d38dec7e34c8a6c0b2039abf96d9be09507e8 3105 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2aaddab5c17415eb30ef9a1b1e10ae49e85abdb61dd3b45b490eba415d7cf57b2439a280f1e13432a2ef88b := A283Jac.step 2 1 0x15496152f299d536c2966e4e607ed0d337404500a61b9e33018e078afc55c8b97c0b493d34b8445b6720818 1026 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x561a1078dc7ea7918b95d2265745483637d0a38042faaa9c9bb0e69b385a0c9c33fb029254f183ca5367d8ad3d5bb9b := A283Jac.step 1 3 0x88876b6a0251455a952ba5df91ba798275efa8753e0cadcab00cdc6e741fb8bb53788e9bb691a03c73b993b99ade71 0x20475cd02 h14 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x28f54e 2 400 [(0x561a1078dc7ea7918b95d2265745483637d0a38042faaa9c9bb0e69b385a0c9c33fb029254f183ca5367d8ad3d5bb9b, 1)] ⟨h15, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness65 : Nat.Prime 0xf907a1a0b295167718fbfd9005f35265ca6fcbb923fbd51249e5d6f42f816f835dd722fd744e3116b561e352d8d997a74b4459 := by
  have h1 : Nat.Prime 0x1183cfd := PrimorialPock.pock_of _ 4 2 25 [(3823, 1), (1201, 1)] ⟨base3823, base1201, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x93620baf157017 := PrimorialPock.pock_of _ 0xe156 2 56 [(0x1183cfd, 1), (0x98f5, 1)] ⟨h1, base39157, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x80f5ca3932c2143 := PrimorialPock.pock_of _ 14 2 60 [(0x93620baf157017, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x407ae51c99610a19 := PrimorialPock.pock_of _ 8 2 63 [(0x80f5ca3932c2143, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5f70ffd01 := PrimorialPock.pock_of _ 8960 2 35 [(0xa6b5, 1), (67, 1)] ⟨base42677, base67, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x14e0b7f5839 := PrimorialPock.pock_of _ 56 2 41 [(0x5f70ffd01, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x54d9e38d94973c9207d6a44498315ccde211 := PrimorialPock.pock_of _ 0x1022bbf5910 2 143 [(0x407ae51c99610a19, 1), (0x14e0b7f5839, 1)] ⟨h4, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x6f67fc1b584875151ec224282dfcda7348736eddf := A283Jac.step 0 2 0x17900b252fb92ca29e7ec9656d9f5cbfe06a78965 0x1501e3 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x9f130e3a4eeb21dd70d6851687eaf894f2cdeb43bdc21011de07 := A283Jac.step 0 1 0x38551beff2f707bf694810350d3401c2bd762a8cd5c6c413cc62 0x16d8967b4899 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x47a394d77f32151cf5d0d2d8ffe3031c5fd238a3ec682d927c9623d45 := A283Jac.step 0 3 0x215075dd959ac686b46129a3f34da0233725c0f858c15c93ec000d5ec 0x734a1 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2b42aa36e4d8bb1a74ce58179f6d9905e46b858ed8571b61c420813417466fe1 := A283Jac.step 0 1 0xd13d9c181cf166bb860940b29defb13cf05f9c5b23e029f16ef62475c9efcfa 0x9a97044 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x2df692f9740e2f809016b98dd79492cd3813460c832856aa481044f6e25bfe50cf951a916248c9 := A283Jac.step 5 3 0x3e6a932d14ae56ce2e3bcb3c36ba649f3ee7155f653f814110b362105b7bbf7ec244c86873caa 0x10ffe7a27944d50 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1b9f63a66e559a4efa6be9b0dedc4ac828ee987a7b7b1d969d7461863e55c37a689bcaff509232acf787 := A283Jac.step 1 0 0x8cb5f868c9c7ff08b4d67b4c168b2c7551dbbb7b9723fed8093d9e5d6ea3a0191da87e4974d64bd5ce4 0x99d958 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xbcb58d35a697c04ceb85ffb452f7ac43ffc089000cfa7c5ada1e5f731c84bc32dcf3d5cf0a2630e49305e83d7 := A283Jac.step 0 9 0xae0ff733c9fd49fba85a654ebbef9550077c83a0328664962a632fcac817f3c94a942a314e0e684cc2c6d5db 0x6d4e9c h13 (by decide +kernel)
  have h15 : Nat.Prime 0xb7a65760248c06609f94ba4ffa5ef93b3649fc97bf11685b0aa11280fe42c89eb9251a4cc98f71ef0ae6c1dc616a79 := A283Jac.step 0 4 0x4209d9f827eb95776c763b5c9ac054561f94ffbba80ea285ed2c54340b32c9123594c141da31ff65950c8384b2ffd2 0xf922f h14 (by decide +kernel)
  have h16 : Nat.Prime 0xa66ebf2f211ee5c7909ec8d87ae611dda9330ce98527c691e658fb95acc0e6632bfa3d40bb118deec3f04650df0851dd := A283Jac.step 3 1 2 232 h15 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x17f0c38 2 408 [(0xa66ebf2f211ee5c7909ec8d87ae611dda9330ce98527c691e658fb95acc0e6632bfa3d40bb118deec3f04650df0851dd, 1)] ⟨h16, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness66 : Nat.Prime 0x23eeac38001a2412ed8569125c2f92a1e4fc626f0d928dfdfe2e7421f07a50c36555e8c16c95071e39dda7f118d017a3cd30331b67d := by
  have h1 : Nat.Prime 0xaaca1d := PrimorialPock.pock_of _ 140 2 24 [(2579, 1), (31, 1)] ⟨base2579, base31, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x29a90106eb := PrimorialPock.pock_of _ 0x3e72 2 38 [(0xaaca1d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4e59f := PrimorialPock.pock_of _ 34 2 19 [(9439, 1)] ⟨base9439, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2813475df9 := PrimorialPock.pock_of _ 2808 2 38 [(0x4e59f, 1), (191, 1)] ⟨h3, base191, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xb9689ec1f592fe0477112b := PrimorialPock.pock_of _ 7278 2 88 [(0x29a90106eb, 1), (0x2813475df9, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x5fd73360960c812ea1b680a408dd := PrimorialPock.pock_of _ 0x845494 2 111 [(0xb9689ec1f592fe0477112b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x6891c8462829cbb32eedf79ee55344c44fbaf48361 := A283Jac.step 2 1 0xebec791d092e1d4a15d225090e24b29fa9bab5966 0x11750cb15e08604 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x4e6d56349e1f58c663327683caf6c8f06b371e66d17 := A283Jac.step 0 1 0x246d5b6707e81c8298158e1454c3b28a6a5cee2268f 12 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xac090742377b74044693c94b523676dc8de0eba46cd9d06b1 := A283Jac.step 2 0 0x624842fd4a1955ea0d57845020e66793038dd2a558fa861f 0x2318dc1 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x51a648f1ed551790077f2409401d15377c33e90be3a452c22c81 := A283Jac.step 1 2 0xb2699cc788f41cc25c1cf5d795043da2bf9647389b948dcd528 1944 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x26957157eccc3624b47ee56e2c0f79d585d1b3a5333d2b166cb53ba4d := A283Jac.step 1 2 0xfc6f1ba7f08774f699ff805ea061fa9f3e02e4ac5c8ed937d01feb70 0x78f94 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x118691f5ef19474a177af17ef25497afc1781ac4c0bb10e9a2f0a4a3f816bedbe9 := A283Jac.step 17 1 0x1708c965c6833a23376d7508efb2619dd3f152cc9447b8438372e64e82f873710 0x744803ca2 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x21acfb857bea42a1b9918876b9f4897398cd1b328dd7ca23de1e2474e33e2c8193d05b429 := A283Jac.step 0 2 0xb18f677162fb834a36cbc56bfced0229cbfab2b6c7af7af908359013c5768b0c6acc0182 0x1ebe7fa7 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x86b3ee15efa90a86e64621dae7d225ce63345623e6f2c2e27ff9b77ede771d0d094012c9b := A283Jac.step 0 8 0x1644e55a8892cd42ef50ddcd81229fe3af3acfb54130818a4c3abead2d1924ab2720bcaed 4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x7c33558db301821dd28ac333b316bae65dd7530ff9c8385662c156b6383a0ae5b48e26b0726bfb5 := A283Jac.step 0 1 0x2939db8d50643efd8bb6a0f2bc652aada42e9fad5d54f10efa21108f51a1f0390bd11152301979 0xec0a61 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x1836f21d3d1bc3d0bd77881987a91f85d2390f37efa20137105395e58cb52922345bb9ce6cd84ae6019bb63871 := A283Jac.step 0 1 0xab9ff32941b2807ca25d9570a17db2eee1fc85798f8fbe676e1b8cc70c8e27eff87a377e21f0d073a87c9c1a2 0x31e92942040 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xa1663cb4a7a76e7a04106a115cf993c1fa35a61a4447d5ceb76eeb469ac2f10ae42878694f33d431faf30b05d08023331 := A283Jac.step 7 1 0x34cf3ff08650d5bda0448a47509a50c1e4581fab19865b3868ede988c2737a6d5dcba69b0e998f0d01a57faa44e6ee406 0x6aa555f2 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x16a84a259c49111240f20de3cffd492e0b0fe8014ff5d593b47f44d45fe89ab75f04f9e94e527c6f71cae253cb888527e827 := A283Jac.step 1 1 0x36811350e3e13ab16ada5a68c4b32cb74f4952a569d29881f59309c9670b7942a8fe9fc683a128dbce12d68081f984977ef 575 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x45afd9a2e8ece11cf36f57696cf769f428b32b820acea6c5cded7c60da23855beb5147489485df4260b5a2cbd307efc94fe15b5bf := A283Jac.step 1 4 0x137530b1442dc3fea4a7c7e3b6d49e80d9a99985042f9e1a0c29a21cc62a8a042d7a07c2ad35f9c0b3b851b386cfe194710e93eff 0x3135ff h18 (by decide +kernel)
  exact PrimorialPock.pock_of _ 132 2 426 [(0x45afd9a2e8ece11cf36f57696cf769f428b32b820acea6c5cded7c60da23855beb5147489485df4260b5a2cbd307efc94fe15b5bf, 1)] ⟨h19, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness67 : Nat.Prime 0x16c3f00f0fe0bbbd11a56507b0a837fe26f656eda7d6184cd438418e12e6b8a4742a510dad22aad1a2702af458c69940b0592efb54f := by
  have h1 : Nat.Prime 0x38bf7 := PrimorialPock.pock_of _ 46 2 18 [(163, 1), (31, 1)] ⟨base163, base31, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xe932b05 := PrimorialPock.pock_of _ 1052 2 28 [(0x38bf7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1a2a95e9125db := PrimorialPock.pock_of _ 0x1cb992 2 49 [(0xe932b05, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2abcedbf := PrimorialPock.pock_of _ 8214 2 30 [(0x154fd, 1)] ⟨base87293, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1ab614977 := PrimorialPock.pock_of _ 10 2 33 [(0x2abcedbf, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x82168b900e0ce36c057105125a1 := PrimorialPock.pock_of _ 0x2fa5c20 2 108 [(0x1a2a95e9125db, 1), (0x1ab614977, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xd364a2ca16d4f18f88d7a83dd25b := PrimorialPock.pock_of _ 26 2 112 [(0x82168b900e0ce36c057105125a1, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x6cffe3f033c5cc8e028f32bfe076ed := PrimorialPock.pock_of _ 132 2 119 [(0xd364a2ca16d4f18f88d7a83dd25b, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0xd023fda87a1c36b6fa9500ecb27969fc1b6855 := PrimorialPock.pock_of _ 0x1e8d88b24 2 152 [(0x6cffe3f033c5cc8e028f32bfe076ed, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0xf1c11d61612f3fe25b6b97f71ccc0c55bf44b515466f8ddcbbada49 := A283Jac.step 0 1 0x5b830aa0f11a3f24ff4245389022162e93cdef553b6d058409d844 0x12957c4a016d40a5d0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x69c47cda9a84abf307ff127c1c996c3ad7c33ff5ff55247ad160e221 := A283Jac.step 0 2 0x7d80be5456fac121798881f578aca4573ac71aaecac3cb0945e7ecf 7 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x7c5c8094026eaf950160fa30dc28ca32b00b4ac16c2c954bbc647e8668e0aa1 := A283Jac.step 5 0 0x6234f7146b8a255674607d25bce4802ff96f56ff8d1196f9b39f556bd937e 0x12d0126c h11 (by decide +kernel)
  have h13 : Nat.Prime 0x5cc903ee6dd095002c075aaa74426edc1d37d9bbe84bfd94eeb7cbc36df148283 := A283Jac.step 1 2 0x2862123e25006054dc347d5a6ad779447f154e3960c1b777b45bd955e75ce983a 191 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x8843fab50de87e8303a940e82ac37c7d64eda8a31643826e42f475a09a74663300cc5 := A283Jac.step 0 1 0x7d80011673113e8703a02bd2b1f96b87aa5ae58d92c0fcf1cd11c2febc687abd3038 0x177f7 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x15a8c2149b22beb6e880285ff1e1e04e56dc6c98f404fe853277d9cdb4d0cbe4ae0b18bf9739 := A283Jac.step 0 1 0x470532e6355cddae8163238a51d5b36b2e240ec2e73518696b1688dbb8152519c4d60ab06a3 0x28b0da4 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x95c30260bad745d62e0522b37aa848ec8a89beaa3f8641013f5b7ef97e53997b705f77ed8e4fcb8c5 := A283Jac.step 0 2 0x20092acc57ddc51d53bed08a8f1e303e063ac5c42fae090715ed8d68c5d244213bef6325af1369b8a 0x6ea1a1 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x189464f097e9402983a03b8985051aca5df93fc62b5105ce831c34cf9478741cdea2e9712629774dd33ec83d := A283Jac.step 4 1 0xa7bcdf62387605625243ac631f20f86293ba8e9b90675f3101aab60329fe9b15d792b5743f95de264c74f47 0x2a041a8 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xac0ec2942760c1229961a0c2a323bb8891d0be6b2f38c9d75ca0ad91d083d1b471d8e6e520dd540c3657dbfd := A283Jac.step 0 1 0x2ec53b054a2c306eb765a1cff2ea954b21747984f3bd70349c6f861003efae65211000cac52b7e01e1735400 7 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x32a8d88a5f181cdd8fe91eb54ec8a55755eed610cf07553c84df9738cff80c1afb52585a8bf6ac4214470926c4b := A283Jac.step 2 0 0x4a68d96f7e9aa17dc9b7036987ae8d9c4ec9fa5c52a6d400a0a9e1eda5b3e155c99455cda1b43c90312ea942e1 1206 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x31f45f06f22556f6ba987037e8dffa8a4eccb3363325cb0ebae7863529f44d148e72649238b588981fbe30153f2295 := A283Jac.step 0 1 0xf315be18012b55d15d8aa5fca4c08c8dd0ed09f7a41177f9b466f9a249789f331a1414b1f9b5e4f0d688428b1faac 4039 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x84ef8de13be1ddac140e28a0c87609788e323be7fb9c529c9e68271f762f260798b153112bc729300e8f57aaddaecd247 := A283Jac.step 0 7 0x1917e30084d6d2d1bf38f6d0f2567e5c4091acb2822d99528ddcf97aa137caeeb9ec160392526cdaa826f7f3521b2c8b4 0x2a94 h20 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x2bd71b0942 2 425 [(0x84ef8de13be1ddac140e28a0c87609788e323be7fb9c529c9e68271f762f260798b153112bc729300e8f57aaddaecd247, 1)] ⟨h21, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness68 : Nat.Prime 0x1db37ade3b3ae9454c172da68e281a38f52332ebe9925ce1c49fc17e2e7634e8299d45d3989519f560d2dd1b0f2d369400ed69918242b := by
  have h1 : Nat.Prime 0xe184a0ceb3 := PrimorialPock.pock_of _ 0x164de 2 40 [(3491, 1), (3037, 1)] ⟨base3491, base3037, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1b0aa4d296b7e623 := PrimorialPock.pock_of _ 0x1eb256 2 61 [(0xe184a0ceb3, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2de8f2140721f7172bf := PrimorialPock.pock_of _ 6954 2 74 [(0x1b0aa4d296b7e623, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x7509f5 := PrimorialPock.pock_of _ 260 2 23 [(0x733d, 1)] ⟨base29501, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2fe3d2ffc1 := PrimorialPock.pock_of _ 0x68c0 2 38 [(0x7509f5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x4268d76e7306e92885 := PrimorialPock.pock_of _ 0x162ff8984 2 71 [(0x2fe3d2ffc1, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x16549be6298294380f725ba2e434794343bceb := PrimorialPock.pock_of _ 30 2 149 [(0x2de8f2140721f7172bf, 1), (0x4268d76e7306e92885, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x86646cd22c7d14eb59581e483b896f16ed1889a28dcdd := A283Jac.step 2 0 0x1617b0cbb25b7235cdc1fcb2c93eaf3e18bf69d76c136 0x604b11c9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x7b393f9cb1d64dd6e20ff63efe6883687e38601a33ecb2b03cd := A283Jac.step 0 1 0x102251e1abb8d4cde46441977c4df06c7bf112ae6715c57b4dc 0xeab9a3 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x180dcfdbdd72fe57d746efa891f6e54f1f3acd3f1f7b1f6a366bc571 := A283Jac.step 1 0 0x80c404f43f6be263789e65641713ffb0a197700ab4e3e4ff0229d7e 0x31f90 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x173fb8fd5a1bd08b28628f7757bb9560e713f5d672c0367f762a630cdf14c9 := A283Jac.step 0 3 0xb2fd6217980794bc9f479b174e6d1c846a98d416705ec183788c9a6482aa 0xf76ea5 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x316b31edd058c226cc3867c8ccefd96ae044ac11ca26ec261d9b4097b50e42a414f3 := A283Jac.step 0 3 0x46952f9f42d36517de0b900b9e0465084faef46a84a5744912b74fabbd78825f34a 0x22029ac h11 (by decide +kernel)
  have h13 : Nat.Prime 0xb067696b0dc7c6c8818c967a868141affe9ea46467da0e8fff01b9590f6bb37b39a6e6dbf68f := A283Jac.step 0 1 0x2e39f677eb25841d0bf5f529d8e5d69c80fbf558dc8c4c1262bc833119d01f8b718f3d979f80 0x391cfc857 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x113a194b7458826994a6bab1f7229f6a2fdd7e0a7c57935f82e2c5ccdf5c79ada8338819451411 := A283Jac.step 0 1 0x34a2a5d7ff3a7ff4d2d01664454764c1ba7d25b92951d6955ecd0923d7042ad032e54631c3055 25 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x108a22e91ba7316427f4109517dab9acfb7c6a53d14814be6f8379e4fdd6b1347ba659f7d83f3ffa8abf := A283Jac.step 0 1 0x5675ad18b826a6cb30f8a25c96a9f428a02a46582cc10bf0418ec4f592c7893609a769699f27e352d8c 0xf5c91f h14 (by decide +kernel)
  have h16 : Nat.Prime 0xd4a2e8b14233874bd0660eefc59d49f595679237731e95856fe30ffa1993321a8e98d7455534b02a769dd6b := A283Jac.step 0 1 0x226f3a7e72d06e4541aaa141b0871f67aa270d60c8ab45e5b0a4ea830e5c2bdf026dbce28d520e3601669cb 0xcdb3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x2709e8b88b2775d6eb42bcbe0547e094166e03d82e22af785594d8dcbd1a6fd0fd68e431bd00838cbc89fdae7 := A283Jac.step 1 1 0xf67da55d0e0fcca45b5224d13186495ba6137f9775d92605416f59ccf228f9acbf3a0eddbf57fefc5055422f 47 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x751dba29a1766184c1c8363a0fd7a1bc434a0b888a67d841e0c2fc9e509648e98d05ac962e2201a97b76a20ad := A283Jac.step 1 0 0x230c0098156d53fc13436237dc492e619945f6353b4e2c81f66fa052eb03bf4260ab15913c03ce7634420b8f3 3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x2fc0d964a4b5207c33ee5a556de732c45ac69ba0a827babb3d0994e21d707a149c9200f8f5fe5712b2badbbc7a0f10d3e555279f := A283Jac.step 5 0 0x1441b8ca790c84a0c79ea022f0124b1a704684cac6c0172436eeca25777f54e1d51e959ab574d98be61d605d16f024c1569637ba 0x6861ddddee2f258 h18 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x9f396 2 433 [(0x2fc0d964a4b5207c33ee5a556de732c45ac69ba0a827babb3d0994e21d707a149c9200f8f5fe5712b2badbbc7a0f10d3e555279f, 1)] ⟨h19, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness69 : Nat.Prime 0x24c0409fb265e058922786e9c8e789e9aa47aa424dec74e5c645d657be1e5d09b8ddb087d19f2942b257f47cd60c1770086b9900b3f26b1 := by
  have h1 : Nat.Prime 0x1f0406b9 := PrimorialPock.pock_of _ 2280 2 29 [(947, 1), (241, 1)] ⟨base947, base241, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2c99aa2ac73 := PrimorialPock.pock_of _ 5890 2 42 [(0x1f0406b9, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x16ccb9e4d89da8fe4d := PrimorialPock.pock_of _ 0x82de184 2 69 [(0x2c99aa2ac73, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x18b4589033382f311093dc185 := PrimorialPock.pock_of _ 0x11563194 2 97 [(0x16ccb9e4d89da8fe4d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x277ffee57d31ffc202951b935711f4f7 := PrimorialPock.pock_of _ 0x199517fe 2 126 [(0x18b4589033382f311093dc185, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x21c451755629a4576f3c29687c725e4bde26ce79d := PrimorialPock.pock_of _ 0xdad7f5a44 2 162 [(0x277ffee57d31ffc202951b935711f4f7, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2678c9d8e03042185d53f0cae32380db682300a5ee36d44d := A283Jac.step 0 1 0xba45236e6db516b902422035d352c2372570a7758ffac2 0x123ab90f h6 (by decide +kernel)
  have h8 : Nat.Prime 0x13dbd788fff1490e1da4c54a6a2ff9881d71e09ca7b2b78d4c73 := A283Jac.step 0 4 0x4aaf051632a264e447697dfa16b0901af26647c3b0ec0abf877 0x8425 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xe5ddc230aa0b14300ff831396b2c4eeeac929423e4d178af162ab1d1a8fb1675 := A283Jac.step 6 2 0x2b944577903e60d53899545e8f56a0f530753544e9f623ca9e9dbe7ae17053f3 0xb9336ea2e375d h8 (by decide +kernel)
  have h10 : Nat.Prime 0xd36ab9beaa25388d447011a603663c88dac68d3ba019f285e39ca62bb6fe1a57cb29 := A283Jac.step 0 1 0x3d34fd70089225fc0f13f6968edd35ad90ae40cd28734b210164fba5cc5975dbbab7 0xeb74 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x3818a86adc0b424253b1b05ec994e77ddbf49b514445e8e17229a38723c580e539376781 := A283Jac.step 3 7 0x6596fda10d40e023c9dcf4dac6da5cbf02cf294a4f5f12501086f46f90333d2535743ab 0x43ed h10 (by decide +kernel)
  have h12 : Nat.Prime 0xc9e9362d80d0bd0b7fb27190db9f202d27fba4a635f134e80a5e758cf65ccb2292175af1eec4c1 := A283Jac.step 1 4 0x4cc0e62b9eb43582b9002d6a6f4abd0265c2fbb5d681fc398367e528340e5e2d29b83366b315e8 0x3996fd0 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x2045a57b55945222f72c65074b07b8eba70074c83a327eb7b41ac2d34aec22bc442a200a52f36e835c3030889ac5 := A283Jac.step 0 3 0x47ba7eb306e1dd8b76ac122c955896a73f439329379af0e63a1390f07da6d73e0910562668b8bf36391efd91037 0x28ead2463c6970 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xc5aa95936c2c771629efeaccab8f4ca35ee2cb4a6475488a290c5a4a7707d8c9ac7daaeb978e27b41123d9e1c4105 := A283Jac.step 8 1 3 98 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x3ee8059efeb58535ee91f685bce1ea3f800388674852c367fcc6a41548fdc21b58080d7230a76cdcbbcb4c5faf597a76d35065 := A283Jac.step 1 3 0xc08d5b32ede8d28282fec221234b77943d1628908c92bc0ec4784fbc419cd540beb5c770c750dbd7b41dbced0a5fc7f8ea426 0x517881f14 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x514ab19390c2ee9ecbc5db849f302948031b90bb07f403c857257c5724cb15fae34640f5a452e3b9cfe12637c29ce3971e6c1d3b61 := A283Jac.step 46 2 10 0x14ad2 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x4155c8385998ab482046452dd6f0f52da07f679251a45e0a440a60a4fc0ede78e4fd07914f0c51696c5c1b6c3b37e9114291d7ca38dbf := A283Jac.step 3 0 0x2a34bf80f87b71ecb633c42116695175bac164a98f98f94eb0ca4733eb28d13679f981cb4798a29e736d801ee852daca169716cf4d00 3292 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xc40158a90cca01d860d2cf8984d2df88e17e36b6f4ed1a1ecc1f21d3f5f745892f4902d45dfb86b90c7fc299caeb27aad7933003bfb79 := A283Jac.step 0 2 0x439920f7b77666061a7f8e1481341e368c802fcd9ad1eda25ed1cb4408900a7012c522e2830fb1d1c0f4958423ef84a1ad19ac44a84e2 3 h17 (by decide +kernel)
  exact PrimorialPock.pock_of _ 48 2 442 [(0xc40158a90cca01d860d2cf8984d2df88e17e36b6f4ed1a1ecc1f21d3f5f745892f4902d45dfb86b90c7fc299caeb27aad7933003bfb79, 1)] ⟨h18, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness70 : Nat.Prime 0x36f02aae55bab682a57dcad9f066decdb1a46e36357e5f87aa52a52f64028fac275d3a1aa9487b8535596329f27ee78966ca0b51f1fbe1ddd := by
  have h1 : Nat.Prime 0x2147f := PrimorialPock.pock_of _ 98 2 18 [(107, 1), (13, 1)] ⟨base107, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x10a3f9 := PrimorialPock.pock_of _ 8 2 21 [(0x2147f, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xdc7ca341 := PrimorialPock.pock_of _ 3392 2 32 [(0x10a3f9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x188be02cbc9 := PrimorialPock.pock_of _ 456 2 41 [(0xdc7ca341, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x622f80b2f25 := PrimorialPock.pock_of _ 4 2 43 [(0x188be02cbc9, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x22e2c855ea08062ea5 := PrimorialPock.pock_of _ 0x5af54d4 2 70 [(0x622f80b2f25, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x233b99b3c4035090a57701212c4efc11 := PrimorialPock.pock_of _ 0x1028bc3ad9eded0 2 126 [(0x22e2c855ea08062ea5, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x67df921b643ff23cec34bede6a227e440a0f3 := PrimorialPock.pock_of _ 0x2f2bd2 2 147 [(0x233b99b3c4035090a57701212c4efc11, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0xf56854ab27dcd75baba7c5ba31fb8bc175a7ed7f4043 := A283Jac.step 0 1 0x20c7d3d87ac91a9fa6aa99f738e8591e173508e0d05a 0x25cd119b h8 (by decide +kernel)
  have h10 : Nat.Prime 0x26fd2b7dffe69d67910c1cef592d7402381093671f47e477d7 := A283Jac.step 0 2 0x14525e8d787a85970452e9e08671ae31a4056baafd34282c4 0x28abfc h9 (by decide +kernel)
  have h11 : Nat.Prime 0xabd546ee0f101f37b101a285dd1a82f8c77e351eff7992ef1d3b3 := A283Jac.step 2 0 0x2ca7712e9b402b22e243393a3bd574f8e223fd4db3eadcc34614e 0x4684 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x7b05ecacecc9fbaabf8d2a8ddbeba3a3a034cc6536fd532e9a0c814967af := A283Jac.step 3 0 0x2d28d4284c75ee77a94825280c981a290fd667992639b1b852ea751ee0f2 0xb748342 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x22eb07ebbab72a1e483d84051accc94edce7dca8f7d018804746301fc3f0626f1 := A283Jac.step 0 1 0x372a85b4816a2f5095c2e51191d3d3a8e36a5975717e25b8623bac18b281107f 0x48a95 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x297fb1e502f824a5aeb337fd41c2e7bcb311752a1a8c68f19a111fdfe1215fa117b4cea55 := A283Jac.step 2 3 0xc678ac113cd2e13bd3f97bfa703f76bd0aa75d2f9ccc00e394a56286e680fb91fe72ef9e 0x1303f04c2 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x7e5e17012643f52d11d65c7961ff89e34acec8792b9fdaf292de42eec81d8a460faf7d4e96ae4e93 := A283Jac.step 2 1 0x1016f79e0f860144ca3af07f4730d47dd4180493b034fb800248b62ece590d3e1562bb2fb9ac92c3 0x30b8ae97 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x7f72010756c976ec83b75fc919134fab67325dca09a5420d5d898e1c5b92ace456cd8734233bd366843ebb := A283Jac.step 0 1 0x12e93074629db85d3159b2dfcbba711cf1f1f7d3217fc62b3dc7ecb5826e375f2e830cf8732a23193cc55e 0x1022ef5 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1471394a3d5bb0a34fe099cd3195a8f76e3d842b382c0c38059165da0318c8b2e9f3040c1cf381caccb4a09c55 := A283Jac.step 0 5 0x4f2d573c181c7aa18202cfe9fd3eff872688c9f072590e91b15f77a59f735fdd428805be7e756a9f11f8177a2 0x2910 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1991950ee82a46b96838d606fb68a7a088d9ffe7f9c872024f48d202771790d7364e0a4c6fb9f063b81078e6030c715 := A283Jac.step 0 2 0x135ef00b8973bf56c154207adcdc94071d4c204b7e6819e07dd2ef1568d15bd3c360e193a5cf25197d06eedf9dab5d 0x14032c h17 (by decide +kernel)
  have h19 : Nat.Prime 0x57f46b6067626d898a24833dc494e1a09ac2e7ed5b9d252f26693d6d0cc44b552778452a902ba7e0879444305d431a96a9 := A283Jac.step 6 5 0x7cecd6b69732b4c165c53df64082ef1acd403008eabf5dc6d5e998fb63d146a6076af48d09ed1d098eca4350b7cbfb78d 0x370a h18 (by decide +kernel)
  have h20 : Nat.Prime 0x15a4e1feddee248dde78106d3ab07387548b0063c1d47b15b83fb8716b693f8af534c1d304e9db391913f989335982fa51a71a901c5 := A283Jac.step 2 2 0x8ef02c7cd0a46855c596d78a0bedeb364ea93ac3715aef3fa5f34d05c199f7bd2b59bdd33173e9a96167a062251eaf3ed230f89b4e 0x3eff38d4c h19 (by decide +kernel)
  have h21 : Nat.Prime 0x4cda7675fa0697cbbef05253d9648a3787319062373f790c1f3a41f9799eb94bdc61ccfde27de7646c7e4fe453cf1763ad947f32f6a355 := A283Jac.step 2 0 0x773c8c5529ce65225f43eef9d80f757768cee4c6e864bdc4599d623529a97e3f1b2c996d35637a05f675eb3e2b30a87b99ac8231becc 0x38d0 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x13369d9d7e81a5f2efbc1494f659228de1cc64188dcfde4307ce90807c81985dc7d243e2279e3ec8776102816165bcb0c0a030b95606f41 := A283Jac.step 1 0 0x66aacecd326806c66effe4dee1edffe491d4132496ece5434e2e3baac64224394b1487c80c8d0e760a84f777b4909866d3c23efd08180d 4 h21 (by decide +kernel)
  exact PrimorialPock.pock_of _ 732 2 450 [(0x13369d9d7e81a5f2efbc1494f659228de1cc64188dcfde4307ce90807c81985dc7d243e2279e3ec8776102816165bcb0c0a030b95606f41, 1)] ⟨h22, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness71 : Nat.Prime 0x443dcdbd76b4e4010ccd53c4c1b95b4fb8eb117b2e693c57fb589618b8ccdf43d69d59f88f2e73a2f2d52e7f3234487c433efbd40ec0e51b713 := by
  have h1 : Nat.Prime 0x166adcd := PrimorialPock.pock_of _ 180 2 25 [(3037, 1), (43, 1)] ⟨base3037, base43, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x28fb5bac5 := PrimorialPock.pock_of _ 468 2 34 [(0x166adcd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x38599e0cef := PrimorialPock.pock_of _ 22 2 38 [(0x28fb5bac5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6c1767bcaf33f1 := PrimorialPock.pock_of _ 0x1eb10 2 55 [(0x38599e0cef, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x43675c553df4d0c1731 := PrimorialPock.pock_of _ 0x9fa30 2 75 [(0x6c1767bcaf33f1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x25418bed := PrimorialPock.pock_of _ 1596 2 30 [(3593, 1), (109, 1)] ⟨base3593, base109, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x14aa5b9d77 := PrimorialPock.pock_of _ 142 2 37 [(0x25418bed, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x2696c53f3c8de83a1d := PrimorialPock.pock_of _ 0x1de086dc4 2 70 [(0x14aa5b9d77, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x449504de9ea3f66afb048cefe794670f42b37d := PrimorialPock.pock_of _ 108 2 151 [(0x43675c553df4d0c1731, 1), (0x2696c53f3c8de83a1d, 1)] ⟨h5, h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0xd89644014592839d1db04edb397da5d5c1c67364ca21d5d := A283Jac.step 6 1 0x59f9528f2f8a55312a8b9fd5b756dca3fca003bcefb25ad 0x328772a6bf h9 (by decide +kernel)
  have h11 : Nat.Prime 0x37c45d88bef426e8672b17875464ce81107c63d28aa8388f9d8d3 := A283Jac.step 2 0 0x5c30157abc8ac9e7e1cc86c76a2d1fe21b7bd61fcb9b55287fe8 0x41ea48 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1be22ec45f7a137433958bc3aa35c02bc439b1fac2673c64eb89cb := A283Jac.step 1 2 0x99e04606b20e0f3011307dd052d8b45d28f9d3688a072d56de989 8 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x4372d2b7179d973ba1a8d9990ff60e7398eefcb05e8de302d8b100837af8723 := A283Jac.step 1 2 0x117fb77b40eb992530905c3cc73d3332bbbd241c82590a8641aaea8b2aceb32 0x26b3f8974c h12 (by decide +kernel)
  have h14 : Nat.Prime 0x86e5a56e2f3b2e774351b3321fec1cebbdc109ce67570659904435aed0d7743 := A283Jac.step 2 1 0xfeda39eb7b7dae5d70f14674156d3ecf2d0b512453909788be7cbc398c2ec0 2 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1812c153cee7d81f259b83701dacc5f6aee811af65639f2f53f81a1e2e5572f3d7bff := A283Jac.step 1 3 0x3185f7d7400d063505539a11d98525e8e894cc59810a4a29240b64560d9e1f59c08 0x2daf54 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x282c18b6d20ea4777a74b944597a1d2e4b00393f9599a4e564bb312aa1be6b02e00bd8ec1d := A283Jac.step 0 2 0x15751a239be5541778b718f927e8926d1a631ef2b54a4f014c0e821bfd04f8a5e5621158e 0x1ab333 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x5f408e997c10b7f74b5ac34910288b30c3d588d608fdc697cd59fa7e886231b8851cd8573a95 := A283Jac.step 0 4 0x21ef731d634d093aa370bded3c19dc6935e22ed41874d499b048994daebc107ff05f846b037b 607 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x5ac75e430d63ce3686851c22144df6bed19c1423214f444221bbe905bb29f05346cabaf45593143fb := A283Jac.step 1 3 0x115dc0ea778129b9e9d1eba6b20aa6a9899b0888cd0e6be3b0a9e1596e81ced78afd0b5c3b0a16f68 0xf3fa3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x26153fa69faaa47d6326aeaf572c94d6f22ed6675aaeb3aca33542d77fc71767aada43a01032f4fbff8bbb7 := A283Jac.step 0 2 0xfceca8202776270185f4d417877530e7f6a0e360700d4730bb996d1773989e158708f4664a62713cc1311e 0x6b654b h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1a3aa87bb17dd6143fd6f755d1693b6ede82d438e50bcc2c00d4b9979b797ab02d80082d12a3fe0ccacdbd232e9b := A283Jac.step 2 1 0xa21ffe38bbe6a195e222cbe9b23436af477d4fad2a3f820ee5b3ed960723b0753e688a1d47c176d5987e1294828 0xb0510 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x5f14a2c063682809676b4097171d7771e69a414e3e4ac4612f3f2d52530068378285004ebe8e127f4ddb6c7e52bc3 := A283Jac.step 1 0 0x81bdaa8b386ef425881451e392fe5bc4bb399c199857b756ed39557252c034045836f80d86f82cae7976e9a39616 58 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x25db3bad980cc1600bd1c6693e0a9de025fd656eff7034924c8f18fc3d85bb6690435c0bcb039231f8a805bff72cab099947 := A283Jac.step 0 1 0x7e204a2bf92dc47460e365f02e46a3e1834bfc3014a2972fd3d9c61107e0498651d7ad4d385ca2a9e5e0d591338b3a7e3e0 0x65ed2ec h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1de635207c3187c0cafda7a5d4126f55b74b6f334dd7fe34d271dd7328fdd17d0e3b48419c2646635517ed67b3d36b8f6addd94b111ea95 := A283Jac.step 0 4 0xd014386825951f3daa0b51b2c39ba8dedfc1011a89e6b3f84841355ebe8b499b9dad29e3d4a666c52bc6f68290dc42b4266bc302c34c43 0xca30d12ad84 h22 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x2484a 2 459 [(0x1de635207c3187c0cafda7a5d4126f55b74b6f334dd7fe34d271dd7328fdd17d0e3b48419c2646635517ed67b3d36b8f6addd94b111ea95, 1)] ⟨h23, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness72 : Nat.Prime 0x58945dc3e1bbe5cab708f1226ab51839f52fbcf7b2cc7684242c05308bf807b1dbefd9080907b0923c3c672dba2f3eb27d9fb3ca2f9ba9f8775bb := by
  have h1 : Nat.Prime 0xecedee1 := PrimorialPock.pock_of _ 96 2 28 [(3191, 1), (811, 1)] ⟨base3191, base811, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x58d93947 := PrimorialPock.pock_of _ 6 2 31 [(0xecedee1, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1104395c2deb4b07 := PrimorialPock.pock_of _ 0x31079fca 2 61 [(0x58d93947, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xe100da73db2c330f8f1 := PrimorialPock.pock_of _ 0xd390 2 76 [(0x1104395c2deb4b07, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x185a793cec18a84a4956b4f452261eed97cb97 := PrimorialPock.pock_of _ 0x1bb55725803ac71d4f6 2 149 [(0xe100da73db2c330f8f1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x673fd781d851160151eb9ecf69a1a6ed1a6894d779f := A283Jac.step 0 2 0x45a7b4719aaf6406bc3c20c71f9e78190700a8f6df 0x43d583 h5 (by decide +kernel)
  have h7 : Nat.Prime 0xc7be41a9f1baddd20dbb130d96a9d3e46ffad5195503ad := A283Jac.step 0 1 0xc68b9e39a9a194c4bcaeac7f4c7c582d6734fa2064421 7924 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xb165ae406de120f9da58b3eb76d2e227bee83e3885f6999ee89a44f799 := A283Jac.step 0 1 0x3e3dd5937df4f1e0568cd6fca57ccb9dc365882e9968de469cd3376d4d 0xe35c3fa32d10 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4a7d3cbf749fc005bf1561184099b5f23ade00738efb93c4d4c598ac55c0222615 := A283Jac.step 0 2 0x43756cc5484bfaec7f72b32166af69eaccd6acdee5e1a2c4068e325dc46ade627 0x6b7e9d1c h8 (by decide +kernel)
  have h10 : Nat.Prime 0xb8bc4105c7a777645c8d060d9a65329d44908cfcf43a18fc1cfda42d5f7801c3484aeb2dcb := A283Jac.step 1 0 0x9c03f708a3e0cf969e8298677b354407616e36c3770978855ccc4d1f75deae7d16ff2acb1 0x27ae3279d h9 (by decide +kernel)
  have h11 : Nat.Prime 0x6854a5dd1395437f029e8f265655555366531e91d4e9caef1ab994812d6baa92c87203a6c6d7e97 := A283Jac.step 0 2 0x2b7a7cad287016dfb4d3d9bf8937b8e760ce5ff88be653af7bb83d5696c666dca011e1a29aa5391 0x9093f h10 (by decide +kernel)
  have h12 : Nat.Prime 0x6854a5dd1395437f029e8f265655555366531e92bcb36adb344da8254721c25ad598378e7bc63a01 := A283Jac.step 0 1 0x1aa89e2ec0b7293a3894e60d8a8ea4bbfbd90bee48b18e0dcf93b9745311b99feafa3bdf5d9f7f4c 16 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x72b74f8c38a60fc185f76c5697b57d34f391e952e1c7c2d285388ae304f3d733d31c1c3e3c38be93da3b5204cdc9 := A283Jac.step 2 1 0x2fd721f75ebd04675f5bbc0a23fef7c471cdb359a00a714579cfd4888bc14d571d1b520287cc3ea6c1ee606d988c 0x1197ba8db2674 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xb275ab7fe3205602cea82849b58216079fe9bd392fbd02d2764ef555499178e851b333f0dc9493b86e3ab81d8f6d307 := A283Jac.step 3 2 0x266ee1d057f162b6ab5783551170a4aebc44134ba217a1e2bdce21c17118811133c61913042db54e5a6ead2729a9ebb 6372 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x9745be5f678668e8612c8a267adb44ac768d21657977376496c8ffe64928a964c1796979adbbc50acc2325c0c9b484de7 := A283Jac.step 0 2 0x3652606f9a8231e6e3e7339f266f948b188a4c4614c67b8c355139376a5d1df9cd432b940d9be00faf600fa3c0b672aba 217 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x927bb285b27c73d20133648f51772ba360d9d110baecbe1e4cadc5e8e008ebe86dd94c02703016e240c8116340fd3b52c6b4e4f := A283Jac.step 1 0 0x1d78f699cacd2cdf07db6715b341ecc65a525d7c13efe1c0d8c7d642a7d5eb3433eb6ee7b22c5115fa674290a6a26f8da56e079 0xf7e526 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x28df4e8a5a14c9b9a65519182d639c952a7e9e699843ad702398387471bb8a15738042e3654bf92656c50f7ac419ced486c385dab7a77 := A283Jac.step 5 0 0x91841756a349a35aa9b1673b023042f08b6f7f412c27c7add6c1fd80f5420ab0fa1b87008c9496d07e5b3548a0c1833283ef5048114f 0x476e1a h16 (by decide +kernel)
  have h18 : Nat.Prime 0xbf96c028864171963baee5a154c2edfb3731868ef9bd3cfda6d988bd285e9449fd1b8117587d175307f4e34440b930532ed43c0c1d6877 := A283Jac.step 3 0 0x25e3fcb1cfd09bf6524a0d269b18c039cf1bae75271cf8fc79ff9513e725e1a8627cf717740b787e81a695c994d3f6b24d75764913e23 75 h17 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x765c096 2 467 [(0xbf96c028864171963baee5a154c2edfb3731868ef9bd3cfda6d988bd285e9449fd1b8117587d175307f4e34440b930532ed43c0c1d6877, 1)] ⟨h18, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness73 : Nat.Prime 0x7eea15b6410bff01f8cef27c3e7b2a33d990dde1d4205a578280eb9611c0f13d123b044c7fcbe3491e58a0c72aa473fee03defa698a8b2a55e73e35 := by
  have h1 : Nat.Prime 0x679bdb79 := PrimorialPock.pock_of _ 0x9348 2 31 [(0xb417, 1)] ⟨base46103, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2878e1bb441 := PrimorialPock.pock_of _ 1600 2 42 [(0x679bdb79, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2c771d63d := PrimorialPock.pock_of _ 804 2 34 [(5323, 1), (2789, 1)] ⟨base5323, base2789, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x32361f5e39bc5c25b98c0fcb4df2d4cf5 := PrimorialPock.pock_of _ 0x7248a467697304 2 130 [(0x2878e1bb441, 1), (0x2c771d63d, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2a530f8255ac68cdfdd17e3ce2c8e05f1ffb6da5d := A283Jac.step 2 5 0x120ca5d03de140058329ffd5f96855994d7ab2eb0 0xd7c9edf2 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xc5eb383a43f2d170333b16874737fcd04427fd5ceab8fe67093e1 := A283Jac.step 10 2 0x55f6e803a50050f539d2c63462983d063f194be4e5a24cc5a35b5 0x4ad1d5073be22 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x64207d9206b1be905d810f96a990949900ef59f3ba21f1efd0c49f3b27f7 := A283Jac.step 0 3 0x2303339ed7621dfdd5c80a6fb7cc6be6355d8b7444db858add7f1cad4f8a 0x8182971 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x495ade794da23e509bea54bb8d95f2ab82458a112b32eb542e330ed4acfb67229ebf76a05e1f := A283Jac.step 3 0 0x2352b4231b93a7875f615ad7dd5168f6169a8d53689b08962dd143b75d16cec139d20ccd4fe5 0xbb8cf7f4778f58d9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x561fbfd34b35cc49840e4f1b736b5cb97d22c4e7c43ae48de31aea0c7e1d79c9cda2cdbfccf1717 := A283Jac.step 0 1 0x1f34d815027e68699d9be380039e904add4d17b80e514fb137d736d2b0c5be684443fe171bdfd43 4809 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x69dc1f34ab86a143bbb0efe13d5b38f4fe35de883ee27965ea310d813111e5fab84df4042e317faa3a58812044f := A283Jac.step 0 1 0x214febd141d05da42ace64c0fa658c85a701ccbc7b72b199d55db1246eb6c43e160b36540d41248bfb2aeb977b6 0x13aa9f698ab3b h9 (by decide +kernel)
  have h11 : Nat.Prime 0xf194a7efef47af07490041a3a4276a889414b35ff5771a69913e9eeec383406b7894eb3b4d12791dd7853d0f26eb874bc4b61 := A283Jac.step 0 1 0x72cd586398724e7cf8c5ee2c5199e2758334c5c2c1bd503d8ea64fcfe4b0da7c6890faaa66a54007f2cf04da73c8c8504a9e7 0x248366b2c00 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x4b7e747afac666b246d01483234c514aae46780dfcb53840fd5f39a4fdc515dd0f2e7d762b808bde2f0330dcd4162b53d607d5d := A283Jac.step 2 1 0xcdf54c09a2fd2530b9bc12664816e3c2237a1f2bd42c2ac95288f02c58f32db715b3cd4d9c4d440e7cec6bb7bcae0edd0fe846 80 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3221f959aa87c03263062d9f1570adfb97bacbb949d0575b28413c21de1f9adb019e755c5107b193c0bf4f90a8738d3ec9f6878bd := A283Jac.step 5 4 0x1532e1083df55aa22584d08bcb080074bc5ec7f2cae9cc3d4dcf21daa76073c6ceea01caf5ce1ca4b3957b46123b9629197aac5a 170 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1d53c974ee76b93916b73f425a1d0a8a53573685860e5371f33c1f6a7c8a7feda798d69e8c138cd34d4080a2b0f64a2aaf064d8ae9dd09ca3 := A283Jac.step 1 0 0x346f00fafd5d589b27645da8e416549de8eec83cb7a80482d1e0cf8d2aeaf5f2168f81703b5937c02187127f82f2e5599e71def5634b8078 0x95c21c80 h13 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x453d83c 2 475 [(0x1d53c974ee76b93916b73f425a1d0a8a53573685860e5371f33c1f6a7c8a7feda798d69e8c138cd34d4080a2b0f64a2aaf064d8ae9dd09ca3, 1)] ⟨h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness74 : Nat.Prime 0xaad95b6b4177aef5f11581a403a95c8b2a807b43f65b87a2074e79b5f68627f97944d4fa85f5153af678d142e46679fc7fb0651abf56de42dc29d6377 := by
  have h1 : Nat.Prime 0x3977092e7 := PrimorialPock.pock_of _ 9546 2 34 [(0x4c0d, 1), (83, 1)] ⟨base19469, base83, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x48ff7 := PrimorialPock.pock_of _ 54 2 19 [(113, 1), (7, 2)] ⟨base113, base7, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3a2b8d5 := PrimorialPock.pock_of _ 204 2 26 [(0x48ff7, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xd5d17445aeed7c033 := PrimorialPock.pock_of _ 262 2 68 [(0x3977092e7, 1), (0x3a2b8d5, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xc35a115efa45f1615986d := PrimorialPock.pock_of _ 0xe9e4 2 84 [(0xd5d17445aeed7c033, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x58b397bb5a5eb6148704c74855af8e3b93 := PrimorialPock.pock_of _ 0x743d4dd70729a 2 135 [(0xc35a115efa45f1615986d, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x4c902745115f7692f42c2b95a652242f615edbc5 := PrimorialPock.pock_of _ 0xdcf7ac 2 159 [(0x58b397bb5a5eb6148704c74855af8e3b93, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x45b28b49fbb2092cf27131fe29b2a792d1416c27ed3880dfb7 := A283Jac.step 0 1 0xf468831a8aab3c1a610d4df275772ce3eba0c2ab15ec2daeb 0xe90b2ca609 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6bd0ddb4cd905b6e9df77770257a9a7eac9f67cb76f98cb43006ced := A283Jac.step 7 0 0x3321ef3529c93e59541c01fa952929776c7d85b54a4f3479aa742e4 0x18c028 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1be6cd600a329ba960614aa8c5b2f06fe85adc8df50cc1e99576d5e8ed := A283Jac.step 1 2 0x49e4d0942af096575bf3f4cee265c231776a590baa8c3facd5708557a 1060 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x10ee8d7d59f03a0a46e6ca686f08d87fe9180a680e72afd5b687799a9a2111 := A283Jac.step 11 2 0x186274f5d5dfc5003a65e4243550c1a73a9c2c29ae2c83edeca265a6070f 0x9b5a h10 (by decide +kernel)
  have h12 : Nat.Prime 0x113247b34f57faf27002659210c4fbe213f6c3ad28185e9187ef280bd5a906e9 := A283Jac.step 9 2 0x7c73b61a0230f34c188979f80622d137698d29c36ea9fb31d7d7e7f5f2d9684 260 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xb5da4c20451a6dfa82344fb7b8bb2ffd7b4f986a9c3b359b94422bca472da7a646044cf95 := A283Jac.step 1 3 0x2f092d9ea87756d5c951f9d2414695e028b54bf3fc86ff7e86ade49d989467bcb62d3ff43 0xa9335f63c4 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x163556e9561e6777ae72024eff54649f2644cf350ed621c3aa477b41341d7b157b1dab8d6769c5 := A283Jac.step 1 1 0x50966ba24c71dfa0762909143e44bf7fdf5d9293c0ca8a6c9402d9d3cfdfc4ff9ff2c4d5836b0 0x1f437 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1b3544542efc7d75e8ed51eec01d7401934a72e1890c8d27a808ca4def42987db2048cbd4690f44c5c6947 := A283Jac.step 1 1 0x8e19e0b13835b683a87c3461b4cd4fe43f9725deac1b0070059c8828e308e89b2a4f2517a8806632be832 0x139a1f812 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x23b5e9ae7dab64aac1b77b895c26a8421151b6c803dd7e70932e9799ee48bb38bfb0cc567683ae99c55a6b1 := A283Jac.step 0 4 0xf6545c2e0f69467990efd409a4d9ba1226727df044582c2de18893f70c25d72dd553ea672538984a2eedbc 21 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x81de90d593064f18fe7e46448a2095e844fc2bb9660e942de2452e9e7d87dba7ea45e4874a4102542b976eb49 := A283Jac.step 0 1 0x29a08f773cdf6dcc863b2964fdfdeebc6f4e4dd470306613278ac5275521d0033621e0ac3e55c3e45be0e3b09 931 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1fc4dff52d14d33e0caaf985af1db74157e75d84b5ae9e894f6c10837b247e4a2dc6eee590e4e00de26d15a5f220855 := A283Jac.step 0 2 0x4b323dc672fcef621ebc530c82b8c7cee5211275eeaf4acb8c93141ac39451a3763c1460f0c9f8b567b31c033daa26 0x3e9f9d h17 (by decide +kernel)
  have h19 : Nat.Prime 0xe7b9bcb00cbb8e70efd679d821b6f7d5167510192653975002e8aad04a761df7df10c4e8df49e9a293aad30e67d4d8084f5 := A283Jac.step 4 6 0x50d3fd85ad513553f8807274317cebf4f5d0176502d6dc575335989ca9d7ac73c37fda49f2d0c5b39825c49246bc60188c4 0x74b48 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x8169bc86e0c861e3860d8b518a8a2f2606d7f5f2cfa5c87ddcf3b67155bede266f628e1963ec43663f8272232dba2bb9d79934b9 := A283Jac.step 2 4 0x32eee4d5c53cc93dc9b8bfb835f5010fc7d033bb5c5c3be3c0eb367f48333cbdff356126b0935c9156c6b6a8826fdd4073eac055 0x8ef84 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x161ed4cb85f8004b65efdcaa461032a31df775f82ae2344f137e6075d532fd15a0b8f420d3c9d8ee4a860fd67ec674cf9bf75194e47b := A283Jac.step 1 1 0x7cdd90969b75f96754a11f1245584c3f9c940d5afaf6f08a0cc45f2e32b03cc18937ef1f8fda33e4eac121ad6113a9e25896399d177 0x2bc2 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x587b532e17e0012d97bf72a91840ca8c77ddd7e0ab88d13c4df9828966844d601b54f01d1ee9f2a640a694f41a510744f50437e667c7 := A283Jac.step 1 0 0x281077a2fd5094cfe74a9040a5d7e1fac492f990294fdf9307d1f31b95cf6a7da97aa1102024e0f3b71b70cd685e98f786a72c479088 4 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x822d78b1a96a355bb6e8cf4e5d499abf477e27526ffe2b6dcbec1d99583ecfb3a50c450a7bc3e02dcd0595e00d64621d73f8c021af389345 := A283Jac.step 2 2 0x122bd7f57d080f895bfa38fef0643421e6c4e47aaa47f773ec5193800421e70685e84d62786a6035461a157308f81b15a3a8959c079d5bd8 0x178a3 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x966c2b06ca9309c80a4ae40bbd2b9d2026cc75cff208e28ecf32c5f3c7632b258ed368e04f2886b1f2e4bd4f6de9cfc7ded122e7c7cc8a5abaf := A283Jac.step 1 1 0x179534006b1069b96e32112c84dcea89f6f0e3fac13ca1f38cc4056c1e3a8f1cf41c33dcc20833cde53aecf35ffabeac2e0e8517aca0ab2e2b9 4733 h23 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x122c36a 2 484 [(0x966c2b06ca9309c80a4ae40bbd2b9d2026cc75cff208e28ecf32c5f3c7632b258ed368e04f2886b1f2e4bd4f6de9cfc7ded122e7c7cc8a5abaf, 1)] ⟨h24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness75 : Nat.Prime 0x20d553f6ec8df4dd610278518babe13e0efd87744717f733836c634407d0230e467b622f9787080adde08cb349423bc93efd965375b51f301bd9d9d25c61891f := by
  exact PrimorialPock.pock_of _ 0x2637766fb29e01289293526a11fb4fd6ad48a3bb16919760823ba719fbe20152 13 510 [(193, 1), (191, 1), (181, 1), (179, 1), (173, 1), (167, 1), (163, 1), (157, 1), (151, 1), (149, 1), (139, 1), (137, 1), (131, 1), (127, 1), (113, 1), (109, 1), (107, 1), (103, 1), (101, 1), (97, 1), (89, 1), (83, 1), (79, 1), (73, 1), (71, 1), (67, 1), (61, 1), (59, 1), (53, 1), (47, 1), (43, 1), (41, 1), (37, 1), (31, 1), (29, 1), (23, 1), (19, 1), (17, 1), (13, 1), (11, 1), (7, 1), (5, 1), (3, 1)] ⟨base193, base191, base181, base179, base173, base167, base163, base157, base151, base149, base139, base137, base131, base127, base113, base109, base107, base103, base101, base97, base89, base83, base79, base73, base71, base67, base61, base59, base53, base47, base43, base41, base37, base31, base29, base23, base19, base17, base13, base11, base7, base5, base3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness76 : Nat.Prime 0x166039d91edd27447d73547aaf1e71786341741d57ad2f9b72705528979e0e9b106c41bd3f8438bbe411b0fff6b55210207ac4f4e6847fa01a1910d847ea1d := by
  have h1 : Nat.Prime 0x1a34b := PrimorialPock.pock_of _ 154 2 17 [(41, 1), (17, 1)] ⟨base41, base17, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xb07ad15 := PrimorialPock.pock_of _ 1724 2 28 [(0x1a34b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x171613be661a2973 := PrimorialPock.pock_of _ 0x5ce3e 2 61 [(0xb07ad15, 1), (0x5c4b, 1)] ⟨h2, base23627, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x51fdbf14d92bad3a493cac60b9 := PrimorialPock.pock_of _ 0x38d304bce68 2 103 [(0x171613be661a2973, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x21f78781091c44457c71851a1cebbd2a351929b := PrimorialPock.pock_of _ 0x6a0deed9eb66a 2 154 [(0x51fdbf14d92bad3a493cac60b9, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xc8a017ca95df84feab565d8b7cc8df54c1b56847f7 := A283Jac.step 0 3 0x3cceac5418ed8dc9b76982b26f6b6bb65d7e714e15 0x5e81 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x23e4cc61a9924e5e440d629a455b2c4c22fac3c9c45260d := A283Jac.step 0 1 0xfa6ad7c266e6e2b6859b6b349eb4e76c04b4f766bd1594 0x2dcd0 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2ea0d7d23892594e77ac7c702dabb1f1b633f9e006b18aa6ee67d38fcab5 := A283Jac.step 2 1 0x66287d6571a46c0808b132cb5612e2a34ce45a737a38eec4ca521ddeffa 0x14c8f801564e3a h7 (by decide +kernel)
  have h9 : Nat.Prime 0x7a84af7aff8d4cea4131722a867e3bd82345dfb03980e58cf9465cff94a28b7173 := A283Jac.step 0 2 0x28357d60367c821518819338e93dc3f44fef81f34145e5420122d4e427ca2b337d 0x2a0a74d h8 (by decide +kernel)
  have h10 : Nat.Prime 0x387928e2b1cb2173fa0cca9f99fe2f959fd353455431117d0942048c511996dacb53 := A283Jac.step 1 2 0x1816a0dcd18982a7167b58d28f4de4103371f1ae50c5682ea874b6f30e985d209f8f 118 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2ec6c3107cf9db6e7b0e5658e0621d53f3c913cd9552cfd597cc91a5769f971587ddbaa1 := A283Jac.step 0 1 0x625e8925cfb7a08907cdf777178b59f6a5551086ee44a154c587b14923ed74e4425f6ea 0xd40b h10 (by decide +kernel)
  have h12 : Nat.Prime 0xa5efca4a5d6c65a70a4a42194c4aa64c89246ba603ee71d1e473e4ef0291017e2987f166feafb := A283Jac.step 0 2 0xe5c4cf3b9b2183aa07d31b6d5a11679089338fba06de91c6cf3c7ad95db8b062fa18f9f89a4c 0x38c254 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x4533d7dff57b65a842d8ece5263208dea0da3cd16a4e85385f17448c0799db200edd523a0f88bfb69eb71 := A283Jac.step 6 2 0x111c6a4f0acd7c012cbd2dfc121a1d46c3754b2ae92ce666a16c6d381e36e742ddf8eb47124222c2398a7 0x6ac33e6c h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2006a7926440a019cafd246344149bbec8ef94a40061a75f800405a4fc89c275427b34561e21c8b54d4d952a006c65 := A283Jac.step 1 0 0xb876d41e76569c0fd2e8c9503d23aa89f9d05321c1d37eb08cc3ede5dfb2e3b4eedce9bfffc68cb6c831c44abf063 0x76792e796 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1c2919f4aefafb46ee071ab0f0eb06fa7ffaf9f93cfdde05f6f63c90d2c960c6276acb122cce3bed89d1aa25e600190405 := A283Jac.step 2 3 0x8a8e674cf49d5c9f39d4ca0631e8b1b9634cccc0bc360332a85f412a89175783e1b2228585a07b2e46f915a63d002edff 0xe11a h14 (by decide +kernel)
  have h16 : Nat.Prime 0x3bd51e4fe394f61cd519211243398398bf3516efb4e537aef6e8b6aa17d2a362389fe60606bd6cc8efc396963bc8d995e6b488824bf7429 := A283Jac.step 2 1 0x13d0a7d50a3f490fc8b1cbc02fa5886ba2a1e9c62b97909f6ca076dba7ed51b7461b2a1cd63314eaaefe819bd884fdd8053a68b9be6548e 0x21febcccad77f4 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xb5707aa68482c4ff58d9ef00906915a69fbbeee8b04fa3868b6f9b83f0ef9e1791ba74fd8c6b51d58afacca0b8f48ccc00b8b722866a7edbc35 := A283Jac.step 4 0 0x554281fed142ddc3cdb04fc045a51cf6997bb03fea13e4c744bd7ad6cb35258ea99b04ab3060829f7c7a391e3a6ae8228f53c25ddf972dbd6a8 0x3084f h16 (by decide +kernel)
  have h18 : Nat.Prime 0x194572954164d6c030b81ab1ec1d22ebfd2f84fe98ce979eb55bc38118885f697c69fc79dcc97d4ac8332dff50f80e8263ba81508c037a0f0dfe7ff := A283Jac.step 1 5 0x258c1156d8587bf4bed572cf2167cab3eb4107673480ef51b5d100df64b84747c16ac9a46c4d326e654d37084b8a91d7593833167af9070eb97209 9128 h17 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xe2ab5e4 2 501 [(0x194572954164d6c030b81ab1ec1d22ebfd2f84fe98ce979eb55bc38118885f697c69fc79dcc97d4ac8332dff50f80e8263ba81508c037a0f0dfe7ff, 1)] ⟨h18, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness77 : Nat.Prime 0x227f08630c9fe7de994bd427a3fd5207c06f895e388960734414bf5a130034840145e109b208e3f43372979037cc60f1ed9f62b7f95b7be9cd0b86d7557294bf := by
  have h1 : Nat.Prime 0x2c819 := PrimorialPock.pock_of _ 8 2 18 [(0x5903, 1)] ⟨base22787, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x8da22a5df1f317d795d5 := PrimorialPock.pock_of _ 0x132ed7164 2 80 [(0x2c819, 1), (0x8041, 1), (0x54c5, 1)] ⟨h1, base32833, base21701, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x26dc16ac2660c17fae3f1a2b2b1 := PrimorialPock.pock_of _ 0x463cff0 2 106 [(0x8da22a5df1f317d795d5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xb2adfc4d864b14d8387a258053d99102aacb69 := A283Jac.step 1 3 0x315af830f090ba6e0efce287bbdeea80a3a90 0x4991af86cdd0 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x83ea73453c256e63a1b22dafbde7a00ef8182c851 := PrimorialPock.pock_of _ 3024 2 164 [(0xb2adfc4d864b14d8387a258053d99102aacb69, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x37be0820470e0cb2f562b6ac4a7872f2362bc1db1e6dc8b92dc5 := A283Jac.step 7 2 0xc23d01df293c0e19756b6700ee0ce6a2464a45f9a9a3d28ec68 0x6c2cdf8fa9a h5 (by decide +kernel)
  have h7 : Nat.Prime 0x87df33cead323ef436209d43f5977ad1d3d79513c143dbe955ad9 := A283Jac.step 0 1 0x268a5b94df09ce2713ee1cd740eda84a9eb991a2be593cbdd2284 39 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2ec139860d66aabb72bbecabb171f6b1a5400b5e6085abdd021ee5e9838cb := A283Jac.step 0 4 0x67a66989833c17edb0e2bcdddf5707c408877b9681c2ac2d2ce19f5339eb 0x58178cac h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3396a608ec687b5cf5058ef6b11f3b5786dbfd18367780f692f581f79293f0a3c1eedb := A283Jac.step 1 4 0x7f7c2aff2e61b66a57c56049a6c4d3359dc148d22fb8da3e33f7c92cd631b950eec33 0x11a775c422 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2be5116b03dec24d85454ef4cbcd67e4cd2e53209894601793c39d6a4ced94bb507c840c4dc9 := A283Jac.step 0 1 0xff52cb7266d325d42afed7d4bf8fad722e99f9de24340b1a5881976135119a91b0b1b73f369 0xd9d241 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x57ca22d607bd849b0a8a9de9979acfc99a5ca74db7087188cfb07cd4c18678af0a1bf818f241 := A283Jac.step 11 1 0x1df4b3a84e59a4e52c7eb51169433605dcf1b26fbd7c917ef048876a51986a255c1da9187e5 2 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x8e58e1e0db9e8f117b3a601491181a53fe4758a2ba50986e42a792b4a0d486b46aa112c0ebebd771a49 := A283Jac.step 1 5 0x2b38f0bf7080b823e6c3f2651fdda0e9a788b01282bd1b9e6db3fd35c5f6eb1199bac1d09bb6fafbbdd 0x19f17ea0 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x31506ac096157e305e60c9292004099ef9275784dfebfb76f1015b8562c9e9d687dc36dc67deef4ae230229 := A283Jac.step 1 1 0xd9985dda0882e6630883d8a6401283773b7efc4bfb6424c022c952a57d4d619c2bbddcfa5b053e9e056a48 0x58b0 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x158dfb38ff5992f0da3063ccc6ab63c8893cef23e6f39f4fd0d35bfa6b8cfb64f0d86ee8f29a5de86d2b7190679 := A283Jac.step 1 1 0x3d22e6487895bc74d690a0f045cb6c59323be42e4545d544e1e63be9212e346a67b1972444e6386282a207b137 0x6fe5 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x9c5fb14c69c3e1c212b456d6d232460fd00c1bbb9a324fb108e397abbafc931942612f7d938de525c35880b59c10c5aeddd9 := A283Jac.step 7 0 0x4acd5debce522b95f884b533105d0e7be792293ca53904f56d7fb05ca8ee45851d7a9d7ef903e0aa69e4bb2d1680c430acf2 0x74138b0e65 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xf3b9255618d84cdd7b271358d19c5b32a542df3965546a34ecf1f72153dec30aef61fe7e7f3e1d1b79d0f49aff6fb2117d9561 := A283Jac.step 0 1 0x33a94258cfcd060ab68352d003d924bee67cb5f6186b20d0ffa1cbddcf3203f9c253688dc21e98be38603dda102fc3086dc1de 399 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1586d1e1c1313c2db98a7e94106e94f653d67faedf210d0861f3db62258d19eb5c9e7c717e9495f2f38125a6c0b208c004092b272ac7c35 := A283Jac.step 0 1 0x2898f19295de6e9e98913c99bdcd9830537192e10d2d31337b767ec753160edcc29b5d2927698a2aeb26fb8dd55469d7391105374008ec 0x169c68e13 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x409c5af141733e8df8fdec50382f18ce573005b6c10166dacb596da5bd6a2485817636014f0c73e0eab9c9c8f99851a1f412e863f992d38722aeff := A283Jac.step 1 1 0x10b4cc323363a3b9ae1fd9bb6808915b93c46f600a6923c5af36535a569919053970f1ad7560eedd9c57344ddf35bd04357283da286b2db04e8a25 0x3005de5c h17 (by decide +kernel)
  have h19 : Nat.Prime 0x44a620a0558a7276d88dcb153bb20a5b3ca306122d117d48780f04801944e532311b2488f4707799e83edaa9b43c0b9f9b2498fa9f3318328cdd3fb := A283Jac.step 2 0 0x10e9978fc11f373d2c9ec90cbbc34d462710fda355b46eed7820c40548fa5e2b5cd02a16022970a45ff5e3f5efa2601d11f61bcc7144df3a12ce148 17 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2e86971ca9f954938bc41922e3f52a04d5987c9d518b5a689d5e2d8cd1203dabc919b60c01e2914ae98967482b18480f712de6d6ab06919ef678e2f1ff := A283Jac.step 3 0 0x159d1711d73efce3ccd6fbade4526f070172e78b19d601b9d59db992bbd52bf5e289657a42ecb06141c1c4dc42fbbe43441f5bf4b93791fac67d615575 2776 h19 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xbdcf42 2 510 [(0x2e86971ca9f954938bc41922e3f52a04d5987c9d518b5a689d5e2d8cd1203dabc919b60c01e2914ae98967482b18480f712de6d6ab06919ef678e2f1ff, 1)] ⟨h20, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness78 : Nat.Prime 0x36415381c712a5834b6ca32ac5d02e97c1aad708ff95427c4ce62447b74ec0f531639d3e4477737c7322957a87ff07bef92ac24a8d46172262e77061161b27b557 := by
  have h1 : Nat.Prime 0x7eebe60043 := PrimorialPock.pock_of _ 246 2 39 [(0xd28b, 1), (0xa099, 1)] ⟨base53899, base41113, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4a432b := PrimorialPock.pock_of _ 54 2 23 [(0x1600f, 1)] ⟨base90127, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1290cac1 := PrimorialPock.pock_of _ 64 2 29 [(0x4a432b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xfd203f28893010461281 := PrimorialPock.pock_of _ 7040 2 80 [(0x7eebe60043, 1), (0x1290cac1, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2a03387e2b54325d97ae8c16a99cbc9e75573 := PrimorialPock.pock_of _ 0x2a7d565addf771872 2 146 [(0xfd203f28893010461281, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2ef01eecf676eb85db5fd8a5ed87aae007ccddf5fbeb := A283Jac.step 2 4 0x12480678fd643ecd16ad175cd7c44767747a3bc82e5 0x11e032f6 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x51107368ff2821828d7ee80b7516309c15036dfc63c2c93 := A283Jac.step 2 1 0x240c754b0b6b7bc5489db0826d21223e24b5a13316a80bc 7074 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xd7dc13ab7b6c6d61e42452ded9822a82dc6ab237502acd33226d5fa9 := A283Jac.step 0 3 0x69d478797ae8b799f2c0ef3736229239491eb9ccaf0b2e705a9e809 0x2a9aeaf341 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x14a2c444d01ec5ac248b2a66ac3e4d1ddd8262e8f6c18bcc68870b2521c6c6d := A283Jac.step 4 1 0x154acee0b8226c3b1765edb080b04bb2503d2252e3f9c2b18581d2986ebb3e 0x1879208 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x24a443a06fcba3de79a35b79ef375fce59f139becdb23d53ee2ff45fb11c2a0f75 := A283Jac.step 0 2 0x6bbb1f2765333f4b758814cd9e0d4da57c70973837df387c9d5406d41031be84c 7273 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x78517ce1ad00c25a04e5efd0009095d2d325718342cba195888382eef2b31df3907c7901ce771e7 := A283Jac.step 0 1 0x748e85794ff799b3f3dbb27302f73a47a034ce3f4309c4a6955ce28673dad9b36606f967251694 0x3489d2b9af1c8c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x84243f72c8eea03a5a795a8771b0c9cc9740c209d7b810cb6c00288b14b45fdf3437b6d8ba3b8905fa2e20b := A283Jac.step 2 0 0x1fa637e2e6f08be8ab8e393153b0f88c2abf83d5d288f73987846d0c8271adb32cf7ac82ab2957946c823f4 0x11928015c h11 (by decide +kernel)
  have h13 : Nat.Prime 0x39cfdbc237e866198795179b41bd5849822c54e44e60b9e5c594b1b94bc997c116e6771989741aa9e60b2ee7 := A283Jac.step 0 1 0xdaeff2b0098853d3770e66195b557be83fd77c0e4d60c37f1c20a23bbe80565ac409f7ec14c0d503a64c4ae 7 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xd1917ca00aaa721c8b7c7592ce4e600a77e0b3bb9c1e8e45b152e26e59f8d8257d7d7d33346aec1be550f2f827 := A283Jac.step 5 0 0x639402a5621faa55d2633ed2c8fa7aacd94762e5f82af390ae43b4b029c49d45e72397e583eed0067f3113b316 928 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x118957ec27e946bba6558e8321ca195e875878def0df87327bb3adb9f085dcb7528bb779620d0139957386e0b6bef61fb3 := A283Jac.step 2 0 0x1fb77d1bcc80a9d919155da3143cf36e3baea8d232cdfd746cc383a6e4c7a0ed04d0732c8f281ef414cb04139de097988 0x156bff2c h14 (by decide +kernel)
  have h16 : Nat.Prime 0x111533107cb6a1db53a059771a85dbe2aa2c8c87ca36b2860ef6b32f214dce0889f9e271c04a0c031d8710434a983c71ef607f6d := A283Jac.step 1 0 0xcc870342675ee15974da2ef5de5a6f64f52df8bf3a02c4cbd6063ecb89368e681f92bc77b15921ccb4fb638b24ad6c9f30e86b 0xf96084 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xfc8a6e0ed42dc977e89e97980750b14b33cce4e1cd1bebdc64667d15a3f5fac4052fed4ff61758eb8f2a86785a99c23f3b5fa4bc162d := A283Jac.step 3 1 2 0xec888 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x45abb09cd74921b4b48cc0925104a2e95f2a66a4cb35d3f1ad32c645e4141830140e389d91912dadeecc98dfd7e4d67db15d6847562f01d := A283Jac.step 6 1 0x1d98a5ff6079cbe1d5e4ce0371b515845d9f9b3bb070618bf960a8da82fc63f24485c314030d852987f848d25ee2203a48b26b6ff72d6b2 1130 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x187e5c1723afb5d987797bb3707ba1460b74e815ef70ec82f6e3d9b4772ecefdc15ca9790d9ab1118b152e45672be7e78e57353ef1ded7919 := A283Jac.step 5 1 0x3b4f05c41e9ccdd099ee5bda69e885f3f7b3754afd2d49f09069b004316e2881b520533419404bda134d6c198601450abd150b78da44f108 90 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x7c52d104282fe3259bc97fbef2a1d7fe247337e9a49bfbcd9f50d3daa67b53a2ea4314353aca6163a2210614a834fa8083362205188b8342c0aabf := A283Jac.step 5 0 0x342c015758eab55eeaebd61b29b212ac26cd3d7718c82105035cdb89e86fce63cf9d1d50c7f51c5fde45ab0717e7b8ea04be65bb3e9559faddaff5 0x51364c h19 (by decide +kernel)
  have h21 : Nat.Prime 0x6f2e4fcba7b05332720182add31b9c18d6b8c9d081a53e7f32a9587559420e45b901645b34d64d252732403fc7ede17186e050e164292ebec70e62497 := A283Jac.step 1 1 0x2045df656b5bdf12e5f3479c8c6841c541a131a22083db9486699bff1e0be4b994af15b1a04a3a93cad7c9b4babdad0597babe06fdedfd087dd9cda06 3663 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x1547dd45fb18bfeca7d24a03456848e0c1195ea0e8d0a0f658b269ee7615a668dec3268b01fab72c53fb6508f70929f4653c1c7a9ce6acf535eadf2b01b := A283Jac.step 2 2 0xa42612a8edf28544ab6a83ab708e9fa5eb7be624c3fbc0f9961e38e9b37a13a130b737d6ae55975e1373a7b4552b5467b899e90242083e7e618ff60f40 49 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x3a85a08072840fcacd824b88fedec86a1305c43a803dbaa573eaa34fc4bb8a2ba38c13c0755019ee8e4bdffd9a52f6ec9f2e9dbd71527a4dcb0ec339447f := A283Jac.step 5 1 0xbe3d7a75095487ffbf1cb5c1aef018dc3f0d86a2000005a24efff972b496823486654a9267a4c8232c56127bcd2122fa526343104906c0caacff5c541b 44 h22 (by decide +kernel)
  have h24 : Nat.Prime 0xa0ef79613aeb2b6db5264fb8bce4a723b44fdba0e0a9c146fec5411b5d03bbc1be08ae02c2a73c394deaf15374fee2ad3c537e6c90bb355d89a251063ca69 := A283Jac.step 1 2 0x471fbde2bc6290f03d2ad6e5fa21e732e023d76f106eb965d1e5672b84fae3bc3689a825fb86d413d8ed9487d80148771a116ea05742e79e9650c57b913c2 44 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x56ceec02d81dd59edf1438446fb37dbf9c448b4198eed0c6e1703a0c587e01884f05c863a0bf1f2d8504225da664d9318eaad07748702503d1724d68235ea5eef := A283Jac.step 3 0 0xfba6f1ae681d9819e82cbdcc982fb3a99af25d9e8d833a89200108868e79575a5876d2c3c03f469403bdf912134e88525720aef28ceb32555364301be3625ea9 0x8a16 h24 (by decide +kernel)
  exact PrimorialPock.pock_of _ 10 2 518 [(0x56ceec02d81dd59edf1438446fb37dbf9c448b4198eed0c6e1703a0c587e01884f05c863a0bf1f2d8504225da664d9318eaad07748702503d1724d68235ea5eef, 1)] ⟨h25, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness79 : Nat.Prime 0x4cf046d32a7ca7dda1abad93e658b926056a1bd8a8a3015256d88b2fad8202d6d357eb18614d76261df5fdced593fed49e20a1f2ffaaf0be9912ca797218d5a81fd7 := by
  have h1 : Nat.Prime 0x88307 := PrimorialPock.pock_of _ 70 2 20 [(613, 1), (13, 1)] ⟨base613, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x15ec7c27a1 := PrimorialPock.pock_of _ 0x29360 2 37 [(0x88307, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xb631f5f := PrimorialPock.pock_of _ 770 2 28 [(1093, 1), (227, 1)] ⟨base1093, base227, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4022684dc30cad531d3d := PrimorialPock.pock_of _ 0x41c4 2 79 [(0x15ec7c27a1, 1), (0xb631f5f, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x13401c614110e701ec80b41d1b := PrimorialPock.pock_of _ 0x4cd722 2 101 [(0x4022684dc30cad531d3d, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x15ea67fb204e7b848cc08904e556a6d1 := PrimorialPock.pock_of _ 0x1237170 2 125 [(0x13401c614110e701ec80b41d1b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x317ed7fc20458fe645654a6e9c2c4d329a1115e7adb := A283Jac.step 0 1 0x6e59db1f1577dcb612c68035792c81ab51fdfd2195 0x2422a08daf87 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x22ab28a8c95ab95afa7b82b5249b59f98b61bc56a179b9 := A283Jac.step 0 1 0x781432a4e2e3598a01597a6f66ba8d892b4b7b326e688 2869 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x136fc735fba0d656ed603b98e68a2c7f16faba1b407a0dda9db49 := A283Jac.step 11 1 0x56d5b2dcfc9594c896a158835cc09d8d22dcd8dcde82e578995f 0x8f862ba h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2bbb80397629e2439618861806b9d8cac7e730ef7a47ab01076d493 := A283Jac.step 2 1 0xd51c25e2e8805c62ebe8484c43e1ac1ea60cb89964cb16abcb9656 576 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2b0c923890513aba87c023ffa69f12a85c94c236263c3b341f655df33 := A283Jac.step 0 5 0xac62198ed9cf0bb88429aea1b85dedaf78d1e32fc8bca5ad65e664dd 252 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x614159828b8192d691590313ba1415baece3ba63625bb5661f6798a5136e9 := A283Jac.step 0 1 0x19fe001685877da11e05b68c2888df6a3d733d33a1818c5100d0220c582c2 0x24259 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x6d0905dc0d6b5aa1b29fed2523c3f884900bbd7fc0ce400084de861c438297ba5 := A283Jac.step 2 5 0x535404b52ec4464a1130208bd3408fcf62371f45e31880fc1bb54901b064adb9 0x11f02 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x4f00aeacdb3276f512d16ee1996ee85ba2b15e281d47b5f12261fc04128add4240f7c0a9 := A283Jac.step 5 1 0xbfa81c3d902e4132f028caed9b5dcebb565373d16d8cfff407a62a01bb1560b58f738f1 0xb97cd12 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x648d72c952e4e095dd05be77c0882a8bb031d71afe6c3a20c280581cdfb656688af88059bc72185 := A283Jac.step 2 3 0x24528cc42fcf5bc7090bc896e3f10d78d8c1ae98c29066bfd74514748d8a99a4e6a5b40c6acf201 0x145d4832 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x43439f092cb39b3c401a17a99b8b1675f19d5724be515f2671060b8a8b03110e8e22766237bf52db49 := A283Jac.step 9 4 10 2740 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x45c19895c1a8257bc93dd323a9a4eb57a9a446851443504c92a341edb8624c5c4b2c2250296b587bee7a9d1 := A283Jac.step 1 0 0x22503823146abe5cae471578096f54670dc2ada6d9d71ca25583db46e00bd3370e301282b2b0d866d7c4923 0x1097c1 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x782a7fd9fa9aa8923dab80b86f3d196a033bfd7b3fe7c246bc965b8d4ce2f369e74c3714e639bca9a2c015d21 := A283Jac.step 0 1 0x13b412aaedb139e32dd540b0f821e1b2f097f3838eb68c12b4149a10ef032f8023791c9171d3b2cce6ca033b3 441 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x12ca03ab8616e38e753de75d7e8f2b7fb72b56da6fe211aefe1b3675230cdc0b5e88d20ff06e9cf64cc2521664e95f := A283Jac.step 1 0 0x1e6be6c86de6dc7a5fd611e62b2434e09c1d7fa354785ffb0681fe1bd7294da916ee0597e2aa395aa25b5f70e33a0 0x28073 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xa97df946f766abe39951671dca7bef8a3753089b97f6ea19adbcc4a979f1e725a9fe00337e4c597fee0b12305a0624528ab := A283Jac.step 1 1 0x375461c5dc0f55ac39a9c6591b0f640f233585cc09e7f3061236a7b4ac2989b553e6695e559b94e7854e34aadc550cefd67 0x905506 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x2b94af1f7a4efb44768509468df75bf886f7ae9f99d3f1f378492ca4f565f81f275eb23332f4c07cb5a47ad78cb4c886ed43997 := A283Jac.step 1 1 0xcada84a17a5e3e6289dee82b2ca03f50e107411a83be522a829edcddc37f225e3ad915ef20141c498053349fe69261ce40a172 0x41d3 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4b6094372fb2799497258c05b661073421790598d2be89e232d1a0284181abf6fa83152a94296f02f61ed7708ac347141608ab98c457 := A283Jac.step 5 0 0x17d18766ca35424e9ee6e0279ce36cffffb9e50397e4f991944639bb395d43873fa79f484bfdb7d2e811a9d8d2390edac9ae414166c3 0x1bac6f h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1dcd4c399daca94fbe8e494f562e76b01d67f0357efa7355dda59f39f928118ce8f690d25ec6f96856e705dac1a905f622ccc433791d117f := A283Jac.step 3 0 0x43faee6d80bd9a86ec07ac302d468150e947e829d9f1017506bf21c93bda3b9278d2682e0f66adede02364dde4cab3acbb9011b4ea528fb 0x6537 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1aca2c254adcd5b2cf2ba7a671588471106f0ece16c4e2ed8fde81c1fc9ddfd3a657adcaf4f529b52cd1f6e19c8905dbbb07222d4f85a9922c3d := A283Jac.step 4 1 0xc5355fd5a94b6a8c6ce7b66189fcbac7bcca97eb9416ed0b040aa90de11960ef66831594fed5a00c8fc80d3ac223bab72ae680c137a302b8056 0xe620 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x15c443de4cd36da1485378373c17eb9bdd5a3c07727ff86104e4c96d9d3cf353beaa594c05698448c7c072f9aaa2d7eb45604bac6b3922b7cafead := A283Jac.step 2 0 0x2f5a96096f259a008fe222a9ab742a3f401b5bab29befde70201e22b672a47f4759de403cd7a95e7212b9fde636c4eed9aad1c053a072c10bd4e 208 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x11ac123dac300cc40cb3573edc3085d0c3d79cddbc3bb057e432fd0f21f4968ea335d09f6feaa503c0c9feaf5bbff4d6532edd25deaba64db78431fa8dd5b := A283Jac.step 1 1 0x1558298133cd13aa4d2e7ba600fc4452258fa684624f683590486ebd5167f5671aa739fef0947fa7bafbe234c2eb1f050a555eebaf85347a3cbab929c279 0xcfd814c h25 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x45a89962 2 527 [(0x11ac123dac300cc40cb3573edc3085d0c3d79cddbc3bb057e432fd0f21f4968ea335d09f6feaa503c0c9feaf5bbff4d6532edd25deaba64db78431fa8dd5b, 1)] ⟨h26, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness80 : Nat.Prime 0x718380e0846dcad3fadab5979145aa20fce073cad7246f991728967be3f6f0ebde72fa91cfbda6cd1b96d8e8c1f4182f98d80942037179cf900634f3cb85e3733c69c7 := by
  have h1 : Nat.Prime 0x2d68f70d := PrimorialPock.pock_of _ 8316 2 30 [(317, 1), (17, 2)] ⟨base317, base17, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1cc3ab0d647af9 := PrimorialPock.pock_of _ 0xa228d8 2 53 [(0x2d68f70d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x22fe32d1227f4b5a4de3675f1f := PrimorialPock.pock_of _ 0x1376f2e0db18e 2 102 [(0x1cc3ab0d647af9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x77ddd9a6c1124ceb2688fd2860c53d0ee92b := PrimorialPock.pock_of _ 0x36cea363396 2 143 [(0x22fe32d1227f4b5a4de3675f1f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x39882e03b42ece640984cece998a5263f2681350b65 := A283Jac.step 0 1 0x1b84e6a73358176107218497b5c4988e05e1b80cca0 0x7adf157 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x91ca25c8277cfe319f8b3fcfdb3253372d8e932b66adc2220d := A283Jac.step 1 2 0x208dd128129862ce1cb2cd58ec74f195921537c41e536f2ee4 0x288b8684 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x44e2a58f23e3371abd072e2c8d1f9f58f13bf103ea0d5a069fb6330ecdd04c7d := A283Jac.step 2 1 0x86a4f8cc4e3b2908b249fa64b5e851d663feb4a61e6b9d040ea022f0cc295d3 0x78f5a3fbe383df h6 (by decide +kernel)
  have h8 : Nat.Prime 0x4db5cb4d41102e0b59821222c7079a40e22de2204cec116ac75ab09efdf6338fff043f8ae1 := A283Jac.step 2 0 0xa93ae04f9d974af702efb1293ea78b2ddc39b9f11dc89cbbee9a5bb76969e656e40324f5c 0x120cbb74dc0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6268a763e4d4ad4eff6967576a6af0a70a6c7a8ec9711aeb1ae44282177873086754e8271c1d3 := A283Jac.step 0 6 0x7b4c6da40538123f599afb4ef4db05547f26f48e1aad8fe71f275d9392d69b1eff8a3f15d029 5187 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x14db1f7492a0baca2755a8b8bb086f893e0500aa9e068ffd39d41c1d41211f44d1a8223194d5da447c98cb8a1 := A283Jac.step 0 3 0x2ccb724c367dcd06fe0efa5c5c351de77f5ebb108595ce124885741bf70bcdb81306bf38593245ed021e5b44 0x36412883c140 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xc72274c6bc44497c4eb21188534efb7516fb23ed11f80a200748e3be8a2452eada05079dbce87059ea4d2be249bd := A283Jac.step 0 1 0x557906b03532449b4b87fe148a4ab81f1e88b52af79600d68bd1f8514e6421b881ae057858cf35f224044af49284 0x98c5 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xff7c0bd42cf0984bb4b2e31067e9f80b0420eae29aaabb752f966ff728cab4e5d6504ff8e1dffd1c25b872fe1bb2030d := A283Jac.step 0 2 0x1c9eee26059ebd29d15d3b90f7e79cd64d611dea2ec427cddb9662ce5c3d2e7edc63127da96af4bee836533d55b360b 0x14871 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x338ce402f276a6767ce98d1aa17bdb9fa4e7ee6557bfc078aaa2d5bdc2f438666a29d331a4ea183ec8538fb64e0ffbce2806fd := A283Jac.step 1 2 0x4a232636a49fe951b789c9a0188bff42fd02e924263848389782653143ee0d222d5a38fe224cc5b6d07c17881cda4707479ae 0x33a784 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1c6a3cfe8fdddea977c24c4319dae182f349c7abe46a35fb832e611fcaf48e95344696e74536f55514ea05dfde80e16b5fc6d10a5d := A283Jac.step 5 0 0xbddd095501fdc6e91c3a66cde879acf14eae565695c45caef7b37844d712cd302485ff0832e601636d8639e435173be3dff01e1e3 0x8d1c h13 (by decide +kernel)
  have h15 : Nat.Prime 0xea7223eb913ce825339affd710344e4ea06785661ca03b11021933eac31dfa797e0904f86369535521423fc4a112330b8722f03645e0fc89 := A283Jac.step 1 4 0x4a335a8a02b5f3e46cfd03e9169d2514c26d58f442fd1a37a497c5a9d2941776ccd7d6bd518733e55139d3f187da82123115bafe16191f5e 0x8403320 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x68fd08b370a759e7dee51a97cb0bfd7270107e3d806eb921bf1861fc68c31ebd139a27675795e17302f027c711d7cbe8f4ca622f4e6446569109d610c357 := A283Jac.step 0 1 0xb69ca16cb110ad87cc675351b9b2c4739d84bc460e31455f5c8f486e974aa59ca191363650da2c25b392ed4f95380362937217ab1ad25964e5598cd8a22 0x72a403e9e1c5 h15 (by decide +kernel)
  exact A283Jac.step 3 0 0x4b08e0de72f3e60c0ebb31e0a9b89cf54dce67504dd1f243bffdd5149f88286d4fe1f352082a1b64de9bbe285c9cf569e5359a86ed87541bae81fb18f2805e971a0c8 0x114c9a7d218 h16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness81 : Nat.Prime 0xb8dada9d76e788f8f1be2cdbf8af776335a1e4a636dd0f2afda78b84e448805cd75afb701fe67b3a8b29a2b83323e34341f48f378ccbd69a0b174bf35046a2fdd4621afd := by
  have h1 : Nat.Prime 0x7a947 := PrimorialPock.pock_of _ 78 2 19 [(157, 1), (41, 1)] ⟨base157, base41, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2df7ab := PrimorialPock.pock_of _ 6 2 22 [(0x7a947, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1cbacaf := PrimorialPock.pock_of _ 10 2 25 [(0x2df7ab, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x346e7 := PrimorialPock.pock_of _ 54 2 18 [(97, 1), (41, 1)] ⟨base97, base41, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x6f6aaf := PrimorialPock.pock_of _ 34 2 23 [(0x346e7, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x219d9efb1a44814ff := PrimorialPock.pock_of _ 0x2b03e 2 66 [(0x1cbacaf, 1), (0x6f6aaf, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x63139 := PrimorialPock.pock_of _ 24 2 19 [(457, 1), (37, 1)] ⟨base457, base37, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x306ef7e8b5 := PrimorialPock.pock_of _ 28 2 38 [(0x63139, 1), (0x4783, 1)] ⟨h7, base18307, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x60ddefd16a1 := PrimorialPock.pock_of _ 32 2 43 [(0x306ef7e8b5, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x13227cb10fad5d5941257dd59a1e1faf63b := PrimorialPock.pock_of _ 0x1811c006 2 137 [(0x219d9efb1a44814ff, 1), (0x60ddefd16a1, 1)] ⟨h6, h9, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x4bf98206dec15bfc1d37b0767f5114554b98afd5fca3 := A283Jac.step 1 0 0x3d6ee731933de47526de9195ac56e97feaec246f6e8 0x3f8738eae2 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xc17f77297f5476461a69d56d0b9ae051a9bac13eaa3c707 := A283Jac.step 1 0 0x3c548dd4c309f57a1cc596037eb62a7c776281e99ca8862 0x28c0 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1308a31f6a4fb62239d33cc9793e6113c749dfc69d84662206707a1 := A283Jac.step 0 2 0x43027b859a855275d9a3455a315d8e63506e6df5dddde56c0aea32 0x192e8e55 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x5c799bfc2c5e7f213aa6fc58b51be1369c7c3fcb7683c576990a54fd43929d := A283Jac.step 0 3 0x2831f3d1ee6dc9c63dd8fbb1821bb41fca3109f50e81b88c07fa95dd6fc2b4 0x4dbc554c h13 (by decide +kernel)
  have h15 : Nat.Prime 0x8adedf2e80e128097684239376790e04cb7069ad4c7463d95f9b04c94a173b1d3 := A283Jac.step 2 4 0xac4267ab9c4dd622768276f8d3c41b2b5143cb2a49a7a17c70f3d4cc9fa7a45b 6151 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x56efc6893184142bae8ef8728288880fedd60f13d7f56d23b4de242beb18050ad192b5 := A283Jac.step 4 0 0x2527099036acfb2715729e455c0a28220a5693ace4156dfd8d019dbc80fe607bc1dbb7 0xa0434 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x898955170b55f3e91b282f0d2881ff4133431047e75acc9c087dfd924f9d2a52e922379d := A283Jac.step 1 1 0xe5d1fb148ae451a8c7ceead6d118646fbdc0afc122f1bd1e1d6ff9ad6203ed15fe4b086 405 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xf9e24bd76f77001d227476ee5878fb5366e62454bb5ed3b506057f4a4220b489e8e0ccf1c50a97bc08e9 := A283Jac.step 5 1 0x761ee1948a796a77ffd47aeb3c32b9bd31ed73d821932c21d30b768cd5e7a5e176218128f425070679c5 0x1d11d7e0f8881 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x1a6a7c247638847314746fd2923a4a118110b437350e3ec962c40515f50880af6dde8074cda5dc88f38e6d79 := A283Jac.step 1 3 0x5b5dba07a238dbf7b5683125cdce7ba64195685db1d06e577d7e8be456c9e3d535504cdfc586c201565d4e3 6928 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2ccf2114d9895eac357282aef08b6024312e95b2a5bf68860badfe35f010e3488e36907355ff9484e66cb43b0ab := A283Jac.step 1 3 0x8d8bc46959fc8e84e56d8efdb9cf5ff6e7b331de3c068fa6b1d9cce4dfafb8e55f5b4e6698105c5baf6e2a11b5 6948 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x135f88fee2287021e683e2d65915f4e5196398ef8cf3e17b57c114d297dd6a0119999bc2e5535a2673a9ee5aca2b735b67 := A283Jac.step 0 1 0x24ff31ea1dd84f07b99b6196c5c262231149dff06a2a3b5f47aaffbf0663fa371dc279d23183363201c159ddde8b7093e 0x6eae724 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xa279ac147589dc41d808caa1de01cf7da7a9005e22595499286584ba1bb8022fb18bbb34e0660d2820b3b83f7122aa54ccaf10a97371061 := A283Jac.step 27 2 0x628b423e970e6f01758a51ee8202658d7ea92b166a42559899e663a5784a86d29f33b6f36e252690e2b8f7130b0a59a90593a5d44f1996 0x862f8ad63af2b0 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1553e63b6884d27a61a6796f5af72f575fd1e2751b54c767a1ca4179f9977845c20948449e66abb5920b34ea1406eac34ee22e7741e73dd70fed := A283Jac.step 1 0 0x57ccd47cfb7a1cb4b542fb6caa6e14ff35248819f85ae700f1403d7e9e4adbc13448d324e9fd8a59be96ac0111e1c5012f369eb5d76acece990 0x219ac h22 (by decide +kernel)
  have h24 : Nat.Prime 0x554f98eda21349e98699e5bd6bdcbd5d7f4789d46d531d9e872905e7e550c291a79a91759f639d0b832f7ca592163a7e99729f6d69a9e33cb3d1 := A283Jac.step 6 1 0x1508442c1ba244802ceef8b11e091858ffc9c22b2405e3bbfeb409887db3707dc293783ddc3fac6bb32240100b402f419821a6fac0b6bb705b2f 4 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x872194bc68398d9366b4c5678a5a25f3991bd0d1fb2b276a9b177adad1b731391a386ff58b0db1661a2c62801f5b26b3d5cc1be0c808c7fdfe3a7ab := A283Jac.step 1 1 0x23ea405f89d8ea104f27712fa6bd1f9c7e245112e6b2d355d174b0db1a915d0637bcf16bce232068b087c692726c013a8b1eb359d1caaae9035111f 6488 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x3b2d6baed0e795e076598a5012b9f266710ce7acc83d89d3c7cf14dc29b2da49888315f278b292ce9705db9dd42251d232d8a256d2ddf894be821954c912e7193 := A283Jac.step 0 2 0x1839eedb95df42f1b9361df1159c15b611cf34d10a8a6c7c4a9eb7733e5354533c36894415ff3809a32037a71c640eb06d51e264f5127a1f77614f1582a7d6acf 0x701be7412b h25 (by decide +kernel)
  have h27 : Nat.Prime 0x1439337c70c85f813283f52761a94ba39416f67195197f40a7c8cfcf85f04d0ef87d7b57f8fcc546bba44810a6a25700cb4373e1517b632f0c274ec3890049d860c0c7 := A283Jac.step 1 0 0x2e7945c04516a477d314b9962d546a8f4d09fa592fcc6ec29f95110571378194b820267ac6a589ada546947cd5dd93d78ac09a83a62ba161d089741254c2a8eb2f6b9 0x577c7 h26 (by decide +kernel)
  exact PrimorialPock.pock_of _ 2340 2 544 [(0x1439337c70c85f813283f52761a94ba39416f67195197f40a7c8cfcf85f04d0ef87d7b57f8fcc546bba44810a6a25700cb4373e1517b632f0c274ec3890049d860c0c7, 1)] ⟨h27, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness82 : Nat.Prime 0x130f700d0e497870d61c4f4cbd7bec8e151bab083bdc8b88d226f23499343252ad530f9ece79660091912d16a41335f6fb878aa65d9e54013380f1773fb80e0cd31062efe29 := by
  have h1 : Nat.Prime 0x152c325c8146073089 := PrimorialPock.pock_of _ 0x1cbf468 2 69 [(0xa09d, 1), (0x6d0f, 1), (0x2c17, 1)] ⟨base41117, base27919, base11287, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc819591e533ba10e0feea8c02aacb01065 := PrimorialPock.pock_of _ 0x973697a4eaccacc44 2 136 [(0x152c325c8146073089, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x6a2e33622f7aac3e4e444c5bb8a5128d331839 := PrimorialPock.pock_of _ 0x87d8 2 151 [(0xc819591e533ba10e0feea8c02aacb01065, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x356fcd2225b3ea6fa04361ea01cd6490a4f58f2c74b1a2fe79 := A283Jac.step 5 0 0x12352077f4ee6481a0daf09d58ab79827c299d8609283a32d8 0x80d5db672380 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x3b62bf7872e672090d9ae2508ecfdef988a6e2d14e33c33a588bd := A283Jac.step 4 6 0x104d8dfd8f6f418c99e7afc424e55064659494aac781e0073822 4552 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x6a0347ce051d619229497e01ceefe53bfae7046c3b4c8d00c2df918d := A283Jac.step 4 0 0x25614cf1ab28200a3951be5c65a14ea5641b3c5607619f08b06adc43 7312 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x35032f68f791645a06f8adce9a26a2709e982f6b193f6bcb76ffe22893787770ed := A283Jac.step 1 3 0x278d52e4992864dc5df82b61fc6cbec2590b1bc43a989ac4cd1a15e9d33c7c570 0x8003bb12a4 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x6a065ed1ef22c8b40df15b9d344d44e133cf13659395a62218d6e1dc1cce779353 := A283Jac.step 2 3 0x2d3f429b73e60cfebd87976ce1d86464963b8529249ae3d2a4de8bc6ac18815d28 2 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3f62cd984fb01e87315127f0555a750ea6cfb2571e6dc4adc1a82018ed696f44119bef5 := A283Jac.step 0 2 0x1cd7e4ec654718a89836e6a9f9fc6c980b0151a1908f8c85ac86fffce0a305e5ffa937e 0x990c1 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x5331add7e897281170ba846b7006b9a33af06610e11f166245e9f61416b53f7fa425cd60d := A283Jac.step 0 5 0x43e6ce9c282f391a98471d95edb029a604162855e6786d203380513fbe89b40b52a37466 336 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x323e94869fced24e5148d3e09857e4554a32e4a7d4592693dc9ca19df7648fb1aaeec95e900ab9d := A283Jac.step 0 1 0xc79e16e3c3766a65d7ac15caaebff7d5185c1b48560036f7c5d910b3efe2198bacab78776d6596 0x9a9bff h10 (by decide +kernel)
  have h12 : Nat.Prime 0xb4c3245854ef129bc26f024304143476d7f1189fbf1ba012342be48542209cbe17eaf8ceb9fdf4beb := A283Jac.step 0 3 0x3fdfb31e58388b7e4e940c19dc7f13c6a04643e2abd457a61673d84d5c340ab41a5f23918e08e7d91 921 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x107031f55f6348ad759fb7d0e7a6356061b5af0900f3125c824bdb1cdf4066ec33b5b332ef55c3ffc9789b := A283Jac.step 0 3 0x7ccb294af380403557f01f16d3aa5f06c140377d54b22525f4db2fedea258a342f900c15f3cc1dea43d5e 0x1747c h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1f52ee49a0dc4c247da7375f454d3179e46d02d91f219892f89faa1883bdd4a7aad12cf052ba6dfee5aa38bb4b57cbb1940a450619 := A283Jac.step 0 1 0x2accf2b790fd8e73456004eba5de93373dc4a6c1d91af2e505ef64ed4f7c56ce5478a5c25b9b3e771d558705940a46f2875b27d35 0x1e7d2320ecdf426275130 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x39c656f5f1af2f31a5529e1ecee4812594c068ac842ff08bedb346d936e641beb8b2975450349b959dacffaba55d5443e9243038a3cd333a76ff := A283Jac.step 3 0 0xa2d20854ebcf8dacf025a30fa400788fca79ea1909767945e4bcb78505b74a053e8d2d1001fc5a80b6fafec02afcdeb19fb9d9dda9e8258b977 0x1d82c6d389a h14 (by decide +kernel)
  have h16 : Nat.Prime 0xa97cd91b8000eb72a3fd5ddc60f056dd3f60731217c8a2aa7e50ecd73801fad77a5d948fe1ea2846ff210f40af9f05e7053c9cb98500b2b8fceb1f := A283Jac.step 0 2 0x22e0c3e88f033c491a2c9c30fb840022da5791c904c803535c52c070dd478eaf7a38e5d9db1233378beb52cf1d46969c12b0ee00c91378f20e3fd3 751 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1dd1ddb10032048899cfbf333b276e389dab81505771ad438ef88ada4f48872c9afd4e3ebc4de8364d7195194166cb915ebce60e7ff46376812b1f09b0120758403857 := A283Jac.step 1 0 0xe38d64e757e8e75e1f882721b23f5e6b3a2e75504de62e13e149f0e59762c5aa528cc32f62de25022c5dee9deded42dce13cef5e66dfc4d828c9ed46a2edd0f22f4cd 0x2d0a73c6c6aab607 h16 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa3a18 2 553 [(0x1dd1ddb10032048899cfbf333b276e389dab81505771ad438ef88ada4f48872c9afd4e3ebc4de8364d7195194166cb915ebce60e7ff46376812b1f09b0120758403857, 1)] ⟨h17, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness83 : Nat.Prime 0x1e6221402882a7ae81915ee880792af79e0f32a2c4be28daf90df23baee23244925e9be0b84e111c0f07f72185ec23913fec96ea981bc9585ca503a92f181038d480d0606472f := by
  have h1 : Nat.Prime 0x40b11 := PrimorialPock.pock_of _ 16 2 19 [(0x40b1, 1)] ⟨base16561, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x5ffb6caa6689 := PrimorialPock.pock_of _ 0x6c08 2 47 [(0x40b11, 1), (0x3841, 1)] ⟨h1, base14401, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x90b919d8ee9a93 := PrimorialPock.pock_of _ 386 2 56 [(0x5ffb6caa6689, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xe2921e7 := PrimorialPock.pock_of _ 7782 2 28 [(0x7741, 1)] ⟨base30529, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x3fb9188f9 := PrimorialPock.pock_of _ 72 2 34 [(0xe2921e7, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xc0ee53d088275 := PrimorialPock.pock_of _ 0x30714 2 52 [(0x3fb9188f9, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x14cbefa8259c7b008eaa87345ff511111120e9 := PrimorialPock.pock_of _ 0x30d00f81398 2 149 [(0x90b919d8ee9a93, 1), (0xc0ee53d088275, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xa829fd68dc010dec459daacfd251cbb8654a8d39e3 := A283Jac.step 0 5 0x1349e47fc5eca7c33867a0236b0e74bfe660161087 0x8160c h7 (by decide +kernel)
  have h9 : Nat.Prime 0x5a26c04bfeeb50455cb6ace7892554346a5f8b35f951585b91 := A283Jac.step 0 1 0x1ec11178e3aad207a4dca38a62d30c56bd21eea79af1711f20 0x893d51b7 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x3858382f7f53122b59f22c10b424a4fc62befec7a6be05a1c8d := A283Jac.step 2 3 0xc57606bd70370ca450930a77e43348bc8c3febddac207f5114 10 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xb2e6119fc5d7dfb0cb2157ab66999585cf7543ef2c52c84f6207e5fd := A283Jac.step 2 1 0x4536af41dada3534894f131dab7df3a1eab477188e3f9a0c7da2f5d1 0x32cd22 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x7d7445f3c0fa342b578d8eb867a9d7fe07126c83df37dcc2fcc858b0541677 := A283Jac.step 0 1 0x3ff4aabde29f47d2a078b8911da9c3d91c36e94c49b516136ecb3248b1e63 0xb385a9 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x6b734d45d4e18c1cbb3e03241af16d39e9b7620dc81cfb00a1ebf610604c0e7e5d := A283Jac.step 0 1 0x167f3ed76559393b48e0d20356cd50e0dbd524381e698e567f6132e604336c9f4c 0xdb43 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x23fddf22240e8cae9fb8058d58065e5625eaa657934ad7e81c7844fb504c3495ffbf5 := A283Jac.step 4 1 0xa0b22a6316c39a3e8f4c6c15d409783573bd16c84509a5c43b8a4b4862244015ec6b 1372 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xa093011e311d69649252dfc5385769a017e91e54fd8d0ac6a7ae9b293c522d0e18346d05 := A283Jac.step 6 1 0x3a03e501518d18a9adc19dad223c485a0a6ebdbcbdb7aa71bb5cdfb8e75be40d1a40967b 0x4762 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x4d0718d5557a11af6a2b8580d0c25f3c50fe6f9ff9e5d0a95785a6c7c7b4b481bc5ce9a9db2da2fd9 := A283Jac.step 3 0 0xeacde57370f8becd173f33c3dde0e49945d5d7ea44e25a8b125763e4e6b22644f67d0caea6768703 0x7acdb9dd5 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x2541e0e3e57eccc786755ab223324deb21657fa5435c68bc09232740e26c4d7be087f3f6c7641f9e3bbb38c2031 := A283Jac.step 5 2 0xc8559c5b44cc326f179ae65fb1e60b5625210ca1473886827abb7c5366bf19bfbfdf182ad720bdb588035a6e52 0x7bd2efbec4 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x9507838f95fb331e19d56ac88cc937ac8595fe950d71a2c926a76f43ecad425290a44752ed027e31a7460bd08af := A283Jac.step 1 0 0x4621179181688d26c4c82fa1b3612be0a69c2f248c4278f0dc0138a7bafef7f80dd456b03e7232633665cf93211 4 h17 (by decide +kernel)
  have h19 : Nat.Prime 0xdf8b455760f8ccad26c0202cd32dd382c860fddf942a73ea90975a716357f8ae36e52c296c96e7fb2c6da605184f := A283Jac.step 1 0 0x16459262602a849b6f0befd4e4f3dd064b922a9f89ecb618672b4202e82f83da685c7673feafa2e5ce851bdeeb7b 24 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x65adc7e533828a90cdfd29628379fb119f8665d95ed3a34291be2b868e5d1f4d9e4b5a59cfa926479be49c4a19e8fa77 := A283Jac.step 0 2 0x1340ab4a940c54da3b04dfd91533b2bbf31716a938594f484af3a1064441ba259e9b5784802cb5ddefcb3220a7e0467d 0x7471 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x6f62a1baba184a537aa22aa552a9689ffd44181b81e9b8efeb38f0ee5194092a38a988a146b57f334f8494ddb5f52a261879fd := A283Jac.step 2 1 0xea08b238152b6d2516c973973f2a63f1c03c64ce93204297228022c62a54e6729a0da719ef77aebd5eaedfeca8fa846029111 0x1187030 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xdec54375743094a6f544554aa552d13ffa88303703d371dfd6830527b1559feafc7d09b45d63cacf9f5716fc75f283d54d7cf3 := A283Jac.step 2 0 0x5e6f790e901b45edee0b3644bf1229a9b8cbf149a8efaa030b8a24ee3317eea93d89b55ae53f7542c703c81511afa9e6b55dd3 2 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1b3f80d04dc6312eabdfebaeb158b1382354c865baa7ccddb0ecbe72037f389fb610464f5cdc04d141f980f89bc1596a60bbc6845 := A283Jac.step 4 0 0xa925272387e6df3a50c1b9eaea93d39d8c6c0508d71e126796f8e2008dca1a48d9447f3022c68e548bfe5f16b78fd04d49de3783 501 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x2c009355240a1475c248f43a8ce2d224da5f6fa2c16d47a79897b913db84cf65001110d629fa8ac8102ebb80de8cc05725305d0a15e98f41597 := A283Jac.step 1 1 0x107f3b0bb624f3da7f3ff602cd8de2c3ccd6eccedab1280fe86346f20a9f113d6a9dc76906f1d2716c7ae8b57f98962024011eb4ef93b377df8 0x19d688a5019 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x78bfb4aa73c3598e1b9fab602a56fa47fa0585022fbb9bdc53df6b8a1e41c54a105d63dbd1137359eb8f95286e841251a739a9457050ae13097fb92019f := A283Jac.step 0 1 0x2b44edb96391f270c532841d5d31363236c05d000a81e3dd5c2e729c4a4127f76601d01691da42fef46e52b2efe18a72387e98fa9805637a1c0e99b427a 0x2be80bc4b h24 (by decide +kernel)
  have h26 : Nat.Prime 0x43ebd59fe11de25fef89d06617d0ecc87ca31ad13ad987abef2dac7db104ffe3feedc0dae7802785768436f76ef59578899bdca5ba492cf9c4c2e88c09ab := A283Jac.step 2 0 0xe72bcbb72a53826ecd94759e963d173c92261bada9857cbf16570bdd3aa0e3678e5c042e8f2f2a9508dbafd98e65e1ee8a500ff514ca15f8ce1ddb33c0f 9 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xa78e889599a362fe37af048a4aee07d06412df36e79828525ea20e58b6e34e0642aaec75a288062266142fa35a701a358434eeb1b0b6b419951bea0f107ada0002d79 := A283Jac.step 0 2 0x4f06fc1ece0ff06a7b9bc8892d6da3c9578922434e177b354ca12ec89f7689666a836df67c1a2eddbfa7c1772724b0d317faa6f770885954253c1454283a105a73af6 0x2778895ce7 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x5a67c771b78547c969cb4e531dadadf74ffeaeaf7fb4f8c1714f2ffd9dad647920b9796d0f7a912bb524567f508fb8731d520838752353b949f8dffd70867120d148a2f1 := A283Jac.step 43 2 0x9d13777e8687c00d05026eb35a72a62f7aab1a92245fa320371f2a30aa439c82d1011ce08145d567cf1e26c618ecab858b27ac193703f135e39e1b72b9fa6b00b4026a0 2210 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x32da602ff73af8614b825c0ec0b1b1db1cff4242b7d5cbeccfbc8afea8b1888422681d69a895ea2a6e28cb952117c64736f23951bb7e324cdb1bc08901e492e66c937cb5b := A283Jac.step 0 1 0x126509b15065aa69645ecded16b09ee92d19d1e9bcc01376e244e1e818ca2e4d17b6e4fbd46bb43b9787664a6f0a35fb7e48f20508b253e04daa9991fcd67bf540a5525a4 9 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x12b28a9da2c68e92c5e34e18ec995584b0095a3cc7d77b9a71e1329ae1c646519526874f36576cfd93189814a12edacf89ccaba40ed605c0390315f1f598a7856f1431766533 := A283Jac.step 1 3 0x8166ccf1f080adbc01bf6531a8237fa13de9c485b32c9f95ad2468686676dde97796fe90a9ba3fde2910432b8c8ad23c736e93dc02f9f43ec925c8a0efa22af12e37284724f 1506 h29 (by decide +kernel)
  exact PrimorialPock.pock_of _ 26 2 561 [(0x12b28a9da2c68e92c5e34e18ec995584b0095a3cc7d77b9a71e1329ae1c646519526874f36576cfd93189814a12edacf89ccaba40ed605c0390315f1f598a7856f1431766533, 1)] ⟨h30, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness84 : Nat.Prime 0x31a41a3ec076c578cddee5b6c0ad3f372d03a48c6153b0cbb9c36165a11a40aef131f47fe079044653fd793c2e4359af398da6fb4c49449363e74c5d5a9a11a7eb7c4212729b5c5 := by
  have h1 : Nat.Prime 0x4b32443 := PrimorialPock.pock_of _ 90 2 27 [(2081, 1), (421, 1)] ⟨base2081, base421, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2393d3eaa94b := PrimorialPock.pock_of _ 0x791ee 2 46 [(0x4b32443, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2f6bc5e83db1c3f4c7 := PrimorialPock.pock_of _ 0x1553892 2 70 [(0x2393d3eaa94b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x168603e43604b5d38fa0ed1911c3225a3c3 := PrimorialPock.pock_of _ 0x799790923671b182e 2 137 [(0x2f6bc5e83db1c3f4c7, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x12012ed90183be7e0e2aac315c81c6eef66ce55375b55b := A283Jac.step 0 4 0x6866848249e9495497687406bfefee41eac78dae3de90 0xcca38d20801 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x499ff469047091fc09c04168559e376eeef160e7ef1880a465 := A283Jac.step 0 3 0xb3bf96841a45a5077bc14173928fdf1cfcec554845aa6ac9 0x416d7 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1cae69d72e7bbb3728d3911ced39c2e6784e633d1f790dc749fec7ab := A283Jac.step 1 0 0x96ebcefae928fc763e35de1854cc65e82915e789070814b8a02f86b 0x63ba38 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x3dc04571211cb5fa08becd486b01a1c8fca3ae305bd8336fc9295dc67a4cb := A283Jac.step 1 1 0x14b8a6379f29d4a52b6cb9ca6a05ee3583f3777b9a03fa0bb16f116700a22 0x2272b8 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4794a07ee32207f195a32c75b20a2449f3af8ab640d64a80f6973f3e09039a755 := A283Jac.step 3 0 0x83ab8ea4f2a54975d1eb37618d2bbe9c670ca6c53433dff7f415e22a121a9f40 0x128c0 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1307f3ebbc433c3caad8b2020aa5d245e94ed7b34a7e406ace732a32ef1ae1bad4a3 := A283Jac.step 1 1 0x39da415ac9a5b39327effa3d0ddcfd1d1759f34186b39ddf1b152f7856ed77b7a4c 1089 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x34735e48403aaecff516e3686517fc2251d96dc097e27766555bd534eaf60d26038455bf2e7 := A283Jac.step 0 1 0xa77c7b43895e3bf319e4c48df83722d04a378aba42be19470d72928447d68a4698248dee2a 0x2c18ccc7 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x348e5fef3bce4107178a45415c48898bd44532838a229eb3339baf6f7100634437eb425870db3543 := A283Jac.step 2 5 0x87dcf2982a5af720a3a0df45d84e96e1137c070630d94ff180a5aad956864eebbd0927741daec72 0x10083d h11 (by decide +kernel)
  have h13 : Nat.Prime 0x9dab1fcdb36ac315469ecfc414d99ca37ccf978c2104f0493ab977a6be78d9fbb43be3e86dea8069 := A283Jac.step 2 2 0x2073cf90ca870c0b7a051a2a32af5a5ff5624e1dcb0301773708731b76c97c463b322fade9279bf2 3 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x391fbfc5c6c0ee2df55609c64a8dd7803b7836280335f860c551f86eb59e3b441dd77b10c9edcdebc85 := A283Jac.step 1 4 0x117b9b0aea65996f202c5a09e9436bc789cb13413184cd0eb9dd77f7fdfcd9db9c1c0b54ccdfc0bfb8a 1484 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x263ff95f6e26fa866edbc983713f946e1ab735464103e15cfd0c06a8ce0c4202c45c6186df17e5a31ef85440961 := A283Jac.step 15 1 4 0xab6a828a h14 (by decide +kernel)
  have h16 : Nat.Prime 0xbf3fdedd26c2e4a02a4aef91363de62685940a5f451361d5b39c0ec7c89028f94b56702e111d7e3c1169200d429 := A283Jac.step 7 5 0x36c2fd216dcf548829dfc18de7abc1bac49474a4fd3ea8a0eec9113b4126c1e221bdf873262686ea0a0417f2c0b 5 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x72205939f05564f623bcdf9da362480b14ce2b8081f464ebff769968ce53675c82b3532707a9f5f9a1759ce6f8457f9 := A283Jac.step 1 0 0x5449a51e7af380327711454d6c6976c93209bcc68f4f53ad90bd82859d02600cfbd622943b67e910eeec89e0c46af9 0x98c4 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x8ea86f886c6abe33acac17850c3ada0dda01b660a2717e26b2379d05f23a702f137e4b0ea5d1cf6156dfea69188253b21 := A283Jac.step 1 2 0x3930c419ab351dc568901d94335d90dc3734bc6ef93f6d15ed570117d663b14e5d6c3975c69aa1a9a83045f38162dea3d 320 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x4f0ca7f4d67cb401918f2b48ac07fa0dd8729973c48eac84c14a1f1fe1b1a807575061f3ce65996aa67b4715e0f7d13a71f92d5 := A283Jac.step 1 1 0x92eb0949da2b12a772f6b49af9e612289dc64696104cc0fb0ea07728aa6f850372720e7231f62c0f53390a43164fe4023cbfdb 0x8ddab9 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xe3936f87dd7d0238840d2b9c3742f6e1dc21ebc648debeaa30765c83bea424831e87ce753e82db0d21f3e0b8c78f407f99410be475 := A283Jac.step 2 4 0xdfc31dc45899a950418be85de375401f7cb60f69bd50cdaaa6568c3db31793aed61e8ee8dfaa105244994630af0d1e91968aa90b2 0x2e10 h19 (by decide +kernel)
  have h21 : Nat.Prime 0xe325d093345b21f16234100425939870507692af66ebc4def91be486c0d00014e550046b0ee6aa8e75feb668eabda08bb529b89378d5a63 := A283Jac.step 1 0 0x3d8db1d78c0812a4a62a55e83129786849a03e8923f178cf6ce57620673f50e0f3e4374ea61350d62d07d1068f142b80a9723cd7e4c90e 0xff84b h20 (by decide +kernel)
  have h22 : Nat.Prime 0x41490d1ba7960529dcd3a5ab4c74dd3b6f21b1faed16c7c5512e89231e7fadaf71e4950d53a02f37809d75b7b5b3ccc4259c43faa7db944f9ff64228f9 := A283Jac.step 1 0 0x14fd18ae74ace5e0068cb8a67423aabdec5af61a62ea595836d904f349314a6f0597ee7a9a01cb73349b2d3aa2667b0b5c4db018f1f090cab776509786 0x4993f116e44 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x2cf35debfe6c43c81ef1c95213ee2a013d14b75bb9fe900519b6f1da943ab7bbe0a8fa6fe1cef80ebba0d6d02485a5731c564351b496c07699f6d3a18f772fce1 := A283Jac.step 17 0 0x7db42eb5a5d7274686b4ebc30ea64518c8b7b85e824e3901ab2fa37ebc6d042928dd0dd6327c66d216be41cbd7fe470fffb16e4964e5b5c4f9c5ca28dfd3a133 0xb0433a0 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x67f2c931bc5a5cbec78f218dce16c122dd3fe8041e1cad0bcb770f4976c7c8e28b8c2eeec6d3539cc2d805c5cc87c8d293e891cea44e5b7ecd9f01613a2385567d := A283Jac.step 7 0 0x111594a78e247b4153e3c76da94516c4b9894d1ac3fb50e152991bc7b077b23a2826c69d95d7c8891eaf78273712bf7be8d994811ab7841ff4a0bc144dc6f43662 37 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x52e8f5d95b6b52d96acb79934ad0c62bfed868dec8c47f45d8590681686d798a3167871682a5e5bd79484952ceeab4192e981322add7534ed217b7e2dee14636c3543 := A283Jac.step 1 1 0x846bb0c989b3ba0f46d64a06922f4e4e731aa377fb69577b8771ff1d5b469d4a2311b02edf8168178ccae8317aba2afca668c09dfe9c3a003880295a009c7ca33dcb 3267 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1d35721c82e4df3ff84f8ee493eb6cd09fd7dd71fc5ab9966b27dcfab6fa11415f46ffef1a826d08e1100eb1cf9d6e88d944ad8f7111ea2a72bc66b98c0f6ade6d823c09 := A283Jac.step 0 1 0xbbdcd0ac53bae18663873fc49ee19c3cb2b7ce423ac3284d6127e09be19e8d932c8c2a5d9f0ed02c4cedb6e8abb40a0ff43b43b8a9e4e0ba45a58ab04d7938c7d4708c9 1443 h25 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1b3140a4 2 570 [(0x1d35721c82e4df3ff84f8ee493eb6cd09fd7dd71fc5ab9966b27dcfab6fa11415f46ffef1a826d08e1100eb1cf9d6e88d944ad8f7111ea2a72bc66b98c0f6ade6d823c09, 1)] ⟨h26, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness85 : Nat.Prime 0x54fdd9c8fdf4ebce1bcdcf03917613385071142545a40a0c819586e20569e6d02b1f90670f42ec33adfbed99026f524230fa9e0c1fe9c1cbd45cedb607887e7be15d3045f29d8ef4d := by
  have h1 : Nat.Prime 0xc6821b1 := PrimorialPock.pock_of _ 3440 2 28 [(0xec5d, 1)] ⟨base60509, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xfe88533345 := PrimorialPock.pock_of _ 5252 2 40 [(0xc6821b1, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1f87df := PrimorialPock.pock_of _ 62 2 21 [(0x8231, 1)] ⟨base33329, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2378daf := PrimorialPock.pock_of _ 18 2 26 [(0x1f87df, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x88541a6f23 := PrimorialPock.pock_of _ 0x3d7e 2 40 [(0x2378daf, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x52bb39d83f57352787eaffd := PrimorialPock.pock_of _ 2500 2 91 [(0xfe88533345, 1), (0x88541a6f23, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2b0151378a48cd8e32f833ea12155c5837 := PrimorialPock.pock_of _ 0x8512b6917ee 2 134 [(0x52bb39d83f57352787eaffd, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x50ef4b9df9c51fbe2355d2a177f64c0225389337f7d := A283Jac.step 0 1 0x27ff965ae7b246d72414faa4978b7ae20c52ec4c77c 0x1e1c9533e1 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x2f04bb36c93d02a2fcabd89047471465beead2e8793667bc79 := A283Jac.step 0 1 0x8d1a4d04bffc01e65fcbcc59d2f63f85eb13f492e77b696d4 0x94b8af9 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x290a9862e5fa9fac2d5fcd758f42ece8723c5f15e8f68b897d4cff79 := A283Jac.step 0 1 0x1197b2fdbff313ce9a34a2e62f0d55b88107dde6c602ae464e5dcc8c 0xdf74eb h9 (by decide +kernel)
  have h11 : Nat.Prime 0xf17fe1798a658349632ac7fa6e52ffa83e80e7eb250c873a99a1c02f98bf := A283Jac.step 1 2 0x4c1cebb6b9d663aea87accabfe22770c6e4b28175b2c61b95169d9c76e43 0x5e261 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xcce2ae1a4d19ff51d2d1db88c6790a487fc9384418eee7e4fc844f2539f9711 := A283Jac.step 0 1 0x16dadb0dc72b379920afefff9ebf84ad77139bf88a7baf58bc8c2c51ee0bcc 3475 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xbce0f8803f13f75f6e59766216f7957a6c7c86662462aa6fbc693e82ac8b974e7 := A283Jac.step 5 0 0x1f9b2b5460fe100532c199fd151ed347969d91a87d0d2ad1782ff10978a2c6723 236 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x179c1f1007e27eebedcb2ecc42def2af4c015045aba42f92862e9dc8d94dc62357d := A283Jac.step 3 0 0x4d16fd5d56ea164f87e47588025c285c2b97b65eacbf51a4d4c4ca5dc24726b7fb 32 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x5bd712a94779a34b650a08dd838ac5f3ff0e82b779fa489a6019656e97e0044391a113129b269 := A283Jac.step 2 0 0x28ddea0dd3c2a8a5529c13181c79952ca33b4c7b9bf9b34513976ec2a652ffc9ec1b2a3ed7ba 0x3e3d0fa4400 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x85ae365d3175a8fd126e8446629f85b15218fa44d0a9559e55b526e9624843d462dea42e62af3881445 := A283Jac.step 6 0 0x17eabdd82c98dee7fbc7cd71d64d4d4b452dea46a61deea747f5a40694ebceaa2458cd3bb60613da53f 0x174a0cb h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3098a4a340cad5be7f834cf5d63a1d89c5e8347aa41da139d2cb9c89c87214f3e808c291f8256d0932bacd5 := A283Jac.step 0 5 0xa770f82a980981fb39a73533c06c10e018d16e7aa915244ba7bdbad82b0cbd73566ae5b0a3b5b1d37a0278 0x5d10 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x91c9ede9c260813b7e89e6e182ae589d51b89d6fec5eec6884c652de62ec6fffbcf7530a4e585b1951cfcf3 := A283Jac.step 0 3 0x2cb78c269f0aad9a99789b638bbb39dccf7b5a28d010c46e492cf949b8eb5a5ac186dd04ff7c01e0a57f15f 3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x814228934ce5fef2587dc29a695715739d4dd87e8816709033ced9eca238938a3bebdac25c09e61786ca744365ae1193 := A283Jac.step 2 0 0x23f2a4752190e5a3f01cb2f8097fa61945656a94160cc37e2ab8b03b76fb913e1fd94b154882c5eadab44031fbb0a190 0xe2f9289fc h18 (by decide +kernel)
  have h20 : Nat.Prime 0x31a3d1fdd4f21d925eac0184dab2f0aa4e676a380befb39de2cecf0ed99feeb49f1f2f2a72741f94b7a077e1da7b938e7563f355 := A283Jac.step 1 3 0x11c20c1cdd6bfb8b437eefb5397468806da39d5ae18984c391c0f18f20b33afcdf6d10af4880a29a0be3b0a118e6c24a6f06b5a7 0x62503311 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x529a0c1bf5030fde0c8f9e1445fafe5342fb19274276d4cdbab87fb01709fe537b5b730eb3d5ca5489eb03357d5cd967dc57560d2aa9dee7 := A283Jac.step 1 0 0x11decc2724d18656540576081a3981d1de32efee209e56532aaafee854c2c21783dbc29335cee1cc8af7db434846c8082859e20b24b42de3 0x1a9fd1cd4 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x577cb07b4c4cb23a4a85cc89b0ee8a85e79d3af018e123fbb597911d5dffdf8d29d41a7d132496b1df0e6ba36a8e30d98346102740a651875835 := A283Jac.step 0 3 0x24e2ca3e7c0f6d78919046587c5d929af9e796e15534354946e5b33259c3ebc43ebde2ba770dbf60b8a015f9484b1a7eeb00be9b741061fa515b 0x10f24 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x8d1de0cc428da63a729887550e4238a9e6c1a2449fec7dcb3da060a5be9921aa5636a2c535f4707263699b18b306a3e8f9694ac57b3501ec4a57fd3947 := A283Jac.step 0 4 0x1fd6ad412f39146cfed66d1d498faf7f0ccb139c28c74e71311326199c2118ecdc8db99e7a08981e650770c3293cd22141f8555f2b27bbbc3e7fc0d913 0x19ced9f h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3442e79a6f59fec69b646736feb843e58267980ae580b47070a834e8e3cd8ca1351cefb376ac20f496be60a5b084da6677488a2141e2c8342a4c44e6c56eef9 := A283Jac.step 7 1 0x18fafff942b16d713d424a14cdb69598b7fad3e016a8250bf3073e89362ab49569c3a7fc41ac299654a687abef046f2245001473b3fce6dd62f4e7bceee08f 0x5eceb h23 (by decide +kernel)
  have h25 : Nat.Prime 0x2cf67811544ce644a23095375afafdedd95244ba340a7520bd0780d3bd728e8518d7fc859e1606249a5e951505953c65dc1c901a2a1f83020de72a44819fb0cac00c929c3 := A283Jac.step 1 2 0x11e4bd1ffa329ad7ecb2543c3293858905e3337c96e8288b894d61d1b76b4e141c9e295602a57d4a359bbb6e390ae17f296ecd79c8e0b285d08ba8eac88f607456a8a33fb 0xdc3f8bf170 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x8182d1f5523842c02a5e2f4263c01d499f263714395b7d06ddd7a8f6e3ad907a2954ab490a45b568ec110b9d607fdd9b1b08b2808492190e1091fb9085f3cd6e6b7a76dc0c23783 := A283Jac.step 1 0 0x1c1aa3c96d869ecf748a7cb8a09103f4ccf38a307e876832b4d45ec93c740a5461594de0afc15f66000f5d47c2b15566cd2bb5d2582a194d7bb7d3bed6aa14b2938464c2ddc728c 0x2e16244 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x10305a3eaa470858054bc5e84c7803a933e4c6e2872b6fa0dbbaf51edc75b20f452a9568f6b769f176792110f445f7498f6cb063d55118b91c42766bd0ac48daa4d4cc3e15d4de47 := A283Jac.step 5 1 0x53a69aeb11470a48a2fd51be8f82e1f3e7b39970f6cb89af304b6d4c41341e1c96d15cb77364ea6ae2c92654595fd6cc89276f946660fe95934860bac4c1e2db9ba374190b931da 2 h26 (by decide +kernel)
  exact PrimorialPock.pock_of _ 84 2 579 [(0x10305a3eaa470858054bc5e84c7803a933e4c6e2872b6fa0dbbaf51edc75b20f452a9568f6b769f176792110f445f7498f6cb063d55118b91c42766bd0ac48daa4d4cc3e15d4de47, 1)] ⟨h27, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness86 : Nat.Prime 0x8f0016a66373e803b6f9e619dbf2066f36194b3dbc0ad8cb21d0148d8521f6e93cac846f243117677b58b3d9897de7a862390025b8b35f53ae81455911c715ceacbd7059264f7bb13dd := by
  have h1 : Nat.Prime 0x1e341ab89 := PrimorialPock.pock_of _ 0xbce8 2 33 [(467, 1), (359, 1)] ⟨base467, base359, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x21fa9e0fa3 := PrimorialPock.pock_of _ 18 2 38 [(0x1e341ab89, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xe4b0f3d8b := PrimorialPock.pock_of _ 438 2 36 [(0x9e5f, 1), (3457, 1)] ⟨base40543, base3457, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x69dd758ec8f26cf3f59f3cd3f7e37324aa1 := PrimorialPock.pock_of _ 0x37cd6a44e09187aa0 2 139 [(0x21fa9e0fa3, 1), (0xe4b0f3d8b, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x17a91c3489613e01e1bd9e132a90152d28df597930d := A283Jac.step 8 1 3 0x393722f2 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x2243eed6de2a1c61fbf030539285b2403f3925ebe45202943d := A283Jac.step 1 2 0x179cabba48551b454e8042a9879c7e2f90a53c1b76d8ebcf3 0x172bd844 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x336e773e02f6b51a1267448970ad2e29873f46157279db9f61031 := A283Jac.step 6 7 0xb147528f60901c767da9982e7bfddcf464ebd7553f9147a8ab45 6148 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x6e73f2def1f26b35631c08cbbad6d45d7e65fbb622daeab3ec5838e14fb7 := A283Jac.step 3 0 0x21a796bddb4e502dc75b033b0eecc0688ed2a216fb27d66329f80d36d339 0x225c75b0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x65341d38668fae5b1a9f5fcf2b6176f674078f0ad836e9a15beb9e03d8879a5 := A283Jac.step 0 1 0x1c2f47a25510fb97f009d36e3905027254414f3fd12564fba24749a45cc4a90 3753 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1abd2bf1c8b7588e18855ee533177e8778b4633b5e57c190fb227c4149b980a530f0f := A283Jac.step 0 3 0x9d7abac41ac64163e654b1f378b7aec548427cc23e477ae5a698288964ac330c33fd 0x43a33d h9 (by decide +kernel)
  have h11 : Nat.Prime 0x519e9cad29ca71f85a729558f997e063df94265cd63069355158a022f399a4b96003207773e733 := A283Jac.step 1 1 0xbe8fbab6de1f802720669d8b6715bcdc0920bc2265a968328a8f9fb3e1b11d76fd6964afb405b 0x30d6e0320e h10 (by decide +kernel)
  have h12 : Nat.Prime 0x10088c06ac4988154fa47d4a7f93c1b0eb0fad1c4e96b584e1e0070cc3a1f1cdb7ec9d86e212c80c22e8fcf47 := A283Jac.step 1 2 0x70b848d083056db06dd07c921a88e5e058c08345f2c584d3e444d5503bde4a4111509281f68554b11eed703f 0x3249ebda380 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x2d8300992f1fea6cc02148f87f5950dcb4eb63b7a396143c27493dd343e532c335a6b8eb247d7a3d0f5b210850baf3229f := A283Jac.step 0 1 0x581459bedc6e0186706215d0b798ae42d1de5a655b938273a647c2f5530eb4ba61b1ece097eabcd2db354fb70b8bf4e65 0x2d6abdc161 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1d27ec622230722dab1552bf319537cd63e6cbe1a4cc24f6888057f93a79819a36bc0397e3c7467c767503e59a1e1ca4e235 := A283Jac.step 7 2 0xb6ac1bfb4f8202e86c64537d44f3ebfe469bca2153924e1b2148db70934d595a8d2d6ea6a692c311ee0ced1b8afe0d986aa 164 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x2b2d3d125c1d194170dfc1394670adc6450caa7a4408d910dcf2c4aad02953af5a8649b9c3ea464b4eab764668ae4d7b545cee87ba9a2d4c9 := A283Jac.step 1 6 0x1022188144499f37a09a97e5944b5ce74e1f73eccd0ececa465b9c34e71d029d3cc1641335e88e2ffd6f114afea35f6d06b7d9005fecf59e2 0x17b1b82da61910 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x98635747faa8a5dc4f56601891ea21b9a7c229a8cac115328b75ee216805d2663c5d83e70d92a03da8149f321698017d7c7a6b937f6ef963651b1bbe3 := A283Jac.step 2 1 0x2506bf3c0ba3879dc074b96f4629dde7e8c4aa64017e13a2508600c29da63ad8dcc4e4bfe88f2e79ae3f475dc499955756c21a42c24d0de4d1f0c65eb 0x387870006 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x8edd21d37afe1b7e8a60fa1708cb7f9e0d46070e3e1503df62be8f3f51856411b7501817564d92b0041d4f837a613047a213444a9053694078797fca83 := A283Jac.step 2 6 0x36c76f39bbaaa9c42a812b26bafdb3337148fd3362b2ab6e8026f695c4d95b976ae61e2289f647b5c2593a51a0c4ab57a8244e76bafb75942ad2891b2b 15 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x308b274fa1c3a742c6a62ddad522bce691e144e745da2e2db8b3755cac25c5511ba619f5c5d22743887c786dfd7250c15d311825bc7f422134463fec42b3ce89 := A283Jac.step 5 1 0x4b030bda29eecc77d445e13eda17e1112ba330d3cd5138f4110cc340a8e659341dee2f949ad9523042407666d15b5297765271b9b75b312f7acca945d07b4aa 0x56fc6c h17 (by decide +kernel)
  have h19 : Nat.Prime 0x2290ea093031f306e8b6def94951990dd722ada205497c6f4efb8b22f1d5722941f0e528661742467d8f01c6a867e5ea059ff770e7b14096aadc292ee83d32b80f9c5 := A283Jac.step 0 4 0x60a6f0fc488dcc9ba6d7cfff506ce86288f933d6abe2102fa246fadff8895ea428c0633a80ec0c785cfd0c6f2f7cbbb6aac58a36286168aa332c0d2afafa85c87c21 0xb649c h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1397e2e3f92f4926dc2253eddf99fa5ce110c47a434594826f3dfc212ce2e659e0446a8bd402b9042bf1af8fcf2a222cbc90096d9cf1a06e4a10f0a814d6fee1e458c0c6ff := A283Jac.step 3 0 0x1ff5eac121c636f9f7b50582e83f7c46b25880128312f42c25eb6993573f9c0559a09307ce30c098fd04818c1817af5ffc4510dbf712f883a09c02890d24a1888bc54642 0x911c3 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x1c841d1a54c8bed20b8001f0825ee46daf1b5c4404ea434cf990d173f488d6caac32f2aabb96a851ddbbe1705a85b7cb6d4a3bffcc7deab6171625053262f86d7ec708e095e6db := A283Jac.step 2 1 0x428294df10cc886c61c20ca501a149610922b73cfe01b9d7f5862482a629f1cb7c1c0cb3b3fd1816d04528487f7c03fffb45c8d28336c3d6d16579223694b776f74705843d4e1 0x17495 h20 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x503c54 2 588 [(0x1c841d1a54c8bed20b8001f0825ee46daf1b5c4404ea434cf990d173f488d6caac32f2aabb96a851ddbbe1705a85b7cb6d4a3bffcc7deab6171625053262f86d7ec708e095e6db, 1)] ⟨h21, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness87 : Nat.Prime 0xf2da5ab9c334f94d09abecdb3b5c57639f7b7e202463dc9904178e313e0c78462ddfc24ef52af813ac9774e1f9eabe27628f17937711a9babb315f1e60f509276797e451634ce4a85f159 := by
  have h1 : Nat.Prime 0x95150b := PrimorialPock.pock_of _ 750 2 24 [(1861, 1), (7, 1)] ⟨base1861, base7, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3133d827a1d := PrimorialPock.pock_of _ 0x547d4 2 42 [(0x95150b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1a05707ceeb7201f := PrimorialPock.pock_of _ 0x87636 2 61 [(0x3133d827a1d, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x30ae0b := PrimorialPock.pock_of _ 106 2 22 [(0x7591, 1)] ⟨base30097, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xaa39873727f7 := PrimorialPock.pock_of _ 0x31da 2 48 [(0x30ae0b, 1), (4597, 1)] ⟨h4, base4597, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xec4b1c82afb861dfb4a1405abffbbf45057b867 := PrimorialPock.pock_of _ 0xda8134aa8176 2 156 [(0x1a05707ceeb7201f, 1), (0xaa39873727f7, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2fd2f3b53330814f16bed6ef6030f8538eb7baa577 := A283Jac.step 0 4 0xf6ead2f68eb96d9cf3f44cc8038b2f316fb4e90d9 829 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x3e568ba462961993c48f0bc1052c5aa48b4034c6dc2b27bd5b := A283Jac.step 0 2 0x1c51ef9ab6fcf831d290bd4917beaab04cda3146484d51e5ad 0x14db169df h7 (by decide +kernel)
  have h9 : Nat.Prime 0x51d19747c1650191f1fbbf6d5ae6b8709a3845d80ade5786941 := A283Jac.step 0 4 0x21553f366414ec54bf165770296158bc2f82a66f42a41391aec 21 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xd465a64735fac4e36dbd161f512ca72b037bde513964c2bff642bf := A283Jac.step 0 1 0x121f3c6cc9b8b2724cffd265f2605fa5981baa302e36f6bb65cbae 0x2989 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xf0c3cdd17ec7680951d83440b5f30856ff047514f693a77732b44eb673 := A283Jac.step 0 1 0x3aa5807a3f783be36fe4665c5e8e1374631f1f2b0571e5abddbed64a7d 0x12231 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x65965de398c21b018eac7d6c1dc55f48659b031bc28800e93c08685f3365fd := A283Jac.step 0 1 0x14e6d9ca00cebbe12e8eec6a81a65676bec75201955d9c1ab1f4a61e076d0b 0x6c04 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x17830d3aed1aecc01c456c0745e3ee4da7f438b7e32e0c8c19742a55005676e97 := A283Jac.step 0 1 0x486021c8ae082f043da1d5b6b7939a00f359e504ce9c5ab5bce0a6d5320818f4 948 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x256d466b118f3252d64649f774e1e4de52cbd0d5d1618060d4ca48fe18d8b0382ee76765b5aa7 := A283Jac.step 1 1 0x18f567272f8c141d52acd727aa601bde71c78881f309bacee4087bb9cc3e4f1e5f44c81283d1 0x19781d2a5a9b4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x91d5c298c9205ef22e6c0a0bde12ef25b3b732283dcb37d42f214f56a77b86b9ad2c134bbe7f297b6e6747 := A283Jac.step 5 0 0x2e8fe6e51021392d269c7d755e0e5cb937c302b25d672153c4f7d0d0fe87ea64857648118f6677d202471c 0x3e58339ae0 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xff36148b5ff8a627d13d1194c4a12281fa8097c66c2058181bfccda6c5616e0f4cb9f1c103be75f0785c817 := A283Jac.step 1 1 0x7d6c6a633809eb4d27b920695366dd51798d1e44667d2880d7f8159c96acc6e3c6092effe6a95c7cc279fda 28 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x847f6b6800ee0701458310b7e89a78fa9395d16c018446b7e5d5ef04a035dbe7b2fa30c8b419f533a56abdede313 := A283Jac.step 2 3 0x15fff22f94cbb10b4d36ba29d0570e796d58070e00c93ae952418d419803b1e0ef6b2d4d5483858b77839e0a8b85 0x84e84 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x6ba7874480c165b1087a7d956cfd824b97e9ba27c13b798117fd6691226d46d8da05ed8cd7b99c83e2a58a97c7c77 := A283Jac.step 3 0 0x118b03df7517d77fa23ebc3cf6b240ab7a5a42db8a26b969a24bd0aa889a51d6c70a6f1d738e7704728aa7b3d1763 13 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x492943833ce623111d7f981f4b298c1d0ceb67dee634d324d228c8ad2b35d3d4a3affdfbebffd259bf9782935dc90dbf4577 := A283Jac.step 3 2 0x132c0bcae4f40fe6c6c9b2745fa9334ffe20120262190bb9733c6ec012403a19b355fbc7e4d9b26ec83d2d704b7add7841b7 0xadf9cf4 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x13691afc6ff54a996f603b09203de2457bbf55e42604358d7dd967b6f2e8c0a1f21c41a4b94103e0901a7c403804d59ab2319bcaf9 := A283Jac.step 0 2 0x85b3dff3672125823b23f6919c64b75f815159d1fc72d531aacd4c5e41f817c38ae01059a6a238dc967a519edcd689d29641bc437 0x43eb83 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x11ea8142842e7dad0306e83d7a5c5e7b762a287d26fede95eaeacc6d8119830daa9bd21b67eaf469451dfe79f11e935e895b241cfafe73 := A283Jac.step 1 0 0x80e76b269559cea476b94d42f6cb56b5302487d35a9b33335be1683e849a7862fcba3fe8e9423f74cc4c4dd5a49400fbd9f25f9f692e1 0xec4a h20 (by decide +kernel)
  have h22 : Nat.Prime 0xbf8c2ff827350da6bd5cd8f949358e25fa58bae20deae9c0d498539fd2090df0eab9e9a5163b9361031f5f5fc8109468b6d2ef13a44b2175 := A283Jac.step 2 2 0x458ef298d48e2215790165c7211e0f65b001880b965711dcba597bd63f8bba708e9cea539f6660d663c0694f57004ee69d51bbfe36824260 2737 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x2bd06bc7f112a5d3fd08365444ac918e782d6a2142b14c84b888b6b8da0c4252de8e974c7930e931da8c27e2176addccfb41fff2b7d9c69306befee5bf := A283Jac.step 0 2 0xac0611ec44c5e1ef43d587912bce845359b0ad99aa674800dbd81ea84cea8f38d8048392fd929a684bd4f99c9c63f3c04aacc436b558d183f052ad0d8 0x3a8e8c88eb h22 (by decide +kernel)
  have h24 : Nat.Prime 0x4896993bfde0944c4c343ad1d34ca2c1f129f4e82ab8986088a3db2ddc7852fb613b8b860cfbb074b05032232761ee1bd8838651566c1e582514390f42d048014ab := A283Jac.step 0 5 0x2045327f27bca2905003a3b6caabffc5c6d83993b364b0e924fee180837588ae16d35caaf0aab7e9819051448cb23c990fe6e20fd0e7078a65f2bc2f6b5f7eb9ab0 0x1a81f8f0dd h23 (by decide +kernel)
  have h25 : Nat.Prime 0xf1ddcc94e4ed4e2239ea07fd250e5a503890cd09965913b9a749f94fcf9cec7f9b01903fa85b77552d0bfd948ea279bd0c89148d718fbc874bad8f9a759ff0b1cd141 := A283Jac.step 1 0 0x1d2dafdcacac3262461b2aca6824f6911a21cd9512ba0728d896520fb6259a32ab2e85cb5df875d64f027add965b9cf52dd785d68542aa70477a11e64f9fe7d1514ed 853 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1ef8125f5174ae8d4a4d9b1dd8fb97672c902428b3a144293c90f41984618d76d08f3c8ca50910bbc302a0721b5b2ee383b59fc1366418af4fed4e75c9088a43cc6e33cdcfb1c1 := A283Jac.step 5 1 0x8f5faeab7cfa9da37068f19ff9590c1780bafdf674b8bc7874f2795eedba6302f0134cbb4d377c09ffc265980abb66fb3ffe0c2c733785bc62c6b1dab0fec89c90f48339429d8 0x20c75a600 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x3df024bea2e95d1a949b363bb1f72ece59204851674288527921e83308c31aeda11e792558dbb5890a6a8a6dad4011dd2feb8db8e24fc73b670c4dac5c3a27b8e20d4530832fad := A283Jac.step 5 3 0x2582f8d572b06ed08fa39ed52b7bf6a7a4f7207161d0fe9c36f87fa73b0e689649cf66f0bea09b652f529577a19bcaf9664938b11d69cfc2bd04e3a9d90f1f2dfe5b0c5629c04 2 h26 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x3ebc01b8 2 596 [(0x3df024bea2e95d1a949b363bb1f72ece59204851674288527921e83308c31aeda11e792558dbb5890a6a8a6dad4011dd2feb8db8e24fc73b670c4dac5c3a27b8e20d4530832fad, 1)] ⟨h27, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness88 : Nat.Prime 0x1a32672f3edd94f97cddcc2984869e428250dd8737bb545c0ea8383ef76448f6a287a8abfdc6258c690bd5d37604b79749380b626f163eacb6c5f34f5440faa34eb0ec900437bb0c0493b47f := by
  have h1 : Nat.Prime 0x131731 := PrimorialPock.pock_of _ 240 2 21 [(401, 1), (13, 1)] ⟨base401, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x7dd0cac0dbd := PrimorialPock.pock_of _ 1052 2 43 [(0x131731, 1), (6569, 1)] ⟨h1, base6569, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5583e9cf15677 := PrimorialPock.pock_of _ 174 2 51 [(0x7dd0cac0dbd, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x357272216d60a7 := PrimorialPock.pock_of _ 10 2 54 [(0x5583e9cf15677, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x38c90209 := PrimorialPock.pock_of _ 552 2 30 [(0x2af1, 1), (157, 1)] ⟨base10993, base157, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x93495d4759 := PrimorialPock.pock_of _ 664 2 40 [(0x38c90209, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x79403ffcec62323adfdbbe91049d39 := PrimorialPock.pock_of _ 0x3f16f48 2 119 [(0x357272216d60a7, 1), (0x93495d4759, 1)] ⟨h4, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x495b3559232286b709f8c04227723f72fe0b9aa93fe4c169 := A283Jac.step 1 0 0x210a77459518ca5dec9a266693d88896ec31b3bef18cbb28 0x9ae0fa7afe74edbb47 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x59a8b0f8de957ec2ab03e72d42d364a2868c8c0dfda828c03a79a8e98d := A283Jac.step 6 1 0x53ae331c9e51f9dd96c76f0a656077230b9e8d8833ce549695963083d 0x138e4b1024c h8 (by decide +kernel)
  have h10 : Nat.Prime 0x8b38d56d31809aa93f953b8463f847f9f5167d2737182828778e9772899f0f := A283Jac.step 0 3 0xf52cfbba32508c936b589a85f64a2c68b635ae286a68901d74ebbc7faf871 0x18d84 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x115e67204f5cfb4b7d5eae1cd438c97ad60b975655b2d7c3e0f4ffbfac31e2f79 := A283Jac.step 0 1 0x11530895d0d217dbdf4d7a511c5d908b9844195269aca29a50094abca8bdf801 511 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1e4e6891307a8dba4851246ded8cd60e85d8e68053423cadf28767bcfb61e1fae32d := A283Jac.step 0 4 0x1c7169fad21de2ecc6d11b2185f886012a3620abb18dfcddd2fbe164253634da6c6 7147 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x11b400b4799fc2ac75f0c805e7a081e50d3ee523784585511a734f65a9259dce077b9c4cb := A283Jac.step 0 5 0x8719661f6c39324c3e215a31322cf4ba7a4930e936112de6ee413b1e5e15342e556d70d2 0x958a4 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2e08108d44f6de4a3a32f1b90a84238039eef8315f84935ca25ef94563dc0fba385c8d977234b := A283Jac.step 2 1 0x2e752ae209091fd2ebabc25b64d43c20be0f3caf377e2db97bc203164bd9ce88d13fa2d1ec19 0x299a6 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x70b02f06750ab3092c99359e29cbd1c52f6f4f1d1313b58ecb3c409fcd95cf250e49308c91ce7e2d9b851ed15 := A283Jac.step 4 0 0x2fde776f88e023d1f3221f866761f240585d2e527356fe8baf6b5f8be217c9e0d2bee3145864a84fffd469fc4 0x272b48a5ead74 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x466e1d640926afe5bbdfc182da1f631b3da591722bec4edeca5273061ccc84a2a933138b6b27b90d3a0e14902f := A283Jac.step 5 3 0x12edb4d608391809ae5b250f7c62c70d29453f9b35f02d3d48ce64c4c5e16e0b91fddfad712632723d66a6b967 10 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x13a0993f46ee90f00d2ec7b8c9bc8f0173ebe1cf6aa980a16c5db7f5c53dfa7f2ca644427655398b8da562d0a700a50fbd := A283Jac.step 1 2 0x8ec4b49c633776712e14a7e4cb22ae7595cc6fb3a9208a3ae65b3bb98c4f2945e41835d84edf1dbd7daa4f2d5f63e220f 0x47577321 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xb71ee6a719163d2a56ce4b0b71d585adcafb69593f220e068f436860c82f18bd18efb1a7915a85f4b7bfdd2b2afba8d473bb23 := A283Jac.step 2 0 0x370d16ed8d7a43711ea6d88140e51389072a54036dbeae8eb74cf266551bc97fcece9c46cc6bc4587925c69b44202e4ce8da7c 0x95473 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x15b76e2278fd9f28f1635eee4f73ee66683e68b25178ade1cf25595e8c09e0588f33da282ebe02f47f5c866522a7d1395516146405 := A283Jac.step 2 2 0xa3dd4d496be1eb43b3df0d7983ac2100cfef76a3192039c83536d290be67f0c2b121494acca099eb2ae041a3654c552ab2c377388 7772 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x206822ec9736d07333fefe9875368b00778d2972210daad25882c714090c806a5b4d0987dc96419ae97702b47ad609c091bc7d646571e7 := A283Jac.step 0 5 0xf46dcb1403c8d7b10df3be9e8a64099ba59fbfeab1faf8d60f9a0d136a29de0e042bc5a21e30a89907378b3729e0e8077a83a36b13f1 0x17e05 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x9b124f1e1f954b7743cf304788e1ff253c127b53202a66688989ca9f1e057a77f5eb9e41941d1c905287ffe630d2048ae9be232fb72cf913 := A283Jac.step 0 2 0x28a906b82bd0b5d5586c939665053a8bb71caf2fe096161f5fc1e57b003aab79ab50572fd8900e37314a65e3441f6d94ea1e823c2cad7ccd 1225 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x9705eee41efa25b9760fa023167d1d0b04209eaaada1892a38dac01c555098fffbfb1366a800e597bb8a7466ef551ece6da3995e3682dbb931d899 := A283Jac.step 0 1 0x27c221faf06b5199845027d5bc5600fb5103195fe6c7fc673e372601f09ec943accaaf1eb54ce3c94ce06cdaef74be60da947c053328a84c0666f3 0xf95119 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x2d13b45ab4c2f7cc881e0ff319115df02ebe607bbf8d2bf9cb3242c134f2e9f9ae44863a6afdfc436299508957ff7d1bf063c4ec8980f1e232657698159 := A283Jac.step 0 5 0x15f4e20ac8a77fee14e1300c832d06b7f1d64b6e1c49fc1bddf289eefc7507c2cc30235923bb5afd4a823a81cd5f75fd5309cac6f4dcbdde2b0201897e 0x4c690 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x8c430fb82b4a20424506c616021f3684a1d95bf267b8807405f9c5a5a8b7603ad24e28b91a8d872f67bfcabadc37ef29c9b1e0eaa97b608cf0c3d61fe43e571cad5 := A283Jac.step 2 1 0x1251b063db6d6d18482168f0d49725ca10c1faa429c3482ecc4411e7cd165c85924f4a002fa58271197241c420939f3572c742f7e7e7df1dbd68bb663b0bd4c7c2f 0x31c927b32 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x10a474fd7a22eb93dcf0adc0dc807417fcb42a48e30e843dc43582d387e4c20afab2d6cbc98a6337c387a64e94ed28622144aa88cd74a919f20d04ad9b01ea692919c49 := A283Jac.step 11 0 0x606edc48adbd9907ff51290a51a1f80ff4c0f00c3ed7de15253e18f5ea738e94473f0b6fca630000da0b3d348f2578eb6cedaa15d42a53b1f7ba234b9eb80424ee42ac 7776 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x640ce773ec917bde1664b2c64661928db25362f31964255a96c25808dce3fb5dd3b0a7144b3e858fea1631f201dfa1d26b6e70fd0b57e47f781055c280a3489983fc4450786efb6f3f := A283Jac.step 0 2 0x1bbe25c8068bf1bfac11133b510760f355a7599a9cccb5bdef6a5b24f287606387286871bedd4f9f895e637c0bd8795d8653cba06aaed3e4a9d5b87bcdde18b9fd5d20c821f3246402 0x603039d1ca34 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x44c8df1fb2a40528af653ae8506314c16a9954072174d9ae47a59c8617dcbcd0818972ddf519f17534c1bd55a186c55a2019d71944eb931675f91a631955b4384f7cd3061b2e00a0deb := A283Jac.step 2 0 0x5aa97b221cf899f2d78d4f2d62f2e2053b182bdc5e1d4c7d31ffe48f020000ee0148d38e412f16242ede67e49ec134ba3bd89556e27a8ebf444ae33d6a83134ea2e1f9765d3f3c01b8 11 h26 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x617fa 2 605 [(0x44c8df1fb2a40528af653ae8506314c16a9954072174d9ae47a59c8617dcbcd0818972ddf519f17534c1bd55a186c55a2019d71944eb931675f91a631955b4384f7cd3061b2e00a0deb, 1)] ⟨h27, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness89 : Nat.Prime 0x3fb8b627a5dc5f53aa3093098f1ad88e7033369c2a99466117bc70bde748d0e35a3dcd727d433e108408d54d80671f20c8174ded04adfe48c507aadd1cee3f106da0da80bbec4ee8871aa88bc685 := by
  have h1 : Nat.Prime 0x2c117 := PrimorialPock.pock_of _ 14 2 18 [(0x325d, 1)] ⟨base12893, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x418adecd77 := PrimorialPock.pock_of _ 34 2 39 [(0x2c117, 1), (0xb32d, 1)] ⟨h1, base45869, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x120b3f3749d569dc9 := PrimorialPock.pock_of _ 0x467a278 2 65 [(0x418adecd77, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x9a171 := PrimorialPock.pock_of _ 16 2 20 [(487, 1), (3, 4)] ⟨base487, base3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x38f4d := PrimorialPock.pock_of _ 12 2 18 [(0x4bf1, 1)] ⟨base19441, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x8d10a9802ae7f := PrimorialPock.pock_of _ 0x41d6 2 52 [(0x9a171, 1), (0x38f4d, 1)] ⟨h4, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x10b3dabf5c2aac54e685151a9c13db55f1df := PrimorialPock.pock_of _ 0x1ae0b12 2 141 [(0x120b3f3749d569dc9, 1), (0x8d10a9802ae7f, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x4921373c31646308761e21f178f60cb840d19877f549 := A283Jac.step 0 1 0x4e34cc5aa8d3503f662f1e129d2e2a3f57dc7ec5515 0x460dbfaac h7 (by decide +kernel)
  have h9 : Nat.Prime 0x19589ad402314ce1261b2e0fe53ef2f46edb57cb57186100b10e4ab168ff9 := A283Jac.step 7 0 0x1c49316f01b09301c5e9472378dacc00f05b05f39d721dc16288097a2721 0x58ba2ffc59c3ceccd h8 (by decide +kernel)
  have h10 : Nat.Prime 0xe960debce108c7400338ff87343213996b452334da5839bbd07dd5714691a390a699 := A283Jac.step 1 2 0x4b378b73a263a99aef2803050a97047a34a49c930c8721a197424947e60cad9df736 0x935293d0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x56941c5190f9aa2eead20ea7afe88dce5bcfd4b5a0dec42b9a8063513272c53c7e5f8fcdd := A283Jac.step 4 3 0x11cd05b77c5f9e16cef254031f516b632affbab345bbf5b67b6fd57f3a09db54962a680eb 0x5ef88 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x8f0b5901ab5cde72e02bea02811c633a6fa4d2adfd584191fd6a24ad6115c964b2143eeee10af := A283Jac.step 7 0 0x3425fae5b6f23a9547d1941867dfdd1f784aaef609f4ad2f322567c6098327487e283a1034b8a 0x1a6f6 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x2fd6f58794fa5164d5f7a425e21bb0c7e077d0ed1ecc1ec30e01d31add4dc10219bbba5c07795123605 := A283Jac.step 2 0 0xa8c43e10766bb3c3ebd084c1b08c5d4c59b8e12b0a85d224220c0c5d0e91b6e43ac2689a0c23767ddd 0x559dd5 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x266f2329513edba0b20b705ae467ad961074da746447f7ba543eaf123007fbcca80a3260c081888167731595 := A283Jac.step 1 3 0x5cce0e69c7874d4663373f568e81dd16b5911262831143dacde10c276a943a03b44935d031b263edeaddfc5 0xcdab4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x567a0f1cf6cd6e299099bccc81e94691a506eb85e1a21152fd841522df181ab02f744eb6c3039dba4d0ffb959 := A283Jac.step 2 4 0x289595a16ff53d7405e1e9d7a32d4b141ce39a659e9ae72cfb2e5490538c5c7043fd52b5bf312a7acf66b300 36 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x66b0f1f26513f2d15bb69032da4503ccf3f837aefbf068ccae89ca4328b01d92178639f40e8ad7f5fbe2cffcdf := A283Jac.step 3 4 0x2dba2a980b83ce0572f30ae8c36ff3b13a72233758761c35aed2e2a1636791ef9b009c63be37495f5583eec6e8 19 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x8fc4450a17454d0dfe9e47d5e45e806ea26dbcaff5f975141eff46503a1ef1b08c39f3b3c308f1b08acbd0259f8f73058d := A283Jac.step 3 1 0x2ef50faba55c6e0388f145bdcc6142ef1734326c6b0f2742d20df13ee865697d663dfa8226b85f08058ad608504052eecf 0x16665c4a5 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x2af9df15cd570fb1cd13035006a746532266bef9970ec9112aeba9a2aa953e90dcc49128c8e5b5e78ba8ab24acfa9ef400129d5 := A283Jac.step 2 1 0x1340becd0e55ff00d1195ac65ddf7e0d1e9f6e66b03549a276c90c9fecb28cdfdedeb0ec07e4a452b5e341ce37cebc02d63753c 0x4c86a h17 (by decide +kernel)
  have h19 : Nat.Prime 0x2fdadcf936f6c1e9ec6afbe04c68a3bef27e8907ccc4e6c4addafe84b8eb8caa90afdcc1776f8efd3a5b9649dd96c6813b83b00e7f := A283Jac.step 1 0 0x100ce4d66c507058001d53daa61705a7e6901c907a8fe1a505f02e2a37619aee7f609cf85c40365b55be484324fef4fd25602b7a56 4561 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xd09e1b4e6b9bb557c2a26205cd1829d4691f9d5e00aa5e0165e6ac4ecea6fdcfc12cc98cb78d2e9fdcb2c392487abb67707b963ce975 := A283Jac.step 3 0 0x54056452446feb6eea418bd01d24b8937da8748141a25369bbf8fe00d6ecf5ee8cc18a70badd98300aa51e4fed299cd3c7720eea17b4 1116 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x2a59989b136843f828cae6d61d7a7fbdd6b722fa2d3295c558a7abcb4d11544b1789f01130278fc98a8f62a44d7c5b6e7452f1e45ffab49f := A283Jac.step 3 0 0x6c05975bdf454d14c39cf3b2bdc1346560e4f5c997b794c46152e62776d94edd42606d8852fb22340a1c271f8bb95dc79c603eda0f1b744 0x33f8 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x164514d462cbb914d8b6f9c7df77da349a142d1a8dc0156d5749f7fd1424baaf47aabb2b7e56446ef9b008d71c44d8e38b9bf9e39a52fce81f51f13 := A283Jac.step 0 2 0x67c60bb829906d7a08cbb51001ade3aabdfbf604a8fee5b96ba04105a77ff75208500fd167d8933834bb7956be0d251358e4ad4cf00f75611ac28d 0x869e467 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x6c73e3f45e3106119972f4627232785172ea89b6f49893593fbb650425fce9501e312f57f96c37d8fd0f9c812e5a33494f85706c8a7f5d42ef042916feb := A283Jac.step 0 6 0x3570ebabc3b20346770f3ff8bf07933d03bbe664bb09ea4e3a8ec68e7fbdcc929a3efdb81f9587821c7bc85b7b006830c6a62de6f4f235e4902060fb3f 0x4deb4 h22 (by decide +kernel)
  have h24 : Nat.Prime 0xcd0b1afa0214af79461d560a1fe76b79fd436c5de6707694bc7e4afbd7d228f777cf22eb0d1686ad6a8125cc3609cf2e6b7a9ebb6d16825e3afb60392ffdd := A283Jac.step 5 0 0x3880a85b6c54d44252e5d362640f6383a6ff3a0e7cea60e2b93725798c31134f89de27f7f442fd24aecb2cc40421ad88d6e9db74b668754328ef79267d63c 484 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xa83b7336a92c237c40722edbe70663401eb42046088045bd32637e02e875ac7a2eda45b2ce2217785f1d4f5d6f0bce412562c7fd94b5dc2b2f1745f3bce113c5ff65 := A283Jac.step 0 2 0x2e09eb4d62a7e6e6fc1939cfd1c82143896901384f9f333860d28841d31cad6d4dce1a60a25f3088d028ce619bc67997ec921349a50ed6e71a77a69ab9ba11ac6948 0xd20a69b h24 (by decide +kernel)
  have h26 : Nat.Prime 0x165ba2c79d31f58ab685550311606709def3db0878cf9fa52d9b0284a30e2dedf4dc58e2af461cb5ddc77b473a86ec8890d0b108d7bdb004c5f02747ef37c78563276b87cf := A283Jac.step 0 7 0x3e5bd1faeb583eccbc159cf7ae8ee4eeb384a97196548c0d82123df88adcf7c6f574a5000bbbe4b2a7a6d3ec088de59df9dfca7d48516905379ec66a2125adafbddd5d9ef 0x2205b1 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x1b002c0d2fd2d4849571b374d6db949eb7c63c8088f766c4d331147e0a97e0c5f93b7e9fe2de64a58c45d5b90ac151da98db5decaa49664608c2aa4971322377c65310e4c3f424ab := A283Jac.step 0 1 0xb58a7c699f9e0f2c5b5489407ddc22f0488e5040775eb7188d4d0b058e04da5792d919277dc2ddb2cd98e977f5ec5b76ef6017699b44b0c662786ea806c2d588510f416516a51b8 0x13528d1 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x4abe44ccdb2e79c91059d1b62c1bf8711e7044bf6386557c2665fa6b3695566002a10d224bf6e6904b1c3fb1ffe2d186577e286160afefe9718508ee3eac20eb187d55ec55894e301fcad0d79 := A283Jac.step 5 1 0x250a4a2eadccad8dd2b52f23dd4da22166962c8cf35a373fbae5b8da2a6712d892f7d799ab5b6f852049e9e1b0dc78c91648b4f46faebca4644e3aa492d228c04afea0abd6d0c6acf642a4b76 0x2c4a8b2ca8 h27 (by decide +kernel)
  exact PrimorialPock.pock_of _ 3492 2 622 [(0x4abe44ccdb2e79c91059d1b62c1bf8711e7044bf6386557c2665fa6b3695566002a10d224bf6e6904b1c3fb1ffe2d186577e286160afefe9718508ee3eac20eb187d55ec55894e301fcad0d79, 1)] ⟨h28, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness90 : Nat.Prime 0x50401405411d00e754fef12edaf99770ea6d31cd1323788fb79b042384555f4a5470a8f1bdf6338519e57f95ec08de27b32b39878653e3584f386e77a05bed7bd86b403d944a86e54349243d0f43 := by
  have h1 : Nat.Prime 0x186e970b30f := PrimorialPock.pock_of _ 0x2d92 2 41 [(0x10a0f, 1), (2113, 1)] ⟨base68111, base2113, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x5169d3548cac5d3 := PrimorialPock.pock_of _ 0x3550e 2 59 [(0x186e970b30f, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4a1d3 := PrimorialPock.pock_of _ 90 2 19 [(3373, 1)] ⟨base3373, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x38599912d := PrimorialPock.pock_of _ 0xc2a4 2 34 [(0x4a1d3, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xffcdbc02867b := PrimorialPock.pock_of _ 0x48a2 2 48 [(0x38599912d, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x13ac8b3e119ae8e919eebeb7b35c6aa1a52cb := PrimorialPock.pock_of _ 0x3de94c430a 2 145 [(0x5169d3548cac5d3, 1), (0xffcdbc02867b, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1b0c632cd81f435f50740b1e7d0504a3185aa4bf850a121 := A283Jac.step 0 1 0x8e7d7f6d1c88c2ccb3802746216b5195bb4b9cec991edb 0x15ff4cda74b h6 (by decide +kernel)
  have h8 : Nat.Prime 0x41ee31bd4ecc3438541adb197ddc8bb11c3a46f0a511e42d := A283Jac.step 0 1 0x1c7e8f916f9d4e82de67797ce635dfe641f80fd8b7c0634e 39 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xa20b732597c1c2afdaecd2b5fef914aed5639247a3758bf97e8b9 := A283Jac.step 0 1 0x3a4eb4d7a41ebedc2684a3aeb835b453106b0619cc3f4f36dc172 0x275334 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x93394be381897417712baf4c0886545b41ff28aedb21bba07f14ade4aeeae79 := A283Jac.step 0 1 0x12bca0f040f6ce77f2ea45ebbe3d4f1d916a9b844212e8a1e1ba6ec16d4aa48 0xe895f4ab6b h9 (by decide +kernel)
  have h11 : Nat.Prime 0x225d7ee8443e9dd3da7ce4635c6593ec6a329e23dc92e52774885b85d72a6ea36f8f926149d4235 := A283Jac.step 2 3 0x4fbd341cf4f5664faf4e3221bbd18df4f0eb16b851b7fc7c3b7cb38e49d8d6c655937cb94e1af1 0x3bc1848980d028b2 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x11737a71f2a7cc2594f36bfa74eb951e0dedb44e56d9341262b94696de6b7974de69f743d92ad4911 := A283Jac.step 10 1 0x55fd138b999eaceee5437093e8e8dc384b3a1e8e327be28b750fa47e9f2976947d7834efc9590259 130 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x11637dd307e2cbb3cd89bf174ae397095bfc5bcb08932ca344af69714a9b2920bc77faf4301e2ecf0c92fd3 := A283Jac.step 0 1 0x85eccd45eb205b0b72e523b87de034fcfefddc316e067c3775ef360fa284511be55172564a7d37b08196d4 0xff157b h12 (by decide +kernel)
  have h14 : Nat.Prime 0xe813e24fe76ee18144c66042eac4da4ead0d724a20f8f0504ffb15fb54d77c5e3587bc0c2da1fcbd14624f19e6d := A283Jac.step 0 1 0x2cfb575d7fa1f0e36785240496a3d9f0d7b4a7592f6fdd29d4c1cbbdc2eafb3ecc1cea8f53612c797ea0f8eaf90 0xd58b5 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x218adfb58c730697aef0abe9abee738d5f02f184b6c3fabe079d98b735c218ff03df21641d33085b1cc1b281d7b3dd := A283Jac.step 0 1 0x8c5234b7507ef0350114d82f6e7c1624f54eaed60ad7b2be534b721030c337b5247859e0cbfc42efee7fdbcabeec5 592 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x64a09f20a55913c70cd203bd03cb5aa81d08d48e244bf047882dc52721c1a4317e9947b5c2995dde5b1d915a00327b := A283Jac.step 0 1 0x1c76d4b6e3751fb7a22e001cfa15e2bf13fe36b22f61131e908c4be20520eff88ca8619978225d7a292f28290053de 3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xe26fb0136612c211194955898459c8afebd5aecd1a8d215f9a28c15520e1b4fe3a0c010ac6393aa6f16e9d50b319050d9 := A283Jac.step 0 3 0x186db617137396b9ebbf08c76d80a829a0794484f30ba1b1768f845852c9feb5aacb07a78ea41e1e4640ea05f6a93833e 9217 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x6daf051ef8334a2f919e94649cd1d6ad38dfb9aac60ab9f18b8e2201a5f23bcaf389ebdec71f6ef63a8253261affcf92c58e94d9 := A283Jac.step 3 1 2 0x7c010aa h17 (by decide +kernel)
  have h19 : Nat.Prime 0x134bf622d4889466b0eb43060e6b479e98c75ae82bf9aecc0326ea06411a8d0d8b429ff938aab3abbbaf9ce2947d5d1d9489b41637d1223 := A283Jac.step 1 1 0x3ecb8ab0e0f2f6640d95a1dd3a963dfe6c7720344b1f75eabf1a12ccb950cc905095ae2930f11d9e33f17a44f0f46e2c585e2a6cf69ad 0x2d09cb4 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xe608c769b51727132b88883b72635f04ddc27df13239b17c82932447fdb0854a352a05ba601af61ad8ed8c5f48bf387ac886849a94c41af5ef := A283Jac.step 1 0 0x5ec1165da4cae162b27d48f42735302c5de728bbc71a0c5c41be25a5a2730f6e860bd73ef621ad44cd4bdb812fa879a50ee92cd2eda11ff0c6 0xbebc h19 (by decide +kernel)
  have h21 : Nat.Prime 0xb5f66751767c4e62a17e82316d6dcd5f3849bb60e5ce5dcb0e8bc288dbe5b078a172c7eed75c8eba0f4e367c1f9f5a405bab404e050a927839a35201b7 := A283Jac.step 3 0 0x5021a26d942679c801e1d4a42d0d1bf3270c8422be0eea13e6917ee3b1f73c827470e6f452ee50fb4b37cd58e34685466a8431d0824e1fc1576c68aceb 0xca8082da h20 (by decide +kernel)
  have h22 : Nat.Prime 0xa335c3df09b96a3e603c00a27987d951caf4a5a3ef157da16d32b02f3954bc5a1a3c8ab388694ac0501c828a9ae8f6ed8125d8139d35187f5766d925415eeed := A283Jac.step 0 4 0x13e5bbb02162a0d0aa5448b0fd3f07b8de5ff09ce219816016a5adfcfee9c1bf5521b1b7dbbda39739a5ca4e4641cd18f221ea3c7b8ce696cddd8aacdaa3ff7 0xe59e1 h21 (by decide +kernel)
  have h23 : Nat.Prime 0xcc71802c29e1571ac472095785b5f07419f7f660daa36e8fae96277c1793a9b3f0d54e1c4f9fa3e77ffa7ec569e00bdbb11a4b2778d389bb2ae36cc79b2a3ac9885 := A283Jac.step 2 1 0x31782cd6260b36ba77744c80bad2735a57dded698391f2851e7bd71c2c978a8c1604587635f79a0a0885ab38ce21450098edfe3155aa9dae63d8141962d79964ca5 0x140ad h22 (by decide +kernel)
  have h24 : Nat.Prime 0x229804bc0ef00eece92eab756c6249c24db4c9659a38a2fce16462945ae1df0ccadce68ebe83e4ae2793846ee3acaf2bb6300e7ff56f5d44a9d0cea9bdbdc19695223353250aace607 := A283Jac.step 1 7 0xb3d61b05c1e98105b67ff996a255f45c1416e19d63fb0074eac98073575d8ecdf138f5525124c448757131da6af86352a0d0ec64b0e7ebb53ef3c124210eabdba2620e841094bd771 0x2b515583facd302 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x85d704d1540ae2beb5687f7b1c83843dad8321ef06da7f153e44d124d85d3f650e1b0440e3014bc4ac548646e8ad4f7595f05f6e5f98fc122e1cea1b69d6417ce90e71992b6cc9b6f2137 := A283Jac.step 3 0 0xbf020e53439f476d617e3dc9cad34f9d0e7084c82048a9d3bc12cb245ff18c26642deb2351f7fae26b58f5dd13e74e3a341a5c937f9c01301407c829273299496b985b48d6c859bb58f0 0x3de7 h24 (by decide +kernel)
  exact A283Jac.step 0 2 0x1760c2f000de0d2c94c49d607c3cbd61ccf127355a712b70e96c59157e0a390209998a3eadd13520b935dc051835613f093d8c61b276f0da851750fa2c8680e7971114666b9bb13437a2d1a5c29c 0x997f551 h25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness91 : Nat.Prime 0x90b80b871c1f36d9ed93a1793572ed50df7b401402604014596a01e6fc8ac723158626f5d9478eaba7dc3173d6a0f0770a8421a432c9bc9f72c3a4acb6c7d9a461f211cdcaadce56613a64aff34f01 := by
  have h1 : Nat.Prime 0xa8e042b7 := PrimorialPock.pock_of _ 10 2 32 [(673, 1), (79, 1), (73, 2)] ⟨base673, base79, base73, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3f541904b := PrimorialPock.pock_of _ 6 2 34 [(0xa8e042b7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x40a430b5f6808f := PrimorialPock.pock_of _ 0x1054ea 2 55 [(0x3f541904b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x53f0015e9debcee273823814c7 := PrimorialPock.pock_of _ 0x14c6b35bf35da 2 103 [(0x40a430b5f6808f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xdc184bb7af913f8faa5cb75bb8b077db3031a17 := A283Jac.step 0 4 0x69e2561227d97bd27c8a53d3ba83014c9832d96 0x29f43c42659119 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x4e84cd219ef2c247d8b9e137f8c61afb4e2e30aba2ff := A283Jac.step 0 2 0x17ed8efbc22d8fd96651f498b9dc3deac59f52951749 0x5b53f h5 (by decide +kernel)
  have h7 : Nat.Prime 0x15cbb62336c13dc64224a49bef9160f7b78610b6f1649867e7 := A283Jac.step 5 0 0x77b53f99dc0d5f61d63d28252c0c3c30ccd1ba6d5aca3ee8 0x470fe9 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x1b2bf70bbec876ee634f0a1a679742013ec0d91da9b4d43fb8a4926063 := A283Jac.step 2 0 0x7bd1f24728842d809968f353799827671bbf9d45b4b36f19eaf0c38ae 0x13f24a996 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6cafdc2efb21dbb98d3c28699e5cf38de6a04905b57d0b012bee1ac10b := A283Jac.step 1 3 0x27d5374f45235f9bd3a262f66179c20cd78bddb4744a2ed0b23923f9ba 4 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x5a3d128351a96079d26f0e5d90e794833de3574158c0b383f4f7292d48c5e3 := A283Jac.step 0 2 0xb9b41924193da1e0943ac9710f0f4be1038fdc4b0f22a64b2b65fed3fba28 0xd48c h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1217232b8acd85c8ee085ee4108817ef2247ff0c9fdd7195e0b138f3b6e624dae1b := A283Jac.step 0 2 0x743df803f92701ad8e278d12ec437159d2fde49d39cf50c5a1fce931061a553d5 0x33523 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x34bf05e94063054cf873623d533d747d65364c55bd680f4c9e26f8a33def266c5e211636a43b := A283Jac.step 0 3 0xc09a5da5e2f4a65892ba5b5b11060e0d45c9d1c9061841c9bbc64380d2cd8dee4541cfac346 0x2ea6b8a02c h11 (by decide +kernel)
  have h13 : Nat.Prime 0x7fdcb74246f6894f6f9d23ba8c924f2c20a339d8975448ff46ebe015f6ed1e3640e1a8d7ff1989bb := A283Jac.step 2 1 0x3a40422005be7730d97fbf076667d8e063445dcedddf64c4dc19f150abec3549709559b03f2e6866 0x26c92 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x218913fc2a366ed3a01f7dab33b06210419cac7d2f5818a55423106dd83e1a6482af3ffc99054b4b4667b53d := A283Jac.step 0 3 0x5cfd04909bb9b4d8ecdf3dbd531cf24be1354f30f361f8dd8094c53ed74e639177fa88567c9dcf09d6d1728 0x4324aa27 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1da98e14479a5b70e11e3a98a0dd200cdef8c3354e134c85af54e277ead38666d73945285246f5e563737a551975 := A283Jac.step 0 6 0x2a30259783b60e1487b45f80e09e5cb8c4127984072cd3918116f95ab7bc4ff4378b872924bf833fc7d812ce8e2 0xe26f h14 (by decide +kernel)
  have h16 : Nat.Prime 0x331915c0ef58e78573cd12f0ed1cec362c1a8846d37f3ede81551d0cd9f664feb76a7c441e0e79bd82e31126972239 := A283Jac.step 0 1 0x14d9087cad9c1a4e53eab22c421848ccfc7e0b175b4941fe545800da020371562440c503d5fcfeeb5546600e9fc321 441 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xa961afec1186b2fa7990d4ef46d8a8d9a4c3b1f2ffcbf1a00ac1f619ddaa03629aaebfea69ad992277bf8e7a031363471b254dd81 := A283Jac.step 0 1 0x12a68d8e94fe823c8c61f615002ac451c4a6b80fc703adced2eb9a336d0160cb9cf101aa10e27342ec833867f5d939a9ce69cb070 0x35099457e4c0 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1c544f9d5a9a6855366f022d18f862958eb79ef6255a4b24856c9aa41563e94aba564de7e180fcb4c2224bdfa9f25fbb45f73fcc34061 := A283Jac.step 5 0 0xe053559672379fc7805999d85b6155e61590094875d07b046aaee3a3b9242efbd7abcff075b679fb6e64343e3acca9e9265bb6e6e16a 0x2ad1 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x4fd512962b17ce7794714e3c09ce7155b58584e602eab35ff92b5008b4b5ae9b672c2c6d3172387863efd79ac0ddc1978eedf561f425f52d4d3 := A283Jac.step 1 2 0x12819bb8db9c5205127ea29a51bea21ad947f0ca6769afc5837e9109ee98de301bd514ab22e1e3adb3802be228f79e84eb1a79e1be52f1c6ea2 0x2d168fe h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2524dae71b1a525a1eb2ccdecaaf0bb6d91658c2d5bcebc7e82a613ba0f6c9e2e2756de1512a530c2af920cc2140e17a803e3bb20383a30bb94ffca5 := A283Jac.step 8 0 0x19c4d4062504872364f525f7f67bce399917304e3489cc479ac2dc43199f55a49259cbe6c1857ea0a462459322a8d141ac30f0bf92ee73f904ad578 0x771c4 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x289ebaafae5f8c3f413a92926251cf459b4b8a9819979de492bf920f6d8eae5becb09a35ae91ad6953b3376c1affa2e38205739932788c90132cc76ea7081e7 := A283Jac.step 5 1 0xbf852a055df14d715cc5ba06df2371001d5651d4e3335ae4979f096b823fb6b3f8bc6392bb05e3400ccd20543cbd484f0f9c65c55dce17ba85476ec5c39540 0x117f51a8 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x5b65240b4856fb8e52c3c9c95d38125c9d69f7d6399523424a2f08a2b681084eb194a7181db26e844ca3ab417b38eb72435d16d0ec674cfccfc3e0636653631b := A283Jac.step 2 1 0x2559867db870fd475f9a34b078af35ed5259a4fdb7e32f3f7758a8b9ab6afe812abe807971871e6180a0970c794ce800364323280236bb927321ca389ca12ff6 36 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x344057c73cb9c96cb8a404c4677ba68e819740429a094a0393f34d93a61b4701554ce226ed3fa564f61c0c07232c71966e3292f3e1adf82c84796e650ca1540e3cfda9 := A283Jac.step 7 5 0x227c3951e312f04a9ffa0a790fc5d0424adc8481152fa263083eb05f514e3e6f3f8e29c4bd9d5e5d6f257ea33ccc6bee0210f43f977c9028cba7f1bd3f2b3ed3f4ea7 0x925b7c h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1fe6b89778273de60ccac399195e12344946a40fa9a363dc27382f81010def5de4602bbca27207786bda98175b09072f3070b65bfbacb5e38ff78b2e13c3f06d37299de42d := A283Jac.step 5 4 0x1163a18116f197a6296a170d86df749ea8e8a18819131f7272609694a45dba59cda56b205c120d323ccf5598ff12c4b069ffac9df1c108f1a234b3fcbfbe5691f24e6806a 0x9c4c h23 (by decide +kernel)
  have h25 : Nat.Prime 0x22050ad98721d90253a43a96440d5169c22454f4b3e73d7dc5d2eaa8921fdc43208a8f56b37fe2a0ae21df6ab5f1b2cb368897d1c1c95ee86bb8a7905f114fc69c3f9c69e24b := A283Jac.step 0 1 0x523cb2077a34acbe959005affba196b88873748b0eb2064adbe986dc7299625d82b037cb91a63db8130cafa653d88065ba2727a15ab7e0499c67a21dc532f07ee9e56eab317 273 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x3d282e35081f8e11ad3bc2a11542e46396cf9e6a4b0a395f6a0da8af6b20f4dba3b5850f9de45b567bb2027fcef73e014f3035bae7ef942936cf2b83df5197ca7b6d830eda5ec3a835 := A283Jac.step 5 2 0x3000bebdabf06e899e027192c003f386960b49782ab332fef8b05e7d30f3b32104c78a74204f9e7dd07f41437f90faac750fdd03da6d752f322491d2258e9e98a2241abb690c7d2fa 0x1cc3594 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x1b716834ed707db23cfaffe6708916a03683d70e08cb549702ec47a95631d499ce3a0e36f6c2da1c8627f50b135b5c3c2dd97bc9913f29f6b875756989f7dbeed18a75ea646a50d18cc4517f49 := A283Jac.step 14 1 0x911853060b55117479889c67c1eb758637e2c593bbb9d0371b6c2bb92f31ad470c4e31dfa52cb0ece12bcb4edcee49b56d29e918390ae385aa5cbc1a0e230db20da1abf1ac60e433e15978cb5 0x72e001fa h26 (by decide +kernel)
  have h28 : Nat.Prime 0x1014730f031fe9a66fbb11f105f05341dff14002392723907bb671fd388132921ed6045434962c4bf634e90cdef5700d3a0eae6793dd86bc6215bcf6bef9c2d96037574fc12fc197d1ea0b2ffe97 := A283Jac.step 1 0 0x65ded0f0e7ae7435cdc59bfa0877e4d1423c00caa9f1385df032d7443926f9650220eb650dd4d7e3bd051b422f4ed73e6a39d90f787a143e372d3c1d831b8443a045004f4d19cc9caee8d15e4bd 150 h27 (by decide +kernel)
  exact PrimorialPock.pock_of _ 2304 2 632 [(0x1014730f031fe9a66fbb11f105f05341dff14002392723907bb671fd388132921ed6045434962c4bf634e90cdef5700d3a0eae6793dd86bc6215bcf6bef9c2d96037574fc12fc197d1ea0b2ffe97, 1)] ⟨h28, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness92 : Nat.Prime 0x1099ce529ceaebd12e07a2293d33ba098c0c4cf98cef206c61412c3388e00271d35a60f65df01b0f8abab307824dee2bcd854ee1b801d3901f0c986f71b6cb6f854ed62b2a138b2dd5575c851a2c913a9 := by
  have h1 : Nat.Prime 0x5820d := PrimorialPock.pock_of _ 36 2 19 [(271, 1), (37, 1)] ⟨base271, base37, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xfd5e561 := PrimorialPock.pock_of _ 736 2 28 [(0x5820d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x37beb := PrimorialPock.pock_of _ 90 2 18 [(59, 1), (43, 1)] ⟨base59, base43, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4858e1173e88c7e35 := PrimorialPock.pock_of _ 0x14fb1c 2 67 [(0xfd5e561, 1), (0x37beb, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5f4efad5d8f6cb63d89efb7 := PrimorialPock.pock_of _ 0x1513f9e 2 91 [(0x4858e1173e88c7e35, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x380dda6d380d613a46b74975312037c5 := PrimorialPock.pock_of _ 0x968fe7e5c 2 126 [(0x5f4efad5d8f6cb63d89efb7, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1e0de94b80dd3a0ff84f42f04b6055d4cf518627bb5 := A283Jac.step 0 2 0xcbbf1ff5d664764c1d6b811ae5015ff1ef7c8f49e7 0x894236084e9 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2d6cc52158e0fe2386ac663c506c9f0812dc417b3ef8cac7 := A283Jac.step 0 2 0xbab1857aa4dc51c30cef66cd8333878c9f64d54d50fb8e5 0x182ecc h7 (by decide +kernel)
  have h9 : Nat.Prime 0x87a11177f11469f619498c120a3550eb5fb6a7bb458dc8550debf := A283Jac.step 0 6 0x172bac086d66c6e9b8ea1d9677adc77568ffa344c3ecbe2826976 0x2fc5cc h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1d6daf86a3629c7e4fce54f7d5fbed2d7dfb59335aa2c2a49bd571ca6cd := A283Jac.step 0 1 0xc79894f608844511f386e0f015398504d7ca4542b69ffb670b41ea06cf 0x378bd4 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x161243a4fa89f55ebbdabfb9e07cf1b93490fdbf60cf79a02a1efb5e9425 := A283Jac.step 0 3 0x475ee3029bfa873ca0a56487e3cd2ef6aade4f096825cdaa3359b4ad7e9 12 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1826e4e0811abe921bc008aabb83b406a78fab7385bf7f8b141524176098544f85 := A283Jac.step 0 2 0xb75946847223517139fd1b72497925aff66094caac7f6bc48074dacfd1200d6e3 0x11821d7 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x38c3c4760144163f6cb3827d1a69e428a8e0f15618b2e7fa435db206b8b40d549d5a7a189bef9 := A283Jac.step 11 1 0x128e6b10cf9b65f6b14539d7b5a67752106e0ddab266b6a7c1818d1ffb29349aaf6c38ad31ff1 0x259ae716c412 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1e2f18d73f6c545479acf3c2c5ab8e721ecc9c538f45fc004621bdf680e0e48282a0c123e4d90313 := A283Jac.step 2 0 0xf0eb73f7c1fb653438f3dbdbb89e6aa7c629c175f960189bcf9e53f9e338152967e97976efba876 2178 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xfe3a1edfdbafe76dfccf673bd0658ef7c236aacd56894070ab7976c8cd30fd4e6ed8870e75191e432fb89 := A283Jac.step 0 2 0x15a15aa449d0ba376d6f2210b68b22b0f1a940ec8579ad79129e4eaf7177613bcca8d8756a965ce4a7f5e 0x86c2e7 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x4f517091d04d94dfa0a0185e82f44b42f43c254fd1e9c3435c2ff904dadf4372bc9f01b798cab67f5425ea551e45 := A283Jac.step 4 3 0x124b78172283964f63ca39b8e8c5433b40c3deb932c66f3de281336ee2339fc4ec3f6d4632f2d8348657c42bad12 0x4fdf0c8 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x14d63f77a9c95d55cef52e5c9c166cc367f14ad96c6d790ff74871156e8a887bf1772ca3d05903386e25282974ce1341a1b := A283Jac.step 1 0 0x1a456efa55457fb198aeac5b2c1c8267a21fc1461e8c8a876fb9092e4ef1347e1124a336348d1b58957d966efcdec5c3d6 0x4340560 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x3e82be66fd5c18016cdf8b15d443464a37d3e08c45486b2fe8a0db3f551f1d1dcc206dce8b05079b71638af5b9198316b23 := A283Jac.step 1 1 0x1c0d5048f33d432df623d5a809db82521befe0994d4f5e8e62d2cf5e581e7614fd7f10195c6dbac00fcaac01358d14e9e50 3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x2ee20ecd3e05120111a7a8505f3274b7a9dee86933f65063eef26783d5d43801a3ce9cb2dff7c356080ccc441300c61ccce9 := A283Jac.step 3 1 0x1737e99e4c8057c53c836e4c9933cb602bb714838755e29d5e3ad4007762c7ddfc25d0535345555c71d08387d1ced1ade3f 12 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x15d0ff23bb1419210baef1bcdfd281b2d2e86025a1c8d1c63624495c52d80f34f36041f36df74e121593dbbe1e45e557588a484dca8b7b := A283Jac.step 1 2 0x9b3a304782f14b57d57ef3592de919ba42da185e85ea69cc30b54179b4815e5b70b222bbbf9f9dec2716c07ab5337fdd54e1d700a3812 0x77204c74a8 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x868bc192d39917b8faae909907f2e960b9194a67114a355e58e3107758672bfc210721527efd4c02db5f2ec14d1e66f81232deeba9b005ebfed7 := A283Jac.step 1 2 0x3ca50447989b474d346a48f0d463b8e9f2405dc79ef0603926fcada5a122d6456dca406d76d005124f5850851172b629d52c38ee6a755bdaa1 0x62acd35 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xfbf27243e23605ff21bfc602e5628e3f2c4fc9f38f0b5cf667f002a33daa9348ced0a6cba9afeca821f05b67b1506074fb79d267966170e272f6f723ed := A283Jac.step 2 1 0x22bca05d10eb0ab90cdf5be23a0139158b16febbcd8cbc7f948ae1155fd258049fb980534c0c9215d8882ca1853d640c0d84668251c09288523ce14fb1 0x1df60f1 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x52e4ed382387215d1ca85070beb52b1a3714f97f5c12718b498774196a006746f37b2d433176cc2f42557552ffa820c957a504d17f18ab6bab993708ccabf4ed := A283Jac.step 2 1 0xfe2017953cfb174014466ea810d6b2cdd7e8e880addec0fa1db44ff089f18f6069a83b7531951fedfd0151916fb965e5fd7d5a72d3ca2e94d2a6fc8bf3f6380 0x543a4c h22 (by decide +kernel)
  have h24 : Nat.Prime 0x221d5b7efe825d527c37c14788b371c3f55f95c3500be7cbf02ae3eb895199a0c0d0a2b5020068a3725918f14d1bbf285d626b98089a368b2918d79f2c80960f35e0758b41 := A283Jac.step 2 0 0xfcd72156a8c4a00391f877790f30eca1d4dbb260193d86ece12251bee3d87d415a30e0b18432fc931df4c523af734b8a5fc345d006697ffe1ba356639e710aa790c7bd28e 0x695afc5d55 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x6658127cfb8717f774a743d69a1a554be01ec149f023b763d080abc29bf4cce24271f844f559acc739088eb72df8b01a6eb22978428926f76c937b278e6c74ae9a65d8d651 := A283Jac.step 0 1 0x21e3463d68fa6f41a41f71745f6fe90c35d3c8575052f5461d3c25dc2c10b1c0ef2554fb44816a9e552249eaaf6ba89b59e55f4886812e0cdc71c9ae68061c3468c86aeef7 3 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x178a5dee66362ffe54a18b42a4f78aa69b16adf631e1a49a1802d115d3f98ce662cfd53e522fcf9b31f2adb34c4b8af781fd2cd8ef884813a0334c17fc30780c387f1e905aa10d2d := A283Jac.step 3 1 2 0x3ae228 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x2e48806bdf1f9bde47bed90018bdddaf4ebdd82922d48693232351bbad930dc15ad8655f9787fa159aca58e8892d20c252ac6435815c922c496fa7247bcd927b7b99560813ec8aa0b341 := A283Jac.step 3 9 0x621b10517666e62eaf5258bd947bc2bf5c90d377a4add2d3b1c219ced5da4a6775e4af4c393487ece69e9cda2feebae07226cb2ddb3b05c413ca779febf386551d8a3b518637d1787a9 0x1f753 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xdbaa197ff7f704c3f682c7e7756d1f2306b704eb3c4eaab453c4a0e9bcccee48ae290920b022ca2f1332f2bf8784f5dbb5a99d70361ce86cb5e4aa79bc69a5a2907703ce863de626f1749b := A283Jac.step 1 2 0x537c51037b7bd528528645f572529f259daa635e04551aeb5515d16ded09589fb6165df484308ae07dffd4ef98db151d78dab4e3956658e008dea2bb7122ef2d6a77068ece8ffa8b13c459 1215 h27 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1358c867178 2 641 [(0xdbaa197ff7f704c3f682c7e7756d1f2306b704eb3c4eaab453c4a0e9bcccee48ae290920b022ca2f1332f2bf8784f5dbb5a99d70361ce86cb5e4aa79bc69a5a2907703ce863de626f1749b, 1)] ⟨h28, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness93 : Nat.Prime 0x1def5025f6acccb880578a1928a9089eda57db4e31320d71e534ac45b8f5ebc236f2a5ddc1b77d81eaa3f3e5365bbde9a3e26619784c2da63b3211cb5274bef5ad32c363dec6960c39276e690563b0f6afb := by
  have h1 : Nat.Prime 0x28f495 := PrimorialPock.pock_of _ 252 2 22 [(0x299b, 1)] ⟨base10651, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x19f92727cf7 := PrimorialPock.pock_of _ 0xa259e 2 41 [(0x28f495, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x24e33 := PrimorialPock.pock_of _ 290 2 18 [(521, 1)] ⟨base521, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x41fe73f := PrimorialPock.pock_of _ 458 2 27 [(0x24e33, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xa7daacd50c64dcfd9f8f7713858c5d := PrimorialPock.pock_of _ 0x1911bb8bad377c 2 120 [(0x19f92727cf7, 1), (0x41fe73f, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1574f23918496eabb1a9872b919931cb8f17920690705 := A283Jac.step 0 1 0xa54d015fd0c07cf48de62675d239c76db91b941c3211 0x20b97963732de79 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x147ff23e3d873f9ec4d9d26ea4a8d06aeb0dfee05b128807aeed1 := A283Jac.step 1 7 0x7836a84d4008e3376cc0413a1fd20041a7139f54616193d98046 0xf494ebd0 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x147ff23e3d873f9ec4d9d26ea4acf6c40aa270521ebe08f2cb9031 := A283Jac.step 1 2 0x4edc04e90d6fcf4d671264afe54ccca2457084ff1516bcffed8b4 16 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6a0e23192c8ec8a19e5ae578b79153a2c56ebd11769abfc07d66a0ef87386d := A283Jac.step 2 2 0x33940956cbfdda66e7824fc654c1d8c0c806e7563b7e63f631df0a79804012 0x52c691618 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xcf51413e1b2140782f1371fa750e9884ebd29ab4c3ef04e72d4a4b64ac2331d2d1f11 := A283Jac.step 0 3 0x16734e570eae16c54b23c7adf4fa2239387a3ba979f89b82a9c8662ae9c59f12de68f 0x1f46e2cf h9 (by decide +kernel)
  have h11 : Nat.Prime 0x40c96463687a64258eb6139e44948fa989af03a0e249fa80c12c3670df7af12dfeb8121 := A283Jac.step 1 2 0x89106e26f6d0ec935918368ced56fcb99a267ac7b604abea28ba76ce4390b2e78f9f41 80 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x8e931d4fab51b7ac35b94e78d38e06838a8a4e55ac7c2a00f8af698596d1a81587404ac3603f62d := A283Jac.step 4 0 0x33372d3f6dbc12af5512554a87f7ef0c972c58277c843786c12a92795401d30cbfd35f5c977d9d3 0x2335fa91f h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1a85f1c5f9162e41e018c86f51d589d9d69cdf877860959e875f9227b63f13016f1258c6881d492eadeb := A283Jac.step 0 1 0x937a353f9c623ada092e3ba471a41f4cd269d5beff01f5a5a91c819ecf51063452df5aa77e83a33d121 0x2f9fb h12 (by decide +kernel)
  have h14 : Nat.Prime 0x4f91d551eb428ac5a04a594df5809d8d83d69e966a159b9913fd6b513bf6aacba842cb82743fc72271d7 := A283Jac.step 0 3 0x1a3db73d999689cf19f787f26e7f194aa97a10f381898e3deda13867e60cca1706641d8cdfaf6b5fb418 3 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x21d4f89c61b07df301243cb296a75c7d40934bd3e2410bca173fb88ea611e26f07f99c2b14e1225b4131285b := A283Jac.step 2 0 0xc52e8daa8db98da58ae6449fbeafa34b2be48fe0b3e720dbbb3ff667cf18775c5bcb0e753a8001f4a72dc7b 0x6cd9 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2bdb7a5d6868cd6d1336c26d8ef14e516545295af628066c98d94d3046ba1441f419d78ce605b1d2415a9dc782199caf := A283Jac.step 1 0 0x1137b7215287bb9561124ee11c81629aa8216492f9778aaf72402bb77e2d75c715ab248e922d67c7eccf5ef9da7645ff 0x14bdc4ae3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x80733c9f6916ca7fd101266bae621fb8069112c247e873e8b8db586f1c8c36dc4b3512a05bc84183447077ca3303dfcfa8d7 := A283Jac.step 1 1 0x2fdbf93d72e0545cb4712c2d1946782ec418914068676c413f70309ebff9459760f88eeab8718a5cedff64ff5474ac68e85c 0x2edc7 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x51e90699d8d0c75844e8ef99be200e3527376471c12c076aa5614de76609f3f2eb613e31412af0b65b1100e63dbd2020d77a5e4f50d5f1 := A283Jac.step 6 2 0x1732928266d45002d9a0fbd4e78004b79a8ef5b4243443541fc68a2ca89ee6542a733066cc3e16f0081b50d2e3510398299699f1377a76 0xa33f1535c3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0xdf193030b02d7c3159ad17496ccb9eb5e91471d2db0b303a30ad634106c2703dc466f84c715b240dc3c0c178a12e36eb121c2111ab6ffb3cd7319 := A283Jac.step 6 0 0x4f7bc18847956f02e5afe027fd637a7ad53c984786dcc4471191a27166e435918c5e57a9c88679ee558b8f654faa0bc707920ae171eecbccd418e 0x2b943f16 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x54d130d5628ca70d1bb16247655fffc1756ad8d70eb244a0e39d33c60f5e9980f5660ae36b59c6599c10895aada804dc641613ba09ee54cae6d41f402d9b9 := A283Jac.step 3 1 2 0x61535c44 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x6d45c1b9e906d4f7933d776d9b4abdaf6d15b77c909f0b0a873df7439aad10229b36733974b39c2a37df55e5fced265c23be7c1bcbe4b78b3daa74f78a0fd463 := A283Jac.step 0 1 0x3142196fd2e2b14c64d40ab157c979e6513291c361f4b7a147918045b49787dffe4fb0097be3dc36ed0c4a550212e831b694497aa1e1a7259745959da5a09297 5277 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x3d773cf89313d7cb42d2932da75a0ab2ad5c373611597635ec12db1607015913624ce051c209d1597d4e46ac5d0d49ee54a065d5e389e9c0f2a7ba49afbc5bf87 := A283Jac.step 0 3 0x85d87b97d0d7cb182161812ea6b791732c213830d0ba029abfc2ebf3f3c02f04abcf9c53bc00128397bfafcc5d2629d9cec8203fb046a95fe82b27195bac3c55 9 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x23ff8095e333f9af4ff5c9f8f5bfdccb1b6c9bafcd63e8e814ecfb8023dfed5747d9ac345e656e4064362bfd68367f6566f9e6b3502e897ba8a718df0564125c6f1bdb85d := A283Jac.step 0 1 0x3478904ffe82c030513df26c59f7bdeb1c9c2ee1faa4ab5de7e16c7dd8982a9b4e94e3ddd62e869f85cdd859eb1075dbb4b367b22243ea0d883a27844a1bfbaca99b180f 0x95edd334 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x2fe5d6776f6f0818e3c469dce1fc6927bf5d62a6caa90fc5ccd7d2235fbbd32c41fa00e45f4bab7c1929f2b773ea998fa036fb835761c731372ae4b9a215d332851e67a67851 := A283Jac.step 11 2 0x175d08dc7c1c9bd7745f70e24ac02751df29ee87a4050db236e55014f4e49a6b4bebc7d5497bdfa0e92ae2345f40c7b92b8dce9c6f259217bba4ca7c750c209a927f6f0f90dd 5450 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xe0fd4bcddb667af7f1faff08756105ed9d8be741d999eb3fae79916afb53232b3715172a5bf9ef14bf3038ccc945e49772cf96a21c42e718acad074fdb2def23b9a3e662508cad383 := A283Jac.step 1 2 0x9b183113d883934783be5425ac989d1970a2bc755930b9a8077da7771ab79097b9af98b7e4706be197eafbabaf7a1818946d7d8455fa688bc135817559da2a81f0b933b6982e5acf 0x4b2810 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x383f52f376d99ebdfc7ebfc21d58417b6762f9d076667acfeb9e645abed4c8cacdc545ca9d047fe04b181bd9be817416b89c135cd18d5e130173a13dfdfd1ea19cb90e3f9a205dca37 := A283Jac.step 1 3 0x11155ddc31ff3989855d738a46e7d0b090cb2090eac1c00d869c4f0ecbf716db168da277e19d8b2d6e5bb437c1ffc169c488fb4aca79ab48ad1a3a38c9308d1b194283b93db5b71c04 4 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x1fa39ea8f2da694ade074bdd3081a4d56a27ac854299a514f48918730b57b0f213bef741fabc2eeb0f8286a47acf007dd593446f2cf53dfd6e9da41fb2416c2cf7071e1025e5c8644d7 := A283Jac.step 0 3 0x558d64b42d47e41dc756d53f23fc1048b92f0b7b1f1c2852277454cbdbd50996b7594660e3fb69eefdf3b5e26b7572545f3f7bade4a92be9013d7730c6d805678b79d03f2a3ef10086 9 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xd370a2bd6f743cc7a3e922ad1db9645f787b429e4f2469881a7270b4533cf730c495a2c39e69cc3c7324fda2cbe4ac75fae8c72a5c5099988fb743ef0cb691137647b1ecf4e29450dbf1d65 := A283Jac.step 0 2 0x1942db1a17b8b0abcb076267ede736426f5651a78eb881278d0262facb4b6512a000a222e24bf13edf9cc098cbf5fb004a5050ae75051c316f0c6f7479dae851e4c6ff0f7e18e83299613aa 0x6aed0 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x1d16a6e37fad45bc9714babd40eed947025b351237734a64b1636e714ed38b21bd8b75fc59731bd27c4983b63de2ffa4873d736f3a57c5b58d5e24d425c46f58f4cc1463402006551bab10b1e77 := A283Jac.step 3 2 0xca0f9f352eaa1bf8249ce2c941b149b34678a23d3b81d3eba955810338c7c6c70f75dae7671c45415f306e6dcd4730ce9c463fce8afd7901d113aa1ee3285bdcaf58ff3151347ec877f95b7d59 9016 h28 (by decide +kernel)
  have h30 : Nat.Prime 0xcb9e90387dbce82821911b2cc687f0f1107e737f842708c0d9b8051927c8cdec2ed039e67225c9dfb3e80bfffac56b98cd836c0b846ce13b2b4e57fd43047272bf3347fcbdee3aeb290530d9607 := A283Jac.step 0 9 0x407a39e88bb127cd00da9c3e3061a1e28ca3d44e61f8ecfcd7f28cac2f91209df3985fe170f9793ebe87379456ff99ef1c6a51315bc3e216689a8fa57dee665adc1ec60d488da9452c2da8c4464 7 h29 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x25a2aeb6 2 649 [(0xcb9e90387dbce82821911b2cc687f0f1107e737f842708c0d9b8051927c8cdec2ed039e67225c9dfb3e80bfffac56b98cd836c0b846ce13b2b4e57fd43047272bf3347fcbdee3aeb290530d9607, 1)] ⟨h30, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness94 : Nat.Prime 0xa474ec5edb24a2ac5b5a3a1aa07a0d90348ee0ca12f4883aaf0ec5fabbbc099d200d185ee950d2366fdc49b5c4c7fefd816119837c310a139d758df42fe7d8930aadcf101337c0528730e488d679facf1e925cf := by
  have h1 : Nat.Prime 0xbf14f := PrimorialPock.pock_of _ 210 2 20 [(3727, 1)] ⟨base3727, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1664743 := PrimorialPock.pock_of _ 30 2 25 [(0xbf14f, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x14470f := PrimorialPock.pock_of _ 330 2 21 [(4027, 1)] ⟨base4027, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xadd950b3433c1b5 := PrimorialPock.pock_of _ 0x6204 2 60 [(0x1664743, 1), (0x14470f, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xe5bafcb63f6925eb46363bba21 := PrimorialPock.pock_of _ 0x15249b85a5a0 2 104 [(0xadd950b3433c1b5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1fe427f439aeb722eb2640b1f37b9769119a91edd := PrimorialPock.pock_of _ 0x2389b95b4f8db5c 2 161 [(0xe5bafcb63f6925eb46363bba21, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xdc0b9c0d3d548e490c2cab1d7cf6c40bff15d4739321ed3952879 := A283Jac.step 14 1 0x5d58ed5cac98058b2f5f0ae3812dcab51b701552345de7002bb61 0x6e65dd519095a h6 (by decide +kernel)
  have h8 : Nat.Prime 0x13a658e5b835da129da3ff06349b6c449744ff4e05855035b3e556813bdd0e1cb := A283Jac.step 0 1 0x8b973cfc5b54c2fbcc8d73f7150bb651dd6395f8335e63dbd8b5acc162b6cdac 0x16dc49e30db1 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4c112d144ec99fcf9e75b12502b845efca592b88bbd3ac6e4c7ac1a38e0b3a480973b5 := A283Jac.step 0 2 0x22ca7e8952eed13fc8fad27e4c7162c16acae9e375fecded18d5812c82e83c565b161 0x3df030 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x7dfc72a9a27df0afde72ed654c8133d527224b6fbec103a8d3a7f49c2563752bd96c2bdb := A283Jac.step 1 1 0x394df0eeda9e60848d23f442c941681c643ad909b5fc5c0a7a01acef470b275e0ad936f1 424 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x762f1ba6f5a47c7de9979d458299e8eb27c8e02f654665137c29fc584fd04fb9915bacf75534c0c9b := A283Jac.step 1 2 0x1bf7ebb81befcefddbd76fd6c6acfddb61e1d166920d30701242a9770569f6d56efe41c51215ebdd0 0xf0257736e h10 (by decide +kernel)
  have h12 : Nat.Prime 0x839a43dac951a7dccc92f0126bf87bc77dc52a9d61b1d1ac1dbc74ec5935fa516faa05caac333588a39fa3e5b := A283Jac.step 1 1 0x3807384e624c89fda8e51c236149947846bde46fcb18cb28baeabde0a32fc29ef25b61b9478c345acf2938cf6 0x11d10f0b6 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x7054b66317a9c2a0583d38fbc833216d4bccbd6d4295c6e012bde6edbb73f7669ec662aff88b2fe61e2d83f2a4eb01f6a6f := A283Jac.step 1 2 0x110b0e06f5878c27b0ba0854b7c5aeecb16e3c20c8be975b398f260d744be4f8556cb3de2d24d5b70b025f8470280affe83 0xda83014acf h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1ba4d8e262d2c6e575b71105f6449539e5a7629de362dbf124b66d973c71a573b95850057c48754de07b0f8d609767401e15b := A283Jac.step 0 1 0x80fbecf10409d9a79aef197554ee2deced55ae3d16c7a4f199f1c3106d870504a2c5f849d39ceebd2236a9fa1680ab8aeb34 63 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x979a0fec757ba18fe1969a7611374046182345ddb7039263733ede22f8a26dff9410e0ee525b095ece457c116bda0f1d1b3ad128d3a4cac3 := A283Jac.step 2 0 0xd7c950fa91a0041c1c87c34dc86931bbc86c5ad28c8de4469ba8026745d463ef30aa120c29cee419b3db8abc4ffd705b16228519e30990f 0x57bed47275cf h14 (by decide +kernel)
  have h16 : Nat.Prime 0x61d2218c542240d465d07c3474c5c591fa6d2a81baa9e701f989adb7536190e3eaaf4272a132a8e82a19078a33dad649769e0d6f3bcf497ba261 := A283Jac.step 11 0 0x1bc5e5bb2ec6e56f4f5047dedccdc2cdd349b4bf4c2f5cb1578db9cfce953daff7e20de1fc552c81ca5c07aad999014feae17e8352e1e3f58d99 0xa52f h15 (by decide +kernel)
  have h17 : Nat.Prime 0x35bc0dadb5b750dcac6da63a50a523a7503037798329948575b3410cd42ba3e6eb43f2b30b2e337f23f7f9429ea189ce7231be3b1da53d5b68bfa25 := A283Jac.step 5 3 0x1391ca8ae63ea44486f728b91ae0ba084458ddf85b7e88b37c1ef0ea14323fe76a876f3d8cf3c9a8fd070aaa55cabe7c5166c596989f2959cb800c2 2250 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x265e35dd2ad4a580f1bc332c5623d3ce85857222dbd896c658f9359c743b4b6cf719fafe6b1967a08a22df5cae823b30955f62524982656c5e04914f41a7df := A283Jac.step 0 1 0x2414c76a23142b0954ebb54ff303ce3dc10c17464f756ab7e219bf47ea0cc30f81fa6faac195dadf7cd177b6eedc205eaffb50ac5f3d8d7bc232db9970b5e 0xb6ca8dc h17 (by decide +kernel)
  have h19 : Nat.Prime 0x491d54eeed7e19053b30613c0a2113899dadd8951d9dd5276a50574e3c22192fe650dd935bc35d1733c5a50319ba5cff8a8e6208d15eee0412411d3e4187e1f2c26153b := A283Jac.step 0 2 0xc9ad4e35ca86e05d9672d6982e01b02c98b58ad782ddeb055a18653c0a8b7599e5e4f2b867e6b36fc47051b43804a1648db94320067eadba69b4ebc1d31396c43ee024 0x1e7d640cc4 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x19c297969628b76cb9d491a219499b54324fea18b98945c37d1302628e6bbb83c25368f14a44a4fb109ffa81c163f9608855c5632a46a1c46811f3bdb08f39cac01d61a1b19 := A283Jac.step 5 0 0xcb67a5463517df6b235fc6b67ae366b682306ea2af69a0ef34b222ed7680ff1b3b98551b5cf4e5a713c6c83f67cb8102919d9f3b7ed145862530494c7018d779986010b585 0x5a32 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x63d9ce27711bc3c992b9307e81f318332eb3537335a6d3d0a92eb797ffd29ed36f152207511aa4e7814b357085fddfff292244a1020cea9b5dfd8fa39195f25ad83eac6903a72d19 := A283Jac.step 13 0 0x5dfda6b5b0b25e05242b30501a291a4157943933540a3a9401f6253ac92e329aa5eaa4583b2d6328474cd73eb4035bfc0a1542cda24017a60151ae152c2cfa8bea14df8cbe0b52 0x3e04d2 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x49b76825f5eb7d07e4127d9c9368b182b100b85cfb2c16191392d613bc795f9005de483857cd3d0e11c14e4bd139e66c4c43ddd6535278b9249720d8b6fff9989516d8ba1924f2048bff87bd := A283Jac.step 1 4 0x199ab75653b31c253e0c32d10acbca83a34258b17b4bab6f3d97f8a56bd11fbb39e0079262beb666e92cc3861536d4abe99396bd5701b8c82c9c7ab2ebc8e6571f748937bdabd36b6124fbee 0xbcfefcec h21 (by decide +kernel)
  have h23 : Nat.Prime 0x3afbe6c23b5b702ce6f0ccc2aa05831badefc0ce370886466c898924614c15a35452bef28d7b3f5b08716f66df80cb78a1dfa6f958a0bb07c79057c7fb3e1af5216e3e662c3c416d4ad0da8e738ca13 := A283Jac.step 1 2 0x1575f1a74d4eb23b6b308bcfcec0f1f2ea1c59738c95b146d0633d2be9f90353285e58559e0cc28d595c656cba938c4e931fa58c594b992078f53672e66453a151e3f1ad8c7c25934b6d9a2a24fc51d 0xccd670b h22 (by decide +kernel)
  have h24 : Nat.Prime 0x760dc36dd0e799d50199550c9044f364bc1db3efe6d7e9e9572b5b3da1f3a4ea7704d2f3d2a4cba9186301c9c6026a5bb9607b6e2dfcbbb381c221e2881ee69b1df1a7c830a23f586d18f0cf0d73bec42aff := A283Jac.step 0 1 0x89eff3d69cd222acee7234fe3b6c4e26282a0032fed1762c0246085b5d99d6e8a8b742ecec856c2b966a034dc98d50fde88772ea215589eb3b4b9323b3369749a4cc4222de8e144d72c4ad9fc30d2697890 0x2005f5 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x4267bdedc5824687d0e63fd71126c8e8a9d0b536f1d9739341086352ab190cc3e2f2b6a9267cb28f1dd2e46cedbdc70ff3a2c40b191caf461a6e751443cc40d66d4bd5a0bca7dfd3cbfd215384a25046b5ef3 := A283Jac.step 1 0 0x782c8eb6f37e56d1ff9a7bae41959f93ad9b92d3bc1a551045877b1a4da5623ec5cb07149277aa6da7c0bc6a39eb371b20858198c669ba6b0e2e54906490f429017d3eed20ade19ce33ed8b0a203acc9f6ad 9 h24 (by decide +kernel)
  exact PrimorialPock.pock_of _ 634 2 668 [(0x4267bdedc5824687d0e63fd71126c8e8a9d0b536f1d9739341086352ab190cc3e2f2b6a9267cb28f1dd2e46cedbdc70ff3a2c40b191caf461a6e751443cc40d66d4bd5a0bca7dfd3cbfd215384a25046b5ef3, 1)] ⟨h25, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness95 : Nat.Prime 0x692ce508eac4d2ceff68a4c0fffe5b2c45b515f968b9e818202d0ba570cd0190b629a8b8f02afb57e4c45023b2ba2a303a543572027db1714962334740a116e14c15b2007e4b70eb0f90332294d0accab2a9c5b := by
  have h1 : Nat.Prime 0x4a896f9 := PrimorialPock.pock_of _ 1560 2 27 [(0xc3b5, 1)] ⟨base50101, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x9c3187dc0d5 := PrimorialPock.pock_of _ 0x21874 2 44 [(0x4a896f9, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x29a3e5 := PrimorialPock.pock_of _ 228 2 22 [(0x2ec1, 1)] ⟨base11969, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x197579be00f7e87211969d0ff7e05 := PrimorialPock.pock_of _ 0x100887e17b0e4 2 113 [(0x9c3187dc0d5, 1), (0x29a3e5, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2b98bb09096b9723e39e261a5307c0f2dc7b44556924490d := A283Jac.step 0 2 0x2314b944b2be2b6d2f28a859c8d71e70da999d7dedaa58 0x1b661e995d91b22b480f h4 (by decide +kernel)
  have h6 : Nat.Prime 0x14568ef8d63a061109166e0c757b9c7c0d643f67bb4a98158165 := A283Jac.step 0 1 0x39b1f688812b2381d14c92ada5d0a78af08e8503aa22d556080 0x776d h5 (by decide +kernel)
  have h7 : Nat.Prime 0xf544dbae5d7b3da8f0d7bea3bfc3ddc76670e1f48c2b2a8fe277f41 := A283Jac.step 5 2 0x18a52896c050ce343c99dc97d87f43af59920be603914529f0d7a6e 0xc0f4 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x89f6bb92149552af07795b3c1bdcf116e902c3dd574651cb4e3e5b1d := A283Jac.step 2 1 0x2b402d15dc51ff8bfb8035123859ae11bf0d4a6b995255cb16156279 9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x17f4b120eec32d7589b9e1caaa417ee9d79afa6fe270fb0292eafbaa93b5e85 := A283Jac.step 0 5 0x6bfb93f204442a12b990aa7f70ffb08d950958b5b9f727a6fd16983463d666 0x2c7392b h8 (by decide +kernel)
  have h10 : Nat.Prime 0x65cff0cbf6bd81338955ff9d53965b60b434fac1a5396203d9694696047030f9 := A283Jac.step 2 3 0xc4a36e59d8f5163af07557de14d3b1ea21eefa1fdd1fcfb1d0841a4e2e9b25e 68 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x9f14e83eb18819e086965f65d29aeec77d4ef489b7e1ddf960251cab0f465b6db := A283Jac.step 1 1 0x23fffbb0bc56b1ec25716d9c4c2f31be0d63958506db4a9e9e1111560f9c3398b 25 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x28d98dd61663ed78c2ac271ca2114d51ff197e8eac812e7d12a1c2322b72c8967a07cb83f := A283Jac.step 1 0 0x454e6b607b1c6a5251e526a047ca65ea5c13bb919e4936c5f54225f5709fa394bf6cce6e 0x41bcad04 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x68ad7b749960108572d924395f4c56221db1685a8c2345d1a8690b31050e6eb0273a94f383 := A283Jac.step 1 0 0x2b1138298fb2799e70c0637b939c515f7e424b10d09ee056a767ef24f0552e473f0fa596a 41 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x6d5abba89efa4b42692ab7c7af7e4f3b43e5056fc6bee8f0c0d347fabab227473188dc8397b3939 := A283Jac.step 5 4 0x17647e5b3bab862794f6c904c4ca2b16ea1b0af0cc71f7f3bdacb4de9a82207aa2b6378707426e0 0x10b700 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x4deb1ba905e9432b2b7b68289aa9b83a7ebabfd57a2c28b953f320ca42bb25363347ae2fa2f87f5d4e914f := A283Jac.step 0 1 0x18c8f62036a0db146d993c22307f75e23131aa1291a1bafae682ab94798cca0540f5cefab8ce8880a79d87 0xb6686a4 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xe03ed383acd1f4d4bd177c8e09b8368645aec7b2d41b76af8dc8b0b13cdfaca8e3feb79add3ecb862da0315a9401 := A283Jac.step 0 1 0x7c29b187f5dab9880e6dc3b366e5e899e656b6148cce252349daa411380edf9b68c51e11bd97e18f6c151216ba 0x2e0c17c h15 (by decide +kernel)
  have h17 : Nat.Prime 0x84204cbbc93cf5b501603fa8da737ea4227616686ffd2cfd269088570e37a4603e084403934f4a326a7d025d1432f5ab5e89 := A283Jac.step 2 1 0x36e7577ba1e20f9e4d0db2c54f5693e374776491992b630dec01e171a57871cbcd74861c2c70783b47484f87a82aae22662 0x96d60974 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x6e730024fa38f5654f267537269c8bdd34ceb6bb4d9da39b9e3d73cc2e312fa830bac905a3618524d3e72091234f6a8e3dbe505 := A283Jac.step 1 0 0x8bfcbe33eceaf1e7c58b42e18bc5325fba858630ba0f1c49b315ec170e5eb00f4b5f4cc8c8469ed6e357d99014f49c2c6902bb 3424 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x15ae12c7421dae2b22c94c8213543a742b9d935e43fc315d4bcf994aa168aa50780a2f0dd1f14d653331f7d18e6450c98b2ac7ce1b := A283Jac.step 2 0 0xb602acef77dae64de9b4f35cff7f8a8ad1aef3dbe9bcc4efa4e8d64ea5d28af0b5e7ebf5839dea2b1e6442da4f146d5609ba7dea 804 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x410a3855c6590a81685be58639fcaf5c82d8ba1acbf49417e36ecfb4a8fb835c48b586aa648ce10c79c050f1b05b625c57fbc958dd := A283Jac.step 0 3 0x1c13a787b80fe9c86f880e2cfefbf4fe1728716669abe89843194b64ee4e1f2d3aa0549c3134b2ed05c3be760425ab55b0a65a021 3 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x15575a7c25153772763e27500b06e98a5aef1d10caec4097d6a05bd1b735f16a7fb56a64cf7c94891447b4fc90a1a44949d37e5ea897 := A283Jac.step 0 1 0xa641ba9101b1cbb1438b89e54fcd772e78c337f67ba2b5adc493f7fc8935a2f6fed2e1a1529b5a32902957c04a6d1e5f01a65436de 84 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xb32bcab4185edc3c0152dc5767f9220a422f5f7385fb7b5f61a2a6e3a4630d7a4ea707b9d18bf966e874c933a4a75f5dcf2efd1c0000a5e87a7 := A283Jac.step 1 3 0x10ff887760b58e909ec4e703b3395cc07e278900394907ac127f8cbbd953f383a458e978161c3af4250535e5cb4854617429a9dc0519501e46 0x86541fb4 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x4256ee9b3b06fd70aaa8774bcfe3f719c6ddecca34c36b3fc2953a6548d204132c6634786b0d87c538c788f68387602a52af361a348373c2038253c1 := A283Jac.step 3 1 0x1a0756e40dc1f466930da06df75c2cac3466fd63d8d4f2a6312e3d9f4767543550fe9b19c42df6ab23d0015c5c8be242b0779333a521aa96a4a876d5 0x5ec94 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x98b4fe5aecb9b8dc3d226f2d8fc0bb80c2acc0cd3c4136ac22afc48dfe0649644d03569cdf8b432ffaad8a2c8624f56cdfcacb0814a894f1e98d0626d7edf := A283Jac.step 1 3 0x31e3195a4762f6d8197ab19f1400ba30582d78fe23560c66f9a03584b1fd0bfea3de5278c5494f3d1a6103ff2e2a2fb6b57921bf369276e77f6428377b6b5 0x24d494 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x952687be2b3e33ce428930d0136b97b6d68c1231f89be71bdb8335f96a31b088e15fe12878c1bfcba1d405b9d3212af6b0c7108fa9ac1f3a7a32dabfbd0f21e3af := A283Jac.step 1 4 0x8f33b1d6dc053a436127ceae1a133802ff92ee32096ba7eea6ae386233b81bb978c036569d770626a1de2f3b780844dab63efea31197eeccdc1fd41e42bdd874 0xfa09b h24 (by decide +kernel)
  have h26 : Nat.Prime 0x321af199e286e5674a5a1665e68624f76c130e1cc9845fa35bbe1421c9acb14dfb0f808797784b2744ae516acff3482658d19d36712af77d2b408d6d645b216d5c55 := A283Jac.step 8 2 0x15aaaded9361c529f5a3e09bd7de5f45b0aee3b4c57d41d6abccd9e8496d8540009ed263f95439d7c163700abb98ac6f5711a159b48504317aea8355340635f64669 86 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x27537276053a9aee892c54af259fc3357954616ff3636d1c2ab811699d2f24e94bf75923737972fdf05268d422d5e414e6a4905cd28dfbf4d6dc73d32d99a9bb48f9ee1b5d1f := A283Jac.step 1 1 0x1172b176e341e11a0a20d719cdd3edb5cb43a3f89ada44f47f1e31399344b97df00c801efe903acbb69949fd4f3557429c8e73dd240eaf2264ae36596424978a1c3bd3114ff3 0xc8ed0e22 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x1cb294f6bfb0d42f3179a98c0fa4a5a37599e35a81cbfe0f1dec7234e203f71f7ebf6fb9c745245befa7c39c10472b1c15064d008050a84ca1b8ffcc07fc804346ad8e742929235 := A283Jac.step 0 2 0x585ab1e2082d65e20394f02c750ff77a37e9d7739ed58157ec7dee3bfd52c98b00c9917b86c454a34e9ca0f3ddd223a7abf9f3cac325b9c3602bbb857306d68d29088db682bfc3 2989 h27 (by decide +kernel)
  have h29 : Nat.Prime 0xd1bd64535597d89884d85f3906784586a1147140760266acc84adffcc4ab991dcbabed5af15930c60b0967d0e44d4e60f3f7a39a3180e91f65727a2baf54364fff8c28854777ad135f8a431 := A283Jac.step 3 1 2 0x74f01de3a h28 (by decide +kernel)
  have h30 : Nat.Prime 0x4006e6dca4f066631613696133c841491e6d4677c742f8be92185fd00a393a4c0b8aaa4d7498c43c35b5de46ccef0d4daa4b017f112c79d2072201ccdb1b561f4fc6ea0dac076d59c4efe54405c3c1d := A283Jac.step 6 1 0x5489f308da628559a5b6add7d1fbb21467b09d3c8e1e4cc2a754aeea672a3a9a8e20f3db4083c631f6f1623ebd85c96f6f3c903912d20129c88d18dccacf2782c06a744f1667ebac470a649c787c0b 0x4e2613c0 h29 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1a4863aa2 2 667 [(0x4006e6dca4f066631613696133c841491e6d4677c742f8be92185fd00a393a4c0b8aaa4d7498c43c35b5de46ccef0d4daa4b017f112c79d2072201ccdb1b561f4fc6ea0dac076d59c4efe54405c3c1d, 1)] ⟨h30, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness96 : Nat.Prime 0xceee17d34ff817ff51639f7af8efcc411f88eb5bf9a7face7aaf50116348323ec943011ff67954d711bc2f4393af281b091576a5e275c0ef75d9a9438d999722d12332aca643ddafc931cf904619626d6f492312b := by
  have h1 : Nat.Prime 0x2a39df := PrimorialPock.pock_of _ 366 2 22 [(7561, 1)] ⟨base7561, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1b2c200f2e633 := PrimorialPock.pock_of _ 0x50f1e 2 49 [(0x2a39df, 1), (521, 1)] ⟨h1, base521, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x10688b := PrimorialPock.pock_of _ 198 2 21 [(5431, 1)] ⟨base5431, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x43073b30606d := PrimorialPock.pock_of _ 3260 2 47 [(0x10688b, 1), (0x521f, 1)] ⟨h3, base21023, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x3b6f8f3a3543fc6eb591894b08deb1e2d199 := PrimorialPock.pock_of _ 0x85aaa0a6ab28 2 142 [(0x1b2c200f2e633, 1), (0x43073b30606d, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x80025e6058c64a10e134379763452a2366b9c6a2afe1 := A283Jac.step 6 0 0x27c8c9698df57829aa76de34011f3dbebcb5667604fa 0x2275b8bc0 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x10004bcc0b18c9421c2686d330a1b50e5bb15be135c7d := A283Jac.step 3 1 2 2 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x126bab35febc796617cbbb8861d38cfddaca741213055969e9b1 := A283Jac.step 5 2 0x453a1f003bbad93a2ba6ee53e2aad08e53adbc6df0349f5829e 0x126b53f4 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x13e3a2bf6fc8ae2fdc8768bef467ae46370e749cbbd6335e9301eead := A283Jac.step 1 2 0xb30acf91b42670f2e3e058e7f2791c26f98fd6b62891a003b3bc2b 0x11469 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xc9dd81fda607b8d0aaeca1811fcc12758ba4d993001290beb76ab2d9402f := A283Jac.step 0 1 0x1e0d6636ce99103e73e65543d23ae5694b8ce0eb72e60ac80791d811b8e7 0xa2645 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x4194a1a30c5ebda13ad31ab6e693c33df98791491dcd0c61e7cf03b6d6fc4084145a81718c7 := A283Jac.step 1 0 0xc13a6e142d05484a48b8cc233b8ee1582bca396edb20061e807c97bc1fb46a21127e1f795 0x532ae1ece4df223 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x33bf478aa7c2c1a1386a931451f0980ee6e4f8979b197413d4fad7824ee12818911ddeecb5a5f := A283Jac.step 1 0 0x172137704a1ddbe15524057bf4ec7d519db866605ebd4a5a8ddc97881fda29b4aef8375c178f7 202 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1e1f7e504b7ede792fb5445ec7a0aa83a07e9ab5ab6b4b9c888fc6cb8aa2114a93e27ee6f487708a4482e0ac2ece5 := A283Jac.step 7 1 0xc3ea8a92ba9f7adadb82adc0424127d6d9740189293c10fee70bd7686e03c096e561b05973bd864aa09864514128 0x9505c0a1f35c7344 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x4625360430021e04be98bc85cd3fb52a7746aa88ce2c3f93eaee27fba97999f6ca2ddd0c31b04fea72de026d710e633a41 := A283Jac.step 7 0 0xed194924c9eab61d5547ce04d0b960f495b44659e9d9e9787a05f157110ad7f387519734c4ca1091695a8b6010f4e948 0x254211 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xa24b42e0316f0dbede7e7a12c434f04ad2e7b589a3de72e554d6b15e7bf3f311568a2b7076cd7b8ce421e96846c37e11cb3702c3 := A283Jac.step 0 1 0x2ad0bea5addce4ce1c753ce13ddf28b7191b7992f5044bd217c5128eb1992b633e936d93deec01eb85202fcbb391e327265308a1 0x2504d69 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2628957da924bc292f5701626d11ecf88d7692a5d5c94f5f109fd56a7505d3969edfaa469654c4598ef1fdcfe0d3792f71ce0793e621787 := A283Jac.step 0 1 0xb10505553ddfda1d241da8aaf9c56cf1fb5e24356ed1ff0f5b36fa14bd7c0b49b2bfe04105e78ccec8860cc3cdc2fdd5e876224e39edbc 0x3c30cfc h15 (by decide +kernel)
  have h17 : Nat.Prime 0x20ebb2cbe5c8c78a6ace64021ccee4d3f0d867c50c5c6f7f058105804a61a62639f215561f26a3236798210d34dcf31c4875b0878010cb47817ab06ed := A283Jac.step 1 4 0x1c67ba1482e7f96e337e86a7b680e939ae63b62b193de96f70474b61c7803fce36010a5a71ae181d613aac16061ae35afd05ddcba65da6084dda6f99 0xdcdc31fcbb h16 (by decide +kernel)
  have h18 : Nat.Prime 0xff22a9ac34d40a70bbbf87105f436d6a8a8d24371fcc60186aa7eaa24074cf4568a0303645f8bea9bfd04133c088ddd0c2b546e57fcf2f97bec1a61dc91 := A283Jac.step 1 1 0x5822482677d0a88e7ad6d1b0a3b50d1ad6b829f095d4558300efe76353978464181730955566680154c5195c7e1b59788a3cc8185bbb23e92da20f64b54 1984 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x32f082fc3ca91a6ab112f4ddb3bc5d279a302f122ed3f3db137c491a0d9067637b7152e8a0ae8a39100f7cccba09e8d353a837b5be6bfe1e3517750ccef347721 := A283Jac.step 2 4 0x2d2689c26daa771758db01849f2426a9e120f93a9899aae916b35f21dd783d9a0823df5201c00781cec8ddc8cde4784c8bad99966defcfe4f60d2c93f8c99100 0x331cb4 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x48f8f6b049700403a3796fa00ea747198a5618fd88f5db510d25f6408fbaed4d4adb84756f8e1f7bb42fc7a28e58813db76a8e4b55e3ad6a8497e75b643fd5d31e85a31 := A283Jac.step 1 0 0x2852de12c152f4c634dd6e88cc03810d032afe9b4ee613bf70f32dac4960175303d4b0ad2059a0bd8d05ccba1ac43cbb0d672f7cead4d8b94af391820d5e50f609aa6a 0x16eba7c h19 (by decide +kernel)
  have h21 : Nat.Prime 0x205de8b6c1beaca0fb6bb1e87ac837ebaf09e387024d70f6926fcac59405d079f2d4a8edfd83abac73003fd364303bf8c1726d6f152f1a7bf0fa865e2ea8eb035c68bc322533a9d := A283Jac.step 1 2 0xa51b6718189ca5ec8b906127b4692c4952cf536ba4bfada125f78517dab4024f1534f2ddf298049ffeab38f2cfbe25cec00f3410af988d5f38bce262bc148e6e303fa4d8ddfe76 0x718c6114 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x25714e317180282468ec07f35e767be421e5fc613424f7d0ac4f5fb841b8b74075527b7d11fd22a8467960785d5adb4e7b001a41e0c7b591873e8bf0a68de3300d23a3a2c03004b41ed5f5 := A283Jac.step 0 1 0xbecc5c9e1d8794452b1eb37545b7faec25b1b17ad99ee34118f3d86762566ab39244a03e7df4c10c3ff959cd5caf72aa7eb5e6196f13f82a424ebf7cf465d642412466b9cbef7e8a9ce15 0x128255b5 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x123d4a9aa9b9b165f30094d43d58b47442838f05e7913f5c1d94fb19333b539bf93ab3cdce1d9b8946a490ba0f3759c4ac483ae234741d22963dde88032042d36f011ed937daa26b8a0c45194ed := A283Jac.step 1 0 0x1bc0a8033a1225a16ba575ca3cc2ba2e88cb922de773b5b501e06ba599f69131edd7f843396c56a08a15c56c0e4cef58c8ae4e7ee99d7b4937b2de74fbb6a955d28632bb3f02fa3378243cf837 0x7cb49 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3f47ee83f9b8b2e5aed9b2652343683e6c30c076a569eb11c4ce5d1022a48232510af8e3d0e5c37a3add1460f6ff2b30850d67fb60a957b5860356343ba9ca2490895e5b67f0f971a8374b223838ff7b1b308d := A283Jac.step 5 1 0x2fc17cd45f5d5e971443a2f9e5a376217d004c5215c3fde8283041d249bea70956337d86e4196a117a7be7e0a06b53c7589dc8b79b24090c8be2c03f5aace537cea77858f18270f9322d178daffc781bc994f 0x3782eb284dca h23 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x3452 2 676 [(0x3f47ee83f9b8b2e5aed9b2652343683e6c30c076a569eb11c4ce5d1022a48232510af8e3d0e5c37a3add1460f6ff2b30850d67fb60a957b5860356343ba9ca2490895e5b67f0f971a8374b223838ff7b1b308d, 1)] ⟨h24, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness97 : Nat.Prime 0x194eaaaaed3de2305614ed89e7fd50f2a149bdcad54d1f4c048255dbb3e090a75e2a373524652395222a670b7ee749e225959d74d2757aa3ad4f9024a263b625383bfc0740e8f6e5d4ed8a1c99572d1592edba3f20cd := by
  have h1 : Nat.Prime 0x20397c4919 := PrimorialPock.pock_of _ 0x2f08 2 38 [(0x87a9, 1), (331, 1)] ⟨base34729, base331, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x56b62f6b42017d := PrimorialPock.pock_of _ 0x2b0dc 2 55 [(0x20397c4919, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5fa82db := PrimorialPock.pock_of _ 18 2 27 [(9397, 1), (593, 1)] ⟨base9397, base593, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x58ee5a79b := PrimorialPock.pock_of _ 238 2 35 [(0x5fa82db, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xf2c8651ba94d7 := PrimorialPock.pock_of _ 0x2bae2 2 52 [(0x58ee5a79b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xac39f893ccca5a48d78340f9a359ead46713 := PrimorialPock.pock_of _ 0x21825c9696 2 144 [(0x56b62f6b42017d, 1), (0xf2c8651ba94d7, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x114340010361d1d71b52101194cb63662b0f78302bf := A283Jac.step 0 1 0x5769d2a35059d6af44fcd22d69bc5ac00bdaf9e346 0x19a8d71 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x4d662a6ceb9a05cad9cfc581e3a307baac7d4d9ee335b4f05647 := A283Jac.step 5 0 0x157725176c313308fdb73d2684695a9b2c78d6055f8e7bbd3d47 0x47bcd73bf9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3ac11a3c3e0e23ce050d180c064a35ed388b0b41c5c26f14d12b18b55 := A283Jac.step 1 0 0x994f9b720f9ba10c373200eb20e0e2f8e237faff4e6f783ade9ae8f6 0xc254f h8 (by decide +kernel)
  have h10 : Nat.Prime 0x294fc6725ba1f12cdb8d34e8746c2db5a5b8954dbe0cbccadb5d7f6b215 := A283Jac.step 1 4 0x145b59b79ed3f12c38e20eeba496c1c3b5ac2b3ae506ec5471adac9b961 180 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xb469a08e0e5f44eb20d18ea2d3db437c0be6e19fff3d650373edee47f7fc4c00b09 := A283Jac.step 1 2 0x5a2298cdcc0ee6b3438357d185828d769778b9b5cc10db6b1b1a78c9cb5b02f5260 0x45dfb40d0 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xe8cc998c7031db2d57c7bed5fb00d885cf5770b42ae03f77da57acdf5ed0412194bcfaa2b3 := A283Jac.step 1 1 0x70654d7ed9c66445e292b381d2ed3145405fdffda8c6a73b5c18334379374515dfa2cb660b 0x14a55c32 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x5251c913bef44126aa982ba51e3fae9060ef456f0d811689cb3a921027bb43421c2d19ba7c371b := A283Jac.step 2 0 0x1b31d6fba71e33e4b896867e6688cffae576df8b59573793d7274f5ee9cefda2c3ae72febbc2ee 0x5a86 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x3cc6617393fa54198bf25838e75503e09790a643f1a3653243a593bc8afa35a8b808f7c3e76ccd37 := A283Jac.step 0 1 0xdf755ca48632b0c80351ae17002f031382378b7a3940b4606954884546df20fedbd382536584a80 189 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x5392baad3c4d5db86743af39bee1af1c315825401602f4253ca34cd920424f5eeedef8ee3dfac9047e7c2f5 := A283Jac.step 0 2 0x1b969c6e7a9864232a61392f15580084c4dd3c640b5f3ff1f4e93453023f704c2f2ba89aff8adfc5b096d43 0x160083d0 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xf72ba7ec53a58c1b5e2074df57e2f5e5f08c02834e5992f3ab1609e2cca6134fce9fa491e226e35dd5dc8a27747 := A283Jac.step 1 0 0x89419fae7d0caae17cc758c27bde5e119c6468abf09b2b2864e47d0f15d5522c4d1835c9bed1452a2768e31a0c 0x2f521 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xe7b8ed6d8e6b3359a83e6d916264c6879183425b1973f95413059a997d23ab4f7658c22e10eb7cf357b1e78cff217 := A283Jac.step 3 0 0x14158029f0fd0c6bdc5d95724d4aacf7af653b71d5be7a8c8dd39f32fa83f9fa78c35ccc5f1b5dc05e97d5d84a5a6 240 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x10597c408adc704f836ee79b12013c41f0b452de8d7bbec7fff5e7382408081e0284838a17a67d001e5b6a64c5547a65 := A283Jac.step 0 1 0x2a592948a3640411e34a4e26ff2641259fa989a54f87562b4389448f7968e760dda5788b8746314e5e5b4a3848f9c51 289 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x10eb396ac32adeb4e2f61350882cbe416892cc722867119bcb754b8f6f915a88bd60267b82109ffae73a720b36b7e2205b5b4d83 := A283Jac.step 0 4 0x79429c77410e0c78deed1a3281bf548a4f94873aa4e97a82663f36b8e9fa337beff600988184b8e07d44c15cc2e74a9a428f696 0x108e9f7f7 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xcb06b1012602707aa388e7c66218eb10e6e19559e4d4d34d89808b7f4754c50e522f71f7874c2a4ad3a5f6dfce45f4933772fd31 := A283Jac.step 1 0 0x30b721c440757de963abb1a527aecd14fbc67bbc93be293f6aa3f1ed695fbd820a4a1aa4446c76d075b644349743d51361ffcd42 12 h19 (by decide +kernel)
  have h21 : Nat.Prime 0xc6efecb53372940eef7b17be4488cd4f9170f37079a6bef348d007d0116fcdd5ee88ba591f1240c0fb79ba8bead8214896eab606594185 := A283Jac.step 1 0 0x181265f4d22fd344b37db8e36e5c5321ac013827bc96df970b9a35d276829b242a5cedc8e4def90bcb49ca4bcc7f4c98442037ee153da9 0xfad81c h20 (by decide +kernel)
  have h22 : Nat.Prime 0x7302b4d8c1be3d98a27329b9ff9f16b200154cbd06546664a618448428a899700bb7212e2d8f0e67432a504c8a450d8218527078346989a5 := A283Jac.step 1 2 0x390e47c08156692889553b8613deff430ac4117a83ee4d50f7cbb1777fd2d7c647ff112a1b8a6299744033474e5ad8cef64ad15e3fb86f76 148 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x10fcd656441de9791b7ea299c911af8a2aa32565ab7f575fbdc8759ec55f6f8c53fa71f6d2228c22b7921c95a99ae32cb81ef87a5372262d4f49 := A283Jac.step 21 0 0x240d566c6bb36965a8ba7bed65494a8f0e8aa3986b4fb2cff87c86770f1c63a9cde35fae33b2b0046bde55c140b61a91840d241527a68a20c13 9680 h22 (by decide +kernel)
  have h24 : Nat.Prime 0xd67812011bf9a398fb1ec4d58a7f48305a4bb8239527af18bc02ccf47b7544ce622788d4c2532359cb294265a94dcde26dcaa27de33c76fc14e5d := A283Jac.step 2 3 0x31ba636c28069b5884417766aaee295d2492ffe38b21354658fac51006ca10dd72e479e37364df42bc5d471a6e652a5be508a3d6eb3db2e45ec80 202 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xc8fb08e0e680c704667b019249d1ad5458b949f79235b4a468884f22b9821449e3bd7a8c0695a0bccc9725aaf6d758efcf4b2c5f220488cb598e826dfa2df := A283Jac.step 1 1 0x4c4d7ad804d2fc61d194db9e344c651087ea191cfc16c089ba2b16177f6efc7fe6097520f408eb5e77c1771d53fe23da9aa56afdd574f0bf4e18be8d471b6 0xefe64ca0 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x2f954f0e1f12a51e4eb347533e72206564317e3f1921af109cafa59c5ca38805979a1e12a256fcf8064c59015095302802946075b68b08122e0c1c944fc6015cb := A283Jac.step 1 0 0xdde897517a5612cae76b569ca894756c328694b9572224529983ed25a140bdeeccc9d34803f460a0e17f6046095d9f58e3fc97307d60788b6b694b8f8f9d8a57 0x3c9c h25 (by decide +kernel)
  have h27 : Nat.Prime 0x3a5d22f7521cde872c87e57c1a97fbbc5ce4b4d964d350ba602f7121c9a094d6df95e674028e042b82fb3d23f5d2f592d386e8f33195b1b3e2424c58e807095d029 := A283Jac.step 13 1 0xbcee3e67325c9e143507f3b13311f8720b9074556f8009684c3415b687ae8b5d666c30342a3cb72cfceaa93794fb438b604f219dadf067f1e853e0b4251c4ec9e9 314 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x290f0f2172f459298ef02444f197082630765369c63e374afcd4cd3b9712c14f9fe045e4d0d0b952a5ed64ce2bb7109ad7bcc1e8ea2b076787a7bf144c1f64af1635adc62126b := A283Jac.step 0 5 0x5eba1bb297f71e8e2ce86a96cf7ceecdcde2ad5717fabe2eaf4923289afec74654a9c0c13cedadb25023120ff6a5461ee415e225f1e94f4931387c2a98e143579399b3350699 0xb4187139bc h27 (by decide +kernel)
  have h29 : Nat.Prime 0xe353191e191a0544a2f64dd1f24a722aae6353376cfa50f08e9d65f615ddc5ff4e9b5744445ef30853080ba5b62baa3b6180e9638ff1d1c38940e4af06dd17463cd83c7d7f9b0c5b5f0d93053 := A283Jac.step 2 1 0x24d8e6ac32ffef2f51a17fdd596fad7eaa812920ad6d57ec1c8639fa5674f0431fbdb29408a51f8cf1813357aa3300f283db8e02905d684f16ac815f4356b02c6b0b310a3a4ba159d09025d28 0x5895bed03f185 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x4709f7d967d821a572ecf8519bb743ad567f0a01520e394b2c912fdce6d54ddfc8908b45555dace461b3cbc5a6c80690467a44ca447ead1a2a5376b1b0a7f116f59d5059e96c7ab7ed4dbc78a3 := A283Jac.step 1 1 0x12fcbdcbc36a1b953d9b28938825f81d371c6fce426f75acddd49344afd878a7da997af6284241b8e20cb33000007ca45be3d0526be614fc4a36efcfd46920caec6530c0e4b56874e9ae4241c2 5 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x11e18e3c12338fa2008dc3f7af071ea6912c6c0e3d400916d2739bd77f1d15f0d52474bf11e8b29ef3ddca84cc195ca2f4cef4cf82c09a273057a14b2c7dc8dcf05c78b2a974ea7fd962959fc3fb29fe11 := A283Jac.step 5 0 0x691ad943633de01f4b7129c6da3761aaf56e8efecb070242e162b55a7b8808cc66c8299736804b1c12604d5579a854e8e83e73b3dc5c935c9422aed2d726eabb5cbf71ec1f62d76501303fa7c1a366a70 0x406ff144 h30 (by decide +kernel)
  have h32 : Nat.Prime 0xe75620292b7b123fe72a1754686c1c8af62eb5f8386c759742b7b033fc884bdbc587a667f7b286e86b6edfb73e0eaab60595a734a3d563e7634191456f3efa6d0204536d84ed7ea9c58cc69e1bbec7241eb := A283Jac.step 2 0 0x5fe3dca4594e748d98598a91e24edf83fb8b5cdeef076bbfa51213e4ad146775d4572661682685e4c1e721d669f3eecdbdfae5a10425aa5b8419b1185ab8ed498ab2a28368b16028f7232ebee1462a35769 207 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x111216f789b960e4bf2ad720b6849a4b31128a658509e0dd5d6855fc960e7eb9039f76838403287c7e8ee10c0fca02b1230b91031a11ab8730c37febf059bd6c537ca4687a9d7a8c5b7016fa5a31cd1cbfa3727 := A283Jac.step 0 1 0xef6b438e4018e93e51d44949b5378a50a8d6e2e48f513f5a453c409d3ab6e99f1f01d6d8f08ecda4d2c61ea192071c49f9f833084a65ad6f1948730d759fd6bc90272f687f076ac1b5122fe4ad2aa71939f2e 4836 h32 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x17b854 2 685 [(0x111216f789b960e4bf2ad720b6849a4b31128a658509e0dd5d6855fc960e7eb9039f76838403287c7e8ee10c0fca02b1230b91031a11ab8730c37febf059bd6c537ca4687a9d7a8c5b7016fa5a31cd1cbfa3727, 1)] ⟨h33, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness98 : Nat.Prime 0x5eaeb0bbe42ee31a8a9e0c1e6afa56e2ee288690c010ccbccf7e1302a34e636e5c2e37dfe8df3567ed352f98b292bbd8b0e336828bd00b1e86566864ce7602380f597bdce5d29abe0016116e030216a72b5fb9846033bd79 := by
  have h1 : Nat.Prime 0x68d65 := PrimorialPock.pock_of _ 124 2 19 [(3463, 1)] ⟨base3463, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2eaf6fb := PrimorialPock.pock_of _ 114 2 26 [(0x68d65, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4b79e0b0ab := PrimorialPock.pock_of _ 6622 2 39 [(0x2eaf6fb, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x19d17 := PrimorialPock.pock_of _ 18 3 17 [(47, 1), (5, 3)] ⟨base47, base5, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x69b1629 := PrimorialPock.pock_of _ 1048 2 27 [(0x19d17, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x8ae927ceb610921367d772728df := PrimorialPock.pock_of _ 0x475326ca10a 2 108 [(0x4b79e0b0ab, 1), (0x69b1629, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x672f2c8f01c518057c449744eda593a08eea8ab := PrimorialPock.pock_of _ 0xbe28c81c0a96 2 155 [(0x8ae927ceb610921367d772728df, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x6483c12c71d7ef0c926fb85c02ea8e033f7400432831 := A283Jac.step 0 1 0x105eb214fd1dbf72c1c5312eb621e4b590ac008322ed 0xf9607 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x400c7477720ab832e2cf70567f9808bdc9223b677f86609 := A283Jac.step 14 1 0x16251b74d141fe8de75dec437aa5cfc90ffcc0a55faaa97 2610 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xca0d321e35a1df6073bf8b9eff07d1411377e80eae637af129cc142e8cf1 := A283Jac.step 0 1 0x33faa61dd81a26508f975a0c3e4d01ead821e00fce6669fa576bc1eca5a8 0x327979e6517840 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x87c0ddac4c08c214cdc4b1ced359409275f6096e51b5bed3d4d4b7850d5f3a9 := A283Jac.step 0 2 0x1ff6dc0c942212e3dd0802690380d2559b3b43389d2c5cc98b2f60d9dd61f2d 2752 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x5153bff8c64eb2efad2fcf06ac03c10fe225e87d55869c3bb74c01e086a8d352fc829 := A283Jac.step 1 2 0x2312ff1efa823fd5bda2d083493a05210d70740538d2be7f8eace4f389419107e4e90 0x995d50 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3cfecffa94bb0633c1e3db450102d0cbe9ab8a9d092ef340c4dd28afb691879a57b73f := A283Jac.step 0 1 0x15e31becfc2e674d74752cb8f72b7e06bf2ccb85f7b06b4575ab60f1f005c08d744c3c 12 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x3dd580bca1001af41783b8349ac30d8e8ccb4faaedd6bbbc34b87068e7fa05cf5ad3483632dbf1ef7593 := A283Jac.step 1 0 0x4e797039c524717533cfff63cf6ec821503fe12ee60bfd5143a0ebfde60b374f4ce6ed88e187e4aa435 0x103851086de4c11 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x56789207c92625b158e23399906cc4f558e4516908a66a2556f9d1c831b5327b4f1d4270cfc32346645ccd := A283Jac.step 4 1 0xca8fbc916d5e037291a8a9e5b1e41d5614e5b076b8558dff926d84bf42efb0c2ba902776805b03c7e2079 358 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x8725fdc1629c61fb08a48e86cbada22eada0bc571e44ed4537b23ec617d3693053fe8e8b5e9db7557b767230ed44f := A283Jac.step 0 5 0x2576d7aba4c5caf0f1496c64b65deaaaae682a06c7612f03fdb873335982866eede017fd4a01c0e00b80d6cd4a79c 0x1901c6bc h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1e1775800ef4d1d0e4eca3bc0359a91c64a8c9ef65bd58d7210d4ed85df8e4bb28e03694a21eb627be2a8a29248bf7d := A283Jac.step 0 2 0x7a90bc489abdc4727592c39a5a8789e500e4132b2f2c3cdf3b3173431d1f3bce50de613477e1de329164bd5cab911d 57 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xdbe55b33307b4357c609e9808f46e437242a06f3544a5cfb053b4898f81c846775255d8bef9b4a8cb17e370aeddc33bb7977 := A283Jac.step 5 1 0x4b49f170613ef09d2b5c11d3e794510f0e152b391984d4297d340b261789aade23554ede53a1fc124b6b726c884e17e1b96b 0x74ebb2 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x12e5b5d6662a97c98b04da110c50179cbd1b9c98e93e63fd926e4e309ffed5c0bd4395aa873726486a582fe18bbc9812f736bf := A283Jac.step 1 6 0x465c20dec6c1b331fa0b31b987f189da05d687886511b3fffd806fba5ad9ef455627c6b48d3144283a4c5d5a381399685946a 22 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xf5701aae3b73d18966dac9faf444470e16d70e063804b85b37a55d8e80d7cf1e7aa69c865d9ff0baca39258cce34e75022b572322bb96e3 := A283Jac.step 2 2 0x9f821f0704fc35def0631f0bd9a2a16337b2a84d2e050067561bb465cc102b1dcbf25738097439b63c34584aabef9248f7641f028b6d4f 0xcfcec85b5d h19 (by decide +kernel)
  have h21 : Nat.Prime 0x142735a8c925e56d68076ac16b893ef4c3413d6e911ac0478a6ef1a61bd0c7bfd8b65edd6edee74cd0deef065a42cba930ec2f901bbf00b2a5947eb := A283Jac.step 2 2 0x2479c8a5099d4879a84f9cd40dfa86bba7b5b2b6785d019f5d8d10b03beac520872603575f059462a11ce38df9009e71e2ea409dcabcf30fd22fcd 0x15053ab4 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xe4b522f3e8f2b27408004fb884062bc8b1ffe1bbd19a9c56d2cd34b41c19066b77275a6dc416d930f0fbbd1afa46fd41a067dbcb895c11e3cb66c7276ca6e1 := A283Jac.step 2 0 0x17503c0938d77d39daf654725e1b917269cbda62cc39b2fa1fb9b28c027f4a124faa5600615395c29fdf77d07bfd62da32f04da8c6f75a3e66c9e636d61091 0xb5935580 h21 (by decide +kernel)
  have h23 : Nat.Prime 0xcd0862d5a95592fb052c4777ea5b88406b92e4dde0681b27d5faf6bf77306f415b86a9c7d45d4b9cf9fba03ac5178b7a9d6d5b844319925eafa9288f883f1662f81 := A283Jac.step 7 2 0x12b9940bee7e8a8bea07f7c88ba5609e455ad1d227c23a97ea5f3c18404cf89fbc8f8c8f432ea97167c86823301a0ed87f232982ee96190297a3a0bc91d0c7d0ca4 0xe5800 h22 (by decide +kernel)
  have h24 : Nat.Prime 0xa02e8d36ec4adad41c0a97d5af178272540ac2cd575155371f2c10c5951dd6eb0fdca3dff74a3c658c1d2acbb60f598fa0470c094153281dcd2f41f4bea8ffc0ff9f5 := A283Jac.step 4 1 0x37f18457684cfa44eace3681d8a7030f03a13d7d910ba539718ba76a0a577df4b95521e001de4aceb6625a4b16f73cde19f8e3eb7178e8e3250a610738223280daae2 200 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xb6b51912a5856199effc152fbbb6d0ca67dc46323798c532df8e43215e1609241e183e269174552b71b6baea34007f4906fa13869d0a8feced456f47719e1fd3bfde1a1 := A283Jac.step 2 3 0x3ab068fb1ab6f5c92a59ef1a91998fcb5d5c267363e6367a707bc31ca16d5ade59ab9bc71ca631000108780724bbd063ffb32a6adec7fd0ed34b5f76c78d58310920bf 292 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1d7d49a52e0f1dc01bf48784bf3c5eefe1538ce8876867d6fdda4d380e3474ea4f51639946679c24f0f2b81009c2e8df8b1228092f9cff90a162860fcbca40f028b2acdfd356ff9 := A283Jac.step 5 0 0x9b82aae9a12129c29777f968293901d5c603a14ebdb71d6b8cb80ec4382e8a3e6905f3d5926258e601d85b50ea6bf92f929d6f86782642c7664bcc109c1210b3cea6cc88511869 0x2951aa00 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x11b489056f57a036cbaba68e7b92543ac1388cc2c617f08e9f500845c86f5294d22ea4fcb5d09932642b636069a36025f0f5442d38cf09c3ac70b49517bae8b2635107a756b00267d9a157d72b := A283Jac.step 2 0 0x2a1d9cc69fe1df4480a82a8eeaf4d4da46a14d95cec1ef4aa61ec3a401628917ac8364d67bec62172c37e398222566ee031c481e33e2ffccc43e95cc25743129ab084b53c902a0e40e1ee204a 0x99b351a1476 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xec58bd441c017042d725597969d024fedd03790b9c46dc026ceb629e400d03197a04060b28af169ca49bf25aea0456d4da3e63a909b9483dedc10329eeb7452b1afca09b5470dca1b6fde6c36ca4bd := A283Jac.step 0 2 0x4f58cb80d6523cc35577dcfe160e115ac569c8ec7644aafce4b592ee370f5e0fc16c34623e1d449b73e854107f7a4c745b0852565ffa3bd335b9c8c5384f75543ba3a534d51fe7015558cf93874a5d 0xd5957 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x3420d28e49d12078193d58c08de2541ef4a54e0759dfb10cfe61edfcd5e162c39f42d581c61e3b19c554449bfc4bdda01228b1e09c7a4419e777194653a398014eaf2f49a447b514d8b69a29f4dcae7725753 := A283Jac.step 2 2 0x6c76e28c19f94b8568cdcd3ca3c012c414f071d2ba69cfde17c63dfe6ace7a29563f4804472cc0d22c27554ee16f9abe7fef73402acc5bc4b85a0a0c57399293b227d68f71989dd39bfda7fd64d3609123df 0x3876824 h28 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0x1d0fb708f5a8 2 703 [(0x3420d28e49d12078193d58c08de2541ef4a54e0759dfb10cfe61edfcd5e162c39f42d581c61e3b19c554449bfc4bdda01228b1e09c7a4419e777194653a398014eaf2f49a447b514d8b69a29f4dcae7725753, 1)] ⟨h29, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness99 : Nat.Prime 0x62204f3ada5b9cc5b91e8a5dece3ba3f15fa8386013a769187151ad16890848bd1b127404775264f2e166bf5acf6eb5b4ff8e3b6c68c14df78634030877a77842aee7b567e5c4d087d47c157e6521a3ee5ee696a121b0a3b := by
  have h1 : Nat.Prime 0xc183e5 := PrimorialPock.pock_of _ 3516 2 24 [(3607, 1)] ⟨base3607, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1069026c1944cd := PrimorialPock.pock_of _ 0xfbe5c 2 53 [(0xc183e5, 1), (353, 1)] ⟨h1, base353, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xf246b := PrimorialPock.pock_of _ 14 2 20 [(971, 1), (73, 1)] ⟨base971, base73, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x189b2df := PrimorialPock.pock_of _ 26 2 25 [(0xf246b, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1b88c1fe2fee86a9d4ccfbb829d7a08256ff := PrimorialPock.pock_of _ 0x1174d7239a42ae1ca 2 141 [(0x1069026c1944cd, 1), (0x189b2df, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x6a519112001486fac63181f89d911b4748eba39 := PrimorialPock.pock_of _ 0x3dc8 2 155 [(0x1b88c1fe2fee86a9d4ccfbb829d7a08256ff, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xbb9d6fbf83a43931073de301315f5a9758f594351e1 := A283Jac.step 0 1 0x2aa0fa05a2d97aae0754f94bc800c624d441ea35aa 0x1c3c0 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x28c2f0ceb47320df69011be7d53145bf068699ad8e0a0a4a2d := A283Jac.step 0 1 0xb9a58734807ef20b0db8724e35b12ec7a4116ac64cc0710a6 0x379e70c h7 (by decide +kernel)
  have h9 : Nat.Prime 0x111d2801700f27e73b6d65ce08845eda7c6ea62263803244c974c5c2eb := A283Jac.step 0 3 0x73b8fee53cfd50b0606e32c443a8085e455d26e2f837c0436ecb4d1b 0x6b7b94cd h8 (by decide +kernel)
  have h10 : Nat.Prime 0x4d19aa4afa274774eaea49b4c4bed85601adbfd7e8e152cdcab25d05e1405 := A283Jac.step 0 2 0x2363321528bded7038159cbef9915a6cdba11020345db89ab02f4f291f890 0x4815 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xbd87f16246b0043721d0ff6305cfe074111a0b908230117b77f80e7849d9a079e6c8ce9 := A283Jac.step 0 2 0x416447820d0bc2b25e110832745cb8c9d3ec9619d72800f5245ff814cbec9d1f3673e8b 0x2754f4c87c0 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x967ba9752963ccb8ce0772655d235693e77c1165b8c00bdd33c9d544fa5827b792cf4d99aae9 := A283Jac.step 1 2 0x4998665064158cdd3ff21867816d6459a1464f3e9e1a9d0ef88c1b66876ee1b5dbf962dc28e8 0xcb420 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xc0ce711e1d07de4cc7f98a91df5546ed8096f648cb187b764c0441bfdc16c61cdf73a84060e1ad := A283Jac.step 4 3 0x18ef1868d1ddaf848af75f5e8fdd7af8348f0409fb507aa34278b2e4b01ddc21196889c877d650 328 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x267b33e39a9b4a06230976000d2aed1ff6e221378ae220ca0033d0ee65d453d6b177534432a9b5f7db := A283Jac.step 1 0 0x10e934bf210969a9dd0b67c0230a26c739cf33096d82fbbc334a138e880570425986fbbdb3c3fba21f 0x3318 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x2a9bc5d02e156f54170b042b48d277c685ee70becc73a40940eba7d3678d078a10063f6e7c8ea407ca31f1f7 := A283Jac.step 0 2 0x113bad28bb630370f52de25241c9742018be056bad2e9fa9ec269f609896342fd09e2d9becf71136dad595a4 0x11b74ed h14 (by decide +kernel)
  have h16 : Nat.Prime 0x7dd0302c026328d7537e76527329fecd80ae1c8752a1223250bcc91af093167845747101fc1e51ca92b8930ea02ad := A283Jac.step 0 1 0x148a9dc85f87d1fe71fc7ba8c5664f62bef082e05436c809395074cc5598b3e7f979ac48f278ee4e4637b234718cf 0x2f3e90 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1f740c0b0098ca35d4df9d949cca7fb3602b8721d4a84890169844049591f182fc81e8c23bb891acc2c0126ca0f1a3 := A283Jac.step 1 0 0x630cfd02dd64449a3c5f50997f6516ed1e03921bbd9db642885d75f40ef12398f9df1cccaff4dc40436885bbdf043 4 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x2c4ed77fbef68bd0885c240d7f857857675e1b394fbf71ed740884ab9c68de46e2c3ce066e3afc2ac6dfaffb5e83797212d := A283Jac.step 0 3 0xe945d40ba0f5a05559fcc3d5c82b5ce8192de71cfa3a8bb225c8715267a9b0fe35e0514b46acad11eee132962a9186a278 0x1689ff h17 (by decide +kernel)
  have h19 : Nat.Prime 0x1ee7be72c8e635b3ac3f20e5120e5795ae76fa863ed1bb1bf1012ecfe8c6a6dc652901620d1485871687443472357e05c0e00c827021 := A283Jac.step 5 1 0x3a627a033033b7a9025e33cc272b1ce771361db63f9a228360dcbc8f375a3d52f320916f27d329d04168840d798e29db79d8fa9411a 0xb2900181a h18 (by decide +kernel)
  have h20 : Nat.Prime 0x5d92774758f3c227f74b42808f231c7e59328b93e4c2d11b21392cd502976adb8e82c21a588bd43c06c065f862d07148e0bc94dbdad873a7 := A283Jac.step 1 2 0x10b02155dcb27451bf350f2fae33e757d8e952368a500b6de1d4e50d3a1019a6a3beef0488a92a31ebc316b0c87cda07007db747f8cb2edb 0x30718 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x7dc1c38674eace92eac06374fdfa40ca4abf0d8e43b1b416da8f3f2f8d9087f07d189664c764bb0b90528d0d296fc3d3d66f49d3dc4f2da980fcd9 := A283Jac.step 1 0 0x3125a44b46ce1e396efe7d717298b1df0058b5df07d4b5790f8403d6ea698a2aa1eb668867915181e99da0118c6420519cbb1db513d693306a9f34 0x1580d8b h20 (by decide +kernel)
  have h22 : Nat.Prime 0x19907ed6a5650719f3707a892c6d26bfabc68ec6b719ee3ebc0debfa996ebd92eb86f7774d0e43480bb6159b3c2bbe4d192e443fdbe4ce709529f42131fab19 := A283Jac.step 10 4 0xbf04d08ff16c85bddf461de165a3e15b47fbd45210041d562566f63c34332c9d3ffbad01574cf469bf104d22b695f0c55306d492b0c7219ac5dc490b6f2473 0x340a75290 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x5b8c323728c9892e2e850aceb9d7e082e2634bca1c321beb27eedacda8f3515ff16170bb18f11174e3b9a8996f784d1ddbbb44700f3e9ca0dc27dfc11365af2cb7 := A283Jac.step 3 2 0x195c9ef5f82c2aebdfe93b7c5ffee51b1c14922ee10128f0b55d0255dc7ac80d72dc70f882511c23e69b9a37d6324f38cddd74fea8ae36ac2d6f5abc06e120f22d 0x394c h22 (by decide +kernel)
  have h24 : Nat.Prime 0x184903be23e0de54f13528eaf0caa53d98600935e054c6e9f47adba8f86673c12c77eba0129c63e2c06f34d8b352dd82e10f1443faa15608d669da236d7f6839ca8d79 := A283Jac.step 9 2 0x231d1f63053db6d2fdf4c23143d3ba1f6b68c548562cc07e0521669769a9a5724f2d447102cb25a880a11011471e4f6d2c0196bc92fe90a34297b0d4b45d8b423eb1 0x43e9 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x796d12b6b36457a8b609cc96b3f53a33f9e02e0d61a7e291c6664a4cda0042c5de436519632bae9cff2152a1c9d150af8a13481f2ba67308f10f88620e015012d1b581 := A283Jac.step 1 3 0x1713fde130cfa6b02c2d38005aeca195a4c7843d02ea4c2185fbb9f3a5cfa904b4536b892edf97d9dcc1e168df6ed586c7cea275f005780c92080075793229a65b0d15 5 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xe805940ceb7fb7cb7ffd0d86462182ccb1b52aeb7dc6ed79e1408c36624fdcdaa74c89da1507195d1419f858abeb04331604e1a8a801ce169180129ada1fa2130be9ff76cf600aef41 := A283Jac.step 1 1 0x12548a11b96b742c4551a42333388fcdeb44df0219ef6ba4e02e25cebb240c254f634d325052457389f641fe23716006d290dcc624a2d571cc0f0a551dfde3f6726036cf5f69edcabd 0x1e92aa76ae8f0 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x3374f365089e04bd956459acef507be6270b71a7e8ba8c20f1e5793a024a1408fb00c253a546630389696a00e3f7eb77049a946f5f8541feaab5b8bc24745f6cb7fb983c7607738bb7770217d := A283Jac.step 2 1 0x124ba22c1b65b1e0238dbf42724ccc7f490f852b36f7bcd2869c7c4590afa3264c19c4fba1c81f73df2769b7937df97ccccfd707e728723369a492a1603c4ee92f82de03e43124eb74b0da82b 0x38c64e0 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x121d97062c200fbc5cd4b8d8900992d49947423ab8234096b4de545c133aa26fa702deb571f447106e2149c1597aac289c27cad601b2c92dbc2aa754971c402d2a5269925458032934cb043efbeebddf11d := A283Jac.step 4 6 0x8cf87f5f26b532b3f0215a015119b73e2c995d0b6ef5656bfdc9b34d5f2a43ca21ca944524f1d9304d57d1524fa4c729b808a2aa93e322944c954b34180291f986b2d21691d95541881f066a6dee76d4df 0x5a2035e9e8 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x9b76c9ddbf768ff1083bdd7fd7b8ddbe828fd96ca2f1986edd9ffe62ea39aaa8a5180b88658068c70b03dbc0a2c6b255771c37c5e9cf1e038a8c343d873830752ea4c26d2598a9c384e3320b7f49ff682ff32bdd1 := A283Jac.step 9 2 0x2d8450344fc38ec0683feccb3976014136c88c5be93d58e37b0227b6ed80ba7fcf0d7438d7b6b241e65924c2d486c9ea5fa8f444b9651c029f4376493db88422509ef57319535a277a02fc4fe67cc6eeec512122b 0x894efb4 h28 (by decide +kernel)
  exact PrimorialPock.pock_of _ 0xa19531a 2 703 [(0x9b76c9ddbf768ff1083bdd7fd7b8ddbe828fd96ca2f1986edd9ffe62ea39aaa8a5180b88658068c70b03dbc0a2c6b255771c37c5e9cf1e038a8c343d873830752ea4c26d2598a9c384e3320b7f49ff682ff32bdd1, 1)] ⟨h29, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness100 : Nat.Prime 0xc9996749e8365eb5d5fc8c5adddaeef31bd934f7a8e37111c2304a5c8ced809383fbafe32c76483eb031d5dc1a965c311edeb493f229d5b54917b661cfb77875d17281bb958ed455ffd69820408f0727f8db55fbfd5eb91a7d := by
  have h1 : Nat.Prime 0xc6b5a3 := PrimorialPock.pock_of _ 2 2 24 [(3469, 1), (1877, 1)] ⟨base3469, base1877, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x314a0dee9 := PrimorialPock.pock_of _ 1016 2 34 [(0xc6b5a3, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x20b2849b2853f3c3 := PrimorialPock.pock_of _ 0xa9d3072 2 62 [(0x314a0dee9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3eda7 := PrimorialPock.pock_of _ 98 2 18 [(71, 1), (37, 1)] ⟨base71, base37, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x15267f0d7f := PrimorialPock.pock_of _ 50 2 37 [(0x3eda7, 1), (7057, 1)] ⟨h4, base7057, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x7ee6fa50fb := PrimorialPock.pock_of _ 6 2 39 [(0x15267f0d7f, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1fb9be943ed := PrimorialPock.pock_of _ 4 2 41 [(0x7ee6fa50fb, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x85ee1699830caec5128df177c2fd9e7d6d1f := PrimorialPock.pock_of _ 0x210d483ef72 2 144 [(0x20b2849b2853f3c3, 1), (0x1fb9be943ed, 1)] ⟨h3, h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x3b40a305190a94ff64c6d894b9c37603a2f7ee0069 := A283Jac.step 0 1 0xd4f70fff311f3d6a2789ffcd0c9cdaea64ee047d2 0x714207 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x5352e53f2b36e18725b7a0068178b95fd66d9aabfcf5 := A283Jac.step 3 1 2 360 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xb7e97f975ef09ae5f21c7d13f5ff76a3c834ae25c41495ed37d9 := A283Jac.step 0 1 0x3eb590c004efbb0c492b78fb84a6bbd781cc4c14982849a5feca 0x2350ae494 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xa676a7d3928d8f06415aa8ddea5a842e70cd312fbe71e23d7c8c1534a4fe5 := A283Jac.step 0 5 0x3b6cb2cec51e1b2618c11bb483ed73641c188bc6ce16115a226b649d546fa 0xe7b64abd0 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x37a08709d05d2118306b329ce59347169dc782f4d0cac872984bbeb09c46e303c7c3 := A283Jac.step 0 7 0x3f9359e502b478682f5bf8ac8613260eec6cb3599ca7121dbc5797569e288d3da30 0x558c259 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x11d52d4138ef71c8bd5d3b55ab237810d9352be011661305f84622f72287a65347e38ff7a40ed := A283Jac.step 1 0 0x231053a3166166e188b08bf0d3d50ebd4822d3d3ee84db25f41050f8d7ae9a8a1aa6629a0b47 0x52114b330 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xb253c48c395a71d765a45158af62b0a87c13b68e8440bbcf4f475b609743a25d1672f5464ae41 := A283Jac.step 7 1 0x2e366c9e0f18a99ea2d5f565ff292585ee41afaa621246a4566c524ff2176b9fc0a98cfd288a5 10 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x264fff3a20526e7546d64d7a0dae33f432a83c35c6ba17d05f070610102afe9e49a792420203b13 := A283Jac.step 1 0 0x872c836b6ff2d905eed46211239abfe110d996a63a1a970b18cdd70b69899f7fc46f49287b87d1 55 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3bdcfecad280cc973eaed90eb560312d8f26de14f907f9e797a38bacf24fcbd4421349605772db3d := A283Jac.step 0 2 0x914fbed7258f99b8a704b620894243468ac3cc236be9db5a7c3244ace6226ef735d97bc183e9f03 25 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x46c410ae04f18774f7e1487e5daf1d8fb1c15b5df4db679de066d1eb592dc7d02601bccb6b131a226f1509e4d := A283Jac.step 2 5 0x7815da2a93e801eea29e44264281c35103926e0dbfe0261db2833593122b9a3b136c6ba9c37981100ae21832 0x12e9fc40e2 h17 (by decide +kernel)
  have h19 : Nat.Prime 0xbd760867a8dea98d548e1df4d7bd91fe8d5c543fee5dfb8f51187595f4e846ad429586095e4585d358cf16b5664cdbd := A283Jac.step 1 2 0x14e79319d5f7126da17b668ed3b130b19b4dea51175be5ab76bc65010e0b0bdf03b65adb579470c2f5e3e85603a064d 0x2ad6324 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x564be09750a833cca2635016306e0cb8fed7b3314cd128aaa2dede64eff0bb96d39b97483076488508ed7c4509ab1834bb6a911dfb := A283Jac.step 2 3 0x504176f3d311d41d84d9cf64cc16c6a45a6d3c70259eb8ff5ad3c1976800b8b0c008ff3ef2630bdc280d850a01bef98a5572f8160 0x749a91a1610 h19 (by decide +kernel)
  have h21 : Nat.Prime 0xac8f4a96cb792d04ef97a3c9c131a237699feba3a1ae37dda321fc85454e60badbce7dfd394fab845aa04716fe8c3f268ec1df8ac0023a6773 := A283Jac.step 2 0 0x10d494d084e1bf7365f0fd1ea69df4c98cab1529276b6e831700d41799c9da797522978bc0cc5327126b0c169b2407ed9b1bcad5ae9567a0b 0x1ffe6e4c2 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x3938b82b5b88028817bf5ea4dc06c16ae02372d241ce0af42466415712f26452d1a9b73a818b9080dd8977b260d843436adbee6e63b4dc3b594356ba17 := A283Jac.step 1 2 0xe770a46bd5c1f3ada187b1e5af25ecf28eb5510684fb88f7c0803a935283eacb698035c2c671b657e441b534fd0eaa1db663f0416dafcb4da21a5fbbd 0x54e4060c h21 (by decide +kernel)
  have h23 : Nat.Prime 0x21dc532354e8847906313777fa89673215ac6405d0619d719caa17c43ef60352f6d5bd1bf5e40b2b10cedda6a80fb5926bfc3d8e99f872c161faa513699d860d75e395e96eb1 := A283Jac.step 1 0 0x6e236760ba96d38fe5f27c8de19da5ca67376a1863c209ecceae23607d37fe2bc66bdaa3b9fc882bf3ccb8def7c4360355236a83cbc5800ee716c760eb9f22e2c6d82907f0f 0x977caea10dbaed5dec h22 (by decide +kernel)
  have h24 : Nat.Prime 0x2835a2b9f4d41d4fb75a71de79832a8b79bcb6c6e773eaf6ea09fc390ac423f2851dd0c3dc0425db7cda9a51d9b22da157d52f5d878fb9d5cb1c9561db27b1eed0f1e06ba245d := A283Jac.step 0 1 0x10013b2799fbb7a01da3e0ac7e4d91e0ccd87d694a6792ccf2282e317723a008d192696c932fcfcf05b21745bfd74e79ee56d37aafcdb87f49e10c26b0d33edde639f6f09a80d 19 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x1a3729519bb072bffaeaf47aaa5baaed39b6cb2df7d6c59ffb32c847b504a19c00178f5dc963bd46e9ca8d9a6fcc06e7ea0b08f2948f786a4b2111d46f681ac1e07720a66efb7f5310fa0d := A283Jac.step 0 1 0xc39510a613fc4f4ecde1e34d2f984bd779b9b0487582ee5d9449e8f3c0d7aa2c0b281809fd034678297277f9e42ae9a6b8642b9c44c6c029c923b647dca28e7264829ec57ce81acb41dfb 0xa6e7a1bb9 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1c074011fed75dc4be88ff42ef3f8855da0d551d006f39c83b0f221ca4e87acea163c06238b836dfd090ccd81eb1a7adcf5e67372741a7190649aff81c2af9530187cbfd6b339697213feb3b273487 := A283Jac.step 1 0 0x22097c210c52d751335fb2edd692f538381a04b6f1dee9688215b50fb44ca653aa0f7ce861578267fd8b7f900fabab0e46258566a55fe8c2f60346b1cfa816d984a67326e8fdd3a477fde184656ce 0x111b3eea4 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x675abc425bba29c57e992d46d23a46bc941129daf19a251259c7cdc9a01944d9f31fd56a31274a5af60b291bb35320e6caf3d73ebc9d7bc1407cf71f3fc3a86dfd73b4c10268ec1cfac8d388702d26b := A283Jac.step 1 1 0x1a15164946bb9e1fc12e6fc5b0dfc3591ee39619287ca26084311cabf3754b56d20cb199000a644a04205ec0da98ac5b930e508b89b1ebf8a19e952201a14c559ca067d1b01197e96d4bb07d20e3085 59 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xceb57884b774538afd325a8da4748d79282253b5e3344a24b38f9b93403289b3e63faad4624e94b0c6c928de5bac2a1825d89bb47b1c70013cde4b31b548e7161874e7d574ea707ffe1395993af6939 := A283Jac.step 19 1 0x3c7b0aa078414abae803e6f5d03889ba055896652b07f7f02ee680f8fe9ae64c0af46dc177d0fcd3d355a768da3c775b4f36d03ef2245283fa09ebb6a7ab07549fdc493d515c83dbcd898bea37eea66 2 h27 (by decide +kernel)
  have h29 : Nat.Prime 0xceb57884b774538afd325a8da4748d79282253b5e3344a24b38f9b93403289b3e63faad4624e94b171af29ca1b7fc66cfd03b87459897620a3aac3a058c6a50d28a0d60fd395c260aa7e4391796bd4cd := A283Jac.step 4 1 0x4be9ea8e39f50d85b62acf2d0adc1cfdb61611816a7edf1f0752a3b025eac7e6051cf4468d2467e69f1def67c731e341759d94b9379dba7c70a9360569d5ae3048de27deeb1cbe818b6b28a88f269575 16 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x292e2702708c2ca4b071080a37c3382f22fed6ad3c436ac54fc59bfe55ca116ed6deaf084f95a79f51d40871719f8bc7ab49c0dfc176e8bc8e8b693942385ee7c813f60fcd133e6708f4597f4feab1a5cb := A283Jac.step 1 2 0x2ed1821d2341ef957d50291510ca144925340b79eb339768af7899377c8945d008bb4fafea4b3376017cb3621fc8d8b5e767e17a08deefa36f96fbf6c45344acd6ee0339d807d056719dc4de7024169ec 51 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x39580212bf35030be6656b0d54b9278601183c93d0774ecf93655847d62a866bf37aca7e0eec2b4e22304f0921bb44523d1e5a0c800be65125db82625d3799bb1cdb2a9734c7ea7a4f99333c5fbb74f379fc65d39fadb77f := A283Jac.step 1 2 0x12587ecafaa4b1dfe4d155d136de9fdae96d3a5d69b80eb3785639db46b0e28364614147d5646db8b4aad3b09695fb2db538f91799c441ad32356ecb7a4567ed999bc51f8a77258e996f4b8b67a52aa8357f26ad8cb3822 0x1647b423629d812 h30 (by decide +kernel)
  exact PrimorialPock.pock_of _ 900 2 712 [(0x39580212bf35030be6656b0d54b9278601183c93d0774ecf93655847d62a866bf37aca7e0eec2b4e22304f0921bb44523d1e5a0c800be65125db82625d3799bb1cdb2a9734c7ea7a4f99333c5fbb74f379fc65d39fadb77f, 1)] ⟨h31, trivial⟩ (by decide +kernel)

end PrimorialCertificates

open PrimorialCertificates

namespace PrimorialRange
open OMA.S_oeis_a295741

private theorem entry {n k d M : ℕ}
    (index_ok : Nat.count Nat.Prime k = n - 1) (prime_k : k.Prime)
    (divides : d ∣ primorial k) (value : d + primorial k / d = M)
    (bound : d < k ^ 2) (prime_M : M.Prime) :
    ∃ d : ℕ, d ∣ primorial (pr n) ∧ (d + primorial (pr n) / d).Prime ∧ d < pr n ^ 2 := by
  have hk : pr n = k := by
    unfold pr
    rw [← index_ok]
    exact Nat.nth_count prime_k
  rw [hk]
  exact ⟨d, divides, value.symm ▸ prime_M, bound⟩

end PrimorialRange
open PrimorialRange

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a295741_R1.H1 := by
  intro n hn hnmax
  interval_cases n
  · exact entry (k:=2) (d:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness1
  · exact entry (k:=3) (d:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness2
  · exact entry (k:=5) (d:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness3
  · exact entry (k:=7) (d:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness4
  · exact entry (k:=11) (d:=42) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness5
  · exact entry (k:=13) (d:=143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness6
  · exact entry (k:=17) (d:=187) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness7
  · exact entry (k:=19) (d:=238) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness8
  · exact entry (k:=23) (d:=391) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness9
  · exact entry (k:=29) (d:=15) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness10
  · exact entry (k:=31) (d:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness11
  · exact entry (k:=37) (d:=210) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness12
  · exact entry (k:=41) (d:=1353) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness13
  · exact entry (k:=43) (d:=1426) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness14
  · exact entry (k:=47) (d:=1443) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness15
  · exact entry (k:=53) (d:=246) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness16
  · exact entry (k:=59) (d:=2002) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness17
  · exact entry (k:=61) (d:=3059) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness18
  · exact entry (k:=67) (d:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness19
  · exact entry (k:=71) (d:=4466) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness20
  · exact entry (k:=73) (d:=3290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness21
  · exact entry (k:=79) (d:=3485) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness22
  · exact entry (k:=83) (d:=5610) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness23
  · exact entry (k:=89) (d:=5170) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness24
  · exact entry (k:=97) (d:=7735) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness25
  · exact entry (k:=101) (d:=9086) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness26
  · exact entry (k:=103) (d:=8633) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness27
  · exact entry (k:=107) (d:=6969) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness28
  · exact entry (k:=109) (d:=9794) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness29
  · exact entry (k:=113) (d:=11137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness30
  · exact entry (k:=127) (d:=16059) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness31
  · exact entry (k:=131) (d:=16113) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness32
  · exact entry (k:=137) (d:=17018) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness33
  · exact entry (k:=139) (d:=18382) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness34
  · exact entry (k:=149) (d:=19987) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness35
  · exact entry (k:=151) (d:=17170) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness36
  · exact entry (k:=157) (d:=19778) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness37
  · exact entry (k:=163) (d:=339) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness38
  · exact entry (k:=167) (d:=24497) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness39
  · exact entry (k:=173) (d:=23635) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness40
  · exact entry (k:=179) (d:=30226) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness41
  · exact entry (k:=181) (d:=30858) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness42
  · exact entry (k:=191) (d:=34126) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness43
  · exact entry (k:=193) (d:=34435) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness44
  · exact entry (k:=197) (d:=33005) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness45
  · exact entry (k:=199) (d:=222) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness46
  · exact entry (k:=211) (d:=40587) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness47
  · exact entry (k:=223) (d:=47257) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness48
  · exact entry (k:=227) (d:=51430) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness49
  · exact entry (k:=229) (d:=46002) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness50
  · exact entry (k:=233) (d:=51585) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness51
  · exact entry (k:=239) (d:=55391) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness52
  · exact entry (k:=241) (d:=53395) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness53
  · exact entry (k:=251) (d:=56855) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness54
  · exact entry (k:=257) (d:=63271) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness55
  · exact entry (k:=263) (d:=321) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness56
  · exact entry (k:=269) (d:=34) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness57
  · exact entry (k:=271) (d:=73006) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness58
  · exact entry (k:=277) (d:=75649) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness59
  · exact entry (k:=281) (d:=71421) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness60
  · exact entry (k:=283) (d:=595) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness61
  · exact entry (k:=293) (d:=231) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness62
  · exact entry (k:=307) (d:=92785) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness63
  · exact entry (k:=311) (d:=87769) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness64
  · exact entry (k:=313) (d:=94979) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness65
  · exact entry (k:=317) (d:=199) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness66
  · exact entry (k:=331) (d:=103966) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness67
  · exact entry (k:=337) (d:=104902) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness68
  · exact entry (k:=347) (d:=114915) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness69
  · exact entry (k:=349) (d:=104799) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness70
  · exact entry (k:=353) (d:=116337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness71
  · exact entry (k:=359) (d:=125686) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness72
  · exact entry (k:=367) (d:=125758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness73
  · exact entry (k:=373) (d:=136114) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness74
  · exact entry (k:=379) (d:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness75
  · exact entry (k:=383) (d:=143871) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness76
  · exact entry (k:=389) (d:=141805) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness77
  · exact entry (k:=397) (d:=139821) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness78
  · exact entry (k:=401) (d:=154445) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness79
  · exact entry (k:=409) (d:=167245) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness80
  · exact entry (k:=419) (d:=168091) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness81
  · exact entry (k:=421) (d:=167559) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness82
  · exact entry (k:=431) (d:=176970) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness83
  · exact entry (k:=433) (d:=183207) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness84
  · exact entry (k:=439) (d:=183498) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness85
  · exact entry (k:=443) (d:=188727) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness86
  · exact entry (k:=449) (d:=194910) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness87
  · exact entry (k:=457) (d:=201597) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness88
  · exact entry (k:=461) (d:=583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness89
  · exact entry (k:=463) (d:=214333) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness90
  · exact entry (k:=467) (d:=216814) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness91
  · exact entry (k:=479) (d:=221034) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness92
  · exact entry (k:=487) (d:=233185) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness93
  · exact entry (k:=491) (d:=318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness94
  · exact entry (k:=499) (d:=248122) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness95
  · exact entry (k:=503) (d:=247790) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness96
  · exact entry (k:=509) (d:=251779) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness97
  · exact entry (k:=521) (d:=535) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness98
  · exact entry (k:=523) (d:=269985) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness99
  · exact entry (k:=541) (d:=277711) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) witness100
