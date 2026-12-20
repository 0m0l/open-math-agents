import OMAReductions.R_oeis_a283450_R1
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
A283450, indices 1 through 100. The Pocklington verifier and short-curve bounds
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

namespace A283450Pock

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

end A283450Pock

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

namespace A283450Certificates
/- Each Pocklington row certifies part of the multiplicative group order.
Each elliptic row verifies a point of previously certified prime order.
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
private theorem base179 : Nat.Prime 179 := by norm_num1
private theorem base181 : Nat.Prime 181 := by norm_num1
private theorem base191 : Nat.Prime 191 := by norm_num1
private theorem base193 : Nat.Prime 193 := by norm_num1
private theorem base197 : Nat.Prime 197 := by norm_num1
private theorem base199 : Nat.Prime 199 := by norm_num1
private theorem base211 : Nat.Prime 211 := by norm_num1
private theorem base223 : Nat.Prime 223 := by norm_num1
private theorem base229 : Nat.Prime 229 := by norm_num1
private theorem base251 : Nat.Prime 251 := by norm_num1
private theorem base257 : Nat.Prime 257 := by norm_num1
private theorem base263 : Nat.Prime 263 := by norm_num1
private theorem base269 : Nat.Prime 269 := by norm_num1
private theorem base271 : Nat.Prime 271 := by norm_num1
private theorem base277 : Nat.Prime 277 := by norm_num1
private theorem base281 : Nat.Prime 281 := by norm_num1
private theorem base293 : Nat.Prime 293 := by norm_num1
private theorem base311 : Nat.Prime 311 := by norm_num1
private theorem base313 : Nat.Prime 313 := by norm_num1
private theorem base317 : Nat.Prime 317 := by norm_num1
private theorem base331 : Nat.Prime 331 := by norm_num1
private theorem base337 : Nat.Prime 337 := by norm_num1
private theorem base353 : Nat.Prime 353 := by norm_num1
private theorem base359 : Nat.Prime 359 := by norm_num1
private theorem base367 : Nat.Prime 367 := by norm_num1
private theorem base379 : Nat.Prime 379 := by norm_num1
private theorem base383 : Nat.Prime 383 := by norm_num1
private theorem base389 : Nat.Prime 389 := by norm_num1
private theorem base401 : Nat.Prime 401 := by norm_num1
private theorem base421 : Nat.Prime 421 := by norm_num1
private theorem base431 : Nat.Prime 431 := by norm_num1
private theorem base433 : Nat.Prime 433 := by norm_num1
private theorem base443 : Nat.Prime 443 := by norm_num1
private theorem base449 : Nat.Prime 449 := by norm_num1
private theorem base461 : Nat.Prime 461 := by norm_num1
private theorem base479 : Nat.Prime 479 := by norm_num1
private theorem base487 : Nat.Prime 487 := by norm_num1
private theorem base491 : Nat.Prime 491 := by norm_num1
private theorem base521 : Nat.Prime 521 := by norm_num1
private theorem base541 : Nat.Prime 541 := by norm_num1
private theorem base571 : Nat.Prime 571 := by norm_num1
private theorem base587 : Nat.Prime 587 := by norm_num1
private theorem base601 : Nat.Prime 601 := by norm_num1
private theorem base607 : Nat.Prime 607 := by norm_num1
private theorem base631 : Nat.Prime 631 := by norm_num1
private theorem base641 : Nat.Prime 641 := by norm_num1
private theorem base661 : Nat.Prime 661 := by norm_num1
private theorem base677 : Nat.Prime 677 := by norm_num1
private theorem base683 : Nat.Prime 683 := by norm_num1
private theorem base701 : Nat.Prime 701 := by norm_num1
private theorem base709 : Nat.Prime 709 := by norm_num1
private theorem base719 : Nat.Prime 719 := by norm_num1
private theorem base733 : Nat.Prime 733 := by norm_num1
private theorem base757 : Nat.Prime 757 := by norm_num1
private theorem base761 : Nat.Prime 761 := by norm_num1
private theorem base769 : Nat.Prime 769 := by norm_num1
private theorem base787 : Nat.Prime 787 := by norm_num1
private theorem base797 : Nat.Prime 797 := by norm_num1
private theorem base827 : Nat.Prime 827 := by norm_num1
private theorem base857 : Nat.Prime 857 := by norm_num1
private theorem base883 : Nat.Prime 883 := by norm_num1
private theorem base887 : Nat.Prime 887 := by norm_num1
private theorem base911 : Nat.Prime 911 := by norm_num1
private theorem base919 : Nat.Prime 919 := by norm_num1
private theorem base983 : Nat.Prime 983 := by norm_num1
private theorem base1009 : Nat.Prime 1009 := by norm_num1
private theorem base1021 : Nat.Prime 1021 := by norm_num1
private theorem base1061 : Nat.Prime 1061 := by norm_num1
private theorem base1063 : Nat.Prime 1063 := by norm_num1
private theorem base1069 : Nat.Prime 1069 := by norm_num1
private theorem base1093 : Nat.Prime 1093 := by norm_num1
private theorem base1129 : Nat.Prime 1129 := by norm_num1
private theorem base1153 : Nat.Prime 1153 := by norm_num1
private theorem base1201 : Nat.Prime 1201 := by norm_num1
private theorem base1231 : Nat.Prime 1231 := by norm_num1
private theorem base1301 : Nat.Prime 1301 := by norm_num1
private theorem base1327 : Nat.Prime 1327 := by norm_num1
private theorem base1381 : Nat.Prime 1381 := by norm_num1
private theorem base1427 : Nat.Prime 1427 := by norm_num1
private theorem base1429 : Nat.Prime 1429 := by norm_num1
private theorem base1433 : Nat.Prime 1433 := by norm_num1
private theorem base1489 : Nat.Prime 1489 := by norm_num1
private theorem base1567 : Nat.Prime 1567 := by norm_num1
private theorem base1607 : Nat.Prime 1607 := by norm_num1
private theorem base1723 : Nat.Prime 1723 := by norm_num1
private theorem base1741 : Nat.Prime 1741 := by norm_num1
private theorem base1759 : Nat.Prime 1759 := by norm_num1
private theorem base1871 : Nat.Prime 1871 := by norm_num1
private theorem base1901 : Nat.Prime 1901 := by norm_num1
private theorem base1949 : Nat.Prime 1949 := by norm_num1
private theorem base1973 : Nat.Prime 1973 := by norm_num1
private theorem base2017 : Nat.Prime 2017 := by norm_num1
private theorem base2089 : Nat.Prime 2089 := by norm_num1
private theorem base2099 : Nat.Prime 2099 := by norm_num1
private theorem base2141 : Nat.Prime 2141 := by norm_num1
private theorem base2237 : Nat.Prime 2237 := by norm_num1
private theorem base2243 : Nat.Prime 2243 := by norm_num1
private theorem base2297 : Nat.Prime 2297 := by norm_num1
private theorem base2339 : Nat.Prime 2339 := by norm_num1
private theorem base2393 : Nat.Prime 2393 := by norm_num1
private theorem base2423 : Nat.Prime 2423 := by norm_num1
private theorem base2473 : Nat.Prime 2473 := by norm_num1
private theorem base2593 : Nat.Prime 2593 := by norm_num1
private theorem base2699 : Nat.Prime 2699 := by norm_num1
private theorem base2741 : Nat.Prime 2741 := by norm_num1
private theorem base2801 : Nat.Prime 2801 := by norm_num1
private theorem base2917 : Nat.Prime 2917 := by norm_num1
private theorem base2953 : Nat.Prime 2953 := by norm_num1
private theorem base3023 : Nat.Prime 3023 := by norm_num1
private theorem base3067 : Nat.Prime 3067 := by norm_num1
private theorem base3083 : Nat.Prime 3083 := by norm_num1
private theorem base3271 : Nat.Prime 3271 := by norm_num1
private theorem base3343 : Nat.Prime 3343 := by norm_num1
private theorem base3347 : Nat.Prime 3347 := by norm_num1
private theorem base3449 : Nat.Prime 3449 := by norm_num1
private theorem base3469 : Nat.Prime 3469 := by norm_num1
private theorem base3541 : Nat.Prime 3541 := by norm_num1
private theorem base3617 : Nat.Prime 3617 := by norm_num1
private theorem base3623 : Nat.Prime 3623 := by norm_num1
private theorem base3637 : Nat.Prime 3637 := by norm_num1
private theorem base3761 : Nat.Prime 3761 := by norm_num1
private theorem base3851 : Nat.Prime 3851 := by norm_num1
private theorem base3911 : Nat.Prime 3911 := by norm_num1
private theorem base4021 : Nat.Prime 4021 := by norm_num1
private theorem base4027 : Nat.Prime 4027 := by norm_num1
private theorem base4177 : Nat.Prime 4177 := by norm_num1
private theorem base4271 : Nat.Prime 4271 := by norm_num1
private theorem base4451 : Nat.Prime 4451 := by norm_num1
private theorem base4733 : Nat.Prime 4733 := by norm_num1
private theorem base4937 : Nat.Prime 4937 := by norm_num1
private theorem base4973 : Nat.Prime 4973 := by norm_num1
private theorem base5099 : Nat.Prime 5099 := by norm_num1
private theorem base5167 : Nat.Prime 5167 := by norm_num1
private theorem base5233 : Nat.Prime 5233 := by norm_num1
private theorem base5281 : Nat.Prime 5281 := by norm_num1
private theorem base5419 : Nat.Prime 5419 := by norm_num1
private theorem base5501 : Nat.Prime 5501 := by norm_num1
private theorem base5521 : Nat.Prime 5521 := by norm_num1
private theorem base5711 : Nat.Prime 5711 := by norm_num1
private theorem base5741 : Nat.Prime 5741 := by norm_num1
private theorem base5861 : Nat.Prime 5861 := by norm_num1
private theorem base5927 : Nat.Prime 5927 := by norm_num1
private theorem base6217 : Nat.Prime 6217 := by norm_num1
private theorem base6529 : Nat.Prime 6529 := by norm_num1
private theorem base6599 : Nat.Prime 6599 := by norm_num1
private theorem base6703 : Nat.Prime 6703 := by norm_num1
private theorem base6917 : Nat.Prime 6917 := by norm_num1
private theorem base7309 : Nat.Prime 7309 := by norm_num1
private theorem base7669 : Nat.Prime 7669 := by norm_num1
private theorem base7673 : Nat.Prime 7673 := by norm_num1
private theorem base7681 : Nat.Prime 7681 := by norm_num1
private theorem base8147 : Nat.Prime 8147 := by norm_num1
private theorem base8209 : Nat.Prime 8209 := by norm_num1
private theorem base8461 : Nat.Prime 8461 := by norm_num1
private theorem base8609 : Nat.Prime 8609 := by norm_num1
private theorem base8863 : Nat.Prime 8863 := by norm_num1
private theorem base9041 : Nat.Prime 9041 := by norm_num1
private theorem base9059 : Nat.Prime 9059 := by norm_num1
private theorem base10211 : Nat.Prime 10211 := by norm_num1
private theorem base10597 : Nat.Prime 10597 := by norm_num1
private theorem base10993 : Nat.Prime 10993 := by norm_num1
private theorem base11093 : Nat.Prime 11093 := by norm_num1
private theorem base11821 : Nat.Prime 11821 := by norm_num1
private theorem base12697 : Nat.Prime 12697 := by norm_num1
private theorem base12983 : Nat.Prime 12983 := by norm_num1
private theorem base13799 : Nat.Prime 13799 := by norm_num1
private theorem base14177 : Nat.Prime 14177 := by norm_num1
private theorem base14369 : Nat.Prime 14369 := by norm_num1
private theorem base14831 : Nat.Prime 14831 := by norm_num1
private theorem base14923 : Nat.Prime 14923 := by norm_num1
private theorem base15971 : Nat.Prime 15971 := by norm_num1
private theorem base16603 : Nat.Prime 16603 := by norm_num1
private theorem base17033 : Nat.Prime 17033 := by norm_num1
private theorem base17837 : Nat.Prime 17837 := by norm_num1
private theorem base18353 : Nat.Prime 18353 := by norm_num1
private theorem base19441 : Nat.Prime 19441 := by norm_num1
private theorem base19531 : Nat.Prime 19531 := by norm_num1
private theorem base19681 : Nat.Prime 19681 := by norm_num1
private theorem base19927 : Nat.Prime 19927 := by norm_num1
private theorem base20051 : Nat.Prime 20051 := by norm_num1
private theorem base20753 : Nat.Prime 20753 := by norm_num1
private theorem base20947 : Nat.Prime 20947 := by norm_num1
private theorem base21089 : Nat.Prime 21089 := by norm_num1
private theorem base21191 : Nat.Prime 21191 := by norm_num1
private theorem base21559 : Nat.Prime 21559 := by norm_num1
private theorem base21871 : Nat.Prime 21871 := by norm_num1
private theorem base23227 : Nat.Prime 23227 := by norm_num1
private theorem base23333 : Nat.Prime 23333 := by norm_num1
private theorem base26113 : Nat.Prime 26113 := by norm_num1
private theorem base26203 : Nat.Prime 26203 := by norm_num1
private theorem base26407 : Nat.Prime 26407 := by norm_num1
private theorem base26713 : Nat.Prime 26713 := by norm_num1
private theorem base27407 : Nat.Prime 27407 := by norm_num1
private theorem base27509 : Nat.Prime 27509 := by norm_num1
private theorem base27953 : Nat.Prime 27953 := by norm_num1
private theorem base28393 : Nat.Prime 28393 := by norm_num1
private theorem base28621 : Nat.Prime 28621 := by norm_num1
private theorem base28859 : Nat.Prime 28859 := by norm_num1
private theorem base30197 : Nat.Prime 30197 := by norm_num1
private theorem base30971 : Nat.Prime 30971 := by norm_num1
private theorem base31573 : Nat.Prime 31573 := by norm_num1
private theorem base32887 : Nat.Prime 32887 := by norm_num1
private theorem base32971 : Nat.Prime 32971 := by norm_num1
private theorem base33359 : Nat.Prime 33359 := by norm_num1
private theorem base33547 : Nat.Prime 33547 := by norm_num1
private theorem base34511 : Nat.Prime 34511 := by norm_num1
private theorem base37537 : Nat.Prime 37537 := by norm_num1
private theorem base38069 : Nat.Prime 38069 := by norm_num1
private theorem base38993 : Nat.Prime 38993 := by norm_num1
private theorem base40343 : Nat.Prime 40343 := by norm_num1
private theorem base40459 : Nat.Prime 40459 := by norm_num1
private theorem base41761 : Nat.Prime 41761 := by norm_num1
private theorem base42457 : Nat.Prime 42457 := by norm_num1
private theorem base47093 : Nat.Prime 47093 := by norm_num1
private theorem base48817 : Nat.Prime 48817 := by norm_num1
private theorem base50227 : Nat.Prime 50227 := by norm_num1
private theorem base50287 : Nat.Prime 50287 := by norm_num1
private theorem base54629 : Nat.Prime 54629 := by norm_num1
private theorem base57943 : Nat.Prime 57943 := by norm_num1
private theorem base65537 : Nat.Prime 65537 := by norm_num1
private theorem base66067 : Nat.Prime 66067 := by norm_num1
private theorem base70687 : Nat.Prime 70687 := by norm_num1
private theorem base72493 : Nat.Prime 72493 := by norm_num1
private theorem base75479 : Nat.Prime 75479 := by norm_num1
private theorem base75541 : Nat.Prime 75541 := by norm_num1
private theorem base75653 : Nat.Prime 75653 := by norm_num1
private theorem base77249 : Nat.Prime 77249 := by norm_num1
private theorem base91771 : Nat.Prime 91771 := by norm_num1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness1 : Nat.Prime 2 := by
  exact base2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness2 : Nat.Prime 7 := by
  exact base7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness3 : Nat.Prime 79 := by
  exact base79

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness4 : Nat.Prime 61 := by
  exact base61

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness5 : Nat.Prime 0xbce94b := by
  exact A283450Pock.pock_of _ 90 2 24 [(911, 1), (151, 1)] ⟨base911, base151, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness6 : Nat.Prime 379 := by
  exact base379

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness7 : Nat.Prime 0x85835 := by
  exact A283450Pock.pock_of _ 28 2 20 [(0x4c4b, 1)] ⟨base19531, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness8 : Nat.Prime 0xcfe4ce401 := by
  exact A283450Pock.pock_of _ 0xb400 2 36 [(0xa321, 1), (29, 1)] ⟨base41761, base29, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness9 : Nat.Prime 0x1638b25f0d := by
  have h1 : Nat.Prime 0x188fc5 := A283450Pock.pock_of _ 36 2 21 [(733, 1), (61, 1)] ⟨base733, base61, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xe79c 2 37 [(0x188fc5, 1)] ⟨h1, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness10 : Nat.Prime 0xa85e4d61 := by
  exact A283450Pock.pock_of _ 5280 2 32 [(2801, 1), (191, 1)] ⟨base2801, base191, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness11 : Nat.Prime 0x80c2fb21daf24d2b04e4d1e83d469 := by
  have h1 : Nat.Prime 0x15a343 := A283450Pock.pock_of _ 50 2 21 [(359, 1), (79, 1)] ⟨base359, base79, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2b4687 := A283450Pock.pock_of _ 2 2 22 [(0x15a343, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x32098c19 := A283450Pock.pock_of _ 296 2 30 [(0x2b4687, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2717757389 := A283450Pock.pock_of _ 200 2 38 [(0x32098c19, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x114b20b55c5b5 := A283450Pock.pock_of _ 1812 2 49 [(0x2717757389, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x8eabcdd839f155 := A283450Pock.pock_of _ 132 2 56 [(0x114b20b55c5b5, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x196f3cd := A283450Pock.pock_of _ 308 2 25 [(661, 1), (131, 1)] ⟨base661, base131, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x91572f5e8 2 116 [(0x8eabcdd839f155, 1), (0x196f3cd, 1)] ⟨h6, h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness12 : Nat.Prime 0x48567e40f90296de7c1 := by
  have h1 : Nat.Prime 0xe37fd := A283450Pock.pock_of _ 228 2 20 [(67, 1), (61, 1)] ⟨base67, base61, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xdd8626c0 2 75 [(0xe37fd, 1), (3541, 1), (1741, 1)] ⟨h1, base3541, base1741, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness13 : Nat.Prime 0xf0889bca04d6d6f9997 := by
  have h1 : Nat.Prime 0x43f6b91 := A283450Pock.pock_of _ 1872 2 27 [(0x94b5, 1)] ⟨base38069, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xd66531 := A283450Pock.pock_of _ 528 2 24 [(89, 1), (23, 1), (13, 1)] ⟨base89, base23, base13, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x439d716 2 76 [(0x43f6b91, 1), (0xd66531, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness14 : Nat.Prime 0x8a2c16f4861 := by
  exact A283450Pock.pock_of _ 0x219a20 2 44 [(4733, 1), (911, 1)] ⟨base4733, base911, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness15 : Nat.Prime 0xc5834f7025a863ec7 := by
  have h1 : Nat.Prime 0x258a15 := A283450Pock.pock_of _ 60 2 22 [(313, 1), (131, 1)] ⟨base313, base131, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1cb3a206 2 68 [(0x258a15, 1), (911, 1), (211, 1)] ⟨h1, base911, base211, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness16 : Nat.Prime 0x1e39a5057d801 := by
  have h1 : Nat.Prime 0x29651 := A283450Pock.pock_of _ 16 2 18 [(0x2965, 1)] ⟨base10597, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x27d800 2 49 [(0x29651, 1), (1201, 1)] ⟨h1, base1201, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness17 : Nat.Prime 0x13d19f0c1c3fb760db003ff := by
  have h1 : Nat.Prime 0x9bb91 := A283450Pock.pock_of _ 560 2 20 [(67, 1), (17, 1)] ⟨base67, base17, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x137723 := A283450Pock.pock_of _ 2 2 21 [(0x9bb91, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5d72f3071 := A283450Pock.pock_of _ 0x4cd0 2 35 [(0x137723, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x9f2c248567652026ff01 := A283450Pock.pock_of _ 0x62df91700 2 80 [(0x5d72f3071, 1), (1129, 1)] ⟨h3, base1129, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 510 2 89 [(0x9f2c248567652026ff01, 1)] ⟨h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness18 : Nat.Prime 0x31cbf5100296c7e063ace17e768cc1 := by
  have h1 : Nat.Prime 0x2fa95b861 := A283450Pock.pock_of _ 0x4da0 2 34 [(383, 1), (41, 2)] ⟨base383, base41, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc2a6187 := A283450Pock.pock_of _ 270 2 28 [(1429, 1), (23, 2)] ⟨base1429, base23, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x15fc57f93d74540 2 118 [(0x2fa95b861, 1), (0xc2a6187, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness19 : Nat.Prime 0x3efe4e01d566f5e377 := by
  have h1 : Nat.Prime 0x1b0d5d := A283450Pock.pock_of _ 36 2 21 [(37, 1), (11, 3)] ⟨base37, base11, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x900fd := A283450Pock.pock_of _ 36 2 20 [(443, 1), (37, 1)] ⟨base443, base37, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x54e012df705f9c25 := A283450Pock.pock_of _ 0x593484 2 63 [(0x1b0d5d, 1), (0x900fd, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 190 2 70 [(0x54e012df705f9c25, 1)] ⟨h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness20 : Nat.Prime 0x16ccef7c100e9ee146a79bb305c1 := by
  have h1 : Nat.Prime 0x2adecec81 := A283450Pock.pock_of _ 0x13880 2 34 [(113, 1), (67, 1), (19, 1)] ⟨base113, base67, base19, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1bd849 := A283450Pock.pock_of _ 360 2 21 [(137, 1), (37, 1)] ⟨base137, base37, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x4b079a47440 2 109 [(0x2adecec81, 1), (0x1bd849, 1), (4271, 1)] ⟨h1, h2, base4271, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness21 : Nat.Prime 0x1b1f701d19c9dfcd9c165ad521050d402550a4b5df := by
  have h1 : Nat.Prime 0xd6d9b := A283450Pock.pock_of _ 42 2 20 [(911, 1), (23, 1)] ⟨base911, base23, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x22d69 := A283450Pock.pock_of _ 8 2 18 [(0x45ad, 1)] ⟨base17837, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xeb0c43769bbf := A283450Pock.pock_of _ 2058 2 48 [(0xd6d9b, 1), (0x22d69, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xa5e089 := A283450Pock.pock_of _ 360 2 24 [(0x75f5, 1)] ⟨base30197, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x82e32c1b := A283450Pock.pock_of _ 202 2 32 [(0xa5e089, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xd81448b012f := A283450Pock.pock_of _ 6762 2 44 [(0x82e32c1b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x22ff86dd5e40d4523fe 2 165 [(0xeb0c43769bbf, 1), (0xd81448b012f, 1)] ⟨h3, h6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness22 : Nat.Prime 0xba58e545582d31 := by
  have h1 : Nat.Prime 0xba43b7 := A283450Pock.pock_of _ 330 2 24 [(521, 1), (71, 1)] ⟨base521, base71, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xc6a50 2 56 [(0xba43b7, 1), (5281, 1)] ⟨h1, base5281, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness23 : Nat.Prime 0x5a5c2b83fc228c2781d2e0bc38ec841633c54ab0bfff4d43d5d7ff5daf := by
  have h1 : Nat.Prime 0x27ab6f5 := A283450Pock.pock_of _ 140 2 26 [(3761, 1), (79, 1)] ⟨base3761, base79, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x407694e3 := A283450Pock.pock_of _ 26 2 31 [(0x27ab6f5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x6aed65d := A283450Pock.pock_of _ 84 2 27 [(3637, 1), (367, 1)] ⟨base3637, base367, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3431c51 := A283450Pock.pock_of _ 4144 2 26 [(281, 1), (47, 1)] ⟨base281, base47, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x11a3a6c2dc8a14067c9afa9ead2283 := A283450Pock.pock_of _ 0x3369345ae 2 117 [(0x407694e3, 1), (0x6aed65d, 1), (0x3431c51, 1)] ⟨h2, h3, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x18294346d6edeaa2bc048204a246af70347b392c549 := A283Jac.step 0 4 0xa9bdebf1b98dc22d083ac172e77910f378a36832bf 0x15ea7332c1c387 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x15846b7e58e14b519586e605f8371d70fb173b178b920b5a13d := A283Jac.step 2 3 0x6427ae8a043ed858f85053bc2d766c0fe5f7d11b30d766af04 0xe3fc817a h6 (by decide +kernel)
  exact A283450Pock.pock_of _ 0x4330d346 2 231 [(0x15846b7e58e14b519586e605f8371d70fb173b178b920b5a13d, 1)] ⟨h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness24 : Nat.Prime 0x709eaada9c30219fe69182d11dcdfa2b01 := by
  have h1 : Nat.Prime 0x507811 := A283450Pock.pock_of _ 48 2 23 [(607, 1), (181, 1)] ⟨base607, base181, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x342379 := A283450Pock.pock_of _ 1848 2 22 [(43, 2)] ⟨base43, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x11ed2ee2d2c00c500 2 135 [(0x507811, 1), (0x342379, 1), (631, 1), (521, 1), (313, 1)] ⟨h1, h2, base631, base521, base313, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness25 : Nat.Prime 0x6765c793fa100785 := by
  have h1 : Nat.Prime 0x8f313b := A283450Pock.pock_of _ 250 2 24 [(0x92a1, 1)] ⟨base37537, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x7603138c 2 63 [(0x8f313b, 1), (401, 1)] ⟨h1, base401, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness26 : Nat.Prime 0x37132d55ab0eef06e3bad0eaa684a6d895af1 := by
  have h1 : Nat.Prime 0x342379 := A283450Pock.pock_of _ 1848 2 22 [(43, 2)] ⟨base43, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x237c13fbeaaa82c79 := A283450Pock.pock_of _ 0x822f198 2 66 [(0x342379, 1), (631, 1), (139, 1)] ⟨h1, base631, base139, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x10681f := A283450Pock.pock_of _ 90 3 21 [(919, 1), (13, 1)] ⟨base919, base13, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6270bb := A283450Pock.pock_of _ 6 2 23 [(0x10681f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xc26da9d16b3 := A283450Pock.pock_of _ 0x1f99f6 2 44 [(0x6270bb, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x20b288c7d0 2 146 [(0x237c13fbeaaa82c79, 1), (0xc26da9d16b3, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness27 : Nat.Prime 0xbb41c3ca789f := by
  exact A283450Pock.pock_of _ 0x12ae6 2 48 [(8209, 1), (757, 1), (433, 1)] ⟨base8209, base757, base433, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness28 : Nat.Prime 0x1566e2f8a878b4370ff62df13641 := by
  have h1 : Nat.Prime 0x1510996aa439 := A283450Pock.pock_of _ 0x14cb8 2 45 [(0x6ee9, 1), (157, 1), (61, 1)] ⟨base28393, base157, base61, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4fc9f3 := A283450Pock.pock_of _ 546 2 23 [(157, 1), (61, 1)] ⟨base157, base61, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x34282b0c6c0 2 109 [(0x1510996aa439, 1), (0x4fc9f3, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness29 : Nat.Prime 0x508b11559693cec698fac024e7e6ed74b444c75b672b1e96c7a9d10b1e13398fc1847e69f := by
  have h1 : Nat.Prime 0x1e35c1df := A283450Pock.pock_of _ 162 2 29 [(8863, 1), (353, 1)] ⟨base8863, base353, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x15832fca1835 := A283450Pock.pock_of _ 0xb64c 2 45 [(0x1e35c1df, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xd19b021 := A283450Pock.pock_of _ 96 2 28 [(5099, 1), (449, 1)] ⟨base5099, base449, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3466c085 := A283450Pock.pock_of _ 4 2 30 [(0xd19b021, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x13358aa2c139 := A283450Pock.pock_of _ 0x5dd8 2 45 [(0x3466c085, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x9af6a23b9e8ece356b814cf := A283450Pock.pock_of _ 6 2 92 [(0x15832fca1835, 1), (0x13358aa2c139, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x68cdbb418ae7dafa934d9e9a34193c2c743d3f41443 := A283Jac.step 0 4 0x2e03a5d9276e3060b994b56edff3a296a7a623e0a1f 0xad22caf99cd55ef9f694 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x8ed9eb6ca6456709eb279c619b9b480cad1edc3dfad53c9 := A283Jac.step 0 1 0x2ff5b1b10626edae6a46856d1a35a07f1e0bdf0169f46ea 0x15cf0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x19094747fb1638e9edee1f8b563977b78a3de1672a12c8d26560e5 := A283Jac.step 3 1 2 0x2cdde6a h8 (by decide +kernel)
  have h10 : Nat.Prime 0x9caff34142ae4cdb393ed31f57763e85ee690ccec0de041c62afebbc717 := A283Jac.step 1 0 0x292b747f499a8d62e82de3f49b49959ef9378b350ca1ccde2d4bfeb737e 0x64227c h9 (by decide +kernel)
  have h11 : Nat.Prime 0xaea6b0f5a0f1a1e1dee7766a3c0bbc3e356b5754b6970b7752e12aa14a53ff1e32edd := A283Jac.step 4 0 0x28aeec45b5d3ca50e4ac1e5e4c12e38fa7e7a89b6997015c170a4096401a189b66bf6 0x11d598c7934 h10 (by decide +kernel)
  exact A283Jac.step 3 4 0x1695491640dd894fd49f6a131c1f90465dc237d86c30c9480eb96cca63f696644258e681c 0x760f h11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness30 : Nat.Prime 0x77fffffe3 := by
  exact A283450Pock.pock_of _ 0x5136 2 35 [(331, 1), (151, 1), (31, 1)] ⟨base331, base151, base31, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness31 : Nat.Prime 0xcb59d4a5b473bae42d44677347bf3d := by
  have h1 : Nat.Prime 0x55bf745 := A283450Pock.pock_of _ 1788 2 27 [(0xc46f, 1)] ⟨base50287, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xb2da01 := A283450Pock.pock_of _ 1536 2 24 [(587, 1), (13, 1)] ⟨base587, base13, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1a667c95067af694103a6961 := A283450Pock.pock_of _ 0x70d111f69e0 2 93 [(0x55bf745, 1), (0xb2da01, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x7b3dcbc 2 120 [(0x1a667c95067af694103a6961, 1)] ⟨h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness32 : Nat.Prime 0x1fffffffe1 := by
  exact A283450Pock.pock_of _ 8160 2 37 [(0x10001, 1), (257, 1)] ⟨base65537, base257, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness33 : Nat.Prime 0x5060a75d827090468c37ffad88e16b6e81104dbb32900870ffb39ba005fe287b7ec7 := by
  have h1 : Nat.Prime 0x25cb43 := A283450Pock.pock_of _ 714 2 22 [(3469, 1)] ⟨base3469, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x8658882b := A283450Pock.pock_of _ 910 2 32 [(0x25cb43, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x10cb11057 := A283450Pock.pock_of _ 2 2 33 [(0x8658882b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x264f3ed46781 := A283450Pock.pock_of _ 9344 2 46 [(0x10cb11057, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x7936bccc0f7e2b := A283450Pock.pock_of _ 810 2 55 [(0x264f3ed46781, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2d7486cc85cf503 := A283450Pock.pock_of _ 6 2 58 [(0x7936bccc0f7e2b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x110bb28cb22dbe13 := A283450Pock.pock_of _ 6 2 61 [(0x2d7486cc85cf503, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x23d91ff8f4f3838220cad := A283450Pock.pock_of _ 0x21a624 2 82 [(0x110bb28cb22dbe13, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0xa42043f1c0fa2547f6428ced1 := A283450Pock.pock_of _ 0x49410 2 100 [(0x23d91ff8f4f3838220cad, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x36c268ed98d97753e07a4517a947b715f95 := A283Jac.step 0 1 0xff08fd2a07a170b01fc6ec7c8f2cc12679 0x5569978221 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x232b6e7a113a33569be019047265325e4c7ea87 := A283Jac.step 0 4 0x23db94678b89a5726065ecd6797606fd8b3dde 0xa46b h10 (by decide +kernel)
  exact A283450Pock.pock_of _ 0x249118332fe68014f6e01a757ade8a 2 271 [(0x232b6e7a113a33569be019047265325e4c7ea87, 1)] ⟨h11, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness34 : Nat.Prime 0x682a864a8e1b22974b9d188841c02f50d17c6c36ee86fd9eee191ba9e3e01 := by
  have h1 : Nat.Prime 0x310cd := A283450Pock.pock_of _ 4 2 18 [(0xc433, 1)] ⟨base50227, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1018345 := A283450Pock.pock_of _ 84 2 25 [(0x310cd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x690ebe98a3c1 := A283450Pock.pock_of _ 0x6870c0 2 47 [(0x1018345, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x297da698f93 := A283450Pock.pock_of _ 0x1c43a 2 42 [(8147, 1), (3023, 1)] ⟨base8147, base3023, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x230995 := A283450Pock.pock_of _ 12 2 22 [(1069, 1), (179, 1)] ⟨base1069, base179, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x32b702977d := A283450Pock.pock_of _ 0x1728c 2 38 [(0x230995, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1ee1899f0e6e5978f8c23381f85200 2 243 [(0x690ebe98a3c1, 1), (0x297da698f93, 1), (0x32b702977d, 1)] ⟨h3, h4, h6, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness35 : Nat.Prime 0x43ab1a75766870a551025e9f2d800c12e8f2cbed82d32ede54c81073f3c30bcd3978571 := by
  have h1 : Nat.Prime 0xfef0d1 := A283450Pock.pock_of _ 48 2 24 [(3911, 1), (89, 1)] ⟨base3911, base89, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x17c1fa85ff5 := A283450Pock.pock_of _ 0x17db4 2 41 [(0xfef0d1, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x346f1de9bc7b91 := A283450Pock.pock_of _ 9040 2 54 [(0x17c1fa85ff5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x965ba2f46b060b20d2b := A283450Pock.pock_of _ 0x2de18a 2 76 [(0x346f1de9bc7b91, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x84d65c6e96f05b217fba6395185 := A283450Pock.pock_of _ 0xe22b5a8c 2 108 [(0x965ba2f46b060b20d2b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x6f00c41120dec34005803fcf007b63b95 := A283Jac.step 4 3 0xab98d2107b0d2e00c520ffe27a7f1543 0xd5ebe8 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x2065b55859c84f1490227328a929c1eb6c658121 := A283Jac.step 1 3 0xa235d39d14a1b19e4dcec354083e19585771232 0x4ab7510 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x5f97599551d951a5725046f26f9c28dad6d4dfe94b25 := A283Jac.step 3 1 2 0x2f35a h7 (by decide +kernel)
  have h9 : Nat.Prime 0x896990c6a5a8655dd45365d3a15122e94defc9bd30b8b := A283Jac.step 2 1 0x40020bc6e02945a6ed9e96805e37e349c67fdb3c8c9ca 23 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x26d8bba4bbdd3348a7e2cf70776b83be52287156b4645650f35286d7 := A283Jac.step 1 0 0x1bf514a18869f7360555ca8b8533d37429f1419e203bb7b34101dc8 0x485f17c11be h9 (by decide +kernel)
  have h11 : Nat.Prime 0x78995889aa38f6f5cf33617e66bd05f12271f2ff63126672da1cbabc0e43 := A283Jac.step 1 1 0x242d7f0b31dbd345f3fa64970342f3932d9a5106005ca4020299c0ab4c22 0x31ac0 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x19cffa463f11ff43aea0244ef8e757252b0ae3aa330af7cc792d8f2b269a4075 := A283Jac.step 2 0 0x81aa5ab7a408cb76365ac0e3e4e45a76605c0c8b80f2018c19ca14f608d74f8 0x36cb h11 (by decide +kernel)
  have h13 : Nat.Prime 0x19cffa463f11ff43aea0244ef8e7572525d5bd38cb2766dd613b388c0eb4024441 := A283Jac.step 1 2 0x8f5e8ba423aa2759d92ae231c4ca33d93215aa2ad13e2d429e0f8006af9f4c8de 256 h12 (by decide +kernel)
  exact A283Jac.step 1 0 0x11a736372facbdad34586f2af57350c561bb2fe97ea50dfac77a1b7201b38ecaf82cd8a 0x29f1d8 h13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness36 : Nat.Prime 0x4afcc1eba07ff541 := by
  have h1 : Nat.Prime 0x81919 := A283450Pock.pock_of _ 8 2 20 [(13, 1), (7, 1), (3, 6)] ⟨base13, base7, base3, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xafb5040 2 63 [(0x81919, 1), (757, 1), (73, 1)] ⟨h1, base757, base73, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness37 : Nat.Prime 0x2b986cf313b476609078f877c6c1fb4899d586cc43119241101cd3c8b754c0c88fb := by
  have h1 : Nat.Prime 0x9809f5 := A283450Pock.pock_of _ 660 2 24 [(487, 1), (31, 1)] ⟨base487, base31, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1b18c64a3 := A283450Pock.pock_of _ 730 2 33 [(0x9809f5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xc9833bd := A283450Pock.pock_of _ 0x2854 2 28 [(211, 1), (97, 1)] ⟨base211, base97, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xd7f5f7eebcfb0e10f := A283450Pock.pock_of _ 162 2 68 [(0x1b18c64a3, 1), (0xc9833bd, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x21be6ebd4d873a32a59 := A283450Pock.pock_of _ 40 2 74 [(0xd7f5f7eebcfb0e10f, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x131ece721a51cf814a319a0c01 := A283450Pock.pock_of _ 0x910ec00 2 101 [(0x21be6ebd4d873a32a59, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x198c2ec45c5d1d1b9dd3553315d98da9e0f := A283Jac.step 0 1 0x14a80596faf1f3420aefeaf7525bec01be 0x1560dc0dac h6 (by decide +kernel)
  have h8 : Nat.Prime 0x3a06cdd70a3b36a16aab462752e2554e5ba92414c5d5fc3 := A283Jac.step 1 1 0x2b1c91fc9496f158febfce93ea93fcbb68014f3caff434 0x24574ca3800a9 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x706ff392391bd2a867437771608b59aa2fb41475796c150f131f24ab141a9 := A283Jac.step 3 0 0x237b3dbc760eab8f6b15d952ad68c4aad5e4acee03c431b938870a65dce01 0x1f00c36deca7000 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1df9d8afbbb9aae96587bc97f9fd26a8440529c6ad128322dd4d1a6031b58fc7 := A283Jac.step 0 1 0x130b2df97aaec3b705e8123d05c3f5df3bd22695c37943fb0d063dbb1e30a2c 1092 h9 (by decide +kernel)
  exact A283Jac.step 2 2 0xe1174e7b5d805f29c2207cb8769dd407b85d6f72a578ddeef7e75fd70316b71701 5957 h10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness38 : Nat.Prime 0x7aa48ac78f536d4c1fe958ece5265294d118463946385ed1ce0476113861 := by
  have h1 : Nat.Prime 0x8d623 := A283450Pock.pock_of _ 242 2 20 [(2393, 1)] ⟨base2393, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x9155f6a79 := A283450Pock.pock_of _ 0x10728 2 36 [(0x8d623, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5ad5ba28bb := A283450Pock.pock_of _ 10 2 39 [(0x9155f6a79, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xe00ada317 := A283450Pock.pock_of _ 0x2d42 2 36 [(2473, 1), (2099, 1)] ⟨base2473, base2099, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x5c8d8995efebb56d388b8e5b1 := A283450Pock.pock_of _ 0x12a0c70 2 99 [(0x5ad5ba28bb, 1), (0xe00ada317, 1)] ⟨h3, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x3abb7d1 := A283450Pock.pock_of _ 80 2 26 [(3067, 1), (251, 1)] ⟨base3067, base251, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x548c5 := A283450Pock.pock_of _ 12 2 19 [(0x70bb, 1)] ⟨base28859, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xf90ef2dc343be31 := A283450Pock.pock_of _ 0xcd70 2 60 [(0x3abb7d1, 1), (0x548c5, 1)] ⟨h6, h7, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x15caed3348bee3a79e460 2 239 [(0x5c8d8995efebb56d388b8e5b1, 1), (0xf90ef2dc343be31, 1)] ⟨h5, h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness39 : Nat.Prime 0x126ba1ba701e30d3b0880a56758f2c1f500f := by
  have h1 : Nat.Prime 0xbc435065 := A283450Pock.pock_of _ 0x6aa4 2 32 [(911, 1), (127, 1)] ⟨base911, base127, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1f0089d := A283450Pock.pock_of _ 780 2 25 [(587, 1), (71, 1)] ⟨base587, base71, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7535b := A283450Pock.pock_of _ 390 2 19 [(1231, 1)] ⟨base1231, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1c3c08aaa159e3a2a 2 141 [(0xbc435065, 1), (0x1f0089d, 1), (0x7535b, 1)] ⟨h1, h2, h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness40 : Nat.Prime 0x414c7f78a44a2fea71f6689a72d6c6057a47f8f9136619fd8cafce3d44caf332caaa9b57061161d73e98adf01 := by
  have h1 : Nat.Prime 0x1dea5 := A283450Pock.pock_of _ 12 2 17 [(0x27e3, 1)] ⟨base10211, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x12b273 := A283450Pock.pock_of _ 10 2 21 [(0x1dea5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2564e7 := A283450Pock.pock_of _ 2 2 22 [(0x12b273, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x36a1697b := A283450Pock.pock_of _ 374 2 30 [(0x2564e7, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x4304c5 := A283450Pock.pock_of _ 12 2 23 [(641, 1), (571, 1)] ⟨base641, base571, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x275478b664010b41 := A283450Pock.pock_of _ 704 2 62 [(0x36a1697b, 1), (0x4304c5, 1)] ⟨h4, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x119b2f13108711336d1295b3a9 := A283450Pock.pock_of _ 0x72996711a8 2 101 [(0x275478b664010b41, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x2cef9 := A283450Pock.pock_of _ 24 2 18 [(7669, 1)] ⟨base7669, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0xb12164ded641 := A283450Pock.pock_of _ 0x2d3c0 2 48 [(0x2cef9, 1), (5711, 1)] ⟨h8, base5711, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x6bd13 := A283450Pock.pock_of _ 534 2 19 [(827, 1)] ⟨base827, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x4362be1 := A283450Pock.pock_of _ 160 2 27 [(0x6bd13, 1)] ⟨h10, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x4d5171 := A283450Pock.pock_of _ 240 2 23 [(491, 1), (43, 1)] ⟨base491, base43, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x436ca9fc3d63629112f37770b4dc84b3c63f5700 2 355 [(0x119b2f13108711336d1295b3a9, 1), (0xb12164ded641, 1), (0x4362be1, 1), (0x4d5171, 1)] ⟨h7, h9, h11, h12, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness41 : Nat.Prime 0x249dfe0a5318f681d9dde739b001c0a995f656af858c49bb94fe841cd148697a4ca27fae7977276e8f := by
  have h1 : Nat.Prime 0x5e133 := A283450Pock.pock_of _ 110 2 19 [(113, 1), (31, 1)] ⟨base113, base31, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x2f0999 := A283450Pock.pock_of _ 8 2 22 [(0x5e133, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x502c25cd67 := A283450Pock.pock_of _ 0x1b456 2 39 [(0x2f0999, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3c211c5a0d5 := A283450Pock.pock_of _ 12 2 42 [(0x502c25cd67, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x22caa8879af3eb := A283450Pock.pock_of _ 2370 2 54 [(0x3c211c5a0d5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xdda9a67bd9c41c093a7c5 := A283450Pock.pock_of _ 0x65f03a4c 2 84 [(0x22caa8879af3eb, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x225af18c1fcc7f9734704f1637b4235 := A283Jac.step 5 4 0x1e9608277c044e3fa2b179daf8a737 0x27ad598ca2 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x5ea509ef469a1e7f39fd66adc10880e231 := A283Jac.step 0 2 0x1525ac311dc02c4d7bcae1e4ae2eba4494 0x2c14 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4a59cb5c10e100536f010657ec85d6d087142d1 := A283Jac.step 6 2 0x8b0483fe735b3f87cfaaa844290a8265b812ef 0xc91ba h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1eb36d0b44ccc5e6d4a8ec940e1f00880740cfb311bc15f := A283Jac.step 1 0 0xabfaf5e6dce2543c80c2987676f115a1d42aeaee51e8ce 0x69b5189c h9 (by decide +kernel)
  have h11 : Nat.Prime 0x15cb92ad9f164c60e840d3967a9aff163a63bc466b94713a76115b5 := A283Jac.step 0 1 0x7cbb3f6e48402a0f860eecc24d0e56ce3b6e8b23cfc81f47abd47 0xb5bd6503 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x77887870347e4ae379c3886d486a6673494ae892ae6ccaf4e68ac8f1d := A283Jac.step 0 3 0x1f1cec9af1f4543cce3c3b346bc575db56fd1debf6fa417f94b5cd5bf 1404 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x5e94ebcc48892e219e08c7a2f89cb0666493040aa619315290ff7e3e3b7e5 := A283Jac.step 0 2 0x44140c1df05036e1aac13d6c92da67c64436b075c77b711cb5dd803f6e20 0xca90 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x23c057dee10742c30173e763f33c0670f2859fcece87d1a4482fffc81282a6daa51 := A283Jac.step 5 2 0x11546a0dbd87f3e4b2f7db870bcfb5867449e158cd5ca2ad20909c36bd048121ca0 0x60c43a h13 (by decide +kernel)
  have h15 : Nat.Prime 0x36eb36fb1f2c674e0dfb4b324963f4e5009765285eb2b70b6d99572e3ab905bde7911f := A283Jac.step 1 0 0x393594d0f2e87724ce784b32250091f5bdf4445bd759ed113a627c9c63e387c57d075 6292 h14 (by decide +kernel)
  exact A283Jac.step 3 0 0x11f59d3bd8584fa19f496d1ce9b858346b9f2f6b175d62c1708247871d4a6b9458053c0714ed4acb42 0xaab02dc5bad5 h15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness42 : Nat.Prime 0xa7ffffffffd7 := by
  exact A283450Pock.pock_of _ 0xc271e 2 48 [(5419, 1), (337, 1), (127, 1)] ⟨base5419, base337, base127, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness43 : Nat.Prime 0x57d57b0a390683abc4ee14106df521c0e6bbe15abf27ce0bdb5b2cb := by
  have h1 : Nat.Prime 0x32d01 := A283450Pock.pock_of _ 256 2 18 [(271, 1), (3, 1)] ⟨base271, base3, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x761995301 := A283450Pock.pock_of _ 0x25300 2 35 [(0x32d01, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7dc9ab2f88bb023 := A283450Pock.pock_of _ 0x110aa22 2 59 [(0x761995301, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6a2228701b5dc9d89 := A283450Pock.pock_of _ 216 2 67 [(0x7dc9ab2f88bb023, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xab0ecad6d0253b83d43d65cb := A283450Pock.pock_of _ 0x19c99efa 2 96 [(0x6a2228701b5dc9d89, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x357022f997c02bbdebee11b21413de0b := A283Jac.step 1 0 0x8ccdf7a256e748ba424c01b645f256f 0x4ff94952 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x3edf103f270365baaaf014d20b92a70a820af := A283Jac.step 0 1 0x1de228c51ce9102c466b49cacd98c6abe2c47 0x12d30f h6 (by decide +kernel)
  have h8 : Nat.Prime 0xb7b33602a16fd575c691970431f0c1c16445347c31 := A283Jac.step 0 3 0x16441b31d273e79a7aa2a1c9fc4db25c35a55ce6f2 0x2ebfdc h7 (by decide +kernel)
  have h9 : Nat.Prime 0x10ff51e0faeb50bf0d70b576636e549e3e4a79befd5d0ac1a1 := A283Jac.step 0 2 0x3f0429ecb6635ac7c45102910e0e6a329471acbfe4b1e92d4 0x17afe545 h8 (by decide +kernel)
  exact A283Jac.step 0 2 0x262db299a86e442f89ff84c4b224ca6535edcfaf947f62720eccbf1 0x52ae1d h9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness44 : Nat.Prime 0x92ceb6e67d48833ab41 := by
  have h1 : Nat.Prime 0x8b45d := A283450Pock.pock_of _ 220 2 20 [(2593, 1)] ⟨base2593, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xd5b603c0 2 76 [(0x8b45d, 1), (5501, 1), (3851, 1)] ⟨h1, base5501, base3851, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness45 : Nat.Prime 0xe26a31b4fb7ebdc6aa81a441fe3c2796f := by
  have h1 : Nat.Prime 0x52d90ec1 := A283450Pock.pock_of _ 1600 2 31 [(443, 1), (53, 1), (37, 1)] ⟨base443, base53, base37, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1d204f2fdb := A283450Pock.pock_of _ 90 2 37 [(0x52d90ec1, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x564c1f := A283450Pock.pock_of _ 2 2 23 [(431, 1), (3, 8)] ⟨base431, base3, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x5b0448b3 := A283450Pock.pock_of _ 270 2 31 [(0x564c1f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x15dd5017f6366ffae 2 132 [(0x1d204f2fdb, 1), (0x5b0448b3, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness46 : Nat.Prime 0xa9c0f6e1f9780aa86603395bb9cdbd6fe5614913e032933e104d5abb7824515cdfe8ad8a71e1 := by
  have h1 : Nat.Prime 0x81935 := A283450Pock.pock_of _ 140 2 20 [(223, 1), (17, 1)] ⟨base223, base17, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x6cb71f4a043 := A283450Pock.pock_of _ 0x45de 2 43 [(0x81935, 1), (787, 1)] ⟨h1, base787, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x10d0ef := A283450Pock.pock_of _ 78 2 21 [(199, 1), (71, 1)] ⟨base199, base71, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4fc50a1c156e0f1ac45fc42421 := A283450Pock.pock_of _ 0xb2b91a3ca0 2 103 [(0x6cb71f4a043, 1), (0x10d0ef, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xdcebc63 := A283450Pock.pock_of _ 50 2 28 [(2297, 1), (2017, 1)] ⟨base2297, base2017, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x11426b7bd := A283450Pock.pock_of _ 20 2 33 [(0xdcebc63, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xda0621030d7da5b := A283450Pock.pock_of _ 0xca1d462 2 60 [(0x11426b7bd, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x27fac02d3f456c4962ddf97104fd3051c7a0 2 304 [(0x4fc50a1c156e0f1ac45fc42421, 1), (0xda0621030d7da5b, 1)] ⟨h4, h7, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness47 : Nat.Prime 0x47ae545880034cd7db36f6ac46cca83cf08b8002b0097538783f8870568c78ae9c7433666d1299a56be98c3279f226e1a89c0e047b1dd13981e66bc16fa1736cd9e75cc7c1b19 := by
  have h1 : Nat.Prime 0x1d35d34eb835 := A283450Pock.pock_of _ 0x7124 2 45 [(0x9e0b, 1), (0x6b0f, 1)] ⟨base40459, base27407, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x19d61691230d0d1ac135 := A283450Pock.pock_of _ 0xe26e2ae4 2 77 [(0x1d35d34eb835, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1d10d963476eaebe195bb := A283450Pock.pock_of _ 18 2 81 [(0x19d61691230d0d1ac135, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2c11d21a4b77542fdc049e015577802a5 := A283Jac.step 0 1 0x15c7dd839126aeb7aaeb7a11a032809c8 0x18425ba9ffa81 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x130bdc47350e31594d79f334d05036cf1a20d91ed61d := A283Jac.step 2 1 0x33be8815bf5b8adfc12d9767aefb378cad443a87535 0x6ea3d4ea892 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x79ebf62bd132250cb3f719ecb34a9eced3d4a0d33a8c0905f3eced := A283Jac.step 6 2 0x348c7c135d809b83cde15a19f605cb0a37c76bc73128a1129dcf40 0x666bd2809b3 h5 (by decide +kernel)
  have h7 : Nat.Prime 0xbe6f8b75d8b4eed6a368c9c232db7c5892494cbd7dcaa4c55ae3df990d := A283Jac.step 0 1 0x34821f7286704703101c295e5087219935e287816cff2fe0fc54ab1c3e 0x18fdc h6 (by decide +kernel)
  have h8 : Nat.Prime 0xbf974accee6a109192a413656a8a7afc3eedce2771741b7b1a6f6338fde8bfcd21d9 := A283Jac.step 0 4 0x353e651489ac33d9c6c73aebfa19da99d9599348096cf53740950017be3c409a258c 0x1018d91aa3b h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3fe3ab538529597ef029fdca3515a671e4b90f05faa3ccc50a2bfb9d8f64324917b31cb5c45 := A283Jac.step 0 1 0x187052da9cc4c84864afb3b87e14996686139f27f6972e6975604da1e16ae0677e9f91e83e8 0x555e1d5 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1e62b8bbde37448bc4f2eeddbba8096d8745e553e69edb6fc48126f7a4a0fbc5d92d53c805052014db04d := A283Jac.step 4 7 0x7be5e24d35dbe5c8d176e6439f5fd1774ec3e72cfe0b54fdeedeea009c5c18b20c97fca2a43235d4a4b2 0x79c0c85c48 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x263e6b3d68a1f4f3315ee4fe7423d060332da8f2b82d3f7f04329f798abc2882b53b8d7f6d5942df0940ebe3b0be5ff089 := A283Jac.step 0 2 0x130dd8fe757dda616711172b4375c03f356cdc7094bb8dd64d88e593752f062040f8e0dcecb4bfac7360440942588e1be8 0x142349e9d251ff h10 (by decide +kernel)
  have h12 : Nat.Prime 0x560c714a2b6c67232f15833c855094d87326bc221e65ceddcd78f8e596e55c4cf7fcb82bb93dfce4c0e0c443b4e44774829 := A283Jac.step 2 2 0x2533ee922b13cd65ba34438e2325b95de55476da1e8c0fd8f5376cd23f13e83fa8ed2ca840bb4c587cc4cbda0156c69629f 36 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3e49691b56b3a1bc5c4c38654858782ce2f728af2964c052270556c45731066879424b543d5e38503d53bcf214d52a6c61c44f71155e92c8793 := A283Jac.step 1 0 0x1e7d2f71c5caa9e5817fc28342fe22ae778d627b3e1b5fe3b0469776766335140fa35a609343c3be7eb923b305a44b811fd0bf9a4f8959d4065 0xb94e990e3c7ecebc h12 (by decide +kernel)
  have h14 : Nat.Prime 0x691be15e224f20eddbc09f2aea154acbbf0114a795da048aa1d9026b5212851f911f99cf6daf6084939fd71a369c5cba2a94684f9d6221f92f7d := A283Jac.step 0 4 0x32af68bea4c38387f0d4061037b661d6af6f00bdb97276f208ac07ead75d88463f2887d9a18ceccd315f393b16fb3dbc92c6fc1ecacc13060f47 27 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x74a41d50ddd052877daa9c36d448def1d6d685f35709c47ca0a4f6bc55eaccc00fee8e566b3b5e605d31110ccd16af0a74a9abbdba30a26ad9f66076fb7 := A283Jac.step 3 0 0x183ad2ad9d6940ed884bb06a857c3eb007d403ba52869a088208c7d68a11ec7c993802b2d1259fac5ecb6c3ea1850c7e11471029c800aa691ba4caeb4fa 0x11c165ec h14 (by decide +kernel)
  have h16 : Nat.Prime 0x400b1ffff23238c2fff8cb310ef5c8dcecc1734d805ecf8892316e213413a50a45c811206f0e653c1a0f3e4708c5c6c3ad832c002afc9b5ab6a7a6f1f079cebe89ae9 := A283Jac.step 0 4 0x18665a1e2c88db9ca39a3282348b65aa358dd4e3d572e950de39d9b138fe99a39d454b4c779719aed3ee68149a6e7ea464ba678c49217e44b09c047530cba7383a7f3 0x8c8f7b8d8d h15 (by decide +kernel)
  exact A283Jac.step 0 1 0x1c2d8e862ef30ce3d50e40108d78901281fc01d431455e6974159ddbbdfb449a1342119bcdfc1c0647cfd2d64f8e680a523e9ed910ad71b6d32e4bd0f90e079aefa36558029f9 0x11e8782d4 h16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness48 : Nat.Prime 0x4ca850bc674026454ee740d5238811b1074a6fe50dbfa7e1fa8c71d48de8ee966ca715401 := by
  have h1 : Nat.Prime 0x2b8e567 := A283450Pock.pock_of _ 494 2 26 [(1567, 1), (59, 1)] ⟨base1567, base59, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1055606b := A283450Pock.pock_of _ 6 2 29 [(0x2b8e567, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x86ca7 := A283450Pock.pock_of _ 114 2 20 [(167, 1), (29, 1)] ⟨base167, base29, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x16272d2910e4f00b1 := A283450Pock.pock_of _ 0x29370 2 65 [(0x1055606b, 1), (0x86ca7, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2de2be87 := A283450Pock.pock_of _ 0x5456 2 30 [(197, 1), (181, 1)] ⟨base197, base181, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x226a0ee541 := A283450Pock.pock_of _ 192 2 38 [(0x2de2be87, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x55c491f1 := A283450Pock.pock_of _ 432 2 31 [(2237, 1), (1489, 1)] ⟨base2237, base1489, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x9089b7 := A283450Pock.pock_of _ 194 2 24 [(311, 1), (157, 1)] ⟨base311, base157, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x1b19d251 := A283450Pock.pock_of _ 48 2 29 [(0x9089b7, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x2d5c34be099441291cdda2a77b6219400 2 291 [(0x16272d2910e4f00b1, 1), (0x226a0ee541, 1), (0x55c491f1, 1), (0x1b19d251, 1)] ⟨h4, h6, h7, h9, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness49 : Nat.Prime 0x8ecb5e9214582c00e51d9026defc8b6420c9332000117f327d9b5cd01daafcc3ee7ae922800365c5c783ff68411ea4b8cc5e25 := by
  have h1 : Nat.Prime 0x1333d5f := A283450Pock.pock_of _ 42 2 25 [(3449, 1), (139, 1)] ⟨base3449, base139, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x48026245 := A283450Pock.pock_of _ 60 2 31 [(0x1333d5f, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x6af88a5768e7897 := A283450Pock.pock_of _ 0x17c4aa9e 2 59 [(0x48026245, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3baec32224e58fa051cbb31d := A283450Pock.pock_of _ 0x8ed4c0d44 2 94 [(0x6af88a5768e7897, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x27e39b537515e9208f64098caa264fc5 := A283Jac.step 0 5 0xba0f60f1ccbec7cb088e101ee34a521 0xab192ed3 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x5989448634b04e68b2bb180ff29c426d349 := A283Jac.step 13 1 0xd697ef0f05bdf4628209e94783128a9611 9194 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x14176f62657eb7f83a6c6afa562983f363f12d3 := A283Jac.step 1 1 0xa0ad986205e7b5ba49313d907c7ba0cbc33bcc 0x3972 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xcc4bd2539538625096d06d205fe0533196e70dca7c37cbd := A283Jac.step 2 0 0x6555851d1f3e2a6334f800f1c33f5d46fecb5671951949c 0xa2b138c99 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x25f7368b1cf6dc4ddd41e912f2a6d4adfb1f27322471fd1494849a581 := A283Jac.step 0 3 0xccfa190321b6c674ff4337dee7370a50b4cbb0fec3d8acbc919f7097 0x2f92fa395b h8 (by decide +kernel)
  have h10 : Nat.Prime 0xc033842042a1bb4a301dabefec6c97d20f69e9618c6f2ca4f5522cde0b1 := A283Jac.step 1 2 0x281235edbb785b485276ebc31c4fc61547cb89c4cb773abbd1fd3e79338 1296 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xba5d339201ab83db9d95c77d7c2da0353d24d9fdb771c0e4671ff3ee60fecb921d := A283Jac.step 2 1 0x310419b21693c0112b3db96241037582374dfac02b1a215cdc5a708bd837634249 0xf839aaa h10 (by decide +kernel)
  have h12 : Nat.Prime 0x34e7da2bd299caea0cd0d08b56f77517da75a31f273b7d9038651935295f4202e36396b77d95 := A283Jac.step 0 2 0x3c8f110ef6fe06d29e248b96634ac1eff75583e96988c273d66d98f567001bbced448daf127 0x48ac95cb1d h11 (by decide +kernel)
  have h13 : Nat.Prime 0x45704e598469da5330d211b6e224c9af4eba65e6da5a5c7bc48e022db0ec70f3b670c76f8c0a3 := A283Jac.step 0 1 0xf4189502444743539f8354d6f22ea1b8f13377e2ce383ff5dc0cbdb06c9e33d194d7764ac022 21 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2fbd35dd8b08c61931906c2dbb794aa8862026197a60a37373d874206d259d60aead96b14d5b7d := A283Jac.step 1 0 0x294b001894d34b38c2aa7e865012689f68e45c98cc8ddbc82069f9b346de511e8012bde569886 11 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1b3bab667547f40037a82d7317546aa355676c19efd878b5b61b40779587dbdcd1d9904bf88e34253fff52651 := A283Jac.step 3 1 2 0x920970c3634 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x6d76d7f2d56a37c4dfb6feaf9cc650a28648b58441111cfe30c19dfe3c166bc55ef359c2e2cc84423382a763b539 := A283Jac.step 0 1 0x315fb66317cbf3aeeb9934b0ad560050081e04228a1b224bd46506e640e6082edb55ad17f1a5d4142e6ed4e1e93b 0x4050 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x10cca1b6d5378cb4cfa9200492b44ca25e35c9c78789967e691e8aba2f1925b309168db642b58fc057710f933209d1e0edad := A283Jac.step 7 0 0x11dac5d8da2a27ee5c2ec3ec88c4117f82c26906f7628fb153568d53c570716170d320dd22fbd5792f6decb6d79987a985d 0x2749baec h16 (by decide +kernel)
  exact A283Jac.step 1 2 0x4238e8a325ce18d1745cd343ac6ee8cb5641cce8e4d12ae080f2b1931c9a92e2da0b071709442d737b2848698ec4f014d85471 2176 h17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness50 : Nat.Prime 0x35748e292afa601a1ca924116635b31 := by
  have h1 : Nat.Prime 0x311cf := A283450Pock.pock_of _ 14 2 18 [(0x3821, 1)] ⟨base14369, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xbad3a826d := A283450Pock.pock_of _ 900 2 36 [(0x311cf, 1), (277, 1)] ⟨h1, base277, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x8f313b := A283450Pock.pock_of _ 250 2 24 [(0x92a1, 1)] ⟨base37537, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x11a27ff745e810 2 122 [(0xbad3a826d, 1), (0x8f313b, 1), (1901, 1)] ⟨h2, h3, base1901, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness51 : Nat.Prime 0x14c737c7d1494be5da1b93caa65b829e2cc78339d687a8cf22ce35fd42c6ddcfbfdab04a7774ce268118cc387b6f := by
  have h1 : Nat.Prime 0x1be8a23 := A283450Pock.pock_of _ 414 2 25 [(0x1141f, 1)] ⟨base70687, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xae6df5ad := A283450Pock.pock_of _ 100 2 32 [(0x1be8a23, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x362b25cb399 := A283450Pock.pock_of _ 1272 2 42 [(0xae6df5ad, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1e7cecf78fd7f261 := A283450Pock.pock_of _ 0x90160 2 61 [(0x362b25cb399, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xe59618fba5fdd8fac7fe3481b := A283450Pock.pock_of _ 0x787c75525a 2 100 [(0x1e7cecf78fd7f261, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x115417c1dd7100ee8f9ef1c86b7670b := A283Jac.step 1 1 0x7615801de8194dbcfde808469a6209 0x135276 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x2cfbc9399c684b43d68e7e5ad2a65de70e127 := A283Jac.step 1 1 0x7c9d271da62933d55516d02f352d81adb021 0x2988edd h6 (by decide +kernel)
  have h8 : Nat.Prime 0xd80198d5f54e4b122362a8ccbbdb8c5e55ba6e8eb := A283Jac.step 0 3 0x546c0328a7563de9a03f130258acbfaa2d5d91d36 0x4cd49 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x92dd0cc151d84cb2d615e7eb3811c245c179fd6f0f9890b63 := A283Jac.step 1 0 0x449bf4aa7265d37e6f43d365af9ae75555243382af36e65fd 0xae0e2df8 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1e8d610d918ad3840f1dd19f0a95d1e1fb16a8799ce0b4b66c76f69577 := A283Jac.step 1 5 0x38b4710b0fb3776820c4ffc47c4479fe0e1b88d4e4f8697bd7c136bb4 0x3541912d8 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x19aaa5587614b05120f2fce9abd47ca13e8b0fed281122949d81191d8aa41b1 := A283Jac.step 3 1 0xb42290f1ac4944408e794324a6eb4958b85f4337c072ef9b7fe0bcc0824f66 0xd7100 h10 (by decide +kernel)
  have h12 : Nat.Prime 0xa60b12e8e6e49722d747f2672cbc00c2a3f4a1a144002f070c9bb73980436f36e5 := A283Jac.step 2 6 0x46f39503b3ce915dcadf095621756d5ce503f5dc5093b1e0b64a4c2e9515dd8986 0x6782 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x132d4d6a1812ac988d1f1635fc81a2927acfe18f8aeec9abd49c0897c0275d7941a1381 := A283Jac.step 1 2 0x9409b52efac0155d5004220a75d57925df3c009f2008f5961e3370c400d5f63f65cba6 0x1d910 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x9e5e7eefc80d3799506c594c95e610b1ec77ff59ef5312105a21422312db522cefeb3af2519 := A283Jac.step 1 2 0x25ace96a1dd713a67414d5efc447b9206dfd1daffd868c53c52ea7ba5f3ce78df2befea658a 0x84220 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x27e86be5a7a9f88774ce19a278826b198cfdf37e2f51351bf319703382bac2aa0d4bdb1c1381a52734b82e5 := A283Jac.step 2 1 0x11adb83fa50067a4ec33defad5e9cc17e4ae3b12e1f696f5f96424c3babb6fa47dce3b16a339bdb10f1323e 0x40829b77ad22 h14 (by decide +kernel)
  exact A283Jac.step 1 0 0x12352b396aa4e0afcc16c8ffba08585be2541c4175f5fde2c2f03ed00cf6ebcefb3e68249693e5e0320a730f133 0x85499 h15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness52 : Nat.Prime 0x2ffaa6b8d3a2268a6ca38155242d86b7ab0a28bbe293cc876408a7d9c426b240df7c648f6d8959b407086a500257004de0cd50eb4cc931d88639ab2dc6c680b081 := by
  have h1 : Nat.Prime 0x1508a2df7 := A283450Pock.pock_of _ 4590 2 33 [(677, 1), (79, 1), (23, 1)] ⟨base677, base79, base23, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1a7e5a1b167da50f := A283450Pock.pock_of _ 0x142737e2 2 61 [(0x1508a2df7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1cb8b := A283450Pock.pock_of _ 42 2 17 [(2801, 1)] ⟨base2801, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1431dbd := A283450Pock.pock_of _ 180 2 25 [(0x1cb8b, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x149e67cd7f := A283450Pock.pock_of _ 4182 2 37 [(0x1431dbd, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x92e8a39828f := A283450Pock.pock_of _ 114 2 44 [(0x149e67cd7f, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x2a414ddde9f657f := A283450Pock.pock_of _ 0x49a2 2 58 [(0x92e8a39828f, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x3578f5 := A283450Pock.pock_of _ 276 2 22 [(0x3199, 1)] ⟨base12697, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x524c2913 := A283450Pock.pock_of _ 394 2 31 [(0x3578f5, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x610fc716e2b97 := A283450Pock.pock_of _ 0x12ded2 2 51 [(0x524c2913, 1)] ⟨h9, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x5a8a961 := A283450Pock.pock_of _ 2016 2 27 [(0xb7f5, 1)] ⟨base47093, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x16a2a585 := A283450Pock.pock_of _ 4 2 29 [(0x5a8a961, 1)] ⟨h11, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x138a68e3d11 := A283450Pock.pock_of _ 3536 2 41 [(0x16a2a585, 1)] ⟨h12, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x71b7623f066763478c11a6d17636d0f198aa1e9cebf9574d4c17cfbf049ef880 2 518 [(0x1a7e5a1b167da50f, 1), (0x2a414ddde9f657f, 1), (0x610fc716e2b97, 1), (0x138a68e3d11, 1), (0x10213, 1), (2393, 1), (157, 1), (113, 1), (101, 1), (53, 1)] ⟨h2, h7, h10, h13, base66067, base2393, base157, base113, base101, base53, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness53 : Nat.Prime 0x351c5c8375938472294485b := by
  have h1 : Nat.Prime 0x3ba2d6ef := A283450Pock.pock_of _ 14 2 30 [(0x3761, 1), (71, 2)] ⟨base14177, base71, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x209d0d8ab5 := A283450Pock.pock_of _ 140 2 38 [(0x3ba2d6ef, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x34022cbd373493d3 := A283450Pock.pock_of _ 0x1983dca 2 62 [(0x209d0d8ab5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1056cffe 2 90 [(0x34022cbd373493d3, 1)] ⟨h3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness54 : Nat.Prime 0xa256b08354102f669b1ec11 := by
  exact A283450Pock.pock_of _ 0x12fb17252b0 2 92 [(0x4dd7, 1), (0x4bf1, 1), (8209, 1), (757, 1)] ⟨base19927, base19441, base8209, base757, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness55 : Nat.Prime 0x52c3aae3221999047f7c5d3cb41063025e0fee354ebae27b42ec5c785d921a49db4338617b52a28c4d8126fe1314a876d5c56f8e29308a62787f8d := by
  have h1 : Nat.Prime 0x758ea9 := A283450Pock.pock_of _ 8 2 23 [(2089, 1), (461, 1)] ⟨base2089, base461, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x35b018fa7b := A283450Pock.pock_of _ 0x74ea 2 38 [(0x758ea9, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xdffdd43c72f08461 := A283450Pock.pock_of _ 0x42c0f20 2 64 [(0x35b018fa7b, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x22932a36a4ade82f0905 := A283450Pock.pock_of _ 0x2784 2 78 [(0xdffdd43c72f08461, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x142267d89d8aeb6757eb9f015ebe6aac21 := A283Jac.step 0 1 0x66333aefa513ce5c7ad72b46142ea1eb9 0x95145e9f03dcd9 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x55af9bf2dd611d2d539c3568e2de2856af70ec087ba9 := A283Jac.step 0 1 0x28883042fbbe41414546a20c8edd76bbc78d9c3cc99e 0x441759e94db h5 (by decide +kernel)
  have h7 : Nat.Prime 0x170061b7a7dd809008d4e68671a3c48d53e48b72a3da2be1401a9f := A283Jac.step 0 6 0xac211c68d2fd3bdb881d5e51b9cfaccf8999426556be04029440 0x44b871c0d4 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2b428bf8e448e62c1b30809d02795b3a8e34fe4cbb23613292279ac8983c3 := A283Jac.step 0 5 0xeb614d51e7a72292730304a72bf4ec0f1732327b33b1c8ca1052468b9655 0x1e17887b h7 (by decide +kernel)
  have h9 : Nat.Prime 0x8ce99dd0c4af6780e05be1789b42075c7449a50ecff172ee3203375d26c0d7c1813 := A283Jac.step 1 0 0x311762cface275e6cd01f9b336d2669e6d99fd9a06e0c52f99e06c4dfc442cddf08 0x341e158 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1b1323028cca73b3131ba7625c54bfca139ff1fb761daa6c65c0c494a70e35fed65fa9 := A283Jac.step 0 1 0x1cc1ab52e584805449295819794b9e05af6650a48b24c9a1b048983a11fc18e208829 787 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x49f918f7478a627c9384de22cd23ccc0abfe9169d903386fbbdbf4bbbedb70b54430858e7 := A283Jac.step 0 3 0x1a98f8ad5ceb8617a9ebee48b84c948df7b0d986adcb73dbcaa64fef9e984854962759394 0x2bb7 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x18ca8cf4ab68c5c0ff0674958826279718f9727bf32295d92c226f25be6f3c5ab01fc01f3f3e111a81e2b5 := A283Jac.step 0 6 0xea56821429ec27bf1f5a31878a60bcda51847e53cd8561197f4de7fc7393c3e86119368fa18ef8603ce2 0x55cba3232baaf h11 (by decide +kernel)
  have h13 : Nat.Prime 0x27dfc83686b1c4112a2ea20381bb5e2d466b35e2dc4eb1b44b8f2c4cdc36716dc9fc7740cdbb769048e2200c7 := A283Jac.step 0 1 0x1149ba36522169124842b7eb3ff599e764ebb3973fd1a4103ba5c05da89b9923caf20b1f0247b3100f52c41d1 6588 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x4d4193e9a4f86be141ba59e6cb5b0677b86fb8678ad87d6717de8aaeab87b9920d20e470d49ba2b39c2511d9e7 := A283Jac.step 0 1 0xe48d4f50152a2b04cd3bbc9a65c80445a3e453ddcf1decbde3e72c9f325ec46d3557f035850167d821da5b6c3 31 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x7376d6c70d9a62a4457962305766ab175e1af0e1d16d1fc9158be04dbcb4dbc2005c9ac3fbbdd38165a83d6e1fc3896df := A283Jac.step 0 1 0x1e3ecd2720516928e64b9ea245d9e1c296d808b963da4a9c02020041208fe34d0b43a7b12b7e08507109f729e90934fce 0x17e9bb0d h14 (by decide +kernel)
  have h16 : Nat.Prime 0xee251afa8c0e6b72cf4a5a83b443c0e0321790d1bff1118ec3933262cc22b9b4188a673c3bce38f6a756e97177b7b96ea89 := A283Jac.step 1 4 0x42cf6a37a594e5b18d2b190df9194731a8c7e675ce35366ec4fe0bfb5edb081dff459c073edeb0cb18e1fcb338369083496 528 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x323bd3b0d98b0aaa37b9af17c8064aaf4a90f88c3e7cd9b41d2d129771289e05561d99102069fc018992e0111af84f7f08f63 := A283Jac.step 1 2 0x26e6af5e9d50a24491c06497b634ded5f1c3e044f8673a3d1bca270e65e39a2a7842e2f380be782453f6d5b34f6ecf87dfb2 54 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x28f06fab883f00d50e9e6b509b7e04d2b21f80eed6a158a4bcb11d262995ebcd400dad1178bd500da390b68d1ab759de42addbc15b167 := A283Jac.step 0 3 0x9c22ad762561754853b4c960b004e9d94bd60e4ab8fc692b58deaff698b7264298339ba9bee7c2195d9aedd61cc519beafe422850654 0xd0a23201 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x307989498c08119d461a463366ccfbf7f656db6b4cf4f574b7487af2a63031b6d36a6283d0632858afbdab69dbea09e0b88178d21935ecdb1 := A283Jac.step 0 1 0x8650666a4f8e8999402b0fca32a1cc548e9d71e6a2dd36147e796cb8afbf7aabc222964cd4fc771344d597ef13fce23bcb2fb0adbb6d155 0x12f1f h18 (by decide +kernel)
  exact A283Jac.step 2 2 0x141ff07e07841f880e6248cbbf0f2f687bf44f894491fd44ade1087a36a11916451147e680427c6e866804b5bcdcffa1252d0a0c9208193c6514da 0x1b5163 h19 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness56 : Nat.Prime 0x18b20aa410324e15d4ef0831632f98d548069caac264d720b52fa30a9ef43303e95915a51b3a268be270ca1bce06e11cb512857e4ef9937ede240164270a01 := by
  have h1 : Nat.Prime 0x49b58d3a6f7 := A283450Pock.pock_of _ 0x686a 2 43 [(2917, 1), (389, 1), (167, 1)] ⟨base2917, base389, base167, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1bb479 := A283450Pock.pock_of _ 24 2 21 [(0x12785, 1)] ⟨base75653, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x597c8c53e1 := A283450Pock.pock_of _ 0x33ae0 2 39 [(0x1bb479, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3b2e233bea00e1d396b24d5 := A283450Pock.pock_of _ 588 2 90 [(0x49b58d3a6f7, 1), (0x597c8c53e1, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x26111 := A283450Pock.pock_of _ 80 2 18 [(1949, 1)] ⟨base1949, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1a72616ad3 := A283450Pock.pock_of _ 722 2 37 [(0x26111, 1), (1009, 1)] ⟨h5, base1009, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1724153d78b := A283450Pock.pock_of _ 14 2 41 [(0x1a72616ad3, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xdbf229 := A283450Pock.pock_of _ 552 2 24 [(0x6601, 1)] ⟨base26113, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x242567 := A283450Pock.pock_of _ 70 2 22 [(787, 1), (43, 1)] ⟨base787, base43, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1a5f9f03dfc0c103adcca9548baf723741e65a3de4e608e7381ac7098ed3200 2 501 [(0x3b2e233bea00e1d396b24d5, 1), (0x1724153d78b, 1), (0xdbf229, 1), (0x242567, 1), (0x11b2d, 1), (7309, 1), (5741, 1), (4177, 1), (421, 1), (229, 1), (89, 1)] ⟨h4, h7, h8, h9, base72493, base7309, base5741, base4177, base421, base229, base89, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness57 : Nat.Prime 0x2101d52144982745315d83e4170c0f1d826b65110381dcdbce875229ff8267d96a992e2a83e84467b4963e6769086adc663b30e7f183bcf3fdc61489b2c480fe15b0d5a4f5aeefd5d3 := by
  have h1 : Nat.Prime 0x1a02d := A283450Pock.pock_of _ 140 2 17 [(761, 1)] ⟨base761, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x13821d := A283450Pock.pock_of _ 12 2 21 [(0x1a02d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xcb770a77 := A283450Pock.pock_of _ 2670 2 32 [(0x13821d, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x198003d := A283450Pock.pock_of _ 972 2 25 [(0x6b75, 1)] ⟨base27509, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x137596a7388dbccc0cb21d4f71f := A283450Pock.pock_of _ 0xf5cc14ffcbba 2 105 [(0xcb770a77, 1), (0x198003d, 1)] ⟨h3, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x136d41a0e13706820e067e31515b545777 := A283Jac.step 0 1 0x4de4bf0064e39d02e2364460e5b07687c 0xff9262b h5 (by decide +kernel)
  have h7 : Nat.Prime 0xdbf6ca6b857739e319b92e933979b122d7ca3af7 := A283Jac.step 0 5 0x2a0327dcab2e14934cb2397156d0e1750e3f01ae 0xb529dcc h6 (by decide +kernel)
  have h8 : Nat.Prime 0x8cfcc719b2111a84e409ef418c04ebb4c369eb39a24067b := A283Jac.step 1 0 0x33f6f424a3de52b9d216494c34a0cbbd9474546ac7ccf4 0xa415bcc h7 (by decide +kernel)
  have h9 : Nat.Prime 0x2272785b7dae16d4076d5712c06e843c2e13133464c17e216dfec1fd := A283Jac.step 6 0 0x49ecb7fcdaa55ae48cca013825b067967b02456357cd44a6d7a6396 0x3e8c44d14 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x6861dd6c9d1ce87c02d48867ec03b27df92b615897ec1f28af726abcbd8b65 := A283Jac.step 1 2 0x198649004535b29e6f09f8ac13e57d73fbf2e97578fe41dd3321ff3284850c 0x307bc34 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2d1089a241315ab93fdac8cf2f30900c305a5e6b92bbdf2bec1b375a89cf4601eb0d := A283Jac.step 5 1 0x4a05c2c27ff39a614b3806478799d4557c528e39385ad92189c0d663f8fc834fa57 0x6e85a1 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x5a2113448262b5727fb5919e5e6120185f867d96740ccdb612ad5777772f1aa9bd81 := A283Jac.step 3 1 2 2 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1b056a86ca1717e613c9af683acb9e5f4ea4ec4f2afa7adadf20f73dfe51a389764f59b := A283Jac.step 1 0 0xcb11b34feeff14bc491ea84516703088051d6f9723a3b9f750543672ff6300ec06db3d 1228 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x25bbca23ca079ad7a49e14240e0705ed84c20ce56b307218a27e94020eb61671b093a46313a362b := A283Jac.step 2 0 0x4cac3cf70dd36a64c4afb83db881cc470316a82dd658ab56d5b20ffbec6def51846bb6e75e9aea 0x1657d67a7 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x6309b829e9fe18897fb5de5c59b0c053a9a82b241107188b77c057a32ef45f606269c202626c2c3c153bf := A283Jac.step 1 8 0x1c9e6eaf25ad251745eda8c40c7b6eb6ab308e46f6e1e4193685a9632a9a5d758d3d4099c35d90981d484 0x29fea19 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x15af23e9241ed42165f5e5e3639f9c8b29d9225982df00333f607293e0d3bf86b6efdae59f32eed10ed573c6f67 := A283Jac.step 3 0 0x5a89661ef3bc2095e21d1e59e59dc970cd8114083dd31398ed38379e9d6e1b9c5384a55903d4c85a49f3b37197 0x380cf6 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3565c4c2e3d663069d1dfb1033bfe14571afcd1766df073710a4ed599fdb8a396abe6495ab98f7a6a8b37e55e2371f8f385 := A283Jac.step 2 5 0x3ebd1a3cb062b7a148ad3208ad8dafd7adf220876191af81c6d4ce3a917b48e8edb106c33f56e42b81d4800bedf5b99e28 0x276676951 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x20dc328796c94c4c6fec1522467892970628198be8b43ba6a8e32342f8cba1503a274d0b802a2c71effebca13b58c7c0bc98529 := A283Jac.step 5 1 0xff603b68578de03f6c78c96c5b0e39096feebb1d997c946c39a8fe1fef1bf20e5f4aa743d076673a69b46361460034a37ad7f6 0x9d8a h17 (by decide +kernel)
  have h19 : Nat.Prime 0x223e2aaf9c94a2734d7685a7deb9d5f5285cd40bd8b6d0d35cd22e27f19588ee365fec1ac38b9c859559a5b2e1d4493fff20428c41ddeea68647 := A283Jac.step 1 0 0x90aeed592910e7805ef1adef096c296843ff8e8906ac10853aa5de3a411bda07d28f56c2a1eefa24407691b4c58201bcceb732e7838749effad 0x10ac5a1873bb93 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x3ad9b1d247b4c949550d8ca6143f0aec713c20972c55f7fd6c3101b49ddb443708416b6f282e3a6f7f9052f727f3161b48528b12514f95a27bb9a121de3 := A283Jac.step 1 0 0x496dedce09e11e2a1de0571629af50fdd1d4d7345ef4e1b85eebe8cdaac7d8ea1f41cddd2fa6fd149b2d6a1103bc9e3e2ecad66b1d1bf31d93b13ec7de 0x1b7f75e8 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x5bf425d8900a7a8294e52bc37fa2811170edf2ec3546537bf90c92aa36a69baee0e21a6aea4b31c33e4c12779bde00c1b7df4ab9dfc7f4696325cd81eb45 := A283Jac.step 8 1 0x1a9eadf3e3abfc17f4830018a61ea1556139484b7a58b111da17c0a04c04b06a3aeafeffe35d96378ee39dfb7c93a9e380b98e0e8af2d5ddbb501ed11239 25 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x115c167f799797b0b448710bf8202141bcee9d3751f9d22ce0ea67f51d62ff55529dc64dc003727626bb9ed5a576372c9181e9c3a7b34f04a47f6c7bf8ece239f95 := A283Jac.step 4 1 0x5c34437b32acb5dc36acb0f33f377afaaf7caa19fdeebf9fcf6ec7f3337602a7cc59946a3cf3049cd5f0d1b3a3386a5b9dad45124eb6f41eef7bd952cd0a406186 0x3054624 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x9a1147ab572162404002eb4a3a1d27276cc5b34af789294e4c205a9f64ce9a153c2327f6a8110da7eb57fb2d8efa2cfe2063d3a5c733dac0e4f0f66761c1a95710b7 := A283Jac.step 1 2 0x2583ddd378c6d5f7d2e1a6deb409336efb1229daf777644625bca1a99324927dd0b81c814872df603d870d9242004133ec73dd843c1766a18beaa064eed6927693c 142 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x13dc3a3d163b4daa48406054917dc20c15057c1ca9e8ae5317d02bae8bfea1dcbcc3b7d0185f89a5b7f9365a6982852fc08f58fd179e30cda0f5d8708b3b6d8f6f9ab5 := A283Jac.step 2 0 0x3c1212a6ae9f3133e5fce9b20a6086a77dd877c600ff612e4ac239ae49170706dc0dc2adeb00158949679ff05cd06c1f6955ad0cd95b1cf47e3e5197a5fec1ed4e113 33 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xc8c79a853090e8da4d0f51dcf41c6d8e4544c3098776e0dae9edf69b4a2aec3da216cdb52314396d76dea78f6f16e6a24ef1f8e0dc93aa69402ea300c56d39d0478aa59f3 := A283Jac.step 2 0 0xce714808bc6332fe74c043e5599c4915ef8aa24625cf992ea81c4213debc49269b25fca268912b0a690b38424b7cd13848620813edeb5d046464a11ef2513deaf429abd1 0xa1c1 h24 (by decide +kernel)
  exact A283Jac.step 0 2 0x36e83aa1a725de98a638e013c70d829139203b57ec3e8844f7a107df9f5e14f5bc6c0c49dcba4a9085ba6918b139acd57d97160e0b9924953ae8d3ff6211d609f32a72ab2e5e5f6c1 0x2a15c8b24 h25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness58 : Nat.Prime 0x871f0ef8600428c729d0e24dad349cc5d107f83512fc7ea86232c9c2dd49375d829b4ac65dafe097611e7e2a0243a3ac25b07861952d31c4b4ed09e77e5f3901d1 := by
  have h1 : Nat.Prime 0x1938bb := A283450Pock.pock_of _ 18 2 21 [(401, 1), (229, 1)] ⟨base401, base229, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x975463 := A283450Pock.pock_of _ 6 2 24 [(0x1938bb, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1361f4f61e1 := A283450Pock.pock_of _ 0x20ca0 2 41 [(0x975463, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4ae721e6137c2635 := A283450Pock.pock_of _ 0x3dd4b4 2 63 [(0x1361f4f61e1, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2f536e7f1a319c9e795bd20b := A283450Pock.pock_of _ 0xa1bfa322 2 94 [(0x4ae721e6137c2635, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x45abf34b5dafc971cce90cd7f1b := A283450Pock.pock_of _ 6030 2 107 [(0x2f536e7f1a319c9e795bd20b, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xf9b2adc6cf180dbf68593bc1aeece83 := A283Jac.step 0 3 0x79e899458d99bf1e7e5e3b74c785181 0x3957c h6 (by decide +kernel)
  have h8 : Nat.Prime 0x5cb3b1616d4cee5429d3dff3db200c169f613 := A283Jac.step 2 0 0x85e62cd60cf82e55464b5566dca90a89e6b1 0x5f0aa6 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4b09d6018d635df6da4aec027aad727957da318d765e0b3 := A283Jac.step 0 2 0x11e617d313e95007930621597309050edc5f024c51ca26f 0xcf38b7016f h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2584eb00c6b1aefb6d257600d4a1687009c4919b90023fa7 := A283Jac.step 3 1 0x19e19958a3c53eeae62a26fe1cf50cb0eba86c9dce1fffa 8 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x318e3eb87993c310cb5b2c87a6a1298b97a1856711b675fe720f17 := A283Jac.step 0 3 0x6dedfc65fa38ba2b0c591120c67f63638a33dfc2d9076086a003b 0x152206c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x56b8edc2d4c2955d63df8ded639cca9d71008a1fc5e9c27a493efc9 := A283Jac.step 0 1 0x1f738aa45607a8354783ac629f5a9524ac1d2b22d697fb59d4a49f 28 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x119323e929b373bfdb52c1fa300aebe52e5446aed62a7a9433227d42412884f := A283Jac.step 0 6 0x181ba5dee402c26a64711837809ceb030cb670e054f0bcea62ec7bc3da84b1 0x33e13b11 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x24a339d789878b80cd39ac380458b286a2ee30bb20e2c2b568cf42fa32f320ccce9d7d9b28415 := A283Jac.step 4 0 0xfda749273c4a6402df5f78854738298a97417f328b4ada213f5725ed7e8ff1ad4d1140ffab7c 0x215acfac13b0332 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x6e2e93431b6db51d239bc9d22829d0fc6b30841ebcb1c8513373b4a854e4af75522940735a5953809fe9f := A283Jac.step 3 0 0x33ec7659b3fe67d1b206100e9596b320e39ab285fdac11e823b1b682e074512f1407554314e6726931de2 0x301e16929 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x1143388ef2cf5d70ef78f3abf6ce632fd81c33271fd0c3d948e5c55badab2316fee4bbca71ac9f274aefd9c90f := A283Jac.step 0 2 0x3d68e301409a5f5a747afd8f149a9454b30c5cc77236c30d64d2b9c252c2fb15386205ab45f1e6d1f513768a6 0x281bc h15 (by decide +kernel)
  have h17 : Nat.Prime 0x614996ff9eea27dc399ae745652fa57de330ed48be8dcb728349864944e3904f14e8c75072366e106ba5b4787be81 := A283Jac.step 1 0 0x197e0ab3fee519e2a649535665d204f6176a32e42f4903143a58a5f5dd117f5e40dae541341915ef69266905ad0dd 0x5a2c h16 (by decide +kernel)
  have h18 : Nat.Prime 0x18c3bf35e2893c40ebbc7c95bee6c07276cea6f17823e852632f844e4face370e7bd546a84495e856876e9f120d366b8375faa8ac3 := A283Jac.step 2 0 0x8379e387ce0f208e53acbacfa7f52c109d3bdb8684446ede9fce71098da6471cdb8bace41d2eb25863fa979709e71188d7ad7a680 0x412a43e2297af h17 (by decide +kernel)
  have h19 : Nat.Prime 0x8de3a82cabf8ee876b5ffa89767302212e95b3d61764daeb01018fee6f50fb6751e2fee246c20578c763b4411e3ec69f69fa875e53260ac5a6dfb5d := A283Jac.step 0 7 0x1582649a8a8e376f1e1ccec1acbd99677681ed039368b43f3146bb7ce39e7d85efc5ffbe2f872bc289cc49515cd18a137ffef50846c4254b84f99c1 0x5bac14ec782ccb h18 (by decide +kernel)
  have h20 : Nat.Prime 0xcd7495942f4403e3b64a8a16ebb3a8256c2464d710ffd9be2904f31990cf9d0bbafb53534935d10dfc70c35adf32687f1ecbbb6e16397027bc407cf4bf := A283Jac.step 3 0 0x42a5a63ccff95188af77c4803f2099413ad98a2f90c0b4d2b510e300a96817f22963cffd74e9580c06e4d7ada69f950b1aa08623eccef97f5e4bb8467d 5931 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x85652fca12a661a3bb73f23b48d36095e0901adc19e6b27930c1497f674328e605df83456c03c8abf5a2e095e9fbe440cd7989e9f9b8d51c5600fea36bab4f9 := A283Jac.step 2 3 0x3dedb3c0ccb103f25ecd071611142450693046ad080ae80687c4aa4fbb56954f874ce2147d1d2ef33e09eff7ebb6e9310d79910cf9b5511dabacea0561cb131 0xa6365 h20 (by decide +kernel)
  exact A283Jac.step 2 0 0xc239b138ed675b93cba5a99e634bac734649496858ad4dfbc07023ce53c78443cfa55d596c1858076b82e3822a65c8caad6560b1160b48a5349c7b9cf99d4f6ed 4149 h21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness59 : Nat.Prime 0xdc154d5834e5d040197af5ccb37a0cd097b278e3ae9ca2ae9029c2bf867e22cc12fa9492d043334566e2965ea9f := by
  have h1 : Nat.Prime 0xa67ab := A283450Pock.pock_of _ 742 2 20 [(919, 1)] ⟨base919, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4259b := A283450Pock.pock_of _ 30 2 19 [(9059, 1)] ⟨base9059, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x26e4761e59bcd := A283450Pock.pock_of _ 3692 2 50 [(0xa67ab, 1), (0x4259b, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6da1ed8ff09a26428ab19 := A283450Pock.pock_of _ 0x2d1a12f78 2 83 [(0x26e4761e59bcd, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x3ff806ca74e02ab037a5f7f26738e95 := A283Jac.step 1 2 0x10c4931971918f58e03bdece128b3cd 0x955f390cc4 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x23135ead3f5b7cd2398d7f162ee272819e60f53 := A283Jac.step 1 0 0xf456e70956dbe1973054ba154b78739290ee7f 0x8c5ef7af h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1540f9ab5c5710a7664da280e1006fdd60047080f03 := A283Jac.step 0 2 0xdd210cf4089b28597440d30c7e236aa40064282a6 0x9b1f h6 (by decide +kernel)
  have h8 : Nat.Prime 0x1853571cd2aa193462e28b04dae2727a756b51887b16ac5d := A283Jac.step 0 2 0xb13c7c30e66bef2e9497a95b97933f901016420f5d454ba 0x124ffb h7 (by decide +kernel)
  have h9 : Nat.Prime 0x17fe2d87beafcad6f96dc22b6c32daed70903c704c9151afbfa0d9 := A283Jac.step 11 1 0xaca7c084eeb538e3c5f2d9f26a6345e80a3692c2110e94d7ee3da 0xfc7fc2 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x17517092aef5214888aeb05ed68cc5a983fc7ec90aef5f7654d820f63f27e97b9 := A283Jac.step 2 4 0x5f22673b507e84c459cdf1f8fba933d6a94e86ee6e51e953addd8e8792f26fba 0xf8cce9db574 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x7e66ed6e71a378c308826975254809ad45327f239ecd34321c3696f6a2f7a72a0737355e722fc5b := A283Jac.step 1 1 0x27b218caf47549950bdacaf9c86763cb5cba83544a154ca56b35239d706de85a3dd38c831f4ed6 0x56bb73a29a83266 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x6a648edb2cb6d5ea7ae6d29709c5fb231f45118ae0c091b7cd866e96694269c4490594ebc55cfd74083b := A283Jac.step 0 4 0x2c254a23709053a80e4dac91a09c0663cc959fa25ec954fc29f189c392f75748872b35b7ea57cdc6d716 0xd779c h11 (by decide +kernel)
  exact A283Jac.step 3 0 0x18269a49a15b48d5fc02c45c4ae6ab62ad3ba3d70f3ff67df8dba8e344e9b3e8727c2c8e9c4b83875119706668d 0x2118f301 h12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness60 : Nat.Prime 0x517828e654f81e17061d076100c4efe645e618a5e581 := by
  have h1 : Nat.Prime 0x35473 := A283450Pock.pock_of _ 222 2 18 [(983, 1)] ⟨base983, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x816f2a4cd5 := A283450Pock.pock_of _ 60 2 40 [(0x35473, 1), (0xa5d9, 1)] ⟨h1, base42457, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x643b61 := A283450Pock.pock_of _ 2400 3 23 [(23, 1), (17, 1), (7, 1)] ⟨base23, base17, base7, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2707f := A283450Pock.pock_of _ 30 2 18 [(73, 2)] ⟨base73, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xabda29367cfb27ae4ce80 2 175 [(0x816f2a4cd5, 1), (0x643b61, 1), (0x2707f, 1), (4021, 1)] ⟨h2, h3, h4, base4021, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness61 : Nat.Prime 0x174e7ffc2633f71231f96fe1e7dd886edf9a521fc1a67798fcb7672c84ae3ef15463ff82d3d48e9d3f13c093bd3b385592627ed5b6b20cf0117ab8fd75f21598d3 := by
  have h1 : Nat.Prime 0x2fb4be095 := A283450Pock.pock_of _ 0x8e94 2 34 [(3617, 1), (97, 1)] ⟨base3617, base97, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1de8d124d6a9 := A283450Pock.pock_of _ 2568 2 45 [(0x2fb4be095, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7dd222e85b64d76b745b07 := A283450Pock.pock_of _ 0x434ec0a7496 2 87 [(0x1de8d124d6a9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xfba445d0b6c9aed6e8b60f := A283450Pock.pock_of _ 2 2 88 [(0x7dd222e85b64d76b745b07, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2f18703dedf9925c0208f4a22ad := A283450Pock.pock_of _ 0x2fe94 2 106 [(0xfba445d0b6c9aed6e8b60f, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x4bbfe121785ec789f4bec7f378e0b5089 := A283Jac.step 3 2 0xed0a4ca13b5014c40434b431edad4e3b 0x19bc1c1 h5 (by decide +kernel)
  have h7 : Nat.Prime 0xa793202ddb413b50553c4c030ce224096d5dc9 := A283Jac.step 6 1 0x9e1aecdc9ee70edd31e0e5fd346daff226253 0x236542 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x29e4c80b76d04ed4154d9a55e02a219cfc46b79 := A283Jac.step 7 1 0xad39d7c8d411fc0cb0c9840ec020f64a8b4b57 4 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x17ab8ef17faf7010daa1108fc431e027c5fbd22ba3e7 := A283Jac.step 3 1 0x60d96f99d5247d1a5f9445558e622ab60b15412d312 0x90a43 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x57c621da4b826a0ff090347d4ecca9e1fe930c8bdc9f0a577 := A283Jac.step 1 0 0x19042b417f054880806126a31205a8612aa2f129dfd365879 0x3b54d7 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xc22006a03c637e487c728bf18aa00d2f5deed56497ca0a00f23b0ef8079 := A283Jac.step 13 0 0x3ca190e582f6dd6fac369c00d937f961fccbca1081a136610cad848c0b2 0x2362e925903 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x19cfd6218a4792a88f5c130f8bd8ac03477875ad9143c5e4b607967a3d46d39 := A283Jac.step 13 1 0x2dc068d7469a2cb4744998bd0ee033a09397a225c72665320d12848114e4c0 8714 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x157741263d94bc9d90d4c4d3f63f4d30ec607b1521e811250bbacaa1c8e982ad5c51 := A283Jac.step 5 3 0x66c5b208fb994d597495840d38a69cf6b1e6de26630a240ad55aacaeedff9a8e4c9 0xd4e58 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x68a55d9a6c351780220d3f895074984e8066c82608a35e1c727095b6f3c3469f2faea5 := A283Jac.step 4 4 0xaa587c77daa043c5b680bad07d37b3f2dc8f8bb1ebd661b75a0fea62436200a3e2ae9 1248 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x637d2495ec2740108dfba5f563ce17d59cc4ca34a4c257b036c41cec11951cc9ecfa60e5c1f5 := A283Jac.step 4 3 0x2321126035a197fda1c6115c900a8f46635a262fb8e57c9456d22018990214273fd99ab38fbc 0xf36248 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x13ade05deddeff01eac94dcf9c56657d9707a64fa4603fdefebae3a20750ed6209d5588f9e7f6d691d := A283Jac.step 3 1 2 0x32a33a h15 (by decide +kernel)
  have h17 : Nat.Prime 0x18d133b504314df9364ea70e6c377e5e219762cbebf90c34f9d9eca94b92dc5a2e81001aac2fc1a8908a3075 := A283Jac.step 3 0 0x126ea67b9cf8fa8da6ab247ee18dc3f66c7ae40d9580ab0c90a9d9d91a0d8b42b8381142ac0a9813336c5ac 0x142d69e h16 (by decide +kernel)
  have h18 : Nat.Prime 0x4cd2137ea42a5ecd1d0b173db51b073a811b0be21b41ba40cdbe4b560add317d6237b51dff9c5b629fbd2717ec1 := A283Jac.step 0 2 0x29e9e263fca3a3136dab5356c87ef3497609fed59625a8def75ed272fe78b45f01b6e3573b7f452294d2b55677 0x3187 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x595228145ed4d4e6c447c4042be620aac966314d285119153557b9b1a0a3dfda974fb5b1a62841fa4f7e891a83ba164f1559 := A283Jac.step 0 3 0x270c50c80b68330f641c9b01fd68579068df8a54fbe0f66b00fca6038e6c6e7d21cd9074347c6aaba67fe5b7d55e9b976904 0x129a812a99 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x904633bce72cc5e2be09eb1cbce835c3dc4e90a2209efe03c1a337bbbfc6f2e470218f59ba42e004a0a6e2141c5e5253ae215d3 := A283Jac.step 2 1 0x248ed27a41eee3c4dfcebda1cada65d3b3518018e287b04ee2980305b4764cf926bbf462dcdc0bc342d4342a27e77a84e9bf6e 6616 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x37f154963ea47ea00e3fa10c15e8cb3ef8c7efb979859e4f2d609c9222f6e10b8a06dd9c756b0c22631960b5c577ef562807696ece37 := A283Jac.step 0 2 0x1669462494336857690db0ae815be3bc07b690ef4bcc452dcd3906851304616e07bf76b49f4187664b4e4c99071e36fc422459d278eb 0x6343c h20 (by decide +kernel)
  have h22 : Nat.Prime 0xe6e0ea587e8ab2c067941019f048efd939e32ec8ce49b6f946a293d38e6f0c9917a965dab460afc6f7c1b96a5133309727e9c5dfc0c8a482d74a8761 := A283Jac.step 0 1 0x359a2dce5f064edfeef4935dd443a4d431024ec76677928aec0832a1f961dcdeeb063d9dab8d65ae62582a3da5771ac6ee2e3e7cab8d0b57c3001653 0x42086a9ca0110 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x7bb3576ee3e47ddf983ed35475be8409a9c4d96bf48e7cb9b4b95125e41b3e81f339d6e1395c999c138247673284d2c3b40420db5d30a5a86a6a38f5fc45 := A283Jac.step 0 1 0x160cace1e78c6be52a2720308bd0127b6661faad30f78c5a321f295bb27a4403164e1d304f261a94f8a0266e6fee05de25c581b518989b7b966b1d14871d 0x8929 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1e7122844a153afa06777601c8f9e27e60c77181912f10b1b3799af85322b458d3b22ff7e3d5d93a4f1b38069d474316870e457769d0489400814f0de6e90d := A283Jac.step 0 1 0x9ecc79a1a6bbd8a33fb2adb979d2007008bebd16b4dbf5f727df7342bd479d54101776d027a290375b56f1b44688f018d43fb216461be4dca7c05ce7d92e1 63 h23 (by decide +kernel)
  exact A283Jac.step 0 2 0xb9d49987e4053344fc7ce062794402c222539c491f8e1ec8deff4ebb3bea72509c07bafe2993e5db596a4bfe42bf4e1faa8ef64be051911a91026580541af3b53 0xc3ff h24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness62 : Nat.Prime 0x116acc38eda4ad5a0c407122cc9a41b769aa781c47b9e6402d3adc995a42751c34b77a4157a3d4ee772154163a25a4c9957d2c5649b19326013275af4cf80b25e65902b45ea3151105b9c245bc5068d56a6041575670e640fff176ca2a2a8ca58e14356a1 := by
  have h1 : Nat.Prime 0x1c1b7 := A283450Pock.pock_of _ 22 2 17 [(5233, 1)] ⟨base5233, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x79365301 := A283450Pock.pock_of _ 0x4500 2 31 [(0x1c1b7, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1ba4894e814eeb731 := A283450Pock.pock_of _ 0x3015f0 2 65 [(0x79365301, 1), (4973, 1)] ⟨h2, base4973, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1997531dadb60ff985d1 := A283450Pock.pock_of _ 3792 2 77 [(0x1ba4894e814eeb731, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2a58a28cb01daf570829e25d := A283450Pock.pock_of _ 0x1a79c 2 94 [(0x1997531dadb60ff985d1, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x572d5e694649aef1972ef6d777d86c9 := A283Jac.step 0 1 0x1dba326158b473799155d38e4d1900a 0x20f05794 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1a0a9cd99f54fb4af4e12817e4e7fdd6c2446b := A283Jac.step 1 0 0xa3879a54b6096fb97b32f56aa772997607fff 0x4c78d22 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x3e9c3aca9595b1d049dec8e5395130ce6b0db53e29fa661e0cd := A283Jac.step 5 0 0x3cb141f5f84c0a450f0de2a9e28f016d5bda39d153f8447d9f 0x2677d2f338ff1f h7 (by decide +kernel)
  have h9 : Nat.Prime 0x20a2c1c3e81cd068a1fa4bdbfe4b25fd4cc4310a4cfde607913371c1 := A283Jac.step 0 1 0x82e9f5ff85992e4c6763a8ea54c9ca70ac1dccc81ca9c1672f9a808 0x8570d h8 (by decide +kernel)
  have h10 : Nat.Prime 0x42edc75ec3031766942e4d92288020df97b6101a6d51f9f65aea05b4cc9 := A283Jac.step 0 1 0x194b05ac0ad2e67fb5f5cddc748d9e1537e9295de80b6369295684b99e2 8400 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1865d1974932967dc2b04902f18784fcf52fc3dca7f70b2a78583653c551149 := A283Jac.step 3 1 2 0x5d52 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x25b15aa4e8346386f4941f4474127a0ae96cfb9d84593bafb9932cb2580a0b02b30d9 := A283Jac.step 9 1 0x1037364f1e00aacdf6c82062620fe7771dca71416b8c3f7bf75b5ae7f8ce3e34122be 0x18b808c h11 (by decide +kernel)
  have h13 : Nat.Prime 0xf8991bdb4bb00e5f1d0ac892f03cab10aad52fdf90f8d89bb3784d0e69857be62d42f6ef5f8d := A283Jac.step 1 2 0x4323753d58ed5e7752d79c78525591344c353e49a6612a6333a2c2c433cc961b4ee2a896ddd 0x6986a7f4 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1e0dcf6864fb7d85881d6d906db1135bb22151495d6fdfa1c4f1942a251c557f876ae22c3ebe8a5b11 := A283Jac.step 2 3 0x1d87f0e5d76aa1f6f1ad30120e6ba807ffa3072bc2df0c9ccadc2f010309c5351bfb273414ec1c911 0x1ef2e4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x87b65c9367ffa2cefaa4e2c02f539b6a105e730f4af3462356fea8f3d82d40c6ea32621e10650e5aa009 := A283Jac.step 9 4 10 1156 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x8506da9f2cc029a7145ae4b3fbfbdabe1f6ec69628da2836d0b879443ea66f819f00b1ffc24dda4ddb559a7f3 := A283Jac.step 1 1 0x2147c4608bd728c6716b3ab2728d9e384b572413b89e28d01f3a1a552d30e33b7427f4aa501b535d7c1590858 0xfaef2 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x5f949cb4be3751ed7c300eb311dd457afab5a7cf83fa3f4e06b7fc36ffa41b26e6bacafe4becd5c7ca40ae0beef3 := A283Jac.step 0 1 0x1da2abb87e55c68b4c162ea5cf6645af606878ff21b0561a922e46eb9e9a5fb046f4335716add7c2a27a5ec54ec 2943 h16 (by decide +kernel)
  exact A283450Pock.pock_of _ 0x87a5c6c7fa213ecdf97e34de65d7fe80ce0d0a78766279666e46baea8a4b45be596a062f0693c6e3b83c8754bfa3901c4720 2 801 [(0x5f949cb4be3751ed7c300eb311dd457afab5a7cf83fa3f4e06b7fc36ffa41b26e6bacafe4becd5c7ca40ae0beef3, 1), (683, 1), (311, 1), (97, 1), (37, 1), (31, 1)] ⟨h17, base683, base311, base97, base37, base31, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness63 : Nat.Prime 0x769d51601c89757af5dfa17c06f33cca1ca6fb42cd3e98041e8ccafa5dbf5b13c4795770e24d7a9a050591de8d6813d75c4c44d2ffb71eaec7114f6ed34c46f041d6ec4ebb1c9cf88f := by
  have h1 : Nat.Prime 0x1918d5 := A283450Pock.pock_of _ 492 2 21 [(3343, 1)] ⟨base3343, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x12fe8b34d := A283450Pock.pock_of _ 3100 2 33 [(0x1918d5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2a4ac1f3973 := A283450Pock.pock_of _ 570 2 42 [(0x12fe8b34d, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x74b9111f := A283450Pock.pock_of _ 6 2 31 [(0x556f, 1), (0x3a4b, 1)] ⟨base21871, base14923, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x3ba1ab7dc307bedc446d6ef2f := A283450Pock.pock_of _ 0x317aa26 2 98 [(0x2a4ac1f3973, 1), (0x74b9111f, 1)] ⟨h3, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1776523661159cd2cfea5762de869a57 := A283Jac.step 0 1 0x3fcc11b7f2e3727785bb5edf4a0848c 0x64b9534 h5 (by decide +kernel)
  have h7 : Nat.Prime 0xaf272a8fcf3001cae45848c2524f4459e408c6945 := A283Jac.step 0 2 0x30edebb119c742a8c51057f091f425d568b50f018 0x7771fd51b0 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x175e9290c5e6b94665b0bb5e34dd6c51e5d47d715cc029a92ef := A283Jac.step 0 1 0x41c7d64945de3556248d35c75220bf406de8156294e7a4bf53 0x22280128bc h7 (by decide +kernel)
  have h9 : Nat.Prime 0x18bd1d27417f3e2185a61658b9daf8ddd3598593aea39ac6ff5d3 := A283Jac.step 0 2 0xa7fa2d09841fa03c5a61130058a4a665a938ef214637f1a27612 271 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x38054e5262caaa2b857037e06c7895a72a64e05ac03c1b5ba5c6ccecf7d := A283Jac.step 0 3 0x13e27a18a4ed39f15855d458c7b8ab289ffc6016836a3a63e83db5ff099 0x243b5f5 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1cf43e0af4af5f139e678fe12e1012ce8c5afec7ccb8f4193f4a033ebe23e5 := A283Jac.step 4 0 0xb79f4bd237c25d2193a26cd98360ea2bef4ae9f0e4bf9890c2703c970eab5 2117 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x78910a599ee241e7b19b3d1fa9ceee51268928829e0c2111652f3ad77f140931 := A283Jac.step 3 1 2 1066 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x21ab8c035a0af225a8401186d63b0f999c8c999b12df9889099c3035a66330e49827b6a91 := A283Jac.step 2 4 0x11f7636777eab06a44aa8590fa8ab931b43d24c4f2c7b490ef95c9d1787bb4d2260cff2 0x477df4dd4 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xb0d887bfd7a8d2249762933e01bf783c94477e762ac3a3d196e77e794d6d02adbcfa2300ae33b7cd := A283Jac.step 4 0 0x531d0e1901ac2bceb0ffbc1bd0bde24817e9bf7b02352f7de6be3d5bc63cf7ea8f5fd86acc7a868b 0x540975f0 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xb922ae1cd5c4bbfe4e7b3224e9d471df6b3ad863cf6a36426d3c6130f4a56b7c461765d63864d22825 := A283Jac.step 2 0 0x252c8cbf9fbdcd22aa2431a030fd3a697346cfe0c9a7ba2a1894a801e2c001b22c40109c8f18e6ea20 268 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xed346f14f1e410ddd48dd83f4b9831e64163653fe17174db9606247699b5ceaa438e9c6aea5599c3fbfd := A283Jac.step 4 3 0x1a49c66655e975cc8711a2488211d6f86dc2883ae27737b8c0f90bb6fdc9f7f42ebe0ebb8d7ed9d739df 328 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x99a73b047d404fbcf1b371d7e023b232bad3369205335d35626eaac82c625dea2a7f0886c3b2e17ea9b81e21 := A283Jac.step 1 1 0x21cc5124ee1734aa9a9052387d6b9443e2ea1af93df4b970a4d76bf729354fbc9c2b3f8cbfdb371557d9b126 0xa5d4 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x5ca9a5240132518e4da153d0bc2a3aea1ea199bdef7da56251453e0dd0097d73725316b03ae0ef7b2440b0fcd4e1b := A283Jac.step 2 0 0x167964b3233d29862d565c464628ecf26bd316e5ae7535cbceb3039865442f460ec584ea5075af585459f1e100397 0x9a626 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x3d14d39b7bc9eb428dac17ffd808d655d3b10617f39e12c507fddd0242f8a0be67c38616a4130bf99208c7584951ec61 := A283Jac.step 3 4 0x1e6e4941ac1a9cd32598cb74be1f4433f65b3701fe914adcaaa96268d133fa41cc7e48a2351528a6b565cf696416a5bf 2700 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1ca621b151267fd7bce873f6ba251bb1445bce1f85ecb0351dc80ef6527f1f0f3b194d1d9e11a27d4d5acac08a1380db8abdb6425fca1 := A283Jac.step 3 0 0x445ee873bcf8aced74b7d9cd56a9bc3d35ec0dbda705563bac1f7a9ffd1318fea1687d613acb5b937b32cbda5ef9ac75bf95d9689562 0x78124fc9b67a7 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x72c160218a6f2890cbdd75e09f9accd1c0afb4782f28ee31cdc41c21d8822104f9eeaad0fed5349a1a54edbb6a6c12c2ac80f9895e790a9b8a5df := A283Jac.step 1 0 0x1fac7cfb7ff432b31903bc6fac16b1c5ba3527b0b11333b22a3386ba5aa933fef186db455a57712b24ec8794eef662ef0517b4eaa1d7d766fc091 0x4016d0468 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x1b651593bb33af532eaa974f987a1bcba0332bcec8b0b19e8ad5ee05749b4e813027d504fdf64006dad6e44285531a6e56d3fa93ef01704dbbe039d9f9bd := A283Jac.step 0 1 0x83ba9e58c724b44688c3a343f55ac5d6bbf37b7092f6f572ab7d5f5a0245af0da313ca1a7c575bc3e34a113bdef315d74e1c8827ae5fe7c8194e04caf44 0x3d1d03f h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1498451ddae5c61e4a524063ed3a30be1ca9e8b6fa69ce6cbd812717f04b64aa77cbc1988a7c00c6e66ea96d2e9eb9ca861efe48851ef9f68dfc711917ac6f184517 := A283Jac.step 1 0 0x4e6300a91bd3f075a3e1663f2dea676061abb4d567d7a38fbf3c9480c34647f31453919adf51d6b818f3bec61295071fbba3a19e5631b6e18538552420446a8daa1 0xc0746802 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x18dbcb6d093758228fb547b89d573cd5789915e4dc41b62940bce42fe50b0081c292e9f4024d2db69aec097d2d4b76d6ac210051c80a4187ee68e769f2a1b0f0bfcbf9 := A283Jac.step 0 4 0xae9c12fe7f33288387afdfb24b39e5a79a53a7d3eb839b3ba3aa926734db31f5562c2e815beb0da86539d711ac03cdf47ec96ae7ecd806b0ef582430b721aebf8eafc 309 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x1cf48403112c26f8c1c3f77a59c50d2be668d030834dca5e2d18050a8999c0a724d37848b9501d038d3aed2efcfbd58873375ef77d3d7ec44346c4e24da8c6c6d12b5138fd := A283Jac.step 0 1 0x5960364369441f038f8c1eb2fbefd97265c0b9e20cf33df75fd41b10ac106110187586f44f25a2909b4339fe62badeae95aec07ebb5d3e45bcadc42cb22f751257d387507 0x12a30 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1583cf77276a86952639d48af163e2e1769c31718c1075362a11b0feec6e369e31e5017f11db7f6130b6bde931a5c5e3de7f3bbae9562533a58153596c6f8d51c66e6758063aa5 := A283Jac.step 4 0 0x82ae654191403b98b486d45020d848fa42b697abe442086c1ce97efeef55d0879889369b751d548ae0e0c273e431064d1745b78bc7a831c361b72dde88debab242cd2b3c7d87c 0xbe38 h25 (by decide +kernel)
  exact A283Jac.step 1 2 0x1e8deb4bdd2e604e5c088f9ace42791d8f63b0bf24d2926a1a245db66c86ed01880848e1e4806a73a88660929e68b82a85ac8b180add3b278a60393f95dbb8c87fd13fd68bad9050f2 0x5835d h26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness64 : Nat.Prime 0x26e132769ba11d7a5f1fe7d46ddbf809531f23c21bcc0c0cdcff6e5c75d43b776eaaafbca5c029be0d898c001 := by
  have h1 : Nat.Prime 0x7aa4ee5 := A283450Pock.pock_of _ 2124 2 27 [(317, 1), (191, 1)] ⟨base317, base191, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3ea25fa9845f0081 := A283450Pock.pock_of _ 0x45ca80 2 62 [(0x7aa4ee5, 1), (7673, 1)] ⟨h1, base7673, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x550af834731 := A283450Pock.pock_of _ 0x17f7f0 2 43 [(521, 1), (193, 1), (37, 1)] ⟨base521, base193, base37, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1626a355cd603460fbb8646643e539f67f9a239104000 2 354 [(0x3ea25fa9845f0081, 1), (0x550af834731, 1), (0x4ce1, 1), (1153, 1), (769, 1), (521, 1), (193, 1), (37, 1), (17, 1), (11, 1), (7, 1), (5, 2), (3, 1)] ⟨h2, h3, base19681, base1153, base769, base521, base193, base37, base17, base11, base7, base5, base3, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness65 : Nat.Prime 0x88ca13981d36edeeede0102bb27757c38d3e5deec31d6f35789a367a5076bd7ef38fe183ceb342a3b623d33d5542159759d72a7747d93853420781f537d2a3ce9888e1f768d711642bf5e5fc8abe4178bf57fa972a7da55 := by
  have h1 : Nat.Prime 0x15f4b0d39 := A283450Pock.pock_of _ 4200 2 33 [(8609, 1), (163, 1)] ⟨base8609, base163, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x17bdd15d24cc3 := A283450Pock.pock_of _ 0x114d2 2 49 [(0x15f4b0d39, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3585281cd517caa2221b193 := A283450Pock.pock_of _ 0x24119123706 2 90 [(0x17bdd15d24cc3, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xf52a9dd391233ba6fe2543a20d289db := A283Jac.step 0 3 0x39bdfc1af39eb32625e2a65fb63b76e 0x494b1055c h3 (by decide +kernel)
  have h5 : Nat.Prime 0x17770016834f3cadf3a3320f43e3d3a94a7034500c1 := A283Jac.step 0 1 0x4d90b636bf2946d9e0fe922cc3455f8c795e861bb6 0x188070c14d00 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xc30d30bb2382a865f93c8ef8f87f82512dfe78460047 := A283Jac.step 0 1 0xa0a961cb93801b82f53ba9bf2232a3b86ee0275cd66 133 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x9e7ab7980cda28d2da8134858c7de7857cf7b028e73ef := A283Jac.step 0 10 0x4375b7dd72936fc049e7c0f140700b3a576c87877e14e 13 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2f30d712716f37fd19cf2e668900d8b6bfdc3f1cafbd1bfef9d := A283Jac.step 0 3 0xf254ea871f022c0baec1ed3839ed5b2b8b6ac65531f93b9ad4 0x4c3ad0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xa4717b0eec5ff7f984b1717f0e505dae257cc4d85ebf13fc71f0a1e285 := A283Jac.step 0 3 0x3cdfb4c8085ab9ddd9988526abe41baa4a4b674347ad9f2b7f244a2659 0x37c11eb9 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x23723c513b6346f738835f4a2243ab360bf24a7321194c6f22236a6046956e459 := A283Jac.step 0 1 0x77d94fb91bda5c1cc220c65252089db4a49e0e59e4863ed0bd220ab4cab0b7a1 0x372e7a3 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x4a25cdc982853f6a5420db1c00e5e24cb9f5b02a57aca11c38c88c0188c3995751ad11 := A283Jac.step 3 1 0x12597d010f8b46d9ebef87dbe4cb5d33b6f1875514cce9d8c5c899be881c3aaabe138c 0x217828 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x5caf413be3268f44e92911e3011f5adfe87252e365d292ef48904f281216b8d97250d71 := A283Jac.step 2 1 0x2b8b4aef648b077a00d6c16ff728966f7b27d84508372f83a6a0d4e9cc0e0b52570a8d3 20 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xe1eb2f01f9adfd37f8541b9952bc6d81c694e02468b04614d988acb6b0f696294f1aa93f := A283Jac.step 0 2 0x531c273faedb2a5d9e8cccafc514910acee3e5f33a3091d0e3ae0c1ab219bc51215097e6 39 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x6d6deac4f4f046a71c48bd5e4413450adc30150735869255a92031213c9efd7cb63bcabdbf := A283Jac.step 0 2 0x549010f84384a736272e5ade66e1b7a2cc163c72c8e7eedee09e4b2d3a1602e9911f01654 124 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x19c46d782d163efa0418ebd8c8a69ea016334c46466311f73d77d5d89d27ae432031ede9ea2265f831bb0d := A283Jac.step 0 1 0xc2410c9713c58dc00c0a86c7d451ccf2fd43b64d1f32c6c34f48aac4e82e383b78ccdde2cdec57d2cc911 0x3c47bd665b15 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xeb2066e89b6afea96563681a26f06774ca941801424ec29ba4f5066f54693ea0508a6094732a1c45186d2c7 := A283Jac.step 1 0 0x35699dbff47a922cf9dc61987a0b4ac243d42a97265dfcc13d347ad45b28ca7d1493705c7626888c9ec8e7e 146 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3283f61bf963fcb664c85b5d9e5da63a1785d128453f1532c841c47c035d8704d7dc23f44ce170dca4f8f4655 := A283Jac.step 3 0 0x18a61513d7bdb71b088604e282a981170b07758efe64e104bc680999da98b8a39659f027253f035c6546c5cb1 55 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x5c5c2c26f9063fd4676b1bcec26f95dd09bb63b702e7672dc4ab9a395f1a64937f39306b8eb4dbc5cc099277e4bb2f5 := A283Jac.step 2 3 0xa5b6dac919e5a0582475d96b24295c20fbeebdd84e4835280834d7757290c617146599961d824e7322d7c80ffe1d92 0x1d40eda h17 (by decide +kernel)
  have h19 : Nat.Prime 0x502530f21747c0f9a0cc074f8ae5fb63d18e70e0c019f8172d56e4236efd685b78e77d374368d97ff4ccc451ca7b925bf2193b7 := A283Jac.step 5 0 0x1962c68dd7a9e075be9107907a8f10a4f2257c16f7c58121c953a0a026a23d75d904e2960e0a1df58ad52ffcd57ea0d0ffb71c4 0xde24c12e h18 (by decide +kernel)
  have h20 : Nat.Prime 0x123fe7fc303313be1790556e29c5cc5543b8aa4dfd5e29d0ef0ff64b1d241d5f1ab6e4c14eb9f8ee6c091389e84c83b017abad5fc57 := A283Jac.step 1 0 0x396f996752f09fd1eca3672b15a49c680250d61bd9d0f843ff42fe8823572c178643ac5c2b28880c568bf4903e1be836d2d11f5e58 0x3a4b h19 (by decide +kernel)
  have h21 : Nat.Prime 0x367e16f52d3661bb9a4940f4d45bda379ed5aa363e0d82af0a5bfd091519d626cc4f08882d44fe437190fae4c92dbff104a271e2092c3afa7 := A283Jac.step 3 0 0x654007eb5277f14639136ba67d84c71dcb6bbc049d4bb8ebc6b59b244519b81ad941e977b72245dca8950f5aefe797da62c422bfa9ac0856 0x2fc6761 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xe2c0bc9233add8896e8c74811090e015f16c2f9bba755fd98683896cc0831ce1a837e4a246bf65be51c61873e08072f8a529b07e9457ee1576c06205d := A283Jac.step 0 3 0x19356ca5e4d0ab7853c8137748feffdc135577b9cbeb1fde7c3f7a43981aa0bc6c5c92f9b4da47350398434907ce5b2e522e9c4ed4aefc4a794f2a7d7 0x42942a257 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x237e5483d4c1387e31e0a08cfdc8c2f3e4b4cd37cdb51946ef29aa022134629a7d98cdcbc3b7e5e3dea43fd7aef891fbd283c4514eb374e23d87ffdedf80e2c6adfd28b := A283Jac.step 1 0 0xdf8abb53a739319534d40760f9aacbc63e4401e97be3347eff92dc3ea48feeff84e958bc87cbbf920802fc895f5b06d2d8b39d1467f0447d7187a9a1c06c1bbbceea69 0x28124e768c1cda h22 (by decide +kernel)
  have h24 : Nat.Prime 0x6f2fd7dba9b7598373f385eab97c8e2b3253abddb24d9c36e7d5812ecc7556027009828e1f40b4093e771b7e65225d0e668d2a0711e1295d327ae0b7140a56b60d4098e5eae33553cf := A283Jac.step 0 1 0x2e6de993ed5fafef25e8be9e3921fc22e4a3f6096dcb313fe70c5e54a28e538704954612dc614885e977fefdb95ea6a5e6573cad40e82be1e3a820954e66b53dc0b7512cb79588d4ed 0x321f21cd485c h23 (by decide +kernel)
  have h25 : Nat.Prime 0xfa2ba5ae3ddc8967c4e3ed5021583fe1313c42b2d12e9f7b89a062a94c0801857c1565bfcce17b6daa71990968322eba0d5d3bce23b1238813353ee916415566c8965d0206d2cd7fa0d := A283Jac.step 1 2 0x25ad83c05c7d9e0df71ee3e1c333ee0a030d589c7ac344fdc9e820f8d4ca2153b6ba54b9d8564f62d0ef15879f84192a19cec85d200f6ecd1c326afd332f2f55a10e1d09bd7f47dec46 36 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x6cd2d4861770dad55fa995cf07413f699946d29380f663e7e112006adccecb896cc5decebac205c8753c698efc43acc74b34735590d0026590bbe5d15f4e6bcecdbcac1c5548269ebd97e27 := A283Jac.step 1 3 0x2f7c04513685b3ff4ebec528429a037475abb3c14ad42c43d083df704067af00267f0c466b28253c39806a6baf0ebebefd57163f369b79d0d7f4a1dac9afcf94524bc111d684f17cd21c749 0x6f5c h25 (by decide +kernel)
  have h27 : Nat.Prime 0x48a8ddb2395759e0a2270aefd60e925952cb51ea25ce16a500db4e9755ec997b072a94a37b314f9699eca04489ddb1cd2bd85e89c80fe930d3fe7d15751d9255b32d428fdcb85ca0aafd317c519b65 := A283Jac.step 2 0 0x436d4b67b1a6ca33e8c9db0dbea736908f6dab132ceeab8049032f4763a036aea55e2f19beecf681e8e2b5f5fc3a8d19efc96ce8acd34bb29e322880171848c05ca11ad1e290282b01bc7e8e4bb95 0xaaed452 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x7548a7bee94b524d6c0fb335119d6423319ccca6ee3423eaa9035ac456d2d80e51556f8227b1148d275b1f9b639d241f8f64c9902d6af3e56c15e73166d1dad3130eee2b8ca102e049adba7976fc14de2c87 := A283Jac.step 0 5 0x369a766f979c6fcafa843e64d47711aa4908e6240ff8e8d09426da910179500c9d093b11060e927944be71ed8e87589a131d11b2408d5642036ca271ddc5bc49a8f6f12c1401f969f26f4f1042a21fa1373 0x19d392c h27 (by decide +kernel)
  have h29 : Nat.Prime 0x7d127ae296c952c4903cbe1b97c8d7c987e8363e04059a4d3e3c93cb6096d86744bc1be9cc53d6ea86e425d258dca5c5816f3a875531928b0a97505ea53dff0aabe6418344c38103caec7ef2b69774da1a65fb := A283Jac.step 0 1 0x39d399ae60b554986962b894ccd363ce27f86b600d2c56b1d6258053190fc417d5bbcf157b310faece1d8bf2d20594e10e1dec5f4b18cbca6192ff1dcba140fba0826e28f5f311d0c309c66eedbeac875c2709 273 h28 (by decide +kernel)
  exact A283Jac.step 1 2 0x273ed3e80ceff23db3833d7200092b0538b7a574bfd5210f866f76eb98f3889c71445b822c1f5b87c61a2a20c2e41f3ac6ab05521221898d10d5a2c9cfbbdf8b5cd5d4c457ccb70f9f9d7cd1bfbbd9f47cbd5ff422ca828 0x117fba0c6d h29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness66 : Nat.Prime 0x1aceb1f570f720f1db878495e9a9b069d0256993d841c84fc0b73bb1001372503a683cab528ba3d89bbf68e8965c61e83e63f1560be76758d1 := by
  have h1 : Nat.Prime 0x31a99 := A283450Pock.pock_of _ 376 2 18 [(541, 1)] ⟨base541, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x18d4c9 := A283450Pock.pock_of _ 8 2 21 [(0x31a99, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x32096737bd := A283450Pock.pock_of _ 0x203dc 2 38 [(0x18d4c9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x293a5 := A283450Pock.pock_of _ 28 2 18 [(163, 1), (37, 1)] ⟨base163, base37, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x74f0862b := A283450Pock.pock_of _ 0x2d62 2 31 [(0x293a5, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x117198671eee98d52b84b := A283450Pock.pock_of _ 3126 2 81 [(0x32096737bd, 1), (0x74f0862b, 1)] ⟨h3, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1d5c1162902fd57bc99ef3bb := A283450Pock.pock_of _ 6894 2 93 [(0x117198671eee98d52b84b, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x1f2484c0d8897d26ca2186f03f45 := A283450Pock.pock_of _ 0x10f8c 2 109 [(0x1d5c1162902fd57bc99ef3bb, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0xa3301dfb9a60509a70adf22e66b0132509 := A283Jac.step 1 2 0x3002f84b0e900b2f557abd4b53a9ec7341 0x53d71a0 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xd942c85 := A283450Pock.pock_of _ 1804 2 28 [(431, 1), (293, 1)] ⟨base431, base293, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x1b28590b := A283450Pock.pock_of _ 2 2 29 [(0xd942c85, 1)] ⟨h10, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x91d511b := A283450Pock.pock_of _ 1250 2 28 [(1723, 1), (71, 1)] ⟨base1723, base71, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x39830d8a37c6d2ddc071 := A283450Pock.pock_of _ 0x3b7af0 2 78 [(0x1b28590b, 1), (0x91d511b, 1)] ⟨h11, h12, trivial⟩ (by decide +kernel)
  have h14 : Nat.Prime 0x17dd98fb60a20faa61e62dff4a547 := A283450Pock.pock_of _ 0x6a3b59ca6 2 113 [(0x39830d8a37c6d2ddc071, 1)] ⟨h13, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1c319e45cfd3da99e5adfe433f38b4d5ec453dc8901294f99f30 2 453 [(0xa3301dfb9a60509a70adf22e66b0132509, 1), (0x17dd98fb60a20faa61e62dff4a547, 1)] ⟨h9, h14, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness67 : Nat.Prime 0x8e29123612c3a90886785c8bd1e570945b0d9349224332ffc2d13be12246507f865ba77dba069c8e632001f2b0b7baeb9befc6733564d9ce9e34556a3602e6f2d10d8c809f78955408acd4b785628ced1065c7362d07e18d3f05650f1c56ed9 := by
  have h1 : Nat.Prime 0xb78e33cf := A283450Pock.pock_of _ 0x4d16 2 32 [(1381, 1), (113, 1)] ⟨base1381, base113, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x58dd7d := A283450Pock.pock_of _ 892 2 23 [(6529, 1)] ⟨base6529, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x315c8e4ec5fbc5cfd17f := A283450Pock.pock_of _ 0xc6524a 2 78 [(0xb78e33cf, 1), (0x58dd7d, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3d179f5d58197fa63afd53ebb1d25b9 := A283Jac.step 0 1 0xb8fa5ba2316dd46f1dff0b3f47bd02 0x13cd692f071c h3 (by decide +kernel)
  have h5 : Nat.Prime 0xc7536d6fa36a084642b6ff4d6770652d3a31 := A283Jac.step 0 1 0x1b32a49de432a5a04894a9509e9787f185cf 0x343407 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x384468f0779d3a7df56cb850e021e17b2b1a1389 := A283Jac.step 3 1 2 0x4844 h5 (by decide +kernel)
  have h7 : Nat.Prime 0xa8cd3ad166d7af79e0473e3b90ddc35b99b98a67 := A283Jac.step 0 1 0x4db490e96db56bcd9d03ac145f4d6e2b484c39cb 3 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xb033b7f726c68ca5b297d22ae3d22865c7750ab8a60aeeb := A283Jac.step 0 6 0x2580084413c14b2ddc3e66da8e322aa390970b179dd74ac 0x10b39214 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x3a496bb7daaca7e083dee6bebef7ddfc79357879d044777516fd := A283Jac.step 0 1 0x13972d95b2b8cfba282292d5dbda501df87753c4c6a2a8311218 0x54af0 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x7492d76fb5594fc107bdcd7d7d64f692ac753d101e517c105b47 := A283Jac.step 3 3 0x301a8b12d3c8dcd46c30194d0379079ad5b0c3342b4a988c0ce6 2 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x5964dad4d9c10cf8b63fbca44b379c6c44e23064747047e4c52b8e3 := A283Jac.step 0 4 0xcaff39677539bdc47305574f6c26e9fcd660f58b8edb1900425a46 3141 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x68d738aef78052a1fddaba016f20a99ee7534e2361a2922f15086995162e9d := A283Jac.step 2 2 0x10b2a386c54918b46593b09ab4bb3ed24633dcb339c74ff0a63964f01a4804 0x12c3c3b0 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1f5b17a3a314bb9ca00a798e37dcec425cc66d5dd530a468fb25e06918f571e8b309ef2858bc7 := A283Jac.step 0 1 0x2c9e5048494b4bd193bed1ef955ee09c4465a1322765beb94261fe1e541a9b94ab7475520d52 0x4c908d03197fdec h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2b8928fd5a60bc5102112b2fdf3e04244ff21d3f7902854c5e6b151d5ad77c4bd97515889a351f2a1 := A283Jac.step 0 1 0x61b9518a8401c443abbf905406d5cdebecddada4d9d5b32ce8c2c50849901b5be9fdeba9f8ba8486 0x16371 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x15b855eb25eef2f38a4000c3ca2838a0fdc29287828f97e4be88f4ff76bb1fe91150ac4b0bb0d8d912f85 := A283Jac.step 8 2 0x65deaa268a6edbf79daea85cbe22cd87a0c28a9e05c32d94b6e56e77ee7bfd5d5d38f2bcf86792dd9d48 0x7fb8 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xa9aeba1ea4b0e1fc41bf838206c713312e6a1876e88989806f33c146f35ac026145b7351059a8c4f5ea30bf74e2f := A283Jac.step 3 1 0x2aae249216f22e5bb668f1fbf1a15f41343d4fe0067f76ba059e43db7ef9c3159f1887921c0a5ca00099691153ef 0x7cfef8ee h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3022089b2bc30de6a4ad819f9d08adf57234c7f710e7edb12a2043efc200cc2edf7d5f6688dd8775a09a14e437e3696ef := A283Jac.step 0 1 0x84c7b228037e6b1f72dd6477e1877da855d37f9c90ddaee94331d7dcac8ec83f253551831217d757676d78a6e33c52fe 0x489e4 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x155fc38e9ebe28c33ee721139e994806bd85159eb36fcb8e21b4e4b69a963a3021302d0d6f780e4bb879b40be08224b3cea2292985f := A283Jac.step 0 2 0x87e41e0ff6b4c034962bc934bba431f1247b231a2b954f2b6dda442ec3627e20682090e50db11e283a82eac1961b7efb9bb43121ca 0x71ae233dd3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x41adae14ef114b404c63fcf2099198a3f5aa92fefbc11fbd34b9a68f019305fa146f8cc5daaf9e18705e1723362adcf4b394d13984301f330731 := A283Jac.step 0 1 0x7ef3eea0a477d87c0cb4553043d468e78b2a8785d0223cec10eeb7cb5994adad804adba9adc9158b215d7adc21dbaac0b367a28f5e5c56618c9 0x312a38bf5f h18 (by decide +kernel)
  have h20 : Nat.Prime 0x63498e29a56724c2337b2761e47719bfdc60dc377694f2fb06b4a6ca2f5b213beed267d5f605f024761f4a638684fd09bea29a3f91bd3a2afbda5b := A283Jac.step 0 3 0x223db9fb6742468f34e18081dac4480a3bab96222f0729aa0851a64da6754670d34d8d5334bdb146c0081af907b728df72ca420c54ca9843d2cecb 387 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x1bbf4f14702e7573b492f86a86980189855d8305407e1d5101315b04af8ad967035da7a1361860f5e9b990425481fd0ed347bbd11112ebf4044350789d5a8b := A283Jac.step 0 1 0x2ca27c9e3ff1951dd8f4f4fd6a20a07130549519eca7254c02caf92217a3fb4e6cad81c9f51574f016f86bcf67f3f579064778caac831148e958987ba258 0x478aff43 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4fc0cf7beeb088f6a174aea3aefbc7eb15a3d726886e7ca3643dac6c67ce46ff7ffdbad6c4718beee83bac9d6bdecdd14e07b0b2b7b62a8698f8bc184637a17ad := A283Jac.step 0 2 0x1534cf73bce387f99f1fef7a3f34e8c13c5ff26629f6fc235dd1cbcc5dd847e3c470b7d34425a1e651c397b915d0965c7312f3578008ba06fa6632527635a22ec 0x2dfd h21 (by decide +kernel)
  have h23 : Nat.Prime 0xd59fe8a05c7bdb72e12dd4e542c9a6875821808d6a95eb25e1b084ea020eb6e02342aefa6f9cff001297f7411ed0e096298f7fd160c2370aa20239b592c2ab31b37e969365b81 := A283Jac.step 1 0 0x498201df5cc5eee0f902d6be784b5aecccd30292a003b2b6f28631b0d7e851a6c9a6c419a07734350daea10d9e1953e598c73f914dc7107ae8a99c41e229d4efa2f2d5be114f9 0x2adb6eeb6e96f h22 (by decide +kernel)
  have h24 : Nat.Prime 0x12afe39e1cac6efdfa844d7c10e5d7a9940ab5b4ab5a5f06aae1601955f6e14370c618b856faa5a3691e8effe72b51160eeff2d5d7f6b24c8ec1b82b1c0379bd3bccc19f625bec56e6ba8b := A283Jac.step 1 0 0x426b0a641f4b618028c29bb9f19b51d691c4928aa72b2b716cc0e99cefa5d86a2b448cd37bab224d348f0cd2a8a6d2451c40eb275699a20cda4dc3a2a0d998d781e0548b51ffdb46e138d 0x1664d6b38 h23 (by decide +kernel)
  have h25 : Nat.Prime 0xbd34e0a0e251e3cb887b90882b172794faec6fc546f302238229ed008663a8cad5d5ba4a70aa9048066fdccca3eb1efddab5118a79376cac63f1f396bd53dfc3c96c91cdad19770172de2b3 := A283Jac.step 1 2 0x5dcdccf04ed56029ac80baccc1c39fb2678f95b599da32d4ad361da875e2811f17b50c1174765394e9064c7adda8c5d44dd4dea97f0d659d46cc79382d76fe04d63ffa8cbd214683ec8dd2f 162 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xa59b19322b5a9e42152809e1bddb28306304819c0eae327ed8957d98aba8c0b4b3ebc113688c67ecbdb778c9413116011974172b334b140a02e0f51db10ab6f527cfae19edc555a4fbbccb996a1fad := A283Jac.step 0 3 0xa35c370879c6f159a93e6c863d7468a49dd7650a8ad8a4f7839529263a85dd849155cb541892ded2d070aa36da7b4dc976753761ad7e33739fe628f7aafd4f55a7599ec95c480e084445358ca4d8e 0xe0115c3 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x1908d1301083c3da7758bc766b0648344887e763ca4c1f4c22d7a12b7b3b1399910ecc80e216f199cd1a72cdbc280599ea9f7227ac2020c1b357d1416e896721bb0b33ed4972347765a0201a3b69ebc08f := A283Jac.step 0 3 0x4e550cb614f9ff6ffe7a5d20a9e92ac149963e14313d377c9e395b1f6f29d7ce7658baa291bda5aad370b220b64f59d0ce9802f569247f1e8d22a8a05a2d7607d30d31f5aef1342a927fef7abc5dfbd78 9907 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xcd4563a85235ba2a1f1b0de29d554959c1b4c81de4d157076dfa6b1b47631bdd20ab11a9613e97ea441fbc2a250a08404ddff39c8e13f8902fb851e79b8a00bd4c436ff44c47a1332b514a9c29565c367aa1ef8a28b := A283Jac.step 2 1 0x2939c032e1e58ff6ff7e603f4c6bc8ae85e1652721ed3bfdd2eb6a205145b7dfea0185c6bee356f122133324d7e2099f162ccd594d500bb4d6bcb0f07f83eee5d98361b0ea260a4215e97b325b75d00cbaeb053cda 0x833156e02e h27 (by decide +kernel)
  have h29 : Nat.Prime 0x1f5f7fd0690b01b1bc8b28f258f5c9b07e5ee8284cd2894b55eb6490ab442f9d76fa6e0c7aeb97a2b4b20c84799a5f81486158c3ae41e8342bd221b72e9016e5a2efa2f86e6b9aa7596d45614a81b6c703584173be961cabf := A283Jac.step 1 0 0xeb0013a84302dd290c948284c461e47d1dec14fc75d8620201768fccbda5cf74ea471b03963d597c25235bc9fc1662716beb159e9198181a17d44be6b715ebca099c981f6ab9c5997b04fc30bebff17a5f6da2683123cc86 0x272056 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x7d7dff41a42c06c6f22ca3c963d726c1f97ba0a1334a252d57ad9242ad10be75dbe9b831ebae5e8ad2c83211ad2b260bd7f0c7c4596fc29a964b1f4c9de3e2d36af823c6a1791c38a372ffb4e1724c82d302ab692bf7de6b7 := A283Jac.step 0 3 0x20ab7d0fabc98f025a925756c72bdf257b3f5a537581f7e82cbff0c66748352fb06d45075e1af847df9f9930e4be4496751adc3ac8e90dbece27a518cfc41069e71d1cd3b34f2489e5a81171a9eddb6a15ef82e0c6ca4f87c 4 h29 (by decide +kernel)
  exact A283Jac.step 0 1 0x36119b7b4bc8ee1e8e98847800b7969ae9226f622eca2a7d53d64992b2f2ebf8db5c8b30c99251c7230fed02dac6df374e3e0b9751ec26189d13c9dcfd39912d3ad63011a66211ea02284d7cc0d0796f42863c85275b58f0e5e172e3da6d052 0x12200b19623a67c h30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness68 : Nat.Prime 0x3a47838114aeb9b1aea660ada8941 := by
  have h1 : Nat.Prime 0x4137b := A283450Pock.pock_of _ 10 2 19 [(0x6859, 1)] ⟨base26713, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x67f0c081 := A283450Pock.pock_of _ 6528 2 31 [(0x4137b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xe97c1 := A283450Pock.pock_of _ 192 2 20 [(293, 1), (17, 1)] ⟨base293, base17, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x12add4a1482c0 2 114 [(0x67f0c081, 1), (0xe97c1, 1), (0x86cf, 1)] ⟨h2, h3, base34511, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness69 : Nat.Prime 0xc7bc1712b1c16ded54410b0ee35e019a5dcca90d0b94ab1ce539b868ecd47befe8f24cfddf4aac841ce8fb5aa075a980f97ed8f3a40b3765a42a25c58ab20bd022ea238facdf5e8979727a966106ef41b545d58d2c93e25 := by
  have h1 : Nat.Prime 0x6b77eb4a43 := A283450Pock.pock_of _ 6118 2 39 [(0x6d31, 1), (2699, 1)] ⟨base27953, base2699, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x3c737459c5b1 := A283450Pock.pock_of _ 144 2 46 [(0x6b77eb4a43, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1cc9d := A283450Pock.pock_of _ 164 2 17 [(719, 1)] ⟨base719, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x20630b := A283450Pock.pock_of _ 18 2 22 [(0x1cc9d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xf279843af := A283450Pock.pock_of _ 0x77ca 2 36 [(0x20630b, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x2f78d57f52c83a242ab68ebd := A283450Pock.pock_of _ 3396 2 94 [(0x3c737459c5b1, 1), (0xf279843af, 1)] ⟨h2, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xbde355fd4b20e890aada3af5 := A283450Pock.pock_of _ 4 2 96 [(0x2f78d57f52c83a242ab68ebd, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x4a80e9a90a1ac0315de1645b4579a3ce2d562e972ed8d := A283Jac.step 4 3 0x6f7b859dd71d0836179cba2ac100651a16f1e3a34b22 0x647164bd3296ddbc6e608 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x48c1e42f13de1fb035ae1c04d52fe1c5443a00467f60495 := A283Jac.step 2 7 0x172d18b4eb8c3945e9b994c083ff4a6378a5b88674cda82 250 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x3035911d7d68a2debf054e2bf4bc224539a3d4a36e70ca4e7b4439d2d := A283Jac.step 2 0 0x2de81cf46b4c77f5b30235523e2d59231863ff80af34347c4e5a8c11 0xa9a0557c9f h9 (by decide +kernel)
  have h11 : Nat.Prime 0xb1c5b412b388194ab648cce8491d3cdece18b1d8b9f8b7e9b2d452960ab51af5 := A283Jac.step 4 2 0x2db968b6a0f5d00f39101792a21549b5b1c42d99d0771846a871d741fecff263 0x3b000eec h10 (by decide +kernel)
  have h12 : Nat.Prime 0x310f7ff127d92fefb0740f5717e8ed123e8cf642900d2ea0ac53046da8667219503bd519289 := A283Jac.step 10 1 0x538f2bc891484bd5f8ed40dba1a04bf99f075ed36fdff9074fd2a4a9f853afd0cb42e5bbfa 0x46a63d3585a h11 (by decide +kernel)
  have h13 : Nat.Prime 0xde7f4b3cadb7fa66073e5991fb6f5b27bdad489623bbc98a6354aa062e065670f8587a4415243 := A283Jac.step 0 1 0x12245187d5824e5a1d069d7a80a16fefe7a9e193acd93bb27b79bde88cbabf43a62affa1c115f 1161 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xd0f8ae39cd687b3d336d9f400b96662d23356fdcb821db23015c03e5e20da6707223beec250833c05 := A283Jac.step 0 9 0x21a509d495388342cd9f73adc957d46dfe290431435b1356d15cca88b96e65062cfb30d15c4d06164 0xf070 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x343e2b8e735a1ecf4cdb67d002e5998b48cd5bf73c41126e6b5571e1b8461076f9f7b43d9d1f27692f := A283Jac.step 5 0 0x3c6bb7452c680d7d2918e408efa768a06c864a48fe9dc111813751f2407ac8b15203e38f09391add4 4 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x13203f49547de7b764f1c45bb3e731ad8c9e2bd379b1bebbbf2f4032ba9b8f30f9b1b71aa8f29e07a709bdee7894af9 := A283Jac.step 3 1 0x158ded2b4b29271a48de205c663615f2db260bd97ea0c62c937bac878e27ee49b276ff7d9b55b4e3d49879f91b635f 0x5db88d050eae3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x46b98735e42161a9001529e750152389ef52e634cce9ff3a960be9d4539a18ade05391469c0cc1878ef324509e100c306491 := A283Jac.step 1 0 0xdbf814c904fb31eb7549dde5f4dfb092d24c2a454bdb2cff646f92fef41a65ed4cec6fc54314a8c286e5c2b7efc175471ac 0x3b2a58 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x64a17aa26dd87f34b65e1cdf5fb213d102c5b40ca08ff1671c016d95d95fee4097c5b492e2d792e811474e4bb0065ddf41f6cf7 := A283Jac.step 5 8 0x10bbd8ece492e0e55ab8827ffe30c74e7e0f0bf575cb556cc7121cf729e059ff0308f2e464ac0d0b7a0c1edbc59a6412264d173 5828 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x7419751649af18b276ae905b8dcdd970d1accbfbd97651c8af85831d84a6ccc2b839b01b2c71037610ffa0272ee9b6db338e1bb4413 := A283Jac.step 1 4 0x2b71e1c3fe37f75e13a57300abee7efcc890f64636b4a143d9f7106ee3591d52b0f685ea92b3ec413a67b82c367171cda6109781c46 0x1275a h18 (by decide +kernel)
  have h20 : Nat.Prime 0x12e8b2c359178507566503a26c02e4dcdd77bd3d779463a2045d502b2f7e84e79b724aa48ac5d301d161ffd3c0808d2b6479faaef4af8cc1c23 := A283Jac.step 2 0 0x7ad4caccca9665a75276af4dd73a96fbdf44072e5d9ef2e41c217acc3ff431964f07dd0650c73a6757e3552092df86c4d961b62a164a0122ca 0x29b1c526 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x49040f42cd94d5a9553f7ac05c8b346738cef0a3fc054e12ea48c8cfd5d637745ddeff06ed2812ebe9c0213af8908f431949f6efac606019da114997cd3 := A283Jac.step 2 1 0x49544943ce757890d274039c973a24020804883536cc070f9a855fe537cd1dc6340d1782a26fb29e3baba38844dcf7ea5f52afbaa77181e7d99156431f 0x3dc873ec1 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x27489c11c6fc9cf6bff614c7d8b4cd9a37baa8af8c432efe499deebb24162b2d93a2501c5cb930f950ff31c07358a2644979553975de2c82838675d36904413d3d := A283Jac.step 0 6 0x1130c4c157d3eff31121520ca2a25ff82daabc05b6d815aaa4651b85733410ea5e4d0a4674de19d7e612cd95a6fe844575ab9d64981fbec900513ce4e3d243e42f 0x89bb5af h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1519588af04ee751eb23ec33421d43b9875489dfa126897a658c0a1b9526c41acfa70eb00d21bfb369de428fd36ede1ece480e4498652fd8112a3af9f668fe85765bff := A283Jac.step 3 0 0x1f74a58e7644a5984a46809d31a518cdcf8f258ce67912c1c6b5f0a79ad984255765b95aa3c2ea3d6fa4b9ed41357484c6e0c72d884e4883891daec6b7de8bff23100 0x897f h22 (by decide +kernel)
  have h24 : Nat.Prime 0x5465622bc13b9d47ac8fb0cd08750ee61d52277e849a25e99630286e549b106b3e93a0b77dd325af57e33b302f172a606197d669372446d15f37b4e8391ab7e4fb43d5 := A283Jac.step 0 2 0x2fb926d774c02fb95657f43e94c672a7819606c9ec86960a7e50eca42c2d2f2214dc819a16d1099833b193673486770b8e255459c8434580111023ee713719f8a78d5 4 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x73578e87559b132e832ad760e1c99309332d68b87d3077cfb3c3798cdc10e82b4538c9117659c5e422dc193791393e85ed16b338dc2451d6dd845b12d13fa8177a09964002b471e3 := A283Jac.step 2 0 0x12e7078f32600465f026c9f7e0486847ea07903e26d08dac8d715c2529e7fde818c077fb6f68ed20fc6c42ee9e7aaf3f81298e3ff0612e0a428551928854438a1d80f06833381ade 0x15dde78a6eb h24 (by decide +kernel)
  have h26 : Nat.Prime 0x2bc3f8adef6dfc3bd86969c51db5be0f3949b6841c8b7f3bde4cb8d3cde656690440cfde7ee5a280f0fb0c032f3ebffca984ad12372d892f0f255f46aa267251b4056423cee5bec9e1cff0294fc27 := A283Jac.step 0 4 0x133a751b5b6c6c582bd5e5c4e248894cbc515ad7d8b534b9d55bb78cae5562552d461481bfd3b78ad47df7b03c8bc7dc5d9aa06fa8097245fa7374b8d184f461c0c898eb42c12e4fcc2e0baf16fd 0x61230ee103dd9 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x125b26a9fb9ed23d9da95e53a390fce1e49811a3f2f4e5f23d218fb91da8ae97f5bfaaef229b12234d0dd38e4b4b6b41ce7eb4052865fef10c8c7ce25a2a6a065cfb7ba81a4821a69d009c557c233e3ff := A283Jac.step 0 2 0x589e60fec9044b617c48e4fdc978358c0b44d27ca225cc747f1e600468019f0a9d2e0bd8c6e183620ea86e0a94622882459f6ba4b827b3a9ecc2d95ddc8d58ca1d06fdc192f7c9999080818b44b8a715 0x6b5f h26 (by decide +kernel)
  have h28 : Nat.Prime 0x638635a1a0411be612d24b6d7ad61b18c3687fa4e947cebd6371f73facce929fe86b32c88fa0c65764d728a03fd49a27645a105e86a9d79b59f45471f3555870762cc1ff1c32a5259af8e0f3c26d12c56589 := A283Jac.step 5 1 0x9b69123b4aef227ec56ef514d732a6264019cf40aba0478d3ee02c6b6d2292b61511648606c867781616212ce448c99f63c80fea066ae19189a7d228d01c2febda3842f35ebc1c6594b8bb912f28fa2ca97 0x56c0 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x49f556abfa8bd27af2e18cd3713373ed32fd1644e46b52a9a102ad8ba015facbb0543050245f6220676a1c14c29a85a863176302497872b6b94e3adb8319935549ab18c583e13ed42c4c73c8ab2828f2db3288b20d := A283Jac.step 2 3 0x5eb98ef931f226719b19f83389af7ea554211112b34daea6eba44dd475c9aaba9f648c89237aac7b599b3faf22ad30c99375eef25f1d00773cb43500ce0f47ace24373a2583988607bfddb726de5acddb6adb3a9d 0xbe3d0a h28 (by decide +kernel)
  exact A283Jac.step 6 2 0x155b0847ecc8c9c3bb6046254c0867e2d31a6c6e7548b2832969073778c376afca85c767fd1828ca5e32f7d5cc956495985534320c9b2beb7f7b5b5c74fb9832acb6d648967875cb41a64fccfc5e81943377bb89ac0607f 0x2b35d0 h29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness70 : Nat.Prime 0x195b1c5b0291ea337a9808a26c6c7bea6ab204afa31 := by
  have h1 : Nat.Prime 0x118140439 := A283450Pock.pock_of _ 840 2 33 [(1607, 1), (59, 2)] ⟨base1607, base59, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x5154745 := A283450Pock.pock_of _ 540 2 27 [(293, 1), (11, 1), (7, 2)] ⟨base293, base11, base7, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xe82fd9 := A283450Pock.pock_of _ 600 2 24 [(3623, 1), (7, 1)] ⟨base3623, base7, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x10de3e59f8a468e0650 2 169 [(0x118140439, 1), (0x5154745, 1), (0xe82fd9, 1), (0x4c4b, 1)] ⟨h1, h2, h3, base19531, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness71 : Nat.Prime 0x4de10e4f3e48b915e83d5a6ed908e505d2f70aedb75e3a4d863feceab87ae0d8555c42eade7f9921ed8460c7646817d79e9736df08466feaaf64c19b569d566fc1ac1891371c544a4fec80027006bfb24d96128d03bc73edfb := by
  have h1 : Nat.Prime 0x4458538b7d := A283450Pock.pock_of _ 0xf7c4 2 39 [(0x5111, 1), (223, 1)] ⟨base20753, base223, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xbf3a49fb49fa69ad := A283450Pock.pock_of _ 0x2cc481c 2 64 [(0x4458538b7d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x99dbe1341beb572bcd94febccdae3 := A283450Pock.pock_of _ 0xcdf945f7f26aa 2 116 [(0xbf3a49fb49fa69ad, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xea0d1337fa83939a4d0247200d3fe9d36f := A283Jac.step 0 1 0x3c4db3eae715660245036d014782da2fc4 0x1856dc h3 (by decide +kernel)
  have h5 : Nat.Prime 0xaf1dc904463db061ee43fe453655dfea66ddd45f7 := A283Jac.step 3 0 0x1f048e452343f5613016ca8a155e032f718bcacfd 0xbf89d95 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xf43dd056ec3dff9d3975012a05985da6a232b6ac4e44ab := A283Jac.step 0 1 0x51cf90343935f0d04f9ed32f2fe87bceaf48e9631860f1 0x1650d9 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x11c2e2cec42938285bd11d335897e7aa326fa5730ff063bbaaf360931b3 := A283Jac.step 0 1 0x1e83e953f4dd4e933ed7bd7a65774e05ca15fc42921be158a004714bc2 0x129dc98149e8d h6 (by decide +kernel)
  have h8 : Nat.Prime 0x37295286481843f8d7a822c0475545f53e08cf6a3c90225672c4aa5b669e39 := A283Jac.step 0 1 0x19d8b9ab20870dbb04d647049e3ecc08078b35c0523f383237fbad59a76141 0x31b1 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xe1273ed49bc1555fea1b6287ed0f55c7399d775a734d89840742e967140e589041cab77b := A283Jac.step 0 3 0x6858e48bd062e72dff18c14a5812e8ecaed26f9142ca3606d52e5f959ef527b45f4f7317 0x414eb6c608c h8 (by decide +kernel)
  have h10 : Nat.Prime 0x189bbb9d3e730697f312ce66c35ec5aaa0f771615ebc8321062644ae8fcf9b889e6a05b82c13e8755 := A283Jac.step 0 3 0x6ad1d58432cc2c6f109415d6b1611167cbce007e502c2eb32008409559a340513ea6cd346e0a8d42 0x1bfad0d30 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x625652b95c8da759345826cca6b7b7e4d93cce141d0d0c2a7086ec2c1508773c19ed9a8818a53446f83 := A283Jac.step 2 0 0x3ee22b04fb3c788bfda6caf17665452e20ccaef34ea633e93ff653ba6582c9f99a115278c8babe398e 1023 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x6de886250fd644b5337f679a9a864fc22c55dc8ae7545d90934d16ad078e28cebedb408c987627bc9cd87564527 := A283Jac.step 1 0 0x29f947c85a85e1a146ba343ecc84386c0f9f4cfa587de5ff494e33b91e1e0ec3558d32280e4115770a174369db5 0x11e1f75dc h11 (by decide +kernel)
  have h13 : Nat.Prime 0x38abe52b1c2a7b6d6e8db16bb7ad41201edc45b79f47807483a3ff32fb9f0938a3d4ef98042dc1d57d428d0cc505f := A283Jac.step 1 0 0x1c004429198aef7e6989c5ee23fb906f8df4e39ba0b79cabff4698ab62f6591e16838a685f296c1d2a3d8f9cbda82 132 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x47789a99d8290015ae4d5156b5a3876490845c8bfde6f949c0d4ad8c56a6fde5b811710dba6b7bbb04b757f31ba00485e814c7 := A283Jac.step 1 0 0xd47dbd186e9008636217eddc55750c650d374b77cbfad99f712956552695a8fb262ce9f556265d1228445182f00a67fa0747 0x142da99744 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x26a6111ac2dc48a42c61408ad441e4c09ab6309618e5dd0c146141cf4c993bb2f50343b2574830f082461b3445902260a3029a9edb8d := A283Jac.step 1 6 0x1196f6dd034b5654a5b884cfa97b2d61127a36c5cac0026b481da2ce3fe97d754798be3bd0ca7b742dc05889b45fed657fac008f835b 0x8a6f3b h14 (by decide +kernel)
  have h16 : Nat.Prime 0x9a63b36ca7db3a94a4b9e5a5583501a31a2255ac2e71770cbba70f35a9ebda4b275d40a0bade6f75faee56736f8f9628dc7386c7b73a74145 := A283Jac.step 0 5 0x393c73188314fac19cdee19336e5643cf8b766e23da5e791e8c25f459ec850706d89f2f3223a0164976f9a4ce9b3bf1797376190e60c341ea 0x3fea3d h15 (by decide +kernel)
  have h17 : Nat.Prime 0xf13bc859c6468b88416276d259d2d28ed8d5a5dd08914a03e53507c3d9aface79a76b5f36c3ccb21fbdb2b4c25620601da3ceb1d67947f5a1a1 := A283Jac.step 1 2 0x2175cefa0a9ee005b27262a7febf922c06a4056f2cdb74623f353e6071360a2e645193fe509881640fbe48fd59b9ebbda8cedd731f460e62c63 400 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x911d25eaeee5ce1ab66c47f00488ac3d3f9c3f0536d9633db480c857155cc46e57588838479958605e5c41c0d037eace055468db9f0b75d65b944b2d0f := A283Jac.step 5 2 0x2ef5caae3af4cd51ea1eef955a01f596eb7abd6e7890474b364af81faf9fa2226ffef19cb4e1ffb7a98a96c49a1a092ed0f07220c9190fa86f18d17781 0x99ff22a h17 (by decide +kernel)
  have h19 : Nat.Prime 0xc2991f207c960f23743e5f98352dd53e8f7552fcfc174ddee6031823b2e0a31d07830d9945d7ddc5d18e5af56cd797cfdf722aa5285493d56806f8b21808b89f3 := A283Jac.step 2 2 0x4171694ed01cb0b9788089659003c8f5b3dd19892f5259320cae662b75e9a244644ddb38d8cec9d7e44d839fbcdf783e40d495f83e2de14b35699041c4f34cb80 0x1574bfa2 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x6d76218246146883f16315c59de9c7f330b1feae4dcd1bcd6161bd94149e5bc0433fae0e94a08ab6e0cda5c00fe2c296e6ddd962c6f169384085b704b370d18799 := A283Jac.step 19 0 0x31b2c9f24814ea08c1f5926ea80e891361b21abe68fe4ef0adf77d2c9ac184859490224eeff22ee72c02919dddda3b98a640f08f3d7b86948bcf91d3516e0054b 9 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x52f38564b91b7733fced167fc1ab29864ae6e30016f56f11a3cc11aa37a00187b3ba75afafa1a85f946adba21fc9232ef8bd6bb658da970cf86a7c01de02ec85a591 := A283Jac.step 3 1 2 194 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x6ed9455c6932ce13e7e99d9d43d9367761e20a1c50ce839aeacba3663ce26ad857cbcfbbe9e8afcf425efa6e75c92a538652ac6a116c7004e035611c0d43dcbeda3cc726d1c7f := A283Jac.step 1 0 0x31a095ad505a94505590eb560366257a4a2cbf9628ab018089a69c85b8d414065232a85b64c71ffcfe8454e98b8063707f4df01c9800934aff6486788966a04db98187f9c7eba 0x15618829f8 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x8f828e0a49b9e4484968b52c104d00c1c2db5232f4a5bce5da262fc566a6e96fa27a3f2ae64c29ac0a76123de55f9c39f658df0c75a7d8ec74252916c9cfbfb4c453b817abd137037 := A283Jac.step 1 0 0x45034e6949c929877d3c8ea6985579c6553b337df86e2a8ced984af111107ea016ef648e699d480584999cf1cc8930441cf9b89207b7c7fa9f65faf701a6fc84528a1dcc226a6482b 0x14b6e h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3377fcd2aa1471ff1a928238012315dad6de62c3c9a8e3c43d8ebce8ade4cff92f33cb396273d575754b7e6c06d84bef472303fdc939f28fdfd51bd2774e7095d7e987488f4e558cdd539c6de1c443 := A283Jac.step 2 1 0x184517117120d5fc759907efabaad7a133cb3d5ed78a7054d57bbe9ce539bb0b0978f1d7829962f058876ac8baff58d67ff2a2277684501ac72da9a11742d9df1fd6021f6b17c6c01d42fe09d05f42 0x5bcff5c10779c h23 (by decide +kernel)
  have h25 : Nat.Prime 0x685fbec4a076b295c53da3d0fcf44ba997b49e16ccd27d95fd1a5600b5662f2d71b41f4aa8b2691beb12a43e754fb874b945f429c3cd38fb410fb2eb6c67529f305009ff30902d9bba90be9a5f30a4da155 := A283Jac.step 6 1 0x22a0bd9fdc861840b45d143bedeee857eed7f89fea17252a252a39814e81b262878ecd0feb1599fa3dc4fb09bd7c2a0d631ad0b6d52957b23b94ddbcf92a618e87d2e43a7a927fa988776779c77e45e0cd7 0x207254 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xc07087ba87dad94423a9a60952626b80afb5037a09a4178c8aa88e914e7466fbc9a419b1a708f1cb79bd03d9e0544b26e6a9dc24aefbf4995e6b1a55c90d436c0b1cd4834d54e698b656be140cb493e50dab9 := A283Jac.step 3 0 0xd735c3b444d2bebcc839a8bed8b864a1c29b7a2cc5e44e1f0bfc6a6b9592f7a9b78e04b9d79fa93e4c874339f0845abbb287eb5dc083c8fbf7a8ab7ff66f74a06646aa0f584410ab1d37b4be61f390157e49 472 h25 (by decide +kernel)
  exact A283Jac.step 2 0 0x122d2807916eaff109ba28bb0ef13bee3a1fee19fe2e55a8fa81b77d0d0e141d0456c9a0bf092e8a4b351e29e6724355f06662e66253a89d8e6527c4d3f6962cac7fd6e8e8009d7dcaf14735a39bf2c702a4bec88b1d16b9c0 0x679a055444f5f h26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness72 : Nat.Prime 0x1ec57abd0bd162b4e1c7246df4a16120a8d5db7f5a96c8b5d7975ecdf2cec7a8ba141792c8eeae963bcd184871dde317403b5da7ad1b8a6def21034ff27f828f63c8955dd41a7d90c0f5f9347c54822d43821e683d38e42aafbdaf01 := by
  have h1 : Nat.Prime 0x95f43bdca6861 := A283450Pock.pock_of _ 0x81e6a0 2 52 [(0x9d97, 1), (7681, 1)] ⟨base40343, base7681, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1bce849 := A283450Pock.pock_of _ 136 2 25 [(797, 1), (269, 1)] ⟨base797, base269, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x22c225b5 := A283450Pock.pock_of _ 20 2 30 [(0x1bce849, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xf21a711504f61938b6fa4eeb206d5 := A283450Pock.pock_of _ 0xbe4209e84 2 116 [(0x95f43bdca6861, 1), (0x22c225b5, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1c05c21d := A283450Pock.pock_of _ 0x43bc 2 29 [(1427, 1), (19, 1)] ⟨base1427, base19, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xeceeafbe329 := A283450Pock.pock_of _ 0x8748 2 44 [(0x1c05c21d, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xaa1eb := A283450Pock.pock_of _ 30 2 20 [(0x5abb, 1)] ⟨base23227, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x91ac32fc009 := A283450Pock.pock_of _ 4392 2 44 [(0xaa1eb, 1), (3271, 1)] ⟨h7, base3271, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x127f9f := A283450Pock.pock_of _ 846 2 21 [(1433, 1)] ⟨base1433, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0xc42b255bbd := A283450Pock.pock_of _ 0xa9ac4 2 40 [(0x127f9f, 1)] ⟨h9, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x40d66cd11 := A283450Pock.pock_of _ 1360 2 35 [(857, 1), (137, 1), (109, 1)] ⟨base857, base137, base109, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x3a9ad1 := A283450Pock.pock_of _ 240 2 22 [(1231, 1), (13, 1)] ⟨base1231, base13, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x123655 := A283450Pock.pock_of _ 1092 2 21 [(1093, 1)] ⟨base1093, trivial⟩ (by decide +kernel)
  have h14 : Nat.Prime 0xfca51 := A283450Pock.pock_of _ 48 2 20 [(0x5437, 1)] ⟨base21559, trivial⟩ (by decide +kernel)
  have h15 : Nat.Prime 0x614f5 := A283450Pock.pock_of _ 420 2 19 [(73, 1), (13, 1)] ⟨base73, base13, trivial⟩ (by decide +kernel)
  have h16 : Nat.Prime 0x1d839 := A283450Pock.pock_of _ 72 2 17 [(73, 1), (23, 1)] ⟨base73, base23, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x6e5759e821218d75bfe9a773388f3a19772f35c648871bb35ae6403537bf3af1c5428a0ab06d9f3406fe795f00 2 733 [(0xf21a711504f61938b6fa4eeb206d5, 1), (0xeceeafbe329, 1), (0x91ac32fc009, 1), (0xc42b255bbd, 1), (0x40d66cd11, 1), (0x3a9ad1, 1), (0x123655, 1), (0xfca51, 1), (0x614f5, 1), (0x1d839, 1)] ⟨h4, h6, h8, h10, h11, h12, h13, h14, h15, h16, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness73 : Nat.Prime 0x72e95ebe7cb6e2a24b8861c4c00d752fe87aeaeb0ef219bbbd7dfff264721d3196c877c96740d05c9a3924bb79f71bb78b30fc19454b7793310782a8aa8f0c84009c027a848dce99bd844b83f258d847606a58f887ef8e360b954a7e72db5e5ff := by
  have h1 : Nat.Prime 0x207fd := A283450Pock.pock_of _ 12 2 18 [(0x2b55, 1)] ⟨base11093, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x9a5f1d := A283450Pock.pock_of _ 76 2 24 [(0x207fd, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x11cbf3 := A283450Pock.pock_of _ 174 2 21 [(6703, 1)] ⟨base6703, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2deba507e5a7470644d := A283450Pock.pock_of _ 0x4476b454 2 74 [(0x9a5f1d, 1), (0x11cbf3, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x330ba61eb1a29d6ad50e93d1651efd3d := A283Jac.step 0 2 0x171c4099b5d049af024b9ccf3a74a971 0x11c923b5c0391f h4 (by decide +kernel)
  have h6 : Nat.Prime 0x33ab4a3a0dbac9eac2aa32d66359bbd4db82bd5 := A283Jac.step 0 5 0xbab99557d374624445a649fa2178c141956209 0x103209f0 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x64ea8cf962d0d25e8434b3272609e5fbde67f4945 := A283Jac.step 1 3 0x25c2b94d49f34e88ad9da0894dc97e85baa88a760 500 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x21e07cb2f79bf99e9a81710fb8f27fc99e32e49cf733d := A283Jac.step 2 1 0xc750083b6d59cbac82eceb38231cf867335fb46c313d 0x55f0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1c93db2947b4bd351d559ff455abfd66de33ed743ec23b42df := A283Jac.step 0 3 0xe347de8ff3f20a7360974dcd887b0f34e00cac81aed2b9c03 0xd7f44 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xc2af4509387f48f9d7d751b0885ab67790b675caa2940093a29d := A283Jac.step 0 1 0x1a36ad0f5f8e0218f9d5eec629772124065bf8e90a18c8ce4513 1744 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1bcb4e2e5a815aaf60c22b0de57ee7d0b7b19ca33d440a41ceb211207cdc26d := A283Jac.step 3 0 0x44e1c439dc54e0226a4b9484e804cfc77ca29d89cd24ad55b407cb2e97b150 0x248c3fef8b4 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x2c792ef8eb913abadf32b0241c572fad653e91926e6aa60152fd37201f92da8fed := A283Jac.step 5 4 0x137c695ba4f4574955674ede6ffce1dc0813c424e8a4f345b77d85b0623a36fe6d 6554 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x148dfa48652e093c6cb8367e25e061d4a9984e306dc2d2b01f74dbf41eec4c0488561c010f := A283Jac.step 0 3 0x5448468dd7fc0c819a67e6afce39e9dfc90710b5ebdfe97b36852dde6784d67f7bcb87db3 0x765146bc h12 (by decide +kernel)
  have h14 : Nat.Prime 0x5154a97bf477adf638b62080ebdab6e1cbf44a95d4fd0945a6d7655e0b60427b8e37282023e30b9d4692ab := A283Jac.step 2 0 0xa9ad4ae7d071d49ae709c15b1ad0e0b3794c9e9cf9b8bd2c053da207f979180179af438cf237d1d22420 0x3f4f1b3acd308 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x8a051c5e4aadd94787dd92c8c83ff9bace8d6152a4a23c867636b6c56c6dbeb1c4211247b8ae6cd098b8be86d := A283Jac.step 0 4 0x71a712d57d0f10fb992d4f908ed3a50f630ea5271c50f0687c9e2fb90f53fc3f5dc684ba030b54af02d8de9a 6951 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x19e0f551ae0098bd69798b85a58bfed306ba823f7ede6c12945ba9a1ee565a9fe5be1b779b3242910eb0286b6b := A283Jac.step 2 4 0x747e0f879705147fc87218c0748a67ea3e6c8a3399cb32198398335c0db61861790837387f404619f702e27a6 3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x4da2dff50a01ca383c6ca290f0a3fc79142f86be7c9b47d56285d484733114c2d4374cca9bfbc989809ab57db89 := A283Jac.step 1 8 0x84276d5397660102129c93fa52ea231c00a14a8d2e20cff96e3f895bf0c7e02a8848cf5ea619d6858d7a1a5171 48 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1965de9b289ac9bab0ed440e83e923c9ee6ce38889fd36a0d54d0198df94b4337d7998b8d38548d861a799c370701498061 := A283Jac.step 13 1 0x4a2acca42931ce95fd8fdee0fbd0aeeb48fde70768624313961e13f3fdbab4ded1d9e7a5b5ad18eb1d30efb867412c5de3 0x53bf74fa h17 (by decide +kernel)
  have h19 : Nat.Prime 0x138be34abf46e8429acc0a017fcafc18176b733883da8cfbd548a7a6c928d4d5538c839e89246d45e68ec35050ec67b6831adbfd := A283Jac.step 0 1 0x541a186dff8b0c0c58768bcecb704099c5ac76c7f295a10182882165ff3c9526cc8e775c9f51585a25c6a7f88891d3d05bf6a94 0xc5050 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x17548d9b8f684b98808895d8dc56a8cf66d310836673d79ad4e9437202fdcc777faa8e2a15248fb9b8672934bf9e42dfa35023a0a5a19 := A283Jac.step 3 1 2 0x1318ea h19 (by decide +kernel)
  have h21 : Nat.Prime 0xc2cb98c2fa6433a1d7b42535b1da68e84927ecbd065650b424d0a482c2d05b433f99a655c30464268c18a7c840dfd0b28bd612f92a8ac1f0e455 := A283Jac.step 3 1 2 0x859763e8 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x144945eba625796485bfb1b4048297d6d8c659667b6df32d92a97e71e21c040bc6874d046de09b1da15a3fc587da230ff9ce9c0ca6522f1afb6271f1 := A283Jac.step 0 3 0x7c6b6afbe2b33a21392eb7435bc0c7c3b502690252ec379ea05579dbc974ac7cef95ab1ef21b304ffef4302ec759e45050e9fd3a42ce7e4e5944012 6825 h21 (by decide +kernel)
  have h23 : Nat.Prime 0xf870cf923ffbbb87c076f2ac3fcc14b61b72b4b1c98e7c8a1284368379bedafd0827d54174269703b54f26c0c464f8897f66930c18b2b0031073e82a8f2d35 := A283Jac.step 1 0 0x4251b571880e68d3f2aff35b5e5ac72dc7bdd0de9d6bdd2df2c253f71eaceabc8a0b9b0f2813d852a179cca3c3afe3410c58924a3348513c5d6c650c47b7de 0xc3f2c2f h22 (by decide +kernel)
  have h24 : Nat.Prime 0x52e55b995e58777b305d6c520e583129e085f0a7b986aa80cda44484b3c879177b535fb30a35ad9e7530544855af35cfd7d7cde281216099576b944eb30c51c91bf := A283Jac.step 0 3 0xbe4c309c69f58abbda3bc6be82ca24d33e4794aeb92a0073000f1c00bda85249d67906d2898e85d518806aac2634cdc25214c3733349f51b7eb890a55fa069ed3e 0x556b1 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x21c714e2ee416c2f622511332f784f88604c939f57c8af599bcaff2b52819fd7616f0240e4dfca623735c52fe8c0271961441c61cf84e928204ba283f9f60f09a51955 := A283Jac.step 1 0 0xf88ccf9a24deb7f306c094bc5b1dfed46ab79d405475f74383b827b907b4a08fd17e9498a137961721ea6555ccd193c5c55e4b98304791c0089d29e9520eab3fcf8ef 1669 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x163a15b17811d2e58a102e3a738ba62dd88643e0096ed1caf2316b3b0cf1c623656057da6e9c4ad2d7dc8ec35aca90f40b78f6cf14d57276cc01bd6debb331d1492d20bcb3 := A283Jac.step 2 1 0x2742ab310b1a4a0028f49c15cc14f27b3d25782de4d445e17f22b8205afbf75e9bf5d1ade1b9b91ab36d4acf29b559fd627ee0545fdc602764bb0a746f1e817413b90bf9b 0xa875 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xeaff17ff0d39a2e3a5d4934ae2e2ae92e5f2f456dc4776f911b56d19d662b86876210b8d428296b8bcdd47e609a7e2d9bd3a5b8ff6a6c5dcfddf19f21ebb6eb804f7584fbbf30195 := A283Jac.step 3 0 0x28af2d8d17021b63c559ce915dd3ec0605966f731bb9a9da1df1cc4a6240da3ba177c8bbb78b596190d5e59035976cce47138c2f856793b6f6ba43aee5d6f94b034e07cf259d0ff 0xa92971c h26 (by decide +kernel)
  have h28 : Nat.Prime 0x321a9588c43cdae7d37a5bcb8671dec2980115f2890548b0c8b3939bf3429a5b5db7b9ab850e61f89673b35ad1e92a15e58c6f41771fbbed2ce4079058038d13daf65d69e32b4332ed755 := A283Jac.step 2 0 0xb251f031ca02f9fb8f0c1c111d864c6b78e82c36fb557058f3ec05b5a7c2c73f1bde2d73f5848754d324da901e7f3cbbe148f95ee734421188de1f8b3d40c36fff46723c60c80a57a46a 0x36950 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x98e4b3c7b0cdc7412e72d03fd330835578d2993c2d492d19418111b0f795c505d9967e85b540a2b28f8d414751cb599a00e242f388daaef4d67516a5cace56d8f565e09d5166af3d5b7b3d1d8bdd := A283Jac.step 5 2 0x3013c8e7a3ef8df6ae1c1cbd0af3d5ca20d3e9c1384555a216bb18a3feb87c9cd138d23e3bbab1c6eec2de76ec6de1dd78245772bbd04ac3dcec407386a3503ee22f0c5a50722c50c05aff7d6477 0x30d310cc h28 (by decide +kernel)
  have h30 : Nat.Prime 0x1580294814dcf0052a882548f9b2d27804fd9d8c765e4a578d36267ce2d10fb4d29929cacd7d16ea4a4b0ab984255f43529741c00f127a44521ac76eaad755a9061fe6db775efa6f39cd16e56412bf := A283Jac.step 1 0 0x924f138e16a4fe4829ac67993180eb148511e873477eb7dd065d94f5105d1213658a2c6682071455da6941f59e98f0372f1f4e2d8fabb69f5163c0e8f10ddbe8813136a87cdef7a821b33cbd6759 36 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x53b853de6d42c2b6b1ba74a49d4f4ad1b7b8d4bfefe94b5c54fa2e1211c51ab7317846302f2f57e228d7081fd05cf7978d23633fd7c62a8b3ae9a4fc942d3c9811838b9f3d326e8d7ebe80387ddfd356333 := A283Jac.step 0 4 0x1dff29a1a7988c5c118def9598a1f3ea5f3efd828af445aa92a465551161f0a2478334dfc269ff57813005c5a6069bdd8b5f683adfc0f96d6f7bc317eb7235787638ce136fd5a46f7425f230fd9929ef9f1 0x3e4d2c h30 (by decide +kernel)
  have h32 : Nat.Prime 0x18f107d8e989a1034d1fd056e97cb1122b52baba33ea38e28cf1ae6359f91e1ad4163469c9e2f0cda8146df45d353d64568aa2edf0b706261978771a2ab7a6903e9acc811d50c629eb26763a84da4c0e0df76fdd7 := A283Jac.step 7 1 0x464f7ba69c80530b5ad809e45533d82e4cd5c1ff18696e978d8ae28d70787c1c477e44055d28a6262c9fd603ceb6cd379bbf1452b92d1a5b6319c3fc79a7e78eeb53f35c146df4e9a31e6dba10165b2dc9ede00d 0x4c4437 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x63c41f63a626840d347f415ba5f2c448ad4aeae8cfa8e38a33c6b98d67e4786b5058d1a7278bc336a05171729999737589d3070bbb85ac208fb473eae153ef23485309098640c5b8423c80dcbfccd3ce1472e01d5 := A283Jac.step 2 0 0xa4ccfab98d405030bd84c771d26f8911539f55dd993968b28b8c185532e55a0bc060867b7aa0116a5c8f3567a97842fb68a5b525ff9e4088172dcc7367060cd6ec3c2b5273f7c60432ac56c5ebd8245dfeb1c5d8 4 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x1a6c4250b35581de6a735080f81eb0f0345496756b8aaaddeb0b9f43a7937ca4661b9d19646a2e1d51804d74d41c431178506f0b5e5933135540a4bb4d7ab52bf18f0d99ee3d57dba27768ea244b9db53edc4fa91a8ec2421 := A283Jac.step 0 3 0x29da7291cf8b1728cdd19c09ce45858a4c16560e1378389101fdbe497f67a79c356b833982b5456d9edaf06f78c505045bcc9a3e633e5ee8455d6a83526b2bbc8236b5ef7c0a8a0aa041b3e1827678df223cce782aff68ac 0x43cd19c9 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x337c2b6320bebf71b1a93abf9bf64541b9e745bf41108c993269804ea238b7e090d91426a7118864ae7b206c80fa4abc3a109dfc0f6ea2aa414185376600ce6920c20aad83172abf1a72dd022f1d833e835ae3fd722bc5a62509d9 := A283Jac.step 1 3 0x170243006e7d801e1beb386e01a95d455bd4f71e534259241945107dbc926a7c2d1c3b14e20988905432626cfd49524fbf90eb96724ae8d920b01a8b6c9b11715173748f0b948164559eb123f926e9cd233eda0ec8227258e3e4fe 0x1f2d10 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x8f0abb8b28b9f564a0d96c78da0ff7eadbbfcc879d853aa0a14f9dba783414deaa6f1d3c63ab7631b9c395d5755708f25a495ae3a52720e6d45326531d2862ef4438265b0152da6cb995484709dd76a5885ef61f28bd0c0f523191dcd := A283Jac.step 1 2 0xf6d7d0ffb3bd6740689ec23ece7b57a872b5f46536581a4af54a58472bf3b091301274cc8b39a070a7d22354a7ec6cafa2e6ec4e06444a23ad03dfa3a9238d3572571087caa0be293999f66b60def0f19b38ce50ec39828873c716ed 0x2c74 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x143a908da9fe6c47ff0f3f6b07368a1b629b9bb89db2bb4e7f4ff65a42c7bd838d323eae6e485b7300393ccc73dc130a1bd8a42f48552d0378ab95483e3baef4672204d38e109b4c31a2ebcc48a253942775ae49a1e6b537758592d34cb1f := A283Jac.step 0 3 0x1435fa59f3c3d417a591c2cd61797a07230cb1a04934ee146896b15df364e2814043d5af3daa9e90534832c73c74e3f08fa141c6af27f9f18671429dbf94657b8804249759fb7d90b03440b769294a0e4cbcd30c082efd45a4a98720a8c6 9268 h36 (by decide +kernel)
  exact A283Jac.step 3 0 0x142fa75f031eb76f41abba620c0bf224efad132d1d91f8ee6ebb610a01c78b1f55f874b8400758b7b33ee2e4c4ed4f2a54c3e20a217830940fc97c8c192c6076d4dd9d99b4d8d899f09b390ba9b0174308bf97c782edfbd7bfd2d7f894cb4674c 0x5ae3c h37 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness74 : Nat.Prime 0x7ab77348bdf5deb8df4dd2d315ce979e391d1a1d8bf83eeab5718d681efdf9a8df469003e74d27a20945b06ba5cc78618ae3945e42c4cf9a787e8f4934b38e3eef28ab9edd1501 := by
  have h1 : Nat.Prime 0x17de1c3d := A283450Pock.pock_of _ 156 2 29 [(1973, 1), (1301, 1)] ⟨base1973, base1301, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x25709 := A283450Pock.pock_of _ 232 2 18 [(661, 1)] ⟨base661, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7e5be61 := A283450Pock.pock_of _ 864 2 27 [(0x25709, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x2c50ec0b0c53318171 := A283450Pock.pock_of _ 0x3c30 2 70 [(0x17de1c3d, 1), (0x7e5be61, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x80860faff2f274c10d61eab994f07d := A283450Pock.pock_of _ 0x2e670b9973a3c 2 120 [(0x2c50ec0b0c53318171, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xecc29eba04b8e9fd8e0f4a2499483b01f1386b := A283Jac.step 0 2 0x288a2f0bab9addcd51c1e24b31a2a3a0d2addf 0x1d797513f h5 (by decide +kernel)
  have h7 : Nat.Prime 0xd0c075439c3df3069ac4f1d388b4e4e72e5fcef45e2cb := A283Jac.step 0 2 0x817ba8c9bd71f9b052786675ea14f1567f940c2ee6ca 0xe1b72bf h6 (by decide +kernel)
  have h8 : Nat.Prime 0x70fd045452449a8ea593fc1f0c1d2240d4f9d323a1b8ed6571 := A283Jac.step 0 1 0x3076372a64a971f42f6845629bdb7d0e3eb831976e3bab58cf 0x8a8fd h7 (by decide +kernel)
  have h9 : Nat.Prime 0x469e22b4b36ae099277c7d936ad88bbcacc04a50f41dfd7dc49 := A283Jac.step 5 1 0x1703bb40fdd92436e539a0277c8990235cde036d8484058fc7 10 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xdc5b6b2404ebbc9f67eac2898527f6fcc1fc87d7b13fc2a86f6a1cd := A283Jac.step 1 2 0x56ffb3d9bee00a002e93df30754bb15525b5029fde762f050e39c82 0x31ed4 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xf4ef8a05f60bbf660020270b1faf035b9d85fa66c0c90970230570237055 := A283Jac.step 4 3 0x255ab2b7afd0784a96174c724b7d1b3673c8e5bb7e4d10c8aaf76e383d9d 0x11c8de h10 (by decide +kernel)
  have h12 : Nat.Prime 0x3d3be2817d82efd9800809c2c7ebc0986fd8261ba0b8ff89150a3b54ca8ed := A283Jac.step 3 1 0x1bcd21376420ab64997f509392d683e772853b982ffe2bfb04e06f1bde11b 4 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xb1b8afd730fee7be2b668ab04f5e48b686d80239f6e2cfbc64bbe2058f32d390b5051 := A283Jac.step 2 0 0x330cc69bf573a76525841bf9fa0fd71f4328b2545e369aa5638e7694b2c3a72797b05 0x2e6ff8040 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1542b8091e3c7e791ff12457577ea772d5e21e73674ff8e4bb6ed59dfbe5742fa4634ecd := A283Jac.step 2 6 0x242543d484d69f1bd05c783fa8c0f281dd6f1cfd2175b8baf28d2159d5532436d632e15 490 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x88e02911b3c935bb8cc45816ce2a45c82f3a66040ff73d3df477486f491805fcce23774b7dd := A283Jac.step 2 1 0x1ae65a890731294e2892f0f77f4a7fc7b995ac3634c46da8ec79959ef872462a41fa87d0ba3 0x6702 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x80522680988ca25fd3f812956147a16bac46bff7a7970a201eb19cab5fbb242683ded465fca01 := A283Jac.step 1 0 0x2b1b681aa3b9f18037b222ede05d2931e82db092163dc06f782baacdb975796c6bf1ca257534 240 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x82b42e8a985558b9636de061a1a2d715e408ff5312d2139c7599acb37e648c99b2545a55adbe6f8c657 := A283Jac.step 0 2 0x1e5173a2819e80e729906d12057faf9c1838e0252a11030789114e95b51213890ebe0bdc8a9881cd54d 0x104c103 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xad94e5908ae1e59bd2bbda369dbff4924ec3bcf3e92eb1a3ed1be53b61741f0d50ad35d418cea85add852781f := A283Jac.step 0 3 0x90f420c5ab15db2e5eda59b75b1f2b4ed2f49d926b04b49447c703033e8b1633423d284036717996d1d4502f 0x153fb49 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x906620d3319cc8ba2404b080a4a472fd7972c8c04a8f697e0f38c15f3e8bd39a38e21df740efa4d3400b38d0564f0a5d := A283Jac.step 0 1 0x36bdeb4c1ab34b426a34c3ab3f871047d4dc7f2b46f8819475e2f69cfdc1328a21dcb0c7f90a19c26429f7dd6831994c 0xd4f6085 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x23daacbfe278497ee87a1e559429716990262448cf6f6592082dc0c065b37633629cd3e99aa4dd5fa5a13359c66255170264f := A283Jac.step 0 1 0x206bd85655cb61b6e55dd503a5acd18ff8d7bad6b4198225ac2cdd6ba8b6e4a55261dc8f3aab22fca9f3e95ef19db62374c7 0x3f909 h19 (by decide +kernel)
  have h21 : Nat.Prime 0xa7246121b606c30bc45172236d238f127d2b92534cc2fa93d9b0ef9f35f6052af479fd61ba31f653ef7ebfad11b7cf38d718900925 := A283Jac.step 0 3 0x4b12e8d5084df5d1f7c499a60dc992d7cd03f50a5c7ba887946dbfe0c1fa6e9a991feef9c0fe7af60e7e16b0fe52e155dc89709587 0x4a9664 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x25c56e9b383c832fb6bb4fc51577db22f39d4aaf2706c7d44d5fc60783c70e2e4ab1ce009e2398ebb5f0b18bc6496900adc580ea38b511 := A283Jac.step 3 1 2 0x39da h21 (by decide +kernel)
  have h23 : Nat.Prime 0xc7b810f77d3af7292a962daa79a3e014af62920662bb3a5df19f8979e5f9b58b0352d61901bfb7f1997b8df6fa78f7bed47e982764fdd6d85 := A283Jac.step 3 1 2 0x549a h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3712d9351978531257127dc28447a2882c67791a9c082362930cc668f9e92f098c77f676f50921b22a0d306b62d940031fcf0feb2cbb6bc9a275b2f849 := A283Jac.step 34 1 0x16cf31ca48c8a467d5be61d1eeef58c615a7b65a15590a038637ec2a56364ee2fffdc92ae798742171ecd0b2112c12e780f74d74136908d3ec7cb8c040 0x4697ea911 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x1d9994b94c8f27dc23ca4554f3324f68eaf573d2798b272cdd51fd792d1cb4654de2565256e92d4c63ca6e5d1420141a977d1a3aebdade08fee20365f8e1dc4837faa34fd := A283Jac.step 4 2 0x8bb6f6539b4dd503ef679e07b4747a5d541081e3333ed596d0bcd09d9e84ed29387bddc89ed1b580506c464b69bc5a9f9c8a64c0897b27e83f5a754877e2c80f8cccaa3d 0x89970affc97fdd8 h24 (by decide +kernel)
  exact A283Jac.step 5 0 0x12a99bfd7f04f1e5ae9920127b20f291e2580541f57213d18c13feb6e66645d5ebed45785edec5b6825315efd8cb9c9c5eb07a52f3c5adf849070a8ea9b68c3e6962aa7dd2a8a4 0x42555e h25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness75 : Nat.Prime 0xb00d26a91b7011085b169096bf5598aca105cecf6e49b06c546084abc9b469d34645455de573bb39d8fb739e4d40a88230624bec4a4b989b08833 := by
  have h1 : Nat.Prime 0xe9319e1e1e8d8f := A283450Pock.pock_of _ 0x67b6102 2 56 [(0x8077, 1), (0x47b1, 1)] ⟨base32887, base18353, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4f507 := A283450Pock.pock_of _ 30 2 19 [(17, 1), (13, 1), (7, 2)] ⟨base17, base13, base7, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x77a9505d8756f122a3fc8c0ebe5ef9 := A283450Pock.pock_of _ 0x1a80003b9438 2 119 [(0xe9319e1e1e8d8f, 1), (0x4f507, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x3673aaf9ebccceeb654f1023b8200d2eb7ac53356b := A283Jac.step 0 6 0x1a1d1385aa67e42d2ecdcb5a3ab032594cd6dc882e 0x747e1c4be0bc h3 (by decide +kernel)
  have h5 : Nat.Prime 0x41fa3a45dc996cf6cebb0301a0b20aeb93ac7499c89cca21f := A283Jac.step 0 1 0x1027114c47dc6bbb41be1391eebd7ffb99c85e5dc0f79588e 0x1362fc57 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x11c8a135e0fcc9deec550eb1c60ee0d21a59233295e88e46c544706987 := A283Jac.step 0 1 0xb2a46b6f41fdbfe18ac9f3236fa09063e11e956abbe32b7039911954 0x4500b8524 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x8c60430ad5ffa6145ca8e8b6afec5d65e19c6ee28a287ba5bf6b3e92f990e71be957 := A283Jac.step 0 5 0x25a40c33f4a2c99de97b702c349b01d5e2abbf9e57809a525a539651b0797a62da82 0x7e4bd8e140c h6 (by decide +kernel)
  have h8 : Nat.Prime 0x1a520c92081fef23d15faba240fc51831a2ce8256a5664f3f973ee743f5169247b2d7 := A283Jac.step 0 3 0x3e732f56f780d4bc1c5f456e69822d49f2860dedc901e28413fc4b41047a8fa8ebe3 3 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xcbfbe16bbef77d5596a5722977a377b80af57ac452c1c235f2c8a6ba3eb6ca3804227f := A283Jac.step 3 0 0x4e69e345632151bb522185edfe84620b70949701cb06a6baf5d4e715b759500865d0e4 124 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1a5334f9dae191136a0915e0007cbc4b4672b111e005e1d418dd27bdf4b2992a8dc586df1ab8e1d3b787 := A283Jac.step 0 7 0x8b7e08822ca600c48fa381ac5dad39189d5919c13a44ade9149340663ee35d3cd3a7d887353f2d9febd 0x2109b60dc45064 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x221a7c1040863176cfbac6da47ada861881b8fb1771b87c8cd5724b0868df9fa8856fea94b47020b97a9d524b37f331d5d := A283Jac.step 4 2 0x3aefc4a493342bfdf2129732bff959e38b83886cc2ee94b40d5ae6f911c6cd3614e519ec4302b274625b3a4a1e3268a94 0x14ba45a1384c8c8 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1f4cdb2573418e2d600fe21ef666ae2581974f4aabd0a1d66e6af4ee32cf59b76dacd0756f5e2b0814149dcaa673ecaa90b2889b := A283Jac.step 2 0 0x665258b9c7a71a029a6d8f088d153e20652d37c07ba86316d14a80eac6d750da7710a08ce59761a5095a8f20b9f354593e4b4e3 0xeaf512 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xd608fd4d46f2f6ca28329caed9cc843658f93d250c84d7aadf6d41cb20821a3fcecad18a53793b782864485cfd79bb10a5bc505e4ef := A283Jac.step 0 4 0x3c9e4e78a65c30f973ae425e9f18114e1ab014c4d782b083619042cec5f5e6a1dde15f1a6718e53121ed63fc324bab21700cb3e66d7 0x6d69 h12 (by decide +kernel)
  exact A283Jac.step 1 1 0x7b08734cb43e601db49872c36f23d9e87d793a2b355144dc635d9d46b89aedf76bd94000d3a93d0c4af566602a033c6fbc29f9e42315d8619728 0xd291a7304c h13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness76 : Nat.Prime 0x9a6b403d09db7f1b91cbcbaf75f1019404ca2361fe029b74e59dee29195e6f4f1d462a3d27a0cb12b73e9513ec163ed50c05cc79d507f2303f341 := by
  have h1 : Nat.Prime 0x70540a767 := A283450Pock.pock_of _ 0xbd7e 2 35 [(0x4e53, 1), (31, 1)] ⟨base20051, base31, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x7ab6a41 := A283450Pock.pock_of _ 576 2 27 [(1759, 1), (127, 1)] ⟨base1759, base127, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x250c22963c7909e103d29b5139ad := A283450Pock.pock_of _ 0xb023adb22474 2 110 [(0x70540a767, 1), (0x7ab6a41, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x40ea74f1ca02f49 := A283450Pock.pock_of _ 0x4d5438 2 59 [(0x126d7, 1), (1063, 1), (719, 1)] ⟨base75479, base1063, base719, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1cd6b1 := A283450Pock.pock_of _ 304 2 21 [(6217, 1)] ⟨base6217, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x5a1ee93 := A283450Pock.pock_of _ 50 2 27 [(0x1cd6b1, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0xb43dd27 := A283450Pock.pock_of _ 2 2 28 [(0x5a1ee93, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x8dcd48d56877f := A283450Pock.pock_of _ 0xc96752 2 52 [(0xb43dd27, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0xd68e628cd1459d05264bf2696941b376d82f45ca566e6ac3b1c403f340 2 468 [(0x250c22963c7909e103d29b5139ad, 1), (0x40ea74f1ca02f49, 1), (0x8dcd48d56877f, 1), (449, 1), (19, 1), (17, 1)] ⟨h3, h4, h8, base449, base19, base17, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness77 : Nat.Prime 0xf96a18f89270b94e4e26945348278178b6cec5139d00c86dd8aec540665252dd0aba9d15c530939cf34df859bc7eac9eb0feb354b24c55abd4d9d7238d8d71708b95afec87b9aa70743e8139577ac4136f4ea30686b217c3f2d5f29d472192576e2ce41c8bf1a384d47ba9053ba831082ef5ef9a7 := by
  have h1 : Nat.Prime 0x8602d := A283450Pock.pock_of _ 164 2 20 [(3347, 1)] ⟨base3347, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xc90439 := A283450Pock.pock_of _ 24 2 24 [(0x8602d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xdac0da70012f := A283450Pock.pock_of _ 0xe552 2 48 [(0xc90439, 1), (311, 1)] ⟨h2, base311, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x6f1166a954b6537bea0f3927 := A283450Pock.pock_of _ 0x81fab22e33ba 2 95 [(0xdac0da70012f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xf8ed3fd6019ba19af7d39e57285 := A283450Pock.pock_of _ 9180 2 108 [(0x6f1166a954b6537bea0f3927, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xd35c271a8068e66ee2952cab12c8e6869097 := A283Jac.step 0 2 0x635ac5733d53e793a587dfd6240e63fc94f7 0xd95da249d h5 (by decide +kernel)
  have h7 : Nat.Prime 0xd0a52ed8ed052d83337badb9a69d308f70c27281d61 := A283Jac.step 0 1 0xbb84f52aa6495d7331468cca50e94c17849f7c3588 0xfcb6400 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x230bbede6fcfdea509a5c6492d7edaf442685b6d06d71 := A283Jac.step 0 1 0x1130f37046ab1b1f3cb08cc8559b94b28cee663e99c68 43 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4544448230075c464baf4255d84d2a7da8a6367fc8b128ef2e7cc1323433e7 := A283Jac.step 1 1 0x1cb1d9f1447f6f1b4461046a8d949953cd6a4c09194e66b2ab0d6a7b59e22c 0x1f9f912bd57c541041 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x49eac9dbada0dac843e41699fbc2d8c8345a8d8f5251ad530cd87890108d33553 := A283Jac.step 2 1 0x17705db4655427c0b2266d20f0ff6343a20bf02791569abefc7e6fdcb911074a6 4371 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x4b4f61877c6779c7b8039bf3049c65c401ea699ab7b113a46257f55f15c96971a5f27 := A283Jac.step 1 2 0x14d3b81ec6440e026be8e15062f38e4f97a664c4ee8684b7b7bb1082755630523c694 0x104d3 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1c3dc492cea6cdaae5015a7b21baa62980ba14da8e8374e23be1cfcddf815829ebf6263 := A283Jac.step 2 0 0x29d9478c72b0858a7b09c15f55fa9fd51de5687d0c3421a5dcb52cd8f13684d538fbd2 96 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3d309dd654b31d7c4efc1176eb19cc8ecaeace7e641d237ac71359e424c6b47110929bf51c21 := A283Jac.step 2 2 0xb79eb7f7a53c09fb2003c840c196cce6b089338a1fa52fc05a87fae3d2aa85d654dde0738e3 0x22aabc h12 (by decide +kernel)
  have h14 : Nat.Prime 0x13da352b4089736d149d8426e1f576142a4c59cf76c9f3a1d92adc55cbf5daebe9e436d9d9bc85d929 := A283Jac.step 3 1 2 0x530e6a h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1eba31635df7bec3c9747d571ea4a82ede2804d1f8681f95bf63713fccc7652810bf180a7795f26b8bf017 := A283Jac.step 5 0 0xa10aa1940e4e989ffc8894c146931a9df4c6f45966f5d2c884d0b6fa8a3f661211ea017d125ffe8999efc 0x18c3c h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2f2871c5980a3543c328d94fe92da48463df6b7bce2c3269539aff0a7ee4a10bae2c8a64a96042c5077349c2b51 := A283Jac.step 1 3 0xd5b680cf1c315d3ddf8674e27b4c6dd138c5da0529dd47e39c394c44b34cb22ee891ac675e93601f64dd58ae8a 0x188e3c h15 (by decide +kernel)
  have h17 : Nat.Prime 0x2043477612b85bd8cff05e4c2fa2fde1a2e3c5e4bf5934afb128d95c1131fbc9d66ba93a2b7c39629e1da89e7014731 := A283Jac.step 15 3 0x6a7bf797256c905417ba3ec7670f09b3069f608d9517a767f4f08bc7c73abb803a506dacdbdb1b64a61575a7bbc6c4 0xaf24 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x914016374346839fde1cbb313dc23d4145a97e67b685c67dce53f37ff0cd27b7e39fa0e060c49f4065cdd2c8d7ab7fca23245 := A283Jac.step 3 1 0x7177ab4e625286c8f739107e298dd38321071e90243420a1dfed58bbeaf8197e3e743548783ffbbca67e3eef0d73c6dd54d9 0x4808984 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x21f23dfb1214215339bed6091df17a647f370c23fad4a6ea9e2c76e1a5ae0d4ab14d74450bb5765260a6ed17d369e252b03ccc819bb4d := A283Jac.step 3 1 2 0x3bd4543a h18 (by decide +kernel)
  have h20 : Nat.Prime 0x4148f1def11c36cc5e956daaa638503f84ee2d6c9d835cdf573ec572d2d763ca4c943709f157acd4e1034f7d0ff428fd66e89e5e5e23bc9b52c79 := A283Jac.step 7 0 0x106dd131a7c04ca28c3ea937ca1287e20109be0213e5949f7bfc4ae49e1ff4edcb1a54e9c1df7ed4008962c309cd9c00941f96968a0a34fe7fa16 0x1ec55dd1c h19 (by decide +kernel)
  have h21 : Nat.Prime 0x1466cb95ab58d11fdd8eb24553f19913d98a6e31f1390d05cb439db3e1e58ef733afd2431ff3b605d57047832d9cfc7e0fd180ecf87423781e286a1 := A283Jac.step 1 3 0x94754e7171d02fc7c0803d753e0a6da4f6349b8bfecb7d59f5c833233e32bca46f6a0d4e0bffd15bc50b4297ead55d28e5fe4c2a3d78b793d718e 80 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xad2a51f4e36fe43d45ef8cccfd641040d39d09b0ef5aec1fe795e6174db998696e3e46327e3c30d10b29f58df36a135b42196f71280d68168ac8bc4450252d9d := A283Jac.step 2 5 0x3b6dce55341aac72583dd91e38d93f3dfa7a3d859615b6b55116c351056fb43f105fca503423546a2c98a189d7bcc8d152771c8d6c70d84bd822fe5f08611640 0x87ce3f4e8a h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1435e800c65572fd6a38011183289e5c77eebcdfd5abf9f99e7d90d706fff27f2181240eff429614789c610067c427cd35b2da2a00a1f3c467fa679b74544c732568ae1 := A283Jac.step 2 1 0x65025cc34d2cccaa28554671c3c3bfd75fa2b0a12541e380e30b1107e665f46204f5938dafa1abf120be8890ce4bbe0bc162b84f72ecf49298fcc37d7577bdbed81c02 0x1de0e04 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x63f71f318be89c7b258428c78c8a8f232e7a96fb0fd08ad6b8ac8306085e3d303b68058fff3676e8ce5eee3ef1c00142b271f01151f0d617f4242c8cecbf36dbdd6c5c614789af := A283Jac.step 13 1 0x1bdb89762a3f0cadbcb922a5eb773cbfc19319cfd0123eaf1df3b13f3a4b3471a5378248044a6b9e7a7896969c3b107289db7c4c3e2e3b70120987e250be22eb889e3b9ca65280 0x4f2397cf h23 (by decide +kernel)
  have h25 : Nat.Prime 0x6aaf39be5afe6f52e16edc5796e87e1e345edcd1a74f72e00c713bad6146f034756b260fbfa2f093e0d7a75ff69b5a89d0ff7342086ab8d1af9a8604089dd76e478b16938eefa80b66a33 := A283Jac.step 1 2 0x31c8366e55a3f40274aa5e686ff8737ce04a4c3356727fc9f4bc3cf7792241c0a2d325a500253b282ce2f3b797c5e6fb9272779a98677783b6f892128ab3b33e2d378853c5b538a31fccd 0x11134fe4 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xdbdfc7fbf4890597427ef3547093842a17faf8ee02c8b6cf2880b068705dfbdf3bb5af5301db34aa29780a290490d03462f1171d0bb5f0fa491c3c5ebad56d35236a90c609bd490836380585ab := A283Jac.step 2 1 0x470d04f09e7ffa8fee65bc449c86e2c01046fecf3c7d73e8430466c056ffc8079bd70bf0de2f5638a132bb92463cf9253bf6721a02ff71af6e4f35b4c1717f2227c545169efcdd027276ac8eb2 0x20f9c2 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x3aa17909464f85bfcb0acf3e072f08825e8b3c0eb5242be77086980e92926bfe8a1cbe345aff1cc2791e158ca5a4d2ec4d1f280de28c1f6d17d635046a2f6d98cd7229694a384401c9433c22e1e4327a7bb := A283Jac.step 2 1 0x15d9f4b2a954285751985d8485fbd71c3747f471411f81ac343ea33a235dc4d52c6409523741407c6986b0395c0e273e7577be81425f4d6b04105442735ec6f6a29d82e9b8dcb326788841510f70758bdac 0x444390c74 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x9a9d4146cd42451d3e588973fac1afd88b81fc6868ff5b275b656f8cadd5d07a4606bc35e0d730bf779238bec746ca41d9923f87c8ff6ccb3ae6bc34f4ac14c60645d3339a5cb0cd1fe567847e497ba869d71e9 := A283Jac.step 1 6 0x1af2b3540636cbd602aba62d28f2d089f2bd738674714e13d2bef51c8191e31606db9a2f6994e756ab03ba04109358329d62aa4ce7e2b311bb0cabf0e2c775312206effabc0b97fc2ac4a133751f36167b06fb1 0x2a318 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x1488e2ab6742cd2de247c241674db95ac2874385ddf1ea1b3a2378d0af1665b03d4ce4ff27dc94796de14b2c0b8e50e755e8199bb17772b1f1874c8b51a9050bffb1b89f92c04366decf41479ba89e6a69cb5c521 := A283Jac.step 5 1 0x6f32aa70adbbdf3a84cfbb259a0b9819f95573525e2a36e939ae08b8a161a4a3f82dbbb493a2ad73dc508d5dac88f59ab7ae8b2f9d6f955535eadd0688275625715120b9e4678e138bd2208a94d287b1d79ed84e 34 h28 (by decide +kernel)
  have h30 : Nat.Prime 0xc179b7a6f0e9652c4ffc1a4039504e6320d27031472349b887c6364e31a7061881907d940b9246e81746aa24a87805af5e6236c92a90494daa4e2812921144a366476813211a393eb554f39f5d4d8a6f913f6f2ec67 := A283Jac.step 0 1 0x5ac4d9aca277059dc4d535138b1f9e84395abe1fc867731d9d3139a90801fad8123f5334d2b5b8fd7e7ea278aa5d7af1d2b04015e4b16a86d96df7961a23d80b3ec9b81202842d259b7957b9dcbc943075a28b488e1 2412 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x305e6de9bc3a594b13ff06900e541398c8349c0c51c8d26e21f18d938c69c18620641f6502e491ba05d1aaf559a5d666c36c4432b2eff3b617a8f56389155f585d6d995eadd931a154f821f35d016e38fa4bf881227b := A283Jac.step 1 1 0x304703a338c2bd887292b4181ea9c96bbb0821890b6698de640cb06f20d13118576a7675044eee1335642ee4fc08459284852008683b9df6c9529d0e2d0c4894e0e36fc02792621ef089480191cb65047e73171215a 4 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x12d150fa7cf0ee95aafb2b6531d7cb8b3067ac0b9cc66b1e414b077e06a283de63ce8940f156b949e42e040ecf01b235d1f54d4e1b08c39e83c82ec7100d27eda3f6cd6aa39fde0ff49cd7939efa08624d4a519b00cf2f0341 := A283Jac.step 2 0 0x35319388c49793ad6f960d892c8980d925eca87765655ec052ef1ee6a7e1b171c34f1387cfeac2327513e2c68bddc20c1c426effd8c46cc42cde2da391df5f69ecb433dbb3a2aa2728ffbc39d9307ee73b2e0835ab79fcdc1 0x63986c h31 (by decide +kernel)
  have h33 : Nat.Prime 0x861360f8ba34a3ea623d953103218a3fb8e2a9d2bd05bb3791369561ef45eb90871f91eeb789e82e79c7dce98170aaea89588e4d0db4c06811a88902efd6181e66a550aadbbfda0775201a73184c449d8ae802455d7919b83cb := A283Jac.step 1 1 0x1d9077a68fbc694af76c5d285a9e4a73ece2283a87eb4894e4ab855cdb60a7ebbaf791a60a37a340053dc29954a3a3688f0ebe24c33f7d5faeb51db4b86d18c3c3f225117d3121106774e1fa7a1c0f65961cd497ccd7fff3c89 114 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x27d1fe16a2c2df0802666246651f331020d4fc042ca1d4b1ecc38fe8761b02e2d660466a9626d453b73bd251fb0f05272f63287bd845e1adbc8b0510b142e6cb3f11e37cbb4ac334fc787a0ce99d1b3b270ecc94d4a4410f96d3b768d6b := A283Jac.step 2 0 0x1192615edbf86139fce340de0b8769d79b5da8fa318790a4d7de35d11865ae59413f0153e7fba63114433f056858c83c2956b60bd1553427c456d480baa4cdf89a8106f4732c1c89b12ad2f70472be84bae75752e8147e5e3288d31736f 0x4c08183d h33 (by decide +kernel)
  have h35 : Nat.Prime 0x105a1b770b9645d629fc4b1b28466fd7ff7b75fd36d3f4779059ce78557fd78f664848ea84e8b1f0e09e70bdea388b0151f80e7c55eb515bef2b386c4556dbfbb1aeb93aa66e6b5f103399947971da389cc56ebe1ab296797e08140bbc0f77 := A283Jac.step 1 1 0x5ed79e6495a960294754e0674b6c82f46195a575705ada0ec95431a4f82b9dc66884e5cf6bd21eb87f3d73acc96aa701e2d6e9ee5412b166b1472eb8e6d8b66e024b62f75f1b5ab9c39e555b1dc5c2af3c1bfafa9be71bed2d5420e2828a5 1682 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x1da351c7c5005e942c19482138ffaab77f0fc5daf3602b18b5a2c63a1af7b6b3e963042910e5c284971f2c5838867bf4e4c8860f9bfe0d3d2031c2899b1b70cefddf88ca6c0d1b44654b0964f9b2787bedc6d54d6e139dc61c6e836bdbec15f := A283Jac.step 3 0 0xb21649b6c2b0b78ca0f2ebdc04b706e293d27f03b4f107375d488679e7e94a5619aa6799319e8f3628b2ff38d7f4139aa032ae47452fc2d24402e856999807dc4f5338a6c6b4af4ac7dc764871f325dd4637147a079a18b16bfe1b91940ab7 29 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x359a60e84d4bab0dfbc1b974161665c1decd86d6fe2aedf1b081648316c6036f631a1486458f8acdcd5161338e3b3a2ff503ed74526a2cd9511d8b457f43093a865c95fcdb81aaf7d68b6182882c33359100d8a104b82b7cf247445198c1dfec59 := A283Jac.step 0 2 0x17876ab5223274d53ccb809c2697a61f907d940145327b5fbe4408165904c606423794703628a4349a3202a36a6a1f224bce3422e01a09a72ec9da76ac0ff5470d9b790134b30837fd2752d89315edbeb7d9e41aa6b530e40b9944b11e26d4fb0 7408 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x2f4c89fae7d36301044522362438d77645231867729bac5cd183191b7ebc01d43f2f19768df28ae100a7ef316314ecac5ce1c144519fcfd58213a9553f0c16c6fe7c25f236b5f7749d8fdcdac60474e9484ef664fe3b20e4e4a1cfbfee9f5bc16d1d1653 := A283Jac.step 1 3 0x4d8d58e36b07baa4fd1142a40d19c77f388b9e5da78aa34fe43d9b1c13a787a151099555842378860fb87a4b22e4c7587c3dcdc8ab0579572dc995d9a9cad37d6e036f9544d81cb27659dd35488c9720c28da1ff1f43456ed2d77af7b34a3e4ceceb8df 0xe1e48c h37 (by decide +kernel)
  have h39 : Nat.Prime 0x4476e81bb463191063ea6052e85fe4a32dffdb484fcbb0ae038c12999f8160c2fe17eb1386d31db425938fa90f51af4b0060322488e0c4a7d6f315229874833d5a6cfb3be0e6be1b0d6d079ef264eb47e7b6a7efbb556f6a47ecb1e0a49ececc479e2c663a4b3674487 := A283Jac.step 5 1 0x1e278f1708029ff1431a6464cb018039e997e5ed692bab6ba0b1a16fdc0d733fad582a344a1ed9c43048598a3b0340dabc0b7e7b105e0c71af9378a6da21c3b70775dcf274cf6256f72da5c7ee5a51cb6b8f8eec257b10147f7e1cd8579bae89a20ce9648550b06a879 0x1728e422f9fd h38 (by decide +kernel)
  have h40 : Nat.Prime 0xfbad7c0a672110673387c380365f7ce0ecec067c6fe70421232f10db3dfd8ba4f86d02a72596fa361ee2b6a27505c2ec87a93d8265e6ce6ef9b5258f774d2210214d93fdb85835e75edb9081ea3b1416a985a5b44e424ce20ce3482c1676f83ff8d735caef0da889c224868b3 := A283Jac.step 1 0 0x434cc2c417b5f395c3e1909964831ae29f5ae1b15582a03574e2e55171d79033af398c349813a7da8de5f4f3e5b21b7e05964062d74d0361e65b7b2832ebbf451f7157a240935e40a5cfb0464d23c4bf23a3f60727f5d59831260137353279f15dce303bd25807f232c042f4f 0x3ad107d h39 (by decide +kernel)
  have h41 : Nat.Prime 0xcc7cf4c873cadd53d9de4ed82c2d9576c07fc5451aebb35aec963db2225e017609d89227ce8aab4bf9183463ff14ae602e3981f9f2cb6ff010a2514445009502bcddfece95cc9228fcb5913aa46a251cd2e852d74b8bf101921561025431f134c88f25959087ba5e4e80be0a97 := A283Jac.step 3 1 0x5495e2b97b62da08d1535ad86c0da1194a40a1d8064cd453884d145b9633c05805725bf914b7fd71c8226d5a138796642355037ebaf0ebe05be591a26b377472093592b239d854dbe202f98dd8d42187eac58efe3315e88acb1754dc87a2f13944bbf3f3fb261b75948e824550 13 h40 (by decide +kernel)
  have h42 : Nat.Prime 0x38cbb94350443168cef03a2553c631a6357f84e01d7604c6d21bcb1702c25cd72344543919225d0b78098066218c241e23fab6391676cfc41340f5c7810665123f1e9b3ffacf6be3fcb71c16bdbabe42aa9d21775291ef91615fe91822aa8b1cfcc7009d465312cd409856ac93e852d := A283Jac.step 1 1 0x270c098e6a700f4e18bb8cfd20eef84e7a5945046f49e66c43537ce5247a792bd2dfda71a043eaa2af513e5b61c3bb35ad78b5d56326915ac9a709155a6e9bb2b365d5b1e8a28e5e941b2dc43dc93345b26c597f97661c484afa0b3fbd552c0c6f8bce663345eb491833156327c39c 0x471a6 h41 (by decide +kernel)
  have h43 : Nat.Prime 0xb3ed63e83f480887079308344064df498b7af9f1fd54e121db9e0c61e5bdbc1d8cb976d0e29fdcc3554619c38c46f66b7bfb3f46da2a64320e6b3c955815abed820cb3e665376deda61b86bae565af170857fbd07888f1442491ca7f7c76ba13b497f2185cc699624576a10a14336a7d01 := A283Jac.step 3 1 0x30f6e0010dbbd479b0683fbc65bf996b2cec0716835637239545f1aa19d85ea6fd575e41c7df7a94d7368eb8bcbf099d838952e337460f509fff6a553cb4d75962c27294421bd8653b5b05140d0cdc286dc4b537dff4b88698f908b51156b1ac99ca3aea86ca078fc9ca7d787f9a15ff86 0x32b0 h42 (by decide +kernel)
  have h44 : Nat.Prime 0xc3a25805f076394d992b4d069817ed8b7e09092dae3b3efd0942fb649d84e93e7d17538124b8634fde82c5594f50d4446400f10ff08be18b3129067d9290b82f86ba87138807185f1c4ec2471b0495f502a61338e4ff403dff7abc6deabf0eda9b7c0dea4501e6a7f33d993fac4e116ba2638b := A283Jac.step 1 0 0x5e911ce8b5dddbad9a91e83e9927000da629c03ff3bd610560e9ba8db8a53deb7205719a5d1d55cf663c42828fc52d8c3047c28c4187a598c5ef3194deaba4fc756f41e21792e0e93f048612046e88c6dafe6cf807fe63387df4f1bfcc04b93739aa6a52101970ff70a62d7c9120bf0ff89263 0x11659 h43 (by decide +kernel)
  have h45 : Nat.Prime 0x559706829933b911f302f1b2e28a77ed0723f403fc39eb8eb40d4dfc04ea260b56ba34888010ab72f159365712b35cddebc06976f93d32ace586924d7314cf045ada28baf7de0ea0d43890f4bcda221c3b6b053d22bff6b889f9855d517146076970107d15aae6f05ba99a6abc8e23cede8752b := A283Jac.step 1 1 0x180631ddd48ee60c1ab79b0ce80c5b2cdeb4280e9ac6f70418d144cc1d66d3d83c48b84bc4b46ae6fd95696e25b89d1498826ad754617e6f21e0addb94e1fb1ceedb147b60369518c117ae868f22efdf47c1089ff03451ac85d6dbd509988b5635f6057a82b5b6fbcaae3ed015b16a39eee245b 7 h44 (by decide +kernel)
  exact A283Jac.step 3 0 0x2cb8b3ca8468e23da1818ea3ff3f8fa2b6dbdf092a2b2166c135279c936e0f5bb12db951b3afc0f4df2b4ccae9468826b821915913c159ca0d583cd2d0a34c8c5fd6d6865c4266e82599e8ad7e8f0f682da9af2954d2db7e322f9c28f25d8865098e08d08772d367cf32c1a3f3ab5360d7841def4 746 h45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness78 : Nat.Prime 0x122dfdee8d30e5a3f9b7a994c133c43a0f7eaf9660c3bd4505e62466503da6833e7e53ff88d116cb50f7bd18d217aaadcab80cc76f3eef82f06889a0839690ea7a010bfd9a6fd33d155ad5df23a26b3e0faa010799ada439fd5a92648045aaca873fa42520a1 := by
  have h1 : Nat.Prime 0x3ad765b8e9 := A283450Pock.pock_of _ 0x2878 2 38 [(0xe257, 1), (421, 1)] ⟨base57943, base421, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x52a528cf86c211 := A283450Pock.pock_of _ 0x16790 2 55 [(0x3ad765b8e9, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x47ab3963f6dc4abf := A283450Pock.pock_of _ 222 2 63 [(0x52a528cf86c211, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x290e7ff1916b8c266736ccc8fc2a9 := A283450Pock.pock_of _ 0x92a7579232f58 2 114 [(0x47ab3963f6dc4abf, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xa2620ee9f392eaaafec4ad5e2f7a5ef5e9 := A283Jac.step 0 1 0x1b004633dae0d38dc83a42a1da02d02cb 0x3f4815 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xd7a6b051de4e43e4c8d0563fd5631b19da6b1ecaa7 := A283Jac.step 0 5 0x16384e48ff803ad70f4d0557cbe23c3a4b68984b06 0x153fa6954 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x611ff42b8a3045a0d25f812440a2175cc3ab40fcb4836f85 := A283Jac.step 0 3 0x1eb9ac11ad5e944d5ae6663b89c43a62d5d2d80ed62c5cc1 0x734c10 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xa7b12b932c975837ab38e4f89761e05db781f231553104981d := A283Jac.step 5 1 0x2ddea53160aeb5eb9d44541cec97cbd9ea81fe7fbdb0eacc28 442 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x14f625726592eb06f5671c9f14873be1ecceba81dca74fbe9c1 := A283Jac.step 3 1 2 2 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x2a7918d415b56311e96c69ffcb25788ffd95c9060dc406a424a35617 := A283Jac.step 1 0 0x1468502b2eb34674c75c61230f6e19cd2d091ab64eb4c9ecf55fbde2 0x206b7a h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2833156bdb7be98057f9c86345f9bbc6a3c0f15719b43706eb5dc27c791b := A283Jac.step 0 3 0x9a295654d6849a32015f2bd113aa28d4fc61ba4a2d2a8e6cd193bf90c22 0xf24c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1f3e526beec248f0bbf3595b9bf2620da91d2eaefb8f0c14191dda9e4fb779afd1d := A283Jac.step 0 1 0x6bac016ae79131b05115ba6362c88ed11268134bf551b971ed085eb0325eab674 0xc6f729d h11 (by decide +kernel)
  have h13 : Nat.Prime 0x209870d502734940c6d57d3586cdfb33e8756d436bcf81fd64f32627b95fa067efb0569 := A283Jac.step 3 1 2 0x10b14 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1bda839ae58207beac687a68775b9002914a28571a0d43e2f0f9fda4639e234d73eeabc2c9d := A283Jac.step 2 1 0x77565d873930f32efe4c0f91150026bc66764b5093a2af03efa7dafba561305a774e61e25e 0xdac2 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1c6c17aebd15915b26f994783d5b64913eb585efc6b3f4a2176d0b263213f400d8afa30ad410b5d := A283Jac.step 6 1 0x24fe09459dad5d1913570b3a993165958d8913f710152d2c585d722099437c102b89e4e3ec2a3f 0x1053a h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2bcde78fe2929981c7d56efe403036c289f1ab68492091d5fae790010fec163d775b51fb5a9782c896d := A283Jac.step 4 0 0x12dd710e8e3b6c29f3693b9833c363f7c06f04b43f50d18ae9442eb7a43ef00ba6280f54fe6ebcb4fe 0x18a8c h15 (by decide +kernel)
  have h17 : Nat.Prime 0x8369b6afa7b7cc8557804cfac090a4479dd50238d7172dffd2498be49b383c692506c12f9def09a6edd := A283Jac.step 0 6 0x2320f9d12a5867a065942e8392a827ac43d65ad71f8c8cc826c42ec9834036b6001aa0680fae3c95320 3 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x43369f3f3508a6577aa46518b30ee6a0d391a72a95b6c27327b8541ac312bbf9bf930b78506dc18528082563c115c48a03 := A283Jac.step 0 1 0x1d2b078d69b6ecb543890007f2309210981b7de65a993c13f9d528d80f5b320e89b7066aed9e2fb4fc0380db2ccf743832 0x82ef7e337894b27 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x27a537ee48481a1d9956f7a1919dca08dccae99a1e4eccb1ebf81ebf822e9048ae26b9afb99a20dc7657d354584717535155 := A283Jac.step 0 1 0x12bae9ec5f7fd324713b3c8059c11bae1ede50bd0182270c8a905dc69d83fae60bddc5872e813c3d7f0eb8c0fa5f0503e342 151 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x318e85e9da5a20a4ffacb589f6053c8b13fda400a5e27fde66d5eec448cb15dbd25f1bbdf205e4ca3f3cf38b6b1926a530cb9 := A283Jac.step 3 1 2 20 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x471e1853bc9efbb1f8df4bd2aa13082900aedbd49a050df26c42196694928bc5f4ab499ca48a1376696f2834d896f9e6bf07c350f731 := A283Jac.step 7 1 0x11a5411a3c6dac3a027d4243dd98a66e701f6d585c588458ad6efea06a3ce611d7e08f4e1d9c9e8c1d104e725898d051e38aa2355a8e 0x16f60fca h20 (by decide +kernel)
  have h22 : Nat.Prime 0x465613af511c7c8e145357cd6994b2a20d5cf00a5413dfbb32719f81e13143221b2dde9035471d7237bdbbf6123be8ea69e5ec5faeb2f39 := A283Jac.step 0 3 0xb9207201f348a85d2acd75e82ebf9d99998ccaf384bf6b5178a0c063a09e676b50c8b8918f9c4c9ba95387164cd0346c1cba8defa46484 4051 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x108428c2b319d27d30a4b74a4c80a64f82a76c9f6be0d3f176030b689c1a9147e251dc066ee35bd7575f5bf77f97dec12bd5133b1c6fb66da0ad := A283Jac.step 0 1 0x3711f64dfb82061ce3dbc3465cc72593b856149164c2716bf3b0760247cb1593c6ae7f429186531be4ce441640ac8374e1ad97062423686f239 0x3c1d1 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x10c63965bde639c725674a2775b2a8e8c0b20a51e99057413bdb17963e91a92a7f50969d3d809b3724ae2e52daeabb4e2d9d353553d8eb05eb8ded := A283Jac.step 1 2 0x677baf79c30c4e9aa3c4b84ed74a67f8f67f2dae449e2b1c574811e672582f311e4be0624a99cd5d55a7680155ec66a6b186a757ab41a1a3b433e 260 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x17aee6cf0252f23a6377b20174df7d5c0750e23c47fa11c8ce963ff845830242cc3070277a0ae199123ca0f0aceeedbcb387838f5ec858b6312fa71c3d4b57bdcc833d := A283Jac.step 1 3 0x40ea8db97f8075bf36e3e73afe3deb76e67b058bbca3aa0b8a75d318ee23197ea001e4b00534dde741ffb679148eba4c5a851dfaffa205f8456d62ec3a2ea85fee90f 0x169708b9581846444 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x6f03d9ea5ae4cf71b2411266d3d79b9f624b247a9164335d48604bdbc5d61a991d1fd82ca6d78bd27514730e3065578498a1c7bc046cec3b87647724d43ddc3089c2331 := A283Jac.step 6 6 0x15509e616802393bed1bf2c220fe28ffd6a7737c64bbda6a079d89ebe453605f660bdec423c17c8e0ae931be25811f5a19c37d816f62edc99839439a99823c6523af50 75 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xde07b3d4b5c99ee3648224cda7af373ec49648f522c866ba90c097b78bac35323a3868e03ea0826ab3dfd19d7ce30d31ab061180c83284e3e18a6c57fc211a346cb8fbb := A283Jac.step 1 3 0x639a5343945bf26a6c01015d4c5b64cc2af16b10c6a5adabb75f7de0e7c418854001bd4186c63ae26e42fe8e57de84684dab282ba71d6ba56bb1a31c1df3314bba62edf 2 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x3781ecf52d7267b8d920893369ebcdcfb125923d48b219aea43025ede2eb0d4c8e8d3148edc64df3662ed1d782bbcf1179f9d4a149f7b6c692bacad7c97cf2c78654d1a1 := A283Jac.step 2 1 0x7ff98139ccfe74d20523c770ec49313ec3496f995201a7f67f310ac1956504499846409b69f1879f5520c491baca39af599616bce9a5d72d6fc16e0534985e35c50eaa0 4 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x5683805221d54fa91a69b5d7221685c6b5198eed844d960731e70b1dc4ac59ba522e0a5d07a1364ded72e216d73642e253c48cb5b9e9cdbe19d1ad597ca9ab08a4ac4a8f73 := A283Jac.step 0 1 0x11bf2e5f71bbe3b86b5cd882f36ee1a7442a9e3274447f513f9af3cfcbc5151d290ac8ca06bd201c0c7108e39bda49acad7839c891b34fc902da3be117d8214ec83679da85 399 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x1f36f8e216443faab123440990d4ff050324a273d86d59bb8d223b08addf80ccf9ed9bca8f2a97dd41349640d534c1ab28ec26740b99e465514992fe179c215d10a8770c61ab9003 := A283Jac.step 1 2 0x43476cb662ac2c960f617462db1739614b5d6c252ef2c256a6e86bc40e5e96bbf620c623bdcd0eb86bf0d8b8c39794a2581ab364a2bb6f6549f8f03d3ff534136ac81d0327ec739 0x5c5dd8 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x9c12dc6a6f553e5575b0542fd428fb190fb72c433a22c0a9c1ab272b655d8400e1a40af6566f698b82224a36aab94f68207dec33a4f31a95e5629cc1e32d7e0daa37a2a1eaadbdd3 := A283Jac.step 1 1 0x3349dff0f13fd0599d6efad7f73d61bb53e9fa1aa89939ec1fc54239d91dbafc75281bcfc4016295f4bca412ab3ea8c2bcc73a93ec6f4c53d27641bed7af2a711ab3e88813dcf1b5 5 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x660e69cae57ba9b5ee083c76b3ef499c45d99ee4982d6e4328e498898584f7b37b0bce4e8eed9da137dec11b5c9444e50e27318c13c74cfd1b4fb6ff4658a7a3934599e36181b5610308d := A283Jac.step 1 0 0x6c2d9ef84a69664c7c9e164f408158a1ee3e8b110700c94705f9697c45f529684f8da7d3dd6460b866e98cb00089509ae1c4fcada4cd2aa93d1e84323f314c7087c45780a2d63a6fbc2b 0xa765e h31 (by decide +kernel)
  have h33 : Nat.Prime 0x49becaa6e6d0b8ada493bae639b04d1a0592933d8f9b7cad705192a00804cc03f6bb49c5abbfa268d92eee925bb33aded8352b3a3ceac33d73040162c34e0f2608504521579d6238e9a6e83b143 := A283Jac.step 1 3 0x130f9eac83e4a601486e73443c502bda3c4e9cf041c352dd741060f8be7f7d52f4ac41f3defc301316f4dd4370644274d48cea6b787b1096217d57d188a4b568bbd26b3ec64c95763d2e8ec9b55 0xb8fbed h32 (by decide +kernel)
  have h34 : Nat.Prime 0x59034a9b7499eee997a65097e3a1cd1068b9ebb94e56ad7d589275fb29adca40c8d0100b984e4edb52cb1cba4082a2adc6a7787655432c8ebdfb0ea655ec68a67801b1ca071e200ab95b31d61ea71 := A283Jac.step 15 0 0x239cd4662617cf9ee573bffbca39735cdfd5cb302d25a7c8ee19aeb836656b4c6a05fdbb045e4f584cc3bfb50851236b200ed3ac888ea08a388fcc5d708737fad954290d5354e9e51960e09f96390 309 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x6d6747f28dd1e170fad6f75d2d826739e2bb8481f3f7c3e5bcb9b49654aecdc901ccd80c2a64f54512a717812e1e04fe525aabe3691b9738dd15d258c6edf8349819496c77abded9c32cb1bf891a4206059 := A283Jac.step 10 2 0x65ec8ccf66e344944b64a8fed998423ea4ffbebe2d866b85d0035ea0bad88a90586850aa4d38d2a73b7c593b3222654a44ce302eaad126a48d1143035f2888f58be2259bc70d370a8bcd7d937083bdc7a3 0x13aa4a2 h34 (by decide +kernel)
  have h36 : Nat.Prime 0xceebc764119b6593df6d73fa8b83139ccb8509ae899e2cd313e27c3e144a5dd69d179edf826ed2a494352a89627364726b4298e0e1fd54bbbeeabb4f08a8d0f45e1e05cd484bd0524daf02213444d28fc8d1d1d := A283Jac.step 4 2 0x258191a96cabda6365319668f5dccd6c7462ab7cc91928fa5d0e2eb508b38c3b65aaa279752443b2c33de3ad95f48dd32edf2e3a7690daa85fcf41ec4a1cb21d58b3adce163c22d8bacb8292ff2282ae33fd176 0x1e430 h35 (by decide +kernel)
  have h37 : Nat.Prime 0xf6a80c512800f5e871e02fb51357825bf29618d77ee97dbca87f054bdc1dd9b5b8884d10bc31ecb5d0ef13f3d8eca2289adbac254755390e555ba8e5de8462c22821fdb5f9c3b298e5354d71cc0b571cf840d2aac2bfd := A283Jac.step 5 0 0x2aaf67a6a6481920b56ad29f387375614d7ecc8f61cb4ed09817d68ae66ad10fecc802f04177e6791102d1a5177c8e11f8669de5af0c9f8e48596f98c09d620c7e65cffc731c5dbca005107da1464fdfdd60cc8f37417 0x1312900 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x72dec9213af80ab40ddf0e0a2ced6ddfbe580c32dfe75e6ff8c2e9c3fa4602e8f30d591810b5144f03bc3818bfa2f647446648c1bcf03b0e68b8684837e229a112b8814f2d8eb5578fd94c25e4d208d389860a9fefd8099bc0e99 := A283Jac.step 1 2 0x1ec87057088fab5f866b60c05824f016ff554270d6f73ce4f3187d4f64df16eab2740b6d2f1cd7caa2e72875ed1af17f3e80bc6624278cdc421b0fdf76e230ec57d8bc7b8d9badff95a522ef0f4b8551cbcd703bf5868d66ad5bb 0x7738bd90 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x63e8ca773d395fb36f34ef0e983826276d66259565456caf8778c33cb938d1c8bd0245f3980b4646ba9cb5ea80b8aeb5091a54ab85e64e0ed15944e3194d109b181fd48906ff2eb583793d82435f5b81e234b3720699b70b1c07980c1d3 := A283Jac.step 2 0 0x1b5a634e515950a28538537de624a67b76e024c329a14ae0099dfe1de1294d810575685656a2e407e4a5a7c49dae4570e7c2462e433ad4b4513f9668955586018b451952cf93e93efa231e77f9b555e3b043ab7cf1248a4ba24df56c83 0xdea878 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x125a0dad0afc1952351bb40c5622419143e89f04cc246f6fa30ab48625a1d8cce8d80f5ed010dc870a20899fbf67128236e31c2cb119304ef0fdb2ac689a675c8572448520ca465b86aa49fc5be51a28382101137e9ce66abe07da624c3ee89750c3f := A283Jac.step 1 1 0x138e0958aee9fca2acbec71963550a3811e439551fe77ad7905db2cf7c16147270b19179803c0d8f0c66ded60132d83bbf47489bab774338bda2f2e5543cde2cf7352e5daebcd6c9f50ba66be355e96c1636a81d3b3c858dbf89614d5e5a3e9af231 0x2f05ee301b h39 (by decide +kernel)
  exact A283Jac.step 2 2 0x828ccbb70368ded5a768c8278f8810806321e17ada1e53d43ad26e2a3e886b789846019e33809398271ec407f28706a7716882d8c16f4eadae6ebc9d9003acbc73d001d8b8a08a0c6ca787e640cd2b4d2fa06d9cb0b6f8d34977e7ab44f84511e5e83ac226f 0xfd995c0 h40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness79 : Nat.Prime 0x3b2ac312cd3c12c53b6820f0613f10e18f08b1bdf1c2b110173534b2f0ab655c64e22bf9e56e81a3b13b20dc272cc062cdff7445935482c91383eaa70580f1ab19 := by
  have h1 : Nat.Prime 0x836f5 := A283450Pock.pock_of _ 84 2 20 [(29, 1), (17, 1), (13, 1)] ⟨base29, base17, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x20dbd5 := A283450Pock.pock_of _ 4 2 22 [(0x836f5, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1c980cbcbf := A283450Pock.pock_of _ 0xdec6 2 37 [(0x20dbd5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x206f69d2ca189d := A283450Pock.pock_of _ 0x12264 2 54 [(0x1c980cbcbf, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x256c8cb995ee2625f := A283450Pock.pock_of _ 4726 2 66 [(0x206f69d2ca189d, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x9b082cf6cd990d0828b9 := A283450Pock.pock_of _ 0x4248 2 80 [(0x256c8cb995ee2625f, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x37bb06d75d70fbdf248e50e80cd723ba1 := A283Jac.step 2 4 0x74110173b7a2ec0ed53d8d3fe34d6f01 0x5c06c05b9ec14 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2beba4a439e3ca7f1bd2ad9c3a4850a4bbc5 := A283Jac.step 4 1 0xfc6f21373222957ef25810f93af6195a362 3228 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x4c7f8f2476404bfb82123bc354567f3d5a7181cf := A283Jac.step 1 3 0x61ba05110e09a2a767383b78ff0e26979842fc 0x1bde3 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xdbd0457dc4640438d47e503a02d727673a5bc79ba41a7 := A283Jac.step 3 0 0x5a864d5b09972d5b38d9af0a7fc4bfd750f7e25ec46e6 0x2df9a1 h9 (by decide +kernel)
  have h11 : Nat.Prime 0xaf6344a4ddc0a2fd9445e6503240144f609eb4100ce9519836071 := A283Jac.step 2 3 0x20a8182675377799881306037dbee90e579e7cd72ec82160a19e 0xcc42bc2c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x41cb2266f0ae4f9186d7536e3749edfcbd8d165d5324fb204868cb389283d := A283Jac.step 2 3 0x7921b9c3ae71e6950837b634a9ad0a5c13f5e676a1bcd78fe0bdf418b0e6 0x60089fea h11 (by decide +kernel)
  have h13 : Nat.Prime 0x41cb2266f0ae4f9186d7536e3749ee00c36f3cbe636c84cd5b245145cfae9cd := A283Jac.step 2 3 0x1c304a1f0be338b2108709dd7be861ec509a5359a1791c9f6b58d538200e5db 256 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2539a1bcaae33872f1e108c3452a3d27a82746d496c67288685cd7189aff80023fa9 := A283Jac.step 0 4 0x46f19de7c498abe2d7bb238db794ed3dccdd4be12dc26bb1e6103734f2e5ccb295 0x90d77 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x41e5b2682630a2ac9e6ed3b7a9371de9902fa6bbfaaa1bc5c62e1ef9bf09ea725b20d7fa05d := A283Jac.step 3 1 2 0x1c52e2f2 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xc176dfb8d66e58630a72420835f778f48e0067e27309e85b93e09c97f7b99066939c081e4c45e0df1 := A283Jac.step 2 0 0x582e23d6a36193f2742fb5dd59a72791b130587905027fb9787cbc70a53bf34f4ec815b9fcee65f2d 0x2ef93c4 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3735db07611d9c743f96ac4d14daa002165828a57524917fac25dea32e62fffe053ba98a211731c874318d1 := A283Jac.step 1 2 0xc7cfe5de07cd5d3280fb49679f026fb6982dd583f7d27dfb414438e13fad34dd43ebc44c7a7d1976810476 0x490e80 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x18278fd33a7cf472dbd1eb61b91fa600e9c691c8634000cf603d559a54cbcfc6abc5e713b39f85aa1956bfe9 := A283Jac.step 0 3 0xb3692d1dfd8bfeb4323fb316f14473b34857d3cda8fbd90e1ee2ec003fbe43098d3794133480a16c0f9512b 7 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x41558215e6835b716c739c1b232a8a93185308f173f46a4aeb4336f7fc2ac71e6fd76049a86d6104af3dc1d7829 := A283Jac.step 0 1 0x58cf9feb2366898b9f7d03eb8f664426834fd2061c1a9bd2b1fe2142089a891c80cd53138796a1ac02f87e3895 0x2b47 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x82ab042bcd06b6e2d8e738364655152630a611e2e7e8d116a6c3a3865e31b4d0026088292096bb5a80247143749 := A283Jac.step 14 1 0x368820fd2125e00aab86a7c2f1f2fa2a1f8641d133efb2bf75540e2df3a6ec330d9d540c176ec596db6a94de9bd 2 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x175598a66f64b1344a0268648736cd1f1a23840530706e2937567bc6c78f5e6f91d9048eaa7c8552b68a646f19cad27b := A283Jac.step 0 2 0xa8db1a686daf6db7a35fbb7917dea62843282a1a9fd2eb334006a7bec53b4b937e304d683710029cf80774d4b97d53 0x2db74 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x131483e0916425dca9472d83b946f9a3ff43cbe6ad3e62b7b03c446508735e3234f21e274d6cf1b69cfeaef6b4d7bd89e00e7 := A283Jac.step 1 0 0x5c6a1806f9116aeb6bf000e21768072a200ebbc8c2672df009390eefa9e8a5badbdc258fcd4f28828928722372b2de7169f4 0xd153c h21 (by decide +kernel)
  have h23 : Nat.Prime 0x2d4e69b9611c3ecb7c508c7a5515214d43651b0e2a852fe64e50b3e733c0183ea92701c3683effd847dd0da9042f4989308888905 := A283Jac.step 2 0 0xfaa130ff5c0c91224ab91b98409d98b54f17611e7cf100e561d8a3560db5881a3662525b96ab19d781864aaadbdab9b6cbb95ce3 0x25fe1 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1a6e63cba6f8335e441919c40a0ce0ba8c1646e5a6ac4d2eb2a632c315f717132ab71dea0d475c68ff1b9a5e46060f8f342b0233a11e81 := A283Jac.step 1 2 0xaa38f486dda489c1d88ed1ffc5ae8697b98e66260b38c860111621b46589d89447e6ab7eff9b6167ee87db3e083854d034d624c5af615 0x95590 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x12959e2b3166841e47e1a61dd7110e032a7fa9d979312644d59cdbb115b12e159643525f6f152fc9c5fb6a3a3936c1769b127db74508ab89 := A283Jac.step 11 0 0x3d8b8d6d79b75311061b0fe19eff0ace9f92c0d5ed657fa241e2c1b7b152b2116e62017d1253772cf13c889076f56a774333250c72347d4 180 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xbe968e4744652bf7e9797de91487ce8b47dda8815672a24cfa06d69e53ea248e6ba3fd68a1d2f6eef4ae6514b0449ebea1f3986cd85982dc2f397 := A283Jac.step 5 0 0x5cd43886d7f65d3777c74c8ff25f71e9f9762be9f02ee39b2e1f4e14437b179abee86f381e8b62516b3d2871a15a6253408c54faf79c8abc4cca8 0xa41580 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x3d0c3992d3e8681568c8ea54a89380289d04fff96db0b7fca81630beb6dd2dc7008e7e1f9bcbbff9418676564674e48052f132714ec79e9fec62213 := A283Jac.step 1 0 0x10ce13b917dbe70ce15e1d8e369c5ec7b97c9e4516d869200fd7170b4047eec930cc957bb6565beb5bb2cdac6f3b5df387ad603dded5f7f9385518a 82 h26 (by decide +kernel)
  exact A283Jac.step 1 4 0xe4440bf75eb278a5699751ee5cbfeca036ad66bcdd879a135daf1db930d382bf078c1b5f3f430b4ef5e94bf0f9d4919490b8216e20ba19b75b7a801b37ad6b18e 0xf81d03d56f0 h27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness80 : Nat.Prime 0x34a79c04907baf5514f6893cc93403ef3d5944d08fc94f48073b9981cd7275a684a115555da75176eb2f479c516ed6aa0b651615cee85e01c5f9ed6b8be48e38f6a5f30b6641c2f6e18f8ac001 := by
  have h1 : Nat.Prime 0x1146b35 := A283450Pock.pock_of _ 540 2 25 [(0x830b, 1)] ⟨base33547, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x85f9edb457f := A283450Pock.pock_of _ 0x7c146 2 44 [(0x1146b35, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x1e1a01f87ed996779 := A283450Pock.pock_of _ 0x398488 2 65 [(0x85f9edb457f, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x127151 := A283450Pock.pock_of _ 16 2 21 [(0x12715, 1)] ⟨base75541, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1752ce2fc1 := A283450Pock.pock_of _ 0x143c0 2 37 [(0x127151, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xc928bd2efda3f1 := A283450Pock.pock_of _ 0x89ff0 2 56 [(0x1752ce2fc1, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x875567f := A283450Pock.pock_of _ 334 2 28 [(887, 1), (479, 1)] ⟨base887, base479, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0xcb001be9 := A283450Pock.pock_of _ 24 2 32 [(0x875567f, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x1fb8045c69 := A283450Pock.pock_of _ 40 2 37 [(0xcb001be9, 1)] ⟨h8, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x42fd89f19 := A283450Pock.pock_of _ 0x3e58 2 35 [(0x665b, 1), (43, 1)] ⟨base26203, base43, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x5321a785 := A283450Pock.pock_of _ 500 2 31 [(193, 1), (149, 1), (97, 1)] ⟨base193, base149, base97, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x2b1fc5 := A283450Pock.pock_of _ 1260 2 22 [(2243, 1)] ⟨base2243, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x293081 := A283450Pock.pock_of _ 128 2 22 [(0x5261, 1)] ⟨base21089, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1ba88c5186cd533ea749af6e7cdd27505ed98a2412ac359966e155170b37b0bcb4dad55504000 2 614 [(0x1e1a01f87ed996779, 1), (0xc928bd2efda3f1, 1), (0x1fb8045c69, 1), (0x42fd89f19, 1), (0x5321a785, 1), (0x2b1fc5, 1), (0x293081, 1), (0x39ef, 1), (8461, 1), (601, 1), (257, 1)] ⟨h3, h6, h9, h10, h11, h12, h13, base14831, base8461, base601, base257, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness81 : Nat.Prime 0x24829bf053a7ef088eb8d53b0a7f4a000a35f55b79df34cb075f06d842afd6481382dcb5df083bb4419bc47b66c0e11bd45758092edeaa166ebba246d6125292fa87a4ccc1709b63881c4cf8c5f408d28d755e5d9359c37c9b9f17e85298e0970201277dbdd5edf4ee1ff66a35e9271821d247805aeab9cef014d726cd := by
  have h1 : Nat.Prime 0xd874f := A283450Pock.pock_of _ 98 2 20 [(109, 1), (83, 1)] ⟨base109, base83, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x405dc5df := A283450Pock.pock_of _ 1218 2 31 [(0xd874f, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x22c61 := A283450Pock.pock_of _ 32 2 18 [(4451, 1)] ⟨base4451, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x28d9ce36f29ccb44ab7 := A283450Pock.pock_of _ 0x4ac1c4a 2 74 [(0x405dc5df, 1), (0x22c61, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x583b9be56f221ffa3c3a3447c683f7 := A283450Pock.pock_of _ 0x228edeba9dba 2 119 [(0x28d9ce36f29ccb44ab7, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x341cd3957a9d76caf049ec7c274b7c251505a9 := A283Jac.step 0 2 0xb7b9ac0d6e8b93f106a8fbb6e188dc1f111e7 0x97334205 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1395a3b45f1562f8a1aa7b540716d53c2795fc957dafb217fbd5fe7 := A283Jac.step 0 1 0x222aa8addd3fbc9e16e51dbe5fc62b319f7b2ef03e011b0e39b06d 0x6035330d9af1244a9 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xd1510ceed65634727ce2b4cdbf25aa227cd70ab665dfbec3f13284c5b64f := A283Jac.step 0 1 0x28cbca6edb35a3f91e5f673cf81529a4635b5b5631e76f74bcebe6fa4c9a 0xab0174 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x8f332d2b3b9903d398db8401dfb2754ae8a438bea1b1fb84147e880400702ce05 := A283Jac.step 0 1 0x1a6956bafad1d165e11ad410e4c11e635b75617968876a6d0176e5723d711a4a9 0xaf233 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x27b9fd86df5f9a0cc286dde61913dd0411034b4b0ea1769f3165ddb23df14b7b1199a9 := A283Jac.step 1 10 0xc474680bc4418959a6f29e9ee84dc5ec25959a3b085c38dbd83acb7da381df783246f 0x47050 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1073e7674a451a2efe553668c24d49b5e5e2bcf8d614e492178aa9f2d6195b2537605f17d4f := A283Jac.step 0 1 0x67b801e734dd6b79e41ac7aef5892184ecea687119940b903c42bf7cb3d46e2f57be0efa1b 0x6a05c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x4cedf0fdf6451b6dbb346f67d48361a783e52da648e5563d842611772fe065a669404434e0555 := A283Jac.step 0 1 0x1b36d5f033bb15afbc68283e040f82a3a092736ce9be729c589f1d0750cab58e7c828d5629525 1197 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x13cbe8f76aa8cc8ab4278e8397432c6c873105faed0a9b91bce9888e4f5898c0a6cf5d829997dd313c3 := A283Jac.step 0 2 0x518b68c79791c233f93dec5a519614108848fbc35550279b3d0277bcf8cc401acd601873262fd29ae8 0x41e09b h12 (by decide +kernel)
  have h14 : Nat.Prime 0x17ab26aea80cb80649d1209d0e5dfebaca6a52bae8c1dd9dd68f738191ba41d7ff5e3bed58750a11335eb53b9 := A283Jac.step 1 0 0x478374bb81a8698ab7d6d329d1ec36547dbd934b0c8cb8d104dd95e0e9afee37bea8713d452b5c415cef1b6b 0x132124c h13 (by decide +kernel)
  have h15 : Nat.Prime 0x86fdb3d9d6833160da69f0914c98ea627453dcc954e12ff9d8d7f24e0edf3178dd14b1c5f7b219d5ed83fbc8d2a927 := A283Jac.step 3 2 0x38ad9a8215c0b198451b807eba192f102d4dc07ea1ddf26eceef1f04e7a50a039527be2ba26cabd320505b025941d3 0x5b4116 h14 (by decide +kernel)
  have h16 : Nat.Prime 0xd66ab9cbe25a224e76ec85bcca4a634aa205b4914a722ed496489aa561d373cf38555505a62fa3cb379593653feb3b86f := A283Jac.step 1 0 0x397420704999efc31f96f38a388f2e66545180a2c3dd9bf12928d2098073405a1a2a6675772d957f61f09d73ce7a27fa4 6506 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x116e8d3ae356f3ea010b1a9f69322c32814c16be0fdd686ea8683e704fdefe32282254eec7ece3018774d7487bac68b6fc6d9 := A283Jac.step 5 2 0x27812d9a3706551c5051b795f822c2c84d52a01842f5f04395311611ed699ef17409ec3ddfdfd373daced1969bafbf8b3de9 5328 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x2d905678f54e3874cd7d94ee46b78a27d7ab6acfbe4790a804b2c3966811d87fe1668ca8af03662a43b10f185e71910a8a5f4b98b37c63 := A283Jac.step 0 3 0x163e0e51b6ef72b0e856f6dc8bf46a894592e519046cde93211fa45d0fce2b0f0b3df4ab597dc46897e6fe2fad591cc318a87f29d7cc1f 0x29d23c316c h17 (by decide +kernel)
  have h19 : Nat.Prime 0x19a130a409fbffc1b396a3c607c73db669506c14db08415e82a48e0349e9ddeb22c60476394efdd7b484089386a19ebf6478abfdcb26f97 := A283Jac.step 0 3 0x81812bad552a6cf04d34ecadd42603aa2272ac2894a363c9a71a419ace9a093521ebed0be8e9d56598389525721a93b56bfa793ceea057 9 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x5ccbc979909ca23230593e32f2f7f761fd8bafd84d8762765772f9c419f26d9e0dccf1710c74ec10de00a8e3f884e72b2e548ce659aa49bb3495 := A283Jac.step 3 0 0xdd6e6db763d0d35f8d4a36e62a15d8912093ce34daba145d899c630fca9530f231debb21cf346b21c779b2b340a437b8b9b055c081b4cdd4545 0x39ee31 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x1b45ad8967ad3f09319d55da0aa4ac6ba062845a934721530fd1736aba9ef6f1172eee0afa6f7b82b76ffec36623d7ab83b82cdda7c8644e1054911c1bb := A283Jac.step 1 0 0x41adb146aeac9d5560c3721ab136846182ce49ac1ab89f19ac8ff5d1c326e03771c833f850d8f7add9bdf55239795723c855b9b9f8e79e0f1fb551425 0x4b3c9f5 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x1c4c4b4b2c23dcc986015ccbd337d18b00f4fb84da07fdf0f14c716c8588edd7439d96efc57f534b4df2f50d92033bc189848405cb9412bd2713c8ce6c32a42f31 := A283Jac.step 3 5 0xd052a2a9fcab6d866c9cf8685c2632c46806c77fb5252fedf4a40ac233dca25fd5c89b93eae3d4f0672f6afcb15c32b09755a1cdbeeb3e96d7285d8a4aed2b570 0x109a1240 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x818d48b426142eca997e3cd522fb8b5060618f7c362c969310b1f744d356e0dd80e725fcf138619f44ce8f2e4e044c80e07f27c8512d53e2013d9ae44da7e8d89715 := A283Jac.step 6 3 0x262fccd0590e24fd0732fbb04a890bdb7ba01763ede1aee4dfaac2a5358768175cbf2958fef497d00cd2833c94813044c95d5dde9ffa8ee8eae90c09386fcc6a617f 1172 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x6129f6871c8f2317f31ead9fda3ca87c48492b9d28a170ee4c8579739e8128a620909534932d19ed47187c7cd8185996958f5b2f2410cd1ab51079a4645bbc945ea5b := A283Jac.step 0 4 0x2cd9d73b5ee4c0d5c96db3984655496d1efb7d11fa235f4f279049833c0d70a815ff635ec9ffb22796fc01df68199fc41d7adf63f0195e71a18a893d0e0273207e6ab 12 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x1a85542a20eb91b4297bffa401b14e7cec3af8c7857710b30b22ee866ee380f85823f68244038f40be15a60697befb4493bfef99ce96fb8e22e4ea8d94ca59750a736997 := A283Jac.step 3 6 0x19d1100bddab0d0a8f49111de6012c1c895310e5a22257763a54706624d7789d410a526573e17188954e5f9a775583e5c76fc7690ba0fcb320bb26eab11061ded5b8b28 1118 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x3911a83562cebf667c125a0bc931e740e335969843342797722f6d874fd7c114e3a3299c079324fefa22614d6ac6dd7915f309ffd54c363df727b1cdd76ca321e4e3b10fcc9d41d1 := A283Jac.step 0 1 0xab510658f579c6cc5d84a1f9cd484810e8ce74047d487fb23c6e364060f29f187914226572a5e9f73cbc36a8fbedccc6becf81d5dc0d5c70748c9cd78fa8812fb4e5b52ed06fcb0 0x226e006fc h25 (by decide +kernel)
  have h27 : Nat.Prime 0xaec613237e992a29dbf833c41828d436b7d41d324dcfb93fcdb13f6e6484bf4ff923af6e290f0f979dc11f0633c0230cca3c565816c0399e35ff117f6acb7641e765fb135df037093 := A283Jac.step 2 1 0x14fc86bcc2572c348cc488626463460980472f33b7786c2a6aacc79ef2feff722764c19f36380c89187489e885227e9b4c171ded57df72b764fd8c14fccf775248783851c90869a70 49 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x1f9945c9bc038db371a6bc600da72756207f841ef92b31652216993e4400b3c7ed0020761f06bcaed30d708df99b9b34d7065387ec793141255396b7aaf7799f074406787930c60a85e9ed0af := A283Jac.step 5 0 0x823adffb46045af40abe3810874f31d4c9fa500a4501f6861c8307c4da0cae48c52d4498fd6e1f75d0f23f0efc2ae7954b5390db1ba10455fe05d4e51895a26b1d071fe9bb8c07803e19b52f 0x2e48c537 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x2c7ec3854f09e3dea2320fa33f5e4344d273341b5f2cfbe4a15086f0de9fd243c36ffe40bf6a861b82988137d12659e86c656c7286e7ee3edac041f503686607b0631a0389e4debc384630b127c2325 := A283Jac.step 4 0 0xe85f36af7701c60ab4bc337a9f945bdc629d812dd6021aa1a6a4bcdee2af53b281b6d13c068d51ecbb2ed24411751a2021b4fbfad231c281717cac85cd6b10b7e8ef6c1e42ecf7e23e7d8f9fa1900b 0x1687b57 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x2426fedc50380924e3c8acb4a37c96a7eafd9a563d548ca9c3116da3b4e1dad70ecafe949b868cf71a3cb2cdbef863185e5a3793c14e83a4c0c15a6200831b2c16825be11c8b93f406d64ce061cefb15 := A283Jac.step 4 4 0x93943453dae120b82ba3b399d6ea03cbc3d85ab442aae866d430746904a1e62c903561bfa958c74705a1e1145a1d8cf44f233949c2f1383da4324b8ad7923cc93282565ded2f9d409e7ecdbf0b4ec1 13 h29 (by decide +kernel)
  have h31 : Nat.Prime 0xd40535e05cf071187962cd632d5e55a6ed31a4164d940f2443c200e7f97a22a406805b3fd58dfa4bd721fee7ea94cfbbd5c08fa81320b9ccc6e11e57382130410c40d608dedd2d632fc0dc451dc4b6ef75269 := A283Jac.step 1 4 0x1e010d6b50128608384c92b230e964b6e455c74105a1aa9186d9e32bb4d9c405ee0367ba4e10dcba2c0070b2fce51888d1cdbaf45b0e406b82562aa983da106394b58974c980e8a3290be834fd46b8a63b6b4 0x5dd590 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x43351ed1fcb5df79880a47a6de13951a87d3ea4969db5cc4b8d27115885ead170a6793ecbe0b9f4526538a4ff74d119215a1e8eabe5e9c981b9f19ef46de6acfcc1d88a43057316d9114aaea60e890565c2ead3b9 := A283Jac.step 1 0 0x1a7df8b2362b5ebbc3931a6916cf2f94920b740bd01df9453bef6a1229cc28ec581da22206211ba021cff9d52cd6a2541bb79d53bee5af7ec0547ec953a6e2ae527102ff906190e24826dea6c762fbd939f804bf4 0x5126 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x2d27a1fd008536ec16707b4fd4d9e584cb57aceff2ccc44c2851327c28e96408b6d70e94b67332b74c236cf3b29f4ff04fff29f669315c2e71f40d0be8ee1759eddc0ca5d5901cd7017338b4cee25804653932a6589ea72a9 := A283Jac.step 0 1 0xb6ce30bcb44ff54f814bdf0ee0f13a29db61c0ee82ca8dd50d91052a1c3e2c52e9d96507d2c65a018f594f7a4d86ae30261c971a4703a44229ffdb57ff8662dcba436bac3a9fd6ec2312a656c960eea8be28b37d777740c3 0xabffc7ef h32 (by decide +kernel)
  have h34 : Nat.Prime 0x2b09c665247ef8590563358816dfaec291cf90d4b36b2b18966d641e56fe73584e44f9e5bde5cc56b491c3d8493c1ff75a95089a90aeda2c68dccdf2672feeee95cb42252c590489ced028b868131b61780176874dc80c55667 := A283Jac.step 0 2 0x7b43d9ad8f76d5e1e778a4807ffc73b6ca7f2ab0768ae8ace9f893c613eb7c645d93d3fc409f359c7a0df4bd79b957764cc0e43764ceade2c777ba984afd47707f0a7cd0e0d8539c6cd4c41d6cac699a50e936f774c7e2ad2d 244 h33 (by decide +kernel)
  have h35 : Nat.Prime 0xb6e98b2ddb1b9f7a56e5a3826136a6baebb22787fa8777287f50e980f1b96a374ca526106710a4707f6b805738a016d9ba49107877a7ad33d618742b10a82d388ab2c565ff9220548c4e8579bd47d291cc1f9fd9388321381739 := A283Jac.step 21 0 0x3f546e9d96673e945fe8603add266d2cfb07cb4d75454a3363c21f2cad9cae70d1adbeac975f2693af538eb2c5ec226702d5cb447a5d41ca431f6684d73354e0e467d61c77bb90faa56d675315505b81cffbbc9fddc81aad80d3 68 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x1c0b4e96c7d7fc3381d2b551bd67a11028a3108f99294504f58527cd050fad88fa80521603cd4d363f893b6d5f6ec0cdbab9a939acfff53ad4ecac7dd3266865aa49ef18ed4a1d5b4a8164b8f1bf70862fb1a51322342f5ffe32b4d := A283Jac.step 1 3 0x71425aefd19175af8d29648544f6777d749de75be1fcd9c838828f3c051b9602bf95918481ddc84edbcdb66b605fa14e336adb5aaaf3f120dadcb0c6ea90552d1d9b6b074f62e07f0bfe8ca37b272485ae4954c7c465629c013ec2 628 h35 (by decide +kernel)
  have h37 : Nat.Prime 0xa6032f08b2a2a00327d2c33a0fa72381178eca590e3a3d828b266ccbb6a5fed58e62fdec3221a1c1d1bceeba439e1bc41d3d3f39e0967fce64920c07ab5449f7ee69f3e10839b55380d56298f619e63ab44e18ac8a08294f4badcc43b5 := A283Jac.step 4 1 0x2b27a4f2ab3d6e8d4c33be429378f591daf253c3403679c89043065a783b47d74191118e2017cdf07a77a64ba8b1c6a9b16abf6d51626e5b20bcff0723278672058b354cbf2f637d68e14285a6686611938701d3a5dfb584cf52cfb788 0x5eb7 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x5eeff617b357ec0d8df81150e60f8ed7c4ded24b6998e248f55f5b5b87557179544b3041e0b327a6fcd7516d58c71cd845bf876d5fc224bec8e8baca8d047260879bc625cf82432af5385743a99868a2ce43456351cb2e30aca88bd13335ed1 := A283Jac.step 3 0 0x1d8712fe6ff310e18d9908fd1b3910fc5832819baa5c610f8df425d6f178e263941510d727a227ddcda17a2a756f6eab917e46d6b2bbaa50adb810ae0d3717ac67628cef603916557b0687e30b448c14634320ca5e0987ff6e1b31186e7ddeb 0x92660 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x2b51de7ab0858e65ef57c166b9f9f95dd484ec55091f12c0ea7692dfb3b0acd72cc68ef50f57bf87e23effd7b5125ad97b067f31df07ffe898abd7e0c54565600c55e94d8971d8ac26806eeaec0fea9fddf3c9bd6e5a817c1f702936240ee44b47 := A283Jac.step 3 1 0x7b2e13922982ed55f93135f2d0a4b66a3a9b18090b0d6c999fcd5a0479a1a4b9ddbee766fb90daf32172615990ee7720064576176ca8ce5d030524bee46488a8f9e0aedbea94f06a66853d98f051c2511377bc3cc127389c194268374aedbd3a 1869 h38 (by decide +kernel)
  have h40 : Nat.Prime 0xf628c5e5caefea98db78f8ca6ae9a22e5d8d11ad7444c1e0984ea7b78860ff24f43e8876259eee29746d5c6b0ababc9dae7346245301d06822bc3b54000d8c94dc4376584ba355658651b8f69e7a7e8235a86af5c02e5680035bf252f57ea3f4d0033 := A283Jac.step 1 0 0x377971cc9463dab83687d4017950eb08e493d127cd606d6adae32367a4f3ee4d413c6d7d83e6f88808c29f99b1eeafdcbd167e328dbcbc90b20ec73e74aa9704ef151e1835a2c0975cb029574b4d9c9e7bfcda585264a1392bf7f35f7cffaf3ef93aa 0x5aeb h39 (by decide +kernel)
  have h41 : Nat.Prime 0x69861de8445321a2318ef36e654d7a22b6616512ca5868d8d1a8914e89c3fd26295e35c77e3bf9b6583990cb00ca2992cc1878087d120604535e886126f5a11b8868b6d49b02aabf482ba4fd9fd5545e4acccf87cdc768944d14623cb0c00abe841b1ba12d := A283Jac.step 4 0 0xadb254d5aecee7a8ba5db51eac712f2acac51e70ff1de7ef4fb76795d1222e0ee4448b66b8cbcdc0f8541330d4bb5efacb62aa1e8128358f889c632abfbffdbed5c3c0d061da3568b0824e21cc0c6eb34cedb5594fc5498d947688ee76741af2781307714 0x6dbe1 h40 (by decide +kernel)
  have h42 : Nat.Prime 0xb914460acfe55956f752eda4033b52723d81a649ad0dd0bf6e4e873f896f12b0b18f0b73bd5fc8380f2341156d1c51f47a0eddcdbf42f307ddf58e393fb98eab1b79297193a847536cc6005f5817d11e9e9743d2b010aee7c32b625267497ac6405debd0fd038e2c555f := A283Jac.step 7 2 0x45f7bc710938d6ee168762010476cedd8510d5f8683634e2462553a30ad15e92fa2348089d43c33a150415ae5ef1b3ebe23c03ae963ece924c718886ace9a23957cdc580c4bfc38fb86f7125c0954762fb8f29f1e66a2e13b41cfcb646fb023134caa3873a491c80c1e5 0x1c1001c1c8d h41 (by decide +kernel)
  have h43 : Nat.Prime 0xf1bd18b056c356d0f1c0e500cabead6b7048c980a017131bc8cedadaaca680822f0c382e61343a15eb54d23e19d09f4037e3c3d281575afb3e8f5d832f9d8a7c08e76cf82f9a3a0d8ba25a8bcd29e74c5d30face58412a97cd8f97b119dc89f243c78364264de2d16de709fb313 := A283Jac.step 2 0 0x543150281e398dd982b424958519b28b276b8cfdba29ec4006f58135c49b56b8a9de8e849862c2165cfa63173192c7ba1324a06130fccdf745fb42d8c781525628378c0bd7022e932f9188461c8a22739763046be17b61a08b0466a296cfbc0cc0d28a9150fe8b55eedd33f780b 0x14e5ef34 h42 (by decide +kernel)
  have h44 : Nat.Prime 0x386be28328401783446cc572ef5200f9d374fd07c55d62b5bc1e479489cbdc7e627b1a1cd32ff08e9dad0c11fe86712b3d0b68f461b0237917b24652ba8c01439fdb32c8adaaca0986a1d6ea3ee8520ff5bac2502f9e5f2e81778da3090afc2746d4b4b1ecd36842aad97273cd4163d := A283Jac.step 3 0 0x161a783e5a1c53c4e4a8e9406b1eb5324bb7e212cebc80f6b5057887b7ebde47e922c50ce70edf617d68200bd6f8c93e189f3140d76ac87698eef4c092bc3275aed0311b65641d9bfbe8f3f3423ba4be17f42803c4098b6a9ed36418797d2a9b00c5f128017f6baebfd787c98bcd3e4 0x3bc0 h43 (by decide +kernel)
  have h45 : Nat.Prime 0x1a0bfd87d7888cfec85a450ba40773cd74e87298dab2e14c08e3fc405c7847c68c21878d39364249ed9e5159cd57d37de3908cc3ebfa34f3447c67011eeb3f731996b83f1f46710ec24cd30aab153d7fbf0ab6ac654d119f31ef3c3beeeb9e043166d806c7be1d3bb49c3751de979839198bb := A283Jac.step 1 0 0x1a6c9e321cb5a115696c69a5dade534169698a3f4dd3f301fec54ffd8e024949d917df342bb5eae7c632db884f02f357f0f1d7a758c466e18ff64a8278b6486153e34980e9bc509289bfdce703fe56366373403baae28c05b0c8b58995116f9914a28be0b75af0c56412b0c4a0aeb4589f5e 0x762e90 h44 (by decide +kernel)
  have h46 : Nat.Prime 0x12ac13f3d343a0d93e56ec2aa00aa2a52b5c8974b119474fae88958b1079eeae26612248fe613445b8b223ffe11b0379e93415d50c4879d8db1aa893dce64b9aaa7bdf0d38b3a76507f59f46619ab6b1f47fbef10a004c96c8b2b21af4a9c0d8b42fff47bd7572bf1d4afaee23052a8bb044a21a49 := A283Jac.step 1 3 0x285f33d4af3bad980e6affcfc27754b64e09263abfa9f2f57aaa1a4cb8ee4106021d2f8c60b670c0ee599f6caf29061bf0b8a053a2e739baeb8b3cb913785eb9539b0e06228bca1c59df1c8c99fbe6e0d7c7d2bae48ded0e51dc8924efc1fdd45f6565189a0e66f16d02c069a9d0d757bd37b1f36 0xb784c h45 (by decide +kernel)
  have h47 : Nat.Prime 0x7f19ef9f50822e26f0ecd222600c71c3c8b800750e15ae9255b7cc11d1ef44d901439718f3553b5947b683f79eab9e9f571b2abc6dfbcf7b5a0c490b14fa9b9bc6a093554ef312c464273389845da17ab3a61850627e96f37b1c3aeb03750776f65e139030fd1eb038600d1750eef6273581fbe5e010460b := A283Jac.step 2 0 0x2127c7875df36101a6782fb3e1ab4bed6547c03668842375276b77d787ce4959b85fbf0744b61c2c0769dab1240b8ebb4edfbd3ddc34cbadb34710643ad99c8c7b917bc87e9a9e1be95e40c4070d4249b4b2ee9d14a31dd8222ed7923b37f9d55c23d227817a1fc88d448ea9da017d42b247fb2da127449b 0x6ce96ce h46 (by decide +kernel)
  have h48 : Nat.Prime 0xf5f6a14591e49b2c2d48fad11e4c0d79882824176aed2dc38ff9717b04a0961b75f855a0d10f0b7afd5cbfe1051365c8f4d328a9a78b367c2d5bd9716c458fb95a3ece855be44c7a6ed48614a01c2b6c66f35272a664f4367f2e5a7da0db6d17f625d418b9a0349d97f319bf05f7b1c82b3b48b6b80ee198a3d7bb1f := A283Jac.step 1 0 0x3fb78b4cd97c961bc84cc9e1e72ffaf611af98bf2044c316d93522836fb343c6be72c28a6a48091359ab8249666e8be1b3a920ddf294056aa10c75565f5385105cebb58c37a5096f43490aad419bb5fc16424984a8eec5d81884127f697738cb105b0b23e0cba85791040f0cef3b2c52c4671066d0858805f429b8bd 0x1ef67b03f h47 (by decide +kernel)
  exact A283Jac.step 1 1 0x1e3289edf90661c05bea99ad0cfc2110a2cf598cfa2af82ea1cc8eefeee289276cbe8d82fb30cdef1ce06b6134f3a3cc29f43ed9daacbbc7565ea9e6fac52598a2b7932b829399f1546fd01f550c210dddb4fed75cbef127a86e8e996bd6b4eff5ecfc842fcea5e4f6f0255adb00460df371723558a823f058ab28e65 38 h48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness82 : Nat.Prime 0x27cf1dba1e5e1ac80c18c27bc86307a1c5056bda080d065b6fda0d472c1b3119b19700f68ae213b0f984f9b710340117ffe08381673208688a531f4785c627f92a10079236f4bd6d3b0bd5de00e3e211707a67dd01322e3464b1902051 := by
  have h1 : Nat.Prime 0x14df5992d5d3 := A283450Pock.pock_of _ 0x1be972 2 45 [(0xbeb1, 1), (257, 1)] ⟨base48817, base257, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x13a1148513 := A283450Pock.pock_of _ 0x6a1a 2 37 [(2339, 1), (1327, 1)] ⟨base2339, base1327, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x7f3a15ae5be5615b1c6e02256e35 := A283450Pock.pock_of _ 0x4f7ed514 2 111 [(0x14df5992d5d3, 1), (0x13a1148513, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x32c3b18d0d1b86152dacf043998f4f5174325 := A283Jac.step 0 1 0xb55b5d707ac262b52f4f851f552a44bf64d5 0x6625538a1 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x2cf3c858c35e950fb8a29d66bc1a3e95d1e6bb610ba235ab := A283Jac.step 0 3 0x64ceced22615073b8ae4779717415a16521b1b8c5270be 0xe2b09ca608c h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1ef5242705f2ee538ab433bbc9e03c9b5b61f0fda798917754fb3935 := A283Jac.step 0 1 0xe069d58a3ef5bb1943c7e331eeb74978edb749a7cd5135fcb08a70c 0xb04d1cfb h5 (by decide +kernel)
  have h7 : Nat.Prime 0x9cb907058e1dd686ee3045e6adff34b44efb7f791bd12834fb76ba0825 := A283Jac.step 0 3 0x1d531729b7f4fb591d2ca0a754eb7f7d35195f235e945a943f6f97308a 1296 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x297b00700f502f52ec5f020c01e27a163e7be3d23301cedafa6d28d121fc7f826bf8d125d := A283Jac.step 2 1 0x11ebf1106efe3313b6883ef8323a8c42385a39bf8fe52d2eeb1b912d9acca6c7df0012155 0x43c1b09673778a2 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x5d54c0fc22746a7a93d5c49b043d92b20c96b6c969b0cf4e899746973d7d0138f2534e1189 := A283Jac.step 1 1 0x1167441934eec04241205d01994fe22bb84273c0c2c3cc9ba1e2bbbb17d40f720086eead44 36 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x486b578ea42c1cef04de0b01d89656e7afcca1dd825b272cff956110e8f8b9bddfd3b1e60305a9 := A283Jac.step 7 1 0x1c57406984f157b7b64c838e49152afc1ae105c8bd59f138723eeaf74e56e2bdbd21c82bcc69b7 0xc6a4 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1a06937742ffda65e5bfcbf4a9d6073b432d8a2af85a83b2d233299425a577b5a9198aae20e1aeaf := A283Jac.step 1 1 0xb8eb7469c2921476c0d1a2d79207067b6ddee1a15895ef63eb89f94f2b4f616e36b3c61ba8a46f2 92 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1c291d900b7ed750419887afbbc495d31fb046807f4122e44ad11f1abced9bc9f95a880bcf268added := A283Jac.step 0 3 0xa85c240d23851fecfa360f8aead388374b0928eb261d9f48efacf44df5afe2f550c4467a6d001db73 277 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x563dea8923347365c8e31f8a2f0a0ad6910bd7e989d937389adfb8a0d5391c7333d23ebbaa11b3846d5 := A283Jac.step 0 2 0x1e7449f716b6ff6763533f76517125f3221d031fa27ddb807e61bf0336741cb00916b7cdcf24bbeb56f 49 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xac7bd5124668e6cb91c63f145e1415ad2217afd30df64ad8b2e78afaef4298dd67ef9a146d9ff35a781 := A283Jac.step 7 1 0x21ab9a111930a62a1990ed97ba0244e019c76585fbe941125aa2df666c313a14280f95b78c4101f90ba 2 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x7f2eff488db2f1ce32e9321b40aec74bbd977f419bd5f8ca9566bdf6db4b61c3431fd5e5d9947163ced16a9 := A283Jac.step 2 2 0x8ccd1f575e96c67d9fc2ea6d9a509049b99d547cc487d647b0b243788d5b486deb995d2cdf05342c56abda 0xbcc4 h14 (by decide +kernel)
  exact A283450Pock.pock_of _ 0x581b4d54a4d97a97661623e137e954037d4058e0a3ec31e4dbca69a7cddeaf35e8afa630321075011189c440c13b0 2 742 [(0x7f2eff488db2f1ce32e9321b40aec74bbd977f419bd5f8ca9566bdf6db4b61c3431fd5e5d9947163ced16a9, 1), (5167, 1), (2953, 1)] ⟨h15, base5167, base2953, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness83 : Nat.Prime 0x48f8c57ad4e717e0cd8588fb6b71ced5dae46fe809f8c7f0992db5956b1687dacc392eec386006d1f1184647a0d2cf02f048bbfffb9c33a5b1c2c6da0f1936d8db24c1999c529fffeeebf0446ccc6d19a320810ef3d7ff1eb5c620aa2efbab16a65c5615118336cd4761eba1acdfa0e1dab2ad5ebbccc5e7e88b6fbc1b0018760b := by
  have h1 : Nat.Prime 0x79b677 := A283450Pock.pock_of _ 754 2 23 [(149, 1), (71, 1)] ⟨base149, base71, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x4882ab := A283450Pock.pock_of _ 402 2 23 [(0x2e2d, 1)] ⟨base11821, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x4019cee73fcc6d := A283450Pock.pock_of _ 476 2 55 [(0x79b677, 1), (0x4882ab, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x20a3520b144ffbac0c6d47d3 := A283450Pock.pock_of _ 0x8258b81fda 2 94 [(0x4019cee73fcc6d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xf596c7983ccd2cd63c806c82876e1def06114e5 := A283Jac.step 0 3 0x687390b37c4d29701983c7492562c77d293de73 0x7864ed086cf87294 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x10c8cf0acacc84c8dac88eda363ec2367f3fdba394fa33 := A283Jac.step 0 5 0x4c4c27fb1f97be837bbd6db624748c3d1033e1cde9e1c 0x117ef59 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x2cccff227e6f062d5e7973cccca2eeeb10aac8c30417e8f83 := A283Jac.step 2 0 0x1009e3cf5457e5032b7e3383c6208b4d1fdc0b380a59646c7 0x2ab5 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x265acf84785ce92c5f8552cf3eb8934260759264191b644ccb5bd99 := A283Jac.step 0 1 0xf7b50d8bdbefa30ae65899b5931dec925f7aea85a43f0cdc118b8b 0xdb2a87 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x11c34860fa7a0f60b3d0cfa4c8ad1e8c5044e52bede6deb2db9c3ff2df9 := A283Jac.step 0 1 0x586448bbc434421b2d27c7395d8744d4dfdc10cf87e1e9562ca8b2c0b6 0x768f h8 (by decide +kernel)
  have h10 : Nat.Prime 0xec8198f7398078f82b0bfa775eaef41e556b7295017a1c02beff5bed7f0997c9 := A283Jac.step 3 1 2 0xd508ea h9 (by decide +kernel)
  have h11 : Nat.Prime 0x7c25f766526b4105b03253b5753270e1f070a8d122f2ba243d279ff822107fafdbbd0b9b := A283Jac.step 2 0 0x2e5f93df299a04327042ff48edac500f5e84b0efde5e7e05a613b20c88270ebf1729e512 0x86618f20 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x10c97b39b8e40316a40ae1a747c6971085a29cccfcade61deaf5195c8bd63a4b9a520fea79204d0bc1 := A283Jac.step 0 1 0x10589d471c634c92c2f5feac843af645341b53e0be30536e5c1f08f17d036c5997004c71389524dd 0x229d9ef345 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x7383e5786b49c0112c22da64ed4cfc43d61ebc11baf7f5e33fced1d1d3efe54de61a66873e177d1c208bc16b8b1 := A283Jac.step 0 1 0x35544a0a805f5e706d80fac68edb08e23e08088c24dc989769680bb36147b4cc3b7fd1ef1dae7836443f838d5ca 0x6e1975b100 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1719f18cb8acded0382996a8ee2c56e8d407d7a777ca123c52b84d437c66116c3ff75bc20dadb9652dc76d7cead91adf1 := A283Jac.step 2 0 0x58a7d812342cf9c7fec337ab9977bc0c4c5178a2f5bc2f56df630ed23f0a1ee2aaec6262ca24d75662e1c0a9ffc485e2 0x33323c h13 (by decide +kernel)
  have h15 : Nat.Prime 0x304f7b3fabfd966947314eaebcfd394007c02d2dc23fcfb79289ae28b69b58152987c716b4eef87a1885e2098172ec08de65ba2669 := A283Jac.step 2 4 0x75bb4aadd64b443da4acf210d0f84bed853fa364800736114022cb9326550bbef8676598192ea0d9ff2d9cb5448b962bdea174dd4 0x2175b928f4 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2aa62ace35d5dec8f0d9877642d78c8a86d7a7e2657c55600f5d8c8d105f1b42e68c04429b119ddd45f7edb57ace873a28feabaf7df5 := A283Jac.step 2 3 0x12268d7bab68e30ed007e6395d5fe6ab0d33cd1c604b661d7abf336ca1c856cfb8cbb6d9bbbbb7349c790fc5a97113cc0e26734df43a 226 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x44c36983f94c92f27a52b927ec4507d858e833ee452036a6a0c6145c456c2a854332dc58f9ecfbd63af19b46904dde88c2683e47ac028bb := A283Jac.step 2 1 0x1ea9464d663dead5d48fd52b04d49df0bd7e8f980ebd053d434c81362e717ca7192b52090ac61b9a43e8a00dbd7f37adedd39fcadf07a4a 6604 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x9ab7ad68f0ec4aa1933a2099d39b51a6c80a74d81b887af6e9bdadcfe7762720fb47c9becb111b02bab17bb24272f3a54588aabdc6191e1b := A283Jac.step 1 0 0x203a8ad47131948c7609d134b38bd5480872ddc12641733fd150562209efc3d0f8e1ae9ab690b5638d6b81874e03126ac64abeb6b2ab79ed 36 h17 (by decide +kernel)
  have h19 : Nat.Prime 0xc043805e0863a23e09149bc3281562d76155fe730d36f9ce1536d59e00770f5023cffa39d13dc4ff6f927e672c5bf86e63079af416844cc8b4f := A283Jac.step 1 1 0x41648c4cdfad38acfd78ec47d449466068df985f63524958fb0f1cc000e87d938d42800a8193496eb574e497bf43dfa06b83ce5057e31abb126 5090 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1557be40f038676398ec0ca672f417bfdeab16c5ef88894cf374dd48911548ffddc6f6e6fedefa44c03eb5c77ac75a2d96bf3d63250bd3b7a749a47 := A283Jac.step 0 2 0xa62b6c3730da90b386fca879b36ff8d9c5081bdd90dd21ee73a46d93f4b2052f9342a50dbda7317241993a3ea363300f9e1b8e1af5f4a6b8731054 7275 h19 (by decide +kernel)
  have h21 : Nat.Prime 0xe16ec98de953c40bff3d459e1e323ada9fef208ab2122a3ccb82614e7c70b7b005f01bff4db60d7878f5ec90e04b5cda9460e4e0b400504afc0fc2f5 := A283Jac.step 0 1 0x6b8cae5a362a5e7adddb3da18e8396f75909dd836120424b894a030afd8e6a2490d2f9ade6a18424e31b2e0e47089b85a4b3220238e4cf4a2d6f43e8 169 h20 (by decide +kernel)
  have h22 : Nat.Prime 0xcc0ada01e040615f8e127fb65d339d9b23fed465ab0c4f1ef060bb75f583d70020abea98e66395059f57681b4586b82765401925fc039171e4b0ff265b891 := A283Jac.step 0 1 0x4024b377998d2fc6ce22789793116903f6f60ecffec0de8a874c27bf098fadfa6845d1a244839fb1b40a34141d909ebac3d99107e040b5704cffdd53e1114 0xe7b59 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1cb186a843890db16ffa99f5a51b4229d10fd5de4c0dbb2059cd9a5c96868a3e293e349eebf3ba61339833f7266127174792ce18f4f4bf60d57df7eb224ddd5 := A283Jac.step 1 4 0x781375139f4970cd36e53a98f659402e79b530ee033a63243e6358bcb7e66bfc80a1ed8f177bb3fcb60d366e681debcd10d731da5d5f10e520875e2c5ed4e4 36 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1e06bd0fe28a210520678a12e845c47eac9aa7e078473c4cfe72e29cdada9d672a6739e385b8b74270e9e7bc1f474c147fddfb14e22f2e9f1847faaa635525a2a6747 := A283Jac.step 0 1 0x3ba22a0c271572f6df281f35baf8d0e8b6c91c96973f6010b09aa33f899703322803e844995665fcecc0ded0e9af63d524a80898115525587392853d812cf252a14a 0x10be443 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x9070b0b4387530217d125c354e06a18faf822e9763ddc65b9ced42bab4a41e091a8d483186b01d6b4ab4c472e8e98b9e42c80cb4a09ea9d89c5c6b61d66f61f86ec93fadd7 := A283Jac.step 1 1 0x3fb8ecc2542147f1131f0bebbf116be261bd45941ac729119739a49c81594302708bc2492439db0c35c9a429a823cc1323d92c2b5f8c5cf819a72a289a21619f10170d78ba 0x4cf79d h24 (by decide +kernel)
  have h26 : Nat.Prime 0xfeaef35285dc8191cc6c339ded4829373e52e6eee812b714e13f493cfd2bb105c5554551660e9f68a661a084616f38c480a324279280cc3bbfdf8a3336e566efd9c99394298b1f := A283Jac.step 1 0 0x52cbc3c389a8a8722133bb25841065f3bd1d9323d384f85c125d548edbfcd4af3efe7eeb1535b9bc37fac4f18032263af012ef481379149c59df6688da839d40bd57b251112ad9 0x1c364 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x37b6453a0d483c57e4b7ab4a8be7c90415a2228442c4180c9145d80557618eb9432aa72a90b5b9a71ab7f0b734759215ca53f98d627558e1e75150d2358949164a8149937b0ebf57 := A283Jac.step 1 0 0x3bfe499e2679753c4c29945516740a8f0727be84a4db9d113ce4affeea2f875456ac30949d4f1fed8f8e7fe945d2b0eab7102f4f004bc7bb5fa2fdf3f7cefe1571f7fdd9062f8ff 56 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xa3a76b5a870431422fdb872afaf8de7bff8c4564842006a4eabd2a8fb0ae9340354d4b0d290842842eacdbc40e9c84c7d7b55b563def21ac804744bc6058e77551ce1790b109bce95 := A283Jac.step 4 0 0x3e59e2f92891476215f2dca1149d06ac5ba7c46a2404a36237fddee27e812f3ce1930cd2f41108e1a9615aef7fafc2b5c3407b3f4be852039ea6617a5202cecf50258cf929bfc717c 47 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x3ca113f04171905cb87958f72f0ae7729998202c4147da5e245bd52ecc3168dae34f32cc2ff1488c888079ee7acb2d41e9b2b0f0802b565a990a39ada0ccb18f5e21fb78c775e93c224ac7 := A283Jac.step 1 2 0x1d9a09f0bccbd981f10cdf74f4a62b5f11d39d6b610403118317bef13241c0dd50c7817e11eab4426cc46eed8d320f178174aa06388acfc94a1f78d819927a23be741b9d855649ea6de004 0x5ed74 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x2044badc9ed4b115592e95998ec98daebe3f371f8dbe7df89ad9e036282d4c0e7f7ae6c92c84000107626bbf5b15aaa602a8907aa91492050b56109c609ed57218238b0523990e718c423ca7b := A283Jac.step 1 0 0x5fb35835a9e944708d2cf19c5b7b08788ac70bc984b341f93d2f3663278eed6a05aa93b5d723767209dde38290480e29471635060f33a15300be245d97667840439e9567dbb93fe4a3a99671 2180 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x11d5dd0436edf10c9bb5e681cad2d906887932b8b9b93ce26b9ed2940efee15cb767ef154b51c95c44d6330bf6f87d5fa466818325a6b90589b0f1b5d13709fc2db68cd1338d26d5dad5be254fcf9 := A283Jac.step 5 0 0x5af414596e10b6326b19b031500cd067d075123e772224314436f0ee6c8a40e193ccbff9b549396097f45b3a997c4fcef844a7dc89d55fb791703f7304c995f6a93b11a6a8d61ff0dca696f5f201 0x8d7f h30 (by decide +kernel)
  have h32 : Nat.Prime 0x23abba086ddbe219376bcd0395a5b20d10f26571737279c4d73da5281dfdc2b96ecfde2a96a392e275ec01e3ce563d091a3e252f91073b443f8e719da90fed9b5d6962ed5b07150d9ac646055f7df := A283Jac.step 3 4 0xb306b6e31f81e395234dfaa8e0cb7ab180a0533fa6f9936f9f65f6849bc99fa4e25ab930a1c511223e71fe06a9e527324a0776e0b54186c60ca018c66c1e5973d079fd84a47e53c9810c40e20c2b 2 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x30e3daee938a51a86dbca9327cb7e4c3f68d29d779aa133330bdc67fb6f310462507b8d0c10cdb4e74ba3159dae4f5c6ee706353c5cf9e5f5a3e510bbacff3357aa0e92ffd8ff4eb655e74f806512420f := A283Jac.step 0 1 0x12871d6b1aabde8f4ee2725176a6e02bae870a69ba456e300fd44d91eb547c74e59ec18bd07c65c71d6856f417132a12eeff9d28ee5c4cf45d10ee376fa10ac2ae690a186cead037612acabf7ebe01c8 0x15edf h32 (by decide +kernel)
  have h34 : Nat.Prime 0x1bc056358c1f7379eaca26ca786b220a7be300d01f3f5a05fe9ab8bc5e88d82cd0e4f217fe949c3bf93f9f6b2655f7ded0d8d37930a68b5423e9a4a2b5df3c6234f5687f0f29ad188d9f303ea97bc07c56d5 := A283Jac.step 4 0 0x118da6f77ebca9ec04985be8282661906d928aa06e99b106572f5abd84121191b46a70a1b7fdcdfdbc32abdb7b86c357294f89ad6177d7583f09445428690241e1c3498d63d5b28d43cde4a2c200c8154ef 2325 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x15cf800e55ac7ba652136518f194398fbeedc6fc02acdaf9a594d66ba8ddf5b243a7b146be26eed59501ebd8beb9d982a62d44d9ce6a0b10c88dc7c2f070b14e202b2611d26ac6566cd4475c09ac59110dca4e2091 := A283Jac.step 6 0 0x554cb97c5906d2be6930a296b8c0efb3fd56a11931988d961bb8801eef0d32974fcace19e25e2a8f70837d8bc458bc0188a4915058b76928884acce5153e8b2bb42d38d014e9cde90e918a1c8177af98a61091414 0xc9329b h34 (by decide +kernel)
  have h36 : Nat.Prime 0x166067a6fa03153d8f1cdbf9665ff524c4ca279351f312c2f789ee209ba37f65e84cd2218975d749980f5ba7fd04dc58d8eb281e7c402850c9d6b59a54df6400aeb5be89b1cd3bad59387c323198afcbff4f42ac7226d2f9c9d := A283Jac.step 2 0 0x86dda05829cb7eb045c6e3e945c40f41195f6ce0723c9e596dd75b70805b2986d8b9559f6b373d5ca2b1abb200d176c3d9c9f99789d4eda5a3fa70db7d8a082ac89ac84a6e0bf886f4bd25e40945e9db74a13c6ba6f66a65b9 0x106a4cf57e h35 (by decide +kernel)
  have h37 : Nat.Prime 0x13cd0d7b9220fa9078775a602dee373a446d846fa53ca028dab6787aef5b549cdf57a233e625ca575eedce35b55f4d848f42ed0337750bb1dc21520cfc06f3b5413aebcc7ec6cb1c138036e400ba5529060e8486a0f4a2ab6d68e4dc993e7 := A283Jac.step 1 0 0x1bb3747974a885fade30dc48a608cf98abd9211dc6223dfa27c426ec52c843435476d6f461f8bda901e8fc3da60adf0db511ee9d386bb21824db0a75a65b1b62082278eb19478648e1d0c7db78633d2bd384e8f9066b1a9e75e358290061 0xe288a8e2e0 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x5c7132fe2c661ca0bcb82211301a37c66d1ec4aff3d15121bf84a13f66da0472d03f8b42f0ccb1125238237b3992b3b34d577350be361397483f2c73a47662c47135cb6ebe578d09fcb894b2711a681e49df578f0b193deac6d7b1b30454c8949f2a7f2ff9 := A283Jac.step 1 6 0x2f9fe647d9e9180b9e8139b487f1b1450f5654dbb7a4b74f5c080a2a8cfa22b88f4270e615ba26216f54772d2987818b468a9cfa81f590112a222b8a1a029870c59a663279dc4390c74a541a65990fc2eb25d54b8e7ba0013f6563cf7f96fa63a4312e607 0x4ab270a91e5dc0 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x24b836f15642cf7f18f6640833cb6a07a17828c0a42934ea17c2feccdf2ab9a45b183da127064e95f708ac98026e75c148c8ac7fd6634a7f8accccbcfd7da0b20cb8918e774d6b84b9fdb0bc1d6e52e4f5e977e49512c935ab5e034461925cee774f80e4b0bbd := A283Jac.step 0 1 0x3b05c80d0cf5f5e1464acb0130ae93d565b538810aab88157c33f31100d38ec5d37a9d6dfe8fc599620905ddc737a172be8954ad0a95d1421f4567bbe787cade53e0e43cc3a0fbb731f484bd93dad67004376aa539a25af5351ed9c56bdd52be55dd9fbe068c 1627 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x7e393cdd9885a944e5cef7dc320b3c7a3b0d0c16344da5e4b1ae4be03f22de24f92353d9f625ae23812dd14a885bb4c86a31d107794042582a69145bb8f15c6b335012156d6d07b92224a75bc0d7ecde22c5d8a528fc57472da3603b21076161c7fb1990d25fe3 := A283Jac.step 2 0 0x52dcc8dcb3bbf93d4e8d85e5a6abcc68c0afeac4821afeab936ece6353387600a021584f018e5caff5f71f0435c3b4b536252bfe3f8222910b5f428eb3aa380234b59eaddbe82b117b102b8adf4c0d61ad50eb88e26c04d8ca3712fc80022f9b187c91c340fb1 55 h39 (by decide +kernel)
  have h41 : Nat.Prime 0xd9b5a411ca6fd274edd576d7b9eb00ff752bc1dad89f2f5b7fc933da40245ea2b51f7e628b4b4bcaba3fa285cb4a15187798a348f64b04180433c489bab54223185bfd7873532ef9726f7ab6290825a2892a9403f9b7338822d1f239bca7331c71f97364c30942258d51c0d := A283Jac.step 3 2 0x40bcb2f2abee32844742eb35b863e56ec517f46d5f3bd5b399996aaab38a079a84878240217758d842e3969950840e4f87ee69402ce7700c6cd5015cdb3f8f8983d1461ef4f42180cdd969740da971d4f7961a7697d76ffaba6014d2f3a4b3522ff9a7baa04600183468d80 0x1b98c05ea9 h40 (by decide +kernel)
  have h42 : Nat.Prime 0x71ac42804f8332827021afaf0b69734b81e356b5d6909e8bade8b37845b3555f03a2a77eef33929ce3cec3894c68a863804ae50a93a3e4949487b26385f9d9e74dc0839ed79ca7a4872c305972ea8c708a0aca3e2ebc24fdc074a3a01379441f5a2497ddebf827e2d4c714c2a73d := A283Jac.step 2 1 0x9768633e1be086b2892bcfeac41c41b75602bb7b385e346e29b4d9109dcc610b6fad459fa8e4b2c2493775b8e6d52cda655b5eddc9825cef23251186c50bd7770d53ca6338878e24599fba5dbdcdda86c69b0308f663a826bc8fe709ec1f13875938b9a185fde31b90e92c9c117 0x85aa6 h41 (by decide +kernel)
  have h43 : Nat.Prime 0x7208bb70cb68a76c12c05e84fcdc6245962c91b4d02b2b0174e7193f3ba0628849ba5d707b22a5bb4c61d5686c09d0b7a003e1b21a775635b00d5b24c5f263258851ac1d65c1b395fe0f9dcc91c8ab678a9496813a909acdda4aeb12862f832742bfbbd5106655557ad8395dc2b45a599df4de5 := A283Jac.step 2 0 0x2405eecaf8a270fb36bd32ffa800e322cc58102ac0d8e3009b095c9aa81d2cbdc77152096803ae7681dcfe9e67474df82bfb180686e0b1d43e9065bb46a4d15bcecccae9438ad53b44405d4563c1eb95586ac2ee4aa7d96c295c2c4f1e1adfdd09651741e55e768a7a9b47a0e8d264191bb19f4 0x100d04142eb0 h42 (by decide +kernel)
  have h44 : Nat.Prime 0xdcf0eb2a8a1ac4616454b721a9eafe66d2f65a4e5353a352d27fc0ea8386bee80ed91509ee93211ae3fd8d7a51530463c607854913473708051aa0f295ffaf3999ce275c9a4a3e5237b09d678ec11fbdfcc40d52906b0fd759592797856f43a4fabcb61cbcf2cf5a308fe61b0a20a1859f975f17 := A283Jac.step 3 0 0x22eaa91d3629525668aa0881773930372eff0912df552d574e71dbe8b143660ff3d9e8eac51f61122992d87b7735f4f3c663d5a17b05daf5d6a3bf3e3cff8f24467a8497d0935fafcbb251d7c778ea0a09d95369cf26c8281bdf7ab36557218a1e348ba803bff3bc5009bcdf7b36b5df9d3ff370 31 h43 (by decide +kernel)
  have h45 : Nat.Prime 0x1ac12c7a26b93dc7cb26422d139374ce738bd4ef7c1720c7077d785c65ed511e19cc498c33e3d102419bb421cfd90d8814fae923d9559fa9f89e39aedb739a204bc022f6015ec8261cb65bb55bee5a8e8a2348df55ffb21d1562e18d1bfc56edb9292c88bfbf2beff5762209ce9a7be4034c7f5c87 := A283Jac.step 0 2 0x1e5fc6ac76d3f705c152f9f4c50398089630284283cc39efd04d648d714ceba5e06413bca37f33e24ed2aba380b87fad187acd934b9db6e262edacfb2abba437c5e49b188f8dd50059aabb5ce00dfa52d2f3ad4ed5d656ef52f7502e7aef1da6b10bc41ea56619726db506e3a62e81ac9e5f7128a 31 h44 (by decide +kernel)
  have h46 : Nat.Prime 0x4071a90d256507dd39a142475d828d5ad3c42d88c2747b5f0f0fd68d76ebfb5d8d2a05c7899250e7dd996c64b6b4023a0ec3bbc4ce259d58b05aec6e161da9e6cb7712c847ebf9c1475fde00b02ab9b8f3566a23c64e62c3b9f2d59951e596d8fc009831e16b5ed849f7eb7be78e0e87651cfcaf868fbf80a0d274c475 := A283Jac.step 0 5 0x1706e8cccf71f6cba99d0fcb6b617a4a9ef7f4d9a8bef4d3148fc743a4c9947418418bb97a17b0cd3d3eed303b42c7f54e033f229c207a9c604dc139f83f09420cd56e65e70532023b326bdf1e3033d84851eaedd663ec67df97f75942c0b9e2aed84b4ad9fa055b94ea84a52222acd45b4bd672efe6ceaa35295a73aa 0x268a1184ddd3cbc25 h45 (by decide +kernel)
  have h47 : Nat.Prime 0x25b37e6a14d46eedc7eafb0a4810943a16cb50b375e2acfcc88bc0009a8665f9e6c989898fd77d1ce57ff58d9b72a71d7f0b3a254ea9b961168bf139172832a248bcb755292a8d781302f38615399f00428b23da223b992650c41a1cd1417a75041bfd2b7e5a01ff52cb1a220087cb35c6145718e934c9060addee279407ab := A283Jac.step 1 1 0x8c1b19250aa4a2ea1fa463eb23a1a498945fd8cd2992f9a08636147e66914b4fc44c650c28ab75e8b609b69d0042ede3ae1449ca5b192b2ac0afe31777787f580d7f27cfdb0258189b01d4792adb2387dd86f820b59cf7433e590e6597d602b7a3da333e43b2a7cc4293a1db4964de74660eace0fcb4a19d14a7dd15d22a3 0x95c4 h46 (by decide +kernel)
  exact A283Jac.step 1 2 0x19df774664e5e97254bebf6e1934b050f19df6fb026d77f957a2ce28c05e1c67cb1915d611346ac4f0a3475c4aaceb991048b7e52dea9bc315f220ca9c3ecc17d72118f4e614742d8b82c70acba2b67156c69df34b4ca67e232a23f0761626968a46de19947b54d0ef3a556739656aeb0c774dfc6ee5a476e97fa8c508dfc9ffa2 0x1ef7f h47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness84 : Nat.Prime 0xcddacbc06ce51cf8284fe5c2edf97616d7b9a61bbb1c08f5c920f00cc988e5a5b365bbeaf1c17df210b5a6af0e6f577bf1113af1b73f38e7f2005c58d53cc9a6b5b1ffc03aa8ecc6332006114d41 := by
  have h1 : Nat.Prime 0x1b2d11 := A283450Pock.pock_of _ 16 2 21 [(709, 1), (157, 1)] ⟨base709, base157, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x1fbe5 := A283450Pock.pock_of _ 60 2 17 [(197, 1), (11, 1)] ⟨base197, base11, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xa5f603313f25 := A283450Pock.pock_of _ 788 2 48 [(0x1b2d11, 1), (0x1fbe5, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xa087c71bbd860cc1e5cad := A283450Pock.pock_of _ 0xf79f8503c 2 84 [(0xa5f603313f25, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x43aa301b6d := A283450Pock.pock_of _ 0x46884 2 39 [(2741, 1), (367, 1)] ⟨base2741, base367, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x49947d9133ef5a131f1 := A283450Pock.pock_of _ 0x11661253b0 2 75 [(0x43aa301b6d, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x1d395 := A283450Pock.pock_of _ 36 2 17 [(19, 1), (7, 1), (5, 2)] ⟨base19, base7, base5, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x206c7660fe29 := A283450Pock.pock_of _ 0x48d8 2 46 [(0x1d395, 1), (0x3e63, 1)] ⟨h7, base15971, trivial⟩ (by decide +kernel)
  have h9 : Nat.Prime 0x1129c7cd7d65 := A283450Pock.pock_of _ 0xff9c 2 45 [(0x6727, 1), (163, 1), (67, 1)] ⟨base26407, base163, base67, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x33c88ed := A283450Pock.pock_of _ 2940 2 26 [(73, 1), (23, 1), (11, 1)] ⟨base73, base23, base11, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x23f0b := A283450Pock.pock_of _ 210 2 18 [(701, 1)] ⟨base701, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x66965be72b5cad608eef8ff903ae9f9d2be7e53377e4240e653c3322ac515612f1e9a4869ec0 2 624 [(0xa087c71bbd860cc1e5cad, 1), (0x49947d9133ef5a131f1, 1), (0x206c7660fe29, 1), (0x1129c7cd7d65, 1), (0x33c88ed, 1), (0x23f0b, 1), (0x1667b, 1), (0x80cb, 1)] ⟨h4, h6, h8, h9, h10, h11, base91771, base32971, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness85 : Nat.Prime 0x17a162abaa147e88c8fd2a9094f1de61def8f94460f9d307b72a9d5dbf4a11923e18e0130a3cf065cd244ce194d57f714e57f7e3aa47a6a52047cbb242adf73bf29725b2015b2d79f351e34eafcc968021a72fdb31557f52245a4947b55b11886fa4df46014b3a1c5b875fb8739fad458e39a942fc8c6db := by
  have h1 : Nat.Prime 0x36f6d := A283450Pock.pock_of _ 12 2 18 [(257, 1), (73, 1)] ⟨base257, base73, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x492bd198d7131 := A283450Pock.pock_of _ 0xd3890 2 51 [(0x36f6d, 1), (6599, 1)] ⟨h1, base6599, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x28f5b := A283450Pock.pock_of _ 190 2 18 [(883, 1)] ⟨base883, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1128edfd := A283450Pock.pock_of _ 1716 2 29 [(0x28f5b, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x1793226fecd93e0534b53f0bb9 := A283450Pock.pock_of _ 0x4ce798 2 101 [(0x492bd198d7131, 1), (0x1128edfd, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x11a7a5c095d99099abdbacfd53a1a815 := A283Jac.step 0 2 0x2883413e7a205413b94af76b287ae2a 0xbfb735 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1573d7e18388e69e94213f14d068b98e4818c11fd := A283Jac.step 0 4 0x955c49a7dd2035a1ea57bb9f7f24e8e940b8bffb 0x1371114150 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xb994440125f205a4c8c52af887a594506f9102df04421 := A283Jac.step 0 1 0x585e2d86d8d44c0e9c38d89ba25d33dcd48faae7d0953 0x8a694 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xfbc1a54e7d6da49982a258112730f0769fb0edc94dacd66555380e4d3 := A283Jac.step 0 3 0x6d4ec4a6a74f950b46970f53d907c8357bf3f77af918aee95c6789efe 0x15b4a0b68b569 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x147b9d4706cc6fa84d54dd5245444752ed4ba38cf6f5c12572a22931e0a27 := A283Jac.step 0 2 0x9f5f54b9d895d9d679aa0c83af73ebe2aadfe1d42b981d00cbd235b97fda 5332 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x21d0880d784032c9f12c172ba5256942e5176de5b8b706e320f874aee08e958b78ae07933 := A283Jac.step 0 1 0xbc4f18a80910dddb6a0c4bd5bcef893742388d58abdddde846c24cf931f03938d42a7b06 0x1a69f7d29cc2d h10 (by decide +kernel)
  have h12 : Nat.Prime 0xe2f491c8a0e4db866a786ee96f3fae3eca3135710480b8f028fd5858974e7a91d67971b989c89c7dd := A283Jac.step 0 1 0x6ddecf1af4db599cccc1ebe3131050ec989a431d05510eaa2a2506d5732bc8614e58b34f22bfd2214 0x6b635f695 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x77c3ed5b9eb1e2c552ffa919bf42357150361857bb909a0e1877996ddf6b5a824ed5a8a96702b72f50e1af1 := A283Jac.step 0 2 0x66cf75d407deffbdc68ee773bfa28c5071917aeae2104aea430311198eda4569608dd49b1482ce43124a03 0x8717a3 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xa498310ca99ab80494c163ff03639334dad9ec544781ed3b1e5aaeb3136f4af76ff690e9805c47e19d30e89019d986cb := A283Jac.step 1 0 0xfb4b5e170d5e3beddb55f8dbf4b025b5a5f909cb9cecee20bd6610aa226ca3b567ccfd0262ced910afeb0e458503443 0x15fd2aac30 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x69544c798b02cd9f4305a02ad618f676875879f6aeab12eea031bb72fe35a01796a70ead7cca874151412af31b35570488e18649 := A283Jac.step 6 2 0x34a2dcc6857746273f2d5deea21e7b2c999a3561084a4f8d6860f421f1c3b7ec4c17a8d02935847df9ceffd5865b97d919756904 0xa3d295ef h14 (by decide +kernel)
  have h16 : Nat.Prime 0x15ce73d529c79491f8e02a28de532b068a05514012296aeb672a42be3499f4572647cb920b46810ad9d376cd28497ffaa244dba8cf := A283Jac.step 3 2 0x2955e2ffba4c9472f515ae76932bdd93867044a5d31435692119fcc70044a94cc1fc5edf47970668ec8de607fbc5fdc0b68e1cad4 53 h15 (by decide +kernel)
  have h17 : Nat.Prime 0xc64ea5754dc9d507ed9fb96c012d3d49ceedf24ac00da83d7c718381d03c027a1fbb9e9c794f70d1b0af860297b44d59cba4d8d21bd3691 := A283Jac.step 11 0 0x5985fea263a1f63335281fb6feda0ce582ddec5c57333b8d75dc546cf559510527537c089e14f83badfa00c99124b8d37459d1c93439ddf 0x9180e5 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1050d87cf6b66b16f6fcf43172d8c8dae29673bf466d1fa78f0d16e1d8925d8c49da34363efc2eda4cc87492d7bbdebdcf805062f21e7ae56f := A283Jac.step 5 0 0x3880d209e7d309db79c1a0fd5736da69e17aaee9c355dddb54641a68cd42a22d33f9237ab5a38a1d157f1e18f215fcd20f21af07c5bbf145f 337 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x4bd6c6ec0160d2d17003ce16b1286779fa9d406fe0e3d80f02fb53f94f58fa723375072f2b4b3d9f72c6a8a7b50bfc2ef0d0d0184f6457b220162d049aff234e7 := A283Jac.step 1 0 0x110fdfa9d1d0572a3ad1355836c899da6cde2de860e16d69f564971d5adcb30a0087adaa8c513362b9d3406d87e804df72a852a52ee247afca7f29555881f5af9 0x4a5efdb053fdf1e6 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2fad55adfe1dce888a5b645f63ff568d3efd3bb255713ca3efefe01a8b51fff22b7e3df7104cbc06f802f3da97f737af1abbb56ca5feb6a332dce5e816914a43534b := A283Jac.step 1 0 0x7080965d98b060c2789c8a5764be488df294df2bd9d7ff041d5b8623d1bf1015e6e33a807a91bdcd04073a7dc695a44d4a499af2d6c689babac75a019b042329786 2575 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x24584bab96126adc7830b160f3b3bad3c67f7d0cef4045711cbd453f5c2aaf737505bd7192a852ce769749dce57125c58d12750b0b10c478eda18a4bc5e4e56fc4563db15 := A283Jac.step 0 5 0x1ac806a02417a7808036016952513e326874bd35ee3202941e2d577f63fffef367fe7229fe00993e9d53b4b6cb01a84b1b6f0d9721f1d3efdb615d69a16433aec36d5c79 0xc3270 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x714ba51470d5127e8df7f0d12917e1c76088655d56c0c8fba096660b5abd74b174a11641af1010c4d7eb6747572350669cd367a1d5805e1f5a08f6d11668a58b105518066ab9aed := A283Jac.step 0 1 0x1029f9bcd2b6b309733a840fb3b0c224b00ae54e728f36c2dc9e1a7d7df2f6d3014ab9e74cc68d163fc7d9e5d8e9556ceb0dda36acfad7109b5bb14fac52520a62ac78a95cea7f9 0x31e02e5 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x3a2d8b355cb727f2d8cc944b15b9259632bdd64623b8f7ccb74ccf073f60d6a4d25eea96eb576580ad111df5ece8b0cbb582f8e2ebb0c3c894b0daa739e5c2b4094ab27fa24117f0110d := A283Jac.step 2 5 0xc7a6236281778d8cdbf6b40cc70993558582015ae0e68274822ea5398c1feb74617cd65391755637753c953984596a8ac042b73946c2bb7aacfd6e15492adc56048c5ac29a15bcc092d 0x83752 h22 (by decide +kernel)
  have h24 : Nat.Prime 0xb22b7a536bf0ea57b7f28625f287031bfb656036cd6676e2f15b3a0632189158c442ae6e31266dc89befb7113225013c866ed79a23cad523d670a8388a1b65361fa55f6f50299df4c5033 := A283Jac.step 2 0 0x2429feba6b9b246ff6360434236533271fcf2ecd8e8e4e723771976a5f69ec7be343550e079bdde47138d8673c6ab245c51602dbc3f658a971f107ce60af526712ad6338011f8c8337595 49 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x4d8bf4f0a254e453f4744839b72a71595e3a06a280e754d93cf6955a123e5feb4d72d440d64e392a0120f90b1cc2ad696d39b3bdc4ab6b1138a1e4c3aed5d73fb4d7c149ed55457bbf9e41d7fafb := A283Jac.step 2 0 0x6eb2fda92cc44bf80447467bbc8903d7a5b34d6ca5a383dc62892880612a693d03738aa640b7e295f9217bf1084eaa294ae9372c28223feac80ace0a3b0076e11afbe3bad303c6b92dde59c71d2 0x6f6be9d h24 (by decide +kernel)
  have h26 : Nat.Prime 0x1393187dc883ebe64067f72e2ff75218e6ea86e222a57423b706b19f94fa1899c1242bbd593ad4a1693bfcb764463e28ea6bfecec64c99de60fa46438c10046741793cce7d0b3d437802be97852c00b9ab06b9 := A283Jac.step 2 1 0x60c132b725280ee30c8e7d5d958a424e74547200e6d4b9fc8dbdcb5157effe057eb05b683be8019f102f12caf0e5ac2362444a57b386bd3c619409a51127d1ab28bc6b3aa912f59501198cc8e04c99fe09b1e 0x409ecf9230 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x28d60e47e81fb65108bce419caf0e4b5133ba40422674a99c20366edfabafef2427d857fb3f64b35fb99b6204783089aa41b3c12883a53a2508c704a50a9ca94add3075945fa3032d8874ad978967b86134f381ba9 := A283Jac.step 1 3 0x9dea334b3f44cac3d2b8c55e9a330fc35109c8f0742702f7bab940e69bb896574b00d8ca18994158985afb75f22484fed7cda08e06115954a410165073e6a049ce8d6f2b37f65df82b752c536abcd6288946cc9e3 0x21610 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x759d020179bbd5c8437a87b5894eedb4c4f4b5d328561e0bf7986c634932b2671d20248e5d004b7dea34251212e5e45514c4b00d58f58777bb7ee5322c37ffd330b976830110b9627dbfbada659399de1eab81423da45 := A283Jac.step 6 0 0x2adedfc07377581d287f3e85d7661be07a1a74557d3b92164d389c93bbcd8785f955fcc8a647a401bfe7198548b3e3744419c62c6299461020f4d18ed228b572430be86250fe35f784a385b9985f1cfb8cc17b9601f01 0x2e15 h27 (by decide +kernel)
  have h29 : Nat.Prime 0xb80a60266e3839388702ad9c47a018604ddc413449d7a90f2335bcb1f2e7b9dc93324218b94be76e7bb6fdcfe78e42cbd35924eb1f7415ce99ed999067632ecd3808ee82085936764708fbc1be887c56788b1779dc1b9fc68982d51 := A283Jac.step 3 0 0x367d6e6a849f312eaaa0feacd9a6802971ba31fa0758872d6c4ed014dc97d1475dc347466247b5901d867ed646b8d6346bcb616479395f9ea71df3728b0a305824dc2373a0952e94cedd0d69a917a273bbc1103e55b608bd0d52d2e 0x190964c3954 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x254aa54f2415223088932ef9b9aec8183fe26ca722a2a6db17a8b75e3675c7e6d5893a3983b9b3e697ea8dc1d4460a9bf5956b1901dfbec0a5637021f5325e25593a3237ed9c1552f600a9f816ffa98b720fa23f5805e6ad0b99d2f1ae18c257 := A283Jac.step 1 2 0x5694b76f1afa4b4862a64d3aff426b55a888dd89e34c3b45bb9dee44475b801e012e3696dd5bb77c4959564b692cd5c3790eb8784e0cc3958d5ddf10c7f81913ed96fc83ff4d451b710c23cad09caa74672169a20213ec4277bb052cfe03aec 0x33df5d5bc h29 (by decide +kernel)
  have h31 : Nat.Prime 0x3381abb70124ed771b1e93957c21830f983a76944f333967e2db2ff5d0c5a8d017c6378a80ab1d1519aa7ef76af59676bce8db1275486ec5fafb28184710157a19ce07dd63a46212ce7bd90f6426da4b011d30a33b30ad0e5ce6228d5578c532f9155 := A283Jac.step 4 0 0xb1049d822751d626602728a26fcfd9c2fed55e95bee9117631a892c9787997964bf5df2ad8cbebf106b7b0a81f74f35d23fc436e009ec3d1c59e3a6defaa23e4880d58160247ce8bade2be0ecf6ae1c33a67d5ea011f391ccb7fbe6d4dede28cde58 0x161954 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x5a22ec8042009f906f758245993aa55b4a664f838a99a475ccff93ee2d59e76c299ae132612b72e4ecea5e30fb2dc74fcaa5667ac6fe01e88695a02e25ebf7521b6eecd2aeefbe3afddd93d78d5fd6d16a20da2eb28ccffe6117d7108286f018819475 := A283Jac.step 6 1 0x1d95630f98dba08671f73bbfcf6c283b081a903e71c0b7e67f58c6593a77d4d3704d860b6022b84a0d0b80b6d5090e5ebed307b1fc000e0174d6a852a6dfad7006354c19578a71538c668f3e17ff447e2d1c44caf2b39312a67a9b7ca5ec48fd19f78b 28 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x6393b4e570ea5046c02200fa835719ccea2126b7818ddbff6388189c8f79e1f92db669e877f8cfdd86faaa2e7c7c82bfd60e8c11988dc25b3b1ad4d889cc55516d54244107ace62e007f24d5139c75d67e55822bc69b4b9c3641cbab37fe4e72952d18c09 := A283Jac.step 25 0 0x231c534680d3f1ed38ea3e9cb5e1800e614eec56cfc15073c26654a2f8291b62ef7a3ec64ac44e352bc7d663c4c0ef7ae041cadedd32af3881f146d61e325c1b84f0ba699a94a4b160610fb04c6574e3d38fe1e6254b581edb3423d27670208ce0e97df91 4525 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x5b050359b9362d60ab9f14e4fc0d9d954e024d63bc6bab1770fa667f1b25688dc3c8bcce7da96e007d611f8e7dc9cf8359a94c720ab2a914dddc0ebd289954642828526844160a361e54c6b4d6d048e197158e39430b32d31eff4cce0cddbd4e6271125786b9 := A283Jac.step 1 5 0x2a80b30c9946aeefcd843a3763a5793df25bada5feeb836fb05ec49538203912b53fa92871a6a471f95d04737d2f50c1146d87d919ebe8e138f55d6356fdcdcebfdbd1875ea041af205facde19f257008ca6967695b631c721789d2f5c41b8119f12cdbfe36 3744 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x225ac463bd8812e09cc6eb42eda2a39a7a919e75c4fe2373b90482efb99efe968205a443702e1324ef52c889283a4bf2f3b7867c8df08504f922bc007584712f141e5a883240a2ccfd02fd4a0904671bf0c52b140816a8f9f2acfa1ca1e192630b22ffe437f0c93 := A283Jac.step 1 0 0xab4594e9ccb297658c8b6843d62b7785b214fe49641e6a30bdaf31bf27df6398f4509493df2b549bfef229443a991a6a862e85301de600428101faf351d296d48bfc9da6c3c935c2be3a6f7c4722641175b14fe3ccbfbd7e0a685cb374aa184fd787048033415b 1546 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x5a2bcd54ceff94d58141edaec437365618a48795f25ac779eb590dca8563e74e8735ee198943e073c50bc8517b050d705e911a5869760035d81caf9d2e09048ec6d5b1dc91f01bc01ff920476f2937d185747eedc9399990f64775bd8c952eccd80aa24676508fb0630fd := A283Jac.step 1 1 0x1f130ef8b47a5d53df8b833bee34a262335ec513cb759834b1507c52f0a4d0dae9c7d8641618e7ed49d57b30837cf1b7ec9f1dee698a593065911dbce653e66eb7d41c4ac6c665ad0058d3fddb9528ad7075cd727e5c6539e27d492b9621dc47badf5da4d680189e9cb52 0x29feda8 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x3072cfa1dcd7e4619559ff7553938676d92fa69462f1b8283a595db18866a34de940b018b97c94c1d6960ef9164259235043cdf7871c5550d791f27fb9292df9d1dd711882c3f47b593fb878f5f2a15d8088f6239c6f5469cb21e2fbe6471eda0c0fd158f73e008015fba5cfe37 := A283Jac.step 1 1 0x8c37e36d2633a4daa038ec162c46f26769a94ac4f3dc0e3095fc4fccc461591d4dc410bd7fb48f79f3807fb4456cb26c35302b0315741de1f928f449b71c46bea041ddb15bedc098947fd3a6811dd353a975454bce9c343b08602212fb252ad171d54e3f68162230a3b40550b2 0x898c2a h36 (by decide +kernel)
  have h38 : Nat.Prime 0x1dd5d861d6c60b25002f95e143c09fe5c7f6689992503bfeb3424da759d76d2f0794f0d6cb6fb1d66fd1f4d07feda17b4409b71ecf4e85caa437b4b42dcc4e08340745ec62ba73470e3ea2ee44ea1bc62e032862c8d02f6b9fd463d9c90edf57028aefb2916063dda3577e2cdd8345bfb5661b := A283Jac.step 1 0 0x7e9f5c487f682883fd4f73d714c906bd7d29fa45a18aa0247db23b717304b03126302fe52204294a726783d670f96303321c520d8ca9bf7289b41321ca55733560cc772140d0ef0661c037d586a083dd7496df34bc8ed4e44124e6b119a0fd72074f6d8e71a3d510627e9de527c1751b0b744 0x9da6184ae1c h37 (by decide +kernel)
  have h39 : Nat.Prime 0x15e90ae7d9b9702f2c22f2116dc1756cbed8f4d0c772ec0f0ba4b106e5fa342e899160ddbd6606997a1e2fc91df2829685f7227aa03daa40d098bdfd97fe53d790b17b961be1cb1781f7e311107ce53714068cb6f7184aa9df8f3c77c0c66ab64179a6e193a180c4d902330c626c6658fcea51e1 := A283Jac.step 3 0 0xaee7ad68def4284764f3ed3c5dd9f48ce1920f3b510ab2c5df723dc9243b3bc607f0beb1f2df5ba86395b9f84eba347474dd8bb4c8806a6443d0c57b8c6ee89377162db1a7aec1c444a8eaaae90ebe3bb0b171d4706eca1dc6dd13daa8f02d423069f7b26f65c69e24b6d3da5f0a362cebd1d7b 188 h38 (by decide +kernel)
  exact A283Jac.step 1 1 0x58c99be67337b932de308695e753d8930f9eeb26e09ecd94c0f75041233b2e3abd5730f0ed9611b5b417e6024b2b62278ac15fa1444882cf5e2bf44233cd424fdfeaec08783a3f50e8d788fbc5a0f1e2c7fa74ef981afd4c1bc84ce3580734da695def75c59de71874011055f84e7414702e4b1b0460ac 0x11418f62 h39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness86 : Nat.Prime 0x11931d4aae121047bb2ac1b1c5b06876fd234ea98d5bab283ca7fbde02687d9e34cd1e5ea7a9ab43afe0d261177dc22e6e5391410ba0a6b0863da061b36acf4cdbb419c8e46e20d2390c8e44880971b3b4da9f3e255c5cdbe17653e0ac1e2f01 := by
  have h1 : Nat.Prime 0x95b45 := A283450Pock.pock_of _ 36 2 20 [(0x4289, 1)] ⟨base17033, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x52967 := A283450Pock.pock_of _ 158 2 19 [(2141, 1)] ⟨base2141, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x50be9c42a205 := A283450Pock.pock_of _ 428 2 47 [(0x95b45, 1), (0x52967, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x791dea63f3079 := A283450Pock.pock_of _ 24 2 51 [(0x50be9c42a205, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x40f7d638f := A283450Pock.pock_of _ 4970 2 35 [(443, 1), (89, 2)] ⟨base443, base89, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xa6569adf30d5424079173267a1 := A283450Pock.pock_of _ 0x56960 2 104 [(0x791dea63f3079, 1), (0x40f7d638f, 1)] ⟨h4, h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x3e607a13b24ff8d82d68b2e6dc7 := A283450Pock.pock_of _ 6 2 106 [(0xa6569adf30d5424079173267a1, 1)] ⟨h6, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x6c43e0fe4403e8aa95941b063ddb872b73 := A283Jac.step 0 1 0xf8a44e618521c9ff7c5e6c3aec17ac8ce 0x1bc5458b h7 (by decide +kernel)
  have h9 : Nat.Prime 0x6cb6e91d522c2cd1ca80a3d9ab400615b6f31 := A283Jac.step 0 1 0xa65f4bba385e7b861426f83374ac95bddf3b 4113 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xe704af5e4e9ddf3dce5ea8c7877eb58c96a825 := A283Jac.step 2 5 0x457b588b046e63d93fde3e229ed2232e65aa6b 34 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x5c1316050e455be19a2825a0e3f66598584ebd15ed := A283Jac.step 4 3 0x25484f5ac8968f7754f50dff07e0f53448f5557ea9 0x6608 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x3759fcfb4662479904927cbdf135d186c7b149c01ad74c6f := A283Jac.step 3 0 0x1a0170d4956ebe656bdce646b875f5fb28bc0837a5dee734 0x99e59b h11 (by decide +kernel)
  have h13 : Nat.Prime 0x5e9b0704b1e667dc82b9d004f57e704818828ef6c6cd064b79d9151bdfff := A283Jac.step 5 0 0x2ce9106fb649ad28c1b40b951a38752b931da6cb30ca12252c6a89d9c1f0 0x1b58caaeee5c5 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x17a6c1c12c7999f720ae74013d5f9c2636b201ce87394bb62b793d737b113 := A283Jac.step 2 0 0xfa11b05e47045be5d4a15a05e795781dfb05e6c2a94a9b62bdc928f1cc7 4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xa9c0d1b52f2e5a95045444f4e204248c2aa437a0311b79cd8127637a2badbfab3dbf := A283Jac.step 3 0 0x7cc65397783ca3ed71283bb89ad9ec262a8bb8b7025e6e1394ae691b6ed2c7d181a 0x72d63abe h14 (by decide +kernel)
  have h16 : Nat.Prime 0x8f3058eb76a92187f84d8f92d38c54b993b008ad68471f72f57a6019578ac80557b8d1407e91c881 := A283Jac.step 0 1 0x1dfcaec1d362966e8bd212720dbbc564ea0f0a5597583c864ad35278f444be9a5acabf8f56e05323 0xd7f066981e5d h15 (by decide +kernel)
  have h17 : Nat.Prime 0x9aef5036c76501481fabec59dee6d7accccd796391ab2833bd5f50859e67e8206ab63e7993afb20a15 := A283Jac.step 0 1 0x39026b7c3c90b25b37dc3ab3fc7899a388ceee95dc2b65d1687aa1fce6b3c6d33bb22e35178f2ba96f 277 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x4362993141f5cf2c019ff0430b958da87f5f04701d8868209f90bd07b21724612776b842c85c58a43c3fdff2ab58f := A283Jac.step 0 5 0xfdf50f6c7b3761bac8d5ec3f297d5beaadf7bfab0398a6d0fc3a2bcf5d0d63941c9631be205f67d531d2f2593077 0x6f574c24ae3 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x320a8a3a5417f0e08946f9022075056b5c6980ed14987836bad6c11921befd324f1eea1bc9d23b492977b63fe3eeba304595 := A283Jac.step 0 1 0x14ca1975c75443c126fa5641b0a6e26262ccee446746126795a173bbd26bfbdeed0e91bb046e12aaa4b752b31cd6c3d1fdc 0xbe1bf77 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x352b32ddf9596fee91db6892427c55c2123018fbe5e1ffba26765ddc3b960e1fad45901398c4e0592d061dd6957edbc7d40349 := A283Jac.step 1 3 0x8f156021869f43cef3f65a0d147f122460eac54d980010ad6dd612c568f4e01dfdf9be4b0c75270d91d8606d40c508d071b11 272 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x20a6c1d247773072385e393da4fcb2f7df46423f92ff605b8b4a443a0d6a2c0b3bc4ed5e4bd33a794b2189f3197f9cb5e1ac45cc508d5 := A283Jac.step 1 3 0x47edfd2abf6e34c9fb36ba571ce7646fc8d63110e87569d8dcfef08555073a3148281f6aa29c80ccb01b44dc325d388d02ddcebb3e06 0x9d363c4 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x309a1fbbeb777199dd044498ef118cb837ee27478baab8f525feae3d708ef7e252aed6fd1b99d1992007ffe9cf0685cf1169cdc1e66ddb08cce2d913a594c2439 := A283Jac.step 3 1 0xd5bda30a6010d9e83496ebbdf1652f7e3e7a3d2934cbbc501f98874725d5711b089643b2e364ab31e47fab13eb2f1c4b3a41d24b92c3066ddf9add3f16f5f830 0x17d0f3ad256dd34ff5b80 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x6fb710cc82ddc7eb33d8e7f69bd5d1a954a6cb8fdf121264fc0a2a64cb729b319c05e8574ce536e10b0b960b5a769f477743e9b99b7bb54a5796790cd766efb27a69261dd := A283Jac.step 6 1 0x7aff23bb916118b1692c7db0acf6c3bf15b0d0354997c5449b7afbd35819a1c1e4fa81db22519cff8da795f1bb6107286162c30ab51e80b325fc98a665cc976736c85770 0x24c6ef0a2 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x5409e26f1861fe27fadca75f0f7274dc35620919967a843e5f6955ac1adb92a6edb2a1642ba9f50b6fc705d562a6549a94ae084ff7d5e89f5ab42547836a70f390bacb38baca5 := A283Jac.step 1 2 0x29220222a78d75a115231d462be2c9d37c094364ad0663fd20866e2449c8c968876ebab2ac7904f352b67f41e721de20f322c76e6adcbb0274dd2431adde18b41ffee809d03ff 0xc094 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x612299eb14e174670825ccaf1a420fe5eec537b2ff89d5ab99d5d7cbd804d365dc89c9481bb2683b79b94696753d977d5c137233638a69955ddea835429d90c46a037398301051ddf913e3 := A283Jac.step 2 1 0x2947d57a1091ed7e827b7a1e7e708ece67e791041341d5152f8497021e2cee0b3a468d918a0ca7677fde05ee82dbd79fa8a6246ef83878559fcb521ba7cf437fafce26bc70a95bf094c484 0x127e51bdcc h24 (by decide +kernel)
  have h26 : Nat.Prime 0xab4a6215ffc63eca2a9ad69af17d09fca542caa3bc0e0fd0f306dbe26e48ca08087420884299eb3398024dec9dafead8a043d1717d8bbe5a9a4210a1bd0fde82a78bb19a4d073b6c236152e77b7 := A283Jac.step 1 2 0x3b1e2e0666891d7e7721fb7d751a337a972c37fb3da75c0dd82b0da3d06a6238403e6c6ea5302ad89f8d01e2441662cb26e43582be87d59ffae5e6713b3f017833d9e1138f35657ff1665c6f79f 0x1c36fd h25 (by decide +kernel)
  have h27 : Nat.Prime 0x4fffed6f664506b34b85f0dabd68f5fa0eef01c4188451430680e411f0a1dedb6072bc71a39b02f9044b8da836251e1b14095f3f9e7b9d7126090fbe8bca09bd623324538c4cff74d87eeafc3722c7 := A283Jac.step 3 0 0x1c97fb4a638874d6e6efdd23fc717c3a04738df140cdfde09567eb2ccc27048af4baa4d971ae6f131c8509a383e8ceb537faec0c35112a0c945bb33bffebcde6faff3fa266048590161d78116b97ad 1913 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x2f8be80c5ed48c8e4a5de11743b19c6ed52815b6940609fceb718b499ff05bcef20ca49cd0152ddc751c7d053581c9fda0ce717942a96850c244b33bb3725255c7ec340abef7a6cff582c972b6ee52c5311eb := A283Jac.step 1 3 0x833788173c5f8ffd075a690708b8a2a437e54a5511ede433d278b79d7b10560301ad1fc7a8e45fb6687627a92becda5b000a0da43691712384cc1b76c1912adb8222eca8c37bd6f4b39a47b8cfd71977c130 0x98263d1 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x13545da73f7162e03cc5a869283a2dbba2d21acbc8af70817d6b9a033f708422e2b119cfec2c0c33f6f0275c126948b4c781706863c903a8424e7f20a4556cf934bcc8366b32d2926386ae1919d4a166de4ea171d := A283Jac.step 1 0 0x269b86df35e4736a14c26cffd02fae14a6783c9d1ec1e3ffaa5d03e89dd38400b795a24a7858f268032878384b097f59f26819e80100ad508037e7df9609676495955ba1a7c2d930dbb5778ec9a63f58934ab3da 0x6813 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x4109557c6ba0b8f11f517dc75222a1a428cfe23b03ea332e9af4e3e929f8cb825d5166ac596d630dee3b9dac9e6ba75d2c0e1a99e296171f0fcbb37ffd2811a85cff4514a1dc2ee020a550bf1ad7a729d45c42ca750345 := A283Jac.step 4 0 0x2563780c9a2477f1b6eebf93011cc923d22232e77fcc175d683b3d10ac785b49aeec3c1ef774bd32d6ceca4d45182b18ed75dd4cd150c14f34b5dd13cf6213b2733f5928b88857a096cf5835012d33c5675ecbaf71dca 0x35d574 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x1b1b11d25fbb9b9a631072c8e4bcfde032f031aabe8401ca3f5e3af5b541a0a1ee907147aa72b37bce2375d96064cfa330694650a21a8244b11719a167650351a969c0596ced23de543ccfe0ce23a931742614cd443183a1ba7 := A283Jac.step 1 1 0x30604c3b70f72ede1310c3c31ff53f7c0a8ec4398418e57e5a04a0b047f68dc013ca7983839a224e399682a45128471741fe0426711327c28788c62b2b97d4ca03bcdafdc1cdc98f4279b5344ae428acde0731c63b258cf300 0x6ab1f h30 (by decide +kernel)
  have h32 : Nat.Prime 0x594576c10d2d75b6a2967a5e50aee068fc95a809ff5ef21d33fb610f9aea332122c95dc1f6fcd6d67a1c8869153cbf00d9ddce1dbec11cce0f7a7cdbab6c5a5e0828c771711550f562a4752eeec251924383d7ef6555834c458fea3ef53 := A283Jac.step 0 1 0x9e10a5d70e84b6641a7c76a6e1c46d2f9b19175a1af255daa0751f4240ca8bf4b82e03c89d43db3f852b41c5c0186341fc11739dc25c5f2c1d4cab2a9c3b2aac5de3ff7a414612640d5c3b7f68c89db636ecb87dc22e455ea7c149dbc6 0x34b1f65e7 h31 (by decide +kernel)
  exact A283Jac.step 3 2 0x4489e52cac97a83121f74b438ec999a05665aec650d142f304b3cab0f91eea21b128687d972bbf3948d7b3cbddd3a2a8dd4047d9d13bf6412414e185a89ae490670f248063cc545b7e263b443680f27f27a62d438b7e8d9d372c5d02e5ec6fb 0x3265f h32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness87 : Nat.Prime 0xbb977ca8de34e967dfba45a584da5efd8f8b9acaf603598a6a6d91b30a66ab4654f524533d23bf931e61add87085f0ea84e2e4a203576b61c1331f55bb2ef196b6d36c9ea4185a364ed6a81c3ca7ceff9c429891ad0ed65a085b56f026d7a3e2c8e0665ef4ae1724c8a2ab0128c8ec623 := by
  have h1 : Nat.Prime 0x2930a688d := A283450Pock.pock_of _ 116 2 34 [(0x40db, 1), (5741, 1)] ⟨base16603, base5741, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xd738d4289bd3 := A283450Pock.pock_of _ 0x539a 2 48 [(0x2930a688d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x53927030bb7b15bb5e3eeb := A283450Pock.pock_of _ 0x636808652e 2 87 [(0xd738d4289bd3, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4acc70a99dcc89d352ba10147 := A283450Pock.pock_of _ 3666 2 99 [(0x53927030bb7b15bb5e3eeb, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x18a28f5d5fba5a84bd995dd8ec991ba93 := A283Jac.step 0 2 0x2644d04d09e737d16c772aaf0253f52f 0x54505abb h4 (by decide +kernel)
  have h6 : Nat.Prime 0xae9f9a752318b5e236a5006ba149dc3ec97f1d27 := A283Jac.step 0 1 0x2abb24132f47f8368e57a4e1ab5a6a67d26d6613 0x716a3499 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x12cddf69c9707b24f68439ed459d037735fcb478344468f := A283Jac.step 0 4 0x6599a0711371241bd6204f3731c898b1a51688af4bdc5 0x1b91317 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xa93cdab814f4544caaa609590e9d1732b016638fe450318d := A283Jac.step 0 3 0x542caa5a5798a7a6fc78ea6d717c03a53e61ccba80b33fbd 144 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x212d9e20f69ba646c7b46cf5239115bbaa9cf2d05e00cf8aba7 := A283Jac.step 1 3 0x1cf043011c65a4c140a44ae554c42f089d9b785a2624148e94 803 h8 (by decide +kernel)
  have h10 : Nat.Prime 0xf8c701e618465c0f21c7ad117de209941859ade5be88702a93f5d3b0570f6795 := A283Jac.step 0 7 0x35f5bae34496dc2eb0bdf0c1eae6e4f1f4844239cde18aec274cf88b9959ab6a 0x77f8b4b79b858d h9 (by decide +kernel)
  have h11 : Nat.Prime 0xfdadbd548af0a0c4a6d573703fcfa9a399cd68e8dc27890b315d9c0a2c830813da078d := A283Jac.step 0 1 0x2618f0e04e6cc99d641882bedee4249af7d23c92d3d3f31a2eafd583bcec9950e7629f 0x1050b29 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x53708e03f536c04b06b18d22119a06e9d6a3ebfe63e81116e40620e7e232c32668d04c33db508be51 := A283Jac.step 0 3 0x78a5cf62c63f96cc73b20347b4c060eeaa747bdb2f4464e15914e613f2f6f59921a605162379b302 0x543404a4897 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x37e92c9f36aa8f94fa26c9169d2fe787dde9c9ff3cf2e31da38ad7e2b09832de4097339c370a81d40e12a994c7d := A283Jac.step 1 1 0x71de5eac3f81cf6d2f57333c5a31b346146206e1843d6a431bd0705a43950b19b2a40c71c990fa1eb2804c5dee 0xab8a0977d5 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xdfa4b27cdaaa3e53e89b245a74bf9e1f77a727fcf3cb92539d23357dd78b90088bac3ea3d8b1b1af41482c07077 := A283Jac.step 3 1 0x60135e058fcd24769dd0d27b4e395f7a1226e49fed4f441641b05a6b08e255e0f269bee7cd2114f69bf976865d7 4 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x4626983708d047ce056a5c25eab8821c7797d2f0609541e5bcbf1cd8708d1180a478961a848f894daeb64ddf96d6c08d0099 := A283Jac.step 1 0 0x1f98bc428706e6fca43013b6f870f3e13f7fac5a18447660aa623c2ba259ded526de43ac7bd5dd59865f7f904713d9754f06 0x504cd6ad4 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x8fd507ad2b8548866df883c468a70633083b76091059b739c45f1fc5499cfebca69a381e8ef42d6e1cfb9a50cb170bc60642d821f5cdb2bc7 := A283Jac.step 1 0 0x1f8d744d36db705ca9dd922bae99717aa0db1fe95446949b0db1e223358ce3fa529d424be10d6c4170d8b93b906ecad16b21db2c91e25643f 0x20ce25f06a60f3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1ee6c4a63459a294e1a0644f327be254f6c4c65bf283465d69306fd360149112a0acc24dfa5f56fb89349ea3947bfe29d63d2fbf50e89b5b9b5 := A283Jac.step 5 3 0x3c555b272609b4f3c5224543ed9e82ad57f4a704eed887ae60901baae3ca242c60956260850948529506fa394b396e971be6c4a93bf75643ad 55 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x807b33779a80febe4beac39058c29d158ad23d4ba3dc57bbb9ae67b235ec0384530f6c9bcef35a162df5d6e80a160f0c6c51b24904bd9cbe2d61ac1 := A283Jac.step 2 1 0x2dbc83481d5a32697e28c61d5f045a8a995554086d4cb72addf207a7820eadcfeaf14fa9ea1bcae7a824ff566fffc0e1febaeb817431bbf23727533 0x42864 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x4823d6bd1cb18054123cf0e610a0b676ac56b99ec8ed8d89f8042bade91d3251c651c7b64aba9ca4d109983fc84e012e9efedc9dac624c789370274428c483 := A283Jac.step 1 2 0xc55a5f9dfd35be13e1a07c527d747e55c9ff6ebc995cd807abb3770441a266823641f3e79079bea17cfd56704fa900cfaed03d4f92669b198465e526bc56b 0x8fbd53c h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2927d225eb3a9381f6579c3e80446f983bd989ed4208e5db51ea011b3b1994110b3532c75355d2bf3e65dd2cda11d24fbaa88ee676c1553501afd9d1e8639385a5 := A283Jac.step 2 0 0xea406bf270e013c1ab3fa1d7b28822647c91e76de77ee63582977e6c12d1d14ba6556d19637d86b114d40bac1ff65f5e405df0e94ac2a71b3c648da348f8dabde 0x920c h19 (by decide +kernel)
  have h21 : Nat.Prime 0x85acd7122988c21c9fa18ffd019e4876f665137e1ffbe695dc8f8e97f275946d5c37d8a62726fb3aeaeb8213750fcf1ad6262d2ef41cabdbbf4e70b034463f8e601af := A283Jac.step 1 0 0x3096792f307c5179fd18409a33fa4a387576ad13375936089e27c00c0adc7d28cae1c072b469bef3693a208fc0ec6d3b8b11aad574f4f649668e4483fd5c50c27d320 0x33f8 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x8b5ca5686b55177e9f5c0b812103e84425f87846699039f114a59a04e1421cf1d337e542c1d7ed853d5876ff4051f0d11bfa069e21772c6814798e3687139b4cbda3364cb := A283Jac.step 2 2 0x23eb24fc231de58caef0108f242fffebd6570c25d08256cd18759521d1884b53afcf43612ba53df63e036d105dfe2222d1c77601ab5d6bc083ad50a342e6648bfee42b00d 0x10ae4 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x9efeeb73a534670fece5553a96b196467cd5362311da224376f31f98f2a2252b8748d3e4ded1a63c5cde3c5fbf22b84d8def3b413bed43ea9bd06388ca3582cb160ec7dbec12da0cb := A283Jac.step 2 0 0x20a75dd0d3fe5da55ebacf5b2ffce62b5bbdfdffb94523ad1f83ee2a8a61d75259a81303339b314391cdfbb7c40f0aa82fea919e867951876a9aefac55e5985829e65167d7f315bf4 0x12410fba6 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x9efeeb73a534670fece5553a96b196467cd5362311da224376f31f98f2a2252b8748d3e4f6709e1e1433467b55b0c49291c1f3bdb11cc9ccb7477bfe7a57412293d0535a27f57d1c09 := A283Jac.step 22 7 0x422fff9482bcaf7a68e8529b38bddaf694a20518fd70cd9761d47599ff19e2c74d42ddcbee98f3c53a2e37eda884f1261801e717c3b898ffc169b81a4f06c1bb0cf3835c648d712074 16 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x31afa99423a06034fa07aaa24f177ef60702a0eaf5942ab5152bf9dfcbd2ab9d9a46c2378c41c6957a0bbe1b87376cdfe69444fc95bc3439b751fbc0aa77d49ee5c19b99aaf88965a07 := A283Jac.step 5 0 0x138aab1056cc0cb78719b26335f80458361ef72e52144b9db90d9f1e32719365dcba27054f929d7f0b897fa8c8e5c142b0e1aa8a814bf3d0297abdb024316e8a1780a8ae84caa2ffdda 5 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x2f7d872f6542062c7ef8899d013239923868da04fd43008bb4795552b85ccfa7d210f5dbe6f55688571b1f233d97925ccb2adae99158eafc5f26d44a83adf1948c33ac916ffce6a650604497719b := A283Jac.step 2 0 0x5e0fc133ab53f48f072c35a4134e1bd04020ff6783b649cb05851397ed507d06757f1da37ffcecfe7f3fb1cf70edb4f58d63038a9ba54842f0befe82f73a957d0e340eadc0d692e1496d37f0529 0xf4afb19ed h25 (by decide +kernel)
  have h27 : Nat.Prime 0x104f0267a4ee38b4361c986c90ea141749696237647b8cf113ab161b8fc2dc9c69f9c13949170dc9415587f37d5ef9f5c0adfb465f392139839e0cfa76a06376e7a667f7049d7d23d98cf0a1786274b5e8d38e9 := A283Jac.step 7 0 0x463cece831b85ce70eab32c934b833da784692b928d76e0d9b8bad4c1b820996c3b3c9f75c2bdb5902e00e5ed0e97b052233ed4f3d6fc486165f0efc93876f625f53cd78eebb95085f048c129c886c8dd3ab7d 0x57e9ada5518 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x53566469f7d6ba2e316ad9f9b09b248c219f3a9e5609498863e4890038afad439ab88e4a51e68b4d75d5a35b4a36d42fc870c9e7ecc32360815c5b1f3f810214f23b5e0c4ccdb6aca50758a7086b59a13bd2e04f5f26dd29 := A283Jac.step 0 1 0x189d5cbdca302520f78542ceeae880a1a5faa82ddc8c29db66a6a015b08831c563cb8de1d9976edbfa894c4f45f2b6e3a0e4f7cf359933f0bf7205b2056fd294acc9e36c2716e80ea1adf2a58b7e7ce0f3d0f4cee6b00d47 0x51c2a7074f h27 (by decide +kernel)
  have h29 : Nat.Prime 0x66a023277e732cc5625ad4ecbabb0cc1906754ef7b72efcd35032db585ce561d8047c539055b270b235b556a261a64aeac78249d2dee56cd66a508d4540a5a41e117408046d6dece48839fca782e8566210cc9efcdae2285259 := A283Jac.step 2 0 0x99d93516c107822dd052693fff503b3f797558ef252cf85a321c5347071090b3e08fe0754d750624d75b710c4b3c566c8662b9b63ad5549ef8bc18108c17e134c044f9853ad2d81ac22c3092b94cbe3a677d25d6be2642b652 5044 h28 (by decide +kernel)
  have h30 : Nat.Prime 0xb3fc92c47bbe2663897884fbc1d84581cd524a2919cb0c9d9e9d0c013248cfd5c1852b4e9286c8d941bb7e9cdc5cfdc443e3bbb3cdc59e7933049ead2598f6a3737d6b03fb612640309fe4c56e046b9e5eddbe9ee54720007a583682d := A283Jac.step 4 1 0x21997a7a8acc1bf167b005ff2a211b3719e07ca800d45ecb9dcc8435adeee2c9860436b79c9d86ed1bac13a3544e5ec3dc71aaf1fdbf8ea11450ce038970e815ca3f4df1630e1333ed7e1b3c2c8bd6bc2bee946ff772344b9fe192f10 0x1c0fa48 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x23aadbee926b0fed0b4af6081e23dead4054c5968006603c9b366f0f3fb3e84e24f57f7fb9a51a61578ee3bcd4c07c1c78f2727044246498e47cedc8c2db5874316c727ce4d809ceacbedfc85a076af8b915c74be2b16df39350e64df961333c7b573d := A283Jac.step 5 1 0x820511585ed813decd1b0c708fb30b0b2f95c2a2a9dc952a8886bca438866045583ae43fb78bc671472c4e28ec241228140e7277976c5b6977031841cc7dd994f3d5cc586a3e520abe9d7250163e5e56feba2ad6a46de9a312adae0bfa026bac06641 0x32bb1395b01f2 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x4280d3e981a21a5c53781cf1083da8f5dc70a54148302790c9ccbe76681edff337ec68e4ef5e2392d935ab0efd02925f9c9b9c5a27f54e9fdb4cd19ab52c8183e4578cef4427ed70fd994fd143da62e77d1d64e99f7c0d148f2c491a472ecfcbbc71f85773137f := A283Jac.step 3 0 0x1258207e531b9bc4c71531bccd0c1af6d9231fdd9a0f9d10192f34a504b10f3ed1379677117b26a9b815745ab0b431459219e88ff7cbd2e05c57f40e2fd25014eae17a76f37910eded04f0cdac200b1d8e8176902360478902dbe78ccd80b6ad33a0da3b8f696e 0x1dd5251be h31 (by decide +kernel)
  have h33 : Nat.Prime 0x338bec70ba3262345e92e617bb6211e7640f4038c5f8d214cfc82e43152369579bd141cc2d801cacf513a300b7afd7adf38a159bdac538f245f72ea5e86cb02608c66371b4a335382ba1de6b85fc60668c97a0ce88720650746d76999aa89147ef54ed8aeeab184f357 := A283Jac.step 3 0 0xc9407fafbc252771e49e7c5b746cfa5cad053e919ddeed443e6060b853ade56b96e7f4852b42183afcdc9024ff75cb3ffbccd4ed2f303e10a8011f594c53d02f3249ff450fb7493a34a4d91af535900891d2e12643147910809b8b9e617601c25b3186e05de0a54bdc 0xc66ce h32 (by decide +kernel)
  have h34 : Nat.Prime 0x9d5410f9794d975d3a908361a94c3a5cfd0bbefbb1fcebed0ada2d9f043cce0bbce607e0748faa2e0e30e26d94e65702de7c99dfe567d613a920c3f5b6baa29aa6dad71a16138d9900cb803a43e6bbb382ed2a135e41665eef600695993fd10ac5a122a9e62c72167ed742a437 := A283Jac.step 1 2 0x2aecaf81a6d220876315780d392fde90273d4f6771808f24669923bae1a0f61c7d2ace58c4aef42977d417adc87476585c09659ea12a14079ee466e6c3f25cab8b2682bb4fa9bc3223f07c18f04ed3640a2289a450f6b0bdb3c25fb68f808ceda4090d0da52d54fda3c3e2dce5 0x30d5a56b h33 (by decide +kernel)
  exact A283Jac.step 1 0 0x2e6750bdafd5ffa7e5e80d76d09a2820beeb1a5d9e181af5e8746a86651baff9674e2c92ef382bb94316cde7b477652820c2e5996cbb25d56b44056158b1511c1ec511a9cbe1ec245990e8772435260b74150f292d5b1bff8cac589d396608eeded8f5d3cd894a0bf59f8df3467e0e7 0x1313e5e8 h34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness88 : Nat.Prime 0x31a080e8299bfb8db683c80096fad9cc53e37ce45cf5d27802571b5096c1a7df24e091dc779aa138375bda2969370a6a4d3a4df70bde322037fb76a6e3b3563c70e0f65a2cc317c3303386aab58e940848310e04e4c98482e067d3175b33dc59291584e21001 := by
  have h1 : Nat.Prime 0x165353 := A283450Pock.pock_of _ 782 2 21 [(1871, 1)] ⟨base1871, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x93a437cf6b9 := A283450Pock.pock_of _ 1256 2 44 [(0x165353, 1), (5521, 1)] ⟨h1, base5521, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x33c54f44015bcc3e28f := A283450Pock.pock_of _ 0x59c44ffe 2 74 [(0x93a437cf6b9, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x43a7f347f3a17744f268274293cbac59425 := A283Jac.step 0 1 0xb02eae1e647c9cafa25b3c9a6759130b2d 0x14e8d0ad3f0b6e137 h3 (by decide +kernel)
  have h5 : Nat.Prime 0xb7597228099a9f7cf5027cc4f189ca84d398a87 := A283Jac.step 0 2 0xaf5ca99bbc956cdbc0fa52ede003f997cab254 0x2b5c4 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x40907f3226403f2787fcca1838effa74c2d07ccbba16123 := A283Jac.step 0 2 0x1d2576a3d48e1781ff839afdb549702dbc0389ab4379402 0x5a25c50f h5 (by decide +kernel)
  have h7 : Nat.Prime 0x414c29d9d4f80450e87080aa19e5ad05f72785b5800cef99088be21 := A283Jac.step 0 1 0x1979dc367b2aba7366382f002589c96e5ffaf7169c2171e5414db8b 0x102e81a9c h6 (by decide +kernel)
  have h8 : Nat.Prime 0x30f91f635fba033cae54607f936c1b4187df60839c3ee43f2487e31b := A283Jac.step 0 3 0x522c2d5245b2883038a31faca0d60df1c66a5ec9539918273e43f78 12 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xe3909aea3380c9aaa7cff3a6cf77ffe7b364dc215da6608c11ce01a1623 := A283Jac.step 0 6 0x69113365a43c2d2aba5bcbf2d5415994cd0ab360865a99288514edb22f 0x4a59 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x478ea892a8ca4feae8e130f105ab7b0aef47908988210a42c570971d855e66b597ac35b40d := A283Jac.step 0 5 0xd3f910365dee98614e6aa5d01b65fb100954abe8de0dcec6f80dc33d036b500337845d2a1 0x507fa5d875ba7b0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x598aff68a88c9bf6577964ab223f92adb071ddce9fd6cc4880b7848a69710fc54f41c6919447e4fe695 := A283Jac.step 1 0 0x198372fa9ab12f2ea50aa3463a3fa30b9fb9b207442eb5af70c1b4d7612ce093410aabcf6006ccf191a 0x1405846501 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x6fedbf42d2afc2f3ed57bdd5eacf77591c8e5542469b06acad61101de88951c0da6af0373a4cca4982c9 := A283Jac.step 5 0 0x46c9b346d4bdaaa17f4f547531bb1aaaaef70e3a2a4f13da011ebc8ef095a6553c1b37f36065a10520e 20 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x4e4066f2151b9724dacea2b7a037f1da0511b07266849244a63366689f17518a2604261e31f857db16df3c9bff := A283Jac.step 0 2 0x177d1402f970c4d78c75f527174dd73a368159616fda9100685fc7a5d91587718cdf0350ef049f6c89608b1ac 0xb2f984 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x10a51e75cfe1e7a928a3f2a81fae4e6b905288808193048e64350bd45a18a3efe2ef96c725df151215a8b26a6e69f8f3 := A283Jac.step 1 0 0x7d2bd45dcde0854065eff7cb71554fa7f796352b727c3e418f3b4545e70a653c2b23f459ab352914f61253239ad3479 0x367440 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x26ef3b4ff3529ab15e5ffe09e29ae8cefa860deb1716b41853674d3e386668e04830ddbbcff104304bde59c5304ca452dfb := A283Jac.step 2 6 0xd3304260588ca02523b296ced852011fe79cbc7cbcce91bfc9e095d52566bf1afcc24da1b3f75b19d4ac52d5887f9e08af 9581 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x9bbced3fcd4a6ac5797ff8278a6ba33bea1837ac5c5ad0614ddb420e52fdfc605c59c61683f2351268e4ef704e4ce01d235 := A283Jac.step 8 0 0x12706eef16506b89e570887fecb99d1191c7b6d81eade8c74418fbf77c8c909fe2a40db2a94f8d9ec2ed4f36273ee139fc7 4 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x201f1cb8a8f9257d0bb494ca95610542f9f0d905ecd32b932209769f35c52b21a31230bc595b7a46f5663bf42862ca9cb003cea358c8b839 := A283Jac.step 5 1 0x1809095b4a3d53c76adda1bd2f4cc25648f702e7389a4bc8207f012d06c0f031b05cbc2c8d57954ddcd97913c6f9748f4f920f7a0a5ca29 0x34cd0a424d992 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x70ed60f9320be7cb9d26db183529167f76b2baf8d496653143a94507c28f778f8f2d55c99838e67a4b839ed76b0bfff63871cdfe6e28b859ff := A283Jac.step 1 3 0x36db86b62af5c450b127de737ca3d7f358b528937a85e7161007360fe964c7ec3dd3ee7dc496850a81ad1281fd98199ec14f11f40c4dd3b753 900 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x54b208bae588edd8b5dd245227ded0df99060c3a9f70cbe4f2bef3c5d2dac69da56556a1e402aa8673a83f8079ef0f490fa20ffa47021ad087d1 := A283Jac.step 0 1 0x289ebde1cea63fad95b2ba804803d8fb0a174a4473bebe57e1b296e8f585e56677612731c5fd94eb60c76156e1df661bb49cf4f5f02bbbde058a 192 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x5ede6b47589b206a7db5746f0628d47674a78632aa179862b2e7638dd5eb27af441ca38fdf883f4cdafbec39748bd53e1b1253f41bbeeb2ce723cc9 := A283Jac.step 3 1 0x27dda9b7b68b65727d5f97323c4a8e3aaab1dd85112c8a64bb75d6460b4a0bd3a64aa3d9cd09f41ab2f9b62737cf090354308fcce07202d6b2c692b 4588 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x3d37e295f00b4a30f7d2817c4ca784e9d852c236dd866dd36096145bdc94549fa19e2dd18823da7e39ba27ca9735d38798225d197a26e6147a9ede2b749 := A283Jac.step 3 1 2 0xa532 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x30aa7b70d1b147c043d6941a2b8667fdb64c5951b0b2dc9f6700b24528d739a1fe76096f485c73407a7b8bd09a0cf0a1bbba7f7d79740f445022dc36418fcbbf77 := A283Jac.step 1 0 0x671f66cd7280a3ee6ab34f5b29bf688eb88914c573a5f59a03ab80ed7076057853230fcbbb2fc7bdfe25aae7f7dfdc30d54f50d0cab86da9794b995db6a58821a 0xcb82554 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x59df26c77bb5bb47256fe225a853832f5652132133bbfac49ad4354098657d2ae6858c92cd784cb250fe77760f88f3aaf59f7de7ef5f2891ff098ed1bc78cf371477fc21d := A283Jac.step 0 1 0xb963425910838ccd0c651db41e485f8e06c5596d4eff1fc6e1e192eaf02dff9ec076c89539f9b5df6e6e3e3e09482ff17f72346d99244e297e92dc569def4629c9ff7576 0x1d8c1b65 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x132aed5686e5365658511d79630ab9f97357abe090ee4db7efd4ffa10a7d2a7186fd1d4e0ac64dab41e17134be6b59ed23b25f5cd77ee055521e7ef05493909fc98ec816ba8ded84f := A283Jac.step 3 0 0x6022893fceba2987817e194935f44522cd9c853c29c252500afb1d72c87dc4487aa8bd41f548cf53212c0360e698838b6bce9f863e8d7fa4fb60a0fc10fbd021f63a66ce50a84e35 0x369968cc h23 (by decide +kernel)
  have h25 : Nat.Prime 0x4eeabd2a3f63b5b77f9df759c5c629b108e2f5a694b523fb4d6ef479092f54bf69c61ea7503fb185d9e0c71e79e7cdd5ea3396fd86fe53705ded09b015218d936e26bad7d4fb2d01f525 := A283Jac.step 4 1 0x16a64865c74bd008d8f8cb17f36ac868997e09de26d61b4f401104bed8380442c1690a1fa8eeee43725be5973c898c1660cec91f59aa2e0ed67b64d19f69444307af391f263ee56f226d 0x41e0 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xd416dc618a5bf85d26f888c14384900bc7e1f42fafa6d0b3601a310548af33c26c447261a7caac8b036a70dd5f94cd8e8e4b2bb4f48d65518f20f174bb1fb25f6191025bb3c69df0c4d31 := A283Jac.step 0 2 0xfa1aefb6ca00eea6c7381f60b2332843c64c098eae6b6f6ac6a59671f3efd223e1e68461237ee91cd434d76dc1280fd0942a2962ac629d966fe875423d59b1a45605792ca585fbd83614 43 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xd416dc618a5bf85d26f888c14384900bc7e1f42fafa6d0b3601a310548af33c26c447261a7c9b9836cf160832e511ae320c613a7f740ce5eb9bc2c1fcbc6bea8195590380399100745ccad := A283Jac.step 6 2 0x6808145d5be5b4a88c0dc34fb09d13530e12bbf10375b6ff50b4f115730fdaa5f05e57c82804922cf4e5684c3ff9d148a9919beb996784eb11c981e8d58f245040e4f9dc5b4613f77b2880 16 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x59add699625fd9696b5d70db300b8a646b39839f35d69a1908afb3204af6ccf3c285851958d16a4d4347c904399c48153e38efd1892ddd21f37ee8655aabc5efd2bf01c4162ef9da701110cdd9 := A283Jac.step 0 3 0x751551188dacaea53b08e6ddef57978b568c225cb81690f9d7c9c4b608a700c5c1de594f64aecbd5f41bba53cbd154c54c30e2eba517cc26b6fcea00019aea63bd89a823c70bc5a4495ada7aa 0x6c3f h27 (by decide +kernel)
  have h29 : Nat.Prime 0x171ed1538b5cb60d2dae17188262f9ade3a4d3ef0be153ba743d4c2e5353a0d6d8266c5088e5fcd04131ffd750470c441009ea84fa6731b8c7fe16dfc08ec3442bc129a40921ee317aabd417a6e3 := A283Jac.step 2 0 0x4187cb4f5dcc5dda9b397333c02698f6653ced0f9932a490701dd8b22b4536323549477498d605b1fda3ff79fe281c3d617a3e263a3f9ad5a472b2759f0c565f0c379250069151c80254ae5c7fe 66 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x33ee382aa6053ce7999a05e00cdc4ecd924f3805ebaf1b0fcb15ae1c0d28d6428f7e4d48e37c92e37455db7ef3e029b9f7e47c2c9b42bb52998245b75e380732b5dd8da448aeb5a6017dd9fc2f3ce7 := A283Jac.step 3 1 0x5136694cdd8d7d45f2b5a1942b603580de077d645e3f2ade99e403176240b50b4ecf6dc6e68dd7834842dbeb4d412487ceabe2e4b1319f7788c5f30b2038855b084f59ddf9542b8015e81e6c761c2 575 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x11d77424071204b0c1f1beccbdeb20c2f8a85f8b68bd25182911eed57b356bbcd634b0a56ec828a751dd79b306bfcb5d0b70f81a944f02376d5fe708e03a209db679ab891836af3fa473ebc4d5b1720267 := A283Jac.step 0 2 0x669cd50ff865247885a6dd56056c2a508b8b7da279b377c1c396bfa66ead56e4a438ecb26abe456c04a74c35653507db62a8e0e2d8d419e6e11f3bf7d323abcf3fc017a694feb64438fe6e52466a5df1c 0x57f4 h30 (by decide +kernel)
  have h32 : Nat.Prime 0xac73f6a6fc1739363f9f17aa1cf5617a8c57f5030f31bb3bb77945f396182a8e10b6ea2c08fad072c601d8c2f6c47f2d9bc0c98eea9c1a9818f1770518ef576ba864eb394eb973144d7977e0637af9e37fe2d := A283Jac.step 6 1 0x319889b5b1c70bbf399d4ece796fe7e9dec13f3099154e566c846d4252d9f51cc8ef2fe70d238ee01c17ed4efea34e51ae6a6302a6d46e5b5e44e2dd1358cb4aff2fffc15a8dcda3f881e38928fc68b70a80a 0x9aa7 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x63a5564167e8549ae8e05b61cf511f3ae20dc28864528322cd0b3fe5abb2831e7fef9b58494129d3d9da23fe8a3ba465893f0db68fbf6a781284010d1750267ee339a406d4963f108e3cb7cee471477f0811e7453dd := A283Jac.step 4 6 0x2ff5a2d93e46367466f1111cbc263f4a34f7b4dfe265e529d9704c3c9b5a31b0f2772d78f03e6e21af5bac3feb2c585ce34e312d38a1b0029cd5edf90bc93a85e4eeaf1b89ca2aa065b06493d36672824b2a889cce0 0x93eba8 h32 (by decide +kernel)
  have h34 : Nat.Prime 0xbe203141d0d06dc50ad4196854e6194b7a10c1b58342e58fbed767adafae185b4958ce2136f0e6200feac6894d6e5a91727b1982c3926bbff621743c099bacce24800b2c0e0a9bc66b0629fcfc168b75053d2dc6ba85e267adddd95 := A283Jac.step 1 4 0x30eec298a460ccaba4f8bb8dfad93314b24cdc78bd956303426caf4ad743e2ca00e67489eac6e09f1105340c23be9438479041f5572bd75e222413d8504f8bb02adc89345c905442de7a5ded9499dac35ba44ae7a8bc229a284e9ac 0x1e873a86e2d80 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x2229c8d9d38573b967f21c90bf41588b8fef02ce9d96053fd44ab4a135914860672df509f7df4959c2dc2facabe9de5123426d31cbbff70344b0b9f668cf392a5ffc21132e0b661de41e83ae78527930e8191c75532fe3c6dc79e96d7 := A283Jac.step 41 0 0xbaf70235a0c7d4628ec945c489dba56a40078fb413e47fe51a313c25033d50b9cb2b72772fd38252996d311528ec0b743403fca36544a21c33d6398dccd20b83d515f1f2a09a1beefa5cbc4ada950329bd9fdd2d6ff85db10825fbf6 46 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x1f1101ebfb0393b6b3fff7dd0b54a13b7450bbeb0125a383c815f8cc7d053d477877bb54fc81af5f6179a3a495c8f916f57dce25bcf9f94f7317eb748f454ff2d20d0f1eac688982604131e275cefe5b07cd4767b7178397d12b597903d1de2eb0e4849 := A283Jac.step 1 0 0xb04ec94422b3ccef53dad9cd97b08b82aa1b810cb46ae21807e85ab34db981cd52a454703990266c0b7dca1a6956e1cd08e0f3aad5112af56f44d60cbb1c37f13ab2a28907c7e1682b5f4a6e6c9307d7f5b8eb4a86f0f80bab3d21d833747d9a7bd0f9 0xe8cb5faadba47a h35 (by decide +kernel)
  exact A283Jac.step 2 0 0xa85f14d309724eaf5e8bd77da8114a071dd14c0e22660d6fa907aeb98824ac96d2c3382d744f0b929bf5e461ab12455e24631219768b83e87151e17a56bceeb382153eebca74890b462fd90ff21b40e5915b800ef22bb0a3bb1df190d3741beed3b8b74d3b 0x198f24 h36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness89 : Nat.Prime 0xbefd6adf4df3acea4e18baa92f8b5343e4ee761cf722215671a4ecdc80961512b2bcd2084213e6733c54603ba4ce88462facdeaeb795f987f20ae84d501c9c55d47ba53dfe01b675c68277e1b404e0e68fd01949625bfefa2be7363e7503f163c242a004b60b5f575e578c7f44142bda02473c295296ac4d3c60c225da086bf := by
  have h1 : Nat.Prime 0x3164f5495 := A283450Pock.pock_of _ 108 2 34 [(0x51d3, 1), (5861, 1)] ⟨base20947, base5861, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x355e054532efdabed := A283450Pock.pock_of _ 0x11497353c 2 66 [(0x3164f5495, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x11f0f8279cabfa69fd11b8d := A283450Pock.pock_of _ 0x56103c 2 89 [(0x355e054532efdabed, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1c3497ea186a07142a59833510186bf := A283Jac.step 0 1 0xb7379a834c8fdf40d3e5fb05530ab4 0x19274f335 h3 (by decide +kernel)
  have h5 : Nat.Prime 0xc33404c20f2df5bfa27dba4595aec98c9135f989 := A283Jac.step 0 2 0x1b59827a4cc56a2e38f9d394de10167bdea4b093 0x6ebb726537 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x307133078eef0dd866e0e8dd475b223a70fa4a257b35b9 := A283Jac.step 3 1 2 0x3f879a h5 (by decide +kernel)
  have h7 : Nat.Prime 0x664ceb3db372daa72bf6f31e9c2a98dba6ada8d3cf4a917867341 := A283Jac.step 11 1 0xe85f89d892dc6a53287a2f04d25747f18fbb0074d26eaa788fa5 0x21c9f464 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x16118d9ab55131b4625353b20d5109e4044745678447bffa74f66c9739 := A283Jac.step 5 2 0x732d60214b2806ee2b7d96a865a054d8c7a1f2b5a0b9fc4766f5db280 0x3739a h7 (by decide +kernel)
  have h9 : Nat.Prime 0xa91fdb238be4521b74bab75b777f7916480c6862d5bfa7c9ae34fd781633fd := A283Jac.step 5 1 0x27c12639cf20954ef41f27303a859bcd9330092c303e5fafeb118b9fbc7119 0x7a9e1 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x548fed91c5f2290dba5d5badbbbfbc8fa80ae873ddd91564ce951d13affea6b := A283Jac.step 2 0 0x783b8760d5b596fc693726dbffdf3790af0e49c7693c43373c4248293d5d13 8 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x40bc06f31480c4695545632c5a1aac43b713abccd87c7e67b09681c4fdd145225931 := A283Jac.step 0 1 0x1421ed43ea4293557efb6c560bd2183d386c52718f61f5fb3821376464db3441b869 0xc3f97 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1b900ef57fbad3a0d94e8b39e25d5b58d4f1a28d2f1ca7c64067c978caec162d47a2e7 := A283Jac.step 1 1 0x5477e9c8054befc86778f3bfdda4828e03b711e528e87cc40412ca91edfbc9d4ea210 109 h11 (by decide +kernel)
  have h13 : Nat.Prime 0xb5718f00d1927e9a9bdef9f4819bd0bf2d965272f5e8df69916f3eb74e77191059ce7ec09cd29 := A283Jac.step 0 1 0x442d469616fb4fb42264f5fb109cd268152dc26500aa3cc2f4070dc04314930a98f58c74cd22e 0x6953b15c h12 (by decide +kernel)
  have h14 : Nat.Prime 0x290f9befdc146a418de8f78393228a9146d0d5bae42c968ebdc2c82ae0d8f75fa63019cdf252c051a26a1 := A283Jac.step 2 1 0xe8f35c84ac11cfab155e1110039c9fa14f7c0b62dcf45fc378964af7cf9724d4107767f970a26494e2b4 0x39eee6b7 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x134994ff6b2096e94ae8ae438ddcf996bd83986509ae1292f74d4e965b1f313cda5c01c5d30269e08c3f58441 := A283Jac.step 1 6 0x1276978c211861f5e50f17f787f093ea87d31fd1b277e635aa704a11bf24e0de275c73800971897edb3483a 0x7840 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2b658f3eb109538ce88b8817ff3131932a6816e355c7a9c48588aa84f024ad9b5f1808b34954ff464a51e7a999 := A283Jac.step 0 1 0x12826a4c7bbd18f859207be7d1a664a113940f8a4e1c230ec5c0490416925b482335b3a4b184f996f78119c5a5 36 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x38f54c02485c3da8f137229f7ef0911127a89e0a60960eff2470e0e3a6350963c1d52fd7ce2e11a06eee4a63249d := A283Jac.step 0 4 0xde509698311443c9f25b96565f61f39f0130886668df2b42ed6d2297b75b74b3e1689dc916879cc6f84192be118 336 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x5c8e9b83b595e43287f998432e46ebbbe07200d0dcf3d8514f5dc7b02a5f16cea80482bd968c70ba08210b7279ec5 := A283Jac.step 2 1 0x76ba929cd715e961358e42bd077e296ddf957e2c391608cd948975456aa90dab3e4d3ba69a757f29e68d4cf45c15 26 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x336e5a981f00f7c376cb90ee7c1e0b905b4269b13e988cb069357138ab940d8a08aa6ce7aea1526d5de06b3a4f8589dfde3f4b33e0cf := A283Jac.step 1 5 0xe411aa60f294a15836c854f014649becc4cc886de00b0349e095246178f345bb628184ba5a7889b554f541b495d3563183b308bbac6 0x8e404f5377481d4 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x29decd62663daf25572911c8a98bb5e18252258baad81d3490d5d17740af1ef426627b4bc0ae96e87aa5a080fe511302ed035b02eb486945793 := A283Jac.step 2 3 0x13da529fd2ab23c3ce270e3cb543d5faee7827dabcd4b43159344d17736699f9920d7dd77c4c54edd4b2f9371e587e4a35496d2b40de31167b7 0xd069395 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x3e26703fa38ce6a8719c333aa0d35bec6dfed1b4d87a8f0b345637ba2cb95b1f5341a335643943df0f8c4cee7ec076e3bb33cb2c523cef68daa91e2e9 := A283Jac.step 5 2 0x31ab0eb82643f4e97b8415ebb5345031459de95bc24652b3e00906b03a46c398544be530a68d44115f8c42a59c7e71fe968f15b0c2e04f1ea4b480e9 0x17bfe44 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x14649cd4e1aa3baf454740cf3cc55a2994179ccf570836efad2c4a4916accff0ed457fff83cf8776994eac085198d28595bab25df5357b11bd229bbf325 := A283Jac.step 6 0 0x20d2d2cbe7d63a288d0fd6bffd7a39e2839eb0c2328a09bf9b5a0f72c63062b8f58f6f9a65968e29c7e319ebe5e5467fcfc97da97c3bcc4d697a5cd4c1 84 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1c44a75526ff54d3a86c10da44212046fa83eb2178882706a37010c8e82a740b79dd87b73a56bbf48c437b2991f8e14d921a31bbf5102f08b49758d26ea7c95 := A283Jac.step 4 0 0x69cec0ef5ea8484ce7bfeb3b4d3f696440472b13eaf4698ac6fa5598cdfc3f60032ed6e1ce86733d68c9edc35b213e59933d6c2aad9791ebbd6b95a93b74a5 0x162dc h22 (by decide +kernel)
  have h24 : Nat.Prime 0x9da1edc1dc484b7b8deb2c31bf6d60c70cb062c852e9eaef0a9dc7f8f271cbbe85699c5a31ae58349ac296b2c60a002dd2d672e48949bc234aecbce27b65ea7af09 := A283Jac.step 37 3 0xbf9cdf8ec48970834144197ca47b246ff29e91da37f65f754cd1f5fa05090a3e00199f91d755a461887ba8fd0dfe98d12a4d545f598ca373d7d1f55c3c79566e15 0x5938a h23 (by decide +kernel)
  have h25 : Nat.Prime 0x86e5eabfa84f49c1a17eb6eb682bbe438380c3df22eda09e161fafb94fd9687e207bee5014598837721300d04bdfe30e166a4eebd9ebdd7de8bdfd1902c0d29d157d0ffb9 := A283Jac.step 1 5 0x26c3b4fe245875575915ab120fa5aae231d1fad7dc68c760232307e292c3aba52049a38db3eb2c70c2346ec847d505858de618051f349fbc5db21e1066326b8862bb41608 0xdb1420 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x7d3f61976b37416ac1aaacda36f87ae589dd306fed2b5ae03dea527a7eefe2c44855d3a03cf2c635a798dd231d82aef8e63e6d99ffc257b382542e3cc76f34762b534006f7118e1 := A283Jac.step 2 0 0x19cc993c895d762ae494936873a1db71030e9123db7b62278e56b4173f719c6c8225595e05ed44d863991e36b1e20b39fdc68050430731cb4d399bbc0c95653ad281113fec4d478 0xedaf98 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x127818a4140f65e57e0eeafd2d9b241f59145de4813924a691214da99037dfb071aaa7f4dba3cbaf30919a38a9e883278ceee5aaf4d28f0148ef452a8969fd9ef08ed84096e3b266ab := A283Jac.step 0 3 0x4ac98f282d5ec49c53cab20180ca3dcc66b13d86e94eb0b969daeac488e71c971e1b6bc5de762af9053fc62820ca2d5d331017a4391daee00e263abc6538519c8d5e653651d906d7b 604 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x21946c49de3fb933f0ef91205dd93624cc7e82a21ce7ec53186bd5cdaa4c74a79c75138b2143d0f678f0283396491d6f4714c4d0b0f85a248a84a09e3d446e70d2ed45ec55320c7f9ae7b6d19 := A283Jac.step 1 0 0x8c5140f841f885099447abe035de1ef40ba5c94ba0719ee732de70a46b23f11c9f374ad7c3ce33873247750c5695d8c38de493513327436ccd7fae39aa1d0eb24f1d300e2be35b2f35fe6a4c 0x1d172c2c h27 (by decide +kernel)
  have h29 : Nat.Prime 0x34519be7e70210b1e937818109b858d7bd8c6bd04c4168b84760a3117b813710d54878ff1948055630a32fe29b34f81d8e02fb980f406c640e34e58c4e1e3f8efaf5ec8e1e19e9cf5457992d7880b := A283Jac.step 0 3 0x11b96edcbc9cd6b0037ec43384f711b20bedd79a58025886151ebe43f3bcb46d03eee2ad4aba4f8b557f67d8f85d56c1879063b7182b1e881b5301816a89bcfa139838b88241c51f831ecd7b54cdf 0x18edc h28 (by decide +kernel)
  have h30 : Nat.Prime 0x5682b5b02ea9518cb56b92142f2f0a46184ef00ebc4dc7ab3e2645eb6d964920c3adaf36e77ea1b8f0c825a1dc853adae91935e6b3cd744135b716d72e17750f862f34a297b19e1201e9a6278cb14350f721fe6189 := A283Jac.step 5 1 0x2168d12dffa997d76a3726b677247cc089050e21283b542516674c057e494570a0949fda0a393d04e263ac18ad398096840cfc4a1bf0a78f36038c2fca1109e19fba202109783c8fc1bbd1370fefc323789f5b8d5a 0x1a74d9f2e170a0 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x4c6e83becbbda2173981ad839aaec68aed366fb978d014ddd40ce6ea8fa614943539894ad936c22809a4c8354068acfac82a52e0c628261c285b6ef7bb2fbb61054053f7bf274cf563c74157c61bc9b409e604dad719799 := A283Jac.step 17 1 0x9af2a914b8c612228931c57e333fc2798bc350b6521f9fd9047e01572358f257ff76476c82851c3ef01dd109ccc728f4a22ba02c4343fe329bdd4d2fc55d3a9749d38420c77e7e7c270be3f0e2edcd6e15ddb15ddd69df 0xe22cc h30 (by decide +kernel)
  have h32 : Nat.Prime 0xa0e745a68b20f121a77036169b6e1372028a92baad82cf2d7525d5c27159bf2c52b593948fcce2df21ed4bb02f5d005fa2a74f9b156ba2b940fde18c58414cb050452b00142b77068cac8befdb38ff47510e225a1a256baae7733d := A283Jac.step 2 9 0x16350f790f8cab3411f386ee0dd5b87e90be67dab0340f6cc4d1c969f1e23893a9bed9092f7a225059446160afe9dcf8b4bb2c79dc578c6174e0b6f1cf87926b242433aca1d7c2d393ca817c4324a3c4b7d442ff210695beb38931 0x21aeddea h31 (by decide +kernel)
  have h33 : Nat.Prime 0x2839d169a2c83c4869dc0d85a6db84dc80a2a4aeab60b3cb5d4975709c566fcb14ad64e523f338b7c87b52ec0bd866afadcc85b26c73ed501a4148676b9447b846ea6bcbfcbc515169d7fa9c026797c9c39d779e77af9e01c40028b := A283Jac.step 2 2 0x59be19ead2f4471cf109efbe962dab0818b64502cbcb12df455e9886db76e4709686cd40c6104431ba745958c1bc6173b65e867158fd931f24bbb13d5cc0b2b37010e1c3b8bb41db82d53683d7587a1f08a3ca69762f0c88639416 4 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x40ade10768349da2ddc64885f6ea94f348a334b122f67a083a246fb6723c04c8f71ca7e2c1f6da2198455a00628ce5c062b9d2f9e843c3ad3e60b069af01d76f7fc91ee8e5d477bd34886c531dc1e42961861059796225178716aa5a9e153 := A283Jac.step 1 0 0x14d50e88ed6be82dd8ce50c3a870b9f814f4e6330768b1d0ab0e63b2fbb381a94f0462b5de3558c36fe17a1c5cdbb054599f27d8c39fdb5b74d19c5a49abe95954aae31e0ee0c0b3c123d1b5e1e04be9396817eaf44f4268886870eda4026 0x19b9f72 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x198c3b99d2f2e60b5cba2b26ededc4e77a760f1abc1bb99473dcccba47d3762e8cb79f0d45c9f186a1622cd07a91dc439db40a1ba49f138545e18f42c795f46ce9a6f1f07ae552849c8016e8f50ea424a9daea58a8c9ad5f5844499157568f7d8e2567 := A283Jac.step 1 1 0xaddabf1c50905d7bc12d848d65708fc8e6870cefaa4c951acf071cf91a7ebe604657fed887320667c5fbf80bf8584716ded4e70335ee4fbd0868b4832a3b8135dd2be2490f1ba699b136826ef3b4a05862aa97562d1dbf5a7a8f7f9c9ef90ea1f740c 0x651e35359 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x51ab8be28ff22ea2c36a399efccf7ab565d69595b99d219e851ca5d8092665ec9b3baf3712ea5b2e18dd7eb42e01bf9565255d40ba2d449133ca6e3ef7915d20121dfd4641d32b97dc910381918f5be35c47a6a5b34aacf29dd474b305b3f5edeaf292ba71b46b := A283Jac.step 1 0 0xe336803e89e7a652d26431f0a1e28fce680f9f18cf63044bf59c58f6cb2da4a6cfa01d207fec4f3aabbf71020e27dfb1a6680f077ba09af124506e71a042e428ed9555d71ecc4550ff9529636dd4a0b8ac4210f43055e0157448f6bab0027097779f27d5d915d 0x3325ec7e8 h35 (by decide +kernel)
  have h37 : Nat.Prime 0xa44c1a68c79433d16f1eb1ead69563daebdeaeec34671aa1e5c8a1a19a683f0afc49117bcb0d756dbc0595e4788d84698a7a2a97a4cc2d977284262efba2016b99d452eec4b7c8e7553c9579466933d16a907faae20171ee07e35c7a772f9b2dc2bdaf521371b0dd := A283Jac.step 8 0 0x58dd8c19e4d82ad3ca9d5cea6b404fa7d68bc022a6bf61bf000b82489126a39ef2edc66606c07286c33ecca0fcd525ae56b2c2f9e1912185b7e19eea4775d07e030f7543e99fd2679426d833e279dbdc2e216b0bcdd076bf859b2c5c90a51be780321bd20a1eed4 515 h36 (by decide +kernel)
  have h38 : Nat.Prime 0xbbe20733523aba41bfd259f54ce355f0993ae6889cece7b4a3852ed58d52b617d0008ebe5073a4093cc3632904dbd52bb11b3434f0835b38a1d1ed6921af21043662d6c9ce2fffb0a164c269c96cce647cf85e1f8b8d3ddb5855b56c7d7cb4b14ec9b597432f7d84863 := A283Jac.step 2 0 0x1dfceb7334b3002e25a43cbe5e13efba2cd8be91ec3ddc901f20a98f421695eb92feb5670fcefabc119bee20f48e654b29116e1693f05a1a5baf6f2cebb868f6fb31c65f0f2491a113f8f71e0baef4459b82e69234098eefb3652f4bde771c51354e9ed49ea6da5f3b1 4684 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x1ccabab8b64c7f447bebbdaf758b6fe2af1f687f7b9730ac11bb908d496180b2f2c0d63fe300ac034f1ab2a9936b4a1a11629ed6e26ef2cbedce4c217a5831147af468a0433b38eeaf13febcbcab493e36ac0744bdeb005f4e2cd88436ee99a6614cf4fd0df3f4f35c11dce9f := A283Jac.step 3 3 0x29c089b0202ba4edba4e1dd2ea89958ba744f8e4ef2525b875b5dfa2311ba4b28b000a58b9619e1e013b18408dae52286cb633f2aabfc99c116813c187d4ca1e40ce65d5cb2d14a170a0a71de0aa93fd792ce5eb3279e758a8947680e190c3005d3fbe073d8ccd360e69fe22 0x273afe h38 (by decide +kernel)
  have h40 : Nat.Prime 0x3920ee90132d731adb9e8289001d8f00c03e0f0ff357bd4f1b6ddab5c1bf88b925d57e5173e8d208b51f28e907ac733509bd3270bb518ed721c968fe061b9f0c343600bff4b3226ca448bd0cc93507f3749e66ab1181e524e30b40e03d7838f0dffd1fec87eb2226847162366a1ccaffd := A283Jac.step 1 0 0x18264e9b14faa47046e1cb20d1aca3c42a3903478ff4f3fcb0d57b7e6a85b0bd7f066f765ebfd8fab4fdccb49d3a9ce529249396f7ffbe9fad2e7e8255a7bdcfb933774c4d95ea8c52cb49a19a608390bbfdfd848297201eea750690848238cbffd77dce76cab15b94ae2fff29c72f3d1 0x1fbf3ea21 h39 (by decide +kernel)
  have h41 : Nat.Prime 0x5b48f6122914bc8fa7731cd687363b33942e69b35db66f977a751ddc33315ba8d04b4e5288f4c23437e1652fb2e9f72a7caad7ac0fe046fd138afc46c78e432babaf31bd91c6a8bf08717f1001c1187e5d18258c9f09a7dadf47a77228cce3ebe34eb3a5cd49b40c6b94f643268d8ea5340acd := A283Jac.step 2 0 0x6c3a94190817c21555edc213cce579e29e1f400a0f3037817ee22dd7820eed9649ea5eab9bbd49238087f9f541898e668fa0f834263ad430cf1852379c65bfaece1a7786678f927bdaa3dcebaeb5bc317d11067793f0aa5d4f4f14892443b30df994603fd97f2d16cacec8fd1430d87bd5013 0x1990f0 h40 (by decide +kernel)
  have h42 : Nat.Prime 0x14209c518d12d47b6499bf91c51c1319a56223ca4e5fa3a6d43e26af77419807bebd3aaaeeb68779e77a30817e60da415c30e341ae182166f8f9148cac7ecc52f1efd1b0b2a3eb248f82f5889933f85cdaba274ec34c68384e1f4b5eee71e0bf6bec4f2ebad515aeea61a4848d76af8ce2486de425 := A283Jac.step 2 1 0x51d15eea934fc13162738acb24abdd91d81488ea7c7bc80e842f3eb11f899c72160fd95c27478ddcfa346e63c705512747d40da0528c535004ca1094d7d178cc216bc3b02cde24e99d581c03f93154a0abf4393adb8362fcbd19889f7081649bedd92bbce5677e421653e3a170add652a426197cf 0x3872 h41 (by decide +kernel)
  have h43 : Nat.Prime 0x6932556dc3e19353dc6f36584afa4752201eccb6b141088d58179e60a35e6918b34c77be2c2002d53a9510db19cae3c37905f027b2a300bbd490b1c232359d098fa4f7f28558fb1d150e06e9f8f5a4c05221d1b024702cbd234c87db16350125845e1073eb95cd9607ef189631ad28f210f819c3b7be5a638b := A283Jac.step 1 0 0x118ed915d9a5983e6be93008117d756ae18a1756ad1bcacb2da84001c24fd93c433c479f40f294af30f0978aba6b649caafcd2c17c632179383ad90d871b92d9162ca1dc9e13780aa71768e30f05752428249bdd465c0763a5e843d49ea14fefa5110a715847b768aae2834f42a6ba25c173d91ee961e8bbf2 0x539fea136 h42 (by decide +kernel)
  have h44 : Nat.Prime 0xb11bbdd3ccc8c70a301f3c7ea63b5e134413daa7946c7d65f74fc3a4b30bf2f095ddbd992c49e4c4fda0f760e06c957618c0ff52d5c06e3c3adf9b45f3fe506a4b9656645d18d91d881c35d4b3d211585eb882019e1c1d5bdcb2667de0303163efc7f76b7d1fec4eb09d2ba536da38b3e1b96cc2c95183b55267 := A283Jac.step 1 0 0x3f9db0453286df72e46c75c77d1b7f4d8a5bcae113217ccac73f468f835c72f54d36339996bbfc9a4b0f19eb957ecbe59c78cf27c26d061d99e511c0c221a4a066d27adb708851a088b2f88e32fdd3e4038dc1d7f5015dce37959088c2c4fcb80b699e268decb1f0365c625550668a2bd4a882a88d84f082d85e 431 h43 (by decide +kernel)
  exact A283Jac.step 3 2 0x379545e4e282cc799befdb6ff532d5f082f237bb7e73121c32cfba42b7aae8406df661763ab74b7cecf43604ad2bbc9287c54fb7b67f4c964835183eeb29b62382cb08dd3a365a393d5139156b7bfa197a971436c98c56ac9dfe830edea413da44ebe593d9a7b3f4e1223118e73d0bfe9229912df109a91cf2b0b51f5ee6c75 0x11410a295a8a h44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness90 : Nat.Prime 0x3fc25c689bee4b1557ca7e5edf63dadd65a78cee0c9199406d4ea1dfbaa527722b98cdf1b4035e207d54a7440fff850eec647ad163b271ead4bcf49c0c95c2023e125825e11290431b250610797642546b0dcac48d14b812ec61f61 := by
  have h1 : Nat.Prime 0xe563d := A283450Pock.pock_of _ 20 2 20 [(431, 1), (109, 1)] ⟨base431, base109, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xb16b32f := A283450Pock.pock_of _ 198 2 28 [(0xe563d, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xbaa562f3961611 := A283450Pock.pock_of _ 0xdf70 2 56 [(0xb16b32f, 1), (4937, 1)] ⟨h2, base4937, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xb98ef7f34258671331eab := A283450Pock.pock_of _ 0xfe8220a 2 84 [(0xbaa562f3961611, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xad1fdeccc0df72c0429580a745dd5 := A283450Pock.pock_of _ 0xeed8897c 2 116 [(0xb98ef7f34258671331eab, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x10b2c590397fe55c4c1cbec3d73ddde4e5 := A283Jac.step 3 1 2 0x18b12 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x3a5c355531c7b1a1d7291be5d4567780e8ceee4151 := A283Jac.step 6 1 0x1629b4deea4bc1cb217bc877f2ad4c8b27407b890f 0x37eb67f62 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x1ce0ceea35bd9a44372a8512151d3bb0610e25057cc8dcf := A283Jac.step 1 1 0x51ed9fa43ad82bea75daeb36674f3d6168de311b28a5a8 0x7eacf h7 (by decide +kernel)
  have h9 : Nat.Prime 0xa47535 := A283450Pock.pock_of _ 348 2 24 [(0x78fb, 1)] ⟨base30971, trivial⟩ (by decide +kernel)
  have h10 : Nat.Prime 0x24053e1d0d51 := A283450Pock.pock_of _ 0x381210 2 46 [(0xa47535, 1)] ⟨h9, trivial⟩ (by decide +kernel)
  have h11 : Nat.Prime 0x13cc535 := A283450Pock.pock_of _ 220 2 25 [(479, 1), (197, 1)] ⟨base479, base197, trivial⟩ (by decide +kernel)
  have h12 : Nat.Prime 0x119f229e4a45 := A283450Pock.pock_of _ 0xe3db4 2 45 [(0x13cc535, 1)] ⟨h11, trivial⟩ (by decide +kernel)
  have h13 : Nat.Prime 0x1c2b269 := A283450Pock.pock_of _ 1032 2 25 [(0x6fcd, 1)] ⟨base28621, trivial⟩ (by decide +kernel)
  have h14 : Nat.Prime 0x190858c4f9 := A283450Pock.pock_of _ 3640 2 37 [(0x1c2b269, 1)] ⟨h13, trivial⟩ (by decide +kernel)
  have h15 : Nat.Prime 0xfd7482ca593 := A283450Pock.pock_of _ 162 2 44 [(0x190858c4f9, 1)] ⟨h14, trivial⟩ (by decide +kernel)
  have h16 : Nat.Prime 0x2b625b439f5 := A283450Pock.pock_of _ 0x3d74 2 42 [(0xd565, 1), (3469, 1)] ⟨base54629, base3469, trivial⟩ (by decide +kernel)
  have h17 : Nat.Prime 0x11e4208f1 := A283450Pock.pock_of _ 2640 2 33 [(6917, 1), (263, 1)] ⟨base6917, base263, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x4bf083356c5e8d52904d3a62c3279c0033de20c27f9733dc4d5e0339200bbb854e854fff6310b582a7fe0 2 730 [(0x1ce0ceea35bd9a44372a8512151d3bb0610e25057cc8dcf, 1), (0x24053e1d0d51, 1), (0x119f229e4a45, 1), (0xfd7482ca593, 1), (0x2b625b439f5, 1), (0x11e4208f1, 1)] ⟨h8, h10, h12, h15, h16, h17, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness91 : Nat.Prime 0x15895a4caedf789c13214eb7cb25f5853f0c34bd7c9ab30aef3b9a3a374aa2fc6f88274803ec160e01064df5d6984c863b206ba054a2b9c8eec3825285ce8c645c60f762716fd2e73ee55fd5b9eae02afe89 := by
  have h1 : Nat.Prime 0x50d94a7b := A283450Pock.pock_of _ 1802 2 31 [(5927, 1), (127, 1)] ⟨base5927, base127, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x23bfc88729a4c1 := A283450Pock.pock_of _ 0x713240 2 54 [(0x50d94a7b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x222df := A283450Pock.pock_of _ 6 2 18 [(0x5b25, 1)] ⟨base23333, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x67dde67be85a6cf53a4617cc4b95 := A283450Pock.pock_of _ 0x15c2e83f9ec 2 111 [(0x23bfc88729a4c1, 1), (0x222df, 1)] ⟨h2, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x380a99fb9abdca0737ad5193df075f5 := A283Jac.step 8 1 3 2210 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xce1cde5043d0f85e36ff2f53b276b7ae51cc36d := A283Jac.step 2 5 0x6a726d2fa03136876e34ab239050a1f564b693 0x3ad889542 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x590ac8aa7ccc0ecbf392518f98a77a6bc33f7ea6303 := A283Jac.step 1 1 0x2679a0678d6ad32337854d214dcbda97cc56954031f 0x6e98 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x190b086ff31964295c8126ce1d37cf52e6b7e532fb293 := A283Jac.step 1 4 0xc7a3a469ccc845c8dbbde4af543db3d4f003042b2078 72 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x39f66d333be410b74b3e5c54696b1073e30e354133cb676bf := A283Jac.step 0 2 0x1af79d51624071db5c366a76a7fd43025b6ffc527902337b 0x25084 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x5f5c4897e60d6396074c281dcb463b982867f3646aa93b30677d8281 := A283Jac.step 0 1 0xbcf28ad72be03128b12ee5c41917ba8e787b4d7ac6d3f141ee06b0e 0x1a52c499 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x11e14d9c7b2282ac215e4785961d3342b16fc44c3e5684fc8173a7e0b9 := A283Jac.step 1 2 0x1ff4d65fc48a2852c1b962385e3c3f45457eafef39bb1d8c15f7e2f87 48 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1cf682a5cf7d80c72ef525bea58f40b427c258a703cbf18c07740d81c6fc9b := A283Jac.step 1 2 0x2d9f42c2c2f54bde2bd5b66c2cd330ce6bfda46a6a421cd52489250720640 0x19eae h11 (by decide +kernel)
  have h13 : Nat.Prime 0x228fba24179cd7e56d2d8b7ec203a1f9816f05bf4761426acc54de44c56f72019ca28e3 := A283Jac.step 2 0 0xcc304c4180b04dc691b1feba913380b3c410d0dc2e049b80f90ff0fb849b230d9983c7 0x1317c0992b h12 (by decide +kernel)
  have h14 : Nat.Prime 0xc8e369f1c93fa6e58a98bad0c7b51d7a40538e1e1baf85cf3d42b983e97ebdf5ef293299 := A283Jac.step 0 1 0xb60a8f5dde7fd8dd05cd67681cc7372508890952d55d2f18c15e5c44a5e32bcc01099e8 93 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x2acf335ced49dd05498a48dd0c92c5a9d59cd25843c690e6bce83df2953b9fca804f1bf8486a17bef18fd21 := A283Jac.step 0 1 0xc814e8ef6267a5f5624ec575856cb285f8ff3adfa53797abf55398735319bcb581c5f4337b20b47fc1e89b 0x368dbed85e7fc00 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x37079f460b6410921612e8a0bcfa360d9b77bbe0483c7177ae592ff71e154ec1ce2bc6537fcbf68fdbf90a2025cf1f51e603 := A283Jac.step 2 0 0x6e99078d6366bff52e178b2f9b097ad283fdab3e6c272d28918ea07196e6ff855bf793e4deb1b7734f22ac5a43ad12fb1c5 0x14913f47f7c5a6 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x2ff9190d63f61fa21a5643e4003e701724c4053ca979113ac171560e8709862f8a3d7f0302fa90a0b4c20007c063c1a1f7bd65cd := A283Jac.step 2 0 0x1c5e15f611a6367449ba6b456aec3213b1e8b20c5add22499adf71d409c8869d1e9f5ee39e61a4d901a80fad9abfd48459640df 0xdf2c h16 (by decide +kernel)
  have h18 : Nat.Prime 0x2a8508c158597fce1e666e3193bd59160a3b617a34dc4a251c84ba5dc3d33266709cbe1c9476d87cddbce32bd3d2a8b2aa02a678d61ef25 := A283Jac.step 4 1 0x681f9d9864d4551d7f90a96543bd0435655985cb6811bab91e8e9d79d966113d65beb03630379f1907d328e1dff09b186048c49436d983 0xe2e6248 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x9353eb237c8e00e0fa2fda678e4853a3c8d53adb49d53b74c969e946a8c15c7de3e7024353ad26a5bf06dfd5f7177ee4bb5af896d2e89c584263d := A283Jac.step 2 0 0x1be722da1ac67fd4352e6c40678f01d488dc9ee4a6510ded34b23e329d529cea2434738eb61a667e192e707dade3fae9fc292f23a3c53b992206e 0x37705e0 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1245a869a6b29c9be7076f5657e5785f9028720cb268321fbbfae2ae836e301ef89df68b9fb0c09fc087b438c662dbc39c6c564c1635d8e662ad4845 := A283Jac.step 6 3 0x8074f8b52e4f334066c966016212ff2344bc48413db144ab0991fbe0124f32d7c5c5f96c3c9573ce9aa5b3cc3d1a94dea68e8ddbb015989260659ca 508 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x2bd311ed65d0639dec1bd50916d05eb533c1018a73e5e8381cdbbbae8f3a3aea71f75370c9f025682bb5fd9b405915962becc1400929aaf79a5bc60911 := A283Jac.step 1 6 0x84f25583694a12a379bac00dfd70e05e4662be34107fc34c5eef216c8a7a4e8f401c9d95150471a3ef8938e1d8b9444d33ed9bc5e9c7a8b6d2e1f6704 614 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x1a3bc13a5e90226700b5e88a81e8d9db5a58ffe4ed5e07793b7542543be0f8d19856d08372e4d2556c3c2ddcd896a5935a99be609fb73212f019cbc762fa35dc1 := A283Jac.step 3 1 2 0x993df6a h21 (by decide +kernel)
  have h23 : Nat.Prime 0x60bc58873cb37edbd29ec97ebf0aa358dd282f9c2b4abb8f0b4064969ccd9584ed7b8e1e227e029ee4f42bcf8709e850eaef0755dfda44307c9f28cf49ec625873 := A283Jac.step 1 0 0x12204449eb548d9a7f982e6d20c4a860ced19a16b8d90c3c615cdb407d1ef83f702db0c7c5fdb63a40cc0b34f551e793daa8f9d91a6fb098e53475427f0ba9ddb6 59 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x10480531a36ab91d7b0dfcfb60c2f82bf5696aeadb9e8e0b28599a8a04243f2eb9597034d2015c2b316e4fa1db9706a8795309a1760866644f9a2cc8e271b44d0e07a3c3 := A283Jac.step 1 0 0x595c5e5af5ef6c5b83a5ddf75956e0aedc5628a0669eb70ae3b90307d2d2731489d59910abf0fa9f55f5965f45728bd4080b4423ae3d894ec99128555cb2faaa8e49a89 0x2b1630 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x760a25a7e0c5be15bc256a1e7d85873eb33c4726b83d85d0e489a0689e06ca12bfc84fbe710c4fdcdf7dbe5acda810741b5b0f36e8e1d708b9b8924e6cd744d0933a0e7cd := A283Jac.step 4 1 0x2c420b57b29e2baabd6561f54cfde6039ae2ab6ea2ae8848d948bf8e765859bb72f76689876b7688032862dd2991383dfe48f0dad16ee31d5c668fbfbd98410fd6c20ca04 116 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x13c32c525654c6f3e7c2cd9fea19e3586c20a02320228f5304ceb044e6e900392ce149f60ebc335f41b08b4a341aa7cab20d3606a3faae6c74e77e5f0afb5560c995d7f58d1eef64e1 := A283Jac.step 5 1 0x4717e1cca5819acb3d5a13f91b00b215ca054b03f674c3bf1a39884a66900fdc5513b3f9e7a69aebed6d4c0822b07ecde7f90dbcf948a4e7404bd3b22f22914ed3d2fafe81cb7ea3c 0x2adc25c9a h25 (by decide +kernel)
  have h27 : Nat.Prime 0xd190909e1494df332abc4137ce0d837305717d39885eaf7dd2c0a5338d9ce80831446ded384bf26478daab847e335573629d414a2d8f2297dae697b4d6794eb5d96b0cf20f4019e2bf27b3c5e99b93a7 := A283Jac.step 0 1 0x55c012c83dcd13b2a78fb4b6d2c4f1b5f69febf80b2d3f3349c543d3d508eb8b4740845ca634e124e42f1eed6fe0c9449b8a96bba99efa279a19a277218ecb63bcc845a45b6a826ee881a51df9083d74 0xa9aade7285061c4 h26 (by decide +kernel)
  exact A283Jac.step 1 0 0x8e771c523481f7159742eb5c81795a1a8f831a440da2cded35748db45f9ae0db627f6aefe894e042e82318bc63ffad230c895112aff4bf728832a1ff67868c6cbf46e08ca40a5a7f8a554363db5c27089c8 6735 h27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness92 : Nat.Prime 0xbb9deba531bdef0fa3c71b90d3b6a1e3d5ac1f918f0076a382512a817172a5d2d61e82b113672a187579a77b5241f9959bdf8608cefc465d0c4e7e64e928cc2282e6163cfdc9bec153fd3f8ee2fbf4712acf8a86f4a09e5457a567dde4ab2a54bb664d306eaf609a7f4f00248646a97baa40605fdf16a464d7812aa9ef3e4b766cf91c41 := by
  have h1 : Nat.Prime 0x164063492b := A283450Pock.pock_of _ 0x1069e 2 37 [(4027, 1), (353, 1)] ⟨base4027, base353, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x19086fb2507 := A283450Pock.pock_of _ 18 2 41 [(0x164063492b, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xd28b14709cc7ff := A283450Pock.pock_of _ 0x8692 2 56 [(0x19086fb2507, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1a51628e1398fff := A283450Pock.pock_of _ 2 2 57 [(0xd28b14709cc7ff, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x64bf8d47e305b3c2d := A283450Pock.pock_of _ 980 2 67 [(0x1a51628e1398fff, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x71577ef0df666a3b2b := A283450Pock.pock_of _ 18 2 71 [(0x64bf8d47e305b3c2d, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x12807c77225e38469a070c1289e2b23 := A283Jac.step 0 1 0x6cdb8e0a76db454129124275b583a8 0x29ca16cd407cf h6 (by decide +kernel)
  have h8 : Nat.Prime 0x47d9e5584fd455f1aa78f68f9716c18cded89 := A283Jac.step 0 1 0xfb58fcd7654fb1bdbe498c243ab7ef097cef 0x3e2299f h7 (by decide +kernel)
  have h9 : Nat.Prime 0xb4f565b72ead1c9cbc8cad910dfe6c789cc8358da686901 := A283Jac.step 2 4 0x14258460443d949b517fb9cd3291bc234895a99c35adcd7 0x284bdbc7b94 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x1cb7714431c838aa5f6bd30b1fa5e12ac960ee04ee8c2869a5 := A283Jac.step 3 1 2 650 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x8f53c9642a4aafe8c2f138cf0b293474fe11bf2b4b5ea09a0c796d5 := A283Jac.step 4 2 0x1ea44445737fb451242b86235ce2b7400e19ac48b8cec819722004d 0x4fdb8c h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1a561b9c6a0cecce64debe77d1875e6b0792fe0c5a93a21af1fda84ad581e7f93 := A283Jac.step 1 0 0x8a0767924ef74e7c215c91ad1612756e74692e3d313365860f91b2815cc6d710 0x2f0a39ce4d h11 (by decide +kernel)
  have h13 : Nat.Prime 0x3db2d1d743021f94d597433e3b419d55c540fb0349306b8bc78d32c45bd90241c69d9 := A283Jac.step 9 1 0x70b3ed060851b06fb36908ac29d34949a9c264f18b3ae8ace3acedcd42e3c064124f 0x257bc h12 (by decide +kernel)
  have h14 : Nat.Prime 0x8bb08e2c180c1cb49e9d9a1433750c51a2bac31419d6ac7fd39e94d37b52b10e8eca49f41 := A283Jac.step 3 1 2 0x2439a h13 (by decide +kernel)
  have h15 : Nat.Prime 0x15d39636e3c1e47c38c8a013280a49ecc16d2caeef05e1708225d4da0edceef16ce9e4df5ed := A283Jac.step 4 5 0x18f339940037c93ed682d927f4441286eb9cc6ce602d34415b40d5a0e7401e26aa68f682b8 40 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x110d4d5ae1ef7a810c5cbd0ef74809c0f71d4afed9ebdc924cc49add37e1919b384e3edc507ed := A283Jac.step 3 1 2 200 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1ed70ee75ea01e8f655bb9ee113b49a3feedfaa0caa9741772a8fddbf75515b4c40af81b7d0f5b3 := A283Jac.step 0 1 0xf43c07b58b0fcd53770c23211f744644194dc5ae7f38677954be0896062b4f0ee99106113b66a 463 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x422332f62ded6189845db5bb8af424ecb1b45a7ae5092073e47fbe0b5c2d92cbb1e63dd89e4d493cd := A283Jac.step 0 1 0x507a734e63ac81e094d169a63e28790f3e1f229ee8fb011c3213ad717958d3c3e6e4988fae23dd7 549 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x22e89222fe07be2e5474722ee7fc93094a5fa08dc39cceaf744fb9b8bbe85df3c6df40470c1b9862e7913 := A283Jac.step 2 0 0x4dfb85103de5c2b7a83807c581a58618ebf456d45b29ecf7756050538bdf9d0502d513aee1d79899ae70 0x871f h18 (by decide +kernel)
  have h20 : Nat.Prime 0x1f239e4a4c2c3548aefc10ae4bf51198a188093527633dc9102b31f00d062ff11deb021d2e54b92775946a7c2f51 := A283Jac.step 2 1 0x93c4e3d886147d17397903ddaa41b4a59987aedff10c6d4049b6d08958d96eea80da9aaeafb00d1902b7e8f992c 0xe45b8ec h19 (by decide +kernel)
  have h21 : Nat.Prime 0x1b8c67daa4f1a047c46699d5e2ccd84832efb47d594f893a6a6abe18614a6d7c8f07bf844af96ebece48eb8d04bab991 := A283Jac.step 3 0 0x17243b6fead990b1516b34a16bc16082cdc053322eeaaf6eefadcb889c3011baedce86acf66dee0340263d86f25df1e 0xe27b h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4219a4305e44c2d432ff2e9d737001f33c37a6d1c38b170465d2e1be92b9229c617d8ba08998688ae6bbd4cfdd7f1e7b25f := A283Jac.step 7 1 0x2fbebea6b6622c5da126701c7f0e0e452a7f2eac9a839fb8f668457be75efdec27dd4572b1142add6e9aee38893fd3113b 9828 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x3268147763bce0e34cc4fd0d982d421b51efb380a22dcab6e6eca2ac68846d246dd0e01c1003c09a89ee2f355a6585e1ea7870379e7 := A283Jac.step 1 1 0x1c800b39d761a47f6ad8961ad255a27268a4c5f56c4f82c2594448285a5a3e6009eebc4e2ad4b46ac96be08285fe76422d448165ba 0xc3385845 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1644ee087584fc85e0315d138103e0eca169ee81dd99831dd2ff170a004f677db93982a5fc64840685db8774611919908dc3d9ddaa1a7f698d := A283Jac.step 1 2 0x565db9f8a1fa29e409382eb6fcc7439a2b99cd08f18e4888a3bfda667c53d37f7625bcab22e1544f094ebb8396dac84d2e5cb20c5d6dba17 0x7119558 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x2205b718f46af83c180fea8ef82f08f6046a72de6fa9b40ce486b016cb8de724b7dcab5d79b7c3f6db181486b4593940885730fe1d972eb1cf8a6d := A283Jac.step 3 1 0x442bde1b9fbc859c8d4e2c0b1b8d06c453077a2294e3d7440e03127051adab35497ebaf40f8fdede7671c33124bba9ed79d8e4dcd714c6eac6474 0x1871c h24 (by decide +kernel)
  have h26 : Nat.Prime 0x4c8cdbf825f0ae873623cfc1ae69d42989ef82747b3dd51d022f0c3349fe93ceccd09deafc90caa5012f3d959f7784eeab8cecf9b2e8c78bfa36d691 := A283Jac.step 1 0 0x1128984e8ebbe336d5700e36659ce5b21be8dbfa4d0314c43a5d94ed1d68407fa896a40cd7063bd8502910c061e2e6fd64e21460cc8011aa6d6a1fcb 576 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x576c02a9d88914fed4f87c70fe88506ac26732f36311ae8ef9b8916a604dbe9ea509de67c7392b8e31537c57905a766032b641be116dce7fdfe68c4b222b743a5 := A283Jac.step 4 1 0x2003c80bd9bfc9f61589de9253dbb2afa406621d4c6d822f41d9c7650d656f9b33cf3ff356daef2fd1cf2ca9f72b73264d7d225ab0403f257e521aa4ce0488de 0x1245b70aa8 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x4ffe956fea636f762e605fde64e83b95b062ee5f3566edfa5401230f969f23acaa6268168a6c749ae3887dc35b634e4ac2292ccc3cfc4c1dd08216de7e98b0c2b24d := A283Jac.step 1 5 0x1433aff44dfa166893469652efbca1c814557affae18e724778c9d1a6694c316244be56e058a5f1ff0e90bfb35ec6f04e4ebacf5cf52c7f1d81d0718094fae89b996 3748 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x38d053800a6da7a2c53d635c87e67a07fea44e541b6252a0b5a307f7b769758f26a97751d10b0c48fa2bb7ef0d0b5b53bdc35c2b13719c3569933dc0d5d3e1de8a26eebfd := A283Jac.step 0 1 0x45fd58cb60c8cd72b52f73f8d43eed71a51224b12590592dd28c816caa29805fa62c542ba17504dcc352baa7ae327f6fb3fb88146eb772ca1a4aa2eaf5e8b15710400ad3 0xb5d11 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x4a916d980dafec05a2e09269725e802a7e37a6ce63f10c72ee65fa7520ba6a4be2be79e56c0513525565f21373e7b1c16cabe52f864303f63f858f77437671668ab8a7caa9 := A283Jac.step 0 1 0x1bcf7be8ce1063d47f1ea3679f1543c8ee445375661cdfc4889526d9c1e8620723abc84b468eb6e65129819203c63df0fb3c34437d7653cec3f1c4f1f11d64fa185f7abdda 21 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x13cea11c63a2bab17f43a6e402611a0b4986c84ed28c074e875316871cb1843c283a984afd4bdc4b3fc9a3eaed10d126f40901d93a400687363f7597e2c125e9cb7933081fb1 := A283Jac.step 5 2 0x6d6c470423f129024af0c8797128da9015967eaa1b776baab7f210d0bf4b6b729cfb855ad0e9ff02f2211e27ecfe28cf9ce9e9e9d3a36cc949296e94d04f9a38e3b5614bd69 68 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x48f5f6e6a8848d85afbad569ad42a995193e166b16e0752f340a5f80c001e58a2ea87c7882fb90dcafd217b377870a9d7d40a081bc11f3c0e4bd5652e3a74ca54e56ed7cb20e51b47 := A283Jac.step 1 0 0x1e2bc6b9efb56417340a118d4645504050265aeab617e5e962de2eb8d4e23c5f11ac2259392910e415ed9b1eecc8f6b36b9cb16d89c6622369af1612a8f5f1980de02d9c8a54628f1 0x3aefdc h31 (by decide +kernel)
  have h33 : Nat.Prime 0xb2b81eee38c1d0f97bd8534a7f9bce8d6c7909c20965888bc42578b7cc53a5575f124e04e29eb8044d91e9872cc6105053002d2aac4c76024657cb16bff5fb46504ac201c6a827acdcd75 := A283Jac.step 1 1 0x3df02f766cfd6fae722464e45fb4cd6c98c67538ac81476aa95daa8257cef09e4676a58974928e2ba59561d4cbcd7b91696236c3f9e6632611affe5687a5ec4133ccf7cf769b64e3a3f5a 0x27314 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x91fa1a726bd93c79002ca8bcc9ab5f50db8ab751d3d5e3ff6a33e36cf5a261041c2c334045d0e8fdb03452103c5a020fdad3f69cc654768ec1d9de55aa0945c20bc4de8ac2ad95701fb3756848a3 := A283Jac.step 1 0 0x3e74c4e15435f0e14bc65f744976c1c307898b7ea8f0a2625f156683ae450a38b9e2a2e90f42317defb051ee27cd749e9ff8065cc1632c5a87e590288b75784314859e1cde1c77bb001094af9016 0xd1197a1 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x1e0a981718f2801171779bcad9d85103bb5c7ce1990bf658b714bd85f5059614171e9cdd51e253ccce3f3e086daeebfd4b7ab43bb26c4467e7f9e84e8fa6614ef4b9c3086d2866ae7b6e74143ddb7a40301caf4000d67 := A283Jac.step 5 1 0x6ba7c76f9bbcdd1c8c701e5bebeeb0c9faf4a744e9c0c78af16ce73b169b64cc4c455f3fb906fe072fdd2efbbe95cee0df89d899fea05f068e07fd93e924156f6e7a5e17844776a70bfd76d4d662df055805236d496e 0x34af015051a802d18 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x60fc65849e6b7d67d893f1e32f5c9a760e8ae8c4603bc33704ff28ffbeb70c7d5af4dbf26a702311a570c4e4c08308a6767698551c4200158fbf9f8e20655cab7d0464b11ca9c18e7557e31c998c1e549c1a2e3a42a4648cf0b62e9 := A283Jac.step 2 1 0x6261ee90da686779f6771998b09cd368a966ec832dfebc48004b460c6a5444c2d30f39db270312a69a254d478fe9b6d63d9327e01b0e1f9b2bf4307c2a6f1dfbb3773eb8af1cb6fbd06c308014313537b1983cdea3a374c3274ba0 0x33a79203aa7 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x3ab972d3c7e849a7928cf5d8a4a0c26f7cd19970e6f7f17428dde69470861330909bc3a33a2d68ebe6fafc7aeb98cab6e283d4cf2f846aed195168e45dd4d3bb641a02d184416f1d8cd612c331004fa50fbaa4f9c782317ea1f28ab85840829cb := A283Jac.step 1 0 0x1b67d95f7d3fe1a2a501673fd44b2272ffb000edd9a1f2c18432b648e5d0ff12b074dbea65b685eeef592ed51065e90637c372cf383000ce12614df730f7212a101847ee25b67775cc0eedaf95aefcd7bbc3ebec00109d0ff140daf5585d67430 0x9b01a9ec27 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x1df20f00e481808716682761803b06062feb35b9a597513d16d2df9393bd2e8b14cd9dec1d2ba5efc361de7d826182e6f03c4260d965d61030ced801239c2272f11ea99e986407638e343d733c7fed6fe2d3314ae7ae2c4f9bea0e7cd73bd5740926f := A283Jac.step 3 2 0x5313e9747ce80458d592965a1ccd394be6d1f86fd8b86b7230ac12b9c6026b2fce34d5f5f07c9b36024428767439e9a0faeab6297f777c43cbf12bef0540b525e7171c70b99c789341783085de80ab65859904e94f95f4c27517e4b9fc28681fb4f0 0x828b h37 (by decide +kernel)
  have h39 : Nat.Prime 0xb3ac5a055b09032a8670ec49016224251f834259e18be76e88f13d75766f17427cd1b388af05e39e944b36f10e491169a174c740e60575faa8f00f58424b24d75849b713f5a840fffa44147f473be3858bb1f0375d0721e3693b45ef5a56dc6978c5d := A283Jac.step 3 2 0x500b9a66d345e25b8550f4439de3eb6a28ffab9ed23f25c217137e81d65b95d442c8646903cfecb6d7921a17abcd2711b516bc61caa1b69f6d3b5bb86dd00e138b83f1905ce6c5cf96a9ccfc40cd1c10783e2e9adfde2edd1ccb7f07a314462e9ea6b 6 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x13f323a0e5d16688bead47997e2e1325d42cce157d626d6ad0f2062a543e459e62708c65da3bfcd70495490ff6bcc9a09b2bdeb3f21fe5e92a21cdaf79850f1fa3d5aa34355ab9ce9b5fdc373d3bb76f148c44c086f0ebc3260a2377cc806e8cd6550aae2a639 := A283Jac.step 5 1 0x40831f1a4f21afe3b042b71601250d0fce2cd8ac83e9b90442600f7e9b0b9943a05370f866cc673199a883c97454909bff070437003c8799173e162c604720e4b92bd6ef1e0662b4a1d8182714daffbb26e311d51fa296ec60576c56729f685624230b077374 0x1c6cb234 h39 (by decide +kernel)
  have h41 : Nat.Prime 0x1da13972c3c94892e6106385d990dca72f1afb70a067ee9a34475ddf066813a6ecb65ebaad60545483d6883535821a7309df6dfa0e334863bc2f96c10f0bd9fd458d4cd7c61aac13882d7dde17026c9d94d79c2a6f970c3e74a1a364251ff2051efff4d5f4ed41ab29d := A283Jac.step 6 1 0x6198ecbba565588468140bd36cf7b7bb4f1fc3fb346cbe1db2c46f5cd4d2186fa9329e064b0a54ed79c4a45c60881bd364bd1b936e6035640226bc3efe98cf010d6d9a3125e4105dec58c032fd92e8180d84aa4bdd38ffe9b03b6c06f8836c3e6ece6851a35e4620cc 0x17c375e h40 (by decide +kernel)
  have h42 : Nat.Prime 0x1bab250a9c232396e4aff45ee7d48b4562325cf4d2534967e281f19ff013d5b23878fd31abd3033e58e94b0bd4dcb3678222443fbbd6c0fb779e7f93b663b7cab89a6f27ce7995ad296c0c5f237705410963605f5cf91b2cebfbef8bf216f7d64fa7bd1cde2dcd453e127eb2428f9 := A283Jac.step 0 1 0x84a441eba3bf90abd5722b774fc3db6716a431cf58c1cc79ad08cd9680693906318be2264a9ead7efb9d1c6b4983b1332f30148ebd528d13158953cd3958fb9a10776a25a265ca974b835432292f8cb60b8295313120fd909a271911260be087bf5ca1a476ebe031641daa61c342 0xef0e0dbf44 h41 (by decide +kernel)
  have h43 : Nat.Prime 0x882b97b643453e384b6f4006920768794798b5034dc4a6fcd2f2cc6d2d3f5e6aa34f547ca59b5226c186c23e5f64dbaa2ddc004b16125a8a0b257273b6f5349abd37350d751732e77bb1da74b7516a063328a3c048342b172d829c7dd4be34b83c74a0cc0681c59247b22d847e3575edbca1 := A283Jac.step 0 1 0x332db079f19c85d084e10aa5a7aece2538b1f2da93d690aa5e2c2cb5e995b82d7e3635e4ab8c61e1b81acb30f1fa4d4991cafc342ff70e29c96f6fe7413ccc6cd33846781e2e32ebe1166bb2e95d87fc86f2e10c5418a441e5b07b95677a14dc276fd4c1a0bda34f0c8c6a90cfec49219108 0x4ebe6764 h42 (by decide +kernel)
  have h44 : Nat.Prime 0x3aec1db8b8ccca018e71fa84d0c87560d147551d87c6b6f33fc67aeea4f77709b041dab18bcf764d48dc71d1145cc016bec4ec81c1a901ceed8b4a87e079f7b38f767a5213167229d6d48d33b208c9e7f0bafca7748201abe8dd6158ed00787381cb6cd3d69222936867f4f6cf4425fcae06ef5d1f10a10d4639 := A283Jac.step 0 1 0x173f40aa3756321b8c89f569451b993495cbe5f8abe21477d8e81350612594d2f5e48d96b31f1d61e0ee732512585da0e30df07e565edbfd7dd1e23c75803a632222ec7bb032def37745738c770f991e1d8aa7a26301c51c386ea2a9c8d4037e6fc9dda0f19121ce94e07ef912c19e20f128f3338a50c7958123 0x6ec61f9d85242eb4 h43 (by decide +kernel)
  have h45 : Nat.Prime 0x6fdc406caed4c77ef46c6198245c8ed5cd4d6b960fc33f51cb12cd610d2dcbfc649d052d0f6bda96b8528012eca814ab2e29d8fe55a6d96ed6f66f7df4239574b60beb2aeca82754693ed5250dd9c4cf41725a602c3b1cc18194ecf47b3ddfbc6fe60569ed86f4fa98a119db86ddc41864f120e1a3c3d1b21388289 := A283Jac.step 19 1 0x2751890865e5731c199cac67bc5c642c7ad5f2ef2745cb6b818fe32df698c0d4615e437a9b4bd7a152e98509fd6b210ba618d6539868ffa6bbc4f808a87cabadffaada61809c193f4d96e212f40baaaf1c2a8c1f2928f7dd0033013d15d2321a01428c7a90ed1620f3be8095ede7eb710c8f0c18b110561cbf82330 7776 h44 (by decide +kernel)
  have h46 : Nat.Prime 0x1d779538a14e2d4d81834cf5841421e07245150757c6fefe1beec3fa40e8c06c4cc11d0d0ebff965142e3b9cfc3786f1d7f926197fb023e722c08afebe00243767ddbd86178fdd7c18d84e173f0d612f4ad12dcc52ae210daa9659eed886e136c04cb0b8bfb9c7ec0809661aeb60bb334dae462c354552d812257a060f := A283Jac.step 3 4 0x3c2e3d36a5c1803ede6a33dfaee2166ac999f73d080c3d1ad22174987a317717c70d71c81644c79863990e0304e83b2dd5f901d05f5c4595c6059ead645a24b66f3bd8540956fa16cdbc0cba2d7bb16efdcdd8dddc413f67f530a6d2706d6ea58d624ac9e24ae4e381e2e4ff31d1a9bfcdcc76b510ecad03714442d5 1079 h45 (by decide +kernel)
  have h47 : Nat.Prime 0x75de54e28538b536060d33d610508781c914541d5f1bfbf86fbb0fe903a301b1330474343affe59450b8ee73f0de1bc75fe49865fec08f9c8b022bfaf80093c174e57632da9f7763c93854582402dd2bad241c043f48b07951e8036eb3aed5140e314f349c2cdd1719ddb104795aab01d99b9ad4bd303c5bb07eae86b7 := A283Jac.step 1 4 0x1d093bf512a26747916cc91cbe2bfc4a0a04aa27aa1856e5e400580ae38391c6f60676c230cb466d1cee7e5954e399f847122dbaa369be0b32c86834a21fed0a7846573dc553f8df281c3417212bd7f2840d96c0e53dead865cf16310513d8f711818054471cec1541a1709f0fe0cfbbb0d479431d43e5ed79d02dafa3 4 h46 (by decide +kernel)
  have h48 : Nat.Prime 0x5391212e9973b479cd4a5c4044911812840fe9a2d2ee5724a3371fc7b41411b321aba86307d46d44a73b1d0f334578b1da7c920c501d85d17c8e0a2e6ed468fdb289b565bb71d5b64d33770f728bd06ec4f5548e6cf9b0a5136572362dcce86978c0b929a96d129c57238a4ca2f949c13de5e59c30d4697487a79b5605c97 := A283Jac.step 1 2 0x19e43ee0c94404f3022676a5b15138464515567cfed01833bda03060b437296f67f751cdfa4d8e6305c028d1132d6f93d791666fb06d85b284459e3632793cc04fd23ae31850837ec9f97b55dbdb7a0513f3331a0accc7271313a2630be47e57de9a523f7770e20be8ba2d0151152f0e1485436ad4910b0a37271e8ec70cd 2904 h47 (by decide +kernel)
  have h49 : Nat.Prime 0x3b6738305a00a9985d180dd7873d8bb6997437ba4824805e012d5d4d3b580c1cefbd3fb0753ed6b43f481b462018302d9d2970e954ab1c71cba40fe8c5b469aa247d63c38ad938a1985f5307b32219f29cc62ae710cbb0d8f8387e4f4cf7859b35867aaa8c77495eb3add3dde2d6a59c4cbcec7bbfece0c62c8d2890fde4a766b := A283Jac.step 2 0 0x379dff3588d46ce0d219b63112b7bbbcf1f26a19fb6fdf100c48431552be7dc0f392918ea71cab343881c7277052827b014ab53f8f102e58215bcfc84f8ddfa2fc9cc0e0b5725da4f9f65409400895aec23f900cdba864706aa74e8e7b8ca34011693ad2ae09fec081d06a06fcd75f26b567eb692ccdea27f8465054914f21fa 0xb5fa h48 (by decide +kernel)
  have h50 : Nat.Prime 0x99a458340ec8f6a533c7d6cd12aa0efba7a5b6a2add7688322cb74f1611d1a5457915a5a453f2710f22c5f8abfc28f9bfa1ccf297e1d10f1d2d3b5a5ec593fcb306b1397ba5c367a0b0c8c5ef4429f47dba3662e773097e34e99492b9d09927a72e9267feb89dcc06ef4763e063962adfb2bde5e4c3f07bb85eb28776c0c0317b785 := A283Jac.step 4 1 0x5bc022b9346103f6414c4fe1c9361c744669fb74714cbb62d9e5d47736a0417b68fda0c82b500f9699957e8604ee0fbb851ba46c71afa0e8aebf70d8aa59b1813e24de32200e1a2f329de9e191ab2efb505955182c878e0356944618d3333c791d28f2bb23b6dd5a6ee41422a5f70ccc984274ff24b04bd165ff1fea4d5a32c863b 0x2962 h49 (by decide +kernel)
  have h51 : Nat.Prime 0x943d911a3a43e5f964f5d03fdd021474cec0e336f5bad5d686924dd4e4b31467607d3e2d18cfeeb159a8d02edf04b88f7e51cbe108ae0b59526a4443170a1c8d0bc66dd589a90373dee46a52c6111ef09b8fbe7c905943c24d049a1aaed091b716c305c3dab74c27b3c46a73dd3504a6bfd4f6b256a69de6f30a8a33861b3e44f991f5 := A283Jac.step 0 3 0x3b2044ec7938893abf3a763a74bb076b4078bacbcd3a9caeba53cc00d2e34a121f3827ed0d7221cc21a502c52ef57c3037b681c487fc0af202a6fa38ea63f5d1a4e8965f37faa4889e61ad134d08d5ff9135006453bfaca5d1c5aa4a2bd748aec780e8e7035d3858e7c31f01af9f7ff23003d265b2a55d56a20079773265d19d6ea885 247 h50 (by decide +kernel)
  exact A283Jac.step 38 2 0x54897877b31221c1531d95501abcf2176a71a114829f3bcb82e49698d6953f94dec7782f77da40eba5e0082c877ca6540578b9127a7e1ed17f8f7732ae1b43cab139d632671135ee67b54e1cd96048ac2cc0005d7edb92024880aeee04fa0b27228142208ffa72d9b987bf94738b222d834cb1d53a6974af43113ab0a17fadebaf7550e4 324 h51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness93 : Nat.Prime 0x1d3375064092139d86aa3fa97a71506e0f923bb182bc1b4c91bfad47bdbcee3501b6e09ecadd18d2d4cf699a4ea3d8625934417ae5c16af41ee5c26a939ad4832a86f389f5e05f488c5d93acac1759bbc835de0749520d8fbe7d51b98b8d4ed0c62e26f2d1a81af5a69826828bd0b0800679a39f885e511779f := by
  have h1 : Nat.Prime 0x42ae3727 := A283450Pock.pock_of _ 42 2 31 [(0x2af1, 1), (2423, 1)] ⟨base10993, base2423, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0xb1809 := A283450Pock.pock_of _ 56 2 20 [(0x32b7, 1)] ⟨base12983, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x177ce30f := A283450Pock.pock_of _ 542 2 29 [(0xb1809, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x1cfe76415e6d5f7c88814bdc0c02d := A283450Pock.pock_of _ 0x4bd3cce69096cc 2 113 [(0x42ae3727, 1), (0x177ce30f, 1)] ⟨h1, h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x12dcf408e668dc26fdcdef5ca8c0257ee8c1 := A283Jac.step 7 1 0x5131f126c3611de675ff0403fa233cfc5ef 0xa68cd5a h4 (by decide +kernel)
  have h6 : Nat.Prime 0x3d9e08553c9bce51c44839f5e3eb9bfcae380dc6d7 := A283Jac.step 1 0 0x12ac333aadfd022d8d82be0c3a50b89da561fb37a3 0x3443cd4 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x18f2a8a2b6d29b589627384ac70f53ac3d12485d6c6241f := A283Jac.step 1 1 0x8faba6d12c13beba88839a641af840dc78fc22b5f95a1b 0x67a68 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x80de120cde9549e74b3c7eca5d36c791e07356b844a07a7459f := A283Jac.step 5 3 0x18b52d47854d6fe070b0eca867cec6a1f00bd90783cafb156c8 0x52a5c h7 (by decide +kernel)
  have h9 : Nat.Prime 0x56addea21a02e83a8bd20bc43b60c826921bb6cb8ac8e1278e933f9 := A283Jac.step 2 0 0x933adcf557986fee9b89b2b112daf54dee20055e2f7288b184a1de 0xac31 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x10ab6d695ae3d2822c8a4dda5e83e1f605394c27abba72f4e7de40759133e3e1399 := A283Jac.step 1 0 0x21d095202e6d2d6864d2aced886b2480516facb3761ad2ee7bb1fff61f58b266fb 0x313b8124a230 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x93e7808feec000999746b492788ea7cffd38661369f575ff6be7266de3a4073a623004dd2d := A283Jac.step 8 1 3 0x8df67b82 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1bbb681afcc4001ccc5d41db769abf76ff7a929fd1327cf3cfc1e22f4d2478dbc2dc69551bd := A283Jac.step 0 2 0x119e1ce653c5fa05388385f171bc596d18e55555de0f05886d30af31ad99ac94d88b6ca962 3 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x107bf37da621e461de331915daa1f3e9d494008c0567067314c0065572ca316f265eaa01b97e0e97 := A283Jac.step 1 1 0x7751287a87409024e15488d0606c03dd6c5d4c56ef027bff97ac64818cd8ec05be116b2424dd7cd 0x982b3 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1e746f7fd951ed65add57baa4d9f2e4f574e5e8570ffb69ab1f23b118f3254ad448386e991754f408ef99 := A283Jac.step 6 0 0x794cd3d1e26b049e0685f50dc90222dd9b17ccaf3e12905482add9ee2d38e755de6c43aecb4ac5cb29a5 0x1d8f6f h13 (by decide +kernel)
  have h15 : Nat.Prime 0x2903fe118e1ea3c0ba0887ba5c09cbc6aab76fd554c14912472c31f4a41c0556f5bbd4e4dd5d99d680ac0f8d50e9 := A283Jac.step 5 1 0x4b37b57b24127681903678efd888a54709e424f823e680cbf3962b4a876434ff05f2cbf0aae370f4466559de45b 0x158c5cf2 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x527f4b03a196469cc0a12fe7daa9b68a37a4bf24160db94bcea238af5d41b248ef43b8e0edc8abab2ad34eb9457c3d4d2fcbb := A283Jac.step 0 1 0x8081a21a0fb9917f4e32153f0bb61063d26d94d9a29b0236fab488465e3176983058b3423632f33dc965cf66f2ea0ff6fd14 0x202e8aa3b3 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1fbac163f788024c8dfe7ea2d693c21b0d02b71beb136b426e0b853c52928ce2f610408fab14ecbc8d1d2721013467a859efa73cb := A283Jac.step 1 0 0xf49d40a424ddec492dd8a9efe6c1b7cef48ee11f554870a96ddbbecc5a9b291dcfaf8683c5df823cca00d1b7095ba43366fe0b52 0x6276 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1bd4b142b4a37378254cd1c9787dae72f6b631f9d4b3122666a91446934bd4458b4164f33b49de85ea9284fbb578d96d4c2555d326390901 := A283Jac.step 3 0 0x855b2774f5967184543da781e77cffbc49dab80a2377d49d8e73e98208a2323f11d26172f95d621767d1e6258cbcd2e12dcdbae578b40ed 0xe08b6e1 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x1b2578ebb0eaab65e99ffb63ac4d552be6696c64b00a2fbce1643d452bfcf0f27d8e7f97e71db69ee7d6255e58d5afadc4130718fc86fec3b59c9 := A283Jac.step 9 2 0x2475293c40dd96f8fb8ec6fc0337b6beae799dac49c9319c5472c0827f3472cc13feead599c688bfdcb3758a2b328d97e3363e26c3cd26b01f55 0xf9b44 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x109f31ca5093b072a6ccb52d47c059e6a1550d1ea6ca3cbae70220841aaf7f306a7e3bfeea18fa00705810a5d14555c5f2d1a14477f2063a8bf860e1 := A283Jac.step 6 0 0x491a47478a999b8af072e28160c96fd0e176544973b1c0184eb50c9e5f2d5adbc63f507728b20889c4e4414284f04a6e2f36b9d1de3a09f4c947710 2508 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x4d3705138c7f92d319c94242f028139fd5c3508a3b5dc84d5bcf697cacd6f138a62ed30abfe3968d9bb32c89903e5bfa8ff5e7252529d0570eaf6f1bf3ef := A283Jac.step 3 3 0xcc8a5a3ae8aa2f1c4a0d9ffe6f9217c790b86fed2092ebfe1d8320464fd6c65a169d2e115aa9df42b6763235eaee88863797151c8378f3c96f2ce4be6a4 0x4a538 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4d644c7d8bc254495a810c443a0c977d589f93767e32be86c22cc66985c154041927bb7cfb6ec563f208410b86dae30f3693d11d097205f1fbbcb7ab5a11135f0c61 := A283Jac.step 1 1 0xf5ca2bb39e92ed303e991de20294cb9304f6aec2aae26fd49a757df849f0e118afa8551897b9536ade75b68f8b6728cb7d50963ab274457957a1c810996aac513f0 0x100961e6c h21 (by decide +kernel)
  have h23 : Nat.Prime 0x60bd5f9ceeb2e95bb1214f55488fbd5caec778541dbf6e2872b7f803e731a9051f4eb9910af028a78b877a37836fd2b7a2ecf70293fed0b15c4f04d35e035ed06fb4d := A283Jac.step 1 6 0x175f5ce8fa9a9946eb24b47b7ae47e30bb709defb9e149a4a7e58d7a59af991e7f2028029411c2be797751ffd25643891b4c86339f859b0b5d955179178d44dc024c1 20 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x1a0485621caea5bb4c9469de164e8534f4d772c24e9a921266aa4c025b91e8402da0b51e67d06cb8691d55e5db5d53b31becd49a708f7e85435e5d13501a29797f5cb1dab79ef97 := A283Jac.step 0 2 0x50b312fffbb96660c17a6885d1f70c82fe1647481d34e50d8fb1a83afbe5d92825ef452a7b2427860054ce4a4559f7417d3bba22c78ed238155370af34861667802f633aa893dc 0x44d992c4d3 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x2f2831c1d3fc8c637accffe2886e516ffbc680002e7828c15a14a9c445f874f452b3484795fb2e6186c94ab62642a5d1e38281579676d18166b3b766154139fc5bf9d45de3decf73 := A283Jac.step 2 1 0xa29185284a89c370bad65fa756996ffb8de4c7ade8be0860366360602f8716647ebf7891199684f8ddcd7fd465cb83c26abdb01cfac14557980604597e73abae003bd15a2c9a923 29 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x6bda37b06f3df2167b44b513e06a1f3508643e9964e79be3d6c26529303ac832f2f1afea8150e7c073642f7f3112772c0ab76404f36cb2dfd0119ad2b29647a0fdf63032477efba140ad2ef := A283Jac.step 3 1 0x2e1b22314c14093be02e528c191f10b192c8f6f4ebf055ce2a0da583e762edda51c8e09b5511372602107824560447f8184aef318ac8bff5901d663c3ee38e9dc3a449393b27b78b7ab6f8 0x2497eda4 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x17110952813c6e607d012dea0e77356a063325b71bb11393366a43b2791efeb132fb51c06ef217648dfdcaa05788c0679762cae879d11ccafeb8a284de3bb2a03ab8f6815cd9926d0c28672dfc15c3 := A283Jac.step 2 0 0x9f577e9f669fc2686d790eab52cf7f1c18e96a467112afd540c6e7b9ad13e5b1df2427d22b9e5d5372e11a9257f6d018de8ba0febf67cab4302a5a775ed0590bcb5b72b8b24e3e94d78979da8d504 0x36c0470 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xf4fdf2034aa0d852cfaf86a8efa4205117d93d93cf1dbee88ef2a5049470331c0c7b494ada5d467564ce98e73e27473d90f20acd139388e906f891b95e8b4eb54e1448e027fcbdf8d448dea17ea66097 := A283Jac.step 3 3 0x43b1c7375b6435967152cef17df8264500f8d4135b0c27b7d51ecf21ae78c8fa05edc8e63c97bb4cdf0eae570bd8e66947fe071eab9bbf726b355a5ba1dea34832dd62d4788448c61e0a87f6124723cc 2719 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x5fe82da4bcbfab9cfb7b059e85dc5217f9e72b0f9d59b557c518be99d33a62d4896fdf64dfbbe682ab1af5b72f4c6e7cfc2e6bfa4fb97acffdaa70d562624fb70bbaef51b9552a818f86a90822e61536e426c3fd := A283Jac.step 0 3 0x22b76b7931af64b2805cfc5e8995d9f1e6dea4c2c1a14aac1cf925b931919ead473a50dfe544ea0d3f254118990033c7444a06327221fc1e02a193cb4098fb92ff8762c215132c2d03474e09bb69b6a665e79416 0x64375c87 h28 (by decide +kernel)
  have h30 : Nat.Prime 0xebab72b9743869c7cc632bd36ec590e10ef400b7159c6c11f3d060456fe111d6ceb4da2e05d3122a6db91cf54b9277370a4c584cede46066672f2014d03385fdd978b5e06467e950a2b55fef5af4e2abde0d728bb8d29a63f := A283Jac.step 7 0 0x648645e8510a24ee6988224633d0aeb696609fc012be5a62fc24f6871384d1fc1c4e3c0a040b91208bb52695e7bbb38356c1a71152372fab1a1aa2c9306d1750e37bc50c1d64fa9d31db6ee361d06a6eb484cf7750ffc7372 0x2750ff57fa h29 (by decide +kernel)
  have h31 : Nat.Prime 0x1d5687ff316dea572ab2abaa0cd1ec3167326849c44b4133244ad6ca8afeac16b5eb3a8efe39e15a70a77c41674d8188a9ae065376b71a256c977183178f6d2744bdcabf865d7e74d1806cba39d3fe08274ed22216b58dd5e96b062157 := A283Jac.step 1 3 0xf3a1f425478094bfbd49c89391496e5d946da4a00d4de1cb43034ff54bacced491e5bf144ce8860c78561e1a00020e65f02529a751951c6b06a5215caaeca17f56bccd6317b780956798ac3e7ca77b0d0683b2bbdb58b2b686eee945 0x1fde6f434 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x93e0bee935e076fdbf18001d847ddc360d10b02f3ec8a91032bf46d64678ca1f5c419f417e5040cc99c28594f320774901bb54344284dc1a5b85c99c9d8dec6da7a67fd589f8d65cf5dde0dc44c2047d49e08d74b70ca87c72c39d0ab1718c8b := A283Jac.step 2 1 0xa74d967a4cfef94336a22862e820ca9a5b2488966b75832a6059edc86c81e01dbce8ce0dbf6533a74e430899b6965b9888cc36024d5e42f2da8045f0b3cbc668347a78c16f4be67af23ff11a0b38c81b1e637ac922f78915d5320fa629b1ccf 0x50a5d73 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x10a95d563cb83e228d2e267c34181eb9d1f036da422516fee7a90f278a06911754241dc03f336e8becac1bf66eebe11562e9c42890780e9163e7927807f39abbc8240175fbce53305ce9cc6bed637c6aa228201a279b4d0fd9d226e4d7ebc5677aa5d1c99 := A283Jac.step 11 2 0x43a5348c1ce332514ede188a2407bb05f5ec38a72302bf12721278beee37bb6ca750fc54338d55dc1024b960f0466b784a78d08b73938cce9aad5e4bdff651bf1e2a384e8f7d3fb29f80aaa8f6ea60064ea5448c2f8c30144d92e1371f28574d518dc57d 0x1cd804e4c h32 (by decide +kernel)
  have h34 : Nat.Prime 0x9c91411008fbe000756097ac4916575a6a81a1b1dc66bfa2b9ac6663afc7cd1093ae918132e4b0dfe3b11b932a39914b134665fc66e4687438ecda68c8f94295efaf027fe6bc81de0865a11ff857b4bd5ea883302b9fb126707cb19b5d39d1ac1be8965086fc5 := A283Jac.step 2 2 0x3edba2b768affef30dae5fee9b235e58ccbe0404c2612e1906f30006f9b8f8faf9547ccca725931bfe19062d459dd70c3ca7997b9e14f165a72b6e3f0e66eb157269cf54c982a0fd9e1dca42d0c034ff8cc2af10d5a905fbfac0fa8609298df688e6f4658d432 0x9659c h33 (by decide +kernel)
  have h35 : Nat.Prime 0xe383128b4d0e0180aa905c665a3476ef62c45ef674454e7875ce84c8db6e55fc1699ab6fbdf4510556dd5c11d95ba72118024c3a02607ad9e905ab331b69ffdcddd255118ff45cd446b05e93b71fb8ad43d13b740d7b346b9ee6b600c1fb0925d844d38f71134e9 := A283Jac.step 2 0 0x2cd970281ad986363b9d826b40bca9a4192ee2db59c2de5c05671b403530193ca079815e51b61f5bbd32a7adf2ea014fd501fa2d824bf1c95c63542e464b4dbe2aac335bc2d1a1f09999708c00bc874b1b21be3c6b5ae833d6d711f30e53f2a8c3fff9c217eaf7 372 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x1ae8091a00d3a056d1f4e794d2ec638009495285a2b8eb01d9d177b1f224111ace9623f0688d0fbaaa0c7cc9228b846b8d582820d81659efcad00dddf17cd514e9315da189cd9c845ae611a8ffc08102f94a04fcefc919457b2374ad1f47a30a04cb0d9b72b1308da6237 := A283Jac.step 3 0 0xc30fc189f34487450ef0a4cececcacf49864a06b58654823e82a02e7fb8467bf4af2fb2c5cb6b7ca6ed1fc0bcbf33c9243d0c172a0c9699a500b7fb864b896614737e74c1a25a0c054f1bdcc6e6d8a35ded5a2b7ebfa3638d4838a1bce01c160df83479085a736cf9ad6 0x1e4686 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x1077d67de2d489b2d8b1909130c6e32bbece887209d74474f9afc386d6d656b36252a7a1b9f74f0b2aa7e545108ed9323d580e20df1e6fd586b9a31b2646e6bb044bdbaeeab6bfdbfcfc14201b6cbeade85cc7b7be90e3be5179e40cf553de0cb73a0f67f67b1e9e95c5104998ebceb := A283Jac.step 1 0 0x30a539f22dae4f48bcda4a07c57d3e748a26efb8fe466eb8ba34bb44e5ca4629c4c974dbb2d28e3374c6e4a67d88d9ff487e86eb2b9a2c3c35686bf4a4bc96e0c04e1c7a6d0c43d2b8ff2995d0a18436f34ed985dcc5e2656ce1a3a9fc92d74ec51ffbdfd3a61c34369fa578dd58bd 0x9caf7549f0 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x1156284d864abef5c71eedb0d8d960268d5e6ca40d5c1e9124da8856732aa445d8020378c145d9b64167bfdc34ee61a6639432df9ae28abb4606d2ac00c9e080df2645c16583fbb4ab2dd1f5fdbacd06135769781246b6266923c3eb32d328a2de7393f06865712ee446cb246752ac25e3 := A283Jac.step 1 0 0x675fa2436e2ea76f1c72df27cba04802e9f5796c2263566dd78150334a96f3eb512683d93bbf179abaa5c3d245f76b8295004d2ff4e3a10dce7abb60f2e2d792c4651231e0b91e3c7004cfa2256b046ccca91d74be84e10791afda2aac225ae5edc3b390b87241513a6bfcea2724b50f5 4312 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x6571567c56479e273311530e36c2772576139e42f00e7bbd6bf21f205581185f3b29fb123c82aa047d37897b9e66d6e6a06de23654d51738577839235671296c8f75f77d391a3fa539add4223eff7b23d5fee56fd1445bd8fd4d6fb5275ba52731ac44e0b298175d208bc71e094f68a9e1439c5aa86c4c3 := A283Jac.step 2 2 0x167f9143806a7775088c9f0ff6d497e3f5def84ce23d8b2bf46d2dff85cc8ce86548e3839a71ada83003afa0c0781a4e35503a0be3fcbf0433056df1632f76d6031d41adaa96dfa155565568ae9df388a01c6f48c84170abf6eaccce1b5a5d846d2d92b189f8f3bacea6d88d36c6d4ddec3011392ab68c5 0x5d9f3eca71e208 h38 (by decide +kernel)
  exact A283Jac.step 1 3 0xa8990255223bc5ec94f7d602e0e37ea24d33a018afee68f184f3df19d2f470b81262958864c29c74fce6f1e3a18c3b031cd6019d506b33d453ee0bd3168fece1ca90637f62716c4ad052b5132a277dd2752ffb3d80ca43705a951c80f56e59ec64b744cc618319863016dc0ca059070258f6019e3342d7915a 0x49b1 h39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness94 : Nat.Prime 0x3ef4ccb460ea99e8d22df8e0e80e99b7b579db59f35690ae8974b6c737c6fc009c384ba7d0064b278fa4569fecd0be4450fe8e590334cada6108559a3742d106cf25f2368d8312daedc0010edc32c48c6555ea4b4722ba29f9366b57ba61562baa72427d4d0bec2619b87ea37f7e569aaa5eccd78099dd6e4ba71 := by
  have h1 : Nat.Prime 0xb5022be33d7 := A283450Pock.pock_of _ 0x2e22 2 44 [(0x824f, 1), (0x7b55, 1)] ⟨base33359, base31573, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x27bb3 := A283450Pock.pock_of _ 18 2 18 [(9041, 1)] ⟨base9041, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x3ff1415 := A283450Pock.pock_of _ 412 2 26 [(0x27bb3, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x7fe282b := A283450Pock.pock_of _ 2 2 27 [(0x3ff1415, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x75d4f6c3c086c4c40e2c3ff := A283450Pock.pock_of _ 0x14d996 2 91 [(0xb5022be33d7, 1), (0x7fe282b, 1)] ⟨h1, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1310ea15653ed6dbd9b7ca870a00ab3 := A283Jac.step 0 2 0x244bb7d09c0e21d229cbd39dbe9d3a 0x296c35b4 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x14866b111cf4090f3422c172f322a6f5c648c4d12741e1 := A283Jac.step 0 2 0x65a4778fae8721bdaf13c12d4599cfe5f99911099a8aa 0x11397087fefe74b5 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2b8aedcc9c7912bc5cb1f0b5b64144c2824805081fed0d5accb1 := A283Jac.step 0 1 0xe61c5f871440cdd1aaa21dba45dd74fc4b7f859408884a97355 0x21f16a4 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1bc19f75ddfe6da17256ada0d5203bbe75f59c5f1834300f05a8fb7 := A283Jac.step 0 4 0x2697848af542ce394f0e33d85cf544a7eeb128df5a5f4e4bdbed12 2611 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x293b54eaf1efbf5907797b6a31e46b4f29dcc7540c5156e8cd5f28259524951233 := A283Jac.step 0 1 0xa9924d8d435a880e21341011fb5e9d51d130fa5cb1bd2d2061ef7a95af8cfc9c1 0x17c491280355 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x2df358094fa126cdd78c48cbd3a34ade5ea31bc5c10b1c46f14130691c3e3b31ad4b785d := A283Jac.step 0 5 0x14f18f56e339e977912c16d574911f6bbde76e3a03a834a8ea929730c9e282a54a35d5f2 0x11d4c50 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x2a5c552895688fc5c2b5531be71a8904ff3e6972c6bbbaad59a6f23d33c670812e2e859a05 := A283Jac.step 4 0 0xd957b8152b3b30fbe8eeee392d47fbe6569346df98fb916325cd4e1ec3f35337af9032f9 236 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1c56181dd1cb2f83cdac154ab7509dee1fe853d277122fdd422996a4714bca31ef228b26df3c8b09 := A283Jac.step 3 0 0x8d6a0245a6dbdc0fc9c736021296874f8f6653b0350aa1791c7bb3b8d241feda5901959a0a4d952 0xab3ef7 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x663dd1cabfdc71f9d676575406493c1c061fa25e32368408ec13dd9888c504e487cab781e92957861ffd4cc59e11 := A283Jac.step 5 0 0xa0467a43130f95a5938265f4b64e7a9840f78033faf42f310b6ccf35db66273cabab98b86cd2640d23d712b0d0d 0x39baf5a3a9158 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xb9235133b30b9e22f768aa8216a1fce87ed6a873b1ccd776f56dbdcb543ee11636df5405570f71b4988fdcdb067e29b5 := A283Jac.step 2 5 0x37a4589495972d5cdfaea1bf44613008362017966dbefef5985dd48cd1bc75c797a80d1cf329e7f70b92e6e2324c4e2e 0x1cf90 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x974b45a89c747781023e585452ab4b0dba08f7c0299d08bd7060989213f56b9a19b413a8ad268988351cb7cd8b37e1dfb84bcb0276c3 := A283Jac.step 1 1 0x209ff252256cb3da098ff1834046a44a7b6df1fc152c72c423513ad79998585172296b42bfb1d90338b13296a6c92e490e1e56e7d900 0xd133c4ce49d4 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x1a557304e4136998ed72f801d54f9e9548a475976b7e3c387122602e7d2f3140d2ec1e90118ca347c741e1287e89e29bedb15ce63e97559a5 := A283Jac.step 2 0 0xb0284dd1e0a469341957321a685aa42740a17d0d2cbb130d8c6d99759be000e5fa2cb4829968b0470f8d8b1a5c37c8502f1fd97648707088 0x2c8f0 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xeca81072612810c88b506698819ad138b75daea172cde8727f7f1c7b69cf23b5e62f0f4653af21920da685394c0e3d7d085be0e780d9d4eb13efd := A283Jac.step 2 0 0x6ebb277dbb640ecc9c9546e547aadff4e8647e45ac9b7efd24cc6294c50dc5128b349eea90681e12a6fe4c75f7d4a7b9e205be4ba490a4998db6d 0x8fc9f h17 (by decide +kernel)
  have h19 : Nat.Prime 0x11284f6e9cddc1ed66c9f52c7ff6d4fdf1ab8999d4bf56a64e1cdfaad2f680617ca9580c0e42ea39ce4cee3295b9f9c4f7daf5f1b755f43623ace77addb0eb := A283Jac.step 2 1 0x76d3b8bec002a95bbb272f08b036bf3cd1cf47c7b3da03e0b44bf341f9c6a1d439b8ab0e4a89999ced51de2599245cb6be4e869be0a9479ba9612b3656c15 0x128f52a3f h18 (by decide +kernel)
  have h20 : Nat.Prime 0x24e13f58d3b1d6d6a9feca9c990008bfa95481477717adf95ddf8f8264ec2d6dbb78eef7313225723d862470a68469a6a2c354c4e4b5b3e4f258896a5555a9cc9d1ab25 := A283Jac.step 6 1 0xa5c32e37fdd440414850214e34d49b6ef38497a933d45ccf818e80fddeef83876a2839fc791762b5ac5812618c4d23d0b2f76c2945f4acc1b0c7d8c27e7696f522800a 0x2264548068 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x575de0ac6471447fce5c84be0f8af973c77732487609084100ff2d59aa7ea33afd7e099f35d75dec98d7a73c77d72afc9131a6053b3f857af08c2a1f1973137aa29b5ce0bed425 := A283Jac.step 6 2 0xf4086643ab443f68baba462c63d0027ea57e83d5248b90306df86ba75958c7936cd2f39cdea44ab76003b4dfc1ca8d686f0bb24bd397c2c1dd00203c74bbb890ac95196ccc814 0x25e73bf2 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4f6fe4b713be8337ef2661cbff1503210dd0dcf98ea4fd0949e60d41286b094139d2a0c1939c8de947458653ef32c905b9f7bcce051bba2d896a56577e2fc8a48b05ad7b9a79e09875f7 := A283Jac.step 0 3 0x1ec11fffa65cd9b916264e1a659617831583f3077dae574ae5b34f829929d464b6399c21c97ce63a601ed6bde771bcc835443bad4ca9b5818b6f8ada571dcadbbae950a557cfd51108e0 0xe8c3c9 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x27b7f25b89df419bf79330e5ff8a819086e86e7cc7527e84a4f306a0943584a09ce95060c9d0f5d5e497f9a16a1a270ffa82a3bdc33b9d6777952c0af04a6f6a771413730dc902a7d619b5 := A283Jac.step 4 1 0x9bf887750a9dc40b3ef5d20f4354fe6fe8e520c5e4b972b2455d7805d3b1f9f60561061ad6cd7533d463904520f449f6d2af8d0c7266660dde893c2a51eb2e35365a403b785c6d9953a29 128 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3ced782d1e906d6b8f74bd36f948e427deed56ffe72d15c90b0c57011677b04bb57117a327c73dd1b69217a0c1a9d7eae8fb3d063f4aff31895d39e1f56166dea3c257543f4b24e2db318766ecd := A283Jac.step 1 0 0xed5598e5a191a76ab6c2b90696bd35ca24c7fc35ea9e2693eedc4c018dde063ff107fe2d9118253a51e15dba16de85f447b628e62222a817d83362ead94f42b69a45590282cd90d975b2de2b37 0x188b33 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x770fc4ad6b03e76bbe2d461430190b46241963f869ed8dcc2e8e8ed9aa9ab70e7d361a1aeadec05ef0693352ee5eb7a6ef03c9978f6bca337380a290bebc42e93935f3e18d03ac83739ba709126e31c6d := A283Jac.step 0 1 0x24a1449e4257795ddd933d2f8abbec19187882ad28a43e8087b6626f3605f13068cbde52734edef7cd679da7082725d201cd9355abe09d29aeb4833c45803a0d29dabf9f092ffe7ec1686435b1393535b 0x1f44310 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xf54aedb9e7c6014816baa13fc432a8e3ebf9484a13cf30ae3c4ddcb992464c7cd20439aa7bbd415b0b6e2429f2d34f894923e9cecdd53d38428cf3edb8fb30d56331f2d825bbc14268868bcf5b2303113adb8e1b7 := A283Jac.step 0 1 0x1954539a8aecdc9ece7ca0f38af065cd0a364c58299e0cd1b675db70978d7b810ed11d14abe60beffe7525310abee5c1e60f90e1fe432f9a416e3981ead48807a99a24f827f2909629a3fff2c4ae4644ed6c3e76a 0x20f6a5d24 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x38aff4503c8d74e19451c88d86d3c00ac07a8236d7a4e2ae8d266d8ba9b03106665cc7bf4aecb1178d8844bccb0f8fc0f7ca8aee98e0ebaf8ba5dfbd36453e33e9eaee60e4aa8abf9a7248513200c7481d9f9908bb9390b := A283Jac.step 2 1 0x1b7cbdac46f59779382fcd1bd00985b06d2f609bca8d5e78c8a8684e6e8e25bfc224a8d7a3eff251538e92e83938992ce1f4aa47ee292d64a06a2cfe2505c6f6d57c4ac4868e9b3789245a9d060a2fcd1a47188c97f006b 0x3b296b h26 (by decide +kernel)
  have h28 : Nat.Prime 0xe771cf336f6c7885bcc55668ffca01f922ba4c8d72858411bf78422e69a62df9150d74e9bddb084ef3f74fd8f22ae2b0dbf289c7da6f4093f9d2710ef1dd8f8a621d51a90822b3d954a43730e21069398eebf0591f12c52ee0c09a89 := A283Jac.step 19 0 0x6a2e88bb14677f105016c630b557722c7d322e76184c2148b594ef08f5d66860160a10b54fc26e8cfd8ef4f819614cb96f64ec792a45bc6245120678f00076fb282f69eca1412c8e5ae1d192e4ae80df839e71c430ff20e110c75e71 0x41534326c0 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x2e5cc44985a9f2848a3867b7387d2f352ffce1a5b598cedcae22cf01dc19d1e58d3f9a137290084210cee276ad42a70e324c0e2ec33a5d56f17c71ed3c3576eeab5b130b0d6159aae7654e54dcd5de312ef3830efbf4f308dca231de50bfd := A283Jac.step 1 2 0x1494c776d8d5b39c429c3cc70bd362769c2112ebd29ee52497325721771f637b67b4d21bddd96146e29d233bd48de85004b5d0c6a1287fbd004b5c1d0ecc64facfaeb3fef3dd44c8887b5c85b82085d09d9e623d2a66be92213f7644670f0 0x33480 h28 (by decide +kernel)
  have h30 : Nat.Prime 0xf09613b52af1d61cbcdf42a4194eac2fc3bb072497adfb70ce526140fd7c0bf35115147f0c4a0fdc6de705d13a686d33029d9037ec880cbea8463446ed23b6f4328db05defb5c99efa2760f016218bd29f2c718d480ffd63501c3ccd59cbb0d4ab9 := A283Jac.step 1 4 0x6001d76af7f23602f14e7d1656bb29e561df6db15347bd60f7482ec1076fb37f13b1814e25e842eafe8e7843b145ce2a7a163e43e707b15ef27e2bc6ece26e96b733c27bbceaf87834f9fe996c5db2d9a6ced6adf5e899da8957bcc9aa09cc2b317 0x5307320 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x5495748c7da5c5faa579b4de8518cf37dfef0403f1992e611b2b3e83aaea97581f540c113a73d5a62c58f52f1dd42e83078a046acc4b8b7b2fe2490782d7ead09a8d905a0b4531730598ab840cabf8480261c357fcf97fc92be73344dd99490c250f8bdf85 := A283Jac.step 0 3 0x21d9725552a14318739b9091151ff14d9b4b774986cd29e9547870bfaa428ece5f1ce8f7cb76e0867c72bd01ac5c8e8569ff3c12a4f29af922d5e41b3f4cf5ddf58a43e31193586cf77ecac61f454319768f8b350ec38d0c48afde23fa87908e461fd40a85 0x5a00bd0 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x4825b8476f1f6dc6d6824c96f9c0b7d59e6a6f374e5f54fd51478e4343fe5bc2e23138feabc713468bf462eb19112c56e17532ab8d9ae609ee590e92ca54d7d363109cebff6beffb68460f85622262b34458c9ba5e698923bb12d99655ce1f51f322051aac27edb1f5e0a6371 := A283Jac.step 2 0 0x118072c0c7a4ecec560007db5d9744cc962243f991a6277a035ad593967ee7aa7a44c433ec58d34b09f390c3c1a607a1d537253dbe09dfcd6e70efa6e360852dbb84c563ebe83aaab9f6ada515259413504445ce7e1d6380d3f88f3b6407a1156c395b37cabcde55353d295a0 0xda5c28506308e40 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x1742ae337bc33ea86c45c1e34364096b540b0f6effc862e778522d8ef392fa2a926c2dfeb8f28c2bece53f5d448f04ba7766d1c69ab191728c38055314407524baef772c0a76071b496dc75b151863823b255e8ac2ab2ac9356c1ad06aad03c4fc10f201e451a2ba3451b687166a07c169007 := A283Jac.step 3 1 0x7226c79f09fe3a3efec46f62cf2eda61ebf2345960bd63d6ad96c9b4427ea420ba453c5dfd3f5a7608b2ac1f1391272319ecec664835a272a9d96e3aec75afb46bbff6f6a9b570b4fd9c6330ea43fe3a5612f1f1136d7c98599794164bf706d4d2eb9084406623767969d99e9856a938e0d5 0x5288f550357a h32 (by decide +kernel)
  have h34 : Nat.Prime 0x782e2b44c4c6077af15966f676d5034568b85cf9c53778e81f378dae95895b716ffa2680f2d5ff63957b1973b150a47af4391591772b5acbaf39fe11172bd79d94f3e2a185d920d558a3a003aab6b713120a87939bee6d3e17d66c59f720af453a00ba564b96205e35fde6d340004bcfa4f193e943 := A283Jac.step 1 0 0x22e062c901075e5553524f0251f4ad820c8da1cc2ecf54a4d41c91349a4762ccbbbf5ffc25bd2fad563002b1376f6ce561eca4dcd5609bd08dc084db4cdee672154515cb86f48e1e63aaf77aa0383b76896b9d75db65cb56485081d22656b208d3d47af41339aa0181f14983054a35f0f8965fc6fb 0x52aae3 h33 (by decide +kernel)
  exact A283Jac.step 1 0 0x3aae8643a2652c3e01bd376929a92e302643c65bfe6f7e357f56d11f58ab6e97057dbcf43f840827250332bee01632837e1f5eade196375b54e7525924fe4b676454690d6de0476a151db01a70a58a43b0e531c587e99b0abb9f8ccd8df555d3ad65ea5f2bf9ef4f8121606790f894dca51c74761ea9349f0ebd 0x861ae8f768c h34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness95 : Nat.Prime 0xb1d163ba42636b26741443c03fc1d9e7c06e8d0b44dca0cf04d0c2cdfef8697bf2d490916d18ef316b2d10cadfb73eee934173ee71c68bc5e535c18c0867ff16b86a76f2336f6ed276e2c719a345b30093e8f3c725f4fd0565591538e65c0d345749b1c84578fd3987fbd22c9591ee3dbb321c1bb2e112877f3916e9 := by
  have h1 : Nat.Prime 0x1476c1 := A283450Pock.pock_of _ 960 2 21 [(127, 1), (11, 1)] ⟨base127, base11, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x24e48528ca7d := A283450Pock.pock_of _ 0x10ab4 2 46 [(0x1476c1, 1), (443, 1)] ⟨h1, base443, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x5c3ab := A283450Pock.pock_of _ 370 2 19 [(1021, 1)] ⟨base1021, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xe45dd08b := A283450Pock.pock_of _ 0x279e 2 32 [(0x5c3ab, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x20440e45d021e47f125d405f789 := A283450Pock.pock_of _ 0xfafc978 2 106 [(0x24e48528ca7d, 1), (0xe45dd08b, 1)] ⟨h2, h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0xf068a875445aa3a10120ae738eceb1681 := A283Jac.step 6 1 0xb5be5278acdc9c26fe517a18ca2cca24 0x7736caa h5 (by decide +kernel)
  have h7 : Nat.Prime 0x1a28d1598f95b1574a44fbaecb3c96fb6cf4c9 := A283Jac.step 26 1 0x2aed6b61f264f7ecbac8e5b969300148f92b3 0x1bdb2 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x25d769de71fd54597093962bd5272baf6319797c59e9 := A283Jac.step 0 1 0xa21b7a99655427f34b997c945403389f5b2c796965 0x1725264 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x2c2ae8e54df3ba0f5451826a7d4eff42912ba28e55ed418d9 := A283Jac.step 0 3 0x93f161c491335679c9c78990e9b12389fa44768d245ee24a 0x12acc0 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x3ad8433dd0f521f980648073044e15867aa6ea6f3b78c5034f5d9 := A283Jac.step 5 2 0xb6154705265f4a3d1a5dbf22fac188f544f900c2dceb404292d0 0x15512 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x75b0867ba1ea43f300c900e6085d0b821de5229d544bd58152e63 := A283Jac.step 1 0 0x64f65902cb51e72ddcab061982112cd9ad5c64dddb7438d5b5e0 2 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x23103ded150318cb05b7a2a3c8b569da7ad3087481a3edcd61ae1ed4b7 := A283Jac.step 1 0 0x9eb6ba2208864cf66b81a53c706b833dd34ea8ef7fe6b10868ec9509a 0x4c454 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x8a2c7107d35d44238b77b5990b5d63d461cec62fb95983f00ea1f04f006df := A283Jac.step 1 1 0x14c0ae0cc793885031801dd77c9c1765d58890da4f41053fc41584570cbd 0x3f0d h12 (by decide +kernel)
  have h14 : Nat.Prime 0x23a9265e6b8cfc95396224b8a71a180fb11a2a09ec2970672ff06b17b94ae1f890588b41 := A283Jac.step 5 1 0xe592f375f7a285cf9c3d29837b19c5b9e104ce2391a70abe1c6a3b5fdef4c2d9ca83524 0x4211f513340 h13 (by decide +kernel)
  have h15 : Nat.Prime 0x1ce4d8208bad157b851b4d2d54df3051b82bb586f3bef0113999100765777004e64a99c333dcecb75 := A283Jac.step 3 1 2 0xcf6c3066a h14 (by decide +kernel)
  have h16 : Nat.Prime 0x4d03699cb1382004d84be868ffe1fe5448f3f6b19b09e26add7d3c45845b9c6d659f67959d8d861cd0ef45a11 := A283Jac.step 1 4 0x1609b795fb58583c793834af517abd6a87cd453764b781458a412a11d37f4319d11859ba8b31197e47d295da1 0x2aa5672d0 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x3ad3ba23a6773b18d7c044afa1f4101114c0a1f51a698656dad58ed72e2d7e056b66a8c838cbef5a7a983006f8f3bdaa105 := A283Jac.step 0 1 0x1bd4932e15bfc50fe0d56f84aa0417a0319b4b17c6822c46bd6368fc0c1c61ab2b5ca8f72131ad3238ec598b9677cd31fc0 0xc38c09651d h16 (by decide +kernel)
  have h18 : Nat.Prime 0x3dd9d5096a5e5cc62c2435ea78ea40e410c5aadf4ced593873f9a37ed71af6d2e7a2e6104c42096e655fb41e1c5be3f65ff359bef := A283Jac.step 5 3 0x2ba584a41e1b1636f82b0fbdf53bb03589e198f7af9f0e4b53818e9c71345fce0dd45d02d060b5b3d9a0c1ac13ba52100552ba81 0x10d28b4 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x1acdcbbd9468ac1adcda28442694d967ca07b71faab9608e4f5134038bba779606462620e579402223469c88a26188f781abbac19aa8691b := A283Jac.step 1 0 0x4443e38f3ceb78175a2c1ffad89358586a8be60a9b79277beb72edfc8954a3676a10b9559d778090e1a8b2e110417484fdbe66b73e4d544 0x6ef0df7 h18 (by decide +kernel)
  have h20 : Nat.Prime 0xf13c29aa37ae0cf1c3ab6a655b3ba4a61a45701d00846500c9dad41e09de66abff6bf920c06a0969526ab5c4064285ade0a010cc76df78df := A283Jac.step 3 1 0x2b8f4e0a2e2021ad8b050299588e98e46a056b1cca132622c0372a7bcd53a6568f46964f3c41e16d1ece436f802bc236690b789b02ac6c33 9 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x3c4f0a6a8deb833c70eada9956cee92986915c07402119403276b507b98436cb7f92f728e6d778e8ee4d569fb7747b8ae1e58339bea126c9d := A283Jac.step 4 0 0x16049f5596581deda851c3d7a5515211b647622cde3239e5e69d5f0a1bd020385f56b2c6e4e34f32af382ddf11efa6d4de2c035bbb41233d 4 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x31003876934f5aa11bbed19c96881d71bd561ac5e41ae484290073164815dd8ee62cfaca41d50258175234d740fb6118716e982730defaa8f9 := A283Jac.step 0 2 0xa71572df3d3236ca22e6d453ce31bb70c82be600ef8f250810613364364b86c2ec6851cbdabffcb252f8f96107cc28844fa24aa89bfbea1b7 13 h21 (by decide +kernel)
  have h23 : Nat.Prime 0xee0a750ac0ca2681b51f7857cac13fdf84993d23f4c5c73ae8099bd48e1b0a13839ccc22a64efd2d7a4af7708c6a8d3ee33ba2aaf154230b6f33fcd := A283Jac.step 0 3 0x50391406db8ccd98284f16d27eb26f4b207d2a072b99807ee6587b68d190c2e0dc1c02e33bd823c3eda1db5b75c990228362097f7bcf589e3975aff 0x4db9ec h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3b829d42b03289a06d47de15f2b04ff7e1264f48fd3171ceba0266f5238753e5b12ac7877f9cc35204b5ec03ce982a1a46738112c853c199b9aba52b := A283Jac.step 0 5 0xefe81672b57559451f40b719e864a8c9ea00d168a35d5e25bf77e2026235728d96134fb202d052402eef9bbd98a54b153f9dd8bd58cbf36d64047a5 4 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x15276de6b4a1f6ec06d88bf1cd44ac6d1d089e2ef20093747c1eda9923a111a00db159c960307b552de7fb91390141b184670910e36373b1e4b27f69a5 := A283Jac.step 0 1 0x6b44145d43b563e6e6b4e7a05d1fc17194842f0e034d4f2ec5e3ed4918a5ab6cc50d53c050d0af6385ceb182a595ae209f979864e7551b6263bec6eff 91 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x69c525818729d29c223abbb902575e21912b16eaba02e1466c9a44fdb225439515034bc9e8ed99acc7d8f8354d8815d9326882f384c32431501da87db5 := A283Jac.step 6 0 0xfba45a9c3bfb3ef919bf4d5561a18fc00f6a567ca08d5e6d7dd25ad41178bd4b3871fa336642a2062bef68c158a7f6c8491b30f80a37089308b577d44 5 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x2a6741db874f5c769d43ad3e63591d83299aad02761e7ddb0aa3adb85fcad7150b3f2a03ec7ea84bc8e1c58c4c71d4378e23d53b674aa18218bf00654780f545 := A283Jac.step 5 1 0x11eec82b47344b92ccfda6ff1fc9c10b94c56bc31bd5d8bd4c1177703585ad8de066434baf186c1e9d9bd1bdbb2b9aecee9f46336a8f944792273ba27b5be1ef 0x66a174 h26 (by decide +kernel)
  have h28 : Nat.Prime 0xa937a3fe1da4d2de1b9f0e9987c86d99d15b2d353477e175328b007255c85a5b319bbd72f147f81997bd4f2be6c2453363d86e1753a8a7d10a298adce94af8ba8d8ce17c0368e01 := A283Jac.step 1 0 0x7d51f7e634ba0e5e30280fd5c18234d08f89dc114bfa7fbc874fac060e2861360a217445a54045fe09a47aaa6540787d8c18561214424fac980d10e389f27c8f4503507dd27a4 0x3fd9be44ce3fc141 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x233ac1784b93ec9695a8213e1eb0ce316202076d6fa865443241c85bcdb3f22fb457f8750b3df9b89132487a2c10051a9456bb7b559d2d6d688ef1f37fc8b7f879ee322cb47763f5287 := A283Jac.step 3 1 0xdd0c03c17f6c1ffbacdcf48d6a503eba415cb67f92190a338dd556a0dfaf35b5115ddd2e499122ec2147ae9ea1ce804498626660d305c64f2f6e3853339a6dfa80a2ec59a88d2aada4 0x354c h28 (by decide +kernel)
  have h30 : Nat.Prime 0x242f29167e203ecfea565fa4bda5b8c7d899f580f6df0582bb5e70b9ca97028fdf4b1ac0b732b623e5abf068c24168cb4daace19d0bce088f2bcfc84cee95f308bb976da50a95272b03807 := A283Jac.step 0 4 0x7d7db4142e4c3774199210f4d189b4eb6ba5ae4d3915ff0e0bb038698c5bbb7ec22c4657943d5f1bfae99fef1ae306e6e957fb4d17112d4f042c275d4aa932f1f155dfd31558eabf47838 4207 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x4ac124fe01400b6ac8b11fecb6a1124aaf62bd32c010f5a3583661d855b30a427152e732021fba7ec2e9b5d48af3b332939f9725e2228fd361745582e8303ad5c5bac2717d978ad7c4de453cf2e85 := A283Jac.step 4 0 0x2a2cab5bb4067692a1973661c685f3d351c86a124bc239710484de4a16d63c0c19c4f8b9b2f333f7e8fd10433394bbbd85d905f2e64525099e6b25493056b6b9739ebd30cb3f8a9ca6662b18417e 0x210e1850 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x3dd2e9f9e870bf6737cee65983aaa023abaa1b6dbade70a5a76f1ef9ef1167768ad6b499cc781d7388b3083439f8ef1c0352483be64e08a05e7c144a4d717e87b0a55eae11647a0b71b13e0a1ffa5df374b := A283Jac.step 2 0 0xdadda65d028d997f9afb8beae33ed0cbe52352e711bfc2c2e16341ed0cf4b8e25df5116126a35d5986f8c1592761805caaad9e75665787d68a0a26584d41978682185a377ce4cbf05e0da8550fe3d0129e 0xd3b7f8 h31 (by decide +kernel)
  have h33 : Nat.Prime 0xee6ee979f12bf7c7e89b2bb10f3af16cab48cb82f9dd65e57fafc9eb576862038ec765db9b8584e11564aa506b6b78a0ed3f97b24aaf62cd199205bf47ab0a817cf383517ac92593e42762f91e47d945df5ad7095 := A283Jac.step 6 0 0x289a1603b7dde550b9da0614ba4de4598a213b72b4ce78b54a4ef70546007df6932e301ed2b65f5315144934b553ef9babcd737522aabbec79fab483bc5ff459d08d90f56b9ab426a622ada1fb0e13f07c0f81e9a 0x3db4d99 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x66fccd9e3104dd022baf3806f62356640f5acd1156735a61791f3aa0042ce0e7e7e58df5b36493a565a8cf69cdc4f5bacd72486b058ce3b5838b6a68bdbf9f794d89d6f1834cd7696ef672ba57ee213efe1d3a41887e41 := A283Jac.step 13 6 0x1debdff74cb0ed4970fcb7fb3aad197450bf172e0a98f4bb4a6a132b5c0859f6d7412b7d3f07d56e79c40c46a4f6297ad8c49e7c2bde97c8aec3f3a899dc0e9ef62e4fba188fc01f230d7ae5fb44ad714559e561da2276 0x6e934 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x95f89e441e0dbefd8b3115ac5329916b91440fa3014dd65af4eaf3d4c854823a73f68d6b0c8db3e8d83b849972932deb558e7f0fe0c5680bc4e170a6582612547b5d7df39dbf18beda95afde220f14ef6f2ed410b6fc27b9cb := A283Jac.step 1 1 0x1ae663e033b2210821b7de420806728c55c06ba812b0917c9df1c060c9a9ef9be5421ad7e1d9508ca227e87619c2ab26b44c97761f138f9d51f0f546a190434ec0c190cb92a491828f02336f38a9de0cb658963800b0cf5742 0x174ca h34 (by decide +kernel)
  have h36 : Nat.Prime 0x2c0f2f5d6918e00c8a01db71f030813808b589a0c36182447ba75931a3135bba360bfd93a5447e780f955ff4eb063e8bf13ebad6bcbc2d792d3156760afc1a5a6b45acedc957bff9b16b64edbd4f97dba879c7f8e56405de88fe990588d4705 := A283Jac.step 5 1 0xb3885176495ef14a1d69850581ae48f5bc4ee46fa0fdf52e5f01a542ea1cfd55d4a3ccc8bbac54cc744aa1f4ae8ca9299fbf086d83fad0267a066a0ad95145ae9a252dc55f329b68c5891204ddd654afd5e48cbb9ecdce700ef0f59bb2f8bf 0x4b3582a134000 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x167cd7177fe05d787e5f2f2a310cadafe2b7f1e8e0c0b05e2691bbaeece0e520f44e52325fc9cbc194ca283c10058da3ea26e82897ec2ca79d78c1f81de5e95e9cfd2def21b5eb424544a495d5395db59e7e533b9d03085375c504a215dc5b64ff91 := A283Jac.step 0 1 0x493039154950e4ed7711ee8ac5efccb4f49a956ff0b83796d3216518f916ca60022a06798072c0bc4624086cea31ef010ac0ea7459ac5a59af831e0b15c81be48cd452fce834d26da2caae5050134feda8f8d88e5ccaae47d72052498939101e3aa 0x82a94 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x1520750b41d147906da9688d8168cb4517dd94332af6c731d3f835f54ce721033fc57cd4f761d37ef3cb1460bd85579b98c141000e0241d2aa9636225fcdefdadb74f447b68096172c8ac5f338d5b759ade739f8b9a728d6aefe13436fc30053a71d59345 := A283Jac.step 2 0 0x9d7801e9175f38dc89619cbcacacf00a42a9e6e10e36bd2cce9a4116867eccec61ad1a4372da066ee526ceebe3bd644962d05a8476e77eaa04a3f6cfe9f9c4b3bab377c0a2b5bf1b5cd941b5f907b746a85a7998f0dd3fa8b2d09bed4e99c3c3ad8bbf29 0xf0820 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x1520387ad649a2429ca2402f7cd023eace26e268d7be9867a3b03e6e21388d2e2c024c64b426d0d3639f853ef27a844ef83c14791deed987d39919ee203af0cac8574a5b4c2c70e3e72f4ceb46de013aa3220a003766267812f0097233973badcbf2af6789025b89 := A283Jac.step 3 1 2 0xfffd222 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x7522f3cc44166714064c2b133a9cb0545c1aff6ce69ff6987e3e0207a6f246545981941abc2e78afb2bf55676f3383a7add8aa3dbdab01d5492ce307a80d3490fcaeb8f7e5a7a3b471846d3c168cf906ea697087c9143e59a74a0829f2ea0218bbe9b3d9e5143e925d81cfd := A283Jac.step 3 0 0x2a901561d2bf23d1ecf04b13181e997ab9dc29e10e6fe1901e3b477190215e3c3945717bf13f04733da7f7061072f97b5c98698c77bad73cde7081e315003807d2b4723d77a81a391a6f37b5c3db0b35585dc22557592b9649251dfbf914476f2830e1c17671869f786361e 0x58b715b0 h39 (by decide +kernel)
  have h41 : Nat.Prime 0x926bb0bf551c00d907df35d80943dc697321bf482047f43e9dcd828990aed7e96fe1f9216b3a16db9f6f2ac14b006491994ed4cd2d17054e0292fd6663474d8ed516a03ef75900876fb218f55e542837ea6806d0d6299c3c34eca6699f5c32fd4ec6a6f841727b7c78dbd8cf := A283Jac.step 1 0 0x2382d7065f6de4ec6c60dde0939867b95460bc5ed7cde1203a8c09445a420862f520eebd7fc8f1456cf9d53c6b4be656a56f29e59e28dab2971e5c1e0cd6367221c8844e00ef7858ca571e9f39a09d1567fe2f7bfa813747deb64cb273c8f3ff7d14aa9adbb5f107a5d08ff8 20 h40 (by decide +kernel)
  have h42 : Nat.Prime 0x249aec2fd547003641f7cd760250f71a5cc86fd20811fd0fa77360a2642bb5fa5bf87e485ace85b6e7dbcab052c019246653b5334b45b580c5eab4e3acff448fe81c47065be39b463364f94d60560f3834c4ae3d2bee5e9d8c24f280c059f244c410c6646c8b6ca2ba1422513 := A283Jac.step 2 0 0xd89faa21b637ee5deb4f7726fabe16e06f5864f26a1a241820252a5ba40e074790271e6d8a06cdb32899fe1bf43f89fa8a8d7e6f299f83193de87b4b17a778fab593c5cec6b07662a9675d17dbdb928fd1199df4bf7b9a576e9852e167181e73fb4815bb61e220d13f292d86 4 h41 (by decide +kernel)
  have h43 : Nat.Prime 0xbba56adef3fe8746230a9a6d00bfabb453c03bb75afeb68f4f13a34e741f524bf59644da47fecdd32d6ee376ff325ce267ccfacf81ccc8476635d9952141fd61d6bdb44666b94909fafc4ff60e31d2326967d1dd92dba3c6bc9f229b52d9cd736efdbfadaa6607212156cb84ec01 := A283Jac.step 31 1 0x3ffe80ed87186dfea97685d09f4ab87db550b70651fcb8c90bb6dd6384545792712092444252db9b93cc4fe78a8d4ce8f019d2b1d79330c99ccd68871f24946328034919f888fd1191b44c4ce30b5d24efeadcee14921cf8dfa6d7a95bf147a2d12ab29ecd83d802e489233e74d4 0x5205 h42 (by decide +kernel)
  have h44 : Nat.Prime 0xd8c2a03abf737a92c6278e249729d8c4265086af40d74c821d5b562076d2441e8e06eb6532c34bd20fbb08566840c51519c243cfd2bf2e5083851d35bdf2b25f25869bbf410cd6956e9bae2f01a6f440f740c1cd0a10804fffce346c7bd4745476b7e2bfa6697e09e10d831649d5cb4e15 := A283Jac.step 2 0 0x4f94de18dd325cd4549cf3bd364002cca1257fbc0533c3603702aa06ce3481294c71fc9682f9daf00e0da312623496703e2cd6e43428ed110b9ad964fa7dda26e02bcf3bd3d2aa20d64fae8184d0b57f10565fce0e38da1c094c09a89304887edd89a2080e9d2946795457d9d19ade318b 0x127b830 h43 (by decide +kernel)
  have h45 : Nat.Prime 0xe09d0ad1ed55f53f0da6e4a5ce26264b0359ae6dff585382d317fd4879b3aa9f8a6e34dffa844627d85a2f09fd790afc761dc49da7ed7ffd32f4924e4769ed8ed8905799deb5444c6ec84d5dd739a09ab73c924a25e8f74b3c9958be1362a41c27ea658b3ebeab76d9ac0169a1cebf69f5bec4b37 := A283Jac.step 5 0 0x3b123a18118dae2ab47d02d76eb6cb95c78aeef9fcda767860918fed99c95ec86f1c1a7af758f122f7c5bffd5819d3a42c9ec57ee031fa06497b8760ee6046f4795d183a6718e9affab7890888828580c8f4592bde4fb4e0fec620100fa493b9a7d02fb04872c72c7272890fa24f1ac50ed1fc1a3 0x109465bd h44 (by decide +kernel)
  have h46 : Nat.Prime 0x79efc17f29a1582c11d1b645e999c14ed015e4918a1e76c4f5848ae0c7b36fe081a8dbf45030e64883bd55e41be621c78d9d3b69fa647048b3c3b93555a4b39f25aaa0dc14c9a0b672414340711f181ac9ed1c84864e1df4f449a26aa4534ad26063dfa0e13318d89e6c8dffb4ffbc213273bd896b2a82e0b053 := A283Jac.step 1 0 0x2aba1d9b102f1fcd5920cb2bc4a20201a10c4ba8ebba59c37e3928368910b87d83b9f1ac65d576c2ab898f0bb6e001942b55ff7e4524b3707e7e2ab18b70039d5467cfc96f690c9002e05292a05e70e05d0f61875cdedbb73d07e4cf2969f95775cccf7ece17d4ca8a5435c8544e7bc20540af0736051d2bf9a6 0x8af9b766d1f h45 (by decide +kernel)
  have h47 : Nat.Prime 0x4c35d8ef7a04d71b8b2311ebb20018d1420daedaf6530a3b1972d6cc7cd025ec51098978b21e8fed525655ae916fd51cb88245223c7ec62d705a53c15554df5c4dbe8c6b64d1c06a134fd6bc8cb7a1f6957ef4470fbd406e002e87c2f82ab9e33abf0f3bd0caa9d608a773909083e6c8e380fd3af360daf970dc5 := A283Jac.step 5 0 0x13653632ec10d57d867089dd047aab80263d66b11c34b9eed8c044988041ba0b940d46b0b8f914707339343243b848f5c528bdd76542dabbade40a9e785d7e51a1b97e55222636e827747bc9539b164877ec431044d4413e9bb7e45406dd563bb34f4e1a5c2dd03e6c9c142e11abb47fa405730f89151120340ff 10 h46 (by decide +kernel)
  exact A283Jac.step 1 0 0x36416e4503d001c7ba8d0c69ea1b10c561038a0cba989e82d531995019df59ba02818fbac1b57231431a04721e969f5666f61fb751e6b8f498419079a9e0098c1ad47b2c9d0371b233ceaaa26775cea75749245c82b23c521d98086186650f43c8ae6ff9fb50950b97a81eb0b246205e82b6ad6fae4e8a12a14dd594 9557 h47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness96 : Nat.Prime 0x5a4514b0ebc2bee66f5f0dc58d87d5cae6363320fea17c8cf8cb1ca2ea6f4012d405684abfecf355f67c5a434d298a40ec81ba83d2600c8898eeb87cb9aff40e2bc2b52dfcf8553f4027f8b6f19b71de3b789dafb6e603e485285462ba83191470a7742495a73a5a651fe67c8714ac29b001 := by
  have h1 : Nat.Prime 0x1bc805 := A283450Pock.pock_of _ 132 2 21 [(1061, 1), (13, 1)] ⟨base1061, base13, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x492b8f2b5 := A283450Pock.pock_of _ 0x2a24 2 35 [(0x1bc805, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x42e1d0dd973 := A283450Pock.pock_of _ 234 2 43 [(0x492b8f2b5, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xd57d7073ef3f2501bf1 := A283450Pock.pock_of _ 0x331293850 2 76 [(0x42e1d0dd973, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x60872ae398e68c5beac7e31ea7a9bbd := A283Jac.step 4 1 0xb1c306d51531c3dda3274d753dad2f 0x73bfa4051ae8 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x16fd09fd9e409fcbb684ca42dbac3d844c170e49675 := A283Jac.step 3 1 2 0x3cf7988e40a8 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x85ce33f6c2ee0619a90c4982793c75d87bdb8d47904101 := A283Jac.step 0 1 0x2ee62a2f94e533fdf1ef957034757b473fd480caf1577e 0x5d21 h6 (by decide +kernel)
  have h8 : Nat.Prime 0xbfed1f055df506f110457fab92b9f06b1947b58600919824e9cc9ff1 := A283Jac.step 1 0 0x4dcaa56781e4e6a3d98352d09984494fbc39f1ef5d5c77312b7ae15e 0x16f32b826c0 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x1057648028fbf8d34e6eaadacfc22cd7f62e36680da7dbad32d71433ef17 := A283Jac.step 3 2 0x3b37415cdcb39339bf7f12481667534c34bd38011c93464bb38b3a4b55f 5580 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x12d69fa9b702cb05ac48993132ee0bad843b60ec492f956e10cada11fb860c7d42613b579 := A283Jac.step 0 1 0xfcbd9e64c61699309d556d060519deeef2fb90cabd177c9b0b4c7bf6e2734b7a27b8c7a 0x1271e098fd2240 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x5660b7f65d747e85f304a0eae6561ceb8bdf84609584720287456377a3450d5e676914b8e82f := A283Jac.step 0 1 0x83fd3772f753b37cda63af5ad1fadb6a8ebb42e39ddbc4b0e6150c66b4314a28a4e2d6e7a03 0x495d h10 (by decide +kernel)
  have h12 : Nat.Prime 0x66907dcf873dc80f9aebd9f68b19f5fceba89a17215015a60954e7381c5b8130ba829214cde539dd := A283Jac.step 4 2 0x25b0792db6288db42f5c4f038408388312c6036f4f1cbecc1871195a474adb69d6c97a8c68aed77b 0x12ff9 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x6a6a907c4843b927160bbff93d6d009da7bf58384d1c6b35e13f76cde6f5608e88472bdad06d7ccbce9727 := A283Jac.step 3 0 0x82d4175529257d018d550a4eb0acd9ebb5f87de874711af059159127ef0b3e522b6acc829e8896d3bfbd2 0x1099d3b h12 (by decide +kernel)
  have h14 : Nat.Prime 0x13ebf02f881820910adcfa7566473aab9e899e057c9c08772183987d8867de36a463c2f14d952d8ce1913eefc79f := A283Jac.step 3 1 0x28d7f570517e16f5f648de907d03784c1f43b539736e09ed5ded2c93c4c4d6838380f329032a3e9468ae7ea8684 0x2feca7 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xb413981ce664778092fdf244ec00a3aa07135cd1009c3bd45c24017d5fa4f7980d01304df55bf4969b2edb9e5976f177 := A283Jac.step 0 3 0x441b29703a5591ea23e9e3212fe3afdd25f4c059b6545b86840b57fa35e727c843e02c7622f484c499318a896739e2e4 0x90a0c h14 (by decide +kernel)
  have h16 : Nat.Prime 0x2c695296448a932157881536a216fabf2eaf237c2c87f43cb0ddaa0493d8d4b60e090df00911ed7b075b99569ac1fd9362dee7b34a41 := A283Jac.step 5 4 0x148d6beb6ee23246bd881067c2012047ea157ed40ed7e3b78059e4b9e7647fdbe3a47a5c41f12ab0007dde7706a0eacf998778c3813a 0x3f22d49a915c h15 (by decide +kernel)
  have h17 : Nat.Prime 0x33ee3226e1b4a047656de1282fd218405bca00096581f36cfd224c1a5e1bf9a6bff15c1d29be6d01c3f104362d2a0151f51069b85c49afa7e9 := A283Jac.step 5 0 0x285f11394d6365115a17f0d25bd13a0dc654d13ba74b33a381d466de509f9d87ac66d7b263bfa6a2fba86c1df8e563f3a92a8886112ccd6f1 0x12b5784 h16 (by decide +kernel)
  have h18 : Nat.Prime 0xcfb8c89b86d2811d95b784a0bf4861016f2800259607cdb3f4893069909e492ea6a56a307e048721dbdc96f48eea5c9948692f23eaa2785345 := A283Jac.step 1 4 0x5e15d398108c0b84b82f3cc3897769bb270142a29ec90c154c40616550c4de8d64d430c08ec829971a71ce0a89a314a728c191dab2d29c2b0e 4 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x7ac9a3a2fe974d4b58a65ccd1fb3cdd234210d37a7863f5f00feebcc7908fdd91bfd001d19ec67a568a638fd05532822a1ae1b726e3671ad8cb684c14a2dad := A283Jac.step 8 1 3 0x97535e27e3ca h18 (by decide +kernel)
  have h20 : Nat.Prime 0x2c4f70529da9a5c935df037ed81deed11856b224feaee5b202c40e43d108c91aa39c2f9db028ecedc7c1ceba92362c61919fe4b433c75048f983840cce6e3b524f7 := A283Jac.step 0 1 0x130c91db3e43b89c3158788aabae2cde0e766abf83573bdff746f296ab099e9bf287e150e0d3d8559be3a61fef1c192a8001c4e6c210b45c6d3866978889a1ec5ff 0x5c61f h19 (by decide +kernel)
  have h21 : Nat.Prime 0x256c702862c233cfd9488067b62352672ec3667035e7fd9d56b435b7b119135269dd81a40acb933d116a512e1455f422a323cc457c657903d5e67ef3061305a39e315a1badad7 := A283Jac.step 5 1 0x383ca40c4f0f48d34b8c0a34725e92359abb59a7c870afd81dbede2e58d568de98696aec2c3c64cfe62980d3562ce0b660d528697631f9683b3246e4665feb59ae84a6bee5e0 0xd836601277 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x58e29056fba7ee5d0ebb21f1d369deac4fe25aa24d1873ad9d395e81bca1659342aef8f42270d3b5e3c30cefebfd82dd8f4bb6273455e926dd97c29a7149d5fd804c3bf3f776a0905 := A283Jac.step 2 0 0xfa71d361b7fa45ae1db64b6cc575f5a1e43e81715c19392a199f1324785bcf8fe9f0d19725897110b0106b5ec4abf66af88e8a6ac137c430640506c873a45bb0fa577f8be17a9b0 0x26007 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x34666a9b7c9f13f0727912a9ddc23999e036f61e469210e2e1fe34f96cd113fd4fe2a6091edb6bf85e116f9ec6042fba869c50d2a34e784b97292fae7233be6950c426a807fa90aa0e1014d := A283Jac.step 8 2 0x47a1666c9b249648ea0aebf6765f9d99b9b657144bd988c7369f5224805d7d80573b2be18019b94667a09a38efeb5255be075cd1ec8b33c014091220ad368ed240d385da5c62de048b41ea 0x96eb34 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x9ccab47d442659704f72d4ef9cdf7d8d34e4ccb34acee6bd75523d0015d161d54e04d0aa99dff45bfc191b5cbccc405ecdc7a7f91f3e0106db66ed330ec091d9181b34adfafc515d89db1ac738df := A283Jac.step 0 1 0x5331bb2be1b78c58c45cf74cd97a58e0fac69ab84954b915efdd08cf1f8c8f8ab678662f8122ee9890fcd9e0e1c4f9db4777635c5dec0a8a1103ae799c745e55efb46ae0e771c306a69a37fd091 0x2fe014 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x50decae1226836762c38557bbf76c7823b428ba53e8d70c375ea0765adbf35e5ca14f60387f0b8affe5a534663aa09605501cd4d2f76aa13f5aa91889f955e8289811e83bd60580cf4072b029fef9bd5963 := A283Jac.step 1 2 0x10952deea387af2fe37667b499c315add23401f48927a7d6a2f8e5520a85d18a4afd2013c8f8dab4a0b1c67a9e398594f2c5765770e1ab633f710577584cb55bfbeb7b91eb53764efdd7514ae7a3599c197 0x840a3de h24 (by decide +kernel)
  have h26 : Nat.Prime 0x7d5d2eae3a0f5e94f6929ffbe211084c910f2b6bfbd4d052f014f6d18df40e742460b851ff4698bccaa2f36a169eeebea41978e4f62d52fb8c73d9cdba167be6fb5fcf5b2ddd47f0ee922d4b1b6ecb361a65f7b := A283Jac.step 1 3 0x608977608e1671cade793a9be30381bced784d5bd696e9251aec9bb58cc538a251a5013473bd098d7053a752ce17e74109567be6fbff405ff1e6954ae6ffbcb03a7f10337fbc193bac35389734701510e1cab4 0x18cd9 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xc2792d0a05d11798d500346d9d10abffc686a83be30881aaa8ae8561d35538ebeaee89ee332063afddd817e5770009ae2531ec137bc9480e5930daba210879c695ca308e16ff4eeb7c96e8f5f79756ae474898f82b := A283Jac.step 1 0 0x4fa9871c29e34ae1bb4654da50760d38d2684aa2b454f793c3cc81fcfb3f3ed3abf24a45d4fd7f99a03149effe51f6237cb06586a1f75baabb539effcaf6cec8c49e6c9bd6d0c06871e899fc83854269e67cd81740 6354 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x11429c04c80b26bbcdd07207932499b58454b39ab8b1c09fcfe91a79384dade69d72d944a2eef3659bd818d195a6fff9f9ed0e080c4f7aa9d6a723c3ba8af166905e0bce4dc9dc3ba8f17260a03681999f9d5e094f460b090e9 := A283Jac.step 0 1 0x1389003c64c7b4f326fc31e6bfc087661b38ff13256082db2c12be23629cfb152c988f42b440b803d0ca462e3a7ba2f73bb4edd4db26c589bea957890d72c5688276930bab4e6080cc1f6de2ce566e566cdd1c249f4753d66b 0x16b88cec0 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x766ef1f59af4ec2dc310987e53b7b2a68e5b0545d3f0c4bd5326f443e6c29a1017396e2b4291e2a0a321ff0410825c0f4e267f46c4d0f21c46841dddba0e104db86ee0e6758f7f5899bde8ae9d33b5e83ddcf3f7320e44c862b03e7 := A283Jac.step 1 0 0x2f956d918ad10e73d43510d425a8773a7ee5419f3d22149d5bab884dd7a28f1987c4bd3895b7d5a53f45af4dce6687ea73591fb4ec04f55edf1e0e55dc6bba0b0cfd7ca7ae51fe09b2c5b6ddfadfeda6e82cef2798be5513122f509 0x6dc95 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x766ef1f59af4ec2dc310987e53b7b2a68e5b0545d3f0c4bd5326f443e6c29a1017396e2b4291e2a0a321ff041082ccb069639025444c27eee13c5f550a406ed8f029f9500001abde1e385a2ddd694466660f4b96b90d27a68a94fc63 := A283Jac.step 1 4 0x2f154f193e503eecc0e9cb98aaa0a3c4676fdfbd84e710ab7025501fd8ca3a7466f361732bff0a578fe89d30b44b4943d27e0399fcc1d83049254e14ab0e557fca423cc9bf5d3339be52fe7b3cfa154e74c9a2e15eb4494ea0223269 16 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x1425e43431263fbf87cf9eed1b977e1b76d35f7e0e50386f2e479a4c127554fd75d4e49208261da1147fe4337b34f2ee0cab3e2ed29b5755407056f019c7ea61c7c9f22108cf52ac0ec3f7836e06d4d123035487e6280a91738634d1c0e6035b09f := A283Jac.step 1 0 0x8f69087d7ff90771110e49bbb86b96ab4da8ec7e3609177b7ae5180f3113fdb16cd6baf26d0f36cbba3723356e7e4f2d8e7167f25fea532d1751126f260cb5d90689c34c90986c79776d0dbc94368e9266aac56522c084b79cd269f3e7a3ac5b8c 0x2b8d0df4561 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x8d093d6d580bbe3cb6ad587bc12472c03fc79c7264318b0a43f53814813552ee38d23ffe390acf678f7f3d685e72a48259c2aa89b4ef376f7d55d6fdf98838a0314abe5779eb8c5beb6d002240b6149e3ca1eb162fc937e77d1e96eb6729290f59f9 := A283Jac.step 0 1 0x1ef53276b8b09781dd54ce5491cbb71c77cb2fd694a68a1afbbc210016d8d642bf6c633f91496417d1e72e3e694a4c89f9e4b32da24893d45f93bd12652bd5aec20c28ee437e11f4cb1a7fbf590670a886c8e715a3822e6278e8943530507f49a170 112 h31 (by decide +kernel)
  have h33 : Nat.Prime 0xb962a53e3a3b6f8ece1edaceab6068d5b3d5e1245cb31f42fe53d436f3d6978221b05d1da9fab59fa01ec037b025b13d56ff9b4f876dad651d67234318a7224aa34741bbf5d46c3ea4983dd3e7f5a2ad33ae0646a14997b6aaa67919d3e28f8c8a2e2b5 := A283Jac.step 4 1 0x9f046b55332e0457d8f467b4cbe378dbc7c774aec452ca62119e9b776a30ec58ff16b483072f22649f0ebaa5939a28dd6afa5062c2f6302487cf94b9e9284a1d5a2e85323e448169590640d1a3b2752442e74bcd91a34cbc1431aa5a1f9894cf4790b3 5384 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x8c20c9492e42270de05b208211580a9df043dd82dd35c0d4427f5b3b5d85a75b73f8f0124918aa42dd26de68d7dc2d9d8e7f87f1cc444b0ca78f3021f9efa4b0acc4aeabefefa66adc0def891fbc5d4ef13c2d1d952346f1e8628168436bd05b1f01642dad7 := A283Jac.step 0 2 0x3383a814c67ec05eb0e5f7bca996a16b76eba5d62589ecf2ce616bd93e86dff9d02b4d47a7b5f60fd79be255fa31e4d81c28ad46a58c0607252ae63c7c880a10fdaa638b710015d84a2b0ee6ae6118f55375cabcb0c9e2ebe1886e59975d00b485ed31f029f 0xc181 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x24201566e9b9e22b646d3f0ff2e775649b95894402f8a4929b14a4502abbe53bf900a107dcddfcc96fce7c783b0da708d5322088fe92ea4a7c1a1b0b732383b8f29c54af3963d5bd70764370104a10b67e6a2dafb3a97ba3cd238080ff13feb46b1f239ce325593da3cdcd := A283Jac.step 2 0 0xc4d45f1d63083df68166b549db15e28e7be5f51ee9fa1811a6a8ea159331b12d2718d4e2fff814b4af212f0df6ef456bb93f9882cea07171da10d8378a357c7c03a84c798871fb6cbc9296d44a434ace1097ce9946411d2f8017fbaff04ca7f13a4af41b26a0da64a6724 0x41ff535f5e6 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x3c65a3c80ec2c6208be6a56eaa1af844341e017db4f7b3251b4682b607722340444d0d39254322a0c6ed381902bad342c46fce65099e03dd94649bfa439482738492363ec75e5cba270b3494bf8a217abb415726b4b890f3bd1b7ed30cc39e32aad2365a9e68f8a9be3c6c3f := A283Jac.step 7 0 0x14ad1a330c19a4eefca92da515d70af23aec3bcf76995007f204b7757b5d92185b9600a307560221abdaac4040e01f859cc5ba7137d8f1c0a5718989a1b157da43f5e43a57ac07abc3ad69e5ffd21d4ea9cf14102b498baa402d266679050fc3806811f0b9b889159c5d330b 428 h35 (by decide +kernel)
  have h37 : Nat.Prime 0xf831ad0a1ca8662dbee7cfd2c306d438462b4e2093a9e42c7c15c124069908dc18aca256d51fe24cb176d286c737bc265f3b74273385625be540d72ccc9ab69b569f6ad4aaa4491ba5f5cd760317aaa76db21b972fd1fc07fe7602821a3e293c36707b36d5f4015d4c8d28621b := A283Jac.step 2 2 0x22de0a485cfc981f15d4a25d3dde7d89a6c35b3c82b1b0c51f85c36363ee08b4c9c2f0264be16eaab1fbea9ac29950c3ff4ce7107514edc747265ed2f4e7d62e2898432c9ce7e80587f3d9e0acda8b8c7b4c870276e185fc754c92238eb0decf91b02ee8cdc1576c7b9c73830f 1052 h36 (by decide +kernel)
  have h38 : Nat.Prime 0xa00b876f3ee40a9884640aec0e24fbb1b4266d82837c1bcbbbf946b20735a77dae34b5343a710dfd18a909282b3f558665e58e69c5c9e53b596621a395037901c84c2aab188e2d44c0d4871d74f3a37e1f70ab2d05a144f4660b500df6ba47d1e42ad7c48caa96bb7872e232ea15f69 := A283Jac.step 5 0 0x4a83277c04402f88248aa91ee0aec39ed251a3e32fdaf8da75e7c726eaa511ff07e70a929ceaccf5e5e814bd3373fa4d8638ea2ea646a971cfbe0b59540e59ed949ca1922c351c6cd2a1de0ee3c6abda0505dff2e96ef53471d1fffab31ad90da5862c241ba25e4f69d17b6b84fa79b 0xa5142 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x24429caf343faa668dfeaa797b34610642d0b4cf91ca1e4c28967a0455a227f27977f10dd53d9d2b57964c1319cc596073160243f6cfbdef9e4cee38e802eeea0f0491ef4e15db369cc488d23576947f8cb8184466b1bde5e2d13888cb4e7e777c14b9b0138fe4b4b1f647e669e530261 := A283Jac.step 10 1 0xb45602efdf62a6eab3c85eeacbfd6383bca7e2434f05765fa8f8fe1a9eac9adfbe787d7928a097c1719eb5ffd9f5cb201007291139e3effe6764a1d6456063aeec5ac9ea34c5a5655bb0669a20a76c0d6fc9dda3dcda679969d0022ba4425a1b183a32cfa69daa15000cda7cae83c9df 58 h38 (by decide +kernel)
  exact A283Jac.step 1 0 0xe8adc50cd8e87f71a36498c6c406da1eff69035beb0b419a8027921960f62b3231813a938ca203b583071adef40b0755f10ba76cdbc3817d58bc87f9e5672181dc86b3a46ab5aeb66669584132c27ae567aa5f217c54bdcc4c5e29466715ce85862faccb48f8d66daf9ab782d5723d7965b 0x27d5 h39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness97 : Nat.Prime 0x50f7344030e0c688feb6f62607f8acd8bfedfc757f3215c933d0659d7946f5c512123ffaeefc47924c4862fdf16662d31db01ccd3d649f83464f126d49f2a08d1723afd6067840013d156e0c08a4fda314745f712529666aa16c42eb40e5f0a94969f2eddbef85f9b88c88790cc152e172ee1d11484e9992930833774c4a7f549348dd132c92a5b88524f0f2b3c453 := by
  have h1 : Nat.Prime 0xac15ada6d89 := A283450Pock.pock_of _ 7224 2 44 [(0x12dc1, 1), (0x52c7, 1)] ⟨base77249, base21191, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x8bb5e6221ecda20aa53 := A283450Pock.pock_of _ 0xcfd6c542 2 76 [(0xac15ada6d89, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0xdcd84424bc1f2050cfe996e33b := A283450Pock.pock_of _ 0x194aac9e 2 104 [(0x8bb5e6221ecda20aa53, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x90e27e86948db097bd15735eb1013b1 := A283Jac.step 0 2 0x23703dbe0ed977f767033d501104c15 0xa7f2c h3 (by decide +kernel)
  have h5 : Nat.Prime 0x121c4fd0d291b612f3ad85066a40cf9eff := A283Jac.step 3 1 0x8d1039145e57f079db4636e55b5c851af 512 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x2c25028d01432bce2f95a4b3da8bb6f2777 := A283Jac.step 0 4 0x7377cf04b73f2d2ff7f3fa28f705cf57ee 39 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x902f23a6c44f86d41d8dc5500fea97ac1b9e4c3165 := A283Jac.step 0 3 0x61f1a750a0b61fcc2c090e43888b20639fdf72982 0x34424691 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x2215fe5ee3d156a7acbe7715cd5a602c0769d3495b6740cac93 := A283Jac.step 2 4 0xd2e9a1fd2a46bceb1f791ba585621b7cee618f046215edf7b0 0x3c8510e93 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x2a9b7df69cc5ac5197ee14db40066340b4bb261620b0cf5c5c33 := A283Jac.step 1 5 0x233be2437279216239b8b1a26b270c99ea1ccd3e99b9fe856bf 20 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x21a9e2bd6ebca8e5e65105bffb1d95420f33b290441057cec3fe7142b := A283Jac.step 0 4 0x84496cc25e5ff5dbbecf79cab1e33abac538a04cff7687d9ac5c209d 0xca434 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x1f12418644c8b66a5bd4053e8082412dc40d1553312093aeffe2c17e9c20e59af := A283Jac.step 1 0 0x85910c523a780d5e23076b3055c0774cba158abb7cdb7cd5dadb5f8577301b26 0xec495411 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x1f12418644c8b66a5bd4053e8082412dc8fc752d1d9299a4a20c995f86ed91ff9d := A283Jac.step 2 2 0x21c33f53b07d9f4552dce331bff553f4ec0e1bd80be0388de6ab2e6b695e1f0f1 16 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x47da37867f1025d5f45a4c20892d36b9e06c0598bb4d933ff9bd48eb36bd941f97d9 := A283Jac.step 1 3 0x13700dba2c3dad551ac0b792910283ca8c9eed88bb31899d07fdac96405509d53cef 592 h12 (by decide +kernel)
  have h14 : Nat.Prime 0xa628a06705d5577ec510d00b3d388e8dd75b55df2fc27ae6ca1cae9dd4e2e2448ba5d := A283Jac.step 1 0 0x29a71bdb63c1f9e73e9666bb60be2bd3988df716ccb2edaa4afa815df51d6969beedd 37 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xa6522a8f1f96ccd4a4c2143f4007dcb17ad0e824b7c93a62092ad317ef2d45f6af9ae8721 := A283Jac.step 1 3 0x2752b1890e306ee54c9871e517b1493630c6a05d9ec61694d675e1baf78df2b254969df8f 0x10040 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x1fd5ba25650bdd34b38925e01b41813df881fc7c317d9bcd3ef9c889bdd82b7cab322d21ab83 := A283Jac.step 1 0 0x63d14f22fe0fafc86f5799f79a44b1af39b94243823858c9abfdede0d77b3cd0d7bd156091 784 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x119a3b2e025512057671c4ccfe97dba3a180ddeae0ff9c36c6f60999c44480a5324daacbf9183e15646bd := A283Jac.step 0 1 0x351444b899ab893486289586b0e80844ea3c23bfc1db40d7b51008c76c3e0b6889efb12a707bce2e2e59 0x8d8cd7495 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x7cc54150ecaa2de05683059fa8f239ec07eb67813bdde2f5f3310410712338911de9ece9d10e563fab3163f685 := A283Jac.step 4 0 0x3039bf8c019e25b4b0fce902258dc3e3d9b482a75eeac95718313205b53052ec432af7ef7ff7dca18caffbee9 0x716970 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x5a6602349b97c440fb6de9810f2d8f4b2c34e3fbb7d9e0b1b29b0b8f63c3dbc850528ada7116f14e8b010c57d2a71d := A283Jac.step 6 1 0x1c55bebf487c6c96f63dbf8d15a7665c159fcde71d6c1654bbd5085913d35110d26db1f529ac978533e061c9e49c2b 0xb97a h18 (by decide +kernel)
  have h20 : Nat.Prime 0x7f18e51471dce3ca369c55353eec67c40246fc043299df3d89794ba910839ddf29ad80198257c2657ac1785c6c539bc3693d := A283Jac.step 0 3 0x1c7aae66941bbf8a1ac3b67f3871a40f5f44275940e9788fe20c04b7bb8ecd8ba9e9a166bf8dffb89ac7987b0709e6b6761f 0x167ed70 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x5f52abcf5565aad7a8f53fe7ef314dd301b53d0325f3676e26f18632c93a1dac9cb63d4734460a135fa18ad2250888c7eb375 := A283Jac.step 0 3 0x5423cd854741dc197d33d85a30462115051ff907293c06cb827593a9f6f799a57d1729286692fce61b37f73286cffc4caf1d 12 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x71a7134284d55a0843c12c0196cafc200f40a81d77530427184572ace7557aa819f0a1966cdd5b28e29b53f37958574e5f17ef4361c3 := A283Jac.step 0 1 0x230540803cbad492fe5d635cfb77854a69b45eb19d2c214481e6be5804bb51502f865c5970472460ce731614b0a24baf723535d453ce 0x13139f4d h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1cf6b5167d747bece4ac006eedf333e3c7b9d41f57cf17d62e646fda35e60ade93ae213941e66819a27c87985b6cb7d7697360c3ba36d6d83b := A283Jac.step 1 4 0x68e6ab136129783ea8b58fdaa7b4a375535e21dab9b44d45c00692f955cc00e7c20edb06ec64120b20edc469ea4f565153a69cf2162b5727c 0x413d76 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x3649085181ec6510746abbe3e8ec75be27e333292aa47e0e06fd707fbc477e21d5b9b4d9b1a264c4351d6aa8a354dd08768e84ea62933303673c657 := A283Jac.step 5 0 0x16323b58b289d894f5ca4be566456dbbca4e055b34d8e41ca7a177fb2971321197b19bc860f474759980ff9b0c6b91a6fd004ec3f00acd1fab6ad17 0x1dfcf0 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x7ce56919918e19e44bc35d3aac725681c0d2a3da1739db185cc8035b649a43bd8fede3a4ab40375779f67a12fade9aa54f54e77b8d70c54e2c333f76227dd := A283Jac.step 1 0 0x204d18889bcf47d38add5e9544277e4e95c3812910531e04e0c8607c7b81311dccb4adc7b1ae0f1a19aeeb9a536a677a8cb1acf1efb797e2ad6e579bf522e 0x24cfd12 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x2edae62da93c06339fdfb542b5d214e006db3dc87b5945032d64b370e33cac2904e14417ab4e45f6399d2241d358e8b4e433383f2bd6cea82a2dd17e24c96c4c964d := A283Jac.step 4 0 0xa66d94d656e033100763ff36471fe004bd2ac06eaa91dadeacb394eaae9d603e36554f4e2d233757a5e2c6c1ce83f762433bfb110f5a06ec7023538af63ecf653e5 0x6009fb8 h25 (by decide +kernel)
  have h27 : Nat.Prime 0x41ef5b8edb390e7e1f86eef36b1a2c0e2cc5fed621cbe404739dc81ee8553e080cf596b5155920e060768c7f9671a9322ac4dd1e73e103eb0f3d2937cdacb287c04f57e3 := A283Jac.step 2 4 0xf54a25afb2faaa5e0b0bfa8de7ee051c3dabf1fc01566a590ce5346237bd30ee49ca56cc5a6a7575bb95bf10cbd9b81ede225e24c7ffcfc809e9578cbbde563dd1a0284 0x1683f h26 (by decide +kernel)
  have h28 : Nat.Prime 0x317384ab246acade97a533369053a10aa1947f209958eb0356b656172e3fee8609b839bf6510b65e8c22fd5faf6fbf4b538e96e64fa33e365c8ecdb5923b87bace2156a171 := A283Jac.step 1 0 0x1836e8f4e65c944ab89341c21c8bf1821bdfe557e9b81cafb971b18ec69580a019d2d6ea3ea57cb4ab9de87196bb9f1db34c22d835401c70a0dff61b70b98d543287331428 192 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x55e8aaee40d7f6470a79e2243e6308b8b40c3589e5e6d4e660d7eb376d3cd8a3a34aa76b65862f21fbaaccfee449f3011e410d3fddd5341508a3ec5ff05f9bcc474202a7a7dff3 := A283Jac.step 2 2 0x93e7538404d918fbeed78d5091be6ade6604503578fce05c547b10eb06e8ecdc1e44bd82344baff6b42a5c1a81b5f90a6981927ac8bb4cbecfac5048e7a81b0239f75d4d90004 0x1bcbc h28 (by decide +kernel)
  have h30 : Nat.Prime 0xe589a8b495410605cffda838d6b09b4d81109f0c7244c0d78ac0e87817de92d5384b775323d50099727923b9b8a447f19dcce7d718de1e8c3d86be26f29d7ca144a223557e3542169 := A283Jac.step 0 1 0x44e7f79eca4d3b9f9c1a66e9fd9cf547094b71f9a16de05154060b81473414cac58696198efd0ee539a57b1943d14cec57c1fa9591e38585f68849502e89859d491cc310ca3e868a1 0x2ac0 h29 (by decide +kernel)
  have h31 : Nat.Prime 0x6cdfdab2c9fa91dc6028d08358307004cbb5a751a43fed904868baafccf1dea93591f70cd1b6672a5b477a00592bd453bb009043fdd2a6cd0d37df2222150eb78a11de4cdbcde83f1abc2f := A283Jac.step 0 1 0x3118eeeb82f4a425a6337cf06516626d346fbd92052c833a6dc98cbd49b622cbc3483a858f65cd51892b0a525ed22fd841908f11584af36c80f354bd1185f45f5df40b85aa56c686daabec 0x796d1 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x1a7bbb0d8dae31f262ff67663d1adfa37362ba4cccfb6eb3b7a82b0c2b7a3db1e0f52698bd1c92553c402539167d8bcd83e73e7910c0070cef14488c1bf4d93349b397a47d6e53a39916cc5f144f487bf := A283Jac.step 5 6 0x5532e3511df21dde05ce466a65bf647e69ea958824c95f199abee165e919a5de1929438a63e45c581a8f32c97ad778d77d331a91a9662d9922b30fc73990d749f21b541ff2e234bede5596d5e082d58c 0x3e4566dfa5a h31 (by decide +kernel)
  have h33 : Nat.Prime 0x2611dce37baa67cc6e4f24a2f7d6a17af5ddebce66a96f225801bde17e7fb8afb360677b8fd9125a8adaec01f2ea806a765fd5d1e7520fa723e69584a7605dd162c9f263b6b275f821fee735e09be79937 := A283Jac.step 3 1 0x12ab980208f832b091dacff948318aae937177d130b7a2d236bd8b4ddd30ef4b92b86e84628c643b725882d4bae9db07890ab7f8ad2f184759469edfdeade4ed29a6df8a1ef068e5e24f36d4d8fd061872 23 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x31853c53e7dca904eb7cf2a7fc62300cf1d1abbb7b8a658fac7a43fe518c233c8c54669bba1d5cdfc6a3e9271198c30809140ca7b00af4a897cd5f3dd711b7dedaf067f2b2e2fc5bcde2ce7e3cb188613dad := A283Jac.step 6 0 0x107fef0c0a6d1f5d2c256055997a2a86f6b5ff9f2a6799b6c26501df47cec504b93c98f361d716b188b678789f9b9ad55ae9587733770d6b81c499eeb6e937eac23285f4881a25e7a0418acd2021595cf8c6 333 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x41a0166e48530e1627c0047e052b3158a1af9e535c3d7978e2e35780e8bd6b8a7a1f4c061fdd639e5a360dd791831fee0a4ebb4f852d1f0e6928c775bcd365c94f7f3d9dfd7eb9600b47be93d93aa4908bbbd124db2501b := A283Jac.step 0 3 0x1e02b4265bc18f567357e192e3086d47a7e4af7803f81cff0604e2cf348c827f84d04ef8f4788e9deb9748a8762f09f33a70eb3380345f85a9d6fc2aa62eae367b9a777678ae521069746179f042fd7d02a2b744eb23405 0x153416b158ac h34 (by decide +kernel)
  have h36 : Nat.Prime 0x12f9387a339eacc4ab6f33e07e0f2f52e4b397fbb07d293fa1837bf195f21b5083dbae4d2d8c944c256b8ca7a3597b4e6a552bec290860c34aee919b16e922e191ebccf39cc0928d1b31004a4bb7e3e610c659ff940cdc8920a7 := A283Jac.step 3 3 0x31b8f257840d678c9120e40c292c194ffd5a2e6d772f46561a14a8667282a937553b1657c852fe4831dcc4b80a11ccc0c56618c676228cbbbdb5b76af18140b9f92999ae0b62633e06b7f1e580f5ea898f4e366c16848278f6c 0x4a03b h35 (by decide +kernel)
  have h37 : Nat.Prime 0x65f03d0f7407943635bbe6cd547a0e8eeefd78a49500f0820beddafd6e6e8d0cfcc75b13ef89f2891cb1735926e5ef26bd2d128b10d76859e4ead73bfc6549061119bf3b84925104a66ad62b5f30dfe1e510986185218c5683f5c2aac12f := A283Jac.step 3 1 0x123434926187b06ce4e91471d5f738b28910f200d185e11ef09db308120908506374b890a15e68c3ab1b2c2ce19450c45ceb73371b6debb75f73c6d36e9f8f64983f93dfbf90d465dc206d9ed44159b9b3d1ae4683e72a5b68fb657d8de1 0x55f673bf2 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x21265fdb467b76f2a0f95ace45b8b13bfb37ed7b85748e364a611976ea29735e7933d45e3ba59c1f1694b4c2bde64607ae3e40f15d5884f60457ed1098acffef40829b1b800598372e869e9448463c65f74b36a02327b5babc85fb379e608bd := A283Jac.step 4 0 0xaede5471b6ba182d09d1274b2bc796ae0b66e57393262ecdccd4cc87f7449afa1fe581b08f491bcc6269545866898c60bd418c93ff4ecc097bc077f1283e6bac2be7c946f36ff280b67995ff37e3cbb092a5cd43de17ab51a4fb56de64bac9 1332 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x103c5e17ff32544904e80721a161a9b9a3c8ac56ed8d6cbe1c47896c531731c8a94f0019cab82acab0b48fa2928ae83e62dde16f6c83492eb7ddce67009ec4d4d0a62eb9847cd8f4173474eae5a7ed4891541fb8fb1f75d1d35ef447432cb62ff2486fd := A283Jac.step 6 0 0x59af1f1717fda29bc2aec2e5bfbb9b961320da014b72f07bb64d10884fcda6bdae85a80ccf41808d320a3df0488f06292e1037120f14937ab2929e3157129a5661fa6d779d02e1f7bde8c14af43a12d56f4cb0fef26c6adeb7b1f47a9d8c7499ea0d8c 0x7d618910 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x460db8ade26894939f5f74e527667866b1a4173a82b33ab6b7dcd9fe98f4101a2226921b49236b02d738d3d021f3c1db4e6e01db3ad0dc24be6d517a93518f5e23ae9a53ac00f192d06faa2de43c53862b9888537177f64e78491875257fabe7359d16e9dff := A283Jac.step 0 2 0x1d2a4dc9f75d7310b8babc7b57d4524d99444e488b6546bbd3c011821b3e2095fbd6fd6ea54ed91900ae48283f667cf75777259c521d96c36b191d4aeecd49dd3681cb0c966b77ca91e8b8e1c9b9d11843e6c29e7abfdf9686fac02fa68a9fac6d04f2455ce 0x45094 h39 (by decide +kernel)
  have h41 : Nat.Prime 0x62e39e92757a60bbe3195fa2fa7e4635f703024a383fc101adcb6239c529863ae3f5327f445e5f2f228fd7ffeded77c6f3d689dfdf3630bddc8423abd7c36de078931da6a44d91a9cd2c328840aaacfe38fbfb5459046f0ef5563df90eb583eb06a1ff4cb9ff49 := A283Jac.step 5 1 0x11642b7c212ac21edd73aacf9349f8620d24936d1ef79e1dd6e54103fcd85aaf373dc2c28b9ea6498368a4ec26dabaea2d3261ffdcad6946b5cc18d1fd0025648e3369d97c1d13a136eab6f733b5e5399c051124cfe3e564a1dd01d1e6b7a76996993fada855d 5782 h40 (by decide +kernel)
  have h42 : Nat.Prime 0xc32d484508a59d5454e56065e76da20b1a9a8c5104acb4ab94485eca0d4748d1d3533dbe77ac52d543b2ef4d3c54a45b47dafaf737f6360e244f298e0a0ab8b20b006712a59c368d73ab23303ea44fc03462ae22a232a594b0f5e46283001e82c5cd984409079aca31 := A283Jac.step 11 2 0x33de7d72495ef93754c29990747caefa516d44b35159035dbaea86b1345462f3309170e7749f6ed3984365a42a28a00cbc51b90a1ccce0e98d8a727ab9bb89feda20dfd96c57062657207cfb40e560b3a843f217bb01533d0211047a9ebac558ca0d6359cb959912ee 0x1f944 h41 (by decide +kernel)
  have h43 : Nat.Prime 0x8bce8fa47311a192484fcdecfea627f2b42e744288b935ea675756e5fb42efc94cbfc05a4ef90fd5835e4c29f317213ae2987b84d6038a1f19108bc16ed5b5c508757a30793dbe5bea1632421af6f1c6efc070a3d1946eb5131587f041ba7eb53d812f5171317b729ec3b := A283Jac.step 1 0 0x3e2c9f4dfd9817a52b9f7af8cfbe741ecd1947209b20427cb6e5ab2b7786d950a0f92514c45a1e62e882bb74574c5c2993e800d15f890af867f244d265c48eb41340a6923680d11a56957667944b418e50ec427705d334bbdfa770e4ef2007cd5f7170894681f6ed9d12f 2934 h42 (by decide +kernel)
  have h44 : Nat.Prime 0xac7005ab14ecff082cb06e3d0f156fc599bc4be51022703fdcf5f96e28a7cf408869817f62e7b14798c78e70bd93c73c60fb925916f68d9375594d384666433f3b955a55b54ea94ab65d9c2eedd45bb9caf8ab61b956ce4522c5ce32a15d0a4253ccc00c8f532d488b56098f := A283Jac.step 0 1 0x4399bacb1d7f3cb844df7bb8f82abf06a6af2a9c1775680c54978bd229d17ab897867fd3b8441dd6de07c62b6e0da75934c4b88d1fd5d1cc5a83971c92651b2d445c23da62af908625b170dba08a88ac94b6b4e9d03b6f66dd232069ad2cf0419b5ec169c7596cba587cf1b9 5052 h43 (by decide +kernel)
  have h45 : Nat.Prime 0xe73ffa99fe8013c3a66e5ad6424a6f74aebb5487a0332f28a5029e108ae58b203aeffd7a255356ee54131e35913c3e2028cf5fb3199b8442c5df5718c8e53ffe8b59ed6a769fefdf8058397b08eff4ebd83db7af035308f3d04d615754242f7ceac9890c189f57039b07c34c951 := A283Jac.step 0 1 0x1da6417a000ea58f18d18fa8959257df6320a316eab2e3f1c26fef9abbfb7c0a64de74877bb74924b50bd1c0501c6989347c2b40a5c24d2f0b5b06f900d18bf3982801987f1a68ea49c44dee1c45d05574422cddc1044869688848d7aed25faf175c35ab74b860d09225e259ae2 5493 h44 (by decide +kernel)
  have h46 : Nat.Prime 0x2ad26a8a95edfc1ded0442cc9d8950810585d36229c127a4067021ce740f87797f862f13473e3f71adc50cb24838bda0c9a0da61934d62a88053bf12ebe72b6240e53e3e39ff37892b5b6f068175045f503bccf7dd5b4257cfdd4e386f9d2bd69bf792edafb9921429b8ebd1eb8e3f16b := A283Jac.step 1 0 0x1412770d36cf97bcf797df9b93c21e5a96019831f6d5fead07069dd0e5b6db006eb7568f7e9854a38ab29bf29625ba4aec0386bdfbed7035a5b75f0e7d2c1a9b89655b24459c0063d5e59f7fa7c07d38dbee2b50595c84f05ff98722dfa424f64b59a10304ac1e7a5909cf3a05d116bed 0x2f67b2 h45 (by decide +kernel)
  have h47 : Nat.Prime 0x6b65838cf94a9a1e01ebffe3bdb056f1705cc883e4b80e19f9b73b3230d107288b8f64d9fb8cf653ebb3867253fc4179d3b400f807f34c88f8d74de9a5f9da98bff4b4b938ccf1563a2c4eb79080a90991174b815a1c220abd7f902e263ec1df47335db62d0d944f24eca57db9bd9e6bc278db := A283Jac.step 1 6 0x1f90337c7804ec9773554adf63cfaa555e953f3df39e7006a79239669b5158cac4e0285ca2ab35b5fc6129943ad5870c5a2708f934fd22722473785807027cc2541308c05ee804b45e381af1442c0de0509542f94287876247386f157eb0100c2f57dc30b05b997a309ff43f87940a80ee5aaa 0x2820af h46 (by decide +kernel)
  have h48 : Nat.Prime 0x3194874ee3f4c36b9f9e8a5e043dc8578431b6b9f50a0303308885a1977da9f6cd1b9e5ab6b260368398f4facc010d6e00048c6af13f3b51976f58fe2ccaee57701f53b34eb4f9f48931434f72386431d6cf4abc6d6053b17d98f000ce518342494704e87a095a22ff83bc25b00f690d99749e51a8e9 := A283Jac.step 23 4 0x17d25c88ffcf8383823bc7359a4f69563dad0a2c1b4eecff54bcaa54b5d51dec9772de8379abd7d47dbb1e4d5facfda8ee80e615ca1f6a853dd41ee79238fad5651f40989701fb38c254707558de53932d7877645f156ecf8bab5ccf42fb43a57d8f3addb60a022ade3d0921875338e084fed23c20a5 0x762f0c h47 (by decide +kernel)
  have h49 : Nat.Prime 0xc6521d3b8fd30dae7e7a297810f7215e10c6dae7d4280c0cc22216865df6a7db346e796adac980da0e63d3eb300435b8001231abc4fced465dbd62bdb7b2eacaed8082b2f71646c1308ce18f4e29d462b95bedab54213def573d7486b134c28b68c85369f64ffbb5375cda46a568d97f4a559401dcf1 := A283Jac.step 2 0 0x5e01c732c1a689cbdfc6644ef291d36280a4ccbc7f93f8fd7083b2bfaec6c4b48e2f02ed756cb1aab6c253a386aced668b64af8b264443e5e406350be865887ddb25b04de7886b4444798bb51b0fc40f04578a0f099dc7787bb0492928d1ced51df4f09af31970acd580907418d95ad91dea06f71ac5 4 h48 (by decide +kernel)
  have h50 : Nat.Prime 0x3194874ee3f4c36b9f9e8a5e043dc8578431b6b9f50a0303308885a1977da9f6cd1b9e5ab6b260368398f4facc010d6e00048c6af13f3b51976f58b0ee3594aa7e835362f7d2aa00697e93671ce5012d5dc15ef9abe4bb4ec44e5569dc3003319ea5173f94b65d91c26633abdcb3c0db415c4bed5dce1 := A283Jac.step 1 1 0x12fde8cbe047176d5d6581c3aa9cb66e7a1c15cf162b88aa8fecc6c2c3a867e91e123751b745824a2f0465066968ccf4679ce7d0fc547545a2bbf888b55fbd13a45c6a5b76481c652db476b7a7b73464ca4b659380afb20bb3c1bffd86bc59a9507346c5e2a8448d11ae184e808dd79ce97ae789dcec6 4 h49 (by decide +kernel)
  have h51 : Nat.Prime 0xa29ebe769400f1e121e9d89adb276378f6af6c69718fc8701eb31161d8c4439a5026ac96d5768224af50dc93e695d516ee90ae3912c43f3cb3872414be2dd4b68912fcdcd14383f96586ff4da39e7f807337d83c382f54e16d4ade5cedd2fc3d34065042a5f439a111c5bb91865f5ef37665305e5eb6a8dc8a0318fc2799 := A283Jac.step 5 1 0x3b5a07a9879f0b72d420c79a868e8c1d37c65dc0704c5b0bbb33af9bd1d2a0a94cc8865ea13898fc24f0d263a3403e92fac77cbc1895c3df8d9b00f9628bd4c0c0ec2892b243cbdbfe1afae41f3cf8149bd1e084f88eab88759fefdcf3fed557a8454f6e37f034ce3c2e5a214d4d4461dcefff4801f80a798496764303a5 0x347aa3597ed03d9a h50 (by decide +kernel)
  have h52 : Nat.Prime 0x123e1877b9f687995050e8b3449f1323a511bdf96edd58fc8655c2187008d424ec80b37fa628a6e50a3b1517e39ad41272b16297171e4c5bd51f01ce59591c4a1b38a8de5677542a4819025a79d2ac2d37464085912b2bf597cea8793686c3642ca744aae0174c06f426303131c21fe60a092de687615bb12e30e28a46d5f49eaa43d := A283Jac.step 4 0 0x86289169dae5faaff7b059da26f29990f9810fcb231016f84638418690e2cfe84d583e032eb381650332b6d4be8f34e22e6de1bbcc5c4963b2548b9b1475575a9477bdbfcc056174d9176ee2760fed82a530ce6ce72ab9af407d85aa513b3891c51de3a7a1b16e666ef273f21c0ac47b0dcaa62748cfd66b133839906c9ce45d0168 0x1cb7c3740 h51 (by decide +kernel)
  have h53 : Nat.Prime 0x8eaef818fd7b5a2451e997925555ef6f211f051fbc90d8773ac5249869d3f9a11d61009104af809e38d54cd2c53675bb1b5b6ba5cdb47cce1aaae17cfea2a2ad19a981387a59f44337bae3e2e8f9061ab239c17a183f707551bb6986c3cf318c29d8d750bf3dbb7cbe7f5b00af44bb4b4a94b297c8d95421d105b1beb9f2cd7f94530b1ed5 := A283Jac.step 4 0 0x23aa5c65d1b678e8a163150d33b3ea620f6475aa3cd74c7e75ade31c75f72fda87aab88f9a9191480c1385c523e3999eea712a465f1b025c94da5bcdb203b8ce132861b60a203be33e1e600da842b26b5701c65862447e6177982a34ed71f980c006c7db2745dd03728f10ed7bf575b629dc6a3ada3f614efd1baf9c7800be4d291866acf3 0x7d24b4 h52 (by decide +kernel)
  have h54 : Nat.Prime 0x518403eb3ee8b5ba99f004c0f0d2ad5f2c1b19cc66997c3af5ca5aed370dc33044a9c7f3d97e47e9e49613f8b5fd21f89a1c159ae46a2a013b8a39fc89f5681206962fccfa76425e7db515b123e3bb175496683f3e8141c8c70ec1808d95d377d858753b7df98940620a057fbf396a0e4742d0f76e4be944a582fc17538736594b58891880ca2d := A283Jac.step 1 1 0x2dfa7a66073eb96ae04ad2c955e660ab8b2d0bbcfd1eb9d2c94490b90b8571462b928e693ef90d8f71132e09fa0320b590d3ec6db128214c28dd0e13cb7ce3348c3c9d7c275eafd5327f7e32b9ad5f5dac870c457da9cd7aa6b72bcdc7239552a58f80afc069fa8f33a421af93c2ecdc8521352324f5dd06dc836353d678399db28b895fd1d0a 0x9241 h53 (by decide +kernel)
  have h55 : Nat.Prime 0x6a5a3d1cec139d1974d72633ba32de322b8b5ba8addc4014ecae02a17dd3f4a8f99582e025c2c1d3283bce0e7d7042525910a430160282cd9bae57a77bfe2dc78497f25e97ccc3c28be916284d5a26633a95c8a51b60e5d9aafc715bb6f49c849f391a1ffeea88fdc7cc733b31242b1a819369059d7b27ed8f1ab0d2a33e7e194fb46d31ab0360ab := A283Jac.step 1 0 0x20a8b44c03f95454b032ed0769a9da5c27cac9329b89a851d957982ed1b90c52228c7ae425bf8162e1b3956fbc1166e9b46e749c14629b6070b3f08d14e7479897e114f6b1894b5364464b0d24e9bf23d75ad8667b954703936e50501d0fb3d22b0761096cef1bdb42f05e76cd82ebcdf2dd2463441ec873b4b4bcbd2b4f8564731805affa280021 334 h54 (by decide +kernel)
  have h56 : Nat.Prime 0x110873c9a1cf242913b6751e48d2259608f951ae03d8464359e7de6bdd26f22f0ff8f1f5e60c310ad17194005216fa9f3043aa4bb38666f2edeeec09d2dbb554f43c55d1269c6d3b37e65cc44db3fb827613e021c2e8da35d10734fe26f6dda19a5f98fa7464e773c7bc6f144cbd5ba1abfe55ca67f8ede297189e21a6b70c4c5f322e5ad089a68f59 := A283Jac.step 5 1 0xb906028979bd209d93f0bf256803fd9b3e32dbef7a9748b504bf72fc419351dc406b2a265d3b877b899f79cd2f550a72a1f0181472dbe5c57fd9bf0a30d75a5a134ec244e361d6bdfe46c51af872a0b2261bc9250698a429f68bbcd5c2c01b96684df8c890f4a6aaa2b51957e91ed81ef4d4cc939451aa341087391123441a8ba454e2cc07b0bda6 41 h55 (by decide +kernel)
  have h57 : Nat.Prime 0x1a70110fbc5e4b46db0245ed1246c046c681f4650f692baf69bc361412b3e7c2f63a343d0a1e21d1bade2ac5dbe2bd010478333357f70f83ae77dc389588b1d0078e43dd6560bc15fbe1698e48adbde05e819a72c238add9087046b6d79ddbb66289defbae3f9928be364cf98d77c3c197750f01e7f4a4596b5717134bc7af9c21dbb059de768d6a2478ba57b1173 := A283Jac.step 1 0 0x3be29aa1e09cd6b8ef5c9269b9aa037c69d4cba3fae57d15bbff5c6e0792ee0c6cc5afd3e51e9fe4ee58f8b5386a4e12ed767e8f95fd4c0cd7738ae700cca24106f898e342ae894bfd86b77ea889a4253d82215575bfe3e55047ea7ef22e97642c62809c877b9f42729875524e49052936e696108354116b22d224939ab8f7f5b7f58aadf27ffa0aef62953809f0 0x18d598fb5738 h56 (by decide +kernel)
  exact A283Jac.step 2 0 0x5f005d8a75e54b5d6da881b2fd1ef77d103bad3d5d5302a169dfcd87447071d968a8490da9e36816e3d604b8778d4928c68ea8c2151ba0cafeb387a56bc1bd746c0cf0f183362ca76bacf2b3209d12d4b60bba07bf789e308c941aef8985e4951ad4841386bc6854d38ee04c47b935da9e58de4e3520be9798b7a7b358490c7a175398074e2636a984c37d6294769 49 h57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness98 : Nat.Prime 0x6e1140f6ff5b3fe9b32f01108ae69f7baa8f9a54e4e11e269d2324408b7c46148a8cbbc5053cca6684381458fe2bbe66c94c1423fab51ce718ab6f7fd0852f1ec1901785d7a2024daff10c2d4370ef16ea1ef48c9cc7e6fe2256868de5e0df27210ccb633d771fb4fe2bd53cb66b765264caa32f267bf039b51f130b26140983edec6f489d933f0683755a802f97e397b26a2c23b0f9661 := by
  have h1 : Nat.Prime 0x263015 := A283450Pock.pock_of _ 1012 2 22 [(2473, 1)] ⟨base2473, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x169219 := A283450Pock.pock_of _ 264 3 21 [(431, 1), (13, 1)] ⟨base431, base13, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x73f5e32597908dd5d := A283450Pock.pock_of _ 0x2270fcc 2 67 [(0x263015, 1), (0x169219, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xe7b043fbbdb673dcd66663 := A283450Pock.pock_of _ 0x1ff7ca 2 88 [(0x73f5e32597908dd5d, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x49048348ecf02d957f3781a416f901 := A283450Pock.pock_of _ 0x50adf300 2 119 [(0xe7b043fbbdb673dcd66663, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x1887841a7f98af50abdfafde07e3f8eb := A283Jac.step 2 2 0x32908f28bba167f18ff8ef92ff612a4 86 h5 (by decide +kernel)
  have h7 : Nat.Prime 0x42a71c24a3947be92f2dc30b11db9ec34c651 := A283Jac.step 0 1 0x19b0b2204c121c04d33bd2ff9bb56b18ad13a 0x2b79eb h6 (by decide +kernel)
  have h8 : Nat.Prime 0x9ecf7e3b38a4621c9454d1b4f9f6ae4abdaed4275789e3d9ff := A283Jac.step 1 0 0x3d0c715182d9bc00eaadb8915f413800cccc11cba10de86068 0x261f5a2aa71e65 h7 (by decide +kernel)
  have h9 : Nat.Prime 0x7777267485a46a79f17a0e0a01e2426f328541739bb67e7a28a3298652a99f := A283Jac.step 5 0 0xb5a1cbaf4c12b98667305453dfd6b0d353d66d90aa9507b8504196321a9ee 0xc0938ba794b8 h8 (by decide +kernel)
  have h10 : Nat.Prime 0x50bf9692fe653c7a6f62961a980ead8d2dfb15336900ffe6525b33d2954fc82dbde0c237b := A283Jac.step 2 3 0xcf4dd6319adacbf96935c26741e532e04a9b0d38900646cd85ecb7ffaf2d84d4250e5be2 0xad08b7febc0 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x7eec6549a4e65883e2bc5238652a72437d5a3d05ad39b40e9610a4cd23701fb9ad9310125774d := A283Jac.step 0 1 0x511f02148ccdcb061dbedf20837d3a0c217316b9fdfbf764a763a944a8b4b88cfe1323974bcd 0x19264 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x37807b62ae1dc220dbfbfdac2d2d09ab47269fc3456ee0ec892d320692fb23270cca5e2c74262e43b := A283Jac.step 2 4 0x16fe514aea10ece1b715caa049b1a0d2213a6526bee541547b96bac23ebd5c42fa29917b627b2074c 0x6ff2 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x5d4b96674611c19b6007bace75081eaaca5faab92aed4891104d6cee1979891b0148a0f3a0e545136c21f := A283Jac.step 5 0 0xc5de2a825ae79726a60b64017f07bcfa6850b7c3956454d1e5bd83ba8647aefe59b01eb85a02ce35c226 0x1ae52 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x2224df939c421417dde95c333a8f407f37effa9263f08ee78a94ee1b854a34964767d6165a54b85120155d7e23 := A283Jac.step 2 0 0x19fc1f88ea8a1854433c83a7312edf8c0e18897e14e3192705ab1ca1fad8ba1426b4131cd29dd6df77d474c01 0x5db0c h13 (by decide +kernel)
  have h15 : Nat.Prime 0x59f5e65c8f2625f53a8099cfdc182c7c80826e5c396aed72b63cbd67c40dd6caab23f9d98af155f7f36adfa259e826174b := A283Jac.step 1 1 0x2a61f4efeedd64c2f40e89b6d01c3202d17ee34969b51647253ea7af8b30276ee2d7bb90d4315cdba47761ec8d5da1b261 0x2a27e1ad3 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x1fb9166a62bb09fde9ebfcddb3a33a2eac4319055fe7bd385e551047aefbc333229097e54e13661adc7ce2fc5ab092f9d1f78afd := A283Jac.step 0 1 0x57d40b200c9f3ec04986e885f7a8c25cc69338597d20ae338d1d164a5d80f275796fcc1fa32390c2cc138923110e7bce6b4108f 0x5a461d h15 (by decide +kernel)
  have h17 : Nat.Prime 0x5ba2e82d8a5d0b53125ac7aa37fe78edf3e7edf8c0d0801354e00e803eeffd5847e29f2f391b1aa7a69b55f5cc377dca2cd92fa47542479 := A283Jac.step 0 1 0x281e8e00b4174423a22f23342c50808c303934ff2b41bcc020207f87783843897e4021c50b5bdde07a47f4d563df164583bcfb8e31bf06b 0x2e37dfaf h16 (by decide +kernel)
  have h18 : Nat.Prime 0x2ac0d132bf3dc8f891e03a877a7fc98b847b8516be7546c104e948c3e84fbee629fd855f3674a1b4c61726400d4353d43c0ea2b3c21b56ec31 := A283Jac.step 0 2 0x8d73457a70cb9f73fd903ec06fae0d5674a96c5b28634d36d93c7109e491114c2418125bae349b713e6a86040999be0274c55171760849088 1911 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x5581a2657e7b91f123c0750ef4ff931708f70a2d7cea8d8209d29187d193d1383cb6b0cef349ce6c4584da5255bb3cb1ad3c6f95f9f25a3acd := A283Jac.step 8 1 3 2 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x14f083f5dcce60c84e62546a8ead4a54471907450db42c715549c9d583b1087e4dc5036db25dad557987acee9f29abe4f4b95087677deba7254bf7 := A283Jac.step 1 3 0x9c43808129d9358b300c8b7974f1eac9e32a525c52842bec15b4ccea00496c1e90191ff99fb3f03919ed546f87e7a6f559dcc8fdb9ebc8d165c9 0x3eb1 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x2f1d28e930d059c2b05d3defc105e73d9ff8505b5ed563feffe6062068510cc1861c188d18a40c2975b4ceec4a1266c9cbbd17c784168b212fa8a1d := A283Jac.step 2 0 0x9b2b85a9c6f935f9d89535ec84ae0c88fca1e1ed5673d4eb4469fce47f5042476da434fe2a998304d1ea57f5045f736361d6a628bba9ea85608b17 36 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x396e933d568592d30ffe017eb13322b4826f71708977ae9fb9cfd5cae4398146772f24228d22c8730c6b7a1f64b32d8e540e46ce6243e8583d2f40fe97b5 := A283Jac.step 3 1 2 0x138108 h21 (by decide +kernel)
  have h23 : Nat.Prime 0x5fcb6f974f50cbe60bacac7e51904ae3158fe236b54aa0446aeda9996aabea90f84a60d5de2b91b79850a0d1a70c5520d0be3bec91add7795e4f9b3c540b65 := A283Jac.step 0 1 0x8393f510a59209507dedbb82fd37ba4191455af29594bf8a04a5d8fcbfb92e48df0a7ae915e1dff546ec727d5f199723fe35123acd1d05032f23899b66cb1 427 h22 (by decide +kernel)
  have h24 : Nat.Prime 0x77be4b7d2324fedf8e97d79de5f45d9bdaf3dac4629d485585a913ffc556e5358791b970cbaac6d3f821022ea47285c3da3a94cbcc61bdbc3eb76fe912cd87b := A283Jac.step 2 0 0x13848048c7bd4fb54c6feaadea256647fcdbaa48aa13ef9e81b4bf084763b747d9f48b3d1565af10f456761f85a03883fb09fe6fed900e2d4a871d3cd76e200 20 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x27266d902a22e1321f0d739a1b7d0c159a5563ce0487eb1690a5a31f6152379162d299a763332ce2e739631a060fcc88c2daa91c1311dda4fbee707f27551d8b381329ad := A283Jac.step 2 1 0x107f00da69e3f7d1b38ffc809c92b71c6c1733c2d223d72a1d2595ea6ad8a6dc01271700c3e14ea71a84da56941bc09cbb86ea745ed2905a40cbe2cb98342ac03beaf0ba 0x53b302340 h24 (by decide +kernel)
  have h26 : Nat.Prime 0x757348b07e68a3965d285ace52772440cf002b6a0d97c143b1f0e95e23f6a6b428781599b639081db29f4af98171860528052bd8bfef4f7102b767f411e3bfbda641e081 := A283Jac.step 0 1 0x1c75c2474a429e41ab4ac09b27398bc4b9140198fbf77bc7e46406cdd32f81d6027aadc03a1524f97db460a1a77ee13ac15c3e4fcff7eac2f8cfde63229eeb9426d14f25 3 h25 (by decide +kernel)
  have h27 : Nat.Prime 0xb78b58aacaab23948e39c2ef04eae58af3937b3e5ffef7be5b6b0909ce43e60e78e8e646e0bc5898cda8f4cc9e62967e015f2225427247f1aad332f8813913ddb91e488be1b6b5 := A283Jac.step 5 1 0x4989c185bc5132acc60345fb4d355280823d7ac9b22d85eb35a2188fb47a7d0e33afe6fcbbdcaecb9b3d32a3c5b492a72dd4c0bacfff8f3fb6e8b9b4d4ecafae70a72b66bf3dd3 0x1900fba h26 (by decide +kernel)
  have h28 : Nat.Prime 0x3a01929631814309216e6cbbdd10f53ad33cf74b20f570747366b1c6b32f2771231f983814de3a4812f12f1ca1c6088b34d9a48c22c897b75e6715416571ea7523d6fd87695a00cbe690f := A283Jac.step 1 1 0x6c9e09c4ef6fd9718fc46397e2c82d67041646ec8b8b5fc048ac62381bb8578ab625d631c4bb3ec14dde40c205b9b372510bb47a4dc25cae69a15b439529b32616e37e9f9be8facd2709 0x50e7914 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x5ab596ef76c3ecd0d08f80c186a13973cca64ed134572eaa3bb945f5baf3677e59426393659a9d15272b53ed0884203eb7f0b9e761b2304cf0a3f6ff6163908a46ecfba8484fffe753c605ac8cd := A283Jac.step 4 6 0x5b8a675147a19eb1f789af4363bbc69f88e18d7c6833f49a32988d61914baa65f4deb42bfeda0ab27a6dba493ac839985a0516fb639aee96e97594fe8b12b23c77ed622ad1f691a4c51f363978 0x1905470 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x7e61162c4f72dcd1866e51cb8c6338c5eb1cfe241345760c299a74cb5c5fab269d9bdc95f0c7831fafb36d10a5b5d6147431804415c912af7997a8cefaa393f66746e1826ba3437f97e8b7558fdb6a84c92f := A283Jac.step 1 0 0x6e30d46b25ad1737591d37a004527681240729b6884ac2cb21702381057e46ccfc13c8212e899ff8c9ebae639e5c811747dce9a8381ff6372048202aab3908cb4c06ad192ced56a7949c76581b74724c61d 0x164aaec31e h29 (by decide +kernel)
  have h31 : Nat.Prime 0x9df95bb7634f9405e809e63e6f7c06f765e43dad1816d38f340111fe337795f04502d3bb6cf963e79b5f41068af3c6b0e395cab99e4b408f71d2f19fca24be4b5b1689d0617f5583a41ef7a1811be7d5dd305 := A283Jac.step 1 3 0xce7e4af8ddb2ad2240c6241dc337b1b43f0d3c1665c8fffb396fbab99a1a71c038515cc89461af57b73d3e39b057678243b0fb9160db0fe56888a5f86cdae6cbad6c4b8cd3b48f4a4eaed257fc8406735222 20 h30 (by decide +kernel)
  have h32 : Nat.Prime 0x131df24a096b7937dc5b7632595d20d5196f1a7c5df9d23ffbdcbd972a83a49b2881955e7e9cf49b42d7ab219cfcb4df710ed893cb0987948f844d658d4715cfdad52de1f95ec180da4c77d7c5a500f8238d4fb8cff165 := A283Jac.step 4 0 0x69946c1a4201c802e951df2fe80677b9f2843fb28b8abf3a5946ca4a48a5e7f3060541a50ac5c5afd179f71ff42fd244acc37d9f7d9c173dc68a68c8e4184cfb6997d0e8c7151a0de75eff190971af88d264fe9ae622b 0x1efabc064 h31 (by decide +kernel)
  have h33 : Nat.Prime 0xa8544902cda86ae181c8d19b6bdfd9ba30dfc2382d50d25eaf523cbfa6f5c22000d9e2ff71c985d460117040aaebecf851e362bfc1962234c340bca4976d5cd5935c0ae863445c9ed7beeec458cc4eb52e73449361390cebe36944f := A283Jac.step 1 0 0x3b67dec7ddccbbb3890c0593e3f3b8d1ef480387facc6aa1f0bc56b9bbf3d42347e163cb84b0379d6a29807bff5d15eaace47de743b165c2eec2872c5ed3fe2fc19ab71ad249236d25f5c803743d647d6b90ab59fa8ddf1ae2df71b 0x8ce2308843 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x13650e1589b01aa89193225e9752dfb71ae79801b700a2ed16d54aadd8fdaae8edf91ace8c9d4722733da25e037183714393cb3c12878eca42894b5e80063b9f3c1bd8656d4f0d9ef5e0a983aeae2560ac55e4bfd46f9ee632cf93bfe9d := A283Jac.step 5 0 0x2ec6c1ce64e90d8ca8c8c42d1e16d259ee1f2d888fd908a977b7ba6f1ef1d8fdac10be5f5bea87728da4f603cf9a47c6ff2ce43727c627c02de0e24da25b8891f51b697add63c10880bd5982907ef0252f79de81917bbd1250c90354e 7551 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x627378fe546d6f52aef660f729252e9df9129c1cb473bb0a8167b4957afba91163fdff937ac85e975ffb5db43a7ab6be2741ea6ceacae24253ac3bbcb641e81580f155d46934d7f8134735eab289ee6f327087387e3274528daaa5c5c20c97 := A283Jac.step 3 0 0x19236888e2838fd829b2445a776eedc18d2976c2611668897d704e731912b6f2f4a279385f9b5db387e2f4fce619740a14944dc3fe7d4d468742090bee8564d5c2c34183ab93fd4bc20e9788661c80a012a88944dae3c0e71cd4445bc15c3 0x5138 h34 (by decide +kernel)
  have h36 : Nat.Prime 0x1aba59590bebb5b8f27fe35319ab9827e31e8d61cafd6b475a21a78694e3526638a574e289d565ae188ebdf06de0509cb0ef89a0bd19fc11fe97cf0c8fc00cbc3282370ee3c0c18c63804e28a0e166a8b2278cf75e97519f644c5fc6e1bb2f089 := A283Jac.step 7 0 0x3673173d70d01e6607636bb553ad198fe1c28b6f8c26c2173c2d3fd92ca513df562f3d473e815c7a6de2c893afdd08e0a4830ddfac8d631f65a51198c6e81472f30b2bcaf634cc222b39920a53be2b28c11b4a0b6e506ad8a62175741d6b9286 1112 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x7577802874bebc9f934d73d96a17cefe3ef07882ec400870ae3bdbf35e8dde156e5114a6949d9b37a680287e6fd961b060b39a5c84e8ce600669f62d0435679ac32ffa9ce78d071776d1896789e6f21b2d296277e09ca6d2c0c271ef467da6f4b5b00d := A283Jac.step 0 4 0x14fabf7611f9a344071104038ef0a3d18a84b5084272dd7fee49f2aea9e466dc039161d6351a743dfb2c86fe9ea74bbe70e59efde54e1928b76e76a3dddff25f072b6575a0ef42101109f470dbf24f6069c03fb53c0d2b8a4fd508a1c8fb336234256f 0x46518c h36 (by decide +kernel)
  have h38 : Nat.Prime 0x25a22318a2158c2203eae4f9db442d2032b623bd499ede8f4bc38a9d6c1585487de5047213f1dd295658a14c096e9f240dbd681ab0cc60b4dc987ecd8a67fd27469658d213873295b839da497779aff1ea917026def60185e7aeaea89098ce2584757d7ee339ff := A283Jac.step 3 0 0x3117249dff04e0c0f1b684836d6947535aa5535ea16620c0c29fb3a076c0c23e77149a7a350bba9f9c53f50997692761540b7c99298da66dab290fb691f699c1cc556e5628f7acb50f662b3c5901338ff2d6d89516bf21297b46e18c741abcd03f29fac6ce46e 0x52040d77 h37 (by decide +kernel)
  have h39 : Nat.Prime 0x7710da3b4f2927f80a555ac66daafe87019e93de338186879df085add6d1370606e8b56f7d1b1e2ef079585c67ee986ccca99d10a7c5e4e3ddc25040e4bd82ed6fb3b420b9637b3671f9e8a95edab451c16d64287e93b98ca9710df064d669aa5dbab6c992d2cd71c36656f645 := A283Jac.step 2 0 0x2e080a5877563b55c208294318e7c08e6a4c8f665e9757e9e7cb4321c5ab591b0aaa1542067a7bb80e52c13e1caef8efc9dc13bc99b0387fa062083f28c6fe6f2fc2c90f56017be79d6212452ad6e957a40b34eae3a61a29410bb3da70e477791eff4666374a170d831676ba75 0x329f14f7d1995 h38 (by decide +kernel)
  have h40 : Nat.Prime 0x377699a8209febde4ad04288ee95e71063811e61417e15eaac524a453a50f4e18eb7e6842f06e1cf5d8486690b69e480ae56026a0226ef0fcc33b841074321b99ad1a3895a93b2aedb6707d1bf071a5b534713e1b24a02666bdf96ff487115c1a54058442c11787de5265b43951a1 := A283Jac.step 5 1 0x7d9fb277ffea09fc684921fffbbf70ffca162cc64de50dfbd5b18cceeecff178cc7adb0c194e9d356e9601d38670e6880c0b084f18ba49b72864ea2839eba5d714763d4aee185b86677e0c8a623682a3cdd7c20f12aac51f497203487405445d2918c2133bbd551110a26fcc9ab 1908 h39 (by decide +kernel)
  have h41 : Nat.Prime 0x489b88bf17a7b240e3bd0fc4ad047993a5edd2a354290a1d8db580e412d347d43adc199ae8257cc37b943621570a791ae1a70516457ccdbbfea0fe26906ca44fe9b7b1532a5550b6cee03b63d0188c0ba100e3467d491c6ffe99e279e178a8fa8d68e862151dec958a582acd594af424f79fa815 := A283Jac.step 0 1 0x57dd1d40d18694bfef200911c3ef5885e207d057990dd819364127c2c826113a1f5d18a450e1f032f526f8548aa4938bd53dedc4a022003327d397539909d2039601845a0082ed78fc0561a3867fb7af5c085e4ab6619d2b2960e4c7f63ae194cc610dc6cdba6934a4e38b924a5177211a55776 0x14f21dab54c9 h40 (by decide +kernel)
  have h42 : Nat.Prime 0x126f7db88501944279d30100efee22de7d21627b785e6b9180fb15b9e8c7a53ce2f1e28054f184ada260a1be7719a8bfd34b684aa7a4b03cbba6de7d481f322c267a81ee6f280dbafde3d7a7e418d9338e63a07b56228ed4b1291d5ed9c840321f26e52531e23ac862aa00107d87dd20849509e8199 := A283Jac.step 1 2 0x4b252c158ead205cedf3c98b9c216698343959e629836e584b1cae41e97493ff6638398e7a20940adfd17d4ecbc96e7a83a65ab334ff353c1710bde2c3187873fd4c50659317ff26190bd00b26e634b866ccdbed7a48bf435abea8018f04904e94a2324c501bff84f4af1a5485721f532f7338079e 1040 h41 (by decide +kernel)
  have h43 : Nat.Prime 0x1b2522acfba47de7c6ce7c3aa2b0b937f4b5ea15399b79ab6182728f0a9671a4b8dbb207a36c79fa4d99106b6d0bb3782e57b13100f8dbe681aaff158ad2371406d653b9ca1537f5629f57d5165d1db860c9c2ad181bf400f68b6f83183fb4374f30173b4b04648575ca7a266fcb175e266827a94f0ce1707caf := A283Jac.step 5 1 0x5e3ab43de716bf571c3c463d8b7e1a7f0291e7939a50b3c447b864ce0cb711619a359b26bba4a14c0875a4887bb7665057109d8037fe246833270ad7235e6d86bb1663387ff9c7c0b8a2e52bc09b2b76ee4038923a52a074734415b241c60f7464cc1b30f0dd7a5d64fb26145728b7067bef9d48e3083fc80f 0x178f1621ae h42 (by decide +kernel)
  have h44 : Nat.Prime 0x87b9ad60ea367586e2086d252d739e17c78d926a20096058e78c3ccb34f038379c4a7a26311e61e383fd5219213a8158e7b675f504dc4b808856fb6bb60a6dc6dba4179cfe7b73e76e43467c59ec264d6a087060d9ad7115c46c569a8edddecfa5c9b5aefab943898f8d7e621197b16822f16407b307057eb02e9 := A283Jac.step 5 0 0x25cd8dd71f71fcf58c800892eb54d3f75092102c07df9389431ecc28dbae83c4f809d9b71e05376e1cf78a87121897b4a233b12c2ba031ada62b1921e1beab70d8178f0a53326a286b7af709dd64c596baf21b085b1b6ab5826cfe60d0d68195727d24ac4c318c6bc2c3151ee4aca86461f9d05e513f05b5eb879 80 h43 (by decide +kernel)
  have h45 : Nat.Prime 0x3c3e40de555699c3db5e8a1b083a1dfdebe51c7fc8276f8bb373c1fdf2cdb87ad0276ed4a8e8ad5e4f7e46920c87addd81877fc23df4a0488adf932c21a60d1941f91f72582a6d6f36152dc7bb54fe10917966e91a88cce132d01e4a3ea09d56545716127b3af08b1ffec35d4cdaee3f8d7fd97bfd8f6db376556a642a5 := A283Jac.step 1 8 0x4a19c70bc91a5ed8ad5f7a3675f2632659bf2fdb82c3bbaad97f54dd7f2feed13fdffae5da0ce39d4eff5cf5aaa0ffe66ed8a2ae18c90ecfcc14b8b80be1b52d9bb5d1f786b1616665b3d9c6a4110c06371b4e5631fd0ba9f197deb28d10667861275f23db5c313e53a9a5d3ae9791da602b6a6de8629b2ab85ea36ee1 0x71a0e1 h44 (by decide +kernel)
  have h46 : Nat.Prime 0x3c3e40de555699c3db5e8a1b083a1dfdebe51c7fc8276f8bb373c1fdf2cdb87ad0276ed4a8e8ad5e4f7e46920c87addd81877fc23df4a0488adf932c21a60e05b48f24e2888635d9c48548e139d8f14fb87a29c265513dc0f2f5931c8812841267a09a6419b43af9d4bbccc5e4008826dafd697f136c21f9cf20a9472479 := A283Jac.step 3 1 0x10cc0459547c01d53aaa76dae0b83d1036688e1f514749d3456a8ab688c80253b78cba149f2c3c494c8b7bdc62cfb97347db4a07f7900cfba9fef5880faef21c9c6e2fb66e0b5de68a3ddfe2592e54b6521db8446f86b75497680e8d3c187f8655310936694d96e82a3cae3bb56ede33ae293759c13513638d8ace4f7dda 16 h45 (by decide +kernel)
  have h47 : Nat.Prime 0x3a253df01771e3cd2f7d115ff342c7ee926c542fbd19400360261c1eb1175aac5963ef52b53f0344e4cdaaf0faa3fc69a902dde9647859abc439a6363a421bcbc25cae8b61e649b47943a7ffd9682a0ba00e84ddb16a8b2548df22b41afd94dcd1c393f52f93e000cf09ae6b5a2754ded5183bf65e320d15e3a3af83b1551df3 := A283Jac.step 2 0 0xe374c599cb03a9166b5f62e50ab299bb943231e4ca48c7d2c235353143a7cfba901e458e4aba0218fd9ea8947c10dfd0d3f800d8e8fe1b8cb5f7185443ef44e29f03306743d0fff83eafdb22acb70b6ed5f90789565d24c5d959ee59bf05cb6dd1830b9691aefb4ed7c2f7b343ee079f12d4fe95e22104e69b0827f22c3038f 0xf716 h46 (by decide +kernel)
  have h48 : Nat.Prime 0xbaffe5c2366676efd3c9e9f0e507b59e7348047fc7d744aedb28904f74e96bcc693c359dae8637338118b0d2211383b68f5d084eaaee4de33982a75c463cbc04c09718b379c059e904efbed3cd7f840833129e5523c87ca37a74ca359775690455c40ba9585a60a9c0908f5d3adace727099e2bb850e13889e43180485713875217 := A283Jac.step 3 1 0x197a40883c2e87cb61378066d10f5cbfcc34a3716b72c3d860570f6dd426ee0574f6f814646cd3608d700a2a89a2823c7f1ac7222b31e8c3518e79710d75604ccbd885878ad803882bc48f3e7ad764b00a968b618eeb43853072cc7eac1c1036571c4da4a7c7276d2677ea184ac9b30609cfb9aa5a98fd460268bc81ae872bc9d19 0x3375 h47 (by decide +kernel)
  have h49 : Nat.Prime 0xfd78dc6e3fbce3371412b0198671732dc6429e1933e0ca19030ffb9bb378651e12a49cacbb8fecd2cffc77acd2d5738874531a42a1b10392fef418da133452da70ed179e0f6016ec0731c77c1b56313217ff7cc3f53cbf77a20198aed9f6dde46168094d0775aa7510cd62eda4e0045f7500ee6dae4327ec07d4414acd7e1030f096f7 := A283Jac.step 1 0 0x6eb120dcf2822ab7f233fde1b6de43a9ccecebb5684303d18436548b947082e36f0fe0c78fd29bcd7eb3d955ecaf2e64ed90d04ff482a7a187682779475a2ce9a8b260087f6f3b6cda915c0c977a2c23cfc699d382424e9652f85aaa7ec0414f91286e1d8d9503c1f0cd9cf68016692ad6d0cf28369f0427c5799153a2715601f08d8a 5552 h48 (by decide +kernel)
  have h50 : Nat.Prime 0xb07ed64e5b39a1da81d865fe4fde5509611490854fa9fb91e1f73aa5dc6d810ee3e8371fe776784f833301d34311f7692ae34629f381cfbaf572c2dd82f0d254b56b263b5f3224d2dedd3afd0dddcb3345bb0f0662ee631da77ca3b84daa2b82cd771f347c4b5a481cd6980239af29a1162f8e3ce95d17fb5adc6d18980618729d53c5abbe0a093 := A283Jac.step 1 0 0x1c1439b00209cee090164838ecf7b6305b6757f0767ca2ccbe538576f261121a21d05f1cf457856440d7eaf377162274cd7c7c8318ed73c730ea500e76e9882ea9f6f098211bc6e319dac689f0baaf4a8704453eabc7f2ac3a212470efaaba7209d65842bdd3cb96587bddf5914f0a5a1df262c9f2d36e5ab5964830c3e46eeedade515d3b0d12 0xb241727b2 h49 (by decide +kernel)
  have h51 : Nat.Prime 0x3c7cf840173a8a512ab098725d5ea9ac161f2cb4ced2db92375cf5e724364ddac7e1b99d9a2384fb27f5232bbc43845bfe2038d510f9b95503ac0ec81507f87b6a0e87a81f13514df4ac43fa9887eae87d31b9ef699ddb608e6f6f02b14276903481a2162de5e5eb0893de863f4e4c6c60654e13118e0b998a3adbb8718f6c3cf9ccfc8e6d9f8fe68077c17a97 := A283Jac.step 1 1 0xae799ac9661807d12e9a84d7005849f635b92a1bf7b901175efa53e63580ff62df3a255ea35a8a438a1dbe460f0b47374ec216fd51754e27a49943d9765ab9b3e99609b21264917b759c2fe65eddb0925ddde1f9424b84fb9ccf0482b6883d49fae0024709f789de7db41b7686ea65d123522f6627ecb3a00c6069f4542a626c24a1ae05a6d469e5fd8a658e 0x57bc5d3a05f h50 (by decide +kernel)
  have h52 : Nat.Prime 0x14a8ef0a63ef0e9e1904b1118fc40513b6ce45d5016424dec0c8d03d226e4c3769a528d5c45581bb8875ca33401d4f852b9c216945fc4b3cf971144c76aee8eea70956757c1d2911de71e1e5f8c01a7ad05cb37cfcbcf8e4e4d8ea51b62d73225d3b3960ba4c945cfbed5106f09f61d0d16b4c82c58c6c7fd2bfac510bd7a1065147a02cce9f09037a2446ff43423 := A283Jac.step 1 2 0x80e5e256fc17767d2f222a78e47fe304419740ea00b93b1ac482a61eb32866c99f407d14609a8ee41076206a7c67916e6ba1f714a7ef420cc035f99403e061dc01ed0b274d59464b4f6074c1e52d38ac3a0248b6166315e3da706f170802dbd5a31478252304f7b14772a7a22095d0cece38354106cfcca3264eb71e7f2f7c2f235eb96d3805c4d181495c498a7 1399 h51 (by decide +kernel)
  have h53 : Nat.Prime 0x68d4f63718ed8ae4ea7569e9714d0d5bdef9d252df57a6868ecb7ca3fec7dcce7e7d88cb189f017c834d5c4827a8b293a783653abea5a8ea7acf4b372c21f12a6a474de30bcffc2e815d1cb7839cd1d7c3b7c3722ab96bc3c72600c662573566bd75e520b645eb8ef0e11735dff754a1713289638ad3a98edfa9b4d93bc5b80978baf6ff6c2f04bda9186d46b53473771fa681034f3 := A283Jac.step 1 0 0x1ff469c57dd074c920c5b41c4bc488cf958c96a226ab5f27b7e265cbc74bdde87d0d02e3f498126a282898f3b9c75af40b533373e9d9f87e994fd502f0a11d3250bc3592d69d4213edfdcfb00e9a97e42de1c278e9daee87cb2ecb8e1aebcff53250adea95ea957374d95c9b594bc4512a2fea6e98d6175ceb6b41c3bc2156f0d1a4e310f8fef4ef7a89e85bfe9b62ffc63a394e113 0x512fcf6b71314c7 h52 (by decide +kernel)
  exact A283Jac.step 29 0 0x921ecbe0a8829fcc4547de38b75c757378837706269738cea6470fa1e48165fe701b111d542886e3c63082785f4b336e6a911a6734a658997f4add98bb245d9a3e5ed31106c2040eb7a63afb68ae346940b21215fa75c5bd90d0a62482b57b7c4d27712ce0e1c39eff4d607ec70dfd780d3d15bcc5aa48b21cfd6ef0720f653d2cbc1adc497f8c8aa17a3b356a40f94780b81de959822b 0x10cc9 h53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness99 : Nat.Prime 0x16a19311b4e51dc944341ab38bc863c8926fe315c3fa466fcc8de9b99d75 := by
  have h1 : Nat.Prime 0x4e2f6b := A283450Pock.pock_of _ 1662 2 23 [(3083, 1)] ⟨base3083, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x6bbc1 := A283450Pock.pock_of _ 320 2 19 [(197, 1), (7, 1)] ⟨base197, base7, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2218e594578446f := A283450Pock.pock_of _ 0x1094a 2 58 [(0x4e2f6b, 1), (0x6bbc1, 1)] ⟨h1, h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0xf37cf := A283450Pock.pock_of _ 594 2 20 [(73, 1), (23, 1)] ⟨base73, base23, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0x2f2012435 := A283450Pock.pock_of _ 0x318c 2 34 [(0xf37cf, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x148093f208ef := A283450Pock.pock_of _ 1782 2 45 [(0x2f2012435, 1)] ⟨h5, trivial⟩ (by decide +kernel)
  have h7 : Nat.Prime 0x15d076bff := A283450Pock.pock_of _ 1458 2 33 [(0x9851, 1), (103, 1)] ⟨base38993, base103, trivial⟩ (by decide +kernel)
  have h8 : Nat.Prime 0x59fbe9d7bf := A283450Pock.pock_of _ 66 2 39 [(0x15d076bff, 1)] ⟨h7, trivial⟩ (by decide +kernel)
  exact A283450Pock.pock_of _ 0x1793df128d55f9faf65b7d40c 2 237 [(0x2218e594578446f, 1), (0x148093f208ef, 1), (0x59fbe9d7bf, 1)] ⟨h3, h6, h8, trivial⟩ (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem witness100 : Nat.Prime 0x3d89673659c004be5e37fbb443a91e4b0452b86de7464132301a08f2d446fe1913745450e8e9507ed30ac0b5f4a19f89b0263f62308dc74e89a2a57b6be59dd9662bedea4f6f40768d0187bc5759490125ab1e9764db774522cc1d295bf06976bc0defacbd20a4fad7784b2241 := by
  have h1 : Nat.Prime 0xfacc6df := A283450Pock.pock_of _ 26 2 28 [(0x35e7, 1), (733, 1)] ⟨base13799, base733, trivial⟩ (by decide +kernel)
  have h2 : Nat.Prime 0x14be1edab0bd := A283450Pock.pock_of _ 0x152c4 2 45 [(0xfacc6df, 1)] ⟨h1, trivial⟩ (by decide +kernel)
  have h3 : Nat.Prime 0x2768b5debd8914f := A283450Pock.pock_of _ 7782 2 58 [(0x14be1edab0bd, 1)] ⟨h2, trivial⟩ (by decide +kernel)
  have h4 : Nat.Prime 0x4f09950c564aa8f8fea10e1394cab := A283450Pock.pock_of _ 0x2016cd29e457a36 2 115 [(0x2768b5debd8914f, 1)] ⟨h3, trivial⟩ (by decide +kernel)
  have h5 : Nat.Prime 0xbbb6c1fd4cf1514f5cbe816e816163 := A283450Pock.pock_of _ 38 2 120 [(0x4f09950c564aa8f8fea10e1394cab, 1)] ⟨h4, trivial⟩ (by decide +kernel)
  have h6 : Nat.Prime 0x684a96fdc9eec1e8a88d241177d82fa7bb3 := A283Jac.step 2 0 0x14220a3b043af7cfc6875fd64b34373f34 0x8e3af h5 (by decide +kernel)
  have h7 : Nat.Prime 0x280490e194f2116cc3c84a03576216b289dd39bf47 := A283Jac.step 5 0 0x10af29d1ced069704c0c4bb81e6f45b3d560fa97a8 0x623af10 h6 (by decide +kernel)
  have h8 : Nat.Prime 0x229b12faad0f85d47f9a0e80c743816c64a6536af451be6493aa5dcb := A283Jac.step 1 3 0x6fb371d289d6ec3332032fa146255b3316c3ae1e35b3923aa4b3bb4 0xdd60cdf2c370b4 h7 (by decide +kernel)
  have h9 : Nat.Prime 0xb99337b6e32bcddb988552e5f48fa9e61d3bed50697d565a22631dba84b := A283Jac.step 1 2 0x232d7cb6c476b7e35193380ad470abeabd74832ffba440a3280b543f5b6 0x55cd h8 (by decide +kernel)
  have h10 : Nat.Prime 0x31a7e4686fc93895424facae87f070f2beb41c79c42245c6f67509a3d45ab1d := A283Jac.step 3 0 0xf9808e8ec6bdbfc59534a415cbf59e11213655b01e347331aeb4d79144d105 0x4480 h9 (by decide +kernel)
  have h11 : Nat.Prime 0x22236d07ccda56e69d96c6b7fd754da709f675b2e695a7b3b6c7ffeff2b908331 := A283Jac.step 5 6 0xfe106f788857d0d2375eee77b99ff3fd884b05f7e37b40095a394a0a5270045 176 h10 (by decide +kernel)
  have h12 : Nat.Prime 0x77750647255eda56d3c85bc42c8b4265e12cf6b54d4ba7bda24c1a85c6643d3e5293e4ce89 := A283Jac.step 2 1 0xe8ad152713b8a9d658b3eebf7b6e1d86f7676c4b739c82716e76f584d9b47c2bf4349398 0x37fcbc3034 h11 (by decide +kernel)
  have h13 : Nat.Prime 0x1932af5301e2020e50ac435b616560017d7f7ca5363a7716c559652fc73530488f8520b2d227 := A283Jac.step 3 0 0x18f4bea7b9d75f582fb06375cc309006e8f84759571a9f03a27f3eaa3fd4e1db45c759f02cc 54 h12 (by decide +kernel)
  have h14 : Nat.Prime 0x1d07d4ddb1fb523e5e1176da1785bb4bb78610a7ea04af2077318cbd17409d75483b5e79d85c9c9 := A283Jac.step 0 1 0xead16345daf542f189f76d813b18c925b72ad9bf0d6b9a048484f9f6745a412da1a977c5e3de7 4719 h13 (by decide +kernel)
  have h15 : Nat.Prime 0xc363b5b01ce68289c31f8aeddc5113969c33521a64c75d4f6836429da17ad29519c1923e258c10711 := A283Jac.step 0 1 0x58fd7e3c296ca61ce337cab42e4f340149594000775fbd59bc7ad7e6070b09852b1142f3e1866734c 1723 h14 (by decide +kernel)
  have h16 : Nat.Prime 0x4801039969767644f276e4bb8dbba4bef589ed969838bcc421379438cc4a52abe4a64eac1227567fc717d := A283Jac.step 0 3 0x7a37c08464dc330c295c044e9fb34aa3a64c8133457da0dded56ebb7d88aefc45cd0fba3c83c8635635b 0x5e57 h15 (by decide +kernel)
  have h17 : Nat.Prime 0x288092064b52a286c862e0a97fb98cab6a1d95a4b595ad4c925f0f309ca8a5b06364f200311292fd368bd1 := A283Jac.step 10 0 0x1fcad5a77c6d8e29a5f5cebaf35944164a0dd1ec9db5cf098dbec54669b79a9ba7639579ba33c16f561c 9 h16 (by decide +kernel)
  have h18 : Nat.Prime 0x1440490325a9514364317054bfdcc655b50ecad25acccd68d74e5a1c1d9a59d224f6e9af9444d749ecb4d35 := A283Jac.step 4 5 0x16f132a34ade6fc240cd6f4c8ebc8ec909f3ca44424f44d2d6609967d6aded3410a918e86ff6df98ca0501 8 h17 (by decide +kernel)
  have h19 : Nat.Prime 0x115fbae39c328800c2184e30256e87840dca85cf81f84efd02d470cae4912fb6c2a045d5a30684f72f40a0cc2e3 := A283Jac.step 1 0 0x4936ac25310fd5cb756df84e39bb1f0147a24f01ce2ddc5ffc70a21a38bcea964c3b7cceb4f2d103d84755a821 0xdba1 h18 (by decide +kernel)
  have h20 : Nat.Prime 0x856ed17b71ed627c0c28ff21a2a35e198fb35d321cac0641fcd6a44628027dd5c01a3a8c45eb47705a94571d5a06a777 := A283Jac.step 1 0 0x25b0cb408ad04ef27598633ece378f9d5948c37d952586216970f9875f6fb9f0563fa394b84859d13ae9dc9ef1849b37 0x7ae183 h19 (by decide +kernel)
  have h21 : Nat.Prime 0x2a1316e2e2e73a71c5995a1d7213afa133427eb937ff9c0fe50b362a1fc54d2d3f3beeade8cfc48c8ee52ab7d8eeb8b3451ca1 := A283Jac.step 1 2 0x996bbd2e818b251bbaa2a49fc9c876209c8e2b785e76d4d56fe7df15fd970e004ec2e9f7d058b61125684bf4db34473c9e70d 0x50b910 h20 (by decide +kernel)
  have h22 : Nat.Prime 0x4c963ec3f35cc7eed50c53a569cb4d5cae610043555989b83a3983db56e0d19699cbca328aa41baeb9eb247b7f9363564c14eb1e458fcb8751 := A283Jac.step 1 0 0xb8baebcf5fdac57e04c8bd69088bcad1ce333cba675af2d67cae9a417e65300171dd164e7c19b94770eea927aeb3f7074eb1a8e59dffc57d9 0x1d1fcefbf8d8c h21 (by decide +kernel)
  have h23 : Nat.Prime 0x1214687d89be27a4d6b405163ed7806214e8057521f00899b53961488d6c1ae0ab8d53ba2e18b8fa740c57dc38c96e5dd5aa308a946d5f8acd20ebc81 := A283Jac.step 3 0 0x88b72bdbd0cbb713a2c047cb6efe014400b107155113f1026e1b06c5fbbcc52d24e26fd2a76ee3466ac3c46892818c83174db654c027fe1883c4f065 0x3c6ef4c h22 (by decide +kernel)
  have h24 : Nat.Prime 0xbeaf3e0c08c18a1e8872a5a69ec8de0a747f198f61ef9ab523592e0933902b9d5ef33c61d63c5cbedeeef8a9c1609ac6e52c6cc28ccd5704ec466ae355d := A283Jac.step 0 5 0x36cc5a2d9e180052c649e54c0bf8d8e4b791ad6e483ba548af01e4cc30ef2b8c9db82cbf76dc9254f9165d596273365df20a915b2991726977da5d36cc9 2700 h23 (by decide +kernel)
  have h25 : Nat.Prime 0x314e6c39389b9b68d92435194f7acc7a10138569f540e6aeea7de5495d173d67eba190a8770c13daaa443372118132df793ed2d9deb1bf432bd236de0ff0579 := A283Jac.step 21 2 0x6af36e4dd184acb7fa55a1cfef6a9a6703d9997652d2712439d17739b359c1eacf74b00dfa63103c4656daf98303e9ac7f18bae87ded34b30a27b51c90143 0x4232 h24 (by decide +kernel)
  have h26 : Nat.Prime 0xa3c182c6e7dd2f1c6fe13439045b68e0e9e9f16128f89154d08b69341063e9e1282952410c072d363f42d78888ab4653b0d8f3b394407811143cf72e51c4f7eb7ed9 := A283Jac.step 11 1 0x162210146671b9b45dab2c62573ddf22835f46ab30d59f08a6d98e000f0c2042622759b5d59093cc4fda6c528356c8549d05147368aa97a62d5d758cdd49b668b9ad 0x35239c h25 (by decide +kernel)
  have h27 : Nat.Prime 0x5433c56942d1a31c6420a9e0233926bad8d2fc63f155cd7219ce25e3e2f181d36767600071dbec213a98329ab59d7c17d704af47353347710e57717bb69b71d43bed657d9235 := A283Jac.step 1 2 0x1e495aef2da3e2c3b4d7f370bbd9b3f4df27944095adfcbe15a15e3272983c5f119ca0ff5d504fa56ef3d69789cdb08f2cedb6dcdfe5f0d0137c2358622320605e91742b63ee 0x83a23084 h26 (by decide +kernel)
  have h28 : Nat.Prime 0x11c43805cfb9501eeea89abdcb65618bd5871b739d65967ed8d5584a2e305afc4c5a2a590408a51dd744555b34d61417ca8d1796c8b65c26b011cf6c894b9d72abc7bb17fae450c3f9509c9 := A283Jac.step 5 1 0x26de4e5cb539234a72323b2c390e7d1a976879550736b442a7915a8f77176101884e425f7e96ca1d898bae577a2ca6be4b03300995393407cc6a38b96813715cbe525592dd570d7339d1ab 0x3603f289e44 h27 (by decide +kernel)
  have h29 : Nat.Prime 0x1dfb1e89ce88b73432bc8520473b149bf853fe53199b6df60de804fd2df19989c0d8277636ce9065fd0a4e1c198b24ec5200e04078ef7b56bfea22486b6fe02c918da623d554193c4c99b42d1 := A283Jac.step 3 1 0x11dd0c5bb417ca29a827f91a34618283e995adc0a01ea3942e6d999aa533f2702335f0b68be2ae45af530fb9f806a03c8bcabd5f7beec48ba33da0741a99e69658758dd3d4b81ec203f9d309 432 h28 (by decide +kernel)
  have h30 : Nat.Prime 0x5b3b1aaf2c06580891b0161286d4ad0074ed19c75f8cce017314c1f768ef3cfb943e17c3a9fa3cebf823cbda84eade5ba96f4489fc8fea2fda955a349dd132934ccd987aa47b92120e4e45b03e05f1 := A283Jac.step 6 2 0xd2fa8b11617dd739520600bfdc80050f8740968463758a1f6f5bd99fff7590bbb9ef00bee32dc10883e4079b686e7f56b20e25916d7f7fbcefd83494e82c2570d8c876cf1e60ffe33a759973478a0 0x30affa h29 (by decide +kernel)
  have h31 : Nat.Prime 0x8aa12b2283af7ef763c12bcbed09c43d3359bd8dfb121bf48eadff44c92ce802747ae9eea724ac36c5c828bc2bdf8a49d063d2622ef1a9d79f62a7583eca00ccef26aed416d0bec04a22aed2f4197d279109 := A283Jac.step 5 1 0xfa4ef9c1670c3d333bd54f71a276dfde64795dc3771c9c747827e79fa383774a267b8be90ec7684dc4a52bff68636dac1371a68aa9eaa971501185525cfed45f44ffb907f40ab1710931d474bf697b3b817 0x1850101 h30 (by decide +kernel)
  have h32 : Nat.Prime 0xb642f6b248362e75fd1eb065040dd1f0f49d342dd586ba23c5c2e88085be81560f100c09730a1472bfdde47e93e086b004579ced0da84243edb944be0e290adc91811dd2a29914db2b0667235cb0bc1b8b3f90726e61 := A283Jac.step 0 1 0x47d5d0765219b99fe869fb0d121f2f8a181b1c5c34d9724829e1ee86317dcc5b8d98600e70ca5c2027dee2dcb9e3112e1ffec8d97fcb05e94e9a31ab50dd83d1069fead803a2549f6537fe7eb1c9df5a2242276d1115 0x15092ade4 h31 (by decide +kernel)
  have h33 : Nat.Prime 0x749ead7b6f949bff1a74fb876885ac3f43f218af9e2e8018acd4efd66123769f2dac0965a951b878b29c4528a1317eb09a12121018c820655eb2a9953172c10ba048c1ad19ccb3afd27e8758bf25ab494b97959f12672a9d1 := A283Jac.step 3 1 2 0xa3cd2 h32 (by decide +kernel)
  have h34 : Nat.Prime 0x10b67d7ca08d9c1b1f1aa3cbf7caa81f510cc1e9aafb49fb8944c41f090bc50fefdb9798c1b3e61fcc18c5294218b903d11468434238de53d338402d7d5d678e54d57d1f8090f22dd024b528deddb0996307a6d57039e2e1c11f := A283Jac.step 1 1 0x5b1d2010830ff26ad2cee10817b30863b22bcae4302fd4968ad6e44b08c3a2483e16535c397c813e116d7c81a8774b35dafbbb9564d6bc44733cbb002c39a88486dd89284bb76c33400580d1f7741106a0d612c0aee61578aab 587 h33 (by decide +kernel)
  have h35 : Nat.Prime 0x178a9c1ffb9fcf0184c79a4e406c8973c3efb1b1cedc7acb271cb6ca906cb65e7b5b0f3ce077ef383a7606404d35f33d5d2e11b4576dbf557a3bab1afa75b4ca47f1266018a24b921d2cf4d04ce7ca12888d727cfed634ac25f8f8b2ceacdb2cbd578f := A283Jac.step 1 0 0x55bc3f73397726fba1f0a32328495e6d903398c3168b8a8b22472469e87577159f1a864ca5b3285ebdb0852d8f3e80dfa07d9271fa1be305364d938eeb79389eb7d5f95a31f29ad8a721c19ea15cab989c66c24bb22d9a0afd2fc96bdc192bcf4d9d0 0x16898ea7183a3221688 h34 (by decide +kernel)
  have h36 : Nat.Prime 0xaf082a74a5cc513afb710940f1341451c9ac7870fe51685e69b7481e74b8a6c75bb7ae03f232cb13756df0a1c3eae4d5d30f4f539809015370f2c431e0ba6f0d057b8cfb562fc867a8453f14dd78dbea5dd1f4b833502eb727685b9bb0143242f9fa5bfdac4b := A283Jac.step 1 0 0xd072b156f99b358463211e95339b76941263eec26315f55dc20db84d5aae07f1ab0b12188259588de51d3ad99d839eb809ac8de174bcc12b1575cb005fba2a0d8e3defcd1ba11b9f7efa90787dc46612c9478308074166b48a20712ac9062e7366aaea24a36 0x76f5fa8 h35 (by decide +kernel)
  have h37 : Nat.Prime 0x49cb505f366c811db2d2bc2d8db5b834a4e0bba0374def72e3bda1d2b12c54f23108e8effb90bea59931b18db8bbae2afc8a654fb22c0429b30743a19a887a956161f9af957a2074eea0966244d98b599fae157fe0721b6e0a53c0e89f5e049d189998471bebdcf6c42ab := A283Jac.step 2 3 0x1d74b0c69476f7a45e444bd3b87c203edd9039e6cbe6912e0f9b2fe955dcd45f300f2001fa07913228d177c4aca7e9651440d8a28f7ff345db8ccbdbcefa63233af632b7da0b79f92a10311c811d354ea68b368f4e6011f2cf1cba42e3c42109fc2f72900326acfe3e28 0x6bee41de3 h36 (by decide +kernel)
  have h38 : Nat.Prime 0x1b59833499aaacc662c38c501e12465a3acf6e69bc1f396ba399cb16973bff2796de5e5cd94b40385dcbe3df176446e7dc82c6d64e77ec0b5f4c2cbf464606c3c4ee28f72f1bef9aa68576eaab773f98ff83e6f43b3ddedfcfde3ac2a90ab6c8767dcc94d631dac1700932789 := A283Jac.step 13 0 0x398df3c533db184864370432344ef6fcf3ddb211542607997ae4c4c381b80b8506c91a8b9996ebd5c33ee9e5eaaad30d0602378febfb6e258272d86e316acae9536f6c110b03ce9f83e96fede1e8aab7b6ec329203447d98fa41ed4f26a3ea8b1c7d36b9e5da7cc73503715d 0x5ee1 h37 (by decide +kernel)
  exact A283Jac.step 1 0 0x16371b9626e7c2026b587fc3dbbfc142ce4c8a34ebdf6bf5fcfb5b4505c0011541e364277c3e7252d2045ce38ae6ad728e5fdc391f076f5703af8398d3f63bb1328eca67d3d66b3a3614efbb2b9dac87465944e5d0a61a739ed58018a7b419c5abfb2b5fed18bfdd2510a6a6f0 36 h38 (by decide +kernel)

end A283450Certificates

open A283450Certificates

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a283450_R1.H1 := by
  intro n hn hn'
  interval_cases n
  · exact ⟨2, by norm_num1, witness1⟩
  · exact ⟨2, by norm_num1, witness2⟩
  · exact ⟨3, by norm_num1, witness3⟩
  · exact ⟨2, by norm_num1, witness4⟩
  · exact ⟨19, by norm_num1, witness5⟩
  · exact ⟨2, by norm_num1, witness6⟩
  · exact ⟨5, by norm_num1, witness7⟩
  · exact ⟨17, by norm_num1, witness8⟩
  · exact ⟨13, by norm_num1, witness9⟩
  · exact ⟨7, by norm_num1, witness10⟩
  · exact ⟨1129, by norm_num1, witness11⟩
  · exact ⟨59, by norm_num1, witness12⟩
  · exact ⟨47, by norm_num1, witness13⟩
  · exact ⟨7, by norm_num1, witness14⟩
  · exact ⟨19, by norm_num1, witness15⟩
  · exact ⟨7, by norm_num1, witness16⟩
  · exact ⟨31, by norm_num1, witness17⟩
  · exact ⟨79, by norm_num1, witness18⟩
  · exact ⟨11, by norm_num1, witness19⟩
  · exact ⟨37, by norm_num1, witness20⟩
  · exact ⟨199, by norm_num1, witness21⟩
  · exact ⟨5, by norm_num1, witness22⟩
  · exact ⟨907, by norm_num1, witness23⟩
  · exact ⟨43, by norm_num1, witness24⟩
  · exact ⟨5, by norm_num1, witness25⟩
  · exact ⟨43, by norm_num1, witness26⟩
  · exact ⟨3, by norm_num1, witness27⟩
  · exact ⟨13, by norm_num1, witness28⟩
  · exact ⟨919, by norm_num1, witness29⟩
  · exact ⟨2, by norm_num1, witness30⟩
  · exact ⟨13, by norm_num1, witness31⟩
  · exact ⟨2, by norm_num1, witness32⟩
  · exact ⟨263, by norm_num1, witness33⟩
  · exact ⟨127, by norm_num1, witness34⟩
  · exact ⟨241, by norm_num1, witness35⟩
  · exact ⟨3, by norm_num1, witness36⟩
  · exact ⟨131, by norm_num1, witness37⟩
  · exact ⟨71, by norm_num1, witness38⟩
  · exact ⟨11, by norm_num1, witness39⟩
  · exact ⟨421, by norm_num1, witness40⟩
  · exact ⟨223, by norm_num1, witness41⟩
  · exact ⟨2, by norm_num1, witness42⟩
  · exact ⟨31, by norm_num1, witness43⟩
  · exact ⟨3, by norm_num1, witness44⟩
  · exact ⟨7, by norm_num1, witness45⟩
  · exact ⟨89, by norm_num1, witness46⟩
  · exact ⟨3673, by norm_num1, witness47⟩
  · exact ⟨61, by norm_num1, witness48⟩
  · exact ⟨293, by norm_num1, witness49⟩
  · exact ⟨5, by norm_num1, witness50⟩
  · exact ⟨131, by norm_num1, witness51⟩
  · exact ⟨919, by norm_num1, witness52⟩
  · exact ⟨3, by norm_num1, witness53⟩
  · exact ⟨3, by norm_num1, witness54⟩
  · exact ⟨349, by norm_num1, witness55⟩
  · exact ⟨457, by norm_num1, witness56⟩
  · exact ⟨1091, by norm_num1, witness57⟩
  · exact ⟨461, by norm_num1, witness58⟩
  · exact ⟨67, by norm_num1, witness59⟩
  · exact ⟨7, by norm_num1, witness60⟩
  · exact ⟨331, by norm_num1, witness61⟩
  · exact ⟨7177, by norm_num1, witness62⟩
  · exact ⟨571, by norm_num1, witness63⟩
  · exact ⟨43, by norm_num1, witness64⟩
  · exact ⟨1621, by norm_num1, witness65⟩
  · exact ⟨109, by norm_num1, witness66⟩
  · exact ⟨2521, by norm_num1, witness67⟩
  · exact ⟨3, by norm_num1, witness68⟩
  · exact ⟨1061, by norm_num1, witness69⟩
  · exact ⟨5, by norm_num1, witness70⟩
  · exact ⟨967, by norm_num1, witness71⟩
  · exact ⟨1093, by norm_num1, witness72⟩
  · exact ⟨1423, by norm_num1, witness73⟩
  · exact ⟨191, by norm_num1, witness74⟩
  · exact ⟨71, by norm_num1, witness75⟩
  · exact ⟨67, by norm_num1, witness76⟩
  · exact ⟨4159, by norm_num1, witness77⟩
  · exact ⟨1289, by norm_num1, witness78⟩
  · exact ⟨89, by norm_num1, witness79⟩
  · exact ⟨193, by norm_num1, witness80⟩
  · exact ⟨4813, by norm_num1, witness81⟩
  · exact ⟨499, by norm_num1, witness82⟩
  · exact ⟨5167, by norm_num1, witness83⟩
  · exact ⟨163, by norm_num1, witness84⟩
  · exact ⟨2243, by norm_num1, witness85⟩
  · exact ⟨449, by norm_num1, witness86⟩
  · exact ⟨1231, by norm_num1, witness87⟩
  · exact ⟨577, by norm_num1, witness88⟩
  · exact ⟨2671, by norm_num1, witness89⟩
  · exact ⟨263, by norm_num1, witness90⟩
  · exact ⟨137, by norm_num1, witness91⟩
  · exact ⟨2707, by norm_num1, witness92⟩
  · exact ⟨1303, by norm_num1, witness93⟩
  · exact ⟨1291, by norm_num1, witness94⟩
  · exact ⟨1321, by norm_num1, witness95⟩
  · exact ⟨683, by norm_num1, witness96⟩
  · exact ⟨3347, by norm_num1, witness97⟩
  · exact ⟨4999, by norm_num1, witness98⟩
  · exact ⟨5, by norm_num1, witness99⟩
  · exact ⟨397, by norm_num1, witness100⟩
