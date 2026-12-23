import OMAReductions.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Fibonacci witnesses at the exponents `37`, `59`, `97` and `103`.
The quotients at `n = 37, 37, 14, 15` are primes with 274, 441, 268 and 306 digits.
Each prime has an elliptic-curve (Atkin-Morain) certificate from PARI/GP `primecert`,
which the kernel checks link by link. The chains end at primes below `2^64` with Pratt
certificates.

The elliptic-curve and Pratt checkers are copied from the merged proof
`proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H3.lean`, which adapts the accepted proof of
oeis-a113890.R1.H1.R1.H4.R1.H3. Its point-count lemmas derive from HexECPP
and HexECPPTheory (Copyright (c) 2026 Lean FRO, LLC, Apache 2.0).
-/

namespace OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2
namespace ECPP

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

end ECPP
namespace JacECPP

open WeierstrassCurve OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [hb, cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  haveI : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  haveI : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega

end JacECPP

namespace Terminal

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨4253, 2, [2, 2, 1063]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨28619, 2, [2, 41, 349]⟩,
  ⟨228953, 3, [2, 2, 2, 28619]⟩,
  ⟨19879736970901063, 6, [2, 3, 19, 31, 53, 109, 4253, 228953]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨263, 5, [2, 131]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨2551, 6, [2, 3, 5, 5, 17]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨15761, 3, [2, 2, 2, 2, 5, 197]⟩,
  ⟨4570691, 6, [2, 5, 29, 15761]⟩,
  ⟨2385900703, 3, [2, 3, 3, 29, 4570691]⟩,
  ⟨171784850617, 5, [2, 2, 2, 3, 3, 2385900703]⟩,
  ⟨276606454756807970401, 14, [2, 2, 2, 2, 2, 3, 5, 5, 263, 2551, 171784850617]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨1831, 3, [2, 3, 5, 61]⟩,
  ⟨523, 2, [2, 3, 3, 29]⟩,
  ⟨8369, 3, [2, 2, 2, 2, 523]⟩,
  ⟨117167, 5, [2, 7, 8369]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨2375837, 2, [2, 2, 19, 43, 727]⟩,
  ⟨898066387, 5, [2, 3, 3, 3, 7, 2375837]⟩,
  ⟨3592265549, 2, [2, 2, 898066387]⟩,
  ⟨249693420079281461653, 5, [2, 2, 3, 3, 3, 3, 1831, 117167, 3592265549]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨1669, 2, [2, 2, 3, 139]⟩,
  ⟨16691, 6, [2, 5, 1669]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨554711, 11, [2, 5, 13, 17, 251]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨10203269, 2, [2, 2, 37, 71, 971]⟩,
  ⟨218222964727551558391, 11, [2, 3, 5, 7, 11, 16691, 554711, 10203269]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide +kernel
theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)



end Terminal

private theorem cert19879736970901063 : Nat.Prime 19879736970901063 :=
  Terminal.certified (factors := [19879736970901063]) (by decide +kernel) _ (by simp)

private theorem cert218222964727551558391 : Nat.Prime 218222964727551558391 :=
  Terminal.certified (factors := [218222964727551558391]) (by decide +kernel) _ (by simp)

private theorem cert249693420079281461653 : Nat.Prime 249693420079281461653 :=
  Terminal.certified (factors := [249693420079281461653]) (by decide +kernel) _ (by simp)

private theorem cert276606454756807970401 : Nat.Prime 276606454756807970401 :=
  Terminal.certified (factors := [276606454756807970401]) (by decide +kernel) _ (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert49731267877678058827878859 : Nat.Prime 49731267877678058827878859 :=
  JacECPP.jsound _ 0 15244712075557884539347115 37368377295789100195722586 _ cert218222964727551558391
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1383481801907171703388020799 : Nat.Prime 1383481801907171703388020799 :=
  JacECPP.jsound _ 0 997907197555851868003769469 524690074342452223576918021 _ cert19879736970901063
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert154949961813602687467990943149 : Nat.Prime 154949961813602687467990943149 :=
  JacECPP.jsound _ 0 6534552576741759794010484443 5484556906213713576144761956 _ cert1383481801907171703388020799
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert136559687479305831004172617973653 : Nat.Prime 136559687479305831004172617973653 :=
  JacECPP.jsound _ 0 63593387782873438337812157940843 112215841833910445417226980037329 _ cert249693420079281461653
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert165004915360652261150213925092857 : Nat.Prime 165004915360652261150213925092857 :=
  JacECPP.jsound _ 0 146881492069197616706695560306033 82816824110350947089288389927032 _ cert49731267877678058827878859
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert666547834586491759720802407082202811 : Nat.Prime 666547834586491759720802407082202811 :=
  JacECPP.jsound _ 0 191446869502109073052395560916991381 611352257707810432015749328408136429 _ cert136559687479305831004172617973653
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2287591830088063631265403332165308599 : Nat.Prime 2287591830088063631265403332165308599 :=
  JacECPP.jsound _ 0 1988580306217000896743204628365631630 402507625239062917044985457179390405 _ cert154949961813602687467990943149
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert21329530706767736301837345721260358667 : Nat.Prime 21329530706767736301837345721260358667 :=
  JacECPP.jsound _ 21329530706767736301837345721208690792 3113228365955821989676432787657544758 12674195527443383376248559905700994671 _ cert666547834586491759720802407082202811
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert316647942915348492018736135990327887847 : Nat.Prime 316647942915348492018736135990327887847 :=
  JacECPP.jsound _ 0 295344284863226575073648701790402358622 241889099960651546202262045758134924005 _ cert276606454756807970401
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert241132164742444248518610368620946121254448019664753 : Nat.Prime 241132164742444248518610368620946121254448019664753 :=
  JacECPP.jsound _ 100431641029029258930798444636983337381325676181864 152043436785407857563721290570145738413061789899980 51569991083308101234830826134202430588347161280535 _ cert21329530706767736301837345721260358667
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert455105607051663819231972048918882387018337712405137 : Nat.Prime 455105607051663819231972048918882387018337712405137 :=
  JacECPP.jsound _ 0 327740881352802707817418997394818746087288658810198 13189857381281349637945520553846483479815324173563 _ cert316647942915348492018736135990327887847
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert9020585919648606351017775638559375463948971553233253 : Nat.Prime 9020585919648606351017775638559375463948971553233253 :=
  JacECPP.jsound _ 0 7329464242789750693087804164625442074144445559594702 837236902715590165428976893837615950233362936933433 _ cert2287591830088063631265403332165308599
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert49151405561579692477052980947545299229153573960888827 : Nat.Prime 49151405561579692477052980947545299229153573960888827 :=
  JacECPP.jsound _ 49151405561579692477052980947545299229153570569794043 11124160570916481012375730326282290509880381918078202 37907879711208788327380209794241917940223387561847907 _ cert455105607051663819231972048918882387018337712405137
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert306935420771254337795790829328503764792107643877471033 : Nat.Prime 306935420771254337795790829328503764792107643877471033 :=
  JacECPP.jsound _ 278248225586061564850460567842439515509392452489929961 28271421819432925695906009431992969250969208245647629 210732227169642064500983157207952562576711939144682072 _ cert165004915360652261150213925092857
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert22806252180572977309352583167043053613770487233761756367 : Nat.Prime 22806252180572977309352583167043053613770487233761756367 :=
  JacECPP.jsound _ 22806252180572977309352583167043053613770487233710088492 2298813895091294486743297554819853006306925999227704029 3053914203063727476650023912585873742576899716762723341 _ cert49151405561579692477052980947545299229153573960888827
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert12980659220718023133539983214831380749163858515330005470189 : Nat.Prime 12980659220718023133539983214831380749163858515330005470189 :=
  JacECPP.jsound _ 0 8643029737779584536219212582539818363652675796105209179611 7308960824766151061087526917341184115038131680247499677309 _ cert9020585919648606351017775638559375463948971553233253
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert25715415043628795039590718639945965046542874797822639058111 : Nat.Prime 25715415043628795039590718639945965046542874797822639058111 :=
  JacECPP.jsound _ 25715415043628795039590718639945965046542874797819247963327 7585389393784437089457061724364456327976443234466966990625 10172918571726879661425919134698901817088427849026094323034 _ cert241132164742444248518610368620946121254448019664753
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert77146245130886385118772155920318169539932908524761801928953 : Nat.Prime 77146245130886385118772155920318169539932908524761801928953 :=
  JacECPP.jsound _ 15346854738706771724751569324344588593237439093944040553309 28644781111720126539630743569332090854942390748840488123194 40348262707003874787837059698736075642084293544127540061098 _ cert25715415043628795039590718639945965046542874797822639058111
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert925754941570636621425265871044263576632153176555334290844957 : Nat.Prime 925754941570636621425265871044263576632153176555334290844957 :=
  JacECPP.jsound _ 925754941570636621425265871044263576632153176555330899750173 71814804967817030444202878687623139971713797066216176638112 644527935996580412597585390597832104885289777603459899533640 _ cert77146245130886385118772155920318169539932908524761801928953
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert121633657671999908249934732167803722441556893673784762848231453 : Nat.Prime 121633657671999908249934732167803722441556893673784762848231453 :=
  JacECPP.jsound _ 121633657671999908249934732167803722441556893673784762848231452 85228993148521769892588679268596566222069050981581029516062644 112674922482967374692606347200333407796491784593661894859063966 _ cert306935420771254337795790829328503764792107643877471033
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert5958306924739268597352439188580251691156026564035613280806477024977 : Nat.Prime 5958306924739268597352439188580251691156026564035613280806477024977 :=
  JacECPP.jsound _ 1 1199567389502603709063915746787582699450023970673262301430566303431 634342452754260483076953409482839400122932133789290214834068110676 _ cert925754941570636621425265871044263576632153176555334290844957
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert31920563637238997828219994895706317349910319888426381909866006480991 : Nat.Prime 31920563637238997828219994895706317349910319888426381909866006480991 :=
  JacECPP.jsound _ 31920563637238997828219994895706317349910319888426381909862615386207 10909201419528709745354247106970058016584345982312467131297245006112 29459662000852954331806963992631284952060387242526708356726248019471 _ cert22806252180572977309352583167043053613770487233761756367
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert449404666449854192618211594072573878956686835670446666956841232493733516897 : Nat.Prime 449404666449854192618211594072573878956686835670446666956841232493733516897 :=
  JacECPP.jsound _ 0 151746366971460902408743612572374488538331360438486447340072173460299471283 226102433471706703400122734743977309540530581695839444699759656912594947057 _ cert121633657671999908249934732167803722441556893673784762848231453
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert10174305627061920924006426515211873455415979016768823524509254587544357542341 : Nat.Prime 10174305627061920924006426515211873455415979016768823524509254587544357542341 :=
  JacECPP.jsound _ 0 7397173031813328588372237489101899308712348077711092752138648254503220896613 812386199841632065626940145128088078094961031095433262689221482060255808994 _ cert12980659220718023133539983214831380749163858515330005470189
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert10615087580111226099064081157922464028843466991936541033356210570441805150367 : Nat.Prime 10615087580111226099064081157922464028843466991936541033356210570441805150367 :=
  JacECPP.jsound _ 0 5239699932883550907726305574169625083992916979944045162586772029654863887592 4536361891278602339475543545144110320348515768721364773049990084789099115396 _ cert31920563637238997828219994895706317349910319888426381909866006480991
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1247442632064350846257614561354416282813601967970592812885862498597194309539609999 : Nat.Prime 1247442632064350846257614561354416282813601967970592812885862498597194309539609999 :=
  JacECPP.jsound _ 0 1011437898151177331913729540687617527310871902906407197611820057190852227998210687 1013210065198894434389355412008971196063913569209550463904659663269341792068064835 _ cert10615087580111226099064081157922464028843466991936541033356210570441805150367
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert8757726880300462611836087745072409102344803518361162234628063572564544155020581433 : Nat.Prime 8757726880300462611836087745072409102344803518361162234628063572564544155020581433 :=
  JacECPP.jsound _ 0 6818015741375049131855807534099161942949065026319453134264701163198878753616438340 6842828223791528868652951409258516061683950036671780245456345696066363917315532935 _ cert10174305627061920924006426515211873455415979016768823524509254587544357542341
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert222932470742051433134439926187647702038498265378454725123389973261268168891492319394261 : Nat.Prime 222932470742051433134439926187647702038498265378454725123389973261268168891492319394261 :=
  JacECPP.jsound _ 11902710612937039454096508874388956901607012315884887451315697254067209764122416808246 184699961258133285126996640517297615982846820042754194253177013953653537523383862765067 28143409206575898339747625849571893492453874900634475686738603734957792131832227948597 _ cert5958306924739268597352439188580251691156026564035613280806477024977
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2035591856314192483133330532592872743290629544621611076459840327635233607680901733365691 : Nat.Prime 2035591856314192483133330532592872743290629544621611076459840327635233607680901733365691 :=
  JacECPP.jsound _ 0 1472121714971551387614570335100039844526308553672117514678846536529622881805803528701714 1039336858211943195068166320019918411655175675931610137423745488898297289392119180259268 _ cert1247442632064350846257614561354416282813601967970592812885862498597194309539609999
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert380564525544872348000540242092446574525453640063733149779203878311654397555598839286956189 : Nat.Prime 380564525544872348000540242092446574525453640063733149779203878311654397555598839286956189 :=
  JacECPP.jsound _ 0 380274357249635583268851367647525984192294952436244044320528322086586058307115664449437795 338737357774534584912103458781738645189763703243521449849647185603640805327182175705693771 _ cert449404666449854192618211594072573878956686835670446666956841232493733516897
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert26094252006091633441286164097308035696242580141570792095021715777673282426411399923039213301 : Nat.Prime 26094252006091633441286164097308035696242580141570792095021715777673282426411399923039213301 :=
  JacECPP.jsound _ 0 25755718933871779031393369178615453848483114453846195435083947492165442875890034394707940226 18064077585765187552918264585614864660870042371498506522297231077430344531398188779466386691 _ cert2035591856314192483133330532592872743290629544621611076459840327635233607680901733365691
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1462067645590761878279469887023364061942303840586979212803924009969581746567158244051091721319 : Nat.Prime 1462067645590761878279469887023364061942303840586979212803924009969581746567158244051091721319 :=
  JacECPP.jsound _ 0 228204057410191463161891777187782019354032512393342338840643416060024361838375652947242474851 1261098868813481535350207344905779063906681037146101992021589498685323614781204442509094771488 _ cert8757726880300462611836087745072409102344803518361162234628063572564544155020581433
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert5133062050140233753589908575176711617204405798145482574625085948648997101466939992336647127297 : Nat.Prime 5133062050140233753589908575176711617204405798145482574625085948648997101466939992336647127297 :=
  JacECPP.jsound _ 1285563616391105412031616208015927578255424467982197422595067940689780834588095315176098482203 1520115261299777466641868581738648475437262742924903118505666804677291806097950586377921475711 96441385615575126685767260942289765225164196936509280136699910502601000052804372807615978092 _ cert222932470742051433134439926187647702038498265378454725123389973261268168891492319394261
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1440558890400041741205752989737621959929264698257312526186146009836343286809513163697144936123303 : Nat.Prime 1440558890400041741205752989737621959929264698257312526186146009836343286809513163697144936123303 :=
  JacECPP.jsound _ 1135418796818139249683761360535254968104633529598549751575369216541553763344885290781676288435658 93574755717736077848494009185564555464998149875519363310204999787038900057420350877930143820750 959459080665496648306322275423709990392300212915525455271512263369349014190457740840135525420966 _ cert380564525544872348000540242092446574525453640063733149779203878311654397555598839286956189
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert223560251469757600670101288174671321064103485726601479086644141056970150181899328258808636827710827 : Nat.Prime 223560251469757600670101288174671321064103485726601479086644141056970150181899328258808636827710827 :=
  JacECPP.jsound _ 223560251469757600670101288174671321064103485726601479086644141056970150181899328258808633436616043 85165224972264193414431746342427825134021219417748822576656233066214895355037102804132482087869263 54759079541836422780697749780892918296410954082037077823829000995474380949436469121685113180512144 _ cert5133062050140233753589908575176711617204405798145482574625085948648997101466939992336647127297
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2957362241192286491648302867963087037331705589199288130698874492566454672837071867170175590973205488089 : Nat.Prime 2957362241192286491648302867963087037331705589199288130698874492566454672837071867170175590973205488089 :=
  JacECPP.jsound _ 0 2264581355406649635264962693030674591705832407071293084990147937735550806143312971262270053675566400899 556179578741057512180020068788638657143330211638540492724908503622317576022471935250004168371519078700 _ cert1440558890400041741205752989737621959929264698257312526186146009836343286809513163697144936123303
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert539832239894469525065585591493471204822645011289305451587814201241085438481353547659776412783128964883253 : Nat.Prime 539832239894469525065585591493471204822645011289305451587814201241085438481353547659776412783128964883253 :=
  JacECPP.jsound _ 0 344358446639526329402358923257784979474529335640157937767222022691298765499792352625469550001255200705716 73754793825784688101534857329508834286130311259007455636708901143241781336764579409069994898178429712284 _ cert1462067645590761878279469887023364061942303840586979212803924009969581746567158244051091721319
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert774828907192379060811855351406328803780906864370213444170958019288689579192711373874756879991977858562879 : Nat.Prime 774828907192379060811855351406328803780906864370213444170958019288689579192711373874756879991977858562879 :=
  JacECPP.jsound _ 611427108080041877108793141832879276036188603662230229882859822523429379471679428570226735574443975352663 102140309054611732368090478102429523965995210069685463449815921330391668531015180370886214577722582941126 317451628162196107652699198007250674725673707509426356221862605333601077179953806381620540316748127722900 _ cert2957362241192286491648302867963087037331705589199288130698874492566454672837071867170175590973205488089
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert796486332264543614986797703897668601190730894922420464105712023680505915657988243471951737551707496981851 : Nat.Prime 796486332264543614986797703897668601190730894922420464105712023680505915657988243471951737551707496981851 :=
  JacECPP.jsound _ 254019172808201173451657562841866339265526917450337361872092050947057634124166391421314767130528743800691 455556397202764937158107005275401139442740733419579606869152526908836031211198087216252504415577151462561 252267871455451982694617250531351549607668681205241863873686085263642232407247957184835374513012114972321 _ cert26094252006091633441286164097308035696242580141570792095021715777673282426411399923039213301
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert10260782554636543153496384604440379736987903055433832050078831199524026616574892970628408778175036906065659183 : Nat.Prime 10260782554636543153496384604440379736987903055433832050078831199524026616574892970628408778175036906065659183 :=
  JacECPP.jsound _ 0 6979525242069996073069522537066779219317290388984817944944163148741011278502472544642780237298852531704894231 97806330444451838042142746945562473923086032950186593174344260081944206639411785717454730722919967699526820 _ cert223560251469757600670101288174671321064103485726601479086644141056970150181899328258808636827710827
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert3630140181157784582220022987470476899966785864671651292378279041772118689905822296629858873269224911030709624711 : Nat.Prime 3630140181157784582220022987470476899966785864671651292378279041772118689905822296629858873269224911030709624711 :=
  JacECPP.jsound _ 0 124576575855686020034407645584925930345959144977785843787296692729829807315936439849022194750180061625547692006 2211222049885863239958118639535751850023142427862900319374968280187594467843731552205392457298760369333683452740 _ cert796486332264543614986797703897668601190730894922420464105712023680505915657988243471951737551707496981851
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert56662614372965405080000485100111619616972301634483612894309039136334063152583763435474828329896948183686585066221 : Nat.Prime 56662614372965405080000485100111619616972301634483612894309039136334063152583763435474828329896948183686585066221 :=
  JacECPP.jsound _ 0 56372318086631059899316500528582677777995393170130764124607669897488582492507898340239933835857495846277089072327 17769551850595939339247536082831304617929835962880428103678505987400671708166634008971919302995719969110715771073 _ cert539832239894469525065585591493471204822645011289305451587814201241085438481353547659776412783128964883253
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert533630606630194333586343379158160104295117522106732739980821981619983304934484522466004914046179035821332943834367 : Nat.Prime 533630606630194333586343379158160104295117522106732739980821981619983304934484522466004914046179035821332943834367 :=
  JacECPP.jsound _ 0 18488519238193380565916246610211728155958989145762593851911650129456731869977377912083851574822569447592245960186 341969728559540913553710895066386684204887884619412018335624494263249790858034846933229804117728381561780649077729 _ cert3630140181157784582220022987470476899966785864671651292378279041772118689905822296629858873269224911030709624711
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert189438865353718988423151899601146837024766720347890122693200364961629613137886399622783692798373681376790736207901007 : Nat.Prime 189438865353718988423151899601146837024766720347890122693200364961629613137886399622783692798373681376790736207901007 :=
  JacECPP.jsound _ 189438865353718988423151899601146837024766720347890122693200364961629613137886399622783692798373681376790732816806223 180990278473693296858098516782249009965630819836814931634938444813134469444813009900836137774420835507601504101833463 187699058398187555734117410969305804662183151019442694166973650334238865127270096207350684175615461975996023244844066 _ cert533630606630194333586343379158160104295117522106732739980821981619983304934484522466004914046179035821332943834367
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert582364888271301627228570882837575002336452454032927668128462214829797854970950144757000081322754797241808088152253377 : Nat.Prime 582364888271301627228570882837575002336452454032927668128462214829797854970950144757000081322754797241808088152253377 :=
  JacECPP.jsound _ 553705958205977292884855933867103651440301038197831376428683213528877539694577972008985026669269634722783350084578290 330504152154522630917070516266322972278697147574026386344957842500936945045183075200027070218647080567060860158107656 434280118653127153168107865481781371821224172421443247753919931295673494003915222607550864586412719659667680828749915 _ cert774828907192379060811855351406328803780906864370213444170958019288689579192711373874756879991977858562879
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1828625749171887109497712572109985507336460705663392877923373094957389435747725723688553367626321547386523368929567764929 : Nat.Prime 1828625749171887109497712572109985507336460705663392877923373094957389435747725723688553367626321547386523368929567764929 :=
  JacECPP.jsound _ 997707645429523303843857800080878132128447245550785884716818665057265154031365886756259263190639903803306302769365888100 1505015277692616376007614783610814241667963568059706443539502235274970279553858710614504765515176098028171119324813635827 372390955530854465544268322117510314484427888070932198689067211036931307993676312691817046473687317496353505056287031115 _ cert582364888271301627228570882837575002336452454032927668128462214829797854970950144757000081322754797241808088152253377
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert33376077173885283522552249866151455479905080799768246807857405729966160067281448049019661904150447084049937819335696509733367 : Nat.Prime 33376077173885283522552249866151455479905080799768246807857405729966160067281448049019661904150447084049937819335696509733367 :=
  JacECPP.jsound _ 0 18537685997992781549323449983841241258852530895883407204332461438769876258869356415203408888645577028627558204753773046001756 1121358021090020384622280886425016056158267679992877269336914106313583751702551844424063504863566453225881006186752399818232 _ cert1828625749171887109497712572109985507336460705663392877923373094957389435747725723688553367626321547386523368929567764929
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert443001744905351274326823378304985971675960176341345858870264362559875781582122405870544863046585784883069252937989212742695409 : Nat.Prime 443001744905351274326823378304985971675960176341345858870264362559875781582122405870544863046585784883069252937989212742695409 :=
  JacECPP.jsound _ 0 185588182790821829560258973084879374137935160319095035454053233287198470309461502456947218366275605368854942629274046137134982 82817393159765425593942283547951963085570055081460180560960454508421397626932457614357989742500772278850936994462136328214301 _ cert189438865353718988423151899601146837024766720347890122693200364961629613137886399622783692798373681376790736207901007
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert911431260891582428384616353248201507395551697599670936468218848332246253442436119407299036173800428871912742364976595667427021 : Nat.Prime 911431260891582428384616353248201507395551697599670936468218848332246253442436119407299036173800428871912742364976595667427021 :=
  JacECPP.jsound _ 51667875 279878236588429871665344266063582560165428990163896560190985169280653332963534205281344904751264292505935399246066201966315442 378677673657319733929306038796975045666533020529263013293455649036194298771197607618519521590226596993329206177705572187004259 _ cert10260782554636543153496384604440379736987903055433832050078831199524026616574892970628408778175036906065659183
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2658010469432107645960940269829915830055761058048075153221586177145063161472089628258287694615035618454638979774657804696995359 : Nat.Prime 2658010469432107645960940269829915830055761058048075153221586177145063161472089628258287694615035618454638979774657804696995359 :=
  JacECPP.jsound _ 1592381965638728716946148963966692820084605924837024736548906016429371129367526677113220876487892298334212071208173974485736928 1287501762882793592212021334355850264942575157090708833286668234267175487126170442464124605804417922788495579078587029290277692 507138517549392779498963991089003502730691638600544042932723289932347194543313488439393918940042055375099751718776009466664428 _ cert443001744905351274326823378304985971675960176341345858870264362559875781582122405870544863046585784883069252937989212742695409
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6551235361204459266621139682144786054675644891586660127494818282216661107083937308054298033692903523587107487758922872589424181 : Nat.Prime 6551235361204459266621139682144786054675644891586660127494818282216661107083937308054298033692903523587107487758922872589424181 :=
  JacECPP.jsound _ 3756794888640567528176136428749363300525273712317828884687913823721152969595579979045616345423469009315525015721723834146809243 73381320195966746158699839604092221907986655036595284191240466593800290229590392446264111520297044058353860677073167716508566 3024743986618876774748215815612088864200726016695061005839607949441317173799227053902789512925516820928723283726310228509071681 _ cert56662614372965405080000485100111619616972301634483612894309039136334063152583763435474828329896948183686585066221
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert989236539541873349259792092003862694256022378629585679251717560593907436932816922507620898568041740518721052773126083400725787151 : Nat.Prime 989236539541873349259792092003862694256022378629585679251717560593907436932816922507620898568041740518721052773126083400725787151 :=
  JacECPP.jsound _ 185352944040640554915122662740537830826304946806077155387079667307646855749670878375488595717712396716526383030585390428151054643 349544561139581889942278569612334688272721444242982636665076327054308044269956814059662914725796079459915163121558955592383467024 182124938712879112854926565308927706515001718330258206916440489350895027092343044914984736207557793765906325353867927194130809026 _ cert6551235361204459266621139682144786054675644891586660127494818282216661107083937308054298033692903523587107487758922872589424181
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2535947719748977727327042497080053738818667944247191160707813544675295252810171353565592278852532829396867460323968350449913688393 : Nat.Prime 2535947719748977727327042497080053738818667944247191160707813544675295252810171353565592278852532829396867460323968350449913688393 :=
  JacECPP.jsound _ 0 2199561930549336328379172666729365189199224270822974231574854889338148407769786760730023248753394559227749275388677726778101662893 1691104572549333659335226123150146390538523340419531333336797539090251412423360939542672632382123772577533968949126988288092114801 _ cert33376077173885283522552249866151455479905080799768246807857405729966160067281448049019661904150447084049937819335696509733367
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert21553806896624960901097264648050787465922166419711841417473842310569563555560376770357166634247971252421495290548781203182065943239 : Nat.Prime 21553806896624960901097264648050787465922166419711841417473842310569563555560376770357166634247971252421495290548781203182065943239 :=
  JacECPP.jsound _ 21553806896624960901097264648050787465922166419711841417473842310569563555560376770357166634247971252421495290546432925226506519239 18096665327465532611833532361575943549826195333194446289601009602896915708179230946113855130897914932947653526269597099986628309891 17756883937301057536562372575700359929069781033812793999885654350807981091248391334634163791888659626914036817954642490586005471272 _ cert2658010469432107645960940269829915830055761058048075153221586177145063161472089628258287694615035618454638979774657804696995359
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert796287584001179006380691344083136873989061734493618024462253453029777349399793685253670883307043725461162842288234524651237068854001 : Nat.Prime 796287584001179006380691344083136873989061734493618024462253453029777349399793685253670883307043725461162842288234524651237068854001 :=
  JacECPP.jsound _ 402007773300415573655778889797154388568303190597444178777077162676569060510121640283487109176157996757166766845652697044542059737858 403557910857169083232336031686672414856770739487395661392262886629701316590312845057670461196647278757602205054243091509582367732643 644008533079253657240799324103506766585818650806892062558729023220225037887978304137109930215132441407268740712679399203383481256692 _ cert2535947719748977727327042497080053738818667944247191160707813544675295252810171353565592278852532829396867460323968350449913688393
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert862152275864998436043890585922031498636886656788473656698953692420972564397843520060387108121555578323661126719188246172434189376993 : Nat.Prime 862152275864998436043890585922031498636886656788473656698953692420972564397843520060387108121555578323661126719188246172434189376993 :=
  JacECPP.jsound _ 733022646206381540603460250926029587390678582459001793636022000667460417680550844232756231868299043446991699721752447285734849744142 628349318862446994422312849311670074658221576984857706521831030270251776358014416620307031046113226058879963471378546539768411510798 78443578773257986767612909816144812886786788441037779946043506985775887659154139643993460278892369452342768169535808097255326761006 _ cert21553806896624960901097264648050787465922166419711841417473842310569563555560376770357166634247971252421495290548781203182065943239
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1465059315061514430253752088257720650193169142750416390971793707239393430076892162357470199161510932687886061227161406426630341280997 : Nat.Prime 1465059315061514430253752088257720650193169142750416390971793707239393430076892162357470199161510932687886061227161406426630341280997 :=
  JacECPP.jsound _ 1017440286999045710063650494533122948195301498657179026097771836353569704238886583716518754647798346104854050042806275957642388398687 1181344134366956122492386902978618670931120906516289488311709719733454296071130919172647005281357883554123178755844746706109936657259 936245300497961880984697144244347897384981479602357027837494764532003570073025408294137894003107123492439501663285196809091846324116 _ cert989236539541873349259792092003862694256022378629585679251717560593907436932816922507620898568041740518721052773126083400725787151
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1145568356266315287656818261156697477579999068344754070711285133060804633903425084604646894247543305517564292092312145998370470524965521 : Nat.Prime 1145568356266315287656818261156697477579999068344754070711285133060804633903425084604646894247543305517564292092312145998370470524965521 :=
  JacECPP.jsound _ 1 605456387463363983126632411538657636454605849812686077820317489797422933631946401827055751658616051805005073936158070207066892600833438 51024100996010616077613595235875358354910384757350644790943364473714284709773776301092020083918637659982717241763263449497804953984800 _ cert911431260891582428384616353248201507395551697599670936468218848332246253442436119407299036173800428871912742364976595667427021
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert4031843235049287712058325746885247229331601480849145907954376282322931765435787402153906857639957482468621157080840953278090398313373377 : Nat.Prime 4031843235049287712058325746885247229331601480849145907954376282322931765435787402153906857639957482468621157080840953278090398313373377 :=
  JacECPP.jsound _ 3848852185888562073940909460691508472266883066332517768763089065890340939523650238856636739813349712261778039101258101018095243484340059 2528760277784691198980916638770135993480453807166798323762059746146264381521867377901536838860667542207081998849522689828874163625561340 3962245682353020090594206088825879653098250482804544285046867254421285976698651303505229706320719175997793248441286547441198970356959336 _ cert1465059315061514430253752088257720650193169142750416390971793707239393430076892162357470199161510932687886061227161406426630341280997
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert197560318517415097890857961597377114237248472561608149489764437833824284026818623331008586571365539488707905805866282630072722120166167263 : Nat.Prime 197560318517415097890857961597377114237248472561608149489764437833824284026818623331008586571365539488707905805866282630072722120166167263 :=
  JacECPP.jsound _ 105702563261967102921536105640840351135940786419057259181783777675795787872317633655257147905121158039839543318302549867703496004286687317 69296339787869277290985330951011387240152227126838395864524540895919133033741562338450744755692679636857245563716320371746248437214855551 49922369423197658224318464671450364902560750363292572785686227820333077503949822312596965005266449846010018731180875575695856045076109004 _ cert4031843235049287712058325746885247229331601480849145907954376282322931765435787402153906857639957482468621157080840953278090398313373377
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2702395752432237763582434278068649349611217802225274852807921628890440661123941240242696181409726011740341569450012430315001657445089117911 : Nat.Prime 2702395752432237763582434278068649349611217802225274852807921628890440661123941240242696181409726011740341569450012430315001657445089117911 :=
  JacECPP.jsound _ 1565480682848854417011512335906664271428651796204995744094201964936558241537117425835897283658218263355897995103620861514042486712437218626 1961387469194773524756057743665976842547304175780144892902989416451928745913689212124774497252858388246548267964402111735147987168326990231 1402483452716048293826708009372143644278095326332729715958312293448994731531037814605405732204323945744078330699095456255402628981375408210 _ cert1145568356266315287656818261156697477579999068344754070711285133060804633903425084604646894247543305517564292092312145998370470524965521
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6682315578210198669321561451628945331880270899245250621804522652022909684968549533894372615475811560086421944548749508081944123674989679826969 : Nat.Prime 6682315578210198669321561451628945331880270899245250621804522652022909684968549533894372615475811560086421944548749508081944123674989679826969 :=
  JacECPP.jsound _ 1 6388529077408058177523762298799444643287177772231691822844396319719755670706191479619724872424521384824550371508914578895402254241880408783731 6612449451075690130010895727990301051387009830853234152768907819858236804109533705737107267165742361883364699565722478425593798758458195472011 _ cert796287584001179006380691344083136873989061734493618024462253453029777349399793685253670883307043725461162842288234524651237068854001
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert12428318065435861474715615244837718358861990672434039048063631571267136728010049433498312117958175248375986078757910868403777988766161070641731 : Nat.Prime 12428318065435861474715615244837718358861990672434039048063631571267136728010049433498312117958175248375986078757910868403777988766161070641731 :=
  JacECPP.jsound _ 9276200816918922619717828097157671421986383971680083550742677846851436319976300619028623319050967173267059580386541591675475420421200836586538 6015045595389071138479888808579299628915221888210834438663274148376903070079282263251600233832838251174974850608173462181566336943763453866090 4036950695125294951348550538271977065265636458735910312127822101722941396271738087090775583771075360247557216549563855404536817538163142625583 _ cert2702395752432237763582434278068649349611217802225274852807921628890440661123941240242696181409726011740341569450012430315001657445089117911
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert26729262312840794677286245806515781327521083596981002487218090608091639027283252274793511104431076233196372898306382134259100053787797207607897 : Nat.Prime 26729262312840794677286245806515781327521083596981002487218090608091639027283252274793511104431076233196372898306382134259100053787797207607897 :=
  JacECPP.jsound _ 10576194819817274198965633586768604221271274276133719154009562847512329616790491791214261208640930515568539016664599523094636668382517771286816 18761380281861578267805009357195586188512965126820656654615792352597715723753577738722554931084316519404141057794341189333831244854746047516887 12828280139523018145084333147473925002103717183742268742871319762289531743080315350027265134792570340387442020524343425518372954537257191790055 _ cert6682315578210198669321561451628945331880270899245250621804522652022909684968549533894372615475811560086421944548749508081944123674989679826969
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert726632695438509550449697023739446996702162268356303437942542691080893751972478506930215345179923527490697018992853656301632074233918791145591077 : Nat.Prime 726632695438509550449697023739446996702162268356303437942542691080893751972478506930215345179923527490697018992853656301632074233918791145591077 :=
  JacECPP.jsound _ 11544116434324075868824576492681187044104350004732504237026411856521038089386299320581886662867932307337924784969951679805063969420475639472598 303818022410429197670010659148276344239596758186228616445661442999230623189719765241450732592057877918025704681004305243759635324102288303179735 155055485507618549951256718653096999797535665643696191028700162239663844321698380164309642468985927258860545283142963733010419439546188795676255 _ cert862152275864998436043890585922031498636886656788473656698953692420972564397843520060387108121555578323661126719188246172434189376993
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1203230887688739681224105353902420301309084132326335051096523785257378074546545910531075773911331480642857509608208224749497362828394071423361094633 : Nat.Prime 1203230887688739681224105353902420301309084132326335051096523785257378074546545910531075773911331480642857509608208224749497362828394071423361094633 :=
  JacECPP.jsound _ 78244935942864543583486985912823947795791834817009677027101500466775419829476940544613668183445471608930215200556938166920040566224154155133248563 304480582380093199740157863145191776694944429722868546605384291571174398874284931151526219408964432745289459444964533670094733046316523114869709707 70558950680006641960866920845251796641887653075531078534217968888654870078862430510150505306332127724886652828781066211246899253513813471345526816 _ cert197560318517415097890857961597377114237248472561608149489764437833824284026818623331008586571365539488707905805866282630072722120166167263
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert19066841928306490603800049902923089193464737921669402211612320213962652051783747408328758472687277811113734908779661549871874089134675930562266498449 : Nat.Prime 19066841928306490603800049902923089193464737921669402211612320213962652051783747408328758472687277811113734908779661549871874089134675930562266498449 :=
  JacECPP.jsound _ 1 18646567120645857218074771017088878029928458398875407596892313548915100732583077443135763178534438425947208755888045849792783265638318897002933738196 6187596791948912852715089354886769268602738456165285029436140067596102031209895393468946386018054223448511133088790915213453177536722913847892182614 _ cert726632695438509550449697023739446996702162268356303437942542691080893751972478506930215345179923527490697018992853656301632074233918791145591077
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert32738128601976267118790986190880744841306465901736158562691103485242755814587438399132269508979008793094711932305516360434872073738621630742623969249 : Nat.Prime 32738128601976267118790986190880744841306465901736158562691103485242755814587438399132269508979008793094711932305516360434872073738621630742623969249 :=
  JacECPP.jsound _ 0 10517151184629094839531675853635694296290996171131098063160342888721884207921933081256985124008265694177118657196242550752969912077325954041618565779 28884233273315704828684313421535101508508464021397669948383998268592719539832904160679533192160212508743284381126387673319282915244649533016914501954 _ cert12428318065435861474715615244837718358861990672434039048063631571267136728010049433498312117958175248375986078757910868403777988766161070641731
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2463603818425662133725503114201625293893774629664753846195886851894351794442294731913201810245208697501468959250342449431361386288242268335209973569463 : Nat.Prime 2463603818425662133725503114201625293893774629664753846195886851894351794442294731913201810245208697501468959250342449431361386288242268335209973569463 :=
  JacECPP.jsound _ 2463603818425662133725503114201625293893774629664753846195886851894351794442294731913201810245208697501468959250342449431361386288242268335209921901588 1560361275055752607755198711765190328733495127046941171193566389713560235551560071281849076082310396100005593156787349291265075226655897069531771390581 1178471362352085733962177252509550265955803568454807098867529122428042443376000213095032481687850699314723395766858257610185661714688957116751299984446 _ cert26729262312840794677286245806515781327521083596981002487218090608091639027283252274793511104431076233196372898306382134259100053787797207607897
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert35187653338573732256001360980141814072684783035501679185215851905607026680019630186946144352390220072911674376987802158050095411955694184990588857886643151 : Nat.Prime 35187653338573732256001360980141814072684783035501679185215851905607026680019630186946144352390220072911674376987802158050095411955694184990588857886643151 :=
  JacECPP.jsound _ 35187653338573732256001360980141814072684783035501679185215851905607026680019630186946144352390220072911674376987802158050095411955694184990588854495548367 22665205946116406037939546976868226849036054085199812562251803850977157004540389131372181099786950911871902379125224155187418201876001998306423960733974679 23366809263668866399356828420132620758279229963073543268484464742598112865424284379483839491357186680396061719576524079123125281373478030391675172588377882 _ cert2463603818425662133725503114201625293893774629664753846195886851894351794442294731913201810245208697501468959250342449431361386288242268335209973569463
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert52017111542156779840716499703310250822692374014173858881958885775647407244202333754155449142415647335895799423935326707399699600574974154068335514849319967 : Nat.Prime 52017111542156779840716499703310250822692374014173858881958885775647407244202333754155449142415647335895799423935326707399699600574974154068335514849319967 :=
  JacECPP.jsound _ 6600316697743291815053849411263870770786468587009721480503264021947573466732563849465414759568932715386768469278345549158164026481918337269340306897920898 13280666060553829758571385929720122484839782045090485330390931267519513634714060771756213046128454817217023685984033702163328597250799086551751448713870734 10771856710350412400576599229393499363821251077207206165641217493799655552830934189805306842289686737648652815723644226380723295910878859961199501960936498 _ cert1203230887688739681224105353902420301309084132326335051096523785257378074546545910531075773911331480642857509608208224749497362828394071423361094633
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert62264482515961665469337650144862370234762771694966109081704786273449946471310208963750235973975683995778281615314844172807149736450288273201825366383740482153 : Nat.Prime 62264482515961665469337650144862370234762771694966109081704786273449946471310208963750235973975683995778281615314844172807149736450288273201825366383740482153 :=
  JacECPP.jsound _ 0 52562234616701481725704201534987169345403931975092389872466490073321091813750685620517150071745866138558974599413225256861328043301686244783470985094149313269 21269947202201682585803924832160613508213008222326163021748577429568015839720449878355582185571069628867491115753374001080251047600907827661567808002354107874 _ cert52017111542156779840716499703310250822692374014173858881958885775647407244202333754155449142415647335895799423935326707399699600574974154068335514849319967
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert123635338770412665654686381939826277925785253673538699985174417255540848942916971923250755925640238812212862373020899406718100360899713172635725783730229440929321 : Nat.Prime 123635338770412665654686381939826277925785253673538699985174417255540848942916971923250755925640238812212862373020899406718100360899713172635725783730229440929321 :=
  JacECPP.jsound _ 76594435310715143205292329536316065399649878525467152133389495337714789279524621179430910304505045553768366043643687072500358377957185458777551309171753840921394 81007113021294119454119216448386723853337642995182626104818594217824163278046935341961102299130589320399088238991188267799418836976130564349117917472374735807387 84257382808560744446597448124496534663983253556699252388643250883421137837341330386682515103481831757798792062052187194529776339091068280779268100500980135854517 _ cert35187653338573732256001360980141814072684783035501679185215851905607026680019630186946144352390220072911674376987802158050095411955694184990588857886643151
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1687563604937335254554345868691546236294364200861010833896246994340019405553840932189900650317002795341121480984743008633156399767317229955741557728167231337253341 : Nat.Prime 1687563604937335254554345868691546236294364200861010833896246994340019405553840932189900650317002795341121480984743008633156399767317229955741557728167231337253341 :=
  JacECPP.jsound _ 0 484571178122291199741413826539568794799732894075945390837575941229195421986429612578039995882120052368411638487661749760549791480543263218129062730034349233085228 737864994442061272286488675510701264164749125575817644058426880867332841248315282238150837309258899710985850326359565914808522374477751438789630190176421590426006 _ cert32738128601976267118790986190880744841306465901736158562691103485242755814587438399132269508979008793094711932305516360434872073738621630742623969249
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6750254419749341018217383474766184945177456803444043335584987977360077622215363733926317828317010804332744985541159494399783256739646155414176462337744485597157649 : Nat.Prime 6750254419749341018217383474766184945177456803444043335584987977360077622215363733926317828317010804332744985541159494399783256739646155414176462337744485597157649 :=
  JacECPP.jsound _ 6750254419749341018217383474766184945177456803444043335584987977360077622215363733926317828317010804332744985541159494399783256739646155414176459989466530037733649 3074254746798216544312246545631935380241683283354636195372427981845655385898991726879180491261584550423772293768983063297841259492868848216490111610225542198050687 6746196388631676882712172418890741597692963152419036439286409894681350841747804760680279413633845212154463792031197671384531694366955544192993056230167063758037332 _ cert1687563604937335254554345868691546236294364200861010833896246994340019405553840932189900650317002795341121480984743008633156399767317229955741557728167231337253341
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert44936116950091661048625743485438429100536374422726764440858778671131506342803299580669512077631034260225283699028281823020913531545161567689308534352463996211137807 : Nat.Prime 44936116950091661048625743485438429100536374422726764440858778671131506342803299580669512077631034260225283699028281823020913531545161567689308534352463996211137807 :=
  JacECPP.jsound _ 10917441235852286856746895285752311571419303847613955916522630354899075294074654356859697485584055797126611631849229241098737357988674940117348474342725638493848736 12039089053045873862333905950345451675525947020790420721755536538533093143528592750359531661460955818716193112198377104349833288438642740173814966962295952963193748 16386990374506767368998103556343962306033360946043073924238460677717005593541995721431540183183976462539610530562899549044238458287988056458293147182322456436498147 _ cert19066841928306490603800049902923089193464737921669402211612320213962652051783747408328758472687277811113734908779661549871874089134675930562266498449
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert108004070715989456291478135596258959122839308855104693369359807637761241955445819751626379852542872126053291005871779227624818405349550137002752832036878032387349491 : Nat.Prime 108004070715989456291478135596258959122839308855104693369359807637761241955445819751626379852542872126053291005871779227624818405349550137002752832036878032387349491 :=
  JacECPP.jsound _ 108004070715989456291478135596258959122839308855104693369359807637761241955445819751626379852542872126053291005871779227624818405349550137002752832036878032335681616 72848858170779477133416145819831994935885385176027660392976271991549837109390406364034283593790346333481862631397908277238387767569550779878254172776650555140164550 5345797442007610617488191108642816019039027535396591735393676640217649932061476909120965598647159869640186918926670625334326925139920760653141715355447030028891874 _ cert6750254419749341018217383474766184945177456803444043335584987977360077622215363733926317828317010804332744985541159494399783256739646155414176462337744485597157649
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert55298084206586601621236805425284587070893726133813603005112221510533755881188259712382156849487284803289359527902335810618702071904573302958264267962111453176515315297 : Nat.Prime 55298084206586601621236805425284587070893726133813603005112221510533755881188259712382156849487284803289359527902335810618702071904573302958264267962111453176515315297 :=
  JacECPP.jsound _ 30359343614356257853121973096287057723878345239080020171114854062981405253091621092996865434989665475580397913615192865767298722242126004181803825221939292435566183495 19523924565457536740893022974177506993538583277973154892749897936166996585802634777179979152034660664278822770775835985561219809839520720662969650092709282693312215476 31571453693692332762444541568604854299242944649402195763317666264063163649575704643150903630656476999417760108958139041545951043457751199243954351925941466414223864056 _ cert108004070715989456291478135596258959122839308855104693369359807637761241955445819751626379852542872126053291005871779227624818405349550137002752832036878032387349491
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert63478737555731502973881190244122613598537173851043965915657069718887097197016825052467385753210228016676219541098568965792198690401812573825960940145451628094916160897 : Nat.Prime 63478737555731502973881190244122613598537173851043965915657069718887097197016825052467385753210228016676219541098568965792198690401812573825960940145451628094916160897 :=
  JacECPP.jsound _ 45129712945536194393717466626363492691340522064454893264193660148462931439529771429421699830436511230607277308879037574567236519294001811144318086004287437228132400708 59647874970119606794055559787341375905447650509994744708770936091090941447647743878417857353503516732387278677995927254380362186931531709625768847491629173098056090917 4244351456669132298174905790718376228971204775991752363807580843352917462437475173838718991985674796070648439217664122167827944443432373997727085319498896245383957765 _ cert62264482515961665469337650144862370234762771694966109081704786273449946471310208963750235973975683995778281615314844172807149736450288273201825366383740482153
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6245715831010190060809540712784572699112651217389215716399402506279239198092573412015912942636363939506553686288186037337310140585787159955969626974125758262275478342867 : Nat.Prime 6245715831010190060809540712784572699112651217389215716399402506279239198092573412015912942636363939506553686288186037337310140585787159955969626974125758262275478342867 :=
  JacECPP.jsound _ 6245715831010190060809540712784572699112651217389215716399402506279239198092573412015912942636363939506553686288186037337310140585786953178290518646097058068256265030867 2852175395830523705492679495135018492301022044969240493181081759832486030469488662711448026366695406607410852026469926875711596604784802626843308790000464225125335380296 431017114758737977078027084695981714255643186387492035950457035658136558777290623146562943514921249201947369621488629267413300939854877460607207966087549167189819519487 _ cert44936116950091661048625743485438429100536374422726764440858778671131506342803299580669512077631034260225283699028281823020913531545161567689308534352463996211137807
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1324091756174160292891622631110329412211882058086513731876673331331198709995625563347317290454009983971182892458455611814707091300154308278732299411862199361666408592190459 : Nat.Prime 1324091756174160292891622631110329412211882058086513731876673331331198709995625563347317290454009983971182892458455611814707091300154308278732299411862199361666408592190459 :=
  JacECPP.jsound _ 1324091756174160292891622631110329412211882058086513731876673331331198709995625563347317290454009983971182892458455611814707091300154308071954620303534170661472389378878459 894905993090489378981826969514177499810472296384629509938371252280567396262352159842961535390763733206766023234177253104242756041173254548004314814960125579626583456067988 999632671470678823725369996207122745904819107661685698493993829785425046768434779880027690276081034793509922011709285960923202208744291306087168757289553682227785080054352 _ cert6245715831010190060809540712784572699112651217389215716399402506279239198092573412015912942636363939506553686288186037337310140585787159955969626974125758262275478342867
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1475276304101279320674762032043461705647675917570065946853434818790139197538403480381732357824995917765133955878952832380327791026521305465000132667809926659770458706028777 : Nat.Prime 1475276304101279320674762032043461705647675917570065946853434818790139197538403480381732357824995917765133955878952832380327791026521305465000132667809926659770458706028777 :=
  JacECPP.jsound _ 912525497498183491357797144283853374076342453540595618244504813647625911647114528030966032815306764306757077904225397913751845184698722363750208370044874222145786582633694 468877493784793238123826886300420703606215142751070468227365544253239696208637705828180757348661573138481567712434489806684912531845150270415707989436698450399085444363742 1342931047627799007255598816655010575581976577404547627313263406610172652517216923737203393574494816172391063315392289376307541260798768821377269210914727974355009822759686 _ cert123635338770412665654686381939826277925785253673538699985174417255540848942916971923250755925640238812212862373020899406718100360899713172635725783730229440929321
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert48535570892794712935772514016215684348819990577457269866411037717567561806965985055635101068045942829600820600782091413539189467087650628549884520092017831803658956740859451 : Nat.Prime 48535570892794712935772514016215684348819990577457269866411037717567561806965985055635101068045942829600820600782091413539189467087650628549884520092017831803658956740859451 :=
  JacECPP.jsound _ 0 19017652983331471983858300774718495590736227130471063538859760666254503437031202684481414489942828141303726945261651865686152137766630823208138908863426066141552286431663796 37478928441428381917102888803789419169334713095815740927359822273565294420695820474406939320190952982497955786737960940803454470711691783680118948147251293890330431577307136 _ cert55298084206586601621236805425284587070893726133813603005112221510533755881188259712382156849487284803289359527902335810618702071904573302958264267962111453176515315297
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert101867828798193337092592318312601030774972022108213053630229674237459111590026760320358604728997330317291019401820661899398464838852602039168595236701830236173727651515357527273 : Nat.Prime 101867828798193337092592318312601030774972022108213053630229674237459111590026760320358604728997330317291019401820661899398464838852602039168595236701830236173727651515357527273 :=
  JacECPP.jsound _ 79512585893599730688965078691535984174886393572282363325541467607794457834813198019749276045517852685261210047910295528835726755435592492050281639623610573677661894510636471844 95866072766735750776652974803422589527356466346746230015420494939560258262376633232707174486707538545410705937860002143592965229267804909271903289194061148492872089978501014668 35961798783936336550144956156965972719309366195917938982655699308420802806897061397747893255275599955727325958963528848666332004203416372888644289164554336661925844613294221705 _ cert1475276304101279320674762032043461705647675917570065946853434818790139197538403480381732357824995917765133955878952832380327791026521305465000132667809926659770458706028777
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2398108796210984551317301028832252205959983211620334236827990090839748115545719954383507225289515358585486637269768061376445311640565607060200059837205262026208718486857466946013 : Nat.Prime 2398108796210984551317301028832252205959983211620334236827990090839748115545719954383507225289515358585486637269768061376445311640565607060200059837205262026208718486857466946013 :=
  JacECPP.jsound _ 3391094784 2226596290245820573209486532962021629276232402079931880470991682935820271043337531848660280300213614696444012966222294849831200882997574081947252121640142632683548404166183853515 948359374216168134439546935203470705401245105850252166844594095467177667474723257980633886949059859869293697636102970286440383189177793397962118682217367052017022624739176408358 _ cert63478737555731502973881190244122613598537173851043965915657069718887097197016825052467385753210228016676219541098568965792198690401812573825960940145451628094916160897
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert237448075700699358473007359755214254258803429620355524667472857491085828757581026566396765008159492971388269885501903742533370435205922300014892605674583643012854562681778195824617 : Nat.Prime 237448075700699358473007359755214254258803429620355524667472857491085828757581026566396765008159492971388269885501903742533370435205922300014892605674583643012854562681778195824617 :=
  JacECPP.jsound _ 79033671024783001245993206190015434689020541897631261040053611619665028993389782454826090957988483043039802486609607887004408358923559004683605846646335764332806371376499517672072 12480156502563395529503637117935387953284401724276102067875585101179901501860951666077546422998948820571895547938619402042037097759054869240005805013353952403472441380496759949436 157337723428240873515371037962836067003322904691810414845296069966773513653588446774167604448480558495056857924843230570864601774590912899999591180754817164041089785860055418354629 _ cert1324091756174160292891622631110329412211882058086513731876673331331198709995625563347317290454009983971182892458455611814707091300154308278732299411862199361666408592190459
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1273830570217094186618517426337271484224400949882548707367647741797838212324802560614674860531329374402380620405645365255451469433230849807079577968364119892021609568817458489030511 : Nat.Prime 1273830570217094186618517426337271484224400949882548707367647741797838212324802560614674860531329374402380620405645365255451469433230849807079577968364119892021609568817458489030511 :=
  JacECPP.jsound _ 1273830570217094186618517426337271484224400949882548707367647741797838212324802560614674860531329374402380620405645365255451469433230849807079577968364119892021609568817455097935727 724529939018210445094703869819099037065870898587025702217005420836091378481608942889811629035383628093748023405053039861637565539279896636621810647272896325430998175565059457255575 1129815176198699994420845923035984357968771381480517089186917805366966067984123150530405348614053686474289111047314071165873121854053400463632282659791914211149247623622524812202623 _ cert48535570892794712935772514016215684348819990577457269866411037717567561806965985055635101068045942829600820600782091413539189467087650628549884520092017831803658956740859451
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert11397507633633569206704353268250284204422564621777065184038697159572119780363889275187044723988714003790899905075668732855142489588424074558112815200580036769483935303403702131699613 : Nat.Prime 11397507633633569206704353268250284204422564621777065184038697159572119780363889275187044723988714003790899905075668732855142489588424074558112815200580036769483935303403702131699613 :=
  JacECPP.jsound _ 0 8380272632879868827919157761816501983788047368495253990651107385197086236623055328612767943898555735801684374580152507215515917001457983760906296981371131762594339228841482128753116 4118415878612694149341159876838769612023683582988439955737293083439115096691197244156125309230614578555876082680823420399162701470144939625902593153496050402828807585247932256603372 _ cert237448075700699358473007359755214254258803429620355524667472857491085828757581026566396765008159492971388269885501903742533370435205922300014892605674583643012854562681778195824617
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert31845764255427354665462935658431787105610023747063717684191193544945955308120064015366871520070940976555472615178955768920671383740250824145105299841384577566999504083497244492116741 : Nat.Prime 31845764255427354665462935658431787105610023747063717684191193544945955308120064015366871520070940976555472615178955768920671383740250824145105299841384577566999504083497244492116741 :=
  JacECPP.jsound _ 1124239204582025705501312032920686415175819173549514196536440518492291254941945125732659333329698475192369237061826018372914274270860547011114515886472027291951415840398498690847224 29407835695866757175365414071781022860262057514497600728349022473576940977053325222276309147758573947147562863858564930734770483833685520800621083443032176300911112817895693753190792 22916758172830116611867330613478126544580331259543269582511387757482786122363295641354748699508853124731206861337995540585953498075962593474106172107982346338272619402527971698266646 _ cert1273830570217094186618517426337271484224400949882548707367647741797838212324802560614674860531329374402380620405645365255451469433230849807079577968364119892021609568817458489030511
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2370556062069533110461286760665138606066145906476672210917938300463511603298391093060317550162598833681074368744266957487650370288888250977123618079716874106548997421434189733566981383209 : Nat.Prime 2370556062069533110461286760665138606066145906476672210917938300463511603298391093060317550162598833681074368744266957487650370288888250977123618079716874106548997421434189733566981383209 :=
  JacECPP.jsound _ 1 981090666053780838619299168094662507473103012480680587597339446717211560271787016693915156648787545955226518641489912049222317137086482049624251456640436989422244369916476320782317442185 956748005203010532960465953754976542190004713898540922013662911056002022444626962913166003625679610950779216415433232790993525462599600953753073962063313711834561961170438603870113460230 _ cert101867828798193337092592318312601030774972022108213053630229674237459111590026760320358604728997330317291019401820661899398464838852602039168595236701830236173727651515357527273
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert31731119504107816188667269090061432672029827661574288300528105248184149869010831784911550782608329936790098472831912577642929303405679854982827847013235368550216504429636495796490992989281 : Nat.Prime 31731119504107816188667269090061432672029827661574288300528105248184149869010831784911550782608329936790098472831912577642929303405679854982827847013235368550216504429636495796490992989281 :=
  JacECPP.jsound _ 31731119504107816188667269090061432672029827661574288300528105248184149869010831784911550782608329936790098472831912577642929303405679854982827847013235161772537396101607795602471779677281 22254864899231882721389605165916587651720563813019268407603515719354016576003997424820890791327261943936957818001711176935976102612761457542188485670688914112563967153247202147689612853547 15517232105524055804598249742986099390750781225780950424230726885864133673948421185456716043329666054464182589250781296193644332967824860236071721100944433593357569842128811249311840860068 _ cert31845764255427354665462935658431787105610023747063717684191193544945955308120064015366871520070940976555472615178955768920671383740250824145105299841384577566999504083497244492116741
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert310986623662442168562726045388842725841757360747280239582487649479179169512021463477251955282604321639504573726349895773841370594259639162288303346293534590454819506665023010233124515662971 : Nat.Prime 310986623662442168562726045388842725841757360747280239582487649479179169512021463477251955282604321639504573726349895773841370594259639162288303346293534590454819506665023010233124515662971 :=
  JacECPP.jsound _ 202573367564660975416253379533828685684609208742982201931569868650053225131510660323374328962840621901647084404055402555933298973511975784054416807881144250706146415570167842410845845632441 133239218508467591790709034390967271881925788111914670842885422816013013829995857469500041920064533854612510673783206647280552497081012296595667072752974831906819366627643513772244718644668 134929430177110083276661167576768535952826002921005750108967834334107840986983488700931613343733957442575332285909070795341314429255832211689992581340803028616918075469441561706656257777595 _ cert2398108796210984551317301028832252205959983211620334236827990090839748115545719954383507225289515358585486637269768061376445311640565607060200059837205262026208718486857466946013
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert492901231114708955508665176701825432069561020772042780660337033035205518730127802969895386886748207487628700878552142992713790258491450680846541434646601396018165915177799755250135725714979 : Nat.Prime 492901231114708955508665176701825432069561020772042780660337033035205518730127802969895386886748207487628700878552142992713790258491450680846541434646601396018165915177799755250135725714979 :=
  JacECPP.jsound _ 492901231114708955508665176701825432069561020772042780660337033035205518730127802969895386886748207487628700878552142992713790258491450680846541434646601396018165915177799755247782865874467 256325729924169558713993590299882281204212489602048464536050021571727408290170694328291854842526226076980817179162869115212517354663519320599798694690867191355998813047158762670241703731062 236320148525341030862961271923635294442584546545086663875377070939674378019554130704691927771628094350961821718131160473007534974739903101081085061724587247104100271291118640914597830198039 _ cert11397507633633569206704353268250284204422564621777065184038697159572119780363889275187044723988714003790899905075668732855142489588424074558112815200580036769483935303403702131699613
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1536420806388900459855269169340774569979684255373427039511570856117076536657504475025417288893897016003364283643832793013414221240356800926020551179108160342024882997322480613402728036929595097 : Nat.Prime 1536420806388900459855269169340774569979684255373427039511570856117076536657504475025417288893897016003364283643832793013414221240356800926020551179108160342024882997322480613402728036929595097 :=
  JacECPP.jsound _ 1231033455981803424945401474830145716968142448202309546718032172332121934896055171972858308824459169054337533798782992475898897845532947711462835776003357596907287466513170680207826412895039372 524674016234453457741030937301621016226813320427561172191233437964497981947761135404193574864712678875485979469177561240364033392712654662704732420762691719462283829551873852374804216526071944 1028651625872358013552649528204559388737442020953168051447207260205603904440362758555609461296472429177345004783703767008847662651815315101372669427491744981427065212037180515819779866754181406 _ cert31731119504107816188667269090061432672029827661574288300528105248184149869010831784911550782608329936790098472831912577642929303405679854982827847013235368550216504429636495796490992989281
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert424052142563336526920054290738053781314392854483065862905193556288313124117471235107015171734715559006704096953675684390228996581620574070291245966512996857264670611578301505415636758964004902411 : Nat.Prime 424052142563336526920054290738053781314392854483065862905193556288313124117471235107015171734715559006704096953675684390228996581620574070291245966512996857264670611578301505415636758964004902411 :=
  JacECPP.jsound _ 424052142563336526920054290738053781314392854483065862905193556288313124117471235107015171734715559006704096953675684390228996581620574070291245966512996857264670611578301505415636758960613807627 96231201614790294829304969305958188565204280961441311939760245419137854186878924121542987857744623418960646983318905645470817545957547541456328121962293453410916437578394412682246450289434016187 12379212031401243057515622682731437227655400358842076272408826177227291712907892390102945906071145945302912286450540341265377957102579953400455646206343653311109563892810664280414805553346210263 _ cert1536420806388900459855269169340774569979684255373427039511570856117076536657504475025417288893897016003364283643832793013414221240356800926020551179108160342024882997322480613402728036929595097
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2900148109920188023483547974570066766995706440092197222166647760723377216267335731782682132824851180227293970728898150931315563372083317938361044284154324434416719752126806395013047957903388401181 : Nat.Prime 2900148109920188023483547974570066766995706440092197222166647760723377216267335731782682132824851180227293970728898150931315563372083317938361044284154324434416719752126806395013047957903388401181 :=
  JacECPP.jsound _ 65001711982057095168000 126555892178080463255275225274964056137229499611746890867382279272449884639138608376751006267351364417405066534010900715646289373375754539590554890854493553646423941049209560956271199642254740103 1155108851624064998326643572458861625252081836057486514798303312897896097647525473764806619608324757603029693524474170324600495406674146491013957890137003626577475266890926820029579091574488978668 _ cert2370556062069533110461286760665138606066145906476672210917938300463511603298391093060317550162598833681074368744266957487650370288888250977123618079716874106548997421434189733566981383209
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert393662020109717106411339469596609837536530526965529464505559902981194505159974539722796705479757648715789173232034483677539789056861516233573051452710231939833195033689274666212852520437683951333446393 : Nat.Prime 393662020109717106411339469596609837536530526965529464505559902981194505159974539722796705479757648715789173232034483677539789056861516233573051452710231939833195033689274666212852520437683951333446393 :=
  JacECPP.jsound _ 119540793262947909594369646273293318073357929363772630570648079899670792727316566492941316486551012771817340138372318243585722399146853241294284346322651189428554664464064285255043735612931195939444405 149672687385532835535039805194026765738588669761000670836982763661503393628422544479629559924369959982136870596917401995846709529130318447983741992740861480482934913203911162833467958488430400955626974 209669447817146263855092910361712601156092733521921194508229204740334652509586508084264989572862892603409677895402519760586150311774431878565501099882766244675260518016884836225998736426842737306953378 _ cert492901231114708955508665176701825432069561020772042780660337033035205518730127802969895386886748207487628700878552142992713790258491450680846541434646601396018165915177799755250135725714979
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6655951672766689080581213053625110483275072648837137023670507779524560815759671262598231203235140280295831465164310617205598605119438203792544348518405424043435499638086498470333392120745488958063811657 : Nat.Prime 6655951672766689080581213053625110483275072648837137023670507779524560815759671262598231203235140280295831465164310617205598605119438203792544348518405424043435499638086498470333392120745488958063811657 :=
  JacECPP.jsound _ 6655951672766689080581213053625110483275072648837137023670507779524560815759671262598231203235140280295831465164310617205598605119438203792544348518405424043435499638086498470333392120745488957913283657 3786057052576162915797318148713509913800925551531022878300441928351175596014179806664264734756528063512705964185279533063384449489588965700148565028019485219309252880989566509905985370115354708292027555 497873209305606561823651875894633227734153012911005749046807062584215939436822379328674490710294069767645518424188652882858961163790979897336198908332348074349137324582132071337310717053320921946317516 _ cert310986623662442168562726045388842725841757360747280239582487649479179169512021463477251955282604321639504573726349895773841370594259639162288303346293534590454819506665023010233124515662971
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert425942305758713909137069306103531844214526030176702880595015815025652454583092451980066035329097775909398222752212386821767247367678414316581814390089709449841498677253482470241575129328926110157754294477 : Nat.Prime 425942305758713909137069306103531844214526030176702880595015815025652454583092451980066035329097775909398222752212386821767247367678414316581814390089709449841498677253482470241575129328926110157754294477 :=
  JacECPP.jsound _ 74280396492314112205433693576839575306957957138054444661471767310414901719265079559997562402704964445502749925184742881932924294429461949470148717262309979298592761483555966248531565568711450476539249562 11752457265043840455789702461960824972831768830178878586140488906512805502053177035047660026410044173008853896115412654938392336684257530280031937800566508329082762354614727524998795144840021728118721466 364475200678872824220253549379789695694078943621752747190518794089688778621843548283815659896775755775280736029396508469501783601950547492685158761952167959370935423450850740488069335332728749440273582269 _ cert393662020109717106411339469596609837536530526965529464505559902981194505159974539722796705479757648715789173232034483677539789056861516233573051452710231939833195033689274666212852520437683951333446393
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1274249028329671142079785202366575351077702952504500696610001056681091363884541127082857030677198342787128881188890226800089842841350015363578172631818756472442063731372737196814696943772613210400266825653 : Nat.Prime 1274249028329671142079785202366575351077702952504500696610001056681091363884541127082857030677198342787128881188890226800089842841350015363578172631818756472442063731372737196814696943772613210400266825653 :=
  JacECPP.jsound _ 1012944590377941791153257638757635432579760058851060116349742872320534933595137361684287049307297488107694176919707514544922132167157527493565990499545277773233469062585669504544216311057215660864201219113 1034985815803124849560045483301451445381400212539633589469552263967899748383824196283113445253522827939144392869031769926721297566833043969783061769308879344245628477458241836714983420637060845683800802348 1058604992679520906389102298804850799486146160741354888236608088802525788961116058973210311946674712728700926802596739783554627058373068944256019882186143711579874840161712481620538821679725385729032541501 _ cert424052142563336526920054290738053781314392854483065862905193556288313124117471235107015171734715559006704096953675684390228996581620574070291245966512996857264670611578301505415636758964004902411
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert3580901999948478725352692622850309440001989085074379718734733185384213718878703139277848387340505470801427506864461468647171498246835700730185541091269017350099542670626558158928710260084120361491925163417 : Nat.Prime 3580901999948478725352692622850309440001989085074379718734733185384213718878703139277848387340505470801427506864461468647171498246835700730185541091269017350099542670626558158928710260084120361491925163417 :=
  JacECPP.jsound _ 2880973329975828551332495154447533224465639060563238699195213226977623590759392330426651640200045398957885969263226152473669532635292843220905410165648614588838267029802544362337023721506105203550677563238 270992916131798006168482865596402292048608469807306171455254804012093257649757259319550008249226001873561813073085866272425559986394307351599352797471204904633086434234561415143851139962219556285571824219 1665569728866724836266795469264246164681852423073020603961268053470403288374473823685104277208435269945674881341823722786590128053661147596178808232118377156216921279993195182100108564472516804447541797440 _ cert6655951672766689080581213053625110483275072648837137023670507779524560815759671262598231203235140280295831465164310617205598605119438203792544348518405424043435499638086498470333392120745488958063811657
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert7112536198525191598120567066359313128128656584474488903628382653927643340484218295366564932130645722560631126124353723246478252123086516645326598601950183237125986852185982894694525223006910353479621918080893 : Nat.Prime 7112536198525191598120567066359313128128656584474488903628382653927643340484218295366564932130645722560631126124353723246478252123086516645326598601950183237125986852185982894694525223006910353479621918080893 :=
  JacECPP.jsound _ 6830730809922159371725097706584603644945645558547095769617518864391470976959315806726091572265813150361941203125738679832672678958365645214484330974318128136463309485400089318015427470792881120540330272972276 3197348054444547723770847468752660819675006982621787786206025552726587461309585435402608076740383702049460983128887449484341209227721184043274263535893828806441481353485159970639662678664822125956683417662406 3484936386575179284333216889215128648163904215653430712294900809500606913202427981560727318616191707461136902441540416022465500470567244208267023535565730594525838032091577252060304621092384283966625262620471 _ cert2900148109920188023483547974570066766995706440092197222166647760723377216267335731782682132824851180227293970728898150931315563372083317938361044284154324434416719752126806395013047957903388401181
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert17849680388842033358253631114750987517896462958683045758112894801988727825294652108176661285726194385761870025832147831802014223663069738328204452601799552277830513619336160556989805151110386438772187154944389 : Nat.Prime 17849680388842033358253631114750987517896462958683045758112894801988727825294652108176661285726194385761870025832147831802014223663069738328204452601799552277830513619336160556989805151110386438772187154944389 :=
  JacECPP.jsound _ 3550958597808392972840686396213009625020766844799944517147810901111381241049132018330543718555271225680821250617001578560178065368805370008432836498824949356260614669397404173740774893243926680262420021879383 572212093476242672182827719197896094783482283371237175157518168860293136697554943216429093115921518347529398955114978533195654621024157344192091028819904515083308592000453840744196652216106657562082884933444 1522727066711538832811933577498725355186051663076636007023922548353674742363527968270871742405926141143810771477639249177427648272898037725162724282482491349804523335999531842478922101020629216086470443103532 _ cert1274249028329671142079785202366575351077702952504500696610001056681091363884541127082857030677198342787128881188890226800089842841350015363578172631818756472442063731372737196814696943772613210400266825653
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert22838262451663407820639501599244212145206925978831038672627506370810696719409717366873704333386726429655466630850858559654223726916440243488213136776547104073832416906392870852651150123659904525717098632037475461 : Nat.Prime 22838262451663407820639501599244212145206925978831038672627506370810696719409717366873704333386726429655466630850858559654223726916440243488213136776547104073832416906392870852651150123659904525717098632037475461 :=
  JacECPP.jsound _ 1 2709812448179885349745157878045224192755766028739989470111448098175572734304689628453231478100504086884341079764250862615277109920247722800343665292647940782426860599411611958109902493807407351003838348716379714 17884307274260907767738718715994791090286377189823147388670890336906223900735658660950763751429175569701056205062260786061008767470078525570887181181628800772324971104500096455173278844963365497307263226559984961 _ cert3580901999948478725352692622850309440001989085074379718734733185384213718878703139277848387340505470801427506864461468647171498246835700730185541091269017350099542670626558158928710260084120361491925163417
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert163699418846070287928544050953381306526628461794082212647653358229038622885777254484088160651394928711822119895363595610699469419151792643864471431035915378458706088998897683272496661385265308239793427567500998767 : Nat.Prime 163699418846070287928544050953381306526628461794082212647653358229038622885777254484088160651394928711822119895363595610699469419151792643864471431035915378458706088998897683272496661385265308239793427567500998767 :=
  JacECPP.jsound _ 163699418846070287928544050953381306526628461794082212647653358229038622885777254484088160651394928711822119895363595610699469419151792643864471431035915378458706088998897683272496661385265243238081445510405830767 54529670168326459261081715517253392258124341298553560931062362695535562409261732814443607962770532120079338591918974879267032591689859949880493044613556966780694014228432382318401875534473665078234219372910705686 11264213361434956867732381710579312037096114279137482509076563915546919087879694465079466851047055810856975603368336180653229520992933152891755778704871569038081872386773025000445993184492350270466985742699191051 _ cert17849680388842033358253631114750987517896462958683045758112894801988727825294652108176661285726194385761870025832147831802014223663069738328204452601799552277830513619336160556989805151110386438772187154944389
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert785626737017902209563835205419931586526926756635655050723439439449427556351496647829400150147598983454998474729155896201914165158516810512412225585799987778610270333322396967955083286268284904244323387034141544827 : Nat.Prime 785626737017902209563835205419931586526926756635655050723439439449427556351496647829400150147598983454998474729155896201914165158516810512412225585799987778610270333322396967955083286268284904244323387034141544827 :=
  JacECPP.jsound _ 785626737017902209563835205419931586526926756635655050723439439449427556351496647829400150147598983454998474729155896201914165158516810512412225585799987778610270333322396967955083286268284904244323387034089876952 694999966302265181002384599923818198539209843847510301455549542426497960456743851507345932462684814595542772940460594036620045582901120216603588012525634354649079513820131413503255636833526485554872347813227020180 432355896920599400543075510757677918781651437927749689070472892982737234038637195760318729217104973637260543716633237977457126067711250864249264762869623322806858105844968975634840813980373773486285036702821278051 _ cert425942305758713909137069306103531844214526030176702880595015815025652454583092451980066035329097775909398222752212386821767247367678414316581814390089709449841498677253482470241575129328926110157754294477
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert228017212317407463681264783966854214057745948972649090107513023606173996046586618190867064064533076673680178295949824377854604717738820100193114313552257562652474041281894233386436061305218954280513948059689568120433 : Nat.Prime 228017212317407463681264783966854214057745948972649090107513023606173996046586618190867064064533076673680178295949824377854604717738820100193114313552257562652474041281894233386436061305218954280513948059689568120433 :=
  JacECPP.jsound _ 0 39035291486269987432340066715932324441816236470214850316979277905710576121122162188829820695258471256432854900562997980615613852649475619397485977726347462983262062187676388199634885470206648618062755385288233657606 193560611519852838679302101460490620858525950591008556707577181102811743046284600508840720987690760694195028619274529360098085995129881559408578831363334910109098328133818203764597350018557849782672269792479369046660 _ cert22838262451663407820639501599244212145206925978831038672627506370810696719409717366873704333386726429655466630850858559654223726916440243488213136776547104073832416906392870852651150123659904525717098632037475461
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert516730966338803933750635294534628178081050976443811207128180228132051652383278309068400942501622809652878314493260978136324874193841950861328866754395022720118559040338028346630541545334836442171445856258020001763923239 : Nat.Prime 516730966338803933750635294534628178081050976443811207128180228132051652383278309068400942501622809652878314493260978136324874193841950861328866754395022720118559040338028346630541545334836442171445856258020001763923239 :=
  JacECPP.jsound _ 516730966338803933750635294534628178081050976443811207128180228132051652383278309068400942501622809652878314493260978136324874193841950861328866754395022720118559040338028346630541545334836442171445856258020001712255364 221137534737336960221328254494056648902622019888947115418214306234086083529583143477230504837320418335021080780874471708061315549120726897066742552066501729889215893552657039170493231997708437791253889225266892757259289 254165821535634538724727914634360632955512275599169949159823875869205938299363297589578954308179771671452573375333790126577255386860336644710005652867798363958750896310010602332491024895699359803008094392254714410539800 _ cert163699418846070287928544050953381306526628461794082212647653358229038622885777254484088160651394928711822119895363595610699469419151792643864471431035915378458706088998897683272496661385265308239793427567500998767
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert79779947336927869176948013724326963250805091788099488077586362715608882173787364233986322489403092638434525760117191293770465287985904230688515812343625859926995328935798566559811510859894975053534281749835090705276700937 : Nat.Prime 79779947336927869176948013724326963250805091788099488077586362715608882173787364233986322489403092638434525760117191293770465287985904230688515812343625859926995328935798566559811510859894975053534281749835090705276700937 :=
  JacECPP.jsound _ 24818567552738873869198665426138023588467272218622203212458598986201201925471698106656470819048906287756973945062089622426752720404956761295362579005610967833864565773804867280702432181699607136615126366435624138275879778 78347513443938715854522586559441623697717541384271196716346806446573925052900213607945844825364355476171186405008868741222073394710267404045805858023363481102482345744075446818546261047805779593107233049326267394141472079 65978710793441929711881914605166555815374257474589535187123682811161270316474220333728486622066134133450675889147111350953361974171539032880864150837445811578953616426251733937429403978915876018483237438918277154289555621 _ cert785626737017902209563835205419931586526926756635655050723439439449427556351496647829400150147598983454998474729155896201914165158516810512412225585799987778610270333322396967955083286268284904244323387034141544827
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert158706814221845420505765303779700412825431396642038298992719340049145614894838046063342483912551854445162333586315204452104377335791449155892591591587581010980938023019303949168407261335999600392697232404997778268081131311 : Nat.Prime 158706814221845420505765303779700412825431396642038298992719340049145614894838046063342483912551854445162333586315204452104377335791449155892591591587581010980938023019303949168407261335999600392697232404997778268081131311 :=
  JacECPP.jsound _ 155540900806437043735415424189878743477598026293986852270510222153853899651329006915242801449770548887387248805950800340911163010442524881220815199349048785162728782532090201489228964724587568314119861008963068362478593901 26816520201394346304888405334602032986480298149172223084339520683696908209784664932234411566387430041121621888656310598306273050943257332260642103289607991680450750696205699361634637492141603722353951767024970176691061731 100699949150371920234389502103219575410993442956989366356597588608566186867865357497342877323707000620744592943984617762988033762692525456225776295242491019696631521948687153540563591531222981889110719685448145134974653704 _ cert7112536198525191598120567066359313128128656584474488903628382653927643340484218295366564932130645722560631126124353723246478252123086516645326598601950183237125986852185982894694525223006910353479621918080893
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert22236071636594159515933527046625759217626694673778091288150711362540808375098020904568840372882370399005165853537704822549480990090686329333115437923860039212174153255277645526391662555726915957679684555926071567352019469977 : Nat.Prime 22236071636594159515933527046625759217626694673778091288150711362540808375098020904568840372882370399005165853537704822549480990090686329333115437923860039212174153255277645526391662555726915957679684555926071567352019469977 :=
  JacECPP.jsound _ 10191252940409945361833955134562019033284761410098999504889992474784942342117520225558067893526417414299162126562013349099464154699877059246476334394739108203884013467887758372799791266514609559799578157278391701217178826719 17414690330333252518873113460637679089880932441614915482019532114970526809658973848145495099631354107325397165631818493968716575651652711459411920382397291663775500761330877505606922168268365020547525701133634099105598491591 1982110684137897954621060852688261707262532673477731573379452763871335777410653979179265448345852996140054270624171531940906114655953103970272823840320741557343204061337942296856274993643661080943756626149353709804291683140 _ cert228017212317407463681264783966854214057745948972649090107513023606173996046586618190867064064533076673680178295949824377854604717738820100193114313552257562652474041281894233386436061305218954280513948059689568120433
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert44472143273188319031867054093251518435253389347556182576301422725081616750196041809137680745764740798010331707073431162617403165804817889543401133811711301627278287737014787004731027887906525759569275223279368877302339207351 : Nat.Prime 44472143273188319031867054093251518435253389347556182576301422725081616750196041809137680745764740798010331707073431162617403165804817889543401133811711301627278287737014787004731027887906525759569275223279368877302339207351 :=
  JacECPP.jsound _ 13163557292943246079739399836306956210974297307959305019865062219032901796155562263338695547613196787110761330955534145134911826928350837857168617639868114990116163957413760155884483751239728932302342389056985276512675989788 40916850129849809134648526042891589367866212797195774702853834493465819813304452970599119050517824289585696020109741002444218217087988343959600232542617004149956492651241731121827210514728072722990603179252698408925193633732 4253349765925802385564415056119576969478229909465235532582297320145942578230356025554307873452322476051724004481615314052419590996858795581994274994950855482895651694596880946693791203990932235743275799372286930310749023870 _ cert22236071636594159515933527046625759217626694673778091288150711362540808375098020904568840372882370399005165853537704822549480990090686329333115437923860039212174153255277645526391662555726915957679684555926071567352019469977
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert179296123001317273532579290496308293666059011218608582320553581056577905929147454194055614555494695044412491887582782208868824307110474150769998305966236956753444086236965132221277787497151586716878106230088631239253357316527157 : Nat.Prime 179296123001317273532579290496308293666059011218608582320553581056577905929147454194055614555494695044412491887582782208868824307110474150769998305966236956753444086236965132221277787497151586716878106230088631239253357316527157 :=
  JacECPP.jsound _ 0 81101666325243645669685552771223909764276251689485199724504639075369741356652408041155951176831666361380781153001112050815998167792329824433531484071767517031915703032395970416534475204817927219834813450243736873839274823034786 134835772223061498571695427855656972159874919017004678008612164397856645910287097327285830704292792937760772538287844928385403246701123373114698991323757607244960868427849318351762321429068725406509513178850740867840988457670212 _ cert516730966338803933750635294534628178081050976443811207128180228132051652383278309068400942501622809652878314493260978136324874193841950861328866754395022720118559040338028346630541545334836442171445856258020001763923239
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert697222250020718454871877784457243943496136202350298253847747818648686869332376866635268645899122767347645704362328422297844828507201161232674288293662503098706594196081909084383750793374115203062096504920108596383538687862694239 : Nat.Prime 697222250020718454871877784457243943496136202350298253847747818648686869332376866635268645899122767347645704362328422297844828507201161232674288293662503098706594196081909084383750793374115203062096504920108596383538687862694239 :=
  JacECPP.jsound _ 501037772664656539047695371717887268779583584068194475113124754875369150413629396443763438773073412348716247896321655191316025303002217248714923838562106391226994309826490200576280239679399435710815821385582755082100958534124349 53149636703684003178605249075220252754291297165411337031985963777259834671654617415624615629147410158748115686404011202536303771141983232120160543387029485111523014173386947590992964355833925859393460643805335248768268771393065 673070788523303586337628365443487397606355805844787571177602730488309697738113722760944951922180426060308691691183963511029315001207063445690784267769183206403753539682314753102783635274434407883741986874445302680856569464249316 _ cert79779947336927869176948013724326963250805091788099488077586362715608882173787364233986322489403092638434525760117191293770465287985904230688515812343625859926995328935798566559811510859894975053534281749835090705276700937
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1538454710644823055955211675510324949662293133358183923719448805023823251966286763829993695907969444883741337256222652038294652076849299213148684766131665501842789576310453850674406730456514041129462865964834394976030899538574012979 : Nat.Prime 1538454710644823055955211675510324949662293133358183923719448805023823251966286763829993695907969444883741337256222652038294652076849299213148684766131665501842789576310453850674406730456514041129462865964834394976030899538574012979 :=
  JacECPP.jsound _ 838748674714357201912634612477041240312442584260791376988734255684056436646030801444917863904028848029646045133532283279706028147439535518935484929585669504080308842953130861466712660638313341657489609836481728868955953047378581307 734005739896149141839746836303605132846637003334281262407443907686742976097498148662526483732125941709301006480967649433873309072823370256338537427052737945561251805825851846037388373943853041579657587326759965987121293256115821078 302998737354853492718193581452242480130682348939630728782978096073275158241373691837749067427312323003222934680640120630880582765009825565112399269265555146206374843493311786879300820760513039986957366047029154072209414138709167218 _ cert158706814221845420505765303779700412825431396642038298992719340049145614894838046063342483912551854445162333586315204452104377335791449155892591591587581010980938023019303949168407261335999600392697232404997778268081131311
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert558018303325555713531787613591526405744652810963361369715953934822117832441919605559441855623858585535263754951951039456585975790212860978118322668050713033694931047626454324627779825738667272271106449397311653611138182618620910167307 : Nat.Prime 558018303325555713531787613591526405744652810963361369715953934822117832441919605559441855623858585535263754951951039456585975790212860978118322668050713033694931047626454324627779825738667272271106449397311653611138182618620910167307 :=
  JacECPP.jsound _ 558018303325555713531787613591526405744652810963361369715953934822117832441919605559441855623858585535263754951951039456585975790212860978118322668050713033694931047626454324627779825738667272271106449397311653611138182618620858499432 527909805511541326262568060623571185407473245098345935077939501043027177802492060306702080008731501072506572048886471002523280785982904136879793201617705152764320834413661017172964608215974818759347392570744429280815732131403948172647 93109928195986321868063865424088172644284472016723511422731661462204991913850891391901609414059796697546380841958619238413950240690475504934035642606342082100930385238467115864717714009823905514723036728626235123953537835685588995329 _ cert179296123001317273532579290496308293666059011218608582320553581056577905929147454194055614555494695044412491887582782208868824307110474150769998305966236956753444086236965132221277787497151586716878106230088631239253357316527157
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert9263864483015418094327940089170846833110584765636212852387292973556221927880994172622538072388647945240747461725292385887860037534899489548060179242406800743998297300384398664189432818843289513718665962019117096549845311844121759682933457 : Nat.Prime 9263864483015418094327940089170846833110584765636212852387292973556221927880994172622538072388647945240747461725292385887860037534899489548060179242406800743998297300384398664189432818843289513718665962019117096549845311844121759682933457 :=
  JacECPP.jsound _ 0 3698566140619956153498938854393838183649328944454331762795244497453163371032338416586176845959914412554336960619261192260381980093969825694831501315244477779155477724408910888324922701306364814909668290184255441293763286432674875506226951 1596907524836637501493792344332924244110574052345092374021592387801387005668213739998893311107937055296096945543731185122282753980697313961346391487851897303221597700416362758165268768919801580953266374237475698162181661913196055540624097 _ cert44472143273188319031867054093251518435253389347556182576301422725081616750196041809137680745764740798010331707073431162617403165804817889543401133811711301627278287737014787004731027887906525759569275223279368877302339207351
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert16775930808307331591525824933173176495622229785032783982486827819854866176541400521293357639013443943532361582205014591306969402554447703311974637239737345409919169931298170035818305042763716832398589584122556133074871045621200545458866236099 : Nat.Prime 16775930808307331591525824933173176495622229785032783982486827819854866176541400521293357639013443943532361582205014591306969402554447703311974637239737345409919169931298170035818305042763716832398589584122556133074871045621200545458866236099 :=
  JacECPP.jsound _ 1096557595249790855861847805317377517913134164197176692633133307924862749803256938738343698214737999219610827349833839135523792184527321764655967784896471294137011833581543429375953791982163862365351880392665621316021794790283696335250793312 8303296854540287736932540354346623176920646648551197603334159555068517639767957086198126501739765467878708445084893864722069679969372047857117903349486983506105829583332158592340462437171615399096590811257663050195170315153788205990206808472 4278356756363831310019637922654839093253615880368849971541431356760434462730602195954153424891738165123801934582889590859046198894589598387299026338051784881563753985097829968270239484997815780594741060425335053048278430106558410049736441232 _ cert558018303325555713531787613591526405744652810963361369715953934822117832441919605559441855623858585535263754951951039456585975790212860978118322668050713033694931047626454324627779825738667272271106449397311653611138182618620910167307
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert37723888639218313846922457227294138781754131379495612088511466294462807399385101045570741911210892389057941985632926075427695428228813508625039191038907308916693894440913579112405820751371865533547765131471654367789822428480135773848703405911 : Nat.Prime 37723888639218313846922457227294138781754131379495612088511466294462807399385101045570741911210892389057941985632926075427695428228813508625039191038907308916693894440913579112405820751371865533547765131471654367789822428480135773848703405911 :=
  JacECPP.jsound _ 37723888639218313846922457227294138781754131379495612088511466294462807399385101045570741911210892389057941985632926075427695428228813508625039191038907308916693894440913579112405820751371865533547765131471654367789822428477787495893143981911 19742045608202129661786126851089425545274297714357402307556901886613080128788060146091431837470397972852243355976074850071084414541382987139300822652654694638743977548933938461199407085812508528345510102982720717404477743102762192303844067971 24508473606843784793634074562729774035548097511395028804516858862080348463023619579899207736313797519642659824843169791510985932989129421191162380368555379528539233696427440332204856092597471224488199598217751879818379745725441817702524883471 _ cert697222250020718454871877784457243943496136202350298253847747818648686869332376866635268645899122767347645704362328422297844828507201161232674288293662503098706594196081909084383750793374115203062096504920108596383538687862694239
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2220003712513568206811477888432289810152982263265797999036067981582096972938378035292202242183359328638802353513772678408539250433489838032568090098116958784795623642621809398564177872414107218669864657567740332753599941321706323266951984258961541 : Nat.Prime 2220003712513568206811477888432289810152982263265797999036067981582096972938378035292202242183359328638802353513772678408539250433489838032568090098116958784795623642621809398564177872414107218669864657567740332753599941321706323266951984258961541 :=
  JacECPP.jsound _ 0 230771029605926576544575904791101082531121817196176063000388296253715289795597362103334746705307914026739169834304461978436701750622363841960432894937855875282025067150498916597189169349174657570668769631523261354186677853823656817891653106827154 1132021490899013100673963477129967007992148074971320707644554534724861799827677739727307619944112175027208018383259008012112126974306938221514049685043294471061353587785516011268958905330919279714371240348225321140094055461605115817681173835301351 _ cert9263864483015418094327940089170846833110584765636212852387292973556221927880994172622538072388647945240747461725292385887860037534899489548060179242406800743998297300384398664189432818843289513718665962019117096549845311844121759682933457
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6411990582036996484965373695212346060454215401328493953000889807899153406549657766200246783380711313700784180785588242404991049066781556267476376177989845528636128388467285938054229364123214652531898490994959263830144159849955371498486388866532449 : Nat.Prime 6411990582036996484965373695212346060454215401328493953000889807899153406549657766200246783380711313700784180785588242404991049066781556267476376177989845528636128388467285938054229364123214652531898490994959263830144159849955371498486388866532449 :=
  JacECPP.jsound _ 3283544374232306852374289087466048063938824056229243049222732873416056262210277173439580975542839207467810192756480402564359563863191818587115199485159040099980646770017510481283885209598686020038224023415493626783431782694127023090033422869713882 4757479260502126751078730715064651864433590647922986501962482158813750674113958084690233617270043995442505254241564079579883632452412734960695015082827021976379340566395194185680721793940314068989671736553135384953890330435526500751248432106146798 1618592902983531320001064203954047206526034505343620023301147114057773572147044521489844296906541793114133853885912716267629941916210153858417288910516487613788664617404630223130631512177969621878356422546923106939006543382188881167620736739350892 _ cert1538454710644823055955211675510324949662293133358183923719448805023823251966286763829993695907969444883741337256222652038294652076849299213148684766131665501842789576310453850674406730456514041129462865964834394976030899538574012979
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert745906864408363801096021921964052217212638877636543701552593511352908515783921687942074708310678147122812223750787480238972607734699811076420356212469696901127385471796462345189694189329400912814487092642920559338019759416934417070530291816876629242589 : Nat.Prime 745906864408363801096021921964052217212638877636543701552593511352908515783921687942074708310678147122812223750787480238972607734699811076420356212469696901127385471796462345189694189329400912814487092642920559338019759416934417070530291816876629242589 :=
  JacECPP.jsound _ 551541317309025186313864187932213525798256535658092960693711915868501666538535566265399101609094389991823185096999383361745423887360578785769415745258169684602739177624675813726927838219600695893005070709617645458038617955016155965891667267667329524814 509203133409971344078175884932118674175939465049010717545261191016192331048768855841447562084360368842606211674898271169730111745897042096747727350897710090381688930434703227177080942173505034251595866782089084210536994413412711424203722367756257051085 56549442027683833916142037110233954253148330222399070640950913672805840100370208683685883000226920939491455316742604619724643466500660897387393374746107056771637265153189407043205327000988072442934941888583255506760822733606021582625370188887534454399 _ cert6411990582036996484965373695212346060454215401328493953000889807899153406549657766200246783380711313700784180785588242404991049066781556267476376177989845528636128388467285938054229364123214652531898490994959263830144159849955371498486388866532449
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert11965319602640861826180080955102542720788017053732732941948580285228193165373601401188700080521406007414842649831015921053972864996176996065696794593013373740561012046589781583265761322049075798884324176212100750317956188289028622284672072789838120035529 : Nat.Prime 11965319602640861826180080955102542720788017053732732941948580285228193165373601401188700080521406007414842649831015921053972864996176996065696794593013373740561012046589781583265761322049075798884324176212100750317956188289028622284672072789838120035529 :=
  JacECPP.jsound _ 248077833783371856462167729631280749042182413270938289279194184577396578856495066480586464272343170030636029478869437722978063890661299612078858149982593670224121901279748889358540283815421812051837129354551708559345980132679866221035744918900727448658 3128723921040290307415271767622427503117963077819667978310931744832535444638240517554797550975219943582284039750770348335588179903233000129895088175807048311276119674205249614004266133787291062523763383282356561475987836497059766804855679276199676709452 11337870087424408642181484167939925649027539940641491901135081059505215755725802502937291830970119704706053851977952302338792050445152021922178188678722900721793946093960745326413970841117840960648232390933352752055991721478105491418151336647695763282354 _ cert37723888639218313846922457227294138781754131379495612088511466294462807399385101045570741911210892389057941985632926075427695428228813508625039191038907308916693894440913579112405820751371865533547765131471654367789822428480135773848703405911
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert331104330950764205986767795412800402153182555302688275749857282396638050062246520412366685637000252418353360612350397322363896524512793876467524001451532219527496903383492773224876998741934593862110197171354989620932001907576905729352220117903128753161137 : Nat.Prime 331104330950764205986767795412800402153182555302688275749857282396638050062246520412366685637000252418353360612350397322363896524512793876467524001451532219527496903383492773224876998741934593862110197171354989620932001907576905729352220117903128753161137 :=
  JacECPP.jsound _ 331104330950764205986767795412800402153182555302688275749857282396638050062246520412366685637000252418353360612350397322363896524512793876467524001451532219527496903383492773224876998741934593862110197171354989620932001907576905729352217769625173193737137 60454962999357772797154998999421338289912616451197481491658780991028907402807031912338240978978803689084084940627294580342285316887971621179073651165510701371118957551127484450380369697913395532523203534308864157593710500741107146014604769766430109981794 201765128790133504011511416441317758783837662382220160619128282503350089620035826516334515614022756095672637415190134117434874036407068518461948236141897105360149427488884174630544437868028838073121415656571760937879001971753177700530555735501584780541127 _ cert16775930808307331591525824933173176495622229785032783982486827819854866176541400521293357639013443943532361582205014591306969402554447703311974637239737345409919169931298170035818305042763716832398589584122556133074871045621200545458866236099
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert14155325831440058169675128017736874982621490567733553285126448674818532499072699875648788311523875790451190073700185928197396045851040540302124931752272057921434827667377971452518524285912218698755005769540667467601063836284391216511741929495977334077288669 : Nat.Prime 14155325831440058169675128017736874982621490567733553285126448674818532499072699875648788311523875790451190073700185928197396045851040540302124931752272057921434827667377971452518524285912218698755005769540667467601063836284391216511741929495977334077288669 :=
  JacECPP.jsound _ 4631974435326839645880534758244117608912134875765101159748774972324926847115640538756141064049166624518355758715618642127073054221897627743536008952900155698380459561467881380347405737174002214201848796990791629929115665757582438460878901393834706423351756 1754429505747057571530906705158017700274594797212183143079639179323025097699249764493510863859250557478356707945535771092261177153489069117901302123049849247847512800120181542778776521709003252221955777408766526996893344963080230891424627794139813172800663 6933430874461608720348517647948417816913044092965753401284025963486330484407769385621815848982032951647356684280846085015184463629590041204880942580643053264725286712697853392045652447637733084980186863363877728653303189230751036823533591402358706129741432 _ cert2220003712513568206811477888432289810152982263265797999036067981582096972938378035292202242183359328638802353513772678408539250433489838032568090098116958784795623642621809398564177872414107218669864657567740332753599941321706323266951984258961541
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert264876280043660758246148452103104988210084333518481509135915721774096512101875414218114253682502364786142371739309199444371797312959870346538712761924273134781897075527985107410568428847341792527098191804989970115794528976383425361369692200380092533891239733 : Nat.Prime 264876280043660758246148452103104988210084333518481509135915721774096512101875414218114253682502364786142371739309199444371797312959870346538712761924273134781897075527985107410568428847341792527098191804989970115794528976383425361369692200380092533891239733 :=
  JacECPP.jsound _ 3391094784 261040233216460274508365058576290153615882925368048471564340062806784829087778503018603314308395709478513540065206443825321365207012681214158142915541431827735326125539596096569082094629200134984820040348030017581655302478605382572988898403046613956737768634 87281084240396501113571491366923247750616964384187096943741172193422587765484146310085812505675108285487550220164125134152533763523860040790857545810921641510093200471240989070485221747679388499718526375099372576755482583720895072153220370556974630545595617 _ cert11965319602640861826180080955102542720788017053732732941948580285228193165373601401188700080521406007414842649831015921053972864996176996065696794593013373740561012046589781583265761322049075798884324176212100750317956188289028622284672072789838120035529
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert6510835563815827346523801928997307107940181767472062254345193601047490616424015577388778506365972963554500483081258212946963661253905814417681832744141717574025843953242826163401976651638714924299465215965741888638323073422103252771991399550828215923048955269 : Nat.Prime 6510835563815827346523801928997307107940181767472062254345193601047490616424015577388778506365972963554500483081258212946963661253905814417681832744141717574025843953242826163401976651638714924299465215965741888638323073422103252771991399550828215923048955269 :=
  JacECPP.jsound _ 206777679108328028700194019213312000 3666450681561580325171607073706570465141992303437904328012828704996983603654731439903089852022552492611894049057820299226567620247871161120073190627694222239132044673438870042049882216297160443122353766898603501559685721644482129934935382935195894702637805490 2614308316967025817522700622523022195943438349832907870650238565086761178433915744140767453468201712622822656330095483301355208755230535003371942937433385195518203335944369538418541444137336745292666692648744923460719480202989677265552131349490715742285345812 _ cert331104330950764205986767795412800402153182555302688275749857282396638050062246520412366685637000252418353360612350397322363896524512793876467524001451532219527496903383492773224876998741934593862110197171354989620932001907576905729352220117903128753161137
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert19389913834192620537141785215362748258985445123744307901161703403254344570843917479241083003035701463456303441065186867322873728688935950911012099779800329531133808681974604271064280173482602502216879546870054183149790893107330885462126027272451469841147670629 : Nat.Prime 19389913834192620537141785215362748258985445123744307901161703403254344570843917479241083003035701463456303441065186867322873728688935950911012099779800329531133808681974604271064280173482602502216879546870054183149790893107330885462126027272451469841147670629 :=
  JacECPP.jsound _ 18845959438602828693655365278800755220814608589221599858394491441403279295189124285865540945312152326455677993725537346373649674185023140667703531438306988481167893061848583782265216029950052466468149206390817333624172200152863082968425692860511908472676394827 18265059501476177465344642231806018702449307211337885339513311907707621172533051564554999003634218359053552075010569389132212588296021605080040734573211783028556012380566391329451615918267168563461415756815956605251588550516476616470517277959088040433218350667 1127599585037154307790386078200682802707212920507841000235571335846054964661659045232102648290530958221231588251070414387260825785223598043762346736248083847486295368823114717499132128541614855407233461909238821997047757664465491216032000744357779746255386710 _ cert745906864408363801096021921964052217212638877636543701552593511352908515783921687942074708310678147122812223750787480238972607734699811076420356212469696901127385471796462345189694189329400912814487092642920559338019759416934417070530291816876629242589
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert3610168606410560460682793034871015974612682045581169834660751494036818559300717322519192974675435213686162301695329976424187067900404821975969365513458110109208725710275846151837117467974694974271522883244158947564837080825411141618230579800352325742529310115721333 : Nat.Prime 3610168606410560460682793034871015974612682045581169834660751494036818559300717322519192974675435213686162301695329976424187067900404821975969365513458110109208725710275846151837117467974694974271522883244158947564837080825411141618230579800352325742529310115721333 :=
  JacECPP.jsound _ 3610168606410560460682793034871015974612682045581169834660751494036818559300717322519192974675435213686162301695329976424187067900404821975969365513458110109208725710275846151837117467974694974271522883244158947564837080825411141618230579800352325742529306724626549 2184691717809606434221571463506010357532667673264578894935087326032416993786662352193946053818957980808157400803614150700443154237429966211364533365666144446541094814836308636813012968826067570147396598173625338151257902098558825611234031005142083211594368268615402 1672562669975131498091555464265462053115303704666501158502895929585973392633427321039474343529181861241194435452307802029683453619473816923438874321198890047911963510436965074771922429846486490774612279263976099725529172239187530820592869198091664006986785924334924 _ cert264876280043660758246148452103104988210084333518481509135915721774096512101875414218114253682502364786142371739309199444371797312959870346538712761924273134781897075527985107410568428847341792527098191804989970115794528976383425361369692200380092533891239733
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1522919134619241590895846896532949759196786728640354219911094188821708037259072167130247197439661500445320444925780636033311594736639374985712260892629815529461844747466832473440507815703398100045311087635607288234377787957444870745151029903943178334307804623078307131 : Nat.Prime 1522919134619241590895846896532949759196786728640354219911094188821708037259072167130247197439661500445320444925780636033311594736639374985712260892629815529461844747466832473440507815703398100045311087635607288234377787957444870745151029903943178334307804623078307131 :=
  JacECPP.jsound _ 234820780572020094836812569353681484642164705372573709774149868606715112287216530894527917760776919533100315243104172626904514114577384751825274600655474223244042758254859372823018602410800585829593422651753281836871610754713911829751817016396160884163391731466489726 475935696542794467566449402677919335001660247969218652571160194183554925406328850905698232146734582550394815986520164544136139619777847228882347275258987419984400068215637954927652434391586912485950741582569616184767474522450602861041764592316934918029401164556884729 88210649168923013508393452214419998861725488198197780947767668797669707970305531969030386167653887857320358135924608044811910571489681643703241440099702740566967820098070497337449623074723753570337741391008260881082078821606225394665593484356456161937831782052505211 _ cert6510835563815827346523801928997307107940181767472062254345193601047490616424015577388778506365972963554500483081258212946963661253905814417681832744141717574025843953242826163401976651638714924299465215965741888638323073422103252771991399550828215923048955269
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert13847380103443642531164472010365139017440888528221004251144033667379327250655904891056751123983033650793239259613282899183493815222908113833652614464539665982345772360182290286500123133597857492592627395736409089161055311539333275579558005883572042672321547878690551477 : Nat.Prime 13847380103443642531164472010365139017440888528221004251144033667379327250655904891056751123983033650793239259613282899183493815222908113833652614464539665982345772360182290286500123133597857492592627395736409089161055311539333275579558005883572042672321547878690551477 :=
  JacECPP.jsound _ 13847380103443642531164472010365139017440888528221004251144033667379327250655904891056751123983033650793239259613282899183493815222908113833652614464539665982345772360182290286500123133597857492592627395736409089161055311539333275579558005883571977670609565821595383477 2814230789210848333608531469799580404216655715492169589906651098304372328655890535080747649511386916286396085436636150378506632757831194032204379405244628516015776656235658772865465269433159061407292775432405670292515960656901196504615531465344939936599038014496750552 744115033572883446463920972358100137983479775922636153299899902899949679223527506627376437292717777407102816288423570397922658812314303031749570237275577182465028440841002126905443738055491064951442354417187767174026646819350265459090367479503590234083479798877473105 _ cert19389913834192620537141785215362748258985445123744307901161703403254344570843917479241083003035701463456303441065186867322873728688935950911012099779800329531133808681974604271064280173482602502216879546870054183149790893107330885462126027272451469841147670629
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert56286138742547048142505426206674010060186325772656018892195776543528038158057483775396737668164710416580956445731889662429500575635211509361392973755437084319184983413703697777598934273157502815846412581888869205662914099251503511331056292322442315748573085429428921799 : Nat.Prime 56286138742547048142505426206674010060186325772656018892195776543528038158057483775396737668164710416580956445731889662429500575635211509361392973755437084319184983413703697777598934273157502815846412581888869205662914099251503511331056292322442315748573085429428921799 :=
  JacECPP.jsound _ 0 1934624616713652673767866935956420874551262216738325204110151226376393903254013622217727391285601693362175620264797000732565917738635593553553655571884232717459782075811724150209496171152960418675937904089701579332455700712277030829284664800502364913729958513445647115 36173285899023887043752872407735707556876424302337483289438466182458448072705914589754737833748299789869688582707307029917115374930547089795435780578095797332417738796456267611603412525808097946819553554962227905394086611067150273543688545220181780381413211397620692857 _ cert3610168606410560460682793034871015974612682045581169834660751494036818559300717322519192974675435213686162301695329976424187067900404821975969365513458110109208725710275846151837117467974694974271522883244158947564837080825411141618230579800352325742529310115721333
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert35033871661712415603846114186223801714125447976399140755394405178469697944159439374373580343677075136506895326821605734934239352513957530165159451771719453063409617188245780213492684532597431738106110550706376939899458676021318020205393493631371388143773362348380759857571 : Nat.Prime 35033871661712415603846114186223801714125447976399140755394405178469697944159439374373580343677075136506895326821605734934239352513957530165159451771719453063409617188245780213492684532597431738106110550706376939899458676021318020205393493631371388143773362348380759857571 :=
  JacECPP.jsound _ 34932677106249228340966143565844669445452269101494506210557192257512708736377892301439292231906232667196493610516652930746942209216372987494630402740560191427893313260374091496035580598202894419799503277984749776720555013634813127720604585903707034642012054331390775984988 5684570837939775953557440500854035631868317032954975876242503487458939847385992266308937714156458691800337307530636594604744646355760277571737230363622123121966383724683589716326290569482772738765522336670134068124026963282905048953266472314765689907258824854139895015967 32217057721187771263272021885332923603164301248240723675112977330928132657452436035090388467779063408556279033689107767171451191717961596518311681624050146458303377631338825315621904709771751675041102418512742426103279257788332021436353638371659653929196058545430064869317 _ cert13847380103443642531164472010365139017440888528221004251144033667379327250655904891056751123983033650793239259613282899183493815222908113833652614464539665982345772360182290286500123133597857492592627395736409089161055311539333275579558005883572042672321547878690551477
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1272460036949691202037966300581557055249319788071200384705064490699473341349410896519435519829203207479011454533497772864059853229411738072448957593440668862086240544463709494021023921643256867116702474992204890796481569114401966312477139781612954030268798611819739433734081 : Nat.Prime 1272460036949691202037966300581557055249319788071200384705064490699473341349410896519435519829203207479011454533497772864059853229411738072448957593440668862086240544463709494021023921643256867116702474992204890796481569114401966312477139781612954030268798611819739433734081 :=
  JacECPP.jsound _ 1256329901951114350168643420566821843028965560110408061290506356846654580585661798480598312542717655668492366718829351101059645287430424369455603177680938586064467049348092622356972954035445908009979841237183123528001018647836296766869928071845380314749978329507179298581161 221619771218492973990304182893004694612030698385986151015939951618855017714803717333822764846487622592989223972830821825477822576788298593965968307479334044056461465128285838676241484024498573559797943295472730034941883030118098392229101666798082133355077182182873373684735 750680317677348874120191940722419085811616907938230945774568080931694095920590426399608278324067298083671376983484770200700069251425655842950464726073734187166668224555097631234390101321771107628406033086305774606399173704211038253334855161384764515165612870057522286186198 _ cert14155325831440058169675128017736874982621490567733553285126448674818532499072699875648788311523875790451190073700185928197396045851040540302124931752272057921434827667377971452518524285912218698755005769540667467601063836284391216511741929495977334077288669
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert7322432647434173134002958411504841990759819678742139465742425157877193068096172236792687793464551672224266366894598721854441018386111570944385077736426634365217335414249963541736051885774498443907062782421229811342315881838869665805277301559488040102286925276470973957501531 : Nat.Prime 7322432647434173134002958411504841990759819678742139465742425157877193068096172236792687793464551672224266366894598721854441018386111570944385077736426634365217335414249963541736051885774498443907062782421229811342315881838869665805277301559488040102286925276470973957501531 :=
  JacECPP.jsound _ 4564462015456122773814989501504755728746238488120461991656742226406913076880616992556163854396385912811777480559968395891373623756736762962416738215055286383589549790047864975107045283442308116385900785550656086620347385335704193387145875472474829806376776624219042644136439 6479845825340237521493069097516674767542514437183105227967869142626884293201657671475650316495382970882782419344549394062064696513291509928888644678035146483785771943062528058390789427334899152802142617166048965257631557930155717350393893062014746444682423183437575364066884 4607040642747166357287817173398614289501872562534344254552363662163660608473773963540692481993301053544589950378155338943665617145423882462753279903518856408575637721757894496776443940297321036904558639155852638646762346089101133566276620986643443529515670825628746139382860 _ cert56286138742547048142505426206674010060186325772656018892195776543528038158057483775396737668164710416580956445731889662429500575635211509361392973755437084319184983413703697777598934273157502815846412581888869205662914099251503511331056292322442315748573085429428921799
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert14000491221894139032213656482797257886332775225754970658499516901861193146199881316747619061104222797292797293502472756185691227154245323643136980035678705880478062362612761474047883544541975261841096769382231275072611884054914973336555444514322338325803937034016541563135362239 : Nat.Prime 14000491221894139032213656482797257886332775225754970658499516901861193146199881316747619061104222797292797293502472756185691227154245323643136980035678705880478062362612761474047883544541975261841096769382231275072611884054914973336555444514322338325803937034016541563135362239 :=
  JacECPP.jsound _ 14000491221894139032213656482797257886332775225754970658499516901861193146199881316747619061104222797292797293502472756185691227154245323643136980035678705880478062362612761474047883544541975261841096769382231275072611884054914973336555444514322338325803937034016541563083694364 996333863578227679760887702792099355512328505145679307338075447144696821161853824375372078244632266612913768396714169803543533259297577885941500094771319766362624912297239093323415677374357697791319215543621289696920132198380240221880141584227811396796652282797926858108634680 587112510186305228890569628788194908895636538663597257896051174616765842851517111141620552802285874299304101003527889165085388904288425950799143208377170511020076807885578122387931960111882359942342172654539975303968264921763027240189687735263546376366914508452766183729202986 _ cert7322432647434173134002958411504841990759819678742139465742425157877193068096172236792687793464551672224266366894598721854441018386111570944385077736426634365217335414249963541736051885774498443907062782421229811342315881838869665805277301559488040102286925276470973957501531
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert126004420997047251289922908345175320976994977031794735926495652116750738315798931850728571549938005175635175641522254805671221044388207912786025124188858082615911445387960639066882041860938224932403638609009270567234416310237124820920910587472196925956367702131601667116452957989 : Nat.Prime 126004420997047251289922908345175320976994977031794735926495652116750738315798931850728571549938005175635175641522254805671221044388207912786025124188858082615911445387960639066882041860938224932403638609009270567234416310237124820920910587472196925956367702131601667116452957989 :=
  JacECPP.jsound _ 62267146866322242739350238744141632822952122766884815879131251059541854857385792746976417564245225735298239944914857228133532109178814745261222768464680754632312651573216602313729684880959281680879360511478038350973295650461123498155671705831889192313014575565698696018244674923 63434943614565326848413091830905173386141500859232828842101410311635222435420718199314616277218515437352550835539681418550589135825434667963952097207398666244971587029743461514152311568789326578474041493960797221399085999848757837246877703857647884844446193320414955162296890547 115970168104757673279183552544663680677574375363320022512433741906451142902600969803581410179510614579012096230940764510144354979840870403376515242415866220515502549026230633942396450951521511475927431519469052926678004362837463704870590553048732339933693943626575028874747446783 _ cert14000491221894139032213656482797257886332775225754970658499516901861193146199881316747619061104222797292797293502472756185691227154245323643136980035678705880478062362612761474047883544541975261841096769382231275072611884054914973336555444514322338325803937034016541563135362239
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1565826632065154816068440727413307639282236953398367856363088551409890685219925687033846142707526586249877909218927280760878600876837951925517431282413969715561423340225779914533744368854294483190915061583723440762012453478086417424455139384839463064728457217114535000481714498611 : Nat.Prime 1565826632065154816068440727413307639282236953398367856363088551409890685219925687033846142707526586249877909218927280760878600876837951925517431282413969715561423340225779914533744368854294483190915061583723440762012453478086417424455139384839463064728457217114535000481714498611 :=
  JacECPP.jsound _ 889744960795825264655139569186729308658772901269604953779207726119986589182424827788911279696851096933356075851156066893540048872673580820045907981222201639490770778651273764856594740716183424445146550839107918554313368414199427754134836482200350749837526808102228820532944168165 1070334753383946475441602229770659780273539119353247891889676748113972788238108500402947011842872567297836818151491424871218442687683670600560155392844548626008194570893560198028520439810879696703820857099846014283350648248001421480809109845795743884147818697756274726700353087869 1393275375380164571015677769239431703576231854969726583579187147957550910413143286479849278765958980672097089224033266047984044187023930315815798969665486765254378107078265843746312311433791922819707855277127475559054879546904623129369101304165752723073702072200414012119598680703 _ cert35033871661712415603846114186223801714125447976399140755394405178469697944159439374373580343677075136506895326821605734934239352513957530165159451771719453063409617188245780213492684532597431738106110550706376939899458676021318020205393493631371388143773362348380759857571
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert48763710925857286249200165529582849218097056111304562803553817369182535728214186626231957189826008002970812973269112609794762544178236462247909361745828609605886343559646752079753123401670358557749253245512046199856462056523540215615026046926856697333582537591178588616368499244937 : Nat.Prime 48763710925857286249200165529582849218097056111304562803553817369182535728214186626231957189826008002970812973269112609794762544178236462247909361745828609605886343559646752079753123401670358557749253245512046199856462056523540215615026046926856697333582537591178588616368499244937 :=
  JacECPP.jsound _ 0 3621332265550341258979285889706117836723739846558852960951037605067263369091137064280825002099537050036331800112602451155071161274167995502823296028889865531287164211796787340791900305553791910328357772004754704057386088967205579277338775550939329467489303082795431259106216975480 16875231549301971031994676900617850868342209282222116857235350759804827500511365866961423692922157334095640221245298150758193587166344699120381556053837508815307052215718077134517720454486014433775971172758157012887894688898182972286022914710996111819649060313775081826345147625164 _ cert126004420997047251289922908345175320976994977031794735926495652116750738315798931850728571549938005175635175641522254805671221044388207912786025124188858082615911445387960639066882041860938224932403638609009270567234416310237124820920910587472196925956367702131601667116452957989
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert2466858608317268396774537973810537176245093874558675223106180513072206117418899273047822250318918092854287486691737868704297447584888626152197319327162494017187612219156268954436436563757766485283032792344442442648859271399318620371406024874915501417065126842593159964605887866680674043 : Nat.Prime 2466858608317268396774537973810537176245093874558675223106180513072206117418899273047822250318918092854287486691737868704297447584888626152197319327162494017187612219156268954436436563757766485283032792344442442648859271399318620371406024874915501417065126842593159964605887866680674043 :=
  JacECPP.jsound _ 1466858423520645008362794320508140019065125039292907899635645712003458419445608410611614008878097867567256560370512407754877006278778364715511389702443202532058483450093703343930087450926642319284118696518317112023389747089447540071659410142805530244719913135154164755943757131154316803 1042682897436354568963760750762464287342138832239200693808591327350229706393055692123691036410434091864521423826729755837034858169285290903316828376208686598586292453233811280836613361582144282785347139292826308431142942266682926885529424013725527639777121240601313409754274930170869747 768395050571064775747807335709625009852956759975547576984692606152564215892778494593215282927159591731207142892035552716288800758560169329359102059014404350948029249884433818061752795281996438044883425694356803814746706746699923731222749442547236091680570975972784194930731669187717325 _ cert48763710925857286249200165529582849218097056111304562803553817369182535728214186626231957189826008002970812973269112609794762544178236462247909361745828609605886343559646752079753123401670358557749253245512046199856462056523540215615026046926856697333582537591178588616368499244937
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert28250464782449357679862008876078271742358815051445948655011979235702904456681234474943660410652249999367300297593782072401614369742144546694963700090376073756160374839361669269303186981586160027684392591461266517528252463550760897691228375196093601431096677417757710547718607569852858131751 : Nat.Prime 28250464782449357679862008876078271742358815051445948655011979235702904456681234474943660410652249999367300297593782072401614369742144546694963700090376073756160374839361669269303186981586160027684392591461266517528252463550760897691228375196093601431096677417757710547718607569852858131751 :=
  JacECPP.jsound _ 7332217806962400937391192889369673598524849393784277089194813068292134201422261526381560638999536470766620776072349172776790331708828096868898782453438590464856080525549288572951004237617334079607888811524545119865753326413020501862692831416118659417583263731492649258092069465379990814820 2143034802887852382410514669381674431246042291579257035547988949885332358320241237958333033031230760479702031051492806401773264093813180158646947404601677552555292590683580000715568951236643414875543710397908718336768954256552978311892807412607520192242576492699726947989136473405885806345 14581011964690679328732232024229036171922195080605975999325118168790079774872996805677589702444179450615193298216011744314426537703286814605983595854514825495569747550115823167363738703386623443521151918644559489513625146917572691611061253092124653056024003956192770618251037714497556006798 _ cert2466858608317268396774537973810537176245093874558675223106180513072206117418899273047822250318918092854287486691737868704297447584888626152197319327162494017187612219156268954436436563757766485283032792344442442648859271399318620371406024874915501417065126842593159964605887866680674043
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert108811942682857981557258208537722229409704443542294883270414810892168595329027209046413961408296402123573851067495597944792686493484379248622424544575736750977766730529317330537925674842748823164936670305184609432000611275474539134366306479243100129541330878852727393356423092962007973211483 : Nat.Prime 108811942682857981557258208537722229409704443542294883270414810892168595329027209046413961408296402123573851067495597944792686493484379248622424544575736750977766730529317330537925674842748823164936670305184609432000611275474539134366306479243100129541330878852727393356423092962007973211483 :=
  JacECPP.jsound _ 51201458778157452750599837500505553941647261985692252135848249828161300363230053488369852544926392960326970076308621785247676748399729929543536513782207924551760080401574026626438663299161568565196106933910931702990468987749219965334058199160284459572286356767434859305353911139613143413363 31821546849794703692404766734057273730677278097458540496625079996487431891073511202030912686498300011134603859412399795200452797550401792686260074375209224858807376205818469260282596917772208511716197945266167502120175894919459820228368760855657523169576822162055686505666097482458078308140 33914775548372863361416247909581457481290631133449728357652400478097021790120263626945013478363285581233062825745396632837017868700774929642420267373475966577561484952001781635854858900952473596726292536925775525121782623295547660414005423045237544222352529932309451842117169264226721644422 _ cert1565826632065154816068440727413307639282236953398367856363088551409890685219925687033846142707526586249877909218927280760878600876837951925517431282413969715561423340225779914533744368854294483190915061583723440762012453478086417424455139384839463064728457217114535000481714498611
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert332336155640551918721716951971124676118854554077965589856582675797133628068798127549783681282254078775872345276621742632934442905562328210623824604656212840925268506132038963710959550505150529474450926406584835545591940620842977584811441356502258324418336939049752211113907777332163419216737934631 : Nat.Prime 332336155640551918721716951971124676118854554077965589856582675797133628068798127549783681282254078775872345276621742632934442905562328210623824604656212840925268506132038963710959550505150529474450926406584835545591940620842977584811441356502258324418336939049752211113907777332163419216737934631 :=
  JacECPP.jsound _ 261491988530198341646092889804532081093562617890285242810464605963132718674638132446478457654141399843215236389374454782141627730597215719703200252585731786678060093125912926727801448745028945296344439593906919502191210780623295311189444267643522932680425272275522557875069350212778177500883730090 18561556573360795780674495052929843343765323691682296462866650342224733451914957658912397970874996626937352783665163579985966602252801076290127068497300751090245681228262374346109704161955662694482628413465433041449891706238676939915819215180595352504464249358923458233927437376566037964659659607 50467922901997824379190279296101407557670946439997582165860796565621694520778960145290819404538601700275083950737846288765644089776166802144933254797251077358529622558331261280391384055300264496550299456873574234462355254514083750710418742505333038491468236119936431806670995958156000742512834323 _ cert108811942682857981557258208537722229409704443542294883270414810892168595329027209046413961408296402123573851067495597944792686493484379248622424544575736750977766730529317330537925674842748823164936670305184609432000611275474539134366306479243100129541330878852727393356423092962007973211483
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert5785301630220744150833901260175177406431442521883648591035740375589222255566330794190991211968400003375681915086760789449799996033406325347448558239059505462336222185328875573124507072948799470339329507333039785867239309834769305534663982449112541474968003982403964642908679438336870624596173505333 : Nat.Prime 5785301630220744150833901260175177406431442521883648591035740375589222255566330794190991211968400003375681915086760789449799996033406325347448558239059505462336222185328875573124507072948799470339329507333039785867239309834769305534663982449112541474968003982403964642908679438336870624596173505333 :=
  JacECPP.jsound _ 4964807911696889584873917463096220703822712322143401294456209808726533974096306501884351105799159800155874849359105201391452982296964551833887487582553569064089630378554658444308719595014318065763129938346328051772042980541761621504241799140223960270274102996596723609993400698751038510618635031973 131827559071214698433297150425400548184913043985722822409480841876200180485425318083540831984795843108113928392378611159290834413531646890698892354635327613525074559122485337198284986407143982772818345030459576122329284795994620578555024867016156876327577472995652720631896732536019525895418136507 5100944012852227191829237786399455286411457255107925181263759465680997385781645845024522342925621425386116623193429705327953571443007245518764275126395513658166014728869329139431764046731087863143694163479667590317545418537954673630638787092540449254975923595247683909736674469973877222279783507520 _ cert28250464782449357679862008876078271742358815051445948655011979235702904456681234474943660410652249999367300297593782072401614369742144546694963700090376073756160374839361669269303186981586160027684392591461266517528252463550760897691228375196093601431096677417757710547718607569852858131751
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert162690355757323917383400711871452111048797131004615992274239234328585307300348339764292828252075648765954340981461676112715415330094751383059357397843595606299844186781406668656676896384836222215728425357846385798993678440325842143548364016930617897167591583087766029236762461348013196084272706175236377199 : Nat.Prime 162690355757323917383400711871452111048797131004615992274239234328585307300348339764292828252075648765954340981461676112715415330094751383059357397843595606299844186781406668656676896384836222215728425357846385798993678440325842143548364016930617897167591583087766029236762461348013196084272706175236377199 :=
  JacECPP.jsound _ 75020311156062176988855930749845022403007643824488115547850128361513830593588274863740013828951497566995710313143498595440208361947555103752878235641801791914553054742766058813505189935614114682097550365560539806619226190721134857336084875687469509350620367887515774296355291350705200733827466148183536970 137550516032022080656162690267528519601394351498298556330597110247953107481552755166035420508625986714459270480026129872385792275823481226440298138257338424239020914265011727060487546611705537839459103263220872080720844115855685330515953255684377731784195136059210370428634494395418810075023313968710489394 58368345220639370939662608639348892765096928648152962273507951558697334268504861031299068800679655011672952864333764184561300841969385913131608273387459737820061730515319387508902863765971622745379697132876539219068260163971947537636032203082000087486920593590295340548436335261330095545037640223562986990 _ cert332336155640551918721716951971124676118854554077965589856582675797133628068798127549783681282254078775872345276621742632934442905562328210623824604656212840925268506132038963710959550505150529474450926406584835545591940620842977584811441356502258324418336939049752211113907777332163419216737934631
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert288008296462044310899789826629306177140111008368853417624273904326137207171928846751285443041653159318685510135125515640283384616306146829217762774758195207499284605435579678116595729103101841000899678187477046673654762069059135164698837610085385583833578067912209707220130445053916222533948615804594756303836584549 : Nat.Prime 288008296462044310899789826629306177140111008368853417624273904326137207171928846751285443041653159318685510135125515640283384616306146829217762774758195207499284605435579678116595729103101841000899678187477046673654762069059135164698837610085385583833578067912209707220130445053916222533948615804594756303836584549 :=
  JacECPP.jsound _ 121233334625770843092712637387951054386729052596655834064509773865882937919341452351673456221094088065970508291883981629262510730868193059045157367936009045420715250273561407775445189296717287734177318866111478743419200159937776233082899707687601030128616761921026756985317427299065253306903672766642126155458358134 233645195806362468967506199474905435122789961378803521535685591948575963595815072808423004138833837781740695693884129588581856287400619318061009312516035503846648999655847914486481833490024688470317738397275517254796400573271660746925178366434315378656562274153844644569808981854721610140724272336469620766862065655 69453307465278211089990940905188475624402330976087420961852489849124012075497948803390542979749024067986851418885276956706540879412931823314430435750952679160913197137472561372526309334894764957243632117943283767158006299572553638408227323311384039494177322616862510007254709404148808461898755610814826484253001057 _ cert5785301630220744150833901260175177406431442521883648591035740375589222255566330794190991211968400003375681915086760789449799996033406325347448558239059505462336222185328875573124507072948799470339329507333039785867239309834769305534663982449112541474968003982403964642908679438336870624596173505333
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert106017778212585173577009040750463835270357817009375962711669794437467755416939081487754729252273955393600873852066391562777133455323173302983951340553842489976273894295231436449799126996608446646189532655702871441064803498409788523963799720696069087659005279002497994595714929374928893338273915129109159594739632843241234919359120741 : Nat.Prime 106017778212585173577009040750463835270357817009375962711669794437467755416939081487754729252273955393600873852066391562777133455323173302983951340553842489976273894295231436449799126996608446646189532655702871441064803498409788523963799720696069087659005279002497994595714929374928893338273915129109159594739632843241234919359120741 :=
  JacECPP.jsound _ 85281888709281125811642174673825661610474722103817843138358597914854398282369997030832057729634076166096904835517131050643342686953149410387360397889577694947622399078571593376169451167845725769437555148141439554477216753130438023150610647651676138704144814209356097239797467753133258244973878367877820787349830071573524465176488972 98540687093354384548379929684276031064588768209917312614619780546112939793599704383061374672933676339707598590359286475066381431122886687480251205505118143508575485418143861621535936765176857739365869204123881393086560375878224012383674401643603824031871472816730761740228670577448966504363032413753908935829414374423535527927993241 55612616780591979448080512562127981070446769389759351489108652807901261833617991646708047479183214956668730759235732225897783827821933655543082644933396899570807875541588739226206619898090797160231453534664251210366726511197989297701786917937376079648526616011163431093546331573985543136361590215434767819079922695962475926281169350 _ cert288008296462044310899789826629306177140111008368853417624273904326137207171928846751285443041653159318685510135125515640283384616306146829217762774758195207499284605435579678116595729103101841000899678187477046673654762069059135164698837610085385583833578067912209707220130445053916222533948615804594756303836584549
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert79321536048732266644557224891153886324670076267417773904602962309625638146637483287983897956477343714306448899357029546575497477141287181830148815173575186602849423809063459835144572509551925512887661442371167424462463886992290375997763279775210175740469213449282498607729971081603969126876152148009273000439953311697415992224516742057562963 : Nat.Prime 79321536048732266644557224891153886324670076267417773904602962309625638146637483287983897956477343714306448899357029546575497477141287181830148815173575186602849423809063459835144572509551925512887661442371167424462463886992290375997763279775210175740469213449282498607729971081603969126876152148009273000439953311697415992224516742057562963 :=
  JacECPP.jsound _ 0 20347215185953800827023686268468891811360480424175155816595073079939371186679167752203538550590729302398150809484261390378163382841803588473291915533007798264569878652913401804330495764997726392210371170489133051503168189722806486525947241132980180733495629803043853679589381311717531292807456743880869540260253902326468213449928477220409297 25384699177469964660219886285810638292059759798304506852774189719370370272993129063640288610960355388960177107591768434642639655720519244889460496038480139873216205998089393401965102167366217770148466019954544911774867214362308089609036840230561899274198847517552602660585304053600508407452550291160835322425033727872284247563666316257834171 _ cert106017778212585173577009040750463835270357817009375962711669794437467755416939081487754729252273955393600873852066391562777133455323173302983951340553842489976273894295231436449799126996608446646189532655702871441064803498409788523963799720696069087659005279002497994595714929374928893338273915129109159594739632843241234919359120741
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert35790590959012437300424020885912653894668060442545306345721998020763874562506152196887926613044185779988498501429985944680783641163443048026399616745653686371885085667463714386109924753340712683150927966839055924704164200187527802628451588765912750140884689176075335954468843211235373977244039504344474870120069856135304861839456821625352987035041 : Nat.Prime 35790590959012437300424020885912653894668060442545306345721998020763874562506152196887926613044185779988498501429985944680783641163443048026399616745653686371885085667463714386109924753340712683150927966839055924704164200187527802628451588765912750140884689176075335954468843211235373977244039504344474870120069856135304861839456821625352987035041 :=
  JacECPP.jsound _ 9679475695389106556770525552303684283234476566562356361423825997109385552046690869246153293733763257641217833345719029927427408111534955362144607520417417580986160025843049179154708591620590039343766884169496939164055214677559252305415363505408319798064006635491503558257649375458604224679001473392933909117498318909553126811643372687120524893376 17469528612674765289450758107466260525187404998522833891426128998073872424089429317346260181995347039749043890008846857010707615891064029523821725140520174061721050896076992777598591778743526166645362128857624576044031402461489328941385525644491304221604146731099169803696655095108898544500416148910405687644102143117750444477663065295681334840084 34033944468404883843518098115041165826575425522047317489417355004040114735667795835944728978267765039565775430740126084603340629168478451174153908849477616904326407569769997420817993942187640788494457543668002919373391551166476154465157463031107595989854733241392560586884776533741429752326759876510280238804655994985598898442182654224819343232468 _ cert79321536048732266644557224891153886324670076267417773904602962309625638146637483287983897956477343714306448899357029546575497477141287181830148815173575186602849423809063459835144572509551925512887661442371167424462463886992290375997763279775210175740469213449282498607729971081603969126876152148009273000439953311697415992224516742057562963
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert168358939871194505061194594247333123920518556321733121050276278689673265942028939934160806787759849909065896950726653883778406248032836097916183797171554940693347442979749312447694720769530063650817678511005955370108931135563848840430993601855605520012545874367764245302603449619325957674647576690251235251856477164081034399672685818051527261551593423 : Nat.Prime 168358939871194505061194594247333123920518556321733121050276278689673265942028939934160806787759849909065896950726653883778406248032836097916183797171554940693347442979749312447694720769530063650817678511005955370108931135563848840430993601855605520012545874367764245302603449619325957674647576690251235251856477164081034399672685818051527261551593423 :=
  JacECPP.jsound _ 163601014299932422495118618037457395211423289236434349781073068300384185310351972569261356808745562412259307410745643494372666054491043647352736320994963126677413036246749828752619319105205893564239593458590864197799426852223646030045739095202603550089551078163561924009429897863967543981317985903325361890207554220805984644225692495043674376317686907 84668081933143366823615538024448427986551098409593290472687548031010391361774241480547941047416442996870541569879022903726250070877957151592193384907068251735991334467135483852268492314046097035432409197698113437999041622330547847736941715387769170132730257854252873833207062251020983889649040375202091016610090310377183852549539670715064567026609854 54093479616523846150941364877106101873127022757921585698000988456807805931310427002416413181880995231141341218366860215786139494806553739625603680636984570778007609429301085028047958162624411049403857968295300298337677972768376530611522062249450782449001485666126561018124133416601620000621197341404908094443876560435988720426854580777922657434638205 _ cert35790590959012437300424020885912653894668060442545306345721998020763874562506152196887926613044185779988498501429985944680783641163443048026399616745653686371885085667463714386109924753340712683150927966839055924704164200187527802628451588765912750140884689176075335954468843211235373977244039504344474870120069856135304861839456821625352987035041
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert837080649039579079164259522597740292132818262031657077861973657645055478263767889352647531348741973747875639639012923110146235865219261078839265839536971165127323486495313581489061945319832952800929149253369676533183719689704029746244688447163697472713839085461416174808633912285676767392544649400060276155254809903704249443106851182581342828237644279113 : Nat.Prime 837080649039579079164259522597740292132818262031657077861973657645055478263767889352647531348741973747875639639012923110146235865219261078839265839536971165127323486495313581489061945319832952800929149253369676533183719689704029746244688447163697472713839085461416174808633912285676767392544649400060276155254809903704249443106851182581342828237644279113 :=
  JacECPP.jsound _ 18954650414555142664995659014499600659239445079235934076162812456382792330780648414629733017071022761818039416478497815022470810792523146342740416258589511180643885458942415564298284285455026463033192351958041311398278806289055832423174056803544577524708564922447593511013009082017481409396895195532275205788237106552098196595144858662256792865380679060 388802331972879871283186519035829533155243933497399057386337947408892975713827540037690007283866207150753602930224968957245188116234715278570490851630433671880090615190999371266027616135520946599054821898462390564786405579118520102060418677755259587959297395434208742601073775957721800112808283558377839264712139118237186475099308141703318145074119963862 635918404362569521177284442521289588512323797950059717539617668730606585673685673941961191664797146678203735485732691094957908083635906910202858462777121460123196124179243450706492568463063453905331776235381889225249198985515855854723098909217908740314771393951877039087331469666885065192313142107614067742796203807508292810163371528993967282586870839425 _ cert168358939871194505061194594247333123920518556321733121050276278689673265942028939934160806787759849909065896950726653883778406248032836097916183797171554940693347442979749312447694720769530063650817678511005955370108931135563848840430993601855605520012545874367764245302603449619325957674647576690251235251856477164081034399672685818051527261551593423
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert164904887860797078595359125951754837550165197620236444338808810556075929217962274202471563675702168828331501008885545852698808465448194432531335370388783319530082726839576775553332895895090195903380402600167369271920101400655028711140698072351536321662311523112609566017547265605457898002379766178350520998743844417841275851012248673683923483045265705140517 : Nat.Prime 164904887860797078595359125951754837550165197620236444338808810556075929217962274202471563675702168828331501008885545852698808465448194432531335370388783319530082726839576775553332895895090195903380402600167369271920101400655028711140698072351536321662311523112609566017547265605457898002379766178350520998743844417841275851012248673683923483045265705140517 :=
  JacECPP.jsound _ 138614478460366227525489515165125036440280499470844205123624450450901608124565648495758908469890419077097376658431506606124149279815596662112494702072096766769116619447471945648547672085048917501252151285944820365170084839627342149410233602980595648520255732896174818715698059088551030829087844536664866489972586967648738285543965013707817448226253608486401 135638946894056468151356464946139951110619459615698365494640887445512027361579782086983757765527847712366228571139315011331853497773405255250516019988039960144445802656262974948868882240559506736441888109661597972750993544897357817771419162681057448912593126658705895048011743888789763669139068548838524308467277729365358350403266861641775515055831470256145 76530379266660236260401864456583411409304714259393927236707695205555222031812542372992179449532467869410126142149295793373006406224475992308965436099845680816918816363723453666109968570739991786061027075334227747442980976612777816444365198414034651335349845268921277720129783733532168297065862310624607513927928793519031940611112949909844973452999801163940 _ cert837080649039579079164259522597740292132818262031657077861973657645055478263767889352647531348741973747875639639012923110146235865219261078839265839536971165127323486495313581489061945319832952800929149253369676533183719689704029746244688447163697472713839085461416174808633912285676767392544649400060276155254809903704249443106851182581342828237644279113
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert15677829583267082537958210245247190231337103260221633464829902974364344050965506870788214783141300161143028704004718188801580188884284399576286354829504629092764687562121354905721238768484497438716453057473364764082354050682312606320527467681751927486825280362037743488698842131995865418709414333244003517279450826163641071625924568372827079749691002154005746215313 : Nat.Prime 15677829583267082537958210245247190231337103260221633464829902974364344050965506870788214783141300161143028704004718188801580188884284399576286354829504629092764687562121354905721238768484497438716453057473364764082354050682312606320527467681751927486825280362037743488698842131995865418709414333244003517279450826163641071625924568372827079749691002154005746215313 :=
  JacECPP.jsound _ 14418251817472132026011639659436762004335584716973289667729149106194218549891062533174610931233111293544278868163548603332736723490496666762271380798406244809774945809681011508034835921166022986922639433581063256336374084170777302701074266280787840270484107197739738145732318792780770746853017337748516484068154508950434390170374541667401336229362738782538293493151 6772409816483815963994881103994668042325151325118196088641334014557960329947779920292379140592045359113853269505570031457360436902518905029131859259720333729840284658289096701600856836128366948791536661222771612748699409299852526854316543084502031593428253773325155560057948968835254475787954802340320446054963402130119330168221653044607862796676346945520680031018 9395445699138186403987559415983145354432232619676024263183863221682028811577271665739992754557644368250718638558136972510903882113432445460789867556174582718023330196185637558718349615186155742144680854730703825996364384121164815903755684390065282348028426643945860881272696027859811739206392980145047375332664714109474067906297968084487359932744999431764413450791 _ cert164904887860797078595359125951754837550165197620236444338808810556075929217962274202471563675702168828331501008885545852698808465448194432531335370388783319530082726839576775553332895895090195903380402600167369271920101400655028711140698072351536321662311523112609566017547265605457898002379766178350520998743844417841275851012248673683923483045265705140517
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1644506811213911239878070366913964850772551104668606309777465380475604209137921086391082693848142447284215542825314405587363990507192681809848164811593589264220748405750418438247832571479162070285869564757765291082926409270324410048926642360898380781286696368273896241014961876867102567098251950264240794189195752605908519010441159390949879988306421182351815183503499028770707 : Nat.Prime 1644506811213911239878070366913964850772551104668606309777465380475604209137921086391082693848142447284215542825314405587363990507192681809848164811593589264220748405750418438247832571479162070285869564757765291082926409270324410048926642360898380781286696368273896241014961876867102567098251950264240794189195752605908519010441159390949879988306421182351815183503499028770707 :=
  JacECPP.jsound _ 1428420938914981045766674719205433646398411198141092799315777438992800763507107002469428386104897704595133671609851978377654088661952638530312642800711031873969719017039345838522371370365774205752862646873926786130736771169857368663251063525184875339319638236424420050240832559932819138415311780810452237448788038934977794590942714297686984745745808168955300879419617970861886 1445893490099006310408433260808815840848448555490472078357376121028814249004874072278567228044908149130925643164054924532473688822228581749605453664196565838825361520473769288809782204515543070923567844399191723882398450219494883419874216632074284866321902115384935768370141090399746946438640965126454934300824196339822260821688532827571348062238950937632834387629482812896628 737015969110202272159460453486216271907512652798389975260089285815589108524038681430289817724594156184466162279712646492484495777815036772757282145742012222162547172983496777053603354022954094750419224481494595619562127643414901424317221818183954405951916292758071260034521512436265462623308920056335934109314632701262617260250946749942747051584122709738737926903725794120617 _ cert15677829583267082537958210245247190231337103260221633464829902974364344050965506870788214783141300161143028704004718188801580188884284399576286354829504629092764687562121354905721238768484497438716453057473364764082354050682312606320527467681751927486825280362037743488698842131995865418709414333244003517279450826163641071625924568372827079749691002154005746215313
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert9191175661124264668866212271891444458538704601772290080635207595220295260451186499089659469004649286018299676301750259882609394766443504634674210380511841402112890876569073389510906375038651935914270925285244930856600115051893473233487454025232067581976021565413999939942745748788275982977285643290795309397617409221048405335060387919094585271547156396229989519391404490441748736615961 : Nat.Prime 9191175661124264668866212271891444458538704601772290080635207595220295260451186499089659469004649286018299676301750259882609394766443504634674210380511841402112890876569073389510906375038651935914270925285244930856600115051893473233487454025232067581976021565413999939942745748788275982977285643290795309397617409221048405335060387919094585271547156396229989519391404490441748736615961 :=
  JacECPP.jsound _ 7915524850292460790972997186244318526047225739618491153320634489235015016513845778384369607592659590082286256361488282847137450431151910757500417776385817107308581707200741491182010492139148370518898900351340729393380923358354359190648249687454424226603106540897900153026575687097615804060917378208163326369598296037079589720109109763849376247366019019742227850091267788942535298478549 7366631422030506795397555676631547201776792040115487221135896160935739031225056492156502536985078192880172302877438841588653491511489171926137825406854788866758367770819841847320293862022802043913463610296021183156669528199338128214881462056184805954301246850225601561642520556600939325039432211253898621095089619987710183624096223621222453148812639746606048040517481408531683055772879 5991759943339281039323653777480242725103258023297734980583688142904411971193119774516003497331903062623670145760578890941563445886953132291458553850901488914633583559875598368706262705526006903208665880958773052866104951193067088347400405755695662323523978631718744547985614357178132741498322251877153516293124825573638202452304275621539267455404590244318055456166113865308842097050888 _ cert1644506811213911239878070366913964850772551104668606309777465380475604209137921086391082693848142447284215542825314405587363990507192681809848164811593589264220748405750418438247832571479162070285869564757765291082926409270324410048926642360898380781286696368273896241014961876867102567098251950264240794189195752605908519010441159390949879988306421182351815183503499028770707
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1139705781979408818939410321714539112858799370619763969998765741807316612295947125887117774156576511466269159861417032225443564951038994574699602087183468333861998468694565100299352390504792840063133713156662882731402072092737937517820478094046100971609089602404721239143272475112781143718243066682799018013062541886530888916830097268449437159281242127728560246628286495853984085527059781 : Nat.Prime 1139705781979408818939410321714539112858799370619763969998765741807316612295947125887117774156576511466269159861417032225443564951038994574699602087183468333861998468694565100299352390504792840063133713156662882731402072092737937517820478094046100971609089602404721239143272475112781143718243066682799018013062541886530888916830097268449437159281242127728560246628286495853984085527059781 :=
  JacECPP.jsound _ 1067779278309643299207082893589353686920970236590793239513879186488898649444218048811810989295502027756107258285134509913433186858245328663252391912364522751819422548277609164137292403452315484303633473931519434855350439515597258490054100087026615189907402516548315339835563437209619009081896055023482092924761337064915809506456363024742427608208863780143031659355461232585423597699410116 719552138626776188067194615304314550309383764956986394536730261133643535508724598123982451139329045085461476910061035950352383327209591323859778805200710144072490362612049143016051051409532425647770574560059616814531776182965033814042915624979285948165082854363092523023757830713152779920232741313517494441889510833258160970448312769246873462415165174124500299120069233961033383523662042 1128536787408647908195200263275633871742178060475893709659749539058076264857421795662537066424841367872175139524213153298006587523318697315013226787825490019605327280506260884575924538801729584275669145343425806651423729697486808085633049923927675610433786991826332600243548329406276537464548611223011766337087364539884487666675756162519199695530776433469048608413857112595346172363767425 _ cert9191175661124264668866212271891444458538704601772290080635207595220295260451186499089659469004649286018299676301750259882609394766443504634674210380511841402112890876569073389510906375038651935914270925285244930856600115051893473233487454025232067581976021565413999939942745748788275982977285643290795309397617409221048405335060387919094585271547156396229989519391404490441748736615961
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert38749996587299899843939950938294329837199178601071974979958035221448764818062202280162004321323601389853151435288179095665081208335325815539786470964237923351307947935615213410177981277162956561975877837195039632385209225903874673827758549053588005307766150121495133274637059480723379696424628626344443384415363219113588878172264972494540996649554207107063596812054845056748907228367092509 : Nat.Prime 38749996587299899843939950938294329837199178601071974979958035221448764818062202280162004321323601389853151435288179095665081208335325815539786470964237923351307947935615213410177981277162956561975877837195039632385209225903874673827758549053588005307766150121495133274637059480723379696424628626344443384415363219113588878172264972494540996649554207107063596812054845056748907228367092509 :=
  JacECPP.jsound _ 24986514806125195784086918450286527450121706733191941415689932861820550393637906636278461348731839147549673092625326862623994086378776908345846218300188260755139817949410971862581323526739700965855029979310037112031025979525992590149256434594087524666629254470787677501382204202800460206879663464785149787318472329628915751988516263257588807061385742841579806845164005819729919178410687396 30460777318445218892772478741474457438759804307412697787390291003621518572054822869641457690962613203538665559026280650779669872938129929984029519518358565727044589579723240365821604677723804135418222555080729469897364110684253390091625761026372294372537120057944916018107719232410043123577108681015019732564681490332980516566766908292937338409098557241799772711226735785346352802547877285 35758252375717142873937599633070967717529476755150916739431106948510441439272880206696522911462084732284664055135063768789270146636053359386935359527735355101183574067745158419511556414401440484480344875984220654027337102968126720160905777893941778784382039541756339834203071074761095544149542139824584808872235112911998788290721510356883692279909523534831515544886594425122625921420820439 _ cert1139705781979408818939410321714539112858799370619763969998765741807316612295947125887117774156576511466269159861417032225443564951038994574699602087183468333861998468694565100299352390504792840063133713156662882731402072092737937517820478094046100971609089602404721239143272475112781143718243066682799018013062541886530888916830097268449437159281242127728560246628286495853984085527059781
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert10686884808809391757900105433242756202399063785896800622907614508544487718432265604167247268980428821468434546228988085700930145495524507863207034699109755423811229745932081075521031563217538088001260828876779244465653385359540784776357538758639523393508278487833504967478596495365255039257538614535592584881234948962515052234963848138544233771987941905746480547678821599193570618488232484646622861 : Nat.Prime 10686884808809391757900105433242756202399063785896800622907614508544487718432265604167247268980428821468434546228988085700930145495524507863207034699109755423811229745932081075521031563217538088001260828876779244465653385359540784776357538758639523393508278487833504967478596495365255039257538614535592584881234948962515052234963848138544233771987941905746480547678821599193570618488232484646622861 :=
  JacECPP.jsound _ 10686884808809391757900105433242756202399063785896800622907614508544487718432265604167247268980428821468434546228988085700930145495524507863207034699109755423811229745932081075521031563217538088001260828876779244465653385359540784776357538758639523393508278487833504967478596495365255039257538614535592584881234948962515052234963848138544233771987941905746480547678821599193570618488232484646622860 3793205580005628489075902715354844328197809822105045918178998459738255294051297343223860554329861475396305496096461386869717079308917120256458428957554569951695399012784969411654239048459059095567006921431274468582647535515241082470311375523188701848452210403625539890212557344296579141871204708481021398093757854342777308736048651067835654391261037020295769601289284357742629001683022898428576853 10300259330948867417496928035143834202197610621293029815495662236753860867225862145819405582960081503979997907728903790404743546857484392017983722501551313591920953331091282938421085008448136485163366602647217254531104301733319418634496879661161628668118236025892477433788311422574484744274895521674195185724029558175084215669331964879578841174066512655508494395344663699792284996380917425686081042 _ cert38749996587299899843939950938294329837199178601071974979958035221448764818062202280162004321323601389853151435288179095665081208335325815539786470964237923351307947935615213410177981277162956561975877837195039632385209225903874673827758549053588005307766150121495133274637059480723379696424628626344443384415363219113588878172264972494540996649554207107063596812054845056748907228367092509
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1923639265585690516422018977983696116431831481461424112123370611538007789317807808750104508416477187864318218321217855426167426189194411415377266245839755976286021354267774593593785681379156855840226961901059817141149277317803891397666128046741108216974165591132098596526730327835689370308155668406931478731782830904792776505047760445612244278019779019802862175706055477784098325544260344105150126441 : Nat.Prime 1923639265585690516422018977983696116431831481461424112123370611538007789317807808750104508416477187864318218321217855426167426189194411415377266245839755976286021354267774593593785681379156855840226961901059817141149277317803891397666128046741108216974165591132098596526730327835689370308155668406931478731782830904792776505047760445612244278019779019802862175706055477784098325544260344105150126441 :=
  JacECPP.jsound _ 1749589486464534370989579001323941978293685066951393468130406852949403914974165245339176827321455682812574664519756832192786232960869158691684173779710179133408474291634813242096099207233007307765068964657767439238778912301716414485337916889479884354057669068539044513467252107382865657061700470018709102388658903218457605888728096938265851883824687236449199992941919326306968434640461234603423391132 731410144502424768737234067559114593328432798766036274358625365115847140254813938527648506807863691118497686602526180661718038042795657110864251740234491925835627137966090092237794310540661717284394643634049937855696731236837643217520361854090938521541916391813515652711801636776013173617627300010239742384708399421080347399833496278833851127672590780535251074338172700848053904335324541036379478487 1052968022291063042883229051574122207792556996249356839968511365079422663867403700546354581593416789652849391566492311294074308963136133200220683616519214054211167252014364009715737142852958717357891536037912486869167065607320800720086243002119597882907367397186668479131826391593316284028501419854170254041400868629704672851274570283750927427205664753255231880647125763753044593264401970190461945653 _ cert10686884808809391757900105433242756202399063785896800622907614508544487718432265604167247268980428821468434546228988085700930145495524507863207034699109755423811229745932081075521031563217538088001260828876779244465653385359540784776357538758639523393508278487833504967478596495365255039257538614535592584881234948962515052234963848138544233771987941905746480547678821599193570618488232484646622861
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert49037412158310422644630107786760381400080248125414623466248963629326894565289556660657664128552836473037200021444485570523860028414943935800797271138947059347483256362994109939892784589717466569079065724474918448811333816280922136762518095135038568436808122066519294539385548148984202014287761236415429264002411987919650225105090500436743388686558953307067050681017275718776228507190535771614410214389007 : Nat.Prime 49037412158310422644630107786760381400080248125414623466248963629326894565289556660657664128552836473037200021444485570523860028414943935800797271138947059347483256362994109939892784589717466569079065724474918448811333816280922136762518095135038568436808122066519294539385548148984202014287761236415429264002411987919650225105090500436743388686558953307067050681017275718776228507190535771614410214389007 :=
  JacECPP.jsound _ 41849942344136697530859886282007790411606826639893604037390582851003626754003601881459177381972031982558086320677945603332264057397028319787644127863008224541236975482903925611630545936663198300465827720089684484062857185796411330979211185947180242422865448292400748411345187537340431007946215017842169452648589588639587051230536946202200343482912576327320235617174300451342914286128732774555383956255736 47901684167091640955870764866684395451752553419124990483065580700190972490781518619942344249211087981006182220580986871275684308542059419932073772183574273430787985823519192344087824135293148823619590460977554305327792657225010803301746282601117947248735695125938924226408055313718463335681084863124723932592331499659979788898834121994805693751607559486573322345566646550732127946395079967587078819937285 31999557080004886283890341571363098606923494027801298652389118499771787509281386534787650106359696599441154735602337881571393425541708636064084852715565309361126074193301962798007966299137573962322263130527871069365485112552899290738104764538335725792748742330166143642419801944245873506886708621374535834820142514623783472453136563874408515023049141679567964911643221674862442032609648155784658518590011 _ cert1923639265585690516422018977983696116431831481461424112123370611538007789317807808750104508416477187864318218321217855426167426189194411415377266245839755976286021354267774593593785681379156855840226961901059817141149277317803891397666128046741108216974165591132098596526730327835689370308155668406931478731782830904792776505047760445612244278019779019802862175706055477784098325544260344105150126441
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert28820179214041019371457865457199932893685592083180071753944613926101760650886604197083279892576328628405079945345714287878371508761099475730208644352315746503419559179931394000523016032914211242799591612637660513886478055966914533429989014689709988363410656237949791032392242532180795062841008226365577153148362964695458762706681654084701199713174701031602698729443878547799772789786582354511583880748217635527209 : Nat.Prime 28820179214041019371457865457199932893685592083180071753944613926101760650886604197083279892576328628405079945345714287878371508761099475730208644352315746503419559179931394000523016032914211242799591612637660513886478055966914533429989014689709988363410656237949791032392242532180795062841008226365577153148362964695458762706681654084701199713174701031602698729443878547799772789786582354511583880748217635527209 :=
  JacECPP.jsound _ 11789328955241851941949568110599880929963817451850402634817585802888802136209731576209201819004545774954648480008487489834335101191102333779529516016385459734080353998011022607943259688151142125560129874204241391026588555266082956868786308220254015177620337956434594772463288801549695752860274250231406895186080207619444109741097544627369055984701554767711089017563201216681656028634571682583064489844632553720303 21729688680551919813229112358888594965211927337631124971297654254116045884484594676423530379136488299699495910332164903708900376348835245708049207260784769203773218159764450879486555125497081850419046770356756871292818821826920885744704554606420507002195270672891085228565092506111145343635005715533609902296951788522729357582937712516453324917633166417101114169626315539936306074285939829009593216395777614297925 281326887051176910529462876819258043220424482408655780199552443558943826934903078752254528723492039880204169243308624359806384456163144094725442435474928741271291940017387452857014044156863587700336789184127064653901656169901706138023789055239955061525788080052536408572447634634392783976307870326768931273989132341775689873740143402031368608528520454764738784393879309501344010486868885158384141996953561664979 _ cert49037412158310422644630107786760381400080248125414623466248963629326894565289556660657664128552836473037200021444485570523860028414943935800797271138947059347483256362994109939892784589717466569079065724474918448811333816280922136762518095135038568436808122066519294539385548148984202014287761236415429264002411987919650225105090500436743388686558953307067050681017275718776228507190535771614410214389007
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert810430914468737804476536788039646653018710163974629112293854725504824094742229700890871494797094404360311941408656562280580445259142684032932030105938345865372638143376999673234314733276038761361472699673672883598086328844270279226468041391504593185011238515073366590797771224168707810938861386669557493996804218976460463867711088451155022249958424501426157981427242107033714595719046229471635855099609432454109874077246012859 : Nat.Prime 810430914468737804476536788039646653018710163974629112293854725504824094742229700890871494797094404360311941408656562280580445259142684032932030105938345865372638143376999673234314733276038761361472699673672883598086328844270279226468041391504593185011238515073366590797771224168707810938861386669557493996804218976460463867711088451155022249958424501426157981427242107033714595719046229471635855099609432454109874077246012859 :=
  JacECPP.jsound _ 810430914468737804476536788039646653018710163974629112293854725504824094742229700890871494797094404360311941408656562280580445259142684032932030105938345865372638143376999673234314733276038761361472699673672883598086328844270279226468041391504593185011238515073366590797771224168707810938861386669557493996804218976460463867711088451155022249958424501426157981427242107033714595719046229471635855099609367452397892020150844859 721884550407784274635830776875461055372167036370986307944979022260290546561229576193753230482447320148026494947358178193756993540515130167420422127510024233328392434668883631422505196453250319372941648101417132542508551282756314915555663065548629225535272532515584185040527098321978742135536467416029927324258410993745044247491481026775702748851686021000563979966427241618027019012134702648707474207662666152878677791591846135 420388688630645330759170303069582178877001683605404529460800383959764949488565175436398125752872339549939075922585138231671245476007807514019298748835509741752683638388409398733290801690384826460639432523112907376511502456974778747832589666236462545181630939852952977618567736655532358120659519506686124831094127439692582017807003349100898397095029440511554084102363880445650865817281674146237930670652139014183085920221651873 _ cert28820179214041019371457865457199932893685592083180071753944613926101760650886604197083279892576328628405079945345714287878371508761099475730208644352315746503419559179931394000523016032914211242799591612637660513886478055966914533429989014689709988363410656237949791032392242532180795062841008226365577153148362964695458762706681654084701199713174701031602698729443878547799772789786582354511583880748217635527209
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert1954759365698595584397406732751627727081128915506805418852777597917635716518258038548782045450591703317072402677679628220760033965052153887432056615523290227278803201825323211841167136661805492403872151612898995238531331688078134646193120886617370542773891849896504132284966464116408765545717116968258037561451088382813131916355702748165938407573515774166444275493359030459237351241588221156889622130383480739512540701301060216377 : Nat.Prime 1954759365698595584397406732751627727081128915506805418852777597917635716518258038548782045450591703317072402677679628220760033965052153887432056615523290227278803201825323211841167136661805492403872151612898995238531331688078134646193120886617370542773891849896504132284966464116408765545717116968258037561451088382813131916355702748165938407573515774166444275493359030459237351241588221156889622130383480739512540701301060216377 :=
  JacECPP.jsound _ 1304826926736953322008136460970473173573294342318540175911610281909747079849648560417917362089074035506093627159280154496789286264512894658810947506829379991345976526171975961485901455553110008653752038963657923775854891697242126083064002103277470527339538981921070096082700205313221121541757592255068616197114723280500854655440185648800965770449914415593931381175857828806182704878476357611963397287028676048509038440678326586092 825527723803153831097056383951037344387193062054533047122838788360325976406581474274423827399034020609779861279646884336785525993045657872097137420728637380060594686222610219686060355260576421938844041714278608662669782762918054767919353403899528885001970251791122514762834739653853811285979439021742330491406386925813529680433465427718792430827794216746022022438710918167030425861281864902016765838585902377469664570251359605998 1229953358218314680768328190105761944473229112789785256612820046771260159518476397827068616835082300869219833052135421648893674346606150240335550502173993970635010348809290010273677060005981107571443132678913376732312625146006362172863026678993255275679629757358129118585313302154546155160308602854633503492135782891873154416108283689558014369922189052851640227190780524311806875516675025250661667634711210977139070352719430484161 _ cert810430914468737804476536788039646653018710163974629112293854725504824094742229700890871494797094404360311941408656562280580445259142684032932030105938345865372638143376999673234314733276038761361472699673672883598086328844270279226468041391504593185011238515073366590797771224168707810938861386669557493996804218976460463867711088451155022249958424501426157981427242107033714595719046229471635855099609432454109874077246012859
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert3327000440419009684644386259143270391492081414192582822887427471655815989514075181610027041356907079045657229357410727231733577808518765916409360359620639966828523049506700106553666466598392948071390402045154089895980771556349366412497150905737040584679693835158339335030322991811618714976393787944833283609515794893793672309921216545034301053877147241808373775453978282620641590691147169418368457694798028275436913717251397996528157 : Nat.Prime 3327000440419009684644386259143270391492081414192582822887427471655815989514075181610027041356907079045657229357410727231733577808518765916409360359620639966828523049506700106553666466598392948071390402045154089895980771556349366412497150905737040584679693835158339335030322991811618714976393787944833283609515794893793672309921216545034301053877147241808373775453978282620641590691147169418368457694798028275436913717251397996528157 :=
  JacECPP.jsound _ 2701351582843718418258782565401279911545312347071787704512827208906504633144712241234238280217969496747807564575728345506769439818313467105479799846197469099612241296161918385109558554242880518071891284778020356947698831370696971656166695509029160663654466023071079587371001786564562249035085232055366165282339644927371857212603804042693756590387892047083924307320280192639537073840597261768524344454601929929191541537067308185606647 1743589159362865928640933965594213554316151646452724881481451106688465702448291897990124503394283043057059793281643145193708728077648613307507117852673436517316115536126524535319770248893538732039692333161172078572351801218443442349057551435405376040970335352093495721825275574214448835634278554505436311466158275077292488529462956058397264573906055391482676326912744200843495368924142501207402922806514433103407274074871532851365967 942362067964266754265016742701001367207672618412771436979371798856734064358226997599609418277670732446499220444737372607226661258760525637052688201767219000225507315757090140250562980971420618521107868555447076922244346960192793175700649796424523403345709324808113398835881654602979961907007182233266352181025930047719625260692346568501499919375231184163945252455836327414317632429095347500677935311622572540863710060051049616533093 _ cert1954759365698595584397406732751627727081128915506805418852777597917635716518258038548782045450591703317072402677679628220760033965052153887432056615523290227278803201825323211841167136661805492403872151612898995238531331688078134646193120886617370542773891849896504132284966464116408765545717116968258037561451088382813131916355702748165938407573515774166444275493359030459237351241588221156889622130383480739512540701301060216377
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cert134784932338452228060652096815456266285262590704243473597920115299227719172757516063066776791565547480669078130166175501617790520821570461212706558282392476382862264959941613718349871937411131192308903950553398718898246394873871304196462455879733630070237156887183585500781370746608220141072114026957834826003227392514430730604815804220115859950910382251806951174223955971120184837069132692510777247085844134590997899758173513431206720768737 : Nat.Prime 134784932338452228060652096815456266285262590704243473597920115299227719172757516063066776791565547480669078130166175501617790520821570461212706558282392476382862264959941613718349871937411131192308903950553398718898246394873871304196462455879733630070237156887183585500781370746608220141072114026957834826003227392514430730604815804220115859950910382251806951174223955971120184837069132692510777247085844134590997899758173513431206720768737 :=
  JacECPP.jsound _ 37245387876354967046285822834250147663730761676507093881067514259153642793247575121401546748681098677874392110074629643853740664689960153669226387837683326094739292073613728864378795891230210972826724768717696138937907516144861180987062290013590226787723172621869882705044498121849854027024114215953609981861537183825289853425572292827727782015572192148579893953686689255762293522421277483607850044315413600393794854035047001017164901876250 129484000196981819694758315468877567279850812854124956496451838630687971557472932686193723576454063819338165870210052323413409186681824753428415569180810679633658313640763816088146746678823974333399891341370825981336392624489924218004979693803361456150725217639818262043091665572883164492251083717833911055688806142385632662686810439435791472594621347001119594699006465573343674385756379690584264760023137557733982931082458008196218121282364 93493840878274795061059972728323988810230259207086823600467679931832609528882620594353060833670951904104043888238594910462435018557999102391258226743893819445057909547541654276692059875761266821551123357558208906839550465068663093053853350425036557075258651727740875879923537484079569531815760536537947707002053112992053934493249871994526939926459112700865823321744528785999844477491507263309632482042069759842197260544057775212358344794829 _ cert3327000440419009684644386259143270391492081414192582822887427471655815989514075181610027041356907079045657229357410727231733577808518765916409360359620639966828523049506700106553666466598392948071390402045154089895980771556349366412497150905737040584679693835158339335030322991811618714976393787944833283609515794893793672309921216545034301053877147241808373775453978282620641590691147169418368457694798028275436913717251397996528157
    (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quotient_eq_37 : (Nat.fib 37 ^ 37 + Nat.fib (37 + 1) ^ 37) / (Nat.fib 37 + Nat.fib (37 + 1)) = 1272460036949691202037966300581557055249319788071200384705064490699473341349410896519435519829203207479011454533497772864059853229411738072448957593440668862086240544463709494021023921643256867116702474992204890796481569114401966312477139781612954030268798611819739433734081 := by
  decide +kernel

theorem witness_37 : ∃ n : ℕ, 1 < n ∧
    ((Nat.fib n ^ 37 + Nat.fib (n + 1) ^ 37) / (Nat.fib n + Nat.fib (n + 1))).Prime :=
  ⟨37, by norm_num, by rw [quotient_eq_37]; exact cert1272460036949691202037966300581557055249319788071200384705064490699473341349410896519435519829203207479011454533497772864059853229411738072448957593440668862086240544463709494021023921643256867116702474992204890796481569114401966312477139781612954030268798611819739433734081⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quotient_eq_59 : (Nat.fib 37 ^ 59 + Nat.fib (37 + 1) ^ 59) / (Nat.fib 37 + Nat.fib (37 + 1)) = 134784932338452228060652096815456266285262590704243473597920115299227719172757516063066776791565547480669078130166175501617790520821570461212706558282392476382862264959941613718349871937411131192308903950553398718898246394873871304196462455879733630070237156887183585500781370746608220141072114026957834826003227392514430730604815804220115859950910382251806951174223955971120184837069132692510777247085844134590997899758173513431206720768737 := by
  decide +kernel

theorem witness_59 : ∃ n : ℕ, 1 < n ∧
    ((Nat.fib n ^ 59 + Nat.fib (n + 1) ^ 59) / (Nat.fib n + Nat.fib (n + 1))).Prime :=
  ⟨37, by norm_num, by rw [quotient_eq_59]; exact cert134784932338452228060652096815456266285262590704243473597920115299227719172757516063066776791565547480669078130166175501617790520821570461212706558282392476382862264959941613718349871937411131192308903950553398718898246394873871304196462455879733630070237156887183585500781370746608220141072114026957834826003227392514430730604815804220115859950910382251806951174223955971120184837069132692510777247085844134590997899758173513431206720768737⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quotient_eq_97 : (Nat.fib 14 ^ 97 + Nat.fib (14 + 1) ^ 97) / (Nat.fib 14 + Nat.fib (14 + 1)) = 1522919134619241590895846896532949759196786728640354219911094188821708037259072167130247197439661500445320444925780636033311594736639374985712260892629815529461844747466832473440507815703398100045311087635607288234377787957444870745151029903943178334307804623078307131 := by
  decide +kernel

theorem witness_97 : ∃ n : ℕ, 1 < n ∧
    ((Nat.fib n ^ 97 + Nat.fib (n + 1) ^ 97) / (Nat.fib n + Nat.fib (n + 1))).Prime :=
  ⟨14, by norm_num, by rw [quotient_eq_97]; exact cert1522919134619241590895846896532949759196786728640354219911094188821708037259072167130247197439661500445320444925780636033311594736639374985712260892629815529461844747466832473440507815703398100045311087635607288234377787957444870745151029903943178334307804623078307131⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quotient_eq_103 : (Nat.fib 15 ^ 103 + Nat.fib (15 + 1) ^ 103) / (Nat.fib 15 + Nat.fib (15 + 1)) = 162690355757323917383400711871452111048797131004615992274239234328585307300348339764292828252075648765954340981461676112715415330094751383059357397843595606299844186781406668656676896384836222215728425357846385798993678440325842143548364016930617897167591583087766029236762461348013196084272706175236377199 := by
  decide +kernel

theorem witness_103 : ∃ n : ℕ, 1 < n ∧
    ((Nat.fib n ^ 103 + Nat.fib (n + 1) ^ 103) / (Nat.fib n + Nat.fib (n + 1))).Prime :=
  ⟨15, by norm_num, by rw [quotient_eq_103]; exact cert162690355757323917383400711871452111048797131004615992274239234328585307300348339764292828252075648765954340981461676112715415330094751383059357397843595606299844186781406668656676896384836222215728425357846385798993678440325842143548364016930617897167591583087766029236762461348013196084272706175236377199⟩

end OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_4756846_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2.witness_37
  · exact OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2.witness_59
  · exact OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2.witness_97
  · exact OMA.P_mse_4756846_R1_H2_R1_H2_R1_H2_R1_H2.witness_103
