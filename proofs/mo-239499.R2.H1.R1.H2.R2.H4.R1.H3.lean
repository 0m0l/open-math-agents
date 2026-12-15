import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1

/-! For `1118 < d ≤ 1202` with `d % 4 = 2`, the congruence `n² ≡ -3 (mod 2d)`
leaves exactly six possible exponents. The complete factorizations of `2^d+1`
for these exponents are recorded by FactorDB. We verify every prime factor,
every product, and every remaining pair's square obstruction in the kernel.
The factor-list argument follows the earlier interval in
`proofs/mo-239499.R2.H1.R1.H2.R2.H3.lean`. -/


/-!
The projective elliptic-curve checker is adapted from the accepted proof of
oeis-a113890.R1.H1.R1.H4.R1.H3. Its point-count lemmas derive from HexECPP
and HexECPPTheory (Copyright (c) 2026 Lean FRO, LLC, Apache 2.0).
The numerical witnesses below are new PARI/GP certificates for the six
factorizations. The Pratt checker for their terminal primes follows
the 119-position result in the OeisA245211 reduction tree.
-/
namespace SixFactorPrimes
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

open WeierstrassCurve SixFactorPrimes.ECPP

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
  ⟨5, 2, [2, 2]⟩,
  ⟨3, 2, [2]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨193, 5, [2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨773, 2, [2, 2, 193]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨577, 5, [2, 2, 2, 2, 2, 2, 3, 3]⟩,
  ⟨2309, 2, [2, 2, 577]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨2357, 2, [2, 2, 19, 31]⟩,
  ⟨2389, 2, [2, 2, 3, 199]⟩,
  ⟨3089, 3, [2, 2, 2, 2, 193]⟩,
  ⟨5581, 6, [2, 2, 3, 3, 5, 31]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨7213, 5, [2, 2, 3, 601]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨8681, 15, [2, 2, 2, 5, 7, 31]⟩,
  ⟨11941, 10, [2, 2, 3, 5, 199]⟩,
  ⟨49477, 11, [2, 2, 3, 7, 19, 31]⟩,
  ⟨79333, 5, [2, 2, 3, 11, 601]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨121789, 6, [2, 2, 3, 3, 17, 199]⟩,
  ⟨148997, 3, [2, 2, 193, 193]⟩,
  ⟨222337, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 193]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨349717, 6, [2, 2, 3, 151, 193]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨384773, 3, [2, 2, 29, 31, 107]⟩,
  ⟨525313, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]⟩,
  ⟨685141, 6, [2, 2, 3, 5, 19, 601]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨1162957, 7, [2, 2, 3, 199, 487]⟩,
  ⟨2008309, 6, [2, 2, 3, 29, 29, 199]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨2384497, 5, [2, 2, 2, 2, 3, 3, 29, 571]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨227, 2, [2, 113]⟩,
  ⟨4813309, 6, [2, 2, 3, 3, 19, 31, 227]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨5536417, 5, [2, 2, 2, 2, 2, 3, 101, 571]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨2953, 13, [2, 2, 2, 3, 3, 41]⟩,
  ⟨35437, 6, [2, 2, 3, 2953]⟩,
  ⟨83489573, 3, [2, 2, 19, 31, 35437]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨92936237, 3, [2, 2, 67, 577, 601]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨94600997, 3, [2, 2, 7, 61, 97, 571]⟩,
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨120424453, 5, [2, 2, 3, 199, 211, 239]⟩,
  ⟨337, 10, [2, 2, 2, 2, 3, 7]⟩,
  ⟨21569, 3, [2, 2, 2, 2, 2, 2, 337]⟩,
  ⟨17473219453, 5, [2, 2, 3, 3, 3, 13, 577, 21569]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨541237, 5, [2, 2, 3, 23, 37, 53]⟩,
  ⟨70360811, 6, [2, 5, 13, 541237]⟩,
  ⟨54881432581, 2, [2, 2, 3, 5, 13, 70360811]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨1979, 2, [2, 23, 43]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨8609, 3, [2, 2, 2, 2, 2, 269]⟩,
  ⟨244109159209, 17, [2, 2, 2, 3, 3, 199, 1979, 8609]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨11519, 7, [2, 13, 443]⟩,
  ⟨23039, 7, [2, 11519]⟩,
  ⟨367032005101, 7, [2, 2, 3, 3, 5, 5, 31, 571, 23039]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨1181, 7, [2, 2, 5, 59]⟩,
  ⟨71, 7, [2, 5, 7]⟩,
  ⟨23857, 5, [2, 2, 2, 2, 3, 7, 71]⟩,
  ⟨386111803369, 7, [2, 2, 2, 3, 571, 1181, 23857]⟩,
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨9377, 3, [2, 2, 2, 2, 2, 293]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨2203, 5, [2, 3, 367]⟩,
  ⟨154211, 2, [2, 5, 7, 2203]⟩,
  ⟨308423, 5, [2, 154211]⟩,
  ⟨3701077, 6, [2, 2, 3, 308423]⟩,
  ⟨2082299941741, 7, [2, 2, 3, 5, 9377, 3701077]⟩,
  ⟨5381, 3, [2, 2, 5, 269]⟩,
  ⟨631, 3, [2, 3, 3, 5, 7]⟩,
  ⟨439, 15, [2, 3, 73]⟩,
  ⟨267791, 23, [2, 5, 61, 439]⟩,
  ⟨337952243, 2, [2, 631, 267791]⟩,
  ⟨21822252234997, 2, [2, 2, 3, 5381, 337952243]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨3739, 7, [2, 3, 7, 89]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨18301, 6, [2, 2, 3, 5, 5, 61]⟩,
  ⟨109807, 5, [2, 3, 18301]⟩,
  ⟨1179766409, 3, [2, 2, 2, 17, 79, 109807]⟩,
  ⟨26466879619507, 2, [2, 3, 3739, 1179766409]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩,
  ⟨3881, 13, [2, 2, 2, 5, 97]⟩,
  ⟨17743933, 2, [2, 2, 3, 3, 127, 3881]⟩,
  ⟨425854393, 7, [2, 2, 2, 3, 17743933]⟩,
  ⟨30633409906063, 6, [2, 3, 19, 631, 425854393]⟩,
  ⟨21313, 5, [2, 2, 2, 2, 2, 2, 3, 3, 37]⟩,
  ⟨8567827, 2, [2, 3, 67, 21313]⟩,
  ⟨38131114063501, 6, [2, 2, 3, 3, 5, 5, 5, 23, 43, 8567827]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨534301, 2, [2, 2, 3, 5, 5, 13, 137]⟩,
  ⟨53430101, 2, [2, 2, 5, 5, 534301]⟩,
  ⟨1068602021, 2, [2, 2, 5, 53430101]⟩,
  ⟨76554648784441, 23, [2, 2, 2, 3, 3, 5, 199, 1068602021]⟩,
  ⟨43517, 2, [2, 2, 11, 23, 43]⟩,
  ⟨13177, 5, [2, 2, 2, 3, 3, 3, 61]⟩,
  ⟨35103529, 7, [2, 2, 2, 3, 3, 37, 13177]⟩,
  ⟨91656016289581, 6, [2, 2, 3, 5, 43517, 35103529]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨347, 2, [2, 173]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨359, 7, [2, 179]⟩,
  ⟨19387, 2, [2, 3, 3, 3, 359]⟩,
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨3700751, 19, [2, 5, 5, 5, 113, 131]⟩,
  ⟨99584085976157, 2, [2, 2, 347, 19387, 3700751]⟩,
  ⟨599, 7, [2, 13, 23]⟩,
  ⟨4057, 5, [2, 2, 2, 3, 13, 13]⟩,
  ⟨121711, 3, [2, 3, 5, 4057]⟩,
  ⟨12171101, 2, [2, 2, 5, 5, 121711]⟩,
  ⟨72904894991, 11, [2, 5, 599, 12171101]⟩,
  ⟨17497174797841, 22, [2, 2, 2, 2, 3, 5, 72904894991]⟩,
  ⟨104983048787047, 3, [2, 3, 17497174797841]⟩,
  ⟨9631, 3, [2, 3, 3, 5, 107]⟩,
  ⟨258173, 3, [2, 2, 19, 43, 79]⟩,
  ⟨257756820993233, 3, [2, 2, 2, 2, 11, 19, 31, 9631, 258173]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨419, 2, [2, 11, 19]⟩,
  ⟨839, 11, [2, 419]⟩,
  ⟨23424881, 3, [2, 2, 2, 2, 5, 349, 839]⟩,
  ⟨307465524354077, 3, [2, 2, 11, 11, 47, 577, 23424881]⟩,
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨219983, 10, [2, 7, 19, 827]⟩,
  ⟨4111, 12, [2, 3, 5, 137]⟩,
  ⟨3050363, 5, [2, 7, 53, 4111]⟩,
  ⟨40261680229741, 2, [2, 2, 3, 5, 219983, 3050363]⟩,
  ⟨483140162756893, 2, [2, 2, 3, 40261680229741]⟩,
  ⟨242009, 3, [2, 2, 2, 13, 13, 179]⟩,
  ⟨769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]⟩,
  ⟨109199, 19, [2, 71, 769]⟩,
  ⟨29702129, 3, [2, 2, 2, 2, 17, 109199]⟩,
  ⟨1337001951911947, 2, [2, 3, 31, 242009, 29702129]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨138763, 2, [2, 3, 3, 13, 593]⟩,
  ⟨1033, 5, [2, 2, 2, 3, 43]⟩,
  ⟨6199, 3, [2, 3, 1033]⟩,
  ⟨483523, 21, [2, 3, 13, 6199]⟩,
  ⟨2792828849, 3, [2, 2, 2, 2, 19, 19, 483523]⟩,
  ⟨2325247857442723, 2, [2, 3, 138763, 2792828849]⟩,
  ⟨139, 2, [2, 3, 23]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩,
  ⟨193793, 3, [2, 2, 2, 2, 2, 2, 2, 2, 757]⟩,
  ⟨387587, 2, [2, 193793]⟩,
  ⟨3100697, 3, [2, 2, 2, 387587]⟩,
  ⟨111625093, 2, [2, 2, 3, 3, 3100697]⟩,
  ⟨2970951188486107, 3, [2, 3, 7, 47, 97, 139, 111625093]⟩,
  ⟨841283, 2, [2, 13, 13, 19, 131]⟩,
  ⟨1206399823, 6, [2, 3, 239, 841283]⟩,
  ⟨352268748317, 2, [2, 2, 73, 1206399823]⟩,
  ⟨9587346254195473, 5, [2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 352268748317]⟩,
  ⟨191, 19, [2, 5, 19]⟩,
  ⟨35153, 3, [2, 2, 2, 2, 13, 13, 13]⟩,
  ⟨2663, 5, [2, 11, 11, 11]⟩,
  ⟨69239, 7, [2, 13, 2663]⟩,
  ⟨3323473, 5, [2, 2, 2, 2, 3, 69239]⟩,
  ⟨12139109137924577, 3, [2, 2, 2, 2, 2, 17, 191, 35153, 3323473]⟩,
  ⟨4129, 13, [2, 2, 2, 2, 2, 3, 43]⟩,
  ⟨19937, 3, [2, 2, 2, 2, 2, 7, 89]⟩,
  ⟨61904544497, 3, [2, 2, 2, 2, 47, 4129, 19937]⟩,
  ⟨13287439049014069, 6, [2, 2, 3, 31, 577, 61904544497]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨1451, 2, [2, 5, 5, 29]⟩,
  ⟨18831079, 3, [2, 3, 3, 7, 103, 1451]⟩,
  ⟨75324317, 2, [2, 2, 18831079]⟩,
  ⟨616906156231, 6, [2, 3, 3, 5, 7, 13, 75324317]⟩,
  ⟨15268427366717251, 3, [2, 3, 3, 5, 5, 5, 11, 616906156231]⟩,
  ⟨509, 2, [2, 2, 127]⟩,
  ⟨21379, 2, [2, 3, 7, 509]⟩,
  ⟨787, 2, [2, 3, 131]⟩,
  ⟨42499, 2, [2, 3, 3, 3, 787]⟩,
  ⟨509989, 2, [2, 2, 3, 42499]⟩,
  ⟨2039957, 2, [2, 2, 509989]⟩,
  ⟨70841543185918051, 3, [2, 3, 5, 5, 7, 7, 13, 17, 21379, 2039957]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨2383, 5, [2, 3, 397]⟩,
  ⟨1063, 3, [2, 3, 3, 59]⟩,
  ⟨10631, 11, [2, 5, 1063]⟩,
  ⟨18013, 2, [2, 2, 3, 19, 79]⟩,
  ⟨216157, 2, [2, 2, 3, 18013]⟩,
  ⟨206816856031, 7, [2, 3, 3, 5, 10631, 216157]⟩,
  ⟨331191549643498657, 15, [2, 2, 2, 2, 2, 3, 7, 2383, 206816856031]⟩,
  ⟨521, 3, [2, 2, 2, 5, 13]⟩,
  ⟨332399, 7, [2, 11, 29, 521]⟩,
  ⟨664799, 7, [2, 332399]⟩,
  ⟨1329599, 13, [2, 664799]⟩,
  ⟨281, 3, [2, 2, 2, 5, 7]⟩,
  ⟨563, 2, [2, 281]⟩,
  ⟨20269, 2, [2, 2, 3, 3, 563]⟩,
  ⟨81077, 2, [2, 2, 20269]⟩,
  ⟨4053851, 2, [2, 5, 5, 81077]⟩,
  ⟨640508459, 2, [2, 79, 4053851]⟩,
  ⟨393448165839008743, 5, [2, 3, 7, 11, 1329599, 640508459]⟩,
  ⟨4751, 19, [2, 5, 5, 5, 19]⟩,
  ⟨2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]⟩,
  ⟨25931, 2, [2, 5, 2593]⟩,
  ⟨27434999, 7, [2, 23, 23, 25931]⟩,
  ⟨59176030833047, 5, [2, 227, 4751, 27434999]⟩,
  ⟨683838212306691133, 7, [2, 2, 3, 3, 3, 107, 59176030833047]⟩,
  ⟨37369, 7, [2, 2, 2, 3, 3, 3, 173]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨863, 5, [2, 431]⟩,
  ⟨31069, 2, [2, 2, 3, 3, 863]⟩,
  ⟨2920487, 5, [2, 47, 31069]⟩,
  ⟨218271357407, 5, [2, 37369, 2920487]⟩,
  ⟨1309628144443, 2, [2, 3, 218271357407]⟩,
  ⟨7857768866659, 2, [2, 3, 1309628144443]⟩,
  ⟨39681732776627951, 7, [2, 5, 5, 101, 7857768866659]⟩,
  ⟨793634655532559021, 2, [2, 2, 5, 39681732776627951]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨499, 7, [2, 3, 83]⟩,
  ⟨1583, 5, [2, 7, 113]⟩,
  ⟨2507473, 5, [2, 2, 2, 2, 3, 3, 11, 1583]⟩,
  ⟨8707, 5, [2, 3, 1451]⟩,
  ⟨87071, 17, [2, 5, 8707]⟩,
  ⟨174143, 5, [2, 87071]⟩,
  ⟨108291399918473, 3, [2, 2, 2, 31, 174143, 2507473]⟩,
  ⟨1621122256779540811, 3, [2, 3, 5, 499, 108291399918473]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨5081, 3, [2, 2, 2, 5, 127]⟩,
  ⟨162593, 3, [2, 2, 2, 2, 2, 5081]⟩,
  ⟨325187, 2, [2, 162593]⟩,
  ⟨1097, 3, [2, 2, 2, 137]⟩,
  ⟨1684993, 10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 1097]⟩,
  ⟨141539413, 2, [2, 2, 3, 7, 1684993]⟩,
  ⟨2401493121720772657, 5, [2, 2, 2, 2, 3, 1087, 325187, 141539413]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨13537, 7, [2, 2, 2, 2, 2, 3, 3, 47]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨467, 2, [2, 233]⟩,
  ⟨66909893, 2, [2, 2, 7, 7, 17, 43, 467]⟩,
  ⟨2624727187365940621, 6, [2, 2, 3, 3, 5, 17, 947, 13537, 66909893]⟩,
  ⟨16073, 3, [2, 2, 2, 7, 7, 41]⟩,
  ⟨811, 3, [2, 3, 3, 3, 3, 5]⟩,
  ⟨8111, 11, [2, 5, 811]⟩,
  ⟨1038209, 3, [2, 2, 2, 2, 2, 2, 2, 8111]⟩,
  ⟨4481, 3, [2, 2, 2, 2, 2, 2, 2, 5, 7]⟩,
  ⟨38393209, 22, [2, 2, 2, 3, 3, 7, 17, 4481]⟩,
  ⟨3844035568481110279, 6, [2, 3, 16073, 1038209, 38393209]⟩,
  ⟨3637, 2, [2, 2, 3, 3, 101]⟩,
  ⟨588977, 3, [2, 2, 2, 2, 131, 281]⟩,
  ⟨535287421002913, 7, [2, 2, 2, 2, 2, 3, 19, 137, 3637, 588977]⟩,
  ⟨48175867890262171, 2, [2, 3, 3, 5, 535287421002913]⟩,
  ⟨4335828110123595391, 3, [2, 3, 3, 5, 48175867890262171]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨28621, 13, [2, 2, 3, 3, 3, 5, 53]⟩,
  ⟨10177, 7, [2, 2, 2, 2, 2, 2, 3, 53]⟩,
  ⟨4680529991090603777, 3, [2, 2, 2, 2, 2, 2, 2, 2, 7, 17, 173, 3049, 10177, 28621]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨2549, 2, [2, 2, 7, 7, 13]⟩,
  ⟨28773113, 3, [2, 2, 2, 17, 83, 2549]⟩,
  ⟨32823273932107, 2, [2, 3, 7, 157, 173, 28773113]⟩,
  ⟨6776299256735625937, 5, [2, 2, 2, 2, 3, 11, 17, 23, 32823273932107]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨4987, 2, [2, 3, 3, 277]⟩,
  ⟨3007481, 3, [2, 2, 2, 5, 7, 23, 467]⟩,
  ⟨14402030644704405877, 6, [2, 2, 3, 17, 29, 29, 29, 193, 4987, 3007481]⟩,
  ⟨1039, 3, [2, 3, 173]⟩,
  ⟨829123, 5, [2, 3, 7, 19, 1039]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨1471, 6, [2, 3, 5, 7, 7]⟩,
  ⟨68675107, 2, [2, 3, 31, 251, 1471]⟩,
  ⟨81283, 2, [2, 3, 19, 23, 31]⟩,
  ⟨325133, 2, [2, 2, 81283]⟩,
  ⟨111078654153635396479, 3, [2, 3, 325133, 829123, 68675107]⟩]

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

/-! The ECPP links appear in increasing order of the certified prime. -/
private theorem cert5 : Nat.Prime 5 :=
  Terminal.certified (factors := [5]) (by decide +kernel) _ (by simp)

private theorem cert13 : Nat.Prime 13 :=
  Terminal.certified (factors := [13]) (by decide +kernel) _ (by simp)

private theorem cert229 : Nat.Prime 229 :=
  Terminal.certified (factors := [229]) (by decide +kernel) _ (by simp)

private theorem cert457 : Nat.Prime 457 :=
  Terminal.certified (factors := [457]) (by decide +kernel) _ (by simp)

private theorem cert773 : Nat.Prime 773 :=
  Terminal.certified (factors := [773]) (by decide +kernel) _ (by simp)

private theorem cert797 : Nat.Prime 797 :=
  Terminal.certified (factors := [797]) (by decide +kernel) _ (by simp)

private theorem cert2309 : Nat.Prime 2309 :=
  Terminal.certified (factors := [2309]) (by decide +kernel) _ (by simp)

private theorem cert2357 : Nat.Prime 2357 :=
  Terminal.certified (factors := [2357]) (by decide +kernel) _ (by simp)

private theorem cert2389 : Nat.Prime 2389 :=
  Terminal.certified (factors := [2389]) (by decide +kernel) _ (by simp)

private theorem cert3089 : Nat.Prime 3089 :=
  Terminal.certified (factors := [3089]) (by decide +kernel) _ (by simp)

private theorem cert5581 : Nat.Prime 5581 :=
  Terminal.certified (factors := [5581]) (by decide +kernel) _ (by simp)

private theorem cert7213 : Nat.Prime 7213 :=
  Terminal.certified (factors := [7213]) (by decide +kernel) _ (by simp)

private theorem cert8681 : Nat.Prime 8681 :=
  Terminal.certified (factors := [8681]) (by decide +kernel) _ (by simp)

private theorem cert11941 : Nat.Prime 11941 :=
  Terminal.certified (factors := [11941]) (by decide +kernel) _ (by simp)

private theorem cert49477 : Nat.Prime 49477 :=
  Terminal.certified (factors := [49477]) (by decide +kernel) _ (by simp)

private theorem cert79333 : Nat.Prime 79333 :=
  Terminal.certified (factors := [79333]) (by decide +kernel) _ (by simp)

private theorem cert121789 : Nat.Prime 121789 :=
  Terminal.certified (factors := [121789]) (by decide +kernel) _ (by simp)

private theorem cert148997 : Nat.Prime 148997 :=
  Terminal.certified (factors := [148997]) (by decide +kernel) _ (by simp)

private theorem cert222337 : Nat.Prime 222337 :=
  Terminal.certified (factors := [222337]) (by decide +kernel) _ (by simp)

private theorem cert349717 : Nat.Prime 349717 :=
  Terminal.certified (factors := [349717]) (by decide +kernel) _ (by simp)

private theorem cert384773 : Nat.Prime 384773 :=
  Terminal.certified (factors := [384773]) (by decide +kernel) _ (by simp)

private theorem cert525313 : Nat.Prime 525313 :=
  Terminal.certified (factors := [525313]) (by decide +kernel) _ (by simp)

private theorem cert685141 : Nat.Prime 685141 :=
  Terminal.certified (factors := [685141]) (by decide +kernel) _ (by simp)

private theorem cert1162957 : Nat.Prime 1162957 :=
  Terminal.certified (factors := [1162957]) (by decide +kernel) _ (by simp)

private theorem cert2008309 : Nat.Prime 2008309 :=
  Terminal.certified (factors := [2008309]) (by decide +kernel) _ (by simp)

private theorem cert2384497 : Nat.Prime 2384497 :=
  Terminal.certified (factors := [2384497]) (by decide +kernel) _ (by simp)

private theorem cert4813309 : Nat.Prime 4813309 :=
  Terminal.certified (factors := [4813309]) (by decide +kernel) _ (by simp)

private theorem cert5536417 : Nat.Prime 5536417 :=
  Terminal.certified (factors := [5536417]) (by decide +kernel) _ (by simp)

private theorem cert83489573 : Nat.Prime 83489573 :=
  Terminal.certified (factors := [83489573]) (by decide +kernel) _ (by simp)

private theorem cert92936237 : Nat.Prime 92936237 :=
  Terminal.certified (factors := [92936237]) (by decide +kernel) _ (by simp)

private theorem cert94600997 : Nat.Prime 94600997 :=
  Terminal.certified (factors := [94600997]) (by decide +kernel) _ (by simp)

private theorem cert120424453 : Nat.Prime 120424453 :=
  Terminal.certified (factors := [120424453]) (by decide +kernel) _ (by simp)

private theorem cert17473219453 : Nat.Prime 17473219453 :=
  Terminal.certified (factors := [17473219453]) (by decide +kernel) _ (by simp)

private theorem cert54881432581 : Nat.Prime 54881432581 :=
  Terminal.certified (factors := [54881432581]) (by decide +kernel) _ (by simp)

private theorem cert244109159209 : Nat.Prime 244109159209 :=
  Terminal.certified (factors := [244109159209]) (by decide +kernel) _ (by simp)

private theorem cert367032005101 : Nat.Prime 367032005101 :=
  Terminal.certified (factors := [367032005101]) (by decide +kernel) _ (by simp)

private theorem cert386111803369 : Nat.Prime 386111803369 :=
  Terminal.certified (factors := [386111803369]) (by decide +kernel) _ (by simp)

private theorem cert2082299941741 : Nat.Prime 2082299941741 :=
  Terminal.certified (factors := [2082299941741]) (by decide +kernel) _ (by simp)

private theorem cert21822252234997 : Nat.Prime 21822252234997 :=
  Terminal.certified (factors := [21822252234997]) (by decide +kernel) _ (by simp)

private theorem cert26466879619507 : Nat.Prime 26466879619507 :=
  Terminal.certified (factors := [26466879619507]) (by decide +kernel) _ (by simp)

private theorem cert30633409906063 : Nat.Prime 30633409906063 :=
  Terminal.certified (factors := [30633409906063]) (by decide +kernel) _ (by simp)

private theorem cert38131114063501 : Nat.Prime 38131114063501 :=
  Terminal.certified (factors := [38131114063501]) (by decide +kernel) _ (by simp)

private theorem cert76554648784441 : Nat.Prime 76554648784441 :=
  Terminal.certified (factors := [76554648784441]) (by decide +kernel) _ (by simp)

private theorem cert91656016289581 : Nat.Prime 91656016289581 :=
  Terminal.certified (factors := [91656016289581]) (by decide +kernel) _ (by simp)

private theorem cert99584085976157 : Nat.Prime 99584085976157 :=
  Terminal.certified (factors := [99584085976157]) (by decide +kernel) _ (by simp)

private theorem cert104983048787047 : Nat.Prime 104983048787047 :=
  Terminal.certified (factors := [104983048787047]) (by decide +kernel) _ (by simp)

private theorem cert257756820993233 : Nat.Prime 257756820993233 :=
  Terminal.certified (factors := [257756820993233]) (by decide +kernel) _ (by simp)

private theorem cert307465524354077 : Nat.Prime 307465524354077 :=
  Terminal.certified (factors := [307465524354077]) (by decide +kernel) _ (by simp)

private theorem cert483140162756893 : Nat.Prime 483140162756893 :=
  Terminal.certified (factors := [483140162756893]) (by decide +kernel) _ (by simp)

private theorem cert1337001951911947 : Nat.Prime 1337001951911947 :=
  Terminal.certified (factors := [1337001951911947]) (by decide +kernel) _ (by simp)

private theorem cert2325247857442723 : Nat.Prime 2325247857442723 :=
  Terminal.certified (factors := [2325247857442723]) (by decide +kernel) _ (by simp)

private theorem cert2970951188486107 : Nat.Prime 2970951188486107 :=
  Terminal.certified (factors := [2970951188486107]) (by decide +kernel) _ (by simp)

private theorem cert9587346254195473 : Nat.Prime 9587346254195473 :=
  Terminal.certified (factors := [9587346254195473]) (by decide +kernel) _ (by simp)

private theorem cert12139109137924577 : Nat.Prime 12139109137924577 :=
  Terminal.certified (factors := [12139109137924577]) (by decide +kernel) _ (by simp)

private theorem cert13287439049014069 : Nat.Prime 13287439049014069 :=
  Terminal.certified (factors := [13287439049014069]) (by decide +kernel) _ (by simp)

private theorem cert15268427366717251 : Nat.Prime 15268427366717251 :=
  Terminal.certified (factors := [15268427366717251]) (by decide +kernel) _ (by simp)

private theorem cert70841543185918051 : Nat.Prime 70841543185918051 :=
  Terminal.certified (factors := [70841543185918051]) (by decide +kernel) _ (by simp)

private theorem cert331191549643498657 : Nat.Prime 331191549643498657 :=
  Terminal.certified (factors := [331191549643498657]) (by decide +kernel) _ (by simp)

private theorem cert393448165839008743 : Nat.Prime 393448165839008743 :=
  Terminal.certified (factors := [393448165839008743]) (by decide +kernel) _ (by simp)

private theorem cert683838212306691133 : Nat.Prime 683838212306691133 :=
  Terminal.certified (factors := [683838212306691133]) (by decide +kernel) _ (by simp)

private theorem cert793634655532559021 : Nat.Prime 793634655532559021 :=
  Terminal.certified (factors := [793634655532559021]) (by decide +kernel) _ (by simp)

private theorem cert1621122256779540811 : Nat.Prime 1621122256779540811 :=
  Terminal.certified (factors := [1621122256779540811]) (by decide +kernel) _ (by simp)

private theorem cert2401493121720772657 : Nat.Prime 2401493121720772657 :=
  Terminal.certified (factors := [2401493121720772657]) (by decide +kernel) _ (by simp)

private theorem cert2624727187365940621 : Nat.Prime 2624727187365940621 :=
  Terminal.certified (factors := [2624727187365940621]) (by decide +kernel) _ (by simp)

private theorem cert3844035568481110279 : Nat.Prime 3844035568481110279 :=
  Terminal.certified (factors := [3844035568481110279]) (by decide +kernel) _ (by simp)

private theorem cert4335828110123595391 : Nat.Prime 4335828110123595391 :=
  Terminal.certified (factors := [4335828110123595391]) (by decide +kernel) _ (by simp)

private theorem cert4680529991090603777 : Nat.Prime 4680529991090603777 :=
  Terminal.certified (factors := [4680529991090603777]) (by decide +kernel) _ (by simp)

private theorem cert6776299256735625937 : Nat.Prime 6776299256735625937 :=
  Terminal.certified (factors := [6776299256735625937]) (by decide +kernel) _ (by simp)

private theorem cert14402030644704405877 : Nat.Prime 14402030644704405877 :=
  Terminal.certified (factors := [14402030644704405877]) (by decide +kernel) _ (by simp)

private theorem cert111078654153635396479 : Nat.Prime 111078654153635396479 :=
  Terminal.certified (factors := [111078654153635396479]) (by decide +kernel) _ (by simp)

set_option maxRecDepth 8192 in
private theorem cert39129882345334483909 : Nat.Prime 39129882345334483909 :=
  JacECPP.jsound _ 0 11094817045093869563 35019736815752447918 _ cert38131114063501
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert61728863547088587757 : Nat.Prime 61728863547088587757 :=
  JacECPP.jsound _ 0 489960450690187039 15451753242369624322 _ cert30633409906063
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert154662565511919776089 : Nat.Prime 154662565511919776089 :=
  JacECPP.jsound _ 0 36883947271415940957 121135884002137328822 _ cert54881432581
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert248635039947501757531 : Nat.Prime 248635039947501757531 :=
  JacECPP.jsound _ 0 63878697529708507956 14861322844276366235 _ cert483140162756893
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert422476522225569289589 : Nat.Prime 422476522225569289589 :=
  JacECPP.jsound _ 150458469903690332529 251467515923279085389 97785793428517904033 _ cert99584085976157
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert635283689603233836449 : Nat.Prime 635283689603233836449 :=
  JacECPP.jsound _ 622366374014500319870 208457098730876788606 359122739952938557951 _ cert21822252234997
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert670779111838368932809 : Nat.Prime 670779111838368932809 :=
  JacECPP.jsound _ 0 329841328056603664636 5540839479904639868 _ cert104983048787047
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2134407582960953322277 : Nat.Prime 2134407582960953322277 :=
  JacECPP.jsound _ 0 1174030177711712540311 1298308572878065923280 _ cert91656016289581
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2791383014967153693523 : Nat.Prime 2791383014967153693523 :=
  JacECPP.jsound _ 0 40242672192239461264 1459079793069864539750 _ cert2082299941741
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert30661954860871105937449 : Nat.Prime 30661954860871105937449 :=
  JacECPP.jsound _ 0 28558254187557693234064 11848409709480395205829 _ cert26466879619507
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1715830410680298713685163 : Nat.Prime 1715830410680298713685163 :=
  JacECPP.jsound _ 0 134664699352046178843489 74492498982400463003786 _ cert248635039947501757531
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert18271854353407917592767293 : Nat.Prime 18271854353407917592767293 :=
  JacECPP.jsound _ 15101137639794484083656674 4294532976096118579133665 15961799977181457115452430 _ cert331191549643498657
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert24539593450897116646525279 : Nat.Prime 24539593450897116646525279 :=
  JacECPP.jsound _ 0 3520972290348147562524882 24531038783311830444262032 _ cert393448165839008743
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert54673989182484232408782401 : Nat.Prime 54673989182484232408782401 :=
  JacECPP.jsound _ 192234591818539747006337 2194761205760003313750293 5448953538919112983268239 _ cert12139109137924577
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert60152816508538543132410929 : Nat.Prime 60152816508538543132410929 :=
  JacECPP.jsound _ 28556254523123197103984481 19929113330488842712243648 32313867222744444864808770 _ cert793634655532559021
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert122931731283429211231592321 : Nat.Prime 122931731283429211231592321 :=
  JacECPP.jsound _ 49115320688451111587099277 10785540155811823562411614 100235868846127151995084222 _ cert683838212306691133
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert126977228475728058118298989 : Nat.Prime 126977228475728058118298989 :=
  JacECPP.jsound _ 0 18797868896442101759164832 20104752068363468047565479 _ cert3844035568481110279
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert197505820870756983635259679 : Nat.Prime 197505820870756983635259679 :=
  JacECPP.jsound _ 0 159631571563498359661516154 154888922306780561291855586 _ cert15268427366717251
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert310787493666494977546069003 : Nat.Prime 310787493666494977546069003 :=
  JacECPP.jsound _ 0 76616605784856081962176574 105309923919775930670137257 _ cert2401493121720772657
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert361713784269256861884902323 : Nat.Prime 361713784269256861884902323 :=
  JacECPP.jsound _ 0 206453439232251967948984569 6684213058776450613115929 _ cert2134407582960953322277
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert414919810535224035988625323 : Nat.Prime 414919810535224035988625323 :=
  JacECPP.jsound _ 0 182298042290684852776883398 163126104402842953678819422 _ cert670779111838368932809
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert997088960470190546479366721 : Nat.Prime 997088960470190546479366721 :=
  JacECPP.jsound _ 1 761776174269666756536183452 187612683691430309224827276 _ cert4680529991090603777
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1078194849524312993921613457 : Nat.Prime 1078194849524312993921613457 :=
  JacECPP.jsound _ 0 133244268937552362289796772 999949720138271332475889635 _ cert61728863547088587757
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1822328735121906199436510701 : Nat.Prime 1822328735121906199436510701 :=
  JacECPP.jsound _ 0 997327242382716498106283829 341357280372848379069194883 _ cert2325247857442723
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2783424098364629950297622161 : Nat.Prime 2783424098364629950297622161 :=
  JacECPP.jsound _ 0 2516246933942635807652163331 1461271311253902409672368744 _ cert9587346254195473
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3985055052485926127172404221 : Nat.Prime 3985055052485926127172404221 :=
  JacECPP.jsound _ 0 2546926709781250068650580543 500315605298573378991047949 _ cert2970951188486107
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5994146517873302783552221009 : Nat.Prime 5994146517873302783552221009 :=
  JacECPP.jsound _ 0 3237693068384749462682718316 142950132302260128282528144 _ cert39129882345334483909
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert20195110419970869685126157341 : Nat.Prime 20195110419970869685126157341 :=
  JacECPP.jsound _ 0 9730820894816947946141741931 1415965584808452440618628556 _ cert1337001951911947
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert40171021574846905962813102391 : Nat.Prime 40171021574846905962813102391 :=
  JacECPP.jsound _ 0 29694550977128775413011541401 14649954942031029769537609265 _ cert1715830410680298713685163
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert215346707765940143892464882933 : Nat.Prime 215346707765940143892464882933 :=
  JacECPP.jsound _ 1 14965972769023718067042866190 101132825256002413390171398984 _ cert154662565511919776089
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 :=
  JacECPP.jsound _ 0 240176320341901664957614160376 12501465665373590448380002864 _ cert70841543185918051
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1229709024627968243622601365757 : Nat.Prime 1229709024627968243622601365757 :=
  JacECPP.jsound _ 0 599059771895186192247352941439 163353127656232938904842043392 _ cert111078654153635396479
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6138935987739125414718297397969 : Nat.Prime 6138935987739125414718297397969 :=
  JacECPP.jsound _ 0 4752357687083501295927207981556 3610011277908891507677258398237 _ cert4335828110123595391
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7574157073652391099109894699693 : Nat.Prime 7574157073652391099109894699693 :=
  JacECPP.jsound _ 0 7117887855869276105449277684071 2084796366977390841854437967737 _ cert1621122256779540811
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert31737398552447019976494669130549 : Nat.Prime 31737398552447019976494669130549 :=
  JacECPP.jsound _ 0 13573733556667096932428409954845 1974715172634965244633537217886 _ cert2791383014967153693523
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert51444854179496455184796787795369 : Nat.Prime 51444854179496455184796787795369 :=
  JacECPP.jsound _ 50248707551202253871673967956892 40676903531584132349085125801212 3328119650847315975904098516754 _ cert60152816508538543132410929
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert80053417704764542865180196315461 : Nat.Prime 80053417704764542865180196315461 :=
  JacECPP.jsound _ 51667875 17419999182797159935462694925672 61518948138008676826505134485530 _ cert20195110419970869685126157341
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert110091927335774548681524438383861 : Nat.Prime 110091927335774548681524438383861 :=
  JacECPP.jsound _ 2352859840512 10822913322914033765061249456276 47732133576839848976720906045487 _ cert54673989182484232408782401
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert138835332973557172613129200435519 : Nat.Prime 138835332973557172613129200435519 :=
  JacECPP.jsound _ 0 122785438998512423385297800963140 131076876305764886021079333502346 _ cert3985055052485926127172404221
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert428994568377607184003215581899761 : Nat.Prime 428994568377607184003215581899761 :=
  JacECPP.jsound _ 0 179254613299609592791361979191969 255604543025797174786054080560046 _ cert2624727187365940621
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 :=
  JacECPP.jsound _ 0 22301107197337595867644236029577769 3411963089621494394988722894448161 _ cert6776299256735625937
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert27162464013007920426654079080430513 : Nat.Prime 27162464013007920426654079080430513 :=
  JacECPP.jsound _ 0 15305965500277068266422296969719507 13603912023083834433672528295356163 _ cert1822328735121906199436510701
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert34483237736454994688555469910052333 : Nat.Prime 34483237736454994688555469910052333 :=
  JacECPP.jsound _ 34483237736454994688555469910052332 33586741499275324952859140249480982 190631583100931008016849130749716 _ cert18271854353407917592767293
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert48149724288774429182486321187061321 : Nat.Prime 48149724288774429182486321187061321 :=
  JacECPP.jsound _ 0 6153483198241355692674945875775121 41719134396018790519684104289836702 _ cert310787493666494977546069003
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert89230870222542294213582707177731081 : Nat.Prime 89230870222542294213582707177731081 :=
  JacECPP.jsound _ 0 59859884807500957857931162786223260 73016484143301591688202283054585590 _ cert428994568377607184003215581899761
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert206868277748486811477998541727283581 : Nat.Prime 206868277748486811477998541727283581 :=
  JacECPP.jsound _ 0 55801900926481484872477509270685632 43124326081835123754527740883622688 _ cert414919810535224035988625323
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert424657469941863030040618722923919013 : Nat.Prime 424657469941863030040618722923919013 :=
  JacECPP.jsound _ 0 385337862358060052044073821429686909 57981895660730836719904984580605373 _ cert40171021574846905962813102391
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert438264192173626167837426325072905937 : Nat.Prime 438264192173626167837426325072905937 :=
  JacECPP.jsound _ 0 166746131048639558599139026466788368 84570713980542226471130054507089101 _ cert197505820870756983635259679
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1412001409869011345120864717086891321 : Nat.Prime 1412001409869011345120864717086891321 :=
  JacECPP.jsound _ 0 989915044931859330131137759660467395 924563051100731638526477153090591027 _ cert24539593450897116646525279
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10901033623501432835926148323491405449 : Nat.Prime 10901033623501432835926148323491405449 :=
  JacECPP.jsound _ 2449436236569921506549394521701663476 8841234075169986696426446053067191719 85671174830062048754281217889582471 _ cert997088960470190546479366721
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13566089703953538889607584607041328953 : Nat.Prime 13566089703953538889607584607041328953 :=
  JacECPP.jsound _ 0 8584722627191637664403734992588463833 2435236479185442641168049826355618582 _ cert1229709024627968243622601365757
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert44890416271421638094051716343485832083 : Nat.Prime 44890416271421638094051716343485832083 :=
  JacECPP.jsound _ 0 9604567604975062700820523400978666096 28500316482493074676844472748016969503 _ cert206868277748486811477998541727283581
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert733682355979450871730022615216673064893 : Nat.Prime 733682355979450871730022615216673064893 :=
  JacECPP.jsound _ 733682355979450871730022615213281970109 40582073421659579889541854761737666662 726355133182253131058295423951319852171 _ cert30661954860871105937449
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2253554250150942106719566022892272305893 : Nat.Prime 2253554250150942106719566022892272305893 :=
  JacECPP.jsound _ 0 594107207977877879431150346230649343425 311457835309191418728560894951386654008 _ cert1412001409869011345120864717086891321
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3996876107092814838850298168866734387917 : Nat.Prime 3996876107092814838850298168866734387917 :=
  JacECPP.jsound _ 1 141674490280543589358957635585320088992 3614744197584046917288231225386733775023 _ cert424657469941863030040618722923919013
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert7191118778349824508254412371028945175897 : Nat.Prime 7191118778349824508254412371028945175897 :=
  JacECPP.jsound _ 0 4225715775987420325295053518767429708183 2491865580560632663349254329101405459804 _ cert51444854179496455184796787795369
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert19596543176160990992196044881399358620717 : Nat.Prime 19596543176160990992196044881399358620717 :=
  JacECPP.jsound _ 1 8509302886010506582590899678695368309979 5281058321368041618309558753474649233211 _ cert110091927335774548681524438383861
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert31379244658474765404722834591010964455301 : Nat.Prime 31379244658474765404722834591010964455301 :=
  JacECPP.jsound _ 0 18604059972602446051029800200504088759017 7886231130619403394326638297775605008788 _ cert361713784269256861884902323
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert58789629528482972976195862506127739755393 : Nat.Prime 58789629528482972976195862506127739755393 :=
  JacECPP.jsound _ 0 54371140914570239084745789804836947626076 50953451393665221929228452650791200726763 _ cert19596543176160990992196044881399358620717
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert84037051575981126024664575450886587249871 : Nat.Prime 84037051575981126024664575450886587249871 :=
  JacECPP.jsound _ 0 42786368939653594914179851866218116494330 22775858007398550560990612538692063429716 _ cert7574157073652391099109894699693
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert997848097049436553183971213757003553887081 : Nat.Prime 997848097049436553183971213757003553887081 :=
  JacECPP.jsound _ 0 297981686469723324809690218665985718427311 169868359800764433076749803796100344006109 _ cert48149724288774429182486321187061321
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1049134299209783739393125345696125438684291 : Nat.Prime 1049134299209783739393125345696125438684291 :=
  JacECPP.jsound _ 0 1038307936423802669081578121719770383245389 786692763218961145912697758948847902968397 _ cert2783424098364629950297622161
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5254853403670332966083700180773009922195583 : Nat.Prime 5254853403670332966083700180773009922195583 :=
  JacECPP.jsound _ 0 3430312815256725231177179998921194557602461 3573532729748602693180328754847711685349945 _ cert126977228475728058118298989
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert9357745393527345020614754482206595894847851 : Nat.Prime 9357745393527345020614754482206595894847851 :=
  JacECPP.jsound _ 0 2471911613390448739165081111643308819328057 2436331612959245846928533332742507899432457 _ cert27162464013007920426654079080430513
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15764560211010998898245816829199927767991717 : Nat.Prime 15764560211010998898245816829199927767991717 :=
  JacECPP.jsound _ 0 4396542720349757714949143694247404516745609 8195492856156379104083045918426724769395107 _ cert5254853403670332966083700180773009922195583
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert240211142420171167727512661803965001049162053 : Nat.Prime 240211142420171167727512661803965001049162053 :=
  JacECPP.jsound _ 0 130873221742441120622625986033704835347637250 93586576380684497299675704903398284392456802 _ cert6138935987739125414718297397969
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert364952070347566455803984242360322213344634353 : Nat.Prime 364952070347566455803984242360322213344634353 :=
  JacECPP.jsound _ 0 75221067739434148098797144051403376521995382 229383690773495953886645519288754742991713575 _ cert9357745393527345020614754482206595894847851
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert629484364693761349956774007412927491707629747 : Nat.Prime 629484364693761349956774007412927491707629747 :=
  JacECPP.jsound _ 629484364693761349956774007412927491557101747 571509171720116611600464650591066362334997427 564180976057945010289348752457018980997610995 _ cert438264192173626167837426325072905937
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 :=
  JacECPP.jsound _ 1267650600228229401496703205377 1381336830300268718793458198034498715822626414 1979446032850413056379995259446818374132838981 _ cert2253554250150942106719566022892272305893
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2482946578645904486924520421264369845498408053 : Nat.Prime 2482946578645904486924520421264369845498408053 :=
  JacECPP.jsound _ 2352859840512 152938705136685493211252864518325716688512344 277927484276880902783873530446664510499656585 _ cert10901033623501432835926148323491405449
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8140753223216867659135459608105119471007967513 : Nat.Prime 8140753223216867659135459608105119471007967513 :=
  JacECPP.jsound _ 0 7160727130054807762789650841652900848873816093 5851973670912591860963289575190117036745017239 _ cert84037051575981126024664575450886587249871
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert31262110024411166354436204246501691656746002051 : Nat.Prime 31262110024411166354436204246501691656746002051 :=
  JacECPP.jsound _ 0 18554062489867112546652944974622769333332294328 17643356056277128633867489019686096781519206420 _ cert138835332973557172613129200435519
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert84469846649112104078568465034032858721490925961 : Nat.Prime 84469846649112104078568465034032858721490925961 :=
  JacECPP.jsound _ 0 73813846225043160128153635338179497824892631396 52413188802686471108448890258923257788525626741 _ cert13566089703953538889607584607041328953
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert214795232709842761707378825460047854022075011369 : Nat.Prime 214795232709842761707378825460047854022075011369 :=
  JacECPP.jsound _ 1 103157109937436375218950835224211610031045676702 174158085818282348477223712479784624102974780862 _ cert89230870222542294213582707177731081
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert509247621930762875582326384710562259025905345117 : Nat.Prime 509247621930762875582326384710562259025905345117 :=
  JacECPP.jsound _ 509247621930762875582326384710562259025905345116 150247854201071379881331804972502298636427505020 504410298807910163933102616591095868141764086001 _ cert240211142420171167727512661803965001049162053
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert63426816261777432747224238800220784927264388997413 : Nat.Prime 63426816261777432747224238800220784927264388997413 :=
  JacECPP.jsound _ 1 29784582434310415719801433874979393111226564201527 52571405560699488757997686364570883626849042017204 _ cert15764560211010998898245816829199927767991717
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert424542904202198496973482037228766792037254377244621 : Nat.Prime 424542904202198496973482037228766792037254377244621 :=
  JacECPP.jsound _ 1 157292584795482314544272819309432769496411354850262 214324380789531376161425524221318168014303921063204 _ cert364952070347566455803984242360322213344634353
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert577604328152374586516377134797712142371222569427313 : Nat.Prime 577604328152374586516377134797712142371222569427313 :=
  JacECPP.jsound _ 0 355571453059927040688693909842610169256833919286866 57419583163902432788855699415214509551679429920110 _ cert31379244658474765404722834591010964455301
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert635462544489363009727729670349017031897024688516699 : Nat.Prime 635462544489363009727729670349017031897024688516699 :=
  JacECPP.jsound _ 0 486597626197049688974656974608876457987803053024693 596090102677776373444830165988425946579298985469337 _ cert44890416271421638094051716343485832083
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert984026490369472990831004323496163062339612668014301 : Nat.Prime 984026490369472990831004323496163062339612668014301 :=
  JacECPP.jsound _ 337980322523548182022768971012398696139034531285844 907652408142651324307935725532117373985768741615770 616777146018986303790041490953567898133777510598790 _ cert2482946578645904486924520421264369845498408053
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert25309869091166757969269626399229645582418226003804957 : Nat.Prime 25309869091166757969269626399229645582418226003804957 :=
  JacECPP.jsound _ 0 8826883724565751056995508950568049655179205965210826 11183755249102039092203975492704805394504642229935567 _ cert84469846649112104078568465034032858721490925961
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert220688964065880117877271107861759879687268017459499119 : Nat.Prime 220688964065880117877271107861759879687268017459499119 :=
  JacECPP.jsound _ 0 176891228809233768810823927461557075364623731173588124 50060504984110476880189038643994592510247544133190287 _ cert1049134299209783739393125345696125438684291
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert456588291531435467745586007360527496670478646337025681 : Nat.Prime 456588291531435467745586007360527496670478646337025681 :=
  JacECPP.jsound _ 1 127823055978707717280513571038403190882725733102487340 304732897447034135958415887537641787397672974091660414 _ cert984026490369472990831004323496163062339612668014301
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert578048575312161961837237293386505243994668822670631203 : Nat.Prime 578048575312161961837237293386505243994668822670631203 :=
  JacECPP.jsound _ 344361960541807543347405796495063685409434530623727858 215844987930393167861110106685037243886100735396471384 450137661805194410856627050560386070074476378587385398 _ cert31262110024411166354436204246501691656746002051
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert624642623812651812426405960963172563742148087736041839 : Nat.Prime 624642623812651812426405960963172563742148087736041839 :=
  JacECPP.jsound _ 624642623812651812426405960963172561393870132176617839 47248312438690685557964382960910868865583478062150897 428474812227228004451624548296777328557708304123872162 _ cert509247621930762875582326384710562259025905345117
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1309946716179913818236315000412464994029924954563815067 : Nat.Prime 1309946716179913818236315000412464994029924954563815067 :=
  JacECPP.jsound _ 0 955569168172549660797224042509115199747213333653385867 102037859258819444225558181558139233206726779299200809 _ cert7191118778349824508254412371028945175897
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1860337644185759381977897277106694038603328432189264979 : Nat.Prime 1860337644185759381977897277106694038603328432189264979 :=
  JacECPP.jsound _ 1860337644185759381977897277106694038603328432038736979 13695571328880131364135858535817693506180531706843613 1475955879848603236544425443768406930228706775894623027 _ cert214795232709842761707378825460047854022075011369
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6712443739099697311091948720798529982775443142510525023 : Nat.Prime 6712443739099697311091948720798529982775443142510525023 :=
  JacECPP.jsound _ 0 6321877070091545034197990461648865246543780846031295803 6129880146556008598311760471142731927436744698430126118 _ cert997848097049436553183971213757003553887081
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert29258208669388772212475688116793282285059051030234219821 : Nat.Prime 29258208669388772212475688116793282285059051030234219821 :=
  JacECPP.jsound _ 1 10360531129088217666625669258447033685568457059858380338 26764746535126149214075572192221077318151244625189832965 _ cert25309869091166757969269626399229645582418226003804957
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert312306391407501859937980829034905089843452250528164556813 : Nat.Prime 312306391407501859937980829034905089843452250528164556813 :=
  JacECPP.jsound _ 0 75230939210767473395892654486016386002116752442251339507 236017438342122516172479745649340303880031845978546792650 _ cert456588291531435467745586007360527496670478646337025681
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert718465738961693586785796631631504201466443547687807378613 : Nat.Prime 718465738961693586785796631631504201466443547687807378613 :=
  JacECPP.jsound _ 1 161133863829673934259327114514257914491069318179160182502 680794244085174585679438003014115097565508242390843646682 _ cert63426816261777432747224238800220784927264388997413
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 :=
  JacECPP.jsound _ 0 288762842392807854699805054015266229935891159268962153168 759872782535143380881559791205475124837900963229657111812 _ cert578048575312161961837237293386505243994668822670631203
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1088658659736986621488578375106513073243667700413117549859 : Nat.Prime 1088658659736986621488578375106513073243667700413117549859 :=
  JacECPP.jsound _ 0 148685162616444243673196990159983577029511205443530213324 93012490109017299173014329479165876424154111078798384610 _ cert220688964065880117877271107861759879687268017459499119
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert26332387802449894991228119304977366833803305762363980487679 : Nat.Prime 26332387802449894991228119304977366833803305762363980487679 :=
  JacECPP.jsound _ 26332387802449894991228119304977366833803305762360589392895 19626417589195276892640634667859832267048573306666356730836 24193337706987366253688204667886335259694183293745670426602 _ cert29258208669388772212475688116793282285059051030234219821
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert145610042497153495453586350230379184010574778851768548543139 : Nat.Prime 145610042497153495453586350230379184010574778851768548543139 :=
  JacECPP.jsound _ 0 28504033567210168517008214828203754140762163712255404547624 104267100594574303890286801389010959336325300570123301481190 _ cert635462544489363009727729670349017031897024688516699
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert485656024715845972740385907367713366418869551007427164734897 : Nat.Prime 485656024715845972740385907367713366418869551007427164734897 :=
  JacECPP.jsound _ 408989484345964935061020974016327236393642855832727931534501 442282385537494886867369600645613626970587140985206493335887 67788899240035870955533015332477317537103313176641649984036 _ cert1860337644185759381977897277106694038603328432189264979
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert730146643867795352807756290645353063388225246522664572419913 : Nat.Prime 730146643867795352807756290645353063388225246522664572419913 :=
  JacECPP.jsound _ 683790293443681912385462509788274222684073233537896161246652 518483618853405960435785848834480145305977155587406036738925 298853352599391958518126078680788951472396287652033368298197 _ cert3996876107092814838850298168866734387917
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1751899085983011753730252036012675549249688942897133455434177 : Nat.Prime 1751899085983011753730252036012675549249688942897133455434177 :=
  JacECPP.jsound _ 1546068530388267036380978845360916134487332392697024122955350 742726184743542549567056158975490664609721890261258178276653 1661617696466193194332622418624315120888504607586740588504900 _ cert629484364693761349956774007412927491707629747
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert45999238563671107226888646310644014750098327895114977261496377 : Nat.Prime 45999238563671107226888646310644014750098327895114977261496377 :=
  JacECPP.jsound _ 0 26414834102808487450701325645353162966837109481253506503556144 40161234524241598890890890007434731242448304962245709099123169 _ cert730146643867795352807756290645353063388225246522664572419913
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert322224456084932511188053893199164772207086649337676601206164779 : Nat.Prime 322224456084932511188053893199164772207086649337676601206164779 :=
  JacECPP.jsound _ 0 89232688662594997433778902911030790635805252246792813054122506 227292060931720034323315184201732279416228122965384951156032099 _ cert1088658659736986621488578375106513073243667700413117549859
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2102877371366980959163348161122160958649555939914851902868948521 : Nat.Prime 2102877371366980959163348161122160958649555939914851902868948521 :=
  JacECPP.jsound _ 677013798718734583993560210706317285206873158542027390458185695 414581247483290097854266338744147473505075831312301420158183567 691751236084114307895317038974011225996872614846991581286588478 _ cert718465738961693586785796631631504201466443547687807378613
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8619639961752063166966276278908227778314714735910763235950081763 : Nat.Prime 8619639961752063166966276278908227778314714735910763235950081763 :=
  JacECPP.jsound _ 0 6064260704894959339938178663198492552050031193938365481720193098 4847043723709118815126326566657672962709944684484751998942956243 _ cert624642623812651812426405960963172563742148087736041839
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert20989618019408157907994274197973390265429038950846690852797503637 : Nat.Prime 20989618019408157907994274197973390265429038950846690852797503637 :=
  JacECPP.jsound _ 0 14856098678323092972625007052420133584444811630924797342595122135 6469471068267014567954224503734261318381279281674833111425821494 _ cert1309946716179913818236315000412464994029924954563815067
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert26474983156484642960815878889071762527468662030734854816756363653 : Nat.Prime 26474983156484642960815878889071762527468662030734854816756363653 :=
  JacECPP.jsound _ 0 14719761553114733599264468484594987944363913201654206270750142429 16901693974093078053596583399867654855171127226895236668091969271 _ cert6712443739099697311091948720798529982775443142510525023
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert34478559847008252667865105115632594885274778766245257481539946813 : Nat.Prime 34478559847008252667865105115632594885274778766245257481539946813 :=
  JacECPP.jsound _ 0 18033219945099350543123464614161041398219324018653680898334850545 8560487898832942946254703088480473596395691172200884069907098829 _ cert8619639961752063166966276278908227778314714735910763235950081763
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert66974891348705132122349869028297183723950711189822514396122644529 : Nat.Prime 66974891348705132122349869028297183723950711189822514396122644529 :=
  JacECPP.jsound _ 0 59323781928280142540072157529836832335032395716192640140706549308 5663419378816054685998820670520941488715221441010938934141266288 _ cert45999238563671107226888646310644014750098327895114977261496377
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert163856294918044728853836783742188206115829137510546429945621604603 : Nat.Prime 163856294918044728853836783742188206115829137510546429945621604603 :=
  JacECPP.jsound _ 163856294918044728853836783742188206115829137508198151990062180603 117863263592440581570498420677037310252315507102653522424270688700 97957466388266627605821959976283443115922026619001427698707289615 _ cert8140753223216867659135459608105119471007967513
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert491568884754134186561510351226566019506586505010755003223040169141 : Nat.Prime 491568884754134186561510351226566019506586505010755003223040169141 :=
  JacECPP.jsound _ 0 190444380463940621278568954486397674342519144095866215881332432258 461252515045370765208456029183213706096531915256332125231433038613 _ cert163856294918044728853836783742188206115829137510546429945621604603
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2143196523158564227915195808905508632917213624731906266207431040381 : Nat.Prime 2143196523158564227915195808905508632917213624731906266207431040381 :=
  JacECPP.jsound _ 2143196523158564227915195808905508632917213624731906266207379372506 1195042477497182023844453874865612208622119403992103218843694694550 1657727308838073415409041276145523652246124203084192584917469332884 _ cert66974891348705132122349869028297183723950711189822514396122644529
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert41090223836510807942051823068327024136274119670138789591486731168713 : Nat.Prime 41090223836510807942051823068327024136274119670138789591486731168713 :=
  JacECPP.jsound _ 39377605032404123011514619324762152804395886123234312571699995850408 32291223308111250506654556246451759550974836200562190411888090107039 32367477466055780110382522408522738065485061316032651752107565673901 _ cert2102877371366980959163348161122160958649555939914851902868948521
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert62208520803695319309199485787026135070805909380032057646686692250037 : Nat.Prime 62208520803695319309199485787026135070805909380032057646686692250037 :=
  JacECPP.jsound _ 0 3266065753712435753951817555735213592789063484153742391950900130976 18454598633709292323259270008018794618766290641747205050600982713964 _ cert145610042497153495453586350230379184010574778851768548543139
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert107634331342157106525618329492849713020909205173002853712912340572733 : Nat.Prime 107634331342157106525618329492849713020909205173002853712912340572733 :=
  JacECPP.jsound _ 107634331342157106525618329492849713020909205173002853712912340572732 70846925276878643957036150277562507912071274853982472292906698223876 81568388294298429620254458693643156071327057863106927042370718243163 _ cert312306391407501859937980829034905089843452250528164556813
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10859720390992122726811143729750567931759776701669352639207613461295027 : Nat.Prime 10859720390992122726811143729750567931759776701669352639207613461295027 :=
  JacECPP.jsound _ 0 9968695749968462463204046432734193480480907266399337516322232031147280 2061916327230619968096402432512217269801747684060773339398201399218868 _ cert26474983156484642960815878889071762527468662030734854816756363653
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert64429470975648946853137258571136773944845170899041892057632397156710343 : Nat.Prime 64429470975648946853137258571136773944845170899041892057632397156710343 :=
  JacECPP.jsound _ 64429470975648946853137258571136773944845170899041892057632397105042468 48334850404924920698482086543632097288775103717659711402632413981111249 3518110158409615182459676072414252096272984469997414162402766656448999 _ cert41090223836510807942051823068327024136274119670138789591486731168713
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert382967990530443566467607378931242711756131459714077721093775889006338347 : Nat.Prime 382967990530443566467607378931242711756131459714077721093775889006338347 :=
  JacECPP.jsound _ 0 74921538770254035823206140572122647631871678713577480213651650119103093 64894036735523267129245814623143442831491303794916013874698468529181618 _ cert1751899085983011753730252036012675549249688942897133455434177
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3811761857238235077110711449142449341870258646634530815138858813746474779 : Nat.Prime 3811761857238235077110711449142449341870258646634530815138858813746474779 :=
  JacECPP.jsound _ 0 3803327003885452879334269869551529552948929366353512865795121817006126691 1928594774174296678029078115412552976304969310696848934815059322721553983 _ cert10859720390992122726811143729750567931759776701669352639207613461295027
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert5445074157447400521494114285779863278103174995678924493650090688782101651 : Nat.Prime 5445074157447400521494114285779863278103174995678924493650090688782101651 :=
  JacECPP.jsound _ 0 148885642699874256993628503433809461364772034119044329355459501826197143 4160441963196561270886288646678661033108732812664278439443239557107812135 _ cert485656024715845972740385907367713366418869551007427164734897
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert98007489361984277094478121876734912314168060183388066327138432102538219597 : Nat.Prime 98007489361984277094478121876734912314168060183388066327138432102538219597 :=
  JacECPP.jsound _ 98007489361984277094478121876734912314168060183388066327138429749678379085 36736511029155987757920658641528740026702364719255123164626777326455967875 83259463591515283721393017532732497203361756107994319130925847952391298611 _ cert26332387802449894991228119304977366833803305762363980487679
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1587019352758158139441764978291069797502529075160137833261014269888103848171 : Nat.Prime 1587019352758158139441764978291069797502529075160137833261014269888103848171 :=
  JacECPP.jsound _ 1587019352758158139441764978291069797502529075160137833261014269888052180296 272150163633096890115808205715673084165499941186500189787603027961993132886 787532588330519541843508856585789272721576555234188740212553627737795017002 _ cert382967990530443566467607378931242711756131459714077721093775889006338347
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6860162211303557528476174274049963537172357980679119969279329252715309561523 : Nat.Prime 6860162211303557528476174274049963537172357980679119969279329252715309561523 :=
  JacECPP.jsound _ 299719568048302662084538302891219485360483504921855451932281454870494182747 3612199439340927117202015213307561528301522803140965873565757061090689120113 2838638974861325907106317115423683743209046205495158321871439820824276916262 _ cert491568884754134186561510351226566019506586505010755003223040169141
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert19063409619928021172710438120808151195513393897180776864163991347191637257161 : Nat.Prime 19063409619928021172710438120808151195513393897180776864163991347191637257161 :=
  JacECPP.jsound _ 10989603838653065245654512986578000680680922886573167721572013319774926247400 16846999795342310176156951845571768403800012259772905541638663670575312520331 6884875105911514576994091929521814159679162217449155758427139612917907695692 _ cert107634331342157106525618329492849713020909205173002853712912340572733
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert23520366482233853853643321383299238336864325951130953393809683397518044471541 : Nat.Prime 23520366482233853853643321383299238336864325951130953393809683397518044471541 :=
  JacECPP.jsound _ 23520366482233853853643321383299238336864325951130953393807335119562485047541 22242730256069386036370931407359396059283350278300076118778905911449911191371 865772277527885402430148387715554088190458562327628852917017047339947022584 _ cert322224456084932511188053893199164772207086649337676601206164779
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert46544844361844108270533198237838081559645546135378453098078196247449079587457 : Nat.Prime 46544844361844108270533198237838081559645546135378453098078196247449079587457 :=
  JacECPP.jsound _ 46544844361844108270533198237838081559645546135378453098078196247449027919582 3670226487742304610535831256357941353656964731538487679198838908325579072482 19005724952535177534570197778528378536621725409488453762096547964289678216932 _ cert2143196523158564227915195808905508632917213624731906266207431040381
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert89182108746946247870190265562649525983506799086175048133840501622893960005123 : Nat.Prime 89182108746946247870190265562649525983506799086175048133840501622893960005123 :=
  JacECPP.jsound _ 83266625965356618124272262893303170504635983861321452874243533112853328513826 27013147966702346860600576675283776054835799316086202474657212834230717140678 75950900958812543790581383883237864220215490681103730476593397027479204106678 _ cert6860162211303557528476174274049963537172357980679119969279329252715309561523
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert199894117394051520544570429545264560802568954296516175407410271399239785449691 : Nat.Prime 199894117394051520544570429545264560802568954296516175407410271399239785449691 :=
  JacECPP.jsound _ 8433302265042324368682139889926461406500019856511237180728196640161553348598 136343405286371253585245141241134753924759276883483436922739303505677652288566 157641727355983472440495049803576479665362332993831090245060476759221651386190 _ cert5445074157447400521494114285779863278103174995678924493650090688782101651
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1091803431492504846832486277706826923179735412515419565500865043600869499097193 : Nat.Prime 1091803431492504846832486277706826923179735412515419565500865043600869499097193 :=
  JacECPP.jsound _ 565029708498678228486519888111160908511974296621234607204017715819876192855396 825296017956081520949959174823918534129955441146990939986690599923721432327868 576354958027890052552343014252127584067700083513404311721416359135677656382403 _ cert98007489361984277094478121876734912314168060183388066327138432102538219597
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert93940436547813654747976394359983294523551349513381206416663218216281193335300577 : Nat.Prime 93940436547813654747976394359983294523551349513381206416663218216281193335300577 :=
  JacECPP.jsound _ 0 29727607518453811451587702385275581692178923706739159386833884203657547278272856 65972873659565513984833184451739841282917117537745998065676790858826813214402675 _ cert1587019352758158139441764978291069797502529075160137833261014269888103848171
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert6359089841025879623056748958868988589937746401591167608075658423102438197831149341 : Nat.Prime 6359089841025879623056748958868988589937746401591167608075658423102438197831149341 :=
  JacECPP.jsound _ 0 966515979085073002892121343446027799138366384809191591423366574764024528769192014 3584698595359529297114014137843771171795298464144347361075075461429734295112369599 _ cert3811761857238235077110711449142449341870258646634530815138858813746474779
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert43588362558185535803061046983032248658927588068216072854743858852481172137544456051 : Nat.Prime 43588362558185535803061046983032248658927588068216072854743858852481172137544456051 :=
  JacECPP.jsound _ 43588362558185535803061046983032248658927588068216072854743858852481172137492788176 37988454259541727385080542028101875183802555029455083973058637194545531791837307568 1465250427383197968866106563572184476478372326421646733436036177221163013936277097 _ cert93940436547813654747976394359983294523551349513381206416663218216281193335300577
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert45931035738581404427494679705524736207211506950303345563055661589678859015046679937 : Nat.Prime 45931035738581404427494679705524736207211506950303345563055661589678859015046679937 :=
  JacECPP.jsound _ 37533740763490752457786002595253035981455484328956164490315329514902716229031107030 32379776552554994916089739506829626213353656584298401835354193513605402048567990966 35592702574947058130918081451062836041066382238687235028948116536363929402260886167 _ cert64429470975648946853137258571136773944845170899041892057632397156710343
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert60570516193923733394771919567799250362468754686910132063656919221349712663458406709 : Nat.Prime 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 :=
  JacECPP.jsound _ 0 22887667713433045640024944913836312043604702560047828832783192233082286229276183457 45829742539105564769038543280230337800129793250020749966386411994190025429154779180 _ cert199894117394051520544570429545264560802568954296516175407410271399239785449691
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert343386967064837913805555914748857092931091818185141942345345111551068975845534524111 : Nat.Prime 343386967064837913805555914748857092931091818185141942345345111551068975845534524111 :=
  JacECPP.jsound _ 0 53648891355330193182544104261419702873964587722108437960537469076156768463868190482 269769022642988636902408267107753835756361709009365295458738232202070392466332188482 _ cert19063409619928021172710438120808151195513393897180776864163991347191637257161
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 : Nat.Prime 1495208860977253864443913716319024186088047696062789067220963032066135504117040917657 :=
  JacECPP.jsound _ 0 307083225182372576781649348615929551807096517677880359798193073847223478650219358435 252430615447903768882430724888004090285065620674916580605760739376578734584687452947 _ cert46544844361844108270533198237838081559645546135378453098078196247449079587457
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 : Nat.Prime 3179544920512939811528374479434494294968873265130385409023238889450666441175625028441 :=
  JacECPP.jsound _ 1695880327809650574976810225488744234086167748081891319392716230527245202425917438433 2960925350039015870218964225535030431768363638141758575743933887840156028527159275304 2160260399911486186407806088553226886368879873492123483127046548329291782710339785601 _ cert6359089841025879623056748958868988589937746401591167608075658423102438197831149341
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 : Nat.Prime 12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 :=
  JacECPP.jsound _ 9547282466700391599948552704693344160381402260061813320366988964397983239228923981818 5944918188170731609528098787832157391004815529882976496884453753863651736019695440873 4004327173247467965350121446808026229238188401207516066071281598465077575626548191740 _ cert3179544920512939811528374479434494294968873265130385409023238889450666441175625028441
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 : Nat.Prime 75590087825561526247936717711890553488599468402378921784958725381007206962289790219903 :=
  JacECPP.jsound _ 0 17334683792108684591051778319380576571866723998175668538605768481752223553157500808462 4368186320572745659632484297528681735605232545863614057313382770429286380196994201741 _ cert62208520803695319309199485787026135070805909380032057646686692250037
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 : Nat.Prime 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 :=
  JacECPP.jsound _ 232579491403001046388153786983333822740696783696737646389007601232315304990929150816700 296632484845344342997142288448869453226667356241014492580050198849859658834469350961785 114713359124710359374368724530557685393464943209645864350577256315315104785433790359416 _ cert23520366482233853853643321383299238336864325951130953393809683397518044471541
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 : Nat.Prime 4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087 :=
  JacECPP.jsound _ 1564147079285424413626181761513034013630344880682307220894860009751400359826924250148060 3610447398139480674779215140334849984898860250736039672997585012748293980777168344395666 2317984717447251816344525780729171515864889428848616533734421259644244799063960658091069 _ cert89182108746946247870190265562649525983506799086175048133840501622893960005123
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 : Nat.Prime 15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369 :=
  JacECPP.jsound _ 34229335600736990442805899212460878144506508954975316692759903432563114166532699955451 10136309082523610746127216535619718426854867638963098814921640475838091866742832646259652 4216546536075912747589468964415035771420120212059142706938757255405974187118777802103377 _ cert1495208860977253864443913716319024186088047696062789067220963032066135504117040917657
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 : Nat.Prime 410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629 :=
  JacECPP.jsound _ 0 255360777104031299335508208066756757633993429693172221269295830072634603773344393878558643 306197983387212660173535164435137031302634603659474286328786648175741197209197305606423130 _ cert15206274116138671801394602494964475972515444822346320140918143876817045693813265189909369
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 : Nat.Prime 536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369 :=
  JacECPP.jsound _ 0 502726754641574405036710020231973251415464379640487339798327601769737309441154102498297347 108955595669407809284369949558581652202234985283358005005985645528619200899103008140684910 _ cert75590087825561526247936717711890553488599468402378921784958725381007206962289790219903
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 : Nat.Prime 1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757 :=
  JacECPP.jsound _ 1 1012577512713746459602200697751695071653891346203328480753794906698776371009611439243842520 525165516891318891165712522463865330340818200137039952125433837053418213204838307774399723 _ cert410569401135744138637654267364040851257917010859131776889552435033028140043150518990691629
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 : Nat.Prime 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 :=
  JacECPP.jsound _ 3571063752373727959434120513220011301363863161567383982128636656862221714627065489892396353 986984700608416291267872164681430528104912505362473102307480611677099581853248209091701256 3038417159265115641433396876517653796187390834202207417385225076848010745026534248869527715 _ cert343386967064837913805555914748857092931091818185141942345345111551068975845534524111
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 : Nat.Prime 130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261 :=
  JacECPP.jsound _ 0 38146562610928714341138605242943058166359625286715270739986017885148499582698073268508395770 121153732939882993815595604265584150142850971774789659873230522124622706675796072595491525302 _ cert43588362558185535803061046983032248658927588068216072854743858852481172137544456051
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 : Nat.Prime 10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353 :=
  JacECPP.jsound _ 0 6159275019161254085667665577904255204900325242582335844265522536407531666953647362386185634517 7620614180785315916032372983278865777216696302240935980366416855045492632245228617142718960213 _ cert45931035738581404427494679705524736207211506950303345563055661589678859015046679937
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 : Nat.Prime 132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787 :=
  JacECPP.jsound _ 0 4068647078139501150721350295292344916231884407612904286829190825461958600985286480610664873806 97228654243840325408057659095775254653329520037241146196367902663033546175245120233995979416118 _ cert10197417526905103186329796580290275819175391409873828204562281430354300641481277620655101649353
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 : Nat.Prime 436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573 :=
  JacECPP.jsound _ 32895865116322661218529399712398866245109412714366193742414708589997477459505501683083170053424 410493599679591183761005847040031260527109588035879018022586473936471809456812367055685139576237 363831285638254781410439005956123280312968381069911789164998387529499631972558170939473500298471 _ cert4213400625376531603066627593981369957256043939852954659331765722998361680559638202076087
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 : Nat.Prime 26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747 :=
  JacECPP.jsound _ 0 22341520678670970608160232657091267410308830982200216147613134264729033776682616938191821008312838 12406199213514788022776500146676251372074765974666090099776918124705656814084478731242589565205711 _ cert436208769925150031069509009114186198000094862747723277495092299565808798908585777868952016118573
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 : Nat.Prime 37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513 :=
  JacECPP.jsound _ 33976648978998058208659274447752355642555632659435214715263165634940218632898445813746484696240722 15794252640841417165169151709063328773173713657130064424451403416413758795073832440016441651163233 16235395411419835640824942610074082187616053080523533595620737612732796977909638951064799779240979 _ cert130239583062839568167440715934029738476499835111476736891314905236594820893217295131644418261
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 : Nat.Prime 188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863 :=
  JacECPP.jsound _ 170388318785834388534725599955259588895466377684187014215672401399921000753661037805971236271950546323 181507832803493413628952782863194758941682840941474663515526231309236720911898789616429006809417418928 46281422481884352312213120203800938248932130679997182526819611647179313241222958847094837714644342193 _ cert536991983912789082465342442625270491983010624835949289008974492633555556098565345315991369
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 : Nat.Prime 1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303 :=
  JacECPP.jsound _ 0 584207077860899170903715565666565304199088224087130035467278135398387594423808503937307331217702950853 1060928513999123673600970456049272435393218965364363339765850876068499108643749766578465900168834280320 _ cert132566427849766341422287355543773585649280088327912200643136532929208931578599391960021597807787
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 : Nat.Prime 2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377 :=
  JacECPP.jsound _ 1677323843175571561882441268866145348463148032024293764786532022772911266097758035083609651853056398847 351920886912166806021083735329674173018370547804201202694444923929884294099508879338470721295226629046 2104647163164772255932147857866683374639526753566165998129737152391849465440088088679771518744188836690 _ cert37859344400536834070593341714863104677733737068553256855789261515300780269925241385843644707239513
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 : Nat.Prime 11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849 :=
  JacECPP.jsound _ 1790277956740101240580954812566244868403233877725347504699422094774013704501991835009268245204247407698638 996077144509724929487243213283661765173777767249159896085649802406586830265642967112986634816258491798838 8142243205746868425414545051137636658605130545684789231850720073620198861136580051475478388287202777966627 _ cert1642277604542976554550617069456163405031668042338833757509540185465889815299889814938757757
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 : Nat.Prime 25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999 :=
  JacECPP.jsound _ 0 20492854873803093481607176375662414824863634990986922448702373932383978047125208253187727620937869090688555 6259849148341079032378904974583527488421787673698134225133169329609423384902735311659361699365899381027956 _ cert1477180149243558905787086932445003069795546015272891166574911224908820017796323516622204512118344064303
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 : Nat.Prime 179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437 :=
  JacECPP.jsound _ 0 110661611869939028587810273053899392284071389461409250296495214589962686499465423111690258603950227938479257 179786244947991099571711334311157014122790056267178109258114903801098810205867063155937729074545842741923800 _ cert26608734965434151895240049555965358078005786627615785950416693405361822162310839832601308051659747
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 : Nat.Prime 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667 :=
  JacECPP.jsound _ 200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278075589792 93773723254002172980584906942593446057702151229320332246132202155466157140719377947331150693656423357385695 14596388486739264801064297855231000218403750610746201603806378074685270452602186336950791533145328309311928 _ cert25117971257737475634003626199294832198803464443700241092902268154764098677376387258853987482550724100378999
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 : Nat.Prime 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 :=
  JacECPP.jsound _ 0 1489508819689364188140421683380385572107858764795941550380357613250938690091455310241071588789831288257198388312 928931073745211175440747154743247158532310243262505189603804358341890600373670865436301321736915945472439070515 _ cert2672528980578295653877254584993901422305902233406245877787865448352543722585734937932322325455152873377
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 : Nat.Prime 8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359 :=
  JacECPP.jsound _ 4172817180745413245965303350462469458404203846616806557917380402210619024158553246535530382347969886467066230028 6713605091517610746330434338374265952580756547266444102038567227460494609453813005051428456187476905658614447044 7246730643186911854558777350255255563018544354185760186279855042445701689638567395892482989609250019751978197528 _ cert188123469966822448855409290845694429759316111813757366862624994092214601942655894425230230136619233863
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 : Nat.Prime 29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889 :=
  JacECPP.jsound _ 14148325667675562063143233848183544259532796048851513602970819108291210924592032727316441160117051693685491279778 20671690345887053694852171199248716156204049993176719066780741241593443303230507016503129406592518377060111171158 15727859689307285338204716218519549960483404232450505208613181174706988435282531841610929740109772726525015308273 _ cert11084553770657573821167742129069600388312887797302169862138318032654563867323235761489672016922709391789849
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 : Nat.Prime 329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881 :=
  JacECPP.jsound _ 56915202120405565532626419402751206864894000710476272843791175501712189761537797086739569815573505255893348480621 290290943692551060576716265603240905019394810504591188355209072044268685411320572738407474958318261053748313704276 34094368363395584082808231570927186125670650426282742307146388343765351586598789617709724545824988388271414959422 _ cert200943770061899805072029009594358657590427715549601927900317365137857054522126354214116574064916278127257667
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 : Nat.Prime 2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051 :=
  JacECPP.jsound _ 0 2087566815380067746897650766189240779682022601086475026194048424076843337869875153832693824640950914741679960941335 1941824710447921040137797214437886154322295063634030856649272630490758828903809399828322715365036531636389094309541 _ cert179957676364588089621966416343251761609897316659874301971816704980810701022974311886183403424178165780906437
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 : Nat.Prime 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917 :=
  JacECPP.jsound _ 4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661844074416651405 2193297345729913489113644464372187936771772884959508375428433072464026217472623109207264039192643308362133684476889 4557118294940313080727594593614963185680512874041757211424455241476084740141130223318854596303561736282562286575731 _ cert8504076416695300764342557746611472349269789842446985753675643457946442305487768552346128791565363884303986288359
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 : Nat.Prime 91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221 :=
  JacECPP.jsound _ 33376933557662839431579072393166050077090791418757054018963577710733553556670492350968451862202506848905879669759165 15536585281038154678619295832614485796804733090349598701028806227448372209741852085232035209979849539298580909542077 35751996035095424687980355133218296306730090232199080046533619705264447479606027122628965896400966211199193705149508 _ cert29998970295617162007836669272302868820520680025311457263137886035306990645649479915385519862254481969915138744889
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 : Nat.Prime 133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857 :=
  JacECPP.jsound _ 0 69396486822964680424854653388304123530883463076601333548355412854328394028658290572091652853036176916110670615225417 7716745416020416979134685100201006990501280278487637918407927932054324828840379550816311937698068851157208075289454 _ cert2734092478065277730924295214342615432845129684580553773003081685052051062642846814761658660952596427188542656114051
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 : Nat.Prime 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093 :=
  JacECPP.jsound _ 682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979762232390884581 49320874906952636827624209284171594911392858525363107712526837821579998763665032384721803088614116452644223373787235 524490499543230767657642313962905485898083758365924503669470040109742468149124157769144486415065375277123553845482003 _ cert4583697188598767111980638625423583596256416725078925321232502764296786956294980630319798642038047661846427276491917
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 : Nat.Prime 12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629 :=
  JacECPP.jsound _ 3391094784 10766177788745475108731353619845059239770034203721027473889543096863607620597242557675265032296230164610104325019370378 11546512022900927612628798961586205129560434308753250351545073455050299459221696588694758889476043899470564840394194176 _ cert133970531425198608815290465502788156209411354544447134877141851983642416041692190763495101174645595532460064105847857
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 : Nat.Prime 253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 :=
  JacECPP.jsound _ 31916591081322898310481653806092874003921030728846890458680066934505600639912232799517817970909094367327537314268732090 2040855453706667345921269044276299261383262356832927458226248821022921637221355852592658119724750657075284021423408979 94004506142718889341134048927061490524911125032045769684666583017373314089347997613724643358379374871187018584872832962 _ cert91496859401632344123901841280523749902588074077199944652587103287430504472529008680067297314905163802089237743189221
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 : Nat.Prime 342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449 :=
  JacECPP.jsound _ 0 313874413545331394793844456234970012316966998236317821828856563500852006947519476240798873727384664876185437653400473697 190926453972935503194764412372928688395094868742760112609938920390671383541714958514221526059267840693652625982930386387 _ cert329030151749836226420262029006033130546348511706091387191261713747620304357235718421836022687920334485045807497881
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 : Nat.Prime 1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029 :=
  JacECPP.jsound _ 0 965428747191201594576360064271769328183542042882172152302257689246772133803850123159685294452220955532130362866578184035631351 86263164917958985040460657041266348583534701964330881767669280589446275724944937704939385545029027804948793958218341779310185 _ cert682970881101216299685115155188113955842206092036759872863591241937484643685318939842919115075574525979764585250725093
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 : Nat.Prime 73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237 :=
  JacECPP.jsound _ 30874563241169154012880352441502156938614113869727841981678071602133450220432884832658299046008958250899135229280075590609397152 65852170436258692676725277819903118276183971421960661454399117907726313858437699376575603584382048908911867933601882844375875044 68718875084871329156222148354273895792752525184809005811951123321900066765258588401963284193456727701452633440452397984384478789 _ cert12459259422543470619822013291759298527475255972633583543574028164141106428566887533122062885281145916786184966601034629
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 : Nat.Prime 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847 :=
  JacECPP.jsound _ 150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572356391972 138733984408330933300867277561968538619893652196870055369213332014102284975481680290200587282700634041451921958181439716892403178 43852489147168685958457587815663531115606346958103498683696268050069168160454615297291281638367679260274614405217766068845487768 _ cert342261112212000640757073605716423734791878278058816734052997206148242448093983898148072780574787196669044058482387963449
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 : Nat.Prime 2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897 :=
  JacECPP.jsound _ 0 857465748212270184190266447928043533774641929904519079653381048684829551571973348210123073066457594342084685141620305368656688565 2042272796620079149320260835206864302381413481621658190826326365917353484376101608246114240708902415911045601853835583008383959852 _ cert150791522489379422845235014386593797341149193919163489902833026227647487996822561852831367182846525541711953505285684572408059847
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 : Nat.Prime 158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733 :=
  JacECPP.jsound _ 0 13697689856236005129578275304817741966616982804986772033848105246392556666476782849690882093755734402221295142283445736219169594882 26405457351835444459427174324343328190159339868107250876167872684736687369980690042297010083608602977931689057591964448776174635486 _ cert1079728920800333666943998310297046766686532023206985217197600909256394595406060928460664469874508435426868227489851905583871029
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 : Nat.Prime 1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 :=
  JacECPP.jsound _ 352185059782134840908115313784246525509075806874999096000764600642755281663922279525749555790280054514931678644342471421340497824487830 174256272678877341778225032699873542694270459555501040402892915076852039549368790858521881566020990351864983009186964484302482201508563 492637854176137282684766107289518487310602816268656525059427916462251499858210111565778648161329495385462611920226781294598882576980570 _ cert2865038927298209034059465273345282149481834684464106308153827498280177785604477576276393940015077186255112841704294065391009149897
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 : Nat.Prime 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301 :=
  JacECPP.jsound _ 167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075300 121523652741432312488458401575772483953477164857921572006328714119454709337036741435355165409821152741680572132971004578887629394789191855 102530264857974690528620543496297797147315016258913805334236032379078324720575213446796973430877818261358885009510305719884783553360076391 _ cert158092828854664055180273288595383290531475332305943568516855527532795925127263894097143063259676559911547096441207449804440035510733
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 : Nat.Prime 1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731 :=
  JacECPP.jsound _ 633202598860594185493330004625686097447945581652432833938723430554920418510984033999282017454254924080164823563935944624960354089647159067 1205322753264764698556002908082409461234162822276161419550832197425322802682787904733113663502590637576312940488913285489522474813249589601 33013897752963753446759515312032496811800712032450980873663516396198584385267665049724482163274759201294057068666728766028835769268404486 _ cert73153560021954826121691344646315450297180687140424746003413924640888058977183350070361612422424244885824959747460233670976849237
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 : Nat.Prime 245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957 :=
  JacECPP.jsound _ 220199391879366262969044304851931445647436763915346746454673610227122230589370548205966442051342936532024727153786903253425710917864589288970 113308864591721844459285850866442868933034039761738147654006344865927482736316363538969409088693582283120519047047769295782066461927758017714 167694171639455854110181993311715906161780524545894552420480014561705983604232578097470441369606000035190813931288527733294122159085767961826 _ cert167392481419210813562197684523718117213698837253508392991291037084385607904850816166621572554432532436394876337023111804879417773963075301
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 : Nat.Prime 734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771 :=
  JacECPP.jsound _ 11328789988106438726003415761169711125983590800461180865636167741146686078774420411897825701201901941977967816913270003893188731512667930413077 528249405779876794331393591944511497005086699746117857562024143482323767909554139896737270328947753333069745889979437648517489120036842255203115 31072464104008890320611713145676931684674014973111819551652770706671880677933120860580377157733900339895403450654949994295734865520415608500015 _ cert1402023820870568199828369465254771960126649978667518451068227158463278249618470985823659647252837942339870932156865545013468026558847398731
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 : Nat.Prime 45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411 :=
  JacECPP.jsound _ 17087452100141636128513271023887896525776550775283480538067118725010563255404924351871207699990806014662861663143763998135035880862465887859709146 21914941556141591133781020533550968672016401386630389703690646654099376377461468622288382709783738824514203403661167417858523056288057820727471268 4024112991572710457879559732582662997198700523797466486211870234279716633009139280111449336021905238367239149099365967806801728177051261893489732 _ cert245397377760563052682181805511770759835282495413643304125232660365709299267572776707985920801281374350324023051523616344733409846919781051957
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 : Nat.Prime 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789 :=
  JacECPP.jsound _ 99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261824173681005 30044418310937506982233388785771408257741509192587914857555157701186608793831262208096852094983001197232730008249240523004392134519024299209793238 82137447798693424613860493951443960368776185413954493862306156756427548361315184930366911464780495251848899549397653410911685484156693494413998532 _ cert734366057133794917388101642205797004994737992326259489485026703331480514520053516003971790795272484471012234864625141389525186540006065927817771
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 : Nat.Prime 100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787 :=
  JacECPP.jsound _ 59336894444437581513814108056253111710131792410807972772201043660664372948022093793481872275977621094452323089191518221308525353117913543574633535096 16919180208499220654786753588551481807050978894814830414176086766299571785216879502514367965141522738783055700456387167162031061420886189303693374609 68676535605385679681665277051278466658178432041401850496575868429901485622534729634517565489141249083700034790254752104466688533060962413023630022839 _ cert99139417713062313847393721697782595674289628964045031080478604949749869466581367452778302332089196408887149120210788378027265996799261827564775789
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 : Nat.Prime 1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 :=
  JacECPP.jsound _ 18715268032573090917591344762261161854660365866805789302719540378443378191575655988059812864000 578957263705277370045966923050452112739494653308790041105655852413944497736906674708707083612442064668811462912301367551058296404676742753585741522807 861751022720388523344666196172822873951368853749011247607327689676802271571228384890093034171656301443085183549593688502484201890740453499030880285940 _ cert45319251532687502880187289296497288614100465405505404475935592018358096274147854199277916084272911480167257132740207311186184218927400358642175411
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 : Nat.Prime 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767 :=
  JacECPP.jsound _ 13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328007637410836264904767 3072809004210282775309615367158222458136113149832782912758239407905093259850016481329272458468709038307499364808230092137934474463827693670509838602065291 2220184789107213473993970290562124336102049857128642037834706912307319491740043059607833389296601945854449395915928953596397440434697454778537728309993299 _ cert100527369561045186241257233801551552013729683769541661515605305419046367639632699072390763004784237184977339950829964981809735045016738495393937985787
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 : Nat.Prime 30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859 :=
  JacECPP.jsound _ 19439255059926511818034763544070154743715307403768012174599176343367734757188404136108618222748011498099744875866562980039247189853029175645024146186883388629519845143 24995953986689363997784892730413329896518265714347047073264986958431280332033104764453790510764770841234106457041154907891900781063634697375693533774685249776273900638 4664429155070216591779863290239691431488650677023731466829558827619444071253249446965148283738418989159416874748223846763646303188612451090239532147778563061254155659 _ cert13257147388232394980752038964813412473362615776792076154031965257442158778844351691691323140730737217306917881568995805738450601775328009985688791824328767
    (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem cert30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 : Nat.Prime 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 :=
  JacECPP.jsound _ 0 4018426885594940039921144420063552797224222368660320903123105932695160287836216206148607449337641043862151818385450124616240125092645174409872381281470191218842542694329 26749808812730014598017487154241005929726265043197878683948523583341870858025332002930698493635290066937336360891360687945019479033069621012287736618508879599744353892336 _ cert30294446553965744363409346275179245357159435267299220375351614271328292271284357401645548645064606413370381753213612106692375229317103485980330587938187977711906181859
    (by decide +kernel)

end SixFactorPrimes

private theorem moPrime5 : Nat.Prime 5 := SixFactorPrimes.cert5
private theorem moPrime13 : Nat.Prime 13 := SixFactorPrimes.cert13
private theorem moPrime229 : Nat.Prime 229 := SixFactorPrimes.cert229
private theorem moPrime457 : Nat.Prime 457 := SixFactorPrimes.cert457
private theorem moPrime773 : Nat.Prime 773 := SixFactorPrimes.cert773
private theorem moPrime797 : Nat.Prime 797 := SixFactorPrimes.cert797
private theorem moPrime2309 : Nat.Prime 2309 := SixFactorPrimes.cert2309
private theorem moPrime2357 : Nat.Prime 2357 := SixFactorPrimes.cert2357
private theorem moPrime2389 : Nat.Prime 2389 := SixFactorPrimes.cert2389
private theorem moPrime3089 : Nat.Prime 3089 := SixFactorPrimes.cert3089
private theorem moPrime5581 : Nat.Prime 5581 := SixFactorPrimes.cert5581
private theorem moPrime7213 : Nat.Prime 7213 := SixFactorPrimes.cert7213
private theorem moPrime8681 : Nat.Prime 8681 := SixFactorPrimes.cert8681
private theorem moPrime11941 : Nat.Prime 11941 := SixFactorPrimes.cert11941
private theorem moPrime49477 : Nat.Prime 49477 := SixFactorPrimes.cert49477
private theorem moPrime79333 : Nat.Prime 79333 := SixFactorPrimes.cert79333
private theorem moPrime121789 : Nat.Prime 121789 := SixFactorPrimes.cert121789
private theorem moPrime148997 : Nat.Prime 148997 := SixFactorPrimes.cert148997
private theorem moPrime222337 : Nat.Prime 222337 := SixFactorPrimes.cert222337
private theorem moPrime349717 : Nat.Prime 349717 := SixFactorPrimes.cert349717
private theorem moPrime384773 : Nat.Prime 384773 := SixFactorPrimes.cert384773
private theorem moPrime525313 : Nat.Prime 525313 := SixFactorPrimes.cert525313
private theorem moPrime685141 : Nat.Prime 685141 := SixFactorPrimes.cert685141
private theorem moPrime1162957 : Nat.Prime 1162957 := SixFactorPrimes.cert1162957
private theorem moPrime2008309 : Nat.Prime 2008309 := SixFactorPrimes.cert2008309
private theorem moPrime2384497 : Nat.Prime 2384497 := SixFactorPrimes.cert2384497
private theorem moPrime4813309 : Nat.Prime 4813309 := SixFactorPrimes.cert4813309
private theorem moPrime5536417 : Nat.Prime 5536417 := SixFactorPrimes.cert5536417
private theorem moPrime83489573 : Nat.Prime 83489573 := SixFactorPrimes.cert83489573
private theorem moPrime92936237 : Nat.Prime 92936237 := SixFactorPrimes.cert92936237
private theorem moPrime94600997 : Nat.Prime 94600997 := SixFactorPrimes.cert94600997
private theorem moPrime120424453 : Nat.Prime 120424453 := SixFactorPrimes.cert120424453
private theorem moPrime17473219453 : Nat.Prime 17473219453 := SixFactorPrimes.cert17473219453
private theorem moPrime244109159209 : Nat.Prime 244109159209 := SixFactorPrimes.cert244109159209
private theorem moPrime367032005101 : Nat.Prime 367032005101 := SixFactorPrimes.cert367032005101
private theorem moPrime386111803369 : Nat.Prime 386111803369 := SixFactorPrimes.cert386111803369
private theorem moPrime76554648784441 : Nat.Prime 76554648784441 := SixFactorPrimes.cert76554648784441
private theorem moPrime257756820993233 : Nat.Prime 257756820993233 := SixFactorPrimes.cert257756820993233
private theorem moPrime307465524354077 : Nat.Prime 307465524354077 := SixFactorPrimes.cert307465524354077
private theorem moPrime13287439049014069 : Nat.Prime 13287439049014069 := SixFactorPrimes.cert13287439049014069
private theorem moPrime14402030644704405877 : Nat.Prime 14402030644704405877 := SixFactorPrimes.cert14402030644704405877
private theorem moPrime422476522225569289589 : Nat.Prime 422476522225569289589 := SixFactorPrimes.cert422476522225569289589
private theorem moPrime635283689603233836449 : Nat.Prime 635283689603233836449 := SixFactorPrimes.cert635283689603233836449
private theorem moPrime122931731283429211231592321 : Nat.Prime 122931731283429211231592321 := SixFactorPrimes.cert122931731283429211231592321
private theorem moPrime1078194849524312993921613457 : Nat.Prime 1078194849524312993921613457 := SixFactorPrimes.cert1078194849524312993921613457
private theorem moPrime5994146517873302783552221009 : Nat.Prime 5994146517873302783552221009 := SixFactorPrimes.cert5994146517873302783552221009
private theorem moPrime215346707765940143892464882933 : Nat.Prime 215346707765940143892464882933 := SixFactorPrimes.cert215346707765940143892464882933
private theorem moPrime378791300027089635677652285973 : Nat.Prime 378791300027089635677652285973 := SixFactorPrimes.cert378791300027089635677652285973
private theorem moPrime31737398552447019976494669130549 : Nat.Prime 31737398552447019976494669130549 := SixFactorPrimes.cert31737398552447019976494669130549
private theorem moPrime80053417704764542865180196315461 : Nat.Prime 80053417704764542865180196315461 := SixFactorPrimes.cert80053417704764542865180196315461
private theorem moPrime25564774360363212740382247547878573 : Nat.Prime 25564774360363212740382247547878573 := SixFactorPrimes.cert25564774360363212740382247547878573
private theorem moPrime34483237736454994688555469910052333 : Nat.Prime 34483237736454994688555469910052333 := SixFactorPrimes.cert34483237736454994688555469910052333
private theorem moPrime733682355979450871730022615216673064893 : Nat.Prime 733682355979450871730022615216673064893 := SixFactorPrimes.cert733682355979450871730022615216673064893
private theorem moPrime58789629528482972976195862506127739755393 : Nat.Prime 58789629528482972976195862506127739755393 := SixFactorPrimes.cert58789629528482972976195862506127739755393
private theorem moPrime2099073106303095025303885460879717918033130293 : Nat.Prime 2099073106303095025303885460879717918033130293 := SixFactorPrimes.cert2099073106303095025303885460879717918033130293
private theorem moPrime424542904202198496973482037228766792037254377244621 : Nat.Prime 424542904202198496973482037228766792037254377244621 := SixFactorPrimes.cert424542904202198496973482037228766792037254377244621
private theorem moPrime577604328152374586516377134797712142371222569427313 : Nat.Prime 577604328152374586516377134797712142371222569427313 := SixFactorPrimes.cert577604328152374586516377134797712142371222569427313
private theorem moPrime1008116715344410461444141839610180239223178503751442552629 : Nat.Prime 1008116715344410461444141839610180239223178503751442552629 := SixFactorPrimes.cert1008116715344410461444141839610180239223178503751442552629
private theorem moPrime20989618019408157907994274197973390265429038950846690852797503637 : Nat.Prime 20989618019408157907994274197973390265429038950846690852797503637 := SixFactorPrimes.cert20989618019408157907994274197973390265429038950846690852797503637
private theorem moPrime34478559847008252667865105115632594885274778766245257481539946813 : Nat.Prime 34478559847008252667865105115632594885274778766245257481539946813 := SixFactorPrimes.cert34478559847008252667865105115632594885274778766245257481539946813
private theorem moPrime1091803431492504846832486277706826923179735412515419565500865043600869499097193 : Nat.Prime 1091803431492504846832486277706826923179735412515419565500865043600869499097193 := SixFactorPrimes.cert1091803431492504846832486277706826923179735412515419565500865043600869499097193
private theorem moPrime60570516193923733394771919567799250362468754686910132063656919221349712663458406709 : Nat.Prime 60570516193923733394771919567799250362468754686910132063656919221349712663458406709 := SixFactorPrimes.cert60570516193923733394771919567799250362468754686910132063656919221349712663458406709
private theorem moPrime12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 : Nat.Prime 12718179682051759246113497917737977179875491520861650592182943455796655781774368662329 := SixFactorPrimes.cert12718179682051759246113497917737977179875491520861650592182943455796655781774368662329
private theorem moPrime322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 : Nat.Prime 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 := SixFactorPrimes.cert322191336498946329196503049475322564558677154558189688098324958943433876457693205092709
private theorem moPrime3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 : Nat.Prime 3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353 := SixFactorPrimes.cert3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353
private theorem moPrime2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 : Nat.Prime 2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089 := SixFactorPrimes.cert2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089
private theorem moPrime253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 : Nat.Prime 253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169 := SixFactorPrimes.cert253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169
private theorem moPrime1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 : Nat.Prime 1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457 := SixFactorPrimes.cert1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457
private theorem moPrime1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 : Nat.Prime 1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489 := SixFactorPrimes.cert1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489
private theorem moPrime30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 : Nat.Prime 30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317 := SixFactorPrimes.cert30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317

namespace MO239499Range

private theorem noCongruence (d n b : ℕ) (hb : 0 < b) (hbdiv : b ∣ 2*d)
    (htable : ∀ x : Fin b, (x.val^2 + 3) % b ≠ 0) : ¬ 2*d ∣ n^2 + 3 := by
  intro hd
  have h := ((Nat.mod_modEq n b).pow 2).add_right 3
  exact htable ⟨n % b, Nat.mod_lt _ hb⟩
    (Eq.trans h (Nat.mod_eq_zero_of_dvd (hbdiv.trans hd)))

private theorem possible (d n : ℕ) (hl : 1118 < d) (hu : d ≤ 1202) (hm : d % 4 = 2)
    (hd : 2*d ∣ n^2+3) : d = 1142 ∨ d = 1154 ∨ d = 1158 ∨ d = 1178 ∨ d = 1194 ∨ d = 1202 := by
  set k := d / 4 with hk
  have hform : d = 4*k+2 := by omega
  have hlo : 280 ≤ k := by omega
  have hhi : k ≤ 300 := by omega
  interval_cases k
  · exact (noCongruence d n 11 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 563 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 5 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 9 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 569 (by decide) (by omega) (by decide +kernel) hd).elim
  · omega
  · exact (noCongruence d n 191 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 5 (by decide) (by omega) (by decide +kernel) hd).elim
  · omega
  · omega
  · exact (noCongruence d n 83 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 11 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 5 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 587 (by decide) (by omega) (by decide +kernel) hd).elim
  · omega
  · exact (noCongruence d n 197 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 593 (by decide) (by omega) (by decide +kernel) hd).elim
  · exact (noCongruence d n 5 (by decide) (by omega) (by decide +kernel) hd).elim
  · omega
  · exact (noCongruence d n 599 (by decide) (by omega) (by decide +kernel) hd).elim
  · omega

private theorem prime_mem {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (hf : ∀ r ∈ fs, r.Prime) (hd : p ∣ fs.prod) : p ∈ fs := by
  induction fs with
  | nil => simp [hp.ne_one] at hd
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · have hpr := hf r List.mem_cons_self
      exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le hpr hp.two_le).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hf s (List.mem_cons_of_mem _ hs)) h)

private theorem noSquare (d : ℕ) (fs : List ℕ) (hf : ∀ r ∈ fs, r.Prime)
    (hprod : fs.prod = 2^d+1)
    (hs : ∀ p ∈ fs, ∀ q ∈ fs, 73 < p → p ≤ q → (p*q-4).sqrt^2 ≠ p*q-4)
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpdiv : p ∣ 2^d+1)
    (hqdiv : q ∣ 2^d+1) (hbig : 73 < p) (hle : p ≤ q) : p*q ≠ 4+n^2 := by
  intro heq
  rw [← hprod] at hpdiv hqdiv
  have h := hs p (prime_mem hp fs hf hpdiv) q (prime_mem hq fs hf hqdiv) hbig hle
  have sq : p*q-4 = n^2 := by omega
  rw [sq, Nat.sqrt_eq'] at h
  exact h rfl

private def factors1142 : List ℕ :=
  [5,
   2384497,
   5536417,
   94600997,
   367032005101,
   386111803369,
   215346707765940143892464882933,
   253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169,
   1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489]
private theorem exclude1142 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1142+1) (hqdiv : q ∣ 2^1142+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1142 factors1142 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1142, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime2384497
  · exact moPrime5536417
  · exact moPrime94600997
  · exact moPrime367032005101
  · exact moPrime386111803369
  · exact moPrime215346707765940143892464882933
  · exact moPrime253263306823718328534960296664489739730363789045689446798361238855837488046770981119186018458963017842630605022713884169
  · exact moPrime1237759397860761078663675245265933946628311911155163607046752889205396325441722880875457480984852804684553922008074753076441560514465579828585775722489

private def factors1154 : List ℕ :=
  [5,
   2309,
   92936237,
   17473219453,
   307465524354077,
   13287439049014069,
   122931731283429211231592321,
   5994146517873302783552221009,
   31737398552447019976494669130549,
   34483237736454994688555469910052333,
   733682355979450871730022615216673064893,
   424542904202198496973482037228766792037254377244621,
   12718179682051759246113497917737977179875491520861650592182943455796655781774368662329]
private theorem exclude1154 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1154+1) (hqdiv : q ∣ 2^1154+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1154 factors1154 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1154, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime2309
  · exact moPrime92936237
  · exact moPrime17473219453
  · exact moPrime307465524354077
  · exact moPrime13287439049014069
  · exact moPrime122931731283429211231592321
  · exact moPrime5994146517873302783552221009
  · exact moPrime31737398552447019976494669130549
  · exact moPrime34483237736454994688555469910052333
  · exact moPrime733682355979450871730022615216673064893
  · exact moPrime424542904202198496973482037228766792037254377244621
  · exact moPrime12718179682051759246113497917737977179875491520861650592182943455796655781774368662329

private def factors1158 : List ℕ :=
  [5,
   13,
   773,
   3089,
   148997,
   222337,
   349717,
   14402030644704405877,
   635283689603233836449,
   378791300027089635677652285973,
   25564774360363212740382247547878573,
   58789629528482972976195862506127739755393,
   577604328152374586516377134797712142371222569427313,
   20989618019408157907994274197973390265429038950846690852797503637,
   34478559847008252667865105115632594885274778766245257481539946813]
private theorem exclude1158 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1158+1) (hqdiv : q ∣ 2^1158+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1158 factors1158 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1158, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime13
  · exact moPrime773
  · exact moPrime3089
  · exact moPrime148997
  · exact moPrime222337
  · exact moPrime349717
  · exact moPrime14402030644704405877
  · exact moPrime635283689603233836449
  · exact moPrime378791300027089635677652285973
  · exact moPrime25564774360363212740382247547878573
  · exact moPrime58789629528482972976195862506127739755393
  · exact moPrime577604328152374586516377134797712142371222569427313
  · exact moPrime20989618019408157907994274197973390265429038950846690852797503637
  · exact moPrime34478559847008252667865105115632594885274778766245257481539946813

private def factors1178 : List ℕ :=
  [5,
   229,
   457,
   2357,
   5581,
   8681,
   49477,
   384773,
   525313,
   4813309,
   83489573,
   257756820993233,
   422476522225569289589,
   1078194849524312993921613457,
   80053417704764542865180196315461,
   1091803431492504846832486277706826923179735412515419565500865043600869499097193,
   1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457]
private theorem exclude1178 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1178+1) (hqdiv : q ∣ 2^1178+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1178 factors1178 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1178, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime229
  · exact moPrime457
  · exact moPrime2357
  · exact moPrime5581
  · exact moPrime8681
  · exact moPrime49477
  · exact moPrime384773
  · exact moPrime525313
  · exact moPrime4813309
  · exact moPrime83489573
  · exact moPrime257756820993233
  · exact moPrime422476522225569289589
  · exact moPrime1078194849524312993921613457
  · exact moPrime80053417704764542865180196315461
  · exact moPrime1091803431492504846832486277706826923179735412515419565500865043600869499097193
  · exact moPrime1665848233888270660763535488533880852994717958934809971812961460599992396270372253562923636982401760249238137841826782165634289147641457

private def factors1194 : List ℕ :=
  [5,
   13,
   797,
   2389,
   11941,
   121789,
   1162957,
   2008309,
   120424453,
   244109159209,
   76554648784441,
   2099073106303095025303885460879717918033130293,
   1008116715344410461444141839610180239223178503751442552629,
   60570516193923733394771919567799250362468754686910132063656919221349712663458406709,
   2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089]
private theorem exclude1194 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1194+1) (hqdiv : q ∣ 2^1194+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1194 factors1194 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1194, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime13
  · exact moPrime797
  · exact moPrime2389
  · exact moPrime11941
  · exact moPrime121789
  · exact moPrime1162957
  · exact moPrime2008309
  · exact moPrime120424453
  · exact moPrime244109159209
  · exact moPrime76554648784441
  · exact moPrime2099073106303095025303885460879717918033130293
  · exact moPrime1008116715344410461444141839610180239223178503751442552629
  · exact moPrime60570516193923733394771919567799250362468754686910132063656919221349712663458406709
  · exact moPrime2218779067499582339067290978353010236951779059077095769276334837651692278800790251295975617420904006591344801089

private def factors1202 : List ℕ :=
  [5,
   7213,
   79333,
   685141,
   322191336498946329196503049475322564558677154558189688098324958943433876457693205092709,
   3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353,
   30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317]
private theorem exclude1202 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpdiv : p ∣ 2^1202+1) (hqdiv : q ∣ 2^1202+1) (hbig : 73 < p) (hle : p ≤ q) :
    p*q ≠ 4+n^2 := by
  apply noSquare 1202 factors1202 _ (by decide +kernel) (by decide +kernel) hp hq hpdiv hqdiv hbig hle
  intro r hr
  simp only [factors1202, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moPrime5
  · exact moPrime7213
  · exact moPrime79333
  · exact moPrime685141
  · exact moPrime322191336498946329196503049475322564558677154558189688098324958943433876457693205092709
  · exact moPrime3571063752373727959434120513220011301363863161567383982128636656862221716975343445451820353
  · exact moPrime30536802126397470318316621045380679320016710749437614138354427185498918609454632260850399771632099800837845162790869881604751486615387687799155939954438820560378888817317

end MO239499Range


open MO239499Range in
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1.H3 := by
  intro d hl hu hm p q hp hq hpdiv hqdiv hbig hle _ n _ hd
  rcases possible d n hl hu hm hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude1142 hp hq hpdiv hqdiv hbig hle
  · exact exclude1154 hp hq hpdiv hqdiv hbig hle
  · exact exclude1158 hp hq hpdiv hqdiv hbig hle
  · exact exclude1178 hp hq hpdiv hqdiv hbig hle
  · exact exclude1194 hp hq hpdiv hqdiv hbig hle
  · exact exclude1202 hp hq hpdiv hqdiv hbig hle
