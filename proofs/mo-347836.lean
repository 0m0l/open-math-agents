import OMAStatements.S_mo_347836
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Ring.GeomSum

/-!
# Noetherian extfree rings need not have finite representation type

Source: https://mathoverflow.net/questions/347836 (Question 3)
Statement: @deepqntm, https://github.com/lefttosolve2/open-math-agents/pull/185092
Proof and formalization of the counterexample: @Cameron-Lyons.

We use the classical family of skew Laurent V-domains studied by
B. L. Osofsky, On twisted polynomial rings, J. Algebra 18 (1971), 597–607,
and J. H. Cozzens, Twisted group rings and a problem of Faith,
https://doi.org/10.1017/S0004972700042817. No classification is assumed.

Take the union K of the fields of degree a power of two over F₂, and let
R = K[X,X⁻¹; Frob₂]. Bounded remainders over finite subfields show that
each nonzero element divides Xⁿ-1 for some positive n, on either side.
Periodic cyclic modules are injective by an additive difference equation
and Baer's criterion. Torsion-free finitely generated modules are free
by choosing a relation of least pivot width. This proves vanishing of all
positive self-Ext for finitely generated indecomposables. For every odd
prime p we construct a simple quotient with a generator of period p.
The odd prime is invariant under isomorphism, giving infinite type.
-/

namespace FrobeniusLaurent
open OMA.S_mo_347836
open CategoryTheory
noncomputable section
section

abbrev Ω := AlgebraicClosure (ZMod 2)

def AtLevel {F : Type} [Field F] [CharP F 2] (i : ℕ) (x : F) : Prop :=
  iterateFrobenius F 2 (2 ^ i) x = x

theorem AtLevel.mono {F : Type} [Field F] [CharP F 2] {i j : ℕ} {x : F}
    (h : AtLevel i x) (e : i ≤ j) : AtLevel j x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le e
  unfold AtLevel
  rw [pow_add, iterateFrobenius_mul_apply]
  exact Function.iterate_fixed h _

/-- The union of the subfields of degree a power of two. -/
def tower : Subfield Ω where
  carrier := {x | ∃ i, AtLevel i x}
  one_mem' := ⟨0, map_one _⟩
  zero_mem' := ⟨0, map_zero _⟩
  mul_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, ?_⟩
    unfold AtLevel
    rw [map_mul, hi.mono (le_max_left i j), hj.mono (le_max_right i j)]
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j, ?_⟩
    unfold AtLevel
    rw [map_add, hi.mono (le_max_left i j), hj.mono (le_max_right i j)]
  neg_mem' := by
    rintro x ⟨i, hi⟩
    exact ⟨i, (map_neg _ x).trans (congrArg Neg.neg hi)⟩
  inv_mem' := by
    rintro x ⟨i, hi⟩
    exact ⟨i, (map_inv₀ _ x).trans (congrArg Inv.inv hi)⟩

abbrev K := ↥tower

theorem has_level (x : K) : ∃ i, AtLevel i x := by
  obtain ⟨i, hi⟩ := x.property
  refine ⟨i, Subtype.ext ?_⟩
  change tower.subtype (iterateFrobenius K 2 (2 ^ i) x) = _
  rw [iterateFrobenius_def, map_pow]
  exact hi

def sigma : K ≃+* K := RingEquiv.ofBijective (frobenius K 2) (by
  refine ⟨frobenius_inj K 2, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := has_level x
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (2:ℕ)^i ≠ 0 by positivity)
  refine ⟨iterateFrobenius K 2 n x, ?_⟩
  unfold AtLevel at hi
  rw [hn, Nat.succ_eq_add_one, add_comm, iterateFrobenius_add_apply] at hi
  simpa only [iterateFrobenius_one] using hi)

end

section

open Polynomial

theorem levels_finite (i : ℕ) : Set.Finite {x : K | AtLevel i x} := by
  let p : Polynomial K := X ^ (2 ^ 2 ^ i) - X
  have h : 1 < (2 : ℕ) ^ 2 ^ i := Nat.one_lt_pow (by positivity) (by decide)
  have hd : p.natDegree = 2 ^ 2 ^ i := by
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X, natDegree_X_pow] using h
  have hn : p ≠ 0 := fun e => by rw [e, natDegree_zero] at hd; omega
  apply (finite_setOfPred_isRoot hn).subset
  intro x hx
  change p.IsRoot x
  simp only [p, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact hx

/-- Every positive power of Frobenius has an additive difference equal to one.
A root at level i belongs to level i + 1. -/
theorem shift_one (n : ℕ) (hn : n ≠ 0) :
    ∃ x : K, iterateFrobenius K 2 n x = x + 1 := by
  obtain ⟨i, m, ⟨k, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  let d := (2 : ℕ) ^ i
  let p : Polynomial Ω := X ^ (2 ^ d) - (X + C 1)
  have hp : p.degree ≠ 0 := by
    apply ne_of_gt
    rw [← natDegree_pos_iff_degree_pos]
    unfold p
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    · positivity
    · rw [natDegree_X_add_C, natDegree_X_pow]
      exact Nat.one_lt_pow (by unfold d; positivity) (by decide)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hp
  simp only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_C, sub_eq_zero] at hx
  have e : iterateFrobenius Ω 2 d x = x + 1 := hx
  have h : AtLevel (i+1) x := by
    unfold AtLevel
    rw [pow_succ, mul_two, iterateFrobenius_add_apply]
    change iterateFrobenius Ω 2 d (iterateFrobenius Ω 2 d x) = x
    rw [e, map_add, map_one, e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  refine ⟨⟨x, i+1, h⟩, Subtype.ext ?_⟩
  change tower.subtype (iterateFrobenius K 2 _ _) = x + 1
  rw [RingHom.map_iterateFrobenius]
  change iterateFrobenius Ω 2 (2 ^ i * (2 * k + 1)) x = x + 1
  rw [mul_add, mul_one, ← mul_assoc, ← pow_succ, add_comm,
    iterateFrobenius_add_apply, iterateFrobenius_mul_apply, Function.iterate_fixed h]
  exact e

def twist (i : ℤ) : RingAut K := (sigma : RingAut K) ^ i

theorem twist_add (i j : ℤ) (a : K) :
    twist (i+j) a = twist i (twist j a) := by
  unfold twist
  rw [zpow_add]
  rfl

@[simp] theorem twist_zero (a : K) : twist 0 a = a := by
  unfold twist
  rw [zpow_zero]
  rfl

theorem twist_nat (n : ℕ) (a : K) : twist n a = iterateFrobenius K 2 n a := by
  induction n with
  | zero => rw [Nat.cast_zero, twist_zero, iterateFrobenius_zero_apply]
  | succ n h =>
    rw [Nat.cast_succ, add_comm, twist_add, h, add_comm,
      iterateFrobenius_add_apply, iterateFrobenius_one]
    unfold twist
    rw [zpow_one]
    rfl

theorem AtLevel.tw {i : ℕ} {a : K} (h : AtLevel i a) (j : ℤ) : AtLevel i (twist j a) := by
  unfold AtLevel at *
  rw [← twist_nat] at h ⊢
  rw [← twist_add, add_comm, twist_add, h]

theorem AtLevel.divided {i : ℕ} {a b : K} (ha : AtLevel i a) (hb : AtLevel i b) :
    AtLevel i (a / b) := by
  unfold AtLevel at *
  rw [map_div₀, ha, hb]

end

section

abbrev G := Multiplicative ℤ

def act : G →* RingAut K :=
  MonoidHom.mk' (fun g => twist g.toAdd)
    (fun g h => zpow_add (sigma : RingAut K) g.toAdd h.toAdd)

instance : MulSemiringAction G K := MulSemiringAction.compHom K act

/-- Write coefficients on the left, with X a = σ(a) X. -/
abbrev R := SkewMonoidAlgebra K G

def mon (i : ℤ) (x : K) : R := SkewMonoidAlgebra.single (Multiplicative.ofAdd i) x
def cf (a : R) (i : ℤ) : K := a.coeff (Multiplicative.ofAdd i)
def T : R := mon 1 1

theorem ext_cf {a b : R} (h : ∀ i, cf a i = cf b i) : a = b :=
  SkewMonoidAlgebra.ext (fun i => h i.toAdd)

@[simp] theorem cf_zero (i : ℤ) : cf 0 i = 0 := rfl

theorem cf_mon (i j : ℤ) (x : K) : cf (mon i x) j = if i = j then x else 0 := by
  unfold mon cf
  rw [SkewMonoidAlgebra.coeff_single_apply]
  split_ifs with e f f
  · rfl
  · exact (f (congrArg Multiplicative.toAdd e)).elim
  · exact (e (congrArg Multiplicative.ofAdd f)).elim
  · rfl

@[simp] theorem cf_add (a b : R) (i : ℤ) : cf (a+b) i = cf a i + cf b i := by
  rw [cf, SkewMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
@[simp] theorem cf_sub (a b : R) (i : ℤ) : cf (a-b) i = cf a i - cf b i := by
  rw [cf, SkewMonoidAlgebra.coeff_sub, Finsupp.sub_apply]; rfl

theorem cf_left (a : R) (i : ℤ) (x : K) (j : ℤ) :
    cf (mon i x * a) j = x * twist i (cf a (j-i)) := by
  unfold mon cf
  rw [SkewMonoidAlgebra.coeff_single_mul, sub_eq_neg_add]
  rfl

theorem cf_right (a : R) (i : ℤ) (x : K) (j : ℤ) :
    cf (a * mon i x) j = cf a (j-i) * twist (j-i) x := by
  unfold mon cf
  rw [SkewMonoidAlgebra.coeff_mul_single, sub_eq_add_neg]
  rfl

theorem mon_mul (i j : ℤ) (x y : K) :
    mon i x * mon j y = mon (i+j) (x * twist i y) := by
  unfold mon
  rw [SkewMonoidAlgebra.single_mul_single]
  rfl

theorem Tpow (n : ℕ) : T ^ n = mon n 1 := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ n ih => rw [pow_succ, ih, T, mon_mul, map_one, mul_one, Nat.cast_succ]

def Fixed (a : R) (i : ℕ) : Prop := ∀ j, AtLevel i (cf a j)

theorem Fixed.mono {a : R} {i j : ℕ} (h : Fixed a i) (e : i ≤ j) :
    Fixed a j := fun n => (h n).mono e

theorem fixed_mon {i : ℕ} {x : K} (h : AtLevel i x) (j : ℤ) : Fixed (mon j x) i := by
  intro n
  rw [cf_mon]
  split
  · exact h
  · exact map_zero _

theorem fixed_both (a b : R) : ∃ i, Fixed a i ∧ Fixed b i := by
  suffices ex : ∀ f : R, ∃ i, Fixed f i by
    obtain ⟨i, hi⟩ := ex a
    obtain ⟨j, hj⟩ := ex b
    exact ⟨max i j, hi.mono (le_max_left ..), hj.mono (le_max_right ..)⟩
  intro f
  induction f using SkewMonoidAlgebra.induction_on with
  | zero => exact ⟨0, fun _ => map_zero _⟩
  | single g x =>
    obtain ⟨i, hi⟩ := has_level x
    exact ⟨i, fixed_mon hi g.toAdd⟩
  | add f g ih jh =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := jh
    refine ⟨max i j, fun n => ?_⟩
    unfold AtLevel
    rw [cf_add, map_add, (hi n).mono (le_max_left i j), (hj n).mono (le_max_right i j)]

theorem Fixed.comm {a : R} {i : ℕ} (h : Fixed a i) :
    T ^ (2 ^ i : ℕ) * a = a * T ^ (2 ^ i : ℕ) := by
  rw [Tpow]
  apply ext_cf
  intro j
  rw [cf_left, cf_right, map_one, mul_one, one_mul, twist_nat]
  exact h _

end

section

def Band (a : R) (l r : ℤ) : Prop := ∀ j, cf a j ≠ 0 → l ≤ j ∧ j ≤ r

theorem endpoints (a : R) (ha : a ≠ 0) :
    ∃ l r, Band a l r ∧ cf a l ≠ 0 ∧ cf a r ≠ 0 := by
  let s := a.support.image Multiplicative.toAdd
  have hs (j : ℤ) : j ∈ s ↔ cf a j ≠ 0 := by
    constructor
    · intro h
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp h
      exact SkewMonoidAlgebra.mem_support_iff.mp hg
    · intro h
      exact Finset.mem_image.mpr ⟨Multiplicative.ofAdd j, SkewMonoidAlgebra.mem_support_iff.mpr h, rfl⟩
  have h : s.Nonempty := by
    by_contra e
    apply ha
    apply ext_cf
    intro j
    exact of_not_not (fun hn => e ⟨j, (hs j).mpr hn⟩)
  exact ⟨s.min' h, s.max' h, fun j hj =>
    ⟨s.min'_le j ((hs j).mpr hj), s.le_max' j ((hs j).mpr hj)⟩,
    (hs _).mp (s.min'_mem h), (hs _).mp (s.max'_mem h)⟩

theorem bounded (a : R) : ∃ n : ℕ, ∃ l : ℤ, Band a l (l+n) := by
  by_cases ha : a = 0
  · subst a; exact ⟨0, 0, fun _ h => (h rfl).elim⟩
  obtain ⟨l, r, h, hl, _⟩ := endpoints a ha
  refine ⟨(r-l).toNat, l, ?_⟩
  have := h l hl
  convert h using 1
  omega

open Classical in
def width (a : R) : ℕ := Nat.find (bounded a)

theorem bounds (a : R) (ha : a ≠ 0) :
    ∃ l : ℤ, Band a l (l + width a) ∧ cf a l ≠ 0 ∧ cf a (l + width a) ≠ 0 := by
  classical
  obtain ⟨l, r, h, hl, hr⟩ := endpoints a ha
  have el := h l hl
  have le : width a ≤ (r-l).toNat := by
    apply Nat.find_min' (bounded a)
    exact ⟨l, by convert h using 1; omega⟩
  obtain ⟨k, hk⟩ := show ∃ k : ℤ, Band a k (k + width a) from Nat.find_spec (bounded a)
  have hkl := hk l hl
  have hkr := hk r hr
  exact ⟨l, by rw [show l + (width a : ℤ) = r by omega]; exact h,
    hl, by rw [show l + (width a : ℤ) = r by omega]; exact hr⟩

theorem Band.narrow {a b : R} {l : ℤ} (h : Band a l (l + width b - 1)) (ha : a ≠ 0) :
    width a < width b := by
  obtain ⟨k, _, h₁, h₂⟩ := bounds a ha
  have := h k h₁
  have := h _ h₂
  omega

theorem Band.zero {a : R} {l r : ℤ} (h : Band a l r) (j : ℤ)
    (e : j < l ∨ r < j) : cf a j = 0 := by
  by_contra hj
  have := h j hj
  omega

end

section

/-- Both division algorithms use the same interval of exponents. -/
def side (right : Bool) (b q : R) : R := if right then b * q else q * b

theorem side_add (d : Bool) (b q z : R) :
    side d b (q+z) = side d b q + side d b z := by
  cases d <;> simp [side, add_mul, mul_add]

theorem reduce_top {b a : R} {j : ℕ} {l h : ℤ} (d : Bool)
    (h₁ : Fixed b j) (h₂ : Fixed a j) (hb : Band b l h) (hc : cf b h ≠ 0) (k : ℤ) :
    ∃ q : R, Fixed (side d b q) j ∧ Band (side d b q) (l + (k-h)) k ∧
      cf (side d b q) k = cf a k := by
  have prod {x y : K} (hx : AtLevel j x) (hy : AtLevel j y) : AtLevel j (x*y) := by
    unfold AtLevel at *
    rw [map_mul, hx, hy]
  cases d with
  | false =>
    let c := cf a k / twist (k-h) (cf b h)
    have hc' : AtLevel j c := (h₂ k).divided ((h₁ h).tw _)
    refine ⟨mon (k-h) c, ?_, ?_, ?_⟩
    · intro i
      rw [show side false b (mon (k-h) c) = mon (k-h) c * b from rfl, cf_left]
      exact prod hc' ((h₁ _).tw _)
    · intro i hi
      by_contra he
      have hz := hb.zero (i-(k-h)) (by omega)
      exact hi (by simp [side, cf_left, hz])
    · simp only [side, Bool.false_eq_true, if_false, cf_left, sub_sub_cancel, c]
      exact div_mul_cancel₀ _ ((map_ne_zero _).mpr hc)
  | true =>
    let c := twist (-h) (cf a k / cf b h)
    have hc' : AtLevel j c := ((h₂ k).divided (h₁ h)).tw _
    refine ⟨mon (k-h) c, ?_, ?_, ?_⟩
    · intro i
      change AtLevel j (cf (b * mon (k-h) c) i)
      rw [cf_right]
      exact prod (h₁ _) (hc'.tw _)
    · intro i hi
      by_contra he
      have hz := hb.zero (i-(k-h)) (by omega)
      exact hi (by simp [side, cf_right, hz])
    · change cf (b * mon (k-h) c) k = _
      rw [cf_right, sub_sub_cancel, show twist h c = cf a k / cf b h by
        unfold c
        rw [← twist_add, add_neg_cancel, twist_zero]]
      exact mul_div_cancel₀ _ hc

/-- Remainders lie in a prescribed interval and stay in the same finite subfield. -/
theorem division (d : Bool) {b : R} (hb : b ≠ 0) {j : ℕ} (fb : Fixed b j)
    (m : ℤ) (n : ℕ) (a : R) (fa : Fixed a j) (ba : Band a m (m + n - 1)) :
    ∃ q r, a = side d b q + r ∧ Fixed r j ∧ Band r m (m + width b - 1) := by
  induction n generalizing a with
  | zero =>
    exact ⟨0, a, by simp [side], fa, fun i hi => by have := ba i hi; omega⟩
  | succ n ih =>
    by_cases he : n < width b
    · exact ⟨0, a, by simp [side], fa, fun i hi => by have := ba i hi; omega⟩
    obtain ⟨l, h, _, hc⟩ := bounds b hb
    obtain ⟨q, fq, bq, cq⟩ := reduce_top d fb fa h hc (m+n)
    have ff : Fixed (a - side d b q) j := by
      intro i
      unfold AtLevel
      rw [cf_sub, map_sub, fa i, fq i]
    have bb : Band (a - side d b q) m (m + n - 1) := by
      intro i hi
      rw [cf_sub, sub_ne_zero] at hi
      by_contra e
      by_cases htop : i = m + n
      · exact hi (htop ▸ cq.symm)
      exact hi ((ba.zero i (by omega)).trans (bq.zero i (by omega)).symm)
    obtain ⟨q', r, eq, fr, br⟩ := ih _ ff bb
    exact ⟨q'+q, r, by rw [side_add, add_right_comm, ← eq, sub_add_cancel], fr, br⟩

theorem euclid (d : Bool) (a b : R) (hb : b ≠ 0) :
    ∃ q r, a = side d b q + r ∧ (r = 0 ∨ width r < width b) := by
  obtain ⟨i, fa, fb⟩ := fixed_both a b
  obtain ⟨n, m, h⟩ := bounded a
  obtain ⟨q, r, e, _, br⟩ := division d hb fb m (n+1) a fa (by convert h using 1; omega)
  exact ⟨q, r, e, or_iff_not_imp_left.mpr br.narrow⟩

end

section

/-- The usual least-remainder proof applies on either side. -/
theorem principal {S : Type} [Ring S] (w : S → ℕ)
    (div : ∀ a b : S, b ≠ 0 → ∃ q r, a = q*b + r ∧ (r = 0 ∨ w r < w b))
    (I : Ideal S) : ∃ b : S, I = Ideal.span {b} := by
  classical
  by_cases h : ∃ n : ℕ, ∃ b ∈ I, b ≠ 0 ∧ w b = n
  · obtain ⟨b, hb, hn, he⟩ := Nat.find_spec h
    refine ⟨b, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)⟩
    intro a ha
    obtain ⟨q, r, eq, hr⟩ := div a b hn
    have hm : r ∈ I := by
      rw [show r = a - q*b by rw [eq, add_sub_cancel_left]]
      exact I.sub_mem ha (I.mul_mem_left _ hb)
    rcases hr with hz | hs
    · exact Ideal.mem_span_singleton'.mpr ⟨q, by rw [eq, hz, add_zero]⟩
    · by_cases h₀ : r = 0
      · exact Ideal.mem_span_singleton'.mpr ⟨q, by rw [eq, h₀, add_zero]⟩
      have : Nat.find h ≤ w r := Nat.find_min' h ⟨r, hm, h₀, rfl⟩
      omega
  · refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_eq_bot.mpr rfl]
    exact eq_bot_iff.mpr (fun a ha => by
      change a = 0
      by_contra hn
      exact h ⟨w a, a, ha, hn, rfl⟩)

theorem leftPID : ∀ I : Ideal R, ∃ b : R, I = Ideal.span {b} :=
  principal width (euclid false)

theorem leftNoetherian : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨b, rfl⟩ := leftPID I
  exact Submodule.fg_span_singleton _

theorem rightNoetherian : IsNoetherianRing Rᵐᵒᵖ := by
  have div (a b : Rᵐᵒᵖ) (hb : b ≠ 0) :
      ∃ q r, a = q*b+r ∧ (r = 0 ∨ width r.unop < width b.unop) := by
    obtain ⟨q, r, h, hr⟩ := euclid true a.unop b.unop (by simpa using hb)
    refine ⟨.op q, .op r, ?_, hr.imp_left (by simp)⟩
    exact MulOpposite.unop_injective h
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain ⟨b, rfl⟩ := principal (fun a : Rᵐᵒᵖ => width a.unop) div I
  exact Submodule.fg_span_singleton _

end

section

theorem side_sub (d : Bool) (b q z : R) :
    side d b (q-z) = side d b q - side d b z := by
  cases d <;> simp [side, sub_mul, mul_sub]

theorem side_assoc (d : Bool) (b q z : R) :
    side d b (side d q z) = side d (side d b q) z := by
  cases d <;> simp [side, mul_assoc]

theorem side_shift (d : Bool) (n m : ℕ) :
    side d (T ^ n) (mon (-(m:ℤ)) 1) = mon ((n:ℤ) - m) 1 := by
  cases d <;> simp [Tpow, side, mon_mul, sub_eq_add_neg, add_comm]

/-- Each nonzero element divides a difference X^n - 1 on either chosen side. -/
theorem multiple (d : Bool) (b : R) (hb : b ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ q, T ^ n - 1 = side d b q := by
  classical
  obtain ⟨j, fb, _⟩ := fixed_both b b
  have div (n : ℕ) : ∃ q r, T ^ n = side d b q + r ∧ Fixed r j ∧
      Band r 0 (0 + width b - 1) := by
    apply division d hb fb 0 (n+1)
    · rw [Tpow]
      exact fixed_mon (map_one _) _
    · intro i hi
      rw [Tpow, cf_mon] at hi
      split at hi
      · omega
      · contradiction
  choose q r er fr br using div
  let S := Set.Icc (0:ℤ) (0 + width b - 1)
  let F := {x : K | AtLevel j x}
  let : Fintype S := (Set.finite_Icc _ _).fintype
  let : Fintype F := (levels_finite j).fintype
  let f : ℕ → S → F := fun n i => ⟨cf (r n) i, fr n i⟩
  obtain ⟨m, n, hmn, hm⟩ : ∃ m n, m < n ∧ f n = f m := by
    obtain ⟨m, n, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne h with h' | h'
    · exact ⟨m, n, h', e.symm⟩
    · exact ⟨n, m, h', e⟩
  have eq : r n = r m := by
    apply ext_cf
    intro i
    by_cases hi : i ∈ S
    · exact congrArg Subtype.val (congrFun hm ⟨i, hi⟩)
    · change ¬ (0 ≤ i ∧ i ≤ 0 + (width b : ℤ) - 1) at hi
      rw [(br n).zero i (by omega), (br m).zero i (by omega)]
  have ep : T ^ n - T ^ m = side d b (q n - q m) := by
    rw [er n, er m, eq, add_sub_add_right_eq_sub, side_sub]
  refine ⟨n-m, by omega, side d (q n - q m) (mon (-(m:ℤ)) 1), ?_⟩
  have e (a y z : R) : side d (a-y) z = side d a z - side d y z := by
    cases d <;> simp [side, sub_mul, mul_sub]
  rw [side_assoc, ← ep, e, side_shift, side_shift, sub_self, Tpow, Nat.cast_sub hmn.le]
  rfl

end

section

variable {M : Type} [AddCommGroup M] [Module R M]

def Returns (x : M) : Prop := ∃ n : ℕ, 0 < n ∧ T ^ n • x = x

theorem return_mul {x : M} {m : ℕ} (h : T ^ m • x = x) (n : ℕ) :
    T ^ (m*n) • x = x := by
  rw [pow_mul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, h, ih]

theorem from_relation {x : M} {a : R} (ha : a ≠ 0) (h : a • x = 0) : Returns x := by
  obtain ⟨n, hn, q, e⟩ := multiple false a ha
  refine ⟨n, hn, sub_eq_zero.mp ?_⟩
  have he : (T ^ n - 1) • x = 0 := by
    rw [e]
    change (q*a) • x = 0
    rw [mul_smul, h, smul_zero]
  rwa [sub_smul, one_smul] at he

/-- Passing to a multiple adds only a power of two to the period. -/
theorem orbit_bound {x : M} {m : ℕ} (h : T ^ m • x = x) (a : R) :
    ∃ i : ℕ, T ^ (m * 2 ^ i) • (a • x) = a • x := by
  obtain ⟨i, hf, _⟩ := fixed_both a a
  have hc : Commute (T ^ (m * 2 ^ i)) a := by
    rw [mul_comm m, pow_mul]
    exact (show Commute (T ^ (2 ^ i : ℕ)) a from hf.comm).pow_left m
  exact ⟨i, by rw [← mul_smul, hc.eq, mul_smul, return_mul h]⟩

theorem Returns.smul {x : M} (h : Returns x) (a : R) : Returns (a • x) := by
  obtain ⟨m, hm, he⟩ := h
  obtain ⟨i, hi⟩ := orbit_bound he a
  exact ⟨m * 2 ^ i, by positivity, hi⟩

theorem difference_surj {x : M} {m : ℕ} (hm : 0 < m) (h : T ^ m • x = x) :
    ∃ y : M, (T ^ m - 1) • y = x := by
  obtain ⟨c, hc⟩ := shift_one m hm.ne'
  have eq : T ^ m * mon 0 c = mon 0 (c+1) * T ^ m := by
    rw [Tpow, mon_mul, mon_mul, zero_add, add_zero, one_mul, map_one, mul_one, twist_nat, hc]
  have hs : mon 0 (c+1) = mon 0 c + 1 :=
    SkewMonoidAlgebra.single_add _ _ _
  refine ⟨mon 0 c • x, ?_⟩
  rw [sub_smul, one_smul, ← mul_smul, eq, mul_smul, h, hs, add_smul, one_smul,
    add_sub_cancel_left]

theorem Returns.divisible {x : M} (h : Returns x) (b : R) (hb : b ≠ 0) :
    ∃ z : M, b • z = x := by
  obtain ⟨m, hm, hx⟩ := h
  obtain ⟨n, hn, q, he⟩ := multiple true b hb
  change T ^ n - 1 = b * q at he
  obtain ⟨y, hy⟩ := difference_surj (by exact Nat.mul_pos hm hn) (return_mul hx n)
  refine ⟨(q * ∑ i ∈ Finset.range m, (T ^ n) ^ i) • y, ?_⟩
  rw [← mul_smul, ← mul_assoc, ← he, mul_geom_sum, ← pow_mul, mul_comm n m, hy]

theorem injective_returns (h : ∀ x : M, Returns x) : Module.Injective R M := by
  apply Module.Baer.injective
  intro I f
  obtain ⟨b, rfl⟩ := leftPID I
  let u : Ideal.span ({b} : Set R) := ⟨b, Ideal.subset_span (Set.mem_singleton _)⟩
  have aux : ∃ z : M, b • z = f u := by
    by_cases hb : b = 0
    · have hu : u = 0 := Subtype.ext hb
      exact ⟨0, by rw [hu, smul_zero, map_zero]⟩
    exact (h _).divisible b hb
  obtain ⟨z, hz⟩ := aux
  refine ⟨LinearMap.toSpanSingleton R M z, ?_⟩
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [LinearMap.toSpanSingleton_apply, mul_smul, hz, ← map_smul]
  rfl

theorem injective_of_torsion (hi : IsIndecomposable R M) {x : M}
    (hx : x ≠ 0) (h : Returns x) : Module.Injective R M := by
  let P := Submodule.span R {x}
  have all : ∀ y : P, Returns y := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨n, hn, he⟩ := h.smul a
    exact ⟨n, hn, Subtype.ext he⟩
  have : Module.Injective R P := injective_returns all
  obtain ⟨f, hf⟩ := Module.Injective.out (R := R) (Q := ↥P)
    (X := ↥P) (Y := M) P.subtype P.subtype_injective LinearMap.id
  have ht : P = ⊤ := by
    have hc : IsCompl P (LinearMap.ker f) := LinearMap.isCompl_of_proj hf
    rcases hi.2 P _ hc with e | e
    · exact (hx (Submodule.span_singleton_eq_bot.mp e)).elim
    · simpa [e] using hc.sup_eq_top
  apply injective_returns
  intro y
  obtain ⟨n, hn, he⟩ := all ⟨y, by rw [ht]; trivial⟩
  exact ⟨n, hn, congrArg Subtype.val he⟩

end

section

variable {M : Type} [AddCommGroup M] [Module R M]

def Generates {n : ℕ} (v : Fin n → M) : Prop :=
  Submodule.span R (Set.range v) = ⊤

theorem shorter {n : ℕ} {v : Fin n → M} (h : Generates v) (i : Fin n)
    (hi : v i = 0) : ∃ k < n, ∃ w : Fin k → M, Generates w := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine ⟨n, Nat.lt_succ_self _, v ∘ i.succAbove, eq_top_iff.mpr ?_⟩
    unfold Generates at h
    rw [← h, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases e : j = i
    · rw [e, hi]
      exact Submodule.zero_mem _
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq e
      exact Submodule.subset_span ⟨k, by simp [hk]⟩

/-- Pivot on a relation coefficient. Divide all other coefficients on the
right and absorb the quotients into one new generator. -/
theorem pivot {n : ℕ} (v : Fin n → M) (hv : Generates v) (a : Fin n → R)
    (h : (∑ j, a j • v j) = 0) (i : Fin n) (hi : a i ≠ 0) :
    ∃ (w : Fin n → M) (b : Fin n → R), Generates w ∧ (∑ j, b j • w j) = 0 ∧
      b i = a i ∧ ∀ j ≠ i, b j = 0 ∨ width (b j) < width (a i) := by
  have aux (j : Fin n) : ∃ q r, a j = a i * q + r ∧ (r = 0 ∨ width r < width (a i)) :=
    euclid true (a j) (a i) hi
  choose q r eq er using aux
  let s := Finset.univ.erase i
  let y := ∑ j ∈ s, q j • v j
  let w := Function.update v i (v i + y)
  let b := Function.update r i (a i)
  have hw : w i = v i + y := Function.update_self ..
  have hb : b i = a i := Function.update_self ..
  have hw' (j : Fin n) (hj : j ≠ i) : w j = v j := Function.update_of_ne hj _ _
  have hb' (j : Fin n) (hj : j ≠ i) : b j = r j := Function.update_of_ne hj _ _
  refine ⟨w, b, ?_, ?_, hb, fun j hj => by rw [hb' j hj]; exact er j⟩
  · apply eq_top_iff.mpr
    unfold Generates at hv
    rw [← hv, Submodule.span_le]
    let W := Submodule.span R (Set.range w)
    have mem (j : Fin n) : w j ∈ W := Submodule.subset_span (Set.mem_range_self j)
    have rest (j : Fin n) (hj : j ≠ i) : v j ∈ W := hw' j hj ▸ mem j
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      have hy : y ∈ W := W.sum_mem (fun k hk =>
        W.smul_mem _ (rest k (Finset.mem_erase.mp hk).1))
      rw [show v i = w i - y by rw [hw, add_sub_cancel_right]]
      exact W.sub_mem (mem _) hy
    · exact rest j hj
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h ⊢
    rw [hb, hw, smul_add, add_assoc]
    suffices hh : a i • y + (∑ j ∈ s, b j • w j) = ∑ j ∈ s, a j • v j by
      exact (congrArg (a i • v i + ·) hh).trans h
    unfold y
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    rw [hw' j hn, hb' j hn, ← mul_smul, ← add_smul, ← eq j]

/-- A finitely generated module without torsion is free. -/
theorem free_of_regular [Module.Finite R M]
    (reg : ∀ (a : R) (x : M), a ≠ 0 → a • x = 0 → x = 0) : Module.Free R M := by
  classical
  have ex : ∃ n : ℕ, ∃ v : Fin n → M, Generates v := Module.Finite.exists_fin (R := R) (M := M)
  let n := Nat.find ex
  obtain ⟨v, hv⟩ := show ∃ v : Fin n → M, Generates v from Nat.find_spec ex
  suffices lin : LinearIndependent R v from Module.Free.of_basis (Module.Basis.mk lin (le_of_eq hv.symm))
  rw [Fintype.linearIndependent_iff]
  intro a hz i
  by_contra hi
  have ep : ∃ d : ℕ, ∃ (u : Fin n → M) (c : Fin n → R) (k : Fin n),
      Generates u ∧ (∑ j, c j • u j) = 0 ∧ c k ≠ 0 ∧ width (c k) = d :=
    ⟨_, v, a, i, hv, hz, hi, rfl⟩
  obtain ⟨u, c, k, hu, h, hk, hw⟩ := Nat.find_spec ep
  obtain ⟨w, b, hg, he, hb, he'⟩ := pivot u hu c h k hk
  have r : ∀ j ≠ k, b j = 0 := by
    intro j hj
    by_contra hj'
    have le := Nat.find_min' ep (m := width (b j)) ⟨w, b, j, hg, he, hj', rfl⟩
    exact (not_lt_of_ge le) (hw ▸ (he' j hj).resolve_left hj')
  have z : w k = 0 := by
    apply reg (c k) _ hk
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [r j hj]; exact zero_smul R (w j))
      (fun hn => (hn (Finset.mem_univ k)).elim), hb] at he
    exact he
  obtain ⟨d, hd, h'⟩ := shorter hg k z
  exact (not_le_of_gt hd) (Nat.find_min' ex h')

theorem extFree : ExtFree R := by
  intro M hM h i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  by_cases ht : ∃ x : M, x ≠ 0 ∧ Returns x
  · obtain ⟨x, hx, he⟩ := ht
    have inj := injective_of_torsion h hx he
    have : Injective M := Module.injective_object_of_injective_module R M
    exact Abelian.Ext.subsingleton_of_injective M M n
  · have : Module.Free R M := free_of_regular (by
      intro a x ha hx
      by_contra hn
      exact ht ⟨x, hn, from_relation ha hx⟩)
    have : Module.Projective R M := Module.Projective.of_free
    exact Abelian.Ext.subsingleton_of_projective M M n

end

section

def geometric (p : ℕ) : R := ∑ i ∈ Finset.range p, T ^ i

theorem geometric_proper (p : ℕ) (hp : 1 < p) :
    Ideal.span ({geometric p} : Set R) ≠ ⊤ := by
  intro top
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp top)
  have hn : b ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hb
    exact zero_ne_one hb
  have eq : b * T ^ p - b = T - 1 := by
    have he : geometric p * (T - 1) = T ^ p - 1 := geom_sum_mul T p
    calc
      b * T ^ p - b = b * (T ^ p - 1) := by rw [mul_sub, mul_one]
      _ = T - 1 := by rw [← he, ← mul_assoc, hb, one_mul]
  have point (i : ℤ) : cf b (i-p) - cf b i =
      (if 1 = i then 1 else 0) - (if 0 = i then 1 else 0) := by
    have e := congrArg (fun z => cf z i) eq
    change cf (b * T ^ p - b) i = cf (T - 1) i at e
    rw [cf_sub, Tpow, cf_right, map_one, mul_one, cf_sub, T,
      show (1:R) = mon 0 1 from rfl, cf_mon, cf_mon] at e
    exact e
  obtain ⟨l, r, h, hl, hr⟩ := endpoints b hn
  have lr := h l hl
  have el := point l
  rw [h.zero (l-p) (by omega)] at el
  have nz : 0 ≤ l := by
    by_contra e
    rw [if_neg (by omega), if_neg (by omega), sub_zero] at el
    exact hl (sub_eq_zero.mp el).symm
  have er := point (r+p)
  rw [add_sub_cancel_right, h.zero (r+p) (by omega), if_neg (by omega),
    if_neg (by omega), sub_zero, sub_zero] at er
  exact hr er

variable {M : Type} [AddCommGroup M] [Module R M]

theorem geometric_period {p : ℕ} (hp : Odd p) (x : M) (hx : x ≠ 0)
    (h : geometric p • x = 0) : T ^ p • x = x ∧ T • x ≠ x := by
  constructor
  · have e : (T ^ p - 1) • x = 0 := by
      rw [← mul_geom_sum]
      change ((T - 1) * geometric p) • x = 0
      rw [mul_smul, h, smul_zero]
    rwa [sub_smul, one_smul, sub_eq_zero] at e
  · intro e
    have hpowers (i : ℕ) : T ^ i • x = x := by
      simpa only [one_mul] using return_mul (m := 1) (x := x) (by rwa [pow_one]) i
    have one : (1 : R) + 1 = 0 := by
      change mon 0 1 + mon 0 1 = 0
      unfold mon
      rw [← SkewMonoidAlgebra.single_add, CharTwo.add_self_eq_zero, SkewMonoidAlgebra.single_zero]
    have twice : (2 : ℕ) • x = 0 := by
      rw [two_smul, ← one_smul R x, ← add_smul, one]
      exact zero_smul R x
    unfold geometric at h
    rw [Finset.sum_smul] at h
    simp only [hpowers, Finset.sum_const, Finset.card_range] at h
    obtain ⟨j, rfl⟩ := hp
    rw [add_smul, mul_comm 2, mul_smul, twice, smul_zero, zero_add, one_smul] at h
    exact hx h

def Witness (p : ℕ) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∃ x : M, T ^ p • x = x ∧ T • x ≠ x ∧ ∀ y : M, ∃ a : R, a • x = y

/-- A maximal left ideal containing the prime geometric sum gives a cyclic
simple module with a generator of precisely the required period. -/
theorem prime_module {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ M : ModuleCat.{0} R, Module.Finite R M ∧ IsIndecomposable R M ∧ Witness p M := by
  obtain ⟨I, hi, hle⟩ := Ideal.exists_le_maximal _ (geometric_proper p hp.one_lt)
  have co := Ideal.isMaximal_def.mp hi
  have : IsSimpleModule R (R ⧸ I) := isSimpleModule_iff_isCoatom.mpr co
  have ord := (isSimpleModule_iff R (R ⧸ I)).mp this
  refine ⟨ModuleCat.of R (R ⧸ I), inferInstance, ⟨IsSimpleModule.nontrivial R (R ⧸ I), ?_⟩, ?_⟩
  · intro A B h
    rcases eq_bot_or_eq_top A with e | e
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using h.inf_eq_bot)
  · let x := I.mkQ 1
    have hx : x ≠ 0 := by
      intro h
      exact co.1 ((Ideal.eq_top_iff_one I).mpr ((Submodule.Quotient.mk_eq_zero I).mp h))
    have hg : geometric p • x = 0 := by
      unfold x
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hle (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨he, hn⟩ := geometric_period (hp.odd_of_ne_two h2) x hx hg
    refine ⟨x, he, hn, ?_⟩
    intro y
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective I y
    exact ⟨a, by change a • I.mkQ 1 = I.mkQ a; rw [← map_smul, smul_eq_mul, mul_one]⟩

end

section

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

theorem Witness.map {p : ℕ} (w : Witness p M) (e : M ≃ₗ[R] N) :
    Witness p N := by
  obtain ⟨x, hx, hn, hg⟩ := w
  refine ⟨e x, by rw [← map_smul, hx], ?_, ?_⟩
  · rw [← map_smul]
    exact fun h => hn (e.injective h)
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := hg z
    exact ⟨a, (map_smul e a x).symm⟩

theorem unique_prime {p q : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hq : q.Prime)
    (wp : Witness p M) (wq : Witness q M) : p = q := by
  obtain ⟨x, hx, hn, _⟩ := wp
  obtain ⟨y, hy, _, hg⟩ := wq
  obtain ⟨a, ha⟩ := hg x
  obtain ⟨i, hi⟩ := orbit_bound hy a
  rw [ha] at hi
  let f : M → M := (T • ·)
  have it (n : ℕ) : f^[n] x = T ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
  have hp' : Function.IsPeriodicPt f p x := (it p).trans hx
  have hq' : Function.IsPeriodicPt f (q * 2 ^ i) x := (it _).trans hi
  have hm : Function.minimalPeriod f x = p := by
    rcases (Nat.dvd_prime hp).mp hp'.minimalPeriod_dvd with e | e
    · have h := Function.isPeriodicPt_minimalPeriod f x
      rw [e] at h
      exact (hn h).elim
    · exact e
  have hd := hq'.minimalPeriod_dvd
  rw [hm] at hd
  rcases hp.dvd_mul.mp hd with e | e
  · exact ((Nat.dvd_prime hq).mp e).resolve_left hp.ne_one
  · exact (h₂ (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow e)).resolve_left hp.ne_one)).elim

theorem infinite_type : ¬ RepFinite R := by
  classical
  rintro ⟨n, L, hL⟩
  let S := {p : ℕ | p.Prime} \ {2}
  have : Infinite S := (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).to_subtype
  have each (p : S) : ∃ j : Fin n, Witness p.val (L j) := by
    obtain ⟨A, hf, hi, w⟩ := prime_module (p := p.val) p.property.1 p.property.2
    obtain ⟨i, ⟨e⟩⟩ := hL A hf hi
    exact ⟨i, w.map e⟩
  choose u hu using each
  obtain ⟨p, q, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite u
  have hw := hu p
  rw [he] at hw
  exact hn (Subtype.ext (unique_prime p.property.1 p.property.2 q.property.1 hw (hu q)))

theorem solution : ¬ (∀ (S : Type) [Ring S] [IsNoetherianRing S] [IsNoetherianRing Sᵐᵒᵖ],
    ExtFree S → FiniteGlobalDim S ∧ RepFinite S) := by
  intro h
  exact infinite_type (@h R _ leftNoetherian rightNoetherian extFree).2

end

end
end FrobeniusLaurent

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347836.main) := by
  exact FrobeniusLaurent.solution
