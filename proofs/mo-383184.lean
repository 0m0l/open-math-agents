import OMAStatements.S_mo_383184

open OMA.S_mo_383184
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open Opposite

namespace OMA.P_mo_383184

-- ============================================================================
-- Part 1: Algebraic setup
-- ============================================================================

abbrev R : Type := DualNumber ℚ

lemma R_fst_eq_zero_of_mem_prime (p : PrimeSpectrum R) {r : R} (hr : r ∈ p.asIdeal) :
    r.fst = 0 := by
  by_contra h
  have hu : IsUnit r := by
    refine ⟨⟨r, (r.fst⁻¹, -r.fst⁻¹ * r.fst⁻¹ * r.snd), ?_, ?_⟩, rfl⟩
    · ext
      · change r.fst * r.fst⁻¹ = 1
        exact mul_inv_cancel₀ h
      · change r.fst * (-r.fst⁻¹ * r.fst⁻¹ * r.snd) + r.snd * r.fst⁻¹ = 0
        field_simp [h]
        ring
    · ext
      · change r.fst⁻¹ * r.fst = 1
        exact inv_mul_cancel₀ h
      · change r.fst⁻¹ * r.snd + (-r.fst⁻¹ * r.fst⁻¹ * r.snd) * r.fst = 0
        field_simp [h]
        ring
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hr hu)

lemma R_mem_prime_of_fst_eq_zero (p : PrimeSpectrum R) {r : R} (hr : r.fst = 0) :
    r ∈ p.asIdeal := by
  have hsq : r ^ 2 = 0 := by
    rw [sq]
    ext
    · change r.fst * r.fst = 0
      simp [hr]
    · change r.fst * r.snd + r.snd * r.fst = 0
      simp [hr]
  exact p.isPrime.mem_of_pow_mem 2 (hsq ▸ p.asIdeal.zero_mem)

lemma R_prime_subsingleton : Subsingleton (PrimeSpectrum R) := by
  constructor
  intro p q
  ext r
  constructor
  · intro hr
    exact R_mem_prime_of_fst_eq_zero q (R_fst_eq_zero_of_mem_prime p hr)
  · intro hr
    exact R_mem_prime_of_fst_eq_zero p (R_fst_eq_zero_of_mem_prime q hr)

lemma R_eps_mem_prime (p : PrimeSpectrum R) : DualNumber.eps ∈ p.asIdeal :=
  R_mem_prime_of_fst_eq_zero p rfl

def R_pt : PrimeSpectrum R :=
  ⟨RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ),
    RingHom.ker_isPrime (TrivSqZeroExt.fstHom ℚ ℚ ℚ)⟩

-- Truncated polynomials B[w]/(w^4)
structure Trunc4 (B : Type) where
  c0 : B
  c1 : B
  c2 : B
  c3 : B

lemma Trunc4.ext_iff {B : Type} {a b : Trunc4 B} :
    a = b ↔ a.c0 = b.c0 ∧ a.c1 = b.c1 ∧ a.c2 = b.c2 ∧ a.c3 = b.c3 := by
  cases a; cases b; simp

lemma Trunc4.ext {B : Type} {a b : Trunc4 B}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b :=
  Trunc4.ext_iff.mpr ⟨h0, h1, h2, h3⟩

instance (priority := 10) {B : Type} [CommRing B] : Zero (Trunc4 B) := ⟨⟨0, 0, 0, 0⟩⟩
instance (priority := 10) {B : Type} [CommRing B] : One (Trunc4 B) := ⟨⟨1, 0, 0, 0⟩⟩
instance (priority := 10) {B : Type} [CommRing B] : Add (Trunc4 B) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance (priority := 10) {B : Type} [CommRing B] : Neg (Trunc4 B) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance (priority := 10) {B : Type} [CommRing B] : Mul (Trunc4 B) :=
  ⟨fun a b => ⟨a.c0 * b.c0,
     a.c0 * b.c1 + a.c1 * b.c0,
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
     a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩⟩

lemma Trunc4.pre_zero_c0 {B : Type} [CommRing B] : (0 : Trunc4 B).c0 = 0 := rfl
lemma Trunc4.pre_zero_c1 {B : Type} [CommRing B] : (0 : Trunc4 B).c1 = 0 := rfl
lemma Trunc4.pre_zero_c2 {B : Type} [CommRing B] : (0 : Trunc4 B).c2 = 0 := rfl
lemma Trunc4.pre_zero_c3 {B : Type} [CommRing B] : (0 : Trunc4 B).c3 = 0 := rfl
lemma Trunc4.pre_one_c0 {B : Type} [CommRing B] : (1 : Trunc4 B).c0 = 1 := rfl
lemma Trunc4.pre_one_c1 {B : Type} [CommRing B] : (1 : Trunc4 B).c1 = 0 := rfl
lemma Trunc4.pre_one_c2 {B : Type} [CommRing B] : (1 : Trunc4 B).c2 = 0 := rfl
lemma Trunc4.pre_one_c3 {B : Type} [CommRing B] : (1 : Trunc4 B).c3 = 0 := rfl
lemma Trunc4.pre_add_c0 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c0 = a.c0 + b.c0 := rfl
lemma Trunc4.pre_add_c1 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c1 = a.c1 + b.c1 := rfl
lemma Trunc4.pre_add_c2 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c2 = a.c2 + b.c2 := rfl
lemma Trunc4.pre_add_c3 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c3 = a.c3 + b.c3 := rfl
lemma Trunc4.pre_mul_c0 {B : Type} [CommRing B] (a b : Trunc4 B) : (a * b).c0 = a.c0 * b.c0 := rfl
lemma Trunc4.pre_mul_c1 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
lemma Trunc4.pre_mul_c2 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
lemma Trunc4.pre_mul_c3 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

lemma Trunc4.pre_neg_c0 {B : Type} [CommRing B] (a : Trunc4 B) : (-a).c0 = -a.c0 := rfl
lemma Trunc4.pre_neg_c1 {B : Type} [CommRing B] (a : Trunc4 B) : (-a).c1 = -a.c1 := rfl
lemma Trunc4.pre_neg_c2 {B : Type} [CommRing B] (a : Trunc4 B) : (-a).c2 = -a.c2 := rfl
lemma Trunc4.pre_neg_c3 {B : Type} [CommRing B] (a : Trunc4 B) : (-a).c3 = -a.c3 := rfl

instance {B : Type} [CommRing B] : CommRing (Trunc4 B) where
  add_assoc a b c := by apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3, add_assoc]
  add_comm a b := by apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3, add_comm]
  zero_add a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  add_zero a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  neg_add_cancel a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by
    apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3] <;> ring
  left_distrib a b c := by
    apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3] <;> ring
  right_distrib a b c := by
    apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3] <;> ring
  mul_comm a b := by
    apply Trunc4.ext <;> simp only [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3] <;> ring
  one_mul a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  mul_one a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  zero_mul a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]
  mul_zero a := by apply Trunc4.ext <;> simp [Trunc4.pre_zero_c0, Trunc4.pre_zero_c1, Trunc4.pre_zero_c2, Trunc4.pre_zero_c3, Trunc4.pre_one_c0, Trunc4.pre_one_c1, Trunc4.pre_one_c2, Trunc4.pre_one_c3, Trunc4.pre_add_c0, Trunc4.pre_add_c1, Trunc4.pre_add_c2, Trunc4.pre_add_c3, Trunc4.pre_mul_c0, Trunc4.pre_mul_c1, Trunc4.pre_mul_c2, Trunc4.pre_mul_c3, Trunc4.pre_neg_c0, Trunc4.pre_neg_c1, Trunc4.pre_neg_c2, Trunc4.pre_neg_c3]

@[simp] lemma Trunc4.zero_c0 {B : Type} [CommRing B] : (0 : Trunc4 B).c0 = 0 := rfl
@[simp] lemma Trunc4.zero_c1 {B : Type} [CommRing B] : (0 : Trunc4 B).c1 = 0 := rfl
@[simp] lemma Trunc4.zero_c2 {B : Type} [CommRing B] : (0 : Trunc4 B).c2 = 0 := rfl
@[simp] lemma Trunc4.zero_c3 {B : Type} [CommRing B] : (0 : Trunc4 B).c3 = 0 := rfl
@[simp] lemma Trunc4.one_c0 {B : Type} [CommRing B] : (1 : Trunc4 B).c0 = 1 := rfl
@[simp] lemma Trunc4.one_c1 {B : Type} [CommRing B] : (1 : Trunc4 B).c1 = 0 := rfl
@[simp] lemma Trunc4.one_c2 {B : Type} [CommRing B] : (1 : Trunc4 B).c2 = 0 := rfl
@[simp] lemma Trunc4.one_c3 {B : Type} [CommRing B] : (1 : Trunc4 B).c3 = 0 := rfl
@[simp] lemma Trunc4.add_c0 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma Trunc4.add_c1 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma Trunc4.add_c2 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma Trunc4.add_c3 {B : Type} [CommRing B] (a b : Trunc4 B) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma Trunc4.mul_c0 {B : Type} [CommRing B] (a b : Trunc4 B) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma Trunc4.mul_c1 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma Trunc4.mul_c2 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma Trunc4.mul_c3 {B : Type} [CommRing B] (a b : Trunc4 B) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl

def Trunc4.C {B : Type} [CommRing B] : B →+* Trunc4 B where
  toFun b := ⟨b, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply Trunc4.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply Trunc4.ext <;> simp

def Trunc4.w {B : Type} [CommRing B] : Trunc4 B := ⟨0, 1, 0, 0⟩

lemma Trunc4.decomp {B : Type} [CommRing B] (a : Trunc4 B) :
    a = Trunc4.C a.c0 + Trunc4.C a.c1 * Trunc4.w +
        Trunc4.C a.c2 * Trunc4.w ^ 2 + Trunc4.C a.c3 * Trunc4.w ^ 3 := by
  apply Trunc4.ext <;> simp [Trunc4.C, Trunc4.w, pow_succ]

def Trunc4.map {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) : Trunc4 B →+* Trunc4 C where
  toFun a := ⟨f a.c0, f a.c1, f a.c2, f a.c3⟩
  map_one' := Trunc4.ext (map_one f) (map_zero f) (map_zero f) (map_zero f)
  map_mul' a b := Trunc4.ext (by simp) (by simp) (by simp) (by simp)
  map_zero' := Trunc4.ext (map_zero f) (map_zero f) (map_zero f) (map_zero f)
  map_add' a b := Trunc4.ext (by simp) (by simp) (by simp) (by simp)

lemma Trunc4.C_finite {B : Type} [CommRing B] : (Trunc4.C (B := B)).Finite := by
  classical
  letI : Algebra B (Trunc4 B) := (Trunc4.C (B := B)).toAlgebra
  refine ⟨⟨{1, Trunc4.w, Trunc4.w ^ 2, Trunc4.w ^ 3}, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  rw [Trunc4.decomp a]
  have h1 : (1 : Trunc4 B) ∈ Submodule.span B ({1, Trunc4.w, Trunc4.w ^ 2, Trunc4.w ^ 3} : Finset (Trunc4 B)) :=
    Submodule.subset_span (by simp)
  have hw : (Trunc4.w : Trunc4 B) ∈ Submodule.span B ({1, Trunc4.w, Trunc4.w ^ 2, Trunc4.w ^ 3} : Finset (Trunc4 B)) :=
    Submodule.subset_span (by simp)
  have hw2 : (Trunc4.w ^ 2 : Trunc4 B) ∈ Submodule.span B ({1, Trunc4.w, Trunc4.w ^ 2, Trunc4.w ^ 3} : Finset (Trunc4 B)) :=
    Submodule.subset_span (by simp)
  have hw3 : (Trunc4.w ^ 3 : Trunc4 B) ∈ Submodule.span B ({1, Trunc4.w, Trunc4.w ^ 2, Trunc4.w ^ 3} : Finset (Trunc4 B)) :=
    Submodule.subset_span (by simp)
  have hc0 : Trunc4.C a.c0 = a.c0 • (1 : Trunc4 B) := by
    change Trunc4.C a.c0 = Trunc4.C a.c0 * 1
    rw [mul_one]
  have hc1 : Trunc4.C a.c1 * Trunc4.w = a.c1 • (Trunc4.w : Trunc4 B) := rfl
  have hc2 : Trunc4.C a.c2 * Trunc4.w ^ 2 = a.c2 • (Trunc4.w ^ 2 : Trunc4 B) := rfl
  have hc3 : Trunc4.C a.c3 * Trunc4.w ^ 3 = a.c3 • (Trunc4.w ^ 3 : Trunc4 B) := rfl
  rw [hc0, hc1, hc2, hc3]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hw))
    (Submodule.smul_mem _ _ hw2)) (Submodule.smul_mem _ _ hw3)

abbrev A₀ : Type := Trunc4 (Polynomial R)
abbrev A₀₁ : Type := Trunc4 (LaurentPolynomial R)

noncomputable def RToA₀ : R →+* A₀ := Trunc4.C.comp Polynomial.C
noncomputable def RToA₀₁ : R →+* A₀₁ := Trunc4.C.comp LaurentPolynomial.C

noncomputable def uA₀ : A₀ := Trunc4.C Polynomial.X
noncomputable def wA₀ : A₀ := Trunc4.w

lemma A₀_ringHom_ext {B : Type*} [CommRing B] (φ ψ : A₀ →+* B)
    (hR : ∀ r : R, φ (RToA₀ r) = ψ (RToA₀ r))
    (hu : φ uA₀ = ψ uA₀) (hw : φ wA₀ = ψ wA₀) : φ = ψ := by
  have hpoly : ∀ p : Polynomial R, φ (Trunc4.C p) = ψ (Trunc4.C p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      change φ (RToA₀ a) * φ uA₀ ^ n = ψ (RToA₀ a) * ψ uA₀ ^ n
      rw [hR a, hu]
  ext a
  rw [Trunc4.decomp a]
  simp only [map_add, map_mul, map_pow, hpoly]
  change _ + _ * φ wA₀ + _ * φ wA₀ ^ 2 + _ * φ wA₀ ^ 3 =
         _ + _ * ψ wA₀ + _ * ψ wA₀ ^ 2 + _ * ψ wA₀ ^ 3
  rw [hw]

noncomputable def toA₀₁ : A₀ →+* A₀₁ := Trunc4.map Polynomial.toLaurent

lemma isLocalization_A₀₁ :
    @IsLocalization.Away A₀ _ uA₀ A₀₁ _ toA₀₁.toAlgebra := by
  letI : Algebra A₀ A₀₁ := toA₀₁.toAlgebra
  refine (isLocalization_iff ..).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (toA₀₁ (uA₀ ^ n))
    rw [map_pow]
    refine IsUnit.pow n ?_
    refine ⟨⟨⟨LaurentPolynomial.T 1, 0, 0, 0⟩, ⟨LaurentPolynomial.T (-1), 0, 0, 0⟩, ?_, ?_⟩, ?_⟩
    · apply Trunc4.ext
      · change (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1
        rw [← LaurentPolynomial.T_add]; norm_num
      all_goals simp
    · apply Trunc4.ext
      · change (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1
        rw [← LaurentPolynomial.T_add]; norm_num
      all_goals simp
    · apply Trunc4.ext <;> simp [toA₀₁, Trunc4.map, uA₀, Trunc4.C, Polynomial.toLaurent_X]
  · intro z
    obtain ⟨⟨p0, ⟨_, k0, rfl⟩⟩, h0⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z.c0
    obtain ⟨⟨p1, ⟨_, k1, rfl⟩⟩, h1⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z.c1
    obtain ⟨⟨p2, ⟨_, k2, rfl⟩⟩, h2⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z.c2
    obtain ⟨⟨p3, ⟨_, k3, rfl⟩⟩, h3⟩ := IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial R)) z.c3
    replace h0 : z.c0 * Polynomial.toLaurent (Polynomial.X ^ k0) = Polynomial.toLaurent p0 := h0
    replace h1 : z.c1 * Polynomial.toLaurent (Polynomial.X ^ k1) = Polynomial.toLaurent p1 := h1
    replace h2 : z.c2 * Polynomial.toLaurent (Polynomial.X ^ k2) = Polynomial.toLaurent p2 := h2
    replace h3 : z.c3 * Polynomial.toLaurent (Polynomial.X ^ k3) = Polynomial.toLaurent p3 := h3
    let k := max (max k0 k1) (max k2 k3)
    have hk0 : k0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
    have hk1 : k1 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk2 : k2 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hk3 : k3 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨⟨⟨p0 * Polynomial.X ^ (k - k0), p1 * Polynomial.X ^ (k - k1),
              p2 * Polynomial.X ^ (k - k2), p3 * Polynomial.X ^ (k - k3)⟩,
             ⟨uA₀ ^ k, k, rfl⟩⟩, ?_⟩
    have hu_pow : ∀ m : ℕ, toA₀₁ (uA₀ ^ m) = ⟨Polynomial.toLaurent (Polynomial.X ^ m), 0, 0, 0⟩ := by
      intro m
      rw [map_pow]
      induction m with
      | zero => simp [Trunc4.ext_iff]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, map_mul]
        have hu1 : toA₀₁ uA₀ = ⟨Polynomial.toLaurent Polynomial.X, 0, 0, 0⟩ := by
          apply Trunc4.ext
          · rfl
          all_goals exact map_zero (Polynomial.toLaurent : Polynomial R →+* LaurentPolynomial R)
        rw [hu1]
        apply Trunc4.ext
        · rfl
        all_goals simp only [Trunc4.mul_c1, Trunc4.mul_c2, Trunc4.mul_c3, mul_zero, zero_mul, add_zero]
    change z * toA₀₁ (uA₀ ^ k) = toA₀₁ _
    rw [hu_pow k]
    apply Trunc4.ext
    · simp only [Trunc4.mul_c0, toA₀₁, Trunc4.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      have : (Polynomial.X : Polynomial R) ^ k = Polynomial.X ^ k0 * Polynomial.X ^ (k - k0) := by
        rw [← pow_add, Nat.add_sub_of_le hk0]
      rw [this, map_mul, ← mul_assoc]
      change z.c0 * Polynomial.toLaurent (Polynomial.X ^ k0) * _ = _
      rw [h0, map_mul]
    · simp only [Trunc4.mul_c1, toA₀₁, Trunc4.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_zero, zero_add]
      have : (Polynomial.X : Polynomial R) ^ k = Polynomial.X ^ k1 * Polynomial.X ^ (k - k1) := by
        rw [← pow_add, Nat.add_sub_of_le hk1]
      rw [this, map_mul, ← mul_assoc]
      change z.c1 * Polynomial.toLaurent (Polynomial.X ^ k1) * _ = _
      rw [h1, map_mul]
    · simp only [Trunc4.mul_c2, toA₀₁, Trunc4.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_zero, zero_add]
      have : (Polynomial.X : Polynomial R) ^ k = Polynomial.X ^ k2 * Polynomial.X ^ (k - k2) := by
        rw [← pow_add, Nat.add_sub_of_le hk2]
      rw [this, map_mul, ← mul_assoc]
      change z.c2 * Polynomial.toLaurent (Polynomial.X ^ k2) * _ = _
      rw [h2, map_mul]
    · simp only [Trunc4.mul_c3, toA₀₁, Trunc4.map, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        mul_zero, zero_add]
      have : (Polynomial.X : Polynomial R) ^ k = Polynomial.X ^ k3 * Polynomial.X ^ (k - k3) := by
        rw [← pow_add, Nat.add_sub_of_le hk3]
      rw [this, map_mul, ← mul_assoc]
      change z.c3 * Polynomial.toLaurent (Polynomial.X ^ k3) * _ = _
      rw [h3, map_mul]
  · intro x y hxy
    have hx : toA₀₁ x = toA₀₁ y := hxy
    have h0 : Polynomial.toLaurent x.c0 = Polynomial.toLaurent y.c0 := congrArg Trunc4.c0 hx
    have h1 : Polynomial.toLaurent x.c1 = Polynomial.toLaurent y.c1 := congrArg Trunc4.c1 hx
    have h2 : Polynomial.toLaurent x.c2 = Polynomial.toLaurent y.c2 := congrArg Trunc4.c2 hx
    have h3 : Polynomial.toLaurent x.c3 = Polynomial.toLaurent y.c3 := congrArg Trunc4.c3 hx
    refine ⟨⟨1, 0, by simp⟩, ?_⟩
    have hxy' : x = y := Trunc4.ext (Polynomial.toLaurent_injective h0) (Polynomial.toLaurent_injective h1)
      (Polynomial.toLaurent_injective h2) (Polynomial.toLaurent_injective h3)
    rw [hxy']

-- Involution on LaurentPolynomial R sending T n -> T (-n)
noncomputable def invLaurent : LaurentPolynomial R ≃+* LaurentPolynomial R :=
  (LaurentPolynomial.invert (R := R)).toRingEquiv

lemma invLaurent_T (n : ℤ) : invLaurent (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  exact LaurentPolynomial.invert_T n

lemma invLaurent_C (r : R) : invLaurent (LaurentPolynomial.C r) = LaurentPolynomial.C r := by
  exact LaurentPolynomial.invert_C r

lemma invLaurent_coeff (p : LaurentPolynomial R) (n : ℤ) :
    (invLaurent p).coeff n = p.coeff (-n) := by
  exact LaurentPolynomial.invert_apply p n

lemma invLaurent_invLaurent (p : LaurentPolynomial R) : invLaurent (invLaurent p) = p := by
  apply LaurentPolynomial.ext
  intro n
  rw [invLaurent_coeff, invLaurent_coeff, neg_neg]

-- Involution phi on A₀₁ sending u -> u⁻¹, w -> u⁻¹ w
noncomputable def phi : A₀₁ ≃+* A₀₁ where
  toFun a :=
    ⟨invLaurent a.c0,
     LaurentPolynomial.T (-1) * invLaurent a.c1,
     LaurentPolynomial.T (-2) * invLaurent a.c2,
     LaurentPolynomial.T (-3) * invLaurent a.c3⟩
  invFun a :=
    ⟨invLaurent a.c0,
     LaurentPolynomial.T (-1) * invLaurent a.c1,
     LaurentPolynomial.T (-2) * invLaurent a.c2,
     LaurentPolynomial.T (-3) * invLaurent a.c3⟩
  left_inv a := by
    apply Trunc4.ext
    · exact invLaurent_invLaurent a.c0
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
  right_inv a := by
    apply Trunc4.ext
    · exact invLaurent_invLaurent a.c0
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
    · simp [map_mul, invLaurent_T, invLaurent_invLaurent, ← mul_assoc, ← LaurentPolynomial.T_add]
  map_mul' a b := by
    apply Trunc4.ext
    · simp [map_mul]
    · simp only [Trunc4.mul_c1, map_add, map_mul, mul_add]
      ring
    · simp only [Trunc4.mul_c2, map_add, map_mul, mul_add]
      have h11 : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * LaurentPolynomial.T (-1 : ℤ) =
          LaurentPolynomial.T (-2 : ℤ) := by
        rw [← LaurentPolynomial.T_add]; norm_num
      linear_combination (invLaurent a.c1 * invLaurent b.c1) * h11.symm
    · simp only [Trunc4.mul_c3, map_add, map_mul, mul_add]
      have h12 : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) * LaurentPolynomial.T (-2 : ℤ) =
          LaurentPolynomial.T (-3 : ℤ) := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h21 : (LaurentPolynomial.T (-2 : ℤ) : LaurentPolynomial R) * LaurentPolynomial.T (-1 : ℤ) =
          LaurentPolynomial.T (-3 : ℤ) := by
        rw [← LaurentPolynomial.T_add]; norm_num
      linear_combination (invLaurent a.c1 * invLaurent b.c2) * h12.symm +
        (invLaurent a.c2 * invLaurent b.c1) * h21.symm
  map_add' a b := by
    apply Trunc4.ext <;> simp [map_add, mul_add]

lemma phi_RToA₀₁ (r : R) : phi (RToA₀₁ r) = RToA₀₁ r := by
  apply Trunc4.ext <;> simp [phi, RToA₀₁, Trunc4.C, invLaurent_C]

-- Transition unit g = u + eps * w^3 in A₀₁ˣ
lemma laurent_T_one_mul_neg_one :
    (LaurentPolynomial.T 1 : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num

lemma laurent_T_neg_one_mul_one :
    (LaurentPolynomial.T (-1) : LaurentPolynomial R) * LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]
  norm_num

lemma laurent_coeff_toLaurent_nat (p : Polynomial R) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

lemma laurent_coeff_toLaurent_neg (p : Polynomial R) {m : ℤ} (hm : m < 0) :
    (Polynomial.toLaurent p).coeff m = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨n, hn⟩
  change (n : ℤ) = m at hn
  omega

lemma laurent_coeff_T_mul (m n : ℤ) (p : LaurentPolynomial R) :
    (LaurentPolynomial.T m * p).coeff n = p.coeff (n - m) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
  | C_mul_T k a =>
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T m : LaurentPolynomial R), mul_assoc, ← LaurentPolynomial.T_add]
    change (LaurentPolynomial.C a * LaurentPolynomial.T (m + k)).coeff n =
      (LaurentPolynomial.C a * LaurentPolynomial.T k).coeff (n - m)
    rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : m + k = n
    · have h' : k = n - m := by omega
      simp [h, h']
    · have h' : k ≠ n - m := by omega
      simp [h, h']

lemma laurent_coeff_C_mul (r : R) (p : LaurentPolynomial R) (n : ℤ) :
    (LaurentPolynomial.C r * p).coeff n = r * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]
  | C_mul_T a k =>
    rw [← mul_assoc, ← map_mul]
    rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp

noncomputable def gUnit : A₀₁ˣ where
  val := ⟨LaurentPolynomial.T 1, 0, 0, LaurentPolynomial.C DualNumber.eps⟩
  inv := ⟨LaurentPolynomial.T (-1), 0, 0,
    LaurentPolynomial.C (-DualNumber.eps) * LaurentPolynomial.T (-2)⟩
  val_inv := by
    apply Trunc4.ext
    · exact laurent_T_one_mul_neg_one
    · simp only [Trunc4.mul_c1, Trunc4.one_c1, mul_zero, zero_mul, add_zero]
    · simp only [Trunc4.mul_c2, Trunc4.one_c2, mul_zero, zero_mul, add_zero]
    · simp only [Trunc4.mul_c3, mul_zero, add_zero, zero_add, Trunc4.one_c3]
      have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) *
          (LaurentPolynomial.C (-DualNumber.eps) * LaurentPolynomial.T (-2 : ℤ)) =
          -(LaurentPolynomial.C DualNumber.eps * LaurentPolynomial.T (-1 : ℤ)) := by
        rw [map_neg, mul_comm (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R), mul_assoc,
          ← LaurentPolynomial.T_add]
        norm_num
        ring
      rw [h1, neg_add_cancel]
  inv_val := by
    apply Trunc4.ext
    · exact laurent_T_neg_one_mul_one
    · simp only [Trunc4.mul_c1, Trunc4.one_c1, mul_zero, zero_mul, add_zero]
    · simp only [Trunc4.mul_c2, Trunc4.one_c2, mul_zero, zero_mul, add_zero]
    · simp only [Trunc4.mul_c3, mul_zero, add_zero, zero_add, Trunc4.one_c3]
      have h1 : (LaurentPolynomial.C (-DualNumber.eps) : LaurentPolynomial R) *
          LaurentPolynomial.T (-2 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
          -(LaurentPolynomial.C DualNumber.eps * LaurentPolynomial.T (-1 : ℤ)) := by
        rw [map_neg, mul_assoc, ← LaurentPolynomial.T_add]
        norm_num
        ring
      rw [h1, mul_comm (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R), add_neg_cancel]

-- Key algebraic obstruction: any global section (s0, s1) vanishes at u = 0, w = 0, eps = 0
lemma gluing_coeff_zero (s0 s1 : A₀) (h : toA₀₁ s0 = gUnit.val * phi (toA₀₁ s1)) :
    (s0.c0.coeff 0).fst = 0 := by
  have hc0 := congrArg (fun x => x.c0.coeff 0) h
  have hc3 := congrArg (fun x => x.c3.coeff (-1)) h
  have hs0_c0 : (toA₀₁ s0).c0.coeff 0 = s0.c0.coeff 0 :=
    laurent_coeff_toLaurent_nat s0.c0 0
  have hs0_c3 : (toA₀₁ s0).c3.coeff (-1) = 0 :=
    laurent_coeff_toLaurent_neg s0.c3 (by omega)
  have hrhs_c0 : (gUnit.val * phi (toA₀₁ s1)).c0.coeff 0 = s1.c0.coeff 1 := by
    change (LaurentPolynomial.T 1 * invLaurent (Polynomial.toLaurent s1.c0)).coeff 0 = _
    rw [laurent_coeff_T_mul, invLaurent_coeff]
    norm_num
    exact laurent_coeff_toLaurent_nat s1.c0 1
  have hrhs_c3 : (gUnit.val * phi (toA₀₁ s1)).c3.coeff (-1) = DualNumber.eps * s1.c0.coeff 1 := by
    change (LaurentPolynomial.T 1 * (LaurentPolynomial.T (-3) * invLaurent (Polynomial.toLaurent s1.c3)) +
      0 * _ + 0 * _ + LaurentPolynomial.C DualNumber.eps * invLaurent (Polynomial.toLaurent s1.c0)).coeff (-1) = _
    simp only [zero_mul, add_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ← mul_assoc, ← LaurentPolynomial.T_add]
    have hfirst : (LaurentPolynomial.T (1 + -3 : ℤ) * invLaurent (Polynomial.toLaurent s1.c3)).coeff (-1) = 0 := by
      rw [laurent_coeff_T_mul, invLaurent_coeff]
      norm_num
      exact laurent_coeff_toLaurent_neg s1.c3 (by omega)
    rw [hfirst, zero_add, laurent_coeff_C_mul, invLaurent_coeff]
    norm_num
    change DualNumber.eps * (Polynomial.toLaurent s1.c0).coeff ((1 : ℕ) : ℤ) = _
    rw [laurent_coeff_toLaurent_nat s1.c0 1]
  rw [hs0_c0, hrhs_c0] at hc0
  rw [hs0_c3, hrhs_c3, ← hc0] at hc3
  have hsnd := congrArg TrivSqZeroExt.snd hc3
  change 0 = (DualNumber.eps * s0.c0.coeff 0).snd at hsnd
  change 0 = 0 * (s0.c0.coeff 0).snd + 1 * (s0.c0.coeff 0).fst at hsnd
  linarith

-- Evaluation at (u=0, w=0, eps=0) on A₀
noncomputable def ev₀ : A₀ →+* ℚ where
  toFun a := (a.c0.coeff 0).fst
  map_one' := by simp
  map_mul' a b := by
    simp [Polynomial.mul_coeff_zero]
  map_zero' := by simp
  map_add' a b := by simp

noncomputable def y₀ : PrimeSpectrum A₀ := ⟨RingHom.ker ev₀, RingHom.ker_isPrime ev₀⟩


-- ============================================================================
-- Part 3: free generators of sheaves of modules and their pullbacks
-- ============================================================================

/-- `σ` freely generates `M` on every open below `U`. -/
def IsGen {Y : Scheme.{0}} (M : Y.Modules) (U : Y.Opens) (σ : Γ(M, U)) : Prop :=
  ∀ (V : Y.Opens) (h : V ≤ U),
    Function.Bijective (fun r : Γ(Y, V) => r • M.presheaf.map (homOfLE h).op σ)

lemma mp_mp {Y : Scheme.{0}} (M : Y.Modules) {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V)
    (σ : Γ(M, U)) :
    M.presheaf.map (homOfLE h').op (M.presheaf.map (homOfLE h).op σ) =
      M.presheaf.map (homOfLE (h'.trans h)).op σ := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma mp_id {Y : Scheme.{0}} (M : Y.Modules) {U : Y.Opens} (σ : Γ(M, U)) :
    M.presheaf.map (homOfLE (le_refl U)).op σ = σ :=
  ConcreteCategory.congr_hom (M.presheaf.map_id (op U)) σ

lemma app_mp {Y : Scheme.{0}} {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (h : V ≤ U)
    (σ : Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE h).op σ) = N.presheaf.map (homOfLE h).op (φ.app U σ) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) σ

lemma app_bij {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N) (V : Y.Opens) :
    Function.Bijective (e.hom.app V) :=
  (ConcreteCategory.isIso_iff_bijective (e.hom.app V)).mp inferInstance

lemma IsGen.iso {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N) {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) : IsGen N U (e.hom.app U σ) := by
  intro V h
  have hb := (app_bij e V).comp (hσ V h)
  have heq : (fun r : Γ(Y, V) => r • N.presheaf.map (homOfLE h).op (e.hom.app U σ)) =
      (e.hom.app V) ∘ (fun r : Γ(Y, V) => r • M.presheaf.map (homOfLE h).op σ) := by
    funext r
    simp only [Function.comp_apply]
    rw [Scheme.Modules.Hom.app_smul, app_mp]
  rw [heq]
  exact hb

lemma inv_hom_app {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N) {U : Y.Opens} (σ : Γ(M, U)) :
    e.inv.app U (e.hom.app U σ) = σ := by
  change (e.hom ≫ e.inv).app U σ = σ
  rw [e.hom_inv_id]
  rfl

lemma IsGen.of_iso {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N) {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen N U (e.hom.app U σ)) : IsGen M U σ := by
  have h := hσ.iso e.symm
  have h2 : e.symm.hom.app U (e.hom.app U σ) = σ := inv_hom_app e σ
  rwa [h2] at h

lemma IsGen.res {Y : Scheme.{0}} {M : Y.Modules} {U V : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) (h : V ≤ U) : IsGen M V (M.presheaf.map (homOfLE h).op σ) := by
  intro W hW
  have := hσ W (hW.trans h)
  simpa only [mp_mp] using this

/-- The restriction of a local section along an open immersion. -/
noncomputable def rs {Y T : Scheme.{0}} (j : T ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)
    (U : Y.Opens) (σ : Γ(M, U)) : Γ(M.restrict j, j ⁻¹ᵁ U) :=
  M.presheaf.map (homOfLE (j.image_preimage_le U)).op σ

lemma IsGen.rs {Y T : Scheme.{0}} (j : T ⟶ Y) [IsOpenImmersion j] {M : Y.Modules}
    {U : Y.Opens} {σ : Γ(M, U)} (hσ : IsGen M U σ) :
    IsGen (M.restrict j) (j ⁻¹ᵁ U) (rs j M U σ) := by
  intro V h
  have h' : j ''ᵁ V ≤ U := (j.image_mono h).trans (j.image_preimage_le U)
  have hb := (hσ (j ''ᵁ V) h').comp
    ((ConcreteCategory.isIso_iff_bijective (j.appIso V).inv).mp inferInstance)
  have heq : (fun r : Γ(T, V) => r • (M.restrict j).presheaf.map (homOfLE h).op
      (OMA.P_mo_383184.rs j M U σ)) =
      (fun r : Γ(Y, j ''ᵁ V) => r • M.presheaf.map (homOfLE h').op σ) ∘ (j.appIso V).inv := by
    funext r
    exact congrArg (fun z : Γ(M, j ''ᵁ V) => (j.appIso V).inv r • z)
      (mp_mp M (j.image_preimage_le U) (j.image_mono h) σ)
  rw [heq]
  exact hb

lemma IsGen.of_rs {Y T : Scheme.{0}} (j : T ⟶ Y) [IsOpenImmersion j] {M : Y.Modules}
    {U : Y.Opens} {σ : Γ(M, U)} (hU : U ≤ j.opensRange)
    (hσ : IsGen (M.restrict j) (j ⁻¹ᵁ U) (OMA.P_mo_383184.rs j M U σ)) : IsGen M U σ := by
  intro V hV
  obtain ⟨V', rfl⟩ : ∃ V', V = j ''ᵁ V' :=
    ⟨j ⁻¹ᵁ V, by
      rw [j.image_preimage_eq_opensRange_inf]
      exact (inf_eq_right.mpr (hV.trans hU)).symm⟩
  have hV' : V' ≤ j ⁻¹ᵁ U := fun x hx => hV ⟨x, hx, rfl⟩
  have hb := (hσ V' hV').comp
    ((ConcreteCategory.isIso_iff_bijective (j.appIso V').hom).mp inferInstance)
  have heq : (fun r : Γ(Y, j ''ᵁ V') => r • M.presheaf.map (homOfLE hV).op σ) =
      (fun r : Γ(T, V') => r • (M.restrict j).presheaf.map (homOfLE hV').op
        (OMA.P_mo_383184.rs j M U σ)) ∘ (j.appIso V').hom := by
    funext r
    have h1 : (j.appIso V').inv ((j.appIso V').hom r) = r := by
      rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]; rfl
    have h2 := congrArg (fun z : Γ(M, j ''ᵁ V') => (j.appIso V').inv ((j.appIso V').hom r) • z)
      (mp_mp M (j.image_preimage_le U) (j.image_mono hV') σ)
    refine Eq.trans ?_ h2.symm
    simp only [h1]
  rw [heq]
  exact hb

/-- The pullback of a local section. -/
noncomputable def psU {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (σ : Γ(M, U)) : Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ U) :=
  ((pullbackPushforwardAdjunction g).unit.app M).app U σ

lemma psU_smul {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (r : Γ(Y, U)) (σ : Γ(M, U)) : psU g M U (r • σ) = g.app U r • psU g M U σ :=
  Scheme.Modules.Hom.app_smul ((pullbackPushforwardAdjunction g).unit.app M) r σ

lemma psU_mp {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U)
    (σ : Γ(M, U)) : psU g M V (M.presheaf.map (homOfLE h).op σ) =
      ((Scheme.Modules.pullback g).obj M).presheaf.map
        (homOfLE (show g ⁻¹ᵁ V ≤ g ⁻¹ᵁ U from fun _ hx => h hx)).op (psU g M U σ) :=
  app_mp ((pullbackPushforwardAdjunction g).unit.app M) h σ

lemma psU_naturality {Y T : Scheme.{0}} (g : T ⟶ Y) {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens)
    (σ : Γ(M, U)) : psU g N U (φ.app U σ) =
      ((Scheme.Modules.pullback g).map φ).app (g ⁻¹ᵁ U) (psU g M U σ) := by
  have h := (pullbackPushforwardAdjunction g).unit.naturality φ
  exact congrArg (fun α : M ⟶ (Scheme.Modules.pushforward g).obj
    ((Scheme.Modules.pullback g).obj N) => α.app U σ) h

lemma psU_comp {Y Z T : Scheme.{0}} (g : T ⟶ Z) (h : Z ⟶ Y) (M : Y.Modules) (U : Y.Opens)
    (σ : Γ(M, U)) :
    ((Scheme.Modules.pullbackComp g h).inv.app M).app ((g ≫ h) ⁻¹ᵁ U) (psU (g ≫ h) M U σ) =
      psU g ((Scheme.Modules.pullback h).obj M) (h ⁻¹ᵁ U) (psU h M U σ) := by
  have h1 := CategoryTheory.unit_conjugateEquiv
    ((pullbackPushforwardAdjunction h).comp (pullbackPushforwardAdjunction g))
    (pullbackPushforwardAdjunction (g ≫ h)) (Scheme.Modules.pullbackComp g h).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h1
  exact (congrArg (fun α : M ⟶ (Scheme.Modules.pushforward (g ≫ h)).obj
    ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback h).obj M)) => α.app U σ) h1).symm

lemma psU_rs {Y T : Scheme.{0}} (j : T ⟶ Y) [IsOpenImmersion j] (M : Y.Modules) (U : Y.Opens)
    (σ : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M).app (j ⁻¹ᵁ U) (rs j M U σ) =
      psU j M U σ := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction j) (pullbackPushforwardAdjunction j) M
  exact congrArg (fun α : M ⟶ (Scheme.Modules.pushforward j).obj
    ((Scheme.Modules.pullback j).obj M) => α.app U σ) h1

/-- The structure sheaf as a module. -/
noncomputable abbrev un (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

lemma isGen_one {Y : Scheme.{0}} (U : Y.Opens) : IsGen (un Y) U (1 : Γ(Y, U)) := by
  intro V h
  have heq : (fun r : Γ(Y, V) => r • (un Y).presheaf.map (homOfLE h).op (1 : Γ(Y, U))) =
      (fun r : Γ(Y, V) => r) := by
    funext r
    change r * Y.presheaf.map (homOfLE h).op (1 : Γ(Y, U)) = r
    rw [map_one, mul_one]
  rw [heq]
  exact Function.bijective_id

/-- The morphism from the structure sheaf given by a global section. -/
noncomputable def genHom {Y : Scheme.{0}} (N : Y.Modules) (σ : Γ(N, ⊤)) : un Y ⟶ N :=
  SheafOfModules.Hom.mk
    { app := fun V => ModuleCat.ofHom
        { toFun := fun r : Γ(Y, V.unop) =>
            (r • N.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op σ : Γ(N, V.unop))
          map_add' := fun r r' => add_smul (R := Γ(Y, V.unop)) (M := Γ(N, V.unop)) r r' _
          map_smul' := fun r r' => mul_smul (α := Γ(Y, V.unop)) (β := Γ(N, V.unop)) r r' _ }
      naturality := fun {V W} i => by
        refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
        exact ((Scheme.Modules.map_smul N i.unop (r : Γ(Y, V.unop)) _).trans
          (congrArg (fun z : Γ(N, W.unop) =>
            (Y.presheaf.map i.unop.op (r : Γ(Y, V.unop)) : Γ(Y, W.unop)) • z)
              (mp_mp N _ _ σ))).symm }

lemma genHom_one {Y : Scheme.{0}} (N : Y.Modules) (σ : Γ(N, ⊤)) :
    (genHom N σ).app ⊤ (1 : Γ(Y, ⊤)) = σ :=
  (one_smul Γ(Y, ⊤) (N.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ ⊤)).op σ)).trans
    (mp_id N σ)

lemma un_ext {Y : Scheme.{0}} {N : Y.Modules} (φ ψ : un Y ⟶ N)
    (h : φ.app ⊤ (1 : Γ(Y, ⊤)) = ψ.app ⊤ (1 : Γ(Y, ⊤))) : φ = ψ := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro (r : Γ(Y, U))
  have key : ∀ χ : un Y ⟶ N, χ.app U r =
      (r : Γ(Y, U)) • N.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (χ.app ⊤ (1 : Γ(Y, ⊤))) := by
    intro χ
    have h1 : (show Γ(un Y, U) from r) =
        (r : Γ(Y, U)) • (un Y).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤)) := by
      change (r : Γ(Y, U)) = (r : Γ(Y, U)) * Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (1 : Γ(Y, ⊤))
      rw [map_one, mul_one]
    exact (congrArg (χ.app U) h1).trans ((Scheme.Modules.Hom.app_smul χ (r : Γ(Y, U)) _).trans
      (congrArg (fun z : Γ(N, U) => (r : Γ(Y, U)) • z)
        (app_mp χ (le_top : U ≤ ⊤) (1 : Γ(Y, ⊤)))))
  rw [key φ, key ψ, h]

lemma isIso_genHom {Y : Scheme.{0}} {N : Y.Modules} {σ : Γ(N, ⊤)} (hσ : IsGen N ⊤ σ) :
    IsIso (genHom N σ) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact hσ V le_top

lemma homEquiv_symm_app {Z T : Scheme.{0}} (g : T ⟶ Z) (M : Z.Modules) (N : T.Modules)
    (τ : (Scheme.Modules.pullback g).obj M ⟶ N) (U : Z.Opens) (σ : Γ(M, U)) :
    ((pullbackPushforwardAdjunction g).homEquiv M N τ).app U σ = τ.app (g ⁻¹ᵁ U) (psU g M U σ) := by
  rw [Adjunction.homEquiv_unit]
  rfl

lemma isGen_psU_one {Z T : Scheme.{0}} (g : T ⟶ Z) :
    IsGen ((Scheme.Modules.pullback g).obj (un Z)) (g ⁻¹ᵁ ⊤) (psU g (un Z) ⊤ (1 : Γ(Z, ⊤))) := by
  let σ₁ : Γ((Scheme.Modules.pullback g).obj (un Z), ⊤) := psU g (un Z) ⊤ (1 : Γ(Z, ⊤))
  let v : un T ⟶ (Scheme.Modules.pullback g).obj (un Z) := genHom _ σ₁
  let τ : un Z ⟶ (Scheme.Modules.pushforward g).obj (un T) := genHom _ (1 : Γ(T, ⊤))
  let u : (Scheme.Modules.pullback g).obj (un Z) ⟶ un T :=
    ((pullbackPushforwardAdjunction g).homEquiv _ _).symm τ
  have hv : v.app ⊤ (1 : Γ(T, ⊤)) = σ₁ := genHom_one _ _
  have hu : u.app ⊤ σ₁ = (1 : Γ(T, ⊤)) := by
    have h1 := homEquiv_symm_app g (un Z) (un T) u ⊤ (1 : Γ(Z, ⊤))
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (genHom_one _ _)
  have h1 : v ≫ u = 𝟙 _ := by
    apply un_ext
    change u.app ⊤ (v.app ⊤ (1 : Γ(T, ⊤))) = (1 : Γ(T, ⊤))
    rw [hv, hu]
  have h2 : u ≫ v = 𝟙 _ := by
    apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
    apply un_ext
    refine (homEquiv_symm_app g (un Z) _ (u ≫ v) ⊤ (1 : Γ(Z, ⊤))).trans (Eq.trans ?_
      (homEquiv_symm_app g (un Z) _ (𝟙 _) ⊤ (1 : Γ(Z, ⊤))).symm)
    change v.app ⊤ (u.app ⊤ σ₁) = σ₁
    rw [hu, hv]
  have h3 := IsGen.iso (⟨v, u, h1, h2⟩ : un T ≅ (Scheme.Modules.pullback g).obj (un Z))
    (isGen_one ⊤)
  have h4 : IsGen ((Scheme.Modules.pullback g).obj (un Z)) ⊤ (v.app ⊤ (1 : Γ(T, ⊤))) := h3
  rw [hv] at h4
  exact h4

lemma genPull_top {Z T : Scheme.{0}} (g : T ⟶ Z) (N : Z.Modules) (U : Z.Opens) (hU : U = ⊤)
    (σ : Γ(N, U)) (hσ : IsGen N U σ) :
    IsGen ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ U) (psU g N U σ) := by
  subst hU
  haveI := isIso_genHom hσ
  have h2 := psU_naturality g (genHom N σ) ⊤ (1 : Γ(Z, ⊤))
  rw [genHom_one] at h2
  rw [h2]
  exact IsGen.iso (asIso ((Scheme.Modules.pullback g).map (genHom N σ))) (isGen_psU_one g)

/-- Free generators pull back to free generators. -/
lemma IsGen.psU {Y T : Scheme.{0}} (g : T ⟶ Y) {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) :
    IsGen ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) (OMA.P_mo_383184.psU g M U σ) := by
  have h1 : IsGen ((Scheme.Modules.pullback U.ι).obj M) (U.ι ⁻¹ᵁ U)
      (OMA.P_mo_383184.psU U.ι M U σ) := by
    rw [← psU_rs]
    exact IsGen.iso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M) (IsGen.rs U.ι hσ)
  have h2 := genPull_top (g ∣_ U) _ _ (by simp) _ h1
  rw [← psU_comp] at h2
  have h3 : IsGen ((Scheme.Modules.pullback (g ∣_ U ≫ U.ι)).obj M) ((g ∣_ U ≫ U.ι) ⁻¹ᵁ U)
      (OMA.P_mo_383184.psU (g ∣_ U ≫ U.ι) M U σ) :=
    IsGen.of_iso ((Scheme.Modules.pullbackComp (g ∣_ U) U.ι).app M).symm h2
  have key : ∀ k : (g ⁻¹ᵁ U).toScheme ⟶ Y, k = g ∣_ U ≫ U.ι →
      IsGen ((Scheme.Modules.pullback k).obj M) (k ⁻¹ᵁ U) (OMA.P_mo_383184.psU k M U σ) := by
    rintro _ rfl
    exact h3
  have h4 := key ((g ⁻¹ᵁ U).ι ≫ g) (morphismRestrict_ι g U).symm
  have h5 := h4.iso ((Scheme.Modules.pullbackComp (g ⁻¹ᵁ U).ι g).app M).symm
  have h6 : IsGen ((Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback g).obj M))
      ((g ⁻¹ᵁ U).ι ⁻¹ᵁ (g ⁻¹ᵁ U))
      (OMA.P_mo_383184.psU (g ⁻¹ᵁ U).ι _ (g ⁻¹ᵁ U) (OMA.P_mo_383184.psU g M U σ)) := by
    rw [← psU_comp]
    exact h5
  rw [← psU_rs] at h6
  exact IsGen.of_rs (g ⁻¹ᵁ U).ι (by simp) (IsGen.of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback (g ⁻¹ᵁ U).ι).app
      ((Scheme.Modules.pullback g).obj M)) h6)

lemma lineBundle_of_gen {Y : Scheme.{0}} (M : Y.Modules)
    (h : ∀ x : Y, ∃ (U : Y.Opens) (σ : Γ(M, U)), x ∈ U ∧ IsGen M U σ) : LineBundle M := by
  intro x
  obtain ⟨U, σ, hx, hσ⟩ := h x
  refine ⟨U, hx, ?_⟩
  have h1 := IsGen.rs U.ι hσ
  have h2 : ∀ (V : U.toScheme.Opens) (_ : V = ⊤) (τ : Γ(M.restrict U.ι, V)),
      IsGen (M.restrict U.ι) V τ → Nonempty (M.restrict U.ι ≅ un U.toScheme) := by
    rintro V rfl τ hτ
    haveI := isIso_genHom hτ
    exact ⟨(asIso (genHom _ τ)).symm⟩
  exact h2 _ (by simp) _ h1

-- ============================================================================
-- Part 4: restricted pullbacks, gluing and separation of points
-- ============================================================================

/-- The pullback of a local section, restricted to an open. -/
noncomputable def pr {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) (U : Y.Opens) (O : T.Opens)
    (h : O ≤ g ⁻¹ᵁ U) (σ : Γ(M, U)) : Γ((Scheme.Modules.pullback g).obj M, O) :=
  ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE h).op (psU g M U σ)

lemma pr_smul {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) (U : Y.Opens) (O : T.Opens)
    (h : O ≤ g ⁻¹ᵁ U) (r : Γ(Y, U)) (σ : Γ(M, U)) :
    pr g M U O h (r • σ) = g.appLE U O h r • pr g M U O h σ := by
  unfold pr
  rw [psU_smul]
  exact Scheme.Modules.map_smul _ (homOfLE h) (g.app U r) _

lemma pr_res {Y T : Scheme.{0}} (g : T ⟶ Y) (M : Y.Modules) {U V : Y.Opens} (O : T.Opens)
    (h1 : V ≤ U) (h : O ≤ g ⁻¹ᵁ V) (h' : O ≤ g ⁻¹ᵁ U) (σ : Γ(M, U)) :
    pr g M V O h (M.presheaf.map (homOfLE h1).op σ) = pr g M U O h' σ := by
  unfold pr
  rw [psU_mp, mp_mp]

lemma IsGen.pr {Y T : Scheme.{0}} (g : T ⟶ Y) {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) (O : T.Opens) (h : O ≤ g ⁻¹ᵁ U) :
    IsGen ((Scheme.Modules.pullback g).obj M) O (OMA.P_mo_383184.pr g M U O h σ) :=
  (IsGen.psU g hσ).res h

lemma IsGen.inj {Y : Scheme.{0}} {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) {r r' : Γ(Y, U)} (h : r • σ = r' • σ) : r = r' := by
  apply (hσ U le_rfl).injective
  change r • M.presheaf.map (homOfLE (le_refl U)).op σ =
    r' • M.presheaf.map (homOfLE (le_refl U)).op σ
  rw [mp_id]
  exact h

lemma IsGen.surj {Y : Scheme.{0}} {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) (x : Γ(M, U)) : ∃ r : Γ(Y, U), x = r • σ := by
  obtain ⟨r, hr⟩ := (hσ U le_rfl).surjective x
  refine ⟨r, ?_⟩
  change r • M.presheaf.map (homOfLE (le_refl U)).op σ = x at hr
  rw [mp_id] at hr
  exact hr.symm

lemma IsGen.isUnit {Y : Scheme.{0}} {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    (hσ : IsGen M U σ) {r : Γ(Y, U)} (hr : IsGen M U (r • σ)) : IsUnit r := by
  obtain ⟨s, hs⟩ := hr.surj σ
  have h1 : s * r = 1 := by
    apply hσ.inj
    rw [mul_smul, one_smul]
    exact hs.symm
  exact ⟨⟨r, s, (mul_comm r s).trans h1, h1⟩, rfl⟩

lemma match_pr {Y T : Scheme.{0}} {a b : T ⟶ Y} {M : Y.Modules}
    (e : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj M) (s : Γ(M, ⊤))
    (he : e.hom.app ⊤ (pullSection a M s) = pullSection b M s) (O : T.Opens) :
    e.hom.app O (pr a M ⊤ O le_top s) = pr b M ⊤ O le_top s := by
  have h1 := app_mp e.hom (le_top : O ≤ ⊤) (pullSection a M s)
  rw [he] at h1
  exact h1

lemma pr_of {Y T : Scheme.{0}} (g : T ⟶ Y) {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    {s : Γ(M, ⊤)} {c : Γ(Y, U)} (hs : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = c • σ)
    (O : T.Opens) (h : O ≤ g ⁻¹ᵁ U) :
    pr g M ⊤ O le_top s = g.appLE U O h c • pr g M U O h σ := by
  rw [← pr_smul, ← hs]
  exact (pr_res g M O le_top h le_top s).symm

lemma pr_of_one {Y T : Scheme.{0}} (g : T ⟶ Y) {M : Y.Modules} {U : Y.Opens} {σ : Γ(M, U)}
    {s : Γ(M, ⊤)} (hs : M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s = σ)
    (O : T.Opens) (h : O ≤ g ⁻¹ᵁ U) :
    pr g M ⊤ O le_top s = pr g M U O h σ := by
  rw [← hs]
  exact (pr_res g M O le_top h le_top s).symm

lemma sep_le {Y T : Scheme.{0}} {a b : T ⟶ Y} {M : Y.Modules}
    (e : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj M)
    {V₀ V₁ : Y.Opens} (hV : ∀ y : Y, y ∈ V₀ ∨ y ∈ V₁) {τ₀ : Γ(M, V₀)} {τ₁ : Γ(M, V₁)}
    (g₀ : IsGen M V₀ τ₀) (g₁ : IsGen M V₁ τ₁) {s : Γ(M, ⊤)} {v : Γ(Y, V₁)}
    (h₀ : M.presheaf.map (homOfLE (le_top : V₀ ≤ ⊤)).op s = τ₀)
    (h₁ : M.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op s = v • τ₁)
    (hv : Y.basicOpen v ≤ V₀)
    (he : e.hom.app ⊤ (pullSection a M s) = pullSection b M s) :
    a ⁻¹ᵁ V₀ ≤ b ⁻¹ᵁ V₀ := by
  intro t ht
  rcases hV (b t) with h | h
  · exact h
  · let O : T.Opens := a ⁻¹ᵁ V₀ ⊓ b ⁻¹ᵁ V₁
    have hOa : O ≤ a ⁻¹ᵁ V₀ := inf_le_left
    have hOb : O ≤ b ⁻¹ᵁ V₁ := inf_le_right
    have gA := (IsGen.pr a g₀ O hOa).iso e
    rw [← pr_of_one a h₀ O hOa, match_pr e s he, pr_of b h₁ O hOb] at gA
    have hu := (IsGen.pr b g₁ O hOb).isUnit gA
    have ht2 : t ∈ T.basicOpen (b.appLE V₁ O hOb v) := by
      rw [Scheme.basicOpen_of_isUnit _ hu]
      exact ⟨ht, h⟩
    rw [Scheme.basicOpen_appLE] at ht2
    exact hv ht2.2

lemma sep_eq {Y T : Scheme.{0}} {a b : T ⟶ Y} {M : Y.Modules}
    (e : (Scheme.Modules.pullback a).obj M ≅ (Scheme.Modules.pullback b).obj M)
    {V : Y.Opens} {τ : Γ(M, V)} (g : IsGen M V τ) {s s' : Γ(M, ⊤)} {c : Γ(Y, V)}
    (h₀ : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = τ)
    (h₁ : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s' = c • τ)
    (he : e.hom.app ⊤ (pullSection a M s) = pullSection b M s)
    (he' : e.hom.app ⊤ (pullSection a M s') = pullSection b M s')
    (O : T.Opens) (hOa : O ≤ a ⁻¹ᵁ V) (hOb : O ≤ b ⁻¹ᵁ V) :
    a.appLE V O hOa c = b.appLE V O hOb c := by
  have h1 := match_pr e s he O
  rw [pr_of_one a h₀ O hOa, pr_of_one b h₀ O hOb] at h1
  have h2 := match_pr e s' he' O
  rw [pr_of a h₁ O hOa, pr_of b h₁ O hOb, Scheme.Modules.Hom.app_smul, h1] at h2
  exact (IsGen.pr b g O hOb).inj h2

lemma glue {Y : Scheme.{0}} (M : Y.Modules) {V₀ V₁ : Y.Opens} (hV : ∀ y : Y, y ∈ V₀ ∨ y ∈ V₁)
    (x₀ : Γ(M, V₀)) (x₁ : Γ(M, V₁))
    (h : M.presheaf.map (homOfLE (inf_le_left : V₀ ⊓ V₁ ≤ V₀)).op x₀ =
      M.presheaf.map (homOfLE (inf_le_right : V₀ ⊓ V₁ ≤ V₁)).op x₁) :
    ∃ s : Γ(M, ⊤), M.presheaf.map (homOfLE (le_top : V₀ ≤ ⊤)).op s = x₀ ∧
      M.presheaf.map (homOfLE (le_top : V₁ ≤ ⊤)).op s = x₁ := by
  let F : TopCat.Sheaf Ab Y := ⟨M.presheaf, M.isSheaf⟩
  let U : Bool → Y.Opens := fun b => match b with | true => V₀ | false => V₁
  let sf : ∀ b : Bool, Γ(M, U b) := fun b => match b with | true => x₀ | false => x₁
  have hW : ∀ (W : Y.Opens) (h0 : W ≤ V₀) (h1 : W ≤ V₁),
      M.presheaf.map (homOfLE h0).op x₀ = M.presheaf.map (homOfLE h1).op x₁ := by
    intro W h0 h1
    have h2 := congrArg (M.presheaf.map (homOfLE (le_inf h0 h1)).op) h
    rw [mp_mp, mp_mp] at h2
    exact h2
  have hcomp : TopCat.Presheaf.IsCompatible F.1 U sf := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact (hW (V₁ ⊓ V₀) inf_le_right inf_le_left).symm
    · exact hW (V₀ ⊓ V₁) inf_le_left inf_le_right
    · rfl
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' F U ⊤ (fun _ => homOfLE le_top)
    (fun y _ => by
      rcases hV y with hy | hy
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, hy⟩
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hy⟩) sf hcomp
  exact ⟨s, hs true, hs false⟩

lemma pullSection_ne_zero {Y : Scheme.{0}} {M : Y.Modules} {V : Y.Opens} {τ : Γ(M, V)}
    (g : IsGen M V τ) {s : Γ(M, ⊤)}
    (h₀ : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = τ) (x : Y) (hx : x ∈ V) :
    pullSection (Y.fromSpecResidueField x) M s ≠ 0 := by
  intro h0
  let c := Y.fromSpecResidueField x
  have hO : (⊤ : (Spec (Y.residueField x)).Opens) ≤ c ⁻¹ᵁ V := by
    intro t _
    change Y.fromSpecResidueField x t ∈ V
    rw [Scheme.fromSpecResidueField_apply]
    exact hx
  have h1 : pr c M ⊤ ⊤ le_top s = 0 := by
    change ((Scheme.Modules.pullback c).obj M).presheaf.map _ (pullSection c M s) = 0
    rw [h0, map_zero]
  rw [pr_of_one c h₀ ⊤ hO] at h1
  have h2 := (IsGen.pr c g ⊤ hO).inj (r := 1) (r' := 0) (by rw [h1, smul_zero, smul_zero])
  haveI : Nonempty (⊤ : (Spec (Y.residueField x)).Opens) := by
    obtain ⟨t⟩ := (inferInstance : Nonempty (Spec (Y.residueField x)))
    exact ⟨⟨t, trivial⟩⟩
  exact one_ne_zero h2

lemma pullSection_eq_zero {Y : Scheme.{0}} {M : Y.Modules} {V : Y.Opens} {τ : Γ(M, V)}
    {s : Γ(M, ⊤)} {c : Γ(Y, V)}
    (h₁ : M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s = c • τ) (x : Y) (hx : x ∈ V)
    (hc : x ∉ Y.basicOpen c) :
    pullSection (Y.fromSpecResidueField x) M s = 0 := by
  let k := Y.fromSpecResidueField x
  have hO : (⊤ : (Spec (Y.residueField x)).Opens) ≤ k ⁻¹ᵁ V := by
    intro t _
    change Y.fromSpecResidueField x t ∈ V
    rw [Scheme.fromSpecResidueField_apply]
    exact hx
  have h1 := pr_of k h₁ ⊤ hO
  have h2 : k.appLE V ⊤ hO c = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff, Scheme.basicOpen_appLE]
    rw [eq_bot_iff]
    intro t ht
    have h3 : Y.fromSpecResidueField x t ∈ Y.basicOpen c := ht.2
    rw [Scheme.fromSpecResidueField_apply] at h3
    exact hc h3
  rw [h2, zero_smul] at h1
  exact (mp_id _ (pullSection k M s)).symm.trans h1


-- ============================================================================
-- Part 2: Constructing S, X, f : X ⟶ S and proving IsProper f
-- ============================================================================

noncomputable abbrev S : Scheme.{0} := Spec (.of R)
noncomputable abbrev U₀ : Scheme.{0} := Spec (.of A₀)
noncomputable abbrev U₀₁ : Scheme.{0} := Spec (.of A₀₁)

noncomputable def j₀ : U₀₁ ⟶ U₀ := Spec.map (CommRingCat.ofHom toA₀₁)
noncomputable def j₁ : U₀₁ ⟶ U₀ := Spec.map (CommRingCat.ofHom (phi.toRingHom.comp toA₀₁))

instance instIsOpenImmersionJ₀ : IsOpenImmersion j₀ := by
  letI : Algebra A₀ A₀₁ := toA₀₁.toAlgebra
  haveI : IsLocalization.Away uA₀ A₀₁ := isLocalization_A₀₁
  exact AlgebraicGeometry.IsOpenImmersion.of_isLocalization uA₀

instance instIsOpenImmersionJ₁ : IsOpenImmersion j₁ := by
  have heq : j₁ = Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ j₀ := by
    rw [j₁, j₀, CommRingCat.ofHom_comp, Spec.map_comp]
  rw [heq]
  haveI : IsIso (Spec.map (CommRingCat.ofHom phi.toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map phi.toCommRingCatIso.hom))
  exact IsOpenImmersion.comp (Spec.map (CommRingCat.ofHom phi.toRingHom)) j₀

instance : ∀ {i j : WalkingSpan} (e : i ⟶ j), IsOpenImmersion ((span j₀ j₁).map e) := by
  intro i j e
  change WalkingSpan.Hom i j at e
  cases e with
  | id _ => dsimp [span]; infer_instance
  | init p =>
    cases p with
    | left => exact instIsOpenImmersionJ₀
    | right => exact instIsOpenImmersionJ₁

instance : ∀ p : WalkingPair, Mono ((span j₀ j₁ ⋙ Scheme.forget).map (WidePushoutShape.Hom.init p)) := by
  intro p
  rw [CategoryTheory.mono_iff_injective]
  cases p with
  | left => exact j₀.isOpenEmbedding.injective
  | right => exact j₁.isOpenEmbedding.injective

noncomputable abbrev X : Scheme.{0} := Limits.pushout j₀ j₁

noncomputable def inlX : U₀ ⟶ X := Limits.pushout.inl j₀ j₁
noncomputable def inrX : U₀ ⟶ X := Limits.pushout.inr j₀ j₁

instance : IsOpenImmersion inlX :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span j₀ j₁) WalkingSpan.left))

instance : IsOpenImmersion inrX :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span j₀ j₁) WalkingSpan.right))

noncomputable def in01X : U₀₁ ⟶ X := j₀ ≫ inlX

instance : IsOpenImmersion in01X := IsOpenImmersion.comp j₀ inlX

lemma j₁_inrX : j₁ ≫ inrX = in01X := (Limits.pushout.condition).symm

noncomputable def W₀ : X.Opens := inlX.opensRange
noncomputable def W₁ : X.Opens := inrX.opensRange
noncomputable def W₀₁ : X.Opens := W₀ ⊓ W₁

lemma W₀_sup_W₁ : W₀ ⊔ W₁ = ⊤ := by
  ext x
  simp only [TopologicalSpace.Opens.coe_sup, Set.mem_union, TopologicalSpace.Opens.coe_top,
    Set.mem_univ, iff_true]
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span j₀ j₁) x
  cases i with
  | none =>
    left
    refine ⟨j₀ xi, ?_⟩
    exact congrFun (congrArg (fun (h : U₀₁ ⟶ X) => (h : U₀₁ → X))
      (colimit.w (span j₀ j₁) WalkingSpan.Hom.fst)) xi
  | some p =>
    cases p with
    | left => exact Or.inl ⟨xi, rfl⟩
    | right => exact Or.inr ⟨xi, rfl⟩

lemma in01X_opensRange : in01X.opensRange = W₀₁ := by
  ext x
  simp only [W₀₁, W₀, W₁, TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
    Scheme.Hom.mem_opensRange]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨j₀ z, rfl⟩, ⟨j₁ z, by
      change (j₁ ≫ inrX) z = (j₀ ≫ inlX) z
      rw [j₁_inrX]; rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have heq : colimit.ι (span j₀ j₁) WalkingSpan.left a =
        colimit.ι (span j₀ j₁) WalkingSpan.right b := ha.trans hb.symm
    obtain ⟨k, fi, fj, z, hza, hzb⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span j₀ j₁)).mp heq
    change WalkingSpan.Hom k WalkingSpan.left at fi
    change WalkingSpan.Hom k WalkingSpan.right at fj
    cases k with
    | none =>
      cases fi
      cases fj
      change j₀ z = a at hza
      exact ⟨z, by
        change inlX (j₀ z) = x
        rw [hza, ha]⟩
    | some p =>
      cases p
      · cases fj
      · cases fi

noncomputable def f₀ : U₀ ⟶ S := Spec.map (CommRingCat.ofHom RToA₀)

lemma j₀_f₀_eq_j₁_f₀ : j₀ ≫ f₀ = j₁ ≫ f₀ := by
  rw [j₀, j₁, f₀, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change toA₀₁ (RToA₀ r) = phi (toA₀₁ (RToA₀ r))
  have h1 : toA₀₁ (RToA₀ r) = RToA₀₁ r := by
    apply Trunc4.ext <;> simp [RToA₀, RToA₀₁, toA₀₁, Trunc4.C, Trunc4.map, Polynomial.toLaurent_C]
  rw [h1, phi_RToA₀₁]

noncomputable def f : X ⟶ S := Limits.pushout.desc f₀ f₀ j₀_f₀_eq_j₁_f₀

-- Proving IsProper f via Proj (R[x0, x1])
abbrev Poly2 : Type := MvPolynomial (Fin 2) R
abbrev 𝒜 : ℕ → Submodule R Poly2 := MvPolynomial.homogeneousSubmodule (Fin 2) R

noncomputable instance : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra

noncomputable abbrev P1 : Scheme.{0} := Proj 𝒜

lemma x0_mem_𝒜 : (MvPolynomial.X 0 : Poly2) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 0
lemma x1_mem_𝒜 : (MvPolynomial.X 1 : Poly2) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X R 1

noncomputable def RTo𝒜0 : CommRingCat.of R ⟶ CommRingCat.of (𝒜 0) :=
  CommRingCat.ofHom
    { toFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin 2) r⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }

noncomputable def 𝒜0ToR : CommRingCat.of (𝒜 0) ⟶ CommRingCat.of R :=
  CommRingCat.ofHom
    { toFun := fun a => MvPolynomial.constantCoeff a.1
      map_one' := map_one MvPolynomial.constantCoeff
      map_mul' := fun a b => map_mul MvPolynomial.constantCoeff a.1 b.1
      map_zero' := map_zero MvPolynomial.constantCoeff
      map_add' := fun a b => map_add MvPolynomial.constantCoeff a.1 b.1 }

lemma RTo𝒜0_𝒜0ToR : 𝒜0ToR ≫ RTo𝒜0 = 𝟙 (CommRingCat.of (𝒜 0)) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  rintro ⟨p, hp⟩
  apply Subtype.ext
  change MvPolynomial.C (MvPolynomial.constantCoeff p) = p
  rw [MvPolynomial.as_sum p]
  have hsupp : ∀ d ∈ p.support, d = 0 := by
    intro d hd
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _),
      Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
    have hd0 : d 0 = 0 := by omega
    have hd1 : d 1 = 0 := by omega
    ext i
    fin_cases i
    · exact hd0
    · exact hd1
  by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ p.support
  · have hsub : p.support = {0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, hsupp⟩
    rw [hsub, Finset.sum_singleton, MvPolynomial.monomial_zero']
    simp
  · have hsub : p.support = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun d hd => h0 (hsupp d hd ▸ hd))
    rw [hsub, Finset.sum_empty]
    simp

lemma 𝒜0ToR_RTo𝒜0 : RTo𝒜0 ≫ 𝒜0ToR = 𝟙 (CommRingCat.of R) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact MvPolynomial.constantCoeff_C (σ := Fin 2) r

instance : Algebra.FiniteType (𝒜 0) Poly2 := by
  classical
  refine ⟨⟨{(MvPolynomial.X 0 : Poly2), (MvPolynomial.X 1 : Poly2)}, ?_⟩⟩
  rw [eq_top_iff]
  have hall : ∀ p : Poly2, p ∈ Algebra.adjoin (𝒜 0)
      ({(MvPolynomial.X 0 : Poly2), (MvPolynomial.X 1 : Poly2)} : Finset Poly2) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      have : (MvPolynomial.C r : Poly2) = algebraMap (𝒜 0) Poly2 (RTo𝒜0 r) := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      fin_cases i
      · exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (by simp))
      · exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (by simp))
  exact fun p _ => hall p

noncomputable abbrev pP1 : P1 ⟶ S :=
  Proj.toSpecZero 𝒜 ≫ Spec.map RTo𝒜0

instance : IsProper pP1 := by
  haveI : IsProper (Proj.toSpecZero 𝒜) := inferInstance
  haveI : IsIso (Spec.map RTo𝒜0) := by
    refine ⟨Spec.map 𝒜0ToR, ?_, ?_⟩
    · rw [← Spec.map_comp, RTo𝒜0_𝒜0ToR, Spec.map_id]
    · rw [← Spec.map_comp, 𝒜0ToR_RTo𝒜0, Spec.map_id]
  exact inferInstance

-- Maps from Away 𝒜 x0 and Away 𝒜 x1 to Polynomial R
noncomputable def evPoly0 : Poly2 →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 1 else Polynomial.X)

noncomputable def evPoly1 : Poly2 →+* Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)

noncomputable def evLaur01 : Poly2 →+* LaurentPolynomial R :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i => if i = 0 then 1 else LaurentPolynomial.T 1)

noncomputable def valRingHom (x : Poly2) :
    HomogeneousLocalization.Away 𝒜 x →+* Localization.Away x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

lemma isUnit_evPoly0_x0 : IsUnit (evPoly0 (MvPolynomial.X 0)) := by
  have : evPoly0 (MvPolynomial.X 0) = 1 := by simp [evPoly0]
  rw [this]
  exact isUnit_one

lemma isUnit_evPoly1_x1 : IsUnit (evPoly1 (MvPolynomial.X 1)) := by
  have : evPoly1 (MvPolynomial.X 1) = 1 := by simp [evPoly1]
  rw [this]
  exact isUnit_one

lemma isUnit_evLaur01_mul :
    IsUnit (evLaur01 (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  rw [map_mul]
  simp only [evLaur01, MvPolynomial.eval₂Hom_X', ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, one_mul]
  exact ⟨⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    laurent_T_one_mul_neg_one, laurent_T_neg_one_mul_one⟩, rfl⟩

noncomputable def away0ToPoly : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) →+* Polynomial R :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 : Poly2))
    (x := (MvPolynomial.X 0 : Poly2)) (P := Polynomial R) (g := evPoly0) isUnit_evPoly0_x0).comp
    (valRingHom (MvPolynomial.X 0))

noncomputable def away1ToPoly : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1) →+* Polynomial R :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 1 : Poly2)) (P := Polynomial R) (g := evPoly1) isUnit_evPoly1_x1).comp
    (valRingHom (MvPolynomial.X 1))

noncomputable def away01ToLaur :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1) →+* LaurentPolynomial R :=
  (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2)) (P := LaurentPolynomial R) (g := evLaur01) isUnit_evLaur01_mul).comp
    (valRingHom (MvPolynomial.X 0 * MvPolynomial.X 1))

lemma lift_mk_eq {A P : Type} [CommSemiring A] [CommSemiring P] {x : A} {g : A →+* P}
    (hg : IsUnit (g x)) (a d : A) (hd : d ∈ Submonoid.powers x) (v : P) (h : g a = g d * v) :
    IsLocalization.Away.lift (S := Localization.Away x) x hg (Localization.mk a ⟨d, hd⟩) = v := by
  rw [Localization.mk_eq_mk']
  exact (IsLocalization.lift_mk'_spec _ _ _ _).mpr h

set_option maxHeartbeats 400000 in
lemma away0ToPoly_apply (z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)) (a d : Poly2)
    (hd : d ∈ Submonoid.powers (MvPolynomial.X 0 : Poly2))
    (hz : z.val = Localization.mk a ⟨d, hd⟩) (v : Polynomial R)
    (h : evPoly0 a = evPoly0 d * v) : away0ToPoly z = v := by
  change IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 : Poly2))
    (x := (MvPolynomial.X 0 : Poly2)) (P := Polynomial R) (g := evPoly0) isUnit_evPoly0_x0
    (HomogeneousLocalization.val z) = v
  have key := lift_mk_eq (A := Poly2) (P := Polynomial R) (x := (MvPolynomial.X 0 : Poly2)) (g := evPoly0) isUnit_evPoly0_x0 a d hd v h
  exact (congrArg (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 : Poly2))
    (x := (MvPolynomial.X 0 : Poly2)) (P := Polynomial R) (g := evPoly0) isUnit_evPoly0_x0) hz).trans key

set_option maxHeartbeats 400000 in
lemma away1ToPoly_apply (z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1)) (a d : Poly2)
    (hd : d ∈ Submonoid.powers (MvPolynomial.X 1 : Poly2))
    (hz : z.val = Localization.mk a ⟨d, hd⟩) (v : Polynomial R)
    (h : evPoly1 a = evPoly1 d * v) : away1ToPoly z = v := by
  change IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 1 : Poly2)) (P := Polynomial R) (g := evPoly1) isUnit_evPoly1_x1
    (HomogeneousLocalization.val z) = v
  have key := lift_mk_eq (A := Poly2) (P := Polynomial R) (x := (MvPolynomial.X 1 : Poly2)) (g := evPoly1) isUnit_evPoly1_x1 a d hd v h
  exact (congrArg (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 1 : Poly2)) (P := Polynomial R) (g := evPoly1) isUnit_evPoly1_x1) hz).trans key

set_option maxHeartbeats 400000 in
lemma away01ToLaur_apply
    (z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)) (a d : Poly2)
    (hd : d ∈ Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2))
    (hz : z.val = Localization.mk a ⟨d, hd⟩) (v : LaurentPolynomial R)
    (h : evLaur01 a = evLaur01 d * v) : away01ToLaur z = v := by
  change IsLocalization.Away.lift
    (S := Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2)) (P := LaurentPolynomial R)
    (g := evLaur01) isUnit_evLaur01_mul (HomogeneousLocalization.val z) = v
  have key := lift_mk_eq (A := Poly2) (P := LaurentPolynomial R) (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2)) (g := evLaur01) isUnit_evLaur01_mul a d hd v h
  exact (congrArg (IsLocalization.Away.lift (S := Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2))
    (x := (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly2)) (P := LaurentPolynomial R) (g := evLaur01) isUnit_evLaur01_mul) hz).trans key

lemma away0ToPoly_surjective : Function.Surjective away0ToPoly := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n r =>
    have hnum : MvPolynomial.C r * MvPolynomial.X 1 ^ n ∈ 𝒜 n := by
      have h1 : (MvPolynomial.X 1 : Poly2) ^ n ∈ 𝒜 n := by
        simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow n
      have h0 : (MvPolynomial.C r : Poly2) ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C (Fin 2) r
      simpa using SetLike.mul_mem_graded h0 h1
    have hden : (MvPolynomial.X 0 : Poly2) ^ n ∈ 𝒜 n := by
      simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow n
    refine ⟨HomogeneousLocalization.mk ⟨n, ⟨_, hnum⟩, ⟨MvPolynomial.X 0 ^ n, hden⟩, ⟨n, rfl⟩⟩, ?_⟩
    refine away0ToPoly_apply _ (MvPolynomial.C r * MvPolynomial.X 1 ^ n) (MvPolynomial.X 0 ^ n) ⟨n, rfl⟩
      (HomogeneousLocalization.val_mk _) _ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [evPoly0]

lemma away1ToPoly_surjective : Function.Surjective away1ToPoly := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | monomial n r =>
    have hnum : MvPolynomial.C r * MvPolynomial.X 0 ^ n ∈ 𝒜 n := by
      have h1 : (MvPolynomial.X 0 : Poly2) ^ n ∈ 𝒜 n := by
        simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow n
      have h0 : (MvPolynomial.C r : Poly2) ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C (Fin 2) r
      simpa using SetLike.mul_mem_graded h0 h1
    have hden : (MvPolynomial.X 1 : Poly2) ^ n ∈ 𝒜 n := by
      simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow n
    refine ⟨HomogeneousLocalization.mk ⟨n, ⟨_, hnum⟩, ⟨MvPolynomial.X 1 ^ n, hden⟩, ⟨n, rfl⟩⟩, ?_⟩
    refine away1ToPoly_apply _ (MvPolynomial.C r * MvPolynomial.X 0 ^ n) (MvPolynomial.X 1 ^ n) ⟨n, rfl⟩
      (HomogeneousLocalization.val_mk _) _ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [evPoly1]

lemma RingHom.finite_of_surjective {A B : Type*} [CommRing A] [CommRing B]
    {g : A →+* B} (hg : Function.Surjective g) : g.Finite := by
  letI : Algebra A B := g.toAlgebra
  refine ⟨⟨{1}, ?_⟩⟩
  rw [eq_top_iff]
  intro b _
  obtain ⟨a, rfl⟩ := hg b
  have : g a = a • (1 : B) := by change g a = g a * 1; rw [mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

noncomputable def away0ToA₀ : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) →+* A₀ :=
  (Trunc4.C (B := Polynomial R)).comp away0ToPoly

noncomputable def away1ToA₀ : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1) →+* A₀ :=
  (Trunc4.C (B := Polynomial R)).comp away1ToPoly

noncomputable def away01ToA₀₁ :
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1) →+* A₀₁ :=
  (Trunc4.C (B := LaurentPolynomial R)).comp away01ToLaur

lemma away0ToA₀_finite : away0ToA₀.Finite :=
  RingHom.finite_stableUnderComposition _ _
    (RingHom.finite_of_surjective away0ToPoly_surjective) (Trunc4.C_finite (B := Polynomial R))

lemma away1ToA₀_finite : away1ToA₀.Finite :=
  RingHom.finite_stableUnderComposition _ _
    (RingHom.finite_of_surjective away1ToPoly_surjective) (Trunc4.C_finite (B := Polynomial R))

-- Helper for homogeneous polynomial scaling
lemma evLaur01_eq_T_pow_mul_invLaurent (n : ℕ) (p : Poly2) (hp : p ∈ 𝒜 n) :
    evLaur01 p = LaurentPolynomial.T (n : ℤ) * invLaurent (Polynomial.toLaurent (evPoly1 p)) := by
  have h1 : invLaurent.toRingHom.comp (Polynomial.toLaurent.comp evPoly1) =
      MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i => if i = 0 then LaurentPolynomial.T (-1) else 1) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evPoly1, Polynomial.toLaurent_C, invLaurent_C]
    · intro i; fin_cases i <;> simp [evPoly1, Polynomial.toLaurent_X, invLaurent_T]
  change evLaur01 p = LaurentPolynomial.T (n : ℤ) *
    (invLaurent.toRingHom.comp (Polynomial.toLaurent.comp evPoly1)) p
  rw [h1]
  rw [MvPolynomial.as_sum p]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 = n := by
    have hsum := hp (MvPolynomial.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _),
      Pi.one_apply, smul_eq_mul, mul_one] at hsum
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hsum
    exact hsum
  simp only [evLaur01, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, one_pow, one_mul, mul_one]
  rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
  have hT : (LaurentPolynomial.T (n : ℤ) : LaurentPolynomial R) *
      LaurentPolynomial.T ((d 0 : ℤ) * (-1)) = LaurentPolynomial.T ((d 1 : ℤ) * 1) := by
    rw [← LaurentPolynomial.T_add]
    congr 1
    omega
  rw [← hT]
  exact mul_left_comm (G := LaurentPolynomial R) _ _ _

lemma evLaur01_x0 : evLaur01 (MvPolynomial.X 0) = 1 := by simp [evLaur01]

lemma evLaur01_x1 : evLaur01 (MvPolynomial.X 1) = LaurentPolynomial.T 1 := by simp [evLaur01]

lemma toLaurent_away0ToPoly :
    Polynomial.toLaurent.comp away0ToPoly =
      away01ToLaur.comp (HomogeneousLocalization.awayMap 𝒜 x1_mem_𝒜 rfl) := by
  apply RingHom.ext
  intro z
  obtain ⟨⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, k, hk⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change (MvPolynomial.X 0 : Poly2) ^ k = den at hk
  subst hk
  have h0 : Polynomial.toLaurent.comp evPoly0 = evLaur01 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [evPoly0, evLaur01, Polynomial.toLaurent_C]
    · intro i; fin_cases i <;> simp [evPoly0, evLaur01, Polynomial.toLaurent_X]
  have hnum_eq : Polynomial.toLaurent (evPoly0 num) = evLaur01 num :=
    congrArg (fun h => h num) h0
  have hl := away0ToPoly_apply
    (HomogeneousLocalization.mk ⟨n, ⟨num, hnum⟩, ⟨MvPolynomial.X 0 ^ k, hden⟩, ⟨k, rfl⟩⟩)
    num (MvPolynomial.X 0 ^ k) ⟨k, rfl⟩ (HomogeneousLocalization.val_mk _) (evPoly0 num)
    (by simp [evPoly0])
  refine (congrArg Polynomial.toLaurent hl).trans ?_
  symm
  refine away01ToLaur_apply _ _ _ _ (HomogeneousLocalization.val_awayMap_mk 𝒜 x1_mem_𝒜 rfl
    n ⟨num, hnum⟩ k hden) _ ?_
  rw [hnum_eq]
  change evLaur01 (num * MvPolynomial.X 1 ^ k) = _
  rw [map_mul, map_pow, map_pow, map_mul, evLaur01_x0, evLaur01_x1, one_mul]
  exact mul_comm (G := LaurentPolynomial R) _ _

lemma invLaurent_toLaurent_away1ToPoly :
    invLaurent.toRingHom.comp (Polynomial.toLaurent.comp away1ToPoly) =
      away01ToLaur.comp (HomogeneousLocalization.awayMap 𝒜 x0_mem_𝒜 (mul_comm _ _)) := by
  apply RingHom.ext
  intro z
  obtain ⟨⟨n, ⟨num, hnum⟩, ⟨den, hden⟩, k, hk⟩, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change (MvPolynomial.X 1 : Poly2) ^ k = den at hk
  subst hk
  have hkn : k = n := by
    have hpow : (MvPolynomial.X 1 ^ k : Poly2).IsHomogeneous k := by
      simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow k
    refine MvPolynomial.IsHomogeneous.inj_right hpow hden fun h0 => ?_
    have h1 : evPoly1 (MvPolynomial.X 1 ^ k) = 1 := by simp [evPoly1]
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  subst hkn
  have hl := away1ToPoly_apply
    (HomogeneousLocalization.mk ⟨k, ⟨num, hnum⟩, ⟨MvPolynomial.X 1 ^ k, hden⟩, ⟨k, rfl⟩⟩)
    num (MvPolynomial.X 1 ^ k) ⟨k, rfl⟩ (HomogeneousLocalization.val_mk _) (evPoly1 num)
    (by simp [evPoly1])
  refine (congrArg (fun p => invLaurent (Polynomial.toLaurent p)) hl).trans ?_
  symm
  refine away01ToLaur_apply _ _ _ _ (HomogeneousLocalization.val_awayMap_mk 𝒜 x0_mem_𝒜 (mul_comm _ _)
    k ⟨num, hnum⟩ k hden) _ ?_
  change evLaur01 (num * MvPolynomial.X 0 ^ k) = _
  rw [map_mul, map_pow, map_pow, map_mul, evLaur01_x0, evLaur01_x1, one_mul, one_pow, mul_one,
    evLaur01_eq_T_pow_mul_invLaurent k num hnum, LaurentPolynomial.T_pow, mul_one]

-- Morphism pi : X ⟶ P1
noncomputable def pi0 : U₀ ⟶ P1 :=
  Spec.map (CommRingCat.ofHom (away0ToA₀)) ≫
    Proj.awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos

noncomputable def pi1 : U₀ ⟶ P1 :=
  Spec.map (CommRingCat.ofHom (away1ToA₀)) ≫
    Proj.awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos

lemma j₀_pi0_ring :
    j₀ ≫ Spec.map (CommRingCat.ofHom away0ToA₀) =
      Spec.map (CommRingCat.ofHom away01ToA₀₁) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 x1_mem_𝒜 rfl)) := by
  rw [j₀, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  apply Trunc4.ext
  · exact congrArg (fun h => h z) toLaurent_away0ToPoly
  · simp [toA₀₁, Trunc4.map, Trunc4.C, away0ToA₀, away01ToA₀₁]
  · simp [toA₀₁, Trunc4.map, Trunc4.C, away0ToA₀, away01ToA₀₁]
  · simp [toA₀₁, Trunc4.map, Trunc4.C, away0ToA₀, away01ToA₀₁]

lemma j₁_pi1_ring :
    j₁ ≫ Spec.map (CommRingCat.ofHom away1ToA₀) =
      Spec.map (CommRingCat.ofHom away01ToA₀₁) ≫
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 x0_mem_𝒜 (mul_comm _ _))) := by
  rw [j₁, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  apply Trunc4.ext
  · exact congrArg (fun h => h z) invLaurent_toLaurent_away1ToPoly
  · simp [phi, toA₀₁, Trunc4.map, Trunc4.C, away1ToA₀, away01ToA₀₁]
  · simp [phi, toA₀₁, Trunc4.map, Trunc4.C, away1ToA₀, away01ToA₀₁]
  · simp [phi, toA₀₁, Trunc4.map, Trunc4.C, away1ToA₀, away01ToA₀₁]

lemma awayι_congr {x : Poly2} {m : ℕ} (h1 h2 : x ∈ 𝒜 m) (hm1 hm2 : 0 < m) :
    Proj.awayι 𝒜 x h1 hm1 = Proj.awayι 𝒜 x h2 hm2 := rfl

set_option maxHeartbeats 800000 in
lemma j₀_pi0_eq_j₁_pi1 : j₀ ≫ pi0 = j₁ ≫ pi1 := by
  rw [pi0, pi1, ← Category.assoc, j₀_pi0_ring, ← Category.assoc, j₁_pi1_ring,
    Category.assoc, Category.assoc]
  congr 1
  exact (Proj.SpecMap_awayMap_awayι 𝒜 x0_mem_𝒜 Nat.one_pos x1_mem_𝒜 rfl).trans
    ((awayι_congr _ _ _ _).trans
      (Proj.SpecMap_awayMap_awayι 𝒜 x1_mem_𝒜 Nat.one_pos x0_mem_𝒜 (mul_comm _ _)).symm)

noncomputable def piX : X ⟶ P1 := Limits.pushout.desc pi0 pi1 j₀_pi0_eq_j₁_pi1

lemma inlX_piX : inlX ≫ piX = pi0 := Limits.pushout.inl_desc _ _ _

lemma inrX_piX : inrX ≫ piX = pi1 := Limits.pushout.inr_desc _ _ _

lemma piX_comp_pP1 : piX ≫ pP1 = f := by
  apply Limits.pushout.hom_ext
  · simp only [piX, f, Limits.pushout.inl_desc_assoc, Limits.pushout.inl_desc, pi0, pP1]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Trunc4.ext
    · change away0ToPoly (HomogeneousLocalization.fromZeroRingHom 𝒜
        (Submonoid.powers (MvPolynomial.X 0 : Poly2)) (RTo𝒜0 r)) = Polynomial.C r
      have hval : (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers (MvPolynomial.X 0 : Poly2)) (RTo𝒜0 r)).val =
          algebraMap Poly2 (Localization.Away (MvPolynomial.X 0 : Poly2)) (MvPolynomial.C r) := by
        change Localization.mk (MvPolynomial.C r) 1 = _
        rw [Localization.mk_one_eq_algebraMap]
      simp only [away0ToPoly, RingHom.coe_comp, Function.comp_apply, valRingHom,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hval, IsLocalization.Away.lift_eq]
      simp [evPoly0]
    · rfl
    · rfl
    · rfl
  · simp only [piX, f, Limits.pushout.inr_desc_assoc, Limits.pushout.inr_desc, pi1, pP1]
    rw [Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    apply Trunc4.ext
    · change away1ToPoly (HomogeneousLocalization.fromZeroRingHom 𝒜
        (Submonoid.powers (MvPolynomial.X 1 : Poly2)) (RTo𝒜0 r)) = Polynomial.C r
      have hval : (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers (MvPolynomial.X 1 : Poly2)) (RTo𝒜0 r)).val =
          algebraMap Poly2 (Localization.Away (MvPolynomial.X 1 : Poly2)) (MvPolynomial.C r) := by
        change Localization.mk (MvPolynomial.C r) 1 = _
        rw [Localization.mk_one_eq_algebraMap]
      simp only [away1ToPoly, RingHom.coe_comp, Function.comp_apply, valRingHom,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hval, IsLocalization.Away.lift_eq]
      simp [evPoly1]
    · rfl
    · rfl
    · rfl

-- Open cover of P1 by D+(x0) and D+(x1)
noncomputable def P1Cover : P1.OpenCover where
  I₀ := Bool
  X b := if b then Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0)))
         else Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1)))
  f b := match b with
    | true => Proj.awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos
    | false => Proj.awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun b => by cases b <;> infer_instance⟩
    by_cases hx0 : (MvPolynomial.X 0 : Poly2) ∈ x.asHomogeneousIdeal
    · have hx1 : (MvPolynomial.X 1 : Poly2) ∉ x.asHomogeneousIdeal := by
        intro hx1
        apply x.not_irrelevant_le
        rw [HomogeneousIdeal.irrelevant_le]
        intro n hn p hp
        rw [MvPolynomial.as_sum p]
        refine Ideal.sum_mem _ fun d hd => ?_
        have hdeg := hp (MvPolynomial.mem_support_iff.mp hd)
        simp only [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _),
          Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
        have hex : 0 < d 0 ∨ 0 < d 1 := by omega
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        rcases hex with h0 | h1
        · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
            (Ideal.pow_mem_of_mem _ hx0 _ h0))
        · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
            (Ideal.pow_mem_of_mem _ hx1 _ h1))
      have hx_mem : x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 1) := hx1
      rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos] at hx_mem
      obtain ⟨y, hy⟩ := hx_mem
      exact ⟨false, y, hy⟩
    · have hx_mem : x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0) := hx0
      rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos] at hx_mem
      obtain ⟨y, hy⟩ := hx_mem
      exact ⟨true, y, hy⟩

lemma opens_mem_sup {Y : Scheme.{0}} {U V : Y.Opens} {x : Y} :
    x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

lemma opens_mem_top {Y : Scheme.{0}} (x : Y) : x ∈ (⊤ : Y.Opens) := trivial

lemma preimage_basicOpen_x0 :
    piX ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 0) = W₀ := by
  ext x
  change piX x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0) ↔ x ∈ Set.range inlX
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := opens_mem_sup.mp
      (W₀_sup_W₁.symm ▸ opens_mem_top x)
    · exact ⟨a, rfl⟩
    · -- b ∈ U₀ maps via inrX into P1, and lands in D+(x0)
      have hb : pi1 b ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0) := by
        rw [← inrX_piX, Scheme.Hom.comp_apply]
        exact hx
      -- pi1 b = awayι x1 (Spec.map (away1ToA₀) b)
      -- It lies in D+(x0) iff uA₀ ∉ b.asIdeal
      have hu : uA₀ ∉ b.asIdeal := by
        intro hu
        let z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1) :=
          HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 0, x0_mem_𝒜⟩,
            ⟨MvPolynomial.X 1, x1_mem_𝒜⟩, ⟨1, pow_one _⟩⟩
        have hz_map : (away1ToA₀) z = uA₀ := by
          apply Trunc4.ext
          · change away1ToPoly z = Polynomial.X
            exact away1ToPoly_apply z (MvPolynomial.X 0) (MvPolynomial.X 1) ⟨1, pow_one _⟩
              (HomogeneousLocalization.val_mk _) _ (by simp [evPoly1])
          · rfl
          · rfl
          · rfl
        have hz_mem : z ∈ (Spec.map (CommRingCat.ofHom (away1ToA₀)) b).asIdeal := by
          change (away1ToA₀) z ∈ b.asIdeal
          rw [hz_map]
          exact hu
        have hmem_x0 : (MvPolynomial.X 0 : Poly2) ∈ (pi1 b).asHomogeneousIdeal := by
          by_contra hnot
          have hmem : Spec.map (CommRingCat.ofHom (away1ToA₀)) b ∈
              Proj.awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos ⁻¹ᵁ
                Proj.basicOpen 𝒜 (MvPolynomial.X 0) := hnot
          rw [Proj.awayι_preimage_basicOpen 𝒜 x1_mem_𝒜 Nat.one_pos x0_mem_𝒜 Nat.one_pos] at hmem
          have hz_eq : HomogeneousLocalization.Away.isLocalizationElem x1_mem_𝒜 x0_mem_𝒜 = z := by
            apply HomogeneousLocalization.val_injective
            simp [HomogeneousLocalization.Away.isLocalizationElem, z,
              HomogeneousLocalization.val_mk, pow_one]
          rw [hz_eq] at hmem
          exact hmem hz_mem
        exact hb hmem_x0
      -- Since uA₀ ∉ b.asIdeal, b is in the range of j₁
      have hb_range : b ∈ Set.range j₁ := by
        have hb_j0 : b ∈ Set.range j₀ := by
          letI : Algebra A₀ A₀₁ := toA₀₁.toAlgebra
          haveI : IsLocalization.Away uA₀ A₀₁ := isLocalization_A₀₁
          have hmem : b ∈ Set.range (PrimeSpectrum.comap (algebraMap A₀ A₀₁)) := by
            rw [PrimeSpectrum.localization_away_comap_range A₀₁ uA₀]
            exact hu
          exact hmem
        obtain ⟨z, hz⟩ := hb_j0
        refine ⟨Spec.map (CommRingCat.ofHom phi.symm.toRingHom) z, ?_⟩
        have heq : j₁ = Spec.map phi.toCommRingCatIso.hom ≫ j₀ := by
          rw [j₁, j₀, CommRingCat.ofHom_comp, Spec.map_comp]; rfl
        rw [heq]
        have hcomp : Spec.map phi.toCommRingCatIso.inv ≫ Spec.map phi.toCommRingCatIso.hom = 𝟙 U₀₁ := by
          rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
        change (Spec.map phi.toCommRingCatIso.inv ≫ Spec.map phi.toCommRingCatIso.hom ≫ j₀) z = b
        rw [← Category.assoc, hcomp, Category.id_comp, hz]
      obtain ⟨z, rfl⟩ := hb_range
      refine ⟨j₀ z, ?_⟩
      exact congrArg (fun h : U₀₁ ⟶ X => h z) j₁_inrX.symm
  · rintro ⟨a, rfl⟩
    rw [← Scheme.Hom.comp_apply, inlX_piX, pi0]
    rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos]
    exact ⟨Spec.map (CommRingCat.ofHom (away0ToA₀)) a, rfl⟩

lemma preimage_basicOpen_x1 :
    piX ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X 1) = W₁ := by
  ext x
  change piX x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 1) ↔ x ∈ Set.range inrX
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := opens_mem_sup.mp
      (W₀_sup_W₁.symm ▸ opens_mem_top x)
    · have ha : pi0 a ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 1) := by
        rw [← inlX_piX, Scheme.Hom.comp_apply]
        exact hx
      have hu : uA₀ ∉ a.asIdeal := by
        intro hu
        let z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) :=
          HomogeneousLocalization.mk ⟨1, ⟨MvPolynomial.X 1, x1_mem_𝒜⟩,
            ⟨MvPolynomial.X 0, x0_mem_𝒜⟩, ⟨1, pow_one _⟩⟩
        have hz_map : (away0ToA₀) z = uA₀ := by
          apply Trunc4.ext
          · change away0ToPoly z = Polynomial.X
            exact away0ToPoly_apply z (MvPolynomial.X 1) (MvPolynomial.X 0) ⟨1, pow_one _⟩
              (HomogeneousLocalization.val_mk _) _ (by simp [evPoly0])
          · rfl
          · rfl
          · rfl
        have hz_mem : z ∈ (Spec.map (CommRingCat.ofHom (away0ToA₀)) a).asIdeal := by
          change (away0ToA₀) z ∈ a.asIdeal
          rw [hz_map]
          exact hu
        have hmem_x1 : (MvPolynomial.X 1 : Poly2) ∈ (pi0 a).asHomogeneousIdeal := by
          by_contra hnot
          have hmem : Spec.map (CommRingCat.ofHom (away0ToA₀)) a ∈
              Proj.awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos ⁻¹ᵁ
                Proj.basicOpen 𝒜 (MvPolynomial.X 1) := hnot
          rw [Proj.awayι_preimage_basicOpen 𝒜 x0_mem_𝒜 Nat.one_pos x1_mem_𝒜 Nat.one_pos] at hmem
          have hz_eq : HomogeneousLocalization.Away.isLocalizationElem x0_mem_𝒜 x1_mem_𝒜 = z := by
            apply HomogeneousLocalization.val_injective
            simp [HomogeneousLocalization.Away.isLocalizationElem, z,
              HomogeneousLocalization.val_mk, pow_one]
          rw [hz_eq] at hmem
          exact hmem hz_mem
        exact ha hmem_x1
      have ha_range : a ∈ Set.range j₀ := by
        letI : Algebra A₀ A₀₁ := toA₀₁.toAlgebra
        haveI : IsLocalization.Away uA₀ A₀₁ := isLocalization_A₀₁
        have hmem : a ∈ Set.range (PrimeSpectrum.comap (algebraMap A₀ A₀₁)) := by
          rw [PrimeSpectrum.localization_away_comap_range A₀₁ uA₀]
          exact hu
        exact hmem
      obtain ⟨z, rfl⟩ := ha_range
      refine ⟨j₁ z, ?_⟩
      exact congrArg (fun h : U₀₁ ⟶ X => h z) j₁_inrX
    · exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    rw [← Scheme.Hom.comp_apply, inrX_piX, pi1]
    rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos]
    exact ⟨Spec.map (CommRingCat.ofHom (away1ToA₀)) b, rfl⟩

lemma isProper_piX : IsProper piX := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) P1Cover ?_
  intro b
  cases b with
  | true =>
    have hpb := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom away0ToA₀)) inlX
      (Proj.awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos) piX inlX_piX
      (by rw [Proj.opensRange_awayι, preimage_basicOpen_x0, W₀])).flip
    haveI : IsFinite (Spec.map (CommRingCat.ofHom away0ToA₀)) :=
      (IsFinite.SpecMap_iff _).mpr away0ToA₀_finite
    change IsProper (Limits.pullback.snd piX
      (Proj.awayι 𝒜 (MvPolynomial.X 0) x0_mem_𝒜 Nat.one_pos))
    rw [← hpb.isoPullback_inv_snd]
    infer_instance
  | false =>
    have hpb := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom away1ToA₀)) inrX
      (Proj.awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos) piX inrX_piX
      (by rw [Proj.opensRange_awayι, preimage_basicOpen_x1, W₁])).flip
    haveI : IsFinite (Spec.map (CommRingCat.ofHom away1ToA₀)) :=
      (IsFinite.SpecMap_iff _).mpr away1ToA₀_finite
    change IsProper (Limits.pullback.snd piX
      (Proj.awayι 𝒜 (MvPolynomial.X 1) x1_mem_𝒜 Nat.one_pos))
    rw [← hpb.isoPullback_inv_snd]
    infer_instance

lemma isProper_f : IsProper f := by
  haveI : IsProper piX := isProper_piX
  rw [← piX_comp_pP1]
  infer_instance


-- ============================================================================
-- Part 5: gluing two trivial modules along an open immersion
-- ============================================================================

lemma appLE_bij {Y Z : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j] (U : Z.Opens) (O : Y.Opens)
    (hU : U ≤ j.opensRange) (h : O ≤ j ⁻¹ᵁ U) (h' : j ⁻¹ᵁ U ≤ O) :
    Function.Bijective (j.appLE U O h) := by
  obtain rfl : O = j ⁻¹ᵁ U := le_antisymm h h'
  rw [Scheme.Hom.appLE_eq_app]
  haveI := j.isIso_app U hU
  exact (ConcreteCategory.isIso_iff_bijective (j.app U)).mp inferInstance

lemma le_pre {Y Z T : Scheme.{0}} {i : Y ⟶ Z} {j : T ⟶ Y} {k : T ⟶ Z} (h : j ≫ i = k)
    (U : Z.Opens) : k ⁻¹ᵁ U ≤ j ⁻¹ᵁ (i ⁻¹ᵁ U) := by
  subst h; exact le_rfl

lemma pre_le {Y Z T : Scheme.{0}} {i : Y ⟶ Z} {j : T ⟶ Y} {k : T ⟶ Z} (h : j ≫ i = k)
    (U : Z.Opens) : j ⁻¹ᵁ (i ⁻¹ᵁ U) ≤ k ⁻¹ᵁ U := by
  subst h; exact le_rfl

/-- The restriction map between pushed forward unit modules, twisted by a section. -/
noncomputable def resFun {Y Z T : Scheme.{0}} (i : Y ⟶ Z) (j : T ⟶ Y) (k : T ⟶ Z)
    (h : j ≫ i = k) (g : Γ(T, ⊤)) (U : Z.Opens) (x : Γ(Y, i ⁻¹ᵁ U)) : Γ(T, k ⁻¹ᵁ U) :=
  T.presheaf.map (homOfLE (le_top : k ⁻¹ᵁ U ≤ ⊤)).op g *
    j.appLE (i ⁻¹ᵁ U) (k ⁻¹ᵁ U) (le_pre h U) x

noncomputable def resHom {Y Z T : Scheme.{0}} (i : Y ⟶ Z) (j : T ⟶ Y) (k : T ⟶ Z)
    (h : j ≫ i = k) (g : Γ(T, ⊤)) :
    (Scheme.Modules.pushforward i).obj (un Y) ⟶ (Scheme.Modules.pushforward k).obj (un T) :=
  (Scheme.Modules.pushforward i).map
      (genHom ((Scheme.Modules.pushforward j).obj (un T)) (show Γ(T, j ⁻¹ᵁ ⊤) from g)) ≫
    (Scheme.Modules.pushforwardComp j i).hom.app (un T) ≫
    (Scheme.Modules.pushforwardCongr h).hom.app (un T)

lemma resHom_app {Y Z T : Scheme.{0}} (i : Y ⟶ Z) (j : T ⟶ Y) (k : T ⟶ Z)
    (h : j ≫ i = k) (g : Γ(T, ⊤)) (U : Z.Opens) (x : Γ(Y, i ⁻¹ᵁ U)) :
    (resHom i j k h g).app U x = resFun i j k h g U x := by
  subst h
  have h1 : (resHom i j (j ≫ i) rfl g).app U x =
      T.presheaf.map (𝟙 (op (j ⁻¹ᵁ (i ⁻¹ᵁ U))))
        (j.app (i ⁻¹ᵁ U) x * T.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ (i ⁻¹ᵁ U) ≤ ⊤)).op g) := rfl
  have h2 : j.appLE (i ⁻¹ᵁ U) (j ⁻¹ᵁ (i ⁻¹ᵁ U)) le_rfl x = j.app (i ⁻¹ᵁ U) x :=
    congrArg (fun m : Γ(Y, i ⁻¹ᵁ U) ⟶ Γ(T, j ⁻¹ᵁ (i ⁻¹ᵁ U)) => m x)
      (Scheme.Hom.appLE_eq_app (f := j) (U := i ⁻¹ᵁ U))
  rw [h1, T.presheaf.map_id, ← h2]
  exact mul_comm (G := Γ(T, j ⁻¹ᵁ (i ⁻¹ᵁ U))) _ _

lemma resFun_bij {Y Z T : Scheme.{0}} (i : Y ⟶ Z) (j : T ⟶ Y) (k : T ⟶ Z)
    [IsOpenImmersion j] (h : j ≫ i = k) {g : Γ(T, ⊤)} (hg : IsUnit g) (U : Z.Opens)
    (hU : i ⁻¹ᵁ U ≤ j.opensRange) : Function.Bijective (resFun i j k h g U) := by
  have hu : IsUnit (T.presheaf.map (homOfLE (le_top : k ⁻¹ᵁ U ≤ ⊤)).op g) :=
    hg.map (T.presheaf.map (homOfLE (le_top : k ⁻¹ᵁ U ≤ ⊤)).op).hom
  exact (IsUnit.isUnit_iff_mulLeft_bijective.mp hu).comp
    (appLE_bij j _ _ hU (le_pre h U) (pre_le h U))

lemma sec_pullback {Z : Scheme.{0}} {A B C : Z.Modules} (a : A ⟶ C) (b : B ⟶ C) (U : Z.Opens) :
    (∀ x y : Γ(Limits.pullback a b, U),
      (Limits.pullback.fst a b).app U x = (Limits.pullback.fst a b).app U y →
      (Limits.pullback.snd a b).app U x = (Limits.pullback.snd a b).app U y → x = y) ∧
    (∀ (x : Γ(A, U)) (y : Γ(B, U)), a.app U x = b.app U y →
      ∃ z : Γ(Limits.pullback a b, U), (Limits.pullback.fst a b).app U z = x ∧
        (Limits.pullback.snd a b).app U z = y) := by
  have h1 := (IsPullback.of_hasPullback a b).map (Scheme.Modules.toPresheaf Z)
  have h2 := h1.map ((CategoryTheory.evaluation Z.Opensᵒᵖ Ab).obj (op U))
  have h3 := h2.map (CategoryTheory.forget Ab)
  exact ⟨fun x y hx hy => Limits.Types.ext_of_isPullback h3 hx hy,
    fun x y hxy => Limits.Types.exists_of_isPullback h3 x y hxy⟩

lemma glue_module {X Y₀ Y₁ T : Scheme.{0}} (i₀ : Y₀ ⟶ X) (i₁ : Y₁ ⟶ X) (j₀ : T ⟶ Y₀)
    (j₁ : T ⟶ Y₁) (k : T ⟶ X) [IsOpenImmersion i₀] [IsOpenImmersion i₁] [IsOpenImmersion j₀]
    [IsOpenImmersion j₁] [IsOpenImmersion k] (h₀ : j₀ ≫ i₀ = k) (h₁ : j₁ ≫ i₁ = k)
    (hk : i₀.opensRange ⊓ i₁.opensRange ≤ k.opensRange) (g : Γ(T, ⊤)) (hg : IsUnit g) :
    ∃ (L : X.Modules) (σ₀ : Γ(L, i₀.opensRange)) (σ₁ : Γ(L, i₁.opensRange)),
      IsGen L i₀.opensRange σ₀ ∧ IsGen L i₁.opensRange σ₁ ∧
      ∀ G : Γ(X, i₀.opensRange ⊓ i₁.opensRange),
        k.app (i₀.opensRange ⊓ i₁.opensRange) G = T.presheaf.map (homOfLE le_top).op g →
        L.presheaf.map (homOfLE (inf_le_right : i₀.opensRange ⊓ i₁.opensRange ≤ _)).op σ₁ =
          G • L.presheaf.map (homOfLE (inf_le_left : i₀.opensRange ⊓ i₁.opensRange ≤ _)).op σ₀ := by
  let a := resHom i₀ j₀ k h₀ 1
  let b := resHom i₁ j₁ k h₁ g
  have hr₀ : ∀ V : X.Opens, V ≤ i₁.opensRange → i₀ ⁻¹ᵁ V ≤ j₀.opensRange := by
    intro V hV y hy
    obtain ⟨t, ht⟩ := hk ⟨⟨y, rfl⟩, hV hy⟩
    refine ⟨t, i₀.injective ?_⟩
    rw [← ht, ← h₀, Scheme.Hom.comp_apply]
  have hr₁ : ∀ V : X.Opens, V ≤ i₀.opensRange → i₁ ⁻¹ᵁ V ≤ j₁.opensRange := by
    intro V hV y hy
    obtain ⟨t, ht⟩ := hk ⟨hV hy, ⟨y, rfl⟩⟩
    refine ⟨t, i₁.injective ?_⟩
    rw [← ht, ← h₁, Scheme.Hom.comp_apply]
  have ha : ∀ V : X.Opens, V ≤ i₁.opensRange → Function.Bijective (a.app V) := by
    intro V hV
    have e : (fun x => a.app V x) = resFun i₀ j₀ k h₀ 1 V := funext (resHom_app i₀ j₀ k h₀ 1 V)
    change Function.Bijective (fun x => a.app V x)
    rw [e]
    exact resFun_bij i₀ j₀ k h₀ isUnit_one V (hr₀ V hV)
  have hb : ∀ V : X.Opens, V ≤ i₀.opensRange → Function.Bijective (b.app V) := by
    intro V hV
    have e : (fun x => b.app V x) = resFun i₁ j₁ k h₁ g V := funext (resHom_app i₁ j₁ k h₁ g V)
    change Function.Bijective (fun x => b.app V x)
    rw [e]
    exact resFun_bij i₁ j₁ k h₁ hg V (hr₁ V hV)
  let L := Limits.pullback a b
  let p : L ⟶ _ := Limits.pullback.fst a b
  let q : L ⟶ _ := Limits.pullback.snd a b
  have hpq : ∀ (V : X.Opens) (x : Γ(L, V)), a.app V (p.app V x) = b.app V (q.app V x) := by
    intro V x
    exact congrArg (fun m : L ⟶ _ => m.app V x) (Limits.pullback.condition (f := a) (g := b))
  have hp : ∀ V : X.Opens, V ≤ i₀.opensRange → Function.Bijective (p.app V) := by
    intro V hV
    constructor
    · intro x y hxy
      refine (sec_pullback a b V).1 x y hxy ((hb V hV).injective ?_)
      rw [← hpq, ← hpq, hxy]
    · intro x
      obtain ⟨y, hy⟩ := (hb V hV).surjective (a.app V x)
      obtain ⟨z, hz, -⟩ := (sec_pullback a b V).2 x y hy.symm
      exact ⟨z, hz⟩
  have hq : ∀ V : X.Opens, V ≤ i₁.opensRange → Function.Bijective (q.app V) := by
    intro V hV
    constructor
    · intro x y hxy
      refine (sec_pullback a b V).1 x y ((ha V hV).injective ?_) hxy
      rw [hpq, hpq, hxy]
    · intro y
      obtain ⟨x, hx⟩ := (ha V hV).surjective (b.app V y)
      obtain ⟨z, -, hz⟩ := (sec_pullback a b V).2 x y hx
      exact ⟨z, hz⟩
  obtain ⟨σ₀, hσ₀⟩ := (hp _ le_rfl).surjective (1 : Γ(Y₀, i₀ ⁻¹ᵁ i₀.opensRange))
  obtain ⟨σ₁, hσ₁⟩ := (hq _ le_rfl).surjective (1 : Γ(Y₁, i₁ ⁻¹ᵁ i₁.opensRange))
  have hp1 : ∀ (V : X.Opens) (hV : V ≤ i₀.opensRange),
      p.app V (L.presheaf.map (homOfLE hV).op σ₀) = (1 : Γ(Y₀, i₀ ⁻¹ᵁ V)) := by
    intro V hV
    refine (app_mp p hV σ₀).trans ?_
    rw [hσ₀]
    exact map_one (Y₀.presheaf.map (homOfLE (i₀.preimage_mono hV)).op).hom
  have hq1 : ∀ (V : X.Opens) (hV : V ≤ i₁.opensRange),
      q.app V (L.presheaf.map (homOfLE hV).op σ₁) = (1 : Γ(Y₁, i₁ ⁻¹ᵁ V)) := by
    intro V hV
    refine (app_mp q hV σ₁).trans ?_
    rw [hσ₁]
    exact map_one (Y₁.presheaf.map (homOfLE (i₁.preimage_mono hV)).op).hom
  refine ⟨L, σ₀, σ₁, ?_, ?_, ?_⟩
  · intro V hV
    have h1 : (fun r : Γ(X, V) => p.app V (r • L.presheaf.map (homOfLE hV).op σ₀)) =
        fun r => i₀.app V r := by
      funext r
      refine (Scheme.Modules.Hom.app_smul p r _).trans ?_
      rw [hp1 V hV]
      exact mul_one (i₀.app V r)
    haveI := i₀.isIso_app V hV
    have h2 := (ConcreteCategory.isIso_iff_bijective (i₀.app V)).mp inferInstance
    exact (Function.Bijective.of_comp_iff' (hp V hV) _).mp (by
      change Function.Bijective (fun r : Γ(X, V) => p.app V (r • L.presheaf.map (homOfLE hV).op σ₀))
      rw [h1]; exact h2)
  · intro V hV
    have h1 : (fun r : Γ(X, V) => q.app V (r • L.presheaf.map (homOfLE hV).op σ₁)) =
        fun r => i₁.app V r := by
      funext r
      refine (Scheme.Modules.Hom.app_smul q r _).trans ?_
      rw [hq1 V hV]
      exact mul_one (i₁.app V r)
    haveI := i₁.isIso_app V hV
    have h2 := (ConcreteCategory.isIso_iff_bijective (i₁.app V)).mp inferInstance
    exact (Function.Bijective.of_comp_iff' (hq V hV) _).mp (by
      change Function.Bijective (fun r : Γ(X, V) => q.app V (r • L.presheaf.map (homOfLE hV).op σ₁))
      rw [h1]; exact h2)
  · intro G hG
    apply (hp _ inf_le_left).injective
    apply (ha _ inf_le_right).injective
    rw [hpq, hq1 _ inf_le_right, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      hp1 _ inf_le_left]
    have e1 : resFun i₁ j₁ k h₁ g (i₀.opensRange ⊓ i₁.opensRange) 1 =
        T.presheaf.map (homOfLE le_top).op g := by
      unfold resFun; rw [map_one, mul_one]
    have e2 : resFun i₀ j₀ k h₀ 1 (i₀.opensRange ⊓ i₁.opensRange) 1 = 1 := by
      unfold resFun; rw [map_one, map_one, mul_one]
    refine ((resHom_app i₁ j₁ k h₁ g _ 1).trans e1).trans ?_
    rw [← hG]
    refine (mul_one (M := Γ(T, k ⁻¹ᵁ (i₀.opensRange ⊓ i₁.opensRange))) _).symm.trans ?_
    exact congrArg (fun z => k.app (i₀.opensRange ⊓ i₁.opensRange) G * z)
      ((resHom_app i₀ j₀ k h₀ 1 _ 1).trans e2).symm

-- ============================================================================
-- Part 6: charts of X and the line bundle
-- ============================================================================

/-- The ring of an affine chart. -/
noncomputable def bt {A : Type} [CommRing A] {Z : Scheme.{0}} (j : Spec (.of A) ⟶ Z) (W : Z.Opens)
    (h : (⊤ : (Spec (.of A)).Opens) ≤ j ⁻¹ᵁ W) : Γ(Z, W) →+* A :=
  (j.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom).hom

lemma bt_bij {A : Type} [CommRing A] {Z : Scheme.{0}} (j : Spec (.of A) ⟶ Z) [IsOpenImmersion j]
    (W : Z.Opens) (h : (⊤ : (Spec (.of A)).Opens) ≤ j ⁻¹ᵁ W) (hW : W ≤ j.opensRange) :
    Function.Bijective (bt j W h) := by
  have h1 := appLE_bij j W ⊤ hW h le_top
  have h2 := (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of A)).hom).mp inferInstance
  exact h2.comp h1

lemma bt_comp {A B : Type} [CommRing A] [CommRing B] {Z : Scheme.{0}} (φ : A →+* B)
    (j : Spec (.of A) ⟶ Z) (k : Spec (.of B) ⟶ Z) (hk : Spec.map (CommRingCat.ofHom φ) ≫ j = k)
    {V W : Z.Opens} (hVW : V ≤ W) (h : (⊤ : (Spec (.of A)).Opens) ≤ j ⁻¹ᵁ W)
    (h' : (⊤ : (Spec (.of B)).Opens) ≤ k ⁻¹ᵁ V) (x : Γ(Z, W)) :
    bt k V h' (Z.presheaf.map (homOfLE hVW).op x) = φ (bt j W h x) := by
  subst hk
  have h1 : Z.presheaf.map (homOfLE hVW).op ≫
      (Spec.map (CommRingCat.ofHom φ) ≫ j).appLE V ⊤ h' ≫ (Scheme.ΓSpecIso (.of B)).hom =
      j.appLE W ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom φ := by
    have h2 : (Spec.map (CommRingCat.ofHom φ) ≫ j).appLE W ⊤ (h'.trans (fun _ hx => hVW hx)) =
        j.appLE W ⊤ h ≫ (Spec.map (CommRingCat.ofHom φ)).appTop :=
      (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom φ)) j W ⊤ ⊤ h le_top).symm.trans
        (congrArg (fun z => j.appLE W ⊤ h ≫ z)
          (Scheme.Hom.appLE_eq_app (f := Spec.map (CommRingCat.ofHom φ)) (U := ⊤)))
    rw [← Category.assoc, Scheme.Hom.map_appLE, h2, Category.assoc, Scheme.ΓSpecIso_naturality]
  exact congrArg (fun m : Γ(Z, W) ⟶ CommRingCat.of B => m x) h1

lemma bt_basicOpen {A : Type} [CommRing A] {Z : Scheme.{0}} (j : Spec (.of A) ⟶ Z) (W : Z.Opens)
    (h : (⊤ : (Spec (.of A)).Opens) ≤ j ⁻¹ᵁ W) (c : Γ(Z, W)) (y : PrimeSpectrum A)
    (hy : j y ∈ Z.basicOpen c) : bt j W h c ∉ y.asIdeal := by
  have h1 : (y : Spec (.of A)) ∈ (Spec (.of A)).basicOpen (j.appLE W ⊤ h c) := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨trivial, hy⟩
  rw [basicOpen_eq_of_affine'] at h1
  exact h1

lemma h0W : (⊤ : U₀.Opens) ≤ inlX ⁻¹ᵁ W₀ := fun y _ => ⟨y, rfl⟩
lemma h1W : (⊤ : U₀.Opens) ≤ inrX ⁻¹ᵁ W₁ := fun y _ => ⟨y, rfl⟩
lemma h01W : (⊤ : U₀₁.Opens) ≤ in01X ⁻¹ᵁ (W₀ ⊓ W₁) := by
  intro y _
  refine ⟨⟨j₀ y, rfl⟩, ⟨j₁ y, ?_⟩⟩
  exact congrArg (fun h : U₀₁ ⟶ X => h y) j₁_inrX

noncomputable abbrev b0 : Γ(X, W₀) →+* A₀ := bt inlX W₀ h0W
noncomputable abbrev b1 : Γ(X, W₁) →+* A₀ := bt inrX W₁ h1W
noncomputable abbrev b01 : Γ(X, W₀ ⊓ W₁) →+* A₀₁ := bt in01X (W₀ ⊓ W₁) h01W

noncomputable abbrev q0 (x : Γ(X, W₀)) : Γ(X, W₀ ⊓ W₁) :=
  X.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op x
noncomputable abbrev q1 (x : Γ(X, W₁)) : Γ(X, W₀ ⊓ W₁) :=
  X.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op x

lemma b0_bij : Function.Bijective b0 := bt_bij inlX W₀ h0W le_rfl
lemma b1_bij : Function.Bijective b1 := bt_bij inrX W₁ h1W le_rfl
lemma b01_bij : Function.Bijective b01 := bt_bij in01X (W₀ ⊓ W₁) h01W in01X_opensRange.ge

lemma b01_q0 (x : Γ(X, W₀)) : b01 (q0 x) = toA₀₁ (b0 x) :=
  bt_comp toA₀₁ inlX in01X rfl inf_le_left h0W h01W x

lemma b01_q1 (x : Γ(X, W₁)) : b01 (q1 x) = phi (toA₀₁ (b1 x)) :=
  bt_comp (phi.toRingHom.comp toA₀₁) inrX in01X j₁_inrX inf_le_right h1W h01W x

lemma exists_L : ∃ (L : X.Modules) (σ₀ : Γ(L, W₀)) (σ₁ : Γ(L, W₁)),
    IsGen L W₀ σ₀ ∧ IsGen L W₁ σ₁ ∧ ∀ G : Γ(X, W₀ ⊓ W₁), b01 G = gUnit.val →
      L.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op σ₁ =
        G • L.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op σ₀ := by
  let g : Γ(U₀₁, ⊤) := (Scheme.ΓSpecIso (.of A₀₁)).inv gUnit.val
  have hg : IsUnit g := gUnit.isUnit.map (Scheme.ΓSpecIso (.of A₀₁)).inv.hom
  obtain ⟨L, σ₀, σ₁, g₀, g₁, h⟩ := glue_module inlX inrX j₀ j₁ in01X rfl j₁_inrX
    in01X_opensRange.ge g hg
  refine ⟨L, σ₀, σ₁, g₀, g₁, fun G hG => h G ?_⟩
  have h1 : in01X.appLE (W₀ ⊓ W₁) ⊤ h01W G = g := by
    have h2 := congrArg (Scheme.ΓSpecIso (.of A₀₁)).inv hG
    exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of A₀₁)) _).symm.trans h2
  rw [← h1, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  exact congrArg (fun m : Γ(X, W₀ ⊓ W₁) ⟶ _ => m G)
    (Scheme.Hom.appLE_eq_app (f := in01X) (U := W₀ ⊓ W₁)).symm

lemma mem_W (x : X) : x ∈ W₀ ∨ x ∈ W₁ := opens_mem_sup.mp (W₀_sup_W₁.symm ▸ opens_mem_top x)

/-- The pullback of a function on the overlap. -/
noncomputable def ov {P : Scheme.{0}} (p : P ⟶ X) (G : Γ(X, W₀ ⊓ W₁)) :
    Γ(P, p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁) := p.app (W₀ ⊓ W₁) G

lemma ov_mul {P : Scheme.{0}} (p : P ⟶ X) (G H : Γ(X, W₀ ⊓ W₁)) :
    ov p (G * H) = ov p G * ov p H := map_mul (p.app (W₀ ⊓ W₁)).hom G H

/-- The relation between the pulled back generators. -/
lemma tau_rel {P : Scheme.{0}} (p : P ⟶ X) {L : X.Modules} {σ₀ : Γ(L, W₀)} {σ₁ : Γ(L, W₁)}
    {G : Γ(X, W₀ ⊓ W₁)}
    (h : L.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op σ₁ =
        G • L.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op σ₀) :
    ((Scheme.Modules.pullback p).obj L).presheaf.map
      (homOfLE (inf_le_right : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₁)).op (psU p L W₁ σ₁) =
    ov p G •
      ((Scheme.Modules.pullback p).obj L).presheaf.map
      (homOfLE (inf_le_left : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₀)).op (psU p L W₀ σ₀) := by
  have h1 := congrArg (psU p L (W₀ ⊓ W₁)) h
  rw [psU_smul, psU_mp, psU_mp] at h1
  exact h1

lemma app_q0 {P : Scheme.{0}} (p : P ⟶ X) (x : Γ(X, W₀)) :
    P.presheaf.map (homOfLE (inf_le_left : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₀)).op (p.app W₀ x) =
      ov p (q0 x) :=
  (ConcreteCategory.congr_hom (p.naturality (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op) x).symm

lemma app_q1 {P : Scheme.{0}} (p : P ⟶ X) (x : Γ(X, W₁)) :
    P.presheaf.map (homOfLE (inf_le_right : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₁)).op (p.app W₁ x) =
      ov p (q1 x) :=
  (ConcreteCategory.congr_hom (p.naturality (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op) x).symm

lemma no_section {P : Scheme.{0}} (p : P ⟶ X) [IsIso p] {L : X.Modules} {σ₀ : Γ(L, W₀)}
    {σ₁ : Γ(L, W₁)} (g₀ : IsGen L W₀ σ₀) (g₁ : IsGen L W₁ σ₁)
    (hrel : ∀ G : Γ(X, W₀ ⊓ W₁), b01 G = gUnit.val →
      L.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op σ₁ =
        G • L.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op σ₀)
    (z : P) (hz : p z = inlX y₀) (s : Γ((Scheme.Modules.pullback p).obj L, ⊤)) :
    pullSection (P.fromSpecResidueField z) ((Scheme.Modules.pullback p).obj L) s = 0 := by
  let N := (Scheme.Modules.pullback p).obj L
  have t₀ := IsGen.psU p g₀
  have t₁ := IsGen.psU p g₁
  obtain ⟨h, hh⟩ := t₀.surj (N.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W₀ ≤ ⊤)).op s)
  obtain ⟨k, hk⟩ := t₁.surj (N.presheaf.map (homOfLE (le_top : p ⁻¹ᵁ W₁ ≤ ⊤)).op s)
  have hbij : ∀ U : X.Opens, Function.Bijective (p.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective (p.app U)).mp inferInstance
  obtain ⟨h0, rfl⟩ := (hbij W₀).surjective h
  obtain ⟨k0, rfl⟩ := (hbij W₁).surjective k
  obtain ⟨G, hG⟩ := b01_bij.surjective gUnit.val
  have e0 := congrArg (N.presheaf.map
    (homOfLE (inf_le_left : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₀)).op) hh
  have e1 := congrArg (N.presheaf.map
    (homOfLE (inf_le_right : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₁)).op) hk
  rw [mp_mp, Scheme.Modules.map_smul, app_q0] at e0
  rw [mp_mp, Scheme.Modules.map_smul, app_q1, tau_rel p (hrel G hG), ← mul_smul] at e1
  have e2 := (t₀.res (inf_le_left : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₀)).inj (e0.symm.trans e1)
  have e3 : q0 h0 = q1 k0 * G := by
    apply (hbij (W₀ ⊓ W₁)).injective
    exact e2.trans (ov_mul p _ _).symm
  have e4 := congrArg b01 e3
  rw [map_mul, b01_q0, b01_q1, hG] at e4
  have e5 := gluing_coeff_zero (b0 h0) (b1 k0)
    (e4.trans (mul_comm (G := A₀₁) (phi (toA₀₁ (b1 k0))) gUnit.val))
  refine pullSection_eq_zero hh z ?_ ?_
  · change p z ∈ W₀
    rw [hz]
    exact ⟨y₀, rfl⟩
  · rw [← Scheme.preimage_basicOpen]
    intro hm
    have hm2 : p z ∈ X.basicOpen h0 := hm
    rw [hz] at hm2
    exact bt_basicOpen inlX W₀ h0W h0 y₀ hm2 e5

lemma not_rva {L : X.Modules} {σ₀ : Γ(L, W₀)}
    {σ₁ : Γ(L, W₁)} (g₀ : IsGen L W₀ σ₀) (g₁ : IsGen L W₁ σ₁)
    (hrel : ∀ G : Γ(X, W₀ ⊓ W₁), b01 G = gUnit.val →
      L.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op σ₁ =
        G • L.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op σ₀) :
    ¬ RelativelyVeryAmple f L := by
  intro hall
  obtain ⟨V, hs, -, hv, -⟩ := hall (R_pt : PrimeSpectrum R)
  have hV : V = ⊤ := by
    apply top_le_iff.mp
    intro t _
    have : t = (R_pt : PrimeSpectrum R) := R_prime_subsingleton.elim _ _
    rw [this]; exact hs
  subst hV
  haveI : IsIso (⊤ : S.Opens).ι := by
    exact inferInstanceAs (IsIso (S.topIso.hom))
  haveI : IsIso (Limits.pullback.fst f (⊤ : S.Opens).ι) := inferInstance
  let p := Limits.pullback.fst f (⊤ : S.Opens).ι
  have hz : p ((inv p) (inlX y₀)) = inlX y₀ := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  obtain ⟨s, hs⟩ := hv ((inv p) (inlX y₀))
  exact hs (no_section p g₀ g₁ hrel _ hz s)

-- ============================================================================
-- Part 7: very ampleness on fibres
-- ============================================================================

lemma mem_range_j₀ (b : U₀) (hu : uA₀ ∉ (show PrimeSpectrum A₀ from b).asIdeal) :
    b ∈ Set.range j₀ := by
  letI : Algebra A₀ A₀₁ := toA₀₁.toAlgebra
  haveI : IsLocalization.Away uA₀ A₀₁ := isLocalization_A₀₁
  have hmem : b ∈ Set.range (PrimeSpectrum.comap (algebraMap A₀ A₀₁)) := by
    rw [PrimeSpectrum.localization_away_comap_range A₀₁ uA₀]
    exact hu
  exact hmem

lemma mem_range_j₁ (b : U₀) (hu : uA₀ ∉ (show PrimeSpectrum A₀ from b).asIdeal) :
    b ∈ Set.range j₁ := by
  obtain ⟨z, hz⟩ := mem_range_j₀ b hu
  refine ⟨Spec.map (CommRingCat.ofHom phi.symm.toRingHom) z, ?_⟩
  have heq : j₁ = Spec.map phi.toCommRingCatIso.hom ≫ j₀ := by
    rw [j₁, j₀, CommRingCat.ofHom_comp, Spec.map_comp]; rfl
  rw [heq]
  have hcomp : Spec.map phi.toCommRingCatIso.inv ≫ Spec.map phi.toCommRingCatIso.hom = 𝟙 U₀₁ := by
    rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
  change (Spec.map phi.toCommRingCatIso.inv ≫ Spec.map phi.toCommRingCatIso.hom ≫ j₀) z = b
  rw [← Category.assoc, hcomp, Category.id_comp, hz]

lemma basicOpen_u_le {u : Γ(X, W₀)} (hu : b0 u = uA₀) : X.basicOpen u ≤ W₁ := by
  intro x hx
  obtain ⟨y, rfl⟩ := X.basicOpen_le u hx
  have h1 := bt_basicOpen inlX W₀ h0W u y hx
  obtain ⟨t, rfl⟩ := mem_range_j₀ y (fun h => h1 (by rw [show bt inlX W₀ h0W u = uA₀ from hu]; exact h))
  exact ⟨j₁ t, congrArg (fun h : U₀₁ ⟶ X => h t) j₁_inrX⟩

lemma basicOpen_v_le {v : Γ(X, W₁)} (hv : b1 v = uA₀) : X.basicOpen v ≤ W₀ := by
  intro x hx
  obtain ⟨y, rfl⟩ := X.basicOpen_le v hx
  have h1 := bt_basicOpen inrX W₁ h1W v y hx
  obtain ⟨t, rfl⟩ := mem_range_j₁ y (fun h => h1 (by rw [show bt inrX W₁ h1W v = uA₀ from hv]; exact h))
  exact ⟨j₀ t, (congrArg (fun h : U₀₁ ⟶ X => h t) j₁_inrX).symm⟩

lemma chart_eq (i : U₀ ⟶ X) [IsOpenImmersion i] (hif : i ≫ f = f₀) (W : X.Opens)
    (h : (⊤ : U₀.Opens) ≤ i ⁻¹ᵁ W) (hr : W ≤ i.opensRange) {O : Scheme.{0}} (m n : O ⟶ X)
    (hm : (⊤ : O.Opens) ≤ m ⁻¹ᵁ W) (hn : (⊤ : O.Opens) ≤ n ⁻¹ᵁ W) (hf : m ≫ f = n ≫ f)
    (u w : Γ(X, W)) (hu : bt i W h u = uA₀) (hw : bt i W h w = wA₀)
    (eu : m.appLE W ⊤ hm u = n.appLE W ⊤ hn u) (ew : m.appLE W ⊤ hm w = n.appLE W ⊤ hn w) :
    m = n := by
  have key : ∀ (m : O ⟶ X), (⊤ : O.Opens) ≤ m ⁻¹ᵁ W → ∃ m' : O ⟶ U₀, m' ≫ i = m := by
    intro m hm
    have hs : Set.range m ⊆ Set.range i := by
      rintro _ ⟨t, rfl⟩
      exact hr (hm (show t ∈ (⊤ : O.Opens) from trivial))
    exact ⟨IsOpenImmersion.lift i m hs, IsOpenImmersion.lift_fac i m hs⟩
  obtain ⟨m', rfl⟩ := key m hm
  obtain ⟨n', rfl⟩ := key n hn
  let ι := Scheme.ΓSpecIso (.of A₀)
  have ha : ∀ (l : O ⟶ U₀) (hl : (⊤ : O.Opens) ≤ (l ≫ i) ⁻¹ᵁ W) (c : Γ(X, W)),
      l.appTop (ι.inv (bt i W h c)) = (l ≫ i).appLE W ⊤ hl c := by
    intro l hl c
    have h2 : (l ≫ i).appLE W ⊤ hl = i.appLE W ⊤ h ≫ l.appTop :=
      (Scheme.Hom.appLE_comp_appLE l i W ⊤ ⊤ h le_top).symm.trans
        (congrArg (fun z => i.appLE W ⊤ h ≫ z) (Scheme.Hom.appLE_eq_app (f := l) (U := ⊤)))
    rw [h2]
    exact congrArg l.appTop (Iso.hom_inv_id_apply ι (i.appLE W ⊤ h c))
  have hb : ∀ (l : O ⟶ U₀) (r : R), l.appTop (ι.inv (RToA₀ r)) =
      (l ≫ f₀).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
    intro l r
    have h2 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom RToA₀)) r
    exact congrArg l.appTop h2
  have hf' : m' ≫ f₀ = n' ≫ f₀ := by
    rw [← hif, ← Category.assoc, ← Category.assoc, hf]
  have hαβ : (ι.inv ≫ m'.appTop).hom = (ι.inv ≫ n'.appTop).hom := by
    apply A₀_ringHom_ext
    · intro r
      have h9 : (m' ≫ f₀).appTop ((Scheme.ΓSpecIso (.of R)).inv r) =
          (n' ≫ f₀).appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by rw [hf']
      exact (hb m' r).trans (h9.trans (hb n' r).symm)
    · rw [← hu]
      exact (ha m' hm u).trans (eu.trans (ha n' hn u).symm)
    · rw [← hw]
      exact (ha m' hm w).trans (ew.trans (ha n' hn w).symm)
  have hfin : m' = n' := by
    apply ext_of_isAffine
    rw [← cancel_epi ι.inv]
    exact CommRingCat.hom_ext hαβ
  rw [hfin]

lemma alg_uv : toA₀₁ uA₀ * phi (toA₀₁ uA₀) = 1 := by
  have h1 : (toA₀₁ uA₀).c0 = (LaurentPolynomial.T 1 : LaurentPolynomial R) := Polynomial.toLaurent_X
  have h2 : (toA₀₁ uA₀).c1 = 0 := map_zero _
  have h3 : (toA₀₁ uA₀).c2 = 0 := map_zero _
  have h4 : (toA₀₁ uA₀).c3 = 0 := map_zero _
  have k1 : (phi (toA₀₁ uA₀)).c0 = (LaurentPolynomial.T (-1) : LaurentPolynomial R) := by
    change invLaurent (toA₀₁ uA₀).c0 = _
    rw [h1, invLaurent_T]
  have k2 : (phi (toA₀₁ uA₀)).c1 = 0 := by
    change LaurentPolynomial.T (-1) * invLaurent (toA₀₁ uA₀).c1 = 0
    rw [h2, map_zero, mul_zero]
  have k3 : (phi (toA₀₁ uA₀)).c2 = 0 := by
    change LaurentPolynomial.T (-2) * invLaurent (toA₀₁ uA₀).c2 = 0
    rw [h3, map_zero, mul_zero]
  have k4 : (phi (toA₀₁ uA₀)).c3 = 0 := by
    change LaurentPolynomial.T (-3) * invLaurent (toA₀₁ uA₀).c3 = 0
    rw [h4, map_zero, mul_zero]
  apply Trunc4.ext
  · rw [Trunc4.mul_c0, h1, k1]; exact laurent_T_one_mul_neg_one
  · rw [Trunc4.mul_c1, h2, k2, mul_zero, zero_mul, add_zero]; rfl
  · rw [Trunc4.mul_c2, h2, h3, k2, k3]; simp
  · rw [Trunc4.mul_c3, h2, h3, h4, k2, k3, k4]; simp

lemma toA₀₁_w : toA₀₁ wA₀ = Trunc4.w := by
  apply Trunc4.ext <;> simp [toA₀₁, Trunc4.map, wA₀, Trunc4.w]

lemma alg_w : toA₀₁ wA₀ = phi (toA₀₁ wA₀) * toA₀₁ uA₀ := by
  have h1 : (toA₀₁ uA₀).c0 = (LaurentPolynomial.T 1 : LaurentPolynomial R) := Polynomial.toLaurent_X
  have h2 : (toA₀₁ uA₀).c1 = 0 := map_zero _
  have h3 : (toA₀₁ uA₀).c2 = 0 := map_zero _
  have h4 : (toA₀₁ uA₀).c3 = 0 := map_zero _
  rw [toA₀₁_w]
  have k1 : (phi (Trunc4.w : A₀₁)).c0 = 0 := map_zero invLaurent
  have k2 : (phi (Trunc4.w : A₀₁)).c1 = (LaurentPolynomial.T (-1) : LaurentPolynomial R) := by
    change LaurentPolynomial.T (-1) * invLaurent 1 = _
    rw [map_one, mul_one]
  have k3 : (phi (Trunc4.w : A₀₁)).c2 = 0 := by
    change LaurentPolynomial.T (-2) * invLaurent 0 = 0
    rw [map_zero, mul_zero]
  have k4 : (phi (Trunc4.w : A₀₁)).c3 = 0 := by
    change LaurentPolynomial.T (-3) * invLaurent 0 = 0
    rw [map_zero, mul_zero]
  apply Trunc4.ext
  · rw [Trunc4.mul_c0, k1, zero_mul]; rfl
  · rw [Trunc4.mul_c1, k1, k2, h1, zero_mul, zero_add]
    exact laurent_T_neg_one_mul_one.symm
  · rw [Trunc4.mul_c2, k1, k2, k3, h2, h3]; simp [Trunc4.w]
  · rw [Trunc4.mul_c3, k1, k2, k3, k4, h2, h3, h4]; simp [Trunc4.w]

lemma alg_g : toA₀₁ uA₀ + RToA₀₁ DualNumber.eps * (Trunc4.w : A₀₁) ^ 3 = gUnit.val := by
  apply Trunc4.ext <;>
    simp [toA₀₁, Trunc4.map, uA₀, Trunc4.w, RToA₀₁, Trunc4.C, gUnit, pow_succ,
      Polynomial.toLaurent_X]

lemma glue_sec {P : Scheme.{0}} (p : P ⟶ X) {L : X.Modules} {σ₀ : Γ(L, W₀)} {σ₁ : Γ(L, W₁)}
    {G : Γ(X, W₀ ⊓ W₁)}
    (hτ : ((Scheme.Modules.pullback p).obj L).presheaf.map
      (homOfLE (inf_le_right : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₁)).op (psU p L W₁ σ₁) =
    ov p G •
      ((Scheme.Modules.pullback p).obj L).presheaf.map
      (homOfLE (inf_le_left : p ⁻¹ᵁ W₀ ⊓ p ⁻¹ᵁ W₁ ≤ p ⁻¹ᵁ W₀)).op (psU p L W₀ σ₀))
    (x0 : Γ(X, W₀)) (x1 : Γ(X, W₁)) (hx : q0 x0 = q1 x1 * G) :
    ∃ s : Γ((Scheme.Modules.pullback p).obj L, ⊤),
      ((Scheme.Modules.pullback p).obj L).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ W₀ ≤ ⊤)).op s = p.app W₀ x0 • psU p L W₀ σ₀ ∧
      ((Scheme.Modules.pullback p).obj L).presheaf.map
        (homOfLE (le_top : p ⁻¹ᵁ W₁ ≤ ⊤)).op s = p.app W₁ x1 • psU p L W₁ σ₁ := by
  refine glue _ (fun y => mem_W (p y)) _ _ ?_
  rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, hτ, app_q0, app_q1, hx, ov_mul]
  exact mul_smul _ _ _

lemma inlX_f : inlX ≫ f = f₀ := Limits.pushout.inl_desc _ _ _
lemma inrX_f : inrX ≫ f = f₀ := Limits.pushout.inr_desc _ _ _

lemma local_eq {P T : Scheme.{0}} (p : P ⟶ X) (a b : T ⟶ P) (hf : (a ≫ p) ≫ f = (b ≫ p) ≫ f)
    (i : U₀ ⟶ X) [IsOpenImmersion i] (hif : i ≫ f = f₀) (W : X.Opens)
    (h : (⊤ : U₀.Opens) ≤ i ⁻¹ᵁ W) (hr : W ≤ i.opensRange) (O : T.Opens)
    (hOa : O ≤ a ⁻¹ᵁ (p ⁻¹ᵁ W)) (hOb : O ≤ b ⁻¹ᵁ (p ⁻¹ᵁ W))
    (u w : Γ(X, W)) (hu : bt i W h u = uA₀) (hw : bt i W h w = wA₀)
    (eu : a.appLE (p ⁻¹ᵁ W) O hOa (p.app W u) = b.appLE (p ⁻¹ᵁ W) O hOb (p.app W u))
    (ew : a.appLE (p ⁻¹ᵁ W) O hOa (p.app W w) = b.appLE (p ⁻¹ᵁ W) O hOb (p.app W w)) :
    O.ι ≫ a ≫ p = O.ι ≫ b ≫ p := by
  have hι : (⊤ : (O : Scheme.{0}).Opens) ≤ O.ι ⁻¹ᵁ O := by
    intro t _
    exact t.2
  have hma : (⊤ : (O : Scheme.{0}).Opens) ≤ (O.ι ≫ a ≫ p) ⁻¹ᵁ W := fun t _ => hOa t.2
  have hmb : (⊤ : (O : Scheme.{0}).Opens) ≤ (O.ι ≫ b ≫ p) ⁻¹ᵁ W := fun t _ => hOb t.2
  have hap : ∀ (c : T ⟶ P) (hO : O ≤ c ⁻¹ᵁ (p ⁻¹ᵁ W))
      (hm : (⊤ : (O : Scheme.{0}).Opens) ≤ (O.ι ≫ c ≫ p) ⁻¹ᵁ W) (x : Γ(X, W)),
      (O.ι ≫ c ≫ p).appLE W ⊤ hm x = O.ι.appLE O ⊤ hι (c.appLE (p ⁻¹ᵁ W) O hO (p.app W x)) := by
    intro c hO hm x
    have h1 : (O.ι ≫ c ≫ p).appLE W ⊤ hm =
        (c ≫ p).appLE W O hO ≫ O.ι.appLE O ⊤ hι :=
      (Scheme.Hom.appLE_comp_appLE O.ι (c ≫ p) W O ⊤ hO hι).symm
    have h2 : (c ≫ p).appLE W O hO = p.app W ≫ c.appLE (p ⁻¹ᵁ W) O hO :=
      Scheme.Hom.comp_appLE c p W O hO
    rw [h1, h2]
    rfl
  refine chart_eq i hif W h hr _ _ hma hmb ?_ u w hu hw ?_ ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun m => O.ι ≫ m) hf).trans (Category.assoc _ _ _).symm)
  · rw [hap a hOa hma, hap b hOb hmb, eu]
  · rw [hap a hOa hma, hap b hOb hmb, ew]

lemma fib {P Q : Scheme.{0}} (p : P ⟶ X) (p2 : P ⟶ Q) (i : Q ⟶ S) (hsq : p ≫ f = p2 ≫ i)
    (hmono : ∀ (T : Scheme.{0}) (a b : T ⟶ P), a ≫ p = b ≫ p → a ≫ p2 = b ≫ p2 → a = b)
    (hE : ∀ E : Γ(X, W₀ ⊓ W₁), b01 E = RToA₀₁ DualNumber.eps → p.app (W₀ ⊓ W₁) E = 0)
    {L : X.Modules} {σ₀ : Γ(L, W₀)}
    {σ₁ : Γ(L, W₁)} (g₀ : IsGen L W₀ σ₀) (g₁ : IsGen L W₁ σ₁)
    (hrel : ∀ G : Γ(X, W₀ ⊓ W₁), b01 G = gUnit.val →
      L.presheaf.map (homOfLE (inf_le_right : W₀ ⊓ W₁ ≤ W₁)).op σ₁ =
        G • L.presheaf.map (homOfLE (inf_le_left : W₀ ⊓ W₁ ≤ W₀)).op σ₀) :
    VeryAmpleOnAffineBase p2 ((Scheme.Modules.pullback p).obj L) := by
  obtain ⟨u, hu⟩ := b0_bij.surjective uA₀
  obtain ⟨w, hw⟩ := b0_bij.surjective wA₀
  obtain ⟨v, hv⟩ := b1_bij.surjective uA₀
  obtain ⟨t, ht⟩ := b1_bij.surjective wA₀
  obtain ⟨E, hEe⟩ := b01_bij.surjective (RToA₀₁ DualNumber.eps)
  obtain ⟨z, hz⟩ := b01_bij.surjective (Trunc4.w : A₀₁)
  have hG : b01 (q0 u + E * z ^ 3) = gUnit.val := by
    rw [map_add, map_mul, map_pow, b01_q0, hu, hEe, hz, alg_g]
  have hτ := tau_rel p (hrel _ hG)
  have hpG : ov p (q0 u + E * z ^ 3) = ov p (q0 u) := by
    change p.app (W₀ ⊓ W₁) (q0 u + E * z ^ 3) = p.app (W₀ ⊓ W₁) (q0 u)
    rw [map_add, map_mul, hE E hEe, zero_mul, add_zero]
  rw [hpG] at hτ
  have r0 : q0 1 = q1 v * q0 u := by
    apply b01_bij.injective
    rw [map_mul, b01_q0, b01_q1, b01_q0, hu, hv, map_one, map_one]
    exact alg_uv.symm.trans (mul_comm (G := A₀₁) (toA₀₁ uA₀) (phi (toA₀₁ uA₀)))
  have r1 : q0 u = q1 1 * q0 u := by
    rw [show q1 1 = 1 from map_one _, one_mul]
  have r2 : q0 w = q1 t * q0 u := by
    apply b01_bij.injective
    rw [map_mul, b01_q0, b01_q1, b01_q0, hu, hw, ht]
    exact alg_w
  obtain ⟨s0, s00, s01⟩ := glue_sec p hτ 1 v r0
  obtain ⟨s1, s10, s11⟩ := glue_sec p hτ u 1 r1
  obtain ⟨s2, s20, s21⟩ := glue_sec p hτ w t r2
  rw [map_one, one_smul] at s00 s11
  have t₀ := IsGen.psU p g₀
  have t₁ := IsGen.psU p g₁
  refine ⟨fun x => ?_, fun T a b hab he => ?_⟩
  · rcases mem_W (p x) with hx | hx
    · exact ⟨s0, pullSection_ne_zero t₀ s00 x hx⟩
    · exact ⟨s1, pullSection_ne_zero t₁ s11 x hx⟩
  · obtain ⟨e, he⟩ := he
    have he' : ∀ s, e.symm.hom.app ⊤ (pullSection b _ s) = pullSection a _ s := by
      intro s
      rw [← he s]
      exact inv_hom_app e _
    have hcov : ∀ y : P, y ∈ p ⁻¹ᵁ W₀ ∨ y ∈ p ⁻¹ᵁ W₁ := fun y => mem_W (p y)
    have hcov' : ∀ y : P, y ∈ p ⁻¹ᵁ W₁ ∨ y ∈ p ⁻¹ᵁ W₀ := fun y => (mem_W (p y)).symm
    have bv : P.basicOpen (p.app W₁ v) ≤ p ⁻¹ᵁ W₀ := by
      rw [← Scheme.preimage_basicOpen]
      exact fun x hx => basicOpen_v_le hv hx
    have bu : P.basicOpen (p.app W₀ u) ≤ p ⁻¹ᵁ W₁ := by
      rw [← Scheme.preimage_basicOpen]
      exact fun x hx => basicOpen_u_le hu hx
    have l0 : a ⁻¹ᵁ (p ⁻¹ᵁ W₀) ≤ b ⁻¹ᵁ (p ⁻¹ᵁ W₀) := sep_le e hcov t₀ t₁ s00 s01 bv (he s0)
    have l1 : a ⁻¹ᵁ (p ⁻¹ᵁ W₁) ≤ b ⁻¹ᵁ (p ⁻¹ᵁ W₁) := sep_le e hcov' t₁ t₀ s11 s10 bu (he s1)
    have hf : (a ≫ p) ≫ f = (b ≫ p) ≫ f := by
      rw [Category.assoc, Category.assoc, hsq, ← Category.assoc, ← Category.assoc, hab]
    have m0 := local_eq p a b hf inlX inlX_f W₀ h0W le_rfl _ le_rfl l0 u w hu hw
      (sep_eq e t₀ s00 s10 (he s0) (he s1) _ le_rfl l0)
      (sep_eq e t₀ s00 s20 (he s0) (he s2) _ le_rfl l0)
    have m1 := local_eq p a b hf inrX inrX_f W₁ h1W le_rfl _ le_rfl l1 v t hv ht
      (sep_eq e t₁ s11 s01 (he s1) (he s0) _ le_rfl l1)
      (sep_eq e t₁ s11 s21 (he s1) (he s2) _ le_rfl l1)
    refine hmono T a b ?_ hab
    let U : Bool → T.Opens := fun c => match c with
      | true => a ⁻¹ᵁ (p ⁻¹ᵁ W₀)
      | false => a ⁻¹ᵁ (p ⁻¹ᵁ W₁)
    have hU : TopologicalSpace.IsOpenCover U := by
      apply top_le_iff.mp
      intro x _
      rcases mem_W (p (a x)) with h | h
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, h⟩
      · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, h⟩
    refine (T.openCoverOfIsOpenCover U hU).hom_ext _ _ (fun c => ?_)
    match c with
    | true => exact m0
    | false => exact m1

lemma eps_zero {P : Scheme.{0}} (p : P ⟶ X) (s : S)
    (p2 : P ⟶ Spec (S.residueField s)) (hsq : p ≫ f = p2 ≫ S.fromSpecResidueField s)
    (E : Γ(X, W₀ ⊓ W₁)) (hE : b01 E = RToA₀₁ DualNumber.eps) : p.app (W₀ ⊓ W₁) E = 0 := by
  let e : Γ(S, ⊤) := (Scheme.ΓSpecIso (.of R)).inv (DualNumber.eps : R)
  have hin : in01X ≫ f = Spec.map (CommRingCat.ofHom RToA₀₁) := by
    rw [in01X, Category.assoc, inlX_f, j₀, f₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext
    intro r
    change toA₀₁ (RToA₀ r) = RToA₀₁ r
    apply Trunc4.ext <;> simp [RToA₀, RToA₀₁, toA₀₁, Trunc4.C, Trunc4.map, Polynomial.toLaurent_C]
  have h1 : E = X.presheaf.map (homOfLE (le_top : W₀ ⊓ W₁ ≤ ⊤)).op (f.appTop e) := by
    apply b01_bij.injective
    rw [hE]
    have h2 : X.presheaf.map (homOfLE (le_top : W₀ ⊓ W₁ ≤ ⊤)).op ≫
        in01X.appLE (W₀ ⊓ W₁) ⊤ h01W = in01X.appTop := by
      rw [Scheme.Hom.map_appLE]
      exact Scheme.Hom.appLE_eq_app (f := in01X) (U := ⊤)
    have h3 : in01X.appTop (f.appTop e) = (Scheme.ΓSpecIso (.of A₀₁)).inv (RToA₀₁ DualNumber.eps) := by
      have h4 := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom RToA₀₁)) (DualNumber.eps : R)
      refine Eq.trans ?_ h4.symm
      change (in01X ≫ f).appTop e = _
      rw [hin]
      rfl
    have h5 : in01X.appLE (W₀ ⊓ W₁) ⊤ h01W
        (X.presheaf.map (homOfLE (le_top : W₀ ⊓ W₁ ≤ ⊤)).op (f.appTop e)) =
        (Scheme.ΓSpecIso (.of A₀₁)).inv (RToA₀₁ DualNumber.eps) :=
      (ConcreteCategory.congr_hom h2 (f.appTop e)).trans h3
    exact ((congrArg (Scheme.ΓSpecIso (.of A₀₁)).hom h5).trans
      (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of A₀₁)) _)).symm
  have he : e * e = 0 := by
    change (Scheme.ΓSpecIso (.of R)).inv (DualNumber.eps : R) *
      (Scheme.ΓSpecIso (.of R)).inv (DualNumber.eps : R) = 0
    rw [← map_mul, DualNumber.eps_mul_eps]
    exact map_zero (Scheme.ΓSpecIso (.of R)).inv.hom
  have h6 : (S.fromSpecResidueField s).appTop e = 0 := by
    have h7 : IsNilpotent ((S.fromSpecResidueField s).appTop e) :=
      ⟨2, by rw [pow_two, ← map_mul, he, map_zero]⟩
    exact h7.eq_zero
  have h8 : p.appTop (f.appTop e) = 0 := by
    change (p ≫ f).appTop e = 0
    rw [hsq]
    change p2.appTop ((S.fromSpecResidueField s).appTop e) = 0
    rw [h6, map_zero]
  rw [h1]
  refine (ConcreteCategory.congr_hom
    (p.naturality (homOfLE (le_top : W₀ ⊓ W₁ ≤ ⊤)).op) (f.appTop e)).trans ?_
  change P.presheaf.map _ (p.appTop (f.appTop e)) = 0
  rw [h8, map_zero]

theorem main_false : ¬ (∀ (X S : Scheme.{0}) (f : X ⟶ S) (L : X.Modules),
    IsProper f → LineBundle L →
    (∀ s : S, let i := S.fromSpecResidueField s
      VeryAmpleOnAffineBase (Limits.pullback.snd f i)
        ((Scheme.Modules.pullback (Limits.pullback.fst f i)).obj L)) →
    RelativelyVeryAmple f L) := by
  intro hmain
  obtain ⟨L, σ₀, σ₁, g₀, g₁, hrel⟩ := exists_L
  refine not_rva g₀ g₁ hrel (hmain X S f L isProper_f ?_ ?_)
  · apply lineBundle_of_gen
    intro x
    rcases mem_W x with h | h
    · exact ⟨W₀, σ₀, h, g₀⟩
    · exact ⟨W₁, σ₁, h, g₁⟩
  · intro s
    exact fib (Limits.pullback.fst f (S.fromSpecResidueField s))
      (Limits.pullback.snd f (S.fromSpecResidueField s)) (S.fromSpecResidueField s)
      Limits.pullback.condition (fun T a b h h' => Limits.pullback.hom_ext h h')
      (fun E hE => eps_zero _ s _ Limits.pullback.condition E hE) g₀ g₁ hrel

end OMA.P_mo_383184

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383184.main) :=
  OMA.P_mo_383184.main_false
