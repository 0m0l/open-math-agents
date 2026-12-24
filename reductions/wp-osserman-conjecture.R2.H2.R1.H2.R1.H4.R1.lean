import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The coordinate second Bianchi identity and frame derivative are dimension independent.
-- The two other steps isolate spectral multiplicity and a pointwise change of frame.
-- In the resulting normal form eight cyclic equations kill the two active rotations
-- in each of the four derivative directions.

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H2_R1

variable {n : ℕ}

private abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

private def act {n : ℕ} {K : Type} [CommRing K] (A : Matrix (Fin n) (Fin n) K)
    (R : Fin n → Fin n → Fin n → Fin n → K) : Fin n → Fin n → Fin n → Fin n → K :=
  fun i j k l => ∑ p, (A p i * R p j k l + A p j * R i p k l +
    A p k * R i j p l + A p l * R i j k p)

private def standard : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -1 else 0

private def spaceForm {K : Type} [CommRing K] : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K := fun i j k l =>
  (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    (if j = l then 1 else 0) * (if i = k then 1 else 0)

private def twist : Tensor 4 := fun i j k l =>
  standard i l * standard j k - standard j l * standard i k -
    2 * (standard i j * standard k l)

private def normal (a c : ℝ) : Tensor 4 := fun i j k l =>
  a * spaceForm i j k l + c * twist i j k l

private def first : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = 0 ∧ j = 3 then 1 else if i = 3 ∧ j = 0 then -1 else 0

private def second : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1 else 0

private def row (t : Fin 6) : Fin 4 := ![0, 0, 0, 1, 1, 2] t

private def col (t : Fin 6) : Fin 4 := ![1, 2, 3, 2, 3, 3] t

private def gen {K : Type} [CommRing K] (t : Fin 6) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => if i = row t ∧ j = col t then 1 else if i = col t ∧ j = row t then -1 else 0

private def stdInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private def firstInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0]

private def secondInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0]

private def twistOf {K : Type} [CommRing K] (J : Matrix (Fin 4) (Fin 4) K) :
    Fin 4 → Fin 4 → Fin 4 → Fin 4 → K := fun i j k l =>
  J i l * J j k - J j l * J i k - 2 * (J i j * J k l)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1800000 in
private lemma certificate (t : Fin 6) (i j k l : Fin 4) :
    act (gen t : Matrix _ _ ℤ) spaceForm i j k l = 0 ∧
    act (gen t : Matrix _ _ ℤ) (twistOf stdInt) i j k l =
      (gen t 0 3 + gen t 1 2) * act firstInt (twistOf stdInt) i j k l +
        (gen t 0 2 - gen t 1 3) * act secondInt (twistOf stdInt) i j k l := by
  suffices ∀ j k l : Fin 4, act (gen t : Matrix _ _ ℤ) spaceForm i j k l = 0 ∧
      act (gen t : Matrix _ _ ℤ) (twistOf stdInt) i j k l =
        (gen t 0 3 + gen t 1 2) * act firstInt (twistOf stdInt) i j k l +
          (gen t 0 2 - gen t 1 3) * act secondInt (twistOf stdInt) i j k l from this j k l
  clear j k l
  fin_cases t <;> fin_cases i <;> decide +kernel

private lemma cast_space (i j k l : Fin 4) :
    ((spaceForm i j k l : ℤ) : ℝ) = spaceForm i j k l := by
  unfold spaceForm
  split_ifs <;> norm_num

private lemma cast_std (i j : Fin 4) : ((stdInt i j : ℤ) : ℝ) = standard i j := by
  fin_cases i <;> fin_cases j <;> norm_num [stdInt, standard, Fin.ext_iff]

private lemma cast_first (i j : Fin 4) : ((firstInt i j : ℤ) : ℝ) = first i j := by
  fin_cases i <;> fin_cases j <;> norm_num [firstInt, first, Fin.ext_iff]

private lemma cast_second (i j : Fin 4) : ((secondInt i j : ℤ) : ℝ) = second i j := by
  fin_cases i <;> fin_cases j <;> norm_num [secondInt, second, Fin.ext_iff]

private lemma cast_gen (t : Fin 6) (i j : Fin 4) :
    ((gen t i j : ℤ) : ℝ) = gen t i j := by
  unfold gen
  split_ifs <;> norm_num

private lemma cast_twist (i j k l : Fin 4) :
    ((twistOf stdInt i j k l : ℤ) : ℝ) = twist i j k l := by
  simp only [twistOf, twist, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_std]

private lemma real_certificate (t : Fin 6) (i j k l : Fin 4) :
    act (gen t : Matrix _ _ ℝ) spaceForm i j k l = 0 ∧
    act (gen t : Matrix _ _ ℝ) twist i j k l =
      (gen t 0 3 + gen t 1 2) * act first twist i j k l +
        (gen t 0 2 - gen t 1 3) * act second twist i j k l := by
  obtain ⟨h₀, h₁⟩ := certificate t i j k l
  refine ⟨?_, ?_⟩
  · simpa only [act, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_zero, cast_gen, cast_space]
      using congrArg (Int.cast : ℤ → ℝ) h₀
  · simpa only [act, Int.cast_sum, Int.cast_add, Int.cast_sub, Int.cast_mul, cast_gen, cast_twist,
      cast_first, cast_second] using congrArg (Int.cast : ℤ → ℝ) h₁

private lemma act_normal (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose = -A)
    (a c : ℝ) (i j k l : Fin 4) :
    act A (normal a c) i j k l =
      c * (A 0 3 + A 1 2) * act first twist i j k l +
        c * (A 0 2 - A 1 3) * act second twist i j k l := by
  have s (i j : Fin 4) : A j i = -A i j := congrFun (congrFun hA i) j
  have d (i : Fin 4) : A i i = 0 := by linarith [s i i]
  let w : Fin 6 → ℝ := fun t => A (row t) (col t)
  have dec (p q : Fin 4) : A p q = ∑ t, w t * gen t p q := by
    fin_cases p <;> fin_cases q <;>
      norm_num [Fin.sum_univ_succ, w, row, col, gen, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3,
        s 2 3, d 0, d 1, d 2, d 3, Fin.ext_iff] <;> first | rfl | exact s _ _ | exact d _
  have hc (R : Tensor 4) : act A R i j k l = ∑ t, w t * act (gen t) R i j k l := by
    simp only [act, dec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => ?_
    ring
  have add_act (T : Matrix (Fin 4) (Fin 4) ℝ) :
      act T (normal a c) i j k l = a * act T spaceForm i j k l + c * act T twist i j k l := by
    simp only [act, normal, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hz : (∑ t, w t * act (gen t : Matrix _ _ ℝ) spaceForm i j k l) = 0 := by
    exact Finset.sum_eq_zero fun t _ => by rw [(real_certificate t i j k l).1, mul_zero]
  have ht : (∑ t, w t * act (gen t : Matrix _ _ ℝ) twist i j k l) =
      (A 0 3 + A 1 2) * act first twist i j k l +
        (A 0 2 - A 1 3) * act second twist i j k l := by
    calc
      _ = ∑ t, ((w t * gen t 0 3 + w t * gen t 1 2) * act first twist i j k l +
                (w t * gen t 0 2 - w t * gen t 1 3) * act second twist i j k l) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [(real_certificate t i j k l).2]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← dec]
  rw [add_act, hc spaceForm, hc twist, hz, ht]
  ring

set_option maxRecDepth 4096 in
lemma normal_bianchi (a c : ℝ) (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ q, (A q).transpose = -A q)
    (hB : ∀ q i j k l, act (A q) (normal a c) i j k l +
      act (A i) (normal a c) j q k l + act (A j) (normal a c) q i k l = 0)
    (q i j k l : Fin 4) : act (A q) (normal a c) i j k l = 0 := by
  let u : Fin 4 → ℝ := fun t => c * (A t 0 3 + A t 1 2)
  let v : Fin 4 → ℝ := fun t => c * (A t 0 2 - A t 1 3)
  have h (q i j k l : Fin 4) : act (A q) (normal a c) i j k l =
      u q * act first twist i j k l + v q * act second twist i j k l :=
    act_normal (A q) (hA q) a c i j k l
  simp only [h] at hB ⊢
  have u0 := hB 0 2 3 0 2
  have v0 := hB 0 2 3 0 3
  have u1 := hB 1 2 3 0 2
  have v1 := hB 1 2 3 0 3
  have u2 := hB 0 1 2 0 2
  have v2 := hB 0 1 2 0 3
  have u3 := hB 0 1 3 0 2
  have v3 := hB 0 1 3 0 3
  have first_cast (i j k l : Fin 4) :
      ((act firstInt (twistOf stdInt) i j k l : ℤ) : ℝ) = act first twist i j k l := by
    simp only [act, Int.cast_sum, Int.cast_add, Int.cast_mul, cast_first, cast_twist]
  have second_cast (i j k l : Fin 4) :
      ((act secondInt (twistOf stdInt) i j k l : ℤ) : ℝ) = act second twist i j k l := by
    simp only [act, Int.cast_sum, Int.cast_add, Int.cast_mul, cast_second, cast_twist]
  have first2302 : act first twist 2 3 0 2 = (-3) := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 2 3 0 2 = (-3) by decide +kernel)
  have first3002 : act first twist 3 0 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 3 0 0 2 = 0 by decide +kernel)
  have first0202 : act first twist 0 2 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 0 2 0 2 = 0 by decide +kernel)
  have first2303 : act first twist 2 3 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 2 3 0 3 = 0 by decide +kernel)
  have first3003 : act first twist 3 0 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 3 0 0 3 = 0 by decide +kernel)
  have first0203 : act first twist 0 2 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 0 2 0 3 = 0 by decide +kernel)
  have first3102 : act first twist 3 1 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 3 1 0 2 = 0 by decide +kernel)
  have first1202 : act first twist 1 2 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 1 2 0 2 = 0 by decide +kernel)
  have first3103 : act first twist 3 1 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 3 1 0 3 = 0 by decide +kernel)
  have first1203 : act first twist 1 2 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 1 2 0 3 = 0 by decide +kernel)
  have first2002 : act first twist 2 0 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 2 0 0 2 = 0 by decide +kernel)
  have first0102 : act first twist 0 1 0 2 = (-3) := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 0 1 0 2 = (-3) by decide +kernel)
  have first2003 : act first twist 2 0 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 2 0 0 3 = 0 by decide +kernel)
  have first0103 : act first twist 0 1 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 0 1 0 3 = 0 by decide +kernel)
  have first1302 : act first twist 1 3 0 2 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 1 3 0 2 = 0 by decide +kernel)
  have first1303 : act first twist 1 3 0 3 = 0 := by
    rw [← first_cast]
    exact_mod_cast (show act firstInt (twistOf stdInt) 1 3 0 3 = 0 by decide +kernel)
  simp only [first2302, first3002, first0202, first2303, first3003, first0203, first3102, first1202,
    first3103, first1203, first2002, first0102, first2003, first0103, first1302, first1303,
    ] at u0 v0 u1 v1 u2 v2 u3 v3
  have second2302 : act second twist 2 3 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 2 3 0 2 = 0 by decide +kernel)
  have second3002 : act second twist 3 0 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 3 0 0 2 = 0 by decide +kernel)
  have second0202 : act second twist 0 2 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 0 2 0 2 = 0 by decide +kernel)
  have second2303 : act second twist 2 3 0 3 = 3 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 2 3 0 3 = 3 by decide +kernel)
  have second3003 : act second twist 3 0 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 3 0 0 3 = 0 by decide +kernel)
  have second0203 : act second twist 0 2 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 0 2 0 3 = 0 by decide +kernel)
  have second3102 : act second twist 3 1 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 3 1 0 2 = 0 by decide +kernel)
  have second1202 : act second twist 1 2 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 1 2 0 2 = 0 by decide +kernel)
  have second3103 : act second twist 3 1 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 3 1 0 3 = 0 by decide +kernel)
  have second1203 : act second twist 1 2 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 1 2 0 3 = 0 by decide +kernel)
  have second2002 : act second twist 2 0 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 2 0 0 2 = 0 by decide +kernel)
  have second0102 : act second twist 0 1 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 0 1 0 2 = 0 by decide +kernel)
  have second2003 : act second twist 2 0 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 2 0 0 3 = 0 by decide +kernel)
  have second0103 : act second twist 0 1 0 3 = 3 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 0 1 0 3 = 3 by decide +kernel)
  have second1302 : act second twist 1 3 0 2 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 1 3 0 2 = 0 by decide +kernel)
  have second1303 : act second twist 1 3 0 3 = 0 := by
    rw [← second_cast]
    exact_mod_cast (show act secondInt (twistOf stdInt) 1 3 0 3 = 0 by decide +kernel)
  simp only [second2302, second3002, second0202, second2303, second3003, second0203, second3102, second1202,
    second3103, second1203, second2002, second0102, second2003, second0103, second1302, second1303,
    ] at u0 v0 u1 v1 u2 v2 u3 v3
  norm_num at u0 v0 u1 v1 u2 v2 u3 v3
  have hu (t : Fin 4) : u t = 0 := by
    fin_cases t <;> first | exact u0 | exact u1 | exact u2 | exact u3
  have hv (t : Fin 4) : v t = 0 := by
    fin_cases t <;> first | exact v0 | exact v1 | exact v2 | exact v3
  rw [hu, hv, zero_mul, zero_mul, add_zero]

private def T4 (E : Matrix (Fin n) (Fin n) ℝ) (X : Tensor n) : Tensor n := fun p q r s =>
  ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b

private lemma t4_apply : ∀ (E : Matrix (Fin n) (Fin n) ℝ) (X : Tensor n) p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b := fun _ _ _ _ _ _ => rfl

lemma nest (E : Matrix (Fin n) (Fin n) ℝ) (X : Tensor n) (p q r s : Fin n) : T4 E X p q r s =
      ∑ i, E i p * ∑ j, E j q * ∑ k, E k r * ∑ b, E b s * X i j k b := T4_nest t4_apply E X p q r s

lemma swap (e f : Fin n → ℝ) (g : Fin n → Fin n → ℝ) :
    ∑ p, e p * ∑ q, f q * g p q = ∑ q, f q * ∑ p, e p * g p q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma con (E O : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i : Fin n) :
    ∑ p, (E * O) p i * f p = ∑ a, O a i * ∑ p, E p a * f p := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma T4_comp (E O : Matrix (Fin n) (Fin n) ℝ) (X : Tensor n) : T4 (E * O) X = T4 O (T4 E X) := by
  funext i j k l
  have h2 : ∀ p q, ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ r', O r' k * ∑ b', O b' l * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p q
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    congr 1
    simp only [con]
    exact swap _ _ _
  have h3 : ∀ p, ∑ q, (E * O) q j * ∑ r, (E * O) r k * ∑ b, (E * O) b l * X p q r b =
      ∑ q', O q' j * ∑ r', O r' k * ∑ b', O b' l *
        ∑ q, E q q' * ∑ r, E r r' * ∑ b, E b b' * X p q r b := by
    intro p
    rw [con]
    refine Finset.sum_congr rfl fun r' _ => ?_
    simp only [h2]
    rw [swap]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [swap]
  rw [nest, nest, con]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [h3]
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [swap]
  congr 1
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [nest]

/-- Second Bianchi identity for the chart formulas. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (Model n)) (G : Model n → Matrix (Fin n) (Fin n) ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    ∀ x ∈ U, ∀ a l i j k : Fin n,
      covariantCurvature G x a l i j k + covariantCurvature G x a i j l k +
        covariantCurvature G x a j l i k = 0

/-- With a Clifford structure at each point and constant Jacobi characteristic polynomial, in an
orthonormal frame E at x the covariant derivative of the curvature in each frame direction is the
action of a skew symmetric matrix on the curvature. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Model n)) (G : Model n → Matrix (Fin n) (Fin n) ℝ) (P : Polynomial ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model n, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    ∀ x ∈ U, ∀ E : Matrix (Fin n) (Fin n) ℝ, E.transpose * G x * E = 1 → ∀ v : Fin n,
      ∃ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A ∧ ∀ i j k l,
        (∑ u, E u v * ∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * covariantCurvature G x d u p q r) =
        ∑ w, (A w i * (∑ p, ∑ q, ∑ r, ∑ b, E p w * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w j * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q w * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w k * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r w * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w l * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b w *
              ∑ d, G x d b * curvature G x d p q r))

/-- The spectrum on the three-dimensional orthogonal complement has a repeated root. -/
def H3 : Prop :=
  ∀ (U : Set (Model 4)) (G : Model 4 → Matrix (Fin 4) (Fin 4) ℝ) (P : Polynomial ℝ),
    IsOpen U → U.Nonempty → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin 4 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model 4, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin 4) (Fin 4) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ),
        (∀ s, (J s).transpose = -J s) ∧
        (∀ s, J s * J s = -1) ∧
        (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
        ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) =
          a * spaceForm i j k l +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    ∃ α β : ℝ, P = Polynomial.X * (Polynomial.X - Polynomial.C α)^2 *
      (Polynomial.X - Polynomial.C β)

/-- A Clifford tensor with a repeated transverse eigenvalue has the one-structure normal form
after an orthogonal change of frame. -/
def H4 : Prop :=
  ∀ (R : Tensor 4) (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ s, (J s).transpose = -J s) →
    (∀ s, J s * J s = -1) →
    (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
    (∀ i j k l, R i j k l = a * spaceForm i j k l +
      ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    (∀ u : Fin 4 → ℝ, ∑ i, u i * u i = 1 →
      ∃ α β : ℝ, (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C α)^2 *
          (Polynomial.X - Polynomial.C β)) →
    ∃ O : Matrix (Fin 4) (Fin 4) ℝ, O.transpose * O = 1 ∧
      ∃ a' c' : ℝ, T4 O R = normal a' c'

/-- A cyclic identity in the first three indices is preserved by a change of frame. -/
lemma cyc_frame {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (hY : ∀ u p q, Y u p q + Y p q u + Y q u p = 0) (v i j : Fin n) :
    (∑ u, ∑ p, ∑ q, E u v * E p i * E q j * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u i * E p j * E q v * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u j * E p v * E q i * Y u p q) = 0 := by
  have r1 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ p, ∑ q, f p q u := by
    intro f
    calc ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ q, ∑ p, f u p q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ p, f u p q := Finset.sum_comm
  rw [r1 fun u p q => E u i * E p j * E q v * Y u p q,
    r1 fun u p q => E u j * E p v * E q i * Y u p q,
    r1 fun u p q => E p j * E q v * E u i * Y p q u]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    linear_combination E u v * E p i * E q j * hY u p q

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 U G P hU hG hs hp hP hC x hx
  classical
  obtain ⟨α, β, hpoly⟩ := h3 U G P hU ⟨x, hx⟩ hG hs hp hP hC
  obtain ⟨F, hF, m, a₀, coeff, J, hJ1, hJ2, hJ3, hR⟩ := hC x hx
  let L : Tensor 4 := fun p q r b => ∑ d, G x d b * curvature G x d p q r
  have hFF : F * (F.transpose * G x) = 1 := mul_eq_one_comm.1 hF
  obtain ⟨O, hO, b, c, hN⟩ := h4 (T4 F L) m a₀ coeff J hJ1 hJ2 hJ3 hR (by
    intro w hw
    refine ⟨α, β, ?_⟩
    rw [← hpoly]
    have he := jacobi_frame t4_apply (E := F) (hs x) (curvature G x) w
    change (Matrix.of fun l i => ∑ j, ∑ k, w j * w k *
      T4 F (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k l).charpoly = P
    rw [he, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hFF, Matrix.one_mul]
    exact hP x hx (WithLp.toLp 2 (F.mulVec w)) (frame_unit hF w hw))
  let E := F * O
  have hE : E.transpose * G x * E = 1 := by
    dsimp [E]
    rw [Matrix.transpose_mul]
    calc
      _ = O.transpose * (F.transpose * G x * F) * O := by noncomm_ring
      _ = 1 := by rw [hF, Matrix.mul_one, hO]
  have hEN : T4 E L = normal b c := (T4_comp F O L).trans hN
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  choose A hA hD using fun v => h2 4 U G P hU hG hs hp hP hC x hx E hE v
  intro a l i j k
  have hB : ∀ d u p q r, covariantCurvature G x d u p q r + covariantCurvature G x d p q u r +
      covariantCurvature G x d q u p r = 0 := fun d u p q r => h1 4 U G hU hG hs hp x hx d u p q r
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ∀ u p q r b,
      X u p q r b = ∑ d, G x d b * covariantCurvature G x d u p q r := ⟨_, fun _ _ _ _ _ => rfl⟩
  have hXB : ∀ u p q r b, X u p q r b + X p q u r b + X q u p r b = 0 := by
    intro u p q r b
    simp only [hX, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ => by linear_combination G x d b * hB d u p q r
  have hcyc : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) + (∑ u, E u i * T4 E (X u) j v k l) +
      (∑ u, E u j * T4 E (X u) v i k l) = 0 := by
    intro v i j k l
    have key : ∀ v i j, (∑ u, E u v * T4 E (X u) i j k l) =
        ∑ u, ∑ p, ∑ q, E u v * E p i * E q j * ∑ r, ∑ b, E r k * E b l * X u p q r b := by
      intro v i j
      simp only [t4_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [key, key, key]
    refine cyc_frame E (fun u p q => ∑ r, ∑ b, E r k * E b l * X u p q r b) (fun u p q => ?_) v i j
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => by
      linear_combination E r k * E b l * hXB u p q r b
  have hD0 : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = 0 := by
    have hDf : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = ∑ w,
        (A v w i * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) w j k l +
          A v w j * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i w k l +
          A v w k * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j w l +
          A v w l * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k w) := by
      intro v i j k l
      simp only [t4_apply, hX]
      exact hD v i j k l

    have hf (v i j k l : Fin 4) : (∑ u, E u v * T4 E (X u) i j k l) =
        act (A v) (normal b c) i j k l := by
      rw [hDf]
      change act (A v) (T4 E L) i j k l = _
      rw [hEN]
    intro v i j k l
    rw [hf]
    exact normal_bianchi b c A hA (by simpa only [hf] using hcyc) v i j k l
  have hX0 : ∀ u p q r b, X u p q r b = 0 := by
    intro u
    exact T4_inj t4_apply hEF (fun i j k l => contract_inj hEF (f := fun u => T4 E (X u) i j k l)
      (fun v => hD0 v i j k l) u)
  have hdet := loc_isUnit ⟨hU, hG, hs, hp⟩ hx
  exact contract_inj (Matrix.mul_nonsing_inv _ hdet)
    (f := fun d => covariantCurvature G x d l i j k) (fun b => by rw [← hX]; exact hX0 l i j k b) a

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H4_R1
