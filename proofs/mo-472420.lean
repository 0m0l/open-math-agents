import OMAStatements.S_mo_472420
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped BigOperators Pointwise TensorProduct

namespace Mathoverflow472420

/-! ### Section 1: Fulton's complete `Pic = 0` toric 3-fold fan -/

abbrev Z3 : Type := Fin 3 → ℤ

def mkZ (a b c : ℤ) : Z3
  | 0 => a
  | 1 => b
  | 2 => c

def dotZ (u v : Z3) : ℤ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma dotZ_zero_left (v : Z3) : dotZ 0 v = 0 := by simp [dotZ]

lemma dotZ_add_left (u₁ u₂ v : Z3) : dotZ (u₁ + u₂) v = dotZ u₁ v + dotZ u₂ v := by
  simp only [dotZ, Pi.add_apply]; ring

lemma dotZ_sub_left (u₁ u₂ v : Z3) : dotZ (u₁ - u₂) v = dotZ u₁ v - dotZ u₂ v := by
  simp only [dotZ, Pi.sub_apply]; ring

lemma dotZ_neg_left (u v : Z3) : dotZ (-u) v = -dotZ u v := by
  simp only [dotZ, Pi.neg_apply]; ring

lemma dotZ_nsmul_left (n : ℕ) (u v : Z3) : dotZ (n • u) v = (n : ℤ) * dotZ u v := by
  simp only [dotZ, Pi.smul_apply, nsmul_eq_mul]; ring

lemma dotZ_zsmul_left (n : ℤ) (u v : Z3) : dotZ (n • u) v = n * dotZ u v := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul]; ring

lemma dotZ_add_right (u v₁ v₂ : Z3) : dotZ u (v₁ + v₂) = dotZ u v₁ + dotZ u v₂ := by
  simp only [dotZ, Pi.add_apply]; ring

lemma dotZ_zsmul_right (u : Z3) (n : ℤ) (v : Z3) : dotZ u (n • v) = n * dotZ u v := by
  simp only [dotZ, Pi.smul_apply, smul_eq_mul]; ring

lemma z3_ext {u v : Z3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext c; fin_cases c <;> assumption

def ray : Fin 8 → Z3
  | 0 => mkZ 1 2 3
  | 1 => mkZ 1 1 (-1)
  | 2 => mkZ 1 (-1) 1
  | 3 => mkZ 1 (-1) (-1)
  | 4 => mkZ (-1) 1 1
  | 5 => mkZ (-1) 1 (-1)
  | 6 => mkZ (-1) (-1) 1
  | 7 => mkZ (-1) (-1) (-1)

def coneRays : Fin 6 → Finset (Fin 8)
  | 0 => {0, 1, 2, 3}
  | 1 => {4, 5, 6, 7}
  | 2 => {0, 1, 4, 5}
  | 3 => {2, 3, 6, 7}
  | 4 => {0, 2, 4, 6}
  | 5 => {1, 3, 5, 7}

def coneMon (S : Finset (Fin 8)) : AddSubmonoid Z3 where
  carrier := {u | ∀ r ∈ S, 0 ≤ dotZ u (ray r)}
  zero_mem' _ _ := by rw [dotZ_zero_left]
  add_mem' ha hb r hr := by rw [dotZ_add_left]; exact add_nonneg (ha r hr) (hb r hr)

lemma coneMon_anti {S T : Finset (Fin 8)} (h : S ⊆ T) : coneMon T ≤ coneMon S :=
  fun _ hu r hr => hu r (h hr)

def wVec : Fin 6 → Z3
  | 0 => mkZ 1 0 0
  | 1 => mkZ (-1) 0 0
  | 2 => mkZ (-4) 5 0
  | 3 => mkZ 0 (-1) 0
  | 4 => mkZ (-4) 0 5
  | 5 => mkZ 0 0 (-1)

lemma wVec_pos (i : Fin 6) {r : Fin 8} (hr : r ∈ coneRays i) : 1 ≤ dotZ (wVec i) (ray r) := by
  fin_cases i <;> simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num [wVec, ray, mkZ, dotZ]

lemma wVec_mem (i : Fin 6) : wVec i ∈ coneMon (coneRays i) :=
  fun _ hr => le_trans zero_le_one (wVec_pos i hr)

lemma wVec_ne_zero (i : Fin 6) (h : wVec i = 0) : False := by
  fin_cases i
  · have := congr_fun h 0; norm_num [wVec, mkZ] at this
  · have := congr_fun h 0; norm_num [wVec, mkZ] at this
  · have := congr_fun h 0; norm_num [wVec, mkZ] at this
  · have := congr_fun h 1; norm_num [wVec, mkZ] at this
  · have := congr_fun h 0; norm_num [wVec, mkZ] at this
  · have := congr_fun h 2; norm_num [wVec, mkZ] at this

lemma exists_add_nsmul_of_pos {S : Finset (Fin 8)} {v : Z3} (hv : v ∈ coneMon S)
    {T : Finset (Fin 8)} (hT : ∀ r ∈ S, r ∉ T → 1 ≤ dotZ v (ray r))
    {u : Z3} (hu : u ∈ coneMon T) : ∃ n : ℕ, u + n • v ∈ coneMon S := by
  let N : ℕ := S.sum fun s => (-dotZ u (ray s)).toNat
  refine ⟨N, fun r hr => ?_⟩
  rw [dotZ_add_left, dotZ_nsmul_left]
  by_cases hrT : r ∈ T
  · exact add_nonneg (hu r hrT) (mul_nonneg (Nat.cast_nonneg N) (hv r hr))
  · have h1 : 1 ≤ dotZ v (ray r) := hT r hr hrT
    have h2 : (-dotZ u (ray r)).toNat ≤ N :=
      Finset.single_le_sum (f := fun s => (-dotZ u (ray s)).toNat) (fun _ _ => Nat.zero_le _) hr
    have h3 : -dotZ u (ray r) ≤ (N : ℤ) := le_trans (Int.self_le_toNat _) (Nat.cast_le.mpr h2)
    have h4 : (N : ℤ) * 1 ≤ (N : ℤ) * dotZ v (ray r) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    linarith

lemma exists_add_nsmul_wVec (i : Fin 6) (u : Z3) :
    ∃ n : ℕ, u + n • wVec i ∈ coneMon (coneRays i) :=
  exists_add_nsmul_of_pos (wVec_mem i) (T := ∅) (fun _ hr _ => wVec_pos i hr) (by simp [coneMon])

def sep (i j : Fin 6) : Z3 :=
  match i.1, j.1 with
  | 0, 1 => mkZ 1 0 0 | 0, 2 => mkZ 5 (-4) 1 | 0, 3 => mkZ 1 1 0
  | 0, 4 => mkZ 5 2 (-3) | 0, 5 => mkZ 1 0 1
  | 1, 0 => mkZ (-1) 0 0 | 1, 2 => mkZ (-1) (-1) 0 | 1, 3 => mkZ (-1) 1 0
  | 1, 4 => mkZ (-1) 0 (-1) | 1, 5 => mkZ (-1) 0 1
  | 2, 0 => mkZ (-5) 4 (-1) | 2, 1 => mkZ 1 1 0 | 2, 3 => mkZ (-4) 5 0
  | 2, 4 => mkZ 1 4 (-3) | 2, 5 => mkZ 0 1 1
  | 3, 0 => mkZ (-1) (-1) 0 | 3, 1 => mkZ 1 (-1) 0 | 3, 2 => mkZ 4 (-5) 0
  | 3, 4 => mkZ 0 (-1) (-1) | 3, 5 => mkZ 0 (-1) 1
  | 4, 0 => mkZ (-5) (-2) 3 | 4, 1 => mkZ 1 0 1 | 4, 2 => mkZ (-1) (-4) 3
  | 4, 3 => mkZ 0 1 1 | 4, 5 => mkZ (-4) 0 5
  | 5, 0 => mkZ (-1) 0 (-1) | 5, 1 => mkZ 1 0 (-1) | 5, 2 => mkZ 0 (-1) (-1)
  | 5, 3 => mkZ 0 1 (-1) | 5, 4 => mkZ 4 0 (-5)
  | _, _ => mkZ 0 0 0

lemma sep_self (i : Fin 6) : sep i i = 0 := by
  fin_cases i <;> (apply z3_ext <;> rfl)

lemma sep_symm_row (i : Fin 6) : ∀ j : Fin 6, sep j i = -sep i j := by
  fin_cases i <;> (intro j; fin_cases j <;> apply z3_ext <;> rfl)

lemma sep_symm (i j : Fin 6) : sep j i = -sep i j := sep_symm_row i j

lemma sep_abs_row (i : Fin 6) : ∀ (j : Fin 6) (c : Fin 3), -5 ≤ sep i j c ∧ sep i j c ≤ 5 := by
  have chk : ∀ z : ℤ, z = 0 ∨ z = 1 ∨ z = -1 ∨ z = 2 ∨ z = -2 ∨ z = 3 ∨ z = -3 ∨
      z = 4 ∨ z = -4 ∨ z = 5 ∨ z = -5 → -5 ≤ z ∧ z ≤ 5 := by omega
  fin_cases i <;> intro j c <;> fin_cases j <;> fin_cases c <;>
    exact chk _ (by first
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

lemma sep_abs_le (i j : Fin 6) (c : Fin 3) : |sep i j c| ≤ 5 :=
  abs_le.mpr (sep_abs_row i j c)

lemma sep_prop_aux (i j : Fin 6) (r : Fin 8) (hr : r ∈ coneRays i) :
    0 ≤ dotZ (sep i j) (ray r) := by
  have pos : ∀ k : ℕ, 0 ≤ (k : ℤ) := Nat.cast_nonneg
  fin_cases i <;>
    (simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at hr
     rcases hr with rfl | rfl | rfl | rfl <;> revert j <;> intro j <;> fin_cases j <;>
       exact pos _)

lemma sep_prop_strict (i j : Fin 6) (r : Fin 8) (hr : r ∈ coneRays i) (hrj : r ∉ coneRays j) :
    1 ≤ dotZ (sep i j) (ray r) := by
  have pos1 : ∀ k : ℕ, 1 ≤ ((k + 1 : ℕ) : ℤ) := fun _ => by omega
  fin_cases i <;>
    (simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at hr
     rcases hr with rfl | rfl | rfl | rfl <;> revert j hrj <;> intro j <;> fin_cases j <;>
       intro hrj <;>
       first
       | exact pos1 _
       | exact absurd (Finset.mem_insert_self _ _) hrj
       | exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hrj
       | exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
           (Finset.mem_insert_self _ _))) hrj
       | exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
           (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hrj)

lemma sep_prop (i j : Fin 6) (r : Fin 8) (hr : r ∈ coneRays i) :
    0 ≤ dotZ (sep i j) (ray r) ∧ (r ∉ coneRays j → 1 ≤ dotZ (sep i j) (ray r)) :=
  ⟨sep_prop_aux i j r hr, sep_prop_strict i j r hr⟩

lemma sep_mem (i j : Fin 6) : sep i j ∈ coneMon (coneRays i) :=
  fun r hr => (sep_prop i j r hr).1

lemma exists_add_nsmul_sep (i j : Fin 6) {u : Z3} (hu : u ∈ coneMon (coneRays i ∩ coneRays j)) :
    ∃ n : ℕ, u + n • sep i j ∈ coneMon (coneRays i) :=
  exists_add_nsmul_of_pos (sep_mem i j)
    (fun r hri hrij => (sep_prop i j r hri).2 fun hrj => hrij (Finset.mem_inter.mpr ⟨hri, hrj⟩)) hu

lemma exists_add_nsmul_sep3 (i j k : Fin 6) {u : Z3}
    (hu : u ∈ coneMon (coneRays i ∩ coneRays j ∩ coneRays k)) :
    ∃ n : ℕ, u + n • (sep i j + sep i k) ∈ coneMon (coneRays i) := by
  refine exists_add_nsmul_of_pos (AddSubmonoid.add_mem _ (sep_mem i j) (sep_mem i k))
    (fun r hri hrijk => ?_) hu
  rw [dotZ_add_left]
  have h1 := sep_prop i j r hri
  have h2 := sep_prop i k r hri
  by_cases hrj : r ∈ coneRays j
  · have hrk : r ∉ coneRays k := fun hrk =>
      hrijk (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hri, hrj⟩, hrk⟩)
    linarith [h1.1, h2.2 hrk]
  · linarith [h1.2 hrj, h2.1]

def nSep (i j : Fin 6) : ℕ :=
  match i.1, j.1 with
  | 0, 2 => 2 | 0, 4 => 2 | 2, 4 => 2 | 3, 4 => 5 | 4, 2 => 2 | 5, 2 => 5
  | a, b => if a = b then 0 else 1

def wSepVal (i j : Fin 6) (r : Fin 8) : ℤ :=
  dotZ (wVec j) (ray r) + (nSep i j : ℤ) * dotZ (sep i j) (ray r)

lemma wSepVal_nonneg (i : Fin 6) {r : Fin 8} (hr : r ∈ coneRays i) :
    ∀ j : Fin 6, 0 ≤ wSepVal i j r := by
  have pos : ∀ k : ℕ, 0 ≤ (k : ℤ) := Nat.cast_nonneg
  fin_cases i <;>
    (simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at hr
     rcases hr with rfl | rfl | rfl | rfl <;> intro j <;> fin_cases j <;>
       exact pos _)

lemma wVec_add_nSep_mem (i j : Fin 6) :
    wVec j + nSep i j • sep i j ∈ coneMon (coneRays i) := fun r hr => by
  rw [dotZ_add_left, dotZ_nsmul_left]; exact wSepVal_nonneg i hr j

lemma coneMon_span_zero (i : Fin 6) {u : Z3}
    (h : ∀ r ∈ coneRays i, dotZ u (ray r) = 0) : u = 0 := by
  fin_cases i
  · have h0 := h 0 (by simp [coneRays]); have h1 := h 1 (by simp [coneRays])
    have h2 := h 2 (by simp [coneRays]); have h3 := h 3 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega
  · have h0 := h 4 (by simp [coneRays]); have h1 := h 5 (by simp [coneRays])
    have h2 := h 6 (by simp [coneRays]); have h3 := h 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega
  · have h0 := h 0 (by simp [coneRays]); have h1 := h 1 (by simp [coneRays])
    have h2 := h 4 (by simp [coneRays]); have h3 := h 5 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega
  · have h0 := h 2 (by simp [coneRays]); have h1 := h 3 (by simp [coneRays])
    have h2 := h 6 (by simp [coneRays]); have h3 := h 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega
  · have h0 := h 0 (by simp [coneRays]); have h1 := h 2 (by simp [coneRays])
    have h2 := h 4 (by simp [coneRays]); have h3 := h 6 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega
  · have h0 := h 1 (by simp [coneRays]); have h1 := h 3 (by simp [coneRays])
    have h2 := h 5 (by simp [coneRays]); have h3 := h 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at h0 h1 h2 h3
    apply z3_ext <;> simp <;> omega

lemma coneMon_eq_zero (i : Fin 6) {u : Z3}
    (hu : u ∈ coneMon (coneRays i)) (hnu : -u ∈ coneMon (coneRays i)) : u = 0 :=
  coneMon_span_zero i fun r hr => by
    have h1 := hu r hr
    have h2 := hnu r hr
    rw [dotZ_neg_left] at h2
    omega

lemma inter_coneMon_eq_zero {u : Z3} (hu : ∀ i : Fin 6, u ∈ coneMon (coneRays i)) : u = 0 := by
  have h1 := hu 0 1 (by simp [coneRays])
  have h2 := hu 0 2 (by simp [coneRays])
  have h4 := hu 1 4 (by simp [coneRays])
  have h7 := hu 1 7 (by simp [coneRays])
  simp only [dotZ, ray, mkZ] at h1 h2 h4 h7
  apply z3_ext <;> simp <;> omega

lemma pic_zero {m : Fin 6 → Z3}
    (hm : ∀ i j : Fin 6, ∀ r ∈ coneRays i ∩ coneRays j,
      dotZ (m i) (ray r) = dotZ (m j) (ray r)) :
    ∀ i : Fin 6, m i = m 0 := by
  have eqOn : ∀ (i j : Fin 6) (r : Fin 8), r ∈ coneRays i → r ∈ coneRays j →
      (m i 0 - m 1 0) * ray r 0 + (m i 1 - m 1 1) * ray r 1 + (m i 2 - m 1 2) * ray r 2 =
      (m j 0 - m 1 0) * ray r 0 + (m j 1 - m 1 1) * ray r 1 + (m j 2 - m 1 2) * ray r 2 := by
    intro i j r hi hj
    have h := hm i j r (Finset.mem_inter.mpr ⟨hi, hj⟩)
    simp only [dotZ] at h; linarith
  have e12_4 := eqOn 2 1 4 (by simp [coneRays]) (by simp [coneRays])
  have e12_5 := eqOn 2 1 5 (by simp [coneRays]) (by simp [coneRays])
  have e13_6 := eqOn 3 1 6 (by simp [coneRays]) (by simp [coneRays])
  have e13_7 := eqOn 3 1 7 (by simp [coneRays]) (by simp [coneRays])
  have e14_4 := eqOn 4 1 4 (by simp [coneRays]) (by simp [coneRays])
  have e14_6 := eqOn 4 1 6 (by simp [coneRays]) (by simp [coneRays])
  have e15_5 := eqOn 5 1 5 (by simp [coneRays]) (by simp [coneRays])
  have e15_7 := eqOn 5 1 7 (by simp [coneRays]) (by simp [coneRays])
  have e24_0 := eqOn 4 2 0 (by simp [coneRays]) (by simp [coneRays])
  have e34_2 := eqOn 4 3 2 (by simp [coneRays]) (by simp [coneRays])
  have e25_1 := eqOn 5 2 1 (by simp [coneRays]) (by simp [coneRays])
  have e35_3 := eqOn 5 3 3 (by simp [coneRays]) (by simp [coneRays])
  have e02_0 := eqOn 0 2 0 (by simp [coneRays]) (by simp [coneRays])
  have e02_1 := eqOn 0 2 1 (by simp [coneRays]) (by simp [coneRays])
  have e03_2 := eqOn 0 3 2 (by simp [coneRays]) (by simp [coneRays])
  simp only [ray, mkZ, sub_self]
    at e12_4 e12_5 e13_6 e13_7 e14_4 e14_6 e15_5 e15_7 e24_0 e34_2 e25_1 e35_3 e02_0 e02_1 e03_2
  have h2 : m 2 0 = m 1 0 ∧ m 2 1 = m 1 1 ∧ m 2 2 = m 1 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h3 : m 3 0 = m 1 0 ∧ m 3 1 = m 1 1 ∧ m 3 2 = m 1 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h4 : m 4 0 = m 1 0 ∧ m 4 1 = m 1 1 ∧ m 4 2 = m 1 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h5 : m 5 0 = m 1 0 ∧ m 5 1 = m 1 1 ∧ m 5 2 = m 1 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have h0 : m 0 0 = m 1 0 ∧ m 0 1 = m 1 1 ∧ m 0 2 = m 1 2 :=
    ⟨by linarith, by linarith, by linarith⟩
  have heq : ∀ i : Fin 6, m i = m 1 := fun i => by
    fin_cases i
    · exact z3_ext h0.1 h0.2.1 h0.2.2
    · rfl
    · exact z3_ext h2.1 h2.2.1 h2.2.2
    · exact z3_ext h3.1 h3.2.1 h3.2.2
    · exact z3_ext h4.1 h4.2.1 h4.2.2
    · exact z3_ext h5.1 h5.2.1 h5.2.2
  exact fun i => (heq i).trans (heq 0).symm

lemma coneMon_rat_decomp (i : Fin 6) {u : Z3} (hu : u ∈ coneMon (coneRays i)) :
    ∃ (D : ℕ) (d : Fin 3 → Z3) (q : Fin 3 → ℕ),
      1 ≤ D ∧ (∀ t, d t ∈ coneMon (coneRays i)) ∧ (∀ t c, |d t c| ≤ 5) ∧
      D • u = q 0 • d 0 + q 1 • d 1 + q 2 • d 2 := by
  have mk_tri : ∀ (D : ℕ) (j0 j1 j2 : Fin 6) (q0 q1 q2 : ℤ),
      1 ≤ D → 0 ≤ q0 → 0 ≤ q1 → 0 ≤ q2 →
      (D : ℤ) • u = q0 • sep i j0 + q1 • sep i j1 + q2 • sep i j2 →
      ∃ (D' : ℕ) (d : Fin 3 → Z3) (q : Fin 3 → ℕ),
        1 ≤ D' ∧ (∀ t, d t ∈ coneMon (coneRays i)) ∧ (∀ t c, |d t c| ≤ 5) ∧
        D' • u = q 0 • d 0 + q 1 • d 1 + q 2 • d 2 := by
    intro D j0 j1 j2 q0 q1 q2 hD h0 h1 h2 heq
    refine ⟨D, ![sep i j0, sep i j1, sep i j2], ![q0.toNat, q1.toNat, q2.toNat], hD,
      fun t => by fin_cases t <;> exact sep_mem i _,
      fun t c => by fin_cases t <;> exact sep_abs_le i _ c, ?_⟩
    ext c
    have hc := congr_fun heq c
    have e0 : (q0.toNat : ℤ) = q0 := Int.toNat_of_nonneg h0
    have e1 : (q1.toNat : ℤ) = q1 := Int.toNat_of_nonneg h1
    have e2 : (q2.toNat : ℤ) = q2 := Int.toNat_of_nonneg h2
    change (D : ℤ) * u c =
      (q0.toNat : ℤ) * sep i j0 c + (q1.toNat : ℤ) * sep i j1 c + (q2.toNat : ℤ) * sep i j2 c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [e0, e1, e2]; exact hc
  fin_cases i
  · have r0 := hu 0 (by simp [coneRays]); have r1 := hu 1 (by simp [coneRays])
    have r2 := hu 2 (by simp [coneRays]); have r3 := hu 3 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ 2 * u 0 - 8 * u 1 - 2 * u 2
    · exact mk_tri 40 2 4 5 (2 * u 0 - 8 * u 1 - 2 * u 2) (4 * u 0 + 4 * u 1 - 4 * u 2)
        (10 * u 0 + 20 * u 1 + 30 * u 2) (by omega) h (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 6 3 4 5 (-2 * u 0 + 8 * u 1 + 2 * u 2) (u 0 - u 1 - u 2)
        (3 * u 0 - 3 * u 1 + 3 * u 2) (by omega) (by omega) (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
  · have r0 := hu 4 (by simp [coneRays]); have r1 := hu 5 (by simp [coneRays])
    have r2 := hu 6 (by simp [coneRays]); have r3 := hu 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ -2 * u 1
    · exact mk_tri 2 2 4 5 (-2 * u 1) (-u 0 + u 1 - u 2) (-u 0 + u 1 + u 2)
        (by omega) h (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 2 3 4 5 (2 * u 1) (-u 0 - u 1 - u 2) (-u 0 - u 1 + u 2)
        (by omega) (by omega) (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
  · have r0 := hu 0 (by simp [coneRays]); have r1 := hu 1 (by simp [coneRays])
    have r2 := hu 4 (by simp [coneRays]); have r3 := hu 5 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ -7 * u 0 + u 1 - u 2
    · exact mk_tri 40 0 4 5 (-7 * u 0 + u 1 - u 2) (5 * u 0 + 5 * u 1 - 5 * u 2)
        (8 * u 0 + 16 * u 1 + 24 * u 2) (by omega) h (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 6 1 4 5 (7 * u 0 - u 1 + u 2) (-u 0 + u 1 - u 2)
        (-3 * u 0 + 3 * u 1 + 3 * u 2) (by omega) (by omega) (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
  · have r0 := hu 2 (by simp [coneRays]); have r1 := hu 3 (by simp [coneRays])
    have r2 := hu 6 (by simp [coneRays]); have r3 := hu 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ -2 * u 0
    · exact mk_tri 2 0 4 5 (-2 * u 0) (u 0 - u 1 - u 2) (u 0 - u 1 + u 2)
        (by omega) h (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 2 1 4 5 (2 * u 0) (-u 0 - u 1 - u 2) (-u 0 - u 1 + u 2)
        (by omega) (by omega) (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
  · have r0 := hu 0 (by simp [coneRays]); have r1 := hu 2 (by simp [coneRays])
    have r2 := hu 4 (by simp [coneRays]); have r3 := hu 6 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ -7 * u 0 + u 1 - u 2
    · exact mk_tri 30 0 2 3 (-7 * u 0 + u 1 - u 2) (5 * u 0 - 5 * u 1 + 5 * u 2)
        (6 * u 0 + 12 * u 1 + 18 * u 2) (by omega) h (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 8 1 2 3 (7 * u 0 - u 1 + u 2) (-u 0 - u 1 + u 2)
        (-4 * u 0 + 4 * u 1 + 4 * u 2) (by omega) (by omega) (by omega) (by omega)
        (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
  · have r0 := hu 1 (by simp [coneRays]); have r1 := hu 3 (by simp [coneRays])
    have r2 := hu 5 (by simp [coneRays]); have r3 := hu 7 (by simp [coneRays])
    simp only [dotZ, ray, mkZ] at r0 r1 r2 r3
    by_cases h : 0 ≤ -2 * u 0
    · exact mk_tri 2 0 2 3 (-2 * u 0) (u 0 - u 1 - u 2) (u 0 + u 1 - u 2)
        (by omega) h (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)
    · exact mk_tri 2 1 2 3 (2 * u 0) (-u 0 - u 1 - u 2) (-u 0 + u 1 - u 2)
        (by omega) (by omega) (by omega) (by omega) (by apply z3_ext <;> simp [sep, mkZ] <;> ring)

lemma coneMon_fg (i : Fin 6) :
    ∃ G : Set Z3, G.Finite ∧ AddSubmonoid.closure G = coneMon (coneRays i) := by
  let seg : Set ℤ := (fun k : Fin 31 => (k.1 : ℤ) - 15) '' Set.univ
  have hseg : seg.Finite := Set.toFinite seg
  have hIcc : Set.Icc (-15 : ℤ) 15 ⊆ seg := fun z hz => by
    rcases hz with ⟨h1, h2⟩
    exact ⟨⟨(z + 15).toNat, by omega⟩, trivial, by dsimp only; omega⟩
  let box : Set Z3 := Set.univ.pi fun _ : Fin 3 => Set.Icc (-15 : ℤ) 15
  have hbox : box.Finite :=
    (Set.Finite.pi fun _ => hseg).subset fun u hu c _ => hIcc (hu c trivial)
  let G : Set Z3 := box ∩ coneMon (coneRays i)
  refine ⟨G, hbox.inter_of_left _,
    le_antisymm (AddSubmonoid.closure_le.mpr Set.inter_subset_right) ?_⟩
  intro u hu
  obtain ⟨D, d, q, hD, hdM, hdB, heq⟩ := coneMon_rat_decomp i hu
  have hdG : ∀ t : Fin 3, d t ∈ G := fun t =>
    ⟨fun c _ => by have := hdB t c; exact ⟨by linarith [neg_abs_le (d t c)],
      by linarith [le_abs_self (d t c)]⟩, hdM t⟩
  let u₀ : Z3 := u - ((q 0 / D) • d 0 + (q 1 / D) • d 1 + (q 2 / D) • d 2)
  have hDu₀ : D • u₀ = (q 0 % D) • d 0 + (q 1 % D) • d 1 + (q 2 % D) • d 2 := by
    ext c
    have hc := congr_fun heq c
    have e0 := (Nat.div_add_mod (q 0) D).symm
    have e1 := (Nat.div_add_mod (q 1) D).symm
    have e2 := (Nat.div_add_mod (q 2) D).symm
    change (D : ℤ) * u c = (q 0 : ℤ) * d 0 c + (q 1 : ℤ) * d 1 c + (q 2 : ℤ) * d 2 c at hc
    change (D : ℤ) * (u c - ((q 0 / D : ℕ) * d 0 c + (q 1 / D : ℕ) * d 1 c +
        (q 2 / D : ℕ) * d 2 c)) =
      (q 0 % D : ℕ) * d 0 c + (q 1 % D : ℕ) * d 1 c + (q 2 % D : ℕ) * d 2 c
    have i0 : (q 0 : ℤ) = (D : ℤ) * (q 0 / D : ℕ) + (q 0 % D : ℕ) := by exact_mod_cast e0
    have i1 : (q 1 : ℤ) = (D : ℤ) * (q 1 / D : ℕ) + (q 1 % D : ℕ) := by exact_mod_cast e1
    have i2 : (q 2 : ℤ) = (D : ℤ) * (q 2 / D : ℕ) + (q 2 % D : ℕ) := by exact_mod_cast e2
    linear_combination hc + i0 * d 0 c + i1 * d 1 c + i2 * d 2 c
  have hu₀M : u₀ ∈ coneMon (coneRays i) := by
    intro r hr
    have h1 : 0 ≤ dotZ (D • u₀) (ray r) := by
      rw [hDu₀]
      exact (coneMon (coneRays i)).add_mem
        ((coneMon (coneRays i)).add_mem ((coneMon (coneRays i)).nsmul_mem (hdM 0) _)
          ((coneMon (coneRays i)).nsmul_mem (hdM 1) _))
        ((coneMon (coneRays i)).nsmul_mem (hdM 2) _) r hr
    rw [dotZ_nsmul_left] at h1
    have hD' : (0 : ℤ) < D := by omega
    exact nonneg_of_mul_nonneg_right h1 hD'
  have hu₀B : u₀ ∈ box := by
    intro c _
    have hc : (D : ℤ) * u₀ c =
        (q 0 % D : ℕ) * d 0 c + (q 1 % D : ℕ) * d 1 c + (q 2 % D : ℕ) * d 2 c :=
      congr_fun hDu₀ c
    have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
    have m0 : ((q 0 % D : ℕ) : ℤ) < D := Nat.cast_lt.mpr (Nat.mod_lt (q 0) hD)
    have m1 : ((q 1 % D : ℕ) : ℤ) < D := Nat.cast_lt.mpr (Nat.mod_lt (q 1) hD)
    have m2 : ((q 2 % D : ℕ) : ℤ) < D := Nat.cast_lt.mpr (Nat.mod_lt (q 2) hD)
    have b0 := abs_le.mp (hdB 0 c); have b1 := abs_le.mp (hdB 1 c); have b2 := abs_le.mp (hdB 2 c)
    have hterm : ∀ (r z : ℤ), 0 ≤ r → r ≤ D → -5 ≤ z → z ≤ 5 →
        -(5 * (D : ℤ)) ≤ r * z ∧ r * z ≤ 5 * (D : ℤ) := fun r z hr hrD hz1 hz2 =>
      ⟨by have h1 : r * (-5) ≤ r * z := mul_le_mul_of_nonneg_left hz1 hr
          have h2 : r * 5 ≤ (D : ℤ) * 5 := mul_le_mul_of_nonneg_right hrD (by norm_num)
          linarith,
       by have h1 : r * z ≤ r * 5 := mul_le_mul_of_nonneg_left hz2 hr
          have h2 : r * 5 ≤ (D : ℤ) * 5 := mul_le_mul_of_nonneg_right hrD (by norm_num)
          linarith⟩
    obtain ⟨l0, u0'⟩ := hterm ((q 0 % D : ℕ) : ℤ) (d 0 c) (Nat.cast_nonneg _) m0.le b0.1 b0.2
    obtain ⟨l1, u1'⟩ := hterm ((q 1 % D : ℕ) : ℤ) (d 1 c) (Nat.cast_nonneg _) m1.le b1.1 b1.2
    obtain ⟨l2, u2'⟩ := hterm ((q 2 % D : ℕ) : ℤ) (d 2 c) (Nat.cast_nonneg _) m2.le b2.1 b2.2
    have hlo : (D : ℤ) * (-15) ≤ (D : ℤ) * u₀ c := by linarith
    have hhi : (D : ℤ) * u₀ c ≤ (D : ℤ) * 15 := by linarith
    have hDpos : (0 : ℤ) < D := by linarith
    exact ⟨le_of_mul_le_mul_left hlo hDpos, le_of_mul_le_mul_left hhi hDpos⟩
  have hu_eq : u = u₀ + ((q 0 / D) • d 0 + (q 1 / D) • d 1 + (q 2 / D) • d 2) := by
    simp [u₀]
  rw [hu_eq]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨hu₀B, hu₀M⟩)
    (AddSubmonoid.add_mem _
      (AddSubmonoid.add_mem _
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hdG 0)) _)
        (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hdG 1)) _))
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (hdG 2)) _))

def coneEnum : Fin 6 → Fin 4 → Fin 8
  | 0 => ![0, 1, 2, 3]
  | 1 => ![4, 5, 6, 7]
  | 2 => ![0, 1, 4, 5]
  | 3 => ![2, 3, 6, 7]
  | 4 => ![0, 2, 4, 6]
  | 5 => ![1, 3, 5, 7]

lemma coneEnum_mem (i : Fin 6) (k : Fin 4) : coneEnum i k ∈ coneRays i := by
  fin_cases i <;> fin_cases k <;> simp [coneEnum, coneRays]

lemma coneRays_subset_coneEnum (i : Fin 6) {r : Fin 8} (hr : r ∈ coneRays i) :
    ∃ k : Fin 4, coneEnum i k = r := by
  fin_cases i <;> (simp only [coneRays, Finset.mem_insert, Finset.mem_singleton] at hr
                   rcases hr with rfl | rfl | rfl | rfl)
  all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

lemma exists_generic_interior (i : Fin 6) (D : Finset Z3) :
    ∃ v₀ : Z3, (∀ u ∈ coneMon (coneRays i), 0 ≤ dotZ u v₀) ∧
      (∀ u ∈ coneMon (coneRays i), dotZ u v₀ = 0 → u = 0) ∧
      (∀ d ∈ D, d ≠ 0 → dotZ d v₀ ≠ 0) := by
  let bound (d : Z3) : ℕ :=
    (Finset.univ : Finset (Fin 4)).sum fun k => (dotZ d (ray (coneEnum i k))).natAbs
  let T : ℤ := (D.sum bound : ℕ) + 2
  have hT : 2 ≤ T := by omega
  let c : Fin 4 → ℤ
    | 0 => 1
    | 1 => T
    | 2 => T ^ 2
    | 3 => T ^ 3
  have hc_pos : ∀ k : Fin 4, 1 ≤ c k := by
    intro k
    fin_cases k
    · norm_num [c]
    · change 1 ≤ T; linarith
    · change 1 ≤ T ^ 2; nlinarith
    · change 1 ≤ T ^ 3; nlinarith [sq_nonneg T]
  let v₀ : Z3 := c 0 • ray (coneEnum i 0) + c 1 • ray (coneEnum i 1) +
    c 2 • ray (coneEnum i 2) + c 3 • ray (coneEnum i 3)
  have hdot : ∀ u : Z3, dotZ u v₀ =
      c 0 * dotZ u (ray (coneEnum i 0)) + c 1 * dotZ u (ray (coneEnum i 1)) +
      c 2 * dotZ u (ray (coneEnum i 2)) + c 3 * dotZ u (ray (coneEnum i 3)) := by
    intro u; simp only [v₀, dotZ_add_right, dotZ_zsmul_right]
  refine ⟨v₀, ?_, ?_, ?_⟩
  · intro u hu; rw [hdot]
    have p : ∀ k : Fin 4, 0 ≤ c k * dotZ u (ray (coneEnum i k)) := fun k =>
      mul_nonneg (by linarith [hc_pos k]) (hu _ (coneEnum_mem i k))
    linarith [p 0, p 1, p 2, p 3]
  · intro u hu h0; rw [hdot] at h0
    have p : ∀ k : Fin 4, 0 ≤ c k * dotZ u (ray (coneEnum i k)) := fun k =>
      mul_nonneg (by linarith [hc_pos k]) (hu _ (coneEnum_mem i k))
    refine coneMon_span_zero i fun r hr => ?_
    obtain ⟨k, rfl⟩ := coneRays_subset_coneEnum i hr
    have p0 := p 0; have p1 := p 1; have p2 := p 2; have p3 := p 3
    have hk : c k * dotZ u (ray (coneEnum i k)) = 0 := by
      fin_cases k
      · change c 0 * dotZ u (ray (coneEnum i 0)) = 0; linarith
      · change c 1 * dotZ u (ray (coneEnum i 1)) = 0; linarith
      · change c 2 * dotZ u (ray (coneEnum i 2)) = 0; linarith
      · change c 3 * dotZ u (ray (coneEnum i 3)) = 0; linarith
    exact (mul_eq_zero.mp hk).resolve_left (by linarith [hc_pos k])
  · intro d hd hne hzero
    rw [hdot] at hzero
    let a : Fin 4 → ℤ := fun k => dotZ d (ray (coneEnum i k))
    have haB : ∀ k : Fin 4, |a k| ≤ T - 2 := by
      intro k
      have h1 : (a k).natAbs ≤ bound d :=
        Finset.single_le_sum (f := fun j => (dotZ d (ray (coneEnum i j))).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h2 : bound d ≤ D.sum bound :=
        Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) hd
      have h12 : ((a k).natAbs : ℤ) ≤ (D.sum bound : ℕ) := Nat.cast_le.mpr (h1.trans h2)
      have h3 : |a k| = ((a k).natAbs : ℤ) := Int.abs_eq_natAbs (a k)
      linarith
    have hpoly : a 0 + T * a 1 + T ^ 2 * a 2 + T ^ 3 * a 3 = 0 := by
      change 1 * a 0 + T * a 1 + T ^ 2 * a 2 + T ^ 3 * a 3 = 0 at hzero; linarith
    have hT2nn : (0 : ℤ) ≤ T ^ 2 := by nlinarith
    have hT3nn : (0 : ℤ) ≤ T ^ 3 := by nlinarith
    have s0 := abs_le.mp (haB 0); have s1 := abs_le.mp (haB 1); have s2 := abs_le.mp (haB 2)
    have hrem2 : -(T ^ 2) < a 0 + T * a 1 ∧ a 0 + T * a 1 < T ^ 2 :=
      ⟨by nlinarith, by nlinarith⟩
    have hrem3 : -(T ^ 3) < a 0 + T * a 1 + T ^ 2 * a 2 ∧
        a 0 + T * a 1 + T ^ 2 * a 2 < T ^ 3 := by
      have h1 : T ^ 2 * (-(T - 2)) ≤ T ^ 2 * a 2 := mul_le_mul_of_nonneg_left s2.1 hT2nn
      have h2 : T ^ 2 * a 2 ≤ T ^ 2 * (T - 2) := mul_le_mul_of_nonneg_left s2.2 hT2nn
      exact ⟨by nlinarith, by nlinarith⟩
    have ha3 : a 3 = 0 := by
      by_contra h3
      rcases lt_or_gt_of_ne h3 with hlt | hgt
      · linarith [mul_le_mul_of_nonneg_left (show a 3 ≤ -1 by omega) hT3nn]
      · linarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a 3 by omega) hT3nn]
    have ha2 : a 2 = 0 := by
      rw [ha3, mul_zero, add_zero] at hpoly
      by_contra h2
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · linarith [mul_le_mul_of_nonneg_left (show a 2 ≤ -1 by omega) hT2nn]
      · linarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a 2 by omega) hT2nn]
    have ha1 : a 1 = 0 := by
      rw [ha3, ha2] at hpoly
      by_contra h1
      rcases lt_or_gt_of_ne h1 with hlt | hgt <;> nlinarith
    have ha0 : a 0 = 0 := by rw [ha3, ha2, ha1] at hpoly; linarith
    apply hne
    refine coneMon_span_zero i fun r hr => ?_
    obtain ⟨k, rfl⟩ := coneRays_subset_coneEnum i hr
    fin_cases k
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3

/-! ### Section 2: Laurent UFD `RT`, ray valuations, cone subalgebras, and pinched ring `A0` -/

abbrev RT : Type := AddMonoidAlgebra ℂ Z3

noncomputable def mon (u : Z3) : RT := AddMonoidAlgebra.single u 1

lemma mon_zero : mon 0 = 1 := rfl

lemma mon_add (u v : Z3) : mon (u + v) = mon u * mon v := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

lemma mon_nsmul (n : ℕ) (u : Z3) : mon (n • u) = mon u ^ n := by
  induction n with
  | zero => simp [mon_zero]
  | succ n ih => rw [succ_nsmul, mon_add, ih, pow_succ]

lemma mon_ne_zero (u : Z3) : mon u ≠ 0 := by
  simp [mon]

lemma mon_mul_coeff (m : Z3) (f : RT) (u : Z3) : (mon m * f).coeff u = f.coeff (u - m) := by
  rw [mon, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (u - m)
    (fun _ _ => ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩), one_mul]

lemma mem_support_mon_mul (m : Z3) (f : RT) (u : Z3) :
    u ∈ (mon m * f).coeff.support ↔ u - m ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, mon_mul_coeff]

noncomputable abbrev Poly3 : Type := MvPolynomial (Fin 3) ℂ

noncomputable def prodXYZ : Poly3 := MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2

lemma prodXYZ_ne_zero : prodXYZ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
    (MvPolynomial.X_ne_zero 2)

noncomputable def polyToRT : Poly3 →+* RT :=
  (MvPolynomial.aeval (R := ℂ) (fun c : Fin 3 => mon (Pi.single c 1))).toRingHom

lemma isUnit_polyToRT_prodXYZ : IsUnit (polyToRT prodXYZ) := by
  have hu : ∀ c : Fin 3, IsUnit (mon (Pi.single c 1)) := fun c =>
    isUnit_iff_exists_inv.mpr ⟨mon (-Pi.single c 1), by rw [← mon_add, add_neg_cancel, mon_zero]⟩
  simpa [prodXYZ, polyToRT, map_mul] using ((hu 0).mul (hu 1)).mul (hu 2)

noncomputable def locToRT : Localization.Away prodXYZ →+* RT :=
  IsLocalization.Away.lift prodXYZ isUnit_polyToRT_prodXYZ

noncomputable def locXUnit (c : Fin 3) : (Localization.Away prodXYZ)ˣ :=
  (show IsUnit (algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.X c)) from by
    have h : IsUnit (algebraMap Poly3 (Localization.Away prodXYZ) prodXYZ) :=
      IsLocalization.map_units (Localization.Away prodXYZ)
        (⟨prodXYZ, Submonoid.mem_powers prodXYZ⟩ : Submonoid.powers prodXYZ)
    rw [prodXYZ, map_mul, map_mul] at h
    have h01 := isUnit_of_mul_isUnit_left h
    have h2 := isUnit_of_mul_isUnit_right h
    fin_cases c
    · exact isUnit_of_mul_isUnit_left h01
    · exact isUnit_of_mul_isUnit_right h01
    · exact h2).unit

lemma locXUnit_val (c : Fin 3) :
    (locXUnit c : Localization.Away prodXYZ) =
      algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.X c) := rfl

noncomputable def z3ToLocUnit (u : Z3) : (Localization.Away prodXYZ)ˣ :=
  locXUnit 0 ^ (u 0) * locXUnit 1 ^ (u 1) * locXUnit 2 ^ (u 2)

lemma z3ToLocUnit_map : ∀ u v : Z3, z3ToLocUnit (u + v) = z3ToLocUnit u * z3ToLocUnit v := by
  intro u v
  ext
  simp only [z3ToLocUnit, Pi.add_apply, zpow_add, Units.val_mul]
  ring

noncomputable def rtToLoc : RT →+* Localization.Away prodXYZ :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap ℂ (Localization.Away prodXYZ))
    { toFun := fun u => (z3ToLocUnit u.toAdd : Localization.Away prodXYZ)
      map_one' := by
        change (z3ToLocUnit 0 : Localization.Away prodXYZ) = 1
        simp [z3ToLocUnit]
      map_mul' := fun x y => by
        change (z3ToLocUnit (x.toAdd + y.toAdd) : Localization.Away prodXYZ) =
          (z3ToLocUnit x.toAdd : Localization.Away prodXYZ) * (z3ToLocUnit y.toAdd : _)
        rw [z3ToLocUnit_map, Units.val_mul] }
    (fun _ _ => Algebra.commutes _ _)

lemma rtToLoc_single (u : Z3) (c : ℂ) :
    rtToLoc (AddMonoidAlgebra.single u c) =
      algebraMap ℂ (Localization.Away prodXYZ) c * (z3ToLocUnit u : Localization.Away prodXYZ) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

lemma locToRT_alg (p : Poly3) :
    locToRT (algebraMap Poly3 (Localization.Away prodXYZ) p) = polyToRT p :=
  IsLocalization.Away.lift_eq prodXYZ isUnit_polyToRT_prodXYZ p

lemma locToRT_comp_rtToLoc : locToRT.comp rtToLoc = RingHom.id RT := by
  refine AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun u => ?_)
  · change locToRT (rtToLoc (AddMonoidAlgebra.single 0 c)) = AddMonoidAlgebra.single 0 c
    have h1 : rtToLoc (AddMonoidAlgebra.single 0 c) =
        algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.C c) := by
      rw [rtToLoc_single]
      have hz0 : (z3ToLocUnit 0 : Localization.Away prodXYZ) = 1 := by simp [z3ToLocUnit]
      rw [hz0, mul_one, IsScalarTower.algebraMap_apply ℂ Poly3 (Localization.Away prodXYZ),
        MvPolynomial.algebraMap_eq]
    rw [h1, locToRT_alg]
    exact MvPolynomial.aeval_C _ c
  · have hxu : ∀ c : Fin 3, locToRT (locXUnit c : Localization.Away prodXYZ) =
        mon (Pi.single c 1) := fun c => by
      rw [locXUnit_val, locToRT_alg]; exact MvPolynomial.aeval_X _ c
    have hzpow : ∀ (c : Fin 3) (n : ℤ),
        locToRT ((locXUnit c ^ n : (Localization.Away prodXYZ)ˣ) : Localization.Away prodXYZ) =
          mon (n • Pi.single c 1) := by
      intro c n
      induction n with
      | zero => simp [mon_zero]
      | succ k ih =>
        rw [zpow_add_one, Units.val_mul, map_mul, ih, hxu c, ← mon_add, add_zsmul, one_zsmul]
      | pred k ih =>
        have hstep : locXUnit c ^ (-(k : ℤ) - 1) * locXUnit c = locXUnit c ^ (-(k : ℤ)) := by
          rw [← zpow_add_one, sub_add_cancel]
        have hm : locToRT ((locXUnit c ^ (-(k : ℤ) - 1) : _) : _) * mon (Pi.single c 1) =
            mon ((-(k : ℤ)) • Pi.single c 1) := by
          rw [← hxu c, ← map_mul, ← Units.val_mul, hstep, ih]
        calc locToRT ((locXUnit c ^ (-(k : ℤ) - 1) : _) : _)
            = locToRT ((locXUnit c ^ (-(k : ℤ) - 1) : _) : _) * mon (Pi.single c 1) *
                mon (-Pi.single c 1) := by
              rw [mul_assoc, ← mon_add, add_neg_cancel, mon_zero, mul_one]
          _ = mon ((-(k : ℤ) - 1) • Pi.single c 1) := by
              rw [hm, ← mon_add, sub_eq_add_neg, add_zsmul, neg_one_zsmul]
    change locToRT (rtToLoc (mon u)) = mon u
    have hru : rtToLoc (mon u) = (z3ToLocUnit u : Localization.Away prodXYZ) := by
      rw [mon, rtToLoc_single, map_one, one_mul]
    rw [hru]
    simp only [z3ToLocUnit, Units.val_mul, map_mul, hzpow, ← mon_add]
    congr 1; apply z3_ext <;> simp

lemma rtToLoc_comp_locToRT :
    rtToLoc.comp locToRT = RingHom.id (Localization.Away prodXYZ) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers prodXYZ) ?_
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · change rtToLoc (locToRT (algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.C c))) =
      algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.C c)
    rw [locToRT_alg]
    have hpc : polyToRT (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c :=
      MvPolynomial.aeval_C _ c
    rw [hpc]
    rw [rtToLoc_single]
    have hz0 : (z3ToLocUnit 0 : Localization.Away prodXYZ) = 1 := by simp [z3ToLocUnit]
    rw [hz0, mul_one, IsScalarTower.algebraMap_apply ℂ Poly3 (Localization.Away prodXYZ),
      MvPolynomial.algebraMap_eq]
  · change rtToLoc (locToRT (algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.X i))) =
      algebraMap Poly3 (Localization.Away prodXYZ) (MvPolynomial.X i)
    rw [locToRT_alg]
    have hpx : polyToRT (MvPolynomial.X i) = mon (Pi.single i 1) := MvPolynomial.aeval_X _ i
    have hrm : rtToLoc (mon (Pi.single i 1)) =
        (z3ToLocUnit (Pi.single i 1) : Localization.Away prodXYZ) := by
      rw [mon, rtToLoc_single, map_one, one_mul]
    rw [hpx, hrm]
    fin_cases i <;> simp [z3ToLocUnit, locXUnit_val]

noncomputable def rtEquivLoc : Localization.Away prodXYZ ≃+* RT :=
  RingEquiv.ofRingHom locToRT rtToLoc locToRT_comp_rtToLoc rtToLoc_comp_locToRT

instance instIsDomainLoc : IsDomain (Localization.Away prodXYZ) :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero prodXYZ_ne_zero))

instance instIsDomainRT : IsDomain RT :=
  MulEquiv.isDomain (Localization.Away prodXYZ) rtEquivLoc.symm.toMulEquiv

instance instUFDRT : UniqueFactorizationMonoid RT :=
  MulEquiv.uniqueFactorizationMonoid rtEquivLoc.toMulEquiv
    ((IsLocalization.toLocalizationMap (Submonoid.powers prodXYZ)
      (Localization.Away prodXYZ)).uniqueFactorizationMonoid)

instance instIsIntegrallyClosedRT : IsIntegrallyClosed RT :=
  UniqueFactorizationMonoid.instIsIntegrallyClosed

/-! #### Locally principal ideals in a UFD are principal -/

lemma ufd_dvd_of_dvd_pow_mul {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {ι : Type*} (F : Finset ι) (s : ι → R) (hs : Ideal.span (s '' (F : Set ι)) = ⊤)
    {f : R} : ∀ {x : R}, (∀ t ∈ F, ∃ n : ℕ, f ∣ s t ^ n * x) → f ∣ x := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    intro x hdvd
    obtain ⟨t, ht⟩ : F.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hs
    obtain ⟨n, h0⟩ := hdvd t ht
    rw [zero_dvd_iff] at h0
    by_cases hx : x = 0
    · simp [hx]
    · have hsub : s '' (F : Set ι) ⊆ (⊥ : Ideal R) := by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨m, hm⟩ := hdvd u hu
        exact Ideal.mem_bot.mpr
          (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (zero_dvd_iff.mp hm)).resolve_right hx))
      have htop : (⊤ : Ideal R) ≤ ⊥ := hs ▸ Ideal.span_le.mpr hsub
      exact absurd (Ideal.mem_bot.mp (htop trivial) : (1 : R) = 0) one_ne_zero
  | h₂ u hu => intro _ _; exact hu.dvd
  | h₃ g p _ hp' ih =>
    intro x hdvd
    have hpx : p ∣ x := by
      by_contra hnpx
      have hps : s '' (F : Set ι) ⊆ (Ideal.span {p} : Set R) := by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨n, hn⟩ := hdvd t ht
        have hp_mul : p ∣ s t ^ n * x := (dvd_mul_right p g).trans hn
        exact Ideal.mem_span_singleton.mpr
          (hp'.dvd_of_dvd_pow ((hp'.dvd_mul.mp hp_mul).resolve_right hnpx))
      have htop : (⊤ : Ideal R) ≤ Ideal.span {p} := hs ▸ Ideal.span_le.mpr hps
      exact hp'.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp (htop trivial)))
    rcases hpx with ⟨y, rfl⟩
    refine mul_dvd_mul_left p (ih fun t ht => ?_)
    obtain ⟨n, k, hk⟩ := hdvd t ht
    refine ⟨n, k, mul_left_cancel₀ hp'.ne_zero ?_⟩
    linear_combination hk

lemma ufd_principal_of_locally_principal {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (J : Ideal R)
    (hJ : ∀ P : Ideal R, P.IsPrime → ∃ s ∉ P, ∃ g : Localization.Away s,
      g ≠ 0 ∧ Ideal.map (algebraMap R (Localization.Away s)) J = Ideal.span {g}) :
    ∃ f : R, f ≠ 0 ∧ J = Ideal.span {f} := by
  classical
  let _ : NormalizationMonoid R :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  let _ : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  let good (s : R) : Prop :=
    ∃ a ∈ J, a ≠ 0 ∧ ∀ x ∈ J, ∃ n : ℕ, a ∣ s ^ n * x
  have hgood_prime : ∀ P : Ideal R, P.IsPrime → ∃ s ∉ P, good s := by
    intro P hP
    obtain ⟨s, hsP, g, hg0, hspan⟩ := hJ P hP
    have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    have hsub : Submonoid.powers s ≤ nonZeroDivisors R :=
      Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0)
    have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
      IsLocalization.injective _ hsub
    obtain ⟨⟨a₀, sk⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) g
    rcases sk with ⟨_, k, rfl⟩
    have ha₀_mem : algebraMap R (Localization.Away s) a₀ ∈
        Ideal.map (algebraMap R (Localization.Away s)) J := by
      have : algebraMap R (Localization.Away s) a₀ =
          algebraMap R (Localization.Away s) (s ^ k) *
            IsLocalization.mk' (Localization.Away s) a₀ (⟨s ^ k, k, rfl⟩ : Submonoid.powers s) :=
        ((IsLocalization.mul_mk'_eq_mk'_of_mul (S := Localization.Away s) _ _ _).trans
          (IsLocalization.mk'_mul_cancel_left (S := Localization.Away s) a₀
            (⟨s ^ k, k, rfl⟩ : Submonoid.powers s))).symm
      rw [this, hspan]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    obtain ⟨⟨⟨a, haJ⟩, sm⟩, ha_eq⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) (Localization.Away s)).mp ha₀_mem
    rcases sm with ⟨_, m, rfl⟩
    have ha_eq' : s ^ m * a₀ = a := hinj (by simpa [map_mul, map_pow, mul_comm] using ha_eq)
    have ha0 : a ≠ 0 := by
      intro h; apply hg0
      have : a₀ = 0 := (mul_eq_zero.mp (ha_eq'.trans h)).resolve_left (pow_ne_zero m hs0)
      simp [this]
    refine ⟨s, hsP, a, haJ, ha0, fun x hxJ => ?_⟩
    have hx_mem : algebraMap R (Localization.Away s) x ∈
        Ideal.span {IsLocalization.mk' (Localization.Away s) a₀
          (⟨s ^ k, k, rfl⟩ : Submonoid.powers s)} := by
      rw [← hspan]; exact Ideal.mem_map_of_mem _ hxJ
    rw [Ideal.mem_span_singleton] at hx_mem
    rcases hx_mem with ⟨q, hq⟩
    obtain ⟨⟨b, sl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) q
    rcases sl with ⟨_, l, rfl⟩
    have hq' : algebraMap R (Localization.Away s) (s ^ (k + l) * x) =
        algebraMap R (Localization.Away s) (a₀ * b) := by
      have hu1 : IsLocalization.mk' (Localization.Away s) a₀
            (⟨s ^ k, k, rfl⟩ : Submonoid.powers s) *
          IsLocalization.mk' (Localization.Away s) b (⟨s ^ l, l, rfl⟩ : Submonoid.powers s) =
          IsLocalization.mk' (Localization.Away s) (a₀ * b)
            (⟨s ^ (k + l), k + l, rfl⟩ : Submonoid.powers s) := by
        rw [← IsLocalization.mk'_mul]; congr 1; ext; simp [pow_add]
      rw [hu1] at hq
      have hq2 := (IsLocalization.eq_mk'_iff_mul_eq).mp hq
      simpa [map_mul, mul_comm] using hq2
    exact ⟨m + (k + l), b, by
      have := hinj hq'
      calc s ^ (m + (k + l)) * x = s ^ m * (s ^ (k + l) * x) := by rw [pow_add, mul_assoc]
        _ = s ^ m * (a₀ * b) := by rw [this]
        _ = (s ^ m * a₀) * b := by ring
        _ = a * b := by rw [ha_eq']⟩
  have hspan_top : Ideal.span {s : R | good s} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨s, hsM, hgs⟩ := hgood_prime M hM.isPrime
    exact hsM (hle (Ideal.subset_span hgs))
  rw [Ideal.span_eq_top_iff_finite] at hspan_top
  obtain ⟨F, hFsub, hFtop⟩ := hspan_top
  have hFne : F.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hFtop
  choose a haJ ha0 hadvd using fun s : F => hFsub s.2
  let f : R := Finset.gcd F.attach (fun t : F => a t)
  have hf_dvd_a : ∀ t : F, f ∣ a t := fun t => Finset.gcd_dvd (Finset.mem_attach F t)
  obtain ⟨s₀, hs₀⟩ := hFne
  have hf0 : f ≠ 0 := fun h => ha0 ⟨s₀, hs₀⟩ (zero_dvd_iff.mp (h ▸ hf_dvd_a ⟨s₀, hs₀⟩))
  have hFtop' : Ideal.span ((fun t : F => (t : R)) '' (F.attach : Set F)) = ⊤ := by
    have himg : (fun t : F => (t : R)) '' (F.attach : Set F) = (F : Set R) := by
      ext x; exact ⟨fun ⟨t, _, hx⟩ => hx ▸ t.2, fun hx => ⟨⟨x, hx⟩, Finset.mem_attach F _, rfl⟩⟩
    rw [himg]; exact hFtop
  have hle : J ≤ Ideal.span {f} := fun x hx =>
    Ideal.mem_span_singleton.mpr <| ufd_dvd_of_dvd_pow_mul F.attach (fun t : F => (t : R))
      hFtop' fun t _ => by
        obtain ⟨n, hn⟩ := hadvd t x hx
        exact ⟨n, (hf_dvd_a t).trans hn⟩
  have hfJ : f ∈ J := by
    have hpow_mem : ∀ t : F, ∃ m : ℕ, (t : R) ^ m * f ∈ J := by
      intro t
      obtain ⟨qt, hqt⟩ := hf_dvd_a t
      have hqt_pow : ∀ q : R, q ≠ 0 → (∀ p : R, Irreducible p → p ∣ q → p ∣ (t : R)) →
          ∃ m : ℕ, q ∣ (t : R) ^ m := by
        intro q
        induction q using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => intro h0; exact absurd rfl h0
        | h₂ u hu => intro _ _; exact ⟨0, hu.dvd⟩
        | h₃ g p hg0 hp ih =>
          intro _ h
          obtain ⟨m, hm⟩ := ih hg0 fun r hr hrg => h r hr (dvd_mul_of_dvd_right hrg p)
          exact ⟨m + 1, by
            rw [pow_succ']
            exact mul_dvd_mul (h p hp.irreducible (dvd_mul_right p g)) hm⟩
      have hqt0 : qt ≠ 0 := fun h0 => ha0 t (by simp [hqt, h0])
      obtain ⟨m, hm⟩ := hqt_pow qt hqt0 fun p hp hpq => by
        have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
        by_contra hnpt
        have hall : ∀ u : F, f * p ∣ a u := by
          intro u
          obtain ⟨qu, hqu⟩ := hf_dvd_a u
          obtain ⟨n, hn⟩ := hadvd t (a u) (haJ u)
          rw [hqt, hqu] at hn
          rcases hn with ⟨c, hc⟩
          have hqtu : qt ∣ (t : R) ^ n * qu :=
            ⟨c, mul_left_cancel₀ hf0 (by linear_combination hc)⟩
          have hpqu : p ∣ qu :=
            (hp'.dvd_mul.mp (hpq.trans hqtu)).resolve_left (mt hp'.dvd_of_dvd_pow hnpt)
          rw [hqu]; exact mul_dvd_mul_left f hpqu
        have hfp : f * p ∣ f := Finset.dvd_gcd fun u _ => hall u
        rcases hfp with ⟨c, hc⟩
        exact hp'.not_isUnit (isUnit_iff_exists_inv.mpr
          ⟨c, mul_left_cancel₀ hf0 (by linear_combination hc.symm)⟩)
      refine ⟨m, ?_⟩
      rcases hm with ⟨c, hc⟩
      have : (t : R) ^ m * f = c * a t := by rw [hc, hqt]; ring
      rw [this]; exact J.mul_mem_left c (haJ t)
    choose m hm using hpow_mem
    have hrad : (1 : R) ∈ (Ideal.span ((fun t : F => (t : R) ^ m t) '' Set.univ)).radical := by
      have hsub : (fun t : F => (t : R)) '' (F.attach : Set F) ⊆
          (Ideal.span ((fun t : F => (t : R) ^ m t) '' Set.univ)).radical := by
        rintro _ ⟨t, -, rfl⟩
        exact ⟨m t, Ideal.subset_span ⟨t, trivial, rfl⟩⟩
      have htop : (⊤ : Ideal R) ≤ _ := hFtop' ▸ Ideal.span_le.mpr hsub
      exact htop trivial
    rcases hrad with ⟨_, h1⟩
    rw [one_pow] at h1
    let colonJ : Ideal R :=
      { carrier := {r : R | r * f ∈ J}
        add_mem' := fun {r₁ r₂} h₁ h₂ => by
          change (r₁ + r₂) * f ∈ J; rw [add_mul]; exact J.add_mem h₁ h₂
        zero_mem' := by change (0 : R) * f ∈ J; rw [zero_mul]; exact J.zero_mem
        smul_mem' := fun c {r} hr => by
          change (c * r) * f ∈ J; rw [mul_assoc]; exact J.mul_mem_left c hr }
    have hsubJ : Ideal.span ((fun t : F => (t : R) ^ m t) '' Set.univ) ≤ colonJ :=
      Ideal.span_le.mpr (by rintro _ ⟨t, -, rfl⟩; exact hm t)
    have h1f : (1 : R) * f ∈ J := hsubJ h1
    simpa using h1f
  exact ⟨f, hf0, le_antisymm hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfJ))⟩

/-! #### Monomial ray valuations and cone subalgebras -/

def coneSubalg (S : Finset (Fin 8)) : Subalgebra ℂ RT where
  carrier := {f | ∀ u ∈ f.coeff.support, u ∈ coneMon S}
  mul_mem' {a b} ha hb u hu := by
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a b hu)
    exact (coneMon S).add_mem (ha x hx) (hb y hy)
  one_mem' u hu := by
    have : u = 0 := Finset.mem_singleton.mp
      (Finsupp.support_single_subset (a := (0 : Z3)) (b := (1 : ℂ)) hu)
    subst this; exact (coneMon S).zero_mem
  add_mem' {a b} ha hb u hu := by
    rcases Finset.mem_union.mp (Finsupp.support_add (g₁ := a.coeff) (g₂ := b.coeff) hu) with h | h
    · exact ha u h
    · exact hb u h
  zero_mem' u hu := by simp at hu
  algebraMap_mem' c u hu := by
    have : u = 0 := Finset.mem_singleton.mp
      (Finsupp.support_single_subset (a := (0 : Z3)) (b := c) hu)
    subst this; exact (coneMon S).zero_mem

lemma coneSubalg_anti {S T : Finset (Fin 8)} (h : S ⊆ T) : coneSubalg T ≤ coneSubalg S :=
  fun _ hf u hu => coneMon_anti h (hf u hu)

lemma single_mem_coneSubalg {S : Finset (Fin 8)} {u : Z3} (hu : u ∈ coneMon S) (c : ℂ) :
    AddMonoidAlgebra.single u c ∈ coneSubalg S := fun v hv => by
  have : v = u := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  exact this ▸ hu

lemma mon_mem_coneSubalg {S : Finset (Fin 8)} {u : Z3} (hu : u ∈ coneMon S) :
    mon u ∈ coneSubalg S :=
  single_mem_coneSubalg hu 1

def lexLt (u v : Z3) : Prop :=
  u 0 < v 0 ∨ (u 0 = v 0 ∧ (u 1 < v 1 ∨ (u 1 = v 1 ∧ u 2 < v 2)))

lemma exists_lex_min {A : Finset Z3} (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ u ∈ A, u ≠ m → lexLt m u := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | insert a B haB ih =>
    rcases B.eq_empty_or_nonempty with rfl | hB
    · exact ⟨a, Finset.mem_singleton_self a, fun u hu hne =>
        absurd (Finset.mem_singleton.mp hu) hne⟩
    · obtain ⟨m, hm, hmin⟩ := ih hB
      have htri : lexLt a m ∨ a = m ∨ lexLt m a := by
        by_cases h0 : a 0 = m 0
        · by_cases h1 : a 1 = m 1
          · by_cases h2 : a 2 = m 2
            · exact Or.inr (Or.inl (z3_ext h0 h1 h2))
            · simp only [lexLt]; omega
          · simp only [lexLt]; omega
        · simp only [lexLt]; omega
      rcases htri with ham | rfl | hma
      · refine ⟨a, Finset.mem_insert_self a B, fun u hu hne => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huB
        · exact absurd rfl hne
        · by_cases hum : u = m
          · exact hum ▸ ham
          · have hmu := hmin u huB hum
            simp only [lexLt] at ham hmu ⊢; omega
      · exact absurd hm haB
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu hne => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huB
        · exact hma
        · exact hmin u huB hne

lemma mul_apply_unique_min {a b : RT} {u₀ v₀ : Z3}
    (hu₀ : u₀ ∈ a.coeff.support) (hv₀ : v₀ ∈ b.coeff.support)
    (huniq : ∀ u ∈ a.coeff.support, ∀ v ∈ b.coeff.support, u + v = u₀ + v₀ → u = u₀ ∧ v = v₀) :
    u₀ + v₀ ∈ (a * b).coeff.support := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single u₀]
  · rw [Finset.sum_eq_single v₀]
    · simp only [if_true]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hu₀) (Finsupp.mem_support_iff.mp hv₀)
    · intro v hv hne
      split_ifs with h
      · exact absurd (huniq u₀ hu₀ v hv h).2 hne
      · rfl
    · intro h; exact absurd hv₀ h
  · intro u hu hne
    refine Finset.sum_eq_zero fun v hv => ?_
    split_ifs with h
    · exact absurd (huniq u hu v hv h).1 hne
    · rfl
  · intro h; exact absurd hu₀ h

noncomputable def ordRay (r : Fin 8) (f : RT) (hf : f ≠ 0) : ℤ :=
  (f.coeff.support.image (fun u => dotZ u (ray r))).min'
    ((Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.coeff_injective h)).image _)

lemma ordRay_le (r : Fin 8) {f : RT} (hf : f ≠ 0) {u : Z3} (hu : u ∈ f.coeff.support) :
    ordRay r f hf ≤ dotZ u (ray r) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)

lemma le_ordRay_iff (r : Fin 8) {f : RT} (hf : f ≠ 0) (k : ℤ) :
    k ≤ ordRay r f hf ↔ ∀ u ∈ f.coeff.support, k ≤ dotZ u (ray r) := by
  simp [ordRay]

lemma exists_ordRay_eq (r : Fin 8) {f : RT} (hf : f ≠ 0) :
    ∃ u ∈ f.coeff.support, dotZ u (ray r) = ordRay r f hf := by
  have hmem := Finset.min'_mem (f.coeff.support.image (fun u => dotZ u (ray r)))
    ((Finsupp.support_nonempty_iff.mpr fun h => hf (AddMonoidAlgebra.coeff_injective h)).image _)
  exact Finset.mem_image.mp hmem

lemma ordRay_mul (r : Fin 8) {a b : RT} (ha : a ≠ 0) (hb : b ≠ 0) :
    ordRay r (a * b) (mul_ne_zero ha hb) = ordRay r a ha + ordRay r b hb := by
  apply le_antisymm
  · obtain ⟨ua, hua_s, hua_eq⟩ := exists_ordRay_eq r ha
    obtain ⟨ub, hub_s, hub_eq⟩ := exists_ordRay_eq r hb
    let Aa := a.coeff.support.filter fun u => dotZ u (ray r) = ordRay r a ha
    let Ab := b.coeff.support.filter fun u => dotZ u (ray r) = ordRay r b hb
    obtain ⟨ma, hma, hma_min⟩ := exists_lex_min (A := Aa)
      ⟨ua, Finset.mem_filter.mpr ⟨hua_s, hua_eq⟩⟩
    obtain ⟨mb, hmb, hmb_min⟩ := exists_lex_min (A := Ab)
      ⟨ub, Finset.mem_filter.mpr ⟨hub_s, hub_eq⟩⟩
    have hma' := Finset.mem_filter.mp hma
    have hmb' := Finset.mem_filter.mp hmb
    have hsupp : ma + mb ∈ (a * b).coeff.support :=
      mul_apply_unique_min hma'.1 hmb'.1 fun u hu v hv huv => by
        have h1 := ordRay_le r ha hu
        have h2 := ordRay_le r hb hv
        have hsum : dotZ u (ray r) + dotZ v (ray r) = ordRay r a ha + ordRay r b hb := by
          rw [← dotZ_add_left, huv, dotZ_add_left, hma'.2, hmb'.2]
        have huA : u ∈ Aa := Finset.mem_filter.mpr ⟨hu, by linarith⟩
        have hvA : v ∈ Ab := Finset.mem_filter.mpr ⟨hv, by linarith⟩
        by_contra hnot
        by_cases hum : u = ma
        · have hvm : v ≠ mb := fun h => hnot ⟨hum, h⟩
          have : v = mb := by rw [hum] at huv; exact add_left_cancel huv
          exact hvm this
        · have hl1 := hma_min u huA hum
          by_cases hvm : v = mb
          · exact hum (by rw [hvm] at huv; exact add_right_cancel huv)
          · have hl2 := hmb_min v hvA hvm
            have h0 := congr_fun huv 0; have h1' := congr_fun huv 1; have h2' := congr_fun huv 2
            simp only [Pi.add_apply, lexLt] at h0 h1' h2' hl1 hl2
            omega
    calc ordRay r (a * b) (mul_ne_zero ha hb)
        ≤ dotZ (ma + mb) (ray r) := ordRay_le r _ hsupp
      _ = ordRay r a ha + ordRay r b hb := by rw [dotZ_add_left, hma'.2, hmb'.2]
  · rw [le_ordRay_iff]
    intro w hw
    obtain ⟨u, hu, v, hv, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a b hw)
    rw [dotZ_add_left]
    exact add_le_add (ordRay_le r ha hu) (ordRay_le r hb hv)

lemma ordRay_pow (r : Fin 8) {a : RT} (ha : a ≠ 0) (n : ℕ) :
    ordRay r (a ^ n) (pow_ne_zero n ha) = (n : ℤ) * ordRay r a ha := by
  induction n with
  | zero =>
    apply le_antisymm
    · have h0 : (0 : Z3) ∈ (1 : RT).coeff.support := by
        change (0 : Z3) ∈ (AddMonoidAlgebra.single 0 (1 : ℂ)).coeff.support; simp
      simpa [dotZ_zero_left] using ordRay_le r one_ne_zero h0
    · rw [le_ordRay_iff]; intro u hu
      have : u = 0 := Finset.mem_singleton.mp (AddMonoidAlgebra.support_coeff_one_subset hu)
      simp [this, dotZ_zero_left]
  | succ n ih =>
    simp only [pow_succ, ordRay_mul r (pow_ne_zero n ha) ha, ih, Nat.cast_add, Nat.cast_one]
    ring

lemma ordRay_mon_mul (r : Fin 8) (m : Z3) {f : RT} (hf : f ≠ 0) :
    ordRay r (mon m * f) (mul_ne_zero (mon_ne_zero m) hf) =
      dotZ m (ray r) + ordRay r f hf := by
  rw [ordRay_mul r (mon_ne_zero m) hf]
  congr 1
  apply le_antisymm
  · have hm : m ∈ (mon m).coeff.support := by simp [mon, AddMonoidAlgebra.coeff_single]
    exact ordRay_le r (mon_ne_zero m) hm
  · rw [le_ordRay_iff]; intro u hu
    have : u = m := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [this]

lemma mem_coneSubalg_iff_ordRay {S : Finset (Fin 8)} {f : RT} (hf : f ≠ 0) :
    f ∈ coneSubalg S ↔ ∀ r ∈ S, 0 ≤ ordRay r f hf := by
  constructor
  · intro h r hr; rw [le_ordRay_iff]; exact fun u hu => h u hu r hr
  · intro h u hu r hr; exact (h r hr).trans (ordRay_le r hf hu)

lemma ordRay_eq_zero_of_zero_mem {S : Finset (Fin 8)} {f : RT}
    (hfS : f ∈ coneSubalg S) (h0 : (0 : Z3) ∈ f.coeff.support) {r : Fin 8} (hr : r ∈ S) :
    ordRay r f (fun h => by simp [h] at h0) = 0 :=
  le_antisymm
    (by simpa [dotZ_zero_left] using ordRay_le r (fun h => by simp [h] at h0) h0)
    ((mem_coneSubalg_iff_ordRay (fun h => by simp [h] at h0)).mp hfS r hr)

lemma ordRay_finset_sum_ge (r : Fin 8) {ι : Type*} (A : Finset ι) (g : ι → RT) (k : ℤ)
    (hg : ∀ j ∈ A, ∀ h : g j ≠ 0, k ≤ ordRay r (g j) h)
    (hsum : A.sum g ≠ 0) : k ≤ ordRay r (A.sum g) hsum := by
  rw [le_ordRay_iff]
  intro u hu
  have hcsum : (A.sum g).coeff = A.sum (fun j => (g j).coeff) :=
    map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := Z3)) g A
  rw [hcsum] at hu
  obtain ⟨j, hj, huj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  have hgj : g j ≠ 0 := fun h => by simp [h] at huj
  exact (hg j hj hgj).trans (ordRay_le r hgj huj)

lemma coneSubalg_integrallyClosed_in_RT (S : Finset (Fin 8)) {f : RT}
    (hf : IsIntegral (coneSubalg S) f) : f ∈ coneSubalg S := by
  by_cases hf0 : f = 0
  · exact hf0 ▸ (coneSubalg S).zero_mem
  rw [mem_coneSubalg_iff_ordRay hf0]
  intro r hr
  by_contra hneg
  push Not at hneg
  rcases hf with ⟨P, hPmon, hPeval⟩
  let n := P.natDegree
  have hsum_eq : f ^ n = -(Finset.range n).sum (fun j => (P.coeff j : RT) * f ^ j) := by
    have h1 : Polynomial.eval₂ (algebraMap (coneSubalg S) RT) f P =
        (Finset.range (n + 1)).sum (fun j => (P.coeff j : RT) * f ^ j) :=
      Polynomial.eval₂_eq_sum_range' (algebraMap (coneSubalg S) RT) (Nat.lt_succ_self n) f
    rw [hPeval, Finset.sum_range_succ, show P.coeff n = 1 from hPmon.coeff_natDegree] at h1
    change 0 = (Finset.range n).sum (fun j => (P.coeff j : RT) * f ^ j) + 1 * f ^ n at h1
    rw [one_mul, add_comm] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have hfn : f ^ n ≠ 0 := pow_ne_zero n hf0
  have hlt : ordRay r (f ^ n) hfn < ordRay r (f ^ n) hfn := by
    have hge : (n : ℤ) * ordRay r f hf0 + 1 ≤
        ordRay r ((Finset.range n).sum (fun j => (P.coeff j : RT) * f ^ j))
          (fun h => hfn (by simp [hsum_eq, h])) := by
      refine ordRay_finset_sum_ge r (Finset.range n) (fun j => (P.coeff j : RT) * f ^ j)
        ((n : ℤ) * ordRay r f hf0 + 1) (fun j hj hgj => ?_)
        (fun h => hfn (by simp [hsum_eq, h]))
      have hcj : (P.coeff j : RT) ≠ 0 := left_ne_zero_of_mul hgj
      rw [ordRay_mul r hcj (pow_ne_zero j hf0), ordRay_pow r hf0 j]
      have hc0 : 0 ≤ ordRay r (P.coeff j : RT) hcj :=
        (mem_coneSubalg_iff_ordRay hcj).mp (P.coeff j).2 r hr
      have hjn : (j : ℤ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
      nlinarith
    have hneg_ord : ordRay r (f ^ n) hfn =
        ordRay r ((Finset.range n).sum (fun j => (P.coeff j : RT) * f ^ j))
          (fun h => hfn (by simp [hsum_eq, h])) := by
      have hsup : (f ^ n).coeff.support =
          ((Finset.range n).sum (fun j => (P.coeff j : RT) * f ^ j)).coeff.support := by
        rw [hsum_eq]; exact Finsupp.support_neg _
      simp only [ordRay, hsup]
    have hpow_ord := ordRay_pow r hf0 n
    linarith
  exact lt_irrefl _ hlt

/-! #### Convexity factorization in `coneSubalg (coneRays i)` -/

lemma exists_dot_min {A : Finset Z3} (hA : A.Nonempty) (w : Z3) :
    ∃ m ∈ A, ∀ u ∈ A, dotZ m w ≤ dotZ u w := by
  have himg := Finset.min'_mem (A.image (fun u => dotZ u w)) (hA.image _)
  obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp himg
  exact ⟨m, hm, fun u hu => hmeq ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)⟩

lemma factor_of_mul_cone (i : Fin 6) {a b : RT}
    (hab : a * b ∈ coneSubalg (coneRays i)) (h0 : (0 : Z3) ∈ (a * b).coeff.support) :
    ∃ m : Z3, mon (-m) * a ∈ coneSubalg (coneRays i) ∧ (0 : Z3) ∈ (mon (-m) * a).coeff.support ∧
      mon m * b ∈ coneSubalg (coneRays i) ∧ (0 : Z3) ∈ (mon m * b).coeff.support := by
  obtain ⟨m, hma, y₀, hmb, hmy⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset a b h0)
  have hy₀ : y₀ = -m := eq_neg_of_add_eq_zero_right hmy
  subst hy₀
  have h0a : (0 : Z3) ∈ (mon (-m) * a).coeff.support := by
    rw [mem_support_mon_mul]; simpa using hma
  have h0b : (0 : Z3) ∈ (mon m * b).coeff.support := by
    rw [mem_support_mon_mul]; simpa using hmb
  let D : Finset Z3 :=
    (a.coeff.support ×ˢ a.coeff.support).image (fun p => p.1 - p.2) ∪
    (b.coeff.support ×ˢ b.coeff.support).image (fun p => p.1 - p.2)
  obtain ⟨v₀, hv₀_nn, hv₀_zero, hv₀_gen⟩ := exists_generic_interior i D
  have hpair : ∀ (r : Fin 8), r ∈ coneRays i →
      (∀ u ∈ a.coeff.support, 0 ≤ dotZ (u - m) (ray r)) ∧
      (∀ v ∈ b.coeff.support, 0 ≤ dotZ (v + m) (ray r)) := by
    intro r hr
    let N : ℤ := (D.sum (fun d => (dotZ d v₀).natAbs) : ℕ) + 1
    have hN_gt : ∀ d ∈ D, |dotZ d v₀| < N := fun d hd => by
      have h1 : (dotZ d v₀).natAbs ≤ D.sum (fun e => (dotZ e v₀).natAbs) :=
        Finset.single_le_sum (f := fun e => (dotZ e v₀).natAbs) (fun _ _ => Nat.zero_le _) hd
      have h1' : ((dotZ d v₀).natAbs : ℤ) ≤ (D.sum (fun e => (dotZ e v₀).natAbs) : ℕ) :=
        Nat.cast_le.mpr h1
      exact (Int.abs_eq_natAbs (dotZ d v₀)).trans_lt (lt_of_le_of_lt h1' (lt_add_one _))
    have hray : ∀ K : ℕ, (∀ u ∈ a.coeff.support, dotZ m ((N + K) • ray r + v₀) ≤
          dotZ u ((N + K) • ray r + v₀)) ∧
        (∀ v ∈ b.coeff.support, dotZ (-m) ((N + K) • ray r + v₀) ≤
          dotZ v ((N + K) • ray r + v₀)) := by
      intro K
      let w : Z3 := (N + K) • ray r + v₀
      have hNK : N ≤ N + (K : ℤ) := by omega
      have hgen_w : ∀ d ∈ D, d ≠ 0 → dotZ d w ≠ 0 := by
        intro d hd hne hw0
        simp only [w, dotZ_add_right, dotZ_zsmul_right] at hw0
        by_cases hdr : dotZ d (ray r) = 0
        · rw [hdr, mul_zero, zero_add] at hw0
          exact hv₀_gen d hd hne hw0
        · have h1 : 1 ≤ |dotZ d (ray r)| := Int.one_le_abs hdr
          have hNKpos : (0 : ℤ) ≤ N + (K : ℤ) := by
            linarith [Nat.cast_nonneg (α := ℤ) K,
              Nat.cast_nonneg (α := ℤ) (D.sum fun e => (dotZ e v₀).natAbs)]
          have h2 : N ≤ |(N + (K : ℤ)) * dotZ d (ray r)| := by
            rw [abs_mul, abs_of_nonneg hNKpos]
            linarith [mul_le_mul_of_nonneg_left h1 hNKpos]
          have h3 : (N + (K : ℤ)) * dotZ d (ray r) = -dotZ d v₀ := by linarith
          rw [h3, abs_neg] at h2
          linarith [hN_gt d hd]
      have hinjA : ∀ u₁ ∈ a.coeff.support, ∀ u₂ ∈ a.coeff.support,
          dotZ u₁ w = dotZ u₂ w → u₁ = u₂ := by
        intro u₁ h1 u₂ h2 heq
        by_contra hne
        have hd : u₁ - u₂ ∈ D := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩)
        exact hgen_w _ hd (sub_ne_zero.mpr hne) (by rw [dotZ_sub_left, heq, sub_self])
      have hinjB : ∀ u₁ ∈ b.coeff.support, ∀ u₂ ∈ b.coeff.support,
          dotZ u₁ w = dotZ u₂ w → u₁ = u₂ := by
        intro u₁ h1 u₂ h2 heq
        by_contra hne
        have hd : u₁ - u₂ ∈ D := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩)
        exact hgen_w _ hd (sub_ne_zero.mpr hne) (by rw [dotZ_sub_left, heq, sub_self])
      obtain ⟨ma, hma_s, hma_le⟩ := exists_dot_min ⟨m, hma⟩ w
      obtain ⟨mb, hmb_s, hmb_le⟩ := exists_dot_min ⟨-m, hmb⟩ w
      have hsupp : ma + mb ∈ (a * b).coeff.support :=
        mul_apply_unique_min hma_s hmb_s fun u hu v hv huv => by
          have h1 := hma_le u hu; have h2 := hmb_le v hv
          have hsum : dotZ u w + dotZ v w = dotZ ma w + dotZ mb w := by
            rw [← dotZ_add_left, huv, dotZ_add_left]
          exact ⟨hinjA u hu ma hma_s (by linarith), hinjB v hv mb hmb_s (by linarith)⟩
      have hM : ma + mb ∈ coneMon (coneRays i) := hab _ hsupp
      have hnn : 0 ≤ dotZ (ma + mb) w := by
        simp only [w, dotZ_add_right, dotZ_zsmul_right]
        exact add_nonneg (mul_nonneg (by omega) (hM r hr)) (hv₀_nn _ hM)
      have hle1 := hma_le m hma
      have hle2 := hmb_le (-m) hmb
      have hsum0 : dotZ m w + dotZ (-m) w = 0 := by rw [dotZ_neg_left, add_neg_cancel]
      rw [dotZ_add_left] at hnn
      have heqA : ma = m := hinjA ma hma_s m hma (by linarith)
      have heqB : mb = -m := hinjB mb hmb_s (-m) hmb (by linarith)
      exact ⟨heqA ▸ hma_le, heqB ▸ hmb_le⟩
    constructor
    · intro u hu
      by_contra hneg
      have hle := (hray ((dotZ (u - m) v₀).natAbs + 1)).1 u hu
      have hdiff : 0 ≤ (N + ((dotZ (u - m) v₀).natAbs + 1 : ℕ)) * dotZ (u - m) (ray r) +
          dotZ (u - m) v₀ := by
        have : dotZ (u - m) ((N + ((dotZ (u - m) v₀).natAbs + 1 : ℕ)) • ray r + v₀) =
            (N + ((dotZ (u - m) v₀).natAbs + 1 : ℕ)) * dotZ (u - m) (ray r) +
              dotZ (u - m) v₀ := by
          rw [dotZ_add_right, dotZ_zsmul_right]
        rw [← this, dotZ_sub_left]; linarith
      let K0 : ℕ := (dotZ (u - m) v₀).natAbs + 1
      have hK0 : dotZ (u - m) v₀ < (K0 : ℤ) := by
        have h1 : dotZ (u - m) v₀ ≤ |dotZ (u - m) v₀| := le_abs_self _
        rw [Int.abs_eq_natAbs] at h1
        have h2 : (K0 : ℤ) = ((dotZ (u - m) v₀).natAbs : ℤ) + 1 := Nat.cast_succ _
        linarith
      have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℤ) (D.sum fun d => (dotZ d v₀).natAbs)]
      have hdr : dotZ (u - m) (ray r) ≤ -1 := by omega
      have hKnn : (0 : ℤ) ≤ N + (K0 : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) K0]
      have hmul : (N + (K0 : ℤ)) * dotZ (u - m) (ray r) ≤ (N + (K0 : ℤ)) * (-1) :=
        mul_le_mul_of_nonneg_left hdr hKnn
      change 0 ≤ (N + (K0 : ℤ)) * dotZ (u - m) (ray r) + dotZ (u - m) v₀ at hdiff
      linarith
    · intro v hv
      by_contra hneg
      have hle := (hray ((dotZ (v + m) v₀).natAbs + 1)).2 v hv
      have hdiff : 0 ≤ (N + ((dotZ (v + m) v₀).natAbs + 1 : ℕ)) * dotZ (v + m) (ray r) +
          dotZ (v + m) v₀ := by
        have hvm : v + m = v - (-m) := (sub_neg_eq_add v m).symm
        have he := dotZ_sub_left v (-m) ((N + ((dotZ (v + m) v₀).natAbs + 1 : ℕ)) • ray r + v₀)
        rw [← hvm, dotZ_add_right, dotZ_zsmul_right] at he
        linarith
      let K0 : ℕ := (dotZ (v + m) v₀).natAbs + 1
      have hK0 : dotZ (v + m) v₀ < (K0 : ℤ) := by
        have h1 : dotZ (v + m) v₀ ≤ |dotZ (v + m) v₀| := le_abs_self _
        rw [Int.abs_eq_natAbs] at h1
        have h2 : (K0 : ℤ) = ((dotZ (v + m) v₀).natAbs : ℤ) + 1 := Nat.cast_succ _
        linarith
      have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℤ) (D.sum fun d => (dotZ d v₀).natAbs)]
      have hdr : dotZ (v + m) (ray r) ≤ -1 := by omega
      have hKnn : (0 : ℤ) ≤ N + (K0 : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) K0]
      have hmul : (N + (K0 : ℤ)) * dotZ (v + m) (ray r) ≤ (N + (K0 : ℤ)) * (-1) :=
        mul_le_mul_of_nonneg_left hdr hKnn
      change 0 ≤ (N + (K0 : ℤ)) * dotZ (v + m) (ray r) + dotZ (v + m) v₀ at hdiff
      linarith
  refine ⟨m, ?_, h0a, ?_, h0b⟩
  · intro u hu r hr
    rw [mem_support_mon_mul, sub_neg_eq_add] at hu
    have := (hpair r hr).1 (u + m) hu
    simpa using this
  · intro v hv r hr
    rw [mem_support_mon_mul] at hv
    have := (hpair r hr).2 (v - m) hv
    simpa using this

lemma mem_cone_of_mul (i : Fin 6) {g b : RT}
    (hgb : g * b ∈ coneSubalg (coneRays i)) (hb : b ∈ coneSubalg (coneRays i))
    (h0b : (0 : Z3) ∈ b.coeff.support) : g ∈ coneSubalg (coneRays i) := by
  by_cases hg0 : g = 0
  · exact hg0 ▸ (coneSubalg (coneRays i)).zero_mem
  have hb0 : b ≠ 0 := fun h => by simp [h] at h0b
  rw [mem_coneSubalg_iff_ordRay hg0]
  intro r hr
  have h1 := (mem_coneSubalg_iff_ordRay (mul_ne_zero hg0 hb0)).mp hgb r hr
  rw [ordRay_mul r hg0 hb0, ordRay_eq_zero_of_zero_mem hb h0b hr, add_zero] at h1
  exact h1

lemma coneSubalg_finiteType (i : Fin 6) : Algebra.FiniteType ℂ (coneSubalg (coneRays i)) := by
  obtain ⟨G, hGfin, hGcl⟩ := coneMon_fg i
  let S : Set (coneSubalg (coneRays i)) :=
    (fun u : G => (⟨mon u.1, mon_mem_coneSubalg (hGcl ▸ AddSubmonoid.subset_closure u.2)⟩ :
      coneSubalg (coneRays i))) '' Set.univ
  have hSfin : S.Finite := by
    have : Finite G := hGfin.to_subtype
    exact Set.toFinite S
  refine ⟨⟨hSfin.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  rintro ⟨f, hf⟩ -
  have hmon : ∀ (u : Z3) (hu : u ∈ coneMon (coneRays i)),
      (⟨mon u, mon_mem_coneSubalg hu⟩ : coneSubalg (coneRays i)) ∈ Algebra.adjoin ℂ S := by
    intro u hu
    rw [← hGcl] at hu
    refine AddSubmonoid.closure_induction
      (motive := fun v hv => (⟨mon v, mon_mem_coneSubalg (hGcl ▸ hv)⟩ :
        coneSubalg (coneRays i)) ∈ Algebra.adjoin ℂ S)
      (fun v hv => Algebra.subset_adjoin ⟨⟨v, hv⟩, trivial, rfl⟩)
      (by
        have : (⟨mon 0, mon_mem_coneSubalg (coneMon (coneRays i)).zero_mem⟩ :
            coneSubalg (coneRays i)) = 1 := rfl
        rw [this]; exact (Algebra.adjoin ℂ S).one_mem)
      (fun v w hv hw ihv ihw => by
        have : (⟨mon (v + w), mon_mem_coneSubalg
            ((coneMon (coneRays i)).add_mem (hGcl ▸ hv) (hGcl ▸ hw))⟩ :
            coneSubalg (coneRays i)) =
          ⟨mon v, mon_mem_coneSubalg (hGcl ▸ hv)⟩ *
            ⟨mon w, mon_mem_coneSubalg (hGcl ▸ hw)⟩ := by
          apply Subtype.ext; exact mon_add v w
        rw [this]; exact (Algebra.adjoin ℂ S).mul_mem ihv ihw) hu
  have hsum' : (⟨f, hf⟩ : coneSubalg (coneRays i)) =
      f.coeff.support.attach.sum (fun u => f.coeff u.1 •
        (⟨mon u.1, mon_mem_coneSubalg (hf u.1 u.2)⟩ : coneSubalg (coneRays i))) := by
    apply Subtype.ext
    change f = ((f.coeff.support.attach.sum fun u => f.coeff u.1 •
      (⟨mon u.1, mon_mem_coneSubalg (hf u.1 u.2)⟩ : coneSubalg (coneRays i))) :
        coneSubalg (coneRays i)).1
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [SetLike.val_smul]
    rw [Finset.sum_attach f.coeff.support (fun u => f.coeff u • mon u)]
    apply AddMonoidAlgebra.coeff_injective
    have hcs : (f.coeff.support.sum (fun u => f.coeff u • mon u)).coeff =
        f.coeff.support.sum (fun u => (f.coeff u • mon u).coeff) :=
      map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := Z3)) _ _
    rw [hcs]
    conv_lhs => rw [← Finsupp.sum_single f.coeff]
    refine Finset.sum_congr rfl fun u _ => by simp [mon]
  rw [hsum']
  exact Subalgebra.sum_mem _ fun u _ => Subalgebra.smul_mem _ (hmon u.1 (hf u.1 u.2)) _

/-! #### Augmentation at torus-fixed points and the pinched ring `A0` -/

noncomputable def aug (i : Fin 6) : coneSubalg (coneRays i) →+* ℂ where
  toFun f := f.1.coeff 0
  map_one' := by change (AddMonoidAlgebra.single (0 : Z3) (1 : ℂ)).coeff 0 = 1; simp
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    change (a.1 * b.1).coeff 0 = a.1.coeff 0 * b.1.coeff 0
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    by_cases ha0 : (0 : Z3) ∈ a.1.coeff.support
    · rw [Finset.sum_eq_single 0]
      · by_cases hb0 : (0 : Z3) ∈ b.1.coeff.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro v _ hne; split_ifs with h
            · exact absurd (by simpa using h) hne
            · rfl
          · intro h; exact absurd hb0 h
        · rw [Finsupp.notMem_support_iff.mp hb0, mul_zero]
          refine Finset.sum_eq_zero fun v hv => ?_
          split_ifs with h
          · exact absurd ((by simpa using h : v = 0) ▸ hv) hb0
          · rfl
      · intro u hu hne
        refine Finset.sum_eq_zero fun v hv => ?_
        split_ifs with h
        · have hv' : v = -u := eq_neg_of_add_eq_zero_right h
          exact absurd (coneMon_eq_zero i (a.2 u hu) (hv' ▸ b.2 v hv)) hne
        · rfl
      · intro h; exact absurd ha0 h
    · rw [Finsupp.notMem_support_iff.mp ha0, zero_mul]
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      by_cases h : u + v = 0
      · have hv' : v = -u := eq_neg_of_add_eq_zero_right h
        exact absurd ((coneMon_eq_zero i (a.2 u hu) (hv' ▸ b.2 v hv)) ▸ hu) ha0
      · exact if_neg h

noncomputable def gElt (i : Fin 6) : RT := mon (wVec i) - 1

lemma gElt_mem (i : Fin 6) : gElt i ∈ coneSubalg (coneRays i) :=
  Subalgebra.sub_mem _ (mon_mem_coneSubalg (wVec_mem i)) (Subalgebra.one_mem _)

lemma aug_gElt (i : Fin 6) : aug i ⟨gElt i, gElt_mem i⟩ = -1 := by
  have hsub : (gElt i).coeff 0 = (mon (wVec i)).coeff 0 - (1 : RT).coeff 0 := rfl
  change (gElt i).coeff 0 = -1
  rw [hsub]
  have hne : wVec i ≠ 0 := fun h => wVec_ne_zero i h
  have h1 : (mon (wVec i)).coeff 0 = 0 := by
    simp [mon, AddMonoidAlgebra.coeff_single, hne]
  have h2 : (1 : RT).coeff 0 = 1 := by
    change (AddMonoidAlgebra.single (0 : Z3) (1 : ℂ)).coeff 0 = 1; simp
  rw [h1, h2]; ring

lemma gElt_ne_zero (i : Fin 6) : gElt i ≠ 0 := by
  intro h
  have : aug i ⟨gElt i, gElt_mem i⟩ = 0 := by
    have : (⟨gElt i, gElt_mem i⟩ : coneSubalg (coneRays i)) = 0 := Subtype.ext h
    simp [this]
  rw [aug_gElt] at this
  norm_num at this

noncomputable def ev : RT →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun _ => (1 : ℂ), map_one' := rfl, map_mul' := fun _ _ => (one_mul 1).symm }
    (fun _ _ => mul_comm _ _)

lemma ev_single (u : Z3) (c : ℂ) : ev (AddMonoidAlgebra.single u c) = c :=
  (AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _).trans (mul_one c)

lemma ev_mon (u : Z3) : ev (mon u) = 1 := ev_single u 1

lemma ev_algebraMap (c : ℂ) : ev (algebraMap ℂ RT c) = c := ev_single 0 c

lemma ev_gElt (i : Fin 6) : ev (gElt i) = 0 := by
  simp [gElt, map_sub, ev_mon]

noncomputable def der (d : Fin 3) : RT →ₗ[ℂ] ℂ where
  toFun f := f.coeff.sum fun u c => (u d : ℂ) * c
  map_add' a b := Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)
  map_smul' r a := by
    change (r • a.coeff).sum (fun u c => (u d : ℂ) * c) =
      r * a.coeff.sum (fun u c => (u d : ℂ) * c)
    rw [Finsupp.sum_smul_index' (g := a.coeff) (b := r) (fun _ => mul_zero _)]
    simp only [Finsupp.sum, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun _ _ => by ring

lemma der_single (d : Fin 3) (u : Z3) (c : ℂ) :
    der d (AddMonoidAlgebra.single u c) = (u d : ℂ) * c := by
  change (Finsupp.single u c).sum (fun v e => (v d : ℂ) * e) = (u d : ℂ) * c
  exact Finsupp.sum_single_index (mul_zero _)

lemma der_mon (d : Fin 3) (u : Z3) : der d (mon u) = (u d : ℂ) := by
  simp [mon, der_single]

lemma der_one (d : Fin 3) : der d 1 = 0 := by
  change der d (AddMonoidAlgebra.single 0 1) = 0
  simp [der_single]

lemma der_algebraMap (d : Fin 3) (c : ℂ) : der d (algebraMap ℂ RT c) = 0 := by
  change der d (AddMonoidAlgebra.single 0 c) = 0
  simp [der_single]

lemma der_mul (d : Fin 3) (a b : RT) :
    der d (a * b) = der d a * ev b + ev a * der d b := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]; ring
  | single u c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]; ring
    | single v e =>
      simp only [AddMonoidAlgebra.single_mul_single, der_single, ev_single, Pi.add_apply,
        Int.cast_add]
      ring

noncomputable def A0 : Subalgebra ℂ RT where
  carrier := {f | ∀ d : Fin 3, der d f = 0}
  mul_mem' {a b} ha hb d := by rw [der_mul, ha d, hb d]; ring
  one_mem' d := der_one d
  add_mem' {a b} ha hb d := by rw [map_add, ha d, hb d, add_zero]
  zero_mem' d := map_zero _
  algebraMap_mem' c d := der_algebraMap d c

lemma mul_mem_A0_of_ev_zero {a b : RT} (ha : ev a = 0) (hb : ev b = 0) : a * b ∈ A0 :=
  fun d => by rw [der_mul, ha, hb]; ring

lemma conductor_mem_A0 {g : RT} (hg : ev g = 0) (q : RT) : g ^ 2 * q ∈ A0 := by
  intro d
  have hg2 : g ^ 2 ∈ A0 := by rw [sq]; exact mul_mem_A0_of_ev_zero hg hg
  rw [der_mul, hg2 d, map_pow, hg]; ring

lemma isIntegral_A0_RT : Algebra.IsIntegral A0 RT := by
  constructor
  intro q
  let c : ℂ := ev q
  have hsq : (q - algebraMap ℂ RT c) ^ 2 ∈ A0 := by
    rw [sq]
    have h0 : ev (q - algebraMap ℂ RT c) = 0 := by rw [map_sub, ev_algebraMap]; exact sub_self c
    exact mul_mem_A0_of_ev_zero h0 h0
  let c0 : A0 := algebraMap ℂ A0 c
  let s0 : A0 := ⟨(q - algebraMap ℂ RT c) ^ 2, hsq⟩
  let P : Polynomial A0 :=
    (Polynomial.X - Polynomial.C c0) * (Polynomial.X - Polynomial.C c0) - Polynomial.C s0
  have hPmon : P.Monic := by
    have h1 : (Polynomial.X - Polynomial.C c0).Monic := Polynomial.monic_X_sub_C c0
    have h2 : ((Polynomial.X - Polynomial.C c0) * (Polynomial.X - Polynomial.C c0)).Monic :=
      h1.mul h1
    refine h2.sub_of_left ?_
    rw [Polynomial.degree_eq_natDegree h2.ne_zero, h1.natDegree_mul h1,
      Polynomial.natDegree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by omega : 0 < 1 + 1))
  refine ⟨P, hPmon, ?_⟩
  simp only [P, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  exact sub_eq_zero.mpr (sq (q - algebraMap ℂ RT c)).symm

lemma adjoin_subtype_A0 {S : Set RT} (hS : ∀ s ∈ S, s ∈ A0) {z : RT}
    (hz : z ∈ Algebra.adjoin ℂ S) (hz0 : z ∈ A0) :
    (⟨z, hz0⟩ : A0) ∈ Algebra.adjoin ℂ ((fun s : S => (⟨s.1, hS s.1 s.2⟩ : A0)) '' Set.univ) := by
  have hle : Algebra.adjoin ℂ S ≤
      (Algebra.adjoin ℂ ((fun s : S => (⟨s.1, hS s.1 s.2⟩ : A0)) '' Set.univ)).map A0.val :=
    Algebra.adjoin_le fun x hx =>
      ⟨⟨x, hS x hx⟩, Algebra.subset_adjoin ⟨⟨x, hx⟩, trivial, rfl⟩, rfl⟩
  obtain ⟨y, hy, hyz⟩ := hle hz
  exact (Subtype.ext hyz : y = ⟨z, hz0⟩) ▸ hy

lemma finiteType_A0 : Algebra.FiniteType ℂ A0 := by
  let t : Fin 3 → RT := fun c => mon (Pi.single c 1) - 1
  let u : Fin 3 → RT := fun c => mon (-Pi.single c 1) - 1
  have ht_ev : ∀ c, ev (t c) = 0 := fun c => by simp [t, ev_mon]
  have hu_ev : ∀ c, ev (u c) = 0 := fun c => by simp [u, ev_mon]
  have ht_der : ∀ d c : Fin 3, der d (t c) = if c = d then 1 else 0 := fun d c => by
    simp only [t, map_sub, der_mon, der_one, sub_zero, Pi.single_apply]
    by_cases h : c = d
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hu_der : ∀ d c : Fin 3, der d (u c) = if c = d then -1 else 0 := fun d c => by
    simp only [u, map_sub, der_mon, der_one, sub_zero, Pi.neg_apply, Pi.single_apply]
    by_cases h : c = d
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  let G : Finset RT := (Finset.univ.image t) ∪ (Finset.univ.image u)
  have hG_ev : ∀ x ∈ G, ev x = 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_image.mp h with ⟨c, -, rfl⟩; exact ht_ev c
    · rcases Finset.mem_image.mp h with ⟨c, -, rfl⟩; exact hu_ev c
  let S2 : Set RT := (fun p : G × G => p.1.1 * p.2.1) '' Set.univ
  let S3 : Set RT := (fun p : G × G × G => p.1.1 * p.2.1.1 * p.2.2.1) '' Set.univ
  let S1 : Set RT := (fun c : Fin 3 => t c + u c) '' Set.univ
  let S : Set RT := S2 ∪ S3 ∪ S1
  have hSfin : S.Finite := ((Set.toFinite S2).union (Set.toFinite S3)).union (Set.toFinite S1)
  have hS2_in : ∀ {x y : RT}, x ∈ G → y ∈ G → x * y ∈ S := fun {x y} hx hy =>
    Or.inl (Or.inl ⟨(⟨x, hx⟩, ⟨y, hy⟩), trivial, rfl⟩)
  have hS3_in : ∀ {x y z : RT}, x ∈ G → y ∈ G → z ∈ G → x * y * z ∈ S :=
    fun {x y z} hx hy hz => Or.inl (Or.inr ⟨(⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩), trivial, rfl⟩)
  have hS1_in : ∀ c : Fin 3, t c + u c ∈ S := fun c => Or.inr ⟨c, trivial, rfl⟩
  have hS_ev : ∀ s ∈ S, ev s = 0 := by
    rintro s ((⟨⟨x, y⟩, -, rfl⟩ | ⟨⟨x, y, z⟩, -, rfl⟩) | ⟨c, -, rfl⟩)
    · simp [hG_ev x.1 x.2]
    · simp [hG_ev z.1 z.2]
    · simp [ht_ev c, hu_ev c]
  have hS_A0 : ∀ s ∈ S, s ∈ A0 := by
    rintro s ((⟨⟨x, y⟩, -, rfl⟩ | ⟨⟨x, y, z⟩, -, rfl⟩) | ⟨c, -, rfl⟩)
    · exact mul_mem_A0_of_ev_zero (hG_ev x.1 x.2) (hG_ev y.1 y.2)
    · exact mul_mem_A0_of_ev_zero (by simp [hG_ev x.1 x.2]) (hG_ev z.1 z.2)
    · intro d; rw [map_add, ht_der, hu_der]; split_ifs <;> ring
  have _ : Finite S := hSfin.to_subtype
  let S0set : Set A0 := (fun s : S => (⟨s.1, hS_A0 s.1 s.2⟩ : A0)) '' Set.univ
  have hS0fin : S0set.Finite := Set.toFinite S0set
  have hS0_mem : ∀ (s : RT) (hs : s ∈ S) (hs0 : s ∈ A0), (⟨s, hs0⟩ : A0) ∈ S0set :=
    fun s hs _ => ⟨⟨s, hs⟩, trivial, rfl⟩
  refine ⟨⟨hS0fin.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  let A' : Subalgebra ℂ RT := Algebra.adjoin ℂ S
  have hA'_le : A' ≤ A0 := Algebra.adjoin_le hS_A0
  have hS_mul : ∀ s ∈ S, ∀ x ∈ G, s * x ∈ A' := by
    rintro s ((⟨⟨y, z⟩, -, rfl⟩ | ⟨⟨y, z, w⟩, -, rfl⟩) | ⟨c, -, rfl⟩) x hx
    · exact Algebra.subset_adjoin (hS3_in y.2 z.2 hx)
    · rw [mul_assoc]
      exact A'.mul_mem (Algebra.subset_adjoin (hS2_in y.2 z.2))
        (Algebra.subset_adjoin (hS2_in w.2 hx))
    · have htc : t c ∈ G := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      have huc : u c ∈ G := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      rw [add_mul]
      exact A'.add_mem (Algebra.subset_adjoin (hS2_in htc hx))
        (Algebra.subset_adjoin (hS2_in huc hx))
  have hA'_ideal : ∀ a ∈ A', ∀ x ∈ G, (a - algebraMap ℂ RT (ev a)) * x ∈ A' := by
    intro a ha
    refine Algebra.adjoin_induction
      (fun s hs x hx => by rw [hS_ev s hs, map_zero, sub_zero]; exact hS_mul s hs x hx)
      (fun c _ _ => by rw [ev_algebraMap, sub_self, zero_mul]; exact A'.zero_mem)
      (fun a b _ _ iha ihb x hx => by
        have : (a + b - algebraMap ℂ RT (ev (a + b))) * x =
            (a - algebraMap ℂ RT (ev a)) * x + (b - algebraMap ℂ RT (ev b)) * x := by
          simp only [map_add]; ring
        rw [this]; exact A'.add_mem (iha x hx) (ihb x hx))
      (fun a b _ _ iha ihb x hx => by
        have : (a * b - algebraMap ℂ RT (ev (a * b))) * x =
            (a - algebraMap ℂ RT (ev a)) * ((b - algebraMap ℂ RT (ev b)) * x) +
            algebraMap ℂ RT (ev b) * ((a - algebraMap ℂ RT (ev a)) * x) +
            algebraMap ℂ RT (ev a) * ((b - algebraMap ℂ RT (ev b)) * x) := by
          simp only [map_mul]; ring
        rw [this]
        have hbx := ihb x hx
        have hbx0 : ev ((b - algebraMap ℂ RT (ev b)) * x) = 0 := by simp [hG_ev x hx]
        have habx : (a - algebraMap ℂ RT (ev a)) * ((b - algebraMap ℂ RT (ev b)) * x) ∈ A' := by
          have h1 : a - algebraMap ℂ RT (ev a) ∈ A' := A'.sub_mem ‹a ∈ A'› (A'.algebraMap_mem _)
          exact A'.mul_mem h1 hbx
        exact A'.add_mem (A'.add_mem habx (A'.mul_mem (A'.algebraMap_mem _) (iha x hx)))
          (A'.mul_mem (A'.algebraMap_mem _) hbx)) ha
  let P (f : RT) : Prop := ∃ a ∈ A', ∃ l : Fin 3 → ℂ,
    f = a + Finset.univ.sum (fun c : Fin 3 => l c • t c)
  have hP_add : ∀ {f₁ f₂}, P f₁ → P f₂ → P (f₁ + f₂) := by
    rintro _ _ ⟨a₁, ha₁, l₁, rfl⟩ ⟨a₂, ha₂, l₂, rfl⟩
    refine ⟨a₁ + a₂, A'.add_mem ha₁ ha₂, l₁ + l₂, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  have hP_smul : ∀ (r : ℂ) {f}, P f → P (r • f) := by
    rintro r _ ⟨a, ha, l, rfl⟩
    refine ⟨r • a, A'.smul_mem ha r, r • l, ?_⟩
    simp only [smul_add, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
  have hP_mul_G : ∀ {f}, P f → ∀ x ∈ G, P (f * x) := by
    rintro _ ⟨a, ha, l, rfl⟩ x hx
    have htx : ∀ c : Fin 3, t c * x ∈ A' := fun c => by
      have htc : t c ∈ G := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
      exact Algebra.subset_adjoin (hS2_in htc hx)
    have ha_part : a * x = (a - algebraMap ℂ RT (ev a)) * x + ev a • x := by
      rw [Algebra.algebraMap_eq_smul_one]; simp [sub_mul]
    have hsum_part : (Finset.univ.sum fun c : Fin 3 => l c • t c) * x ∈ A' := by
      rw [Finset.sum_mul]
      exact A'.sum_mem fun c _ => by rw [smul_mul_assoc]; exact A'.smul_mem (htx c) (l c)
    have hxP : P x := by
      rcases Finset.mem_union.mp hx with hxt | hxu
      · rcases Finset.mem_image.mp hxt with ⟨c₀, -, rfl⟩
        refine ⟨0, A'.zero_mem, fun c => if c = c₀ then 1 else 0, ?_⟩
        simp
      · rcases Finset.mem_image.mp hxu with ⟨c₀, -, rfl⟩
        have htu : t c₀ + u c₀ ∈ A' := Algebra.subset_adjoin (hS1_in c₀)
        refine ⟨t c₀ + u c₀, htu, fun c => if c = c₀ then -1 else 0, ?_⟩
        simp
    rw [add_mul, ha_part]
    exact hP_add (hP_add ⟨_, hA'_ideal a ha x hx, 0, by simp⟩ (hP_smul (ev a) hxP))
      ⟨_, hsum_part, 0, by simp⟩
  have hP_one : P 1 := ⟨1, A'.one_mem, 0, by simp⟩
  have hP_mon : ∀ v : Z3, P (mon v) := by
    have hstep : ∀ {f}, P f → ∀ (c : Fin 3) (n : ℤ), P (f * mon (n • Pi.single c 1)) := by
      intro f hf c n
      induction n with
      | zero => simpa [mon_zero] using hf
      | succ k ih =>
        have heq : f * mon (((k : ℤ) + 1) • Pi.single c 1) =
            (f * mon ((k : ℤ) • Pi.single c 1)) * t c +
            f * mon ((k : ℤ) • Pi.single c 1) := by
          have : mon (((k : ℤ) + 1) • Pi.single c 1) =
              mon ((k : ℤ) • Pi.single c 1) * (t c + 1) := by
            simp only [t, sub_add_cancel, ← mon_add, add_zsmul, one_zsmul]
          rw [this]; ring
        rw [heq]
        exact hP_add (hP_mul_G ih (t c) (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ c)))) ih
      | pred k ih =>
        have heq : f * mon ((-(k : ℤ) - 1) • Pi.single c 1) =
            (f * mon ((-(k : ℤ)) • Pi.single c 1)) * u c +
            f * mon ((-(k : ℤ)) • Pi.single c 1) := by
          have : mon ((-(k : ℤ) - 1) • Pi.single c 1) =
              mon ((-(k : ℤ)) • Pi.single c 1) * (u c + 1) := by
            rw [show u c + 1 = mon (-Pi.single c 1) from sub_add_cancel _ _, ← mon_add,
              sub_eq_add_neg, add_zsmul, neg_one_zsmul]
          rw [this]; ring
        rw [heq]
        exact hP_add (hP_mul_G ih (u c) (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ c)))) ih
    intro v
    have hv : mon v = 1 * mon (v 0 • Pi.single 0 1) * mon (v 1 • Pi.single 1 1) *
        mon (v 2 • Pi.single 2 1) := by
      simp only [one_mul, ← mon_add]
      congr 1; apply z3_ext <;> simp
    rw [hv]
    exact hstep (hstep (hstep hP_one 0 (v 0)) 1 (v 1)) 2 (v 2)
  have hP_all : ∀ f : RT, P f := fun f => by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, A'.zero_mem, 0, by simp⟩
    | add f₁ f₂ ih₁ ih₂ => exact hP_add ih₁ ih₂
    | single v c =>
      have : AddMonoidAlgebra.single v c = c • mon v := by simp [mon]
      rw [this]; exact hP_smul c (hP_mon v)
  rintro ⟨f, hf⟩ -
  obtain ⟨a, ha, l, hfl⟩ := hP_all f
  have hl : ∀ d : Fin 3, l d = 0 := fun d => by
    have hd : der d f = 0 := hf d
    rw [hfl, map_add, hA'_le ha d, zero_add, map_sum] at hd
    have hsum : (Finset.univ.sum fun c : Fin 3 => der d (l c • t c)) = l d := by
      rw [Finset.sum_eq_single d]
      · rw [map_smul, ht_der, if_pos rfl, smul_eq_mul, mul_one]
      · intro c _ hne; rw [map_smul, ht_der, if_neg hne, smul_zero]
      · intro h; exact absurd (Finset.mem_univ d) h
    exact hsum.symm.trans hd
  have hfa : f = a := by
    rw [hfl, Finset.sum_eq_zero fun c _ => by rw [hl c, zero_smul], add_zero]
  exact adjoin_subtype_A0 hS_A0 (hfa ▸ ha) hf

/-! ### Section 3: Subalgebras of `K = FractionRing RT` and the 7-chart data -/

noncomputable abbrev K : Type := FractionRing RT

noncomputable def toK : RT →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ RT K

lemma toK_inj : Function.Injective toK := IsFractionRing.injective RT K

lemma toK_ne_zero {f : RT} (hf : f ≠ 0) : toK f ≠ 0 := fun h =>
  hf (toK_inj (h.trans toK.map_zero.symm))

noncomputable def subalgAway (S : Subalgebra ℂ K) (s : K) (hs : s ∈ S) : Subalgebra ℂ K where
  carrier := {x : K | ∃ n : ℕ, s ^ n * x ∈ S}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : s ^ (m + n) * (a * b) = (s ^ m * a) * (s ^ n * b) := by rw [pow_add]; ring
    rw [this]; exact S.mul_mem hm hn
  one_mem' := ⟨0, by simp [S.one_mem]⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    have : s ^ (m + n) * (a + b) = s ^ n * (s ^ m * a) + s ^ m * (s ^ n * b) := by
      rw [pow_add]; ring
    rw [this]
    exact S.add_mem (S.mul_mem (S.pow_mem hs n) hm) (S.mul_mem (S.pow_mem hs m) hn)
  zero_mem' := ⟨0, by simp [S.zero_mem]⟩
  algebraMap_mem' c := ⟨0, by simp [S.algebraMap_mem c]⟩

lemma le_subalgAway (S : Subalgebra ℂ K) {s : K} (hs : s ∈ S) : S ≤ subalgAway S s hs :=
  fun _ hx => ⟨0, by simpa using hx⟩

lemma inv_mem_subalgAway (S : Subalgebra ℂ K) {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) :
    s⁻¹ ∈ subalgAway S s hs :=
  ⟨1, by simp [mul_inv_cancel₀ hs0, S.one_mem]⟩

lemma subalgAway_le {S T : Subalgebra ℂ K} {s : K} {hs : s ∈ S} (hs0 : s ≠ 0)
    (hST : S ≤ T) (hinv : s⁻¹ ∈ T) : subalgAway S s hs ≤ T :=
  fun x ⟨n, hn⟩ => by
    have hx : x = (s⁻¹) ^ n * (s ^ n * x) := by
      rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hs0)]
    rw [hx]; exact T.mul_mem (T.pow_mem hinv n) (hST hn)

lemma subalgAway_le_iff {S T : Subalgebra ℂ K} {s : K} {hs : s ∈ S} (hs0 : s ≠ 0) :
    subalgAway S s hs ≤ T ↔ S ≤ T ∧ s⁻¹ ∈ T := by
  refine ⟨fun h => ⟨(le_subalgAway S hs).trans h, h (inv_mem_subalgAway S hs hs0)⟩, ?_⟩
  rintro ⟨hST, hinv⟩ x ⟨n, hn⟩
  have hx : x = (s⁻¹) ^ n * (s ^ n * x) := by
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hs0)]
  rw [hx]; exact T.mul_mem (T.pow_mem hinv n) (hST hn)

lemma subalgAway_one (S : Subalgebra ℂ K) : subalgAway S 1 S.one_mem = S :=
  le_antisymm (fun _ ⟨_, hn⟩ => by simpa using hn) (le_subalgAway S S.one_mem)

lemma subalgAway_mul (S : Subalgebra ℂ K) {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    subalgAway S (a * b) (S.mul_mem ha hb) =
      subalgAway (subalgAway S a ha) b (le_subalgAway S ha hb) := by
  apply le_antisymm
  · rw [subalgAway_le_iff (mul_ne_zero ha0 hb0)]
    refine ⟨(le_subalgAway S ha).trans (le_subalgAway _ _), ?_⟩
    rw [mul_inv]
    exact Subalgebra.mul_mem _
      (le_subalgAway _ _ (inv_mem_subalgAway S ha ha0))
      (inv_mem_subalgAway _ (le_subalgAway S ha hb) hb0)
  · rw [subalgAway_le_iff hb0, subalgAway_le_iff ha0]
    refine ⟨⟨le_subalgAway _ _, ?_⟩, ?_⟩
    · exact ⟨1, by have : (a * b) ^ 1 * a⁻¹ = b := by field_simp
                   rw [this]; exact hb⟩
    · exact ⟨1, by have : (a * b) ^ 1 * b⁻¹ = a := by field_simp
                   rw [this]; exact ha⟩

lemma isLocalization_subalgAway (S : Subalgebra ℂ K) {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) :
    letI : Algebra S (subalgAway S s hs) :=
      (Subalgebra.inclusion (le_subalgAway S hs)).toRingHom.toAlgebra
    IsLocalization.Away (⟨s, hs⟩ : S) (subalgAway S s hs) := by
  let _ : Algebra S (subalgAway S s hs) :=
    (Subalgebra.inclusion (le_subalgAway S hs)).toRingHom.toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, k, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨(s⁻¹) ^ k, Subalgebra.pow_mem _
      (inv_mem_subalgAway S hs hs0) k⟩, Subtype.ext ?_⟩
    change s ^ k * (s⁻¹) ^ k = 1
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero k hs0)]
  · rintro ⟨x, n, hn⟩
    refine ⟨(⟨s ^ n * x, hn⟩, ⟨⟨s, hs⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    change x * s ^ n = s ^ n * x
    exact mul_comm x (s ^ n)
  · intro x y hxy
    have hxy' : (x : K) = (y : K) := by
      change (⟨(x : K), le_subalgAway S hs x.2⟩ : subalgAway S s hs) =
        ⟨(y : K), le_subalgAway S hs y.2⟩ at hxy
      exact congr_arg (Subtype.val : subalgAway S s hs → K) hxy
    exact ⟨1, by simp [Subtype.ext hxy']⟩

lemma finiteType_subalgAway {S : Subalgebra ℂ K} (hS : Algebra.FiniteType ℂ S)
    {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) :
    Algebra.FiniteType ℂ (subalgAway S s hs) := by
  rcases hS with ⟨⟨G, hG⟩⟩
  let G' : Finset (subalgAway S s hs) :=
    insert ⟨s⁻¹, inv_mem_subalgAway S hs hs0⟩
      (G.image (Subalgebra.inclusion (le_subalgAway S hs)))
  refine ⟨⟨G', eq_top_iff.mpr ?_⟩⟩
  rintro ⟨x, n, hn⟩ -
  have hS_in : ∀ y : S, Subalgebra.inclusion (le_subalgAway S hs) y ∈
      Algebra.adjoin ℂ (G' : Set (subalgAway S s hs)) := fun y => by
    have hy : y ∈ Algebra.adjoin ℂ (G : Set S) := hG ▸ Algebra.mem_top
    refine Algebra.adjoin_induction
      (fun g hg => Algebra.subset_adjoin (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg))))
      (fun c => Subalgebra.algebraMap_mem _ c)
      (fun _ _ _ _ h1 h2 => Subalgebra.add_mem _ h1 h2)
      (fun _ _ _ _ h1 h2 => Subalgebra.mul_mem _ h1 h2) hy
  have hinv_in : (⟨s⁻¹, inv_mem_subalgAway S hs hs0⟩ : subalgAway S s hs) ∈
      Algebra.adjoin ℂ (G' : Set (subalgAway S s hs)) :=
    Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have heq : (⟨x, n, hn⟩ : subalgAway S s hs) =
      ⟨s⁻¹, inv_mem_subalgAway S hs hs0⟩ ^ n *
        Subalgebra.inclusion (le_subalgAway S hs) ⟨s ^ n * x, hn⟩ := by
    ext; change x = (s⁻¹) ^ n * (s ^ n * x)
    rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hs0)]
  rw [heq]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hinv_in n) (hS_in _)

lemma isFractionRing_of_subalgebra {S : Subalgebra ℂ K}
    (hsurj : ∀ z : K, ∃ a b : S, b ≠ 0 ∧ z * (b : K) = (a : K)) :
    IsFractionRing S K := by
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨b, hb⟩
    have hb0 : (b : K) ≠ 0 := fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp hb (Subtype.ext h)
    exact IsUnit.mk0 (b : K) hb0
  · intro z
    obtain ⟨a, b, hb0, hzb⟩ := hsurj z
    exact ⟨(a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb0⟩), hzb⟩
  · intro x y hxy
    exact ⟨1, by simp [Subtype.ext hxy]⟩

lemma isFractionRing_mono {S T : Subalgebra ℂ K} (hS : IsFractionRing S K) (hST : S ≤ T) :
    IsFractionRing T K :=
  isFractionRing_of_subalgebra fun z => by
    obtain ⟨⟨a, b, hb⟩, hzb⟩ := @IsLocalization.surj _ _ (nonZeroDivisors S) K _ _ hS z
    have hb0 : (b : K) ≠ 0 := fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp hb (Subtype.ext h)
    exact ⟨⟨a.1, hST a.2⟩, ⟨b.1, hST b.2⟩, fun h => hb0 (congr_arg Subtype.val h), hzb⟩

lemma isIntegrallyClosed_of_in_K {S : Subalgebra ℂ K} (hF : IsFractionRing S K)
    (hic : ∀ x : K, IsIntegral S x → x ∈ S) : IsIntegrallyClosed S := by
  rw [isIntegrallyClosed_iff K]
  exact fun {x} hx => ⟨⟨x, hic x hx⟩, rfl⟩

lemma isIntegrallyClosed_subalgAway {S : Subalgebra ℂ K}
    (hic : ∀ x : K, IsIntegral S x → x ∈ S) {s : K} (hs : s ∈ S)
    (x : K) (hx : IsIntegral (subalgAway S s hs) x) : x ∈ subalgAway S s hs := by
  rcases hx with ⟨P, hPmon, hPeval⟩
  let d := P.natDegree
  have hpow : ∀ j : Fin d, ∃ m : ℕ, s ^ m * (P.coeff j.1 : K) ∈ S := fun j => (P.coeff j.1).2
  choose m hm using hpow
  let M : ℕ := (Finset.univ : Finset (Fin d)).sum m
  have hM : ∀ j < d, s ^ M * (P.coeff j : K) ∈ S := fun j hj => by
    have hle : m ⟨j, hj⟩ ≤ M :=
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j, hj⟩ : Fin d))
    have : s ^ M * (P.coeff j : K) = s ^ (M - m ⟨j, hj⟩) * (s ^ m ⟨j, hj⟩ * (P.coeff j : K)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [this]; exact S.mul_mem (S.pow_mem hs _) (hm ⟨j, hj⟩)
  have hInt : IsIntegral S (s ^ M * x) := by
    let coeffS (j : ℕ) : S :=
      if hj : j < d then
        ⟨s ^ (M * (d - 1 - j)) * (s ^ M * (P.coeff j : K)),
          S.mul_mem (S.pow_mem hs _) (hM j hj)⟩
      else 0
    let Q : Polynomial S :=
      Polynomial.X ^ d + (Finset.range d).sum fun j => Polynomial.C (coeffS j) * Polynomial.X ^ j
    refine ⟨Q, Polynomial.monic_X_pow_add ?_, ?_⟩
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j hj => ?_)
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j (coeffS j))
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
    · simp only [Q, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have h0 : Polynomial.eval₂ (algebraMap (subalgAway S s hs) K) x P =
          (Finset.range (d + 1)).sum (fun j => (P.coeff j : K) * x ^ j) :=
        Polynomial.eval₂_eq_sum_range' (algebraMap (subalgAway S s hs) K) (Nat.lt_succ_self d) x
      rw [hPeval, Finset.sum_range_succ, show P.coeff d = 1 from hPmon.coeff_natDegree] at h0
      change 0 = (Finset.range d).sum (fun j => (P.coeff j : K) * x ^ j) + 1 * x ^ d at h0
      rw [one_mul] at h0
      have hmul : s ^ (M * d) * (x ^ d + (Finset.range d).sum
          (fun j => (P.coeff j : K) * x ^ j)) = 0 := by
        rw [add_comm, ← h0, mul_zero]
      convert hmul using 1
      rw [mul_add, mul_pow, ← pow_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      change (coeffS j : K) * (s ^ M * x) ^ j = s ^ (M * d) * ((P.coeff j : K) * x ^ j)
      simp only [coeffS, dif_pos hjd, mul_pow, ← pow_mul]
      have hexp : M * (d - 1 - j) + M + M * j = M * d := by
        have : d - 1 - j + 1 + j = d := by omega
        calc M * (d - 1 - j) + M + M * j = M * (d - 1 - j + 1 + j) := by ring
          _ = M * d := by rw [this]
      calc s ^ (M * (d - 1 - j)) * (s ^ M * (P.coeff j : K)) * (s ^ (M * j) * x ^ j)
          = s ^ (M * (d - 1 - j) + M + M * j) * ((P.coeff j : K) * x ^ j) := by
            simp only [pow_add]; ring
        _ = s ^ (M * d) * ((P.coeff j : K) * x ^ j) := by rw [hexp]
  exact ⟨M, hic _ hInt⟩

/-! #### The 7 chart subalgebras `CX` (pinched) and `CY` (normal Fulton 3-fold) -/

noncomputable def rtK : Subalgebra ℂ K := (⊤ : Subalgebra ℂ RT).map toK
noncomputable def a0K : Subalgebra ℂ K := A0.map toK
noncomputable def coneK (S : Finset (Fin 8)) : Subalgebra ℂ K := (coneSubalg S).map toK
noncomputable def gK (i : Fin 6) : K := toK (gElt i)

lemma gK_ne_zero (i : Fin 6) : gK i ≠ 0 := toK_ne_zero (gElt_ne_zero i)

lemma gK_mem_coneK (i : Fin 6) : gK i ∈ coneK (coneRays i) :=
  ⟨gElt i, gElt_mem i, rfl⟩

lemma gK_mem_coneK_of_sub {S : Finset (Fin 8)} {i : Fin 6} (h : S ⊆ coneRays i) :
    gK i ∈ coneK S :=
  ⟨gElt i, coneSubalg_anti h (gElt_mem i), rfl⟩

lemma gK_mem_rtK (i : Fin 6) : gK i ∈ rtK := ⟨gElt i, trivial, rfl⟩

lemma gK_sq_mem_a0K (i : Fin 6) : gK i ^ 2 ∈ a0K :=
  ⟨gElt i ^ 2, by simpa using conductor_mem_A0 (ev_gElt i) 1, map_pow toK _ 2⟩

noncomputable def bK (i : Fin 6) : Subalgebra ℂ K :=
  subalgAway (coneK (coneRays i)) (gK i) (gK_mem_coneK i)

abbrev Idx : Type := Option (Fin 6)

noncomputable def CX : Idx → Subalgebra ℂ K
  | none => a0K
  | some i => bK i

noncomputable def CY : Idx → Subalgebra ℂ K
  | none => rtK
  | some i => bK i

lemma CX_le_CY (α : Idx) : CX α ≤ CY α := by
  cases α with
  | none => rintro _ ⟨f, _, rfl⟩; exact ⟨f, trivial, rfl⟩
  | some i => exact le_rfl

noncomputable def locK : Idx → Idx → K
  | none, none => 1
  | none, some i => gK i ^ 2
  | some i, none => toK (mon (wVec i))
  | some i, some j =>
      if i = j then 1 else toK (mon ((nSep i j + 1) • sep i j) * gElt j)

lemma locK_self (α : Idx) : locK α α = 1 := by
  cases α <;> simp [locK]

lemma locK_ne_zero (α β : Idx) : locK α β ≠ 0 := by
  cases α with
  | none =>
    cases β with
    | none => exact one_ne_zero
    | some i => exact pow_ne_zero 2 (gK_ne_zero i)
  | some i =>
    cases β with
    | none => exact toK_ne_zero (mon_ne_zero _)
    | some j =>
      simp only [locK]
      split_ifs
      · exact one_ne_zero
      · exact toK_ne_zero (mul_ne_zero (mon_ne_zero _) (gElt_ne_zero j))

lemma sep_shift_gElt_mem (i j : Fin 6) :
    mon (nSep i j • sep i j) * gElt j ∈ coneSubalg (coneRays i) := by
  have heq : mon (nSep i j • sep i j) * gElt j =
      mon (wVec j + nSep i j • sep i j) - mon (nSep i j • sep i j) := by
    rw [gElt, mul_sub, mul_one, ← mon_add, add_comm]
  rw [heq]
  exact Subalgebra.sub_mem _ (mon_mem_coneSubalg (wVec_add_nSep_mem i j))
    (mon_mem_coneSubalg ((coneMon (coneRays i)).nsmul_mem (sep_mem i j) _))

lemma locK_some_some_mem_coneK (i j : Fin 6) : locK (some i) (some j) ∈ coneK (coneRays i) := by
  simp only [locK]
  split_ifs
  · exact Subalgebra.one_mem _
  · refine ⟨_, ?_, rfl⟩
    have : mon ((nSep i j + 1) • sep i j) * gElt j =
        mon (sep i j) * (mon (nSep i j • sep i j) * gElt j) := by
      rw [add_nsmul, one_nsmul, mon_add]; ring
    rw [this]
    exact Subalgebra.mul_mem _ (mon_mem_coneSubalg (sep_mem i j)) (sep_shift_gElt_mem i j)

lemma locK_mem_CX (α β : Idx) : locK α β ∈ CX α := by
  cases α with
  | none =>
    cases β with
    | none => exact a0K.one_mem
    | some i => exact gK_sq_mem_a0K i
  | some i =>
    cases β with
    | none =>
      exact le_subalgAway _ (gK_mem_coneK i) ⟨mon (wVec i), mon_mem_coneSubalg (wVec_mem i), rfl⟩
    | some j =>
      exact le_subalgAway _ (gK_mem_coneK i) (locK_some_some_mem_coneK i j)

lemma locK_mem_CY (α β : Idx) : locK α β ∈ CY α :=
  CX_le_CY α (locK_mem_CX α β)

lemma locK_mem_bK (i : Fin 6) (β : Idx) : locK (some i) β ∈ bK i := locK_mem_CX (some i) β

/-! #### Explicit descriptions of pairwise and triple overlap subalgebras -/

lemma away_a0K_gK_sq (i : Fin 6) :
    subalgAway a0K (gK i ^ 2) (gK_sq_mem_a0K i) = subalgAway rtK (gK i) (gK_mem_rtK i) := by
  apply le_antisymm
  · rw [subalgAway_le_iff (pow_ne_zero 2 (gK_ne_zero i))]
    refine ⟨(CX_le_CY none).trans (le_subalgAway _ _), ?_⟩
    rw [← inv_pow]; exact Subalgebra.pow_mem _ (inv_mem_subalgAway _ _ (gK_ne_zero i)) 2
  · rw [subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, -, rfl⟩
      refine ⟨1, gElt i ^ 2 * q, conductor_mem_A0 (ev_gElt i) q, ?_⟩
      simp [gK, map_mul, map_pow]
    · refine ⟨2, gElt i ^ 2 * gElt i, conductor_mem_A0 (ev_gElt i) (gElt i), ?_⟩
      have h0 := gK_ne_zero i
      change toK (gElt i ^ 2 * gElt i) = (gK i ^ 2) ^ 2 * (gK i)⁻¹
      simp only [map_mul, map_pow]; change gK i ^ 2 * gK i = (gK i ^ 2) ^ 2 * (gK i)⁻¹
      field_simp

lemma gK_sq_mem_rtK (i : Fin 6) : gK i ^ 2 ∈ rtK := rtK.pow_mem (gK_mem_rtK i) 2

lemma away_rtK_gK_sq (i : Fin 6) :
    subalgAway rtK (gK i ^ 2) (gK_sq_mem_rtK i) =
      subalgAway rtK (gK i) (gK_mem_rtK i) := by
  apply le_antisymm
  · rw [subalgAway_le_iff (pow_ne_zero 2 (gK_ne_zero i))]
    refine ⟨le_subalgAway _ _, ?_⟩
    rw [← inv_pow]; exact Subalgebra.pow_mem _ (inv_mem_subalgAway _ _ (gK_ne_zero i)) 2
  · rw [subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨le_subalgAway _ _, ⟨1, ?_⟩⟩
    have h0 := gK_ne_zero i
    have : (gK i ^ 2) ^ 1 * (gK i)⁻¹ = gK i := by field_simp
    rw [this]; exact gK_mem_rtK i

lemma away_bK_wVec (i : Fin 6) :
    subalgAway (bK i) (locK (some i) none) (locK_mem_bK i none) =
      subalgAway rtK (gK i) (gK_mem_rtK i) := by
  have hw0 : toK (mon (wVec i)) ≠ 0 := toK_ne_zero (mon_ne_zero _)
  apply le_antisymm
  · refine subalgAway_le hw0 ?_ ?_
    · refine subalgAway_le (gK_ne_zero i) ?_ (inv_mem_subalgAway _ _ (gK_ne_zero i))
      rintro _ ⟨f, -, rfl⟩
      exact le_subalgAway _ _ ⟨f, trivial, rfl⟩
    · refine le_subalgAway _ _ ⟨mon (-wVec i), trivial, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      change toK (mon (-wVec i)) * toK (mon (wVec i)) = 1
      rw [← map_mul, ← mon_add, neg_add_cancel, mon_zero, map_one]
  · rw [subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨?_, le_subalgAway _ _ (inv_mem_subalgAway _ _ (gK_ne_zero i))⟩
    rintro _ ⟨f, -, rfl⟩
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add a b iha ihb => rw [map_add]; exact Subalgebra.add_mem _ iha ihb
    | single u c =>
      obtain ⟨n, hn⟩ := exists_add_nsmul_wVec i u
      refine ⟨n, le_subalgAway _ _ ⟨AddMonoidAlgebra.single (u + n • wVec i) c,
        single_mem_coneSubalg hn c, ?_⟩⟩
      change toK (AddMonoidAlgebra.single (u + n • wVec i) c) =
        toK (mon (wVec i)) ^ n * toK (AddMonoidAlgebra.single u c)
      rw [← map_pow, ← mon_nsmul, ← map_mul]
      congr 1
      simp [mon, AddMonoidAlgebra.single_mul_single, add_comm]

lemma away_bK_self (i : Fin 6) :
    subalgAway (bK i) (locK (some i) (some i)) (locK_mem_bK i (some i)) =
      subalgAway (coneK (coneRays i ∩ coneRays i)) (gK i * gK i)
        (Subalgebra.mul_mem _ (gK_mem_coneK_of_sub Finset.inter_subset_left)
          (gK_mem_coneK_of_sub Finset.inter_subset_right)) := by
  have hloc : locK (some i) (some i) = 1 := by simp [locK]
  apply le_antisymm
  · rw [subalgAway_le_iff (locK_ne_zero _ _), bK, subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨⟨fun _ hx => le_subalgAway _ _ (by simpa using hx), ⟨1, ?_⟩⟩, ?_⟩
    · have := gK_ne_zero i
      have e : (gK i * gK i) ^ 1 * (gK i)⁻¹ = gK i := by field_simp
      rw [e]; simpa using gK_mem_coneK i
    · simp [hloc]
  · rw [subalgAway_le_iff (mul_ne_zero (gK_ne_zero i) (gK_ne_zero i))]
    refine ⟨fun _ hx => le_subalgAway _ _ (le_subalgAway _ _ (by simpa using hx)), ?_⟩
    rw [mul_inv]
    have hi : (gK i)⁻¹ ∈ subalgAway (bK i) (locK (some i) (some i)) (locK_mem_bK i (some i)) :=
      le_subalgAway _ (locK_mem_bK i (some i))
        (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i))
    exact Subalgebra.mul_mem _ hi hi

lemma coneK_sub_iff {S : Finset (Fin 8)} {T : Subalgebra ℂ K} :
    coneK S ≤ T ↔ ∀ u ∈ coneMon S, toK (mon u) ∈ T := by
  refine ⟨fun h u hu => h ⟨mon u, mon_mem_coneSubalg hu, rfl⟩, fun h => ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf_eq : f = f.coeff.support.attach.sum (fun u => f.coeff u.1 • mon u.1) := by
    rw [Finset.sum_attach f.coeff.support (fun u => f.coeff u • mon u)]
    apply AddMonoidAlgebra.coeff_injective
    have hcs : (f.coeff.support.sum (fun u => f.coeff u • mon u)).coeff =
        f.coeff.support.sum (fun u => (f.coeff u • mon u).coeff) :=
      map_sum (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := Z3)) _ _
    rw [hcs]
    conv_lhs => rw [← Finsupp.sum_single f.coeff]
    refine Finset.sum_congr rfl fun u _ => by simp [mon]
  change toK f ∈ T
  rw [hf_eq, map_sum]
  exact T.sum_mem fun u _ => by
    rw [map_smul]; exact T.smul_mem (h u.1 (hf u.1 u.2)) (f.coeff u.1)

lemma away_bK_some' (i j : Fin 6) :
    subalgAway (bK i) (locK (some i) (some j)) (locK_mem_bK i (some j)) =
      subalgAway (coneK (coneRays i ∩ coneRays j)) (gK i * gK j)
        (Subalgebra.mul_mem _ (gK_mem_coneK_of_sub Finset.inter_subset_left)
          (gK_mem_coneK_of_sub Finset.inter_subset_right)) := by
  by_cases hij : i = j
  · subst hij; exact away_bK_self i
  have hloc : locK (some i) (some j) = toK (mon ((nSep i j + 1) • sep i j) * gElt j) := by
    simp [locK, hij]
  apply le_antisymm
  · rw [subalgAway_le_iff (locK_ne_zero _ _), bK, subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨⟨?_,
      ⟨1, by have := gK_ne_zero i
             have e : (gK i * gK j) ^ 1 * (gK i)⁻¹ = gK j := by field_simp
             rw [e]; exact gK_mem_coneK_of_sub Finset.inter_subset_right⟩⟩, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact le_subalgAway _ _ ⟨f, coneSubalg_anti Finset.inter_subset_left hf, rfl⟩
    rw [hloc, map_mul, mul_inv]
    refine Subalgebra.mul_mem _
      (le_subalgAway _ _ ⟨mon ((nSep i j + 1) • sep j i),
        coneSubalg_anti Finset.inter_subset_right
          (mon_mem_coneSubalg ((coneMon (coneRays j)).nsmul_mem (sep_mem j i) _)),
        eq_inv_of_mul_eq_one_left (by
          change toK _ * toK _ = 1
          rw [← map_mul, ← mon_add, sep_symm i j, smul_neg, neg_add_cancel, mon_zero, map_one])⟩)
      ⟨1, by have := gK_ne_zero j
             change (gK i * gK j) ^ 1 * (gK j)⁻¹ ∈ _
             have e : (gK i * gK j) ^ 1 * (gK j)⁻¹ = gK i := by field_simp
             rw [e]; exact gK_mem_coneK_of_sub Finset.inter_subset_left⟩
  · rw [subalgAway_le_iff (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j))]
    refine ⟨coneK_sub_iff.mpr fun u hu => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_add_nsmul_sep i j hu
      refine ⟨m, le_subalgAway _ _ ⟨mon (u + m • sep i j) *
        (mon (nSep i j • sep i j) * gElt j) ^ m,
        Subalgebra.mul_mem _ (mon_mem_coneSubalg hm)
          (Subalgebra.pow_mem _ (sep_shift_gElt_mem i j) m), ?_⟩⟩
      change toK _ = locK (some i) (some j) ^ m * toK (mon u)
      rw [hloc, ← map_pow, ← map_mul]
      congr 1
      have : (mon ((nSep i j + 1) • sep i j) * gElt j) ^ m * mon u =
          (mon (sep i j) ^ m * mon u) * (mon (nSep i j • sep i j) * gElt j) ^ m := by
        have h1 : mon ((nSep i j + 1) • sep i j) =
            mon (sep i j) * mon (nSep i j • sep i j) := by
          rw [add_nsmul, one_nsmul, mon_add, mul_comm]
        rw [h1]; ring
      rw [this, ← mon_nsmul, ← mon_add, add_comm]
    · rw [mul_inv]
      refine Subalgebra.mul_mem _ (le_subalgAway _ _ (inv_mem_subalgAway _ _ (gK_ne_zero i)))
        ⟨1, le_subalgAway _ _ ?_⟩
      rw [hloc, pow_one, map_mul]
      change toK (mon ((nSep i j + 1) • sep i j)) * gK j * (gK j)⁻¹ ∈ _
      rw [mul_inv_cancel_right₀ (gK_ne_zero j)]
      exact ⟨_, mon_mem_coneSubalg ((coneMon (coneRays i)).nsmul_mem (sep_mem i j) _), rfl⟩

lemma CX2_symm (α β : Idx) :
    subalgAway (CX α) (locK α β) (locK_mem_CX α β) =
      subalgAway (CX β) (locK β α) (locK_mem_CX β α) := by
  cases α with
  | none =>
    cases β with
    | none => rfl
    | some i => exact (away_a0K_gK_sq i).trans (away_bK_wVec i).symm
  | some i =>
    cases β with
    | none => exact (away_bK_wVec i).trans (away_a0K_gK_sq i).symm
    | some j =>
      change subalgAway (bK i) _ _ = subalgAway (bK j) _ _
      rw [away_bK_some' i j, away_bK_some' j i]
      ext x
      simp [Finset.inter_comm (coneRays i) (coneRays j), mul_comm (gK i) (gK j)]

lemma CY2_symm (α β : Idx) :
    subalgAway (CY α) (locK α β) (locK_mem_CY α β) =
      subalgAway (CY β) (locK β α) (locK_mem_CY β α) := by
  cases α with
  | none =>
    cases β with
    | none => rfl
    | some i => exact (away_rtK_gK_sq i).trans (away_bK_wVec i).symm
  | some i =>
    cases β with
    | none => exact (away_bK_wVec i).trans (away_rtK_gK_sq i).symm
    | some j => exact CX2_symm (some i) (some j)

lemma locK_some_inv_mem_rt (i j : Fin 6) :
    (locK (some i) (some j))⁻¹ ∈
      subalgAway rtK (gK i * gK j) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := by
  simp only [locK]
  split_ifs
  · rw [inv_one]; exact Subalgebra.one_mem _
  · rw [map_mul, mul_inv]
    refine Subalgebra.mul_mem _
      (le_subalgAway _ _ ⟨mon (-((nSep i j + 1) • sep i j)), trivial,
        eq_inv_of_mul_eq_one_left (by
          change toK _ * toK _ = 1
          rw [← map_mul, ← mon_add, neg_add_cancel, mon_zero, map_one])⟩)
      ⟨1, by change (gK i * gK j) ^ 1 * (gK j)⁻¹ ∈ rtK
             have := gK_ne_zero j
             have e : (gK i * gK j) ^ 1 * (gK j)⁻¹ = gK i := by field_simp
             rw [e]; exact gK_mem_rtK i⟩

lemma away_rt_two (i j : Fin 6) :
    subalgAway (subalgAway rtK (gK i) (gK_mem_rtK i)) (gK j ^ 2)
        (le_subalgAway _ _ (rtK.pow_mem (gK_mem_rtK j) 2)) =
      subalgAway rtK (gK i * gK j) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := by
  apply le_antisymm
  · rw [subalgAway_le_iff (pow_ne_zero 2 (gK_ne_zero j)), subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨⟨le_subalgAway _ _, ⟨1, ?_⟩⟩, ?_⟩
    · have := gK_ne_zero i
      have e : (gK i * gK j) ^ 1 * (gK i)⁻¹ = gK j := by field_simp
      rw [e]; exact gK_mem_rtK j
    · have hinv_j : (gK j)⁻¹ ∈ subalgAway rtK (gK i * gK j)
          (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := ⟨1, by
        have := gK_ne_zero j
        have e : (gK i * gK j) ^ 1 * (gK j)⁻¹ = gK i := by field_simp
        rw [e]; exact gK_mem_rtK i⟩
      rw [← inv_pow]; exact Subalgebra.pow_mem _ hinv_j 2
  · rw [subalgAway_le_iff (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j))]
    refine ⟨(le_subalgAway _ _).trans (le_subalgAway _ _), ?_⟩
    rw [mul_inv]
    refine Subalgebra.mul_mem _ (le_subalgAway _ _ (inv_mem_subalgAway _ _ (gK_ne_zero i)))
      ⟨1, le_subalgAway _ _ ?_⟩
    have := gK_ne_zero j
    have e : (gK j ^ 2) ^ 1 * (gK j)⁻¹ = gK j := by field_simp
    rw [e]; exact gK_mem_rtK j

lemma away_none_some_some_eq (S : Subalgebra ℂ K) (hi : gK i ^ 2 ∈ S) (hj : gK j ^ 2 ∈ S)
    (hSi : subalgAway S (gK i ^ 2) hi = subalgAway rtK (gK i) (gK_mem_rtK i)) :
    subalgAway S (gK i ^ 2 * gK j ^ 2) (S.mul_mem hi hj) =
      subalgAway rtK (gK i * gK j) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := by
  rw [subalgAway_mul S hi hj (pow_ne_zero 2 (gK_ne_zero i)) (pow_ne_zero 2 (gK_ne_zero j))]
  convert away_rt_two i j using 1
  ext x; simp [hSi]

lemma away_some_some_none (i j : Fin 6) :
    subalgAway (bK i) (locK (some i) (some j) * locK (some i) none)
        ((bK _).mul_mem (locK_mem_bK _ _) (locK_mem_bK _ _)) =
      subalgAway rtK (gK i * gK j) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := by
  have hcomm : subalgAway (bK i) (locK (some i) (some j) * locK (some i) none)
        ((bK i).mul_mem (locK_mem_bK i (some j)) (locK_mem_bK i none)) =
      subalgAway (bK i) (locK (some i) none * locK (some i) (some j))
        ((bK i).mul_mem (locK_mem_bK i none) (locK_mem_bK i (some j))) := by
    ext x; simp [mul_comm]
  rw [hcomm, subalgAway_mul (bK i) (locK_mem_bK i none) (locK_mem_bK i (some j))
    (locK_ne_zero _ _) (locK_ne_zero _ _)]
  have h1 := away_bK_wVec i
  apply le_antisymm
  · rw [subalgAway_le_iff (locK_ne_zero _ _)]
    refine ⟨?_, locK_some_inv_mem_rt i j⟩
    intro x hx
    rw [h1] at hx
    have hinv_i : (gK i)⁻¹ ∈ subalgAway rtK (gK i * gK j)
        (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) := ⟨1, by
      have := gK_ne_zero i
      have e : (gK i * gK j) ^ 1 * (gK i)⁻¹ = gK j := by field_simp
      rw [e]; exact gK_mem_rtK j⟩
    exact subalgAway_le (gK_ne_zero i) (le_subalgAway _ _) hinv_i hx
  · rw [subalgAway_le_iff (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j))]
    refine ⟨fun x hx => le_subalgAway _ _ (h1.symm ▸ le_subalgAway _ _ hx), ?_⟩
    rw [mul_inv]
    refine Subalgebra.mul_mem _
      (le_subalgAway _ _ (h1.symm ▸ inv_mem_subalgAway _ _ (gK_ne_zero i))) ?_
    by_cases hij : i = j
    · subst hij; exact le_subalgAway _ _ (h1.symm ▸ inv_mem_subalgAway _ _ (gK_ne_zero i))
    · refine ⟨1, h1.symm ▸ le_subalgAway _ _ ?_⟩
      simp only [locK, if_neg hij, pow_one, map_mul]
      change toK (mon ((nSep i j + 1) • sep i j)) * gK j * (gK j)⁻¹ ∈ rtK
      rw [mul_inv_cancel_right₀ (gK_ne_zero j)]
      exact ⟨_, trivial, rfl⟩

lemma away_some_some_some (i j k : Fin 6) :
    subalgAway (bK i) (locK (some i) (some j) * locK (some i) (some k))
        ((bK _).mul_mem (locK_mem_bK _ _) (locK_mem_bK _ _)) =
      subalgAway (coneK (coneRays i ∩ coneRays j ∩ coneRays k)) (gK i * gK j * gK k)
        (Subalgebra.mul_mem _
          (Subalgebra.mul_mem _
            (gK_mem_coneK_of_sub (Finset.inter_subset_left.trans Finset.inter_subset_left))
            (gK_mem_coneK_of_sub (Finset.inter_subset_left.trans Finset.inter_subset_right)))
          (gK_mem_coneK_of_sub Finset.inter_subset_right)) := by
  let S3 := coneRays i ∩ coneRays j ∩ coneRays k
  have hsub_i : S3 ⊆ coneRays i := Finset.inter_subset_left.trans Finset.inter_subset_left
  have hsub_j : S3 ⊆ coneRays j := Finset.inter_subset_left.trans Finset.inter_subset_right
  have hsub_k : S3 ⊆ coneRays k := Finset.inter_subset_right
  have hinv_loc : ∀ (l : Fin 6), S3 ⊆ coneRays l →
      (∀ g : K, g = gK l → g⁻¹ ∈ subalgAway (coneK S3) (gK i * gK j * gK k)
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_i)
          (gK_mem_coneK_of_sub hsub_j)) (gK_mem_coneK_of_sub hsub_k))) →
      (locK (some i) (some l))⁻¹ ∈ subalgAway (coneK S3) (gK i * gK j * gK k)
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_i)
          (gK_mem_coneK_of_sub hsub_j)) (gK_mem_coneK_of_sub hsub_k)) := by
    intro l hsubl hgl
    simp only [locK]
    split_ifs
    · rw [inv_one]; exact Subalgebra.one_mem _
    · rw [map_mul, mul_inv]
      refine Subalgebra.mul_mem _
        (le_subalgAway _ _ ⟨mon ((nSep i l + 1) • sep l i),
          coneSubalg_anti hsubl
            (mon_mem_coneSubalg ((coneMon (coneRays l)).nsmul_mem (sep_mem l i) _)),
          eq_inv_of_mul_eq_one_left (by
            change toK _ * toK _ = 1
            rw [← map_mul, ← mon_add, sep_symm i l, smul_neg, neg_add_cancel,
              mon_zero, map_one])⟩)
        (hgl (gK l) rfl)
  have hg3 : gK i * gK j * gK k ∈ coneK S3 :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_i)
      (gK_mem_coneK_of_sub hsub_j)) (gK_mem_coneK_of_sub hsub_k)
  have hgi_inv : (gK i)⁻¹ ∈ subalgAway (coneK S3) (gK i * gK j * gK k) hg3 := ⟨1, by
    have := gK_ne_zero i
    have e : (gK i * gK j * gK k) ^ 1 * (gK i)⁻¹ = gK j * gK k := by field_simp
    rw [e]; exact Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_j) (gK_mem_coneK_of_sub hsub_k)⟩
  have hgj_inv : (gK j)⁻¹ ∈ subalgAway (coneK S3) (gK i * gK j * gK k) hg3 := ⟨1, by
    have := gK_ne_zero j
    have e : (gK i * gK j * gK k) ^ 1 * (gK j)⁻¹ = gK i * gK k := by field_simp
    rw [e]; exact Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_i) (gK_mem_coneK_of_sub hsub_k)⟩
  have hgk_inv : (gK k)⁻¹ ∈ subalgAway (coneK S3) (gK i * gK j * gK k) hg3 := ⟨1, by
    have := gK_ne_zero k
    have e : (gK i * gK j * gK k) ^ 1 * (gK k)⁻¹ = gK i * gK j := by field_simp
    rw [e]; exact Subalgebra.mul_mem _ (gK_mem_coneK_of_sub hsub_i) (gK_mem_coneK_of_sub hsub_j)⟩
  apply le_antisymm
  · rw [subalgAway_le_iff (mul_ne_zero (locK_ne_zero _ _) (locK_ne_zero _ _)),
      bK, subalgAway_le_iff (gK_ne_zero i)]
    refine ⟨⟨?_, hgi_inv⟩, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact le_subalgAway _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _
        (gK_mem_coneK_of_sub hsub_i) (gK_mem_coneK_of_sub hsub_j))
        (gK_mem_coneK_of_sub hsub_k)) ⟨f, coneSubalg_anti hsub_i hf, rfl⟩
    rw [mul_inv]
    exact Subalgebra.mul_mem _ (hinv_loc j hsub_j fun _ h => h ▸ hgj_inv)
      (hinv_loc k hsub_k fun _ h => h ▸ hgk_inv)
  · rw [subalgAway_le_iff
      (mul_ne_zero (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j)) (gK_ne_zero k))]
    have hfac : ∀ l : Fin 6, ∃ q ∈ coneSubalg (coneRays i),
        locK (some i) (some l) = toK (mon (sep i l) * q) := fun l => by
      by_cases hil : i = l
      · subst hil
        have hs0 : sep i i = 0 := sep_self i
        exact ⟨1, Subalgebra.one_mem _, by simp [locK, hs0, mon_zero]⟩
      · refine ⟨mon (nSep i l • sep i l) * gElt l, sep_shift_gElt_mem i l, ?_⟩
        simp only [locK, if_neg hil]
        have he : mon ((nSep i l + 1) • sep i l) * gElt l =
            mon (sep i l) * (mon (nSep i l • sep i l) * gElt l) := by
          rw [add_nsmul, one_nsmul, mon_add]; ring
        rw [he]
    refine ⟨coneK_sub_iff.mpr fun u hu => ?_, ?_⟩
    · obtain ⟨m, hm⟩ := exists_add_nsmul_sep3 i j k hu
      obtain ⟨qj, hqj, hlj⟩ := hfac j
      obtain ⟨qk, hqk, hlk⟩ := hfac k
      refine ⟨m, le_subalgAway _ _ ⟨mon (u + m • (sep i j + sep i k)) * qj ^ m * qk ^ m,
        Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (mon_mem_coneSubalg hm)
          (Subalgebra.pow_mem _ hqj m)) (Subalgebra.pow_mem _ hqk m), ?_⟩⟩
      change toK _ = (locK (some i) (some j) * locK (some i) (some k)) ^ m * toK (mon u)
      rw [hlj, hlk, ← map_mul, ← map_pow, ← map_mul]
      congr 1
      have : mon (u + m • (sep i j + sep i k)) =
          mon u * mon (sep i j) ^ m * mon (sep i k) ^ m := by
        rw [smul_add, ← add_assoc, mon_add, mon_add, mon_nsmul, mon_nsmul]
      rw [this]; ring
    · have hinv_in : ∀ l : Fin 6,
          (gK l)⁻¹ ∈ subalgAway (bK i) (locK (some i) (some l))
            (locK_mem_bK i (some l)) := fun l => by
        by_cases hil : i = l
        · subst hil; exact le_subalgAway _ _ (inv_mem_subalgAway _ _ (gK_ne_zero i))
        · refine ⟨1, le_subalgAway _ _ ?_⟩
          simp only [locK, if_neg hil, pow_one, map_mul]
          change toK (mon ((nSep i l + 1) • sep i l)) * gK l * (gK l)⁻¹ ∈ _
          rw [mul_inv_cancel_right₀ (gK_ne_zero l)]
          exact ⟨_, mon_mem_coneSubalg ((coneMon (coneRays i)).nsmul_mem (sep_mem i l) _), rfl⟩
      have hle_j : subalgAway (bK i) (locK (some i) (some j)) (locK_mem_bK i (some j)) ≤
          subalgAway (bK i) (locK (some i) (some j) * locK (some i) (some k))
            (Subalgebra.mul_mem _ (locK_mem_bK i (some j)) (locK_mem_bK i (some k))) := by
        rw [subalgAway_le_iff (locK_ne_zero _ _)]
        refine ⟨le_subalgAway _ _, ⟨1, ?_⟩⟩
        have h0 := locK_ne_zero (some i) (some j)
        have e : (locK (some i) (some j) * locK (some i) (some k)) ^ 1 *
            (locK (some i) (some j))⁻¹ = locK (some i) (some k) := by field_simp
        rw [e]; exact locK_mem_bK _ _
      have hle_k : subalgAway (bK i) (locK (some i) (some k)) (locK_mem_bK i (some k)) ≤
          subalgAway (bK i) (locK (some i) (some j) * locK (some i) (some k))
            (Subalgebra.mul_mem _ (locK_mem_bK i (some j)) (locK_mem_bK i (some k))) := by
        rw [subalgAway_le_iff (locK_ne_zero _ _)]
        refine ⟨le_subalgAway _ _, ⟨1, ?_⟩⟩
        have h0 := locK_ne_zero (some i) (some k)
        have e : (locK (some i) (some j) * locK (some i) (some k)) ^ 1 *
            (locK (some i) (some k))⁻¹ = locK (some i) (some j) := by field_simp
        rw [e]; exact locK_mem_bK _ _
      rw [mul_inv, mul_inv]
      exact Subalgebra.mul_mem _
        (Subalgebra.mul_mem _
          (le_subalgAway _ _ (inv_mem_subalgAway _ _ (gK_ne_zero i)))
          (hle_j (hinv_in j)))
        (hle_k (hinv_in k))

lemma away_mul_one_right (S : Subalgebra ℂ K) {a : K} (ha : a ∈ S) :
    subalgAway S (a * 1) (S.mul_mem ha S.one_mem) = subalgAway S a ha := by
  ext x; simp

lemma away_mul_one_left (S : Subalgebra ℂ K) {a : K} (ha : a ∈ S) :
    subalgAway S (1 * a) (S.mul_mem S.one_mem ha) = subalgAway S a ha := by
  ext x; simp

lemma CX3_cyc (α β γ : Idx) :
    subalgAway (CX α) (locK α β * locK α γ)
        (Subalgebra.mul_mem _ (locK_mem_CX α β) (locK_mem_CX α γ)) =
      subalgAway (CX β) (locK β γ * locK β α)
        (Subalgebra.mul_mem _ (locK_mem_CX β γ) (locK_mem_CX β α)) := by
  cases α with
  | none =>
    cases β with
    | none =>
      cases γ with
      | none => rfl
      | some k => ext x; simp [locK]
    | some j =>
      cases γ with
      | none =>
        have h1 : subalgAway a0K (locK none (some j) * 1)
            (a0K.mul_mem (locK_mem_CX none (some j)) a0K.one_mem) =
            subalgAway a0K (locK none (some j)) (locK_mem_CX none (some j)) := by ext x; simp
        have h2 : subalgAway (bK j) (locK (some j) none * locK (some j) none)
            ((bK j).mul_mem (locK_mem_bK j none) (locK_mem_bK j none)) =
            subalgAway (bK j) (locK (some j) none) (locK_mem_bK j none) := by
          apply le_antisymm
          · rw [subalgAway_le_iff (mul_ne_zero (locK_ne_zero _ _) (locK_ne_zero _ _))]
            refine ⟨le_subalgAway _ _, ?_⟩
            rw [mul_inv]; exact Subalgebra.mul_mem _
              (inv_mem_subalgAway _ _ (locK_ne_zero _ _))
              (inv_mem_subalgAway _ _ (locK_ne_zero _ _))
          · exact fun x ⟨n, hn⟩ => ⟨n, by
              have : (locK (some j) none * locK (some j) none) ^ n * x =
                  locK (some j) none ^ n * (locK (some j) none ^ n * x) := by rw [mul_pow]; ring
              rw [this]; exact Subalgebra.mul_mem _
                (Subalgebra.pow_mem _ (locK_mem_bK _ none) n) hn⟩
        exact h1.trans ((CX2_symm none (some j)).trans h2.symm)
      | some k =>
        exact (away_none_some_some_eq a0K (gK_sq_mem_a0K j) (gK_sq_mem_a0K k)
          (away_a0K_gK_sq j)).trans (away_some_some_none j k).symm
  | some i =>
    cases β with
    | none =>
      cases γ with
      | none =>
        have h1 : subalgAway (bK i) (locK (some i) none * locK (some i) none)
            ((bK i).mul_mem (locK_mem_bK i none) (locK_mem_bK i none)) =
            subalgAway (bK i) (locK (some i) none) (locK_mem_bK i none) := by
          apply le_antisymm
          · rw [subalgAway_le_iff (mul_ne_zero (locK_ne_zero _ _) (locK_ne_zero _ _))]
            refine ⟨le_subalgAway _ _, ?_⟩
            rw [mul_inv]; exact Subalgebra.mul_mem _
              (inv_mem_subalgAway _ _ (locK_ne_zero _ _))
              (inv_mem_subalgAway _ _ (locK_ne_zero _ _))
          · exact fun x ⟨n, hn⟩ => ⟨n, by
              have : (locK (some i) none * locK (some i) none) ^ n * x =
                  locK (some i) none ^ n * (locK (some i) none ^ n * x) := by rw [mul_pow]; ring
              rw [this]; exact Subalgebra.mul_mem _
                (Subalgebra.pow_mem _ (locK_mem_bK _ none) n) hn⟩
        have h2 : subalgAway a0K (1 * locK none (some i))
            (a0K.mul_mem a0K.one_mem (locK_mem_CX none (some i))) =
            subalgAway a0K (locK none (some i)) (locK_mem_CX none (some i)) := by ext x; simp
        exact h1.trans ((CX2_symm (some i) none).trans h2.symm)
      | some k =>
        have h1 : subalgAway (bK i) (locK (some i) none * locK (some i) (some k))
            ((bK i).mul_mem (locK_mem_bK i none) (locK_mem_bK i (some k))) =
            subalgAway (bK i) (locK (some i) (some k) * locK (some i) none)
              ((bK _).mul_mem (locK_mem_bK _ _) (locK_mem_bK _ _)) := by
          ext x; simp [mul_comm]
        have h2 := away_none_some_some_eq a0K (gK_sq_mem_a0K k) (gK_sq_mem_a0K i) (away_a0K_gK_sq k)
        have h3 : subalgAway rtK (gK i * gK k) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK k)) =
            subalgAway rtK (gK k * gK i) (rtK.mul_mem (gK_mem_rtK k) (gK_mem_rtK i)) := by
          ext x; simp [mul_comm]
        exact h1.trans ((away_some_some_none i k).trans (h3.trans h2.symm))
    | some j =>
      cases γ with
      | none =>
        have h1 := away_some_some_none i j
        have h2 : subalgAway (bK j) (locK (some j) none * locK (some j) (some i))
            ((bK j).mul_mem (locK_mem_bK j none) (locK_mem_bK j (some i))) =
            subalgAway (bK j) (locK (some j) (some i) * locK (some j) none)
              ((bK _).mul_mem (locK_mem_bK _ _) (locK_mem_bK _ _)) := by
          ext x; simp [mul_comm]
        have h3 : subalgAway rtK (gK i * gK j) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK j)) =
            subalgAway rtK (gK j * gK i) (rtK.mul_mem (gK_mem_rtK j) (gK_mem_rtK i)) := by
          ext x; simp [mul_comm]
        exact h1.trans (h3.trans ((away_some_some_none j i).symm.trans h2.symm))
      | some k =>
        change subalgAway (bK i) _ _ = subalgAway (bK j) _ _
        rw [away_some_some_some i j k, away_some_some_some j k i]
        have hS : coneRays i ∩ coneRays j ∩ coneRays k =
            coneRays j ∩ coneRays k ∩ coneRays i := by
          ext r; simp only [Finset.mem_inter]; tauto
        have hg : gK i * gK j * gK k = gK j * gK k * gK i := by ring
        ext x; simp [hS, hg]

lemma away_sq_eq (S : Subalgebra ℂ K) {a : K} (ha : a ∈ S) (ha0 : a ≠ 0) :
    subalgAway S (a * a) (S.mul_mem ha ha) = subalgAway S a ha := by
  apply le_antisymm
  · rw [subalgAway_le_iff (mul_ne_zero ha0 ha0)]
    refine ⟨le_subalgAway _ _, ?_⟩
    rw [mul_inv]; exact Subalgebra.mul_mem _ (inv_mem_subalgAway S ha ha0)
      (inv_mem_subalgAway S ha ha0)
  · exact fun x ⟨n, hn⟩ => ⟨n, by
      have : (a * a) ^ n * x = a ^ n * (a ^ n * x) := by rw [mul_pow]; ring
      rw [this]; exact S.mul_mem (S.pow_mem ha n) hn⟩

lemma CY3_cyc (α β γ : Idx) :
    subalgAway (CY α) (locK α β * locK α γ)
        (Subalgebra.mul_mem _ (locK_mem_CY α β) (locK_mem_CY α γ)) =
      subalgAway (CY β) (locK β γ * locK β α)
        (Subalgebra.mul_mem _ (locK_mem_CY β γ) (locK_mem_CY β α)) := by
  cases α with
  | none =>
    cases β with
    | none =>
      cases γ with
      | none => rfl
      | some k => ext x; simp [locK]
    | some j =>
      cases γ with
      | none =>
        have h1 : subalgAway rtK (locK none (some j) * 1)
            (rtK.mul_mem (locK_mem_CY none (some j)) rtK.one_mem) =
            subalgAway rtK (locK none (some j)) (locK_mem_CY none (some j)) := by ext x; simp
        exact h1.trans ((CY2_symm none (some j)).trans
          (away_sq_eq (bK j) (locK_mem_bK j none) (locK_ne_zero _ _)).symm)
      | some k =>
        exact (away_none_some_some_eq rtK (gK_sq_mem_rtK j)
          (gK_sq_mem_rtK k) (away_rtK_gK_sq j)).trans (away_some_some_none j k).symm
  | some i =>
    cases β with
    | none =>
      cases γ with
      | none =>
        have h2 : subalgAway rtK (1 * locK none (some i))
            (rtK.mul_mem rtK.one_mem (locK_mem_CY none (some i))) =
            subalgAway rtK (locK none (some i)) (locK_mem_CY none (some i)) := by ext x; simp
        exact (away_sq_eq (bK i) (locK_mem_bK i none) (locK_ne_zero _ _)).trans
          ((CY2_symm (some i) none).trans h2.symm)
      | some k =>
        have h1 : subalgAway (bK i) (locK (some i) none * locK (some i) (some k))
            ((bK i).mul_mem (locK_mem_bK i none) (locK_mem_bK i (some k))) =
            subalgAway (bK i) (locK (some i) (some k) * locK (some i) none)
              ((bK _).mul_mem (locK_mem_bK _ _) (locK_mem_bK _ _)) := by
          ext x; simp [mul_comm]
        have h2 := away_none_some_some_eq rtK (gK_sq_mem_rtK k)
          (gK_sq_mem_rtK i) (away_rtK_gK_sq k)
        have h3 : subalgAway rtK (gK i * gK k) (rtK.mul_mem (gK_mem_rtK i) (gK_mem_rtK k)) =
            subalgAway rtK (gK k * gK i) (rtK.mul_mem (gK_mem_rtK k) (gK_mem_rtK i)) := by
          ext x; simp [mul_comm]
        exact h1.trans ((away_some_some_none i k).trans (h3.trans h2.symm))
    | some j =>
      cases γ with
      | none => exact CX3_cyc (some i) (some j) none
      | some k => exact CX3_cyc (some i) (some j) (some k)

/-! #### Surjectivity of `CX α ⊗_ℂ CX β → CX_{αβ}` (separatedness), finite type, normality -/

lemma CX_prod_surj (α β : Idx) :
    let S2 := subalgAway (CX α) (locK α β) (locK_mem_CX α β)
    let hL : CX α ≤ S2 := le_subalgAway _ _
    let hR : CX β ≤ S2 := (le_subalgAway (CX β) (locK_mem_CX β α)).trans (CX2_symm α β).symm.le
    Function.Surjective
      (Algebra.TensorProduct.productMap (Subalgebra.inclusion hL) (Subalgebra.inclusion hR)) := by
  intro S2 hL hR
  let μ := Algebra.TensorProduct.productMap (Subalgebra.inclusion hL) (Subalgebra.inclusion hR)
  suffices hsub : S2 ≤ μ.range.map S2.val by
    intro y
    obtain ⟨z, ⟨t, rfl⟩, hzy⟩ := hsub y.2
    exact ⟨t, Subtype.ext hzy⟩
  let Rng : Subalgebra ℂ K := μ.range.map S2.val
  have hmem_mul : ∀ {a b : K}, a ∈ CX α → b ∈ CX β → a * b ∈ Rng := fun {a b} ha hb =>
    ⟨μ (⟨a, ha⟩ ⊗ₜ[ℂ] ⟨b, hb⟩), ⟨_, rfl⟩, rfl⟩
  have hα : CX α ≤ Rng := fun a ha => by simpa using hmem_mul ha (CX β).one_mem
  have hβ : CX β ≤ Rng := fun b hb => by simpa using hmem_mul (CX α).one_mem hb
  cases α with
  | none =>
    cases β with
    | none =>
      change subalgAway a0K 1 a0K.one_mem ≤ Rng
      rw [subalgAway_one]; exact hα
    | some i =>
      change subalgAway a0K (gK i ^ 2) (gK_sq_mem_a0K i) ≤ Rng
      rw [away_a0K_gK_sq i, subalgAway_le_iff (gK_ne_zero i)]
      refine ⟨?_, hβ (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i))⟩
      rintro _ ⟨q, -, rfl⟩
      have h1 : toK (gElt i ^ 2 * q) ∈ CX none :=
        ⟨gElt i ^ 2 * q, conductor_mem_A0 (ev_gElt i) q, rfl⟩
      have h2 : ((gK i)⁻¹) ^ 2 ∈ CX (some i) :=
        Subalgebra.pow_mem _ (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i)) 2
      have heq : toK q = toK (gElt i ^ 2 * q) * ((gK i)⁻¹) ^ 2 := by
        have h0 := gK_ne_zero i
        simp only [map_mul, map_pow]; change toK q = gK i ^ 2 * toK q * ((gK i)⁻¹) ^ 2
        field_simp
      change toK q ∈ Rng; rw [heq]; exact hmem_mul h1 h2
  | some i =>
    cases β with
    | none =>
      change subalgAway (bK i) (locK (some i) none) (locK_mem_bK i none) ≤ Rng
      rw [away_bK_wVec i, subalgAway_le_iff (gK_ne_zero i)]
      refine ⟨?_, hα (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i))⟩
      rintro _ ⟨q, -, rfl⟩
      have h1 : ((gK i)⁻¹) ^ 2 ∈ CX (some i) :=
        Subalgebra.pow_mem _ (inv_mem_subalgAway (coneK (coneRays i))
          (gK_mem_coneK i) (gK_ne_zero i)) 2
      have h2 : toK (gElt i ^ 2 * q) ∈ CX none :=
        ⟨gElt i ^ 2 * q, conductor_mem_A0 (ev_gElt i) q, rfl⟩
      have heq : toK q = ((gK i)⁻¹) ^ 2 * toK (gElt i ^ 2 * q) := by
        have h0 := gK_ne_zero i
        simp only [map_mul, map_pow]; change toK q = ((gK i)⁻¹) ^ 2 * (gK i ^ 2 * toK q)
        field_simp
      change toK q ∈ Rng; rw [heq]; exact hmem_mul h1 h2
    | some j =>
      change subalgAway (bK i) (locK (some i) (some j)) (locK_mem_bK i (some j)) ≤ Rng
      rw [away_bK_some' i j, subalgAway_le_iff (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j))]
      refine ⟨coneK_sub_iff.mpr fun u hu => ?_, ?_⟩
      · obtain ⟨m, hm⟩ := exists_add_nsmul_sep i j hu
        have h1 : toK (mon (u + m • sep i j)) ∈ CX (some i) :=
          le_subalgAway _ (gK_mem_coneK i) ⟨_, mon_mem_coneSubalg hm, rfl⟩
        have h2 : toK (mon (m • sep j i)) ∈ CX (some j) :=
          le_subalgAway _ (gK_mem_coneK j) ⟨_, mon_mem_coneSubalg
            ((coneMon (coneRays j)).nsmul_mem (sep_mem j i) m), rfl⟩
        have heq : toK (mon u) = toK (mon (u + m • sep i j)) * toK (mon (m • sep j i)) := by
          rw [← map_mul, ← mon_add, sep_symm j i, smul_neg, neg_add_cancel_right]
        rw [heq]; exact hmem_mul h1 h2
      · rw [mul_inv]
        exact hmem_mul (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i))
          (inv_mem_subalgAway _ (gK_mem_coneK j) (gK_ne_zero j))

noncomputable def subalgMapEquiv (A : Subalgebra ℂ RT) : A ≃ₐ[ℂ] A.map toK :=
  A.equivMapOfInjective toK toK_inj

lemma CX_finiteType (α : Idx) : Algebra.FiniteType ℂ (CX α) := by
  cases α with
  | none =>
    have : Algebra.FiniteType ℂ A0 := finiteType_A0
    exact Algebra.FiniteType.of_surjective (subalgMapEquiv A0).toAlgHom
      (subalgMapEquiv A0).surjective
  | some i =>
    have : Algebra.FiniteType ℂ (coneSubalg (coneRays i)) := coneSubalg_finiteType i
    have hcone : Algebra.FiniteType ℂ (coneK (coneRays i)) :=
      Algebra.FiniteType.of_surjective (subalgMapEquiv (coneSubalg (coneRays i))).toAlgHom
        (subalgMapEquiv (coneSubalg (coneRays i))).surjective
    exact finiteType_subalgAway hcone (gK_mem_coneK i) (gK_ne_zero i)

lemma CX_isFractionRing (α : Idx) : IsFractionRing (CX α) K := by
  cases α with
  | none =>
    refine isFractionRing_of_subalgebra fun z => ?_
    obtain ⟨⟨r, s, hs⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors RT) z
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    let a : a0K := ⟨toK (gElt 0 ^ 2 * r), gElt 0 ^ 2 * r, conductor_mem_A0 (ev_gElt 0) r, rfl⟩
    let b : a0K := ⟨toK (gElt 0 ^ 2 * s), gElt 0 ^ 2 * s, conductor_mem_A0 (ev_gElt 0) s, rfl⟩
    have hb0 : b ≠ 0 := fun h =>
      mul_ne_zero (pow_ne_zero 2 (gElt_ne_zero 0)) hs0
        (toK_inj ((congr_arg Subtype.val h).trans toK.map_zero.symm))
    refine ⟨a, b, hb0, ?_⟩
    change z * toK (gElt 0 ^ 2 * s) = toK (gElt 0 ^ 2 * r)
    have hzs' : z * toK s = toK r := hzs
    simp only [map_mul]
    rw [mul_left_comm, hzs', mul_comm]
  | some i =>
    refine isFractionRing_mono ?_ (le_subalgAway (coneK (coneRays i)) (gK_mem_coneK i))
    refine isFractionRing_of_subalgebra fun z => ?_
    obtain ⟨⟨r, s, hs⟩, hzs⟩ := IsLocalization.surj (nonZeroDivisors RT) z
    have hs0 : s ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hs
    have hshift : ∀ f : RT, ∃ n : ℕ, mon (n • wVec i) * f ∈ coneSubalg (coneRays i) := fun f => by
      choose nf hnf using fun u : Z3 => exists_add_nsmul_wVec i u
      let Mf : ℕ := f.coeff.support.sum nf
      refine ⟨Mf, fun v hv => ?_⟩
      rw [mem_support_mon_mul] at hv
      have hle : nf (v - Mf • wVec i) ≤ Mf :=
        Finset.single_le_sum (f := nf) (fun _ _ => Nat.zero_le _) hv
      intro r' hr'
      have h1 := hnf (v - Mf • wVec i) r' hr'
      have h2 := wVec_mem i r' hr'
      have hv_eq : v = (v - Mf • wVec i +
          nf (v - Mf • wVec i) • wVec i) +
          (Mf - nf (v - Mf • wVec i)) • wVec i := by
        rw [add_assoc, ← add_nsmul, Nat.add_sub_cancel' hle, sub_add_cancel]
      rw [hv_eq, dotZ_add_left, dotZ_nsmul_left]
      exact add_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) h2)
    obtain ⟨nr, hnr⟩ := hshift r
    obtain ⟨ns, hns⟩ := hshift s
    let N := max nr ns
    have hrN : mon (N • wVec i) * r ∈ coneSubalg (coneRays i) := by
      have : mon (N • wVec i) * r = mon ((N - nr) • wVec i) * (mon (nr • wVec i) * r) := by
        rw [← mul_assoc, ← mon_add, ← add_nsmul, Nat.sub_add_cancel (le_max_left _ _)]
      rw [this]; exact Subalgebra.mul_mem _
        (mon_mem_coneSubalg ((coneMon (coneRays i)).nsmul_mem (wVec_mem i) _)) hnr
    have hsN : mon (N • wVec i) * s ∈ coneSubalg (coneRays i) := by
      have : mon (N • wVec i) * s = mon ((N - ns) • wVec i) * (mon (ns • wVec i) * s) := by
        rw [← mul_assoc, ← mon_add, ← add_nsmul, Nat.sub_add_cancel (le_max_right _ _)]
      rw [this]; exact Subalgebra.mul_mem _
        (mon_mem_coneSubalg ((coneMon (coneRays i)).nsmul_mem (wVec_mem i) _)) hns
    refine ⟨⟨_, _, hrN, rfl⟩, ⟨_, _, hsN, rfl⟩, fun h =>
      mul_ne_zero (mon_ne_zero _) hs0
        (toK_inj ((congr_arg Subtype.val h).trans toK.map_zero.symm)), ?_⟩
    change z * toK (mon (N • wVec i) * s) = toK (mon (N • wVec i) * r)
    have hzs' : z * toK s = toK r := hzs
    simp only [map_mul]; rw [mul_left_comm, hzs', mul_comm]

lemma rtK_intClosed_in_K (x : K) (hx : IsIntegral rtK x) : x ∈ rtK := by
  have hxRT : IsIntegral RT x := by
    rcases hx with ⟨P, hPmon, hPeval⟩
    let e : rtK ≃+* RT := (subalgMapEquiv (⊤ : Subalgebra ℂ RT)).symm.toRingEquiv.trans
      Subalgebra.topEquiv.toRingEquiv
    have he : ∀ y : rtK, algebraMap RT K (e y) = (y : K) := by
      rintro y
      rcases y with ⟨yk, f, -, rfl⟩
      have hf : e ⟨toK f, f, trivial, rfl⟩ = f := toK_inj
        (congr_arg Subtype.val ((subalgMapEquiv ⊤).apply_symm_apply ⟨toK f, f, trivial, rfl⟩))
      change algebraMap RT K (e ⟨toK f, f, trivial, rfl⟩) = toK f
      rw [hf]; rfl
    refine ⟨P.map e.toRingHom, hPmon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap RT K).comp e.toRingHom = algebraMap rtK K := RingHom.ext he
    rw [hcomp, hPeval]
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff K).mp instIsIntegrallyClosedRT hxRT
  exact ⟨f, trivial, hf⟩

lemma coneK_intClosed_in_K (i : Fin 6) (x : K) (hx : IsIntegral (coneK (coneRays i)) x) :
    x ∈ coneK (coneRays i) := by
  have hle : coneK (coneRays i) ≤ rtK := fun _ ⟨f, _, hf⟩ => ⟨f, trivial, hf⟩
  have hx_rt : x ∈ rtK := rtK_intClosed_in_K x (by
    rcases hx with ⟨P, hPmon, hPeval⟩
    exact ⟨P.map (Subalgebra.inclusion hle).toRingHom, hPmon.map _, by
      rw [Polynomial.eval₂_map]; exact hPeval⟩)
  rcases hx_rt with ⟨f, -, rfl⟩
  refine ⟨f, coneSubalg_integrallyClosed_in_RT (coneRays i) ?_, rfl⟩
  rcases hx with ⟨P, hPmon, hPeval⟩
  let e : coneK (coneRays i) →+* coneSubalg (coneRays i) :=
    (subalgMapEquiv (coneSubalg (coneRays i))).symm.toRingEquiv.toRingHom
  have he : ∀ y : coneK (coneRays i), toK (e y : RT) = (y : K) := fun y =>
    congr_arg Subtype.val ((subalgMapEquiv (coneSubalg (coneRays i))).apply_symm_apply y)
  refine ⟨P.map e, hPmon.map _, toK_inj ?_⟩
  change toK.toRingHom (Polynomial.eval₂ (algebraMap (coneSubalg (coneRays i)) RT) f (P.map e)) =
    toK 0
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have hcomp : (toK.toRingHom.comp (algebraMap (coneSubalg (coneRays i)) RT)).comp e =
      algebraMap (coneK (coneRays i)) K := RingHom.ext he
  rw [hcomp]; exact hPeval

lemma CY_intClosed_in_K (α : Idx) (x : K) (hx : IsIntegral (CY α) x) : x ∈ CY α := by
  cases α with
  | none => exact rtK_intClosed_in_K x hx
  | some i =>
    exact isIntegrallyClosed_subalgAway (coneK_intClosed_in_K i) (gK_mem_coneK i) x hx

lemma CY_isIntegral_over_CX (α : Idx) (y : CY α) :
    RingHom.IsIntegralElem (Subalgebra.inclusion (CX_le_CY α)).toRingHom y := by
  cases α with
  | none =>
    rcases y with ⟨_, q, -, rfl⟩
    obtain ⟨P, hPmon, hPeval⟩ := isIntegral_A0_RT.isIntegral q
    let e : A0 →+* CX none := (subalgMapEquiv A0).toRingEquiv.toRingHom
    refine ⟨P.map e, hPmon.map _, Subtype.ext ?_⟩
    rw [Polynomial.eval₂_map]
    change (CY none).val.toRingHom
      (Polynomial.eval₂ ((Subalgebra.inclusion (CX_le_CY none)).toRingHom.comp e)
        ⟨toK q, q, trivial, rfl⟩ P) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (CY none).val.toRingHom.comp
        ((Subalgebra.inclusion (CX_le_CY none)).toRingHom.comp e) =
        toK.toRingHom.comp A0.val.toRingHom := RingHom.ext fun _ => rfl
    rw [hcomp]
    have hPeval' : Polynomial.eval₂ A0.val.toRingHom q P = 0 := hPeval
    change Polynomial.eval₂ (toK.toRingHom.comp A0.val.toRingHom) (toK.toRingHom q) P = 0
    rw [← Polynomial.hom_eval₂, hPeval', map_zero]
  | some i =>
    refine ⟨Polynomial.X - Polynomial.C (⟨y.1, y.2⟩ : CX (some i)),
      Polynomial.monic_X_sub_C _, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact sub_self y

/-! ### Section 4: Gluing the pinched complex 3-fold `X` and its normalization `Y` -/

section SubalgGlue

noncomputable abbrev specOf (R : Type) [CommRing R] : Scheme.{0} := Spec (CommRingCat.of R)

noncomputable def specIncl {S T : Subalgebra ℂ K} (h : S ≤ T) : specOf T ⟶ specOf S :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

lemma specIncl_comp {S T W : Subalgebra ℂ K} (h₁ : S ≤ T) (h₂ : T ≤ W) :
    specIncl h₂ ≫ specIncl h₁ = specIncl (h₁.trans h₂) := by
  rw [specIncl, specIncl, ← Spec.map_comp]; rfl

lemma specIncl_refl (S : Subalgebra ℂ K) : specIncl (le_refl S) = 𝟙 (specOf S) :=
  Spec.map_id (CommRingCat.of S)

lemma isIso_specIncl_of_eq {S T : Subalgebra ℂ K} (h : S = T) : IsIso (specIncl h.le) :=
  ⟨specIncl h.ge, by rw [specIncl_comp, specIncl_refl], by rw [specIncl_comp, specIncl_refl]⟩

lemma isOpenImmersion_specIncl_away (S : Subalgebra ℂ K) {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) :
    IsOpenImmersion (specIncl (le_subalgAway S hs)) := by
  let _ : Algebra S (subalgAway S s hs) :=
    (Subalgebra.inclusion (le_subalgAway S hs)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (⟨s, hs⟩ : S) (subalgAway S s hs) :=
    isLocalization_subalgAway S hs hs0
  exact IsOpenImmersion.of_isLocalization (⟨s, hs⟩ : S)

lemma range_specIncl_away (S : Subalgebra ℂ K) {s : K} (hs : s ∈ S) (hs0 : s ≠ 0) :
    Set.range (specIncl (le_subalgAway S hs)) =
      (PrimeSpectrum.basicOpen (⟨s, hs⟩ : S) : Set (PrimeSpectrum S)) := by
  let _ : Algebra S (subalgAway S s hs) :=
    (Subalgebra.inclusion (le_subalgAway S hs)).toRingHom.toAlgebra
  have _ : IsLocalization.Away (⟨s, hs⟩ : S) (subalgAway S s hs) :=
    isLocalization_subalgAway S hs hs0
  exact PrimeSpectrum.localization_away_comap_range (subalgAway S s hs) (⟨s, hs⟩ : S)

noncomputable def pullbackAwayIso (S : Subalgebra ℂ K) {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    pullback (specIncl (le_subalgAway S ha)) (specIncl (le_subalgAway S hb)) ≅
      specOf (subalgAway S (a * b) (S.mul_mem ha hb)) := by
  let Sa := subalgAway S a ha
  let Sb := subalgAway S b hb
  let Sab := subalgAway S (a * b) (S.mul_mem ha hb)
  let _ : Algebra S Sa := (Subalgebra.inclusion (le_subalgAway S ha)).toRingHom.toAlgebra
  let _ : Algebra S Sb := (Subalgebra.inclusion (le_subalgAway S hb)).toRingHom.toAlgebra
  let _ : Algebra S Sab :=
    (Subalgebra.inclusion (le_subalgAway S (S.mul_mem ha hb))).toRingHom.toAlgebra
  have _ : IsLocalization.Away (⟨a, ha⟩ : S) Sa := isLocalization_subalgAway S ha ha0
  have _ : IsLocalization.Away (⟨b, hb⟩ : S) Sb := isLocalization_subalgAway S hb hb0
  have _ : IsLocalization.Away (⟨a * b, S.mul_mem ha hb⟩ : S) Sab :=
    isLocalization_subalgAway S (S.mul_mem ha hb) (mul_ne_zero ha0 hb0)
  have hleA : Sa ≤ Sab := subalgAway_le ha0 (le_subalgAway _ _)
    ⟨1, by
           have e : (a * b) ^ 1 * a⁻¹ = b := by field_simp
           rw [e]; exact hb⟩
  have hleB : Sb ≤ Sab := subalgAway_le hb0 (le_subalgAway _ _)
    ⟨1, by
           have e : (a * b) ^ 1 * b⁻¹ = a := by field_simp
           rw [e]; exact ha⟩
  let iA : Sa →ₐ[S] Sab :=
    { (Subalgebra.inclusion hleA).toRingHom with commutes' := fun _ => rfl }
  let iB : Sb →ₐ[S] Sab :=
    { (Subalgebra.inclusion hleB).toRingHom with commutes' := fun _ => rfl }
  let fwd : (Sa ⊗[S] Sb) →ₐ[S] Sab := Algebra.TensorProduct.productMap iA iB
  have huAB : IsUnit (algebraMap S (Sa ⊗[S] Sb) ⟨a * b, S.mul_mem ha hb⟩) := by
    have heq : (⟨a * b, S.mul_mem ha hb⟩ : S) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [heq, map_mul]
    let aS : S := ⟨a, ha⟩
    let bS : S := ⟨b, hb⟩
    have huA : IsUnit (algebraMap S (Sa ⊗[S] Sb) aS) := by
      have h1 : algebraMap S (Sa ⊗[S] Sb) aS =
          Algebra.TensorProduct.includeLeftRingHom (algebraMap S Sa aS) := rfl
      rw [h1]
      exact (IsLocalization.map_units Sa
        (⟨aS, Submonoid.mem_powers aS⟩ : Submonoid.powers aS)).map _
    have huB : IsUnit (algebraMap S (Sa ⊗[S] Sb) bS) := by
      have h1 : algebraMap S (Sa ⊗[S] Sb) bS =
          (Algebra.TensorProduct.includeRight (R := S) (A := Sa) (B := Sb)).toRingHom
            (algebraMap S Sb bS) := by
        change algebraMap S Sa bS ⊗ₜ[S] (1 : Sb) = (1 : Sa) ⊗ₜ[S] algebraMap S Sb bS
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]
      rw [h1]
      exact (IsLocalization.map_units Sb
        (⟨bS, Submonoid.mem_powers bS⟩ : Submonoid.powers bS)).map _
    exact huA.mul huB
  let bwd : Sab →+* (Sa ⊗[S] Sb) :=
    IsLocalization.Away.lift (⟨a * b, S.mul_mem ha hb⟩ : S) huAB
  have hfb : fwd.toRingHom.comp bwd = RingHom.id Sab := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (⟨a * b, S.mul_mem ha hb⟩ : S)) ?_
    ext x
    simp [bwd, IsLocalization.Away.lift_eq, fwd, iA, Algebra.TensorProduct.algebraMap_apply]
  have hbf : bwd.comp fwd.toRingHom = RingHom.id (Sa ⊗[S] Sb) := by
    have hbfA : (bwd.comp fwd.toRingHom).comp Algebra.TensorProduct.includeLeftRingHom =
        Algebra.TensorProduct.includeLeftRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (⟨a, ha⟩ : S)) ?_
      ext x
      change bwd (fwd (algebraMap S Sa x ⊗ₜ[S] 1)) = algebraMap S Sa x ⊗ₜ[S] 1
      have h1 : fwd (algebraMap S Sa x ⊗ₜ[S] 1) = algebraMap S Sab x := by
        change iA (algebraMap S Sa x) * (1 : Sab) = algebraMap S Sab x
        rw [mul_one]; rfl
      rw [h1]; exact IsLocalization.Away.lift_eq _ huAB x
    have hbfB : (bwd.comp fwd.toRingHom).comp
          (Algebra.TensorProduct.includeRight (R := S) (A := Sa) (B := Sb)).toRingHom =
        (Algebra.TensorProduct.includeRight (R := S) (A := Sa) (B := Sb)).toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers (⟨b, hb⟩ : S)) ?_
      ext x
      change bwd (fwd (1 ⊗ₜ[S] algebraMap S Sb x)) = 1 ⊗ₜ[S] algebraMap S Sb x
      have h1 : fwd (1 ⊗ₜ[S] algebraMap S Sb x) = algebraMap S Sab x := by
        change (1 : Sab) * iB (algebraMap S Sb x) = algebraMap S Sab x
        rw [one_mul]; rfl
      have h2 : (1 : Sa) ⊗ₜ[S] algebraMap S Sb x = algebraMap S (Sa ⊗[S] Sb) x := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
      rw [h1, h2]; exact IsLocalization.Away.lift_eq _ huAB x
    refine RingHom.ext fun t => ?_
    change bwd (fwd t) = t
    refine TensorProduct.induction_on t (by simp) (fun x y => ?_) (fun u v hu hv => by
      rw [map_add, map_add, hu, hv])
    have hxy : x ⊗ₜ[S] y = (x ⊗ₜ[S] (1 : Sb)) * ((1 : Sa) ⊗ₜ[S] y) := by simp
    rw [hxy, map_mul, map_mul]
    have hx := RingHom.congr_fun hbfA x
    have hy := RingHom.congr_fun hbfB y
    exact congr_arg₂ (· * ·) hx hy
  let cIso : CommRingCat.of (Sa ⊗[S] Sb) ≅ CommRingCat.of Sab :=
    { hom := CommRingCat.ofHom fwd.toRingHom
      inv := CommRingCat.ofHom bwd
      hom_inv_id := CommRingCat.hom_ext hbf
      inv_hom_id := CommRingCat.hom_ext hfb }
  exact pullbackSpecIso S Sa Sb ≪≫ Scheme.Spec.mapIso cIso.symm.op

lemma pullbackAwayIso_inv_fst (S : Subalgebra ℂ K) {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (pullbackAwayIso S ha hb ha0 hb0).inv ≫ pullback.fst _ _ =
      specIncl (subalgAway_le ha0 (le_subalgAway S (S.mul_mem ha hb))
        ⟨1, by
          have e : (a * b) ^ 1 * a⁻¹ = b := by field_simp
          rw [e]; exact hb⟩) := by
  let _ : Algebra S (subalgAway S a ha) :=
    (Subalgebra.inclusion (le_subalgAway S ha)).toRingHom.toAlgebra
  let _ : Algebra S (subalgAway S b hb) :=
    (Subalgebra.inclusion (le_subalgAway S hb)).toRingHom.toAlgebra
  refine (Category.assoc _ _ _).trans ?_
  refine (congr_arg _
    (pullbackSpecIso_inv_fst S (subalgAway S a ha) (subalgAway S b hb))).trans ?_
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (mul_one _))

lemma pullbackAwayIso_inv_snd (S : Subalgebra ℂ K) {a b : K} (ha : a ∈ S) (hb : b ∈ S)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (pullbackAwayIso S ha hb ha0 hb0).inv ≫ pullback.snd _ _ =
      specIncl (subalgAway_le hb0 (le_subalgAway S (S.mul_mem ha hb))
        ⟨1, by
          have e : (a * b) ^ 1 * b⁻¹ = a := by field_simp
          rw [e]; exact ha⟩) := by
  let _ : Algebra S (subalgAway S a ha) :=
    (Subalgebra.inclusion (le_subalgAway S ha)).toRingHom.toAlgebra
  let _ : Algebra S (subalgAway S b hb) :=
    (Subalgebra.inclusion (le_subalgAway S hb)).toRingHom.toAlgebra
  refine (Category.assoc _ _ _).trans ?_
  refine (congr_arg _
    (pullbackSpecIso_inv_snd S (subalgAway S a ha) (subalgAway S b hb))).trans ?_
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (one_mul _))

noncomputable def mkSubalgGlue (S : Idx → Subalgebra ℂ K) (hloc : ∀ α β, locK α β ∈ S α)
    (h2 : ∀ α β, subalgAway (S α) (locK α β) (hloc α β) =
      subalgAway (S β) (locK β α) (hloc β α))
    (h3 : ∀ α β γ, subalgAway (S α) (locK α β * locK α γ)
        ((S α).mul_mem (hloc α β) (hloc α γ)) =
      subalgAway (S β) (locK β γ * locK β α)
        ((S β).mul_mem (hloc β γ) (hloc β α))) : Scheme.GlueData.{0} where
  J := Idx
  U α := specOf (S α)
  V p := specOf (subalgAway (S p.1) (locK p.1 p.2) (hloc p.1 p.2))
  f α β := specIncl (le_subalgAway (S α) (hloc α β))
  f_open α β := isOpenImmersion_specIncl_away (S α) (hloc α β) (locK_ne_zero α β)
  f_mono α β := by
    have _ := isOpenImmersion_specIncl_away (S α) (hloc α β) (locK_ne_zero α β)
    infer_instance
  f_id α := isIso_specIncl_of_eq (by
    apply le_antisymm (le_subalgAway _ _)
    rintro x ⟨n, hn⟩
    rw [locK_self α, one_pow, one_mul] at hn; exact hn)
  t α β := specIncl (h2 α β).ge
  t_id α := specIncl_refl _
  t' α β γ :=
    (pullbackAwayIso (S α) (hloc α β) (hloc α γ) (locK_ne_zero α β) (locK_ne_zero α γ)).hom ≫
      specIncl (h3 α β γ).ge ≫
      (pullbackAwayIso (S β) (hloc β γ) (hloc β α) (locK_ne_zero β γ) (locK_ne_zero β α)).inv
  t_fac α β γ := by
    rw [← cancel_epi (pullbackAwayIso (S α) (hloc α β) (hloc α γ)
      (locK_ne_zero α β) (locK_ne_zero α γ)).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, pullbackAwayIso_inv_snd]
    rw [← Category.assoc, pullbackAwayIso_inv_fst, specIncl_comp, specIncl_comp]
  cocycle α β γ := by
    rw [← cancel_epi (pullbackAwayIso (S α) (hloc α β) (hloc α γ)
      (locK_ne_zero α β) (locK_ne_zero α γ)).inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id]
    rw [← Category.assoc, ← Category.assoc, specIncl_comp, specIncl_comp, specIncl_refl,
      Category.id_comp]

lemma isIntegral_mkSubalgGlue (S : Idx → Subalgebra ℂ K) (hloc : ∀ α β, locK α β ∈ S α)
    (h2 : ∀ α β, subalgAway (S α) (locK α β) (hloc α β) =
      subalgAway (S β) (locK β α) (hloc β α))
    (h3 : ∀ α β γ, subalgAway (S α) (locK α β * locK α γ)
        ((S α).mul_mem (hloc α β) (hloc α γ)) =
      subalgAway (S β) (locK β γ * locK β α)
        ((S β).mul_mem (hloc β γ) (hloc β α))) :
    IsIntegral (mkSubalgGlue S hloc h2 h3).glued := by
  let D := mkSubalgGlue S hloc h2 h3
  have hRed : IsReduced D.glued := by
    have _ : ∀ x : D.glued, _root_.IsReduced (D.glued.presheaf.stalk x) := fun x => by
      obtain ⟨α, p, rfl⟩ := D.ι_jointly_surjective x
      have _ : IsOpenImmersion (D.ι α) := D.ι_isOpenImmersion α
      have _ : IsReduced (D.U α) := inferInstanceAs (IsReduced (specOf (S α)))
      exact isReduced_of_injective ((D.ι α).stalkMap p).hom
        ((ConcreteCategory.isIso_iff_bijective ((D.ι α).stalkMap p)).mp inferInstance).1
    exact isReduced_of_isReduced_stalk D.glued
  let botPt : ∀ α : Idx, D.U α := fun α => (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (S α))
  have hbot_eq : ∀ α : Idx, D.ι α (botPt α) = D.ι none (botPt none) := fun α => by
    let q : D.V (none, α) :=
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (subalgAway (S none) (locK none α) (hloc none α)))
    have hq1 : D.f none α q = botPt none :=
      PrimeSpectrum.ext (Ideal.ext fun x =>
        ⟨fun h => by
          have h0 : (Subalgebra.inclusion (le_subalgAway (S none) (hloc none α)) x : K) = 0 :=
            congr_arg Subtype.val (show Subalgebra.inclusion _ x = 0 from h)
          exact Ideal.mem_bot.mpr (Subtype.ext h0),
         fun h => by rw [Ideal.mem_bot.mp h]; exact Ideal.zero_mem _⟩)
    have hq2 : (D.t none α ≫ D.f α none) q = botPt α := by
      have hle' := (le_subalgAway (S α) (hloc α none)).trans (h2 none α).ge
      have htf : D.t none α ≫ D.f α none = specIncl hle' := specIncl_comp _ _
      rw [htf]
      exact PrimeSpectrum.ext (Ideal.ext fun x =>
        ⟨fun h => by
          have h0 : (Subalgebra.inclusion hle' x : K) = 0 :=
            congr_arg Subtype.val (show Subalgebra.inclusion hle' x = 0 from h)
          exact Ideal.mem_bot.mpr (Subtype.ext h0),
         fun h => by rw [Ideal.mem_bot.mp h]; exact Ideal.zero_mem _⟩)
    have hgc : (D.t none α ≫ D.f α none ≫ D.ι α) q = (D.f none α ≫ D.ι none) q :=
      congr_arg (fun g : D.V (none, α) ⟶ D.glued => g q) (D.glue_condition none α)
    rw [← Category.assoc] at hgc
    change D.ι α ((D.t none α ≫ D.f α none) q) = D.ι none (D.f none α q) at hgc
    rw [hq1, hq2] at hgc; exact hgc
  have hbot_mem : ∀ {W : Set D.glued}, IsOpen W → W.Nonempty → D.ι none (botPt none) ∈ W := by
    rintro W hW ⟨x, hx⟩
    obtain ⟨α, p, rfl⟩ := D.ι_jointly_surjective x
    have hWα : IsOpen (D.ι α ⁻¹' W) := hW.preimage (D.ι α).continuous
    have hne : (D.ι α ⁻¹' W).Nonempty := ⟨p, hx⟩
    have hd : Dense ({botPt α} : Set (D.U α)) := by
      intro y
      rw [mem_closure_iff]
      intro V hV hyV
      have h0 : botPt α ∈ V := by
        obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hyr, hrV⟩ :=
          TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
            PrimeSpectrum.isBasis_basic_opens hyV hV
        apply hrV
        change r ∉ (⊥ : Ideal (S α))
        intro hr0; exact hyr (Ideal.mem_bot.mp hr0 ▸ y.asIdeal.zero_mem)
      exact ⟨botPt α, h0, rfl⟩
    obtain ⟨_, hmem, rfl⟩ := hd.inter_open_nonempty _ hWα hne
    rw [← hbot_eq α]; exact hmem
  have hIrr : IrreducibleSpace D.glued :=
    { isPreirreducible_univ := fun U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ =>
        ⟨D.ι none (botPt none), trivial, hbot_mem hU₁ ⟨x₁, hx₁⟩, hbot_mem hU₂ ⟨x₂, hx₂⟩⟩
      toNonempty := ⟨D.ι none (botPt none)⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced D.glued

end SubalgGlue

noncomputable abbrev glueX : Scheme.GlueData.{0} :=
  mkSubalgGlue CX locK_mem_CX CX2_symm CX3_cyc

noncomputable abbrev glueY : Scheme.GlueData.{0} :=
  mkSubalgGlue CY locK_mem_CY CY2_symm CY3_cyc

noncomputable abbrev Xvar : Scheme.{0} := glueX.glued
noncomputable abbrev Yvar : Scheme.{0} := glueY.glued

instance instIsIntegralX : IsIntegral Xvar :=
  isIntegral_mkSubalgGlue CX locK_mem_CX CX2_symm CX3_cyc

instance instIsIntegralY : IsIntegral Yvar :=
  isIntegral_mkSubalgGlue CY locK_mem_CY CY2_symm CY3_cyc

instance instOpenImmGlueX (α : Idx) : IsOpenImmersion (glueX.ι α) :=
  Scheme.GlueData.ι_isOpenImmersion glueX α

instance instOpenImmGlueY (α : Idx) : IsOpenImmersion (glueY.ι α) :=
  Scheme.GlueData.ι_isOpenImmersion glueY α

instance instAffineGlueXU (α : Idx) : IsAffine (glueX.U α) :=
  inferInstanceAs (IsAffine (specOf (CX α)))

instance instAffineGlueYU (α : Idx) : IsAffine (glueY.U α) :=
  inferInstanceAs (IsAffine (specOf (CY α)))

noncomputable def pXChart (α : Idx) : glueX.U α ⟶ specOf ℂ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (CX α)))

noncomputable def pX : Xvar ⟶ specOf ℂ :=
  glueX.openCover.glueMorphisms pXChart fun α β => by
    change pullback.fst (glueX.ι α) (glueX.ι β) ≫ pXChart α =
        pullback.snd (glueX.ι α) (glueX.ι β) ≫ pXChart β
    let e : pullback (glueX.ι α) (glueX.ι β) ≅ glueX.V (α, β) :=
      limit.isoLimitCone ⟨_, glueX.vPullbackConeIsLimit α β⟩
    rw [← cancel_epi e.inv]
    have hfst : e.inv ≫ pullback.fst (glueX.ι α) (glueX.ι β) = glueX.f α β :=
      limit.isoLimitCone_inv_π ⟨_, glueX.vPullbackConeIsLimit α β⟩ WalkingCospan.left
    have hsnd : e.inv ≫ pullback.snd (glueX.ι α) (glueX.ι β) =
        glueX.t α β ≫ glueX.f β α :=
      limit.isoLimitCone_inv_π ⟨_, glueX.vPullbackConeIsLimit α β⟩ WalkingCospan.right
    simp only [← Category.assoc, hfst, hsnd]
    dsimp only [glueX, mkSubalgGlue, pXChart, specIncl]
    simp only [← Spec.map_comp]
    congr 1

lemma ι_pX (α : Idx) : glueX.ι α ≫ pX = pXChart α :=
  glueX.openCover.ι_glueMorphisms pXChart _ α

instance instLocallyOfFiniteType_pX : LocallyOfFiniteType pX := by
  have _ : ∀ i : glueX.openCover.I₀, IsAffine (glueX.openCover.X i) := fun i =>
    instAffineGlueXU i
  refine HasRingHomProperty.of_source_openCover
    (P := @AlgebraicGeometry.LocallyOfFiniteType) glueX.openCover fun α => ?_
  have hft : LocallyOfFiniteType (glueX.openCover.f α ≫ pX) := by
    change LocallyOfFiniteType (glueX.ι α ≫ pX)
    rw [ι_pX α]
    exact (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (CX_finiteType α))
  exact HasRingHomProperty.appTop @AlgebraicGeometry.LocallyOfFiniteType _ hft

instance instCompactSpaceX : CompactSpace Xvar := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set Xvar) = ⋃ α : Idx, Set.range (glueX.ι α) :=
    Set.ext fun x => ⟨fun _ => by
      obtain ⟨α, y, rfl⟩ := glueX.ι_jointly_surjective x
      exact Set.mem_iUnion.mpr ⟨α, y, rfl⟩, fun _ => trivial⟩
  rw [huniv]
  exact isCompact_iUnion fun α => by
    have _ : CompactSpace (glueX.U α) := PrimeSpectrum.compactSpace
    exact isCompact_range (glueX.ι α).continuous

instance instQuasiCompact_pX : QuasiCompact pX :=
  ⟨fun U _ _ => by
    by_cases hne : U.Nonempty
    · obtain ⟨z, hz⟩ := hne
      have htop : pX ⁻¹' U = Set.univ :=
        Set.eq_univ_of_forall fun x => by
          have he : pX x = z := Subsingleton.elim (pX x) z
          change pX x ∈ U; rw [he]; exact hz
      rw [htop]; exact isCompact_univ
    · have hemp : pX ⁻¹' U = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hne ⟨pX x, hx⟩
      rw [hemp]; exact isCompact_empty⟩

lemma isPullback_diag_chart (α β : Idx) :
    let m : pullback (pXChart α) (pXChart β) ⟶ pullback pX pX :=
      pullback.map (pXChart α) (pXChart β) pX pX (glueX.ι α) (glueX.ι β) (𝟙 _)
        (by rw [Category.comp_id]; exact (ι_pX α).symm)
        (by rw [Category.comp_id]; exact (ι_pX β).symm)
    let d : glueX.V (α, β) ⟶ pullback (pXChart α) (pXChart β) :=
      pullback.lift (glueX.f α β) (glueX.t α β ≫ glueX.f β α) (by
        dsimp only [glueX, mkSubalgGlue, pXChart, specIncl]
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]; congr 1)
    IsPullback (glueX.f α β ≫ glueX.ι α) d (pullback.diagonal pX) m := by
  intro m d
  have hcomm : (glueX.f α β ≫ glueX.ι α) ≫ pullback.diagonal pX = d ≫ m := by
    apply pullback.hom_ext
    · simp only [d, m, Category.assoc, Category.comp_id, pullback.diagonal_fst,
        pullback.lift_fst, pullback.lift_fst_assoc]
    · simp only [d, m, Category.assoc, pullback.diagonal_snd, pullback.lift_snd,
        pullback.lift_snd_assoc]
      exact (glueX.glue_condition α β).symm
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk hcomm (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s l hl₁ hl₂ => ?_)⟩⟩
  · refine (glueX.vPullbackConeIsLimit α β).lift (PullbackCone.mk
      (s.snd ≫ pullback.fst _ _) (s.snd ≫ pullback.snd _ _) ?_)
    have h1 := s.condition =≫ pullback.fst pX pX
    have h2 := s.condition =≫ pullback.snd pX pX
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, m,
      pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact h1.symm.trans h2
  · have h1 := s.condition =≫ pullback.fst pX pX
    have h2 := s.condition =≫ pullback.snd pX pX
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, m,
      pullback.lift_fst, pullback.lift_snd] at h1 h2
    let c := PullbackCone.mk (s.snd ≫ pullback.fst (pXChart α) (pXChart β))
      (s.snd ≫ pullback.snd (pXChart α) (pXChart β)) (h1.symm.trans h2)
    have hfac : (glueX.vPullbackConeIsLimit α β).lift c ≫ glueX.f α β =
        s.snd ≫ pullback.fst (pXChart α) (pXChart β) :=
      (glueX.vPullbackConeIsLimit α β).fac c WalkingCospan.left
    exact (Category.assoc _ _ _).symm.trans ((hfac =≫ glueX.ι α).trans h1.symm)
  · apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((glueX.vPullbackConeIsLimit α β).fac _ WalkingCospan.left))
    · exact (Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((glueX.vPullbackConeIsLimit α β).fac _ WalkingCospan.right))
  · have h1c := s.condition =≫ pullback.fst pX pX
    have h2c := s.condition =≫ pullback.snd pX pX
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, m,
      pullback.lift_fst, pullback.lift_snd] at h1c h2c
    let c := PullbackCone.mk (s.snd ≫ pullback.fst (pXChart α) (pXChart β))
      (s.snd ≫ pullback.snd (pXChart α) (pXChart β)) (h1c.symm.trans h2c)
    refine PullbackCone.IsLimit.hom_ext (glueX.vPullbackConeIsLimit α β) ?_ ?_
    · have h1 : l ≫ glueX.f α β = s.snd ≫ pullback.fst (pXChart α) (pXChart β) := by
        have h := hl₂ =≫ pullback.fst (pXChart α) (pXChart β)
        exact ((congr_arg (l ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
          (Category.assoc _ _ _).symm).trans h
      have h2 : (glueX.vPullbackConeIsLimit α β).lift c ≫ glueX.f α β =
          s.snd ≫ pullback.fst (pXChart α) (pXChart β) :=
        (glueX.vPullbackConeIsLimit α β).fac c WalkingCospan.left
      exact h1.trans h2.symm
    · have h1 : l ≫ glueX.t α β ≫ glueX.f β α =
          s.snd ≫ pullback.snd (pXChart α) (pXChart β) := by
        have h := hl₂ =≫ pullback.snd (pXChart α) (pXChart β)
        exact ((congr_arg (l ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
          (Category.assoc _ _ _).symm).trans h
      have h2 : (glueX.vPullbackConeIsLimit α β).lift c ≫ glueX.t α β ≫ glueX.f β α =
          s.snd ≫ pullback.snd (pXChart α) (pXChart β) :=
        (glueX.vPullbackConeIsLimit α β).fac c WalkingCospan.right
      exact h1.trans h2.symm

instance instIsSeparated_pX : IsSeparated pX := by
  rw [isSeparated_iff]
  let cov := Scheme.Pullback.openCoverOfLeftRight glueX.openCover glueX.openCover pX pX
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) cov]
  rintro ⟨α, β⟩
  let eq1 : glueX.ι α ≫ pX = pXChart α := ι_pX α
  let eq2 : glueX.ι β ≫ pX = pXChart β := ι_pX β
  let cIso : pullback (glueX.ι α ≫ pX) (glueX.ι β ≫ pX) ≅ pullback (pXChart α) (pXChart β) :=
    pullback.congrHom eq1 eq2
  let m : pullback (pXChart α) (pXChart β) ⟶ pullback pX pX :=
    pullback.map (pXChart α) (pXChart β) pX pX (glueX.ι α) (glueX.ι β) (𝟙 _)
      (by rw [Category.comp_id]; exact (ι_pX α).symm)
      (by rw [Category.comp_id]; exact (ι_pX β).symm)
  have hcov : cov.f (α, β) = cIso.hom ≫ m := by
    apply pullback.hom_ext
    · have hl : cov.f (α, β) ≫ pullback.fst pX pX =
          pullback.fst (glueX.ι α ≫ pX) (glueX.ι β ≫ pX) ≫ glueX.ι α :=
        pullback.lift_fst _ _ _
      have hr : (cIso.hom ≫ m) ≫ pullback.fst pX pX =
          pullback.fst (glueX.ι α ≫ pX) (glueX.ι β ≫ pX) ≫ glueX.ι α := by
        rw [Category.assoc, show m ≫ pullback.fst pX pX =
              pullback.fst (pXChart α) (pXChart β) ≫ glueX.ι α from pullback.lift_fst _ _ _,
          ← Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
      exact hl.trans hr.symm
    · have hl : cov.f (α, β) ≫ pullback.snd pX pX =
          pullback.snd (glueX.ι α ≫ pX) (glueX.ι β ≫ pX) ≫ glueX.ι β :=
        pullback.lift_snd _ _ _
      have hr : (cIso.hom ≫ m) ≫ pullback.snd pX pX =
          pullback.snd (glueX.ι α ≫ pX) (glueX.ι β ≫ pX) ≫ glueX.ι β := by
        rw [Category.assoc, show m ≫ pullback.snd pX pX =
              pullback.snd (pXChart α) (pXChart β) ≫ glueX.ι β from pullback.lift_snd _ _ _,
          ← Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
      exact hl.trans hr.symm
  let d : glueX.V (α, β) ⟶ pullback (pXChart α) (pXChart β) :=
    pullback.lift (glueX.f α β) (glueX.t α β ≫ glueX.f β α) (by
      dsimp only [glueX, mkSubalgGlue, pXChart, specIncl]
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]; congr 1)
  have hd_closed : IsClosedImmersion d := by
    let S2 := subalgAway (CX α) (locK α β) (locK_mem_CX α β)
    let hL : CX α ≤ S2 := le_subalgAway _ _
    let hR : CX β ≤ S2 := (le_subalgAway (CX β) (locK_mem_CX β α)).trans (CX2_symm α β).symm.le
    let μ : (CX α ⊗[ℂ] CX β) →ₐ[ℂ] S2 :=
      Algebra.TensorProduct.productMap (Subalgebra.inclusion hL) (Subalgebra.inclusion hR)
    have hμ_surj : Function.Surjective μ.toRingHom := CX_prod_surj α β
    let φμ : CommRingCat.of (CX α ⊗[ℂ] CX β) ⟶ CommRingCat.of S2 :=
      CommRingCat.ofHom μ.toRingHom
    have hdeq : d = Spec.map φμ ≫ (pullbackSpecIso ℂ (CX α) (CX β)).inv := by
      apply pullback.hom_ext
      · refine (pullback.lift_fst _ _ _).trans ?_
        refine Eq.trans ?_ ((congr_arg (Spec.map φμ ≫ ·)
          (pullbackSpecIso_inv_fst ℂ (CX α) (CX β))).symm.trans (Category.assoc _ _ _).symm)
        refine Eq.trans ?_ (Spec.map_comp _ _)
        change Spec.map _ = Spec.map _
        congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (mul_one _).symm)
      · refine (pullback.lift_snd _ _ _).trans ?_
        refine Eq.trans ?_ ((congr_arg (Spec.map φμ ≫ ·)
          (pullbackSpecIso_inv_snd ℂ (CX α) (CX β))).symm.trans (Category.assoc _ _ _).symm)
        refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
        congr 1; exact CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext (one_mul _).symm)
    have _ : IsClosedImmersion (Spec.map φμ) :=
      IsClosedImmersion.spec_of_surjective φμ hμ_surj
    rw [hdeq]
    exact IsClosedImmersion.comp (Spec.map φμ) (pullbackSpecIso ℂ (CX α) (CX β)).inv
  change IsClosedImmersion (pullback.snd (pullback.diagonal pX) (cov.f (α, β)))
  have h1 : IsPullback (glueX.f α β ≫ glueX.ι α) d (pullback.diagonal pX) m :=
    isPullback_diag_chart α β
  have _ : IsClosedImmersion (pullback.snd (pullback.diagonal pX) m) := by
    let eIso : pullback (pullback.diagonal pX) m ≅ glueX.V (α, β) := h1.isoPullback.symm
    have heq : pullback.snd (pullback.diagonal pX) m = eIso.hom ≫ d := by
      rw [← cancel_epi eIso.inv, Iso.inv_hom_id_assoc]; exact h1.isoPullback_hom_snd
    rw [heq]; infer_instance
  let pHom : pullback (pullback.diagonal pX) (cov.f (α, β)) ⟶
      pullback (pullback.diagonal pX) m :=
    pullback.map (pullback.diagonal pX) (cov.f (α, β)) (pullback.diagonal pX) m
      (𝟙 _) cIso.hom (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
      (by rw [Category.comp_id]; exact hcov)
  let pInv : pullback (pullback.diagonal pX) m ⟶
      pullback (pullback.diagonal pX) (cov.f (α, β)) :=
    pullback.map (pullback.diagonal pX) m (pullback.diagonal pX) (cov.f (α, β))
      (𝟙 _) cIso.inv (𝟙 _) (by rw [Category.comp_id, Category.id_comp])
      (by rw [Category.comp_id, hcov]; exact (Iso.inv_hom_id_assoc cIso m).symm)
  let pIso : pullback (pullback.diagonal pX) (cov.f (α, β)) ≅
      pullback (pullback.diagonal pX) m :=
    { hom := pHom
      inv := pInv
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.comp_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd]
          refine ((Category.assoc _ _ _).symm.trans
            (congr_arg (· ≫ cIso.inv) (pullback.lift_snd _ _ _))).trans ?_
          exact ((Category.assoc _ _ _).trans
            ((congr_arg _ cIso.hom_inv_id).trans (Category.comp_id _))).trans
            (Category.id_comp _).symm
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            Category.comp_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd]
          refine ((Category.assoc _ _ _).symm.trans
            (congr_arg (· ≫ cIso.hom) (pullback.lift_snd _ _ _))).trans ?_
          exact ((Category.assoc _ _ _).trans
            ((congr_arg _ cIso.inv_hom_id).trans (Category.comp_id _))).trans
            (Category.id_comp _).symm }
  have hsnd : pullback.snd (pullback.diagonal pX) (cov.f (α, β)) =
      pIso.hom ≫ pullback.snd (pullback.diagonal pX) m ≫ cIso.inv :=
    (((Category.assoc _ _ _).trans
      ((congr_arg _ cIso.hom_inv_id).trans (Category.comp_id _))).symm.trans
      (congr_arg (· ≫ cIso.inv) (pullback.lift_snd _ _ _).symm)).trans
      (Category.assoc _ _ _)
  have _ : IsIso pIso.hom := Iso.isIso_hom pIso
  rw [hsnd]
  exact (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.IsClosedImmersion
    pIso.hom (pullback.snd (pullback.diagonal pX) m ≫ cIso.inv)).mpr
    (IsClosedImmersion.comp (pullback.snd (pullback.diagonal pX) m) cIso.inv)

/-! #### The concrete normalization morphism `πYX : Yvar ⟶ Xvar` and `f.normalization ≅ Yvar` -/

lemma subalgGlue_comp_eq (D : Scheme.GlueData.{0}) (α β : D.J) {W : Scheme.{0}}
    (g : W ⟶ D.V (α, β)) :
    (g ≫ D.f α β) ≫ D.ι α = (g ≫ D.t α β ≫ D.f β α) ≫ D.ι β := by
  simp only [Category.assoc, D.glue_condition α β]

noncomputable def πChart (α : Idx) : glueY.U α ⟶ glueX.U α :=
  specIncl (CX_le_CY α)

noncomputable def πYX : Yvar ⟶ Xvar :=
  glueY.openCover.glueMorphisms (fun α => πChart α ≫ glueX.ι α) fun α β => by
    change pullback.fst (glueY.ι α) (glueY.ι β) ≫ _ =
      pullback.snd (glueY.ι α) (glueY.ι β) ≫ _
    let e : pullback (glueY.ι α) (glueY.ι β) ≅ glueY.V (α, β) :=
      limit.isoLimitCone ⟨_, glueY.vPullbackConeIsLimit α β⟩
    rw [← cancel_epi e.inv]
    have hfst : e.inv ≫ pullback.fst (glueY.ι α) (glueY.ι β) = glueY.f α β :=
      limit.isoLimitCone_inv_π ⟨_, glueY.vPullbackConeIsLimit α β⟩ WalkingCospan.left
    have hsnd : e.inv ≫ pullback.snd (glueY.ι α) (glueY.ι β) =
        glueY.t α β ≫ glueY.f β α :=
      limit.isoLimitCone_inv_π ⟨_, glueY.vPullbackConeIsLimit α β⟩ WalkingCospan.right
    have el : e.inv ≫ pullback.fst (glueY.ι α) (glueY.ι β) ≫ πChart α ≫ glueX.ι α =
        (glueY.f α β ≫ πChart α) ≫ glueX.ι α := by
      calc e.inv ≫ pullback.fst (glueY.ι α) (glueY.ι β) ≫ πChart α ≫ glueX.ι α
          = (e.inv ≫ pullback.fst (glueY.ι α) (glueY.ι β)) ≫ πChart α ≫ glueX.ι α :=
            (Category.assoc _ _ _).symm
        _ = glueY.f α β ≫ πChart α ≫ glueX.ι α := by rw [hfst]
        _ = (glueY.f α β ≫ πChart α) ≫ glueX.ι α := (Category.assoc _ _ _).symm
    have er : e.inv ≫ pullback.snd (glueY.ι α) (glueY.ι β) ≫ πChart β ≫ glueX.ι β =
        ((glueY.t α β ≫ glueY.f β α) ≫ πChart β) ≫ glueX.ι β := by
      calc e.inv ≫ pullback.snd (glueY.ι α) (glueY.ι β) ≫ πChart β ≫ glueX.ι β
          = (e.inv ≫ pullback.snd (glueY.ι α) (glueY.ι β)) ≫ πChart β ≫ glueX.ι β :=
            (Category.assoc _ _ _).symm
        _ = (glueY.t α β ≫ glueY.f β α) ≫ πChart β ≫ glueX.ι β := by rw [hsnd]
        _ = ((glueY.t α β ≫ glueY.f β α) ≫ πChart β) ≫ glueX.ι β := (Category.assoc _ _ _).symm
    refine el.trans (Eq.trans ?_ er.symm)
    let h2le : subalgAway (CX α) (locK α β) (locK_mem_CX α β) ≤
        subalgAway (CY α) (locK α β) (locK_mem_CY α β) :=
      subalgAway_le (locK_ne_zero α β) ((CX_le_CY α).trans (le_subalgAway _ _))
        (inv_mem_subalgAway _ _ (locK_ne_zero α β))
    have hL : glueY.f α β ≫ πChart α = specIncl h2le ≫ glueX.f α β := by
      dsimp only [glueY, glueX, mkSubalgGlue, πChart]; simp only [specIncl_comp]
    have hR : (glueY.t α β ≫ glueY.f β α) ≫ πChart β =
        specIncl h2le ≫ glueX.t α β ≫ glueX.f β α := by
      refine (Category.assoc _ _ _).trans ?_
      change specIncl _ ≫ specIncl _ ≫ specIncl _ = specIncl _ ≫ specIncl _ ≫ specIncl _
      rw [specIncl_comp, specIncl_comp, specIncl_comp, specIncl_comp]
    rw [hL, hR]
    exact subalgGlue_comp_eq glueX α β (specIncl h2le)

lemma ι_πYX (α : Idx) : glueY.ι α ≫ πYX = πChart α ≫ glueX.ι α :=
  glueY.openCover.ι_glueMorphisms _ _ α

lemma πYX_preimage (α : Idx) : πYX ⁻¹ᵁ (glueX.ι α).opensRange = (glueY.ι α).opensRange := by
  ext y
  change πYX y ∈ Set.range (glueX.ι α) ↔ y ∈ Set.range (glueY.ι α)
  constructor
  · intro hy
    obtain ⟨β, q, rfl⟩ := glueY.ι_jointly_surjective y
    have hπ : πYX (glueY.ι β q) = glueX.ι β (πChart β q) :=
      congr_arg (fun g : glueY.U β ⟶ Xvar => g q) (ι_πYX β)
    rw [hπ] at hy
    rcases hy with ⟨p, hp⟩
    obtain ⟨v, hv₁, -⟩ : ∃ v : glueX.V (β, α), glueX.f β α v = πChart β q ∧
        (glueX.t β α ≫ glueX.f α β) v = p :=
      (Scheme.GlueData.ι_eq_iff glueX β α (πChart β q) p).mp hp.symm
    have hmem : πChart β q ∈
        Set.range (specIncl (le_subalgAway (CX β) (locK_mem_CX β α))) := ⟨v, hv₁⟩
    rw [range_specIncl_away (CX β) (locK_mem_CX β α) (locK_ne_zero β α)] at hmem
    have hnot : (⟨locK β α, locK_mem_CY β α⟩ : CY β) ∉ q.asIdeal := hmem
    have hmemY : q ∈ Set.range (specIncl (le_subalgAway (CY β) (locK_mem_CY β α))) := by
      rw [range_specIncl_away (CY β) (locK_mem_CY β α) (locK_ne_zero β α)]
      exact hnot
    rcases hmemY with ⟨w, rfl⟩
    refine ⟨(glueY.t β α ≫ glueY.f α β) w, ?_⟩
    exact congr_arg (fun g : glueY.V (β, α) ⟶ Yvar => g w) (glueY.glue_condition β α)
  · rintro ⟨q, rfl⟩
    exact ⟨πChart α q, (congr_arg (fun g : glueY.U α ⟶ Xvar => g q) (ι_πYX α)).symm⟩

lemma isPullback_πYX_chart (α : Idx) :
    IsPullback (glueY.ι α) (πChart α) πYX (glueX.ι α) := by
  refine ⟨⟨ι_πYX α⟩, ⟨PullbackCone.IsLimit.mk (ι_πYX α) (fun s => ?_) (fun s => ?_)
    (fun s => ?_) (fun s l hl₁ _ => ?_)⟩⟩
  · refine IsOpenImmersion.lift (glueY.ι α) s.fst ?_
    rintro _ ⟨t, rfl⟩
    change s.fst t ∈ (glueY.ι α).opensRange
    rw [← πYX_preimage α]
    change (s.fst ≫ πYX) t ∈ Set.range (glueX.ι α)
    rw [s.condition]; exact ⟨s.snd t, rfl⟩
  · exact IsOpenImmersion.lift_fac _ _ _
  · rw [← cancel_mono (glueX.ι α), Category.assoc, ← ι_πYX α, ← Category.assoc]
    exact ((IsOpenImmersion.lift_fac (glueY.ι α) s.fst _) =≫ πYX).trans s.condition
  · rw [← cancel_mono (glueY.ι α), hl₁]
    exact (IsOpenImmersion.lift_fac (glueY.ι α) s.fst _).symm

instance instIsIntegralHom_πYX : IsIntegralHom πYX := by
  have _ : ∀ i : glueX.openCover.I₀, IsAffine (glueX.openCover.X i) := fun i =>
    instAffineGlueXU i
  refine @HasAffineProperty.of_openCover @AlgebraicGeometry.IsIntegralHom _
    IsIntegralHom.hasAffineProperty _ _ πYX glueX.openCover _ fun α => ?_
  have hInt : IsIntegralHom (glueX.openCover.pullbackHom πYX α) := by
    change IsIntegralHom (pullback.snd πYX (glueX.ι α))
    let e : pullback πYX (glueX.ι α) ≅ glueY.U α := (isPullback_πYX_chart α).isoPullback.symm
    have heq : pullback.snd πYX (glueX.ι α) = e.hom ≫ πChart α := by
      rw [← cancel_epi e.inv, Iso.inv_hom_id_assoc]
      exact (isPullback_πYX_chart α).isoPullback_hom_snd
    have _ : IsIntegralHom (πChart α) :=
      IsIntegralHom.SpecMap_iff.mpr (CY_isIntegral_over_CX α)
    have _ : IsIntegralHom e.hom := inferInstance
    rw [heq]; infer_instance
  exact (@HasAffineProperty.iff_of_isAffine @AlgebraicGeometry.IsIntegralHom _
    IsIntegralHom.hasAffineProperty _ _ _ _).mp hInt

lemma appLE_congr_eq {S T : Scheme.{0}} {g₁ g₂ : S ⟶ T} (hg : g₁ = g₂) (U : T.Opens)
    {V₁ V₂ : S.Opens} (hV : V₁ = V₂) (e₁ : V₁ ≤ g₁ ⁻¹ᵁ U) (e₂ : V₂ ≤ g₂ ⁻¹ᵁ U) :
    g₁.appLE U V₁ e₁ = g₂.appLE U V₂ e₂ ≫ S.presheaf.map (eqToHom hV).op := by
  subst hg hV; simp

lemma opens_comp_appLE {W Z : Scheme.{0}} (V : Z.Opens) (j : W ⟶ V.toScheme)
    (e : (⊤ : W.Opens) ≤ (j ≫ V.ι) ⁻¹ᵁ V) :
    (j ≫ V.ι).appLE V ⊤ e = V.topIso.inv ≫ j.appTop := by
  have hleV : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := fun y _ => y.2
  have ht1 : V.topIso.inv = V.ι.appLE V ⊤ hleV := by
    have h1 : V.ι.appLE V ⊤ hleV = V.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      exact congrArg Z.presheaf.map (Subsingleton.elim _ _)
    exact h1.symm
  have ht2 : j.appTop = j.appLE ⊤ ⊤ (fun _ _ => Set.mem_univ _) := by
    have hp : j ⁻¹ᵁ (⊤ : V.toScheme.Opens) = ⊤ := top_unique fun _ _ => Set.mem_univ _
    exact (Scheme.Hom.app_eq_appLE (f := j) (U := ⊤)).trans
      ((appLE_congr_eq rfl ⊤ hp _ (fun _ _ => Set.mem_univ _)).trans
        (j.appLE_map (fun _ _ => Set.mem_univ _) _))
  rw [ht1, ht2]
  exact (Scheme.Hom.appLE_comp_appLE j V.ι V ⊤ ⊤ hleV (fun _ _ => Set.mem_univ _)).symm

lemma morphismRestrict_appTop_eq {S T : Scheme.{0}} (g : S ⟶ T) (V : T.Opens)
    (W' : S.Opens) (hW : g ⁻¹ᵁ V = W') :
    (g ∣_ V).appTop = V.topIso.hom ≫ g.appLE V W' hW.ge ≫
      S.presheaf.map (eqToHom hW).op ≫ (g ⁻¹ᵁ V).topIso.inv := by
  subst hW
  have hpre : (g ∣_ V) ⁻¹ᵁ (⊤ : V.toScheme.Opens) = ⊤ :=
    top_unique fun _ _ => Set.mem_univ _
  have hle2 : (g ⁻¹ᵁ V).ι ''ᵁ ⊤ ≤ g ⁻¹ᵁ (V.ι ''ᵁ ⊤) := by
    rintro x ⟨y, -, rfl⟩
    have hy : g ((g ⁻¹ᵁ V).ι y) ∈ V := y.2
    exact ⟨⟨g ((g ⁻¹ᵁ V).ι y), hy⟩, Set.mem_univ _, rfl⟩
  have hle1 : (g ⁻¹ᵁ V).ι ''ᵁ ((g ∣_ V) ⁻¹ᵁ ⊤) ≤ g ⁻¹ᵁ (V.ι ''ᵁ ⊤) := by
    rw [hpre]; exact hle2
  have h1 : (g ∣_ V).appTop = g.appLE (V.ι ''ᵁ ⊤) ((g ⁻¹ᵁ V).ι ''ᵁ ((g ∣_ V) ⁻¹ᵁ ⊤)) hle1 := by
    refine (morphismRestrict_appTop g V).trans ?_
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
  have h2 : V.topIso.hom ≫ g.appLE V (g ⁻¹ᵁ V) le_rfl ≫
      S.presheaf.map (eqToHom rfl).op ≫ (g ⁻¹ᵁ V).topIso.inv =
      g.appLE (V.ι ''ᵁ ⊤) ((g ⁻¹ᵁ V).ι ''ᵁ ⊤) hle2 := by
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hA : g.appLE V (g ⁻¹ᵁ V) le_rfl ≫ (g ⁻¹ᵁ V).topIso.inv =
        g.appLE V ((g ⁻¹ᵁ V).ι ''ᵁ ⊤) (fun x ⟨y, _, hy⟩ => hy ▸ y.2) :=
      (congr_arg _ (Scheme.Opens.topIso_inv (g ⁻¹ᵁ V))).trans (Scheme.Hom.appLE_map _ _ _)
    rw [hA, Scheme.Opens.topIso_hom]
    exact Scheme.Hom.map_appLE _ _ _
  have h12 : g.appLE (V.ι ''ᵁ ⊤) ((g ⁻¹ᵁ V).ι ''ᵁ ((g ∣_ V) ⁻¹ᵁ ⊤)) hle1 =
      g.appLE (V.ι ''ᵁ ⊤) ((g ⁻¹ᵁ V).ι ''ᵁ ⊤) hle2 :=
    (appLE_congr_eq rfl (V.ι ''ᵁ ⊤) (congr_arg ((g ⁻¹ᵁ V).ι ''ᵁ ·) hpre) hle1 hle2).trans
      (Scheme.Hom.appLE_map _ _ _)
  exact h1.trans (h12.trans h2.symm)

lemma chart_comp_app {A : Type} [CommRing A] {B : CommRingCat.{0}} {Z : Scheme.{0}}
    (ρ : CommRingCat.of A ⟶ B) (ι : specOf A ⟶ Z) [IsOpenImmersion ι]
    (U : Z.Opens) (hU : U = ι.opensRange) (g : Spec B ⟶ Z) (hg : g = Spec.map ρ ≫ ι)
    (W : (Spec B).Opens) (hW : W = ⊤) (e : W ≤ g ⁻¹ᵁ U) :
    ((Scheme.ΓSpecIso (CommRingCat.of A)).symm ≪≫ (ι.appIso ⊤).symm ≪≫
        Z.presheaf.mapIso (eqToIso (by simp [hU])).op).hom ≫
      g.appLE U W e ≫
      ((Spec B).presheaf.mapIso (eqToIso hW).op.symm ≪≫ Scheme.ΓSpecIso B).hom = ρ := by
  subst hU hW hg
  have hmem : (⊤ : (Spec B).Opens) ≤ (Spec.map ρ ≫ ι) ⁻¹ᵁ (ι ''ᵁ ⊤) := fun x _ =>
    ⟨Spec.map ρ x, Set.mem_univ _, rfl⟩
  have hc : (ι.appIso ⊤).inv ≫ (Spec.map ρ ≫ ι).appLE (ι ''ᵁ ⊤) ⊤ hmem =
      (Spec.map ρ).appTop := by
    rw [← cancel_epi (ι.appIso ⊤).hom, Iso.hom_inv_id_assoc, Scheme.Hom.appIso_hom']
    change _ = _ ≫ (Spec.map ρ).app ⊤
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have hpre : Spec.map ρ ⁻¹ᵁ (⊤ : (specOf A).Opens) = ⊤ :=
      top_unique fun _ _ => Set.mem_univ _
    exact (appLE_congr_eq rfl (ι ''ᵁ ⊤) hpre.symm hmem (hpre.le.trans hmem)).trans
      ((Spec.map ρ ≫ ι).appLE_map (hpre.le.trans hmem) _)
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  have heq : Z.presheaf.map (eqToIso (by simp)).op.hom ≫
      (Spec.map ρ ≫ ι).appLE ι.opensRange ⊤ e ≫
      ((Spec B).presheaf.map (eqToIso rfl).op.inv ≫ (Scheme.ΓSpecIso B).hom) =
      (Spec.map ρ ≫ ι).appLE (ι ''ᵁ ⊤) ⊤ hmem ≫ (Scheme.ΓSpecIso B).hom := by
    rw [← Category.assoc ((Spec.map ρ ≫ ι).appLE _ _ _), Scheme.Hom.appLE_map,
      ← Category.assoc (Z.presheaf.map _), Scheme.Hom.map_appLE]
  rw [heq, ← Category.assoc (ι.appIso ⊤).inv, hc, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma normalization_iso_Yvar :
    ∃ e : (Xvar.fromSpecStalk (genericPoint Xvar)).normalization ≅ Yvar,
      e.hom ≫ πYX = (Xvar.fromSpecStalk (genericPoint Xvar)).fromNormalization := by
  let f := Xvar.fromSpecStalk (genericPoint Xvar)
  let U : Idx → Xvar.Opens := fun α => (glueX.ι α).opensRange
  have hU_aff : ∀ α : Idx, IsAffineOpen (U α) := fun α =>
    isAffineOpen_opensRange (glueX.ι α)
  have hgen_mem : ∀ α : Idx, genericPoint Xvar ∈ U α := fun α => by
    have hmem : glueX.ι α (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (CX α)) ∈ (U α : Set Xvar) :=
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (CX α)), rfl⟩
    exact ((genericPoint_spec Xvar).mem_open_set_iff (U α).isOpen).mpr ⟨_, trivial, hmem⟩
  let ringIsoX (α : Idx) : CommRingCat.of (CX α) ≅ Γ(Xvar, U α) :=
    (Scheme.ΓSpecIso (CommRingCat.of (CX α))).symm ≪≫ ((glueX.ι α).appIso ⊤).symm ≪≫
      Xvar.presheaf.mapIso (eqToIso (by simp [U])).op
  let ringIsoY (α : Idx) : CommRingCat.of (CY α) ≅ Γ(Yvar, (glueY.ι α).opensRange) :=
    (Scheme.ΓSpecIso (CommRingCat.of (CY α))).symm ≪≫ ((glueY.ι α).appIso ⊤).symm ≪≫
      Yvar.presheaf.mapIso (eqToIso (by simp)).op
  have hringIsoX_germ : ∀ (α : Idx),
      Function.Injective ((ringIsoX α).hom ≫ Xvar.presheaf.germ (U α) (genericPoint Xvar)
        (hgen_mem α)) := fun α =>
    (germ_injective_of_isIntegral Xvar (genericPoint Xvar) (hgen_mem α)).comp
      ((ConcreteCategory.isIso_iff_bijective (ringIsoX α).hom).mp inferInstance).1
  let toFF : CX none →+* Xvar.functionField :=
    ((ringIsoX none).hom ≫
      Xvar.presheaf.germ (U none) (genericPoint Xvar) (hgen_mem none)).hom
  let _ : Algebra (CX none) Xvar.functionField := toFF.toAlgebra
  have hFF_frac : IsFractionRing (CX none) Xvar.functionField := by
    have _ : Nonempty (U none) := ⟨⟨genericPoint Xvar, hgen_mem none⟩⟩
    have h1 : IsFractionRing Γ(Xvar, U none) Xvar.functionField :=
      functionField_isFractionRing_of_isAffineOpen Xvar (U none) (hU_aff none)
    let e0 : CX none ≃+* Γ(Xvar, U none) := (ringIsoX none).commRingCatIsoToRingEquiv
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have htb : toFF b ≠ 0 := fun h =>
        hb0 (hringIsoX_germ none (h.trans (map_zero toFF).symm))
      exact IsUnit.mk0 (toFF b) htb
    · intro z
      obtain ⟨⟨a, b, hb⟩, hzb⟩ := @IsLocalization.surj _ _ (nonZeroDivisors Γ(Xvar, U none))
        Xvar.functionField _ _ h1 z
      refine ⟨(e0.symm a, ⟨e0.symm b, mem_nonZeroDivisors_iff_ne_zero.mpr fun h =>
        mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congr_arg e0 h)⟩), ?_⟩
      have he : ∀ r : Γ(Xvar, U none), toFF (e0.symm r) =
          algebraMap Γ(Xvar, U none) Xvar.functionField r := fun r => by
        change Xvar.presheaf.germ (U none) (genericPoint Xvar) (hgen_mem none)
          ((ringIsoX none).hom ((ringIsoX none).inv r)) = _
        simp; rfl
      change z * toFF (e0.symm b) = toFF (e0.symm a)
      simpa only [he] using hzb
    · intro x y hxy
      exact ⟨1, by simp [hringIsoX_germ none hxy]⟩
  have _ : IsFractionRing (CX none) K := CX_isFractionRing none
  let eK : K ≃+* Xvar.functionField :=
    (IsLocalization.algEquiv (nonZeroDivisors (CX none)) K Xvar.functionField).toRingEquiv
  have heK : ∀ a : CX none, eK (a : K) = toFF a := fun a =>
    (IsLocalization.algEquiv (nonZeroDivisors (CX none)) K Xvar.functionField).commutes a
  let ιKY (α : Idx) : specOf K ⟶ Yvar :=
    Spec.map (CommRingCat.ofHom (CY α).val.toRingHom) ≫ glueY.ι α
  have hιKY_eq : ∀ α : Idx, ιKY α = ιKY none := fun α => by
    let S2 := subalgAway (CY none) (locK none α) (locK_mem_CY none α)
    have h1 : Spec.map (CommRingCat.ofHom S2.val.toRingHom) ≫ glueY.f none α =
        Spec.map (CommRingCat.ofHom (CY none).val.toRingHom) := by
      dsimp only [glueY, mkSubalgGlue, specIncl]; rw [← Spec.map_comp]; rfl
    have h2 : Spec.map (CommRingCat.ofHom S2.val.toRingHom) ≫ glueY.t none α ≫ glueY.f α none =
        Spec.map (CommRingCat.ofHom (CY α).val.toRingHom) := by
      dsimp only [glueY, mkSubalgGlue, specIncl, ← Category.assoc]
      rw [← Spec.map_comp, ← Spec.map_comp]; rfl
    simp only [ιKY]
    rw [← h1, ← h2]
    exact (Category.assoc _ _ _).trans
      ((congr_arg (_ ≫ ·) (Category.assoc _ _ _)).trans
        ((congr_arg (_ ≫ ·) (glueY.glue_condition none α)).trans (Category.assoc _ _ _).symm))
  let f₁ : Spec Xvar.functionField ⟶ Yvar :=
    Spec.map (CommRingCat.ofHom eK.toRingHom) ≫ ιKY none
  have hf₁_chart : ∀ α : Idx, f₁ =
      Spec.map (CommRingCat.ofHom (eK.toRingHom.comp (CY α).val.toRingHom)) ≫
        glueY.ι α := fun α => by
    have h0 : f₁ = Spec.map (CommRingCat.ofHom eK.toRingHom) ≫ ιKY α :=
      congr_arg (Spec.map (CommRingCat.ofHom eK.toRingHom) ≫ ·) (hιKY_eq α).symm
    rw [h0]; dsimp only [ιKY]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← Spec.map_comp]; rfl
  have hf_eq : f = f₁ ≫ πYX := by
    have hrhs : f₁ ≫ πYX =
        Spec.map (Xvar.presheaf.germ (U none) (genericPoint Xvar) (hgen_mem none)) ≫
          Spec.map (ringIsoX none).hom ≫ glueX.ι none := by
      have hL : f₁ ≫ πYX =
          (Spec.map (CommRingCat.ofHom eK.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom (CY none).val.toRingHom) ≫
              πChart none)) ≫ glueX.ι none :=
        (Category.assoc _ _ _).trans
          ((congr_arg _ ((Category.assoc _ _ _).trans
            ((congr_arg _ (ι_πYX none)).trans (Category.assoc _ _ _).symm))).trans
            (Category.assoc _ _ _).symm)
      have hM : Spec.map (CommRingCat.ofHom eK.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom (CY none).val.toRingHom) ≫ πChart none) =
          Spec.map (Xvar.presheaf.germ (U none) (genericPoint Xvar) (hgen_mem none)) ≫
            Spec.map (ringIsoX none).hom :=
        ((congr_arg _ (Spec.map_comp _ _).symm).trans (Spec.map_comp _ _).symm).trans
          ((congr_arg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => heK a))).trans
            (Spec.map_comp _ _))
      exact hL.trans ((congr_arg (· ≫ glueX.ι none) hM).trans (Category.assoc _ _ _))
    have hfrom : (hU_aff none).fromSpec = Spec.map (ringIsoX none).hom ≫ glueX.ι none := by
      rw [← cancel_epi (Spec.map (ringIsoX none).inv)]
      have hR : Spec.map (ringIsoX none).inv ≫ Spec.map (ringIsoX none).hom ≫ glueX.ι none =
          glueX.ι none :=
        (Category.assoc _ _ _).symm.trans
          (by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]; exact Category.id_comp _)
      rw [hR]
      let eU : glueX.U none ≅ (U none).toScheme :=
        IsOpenImmersion.isoOfRangeEq (glueX.ι none) (U none).ι (by simp [U])
      have heU : eU.hom ≫ (U none).ι = glueX.ι none :=
        IsOpenImmersion.isoOfRangeEq_hom_fac (glueX.ι none) (U none).ι (by simp [U])
      have hinv_eq : (ringIsoX none).inv =
          ((U none).topIso.inv ≫ eU.hom.appTop) ≫
            (Scheme.ΓSpecIso (CommRingCat.of (CX none))).hom := by
        have h1 : (ringIsoX none).inv =
            (Xvar.presheaf.map (eqToIso (by simp [U])).op.inv ≫
              ((glueX.ι none).appIso ⊤).hom) ≫
              (Scheme.ΓSpecIso (CommRingCat.of (CX none))).hom := by
          dsimp only [ringIsoX, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
          rfl
        rw [h1]; congr 1
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
        have hle0 : (⊤ : (glueX.U none).Opens) ≤ (eU.hom ≫ (U none).ι) ⁻¹ᵁ U none :=
          fun x _ => (eU.hom x).2
        have h2 : (eU.hom ≫ (U none).ι).appLE (U none) ⊤ hle0 =
            (U none).topIso.inv ≫ eU.hom.appTop :=
          opens_comp_appLE (U none) eU.hom hle0
        refine Eq.trans ?_ h2
        refine (appLE_congr_eq heU.symm (U none) rfl _ hle0).trans ?_
        rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
      have h2 : Spec.map (Scheme.ΓSpecIso (CommRingCat.of (CX none))).hom ≫
            Spec.map eU.hom.appTop = eU.hom ≫ (U none).toScheme.toSpecΓ := by
        rw [← Scheme.isoSpec_Spec_hom]; exact (Scheme.toSpecΓ_naturality eU.hom).symm
      have hsp : Spec.map (ringIsoX none).inv =
          (Spec.map (Scheme.ΓSpecIso (CommRingCat.of (CX none))).hom ≫
            Spec.map eU.hom.appTop) ≫ Spec.map (U none).topIso.inv :=
        (congr_arg Spec.map hinv_eq).trans
          ((Spec.map_comp _ _).trans
            ((congr_arg (_ ≫ ·) (Spec.map_comp _ _)).trans (Category.assoc _ _ _).symm))
      have hto : (U none).toScheme.toSpecΓ ≫ Spec.map (U none).topIso.inv ≫
          (hU_aff none).fromSpec = (U none).ι := by
        rw [← Category.assoc]; exact (hU_aff none).toSpecΓ_fromSpec
      rw [hsp]
      exact (congr_arg (· ≫ _) (congr_arg (· ≫ _) h2)).trans
        ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans ((congr_arg (eU.hom ≫ ·) hto).trans heU)))
    rw [hrhs, ← hfrom]
    exact ((hU_aff none).fromSpecStalk_eq_fromSpecStalk (hgen_mem none)).symm
  let ψ : f.normalization ⟶ Yvar := f.normalizationDesc f₁ πYX hf_eq
  have hψ_comp : ψ ≫ πYX = f.fromNormalization := f.normalizationDesc_comp f₁ πYX hf_eq
  have hto_ψ : f.toNormalization ≫ ψ = f₁ := f.toNormalization_normalizationDesc f₁ πYX hf_eq
  have hIso : IsIso ψ := by
    refine IsZariskiLocalAtTarget.of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme)
      (fun α : Idx => (glueY.ι α).opensRange) glueY.openCover.iSup_opensRange fun α => ?_
    let VY : Yvar.Opens := (glueY.ι α).opensRange
    change IsIso (ψ ∣_ VY)
    have hVY_eq : VY = πYX ⁻¹ᵁ U α := (πYX_preimage α).symm
    let WN : f.normalization.Opens := ψ ⁻¹ᵁ VY
    have hWN_eq : WN = f.fromNormalization ⁻¹ᵁ U α := by
      rw [show WN = ψ ⁻¹ᵁ (πYX ⁻¹ᵁ U α) from congr_arg (ψ ⁻¹ᵁ ·) hVY_eq,
        ← Scheme.Hom.comp_preimage, hψ_comp]
    have hWN_aff : IsAffineOpen WN := hWN_eq ▸ (hU_aff α).preimage f.fromNormalization
    have _ : IsAffine WN.toScheme := hWN_aff
    have hVY_aff : IsAffineOpen VY := isAffineOpen_opensRange (glueY.ι α)
    have _ : IsAffine VY.toScheme := hVY_aff
    suffices hbij_top : Function.Bijective (ψ ∣_ VY).appTop by
      have _ : IsIso (ψ ∣_ VY).appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hbij_top
      have _ : IsIso (Spec.map (ψ ∣_ VY).appTop) := inferInstance
      have hw : ψ ∣_ VY =
          WN.toScheme.isoSpec.hom ≫ Spec.map (ψ ∣_ VY).appTop ≫ VY.toScheme.isoSpec.inv := by
        rw [← cancel_mono VY.toScheme.isoSpec.hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
        exact Scheme.toSpecΓ_naturality (ψ ∣_ VY)
      rw [hw]; infer_instance
    suffices hbij' : Function.Bijective (ψ.appLE VY (f.fromNormalization ⁻¹ᵁ U α)
        (by rw [← hWN_eq])) by
      have heq_app : (ψ ∣_ VY).appTop =
          VY.topIso.hom ≫ ψ.appLE VY (f.fromNormalization ⁻¹ᵁ U α) hWN_eq.ge ≫
            f.normalization.presheaf.map (eqToHom hWN_eq).op ≫ WN.topIso.inv :=
        morphismRestrict_appTop_eq ψ VY (f.fromNormalization ⁻¹ᵁ U α) hWN_eq
      have b1 := (ConcreteCategory.isIso_iff_bijective VY.topIso.hom).mp inferInstance
      have b3 := (ConcreteCategory.isIso_iff_bijective
        (f.normalization.presheaf.map (eqToHom hWN_eq).op)).mp inferInstance
      have b4 := (ConcreteCategory.isIso_iff_bijective WN.topIso.inv).mp inferInstance
      rw [heq_app]
      exact b4.comp (b3.comp (hbij'.comp b1))
    let WK : (Spec Xvar.functionField).Opens := f ⁻¹ᵁ U α
    have hWK_top : WK = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hsub : ∀ p : PrimeSpectrum Xvar.functionField, p.asIdeal = ⊥ := fun p =>
        Ideal.eq_bot_of_prime p.asIdeal
      have hz : z = IsLocalRing.closedPoint Xvar.functionField :=
        PrimeSpectrum.ext ((hsub z).trans (hsub _).symm)
      rw [hz]
      change f (IsLocalRing.closedPoint Xvar.functionField) ∈ U α
      rw [Scheme.fromSpecStalk_closedPoint]
      exact hgen_mem α
    let toKSec : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ U α) ⟶
        Γ(Spec Xvar.functionField, WK) :=
      f.toNormalization.appLE (f.fromNormalization ⁻¹ᵁ U α) WK
        (by simp [WK, ← Scheme.Hom.comp_preimage])
    have htoK_inj : Function.Injective toKSec := by
      let _ := (f.app (U α)).hom.toAlgebra
      have hval := f.normalizationObjIso_hom_val (hU_aff α)
      change (f.normalizationObjIso (hU_aff α)).hom ≫
        CommRingCat.ofHom (Subalgebra.val _).toRingHom = toKSec at hval
      rw [← hval]
      exact Subtype.val_injective.comp
        ((ConcreteCategory.isIso_iff_bijective
          (f.normalizationObjIso (hU_aff α)).hom).mp inferInstance).1
    let isoWK : Γ(Spec Xvar.functionField, WK) ≅ CommRingCat.of K :=
      (Spec Xvar.functionField).presheaf.mapIso (eqToIso hWK_top.symm).op ≪≫
        Scheme.ΓSpecIso Xvar.functionField ≪≫ eK.symm.toCommRingCatIso
    have hcomp_val : (ringIsoY α).hom ≫
        ψ.appLE VY (f.fromNormalization ⁻¹ᵁ U α) (by rw [← hWN_eq]) ≫ toKSec ≫ isoWK.hom =
        CommRingCat.ofHom (CY α).val.toRingHom := by
      have h1 : ψ.appLE VY (f.fromNormalization ⁻¹ᵁ U α) (by rw [← hWN_eq]) ≫ toKSec =
          f₁.appLE VY WK (by dsimp only [WK]; rw [hf_eq, Scheme.Hom.comp_preimage, ← hVY_eq]) := by
        rw [Scheme.Hom.appLE_comp_appLE]; congr 1
      rw [← Category.assoc (ψ.appLE _ _ _), h1]
      have hsub : (ringIsoY α).hom ≫
          f₁.appLE VY WK (by dsimp only [WK]; rw [hf_eq, Scheme.Hom.comp_preimage, ← hVY_eq]) ≫
          isoWK.hom = CommRingCat.ofHom (CY α).val.toRingHom := by
        have hc := @chart_comp_app (CY α) inferInstance Xvar.functionField Yvar
          (CommRingCat.ofHom (eK.toRingHom.comp (CY α).val.toRingHom))
          (glueY.ι α) (glueY.ι_isOpenImmersion α) VY rfl f₁ (hf₁_chart α) WK hWK_top
          (by dsimp only [WK]; rw [hf_eq, Scheme.Hom.comp_preimage, ← hVY_eq])
        have hc' := hc =≫ eK.symm.toCommRingCatIso.hom
        dsimp only [isoWK, Iso.trans_hom]
        simp only [Category.assoc] at hc' ⊢
        refine hc'.trans ?_
        exact CommRingCat.hom_ext (RingHom.ext fun z => eK.symm_apply_apply (z : K))
      exact hsub
    have hcomp_X : (ringIsoX α).hom ≫ f.app (U α) ≫ isoWK.hom =
        CommRingCat.ofHom (CX α).val.toRingHom := by
      have hfX : f = Spec.map (CommRingCat.ofHom (eK.toRingHom.comp
          (CX α).val.toRingHom)) ≫ glueX.ι α := by
        rw [hf_eq, hf₁_chart α]
        refine (Category.assoc _ _ _).trans ((congr_arg _ (ι_πYX α)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans ?_
        congr 1; exact (Spec.map_comp _ _).symm
      have hc := @chart_comp_app (CX α) inferInstance Xvar.functionField Xvar
        (CommRingCat.ofHom (eK.toRingHom.comp (CX α).val.toRingHom))
        (glueX.ι α) (glueX.ι_isOpenImmersion α) (U α) rfl f hfX WK hWK_top le_rfl
      have hc' := hc =≫ eK.symm.toCommRingCatIso.hom
      rw [Scheme.Hom.app_eq_appLE]
      dsimp only [isoWK, Iso.trans_hom]
      simp only [Category.assoc] at hc' ⊢
      refine hc'.trans ?_
      exact CommRingCat.hom_ext (RingHom.ext fun z => eK.symm_apply_apply (z : K))
    let ψα := ψ.appLE VY (f.fromNormalization ⁻¹ᵁ U α) (by rw [← hWN_eq])
    constructor
    · intro y₁ y₂ hy
      apply ((ConcreteCategory.isIso_iff_bijective (ringIsoY α).inv).mp inferInstance).1
      apply Subtype.val_injective
      have h1 := ConcreteCategory.congr_hom hcomp_val ((ringIsoY α).inv y₁)
      have h2 := ConcreteCategory.congr_hom hcomp_val ((ringIsoY α).inv y₂)
      have h1' : isoWK.hom (toKSec (ψα y₁)) = ((ringIsoY α).inv y₁ : K) := by
        simpa [ψα] using h1
      have h2' : isoWK.hom (toKSec (ψα y₂)) = ((ringIsoY α).inv y₂ : K) := by
        simpa [ψα] using h2
      exact h1'.symm.trans ((congr_arg (fun t => isoWK.hom (toKSec t)) hy).trans h2')
    · intro z
      let _ := (f.app (U α)).hom.toAlgebra
      let w := (f.normalizationObjIso (hU_aff α)).hom z
      have hw_eq : toKSec z = w.1 := by
        have hval := ConcreteCategory.congr_hom (f.normalizationObjIso_hom_val (hU_aff α)) z
        exact hval.symm
      have hx_int : IsIntegral (CX α) (isoWK.hom (toKSec z)) := by
        rw [hw_eq]
        obtain ⟨P, hPmon, hPeval⟩ := w.2
        refine ⟨P.map (ringIsoX α).inv.hom, hPmon.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have hcomp_ring : (algebraMap (CX α) K).comp (ringIsoX α).inv.hom =
            isoWK.hom.hom.comp (f.app (U α)).hom := by
          ext r
          have hc := ConcreteCategory.congr_hom hcomp_X ((ringIsoX α).inv r)
          simpa using hc.symm
        rw [hcomp_ring, ← Polynomial.hom_eval₂]
        have hPeval' : Polynomial.eval₂ (f.app (U α)).hom w.1 P = 0 := hPeval
        change isoWK.hom (Polynomial.eval₂ (f.app (U α)).hom w.1 P) = 0
        rw [hPeval', map_zero]
      have hx_intY : IsIntegral (CY α) (isoWK.hom (toKSec z)) := by
        rcases hx_int with ⟨P, hPmon, hPeval⟩
        exact ⟨P.map (Subalgebra.inclusion (CX_le_CY α)).toRingHom, hPmon.map _, by
          rw [Polynomial.eval₂_map]; exact hPeval⟩
      let y0 : CY α := ⟨isoWK.hom (toKSec z), CY_intClosed_in_K α _ hx_intY⟩
      refine ⟨(ringIsoY α).hom y0, htoK_inj ?_⟩
      apply ((ConcreteCategory.isIso_iff_bijective isoWK.hom).mp inferInstance).1
      have hc := ConcreteCategory.congr_hom hcomp_val y0
      exact hc
  exact ⟨asIso ψ, hψ_comp⟩

/-! ### Section 5: Ideal sheaf pullback, `Pic(Y) = 0`, and non-lifting of the pinch -/

lemma isBlowupAlong_of_iso {B B' X : Scheme.{0}} {π : B ⟶ X} {π' : B' ⟶ X}
    (e : B ≅ B') (he : e.hom ≫ π' = π) {I : X.IdealSheafData}
    (hB : OMA.S_mo_472420.IsBlowupAlong π I) : OMA.S_mo_472420.IsBlowupAlong π' I := by
  have hπ' : π' = e.inv ≫ π := by rw [← he, Iso.inv_hom_id_assoc]
  refine ⟨?_, fun T g hg => ?_⟩
  · intro y
    have hrange_top : ∀ V : B.Opens, V ≤ e.inv.opensRange := fun V z _ =>
      ⟨e.hom z, by rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl⟩
    obtain ⟨U, hxU, s, hs, hspan⟩ := hB.1 (e.inv y)
    have hV : IsAffineOpen (e.inv ⁻¹ᵁ U.1) := U.2.preimage e.inv
    refine ⟨⟨e.inv ⁻¹ᵁ U.1, hV⟩, hxU, (e.inv.app U.1) s, ?_, ?_⟩
    · let eqv := (e.inv.app U.1).hom
      have hbij : Function.Bijective eqv :=
        (ConcreteCategory.isIso_iff_bijective (e.inv.app U.1)).mp
          (Scheme.Hom.isIso_app e.inv U.1 (hrange_top U.1))
      rw [mem_nonZeroDivisors_iff_right]
      intro a ha
      obtain ⟨a₀, rfl⟩ := hbij.2 a
      have h1 : eqv (a₀ * s) = 0 := by simpa [eqv, map_mul] using ha
      have h0 : a₀ = 0 :=
        mem_nonZeroDivisors_iff_right.mp hs a₀ (hbij.1 (h1.trans (map_zero eqv).symm))
      simp [eqv, h0]
    · rw [hπ', Scheme.IdealSheafData.comap_comp]
      have hbij := (ConcreteCategory.isIso_iff_bijective (e.inv.app U.1)).mp
        (Scheme.Hom.isIso_app e.inv U.1 (hrange_top U.1))
      let reqv : Γ(B, U.1) ≃+* Γ(B', e.inv ⁻¹ᵁ U.1) :=
        RingEquiv.ofBijective (e.inv.app U.1).hom hbij
      have himg : e.inv ''ᵁ (e.inv ⁻¹ᵁ U.1) = U.1 := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz
          have hez : e.inv (e.hom z) = z := by rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
          have hmem : e.inv (e.hom z) ∈ U.1 := by rw [hez]; exact hz
          exact ⟨e.hom z, hmem, hez⟩
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
      have hUeq : (⟨e.inv ''ᵁ (e.inv ⁻¹ᵁ U.1), hV.image_of_isOpenImmersion e.inv⟩ :
          B.affineOpens) = U := Subtype.ext himg
      ext t
      let Vop : B'.Opens := e.inv ⁻¹ᵁ U.1
      let Wop : B.affineOpens := ⟨e.inv ''ᵁ Vop, hV.image_of_isOpenImmersion e.inv⟩
      have hcomap : ((I.comap π).ideal Wop).comap (e.inv.appIso Vop).inv.hom =
          ((I.comap π).ideal U).map reqv.toRingHom := by
        ext q
        rw [Ideal.mem_comap]
        have hq : (e.inv.appIso Vop).inv q = B.presheaf.map (eqToHom himg).op (reqv.symm q) := by
          apply ((ConcreteCategory.isIso_iff_bijective (e.inv.appIso Vop).hom).mp
            inferInstance).1
          rw [Iso.inv_hom_id_apply, Scheme.Hom.appIso_hom' e.inv Vop,
            ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, ← Scheme.Hom.app_eq_appLE]
          exact (reqv.apply_symm_apply q).symm
        change (e.inv.appIso Vop).inv q ∈ (I.comap π).ideal Wop ↔ _
        rw [hq]
        have hideal : ∀ {A₁ A₂ : B.affineOpens} (hA : A₁.1 = A₂.1),
            (I.comap π).ideal A₁ =
              ((I.comap π).ideal A₂).map (B.presheaf.map (eqToHom hA).op).hom := by
          rintro ⟨O₁, hO₁⟩ ⟨O₂, hO₂⟩ hO
          dsimp only at hO; subst hO; simp
        have hbij_m : Function.Bijective (B.presheaf.map (eqToHom himg).op).hom :=
          (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
        rw [hideal himg]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨r, hr, hreq⟩ := (Ideal.mem_map_iff_of_surjective _ hbij_m.2).mp h
          rw [← reqv.apply_symm_apply q, ← hbij_m.1 hreq]
          exact Ideal.mem_map_of_mem reqv.toRingHom hr
        · obtain ⟨r, hr, hreq⟩ := (Ideal.mem_map_iff_of_surjective _ reqv.surjective).mp h
          change B.presheaf.map (eqToHom himg).op (reqv.symm q) ∈ _
          have hrq : reqv.symm q = r :=
            reqv.injective (by rw [reqv.apply_symm_apply]; exact hreq.symm)
          rw [hrq]; exact Ideal.mem_map_of_mem _ hr
      have hmem_iff := SetLike.ext_iff.mp hcomap t
      change t ∈ ((I.comap π).ideal Wop).comap (e.inv.appIso Vop).inv.hom ↔ _
      rw [hmem_iff, hspan, Ideal.map_span, Set.image_singleton]; rfl
  · obtain ⟨h, hh, huniq⟩ := hB.2 T g hg
    refine ⟨h ≫ e.hom, by dsimp only; rw [Category.assoc, he, hh], fun h' hh' => ?_⟩
    dsimp only at hh'
    have : h' ≫ e.inv = h := huniq (h' ≫ e.inv) (by dsimp only; rw [Category.assoc, ← hπ', hh'])
    rw [← this, Category.assoc, e.inv_hom_id, Category.comp_id]

noncomputable def specIdeal (R : Type) [CommRing R] (I : (specOf R).IdealSheafData) : Ideal R :=
  (I.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

lemma specIdeal_le_iff {R : Type} [CommRing R] {I₁ I₂ : (specOf R).IdealSheafData} :
    specIdeal R I₁ ≤ specIdeal R I₂ ↔ I₁ ≤ I₂ := by
  rw [← map_le_map_iff (Scheme.IdealSheafData.equivOfIsAffine (X := specOf R))]
  change specIdeal R I₁ ≤ specIdeal R I₂ ↔
    I₁.ideal ⟨⊤, isAffineOpen_top _⟩ ≤ I₂.ideal ⟨⊤, isAffineOpen_top _⟩
  have hbij := (ConcreteCategory.isIso_iff_bijective
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).mp inferInstance
  refine ⟨fun h x hx => ?_, fun h r hr => h hr⟩
  obtain ⟨r, rfl⟩ := hbij.2 x
  exact h hx

lemma specIdeal_comap {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (I : (specOf R).IdealSheafData) :
    specIdeal S (I.comap (Spec.map (CommRingCat.ofHom φ))) = Ideal.map φ (specIdeal R I) := by
  have hall : ∀ J : Ideal S,
      specIdeal S (I.comap (Spec.map (CommRingCat.ofHom φ))) ≤ J ↔
        Ideal.map φ (specIdeal R I) ≤ J := fun J => by
    let JS : (specOf S).IdealSheafData :=
      Scheme.IdealSheafData.equivOfIsAffine.symm
        (J.comap (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom)
    have hid : JS.ideal ⟨⊤, isAffineOpen_top _⟩ =
        J.comap (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom :=
      Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _
    have hJS : specIdeal S JS = J := by
      ext s
      simp only [specIdeal, hid, Ideal.mem_comap]
      have hs : (Scheme.ΓSpecIso (CommRingCat.of S)).hom
          ((Scheme.ΓSpecIso (CommRingCat.of S)).inv s) = s :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of S)).inv_hom_id s
      exact iff_of_eq (congr_arg (· ∈ J) hs)
    have hmap : specIdeal R (JS.map (Spec.map (CommRingCat.ofHom φ))) = J.comap φ := by
      ext r
      simp only [specIdeal, Scheme.IdealSheafData.ideal_map_of_isAffineHom, Ideal.mem_comap]
      change (Spec.map (CommRingCat.ofHom φ)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) ∈ JS.ideal ⟨⊤, isAffineOpen_top _⟩ ↔ _
      rw [hid, Ideal.mem_comap]
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) r
      have heq : (Scheme.ΓSpecIso (CommRingCat.of S)).hom
          ((Spec.map (CommRingCat.ofHom φ)).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = φ r :=
        (congr_arg _ hnat.symm).trans
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of S)).inv_hom_id (φ r))
      exact iff_of_eq (congr_arg (· ∈ J) heq)
    rw [← hJS, specIdeal_le_iff, ← Scheme.IdealSheafData.le_map_iff_comap_le,
      ← specIdeal_le_iff, hmap, hJS, Ideal.map_le_iff_le_comap]
  exact le_antisymm ((hall _).mpr le_rfl) ((hall _).mp le_rfl)

lemma specIdeal_top (R : Type) [CommRing R] : specIdeal R ⊤ = ⊤ := by
  rw [eq_top_iff]
  intro r _
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv r ∈
    (⊤ : (specOf R).IdealSheafData).ideal ⟨⊤, isAffineOpen_top _⟩
  simp

lemma invertible_of_specIdeal_top {R : Type} [CommRing R] {I : (specOf R).IdealSheafData}
    (hI : specIdeal R I = ⊤) : OMA.S_mo_472420.IsInvertibleIdealSheaf I := by
  have hItop : I = ⊤ := le_antisymm le_top (specIdeal_le_iff.mp (by rw [hI, specIdeal_top]))
  rw [hItop]
  exact fun x => ⟨⟨⊤, isAffineOpen_top _⟩, trivial, 1, Submonoid.one_mem _, by simp⟩

lemma locally_principal_on_spec {Z : Scheme.{0}} [IsIntegral Z] {J : Z.IdealSheafData}
    (hJ : OMA.S_mo_472420.IsInvertibleIdealSheaf J) {R : Type} [CommRing R] [IsDomain R]
    (ι : specOf R ⟶ Z) [IsOpenImmersion ι] (P : PrimeSpectrum R) :
    ∃ s ∉ P.asIdeal, ∃ g : Localization.Away s, g ≠ 0 ∧
      Ideal.map (algebraMap R (Localization.Away s)) (specIdeal R (J.comap ι)) =
        Ideal.span {g} := by
  obtain ⟨W, hPW, gW, hgW, hspanW⟩ := hJ (ι P)
  have hopen : IsOpen (ι ⁻¹' (W.1 : Set Z)) := W.1.isOpen.preimage ι.continuous
  obtain ⟨V, ⟨_, ⟨s, rfl⟩, rfl⟩, hPs, hsW⟩ :=
    TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
      PrimeSpectrum.isBasis_basic_opens hPW hopen
  have hsP : s ∉ P.asIdeal := hPs
  let locMap : specOf (Localization.Away s) ⟶ specOf R :=
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away s)))
  have _ : IsOpenImmersion locMap := IsOpenImmersion.of_isLocalization s
  have hrange : Set.range (locMap ≫ ι) ⊆ Set.range W.2.fromSpec := by
    have hr1 : Set.range locMap = (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
    have hr2 : Set.range W.2.fromSpec = (W.1 : Set Z) := W.2.range_fromSpec
    rw [hr2]
    rintro _ ⟨q, rfl⟩
    have hq : locMap q ∈ (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R)) := by
      rw [← hr1]; exact ⟨q, rfl⟩
    exact hsW hq
  have _ : IsOpenImmersion W.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec W.2
  have _ : IsOpenImmersion (locMap ≫ ι) := IsOpenImmersion.comp locMap ι
  let j : specOf (Localization.Away s) ⟶ Spec Γ(Z, W.1) :=
    IsOpenImmersion.lift W.2.fromSpec (locMap ≫ ι) hrange
  have hj_fac : j ≫ W.2.fromSpec = locMap ≫ ι :=
    IsOpenImmersion.lift_fac W.2.fromSpec (locMap ≫ ι) hrange
  have _ : IsOpenImmersion j := by
    have _ : IsOpenImmersion (j ≫ W.2.fromSpec) := by rw [hj_fac]; infer_instance
    exact IsOpenImmersion.of_comp j W.2.fromSpec
  let φ : Γ(Z, W.1) →+* Localization.Away s :=
    ((Scheme.ΓSpecIso Γ(Z, W.1)).inv ≫ j.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).hom).hom
  have hj_eq : j = Spec.map (CommRingCat.ofHom φ) := by
    dsimp only [φ]
    have : CommRingCat.ofHom ((Scheme.ΓSpecIso Γ(Z, W.1)).inv ≫ j.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).hom).hom =
      (Scheme.ΓSpecIso Γ(Z, W.1)).inv ≫ j.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).hom := rfl
    rw [this, Spec.map_comp, Spec.map_comp]
    rw [← Scheme.isoSpec_Spec_inv (R := Γ(Z, W.1)),
      ← Scheme.isoSpec_Spec_hom (R := CommRingCat.of (Localization.Away s)),
      ← cancel_mono (Spec Γ(Z, W.1)).isoSpec.hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact Scheme.toSpecΓ_naturality j
  have hJW : specIdeal Γ(Z, W.1) (J.comap W.2.fromSpec) = Ideal.span {gW} := by
    have himg : W.2.fromSpec ''ᵁ ⊤ = W.1 := by
      ext z; simp [W.2.range_fromSpec]
    ext r
    simp only [specIdeal, Ideal.mem_comap, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    have happ : (W.2.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(Z, W.1)).inv r) =
        Z.presheaf.map (eqToHom himg).op r := by
      apply ((ConcreteCategory.isIso_iff_bijective (W.2.fromSpec.appIso ⊤).hom).mp
        inferInstance).1
      rw [Iso.inv_hom_id_apply, Scheme.Hom.appIso_hom' W.2.fromSpec ⊤,
        ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
      have hfs : W.2.fromSpec.appLE W.1 ⊤
          (fun x _ => by
            change W.2.fromSpec x ∈ (W.1 : Set Z)
            rw [← W.2.range_fromSpec]; exact ⟨x, rfl⟩) =
          (Scheme.ΓSpecIso Γ(Z, W.1)).inv := by
        have htop : W.2.fromSpec ⁻¹ᵁ W.1 = ⊤ := top_unique fun x _ => by
          change W.2.fromSpec x ∈ (W.1 : Set Z); rw [← W.2.range_fromSpec]; exact ⟨x, rfl⟩
        dsimp only [Scheme.Hom.appLE]
        rw [W.2.fromSpec_app_self, Category.assoc, ← Functor.map_comp, ← op_comp]
        have hid : homOfLE (fun x (_ : x ∈ (⊤ : (Spec Γ(Z, W.1)).Opens)) => by
            change W.2.fromSpec x ∈ (W.1 : Set Z)
            rw [← W.2.range_fromSpec]; exact ⟨x, rfl⟩) ≫ eqToHom htop = 𝟙 ⊤ :=
          Subsingleton.elim _ _
        simp [hid]
      exact (ConcreteCategory.congr_hom hfs r).symm
    change (W.2.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(Z, W.1)).inv r) ∈ _ ↔ _
    rw [happ]
    have hid : ∀ {A₁ A₂ : Z.affineOpens} (hA : A₁.1 = A₂.1),
        J.ideal A₁ = (J.ideal A₂).map (Z.presheaf.map (eqToHom hA).op).hom := by
      rintro ⟨O₁, hO₁⟩ ⟨O₂, hO₂⟩ hO; dsimp only at hO; subst hO; simp
    have hbij := (ConcreteCategory.isIso_iff_bijective
      (Z.presheaf.map (eqToHom himg).op)).mp inferInstance
    rw [hid himg, ← hspanW]
    exact ⟨fun h => by
        obtain ⟨q, hq, hqr⟩ := (Ideal.mem_map_iff_of_surjective _ hbij.2).mp h
        exact hbij.1 hqr ▸ hq,
      fun h => Ideal.mem_map_of_mem _ h⟩
  have hmap_eq : Ideal.map (algebraMap R (Localization.Away s)) (specIdeal R (J.comap ι)) =
      Ideal.span {φ gW} := by
    rw [← specIdeal_comap, ← Scheme.IdealSheafData.comap_comp, ← hj_fac,
      Scheme.IdealSheafData.comap_comp, hj_eq, specIdeal_comap, hJW,
      Ideal.map_span, Set.image_singleton]
  have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.asIdeal.zero_mem)
  have _ : IsDomain (Localization.Away s) :=
    IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0))
  have _ : Nonempty (specOf (Localization.Away s)) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Localization.Away s))⟩
  have _ : Nonempty W.1 := ⟨⟨ι P, hPW⟩⟩
  have hgW0 : gW ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hgW
  have hφ_inj : Function.Injective φ := by
    have _ : IsIntegral (Spec Γ(Z, W.1)) :=
      have _ : IsDomain Γ(Z, W.1) := IsIntegral.component_integral W.1
      inferInstance
    have hj_inj : Function.Injective j.appTop := by
      intro a b hab
      let Uj : (Spec Γ(Z, W.1)).Opens := j ''ᵁ ⊤
      have _ : Nonempty Uj :=
        ⟨⟨j (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Localization.Away s)),
          ⟨_, trivial, rfl⟩⟩⟩
      have hres : Function.Injective
          ((Spec Γ(Z, W.1)).presheaf.map (homOfLE (le_top : Uj ≤ ⊤)).op) :=
        @map_injective_of_isIntegral (Spec Γ(Z, W.1)) _ Uj ⊤ (homOfLE le_top) _
      have hiso : Function.Injective (j.appIso ⊤).hom :=
        ((ConcreteCategory.isIso_iff_bijective (j.appIso ⊤).hom).mp inferInstance).1
      apply hres; apply hiso
      have hcomp : (Spec Γ(Z, W.1)).presheaf.map (homOfLE (le_top : Uj ≤ ⊤)).op ≫
          (j.appIso ⊤).hom = j.appTop := by
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
        exact (Scheme.Hom.app_eq_appLE (f := j) (U := ⊤)).symm
      have ha' := ConcreteCategory.congr_hom hcomp a
      have hb' := ConcreteCategory.congr_hom hcomp b
      exact ha'.trans (hab.trans hb'.symm)
    exact ((ConcreteCategory.isIso_iff_bijective
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away s))).hom).mp inferInstance).1.comp
      (hj_inj.comp ((ConcreteCategory.isIso_iff_bijective
        (Scheme.ΓSpecIso Γ(Z, W.1)).inv).mp inferInstance).1)
  exact ⟨s, hsP, φ gW, fun h => hgW0 (hφ_inj (h.trans (map_zero φ).symm)), hmap_eq⟩

/-! #### Contradiction from `IsBlowupAlong πYX I` -/

noncomputable def eRT_CY : RT ≃+* CY none :=
  Subalgebra.topEquiv.symm.toRingEquiv.trans (subalgMapEquiv ⊤).toRingEquiv

lemma specMap_isIso_of_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by rw [← Spec.map_comp, show CommRingCat.ofHom e.symm.toRingHom ≫
          CommRingCat.ofHom e.toRingHom = 𝟙 _ from by ext x; exact e.apply_symm_apply x,
          Spec.map_id],
    by rw [← Spec.map_comp, show CommRingCat.ofHom e.toRingHom ≫
          CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ from by ext x; exact e.symm_apply_apply x,
          Spec.map_id]⟩

lemma glueY_comp_eq_of_le (α β : Idx) (S : Subalgebra ℂ K) (hα : CY α ≤ S) (hβ : CY β ≤ S)
    (hV : subalgAway (CY α) (locK α β) (locK_mem_CY α β) ≤ S) :
    specIncl hα ≫ glueY.ι α = specIncl hβ ≫ glueY.ι β := by
  have h1 : specIncl hV ≫ glueY.f α β = specIncl hα := specIncl_comp _ _
  have h2 : specIncl hV ≫ glueY.t α β ≫ glueY.f β α = specIncl hβ :=
    ((Category.assoc _ _ _).symm.trans (congr_arg (· ≫ _) (specIncl_comp _ _))).trans
      (specIncl_comp _ _)
  rw [← h1, ← h2]
  exact subalgGlue_comp_eq glueY α β (specIncl hV)

lemma ideal_map_eq_span_of_away {B T : Type} [CommRing B] [CommRing T] (φ : B →+* T)
    (J : Ideal B) (b c : B) (kh : ℕ) (hbu : IsUnit (φ b))
    (hJloc : Ideal.map (algebraMap B (Localization.Away b)) J =
      Ideal.span {IsLocalization.mk' (Localization.Away b) c
        (⟨b ^ kh, ⟨kh, rfl⟩⟩ : Submonoid.powers b)}) :
    Ideal.map φ J = Ideal.span {φ c} := by
  let _ : Algebra B T := φ.toAlgebra
  have hbu' : IsUnit (algebraMap B T b) := hbu
  let liftT : Localization.Away b →+* T := IsLocalization.Away.lift b hbu'
  have hcomp : liftT.comp (algebraMap B (Localization.Away b)) = φ :=
    RingHom.ext fun x => IsLocalization.Away.lift_eq b hbu' x
  have hmap : Ideal.map φ J = Ideal.span {liftT (IsLocalization.mk' (Localization.Away b) c
      (⟨b ^ kh, ⟨kh, rfl⟩⟩ : Submonoid.powers b))} := by
    rw [← hcomp, ← Ideal.map_map, hJloc, Ideal.map_span, Set.image_singleton]
  have hmk : liftT (IsLocalization.mk' (Localization.Away b) c
      (⟨b ^ kh, ⟨kh, rfl⟩⟩ : Submonoid.powers b)) *
      φ b ^ kh = φ c := by
    have h1 := IsLocalization.mk'_spec' (Localization.Away b) c
      (⟨b ^ kh, ⟨kh, rfl⟩⟩ : Submonoid.powers b)
    have h2 := congr_arg liftT h1
    rw [map_mul, mul_comm] at h2
    have h3 : liftT (algebraMap B (Localization.Away b) (b ^ kh)) = φ b ^ kh := by
      rw [IsLocalization.Away.lift_eq]; exact map_pow φ b kh
    have h4 : liftT (algebraMap B (Localization.Away b) c) = φ c :=
      IsLocalization.Away.lift_eq b hbu' c
    rw [h3, h4] at h2; exact h2
  obtain ⟨ub, hub⟩ := hbu.pow kh
  have heq : liftT (IsLocalization.mk' (Localization.Away b) c
      (⟨b ^ kh, ⟨kh, rfl⟩⟩ : Submonoid.powers b)) =
      φ c * ↑ub⁻¹ := by
    rw [← hmk, ← hub, mul_assoc, Units.mul_inv, mul_one]
  rw [hmap, heq]
  exact le_antisymm
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
      have hmem : (φ c * ↑ub⁻¹) * ↑ub ∈ Ideal.span {φ c * ↑ub⁻¹} :=
        Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      rwa [mul_assoc, Units.inv_mul, mul_one] at hmem)))

lemma span_eq_of_isUnit_mul {T : Type} [CommRing T] (u x y : T) (hu : IsUnit u)
    (h : x = u * y) : Ideal.span {y} = Ideal.span {x} := by
  obtain ⟨v, rfl⟩ := hu
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · have hy : y = ↑v⁻¹ * x := by rw [h, ← mul_assoc, Units.inv_mul, one_mul]
    rw [hy]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [h]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma invertible_on_Yvar_trivial (J : Yvar.IdealSheafData)
    (hJ : OMA.S_mo_472420.IsInvertibleIdealSheaf J) :
    specIdeal RT (J.comap (Spec.map (CommRingCat.ofHom eRT_CY.symm.toRingHom) ≫ glueY.ι none)) =
      ⊤ := by
  let eRT : RT ≃+* CY none := eRT_CY
  have heRT : ∀ q : RT, (eRT q : K) = toK q := fun _ => rfl
  let ιRT : specOf RT ⟶ Yvar := Spec.map (CommRingCat.ofHom eRT.symm.toRingHom) ≫ glueY.ι none
  have _ : IsIso (Spec.map (CommRingCat.ofHom eRT.symm.toRingHom)) :=
    specMap_isIso_of_ringEquiv eRT.symm
  have hOpenRT : IsOpenImmersion (Spec.map (CommRingCat.ofHom eRT.symm.toRingHom)) :=
    MorphismProperty.of_isIso @AlgebraicGeometry.IsOpenImmersion _
  have _ : IsOpenImmersion ιRT :=
    @IsOpenImmersion.comp _ _ _ _ (glueY.ι none) hOpenRT (glueY.ι_isOpenImmersion none)
  let J0 : Ideal RT := specIdeal RT (J.comap ιRT)
  obtain ⟨f, hf0, hJ0⟩ : ∃ f : RT, f ≠ 0 ∧ J0 = Ideal.span {f} :=
    ufd_principal_of_locally_principal J0 fun P hP =>
      locally_principal_on_spec hJ ιRT ⟨P, hP⟩
  have hJ_rt_sub : ∀ (s : RT) (hs0 : s ≠ 0),
      let S := subalgAway rtK (toK s) ⟨s, trivial, rfl⟩
      let hle : CY none ≤ S := le_subalgAway rtK ⟨s, trivial, rfl⟩
      specIdeal S (J.comap (specIncl hle ≫ glueY.ι none)) =
        Ideal.span {(⟨toK f, 0, by simpa using ⟨f, trivial, rfl⟩⟩ : S)} := by
    intro s _ S hle
    have hfac : specIncl hle ≫ glueY.ι none =
        Spec.map (CommRingCat.ofHom ((Subalgebra.inclusion hle).toRingHom.comp eRT.toRingHom)) ≫
          ιRT := by
      have hmap : specIncl hle =
          Spec.map (CommRingCat.ofHom
            ((Subalgebra.inclusion hle).toRingHom.comp eRT.toRingHom)) ≫
            Spec.map (CommRingCat.ofHom eRT.symm.toRingHom) := by
        refine Eq.trans ?_ (Spec.map_comp _ _)
        apply congr_arg Spec.map
        refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
        change (Subalgebra.inclusion hle) y = (Subalgebra.inclusion hle) (eRT (eRT.symm y))
        rw [eRT.apply_symm_apply]
      exact (congr_arg (· ≫ glueY.ι none) hmap).trans (Category.assoc _ _ _)
    rw [hfac, Scheme.IdealSheafData.comap_comp, specIdeal_comap]
    change Ideal.map _ J0 = _
    rw [hJ0, Ideal.map_span, Set.image_singleton]
    rfl
  -- Step 2: Around each torus-fixed point `x_i ∈ Spec (bK i)`, pull out `m_i : Z3` and `t_i`.
  have hchart : ∀ i : Fin 6, ∃ (m : Z3) (t : RT)
      (hfi : mon (-m) * f ∈ coneSubalg (coneRays i)),
      t ∈ coneSubalg (coneRays i) ∧ (0 : Z3) ∈ t.coeff.support ∧ gElt i ∣ t ∧
      ∀ (S : Subalgebra ℂ K) (hB_le : bK i ≤ S), (toK t)⁻¹ ∈ S →
        specIdeal S (J.comap (specIncl hB_le ≫ glueY.ι (some i))) =
          Ideal.span {(⟨toK (mon (-m) * f),
            hB_le (le_subalgAway _ (gK_mem_coneK i) ⟨mon (-m) * f, hfi, rfl⟩)⟩ : S)} := by
    intro i
    let Ci := coneK (coneRays i)
    let eCi : Ci ≃+* coneSubalg (coneRays i) :=
      (subalgMapEquiv (coneSubalg (coneRays i))).symm.toRingEquiv
    have heCi : ∀ y : Ci, toK (eCi y : RT) = (y : K) := fun y =>
      congr_arg Subtype.val ((subalgMapEquiv (coneSubalg (coneRays i))).apply_symm_apply y)
    let augCi : Ci →+* ℂ := (aug i).comp eCi.toRingHom
    have haugCi : ∀ (q : RT) (hq : q ∈ coneSubalg (coneRays i)),
        augCi ⟨toK q, q, hq, rfl⟩ = q.coeff 0 := fun q hq => by
      have : eCi ⟨toK q, q, hq, rfl⟩ = ⟨q, hq⟩ :=
        Subtype.ext (toK_inj (heCi ⟨toK q, q, hq, rfl⟩))
      change aug i (eCi ⟨toK q, q, hq, rfl⟩) = q.coeff 0
      rw [this]; rfl
    let _ : Algebra Ci (bK i) :=
      (Subalgebra.inclusion (le_subalgAway Ci (gK_mem_coneK i))).toRingHom.toAlgebra
    have _ : IsLocalization.Away (⟨gK i, gK_mem_coneK i⟩ : Ci) (bK i) :=
      isLocalization_subalgAway Ci (gK_mem_coneK i) (gK_ne_zero i)
    have haug_g : IsUnit (augCi ⟨gK i, gK_mem_coneK i⟩) := by
      have : augCi ⟨gK i, gK_mem_coneK i⟩ = -1 :=
        (haugCi (gElt i) (gElt_mem i)).trans (aug_gElt i)
      rw [this]; exact IsUnit.mk0 (-1 : ℂ) (by norm_num)
    let augBi : bK i →+* ℂ := IsLocalization.Away.lift (⟨gK i, gK_mem_coneK i⟩ : Ci) haug_g
    have hker_prime : (RingHom.ker augBi).IsPrime := RingHom.ker_isPrime augBi
    let Ji : Ideal (bK i) := specIdeal (bK i) (J.comap (glueY.ι (some i)))
    have hDomBi : IsDomain (bK i) :=
      Function.Injective.isDomain (bK i).val.toRingHom Subtype.val_injective
    have hOpenBi : IsOpenImmersion (glueY.ι (some i) : specOf (bK i) ⟶ Yvar) :=
      glueY.ι_isOpenImmersion (some i)
    obtain ⟨b, hbP, hLoc, hhLoc0, hJi_loc⟩ :=
      @locally_principal_on_spec Yvar instIsIntegralY J hJ (bK i) inferInstance hDomBi
        (glueY.ι (some i)) hOpenBi ⟨RingHom.ker augBi, hker_prime⟩
    have hb_aug : augBi b ≠ 0 := hbP
    rcases b with ⟨bk, kb, hkb⟩
    rcases hkb with ⟨s₀, hs₀, hs₀_eq⟩
    have hs₀_aug : s₀.coeff 0 ≠ 0 := by
      intro h0
      apply hb_aug
      have hmul : augBi (⟨gK i, le_subalgAway _ _ (gK_mem_coneK i)⟩ ^ kb *
          ⟨bk, kb, s₀, hs₀, hs₀_eq⟩) =
          augCi ⟨toK s₀, s₀, hs₀, rfl⟩ := by
        have heq : (⟨gK i, le_subalgAway _ _ (gK_mem_coneK i)⟩ ^ kb *
            ⟨bk, kb, s₀, hs₀, hs₀_eq⟩ : bK i) =
            algebraMap Ci (bK i) ⟨toK s₀, s₀, hs₀, rfl⟩ := Subtype.ext hs₀_eq.symm
        rw [heq]; exact IsLocalization.Away.lift_eq _ haug_g _
      rw [haugCi s₀ hs₀, h0, map_mul, map_pow] at hmul
      have hg1 : augBi ⟨gK i, le_subalgAway _ _ (gK_mem_coneK i)⟩ = -1 := by
        exact (IsLocalization.Away.lift_eq _ haug_g ⟨gK i, gK_mem_coneK i⟩).trans
          ((haugCi (gElt i) (gElt_mem i)).trans (aug_gElt i))
      rw [hg1] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero kb (by norm_num))
    let s : RT := s₀ * gElt i
    have hs_mem : s ∈ coneSubalg (coneRays i) := Subalgebra.mul_mem _ hs₀ (gElt_mem i)
    have hs_aug : s.coeff 0 ≠ 0 := by
      change aug i (⟨s₀, hs₀⟩ * ⟨gElt i, gElt_mem i⟩) ≠ 0
      rw [map_mul, aug_gElt i]; exact mul_ne_zero hs₀_aug (by norm_num)
    have hs0 : s ≠ 0 := fun h => hs_aug (by simp [h])
    have hs_dvd : gElt i ∣ s := dvd_mul_left (gElt i) s₀
    let bElt : bK i := ⟨bk, kb, s₀, hs₀, hs₀_eq⟩
    have hb_inv_of_s : ∀ (S : Subalgebra ℂ K) (hB : bK i ≤ S),
        (toK s)⁻¹ ∈ S → (bElt : K)⁻¹ ∈ S := by
      intro S hB hsinv
      have hbk : toK s = gK i ^ (kb + 1) * bk := by
        have hs₀' : toK s₀ = gK i ^ kb * bk := hs₀_eq
        simp only [s, map_mul, pow_succ]
        change toK s₀ * gK i = gK i ^ kb * gK i * bk
        rw [hs₀']; ring
      have hbk0 : bk ≠ 0 := fun h => toK_ne_zero hs0 (by rw [hbk, h, mul_zero])
      have he : bk⁻¹ = gK i ^ (kb + 1) * (toK s)⁻¹ := by
        rw [hbk, mul_inv, mul_inv_cancel_left₀ (pow_ne_zero _ (gK_ne_zero i))]
      rw [he]
      exact S.mul_mem (S.pow_mem (hB (le_subalgAway _ _ (gK_mem_coneK i))) _) hsinv
    -- Extract a generator `h ∈ coneSubalg (coneRays i) \ {0}` for `Ji` whenever `toK s` is inverted
    obtain ⟨⟨hB0, sk⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers bElt) hLoc
    rcases sk with ⟨_, kh, rfl⟩
    have hhB0_ne : (hB0 : K) ≠ 0 := by
      intro h0; apply hhLoc0
      have : hB0 = 0 := Subtype.ext h0
      simp [this]
    rcases hB0 with ⟨hk, lh, h, hh_mem, hh_eq⟩
    have hh0 : h ≠ 0 := fun h0 => hhB0_ne (by
      have : toK h = 0 := by simp [h0]
      exact (mul_eq_zero.mp (hh_eq.symm.trans this)).resolve_left (pow_ne_zero lh (gK_ne_zero i)))
    have hJi_gen : ∀ (S : Subalgebra ℂ K) (hB : bK i ≤ S) (hsinv : (toK s)⁻¹ ∈ S),
        specIdeal S (J.comap (specIncl hB ≫ glueY.ι (some i))) =
          Ideal.span {(⟨toK h, hB (le_subalgAway _ (gK_mem_coneK i) ⟨h, hh_mem, rfl⟩)⟩ : S)} := by
      intro S hB hsinv
      have hbu : IsUnit ((Subalgebra.inclusion hB).toRingHom bElt) :=
        isUnit_iff_exists_inv.mpr ⟨⟨(bElt : K)⁻¹, hb_inv_of_s S hB hsinv⟩,
          Subtype.ext (mul_inv_cancel₀ (fun h0 => hb_aug (by
            have hb0 : bElt = 0 := Subtype.ext h0
            exact (congr_arg augBi hb0).trans (map_zero augBi))))⟩
      have hcc : specIdeal S (J.comap (specIncl hB ≫ glueY.ι (some i))) =
          Ideal.map (Subalgebra.inclusion hB).toRingHom Ji :=
        (congr_arg (specIdeal S)
          (Scheme.IdealSheafData.comap_comp J (specIncl hB) (glueY.ι (some i)))).trans
          (specIdeal_comap (Subalgebra.inclusion hB).toRingHom (J.comap (glueY.ι (some i))))
      rw [hcc]
      have hsp1 : Ideal.map (Subalgebra.inclusion hB).toRingHom Ji =
          Ideal.span {(Subalgebra.inclusion hB).toRingHom ⟨hk, lh, h, hh_mem, hh_eq⟩} :=
        ideal_map_eq_span_of_away (Subalgebra.inclusion hB).toRingHom Ji bElt
          ⟨hk, lh, h, hh_mem, hh_eq⟩ kh hbu hJi_loc
      change Ideal.map (Subalgebra.inclusion hB).toRingHom Ji = _
      rw [hsp1]
      let gS : S := ⟨gK i, hB (le_subalgAway _ (gK_mem_coneK i) (gK_mem_coneK i))⟩
      let gInvS : S := ⟨(gK i)⁻¹, hB (inv_mem_subalgAway _ (gK_mem_coneK i) (gK_ne_zero i))⟩
      have hgu : IsUnit (gS ^ lh) :=
        (isUnit_iff_exists_inv.mpr ⟨gInvS, Subtype.ext (mul_inv_cancel₀ (gK_ne_zero i))⟩).pow lh
      let hGen : S := ⟨toK h, hB (le_subalgAway _ (gK_mem_coneK i) ⟨h, hh_mem, rfl⟩)⟩
      have hrel : hGen = gS ^ lh * (Subalgebra.inclusion hB).toRingHom
          ⟨hk, lh, h, hh_mem, hh_eq⟩ := Subtype.ext hh_eq
      exact span_eq_of_isUnit_mul (gS ^ lh) hGen _ hgu hrel
    -- Compare `f` and `h` on `S_cmp := subalgAway rtK (toK s)`
    let Scmp := subalgAway rtK (toK s) ⟨s, trivial, rfl⟩
    have hgi_inv_Scmp : (gK i)⁻¹ ∈ Scmp := by
      rcases hs_dvd with ⟨c, hc⟩
      refine ⟨1, c, trivial, ?_⟩
      have h0 := gK_ne_zero i
      have he : toK s ^ 1 * (gK i)⁻¹ = toK c := by
        rw [pow_one, hc, map_mul]; change gK i * toK c * (gK i)⁻¹ = toK c; field_simp
      exact he.symm
    have hB_Scmp : bK i ≤ Scmp := subalgAway_le (gK_ne_zero i)
      (fun _ ⟨q, _, hq⟩ => le_subalgAway _ _ ⟨q, trivial, hq⟩) hgi_inv_Scmp
    have hrt_Scmp : CY none ≤ Scmp := le_subalgAway rtK ⟨s, trivial, rfl⟩
    have hV_le : subalgAway (CY none) (locK none (some i)) (locK_mem_CY none (some i)) ≤
        Scmp := subalgAway_le (locK_ne_zero none (some i)) hrt_Scmp (by
      change (gK i ^ 2)⁻¹ ∈ Scmp; rw [← inv_pow]; exact Scmp.pow_mem hgi_inv_Scmp 2)
    have hmorph_eq : specIncl hB_Scmp ≫ glueY.ι (some i) = specIncl hrt_Scmp ≫ glueY.ι none :=
      (glueY_comp_eq_of_le none (some i) Scmp hrt_Scmp hB_Scmp hV_le).symm
    have hs_inv_Scmp : (toK s)⁻¹ ∈ Scmp := inv_mem_subalgAway rtK ⟨s, trivial, rfl⟩
      (toK_ne_zero hs0)
    have hspan_eq :
        Ideal.span {(⟨toK h, hB_Scmp (le_subalgAway _ (gK_mem_coneK i)
          ⟨h, hh_mem, rfl⟩)⟩ : Scmp)} =
        Ideal.span {(⟨toK f, 0, by simpa using ⟨f, trivial, rfl⟩⟩ : Scmp)} :=
      (hJi_gen Scmp hB_Scmp hs_inv_Scmp).symm.trans
        ((congr_arg (fun g => specIdeal Scmp (J.comap g)) hmorph_eq).trans (hJ_rt_sub s hs0))
    have hf_in_h : (⟨toK f, 0, by simpa using ⟨f, trivial, rfl⟩⟩ : Scmp) ∈
        Ideal.span {(⟨toK h, hB_Scmp (le_subalgAway _ (gK_mem_coneK i)
          ⟨h, hh_mem, rfl⟩)⟩ : Scmp)} := by
      rw [hspan_eq]; exact Ideal.subset_span rfl
    have hh_in_f : (⟨toK h, hB_Scmp (le_subalgAway _ (gK_mem_coneK i)
          ⟨h, hh_mem, rfl⟩)⟩ : Scmp) ∈
        Ideal.span {(⟨toK f, 0, by simpa using ⟨f, trivial, rfl⟩⟩ : Scmp)} := by
      rw [← hspan_eq]; exact Ideal.subset_span rfl
    obtain ⟨p₁, hp₁⟩ := Ideal.mem_span_singleton.mp hf_in_h
    obtain ⟨p₂, hp₂⟩ := Ideal.mem_span_singleton.mp hh_in_f
    have hp₁' : toK h * p₁.1 = toK f := (congr_arg Subtype.val hp₁).symm
    have hp₂' : toK f * p₂.1 = toK h := (congr_arg Subtype.val hp₂).symm
    let p1k : K := p₁.1
    let p2k : K := p₂.1
    obtain ⟨n₁, a₁, -, ha₁⟩ := p₁.2
    obtain ⟨n₂, b₂, -, hb₂⟩ := p₂.2
    let n : ℕ := n₁ + n₂
    let a : RT := s ^ n₂ * a₁
    let b : RT := s ^ n₁ * b₂
    have hha : h * a = f * s ^ n := toK_inj (by
      have ha₁' : toK a₁ = toK s ^ n₁ * p1k := ha₁
      simp only [a, n, pow_add, map_mul, map_pow]
      linear_combination toK s ^ n₂ * toK h * ha₁' + toK s ^ n₁ * toK s ^ n₂ * hp₁')
    have hfb : f * b = h * s ^ n := toK_inj (by
      have hb₂' : toK b₂ = toK s ^ n₂ * p2k := hb₂
      simp only [b, n, pow_add, map_mul, map_pow]
      linear_combination toK s ^ n₁ * toK f * hb₂' + toK s ^ n₁ * toK s ^ n₂ * hp₂')
    have hab : a * b = s ^ (2 * n) := mul_left_cancel₀ hh0 (by
      calc h * (a * b) = (h * a) * b := by ring
        _ = (f * b) * s ^ n := by rw [hha]; ring
        _ = h * s ^ (2 * n) := by rw [hfb, two_mul, pow_add]; ring)
    have hab_cone : a * b ∈ coneSubalg (coneRays i) :=
      hab ▸ Subalgebra.pow_mem _ hs_mem (2 * n)
    have hab_zero : (0 : Z3) ∈ (a * b).coeff.support := by
      rw [hab, Finsupp.mem_support_iff]
      change aug i (⟨s, hs_mem⟩ ^ (2 * n)) ≠ 0
      rw [map_pow]; exact pow_ne_zero (2 * n) hs_aug
    obtain ⟨m, ha'_mem, ha'_0, hb'_mem, hb'_0⟩ := factor_of_mul_cone i hab_cone hab_zero
    let a' : RT := mon (-m) * a
    let b' : RT := mon m * b
    let fi : RT := mon (-m) * f
    have hfib' : fi * b' = h * s ^ n := by
      calc fi * b' = (mon (-m) * mon m) * (f * b) := by ring
        _ = h * s ^ n := by rw [← mon_add, neg_add_cancel, mon_zero, one_mul, hfb]
    have hfi_mem : fi ∈ coneSubalg (coneRays i) :=
      mem_cone_of_mul i (hfib' ▸ Subalgebra.mul_mem _ hh_mem (Subalgebra.pow_mem _ hs_mem n))
        hb'_mem hb'_0
    let t : RT := s * a' * b'
    have ht_mem : t ∈ coneSubalg (coneRays i) :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hs_mem ha'_mem) hb'_mem
    have ht_0 : (0 : Z3) ∈ t.coeff.support := by
      rw [Finsupp.mem_support_iff]
      change aug i (⟨s, hs_mem⟩ * ⟨a', ha'_mem⟩ * ⟨b', hb'_mem⟩) ≠ 0
      rw [map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero hs_aug (Finsupp.mem_support_iff.mp ha'_0))
        (Finsupp.mem_support_iff.mp hb'_0)
    have ht_dvd : gElt i ∣ t := hs_dvd.trans (dvd_mul_of_dvd_left (dvd_mul_right s a') b')
    refine ⟨m, t, hfi_mem, ht_mem, ht_0, ht_dvd, fun S hB ht_inv => ?_⟩
    have ha'0 : a' ≠ 0 := fun h0 => by
      have hm0 : 0 ∈ (0 : RT).coeff.support := h0 ▸ ha'_0; simp at hm0
    have hb'0 : b' ≠ 0 := fun h0 => by
      have hm0 : 0 ∈ (0 : RT).coeff.support := h0 ▸ hb'_0; simp at hm0
    have hs_inv : (toK s)⁻¹ ∈ S := by
      have : (toK s)⁻¹ = toK (a' * b') * (toK t)⁻¹ := by
        simp only [t, map_mul]
        have := toK_ne_zero hs0; have := toK_ne_zero ha'0; have := toK_ne_zero hb'0
        field_simp
      rw [this]
      exact S.mul_mem (hB (le_subalgAway _ _ ⟨a' * b', Subalgebra.mul_mem _ ha'_mem hb'_mem, rfl⟩))
        ht_inv
    have hb'_inv : (toK b')⁻¹ ∈ S := by
      have : (toK b')⁻¹ = toK (s * a') * (toK t)⁻¹ := by
        simp only [t, map_mul]
        have := toK_ne_zero hs0; have := toK_ne_zero ha'0; have := toK_ne_zero hb'0
        field_simp
      rw [this]
      exact S.mul_mem (hB (le_subalgAway _ _ ⟨s * a', Subalgebra.mul_mem _ hs_mem ha'_mem, rfl⟩))
        ht_inv
    rw [hJi_gen S hB hs_inv]
    let hS : S := ⟨toK h, hB (le_subalgAway _ _ ⟨h, hh_mem, rfl⟩)⟩
    let fiS : S := ⟨toK fi, hB (le_subalgAway _ _ ⟨fi, hfi_mem, rfl⟩)⟩
    let sS : S := ⟨toK s, hB (le_subalgAway _ _ ⟨s, hs_mem, rfl⟩)⟩
    let b'S : S := ⟨toK b', hB (le_subalgAway _ _ ⟨b', hb'_mem, rfl⟩)⟩
    have hrel : fiS * b'S = hS * sS ^ n := Subtype.ext (by
      change toK fi * toK b' = toK h * toK s ^ n
      rw [← map_pow, ← map_mul, ← map_mul, hfib'])
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨b'S * ⟨(toK s)⁻¹, hs_inv⟩ ^ n, Subtype.ext (by
        have h1 : toK fi * toK b' = toK h * toK s ^ n := congr_arg Subtype.val hrel
        change toK h = toK fi * (toK b' * (toK s)⁻¹ ^ n)
        rw [← mul_assoc, h1, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero n (toK_ne_zero hs0)), mul_one])⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨sS ^ n * ⟨(toK b')⁻¹, hb'_inv⟩, Subtype.ext (by
        have h1 : toK fi * toK b' = toK h * toK s ^ n := congr_arg Subtype.val hrel
        change toK fi = toK h * (toK s ^ n * (toK b')⁻¹)
        rw [← mul_assoc, ← h1, mul_assoc, mul_inv_cancel₀ (toK_ne_zero hb'0), mul_one])⟩
  choose m t hfi_mem ht_mem ht_0 ht_dvd ht_gen using hchart
  -- Step 3: Compare `f_i` and `f_j` on shared rays `r ∈ coneRays i ∩ coneRays j`.
  have hle_ray : ∀ (i j : Fin 6), ∀ r ∈ coneRays i ∩ coneRays j,
      dotZ (m j) (ray r) ≤ dotZ (m i) (ray r) := by
    intro i j r hr
    have hri : r ∈ coneRays i := (Finset.mem_inter.mp hr).1
    have hrj : r ∈ coneRays j := (Finset.mem_inter.mp hr).2
    have hti0 : t i ≠ 0 := fun h => by have h0 := ht_0 i; simp [h] at h0
    have htj0 : t j ≠ 0 := fun h => by have h0 := ht_0 j; simp [h] at h0
    let tij : RT := t i * t j
    have htij0 : tij ≠ 0 := mul_ne_zero hti0 htj0
    have htij_mem : tij ∈ coneSubalg (coneRays i ∩ coneRays j) :=
      Subalgebra.mul_mem _ (coneSubalg_anti Finset.inter_subset_left (ht_mem i))
        (coneSubalg_anti Finset.inter_subset_right (ht_mem j))
    let Sij := subalgAway (coneK (coneRays i ∩ coneRays j)) (toK tij) ⟨tij, htij_mem, rfl⟩
    have hti_inv : (toK (t i))⁻¹ ∈ Sij := ⟨1, t j,
      coneSubalg_anti Finset.inter_subset_right (ht_mem j), by
      change toK (t j) = toK tij ^ 1 * (toK (t i))⁻¹
      simp only [tij, pow_one, map_mul]
      have := toK_ne_zero hti0; field_simp⟩
    have htj_inv : (toK (t j))⁻¹ ∈ Sij := ⟨1, t i,
      coneSubalg_anti Finset.inter_subset_left (ht_mem i), by
      change toK (t i) = toK tij ^ 1 * (toK (t j))⁻¹
      simp only [tij, pow_one, map_mul]
      have := toK_ne_zero htj0; field_simp⟩
    have hgi_inv : (gK i)⁻¹ ∈ Sij := by
      rcases ht_dvd i with ⟨ci, hci⟩
      have hci_mem : ci ∈ coneSubalg (coneRays i) := by
        have htm := ht_mem i; rw [hci, mul_comm] at htm
        have hg0 : (0 : Z3) ∈ (gElt i).coeff.support := by
          rw [Finsupp.mem_support_iff]; change aug i ⟨gElt i, gElt_mem i⟩ ≠ 0
          rw [aug_gElt]; norm_num
        exact mem_cone_of_mul i htm (gElt_mem i) hg0
      have hci0 : ci ≠ 0 := fun h0 => hti0 (by simp [hci, h0])
      have : (gK i)⁻¹ = toK ci * (toK (t i))⁻¹ := by
        rw [hci, map_mul]; change (gK i)⁻¹ = toK ci * (gK i * toK ci)⁻¹
        have := gK_ne_zero i; have := toK_ne_zero hci0; field_simp
      rw [this]
      exact Sij.mul_mem
        (le_subalgAway _ _ ⟨ci, coneSubalg_anti Finset.inter_subset_left hci_mem, rfl⟩) hti_inv
    have hgj_inv : (gK j)⁻¹ ∈ Sij := by
      rcases ht_dvd j with ⟨cj, hcj⟩
      have hcj_mem : cj ∈ coneSubalg (coneRays j) := by
        have := ht_mem j; rw [hcj, mul_comm] at this
        have hg0 : (0 : Z3) ∈ (gElt j).coeff.support := by
          rw [Finsupp.mem_support_iff]; change aug j ⟨gElt j, gElt_mem j⟩ ≠ 0
          rw [aug_gElt]; norm_num
        exact mem_cone_of_mul j this (gElt_mem j) hg0
      have hcj0 : cj ≠ 0 := fun h0 => htj0 (by simp [hcj, h0])
      have : (gK j)⁻¹ = toK cj * (toK (t j))⁻¹ := by
        rw [hcj, map_mul]; change (gK j)⁻¹ = toK cj * (gK j * toK cj)⁻¹
        have := gK_ne_zero j; have := toK_ne_zero hcj0; field_simp
      rw [this]
      exact Sij.mul_mem
        (le_subalgAway _ _ ⟨cj, coneSubalg_anti Finset.inter_subset_right hcj_mem, rfl⟩) htj_inv
    have hBi : bK i ≤ Sij := subalgAway_le (gK_ne_zero i)
      (by rintro _ ⟨q, hq, rfl⟩
          exact le_subalgAway _ _ ⟨q, coneSubalg_anti Finset.inter_subset_left hq, rfl⟩) hgi_inv
    have hBj : bK j ≤ Sij := subalgAway_le (gK_ne_zero j)
      (by rintro _ ⟨q, hq, rfl⟩
          exact le_subalgAway _ _ ⟨q, coneSubalg_anti Finset.inter_subset_right hq, rfl⟩) hgj_inv
    have hV_le : subalgAway (CY (some i)) (locK (some i) (some j))
        (locK_mem_CY (some i) (some j)) ≤ Sij := by
      rw [show subalgAway (CY (some i)) (locK (some i) (some j)) _ =
          subalgAway (coneK (coneRays i ∩ coneRays j)) (gK i * gK j) _ from away_bK_some' i j]
      refine subalgAway_le (mul_ne_zero (gK_ne_zero i) (gK_ne_zero j)) (le_subalgAway _ _) ?_
      rw [mul_inv]; exact Sij.mul_mem hgi_inv hgj_inv
    have hmorph : specIncl hBi ≫ glueY.ι (some i) = specIncl hBj ≫ glueY.ι (some j) :=
      glueY_comp_eq_of_le (some i) (some j) Sij hBi hBj hV_le
    have hsp := (ht_gen i Sij hBi hti_inv).symm.trans
      ((congr_arg (fun g => specIdeal Sij (J.comap g)) hmorph).trans (ht_gen j Sij hBj htj_inv))
    let genI : Sij := ⟨toK (mon (-m i) * f),
      hBi (le_subalgAway _ (gK_mem_coneK i) ⟨mon (-m i) * f, hfi_mem i, rfl⟩)⟩
    let genJ : Sij := ⟨toK (mon (-m j) * f),
      hBj (le_subalgAway _ (gK_mem_coneK j) ⟨mon (-m j) * f, hfi_mem j, rfl⟩)⟩
    have hmem_fj : genJ ∈ Ideal.span {genI} := hsp.symm ▸ Ideal.subset_span rfl
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem_fj
    rcases q with ⟨qk, N, p, hp_mem, hp_eq⟩
    have hrel : mon (-m i) * f * p = mon (-m j) * f * tij ^ N := toK_inj (by
      have hq' : toK (mon (-m i) * f) * qk = toK (mon (-m j) * f) :=
        (congr_arg Subtype.val hq).symm
      have hp' : toK p = toK tij ^ N * qk := hp_eq
      simp only [map_mul, map_pow] at hq' ⊢
      linear_combination toK (mon (-m i)) * toK f * hp' + toK tij ^ N * hq')
    have hfi0 : mon (-m i) * f ≠ 0 := mul_ne_zero (mon_ne_zero _) hf0
    have hfj0 : mon (-m j) * f ≠ 0 := mul_ne_zero (mon_ne_zero _) hf0
    have hp0 : p ≠ 0 := fun h0 => mul_ne_zero hfj0 (pow_ne_zero N htij0) (by simpa [h0] using hrel)
    have hord_lhs : ordRay r (mon (-m i) * f * p) (mul_ne_zero hfi0 hp0) =
        -dotZ (m i) (ray r) + ordRay r f hf0 + ordRay r p hp0 := by
      rw [ordRay_mul r hfi0 hp0, ordRay_mon_mul r (-m i) hf0, dotZ_neg_left]
    have hord_rhs : ordRay r (mon (-m j) * f * tij ^ N)
        (mul_ne_zero hfj0 (pow_ne_zero N htij0)) =
        -dotZ (m j) (ray r) + ordRay r f hf0 := by
      rw [ordRay_mul r hfj0 (pow_ne_zero N htij0), ordRay_mon_mul r (-m j) hf0,
        dotZ_neg_left, ordRay_pow r htij0 N, ordRay_mul r hti0 htj0,
        ordRay_eq_zero_of_zero_mem (ht_mem i) (ht_0 i) hri,
        ordRay_eq_zero_of_zero_mem (ht_mem j) (ht_0 j) hrj]
      ring
    have hp_nn : 0 ≤ ordRay r p hp0 := (mem_coneSubalg_iff_ordRay hp0).mp hp_mem r hr
    have heq_ord : ordRay r (mon (-m i) * f * p) (mul_ne_zero hfi0 hp0) =
        ordRay r (mon (-m j) * f * tij ^ N) (mul_ne_zero hfj0 (pow_ne_zero N htij0)) := by
      congr 1
    linarith
  -- Step 4: `Pic(Y) = 0` gives `m i = m 0`, hence `f = c · mon (m 0)` is a unit and `J0 = ⊤`.
  have hm_eq : ∀ i : Fin 6, m i = m 0 := pic_zero fun i j r hr =>
    le_antisymm (hle_ray j i r (Finset.inter_comm (coneRays i) (coneRays j) ▸ hr))
      (hle_ray i j r hr)
  let f₀ : RT := mon (-m 0) * f
  have hf₀_supp : ∀ u ∈ f₀.coeff.support, u = 0 := fun u hu =>
    inter_coneMon_eq_zero fun i => by
      have hmi := hfi_mem i; rw [hm_eq i] at hmi; exact hmi u hu
  have hf₀_unit : IsUnit f₀ := by
    have hf₀_eq : f₀ = AddMonoidAlgebra.single 0 (f₀.coeff 0) := by
      apply AddMonoidAlgebra.coeff_injective
      ext u
      by_cases hu : u = 0
      · subst hu; simp
      · have hnot : u ∉ f₀.coeff.support := fun h => hu (hf₀_supp u h)
        rw [Finsupp.notMem_support_iff.mp hnot]
        simp [hu]
    have hc0 : f₀.coeff 0 ≠ 0 := fun h =>
      mul_ne_zero (mon_ne_zero (-m 0)) hf0 (by change f₀ = 0; rw [hf₀_eq, h]; simp)
    rw [hf₀_eq]
    exact isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single 0 (f₀.coeff 0)⁻¹, by
      rw [AddMonoidAlgebra.single_mul_single, add_zero, mul_inv_cancel₀ hc0]; rfl⟩
  have hf_unit : IsUnit f := by
    have : f = mon (m 0) * f₀ := by
      simp only [f₀, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul]
    rw [this]
    exact (isUnit_iff_exists_inv.mpr ⟨mon (-m 0),
      by rw [← mon_add, add_neg_cancel, mon_zero]⟩).mul hf₀_unit
  rw [show specIdeal RT (J.comap _) = J0 from rfl, hJ0, Ideal.span_singleton_eq_top.mpr hf_unit]

lemma no_ringHom_RT_to_locA0 (a : A0) (ha_ev : ev a.1 ≠ 0)
    (ψ : RT →+* Localization.Away a)
    (hψ_ext : ∀ x : A0, ψ x.1 = algebraMap A0 (Localization.Away a) x) : False := by
  let t0 : RT := mon (Pi.single 0 1) - 1
  have ht0_ev : ev t0 = 0 := by
    rw [map_sub, ev_mon, map_one, sub_self]
  have ht0_der : der 0 t0 = 1 := by
    rw [map_sub, der_mon, der_one]; simp
  have ht2_mem : t0 ^ 2 ∈ A0 := by
    rw [sq]; exact mul_mem_A0_of_ev_zero ht0_ev ht0_ev
  have ht3_mem : t0 ^ 3 ∈ A0 := by
    rw [pow_succ, sq]; exact mul_mem_A0_of_ev_zero (by simp [ht0_ev]) ht0_ev
  have ht0_ne : t0 ≠ 0 := fun h => one_ne_zero (by rw [← ht0_der, h, map_zero])
  obtain ⟨⟨u, s⟩, hu⟩ := IsLocalization.surj (Submonoid.powers a) (ψ t0)
  rcases s with ⟨_, k, rfl⟩
  have hrel : algebraMap A0 (Localization.Away a) (⟨t0 ^ 2, ht2_mem⟩ * u) =
      algebraMap A0 (Localization.Away a) (⟨t0 ^ 3, ht3_mem⟩ * a ^ k) := by
    rw [map_mul, map_mul, ← hu, ← mul_assoc, ← hψ_ext ⟨t0 ^ 2, ht2_mem⟩,
      ← hψ_ext ⟨t0 ^ 3, ht3_mem⟩, ← map_mul, ← pow_succ]
  obtain ⟨⟨_, m, rfl⟩, hEqA0⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) _).mp hrel
  have hEqRT : t0 ^ 2 * (a.1 ^ m * u.1) = t0 ^ 2 * (a.1 ^ m * a.1 ^ k * t0) := by
    have h0 := congr_arg Subtype.val hEqA0
    change a.1 ^ m * (t0 ^ 2 * u.1) = a.1 ^ m * (t0 ^ 3 * a.1 ^ k) at h0
    linear_combination h0
  have hcancel : a.1 ^ m * u.1 = a.1 ^ (m + k) * t0 :=
    mul_left_cancel₀ (pow_ne_zero 2 ht0_ne)
      (by rw [pow_add]; exact hEqRT)
  have hu_A0 : a.1 ^ m * u.1 ∈ A0 := A0.mul_mem (A0.pow_mem a.2 m) u.2
  have hder0 : der 0 (a.1 ^ (m + k) * t0) = 0 := hcancel ▸ hu_A0 0
  rw [der_mul, ht0_ev, mul_zero, zero_add, ht0_der, mul_one, map_pow] at hder0
  exact pow_ne_zero (m + k) ha_ev hder0

noncomputable def eA0_CX : A0 ≃+* CX none := (subalgMapEquiv A0).toRingEquiv

lemma exists_a0_ev_ne_zero (I : Xvar.IdealSheafData)
    (hJ : OMA.S_mo_472420.IsInvertibleIdealSheaf (I.comap πYX)) :
    ∃ a : A0,
      a ∈ specIdeal A0 (I.comap (Spec.map (CommRingCat.ofHom eA0_CX.symm.toRingHom) ≫
        glueX.ι none)) ∧ ev a.1 ≠ 0 := by
  let eRT : RT ≃+* CY none := eRT_CY
  let ιRT : specOf RT ⟶ Yvar := Spec.map (CommRingCat.ofHom eRT.symm.toRingHom) ≫ glueY.ι none
  have hJ0_top : specIdeal RT ((I.comap πYX).comap ιRT) = ⊤ :=
    invertible_on_Yvar_trivial (I.comap πYX) hJ
  let eA0 : A0 ≃+* CX none := eA0_CX
  let ιA0 : specOf A0 ⟶ Xvar := Spec.map (CommRingCat.ofHom eA0.symm.toRingHom) ≫ glueX.ι none
  let I0 : Ideal A0 := specIdeal A0 (I.comap ιA0)
  have hfac : ιRT ≫ πYX = Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫ ιA0 := by
    have hL : ιRT ≫ πYX =
        (Spec.map (CommRingCat.ofHom eRT.symm.toRingHom) ≫ πChart none) ≫ glueX.ι none :=
      (Category.assoc _ _ _).trans
        ((congr_arg _ (ι_πYX none)).trans (Category.assoc _ _ _).symm)
    have hR : Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫ ιA0 =
        (Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom eA0.symm.toRingHom)) ≫ glueX.ι none :=
      (Category.assoc _ _ _).symm
    rw [hL, hR]; congr 1
    refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => eRT.injective (Subtype.ext ?_))
    change (eRT (eRT.symm _) : K) = (eRT (A0.val (eA0.symm x)) : K)
    rw [eRT.apply_symm_apply]
    exact (congr_arg Subtype.val (eA0.apply_symm_apply x)).symm
  have hmap_I0 : Ideal.map A0.val.toRingHom I0 = ⊤ := by
    have hc : specIdeal RT ((I.comap πYX).comap ιRT) = Ideal.map A0.val.toRingHom I0 := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac, Scheme.IdealSheafData.comap_comp]
      exact specIdeal_comap A0.val.toRingHom (I.comap ιA0)
    exact hc.symm.trans hJ0_top
  have hev_top : Ideal.map (ev.comp A0.val.toRingHom) I0 = ⊤ := by
    rw [← Ideal.map_map, hmap_I0, Ideal.map_top]
  by_contra hall
  push Not at hall
  have hle : Ideal.map (ev.comp A0.val.toRingHom) I0 ≤ ⊥ :=
    Ideal.map_le_iff_le_comap.mpr fun a ha => Ideal.mem_bot.mpr (hall a ha)
  exact one_ne_zero (Ideal.mem_bot.mp (hle (hev_top ▸ trivial)))

lemma invertible_away_of_mem {Z : Scheme.{0}} {R : Type} [CommRing R] (I : Z.IdealSheafData)
    (ι : specOf R ⟶ Z) {a : R} (ha : a ∈ specIdeal R (I.comap ι)) :
    OMA.S_mo_472420.IsInvertibleIdealSheaf
      (I.comap (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) ≫ ι)) := by
  refine invertible_of_specIdeal_top ?_
  rw [Scheme.IdealSheafData.comap_comp, specIdeal_comap, eq_top_iff]
  have hu : IsUnit (algebraMap R (Localization.Away a) a) :=
    IsLocalization.map_units (Localization.Away a) (⟨a, ⟨1, pow_one a⟩⟩ : Submonoid.powers a)
  have htop := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu
  rw [htop]

lemma ringHom_of_spec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (i : A →+* B) (α : A →+* C) (h0 : specOf C ⟶ specOf B)
    (hh0 : h0 ≫ Spec.map (CommRingCat.ofHom i) = Spec.map (CommRingCat.ofHom α)) :
    ∃ ψ : B →+* C, ∀ x : A, ψ (i x) = α x := by
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ h0.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of C)).hom).hom, fun x => ?_⟩
  have hcomp : CommRingCat.ofHom i ≫ ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ h0.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of C)).hom) = CommRingCat.ofHom α := by
    have happ : (Spec.map (CommRingCat.ofHom i)).appTop ≫ h0.appTop =
        (Spec.map (CommRingCat.ofHom α)).appTop := by rw [← hh0]; rfl
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
      ← Category.assoc ((Spec.map _).appTop), happ, ← Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ConcreteCategory.congr_hom hcomp x

lemma not_isBlowupAlong_πYX (I : Xvar.IdealSheafData)
    (hB : OMA.S_mo_472420.IsBlowupAlong πYX I) : False := by
  let eRT : RT ≃+* CY none := eRT_CY
  let eA0 : A0 ≃+* CX none := eA0_CX
  let ιA0 : specOf A0 ⟶ Xvar := Spec.map (CommRingCat.ofHom eA0.symm.toRingHom) ≫ glueX.ι none
  obtain ⟨a, haI0, ha_ev⟩ := exists_a0_ev_ne_zero I hB.1
  let gMor : specOf (Localization.Away a) ⟶ Xvar :=
    Spec.map (CommRingCat.ofHom (algebraMap A0 (Localization.Away a))) ≫ ιA0
  have hg_inv : OMA.S_mo_472420.IsInvertibleIdealSheaf (I.comap gMor) :=
    invertible_away_of_mem I ιA0 haI0
  obtain ⟨hMor, hhMor, -⟩ := hB.2 (specOf (Localization.Away a)) gMor hg_inv
  have hrange : Set.range hMor ⊆ Set.range (glueY.ι none) := by
    rintro _ ⟨z, rfl⟩
    change hMor z ∈ (glueY.ι none).opensRange
    rw [← πYX_preimage none]
    change (hMor ≫ πYX) z ∈ Set.range (glueX.ι none)
    rw [hhMor]
    exact ⟨_, rfl⟩
  let h0 : specOf (Localization.Away a) ⟶ specOf RT :=
    IsOpenImmersion.lift (glueY.ι none) hMor hrange ≫ Spec.map (CommRingCat.ofHom eRT.toRingHom)
  have hh0 : h0 ≫ Spec.map (CommRingCat.ofHom A0.val.toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap A0 (Localization.Away a))) := by
    have _ : IsIso (Spec.map (CommRingCat.ofHom eA0.symm.toRingHom)) :=
      specMap_isIso_of_ringEquiv eA0.symm
    have hMono1 : Mono (Spec.map (CommRingCat.ofHom eA0.symm.toRingHom)) := inferInstance
    have hMono2 : Mono (glueX.ι none) := inferInstance
    have _ : Mono ιA0 := ⟨fun g₁ g₂ hg =>
      hMono1.right_cancellation g₁ g₂
        (hMono2.right_cancellation _ _
          ((Category.assoc _ _ _).trans (hg.trans (Category.assoc _ _ _).symm)))⟩
    rw [← cancel_mono ιA0]
    have h1 : h0 ≫ Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫ ιA0 = hMor ≫ πYX := by
      have he : Spec.map (CommRingCat.ofHom eRT.toRingHom) ≫
          Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫ ιA0 =
          glueY.ι none ≫ πYX := by
        rw [ι_πYX none]
        have hL : Spec.map (CommRingCat.ofHom eRT.toRingHom) ≫
              Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫ ιA0 =
            (Spec.map (CommRingCat.ofHom eRT.toRingHom) ≫
              (Spec.map (CommRingCat.ofHom A0.val.toRingHom) ≫
                Spec.map (CommRingCat.ofHom eA0.symm.toRingHom))) ≫ glueX.ι none :=
          (congr_arg _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm
        rw [hL]; congr 1
        refine ((congr_arg _ (Spec.map_comp _ _).symm).trans (Spec.map_comp _ _).symm).trans ?_
        congr 1
        refine CommRingCat.hom_ext (RingHom.ext fun x => Subtype.ext ?_)
        have hx : (eA0 (eA0.symm x) : K) = (x : K) :=
          congr_arg Subtype.val (eA0.apply_symm_apply x)
        exact hx
      dsimp only [h0]
      exact (Category.assoc _ _ _).trans
        ((congr_arg (_ ≫ ·) he).trans
          ((Category.assoc _ _ _).symm.trans
            ((IsOpenImmersion.lift_fac (glueY.ι none) hMor hrange) =≫ πYX)))
    rw [Category.assoc, h1, hhMor]
  obtain ⟨ψ, hψ_ext⟩ := ringHom_of_spec_comp A0.val.toRingHom
    (algebraMap A0 (Localization.Away a)) h0 hh0
  exact no_ringHom_RT_to_locA0 a ha_ev ψ hψ_ext

theorem not_main : ¬ (type_of% @OMA.S_mo_472420.main) := by
  intro hmain
  obtain ⟨I, -, hBlowup⟩ := hmain Xvar pX
  obtain ⟨e, he⟩ := normalization_iso_Yvar
  exact not_isBlowupAlong_πYX I (isBlowupAlong_of_iso e he hBlowup)

end Mathoverflow472420

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472420.main) :=
  Mathoverflow472420.not_main
