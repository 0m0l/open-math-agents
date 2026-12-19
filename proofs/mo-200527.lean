import OMAStatements.S_mo_200527
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.Division

open OMA.S_mo_200527

namespace OMA.P_mo_200527

open MvPolynomial

lemma part1 {R : Type} [CommRing R] (P Q A B : R) :
    let F := A * P + B * Q
    let q := Ideal.Quotient.mk (Ideal.span ({F} : Set R))
    F ∈ Ideal.span ({P, Q} : Set R) ∧
    (IsUnit A → Ideal.map q (Ideal.span ({P, Q} : Set R)) = Ideal.span ({q Q} : Set _)) ∧
    (IsUnit B → Ideal.map q (Ideal.span ({P, Q} : Set R)) = Ideal.span ({q P} : Set _)) := by
  intro F q
  have hF : q A * q P + q B * q Q = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  refine ⟨Ideal.mem_span_pair.mpr ⟨A, B, rfl⟩, ?_, ?_⟩
  · rintro ⟨u, rfl⟩
    rw [Ideal.map_span, Set.image_pair]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨-(q (↑u⁻¹ : R) * q B), ?_⟩
        have hu : q (↑u⁻¹ : R) * q (↑u : R) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        linear_combination (q (↑u⁻¹ : R)) * hF - q P * hu
      · exact Ideal.subset_span (Set.mem_singleton _)
    · exact Ideal.span_mono (Set.subset_insert _ _)
  · rintro ⟨u, rfl⟩
    rw [Ideal.map_span, Set.image_pair]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Ideal.subset_span (Set.mem_singleton _)
      · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
        refine ⟨-(q (↑u⁻¹ : R) * q A), ?_⟩
        have hu : q (↑u⁻¹ : R) * q (↑u : R) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        linear_combination (q (↑u⁻¹ : R)) * hF - q Q * hu
    · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

lemma notMem_X0 {k : Type} [Field k] (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) :
    (X 0 : MvPolynomial (Fin 4) k) ∉ curveIdeal (k := k) a b := by
  intro h
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h
  have := congrArg (coeff (Finsupp.single 0 1)) hcd
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_add, coeff_mul_monomial',
    coeff_mul_monomial', coeff_X] at this
  simp [Finsupp.single_le_iff] at this
  rw [if_neg (by omega), if_neg (by omega), add_zero] at this
  exact zero_ne_one this

lemma notMem_X1 {k : Type} [Field k] (a b : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (X 1 : MvPolynomial (Fin 4) k) ∉ curveIdeal (k := k) a b := by
  intro h
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp h
  have := congrArg (coeff (Finsupp.single 1 1)) hcd
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_add, coeff_mul_monomial',
    coeff_mul_monomial', coeff_X] at this
  simp [Finsupp.single_le_iff] at this
  rw [if_neg (by omega), if_neg (by omega), add_zero] at this
  exact zero_ne_one this

lemma nonzerodiv {k : Type} [Field k] (j : Fin 3) (G : MvPolynomial (Fin 3) k)
    (hG : ¬ (X j ∣ G)) (m : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) k))) (X j ^ m) ∈
      nonZeroDivisors _ := by
  rw [map_pow]
  apply pow_mem
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  obtain ⟨c, hc⟩ := hx
  have hdvd : X j ∣ G * c := ⟨h, by rw [← hc]; ring⟩
  rcases (X_prime (R := k) (i := j)).dvd_or_dvd hdvd with h1 | ⟨c', rfl⟩
  · exact absurd h1 hG
  · refine ⟨c', mul_right_cancel₀ (X_ne_zero j) ?_⟩
    rw [hc]; ring

lemma dvd2 {k : Type} [Field k] (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ((X 0 : MvPolynomial (Fin 3) k) ∣ X 2 ^ m * X 0 ^ a + 1 * X 1 ^ b) := by
  rintro ⟨t, ht⟩
  have := congrArg (aeval (R := k) ![(0 : MvPolynomial (Fin 3) k), X 1, X 2]) ht
  have ha0 : a ≠ 0 := by omega
  simp [ha0] at this

lemma dvd3 {k : Type} [Field k] (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ((X 1 : MvPolynomial (Fin 3) k) ∣ 1 * X 0 ^ a + X 2 ^ m * X 1 ^ b) := by
  rintro ⟨t, ht⟩
  have := congrArg (aeval (R := k) ![X 0, (0 : MvPolynomial (Fin 3) k), X 2]) ht
  have hb0 : b ≠ 0 := by omega
  simp [hb0] at this

lemma inner (t i : ℕ) : ∀ b : ℕ, i + b ≤ t + 1 →
    (2 * ((∑ j ∈ Finset.range b, if i + j ≤ t then t + 1 - i - j else 0 : ℕ) : ℤ)) =
      2 * (b : ℤ) * ((t : ℤ) + 1 - i) - (b : ℤ) * ((b : ℤ) - 1) := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hb
    have hc : ((t + 1 - i - b : ℕ) : ℤ) = (t : ℤ) + 1 - i - b := by omega
    rw [Finset.sum_range_succ, if_pos (by omega), Nat.cast_add, mul_add, ih (by omega), hc]
    push_cast
    ring

lemma outer (b t : ℕ) : ∀ a : ℕ, a + b ≤ t + 2 →
    (2 * hilbCount a b t : ℤ) = 2 * (a : ℤ) * b * t + (a : ℤ) * b * (4 - a - b) := by
  intro a
  induction a with
  | zero => intro _; simp [hilbCount]
  | succ a ih =>
    intro ha
    have e : hilbCount (a + 1) b t = hilbCount a b t +
        ∑ j ∈ Finset.range b, if a + j ≤ t then t + 1 - a - j else 0 := by
      simp only [hilbCount, Finset.sum_range_succ]
    rw [e, Nat.cast_add, mul_add, ih (by omega), inner t a b (by omega)]
    push_cast
    ring

end OMA.P_mo_200527

open OMA.P_mo_200527 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_200527.main := by
  refine ⟨fun P Q A B => part1 P Q A B, ?_, ?_⟩
  · intro k _ a b ha hb
    refine ⟨?_, ?_⟩
    · intro hab hred
      rcases hab with h2 | h2
      · have hnil : IsNilpotent (Ideal.Quotient.mk (curveIdeal (k := k) a b) (X 0)) :=
          ⟨a, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
        rw [isNilpotent_iff_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at hnil
        exact notMem_X0 a b h2 hb hnil
      · have hnil : IsNilpotent (Ideal.Quotient.mk (curveIdeal (k := k) a b) (X 1)) :=
          ⟨b, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)⟩
        rw [isNilpotent_iff_eq_zero, Ideal.Quotient.eq_zero_iff_mem] at hnil
        exact notMem_X1 a b ha h2 hnil
    · intro n hn
      have han : a ≤ n := le_of_max_le_left hn
      have hbn : b ≤ n := le_of_max_le_right hn
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Ideal.mem_span_pair.mpr ⟨X 3 ^ (n - a), X 2 ^ (n - b), by
          unfold hypersurfacePoly; ring⟩
      · have h1 := (isHomogeneous_X_pow (R := k) (1 : Fin 4) b).mul
          (isHomogeneous_X_pow (R := k) (2 : Fin 4) (n - b))
        have h2 := (isHomogeneous_X_pow (R := k) (0 : Fin 4) a).mul
          (isHomogeneous_X_pow (R := k) (3 : Fin 4) (n - a))
        rw [show b + (n - b) = n by omega] at h1
        rw [show a + (n - a) = n by omega] at h2
        exact h1.add h2
      · intro h
        have := congrArg (eval (R := k) ![0, 1, 1, 1]) h
        have ha0 : a ≠ 0 := by omega
        simp [hypersurfacePoly, ha0] at this
      · intro i
        fin_cases i
        · dsimp only
          refine ⟨1, one_mem _, ?_⟩
          rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one]
          have hm := Ideal.mem_map_of_mem
            (Ideal.Quotient.mk (Ideal.span {dehomog (k := k) 0 (hypersurfacePoly a b n)}))
            (Ideal.mem_map_of_mem (dehomog (k := k) 0)
              (show (X 0 ^ a : MvPolynomial (Fin 4) k) ∈ curveIdeal a b from
                Ideal.subset_span (by simp)))
          have e : dehomog (k := k) 0 (X 0 ^ a) = 1 := by
            simp [dehomog] <;> rfl
          rw [e, map_one] at hm
          exact hm
        · dsimp only
          refine ⟨1, one_mem _, ?_⟩
          rw [Ideal.span_singleton_one, Ideal.eq_top_iff_one]
          have hm := Ideal.mem_map_of_mem
            (Ideal.Quotient.mk (Ideal.span {dehomog (k := k) 1 (hypersurfacePoly a b n)}))
            (Ideal.mem_map_of_mem (dehomog (k := k) 1)
              (show (X 1 ^ b : MvPolynomial (Fin 4) k) ∈ curveIdeal a b from
                Ideal.subset_span (by simp)))
          have e : dehomog (k := k) 1 (X 1 ^ b) = 1 := by
            simp [dehomog] <;> rfl
          rw [e, map_one] at hm
          exact hm
        · show ∃ g ∈ nonZeroDivisors (MvPolynomial (Fin 3) k ⧸
              Ideal.span {dehomog (k := k) 2 (hypersurfacePoly a b n)}),
            Ideal.map (Ideal.Quotient.mk (Ideal.span {dehomog (k := k) 2 (hypersurfacePoly a b n)}))
              (Ideal.map (dehomog (k := k) 2) (curveIdeal a b)) = Ideal.span {g}
          have eI : Ideal.map (dehomog (k := k) 2) (curveIdeal a b) =
              Ideal.span {(X 0 ^ a : MvPolynomial (Fin 3) k), X 1 ^ b} := by
            rw [curveIdeal, Ideal.map_span, Set.image_pair]
            congr 3 <;> simp [dehomog] <;> rfl
          have eF : dehomog (k := k) 2 (hypersurfacePoly a b n) =
              X 2 ^ (n - a) * X 0 ^ a + 1 * X 1 ^ b := by
            have e0 : dehomog (k := k) 2 (X 0) = X 0 := by simp [dehomog] <;> rfl
            have e1 : dehomog (k := k) 2 (X 1) = X 1 := by simp [dehomog] <;> rfl
            have e2 : dehomog (k := k) 2 (X 2) = 1 := by simp [dehomog] <;> rfl
            have e3 : dehomog (k := k) 2 (X 3) = X 2 := by simp [dehomog] <;> rfl
            simp only [hypersurfacePoly, map_add, map_mul, map_pow, e0, e1, e2, e3, one_pow]
            ring
          rw [eI, eF]
          exact ⟨_, nonzerodiv 0 _ (dvd2 a b (n - a) ha hb) a,
            ((part1 (X 0 ^ a) (X 1 ^ b) (X 2 ^ (n - a)) (1 : MvPolynomial (Fin 3) k)).2.2
              isUnit_one)⟩
        · show ∃ g ∈ nonZeroDivisors (MvPolynomial (Fin 3) k ⧸
              Ideal.span {dehomog (k := k) 3 (hypersurfacePoly a b n)}),
            Ideal.map (Ideal.Quotient.mk (Ideal.span {dehomog (k := k) 3 (hypersurfacePoly a b n)}))
              (Ideal.map (dehomog (k := k) 3) (curveIdeal a b)) = Ideal.span {g}
          have eI : Ideal.map (dehomog (k := k) 3) (curveIdeal a b) =
              Ideal.span {(X 0 ^ a : MvPolynomial (Fin 3) k), X 1 ^ b} := by
            rw [curveIdeal, Ideal.map_span, Set.image_pair]
            congr 3 <;> simp [dehomog] <;> rfl
          have eF : dehomog (k := k) 3 (hypersurfacePoly a b n) =
              1 * X 0 ^ a + X 2 ^ (n - b) * X 1 ^ b := by
            have e0 : dehomog (k := k) 3 (X 0) = X 0 := by simp [dehomog] <;> rfl
            have e1 : dehomog (k := k) 3 (X 1) = X 1 := by simp [dehomog] <;> rfl
            have e2 : dehomog (k := k) 3 (X 2) = X 2 := by simp [dehomog] <;> rfl
            have e3 : dehomog (k := k) 3 (X 3) = 1 := by simp [dehomog] <;> rfl
            simp only [hypersurfacePoly, map_add, map_mul, map_pow, e0, e1, e2, e3, one_pow]
            ring
          rw [eI, eF]
          exact ⟨_, nonzerodiv 1 _ (dvd3 a b (n - b) ha hb) b,
            ((part1 (X 0 ^ a) (X 1 ^ b) (1 : MvPolynomial (Fin 3) k) (X 2 ^ (n - b))).2.1
              isUnit_one)⟩
  · intro a b
    refine ⟨fun t ht => outer b t a ht, fun n => by ring⟩
