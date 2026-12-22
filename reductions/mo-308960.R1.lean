import OMAStatements.S_mo_308960
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

open OMA.S_mo_308960

namespace OMA308960

lemma mod_eq_zero_iff (m d : ℕ) : d % m = 0 ↔ m ∣ d := Nat.dvd_iff_mod_eq_zero.symm

lemma mod_ne_zero_iff (m d : ℕ) : d % m ≠ 0 ↔ ¬ m ∣ d := not_congr (mod_eq_zero_iff m d)

section AbstractGrading

variable {A : Type*} [CommRing A]

lemma gz (G : ℕ → A → A) (hG : isNatGrading G) (d : ℕ) : G d 0 = 0 := by
  have h : G d 0 = G d 0 + G d 0 := by simpa using hG.1 d 0 0
  have h2 : G d 0 + 0 = G d 0 + G d 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

lemma scale_eq {m : ℕ} (G : ℕ → A → A) {d : ℕ} (h : m ∣ d) :
    scaleGrading m G d = G (d / m) := by
  funext a
  simp only [scaleGrading]
  rw [if_pos ((mod_eq_zero_iff m d).mpr h)]

lemma scale_eq_zero {m : ℕ} (G : ℕ → A → A) {d : ℕ} (h : ¬ m ∣ d) :
    scaleGrading m G d = fun _ => 0 := by
  funext a
  simp only [scaleGrading]
  rw [if_neg ((mod_ne_zero_iff m d).mpr h)]

lemma scale_one (G : ℕ → A → A) : scaleGrading 1 G = G := by
  funext d a
  show (if d % 1 = 0 then G (d / 1) a else 0) = G d a
  rw [if_pos (by rw [Nat.mod_one]), Nat.div_one]

lemma scale_scale (G : ℕ → A → A) {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) :
    scaleGrading m₁ (scaleGrading m₂ G) = scaleGrading (m₁ * m₂) G := by
  have hm1 : 0 < m₁ := lt_of_lt_of_le Nat.zero_lt_one h1
  have hm2 : 0 < m₂ := lt_of_lt_of_le Nat.zero_lt_one h2
  funext d a
  simp only [scaleGrading]
  by_cases hd : (m₁ * m₂) ∣ d
  · have hd1 : m₁ ∣ d := dvd_trans (dvd_mul_right m₁ m₂) hd
    have hd2 : m₂ ∣ d / m₁ := (Nat.dvd_div_iff_mul_dvd hd1).mpr hd
    have hdm : d / m₁ / m₂ = d / (m₁ * m₂) := by
      have e1 : m₁ * (d / m₁) = d := Nat.mul_div_cancel' hd1
      have e2 : m₂ * (d / m₁ / m₂) = d / m₁ := Nat.mul_div_cancel' hd2
      have key : (m₁ * m₂) * (d / m₁ / m₂) = d := by
        rw [mul_assoc, e2, e1]
      conv_rhs => rw [← key]
      rw [mul_comm (m₁ * m₂), Nat.mul_div_left _ (Nat.mul_pos hm1 hm2)]
    rw [if_pos ((mod_eq_zero_iff m₁ d).mpr hd1), if_pos ((mod_eq_zero_iff m₂ (d / m₁)).mpr hd2),
      if_pos ((mod_eq_zero_iff (m₁ * m₂) d).mpr hd), hdm]
  · rw [if_neg ((mod_ne_zero_iff (m₁ * m₂) d).mpr hd)]
    by_cases hd1 : m₁ ∣ d
    · have hd2 : ¬ m₂ ∣ d / m₁ := fun h => hd ((Nat.dvd_div_iff_mul_dvd hd1).mp h)
      rw [if_pos ((mod_eq_zero_iff m₁ d).mpr hd1),
        if_neg ((mod_ne_zero_iff m₂ (d / m₁)).mpr hd2)]
    · rw [if_neg ((mod_ne_zero_iff m₁ d).mpr hd1)]

lemma scale_isNatGrading (G : ℕ → A → A) (hG : isNatGrading G) {m : ℕ} (hm : 1 ≤ m) :
    isNatGrading (scaleGrading m G) := by
  obtain ⟨hadd, hidem, hsup, hone, hmul⟩ := hG
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  have hG' : isNatGrading G := ⟨hadd, hidem, hsup, hone, hmul⟩
  have key : ∀ d : ℕ, d % m = 0 ↔ m ∣ d := fun d => mod_eq_zero_iff m d
  have key' : ∀ d : ℕ, d % m ≠ 0 ↔ ¬ m ∣ d := fun d => mod_ne_zero_iff m d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d a b
    simp only [scaleGrading]
    split_ifs with h
    · rw [hadd]
    · rw [add_zero]
  · intro d e a
    by_cases he : m ∣ e
    · by_cases hd : m ∣ d
      · rw [scale_eq G he, scale_eq G hd, hidem]
        by_cases hde : d = e
        · subst hde
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hde]
          rw [if_neg]
          intro h
          exact hde (by rw [← Nat.mul_div_cancel' hd, ← Nat.mul_div_cancel' he, h])
      · rw [scale_eq_zero G hd]
        rw [if_neg]
        intro h; exact hd (by rw [h]; exact he)
    · rw [scale_eq_zero G he]
      by_cases hd : m ∣ d
      · rw [scale_eq G hd, gz G hG']
        rw [if_neg]
        intro h; exact he (by rw [← h]; exact hd)
      · rw [scale_eq_zero G hd]
        split_ifs <;> rfl
  · intro p
    obtain ⟨N, hN⟩ := hsup p
    refine ⟨m * N, ?_, ?_⟩
    · intro d hd
      simp only [scaleGrading]
      by_cases h : d % m = 0
      · rw [if_pos h]
        have hdm : N ≤ d / m := by
          rw [Nat.le_div_iff_mul_le hm0]
          calc N * m = m * N := mul_comm N m
            _ ≤ d := hd
        exact hN.1 (d / m) hdm
      · rw [if_neg h]
    · have hsum : (Finset.range (m * N)).sum (fun d => scaleGrading m G d p)
        = (Finset.range N).sum (fun k => G k p) := by
        have h1 : (Finset.range (m * N)).sum (fun d => scaleGrading m G d p)
            = (Finset.range (m * N)).sum
                (fun d => if m ∣ d then G (d / m) p else 0) := by
          refine Finset.sum_congr rfl ?_
          intro d _
          simp only [scaleGrading]
          by_cases h : m ∣ d
          · rw [if_pos ((key d).mpr h), if_pos h]
          · rw [if_neg ((key' d).mpr h), if_neg h]
        rw [h1, ← Finset.sum_filter]
        refine Finset.sum_bij (fun d _ => d / m) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_range] at hd
          exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm0).mpr (by rw [mul_comm]; exact hd.1))
        · intro d1 hd1 d2 hd2 heq
          simp only [Finset.mem_filter, Finset.mem_range] at hd1 hd2
          rw [← Nat.mul_div_cancel' hd1.2, ← Nat.mul_div_cancel' hd2.2, heq]
        · intro k hk
          refine ⟨m * k, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨(Nat.mul_lt_mul_left hm0).mpr (Finset.mem_range.mp hk), dvd_mul_right m k⟩
          · exact Nat.mul_div_right k hm0
        · intro d hd
          rfl
      rw [hsum, hN.2]
  · simp only [scaleGrading]
    rw [if_pos (by rw [Nat.zero_mod]), Nat.zero_div]
    exact hone
  · intro d i j a b
    by_cases hi : m ∣ i
    · by_cases hj : m ∣ j
      · by_cases hd : m ∣ d
        · rw [scale_eq G hi, scale_eq G hj, scale_eq G hd, hmul]
          by_cases h : d = i + j
          · rw [if_pos h, if_pos (by rw [h, Nat.add_div_of_dvd_right hi])]
          · rw [if_neg h]
            rw [if_neg]
            intro hh
            exact h (by rw [← Nat.mul_div_cancel' hd, hh, mul_add,
              Nat.mul_div_cancel' hi, Nat.mul_div_cancel' hj])
        · rw [scale_eq G hi, scale_eq G hj, scale_eq_zero G hd]
          rw [if_neg]
          intro h; exact hd (by rw [h]; exact dvd_add hi hj)
      · rw [scale_eq G hi, scale_eq_zero G hj, mul_zero]
        by_cases hd : m ∣ d
        · rw [scale_eq G hd, gz G hG']
          split_ifs <;> rfl
        · rw [scale_eq_zero G hd]
          split_ifs <;> rfl
    · rw [scale_eq_zero G hi, zero_mul]
      by_cases hd : m ∣ d
      · rw [scale_eq G hd, gz G hG']
        split_ifs <;> rfl
      · rw [scale_eq_zero G hd]
        split_ifs <;> rfl

lemma scale_irrelevant {m : ℕ} (G : ℕ → A → A) (a : A) :
    isIrrelevant (scaleGrading m G) a ↔ isIrrelevant G a := by
  simp only [isIrrelevant, scaleGrading, Nat.zero_mod, if_true, Nat.zero_div]

lemma scale_projPoint {m : ℕ} (G : ℕ → A → A) (hG : isNatGrading G) (hm : 1 ≤ m)
    (P : A → Prop) :
    isProjPoint (scaleGrading m G) P ↔ isProjPoint G P := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  constructor
  · rintro ⟨h0, hadd, habs, hone, hprime, hhom, hirr⟩
    refine ⟨h0, hadd, habs, hone, hprime, ?_, ?_⟩
    · intro a ha d
      have h1 : scaleGrading m G (m * d) a = G d a := by
        rw [scale_eq G (dvd_mul_right m d), Nat.mul_div_right d hm0]
      rw [← h1]
      exact hhom a ha (m * d)
    · obtain ⟨a, hia, hpa⟩ := hirr
      exact ⟨a, (scale_irrelevant G a).mp hia, hpa⟩
  · rintro ⟨h0, hadd, habs, hone, hprime, hhom, hirr⟩
    refine ⟨h0, hadd, habs, hone, hprime, ?_, ?_⟩
    · intro a ha d
      by_cases hd : m ∣ d
      · rw [scale_eq G hd]; exact hhom a ha (d / m)
      · rw [scale_eq_zero G hd]; exact h0
    · obtain ⟨a, hia, hpa⟩ := hirr
      exact ⟨a, (scale_irrelevant G a).mpr hia, hpa⟩

lemma scale_homog {m : ℕ} (G : ℕ → A → A) (hm : 1 ≤ m) (d : ℕ) (f : A) (k : ℕ) (a : A)
    (hf : isHomog G d f) :
    isHomog (scaleGrading m G) (m * d) f ∧
      (isHomog (scaleGrading m G) (k * (m * d)) a ↔ isHomog G (k * d) a) := by
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
  constructor
  · simp only [isHomog] at hf ⊢
    rw [scale_eq G (dvd_mul_right m d), Nat.mul_div_right d hm0]
    exact hf
  · simp only [isHomog]
    have hkm : m ∣ k * (m * d) := by
      rw [show k * (m * d) = (k * d) * m by ring]
      exact dvd_mul_left m (k * d)
    rw [scale_eq G hkm]
    have hdiv : k * (m * d) / m = k * d := by
      rw [show k * (m * d) = (k * d) * m by ring, mul_comm (k * d) m,
        Nat.mul_div_right (k * d) hm0]
    rw [hdiv]

end AbstractGrading
section WeightGrading

open MvPolynomial

variable {k : ℕ}

lemma weight_sum_eq (w : Fin k → ℕ) (m : Fin k →₀ ℕ) :
    (∑ i, w i * m i) = Finsupp.weight w m := by
  rw [Finsupp.weight_eq_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [mul_comm]

lemma weightGrading_eq (w : Fin k → ℕ) (d : ℕ) (p : MvPolynomial (Fin k) ℚ) :
    weightGrading w d p = MvPolynomial.weightedHomogeneousComponent w d p := by
  rw [MvPolynomial.weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [weight_sum_eq]

lemma weightGrading_add (w : Fin k → ℕ) (d : ℕ) (p q : MvPolynomial (Fin k) ℚ) :
    weightGrading w d (p + q) = weightGrading w d p + weightGrading w d q := by
  rw [weightGrading_eq, weightGrading_eq, weightGrading_eq]
  exact map_add _ p q

lemma weightGrading_idem (w : Fin k → ℕ) (d e : ℕ) (p : MvPolynomial (Fin k) ℚ) :
    weightGrading w d (weightGrading w e p) =
      if d = e then weightGrading w d p else 0 := by
  rw [weightGrading_eq, weightGrading_eq, weightGrading_eq]
  have hm : (MvPolynomial.weightedHomogeneousComponent w e p).IsWeightedHomogeneous w e :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous e p
  rw [MvPolynomial.weightedHomogeneousComponent_of_mem hm]
  split_ifs with h
  · rw [h]
  · rfl

lemma weightGrading_sup (w : Fin k → ℕ) (p : MvPolynomial (Fin k) ℚ) :
    ∃ N : ℕ, (∀ d, N ≤ d → weightGrading w d p = 0) ∧
      (Finset.range N).sum (fun d => weightGrading w d p) = p := by
  refine ⟨MvPolynomial.weightedTotalDegree w p + 1, ?_, ?_⟩
  · intro d hd
    rw [weightGrading_eq]
    exact MvPolynomial.weightedHomogeneousComponent_eq_zero (R := ℚ) (w := w) (σ := Fin k) d p (by omega)
  · ext m
    rw [MvPolynomial.coeff_sum]
    simp only [weightGrading_eq, MvPolynomial.coeff_weightedHomogeneousComponent]
    rw [Finset.sum_eq_single (Finsupp.weight w m)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (fun h => hb h.symm)]
    · intro hnot
      have hlt : p.coeff m = 0 := by
        by_contra hc
        have hmem : m ∈ p.support := by rwa [MvPolynomial.mem_support_iff]
        have hle := MvPolynomial.le_weightedTotalDegree w hmem
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      rw [hlt]
      simp

lemma weightGrading_one (w : Fin k → ℕ) : weightGrading w 0 (1 : MvPolynomial (Fin k) ℚ) = 1 := by
  rw [weightGrading_eq]
  exact MvPolynomial.weightedHomogeneousComponent_eq_self
    (MvPolynomial.isWeightedHomogeneous_one ℚ w)

lemma weightGrading_hom_mul (w : Fin k → ℕ) (d i j : ℕ) (a b : MvPolynomial (Fin k) ℚ) :
    weightGrading w d (weightGrading w i a * weightGrading w j b) =
      if d = i + j then weightGrading w i a * weightGrading w j b else 0 := by
  rw [weightGrading_eq, weightGrading_eq, weightGrading_eq]
  have hm : (MvPolynomial.weightedHomogeneousComponent w i a *
      MvPolynomial.weightedHomogeneousComponent w j b).IsWeightedHomogeneous w (i + j) :=
    MvPolynomial.IsWeightedHomogeneous.mul
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i a)
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j b)
  rw [MvPolynomial.weightedHomogeneousComponent_of_mem hm]

theorem weightGrading_isNatGrading (w : Fin k → ℕ) : isNatGrading (weightGrading w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun d a b => weightGrading_add w d a b
  · exact fun d e a => weightGrading_idem w d e a
  · exact fun a => weightGrading_sup w a
  · exact weightGrading_one w
  · exact fun d i j a b => weightGrading_hom_mul w d i j a b

lemma weightGrading_zero_weight (p : MvPolynomial (Fin k) ℚ) :
    weightGrading (fun _ : Fin k => 0) 0 p = p := by
  rw [weightGrading_eq]
  refine MvPolynomial.weightedHomogeneousComponent_eq_self ?_
  intro m hm
  simp [Finsupp.weight_eq_sum]

end WeightGrading

section Transfer

variable {A : Type*} [CommRing A]

theorem projPoint_transfer (g₁ g₂ : ℕ → A → A)
    (hinc : ∀ a, isIrrelevant g₁ a → isIrrelevant g₂ a) :
    ∀ P, isProjPoint g₁ P → (∀ a, P a → ∀ d, P (g₂ d a)) → isProjPoint g₂ P := by
  rintro P ⟨h0, hadd, habs, hone, hprime, _, hirr⟩ hhom
  exact ⟨h0, hadd, habs, hone, hprime, hhom,
    by obtain ⟨a, hia, hpa⟩ := hirr; exact ⟨a, hinc a hia, hpa⟩⟩

end Transfer

section ChartA0

lemma weight_single_zero (a : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 2 => if i = 0 then a else 0) m = a * m 0 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two]
  simp [mul_comm]

lemma mem_of_irrelevant_X0 {a : ℕ} (ha : 1 ≤ a)
    (P : MvPolynomial (Fin 2) ℚ → Prop)
    (hP0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (habs : ∀ r x, P x → P (r * x)) (hX0 : P (MvPolynomial.X 0))
    {h : MvPolynomial (Fin 2) ℚ}
    (hirr : isIrrelevant (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) h) : P h := by
  set w : Fin 2 → ℕ := fun i => if i = 0 then a else 0 with hw
  have hmem : h ∈ Ideal.span (MvPolynomial.X '' ({0} : Set (Fin 2)) :
      Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    refine ⟨0, rfl, ?_⟩
    have hcoeff : MvPolynomial.coeff m h ≠ 0 := by rwa [MvPolynomial.mem_support_iff] at hm
    intro hm0
    apply hcoeff
    have hw0 : (Finsupp.weight w) m = 0 := by
      rw [show w = fun i : Fin 2 => if i = 0 then a else 0 from hw, weight_single_zero, hm0, mul_zero]
    have hz : MvPolynomial.coeff m (weightGrading w 0 h) = 0 := by
      rw [hirr]; exact MvPolynomial.coeff_zero m
    rw [weightGrading_eq, MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hw0] at hz
    exact hz
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    { carrier := {x | P x}
      zero_mem' := hP0
      add_mem' := fun ha hb => hadd _ _ ha hb
      smul_mem' := fun r x hx => habs r x hx }
  have hle : Ideal.span (MvPolynomial.X '' ({0} : Set (Fin 2))) ≤ I := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    exact hX0
  exact hle hmem

theorem chart_X0_not_mem (a : ℕ) (ha : 1 ≤ a) :
    ∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else 0)) P →
      ¬ P (MvPolynomial.X 0) := by
  intro P hP hX0
  obtain ⟨h0, hadd, habs, hone, hprime, hhom, hirr⟩ := hP
  obtain ⟨h, hI, hPn⟩ := hirr
  exact hPn (mem_of_irrelevant_X0 ha P h0 hadd habs hX0 hI)

theorem chart2X_zero_weight (a : ℕ) : ∀ p : Polynomial ℚ, p ∈ chart2X a 0 := by
  intro p
  simp only [chart2X, Subring.mem_mk, Set.mem_setOf_eq]
  intro j hj
  simpa using dvd_zero a

end ChartA0

section Birational

lemma monomial_fin2 (m : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * (MvPolynomial.X 0) ^ (m 0) * (MvPolynomial.X 1) ^ (m 1) := by
  conv_lhs => rw [show m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) from by
    ext i; fin_cases i <;> simp]
  conv_rhs => rw [MvPolynomial.C_mul_X_pow_eq_monomial (s := (0 : Fin 2)) (a := c) (n := m 0)]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]

lemma monomial_fin3 (m : Fin 3 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial m c = MvPolynomial.C c * (MvPolynomial.X 0) ^ (m 0) *
      (MvPolynomial.X 1) ^ (m 1) * (MvPolynomial.X 2) ^ (m 2) := by
  conv_lhs => rw [show m = (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1)) +
    Finsupp.single 2 (m 2) from by ext i; fin_cases i <;> simp]
  conv_rhs => rw [MvPolynomial.C_mul_X_pow_eq_monomial (s := (0 : Fin 3)) (a := c) (n := m 0)]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]

@[simp] lemma eval3AtX1_C (c : ℚ) :
    eval3AtX1 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [eval3AtX1]

@[simp] lemma eval3AtX1_X0 : eval3AtX1 (MvPolynomial.X 0) = 1 := by
  simp [eval3AtX1]

@[simp] lemma eval3AtX1_X1 : eval3AtX1 (MvPolynomial.X 1) = MvPolynomial.X 0 := by
  simp [eval3AtX1]

@[simp] lemma eval3AtX1_X2 : eval3AtX1 (MvPolynomial.X 2) = MvPolynomial.X 1 := by
  simp [eval3AtX1]

lemma weight_fin3_eq (n : ℕ) (d : Fin 3 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 3 => if i = 2 then n else 1) d = d 0 + d 1 + n * d 2 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_three]
  simp [mul_comm]

theorem birational_lift (n : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
      isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) k f ∧
        eval3AtX1 f = p := by
  set w : Fin 3 → ℕ := fun i => if i = 2 then n else 1 with hw
  set K : ℕ := p.support.sup (fun m => m 0 + n * m 1) with hK
  refine ⟨K, p.support.sum (fun m => MvPolynomial.C (MvPolynomial.coeff m p) *
    MvPolynomial.X 0 ^ (K - (m 0 + n * m 1)) * MvPolynomial.X 1 ^ (m 0) *
    MvPolynomial.X 2 ^ (m 1)), ?_, ?_⟩
  · simp only [isHomog]
    rw [weightGrading_eq]
    have hf : MvPolynomial.IsWeightedHomogeneous w
        (∑ m ∈ p.support, (MvPolynomial.C (MvPolynomial.coeff m p) *
          MvPolynomial.X 0 ^ (K - (m 0 + n * m 1)) * MvPolynomial.X 1 ^ (m 0) *
          MvPolynomial.X 2 ^ (m 1) : MvPolynomial (Fin 3) ℚ)) K := by
      refine MvPolynomial.IsWeightedHomogeneous.sum (R := ℚ) (σ := Fin 3) (w := w)
        p.support (fun m => MvPolynomial.C (MvPolynomial.coeff m p) *
          MvPolynomial.X 0 ^ (K - (m 0 + n * m 1)) * MvPolynomial.X 1 ^ (m 0) *
          MvPolynomial.X 2 ^ (m 1)) K ?_
      intro m hm
      have hle : m 0 + n * m 1 ≤ K := Finset.le_sup (f := fun m => m 0 + n * m 1) hm
      have hdeg : K - (m 0 + n * m 1) + m 0 + m 1 * n = K := by
        rw [Nat.mul_comm (m 1) n, Nat.add_assoc, Nat.sub_add_cancel hle]
      have h1 : MvPolynomial.IsWeightedHomogeneous w
          (MvPolynomial.C (MvPolynomial.coeff m p)) 0 :=
        MvPolynomial.isWeightedHomogeneous_C w _
      have h2 : MvPolynomial.IsWeightedHomogeneous w
          ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ (K - (m 0 + n * m 1)))
          (K - (m 0 + n * m 1)) := by
        have := MvPolynomial.IsWeightedHomogeneous.pow
          (MvPolynomial.isWeightedHomogeneous_X ℚ w 0) (K - (m 0 + n * m 1))
        simpa [w] using this
      have h3 : MvPolynomial.IsWeightedHomogeneous w
          ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ (m 0)) (m 0) := by
        have := MvPolynomial.IsWeightedHomogeneous.pow
          (MvPolynomial.isWeightedHomogeneous_X ℚ w 1) (m 0)
        simpa [w] using this
      have h4 : MvPolynomial.IsWeightedHomogeneous w
          ((MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ^ (m 1)) (m 1 * n) := by
        have := MvPolynomial.IsWeightedHomogeneous.pow
          (MvPolynomial.isWeightedHomogeneous_X ℚ w 2) (m 1)
        simpa [w] using this
      have h12 := MvPolynomial.IsWeightedHomogeneous.mul h1 h2
      have h123 := MvPolynomial.IsWeightedHomogeneous.mul h12 h3
      have h1234 := MvPolynomial.IsWeightedHomogeneous.mul h123 h4
      simpa [hdeg] using h1234
    exact MvPolynomial.weightedHomogeneousComponent_eq_self hf
  · rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, eval3AtX1_C,
      eval3AtX1_X0, eval3AtX1_X1, eval3AtX1_X2, one_pow, mul_one]
    exact (monomial_fin2 m (MvPolynomial.coeff m p)).symm

end Birational

section ChartAB

lemma weight_pair (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 2 => if i = 0 then a else b) m = a * m 0 + b * m 1 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two]
  simp [mul_comm]

theorem chart_ab_not_both (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ P, isProjPoint (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) P →
      ¬ P (MvPolynomial.X 0) ∨ ¬ P (MvPolynomial.X 1) := by
  intro P hP
  by_contra hcon
  simp only [not_or, not_not] at hcon
  obtain ⟨hX0, hX1⟩ := hcon
  obtain ⟨h0, hadd, habs, hone, hprime, hhom, hirr⟩ := hP
  obtain ⟨h, hI, hPn⟩ := hirr
  apply hPn
  set w : Fin 2 → ℕ := fun i => if i = 0 then a else b with hw
  have hmem : h ∈ Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 2)) :
      Set (MvPolynomial (Fin 2) ℚ)) := by
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hcoeff : MvPolynomial.coeff m h ≠ 0 := by rwa [MvPolynomial.mem_support_iff] at hm
    have hwne : (Finsupp.weight w) m ≠ 0 := by
      intro hzero
      have hz : MvPolynomial.coeff m (weightGrading w 0 h) = 0 := by
        rw [hI]; exact MvPolynomial.coeff_zero m
      rw [weightGrading_eq, MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hzero] at hz
      exact hcoeff hz
    have hwv : (Finsupp.weight w) m = a * m 0 + b * m 1 := by
      rw [show w = fun i : Fin 2 => if i = 0 then a else b from hw, weight_pair]
    have hmn : m ≠ 0 := by
      intro hm0
      rw [hm0] at hwne
      simp [Finsupp.weight_eq_sum] at hwne
    have hdisj : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra hc
      simp only [not_or, not_not] at hc
      apply hmn
      ext i
      fin_cases i <;> simp [hc.1, hc.2]
    rcases hdisj with h | h
    · exact ⟨0, by simp, h⟩
    · exact ⟨1, by simp, h⟩
  let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
    { carrier := {x | P x}
      zero_mem' := h0
      add_mem' := fun ha' hb' => hadd _ _ ha' hb'
      smul_mem' := fun r x hx => habs r x hx }
  have hle : Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 2))) ≤ I := by
    rw [Ideal.span_le]
    rintro x ⟨i, hi, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl
    · exact hX0
    · exact hX1
  exact hle hmem

end ChartAB

section ChartIso

@[simp] lemma eval2AtX1_C (c : ℚ) :
    eval2AtX1 (MvPolynomial.C c) = Polynomial.C c := by
  simp [eval2AtX1]

@[simp] lemma eval2AtX1_X0 : eval2AtX1 (MvPolynomial.X 0) = 1 := by
  simp [eval2AtX1]

@[simp] lemma eval2AtX1_X1 : eval2AtX1 (MvPolynomial.X 1) = Polynomial.X := by
  simp [eval2AtX1]

lemma weight_pair' (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun i : Fin 2 => if i = 0 then a else b) m = a * m 0 + b * m 1 :=
  weight_pair a b m

theorem chart2X_to_homog (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (p : Polynomial ℚ)
    (hp : p ∈ chart2X a b) :
    ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
      isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
        eval2AtX1 f = p := by
  simp only [chart2X, Subring.mem_mk, Set.mem_setOf_eq] at hp
  set w : Fin 2 → ℕ := fun i => if i = 0 then a else b with hw
  set K : ℕ := p.support.sup (fun j => (b * j) / a) with hK
  refine ⟨K, p.support.sum (fun j => MvPolynomial.C (p.coeff j) *
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (K - (b * j) / a)) *
    ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ j)), ?_, ?_⟩
  · simp only [isHomog]
    rw [weightGrading_eq]
    have hf : MvPolynomial.IsWeightedHomogeneous w
        (∑ j ∈ p.support, (MvPolynomial.C (p.coeff j) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (K - (b * j) / a)) *
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ j) :
            MvPolynomial (Fin 2) ℚ)) (K * a) := by
      refine MvPolynomial.IsWeightedHomogeneous.sum (R := ℚ) (σ := Fin 2) (w := w)
        p.support (fun j => MvPolynomial.C (p.coeff j) *
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (K - (b * j) / a)) *
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ j)) (K * a) ?_
      intro j hj
      have hdiv : a ∣ b * j := hp j hj
      have hle : (b * j) / a ≤ K := Finset.le_sup (f := fun j => (b * j) / a) hj
      have ht : ((b * j) / a) * a = b * j := by
        rw [mul_comm]; exact Nat.mul_div_cancel' hdiv
      have hle' : b * j ≤ K * a := by
        rw [← ht]; exact Nat.mul_le_mul_right a hle
      have hdeg : (K - (b * j) / a) * a + j * b = K * a := by
        rw [Nat.sub_mul, ht, Nat.mul_comm j b, Nat.sub_add_cancel hle']
      have h1 : MvPolynomial.IsWeightedHomogeneous w
          (MvPolynomial.C (p.coeff j)) 0 := MvPolynomial.isWeightedHomogeneous_C w _
      have h2 : MvPolynomial.IsWeightedHomogeneous w
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ (K - (b * j) / a))
          ((K - (b * j) / a) * a) := by
        have := MvPolynomial.IsWeightedHomogeneous.pow
          (MvPolynomial.isWeightedHomogeneous_X ℚ w 0) (K - (b * j) / a)
        simpa [w, mul_comm] using this
      have h3 : MvPolynomial.IsWeightedHomogeneous w
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ j) (j * b) := by
        have := MvPolynomial.IsWeightedHomogeneous.pow
          (MvPolynomial.isWeightedHomogeneous_X ℚ w 1) j
        simpa [w, mul_comm] using this
      have h12 := MvPolynomial.IsWeightedHomogeneous.mul h1 h2
      have h123 := MvPolynomial.IsWeightedHomogeneous.mul h12 h3
      simpa [hdeg] using h123
    exact MvPolynomial.weightedHomogeneousComponent_eq_self hf
  · rw [map_sum]
    have hps : p = ∑ j ∈ p.support, Polynomial.monomial j (p.coeff j) := by
      rw [← Polynomial.sum_def]
      exact (Polynomial.sum_monomial_eq p).symm
    conv_rhs => rw [hps]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [map_mul, map_mul, map_pow, map_pow, eval2AtX1_C, eval2AtX1_X0, eval2AtX1_X1,
      one_pow, mul_one, Polynomial.C_mul_X_pow_eq_monomial]

end ChartIso

theorem homog_to_chart2X (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (p : Polynomial ℚ)
    (h : ∃ (k : ℕ) (f : MvPolynomial (Fin 2) ℚ),
      isHomog (weightGrading (fun i : Fin 2 => if i = 0 then a else b)) (k * a) f ∧
        eval2AtX1 f = p) : p ∈ chart2X a b := by
  obtain ⟨k, f, hf, hev⟩ := h
  set w : Fin 2 → ℕ := fun i => if i = 0 then a else b with hw
  simp only [chart2X, Subring.mem_mk, Set.mem_setOf_eq]
  intro j hj
  have hrepr : eval2AtX1 f = ∑ m ∈ f.support,
      Polynomial.monomial (m 1) (MvPolynomial.coeff m f) := by
    conv_lhs => rw [MvPolynomial.as_sum f]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [monomial_fin2, map_mul, map_mul, map_pow, map_pow, eval2AtX1_C, eval2AtX1_X0,
      eval2AtX1_X1, one_pow, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
  have h1 : (eval2AtX1 f).coeff j ≠ 0 := by
    rw [hev]
    exact Polynomial.mem_support_iff.mp hj
  rw [hrepr] at h1
  have hcoe : (∑ m ∈ f.support,
      (Polynomial.monomial (m 1) (MvPolynomial.coeff m f)).coeff j) ≠ 0 := by
    intro hzero
    apply h1
    have h3 : (Polynomial.lcoeff ℚ j)
        (∑ m ∈ f.support, Polynomial.monomial (m 1) (MvPolynomial.coeff m f)) =
        ∑ m ∈ f.support, (Polynomial.monomial (m 1) (MvPolynomial.coeff m f)).coeff j := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro m hm
      rw [Polynomial.lcoeff_apply]
    rw [← Polynomial.lcoeff_apply, h3, hzero]
  obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoe
  have hm1 : m 1 = j := by
    by_contra hne
    apply hmne
    rw [Polynomial.coeff_monomial]
    exact if_neg hne
  have hcoeff : MvPolynomial.coeff m f ≠ 0 := by
    rwa [MvPolynomial.mem_support_iff] at hm
  have hwt : (Finsupp.weight w) m = k * a := by
    have h1 : MvPolynomial.coeff m (weightGrading w (k * a) f) = MvPolynomial.coeff m f := by
      rw [hf]
    rw [weightGrading_eq, MvPolynomial.coeff_weightedHomogeneousComponent] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact hcoeff h1.symm
  have hwv : (Finsupp.weight w) m = a * m 0 + b * m 1 := by
    rw [show w = fun i : Fin 2 => if i = 0 then a else b from hw, weight_pair]
  have hm0 : m 0 ≤ k := by
    have hle : a * m 0 ≤ a * m 0 + b * m 1 := Nat.le_add_right _ _
    rw [← hwv, hwt, Nat.mul_comm k a] at hle
    exact Nat.le_of_mul_le_mul_left hle (lt_of_lt_of_le Nat.zero_lt_one ha)
  rw [← hm1]
  refine ⟨k - m 0, ?_⟩
  have h2 : a * m 0 + b * m 1 = a * k := by
    rw [← hwv, hwt, Nat.mul_comm k a]
  have h3 : b * m 1 = a * k - a * m 0 := by
    rw [← h2, Nat.add_sub_cancel_left]
  rw [h3, Nat.mul_sub_left_distrib]

theorem zero_weight_no_proj (k : ℕ) :
    ∀ P, ¬ isProjPoint (weightGrading (fun _ : Fin k => 0)) P := by
  intro P hP
  obtain ⟨h0, hadd, habs, hone, hprime, hhom, hirr⟩ := hP
  obtain ⟨a, hia, hpa⟩ := hirr
  have ha : weightGrading (fun _ : Fin k => 0) 0 a = a := weightGrading_zero_weight a
  simp only [isIrrelevant] at hia
  rw [ha] at hia
  exact hpa (by rw [hia]; exact h0)

theorem part1 :
    ∀ (A : Type) [CommRing A] (g : ℕ → A → A), isNatGrading g →
      scaleGrading 1 g = g ∧
      (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → 1 ≤ m₂ →
        scaleGrading m₁ (scaleGrading m₂ g) = scaleGrading (m₁ * m₂) g) ∧
      (∀ m : ℕ, 1 ≤ m →
        isNatGrading (scaleGrading m g) ∧
        (∀ a, isIrrelevant (scaleGrading m g) a ↔ isIrrelevant g a) ∧
        (∀ P, isProjPoint (scaleGrading m g) P ↔ isProjPoint g P) ∧
        (∀ d f k a, isHomog g d f →
          isHomog (scaleGrading m g) (m * d) f ∧
          (isHomog (scaleGrading m g) (k * (m * d)) a ↔ isHomog g (k * d) a))) := by
  intro A inst g hg
  refine ⟨scale_one g, fun m₁ m₂ h1 h2 => scale_scale g h1 h2, ?_⟩
  intro m hm
  exact ⟨scale_isNatGrading g hg hm, fun a => scale_irrelevant g a,
    fun P => scale_projPoint g hg hm P, fun d f k a hf => scale_homog g hm d f k a hf⟩

theorem part2 :
    ∀ (A : Type) [CommRing A] (g₁ g₂ : ℕ → A → A),
      isNatGrading g₁ → isNatGrading g₂ →
      (∀ a, isIrrelevant g₁ a → isIrrelevant g₂ a) →
      ∀ P, isProjPoint g₁ P → (∀ a, P a → ∀ d, P (g₂ d a)) → isProjPoint g₂ P := by
  intro A inst g₁ g₂ _ _ hinc P hP hhom
  exact projPoint_transfer g₁ g₂ hinc P hP hhom

end OMA308960
namespace OMA.R_mo_308960_R1

open OMA.S_mo_308960

/-- Chart isomorphism `A_(x) ≃+* ℚ[t]` for all positive weights `(a, b)`. -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nonempty (chart2X a b ≃+* Polynomial ℚ)

/-- Exact chart bridge for the vertex chart `D₊(z)` of `ℙ(1, 1, n)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ p : MvPolynomial (Fin 2) ℚ, p ∈ veroneseChart n ↔
      ∃ (k : ℕ) (f : MvPolynomial (Fin 3) ℚ),
        isHomog (weightGrading (fun i : Fin 3 => if i = 2 then n else 1)) (k * n) f ∧
        eval3AtZ1 f = p)

/-- The vertex-chart structure: cotangent dimension `n+1`, pairwise non-isomorphism, non-UFD. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ∃ φ : veroneseChart n → (Fin (n + 1) → ℚ),
      (∀ p q, φ (p + q) = φ p + φ q) ∧
      (∀ (c : ℚ) (p : veroneseChart n),
        φ (⟨MvPolynomial.C c, by
          intro m hm
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
          by_cases h0 : 0 = m
          · subst h0; simp
          · simp [h0] at hm⟩ * p) = fun i => c * φ p i) ∧
      (∀ v : Fin (n + 1) → ℚ, ∃ p : veroneseChart n, vertexIdeal n p ∧ φ p = v) ∧
      (∀ p : veroneseChart n, vertexIdeal n p → (φ p = 0 ↔ inVertexIdealSq n p))) ∧
  (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
    ∀ e : veroneseChart n₁ ≃+* veroneseChart n₂,
      (∀ p, vertexIdeal n₂ (e p) ↔ vertexIdeal n₁ p) → n₁ = n₂) ∧
  (∀ n : ℕ, 2 ≤ n →
    ∃ a b c d : veroneseChart n,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      ¬ IsUnit a ∧ ¬ IsUnit b ∧ ¬ IsUnit c ∧ ¬ IsUnit d ∧
      (∀ u v : veroneseChart n, a = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, b = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, c = u * v → IsUnit u ∨ IsUnit v) ∧
      (∀ u v : veroneseChart n, d = u * v → IsUnit u ∨ IsUnit v) ∧
      a * b = c * d ∧ ¬ (a ∣ c) ∧ ¬ (a ∣ d))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_308960.main := by
  intro h1 h2 h3
  refine ⟨OMA308960.part1, OMA308960.part2,
    (fun w => OMA308960.weightGrading_isNatGrading w),
    OMA308960.zero_weight_no_proj 2, ?_, ?_,
    (fun w => OMA308960.weightGrading_isNatGrading w), ?_, h3.2.1, h3.2.2⟩
  · intro a ha
    exact ⟨OMA308960.chart_X0_not_mem a ha, OMA308960.chart2X_zero_weight a⟩
  · intro a b ha hb
    exact ⟨OMA308960.chart_ab_not_both a b ha hb,
      fun p => ⟨OMA308960.chart2X_to_homog a b ha hb p,
        OMA308960.homog_to_chart2X a b ha hb p⟩, h1 a b ha hb⟩
  · intro n hn
    exact ⟨fun p => OMA308960.birational_lift n p, h2 n hn, h3.1 n hn⟩

end OMA.R_mo_308960_R1
