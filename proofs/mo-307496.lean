import OMAStatements.S_mo_307496
import Mathlib

open OMA.S_mo_307496

section
open Polynomial Polynomial.Bivariate
namespace OMA.P_mo_307496

lemma natDegree_of_deriv {c s : ℝ[X]} (h : derivative c = s) (hs : s ≠ 0) :
    c ≠ 0 ∧ c.natDegree = s.natDegree + 1 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hs h.symm
  have h0 : c.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at h
    simp at h; exact hs h.symm
  refine ⟨hc, ?_⟩
  have h1 : s.natDegree ≤ c.natDegree - 1 := h ▸ natDegree_derivative_le c
  have h2 : s.coeff (c.natDegree - 1) ≠ 0 := by
    rw [← h, coeff_derivative]
    have : c.natDegree - 1 + 1 = c.natDegree := by omega
    rw [this]
    refine mul_ne_zero (by simpa using hc) (by positivity)
  have h3 := le_natDegree_of_ne_zero h2
  omega

lemma lc_of_deriv {c s : ℝ[X]} (h : derivative c = s) (hs : s ≠ 0) :
    s.leadingCoeff = c.leadingCoeff * (s.natDegree + 1) := by
  obtain ⟨_, hd⟩ := natDegree_of_deriv h hs
  unfold leadingCoeff
  rw [hd]
  conv_lhs => rw [← h]
  rw [coeff_derivative, h]

lemma add_dom {a b : ℝ[X]} (ha : a ≠ 0) (hb : b = 0 ∨ b.natDegree < a.natDegree) :
    a + b ≠ 0 ∧ (a + b).natDegree = a.natDegree ∧ (a + b).leadingCoeff = a.leadingCoeff := by
  rcases hb with rfl | hb
  · simpa using ha
  · have h1 := natDegree_add_eq_left_of_natDegree_lt hb
    have h2 : (a + b).leadingCoeff = a.leadingCoeff := by
      unfold leadingCoeff
      rw [h1, coeff_add, coeff_eq_zero_of_natDegree_lt hb, add_zero]
    refine ⟨?_, h1, h2⟩
    intro h; rw [h] at h2; exact ha (leadingCoeff_eq_zero.mp (h2.symm.trans leadingCoeff_zero))

lemma ndX {c : ℝ[X]} (hc : c ≠ 0) (i : ℕ) :
    (((i : ℝ[X]) + 1) * X * c) ≠ 0 ∧ (((i : ℝ[X]) + 1) * X * c).natDegree = c.natDegree + 1 ∧
    (((i : ℝ[X]) + 1) * X * c).leadingCoeff = (i + 1) * c.leadingCoeff := by
  have h1 : ((i : ℝ[X]) + 1) = C ((i : ℝ) + 1) := by simp
  have h2 : ((i : ℝ) + 1) ≠ 0 := by positivity
  rw [h1]
  refine ⟨mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h2) X_ne_zero) hc, ?_, ?_⟩
  · rw [mul_assoc, natDegree_C_mul h2, natDegree_X_mul hc]
  · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one]

/-- the coefficient recursion has no finite solution -/
lemma seq_no (f k : ℝ[X]) (r : ℕ) (hf : f.natDegree = r) (hr : 2 ≤ r) (c : ℕ → ℝ[X]) (m : ℕ)
    (hm : 1 ≤ m) (hcm : c m ≠ 0) (hcd : (c m).natDegree = 0) (hc0 : ∀ i, m < i → c i = 0)
    (hrec : ∀ i, derivative (c i) = (k + ((i : ℝ[X]) + 1) * f) * c (i + 1) +
      (((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2))
    (h0 : k * c 0 + (((0 : ℕ) : ℝ[X]) + 1) * X * c 1 = 0) : False := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf; omega
  -- L1
  have L1 : ∀ s i, i + s = m → (∀ i', i < i' → i' ≤ m → k + (i' : ℝ[X]) * f ≠ 0) →
      c i ≠ 0 ∧ (c (i+1) = 0 ∨ (c (i+1) ≠ 0 ∧
        (c i).natDegree = (k + ((i+1 : ℕ) : ℝ[X]) * f).natDegree + (c (i+1)).natDegree + 1 ∧
        (derivative (c i)).leadingCoeff = ((k + ((i+1 : ℕ) : ℝ[X]) * f) * c (i+1)).leadingCoeff)) := by
    intro s
    induction s with
    | zero =>
      intro i hi _
      have : i = m := by omega
      subst this
      exact ⟨hcm, Or.inl (hc0 _ (by omega))⟩
    | succ s ih =>
      intro i hi hne
      obtain ⟨h1, h2⟩ := ih (i+1) (by omega) (fun i' h h' => hne i' (by omega) h')
      have he := hne (i+1) (by omega) (by omega)
      have hp : (k + ((i+1 : ℕ) : ℝ[X]) * f) * c (i+1) ≠ 0 := mul_ne_zero he h1
      have hr' := hrec i
      have e1 : ((i : ℝ[X]) + 1) = ((i+1 : ℕ) : ℝ[X]) := by push_cast; ring
      rw [e1] at hr'
      have hd : (((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2) = 0 ∨
          ((((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2)).natDegree <
          ((k + ((i+1 : ℕ) : ℝ[X]) * f) * c (i+1)).natDegree := by
        rcases h2 with h2 | ⟨h2, h3, _⟩
        · left; rw [h2, mul_zero]
        · right
          rw [(ndX h2 (i+1)).2.1, natDegree_mul he h1, h3]
          have : 0 < (k + ((i+1 : ℕ) : ℝ[X]) * f).natDegree +
              (k + ((i+1+1 : ℕ) : ℝ[X]) * f).natDegree := by
            by_contra hcon
            have ha : (k + ((i+1 : ℕ) : ℝ[X]) * f).natDegree = 0 := by omega
            have hb : (k + ((i+1+1 : ℕ) : ℝ[X]) * f).natDegree = 0 := by omega
            have : f = (k + ((i+1+1 : ℕ) : ℝ[X]) * f) - (k + ((i+1 : ℕ) : ℝ[X]) * f) := by
              push_cast; ring
            have h5 := natDegree_sub_le (k + ((i+1+1 : ℕ) : ℝ[X]) * f) (k + ((i+1 : ℕ) : ℝ[X]) * f)
            rw [← this, ha, hb] at h5
            simp at h5; omega
          omega
      obtain ⟨g1, g2, g3⟩ := add_dom hp hd
      obtain ⟨g4, g5⟩ := natDegree_of_deriv hr' g1
      refine ⟨g4, Or.inr ⟨h1, ?_, ?_⟩⟩
      · rw [g5, g2, natDegree_mul he h1]
      · rw [hr', g3]
  -- existence of j
  by_cases hj : ∃ j ≤ m, k + (j : ℝ[X]) * f = 0
  swap
  · push Not at hj
    obtain ⟨h1, h2⟩ := L1 m 0 (by omega) (fun i' _ h' => hj i' h')
    have he := hj 0 (by omega)
    have he1 := hj 1 hm
    simp only [Nat.cast_zero, zero_mul, add_zero] at he
    have hp : k * c 0 ≠ 0 := mul_ne_zero he h1
    refine (add_dom hp ?_).1 h0
    rcases h2 with h2 | ⟨h2, h3, _⟩
    · left; rw [show c 1 = 0 from h2, mul_zero]
    · right
      rw [(ndX h2 0).2.1, natDegree_mul he h1, h3]
      have : 0 < k.natDegree + (k + ((0+1 : ℕ) : ℝ[X]) * f).natDegree := by
        by_contra hcon
        have ha : k.natDegree = 0 := by omega
        have hb : (k + ((0+1 : ℕ) : ℝ[X]) * f).natDegree = 0 := by omega
        have : f = (k + ((0+1 : ℕ) : ℝ[X]) * f) - k := by push_cast; ring
        have h5 := natDegree_sub_le (k + ((0+1 : ℕ) : ℝ[X]) * f) k
        rw [← this, ha, hb] at h5
        simp at h5; omega
      simp only [zero_add] at *
      omega
  obtain ⟨j, hjm, hkj⟩ := hj
  have hk : k = -((j : ℝ[X]) * f) := eq_neg_of_add_eq_zero_left hkj
  have hE : ∀ i : ℕ, k + (i : ℝ[X]) * f = C ((i : ℝ) - j) * f := by
    intro i; rw [hk]; simp; ring
  have hEn : ∀ i : ℕ, i ≠ j → k + (i : ℝ[X]) * f ≠ 0 ∧ (k + (i : ℝ[X]) * f).natDegree = r := by
    intro i hi
    have : ((i : ℝ) - j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
    rw [hE]
    exact ⟨mul_ne_zero (C_ne_zero.mpr this) hf0, by rw [natDegree_C_mul this, hf]⟩
  have hL := fun i (hi : j ≤ i) (him : i ≤ m) =>
    L1 (m - i) i (by omega) (fun i' h _ => (hEn i' (by omega)).1)
  -- L2
  have L2 : ∀ i, i < j → c i ≠ 0 → (c (i+1)).natDegree ≤ (c i).natDegree → False := by
    intro i
    induction i with
    | zero =>
      intro hi h1 h2
      obtain ⟨e1, e2⟩ := hEn 0 (by omega)
      simp only [Nat.cast_zero, zero_mul, add_zero] at e1 e2
      refine (add_dom (mul_ne_zero e1 h1) ?_).1 h0
      by_cases h3 : c 1 = 0
      · left; rw [h3, mul_zero]
      · right
        rw [(ndX h3 0).2.1, natDegree_mul e1 h1, e2]
        simp only [zero_add] at h2
        omega
    | succ i ih =>
      intro hi h1 h2
      obtain ⟨e1, e2⟩ := hEn (i+1) (by omega)
      have hr' := hrec i
      have e3 : ((i : ℝ[X]) + 1) = ((i+1 : ℕ) : ℝ[X]) := by push_cast; ring
      rw [e3] at hr'
      have hd : (((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2) = 0 ∨
          ((((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2)).natDegree <
          ((k + ((i+1 : ℕ) : ℝ[X]) * f) * c (i+1)).natDegree := by
        by_cases h3 : c (i+2) = 0
        · left; rw [h3, mul_zero]
        · right
          rw [(ndX h3 (i+1)).2.1, natDegree_mul e1 h1, e2]
          have : (c (i+2)).natDegree ≤ (c (i+1)).natDegree := h2
          omega
      obtain ⟨g1, g2, g3⟩ := add_dom (mul_ne_zero e1 h1) hd
      obtain ⟨g4, g5⟩ := natDegree_of_deriv hr' g1
      refine ih (by omega) g4 ?_
      rw [g5, g2, natDegree_mul e1 h1]
      omega
  rcases Nat.eq_zero_or_pos j with hj0 | hjp
  · subst hj0
    have hk0 : k = 0 := by simpa using hk
    have := (hL 1 (by omega) hm).1
    rw [hk0, zero_mul, zero_add] at h0
    exact (ndX this 0).1 h0
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hr1 := hrec j'
  have e3 : ((j' : ℝ[X]) + 1) = ((j'+1 : ℕ) : ℝ[X]) := by push_cast; ring
  rw [e3, hkj, zero_mul, zero_add] at hr1
  have hcj := (hL (j'+1) le_rfl hjm).1
  rcases hjm.eq_or_lt with hjm' | hjm'
  · have hz : c (j'+2) = 0 := hc0 _ (by omega)
    rw [hz, mul_zero] at hr1
    by_cases hz1 : c j' = 0
    · rcases Nat.eq_zero_or_pos j' with hj0 | hjp'
      · subst hj0
        rw [hz1, mul_zero, zero_add] at h0
        exact (ndX hcj 0).1 h0
      · obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
        have hr2 := hrec i
        rw [hz1, mul_zero, zero_add] at hr2
        have hq := ndX hcj (i+1)
        obtain ⟨g4, g5⟩ := natDegree_of_deriv hr2 hq.1
        refine L2 i (by omega) g4 ?_
        rw [hz1]; simp
    · refine L2 j' (by omega) hz1 ?_
      rw [hjm', hcd]; exact Nat.zero_le _
  · obtain ⟨_, h2⟩ := hL (j'+1) le_rfl hjm
    have hz : c (j'+1+1) ≠ 0 := (hL (j'+2) (by omega) (by omega)).1
    rcases h2 with h2 | ⟨_, h3, h4⟩
    · exact hz h2
    obtain ⟨e1, e2⟩ := hEn (j'+1+1) (by omega)
    rw [e2] at h3
    have hq := ndX hz (j'+1)
    obtain ⟨g4, g5⟩ := natDegree_of_deriv hr1 hq.1
    have g6 := lc_of_deriv hr1 hq.1
    rw [hq.2.1] at g5 g6
    rw [hq.2.2] at g6
    -- derivative of c (j'+1)
    have hdn : derivative (c (j'+1)) ≠ 0 := by
      intro h; rw [h] at h4; simp at h4
      rcases h4 with h4 | h4
      · exact e1 (by simpa using h4)
      · exact hz h4
    have g7 := lc_of_deriv rfl hdn
    have g8 := (natDegree_of_deriv rfl hdn).2
    rw [h4, leadingCoeff_mul, hE, leadingCoeff_mul, leadingCoeff_C] at g7
    -- key nonvanishing
    have key : (k + (j' : ℝ[X]) * f) * c j' + ((j' : ℝ[X]) + 1) * X * c (j'+1) ≠ 0 ∧
        ((k + (j' : ℝ[X]) * f) * c j' + ((j' : ℝ[X]) + 1) * X * c (j'+1)).natDegree =
          r + (c (j'+1+1)).natDegree + 2 := by
      obtain ⟨e5, e6⟩ := hEn j' (by omega)
      have hq2 := ndX hcj j'
      have d1 : ((k + (j' : ℝ[X]) * f) * c j').natDegree = r + (c (j'+1+1)).natDegree + 2 := by
        rw [natDegree_mul e5 g4, e6, g5]; ring
      have d2 : (((j' : ℝ[X]) + 1) * X * c (j'+1)).natDegree = r + (c (j'+1+1)).natDegree + 2 := by
        rw [hq2.2.1, h3]
      have l1 : ((k + (j' : ℝ[X]) * f) * c j').leadingCoeff = - f.leadingCoeff * (c j').leadingCoeff := by
        rw [leadingCoeff_mul, hE, leadingCoeff_mul, leadingCoeff_C]; push_cast; ring
      have hco : ((k + (j' : ℝ[X]) * f) * c j' + ((j' : ℝ[X]) + 1) * X * c (j'+1)).coeff
          (r + (c (j'+1+1)).natDegree + 2) ≠ 0 := by
        rw [coeff_add]
        have l1' := l1
        have l2' := hq2.2.2
        unfold leadingCoeff at l1' l2'
        rw [d1] at l1'
        rw [d2] at l2'
        rw [l1', l2']
        change - f.leadingCoeff * (c j').leadingCoeff + (j' + 1) * (c (j'+1)).leadingCoeff ≠ 0
        have d3 : (derivative (c (j'+1))).natDegree = r + (c (j'+1+1)).natDegree := by omega
        rw [d3] at g7
        set A := (c (j'+1+1)).leadingCoeff
        set δ := (c (j'+1+1)).natDegree
        set B := (c j').leadingCoeff
        set E := (c (j'+1)).leadingCoeff
        set φ := f.leadingCoeff
        have hA : A ≠ 0 := by simpa [A] using hz
        have hφ : φ ≠ 0 := by simpa [φ] using hf0
        intro hcon
        push_cast at g6 g7
        have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
        have hδ : (0 : ℝ) ≤ δ := by positivity
        have hjj : (0 : ℝ) ≤ j' := by positivity
        have g7' : φ * A = E * (r + δ + 1) := by linear_combination g7
        have g6' : (j' + 2) * A = B * (δ + 2) := by linear_combination g6
        have : φ * A * ((j' + 1) * (δ + 2) - (j' + 2) * (r + δ + 1)) = 0 := by
          linear_combination (r + δ + 1) * (δ + 2) * hcon + (j'+1) * (δ+2) * g7' - φ * (r + δ + 1) * g6'
        have h9 : (((j' : ℝ) + 1) * (δ + 2) - (j' + 2) * (r + δ + 1)) < 0 := by nlinarith
        exact mul_ne_zero (mul_ne_zero hφ hA) h9.ne this
      refine ⟨fun h => hco (by rw [h, coeff_zero]), le_antisymm ?_ (le_natDegree_of_ne_zero hco)⟩
      refine (natDegree_add_le _ _).trans ?_
      rw [d1, d2, max_self]
    rcases Nat.eq_zero_or_pos j' with hj0 | hjp'
    · subst hj0
      apply key.1
      simpa using h0
    · obtain ⟨i, rfl⟩ : ∃ i, j' = i + 1 := ⟨j' - 1, by omega⟩
      have hr2 := hrec i
      have e7 : ((i : ℝ[X]) + 1) = ((i+1 : ℕ) : ℝ[X]) := by push_cast; ring
      rw [e7] at hr2
      obtain ⟨q4, q5⟩ := natDegree_of_deriv hr2 key.1
      refine L2 i (by omega) q4 ?_
      have := key.2
      rw [q5, g5]
      have q6 : ((k + ((i+1 : ℕ) : ℝ[X]) * f) * c (i+1) +
        (((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i + 2)).natDegree = _ := key.2
      rw [q6]; omega

end OMA.P_mo_307496
end

section
open Polynomial Polynomial.Bivariate
namespace OMA.P_mo_307496

/-- partial derivative in the inner variable -/
noncomputable def dx : Derivation ℝ ℝ[X][Y] ℝ[X][Y] :=
  Derivation.mk' ((swap (R := ℝ)).toLinearMap ∘ₗ
    ((derivative (R := ℝ[X])).restrictScalars ℝ) ∘ₗ (swap (R := ℝ)).toLinearMap) (by
      intro a b
      simp [derivative_mul, swap_swap_apply]
      ring)

lemma dx_apply (p : ℝ[X][Y]) : dx p = swap (derivative (swap p)) := rfl

noncomputable def dy : Derivation ℝ ℝ[X][Y] ℝ[X][Y] :=
  Derivation.mk' ((derivative (R := ℝ[X])).restrictScalars ℝ) (by
      intro a b
      simp [derivative_mul]
      ring)

lemma dy_apply (p : ℝ[X][Y]) : dy p = derivative p := rfl

lemma dx_C (a : ℝ[X]) : dx (C a) = C (derivative a) := by
  rw [dx_apply, swap_C, derivative_map, swap_map_C]

lemma dx_Y : dx (Y : ℝ[X][Y]) = 0 := by
  rw [dx_apply, swap_Y, derivative_C, map_zero]

lemma dx_coeff (p : ℝ[X][Y]) (i : ℕ) : (dx p).coeff i = derivative (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, Derivation.leibniz, Derivation.leibniz_pow, dx_Y, dx_C]
    simp only [smul_zero, zero_add, smul_eq_mul, coeff_C_mul, coeff_X_pow, mul_comm (X ^ n : ℝ[X][Y])]
    rcases eq_or_ne i n with rfl | h
    · simp
    · simp [h, h.symm]

/-- the Liénard derivation -/
noncomputable def DD (F : ℝ[X]) : Derivation ℝ ℝ[X][Y] ℝ[X][Y] :=
  ((Y : ℝ[X][Y]) - C F) • dx - (C X : ℝ[X][Y]) • dy

lemma DD_apply (F : ℝ[X]) (p : ℝ[X][Y]) :
    DD F p = (Y - C F) * dx p - C X * derivative p := by
  simp [DD, dy_apply]

lemma dx_comp (F : ℝ[X]) (q : ℝ[X][Y]) :
    dx (q.comp (Y + C F)) = (dx q).comp (Y + C F) +
      (derivative q).comp (Y + C F) * C (derivative F) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, map_add, hp, hq]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [mul_comp, C_comp, X_pow_comp, Derivation.leibniz, Derivation.leibniz_pow, dx_Y, dx_C,
      map_add, derivative_mul, derivative_C, derivative_X_pow, smul_eq_mul, zero_add, zero_mul,
      nsmul_eq_mul, mul_zero, add_zero, add_comp, natCast_comp, C_eq_natCast, map_natCast]
    ring

theorem odani (F : ℝ[X]) (hF : 3 ≤ F.natDegree) (q : ℝ[X][Y]) (hq : q ≠ 0)
    (h : q ∣ DD F q) : IsUnit q := by
  obtain ⟨k, hk⟩ := h
  rw [DD_apply] at hk
  set S : ℝ[X][Y] := Y + C F with hS
  set p := q.comp S with hp
  have hSd : S.natDegree = 1 := natDegree_X_add_C F
  have hpd : p.natDegree = q.natDegree := by rw [hp, natDegree_comp, hSd, mul_one]
  have hp0 : p ≠ 0 := by
    intro h0
    have : p.comp (Y - C F) = q := by rw [hp, comp_assoc]; simp [hS]
    rw [h0, zero_comp] at this; exact hq this.symm
  have hder : derivative p = (derivative q).comp S := by
    rw [hp, derivative_comp]; simp [hS]
  set K := k.comp S with hK
  have key : Y * dx p - (C X + C (derivative F) * Y) * derivative p = K * p := by
    have h1 := congrArg (fun a => a.comp S) hk
    simp only [sub_comp, mul_comp, X_comp, C_comp] at h1
    have h2 := dx_comp F q
    rw [← hS, ← hp, ← hder] at h2
    rw [← hder, ← hp, ← hK] at h1
    have h3 : (dx q).comp S = dx p - derivative p * C (derivative F) := by rw [h2]; ring
    rw [h3] at h1
    have h4 : S - C F = Y := by rw [hS]; ring
    rw [h4] at h1
    linear_combination h1
  set f := derivative F with hf
  set m := p.natDegree with hm
  set c : ℕ → ℝ[X] := fun i => p.coeff i with hc
  have cm : c m ≠ 0 := by simpa [hc, hm] using hp0
  have hdxn : (dx p).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [dx_coeff, coeff_eq_zero_of_natDegree_lt hN]; simp
  have hdern : (derivative p).natDegree ≤ m := (natDegree_derivative_le p).trans (Nat.sub_le _ _)
  -- K has degree ≤ 1
  have cf : ∀ i, (Y * dx p - (C X + C f * Y) * derivative p).coeff (i+1) =
      derivative (c i) - (((i + 1 : ℕ) : ℝ[X]) + 1) * X * c (i+2) - f * (((i : ℝ[X]) + 1) * c (i+1)) := by
    intro i
    rw [show Y * dx p - (C X + C f * Y) * derivative p =
      dx p * Y - C X * derivative p - C f * (derivative p * Y) by ring]
    rw [coeff_sub, coeff_sub, coeff_mul_X, coeff_C_mul, coeff_C_mul, coeff_mul_X, dx_coeff,
      coeff_derivative, coeff_derivative]
    simp only [hc]; push_cast; ring
  have cf0 : (Y * dx p - (C X + C f * Y) * derivative p).coeff 0 = - (X * c 1) := by
    rw [show Y * dx p - (C X + C f * Y) * derivative p =
      dx p * Y - C X * derivative p - C f * (derivative p * Y) by ring]
    rw [coeff_sub, coeff_sub, coeff_mul_X_zero, coeff_C_mul, coeff_C_mul, coeff_mul_X_zero,
      coeff_derivative]
    simp [hc]
  have hz : ∀ i, m < i → c i = 0 := fun i hi => coeff_eq_zero_of_natDegree_lt hi
  have hKd : K.natDegree = 0 ∧ derivative (c m) = 0 := by
    by_cases hK0 : K = 0
    · refine ⟨by simp [hK0], ?_⟩
      have h1 := cf m
      rw [key, hK0, hz (m+1) (by omega), hz (m+2) (by omega)] at h1
      simpa using h1.symm
    have hle : K.natDegree + m ≤ m + 1 := by
      rw [hm, ← natDegree_mul hK0 hp0, ← key, natDegree_le_iff_coeff_eq_zero]
      intro N hN
      obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
      rw [cf, hz i (by omega), hz (i+1) (by omega), hz (i+2) (by omega)]; simp
    have h1 := cf m
    rw [key, hz (m+1) (by omega), hz (m+2) (by omega)] at h1
    have h2 : (K * p).coeff (1 + m) = K.coeff 1 * c m :=
      coeff_mul_add_eq_of_natDegree_le (by omega) le_rfl
    rw [add_comm, h1] at h2
    have h3 : derivative (c m) = 0 := by
      by_contra h3
      have h4 : K.coeff 1 ≠ 0 := by
        intro h4; rw [h4] at h2; simp at h2; exact h3 (derivative_eq_zero.mpr h2)
      have h5 := congrArg natDegree h2
      simp only [mul_zero, sub_zero] at h5
      rw [natDegree_mul h4 cm] at h5
      have h6 : (c m).natDegree ≠ 0 := by
        intro h6; apply h3; rw [eq_C_of_natDegree_eq_zero h6]; simp
      have := natDegree_derivative_lt h6
      omega
    refine ⟨?_, h3⟩
    rw [h3] at h2
    have h4 : K.coeff 1 = 0 := by
      simp at h2; exact h2.resolve_right cm
    by_contra h5
    have h6 : K.natDegree = 1 := by omega
    rw [← h6] at h4
    exact hK0 (by simpa using h4)
  obtain ⟨hK0, hcm'⟩ := hKd
  have hcmd : (c m).natDegree = 0 := derivative_eq_zero.mp hcm'
  have hKC : K = C (K.coeff 0) := eq_C_of_natDegree_eq_zero hK0
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · have hq0 : q.natDegree = 0 := by omega
    have e1 : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hq0
    have e2 : p = q := by rw [hp, e1]; simp
    have e3 : c 0 = q.coeff 0 := by simp only [hc]; rw [e2]
    rw [hm0] at hcmd cm
    rw [e3] at hcmd cm
    rw [e1, isUnit_C, eq_C_of_natDegree_eq_zero hcmd, isUnit_C]
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [eq_C_of_natDegree_eq_zero hcmd, h0] at cm
    simp at cm
  exfalso
  have hfd : f.natDegree = F.natDegree - 1 := by
    have h0 : f ≠ 0 := by
      intro h0
      have := derivative_eq_zero.mp h0
      omega
    have : F.natDegree = f.natDegree + 1 := (natDegree_of_deriv (c := F) hf.symm h0).2
    omega
  refine seq_no f (K.coeff 0) _ hfd (by omega) c m hm1 cm hcmd hz ?_ ?_
  · intro i
    have h1 := cf i
    rw [key, hKC, coeff_C_mul] at h1
    change K.coeff 0 * c (i+1) = _ at h1
    linear_combination -h1
  · have h1 := cf0
    rw [key, hKC, coeff_C_mul] at h1
    change K.coeff 0 * c 0 = _ at h1
    push_cast
    linear_combination h1

end OMA.P_mo_307496
end

section
open Polynomial
namespace OMA.P_mo_307496

/-- a discrete valuation ring with an adapted derivation, hands-on -/
structure VD {K : Type} [Field K] [Algebra ℝ K] (O : Subalgebra ℝ K) (t : K)
    (δ : Derivation ℝ K K) : Prop where
  t0 : t ≠ 0
  tm : t ∈ O
  ti : t⁻¹ ∉ O
  fac : ∀ f : K, f ≠ 0 → ∃ m : ℤ, ∃ e ∈ O, e⁻¹ ∈ O ∧ e ≠ 0 ∧ f = t ^ m * e
  dO : ∀ f ∈ O, δ f ∈ O
  dt : (δ t)⁻¹ ∈ O
  dt0 : δ t ≠ 0

variable {K : Type} [Field K] [Algebra ℝ K] {O : Subalgebra ℝ K} {t : K} {δ : Derivation ℝ K K}

def Ho (O : Subalgebra ℝ K) (t : K) (f : K) (m : ℤ) : Prop :=
  ∃ e ∈ O, e⁻¹ ∈ O ∧ e ≠ 0 ∧ f = t ^ m * e

namespace VD

lemma ne0 (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) : f ≠ 0 := by
  obtain ⟨e, _, _, h0, rfl⟩ := h
  exact mul_ne_zero (zpow_ne_zero _ V.t0) h0

lemma tpow (V : VD O t δ) {m : ℤ} (hm : 0 ≤ m) : t ^ m ∈ O := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  simpa using pow_mem V.tm n

lemma mem (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) (hm : 0 ≤ m) : f ∈ O := by
  obtain ⟨e, h1, _, h0, rfl⟩ := h
  exact mul_mem (V.tpow hm) h1

lemma nonneg (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) (hf : f ∈ O) : 0 ≤ m := by
  by_contra hm
  obtain ⟨e, h1, h2, h0, rfl⟩ := h
  apply V.ti
  have h3 := mul_mem (mul_mem (V.tpow (show 0 ≤ -m - 1 by omega)) hf) h2
  have : t ^ (-m - 1) * (t ^ m * e) * e⁻¹ = t⁻¹ := by
    rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h0, mul_one, ← zpow_add₀ V.t0, ← zpow_neg_one]
    congr 1; ring
  rwa [this] at h3

lemma hmul (V : VD O t δ) {f g : K} {m n : ℤ} (h : Ho O t f m) (h' : Ho O t g n) : Ho O t (f * g) (m + n) := by
  obtain ⟨e, h1, h2, h0, rfl⟩ := h
  obtain ⟨e', h1', h2', h0', rfl⟩ := h'
  refine ⟨e * e', mul_mem h1 h1', ?_, mul_ne_zero h0 h0', ?_⟩
  · rw [mul_inv]; exact mul_mem h2 h2'
  · rw [zpow_add₀ V.t0]; ring

lemma hinv (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) : Ho O t f⁻¹ (-m) := by
  obtain ⟨e, h1, h2, h0, rfl⟩ := h
  exact ⟨e⁻¹, h2, by rwa [inv_inv], inv_ne_zero h0, by rw [mul_inv, zpow_neg]⟩

lemma uniq (V : VD O t δ) {f : K} {m n : ℤ} (h : Ho O t f m) (h' : Ho O t f n) : m = n := by
  have h1 := V.hmul h (V.hinv h')
  have h2 := V.hmul h' (V.hinv h)
  rw [mul_inv_cancel₀ (V.ne0 h)] at h1 h2
  have := V.nonneg h1 (one_mem _)
  have := V.nonneg h2 (one_mem _)
  omega

lemma exi (V : VD O t δ) {f : K} (hf : f ≠ 0) : ∃ m, Ho O t f m := by
  obtain ⟨m, e, h⟩ := V.fac f hf
  exact ⟨m, e, h⟩

lemma hpow (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) (n : ℕ) : Ho O t (f ^ n) (n * m) := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp [one_mem], one_ne_zero, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    convert V.hmul ih h using 1
    push_cast; ring

lemma hconst (V : VD O t δ) {r : ℝ} (hr : r ≠ 0) : Ho O t (algebraMap ℝ K r) 0 :=
  ⟨_, O.algebraMap_mem r, by rw [← map_inv₀]; exact O.algebraMap_mem _,
    by simpa using hr, by simp⟩

lemma hint (V : VD O t δ) {m : ℤ} (hm : m ≠ 0) : Ho O t (m : K) 0 := by
  have := V.hconst (r := (m : ℝ)) (by exact_mod_cast hm)
  simpa using this

lemma unit_add (V : VD O t δ) {e r : K} (h : e ∈ O) (hi : e⁻¹ ∈ O) (h0 : e ≠ 0) (hr : r ∈ O) :
    Ho O t (e + t * r) 0 := by
  have hu : e + t * r ∈ O := add_mem h (mul_mem V.tm hr)
  have key : ∀ s ∈ O, e + t * r ≠ t * s := by
    intro s hs hh
    apply V.ti
    have h1 : e = t * (s - r) := by linear_combination hh
    have h2 : t⁻¹ = (s - r) * e⁻¹ := by
      have : s - r ≠ 0 := by rintro h3; rw [h3, mul_zero] at h1; exact h0 h1
      rw [h1]; field_simp [V.t0]
    rw [h2]; exact mul_mem (sub_mem hs hr) hi
  have hn : e + t * r ≠ 0 := by simpa using key 0 (zero_mem _)
  obtain ⟨m, hm⟩ := V.exi hn
  have h1 := V.nonneg hm hu
  rcases h1.eq_or_lt with h2 | h2
  · rwa [← h2] at hm
  · exfalso
    obtain ⟨e', g1, g2, g3, g4⟩ := hm
    refine key (t ^ (m - 1) * e') (mul_mem (V.tpow (by omega)) g1) ?_
    rw [g4, ← mul_assoc, ← zpow_one_add₀ V.t0]; congr 2; ring

lemma add_small (V : VD O t δ) {f r : K} {m : ℤ} (h : Ho O t f m) (hr : r ∈ O) :
    Ho O t (f + t ^ (m + 1) * r) m := by
  obtain ⟨e, h1, h2, h0, rfl⟩ := h
  obtain ⟨e', g1, g2, g3, g4⟩ := V.unit_add h1 h2 h0 hr
  refine ⟨e', g1, g2, g3, ?_⟩
  rw [zpow_zero, one_mul] at g4
  rw [← g4, zpow_add₀ V.t0]; simp; ring

lemma add_lt (V : VD O t δ) {f g : K} {m n : ℤ} (h : Ho O t f m) (h' : Ho O t g n) (hmn : m < n) :
    Ho O t (f + g) m := by
  obtain ⟨e', g1, g2, g3, rfl⟩ := h'
  have := V.add_small h (mul_mem (V.tpow (show 0 ≤ n - m - 1 by omega)) g1)
  rwa [← mul_assoc, ← zpow_add₀ V.t0, show m + 1 + (n - m - 1) = n by ring] at this

lemma add_mem' (V : VD O t δ) {f g : K} {m : ℤ} (h : Ho O t f m) (h' : g ∈ O) (hm : m < 0) :
    Ho O t (f + g) m := by
  by_cases hg : g = 0
  · simpa [hg] using h
  obtain ⟨n, hn⟩ := V.exi hg
  exact V.add_lt h hn (by have := V.nonneg hn h'; omega)

lemma hdt (V : VD O t δ) : Ho O t (δ t) 0 := ⟨_, V.dO _ V.tm, V.dt, V.dt0, by simp⟩

lemma hder (V : VD O t δ) {f : K} {m : ℤ} (h : Ho O t f m) (hm : m ≠ 0) : Ho O t (δ f) (m - 1) := by
  obtain ⟨e, h1, h2, h0, rfl⟩ := h
  have ha : Ho O t ((m : K) * t ^ (m - 1) * δ t * e) (m - 1) := by
    have := V.hmul (V.hmul (V.hmul (V.hint hm) (⟨1, one_mem _, by simp [one_mem], one_ne_zero, by simp⟩ : Ho O t (t ^ (m-1)) (m-1))) V.hdt)
      (⟨e, h1, h2, h0, by simp⟩ : Ho O t e 0)
    simpa using this
  have := V.add_small ha (V.dO _ h1)
  convert this using 1
  rw [Derivation.leibniz, Derivation.leibniz_zpow]
  simp only [smul_eq_mul, zsmul_eq_mul, sub_add_cancel]
  ring

lemma aeval_big (V : VD O t δ) {G : K} {l : ℤ} (hG : Ho O t G (-l)) (hl : 0 ≤ l) (p : ℝ[X]) (k : ℕ)
    (hk : p.natDegree ≤ k) : t ^ ((k : ℤ) * l) * aeval G p ∈ O := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hk), Finset.mul_sum]
  refine sum_mem fun i hi => ?_
  have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨e, h1, _, _, rfl⟩ := hG
  have : t ^ ((k : ℤ) * l) * p.coeff i • (t ^ (-l) * e) ^ i =
      p.coeff i • (t ^ (((k : ℤ) - i) * l) * e ^ i) := by
    rw [mul_smul_comm, mul_pow, ← mul_assoc, ← zpow_natCast (t ^ (-l)), ← zpow_mul, ← zpow_add₀ V.t0]
    congr 3; ring
  rw [this]
  exact O.smul_mem (mul_mem (V.tpow (mul_nonneg (by omega) hl)) (pow_mem h1 i)) _

lemma aeval_pole (V : VD O t δ) {G : K} {l : ℤ} (hG : Ho O t G (-l)) (hl : 0 < l) (p : ℝ[X]) (hp : p ≠ 0) :
    Ho O t (aeval G p) (-(p.natDegree * l)) := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · rw [h0]
    rw [eq_C_of_natDegree_eq_zero h0] at hp ⊢
    simpa using V.hconst (r := p.coeff 0) (by simpa using hp)
  have h1 : Ho O t (algebraMap ℝ K p.leadingCoeff * G ^ p.natDegree) (-(p.natDegree * l)) := by
    have := V.hmul (V.hconst (leadingCoeff_ne_zero.mpr hp)) (V.hpow hG p.natDegree)
    convert this using 1; ring
  have h2 := V.aeval_big hG hl.le p.eraseLead (p.natDegree - 1) (eraseLead_natDegree_le p)
  have h3 := V.add_small h1 (mul_mem (V.tpow (show 0 ≤ l - 1 by omega)) h2)
  convert h3 using 1
  rw [← mul_assoc, ← mul_assoc, ← zpow_add₀ V.t0, ← zpow_add₀ V.t0]
  rw [show -(↑p.natDegree * l) + 1 + (l - 1) + (((p.natDegree - 1 : ℕ) : ℤ) * l) = 0 by
    push_cast [Nat.cast_sub h0]; ring, zpow_zero, one_mul]
  have h9 := congrArg (aeval G) (eraseLead_add_C_mul_X_pow p)
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at h9
  linear_combination -h9

/-- main pole lemma -/
theorem pole (V : VD O t δ) (F : ℝ[X]) (hF : 3 ≤ F.natDegree) {G H μ φ L : K}
    (E : δ H * (H - aeval G F) = -(G * δ G)) (hG0 : G ≠ 0) (hW0 : H - aeval G F ≠ 0)
    (hμ : μ ≠ 0) (hφ : t * φ ∈ O) (hL : L * (H - aeval G F) = δ G)
    (hdμ : δ μ = μ * (φ - aeval G (derivative F) * L)) : H ∈ O := by
  by_contra hH
  have hH0 : H ≠ 0 := by rintro rfl; exact hH (zero_mem _)
  have hFn : F ≠ 0 := by rintro rfl; simp at hF
  obtain ⟨m', hm'⟩ := V.exi hH0
  obtain ⟨m, rfl⟩ : ∃ m, m' = -m := ⟨-m', by ring⟩
  have hm : 0 < m := by
    by_contra h; exact hH (V.mem hm' (by omega))
  have hdH := V.hder hm' (by omega)
  obtain ⟨w, hw⟩ := V.exi hW0
  have hl := V.hmul hdH hw
  obtain ⟨p, hp⟩ := V.exi hG0
  rcases le_or_gt 0 p with hp0 | hp0
  · have hGO := V.mem hp hp0
    have hFG : aeval G F ∈ O := by
      have := (aeval (⟨G, hGO⟩ : O) F).2
      rwa [← Subalgebra.coe_val, ← aeval_algHom_apply] at this
    have hw' := V.add_mem' hm' (neg_mem hFG) (by omega)
    rw [← sub_eq_add_neg] at hw'
    have := V.uniq hw hw'
    rw [E] at hl
    have := V.nonneg hl (neg_mem (mul_mem hGO (V.dO _ hGO)))
    omega
  obtain ⟨l, rfl⟩ : ∃ l, p = -l := ⟨-p, by ring⟩
  have hl0 : 0 < l := by omega
  have hdG := V.hder hp (by omega)
  have hr := V.hmul (V.hint (m := -1) (by omega)) (V.hmul hp hdG)
  have hFG := V.aeval_pole hp hl0 F hFn
  have hFG' := V.hmul (V.hint (m := -1) (by omega)) hFG
  have hN : 3 * l ≤ F.natDegree * l := by
    have : (3 : ℤ) ≤ F.natDegree := by exact_mod_cast hF
    nlinarith
  set N : ℤ := F.natDegree * l with hNdef
  have e1 : -m - 1 + w = 0 + (-l + (-l - 1)) := by
    apply V.uniq hl
    rw [E]; simpa using hr
  have e2 : m = N := by
    have hadd : H - aeval G F = H + ((-1 : ℤ) : K) * aeval G F := by push_cast; ring
    rcases lt_trichotomy m N with h | h | h
    · have := V.add_lt hFG' hm' (by omega)
      rw [add_comm, ← hadd] at this
      have := V.uniq hw this
      omega
    · exact h
    · have := V.add_lt hm' hFG' (by omega)
      rw [← hadd] at this
      have := V.uniq hw this
      omega
  have hdF : derivative F ≠ 0 := by
    intro h; have := derivative_eq_zero.mp h; omega
  have hFd := V.aeval_pole hp hl0 _ hdF
  have hdn : ((derivative F).natDegree : ℤ) * l = N - l := by
    have h1 : (derivative F).natDegree = F.natDegree - 1 := by
      apply le_antisymm (natDegree_derivative_le F)
      apply le_natDegree_of_ne_zero
      rw [coeff_derivative, show F.natDegree - 1 + 1 = F.natDegree by omega]
      exact mul_ne_zero (by simpa using hFn) (by positivity)
    rw [h1, Nat.cast_sub (by omega)]; push_cast; rw [hNdef]; ring
  rw [hdn] at hFd
  have hLe : L = δ G * (H - aeval G F)⁻¹ := by rw [← hL]; field_simp
  have hLo := V.hmul hdG (V.hinv hw)
  rw [← hLe] at hLo
  have ht : Ho O t t 1 := ⟨1, one_mem _, by simp [one_mem], one_ne_zero, by simp⟩
  have hbig := V.hmul ht (V.hmul hFd hLo)
  have hin : t * (aeval G (derivative F) * L) ∈ O := by
    have h1 : t * (aeval G (derivative F) * L) = t * φ - t * δ μ * μ⁻¹ := by
      rw [hdμ]; field_simp; ring
    rw [h1]
    refine sub_mem hφ ?_
    obtain ⟨k, hk⟩ := V.exi hμ
    by_cases hk0 : k = 0
    · subst hk0
      have := V.hinv hk
      exact mul_mem (mul_mem V.tm (V.dO _ (V.mem hk le_rfl))) (V.mem this (by omega))
    · refine V.mem (V.hmul (V.hmul ht (V.hder hk hk0)) (V.hinv hk)) ?_
      omega
  have := V.nonneg hbig hin
  omega

/-- order of G at a pole -/
theorem Gpole (V : VD O t δ) (F : ℝ[X]) (hF : F ≠ 0) {G h ψ : K} {l j : ℤ}
    (E : G * δ G = ψ * (h - aeval G F)) (hG : Ho O t G (-l)) (hl : 0 < l) (hN : 1 ≤ F.natDegree)
    (hψ : Ho O t ψ j) (hh : h ∈ O) : -2 * l - 1 = j - F.natDegree * l := by
  have h1 := V.hmul hG (V.hder hG (by omega))
  have h2 := V.hmul (V.hint (m := -1) (by omega)) (V.aeval_pole hG hl F hF)
  have h3 := V.add_mem' h2 hh (by
    have : (1 : ℤ) ≤ F.natDegree := by exact_mod_cast hN
    nlinarith)
  have h4 := V.hmul hψ h3
  rw [show ψ * (((-1 : ℤ) : K) * aeval G F + h) = G * δ G by rw [E]; push_cast; ring] at h4
  have := V.uniq h1 h4
  linarith

theorem Gzero (V : VD O t δ) (F : ℝ[X]) {G h ψ : K} {l j : ℤ}
    (E : G * δ G = ψ * (h - aeval G F)) (hG : Ho O t G l) (hl : 0 < l)
    (hψ : Ho O t ψ j) (hh : Ho O t (h - algebraMap ℝ K (F.eval 0)) 0) : 2 * l - 1 = j := by
  have h1 := V.hmul hG (V.hder hG (by omega))
  have hGO := V.mem hG hl.le
  obtain ⟨P, hP⟩ : ∃ P : ℝ[X], F = C (F.eval 0) + X * P := by
    refine ⟨divX F, ?_⟩
    conv_lhs => rw [← X_mul_divX_add F]
    rw [coeff_zero_eq_eval_zero, add_comm]
  have hPO : aeval G P ∈ O := by
    have := (aeval (⟨G, hGO⟩ : O) P).2
    rwa [← Subalgebra.coe_val, ← aeval_algHom_apply] at this
  have h5 : Ho O t (h - aeval G F) 0 := by
    obtain ⟨e, g1, g2, g3, g4⟩ := hG
    have := V.add_small hh (neg_mem (mul_mem (mul_mem (V.tpow (show 0 ≤ l - 1 by omega)) g1) hPO))
    convert this using 1
    conv_lhs => rw [hP]
    simp only [map_add, map_mul, aeval_X, aeval_C]
    have : t ^ (0 + 1 : ℤ) * -(t ^ (l - 1) * e * aeval G P) = - (G * aeval G P) := by
      rw [g4]
      rw [show t ^ (l:ℤ) = t ^ (0+1 : ℤ) * t ^ (l - 1) by rw [← zpow_add₀ V.t0]; congr 1; ring]
      ring
    rw [this]; ring
  have h4 := V.hmul hψ h5
  rw [← E] at h4
  have := V.uniq h1 h4
  linarith

end VD
end OMA.P_mo_307496
end

section
open Polynomial Set Filter Topology
namespace OMA.P_mo_307496

/-- scalar form of a solution -/
def LS (F : ℝ[X]) (x y : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (y t - F.eval (x t)) t) ∧ ∀ t, HasDerivAt y (-x t) t

structure PS (F : ℝ[X]) (x y : ℝ → ℝ) (T : ℝ) : Prop where
  sol : LS F x y
  Tpos : 0 < T
  px : Function.Periodic x T
  py : Function.Periodic y T
  nc : ∃ t, x t ≠ 0

noncomputable def VF (F : ℝ[X]) (p : ℝ × ℝ) : ℝ × ℝ := (p.2 - F.eval p.1, -p.1)

lemma VF_contDiff (F : ℝ[X]) : ContDiff ℝ 1 (VF F) := by
  unfold VF
  refine (contDiff_snd.sub ?_).prodMk contDiff_fst.neg
  exact (show ContDiff ℝ 1 (fun t : ℝ => F.eval t) by simpa using F.contDiff_aeval (𝕜 := ℝ) 1).comp contDiff_fst

def box (R : ℝ) : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R

lemma VF_lip (F : ℝ[X]) (R : ℝ) : ∃ K, LipschitzOnWith K (VF F) (box R) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod isCompact_Icc)
    ((VF_contDiff F).locallyLipschitz.locallyLipschitzOn)

lemma LS.pair {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) (t : ℝ) :
    HasDerivAt (fun t => (x t, y t)) (VF F (x t, y t)) t := (h.1 t).prodMk (h.2 t)

lemma LS.cx {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (h.1 t).continuousAt
lemma LS.cy {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t => (h.2 t).continuousAt

lemma LS.shift {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) (s : ℝ) :
    LS F (fun t => x (t + s)) (fun t => y (t + s)) :=
  ⟨fun t => (h.1 (t + s)).comp_add_const t s, fun t => (h.2 (t + s)).comp_add_const t s⟩

lemma bdd_of_per {x : ℝ → ℝ} (hc : Continuous x) {T : ℝ} (hT : T ≠ 0) (hp : Function.Periodic x T) :
    ∃ R, ∀ t, |x t| ≤ R := by
  obtain ⟨R, hR⟩ := (hp.isBounded_of_continuous hT hc).exists_norm_le
  exact ⟨R, fun t => hR _ (mem_range_self t)⟩

lemma uniq_bdd {F : ℝ[X]} {x y x' y' : ℝ → ℝ} (h : LS F x y) (h' : LS F x' y') {R : ℝ}
    (b : ∀ t, |x t| ≤ R ∧ |y t| ≤ R) (b' : ∀ t, |x' t| ≤ R ∧ |y' t| ≤ R) {t0 : ℝ}
    (e1 : x t0 = x' t0) (e2 : y t0 = y' t0) : ∀ t, x t = x' t ∧ y t = y' t := by
  obtain ⟨K, hK⟩ := VF_lip F R
  have := ODE_solution_unique_univ (v := fun _ => VF F) (s := fun _ => box R) (K := K) (t₀ := t0)
    (fun _ => hK) (f := fun t => (x t, y t)) (g := fun t => (x' t, y' t))
    (fun t => ⟨h.pair t, abs_le.mp (b t).1, abs_le.mp (b t).2⟩)
    (fun t => ⟨h'.pair t, abs_le.mp (b' t).1, abs_le.mp (b' t).2⟩) (by simp [e1, e2])
  intro t
  have := congrFun this t
  simpa using this

lemma PS.bdd {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) :
    ∃ R, ∀ t, |x t| ≤ R ∧ |y t| ≤ R := by
  obtain ⟨R1, h1⟩ := bdd_of_per h.sol.cx h.Tpos.ne' h.px
  obtain ⟨R2, h2⟩ := bdd_of_per h.sol.cy h.Tpos.ne' h.py
  exact ⟨max R1 R2, fun t => ⟨(h1 t).trans (le_max_left _ _), (h2 t).trans (le_max_right _ _)⟩⟩

lemma PS.uniq {F : ℝ[X]} {x y x' y' : ℝ → ℝ} {T T' : ℝ} (h : PS F x y T) (h' : PS F x' y' T')
    {s s' : ℝ} (e1 : x s = x' s') (e2 : y s = y' s') :
    ∀ t, x (t + s) = x' (t + s') ∧ y (t + s) = y' (t + s') := by
  obtain ⟨R1, h1⟩ := h.bdd
  obtain ⟨R2, h2⟩ := h'.bdd
  exact uniq_bdd (R := max R1 R2) (h.sol.shift s) (h'.sol.shift s')
    (fun t => ⟨(h1 _).1.trans (le_max_left _ _), (h1 _).2.trans (le_max_left _ _)⟩)
    (fun t => ⟨(h2 _).1.trans (le_max_right _ _), (h2 _).2.trans (le_max_right _ _)⟩)
    (t0 := 0) (by simpa using e1) (by simpa using e2)

/-- no equilibrium on a nonconstant periodic solution -/
lemma PS.noeq {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) {s : ℝ} (e1 : x s = 0) :
    y s ≠ F.eval 0 := by
  intro e2
  obtain ⟨R, hR⟩ := h.bdd
  have hc : LS F (fun _ => 0) (fun _ => F.eval 0) :=
    ⟨fun t => by simpa using hasDerivAt_const t (0:ℝ), fun t => by simpa using hasDerivAt_const t (F.eval 0)⟩
  obtain ⟨t, ht⟩ := h.nc
  apply ht
  refine (uniq_bdd h.sol hc hR (R := R) (t0 := s) (fun t => ?_) e1 e2 t).1
  have := hR s
  rw [e1, e2] at this
  exact this

lemma pos_right {x : ℝ → ℝ} {c t0 : ℝ} (h : HasDerivAt x c t0) (hx : x t0 = 0) (hc : 0 < c) :
    ∃ η > 0, ∀ t ∈ Ioo t0 (t0 + η), 0 < x t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.mp h).eventually (lt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨η, hη, h2⟩ := h1
  refine ⟨η, hη, fun t ht => ?_⟩
  have h3 := h2 (y := t) (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2])
    (by simp; linarith [ht.1])
  rw [slope_def_field, hx, sub_zero] at h3
  have h4 : 0 < t - t0 := by linarith [ht.1]
  exact (div_pos_iff_of_pos_right h4).mp h3

lemma y_anti {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) {a b : ℝ} (hp : ∀ t ∈ Ioo a b, 0 < x t) :
    StrictAntiOn y (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) h.cy.continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(h.2 t).deriv]
  linarith [hp t ht]

lemma PS.maxpt {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) :
    ∃ t0, x t0 = 0 ∧ (∀ t, y t ≤ y t0) ∧ F.eval 0 < y t0 ∧
      ∃ t1 > t0, (∀ t ∈ Ioo t0 t1, 0 < x t) ∧ x t1 = 0 := by
  obtain ⟨t0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.Tpos.le)
    (h.sol.cy.continuousOn (s := Icc 0 T))
  have hm : ∀ t, y t ≤ y t0 := by
    intro t
    obtain ⟨s, hs, hs'⟩ := h.py.exists_mem_Ico₀ h.Tpos t
    rw [hs']; exact hmax ⟨hs.1, hs.2.le⟩
  have hx0 : x t0 = 0 := by
    have : IsLocalMax y t0 := Eventually.of_forall hm
    have := this.hasDerivAt_eq_zero (h.sol.2 t0)
    linarith
  have hd := h.sol.1 t0
  rw [hx0] at hd
  have hF : F.eval 0 < y t0 := by
    rcases lt_trichotomy (F.eval 0) (y t0) with h1 | h1 | h1
    · exact h1
    · exact absurd h1.symm (h.noeq hx0)
    · exfalso
      obtain ⟨η, hη, h2⟩ := pos_right hd.neg (by simp [hx0]) (by linarith)
      have h3 : StrictMonoOn y (Icc t0 (t0 + η)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.sol.cy.continuousOn ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(h.sol.2 t).deriv]
        simpa using h2 t ht
      have := h3 (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
      linarith [hm (t0 + η)]
  refine ⟨t0, hx0, hm, hF, ?_⟩
  obtain ⟨η, hη, h2⟩ := pos_right hd hx0 (by linarith)
  have hxT : x (t0 + T) = 0 := by rw [h.px, hx0]
  have hηT : η ≤ T := by
    by_contra hcon
    have := h2 (t0 + T) ⟨by linarith [h.Tpos], by linarith⟩
    linarith
  have hZ : IsCompact (Icc (t0 + η/2) (t0 + T) ∩ x ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage h.sol.cx)
  obtain ⟨t1, ⟨ht1, hxt1⟩, hl⟩ := hZ.exists_isLeast ⟨t0 + T, ⟨by linarith, le_rfl⟩, hxT⟩
  refine ⟨t1, by linarith [ht1.1], fun t ht => ?_, hxt1⟩
  by_cases h5 : t < t0 + η
  · exact h2 t ⟨ht.1, h5⟩
  · push Not at h5
    by_contra h6
    push Not at h6
    have h7 := h2 (t0 + η/2) ⟨by linarith, by linarith⟩
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' (by linarith : t0 + η/2 ≤ t)
      h.sol.cx.continuousOn (show (0:ℝ) ∈ Icc (x t) (x (t0 + η/2)) from ⟨h6, h7.le⟩)
    have := hl ⟨⟨hs.1, by linarith [hs.2, ht.2, ht1.2]⟩, hs'⟩
    linarith [hs.2, ht.2]

/-- two arcs which are graphs over the y axis must cross -/
lemma cross {x y x' y' : ℝ → ℝ} (cx : Continuous x) (cy : Continuous y) (cx' : Continuous x')
    (cy' : Continuous y') {a b a' b' m M : ℝ} (hm : m ≤ M)
    (i : InjOn y (Icc a b)) (i' : InjOn y' (Icc a' b'))
    (s : Icc m M ⊆ y '' Icc a b) (s' : Icc m M ⊆ y' '' Icc a' b')
    (hl : ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', y t = m ∧ y' t' = m ∧ x t ≤ x' t')
    (hr : ∃ t ∈ Icc a b, ∃ t' ∈ Icc a' b', y t = M ∧ y' t' = M ∧ x' t' ≤ x t) :
    ∃ t t', y t = y' t' ∧ x t = x' t' := by
  set Q := Icc a b ×ˢ Icc a' b' with hQ
  have cQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have cf : Continuous fun p : ℝ × ℝ => y p.1 := cy.comp continuous_fst
  have cf' : Continuous fun p : ℝ × ℝ => y' p.2 := cy'.comp continuous_snd
  have cg : Continuous fun p : ℝ × ℝ => x p.1 := cx.comp continuous_fst
  have cg' : Continuous fun p : ℝ × ℝ => x' p.2 := cx'.comp continuous_snd
  set A := (fun p : ℝ × ℝ => y p.1) '' (Q ∩ ({p | y p.1 = y' p.2} ∩ {p | x p.1 ≤ x' p.2}))
  set B := (fun p : ℝ × ℝ => y p.1) '' (Q ∩ ({p | y p.1 = y' p.2} ∩ {p | x' p.2 ≤ x p.1}))
  have hA : IsClosed A := ((cQ.inter_right ((isClosed_eq cf cf').inter (isClosed_le cg cg'))).image cf).isClosed
  have hB : IsClosed B := ((cQ.inter_right ((isClosed_eq cf cf').inter (isClosed_le cg' cg))).image cf).isClosed
  have hAB : Icc m M ⊆ A ∪ B := by
    intro w hw
    obtain ⟨t, ht, e⟩ := s hw
    obtain ⟨t', ht', e'⟩ := s' hw
    rcases le_total (x t) (x' t') with h | h
    · exact Or.inl ⟨(t, t'), ⟨⟨ht, ht'⟩, by simp [e, e'], h⟩, e⟩
    · exact Or.inr ⟨(t, t'), ⟨⟨ht, ht'⟩, by simp [e, e'], h⟩, e⟩
  have := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := m) (b := M)) A B hA hB hAB ?_ ?_
  · obtain ⟨w, _, ⟨p, ⟨hp, hp1, hp2⟩, hp3⟩, ⟨q, ⟨hq, hq1, hq2⟩, hq3⟩⟩ := this
    have e1 : p.1 = q.1 := i hp.1 hq.1 (by simp at hp3 hq3; rw [hp3, hq3])
    have e2 : p.2 = q.2 := i' hp.2 hq.2 (by
      simp at hp3 hq3 hp1 hq1; rw [← hp1, ← hq1, hp3, hq3])
    refine ⟨p.1, p.2, hp1, le_antisymm hp2 ?_⟩
    simp only [mem_ofPred_eq] at hq2
    rwa [e1, e2]
  · obtain ⟨t, ht, t', ht', e1, e2, e3⟩ := hl
    exact ⟨m, left_mem_Icc.mpr hm, (t, t'), ⟨⟨ht, ht'⟩, by simp [e1, e2], e3⟩, e1⟩
  · obtain ⟨t, ht, t', ht', e1, e2, e3⟩ := hr
    exact ⟨M, right_mem_Icc.mpr hm, (t, t'), ⟨⟨ht, ht'⟩, by simp [e1, e2], e3⟩, e1⟩

/-- time reversal -/
lemma PS.rev {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) :
    PS (F.comp (-X)) (fun t => -x (-t)) (fun t => y (-t)) T where
  sol := by
    constructor
    · intro t
      have h1 := ((h.sol.1 (-t)).scomp t (hasDerivAt_neg t)).neg
      refine HasDerivAt.congr_deriv (f := fun t => -x (-t)) h1 ?_
      simp
    · intro t
      have h1 := (h.sol.2 (-t)).scomp t (hasDerivAt_neg t)
      refine HasDerivAt.congr_deriv (f := fun t => y (-t)) h1 ?_
      simp
  Tpos := h.Tpos
  px := fun t => by
    have := h.px (-(t + T))
    show -x (-(t + T)) = -x (-t)
    rw [← this]; congr 2; ring
  py := fun t => by
    have := h.py (-(t + T))
    show y (-(t + T)) = y (-t)
    rw [← this]; congr 1; ring
  nc := by obtain ⟨t, ht⟩ := h.nc; exact ⟨-t, by simpa using ht⟩

/-- point reflection -/
lemma PS.refl {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) (e : ℝ) :
    PS (C (2 * e) - F.comp (-X)) (fun t => -x t) (fun t => 2 * e - y t) T where
  sol := by
    constructor
    · intro t
      refine HasDerivAt.congr_deriv (f := fun t => -x t) (h.sol.1 t).neg ?_
      simp
    · intro t
      exact HasDerivAt.congr_deriv (f := fun t => 2 * e - y t) ((h.sol.2 t).const_sub (2 * e)) rfl
  Tpos := h.Tpos
  px := fun t => by simp [h.px t]
  py := fun t => by simp [h.py t]
  nc := by obtain ⟨t, ht⟩ := h.nc; exact ⟨t, by simpa using ht⟩

lemma endlev {G : ℝ[X]} {u v : ℝ → ℝ} (hs : LS G u v) {a b : ℝ} (hab : a < b)
    (hpos : ∀ t ∈ Ioo a b, 0 < u t) (hb : u b = 0) : v b ≤ G.eval 0 := by
  by_contra hcon
  push Not at hcon
  have hd := hs.1 b
  rw [hb] at hd
  have h1 : HasDerivAt (fun t => u (-t)) (-(v b - G.eval 0)) (-b) := by
    have : HasDerivAt u (v b - G.eval 0) (- -b) := by simpa using hd
    refine HasDerivAt.congr_deriv (f := fun t => u (-t)) (this.scomp (-b) (hasDerivAt_neg (-b))) ?_
    simp
  obtain ⟨η, hη, h2⟩ := pos_right h1.neg (by simp [hb]) (by linarith)
  set s := min (η/2) ((b - a)/2)
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ η/2 := min_le_left _ _
  have hs2 : s ≤ (b-a)/2 := min_le_right _ _
  have h3 := h2 (-b + s) ⟨by linarith, by linarith⟩
  have h4 := hpos (b - s) ⟨by linarith, by linarith⟩
  simp only [Pi.neg_apply] at h3
  rw [show -(-b + s) = b - s by ring] at h3
  linarith

lemma refl_core {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) {t0 : ℝ}
    (hm : ∀ t, y t ≤ y t0) (hlow : ∀ t, 2 * F.eval 0 - y t0 ≤ y t) :
    ∃ t t', x t = - x t' ∧ y t = 2 * F.eval 0 - y t' := by
  obtain ⟨a, ax, am, aF, b, hab, apos, bx⟩ := h.maxpt
  obtain ⟨a', ax', am', aF', b', hab', apos', bx'⟩ := h.rev.maxpt
  have ea : y a = y t0 := le_antisymm (hm a) (am t0)
  have ea' : y (-a') = y t0 := le_antisymm (hm _) (by have := am' (-t0); simpa using this)
  simp only [eval_comp, eval_neg, eval_X, neg_zero] at aF'
  have lb := endlev h.sol hab apos bx
  have lb' := endlev h.rev.sol hab' apos' bx'
  simp only [eval_comp, eval_neg, eval_X, neg_zero] at lb'
  have an := y_anti h.sol apos
  have an' := y_anti h.rev.sol apos'
  have cy2 : Continuous fun t => 2 * F.eval 0 - y (-t) := continuous_const.sub h.rev.sol.cy
  have key := cross (x := x) (y := y) (x' := fun t => - x (-t)) (y' := fun t => 2 * F.eval 0 - y (-t))
    (a := a) (b := b) (a' := a') (b' := b') (m := y b) (M := 2 * F.eval 0 - y (-b'))
    h.sol.cx h.sol.cy h.rev.sol.cx cy2 (by linarith)
    an.injOn (fun s hs t ht hst => an'.injOn hs ht (by linarith)) ?_ ?_ ?_ ?_
  · obtain ⟨t, t', e1, e2⟩ := key
    exact ⟨t, -t', e2, e1⟩
  · intro w hw
    refine intermediate_value_Icc' hab.le h.sol.cy.continuousOn ⟨hw.1, ?_⟩
    have := hlow (-b')
    rw [ea]; linarith [hw.2]
  · intro w hw
    refine intermediate_value_Icc hab'.le cy2.continuousOn ⟨?_, hw.2⟩
    have := hlow b
    rw [ea']; linarith [hw.1]
  · obtain ⟨t', ht', e⟩ := intermediate_value_Icc hab'.le
      cy2.continuousOn
      (show y b ∈ Icc _ _ from ⟨by have := hlow b; rw [ea']; linarith, by linarith⟩)
    refine ⟨b, right_mem_Icc.mpr hab.le, t', ht', rfl, e, ?_⟩
    rw [bx]
    rcases eq_or_lt_of_le ht'.1 with h1 | h1
    · rw [← h1, ax']
    · rcases eq_or_lt_of_le ht'.2 with h2 | h2
      · rw [h2, bx']
      · exact (apos' t' ⟨h1, h2⟩).le
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab.le h.sol.cy.continuousOn
      (show 2 * F.eval 0 - y (-b') ∈ Icc _ _ from
        ⟨by linarith, by have := hlow (-b'); rw [ea]; linarith⟩)
    refine ⟨t, ht, b', right_mem_Icc.mpr hab'.le, e, rfl, ?_⟩
    rw [bx']
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · rw [← h1, ax]
    · rcases eq_or_lt_of_le ht.2 with h2 | h2
      · rw [h2, bx]
      · exact (apos t ⟨h1, h2⟩).le

/-- a periodic orbit meets its point reflection -/
theorem refl_meet {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) :
    ∃ t t', x t = - x t' ∧ y t = 2 * F.eval 0 - y t' := by
  obtain ⟨t0, _, hm, _⟩ := h.maxpt
  by_cases hlow : ∀ t, 2 * F.eval 0 - y t0 ≤ y t
  · exact refl_core h hm hlow
  · push Not at hlow
    obtain ⟨s, hs⟩ := hlow
    have h' := h.refl (F.eval 0)
    obtain ⟨t1, _, hm', _⟩ := h'.maxpt
    have e0 : (C (2 * F.eval 0) - F.comp (-X)).eval 0 = F.eval 0 := by simp; ring
    obtain ⟨t, t', e1, e2⟩ := refl_core h' hm' (by
      intro t
      have h1 := hm' s
      have h2 := hm t
      simp only [e0] at *
      linarith)
    rw [e0] at e2
    exact ⟨t, t', by linarith, by linarith⟩

end OMA.P_mo_307496
end

section
open Polynomial Set Filter Topology
namespace OMA.P_mo_307496

/-- global existence for a bounded Lipschitz field -/
lemma glob {W : ℝ × ℝ → ℝ × ℝ} {K : NNReal} (hK : LipschitzWith K W) {B : NNReal}
    (hB : ∀ z, ‖W z‖ ≤ B) (z0 : ℝ × ℝ) :
    ∃ v : ℝ → ℝ × ℝ, v 0 = z0 ∧ ∀ t, HasDerivAt v (W (v t)) t := by
  have hex : ∀ N : ℕ, ∃ α : ℝ → ℝ × ℝ, α 0 = z0 ∧
      ∀ t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1), HasDerivAt α (W (α t)) t := by
    intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have hp : IsPicardLindelof (fun _ : ℝ => W) (tmin := -((N : ℝ) + 1)) (tmax := (N : ℝ) + 1)
        ⟨0, by constructor <;> linarith⟩ z0 (B * ((N : NNReal) + 1)) 0 B K := by
      apply IsPicardLindelof.of_time_independent
      · intro z _; exact hB z
      · exact hK.lipschitzOnWith
      · simp
    obtain ⟨α, h1, h2⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, h1, fun t ht => (h2 t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α h0 hα using hex
  have agree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Ioo (-((N : ℝ) + 1)) ((N : ℝ) + 1), α N t = α M t := by
    intro N M hNM t ht
    have hN : (0 : ℝ) ≤ N := by positivity
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => W) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun s hs => ⟨hα N s hs, trivial⟩)
      (fun s hs => ⟨hα M s ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩)
      (by rw [h0, h0]) ht
  refine ⟨fun t => α ⌈|t|⌉₊ t, by simp [h0], fun t => ?_⟩
  set N := ⌈|t|⌉₊ + 1 with hN
  have hle : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
  have hlt : |t| < N := by rw [hN]; push_cast; linarith
  have hloc : ∀ s : ℝ, |s| < (N : ℝ) → α ⌈|s|⌉₊ s = α N s := by
    intro s hs
    have h1 : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil _
    refine agree _ _ (Nat.ceil_le.mpr hs.le) s ?_
    exact abs_lt.mp (by linarith)
  have hd := hα N t (abs_lt.mp (by linarith))
  have hev : (fun s => α ⌈|s|⌉₊ s) =ᶠ[𝓝 t] α N := by
    have : ∀ᶠ s in 𝓝 t, |s| < (N : ℝ) := (continuous_abs.tendsto t).eventually (gt_mem_nhds hlt)
    exact this.mono hloc
  have h3 := hd.congr_of_eventuallyEq hev
  rw [← hloc t hlt] at h3
  exact h3

noncomputable def cl (R a : ℝ) : ℝ := max (-R) (min R a)

lemma cl_id {R a : ℝ} (h : |a| ≤ R) : cl R a = a := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [cl, min_eq_right h2, max_eq_right h1]
lemma cl_mem {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : cl R a ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma cl_neg {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : cl R (-a) = - cl R a := by
  unfold cl
  rcases le_total R a with h | h <;> rcases le_total (-R) a with h' | h' <;>
  · simp only [max_def, min_def]; split_ifs <;> linarith
lemma cl_lip (R a b : ℝ) : |cl R a - cl R b| ≤ |a - b| := by
  unfold cl
  have h1 := abs_max_sub_max_le_max (-R) (min R a) (-R) (min R b)
  have h2 := abs_min_sub_min_le_max R a R b
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg _)] at h2
  rw [max_eq_right (abs_nonneg (min R a - min R b))] at h1
  exact h1.trans h2

def rho (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)

lemma hd_fst {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).1) f'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h
lemma hd_snd {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun t => (f t).2) f'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := f t)).comp_hasDerivAt t h

lemma dist_rho (a b : ℝ × ℝ) : dist (rho a) (rho b) = dist a b := by
  simp [rho, Prod.dist_eq]

theorem even_not_isolated {F : ℝ[X]} (hev : ∀ s, F.eval (-s) = F.eval s) {x y : ℝ → ℝ} {T : ℝ}
    (h : PS F x y T) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hUm : ∀ t, (x t, y t) ∈ U) :
    ∃ x' y' T', PS F x' y' T' ∧ (∀ t, (x' t, y' t) ∈ U) ∧ ∃ t, ∀ s, y s ≠ y' t := by
  obtain ⟨t0, x0, hm, hF0, t1', ht1', hpos', hx1'⟩ := h.maxpt
  -- shift time
  set X := fun t => x (t + t0) with hX
  set Yy := fun t => y (t + t0) with hYy
  have hs : LS F X Yy := h.sol.shift t0
  set t1 := t1' - t0 with ht1
  have ht1p : 0 < t1 := by linarith
  have hX0 : X 0 = 0 := by simp [hX, x0]
  have hX1 : X t1 = 0 := by simp [hX, ht1, hx1']
  have hposX : ∀ t ∈ Ioo 0 t1, 0 < X t := fun t ht => hpos' _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hY1 : Yy t1 < F.eval 0 := by
    refine lt_of_le_of_ne (endlev hs ht1p hposX hX1) ?_
    have := h.noeq hx1'
    simpa [hYy, ht1] using this
  have hd1 := hs.1 t1
  rw [hX1] at hd1
  obtain ⟨η, hη, hneg⟩ := pos_right hd1.neg (by simp [hX1]) (by linarith)
  set L := t1 + η/2 with hL
  have hXL : X L < 0 := by
    have := hneg L ⟨by linarith, by linarith⟩
    simpa using this
  have hLp : 0 < L := by linarith
  obtain ⟨R0, hR0⟩ := h.bdd
  have hR00 : 0 ≤ R0 := (abs_nonneg _).trans (hR0 0).1
  set R := R0 + 1 with hR
  have hRp : 0 ≤ R := by linarith
  obtain ⟨K, hK⟩ := VF_lip F R
  set c : ℝ × ℝ → ℝ × ℝ := fun z => (cl R z.1, cl R z.2) with hc
  have hcm : ∀ z, c z ∈ box R := fun z => ⟨cl_mem hRp _, cl_mem hRp _⟩
  have hcl : LipschitzWith 1 c := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hc]
    exact max_le_max (cl_lip _ _ _) (cl_lip _ _ _)
  set W := fun z => VF F (c z) with hW
  have hWK : LipschitzWith K W := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    refine (hK.dist_le_mul _ (hcm a) _ (hcm b)).trans ?_
    have := hcl.dist_le_mul a b
    simp only [NNReal.coe_one, one_mul] at this
    exact mul_le_mul_of_nonneg_left this K.2
  obtain ⟨B, hB⟩ : ∃ B : NNReal, ∀ z, ‖W z‖ ≤ B := by
    have hcomp : IsCompact (box R) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (VF_contDiff F).continuous.continuousOn
    exact ⟨B.toNNReal, fun z => (hB _ (hcm z)).trans (Real.le_coe_toNNReal B)⟩
  have hWrho : ∀ z, W (rho z) = - rho (W z) := by
    intro z
    simp only [hW, hc, rho, VF, cl_neg hRp, hev]
    simp
  -- uniqueness
  have huniq : ∀ {f g : ℝ → ℝ × ℝ}, (∀ t, HasDerivAt f (W (f t)) t) →
      (∀ t, HasDerivAt g (W (g t)) t) → ∀ s, f s = g s → f = g := by
    intro f g hf hg s hs
    exact ODE_solution_unique_univ (v := fun _ => W) (s := fun _ => univ) (K := K) (t₀ := s)
      (fun _ => hWK.lipschitzOnWith) (fun t => ⟨hf t, trivial⟩) (fun t => ⟨hg t, trivial⟩) hs
  have hsym : ∀ {f : ℝ → ℝ × ℝ}, (∀ t, HasDerivAt f (W (f t)) t) → ∀ a, (f a).1 = 0 →
      ∀ t, f t = rho (f (2 * a - t)) := by
    intro f hf a ha
    have h1 : ∀ t, HasDerivAt (fun t => rho (f (2 * a - t))) (W (rho (f (2 * a - t)))) t := by
      intro t
      have h2 := (hf (2 * a - t)).scomp t ((hasDerivAt_id t).const_sub (2 * a))
      have h3 : HasDerivAt (fun t => f (2 * a - t)) (-(W (f (2 * a - t)))) t :=
        HasDerivAt.congr_deriv (f := fun t => f (2 * a - t)) h2 (by simp)
      have h4 : HasDerivAt (fun t => rho (f (2 * a - t))) (rho (-(W (f (2 * a - t))))) t :=
        (hd_fst h3).neg.prodMk (hd_snd h3)
      rw [hWrho]
      convert h4 using 1
      simp [rho]
    have h5 := huniq hf h1 a (by
      rw [show 2 * a - a = a by ring]
      ext <;> simp [rho, ha])
    intro t; exact congrFun h5 t
  -- the original solution
  set u := fun t => (X t, Yy t) with hu
  have hub : ∀ t, |X t| ≤ R0 ∧ |Yy t| ≤ R0 := fun t => hR0 _
  have hu' : ∀ t, HasDerivAt u (W (u t)) t := by
    intro t
    have := hs.pair t
    convert this using 1
    simp only [hW, hc, hu]
    rw [cl_id ((hub t).1.trans (by linarith)), cl_id ((hub t).2.trans (by linarith))]
  have husym := hsym hu' 0 hX0
  -- tube
  have hcomp : IsCompact (range fun t => (x t, y t)) := by
    have hper : Function.Periodic (fun t => (x t, y t)) T := fun t => by simp [h.px t, h.py t]
    exact hper.compact_of_continuous h.Tpos.ne' (h.sol.cx.prodMk h.sol.cy)
  obtain ⟨δ, hδ, hδU⟩ := hcomp.exists_thickening_subset_open hU (by rintro _ ⟨t, rfl⟩; exact hUm t)
  set d := min δ (min 1 (-X L)) with hd
  have hdp : 0 < d := lt_min hδ (lt_min one_pos (by linarith))
  have hdδ : d ≤ δ := min_le_left _ _
  have hd1' : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdX : d ≤ -X L := (min_le_right _ _).trans (min_le_right _ _)
  set ε := d / 2 * Real.exp (-(K * L)) with hε
  have hεp : 0 < ε := by positivity
  have hε1 : ε ≤ d / 2 := by
    have : Real.exp (-(K * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0:ℝ) ≤ K * L := by positivity
      linarith)
    nlinarith
  set p := Yy 0 with hp
  have hpm : ∀ t, y t ≤ p := by intro t; simpa [hp, hYy] using hm t
  have hpF : F.eval 0 < p := by simpa [hp, hYy] using hF0
  obtain ⟨v, hv0, hv⟩ := glob hWK hB (0, p + ε)
  have hclose : ∀ t ∈ Icc 0 L, dist (u t) (v t) < d := by
    intro t ht
    have h1 := dist_le_of_trajectories_ODE (v := fun _ => W) (K := K) (f := u) (g := v) (a := 0)
      (b := L) (δ := ε) (fun _ => hWK)
      (continuous_iff_continuousAt.mpr fun t => (hu' t).continuousAt).continuousOn
      (fun t _ => (hu' t).hasDerivWithinAt)
      (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt).continuousOn
      (fun t _ => (hv t).hasDerivWithinAt)
      (by rw [hv0]; simp only [hu, hX0, Prod.dist_eq, Real.dist_eq]
          rw [← hp]; simp [abs_of_pos hεp, hεp.le]) t ht
    refine h1.trans_lt ?_
    have h2 : Real.exp (K * (t - 0)) ≤ Real.exp (K * L) := by
      apply Real.exp_le_exp.mpr
      rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht.2 K.2
    calc ε * Real.exp (K * (t - 0)) ≤ ε * Real.exp (K * L) := mul_le_mul_of_nonneg_left h2 hεp.le
      _ = d / 2 := by rw [hε, mul_assoc, ← Real.exp_add]; simp
      _ < d := by linarith
  have hv1c : Continuous fun t => (v t).1 :=
    continuous_fst.comp (continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt)
  have hvL : (v L).1 < 0 := by
    have h1 := hclose L ⟨hLp.le, le_rfl⟩
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_left _ _).trans_lt h1
    rw [Real.dist_eq] at h2
    have := (abs_lt.mp h2).1
    simp only [hu] at this
    linarith
  have hpR : |p| ≤ R0 := (hub 0).2
  have hv'0 : HasDerivAt (fun t => (v t).1) (p + ε - F.eval 0) 0 := by
    have h1 := hd_fst (hv 0)
    refine h1.congr_deriv ?_
    rw [hv0]
    simp only [hW, hc, VF]
    rw [cl_id (a := 0) (by simpa using hRp), cl_id (a := p + ε)]
    rw [abs_le] at hpR ⊢
    constructor <;> linarith [hpR.1, hpR.2]
  obtain ⟨η', hη', hvpos⟩ := pos_right hv'0 (by simp [hv0]) (by linarith)
  set s0 := min (η'/2) (L/2) with hs0
  have hs0p : 0 < s0 := lt_min (by linarith) (by linarith)
  have hs0a : s0 ≤ η'/2 := min_le_left _ _
  have hs0b : s0 ≤ L/2 := min_le_right _ _
  have hvs0 := hvpos s0 ⟨hs0p, by linarith⟩
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' (by linarith : s0 ≤ L) hv1c.continuousOn
    (show (0:ℝ) ∈ Icc (v L).1 (v s0).1 from ⟨hvL.le, hvs0.le⟩)
  have hτp : 0 < τ := by linarith [hτ.1]
  have hvs1 := hsym hv 0 (by simp [hv0])
  have hvs2 := hsym hv τ hτ0
  have hper : Function.Periodic v (2 * τ) := by
    intro t
    rw [hvs2 (t + 2 * τ), hvs1 t]; congr 2; ring
  have hnear : ∀ t, ∃ s, dist (x s, y s) (v t) < d := by
    have h1 : ∀ s ∈ Icc 0 τ, ∃ s', dist (x s', y s') (v s) < d :=
      fun s hs => ⟨s + t0, hclose s ⟨hs.1, hs.2.trans hτ.2⟩⟩
    intro t
    obtain ⟨t', ht', e⟩ := hper.exists_mem_Ico₀ (by linarith) t
    rw [e]
    rcases le_total t' τ with h2 | h2
    · exact h1 t' ⟨ht'.1, h2⟩
    · have h3 : 2 * τ - t' ∈ Icc 0 L := ⟨by linarith [ht'.2], by linarith [hτ.2]⟩
      refine ⟨-(2 * τ - t') + t0, ?_⟩
      have h4 := hclose _ h3
      have h5 := husym (-(2 * τ - t'))
      rw [show 2 * 0 - -(2 * τ - t') = 2 * τ - t' by ring] at h5
      change dist (u (-(2 * τ - t'))) (v t') < d
      rw [h5, hvs2 t', dist_rho]
      exact h4
  have hvb : ∀ t, |(v t).1| ≤ R ∧ |(v t).2| ≤ R := by
    intro t
    obtain ⟨s, hs'⟩ := hnear t
    rw [Prod.dist_eq] at hs'
    have a1 := (le_max_left _ _).trans_lt hs'
    have a2 := (le_max_right _ _).trans_lt hs'
    rw [Real.dist_eq, abs_lt] at a1 a2
    obtain ⟨b1, b2⟩ := hR0 s
    rw [abs_le] at b1 b2
    simp only at a1 a2
    constructor <;> rw [abs_le] <;> constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]
  have hvF : ∀ t, HasDerivAt v (VF F (v t)) t := by
    intro t
    have h1 := hv t
    have h2 : c (v t) = v t := by
      simp only [hc]; rw [cl_id (hvb t).1, cl_id (hvb t).2]
    simp only [hW, h2] at h1
    exact h1
  refine ⟨fun t => (v t).1, fun t => (v t).2, 2 * τ, ⟨⟨fun t => hd_fst (hvF t), fun t => hd_snd (hvF t)⟩,
    by linarith, fun t => by simp [hper t], fun t => by simp [hper t], ⟨s0, hvs0.ne'⟩⟩, ?_, ?_⟩
  · intro t
    obtain ⟨s, hs'⟩ := hnear t
    apply hδU
    rw [Metric.mem_thickening_iff]
    exact ⟨_, mem_range_self s, by rw [dist_comm]; exact hs'.trans_le hdδ⟩
  · refine ⟨0, fun s => ?_⟩
    simp only [hv0]
    have h9 : y s < p + ε := by linarith [hpm s]
    exact h9.ne

lemma per_mono {V w : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hV : ∀ t, HasDerivAt V (w t) t)
    (hw : ∀ t, 0 ≤ w t) (hp : Function.Periodic V T) : ∀ t, w t = 0 := by
  have hm : Monotone V := monotone_of_deriv_nonneg (fun t => (hV t).differentiableAt)
    (fun t => by rw [(hV t).deriv]; exact hw t)
  have hc : ∀ s t, s ≤ t → V t = V s := by
    intro s t hst
    refine le_antisymm ?_ (hm hst)
    obtain ⟨n, hn⟩ := exists_nat_ge ((t - s) / T)
    rw [div_le_iff₀ hT] at hn
    have h1 : V (s + n * T) = V s := by simpa using hp.nat_mul n s
    rw [← h1]; exact hm (by linarith)
  have hc' : V = fun _ => V 0 := by
    funext t
    rcases le_total t 0 with h | h
    · exact (hc _ _ h).symm
    · exact hc _ _ h
  intro t
  have h1 := hV t
  rw [hc'] at h1
  exact h1.unique (hasDerivAt_const t _)

theorem quad_no_per {F : ℝ[X]} {a b c : ℝ} (hF : ∀ s, F.eval s = a * s ^ 2 + b * s + c)
    (hb : b ≠ 0) {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) : False := by
  obtain ⟨t, ht⟩ := h.nc
  by_cases ha : a = 0
  · have h1 : ∀ t, HasDerivAt (fun t => (x t ^ 2 + (y t - c) ^ 2) / 2 * (-1 / b)) (x t ^ 2) t := by
      intro t
      have := (((h.sol.1 t).pow 2).add (((h.sol.2 t).sub_const c).pow 2)).div_const 2 |>.mul_const (-1 / b)
      refine HasDerivAt.congr_deriv (f := fun t => (x t ^ 2 + (y t - c) ^ 2) / 2 * (-1 / b)) this ?_
      rw [hF, ha]; field_simp; ring
    have := per_mono h.Tpos h1 (fun t => sq_nonneg _) (fun t => by simp [h.px t, h.py t]) t
    exact ht (by simpa using this)
  · have h1 : ∀ t, HasDerivAt (fun t => Real.exp (-2 * a * y t) * (y t - a * x t ^ 2 - c + 1 / (2 * a)) *
        (1 / (2 * a * b))) (Real.exp (-2 * a * y t) * x t ^ 2) t := by
      intro t
      have := (((h.sol.2 t).const_mul (-2 * a)).exp.mul
        ((((h.sol.2 t).sub (((h.sol.1 t).pow 2).const_mul a)).sub_const c).add_const (1 / (2 * a)))).mul_const
        (1 / (2 * a * b))
      refine HasDerivAt.congr_deriv (f := fun t => Real.exp (-2 * a * y t) *
        (y t - a * x t ^ 2 - c + 1 / (2 * a)) * (1 / (2 * a * b))) this ?_
      rw [hF]; simp only [Pi.sub_apply, Pi.pow_apply]; field_simp; ring
    have := per_mono h.Tpos h1 (fun t => by positivity) (fun t => by simp [h.px t, h.py t]) t
    have h2 := (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
    exact ht (by simpa using h2)

/-- a differentiable curve inside a periodic orbit is tangent to the field -/
theorem tangent {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) {g0 g1 : ℝ → ℝ} {d0 d1 t0 : ℝ}
    (h0 : HasDerivAt g0 d0 t0) (h1 : HasDerivAt g1 d1 t0)
    (hr : ∀ t, ∃ s, g0 t = x s ∧ g1 t = y s) :
    d1 * (g1 t0 - F.eval (g0 t0)) + g0 t0 * d0 = 0 := by
  set z : ℝ × ℝ := (g0 t0, g1 t0) with hz
  set l : ℝ × ℝ → ℝ := fun p => (p.1 - z.1) * (-z.1) - (p.2 - z.2) * (z.2 - F.eval z.1) with hl
  set v : ℝ → ℝ × ℝ := fun s => (x s, y s) with hv
  have hvc : Continuous v := h.sol.cx.prodMk h.sol.cy
  have key : ∀ ε > 0, ∃ δ > 0, ∀ s, dist (v s) z < δ → |l (v s)| ≤ ε * ‖v s - z‖ := by
    intro ε hε
    have hK : ∃ δ > 0, ∀ s ∈ Icc 0 T, dist (v s) z < δ → |l (v s)| ≤ ε * ‖v s - z‖ := by
      refine isCompact_Icc.induction_on (p := fun S => ∃ δ > 0, ∀ s ∈ S, dist (v s) z < δ →
        |l (v s)| ≤ ε * ‖v s - z‖) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
      · rintro S S' hS ⟨δ, hδ, h⟩
        exact ⟨δ, hδ, fun s hs => h s (hS hs)⟩
      · rintro S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
        refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
        rintro s (hs | hs) hd
        · exact h s hs (hd.trans_le (min_le_left _ _))
        · exact h' s hs (hd.trans_le (min_le_right _ _))
      · intro s _
        by_cases hs : v s = z
        · have hd := h.sol.pair s
          change HasDerivAt v (VF F (v s)) s at hd
          have hne : VF F (v s) ≠ 0 := by
            intro h0
            simp only [VF, Prod.mk_eq_zero, neg_eq_zero, hv] at h0
            apply h.noeq h0.2
            rw [h0.2] at h0; linarith [h0.1]
          have hd' : HasDerivAt (fun s => l (v s)) 0 s := by
            have h1 := hd_fst hd
            have h2 := hd_snd hd
            have h3 := ((h1.sub_const z.1).mul_const (-z.1)).sub
              ((h2.sub_const z.2).mul_const (z.2 - F.eval z.1))
            refine HasDerivAt.congr_deriv (f := fun s => l (v s)) h3 ?_
            rw [hs]; simp only [VF]; ring
          have h1 := hd'.isLittleO
          have h2 : (fun s' => s' - s) =O[𝓝 s] fun s' => v s' - v s :=
            (HasDerivAtFilter.isTheta_sub hd hne).isBigO_symm.comp_tendsto
              (tendsto_id.prodMk tendsto_const_pure)
          have h3 : (fun s' => l (v s')) =o[𝓝 s] fun s' => v s' - z := by
            have h4 : (fun s' => l (v s')) =o[𝓝 s] fun s' => s' - s := by
              have e : l (v s) = 0 := by rw [hs]; simp [hl]
              simpa [e] using h1
            rw [hs] at h2
            exact h4.trans_isBigO h2
          have h5 := h3.def hε
          refine ⟨_, mem_nhdsWithin_of_mem_nhds h5, 1, one_pos, fun s' hs' _ => ?_⟩
          simpa using hs'
        · have hd : 0 < dist (v s) z := dist_pos.mpr hs
          have h1 : ∀ᶠ s' in 𝓝 s, dist (v s) z / 2 < dist (v s') z :=
            ((hvc.dist continuous_const).tendsto s).eventually (lt_mem_nhds (by linarith))
          refine ⟨_, mem_nhdsWithin_of_mem_nhds h1, dist (v s) z / 2, by linarith, fun s' hs' hd' => ?_⟩
          have : dist (v s) z / 2 < dist (v s') z := hs'
          linarith
    obtain ⟨δ, hδ, h2⟩ := hK
    refine ⟨δ, hδ, fun s => ?_⟩
    have hper : Function.Periodic v T := fun t => by simp [hv, h.px t, h.py t]
    obtain ⟨s', hs', e⟩ := hper.exists_mem_Ico₀ h.Tpos s
    rw [e]; exact h2 s' ⟨hs'.1, hs'.2.le⟩
  set g : ℝ → ℝ × ℝ := fun t => (g0 t, g1 t) with hg
  have hgd : HasDerivAt g (d0, d1) t0 := h0.prodMk h1
  have o1 : (fun t => l (g t)) =o[𝓝 t0] fun t => g t - z := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, h2⟩ := key ε hε
    have : ∀ᶠ t in 𝓝 t0, dist (g t) z < δ := hgd.continuousAt.eventually (Metric.ball_mem_nhds _ hδ)
    filter_upwards [this] with t ht
    obtain ⟨s, e1, e2⟩ := hr t
    have e : g t = v s := by simp [hg, hv, e1, e2]
    rw [e] at ht ⊢
    exact h2 s ht
  have o2 : (fun t => l (g t)) =o[𝓝 t0] fun t => t - t0 := o1.trans_isBigO hgd.isBigO_sub
  have d1' : HasDerivAt (fun t => l (g t)) 0 t0 := by
    rw [hasDerivAt_iff_isLittleO]
    have e : l (g t0) = 0 := by simp [hl, hg, hz]
    simpa [e] using o2
  have d2' : HasDerivAt (fun t => l (g t)) (d0 * (-z.1) - d1 * (z.2 - F.eval z.1)) t0 :=
    ((h0.sub_const z.1).mul_const (-z.1)).sub ((h1.sub_const z.2).mul_const (z.2 - F.eval z.1))
  have := d1'.unique d2'
  simp only [hz] at this
  linarith

end OMA.P_mo_307496
end

section
open Polynomial Polynomial.Bivariate
namespace OMA.P_mo_307496

abbrev AA := ℝ[X][Y]
abbrev KK := FractionRing ℝ[X][Y]

noncomputable abbrev ι : AA → KK := algebraMap AA KK

lemma ι_inj : Function.Injective ι := IsFractionRing.injective AA KK
lemma ι_ne {a : AA} (h : a ≠ 0) : ι a ≠ 0 := by
  intro h0; exact h (ι_inj (by rw [h0]; exact (map_zero (algebraMap AA KK)).symm))
lemma ι_C (r : ℝ) : algebraMap ℝ KK r = ι (C (C r)) := by
  rw [IsScalarTower.algebraMap_apply ℝ AA KK]; rfl

/-- extension of a derivation to the fraction field -/
lemma exists_ext (d : Derivation ℝ AA AA) :
    ∃ D : Derivation ℝ KK KK, ∀ a : AA, D (ι a) = ι (d a) := by
  let S := nonZeroDivisors AA
  let m : Ω[AA⁄ℝ] →ₗ[AA] Ω[KK⁄ℝ] := KaehlerDifferential.map ℝ ℝ AA KK
  have : IsLocalizedModule S m := KaehlerDifferential.isLocalizedModule_map ℝ AA KK S
  let g : Ω[AA⁄ℝ] →ₗ[AA] KK := (Algebra.linearMap AA KK) ∘ₗ d.liftKaehlerDifferential
  have hu : ∀ x : S, IsUnit ((algebraMap AA (Module.End AA KK)) x) := by
    intro x
    exact IsLocalizedModule.map_units (Algebra.linearMap AA KK) x
  let L : Ω[KK⁄ℝ] →ₗ[AA] KK := IsLocalizedModule.lift S m g hu
  have hL : ∀ w, L (m w) = g w := fun w => IsLocalizedModule.lift_apply S m g hu w
  let L' : Ω[KK⁄ℝ] →ₗ[KK] KK := L.extendScalarsOfIsLocalization S KK
  refine ⟨L'.compDer (KaehlerDifferential.D ℝ KK), fun a => ?_⟩
  change L (KaehlerDifferential.D ℝ KK (algebraMap AA KK a)) = _
  have : KaehlerDifferential.D ℝ KK (algebraMap AA KK a) = m (KaehlerDifferential.D ℝ AA a) := by
    simp [m]
  rw [this, hL]
  simp [g]

noncomputable def Kx : Derivation ℝ KK KK := (exists_ext dx).choose
lemma Kx_ι (a : AA) : Kx (ι a) = ι (dx a) := (exists_ext dx).choose_spec a
noncomputable def Ky : Derivation ℝ KK KK := (exists_ext dy).choose
lemma Ky_ι (a : AA) : Ky (ι a) = ι (dy a) := (exists_ext dy).choose_spec a

lemma exists_frac (f : KK) : ∃ a b : AA, b ≠ 0 ∧ f = ι a / ι b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := AA) f
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

lemma der_zero {D : Derivation ℝ KK KK} (h : ∀ a : AA, D (ι a) = 0) (f : KK) : D f = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_frac f
  rw [Derivation.leibniz_div, h, h]; simp

lemma dcomm (a : AA) : dx (dy a) = dy (dx a) := by
  ext1 i
  rw [dx_coeff, dy_apply, dy_apply, coeff_derivative, coeff_derivative, dx_coeff, derivative_mul]
  simp

lemma Kcomm (f : KK) : Kx (Ky f) = Ky (Kx f) := by
  have := der_zero (D := ⁅Kx, Ky⁆) (fun a => by
    rw [Derivation.commutator_apply, Ky_ι, Kx_ι, Kx_ι, Ky_ι, dcomm, sub_self]) f
  rw [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

noncomputable abbrev xK : KK := ι (C X)
noncomputable abbrev yK : KK := ι Y
noncomputable abbrev FK (F : ℝ[X]) : KK := ι (C F)

noncomputable def DK (F : ℝ[X]) : Derivation ℝ KK KK := (yK - FK F) • Kx - xK • Ky

lemma DK_apply (F : ℝ[X]) (f : KK) : DK F f = (yK - FK F) * Kx f - xK * Ky f := by
  simp only [DK, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]

lemma DK_ι (F : ℝ[X]) (a : AA) : DK F (ι a) = ι (DD F a) := by
  rw [DK_apply, DD_apply, Kx_ι, Ky_ι]
  simp only [map_sub, map_mul, dy_apply, ι]

lemma aeval_C (P : ℝ[X]) : FK P = aeval xK P := by
  have h1 : aeval (C X : AA) P = C P := by
    have : aeval (C X : AA) P = (algebraMap ℝ[X] AA) (aeval X P) := by
      rw [← aeval_algebraMap_apply]; rfl
    rw [this, aeval_X_left_apply]; rfl
  change algebraMap AA KK (C P) = _
  rw [← h1, ← aeval_algebraMap_apply]

/-! ### prime valuations -/

def Oq (q : AA) (hq : Prime q) : Subalgebra ℝ KK where
  carrier := {f | ∃ a b : AA, ¬ q ∣ b ∧ f = ι a / ι b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', fun h => (hq.dvd_or_dvd h).elim hb hb', ?_⟩
    simp only [ι, map_mul]; rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', fun h => (hq.dvd_or_dvd h).elim hb hb', ?_⟩
    have h1 : ι b ≠ 0 := ι_ne (by rintro rfl; exact hb (dvd_zero _))
    have h2 : ι b' ≠ 0 := ι_ne (by rintro rfl; exact hb' (dvd_zero _))
    rw [div_add_div _ _ h1 h2]; simp only [ι, map_mul, map_add]
  algebraMap_mem' := by
    intro r
    refine ⟨C (C r), 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), ?_⟩
    rw [ι_C]; simp [ι]

lemma mem_Oq {q : AA} {hq : Prime q} (a : AA) : ι a ∈ Oq q hq :=
  ⟨a, 1, fun h => hq.not_isUnit (isUnit_of_dvd_one h), by simp [ι]⟩

lemma inv_mem_Oq {q : AA} {hq : Prime q} {a : AA} (h : ¬ q ∣ a) : (ι a)⁻¹ ∈ Oq q hq :=
  ⟨1, a, h, by simp [ι]⟩

lemma ho_unit {q : AA} {hq : Prime q} {a : AA} (h : ¬ q ∣ a) : Ho (Oq q hq) (ι q) (ι a) 0 :=
  ⟨ι a, mem_Oq a, inv_mem_Oq h, ι_ne (by rintro rfl; exact h (dvd_zero _)), by simp⟩

lemma ho_poly {q : AA} (hq : Prime q) {a : AA} (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ b, ¬ q ∣ b ∧ a = q ^ n * b ∧ Ho (Oq q hq) (ι q) (ι a) n := by
  obtain ⟨n, b, hb, e⟩ := WfDvdMonoid.max_power_factor ha hq.irreducible
  refine ⟨n, b, hb, e, ι b, mem_Oq b, inv_mem_Oq hb, ι_ne (by rintro rfl; exact hb (dvd_zero _)), ?_⟩
  rw [e]; simp [ι]

theorem VD_prime (F : ℝ[X]) (hF : 3 ≤ F.natDegree) {q : AA} (hq : Prime q) :
    VD (Oq q hq) (ι q) (DK F) where
  t0 := ι_ne hq.ne_zero
  tm := mem_Oq q
  ti := by
    rintro ⟨a, b, hb, h⟩
    have hb0 : ι b ≠ 0 := ι_ne (by rintro rfl; exact hb (dvd_zero _))
    have hq0 := ι_ne hq.ne_zero
    apply hb
    refine ⟨a, ι_inj ?_⟩
    simp only [ι, map_mul] at *
    field_simp at h
    linear_combination h
  fac := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := exists_frac f
    have ha : a ≠ 0 := by rintro rfl; simp [ι] at hf
    obtain ⟨n, a', ha', e, _⟩ := ho_poly hq ha
    obtain ⟨m, b', hb', e', _⟩ := ho_poly hq hb
    have hq0 := ι_ne hq.ne_zero
    refine ⟨(n : ℤ) - m, ι a' / ι b', ⟨a', b', hb', rfl⟩, ⟨b', a', ha', by rw [inv_div]⟩, ?_, ?_⟩
    · exact div_ne_zero (ι_ne (by rintro rfl; exact ha' (dvd_zero _)))
        (ι_ne (by rintro rfl; exact hb' (dvd_zero _)))
    · rw [e, e', zpow_sub₀ hq0]
      simp only [ι, map_mul, map_pow, zpow_natCast]
      rw [mul_div_mul_comm]
  dO := by
    rintro _ ⟨a, b, hb, rfl⟩
    refine ⟨b * DD F a - a * DD F b, b ^ 2, fun h => hb (hq.dvd_of_dvd_pow h), ?_⟩
    rw [Derivation.leibniz_div, DK_ι, DK_ι]
    simp only [ι, map_mul, map_sub, map_pow, smul_eq_mul]
    rw [inv_pow, div_eq_inv_mul]
  dt := by
    rw [DK_ι]
    exact inv_mem_Oq fun h => hq.not_isUnit (odani F hF q hq.ne_zero h)
  dt0 := by
    rw [DK_ι]
    exact ι_ne (by intro h; exact hq.not_isUnit (odani F hF q hq.ne_zero (h ▸ dvd_zero _)))

/-- an element regular at every prime is a polynomial -/
lemma regular_poly {f : KK} (h : ∀ (q : AA) (hq : Prime q), f ∈ Oq q hq) : ∃ a : AA, f = ι a := by
  obtain ⟨a, b, hab, e⟩ := IsFractionRing.exists_reduced_fraction AA f
  have hb0 : (b : AA) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  rw [IsFractionRing.mk'_eq_div] at e
  by_cases hu : IsUnit (b : AA)
  · obtain ⟨c, hc⟩ := hu.exists_right_inv
    refine ⟨a * c, ?_⟩
    have h1 : ι (b : AA) * ι c = 1 := by
      simp only [ι]; rw [← map_mul, hc, map_one]
    have h2 : ι (b : AA) ≠ 0 := ι_ne hb0
    rw [← e]
    simp only [ι, map_mul] at *
    rw [div_eq_iff h2]
    linear_combination -(algebraMap AA KK a) * h1
  · exfalso
    obtain ⟨q, hqi, hqb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0
    have hq := hqi.prime
    obtain ⟨a', b', hb', e'⟩ := h q hq
    have h1 : ι (b : AA) ≠ 0 := ι_ne hb0
    have h2 : ι b' ≠ 0 := ι_ne (by rintro rfl; exact hb' (dvd_zero _))
    rw [← e] at e'
    change ι a / ι (b : AA) = _ at e'
    rw [div_eq_div_iff h1 h2] at e'
    have h3 : a * b' = a' * b := ι_inj (by simpa only [ι, map_mul] using e')
    have h4 : q ∣ a * b' := h3 ▸ hqb.mul_left a'
    exact hq.not_isUnit (hab ((hq.dvd_or_dvd h4).resolve_right hb') hqb)

/-! ### valuation at x = infinity -/

noncomputable def ddx (a : AA) : ℕ := (swap (R := ℝ) a).natDegree

lemma sw_ne {a : AA} (h : a ≠ 0) : swap (R := ℝ) a ≠ 0 := by
  simpa using h
lemma ddx_mul {a b : AA} (ha : a ≠ 0) (hb : b ≠ 0) : ddx (a * b) = ddx a + ddx b := by
  unfold ddx; rw [map_mul, natDegree_mul (sw_ne ha) (sw_ne hb)]
lemma ddx_pow (a : AA) (n : ℕ) : ddx (a ^ n) = n * ddx a := by
  unfold ddx; rw [map_pow, natDegree_pow]
lemma ddx_add (a b : AA) : ddx (a + b) ≤ max (ddx a) (ddx b) := by
  unfold ddx; rw [map_add]; exact natDegree_add_le _ _
lemma ddx_sub (a b : AA) : ddx (a - b) ≤ max (ddx a) (ddx b) := by
  unfold ddx; rw [map_sub]; exact natDegree_sub_le _ _
lemma ddx_mul_le (a b : AA) : ddx (a * b) ≤ ddx a + ddx b := by
  unfold ddx; rw [map_mul]; exact natDegree_mul_le
lemma ddx_zero : ddx 0 = 0 := by simp [ddx]
lemma ddx_X : ddx (C X) = 1 := by unfold ddx; rw [swap_X]; exact natDegree_X
lemma ddx_Y : ddx Y = 0 := by unfold ddx; rw [swap_Y]; exact natDegree_C _
lemma ddx_CC (r : ℝ) : ddx (C (C r)) = 0 := by unfold ddx; rw [swap_C_C]; exact natDegree_C _
lemma ddx_one : ddx 1 = 0 := by unfold ddx; rw [map_one]; exact natDegree_one
lemma ddx_C (F : ℝ[X]) : ddx (C F) = F.natDegree := by
  unfold ddx; rw [swap_C]; exact natDegree_map_eq_of_injective C_injective F
lemma sw_dx (a : AA) : swap (R := ℝ) (dx a) = derivative (swap (R := ℝ) a) := by
  rw [dx_apply, swap_swap_apply]
lemma sw_dy (a : AA) : swap (R := ℝ) (dy a) = dx (swap (R := ℝ) a) := by
  rw [dx_apply, swap_swap_apply]; rfl
lemma ddx_dy (a : AA) : ddx (dy a) ≤ ddx a := by
  unfold ddx; rw [sw_dy, natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [dx_coeff, coeff_eq_zero_of_natDegree_lt hN]; simp

lemma ddx_W (a b : AA) (hab : ddx a ≤ ddx b) :
    ddx (b * dx a - a * dx b) ≤ 2 * ddx b - 1 - 1 + (if ddx a = ddx b then 0 else 0) ∨
      (ddx a < ddx b ∧ ddx (b * dx a - a * dx b) ≤ ddx a + ddx b - 1) := by
  unfold ddx at *
  rw [map_sub, map_mul, map_mul, sw_dx, sw_dx]
  set p := swap (R := ℝ) a
  set q := swap (R := ℝ) b
  have hp := natDegree_derivative_le p
  have hq := natDegree_derivative_le q
  have h1 : (q * derivative p - p * derivative q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
    by_cases hp0 : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hp0]
      simp only [derivative_C, mul_zero, zero_sub, natDegree_neg, natDegree_C, zero_add]
      exact (natDegree_C_mul_le _ _).trans hq
    by_cases hq0 : q.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hq0]
      simp only [derivative_C, mul_zero, sub_zero, natDegree_C, add_zero]
      exact (natDegree_C_mul_le _ _).trans hp
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;> refine natDegree_mul_le.trans ?_ <;> omega
  rcases hab.lt_or_eq with h | h
  · right; exact ⟨h, h1⟩
  · left
    simp only [h, ite_self, add_zero]
    rw [h] at h1
    by_cases hq0 : q.natDegree = 0
    · rw [hq0] at h1 ⊢; simpa using h1
    have h2 : (q * derivative p - p * derivative q).coeff (q.natDegree + (q.natDegree - 1)) = 0 := by
      rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le le_rfl (by omega),
        coeff_mul_add_eq_of_natDegree_le (by omega) hq, coeff_derivative, coeff_derivative,
        show q.natDegree - 1 + 1 = q.natDegree by omega]
      ring
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases h3 : N = q.natDegree + (q.natDegree - 1)
    · rw [h3]; exact h2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

def Oinf : Subalgebra ℝ KK where
  carrier := {f | ∃ a b : AA, b ≠ 0 ∧ ddx a ≤ ddx b ∧ f = ι a / ι b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, h, rfl⟩ ⟨a', b', hb', h', rfl⟩
    refine ⟨a * a', b * b', mul_ne_zero hb hb', ?_, ?_⟩
    · rw [ddx_mul hb hb']; exact (ddx_mul_le _ _).trans (by omega)
    · simp only [ι, map_mul]; rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, h, rfl⟩ ⟨a', b', hb', h', rfl⟩
    refine ⟨a * b' + b * a', b * b', mul_ne_zero hb hb', ?_, ?_⟩
    · rw [ddx_mul hb hb']
      refine (ddx_add _ _).trans (max_le ?_ ?_) <;> refine (ddx_mul_le _ _).trans ?_ <;> omega
    · rw [div_add_div _ _ (ι_ne hb) (ι_ne hb')]; simp only [ι, map_mul, map_add]
  algebraMap_mem' := by
    intro r
    refine ⟨C (C r), 1, one_ne_zero, by rw [ddx_CC]; exact Nat.zero_le _, ?_⟩
    rw [ι_C]; simp [ι]

lemma mem_Oinf {a b : AA} (hb : b ≠ 0) (h : ddx a ≤ ddx b) : ι a / ι b ∈ Oinf := ⟨a, b, hb, h, rfl⟩

lemma X_ne : (C X : AA) ≠ 0 := C_ne_zero.mpr X_ne_zero

lemma ho_inf {a b : AA} (ha : a ≠ 0) (hb : b ≠ 0) :
    Ho Oinf xK⁻¹ (ι a / ι b) ((ddx b : ℤ) - ddx a) := by
  have hx : xK ≠ 0 := ι_ne X_ne
  have ha' := ι_ne ha
  have hb' := ι_ne hb
  have hd : ddx (a * C X ^ ddx b) = ddx (b * C X ^ ddx a) := by
    rw [ddx_mul ha (pow_ne_zero _ X_ne), ddx_mul hb (pow_ne_zero _ X_ne), ddx_pow, ddx_pow, ddx_X]; ring
  have h1 : a * C X ^ ddx b ≠ 0 := mul_ne_zero ha (pow_ne_zero _ X_ne)
  have h2 : b * C X ^ ddx a ≠ 0 := mul_ne_zero hb (pow_ne_zero _ X_ne)
  refine ⟨ι (a * C X ^ ddx b) / ι (b * C X ^ ddx a), mem_Oinf h2 hd.le, ?_, ?_, ?_⟩
  · rw [inv_div]; exact mem_Oinf h1 hd.ge
  · exact div_ne_zero (ι_ne h1) (ι_ne h2)
  · rw [zpow_sub₀ (inv_ne_zero hx)]
    simp only [ι, map_mul, map_pow, zpow_natCast, inv_pow] at *
    field_simp

lemma DD_ne {F : ℝ[X]} : (Y - C F : AA) ≠ 0 := X_sub_C_ne_zero F
lemma ddx_YF {F : ℝ[X]} (hF : 3 ≤ F.natDegree) : ddx (Y - C F) = F.natDegree := by
  unfold ddx
  rw [map_sub, swap_Y, swap_C]
  have h : (F.map (C : ℝ →+* ℝ[X])).natDegree = F.natDegree := natDegree_map_eq_of_injective C_injective F
  rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [h, natDegree_C]; omega), h]

noncomputable def Dinf (F : ℝ[X]) : Derivation ℝ KK KK := (xK⁻¹ ^ (F.natDegree - 2)) • DK F
lemma Dinf_apply (F : ℝ[X]) (f : KK) : Dinf F f = xK⁻¹ ^ (F.natDegree - 2) * DK F f := by simp [Dinf]

lemma Dinf_x (F : ℝ[X]) (hF : 3 ≤ F.natDegree) :
    Dinf F xK⁻¹ = -(ι (Y - C F) / ι (C X ^ F.natDegree)) := by
  have hx : xK ≠ 0 := ι_ne X_ne
  have h1 : DK F xK = ι (Y - C F) := by
    rw [DK_ι, DD_apply, dx_C]; simp
  rw [Dinf_apply, Derivation.leibniz_inv, h1]
  obtain ⟨n, hn⟩ : ∃ n, F.natDegree = n + 2 := ⟨F.natDegree - 2, by omega⟩
  rw [hn]
  simp only [xK, ι, map_pow, Nat.add_sub_cancel, smul_eq_mul, inv_pow] at *
  field_simp
  ring

theorem VD_inf (F : ℝ[X]) (hF : 3 ≤ F.natDegree) : VD Oinf xK⁻¹ (Dinf F) where
  t0 := inv_ne_zero (ι_ne X_ne)
  tm := ⟨1, C X, X_ne, by rw [ddx_one]; exact Nat.zero_le _, by simp [ι]⟩
  ti := by
    rw [inv_inv]
    rintro ⟨a, b, hb, h, e⟩
    have e1 : C X * b = a := by
      apply ι_inj
      have := ι_ne hb
      rw [eq_div_iff this] at e
      simpa only [ι, map_mul] using e
    rw [← e1, ddx_mul X_ne hb, ddx_X] at h
    omega
  fac := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := exists_frac f
    have ha : a ≠ 0 := by rintro rfl; simp [ι] at hf
    exact ⟨_, ho_inf ha hb⟩
  dO := by
    rintro _ ⟨a, b, hb, h, rfl⟩
    have hx : xK ≠ 0 := ι_ne X_ne
    have hb' := ι_ne hb
    refine ⟨b * DD F a - a * DD F b, C X ^ (F.natDegree - 2) * b ^ 2,
      mul_ne_zero (pow_ne_zero _ X_ne) (pow_ne_zero _ hb), ?_, ?_⟩
    · rw [ddx_mul (pow_ne_zero _ X_ne) (pow_ne_zero _ hb), ddx_pow, ddx_pow, ddx_X, mul_one]
      have e : b * DD F a - a * DD F b = (Y - C F) * (b * dx a - a * dx b) -
          C X * (b * dy a - a * dy b) := by
        rw [DD_apply, DD_apply, dy_apply, dy_apply]; ring
      rw [e]
      refine (ddx_sub _ _).trans (max_le ?_ ?_)
      · by_cases hz : b * dx a - a * dx b = 0
        · rw [hz, mul_zero, ddx_zero]; exact Nat.zero_le _
        by_cases hb0 : ddx b = 0
        · exfalso; apply hz
          have ha0 : ddx a = 0 := by omega
          have h1 : dx a = 0 := by
            apply (swap (R := ℝ)).injective
            rw [sw_dx, map_zero]; exact derivative_of_natDegree_zero ha0
          have h2 : dx b = 0 := by
            apply (swap (R := ℝ)).injective
            rw [sw_dx, map_zero]; exact derivative_of_natDegree_zero hb0
          rw [h1, h2]; simp
        rw [ddx_mul DD_ne hz, ddx_YF hF]
        rcases ddx_W a b h with h1 | ⟨h1, h2⟩
        · simp only [ite_self, add_zero] at h1; omega
        · omega
      · refine (ddx_mul_le _ _).trans ?_
        rw [ddx_X]
        have : ddx (b * dy a - a * dy b) ≤ 2 * ddx b := by
          have h1 := ddx_dy a
          have h2 := ddx_dy b
          refine (ddx_sub _ _).trans (max_le ?_ ?_) <;> refine (ddx_mul_le _ _).trans ?_ <;> omega
        omega
    · rw [Dinf_apply, Derivation.leibniz_div, DK_ι, DK_ι]
      simp only [xK, ι, map_mul, map_sub, map_pow, smul_eq_mul, inv_pow] at *
      field_simp
  dt := by
    rw [Dinf_x F hF, inv_neg, inv_div]
    refine neg_mem (mem_Oinf DD_ne ?_)
    rw [ddx_YF hF, ddx_pow, ddx_X, mul_one]
  dt0 := by
    rw [Dinf_x F hF]
    exact neg_ne_zero.mpr (div_ne_zero (ι_ne DD_ne) (ι_ne (pow_ne_zero _ X_ne)))

end OMA.P_mo_307496
end

section
open Polynomial Polynomial.Bivariate
namespace OMA.P_mo_307496

noncomputable abbrev ev (x y : ℝ) : AA →+* ℝ := evalEvalRingHom x y

/-- f is represented by a fraction with no real pole, with value φ -/
def Rep (f : KK) (φ : ℝ → ℝ → ℝ) : Prop :=
  ∃ a b : AA, (∀ x y, ev x y b ≠ 0) ∧ f = ι a / ι b ∧ ∀ x y, φ x y = ev x y a / ev x y b

lemma ev_ne {b : AA} (h : ∀ x y, ev x y b ≠ 0) : b ≠ 0 := by
  rintro rfl; exact h 0 0 (map_zero _)

namespace Rep
lemma poly (a : AA) : Rep (ι a) (fun x y => ev x y a) :=
  ⟨a, 1, by simp, by simp [ι], by simp⟩
lemma add {f g : KK} {φ γ : ℝ → ℝ → ℝ} (hf : Rep f φ) (hg : Rep g γ) :
    Rep (f + g) (fun x y => φ x y + γ x y) := by
  obtain ⟨a, b, hb, rfl, h⟩ := hf
  obtain ⟨a', b', hb', rfl, h'⟩ := hg
  refine ⟨a * b' + b * a', b * b', fun x y => by rw [map_mul]; exact mul_ne_zero (hb x y) (hb' x y), ?_, ?_⟩
  · rw [div_add_div _ _ (ι_ne (ev_ne hb)) (ι_ne (ev_ne hb'))]; simp only [ι, map_mul, map_add]
  · intro x y; show φ x y + γ x y = _; rw [h, h', div_add_div _ _ (hb x y) (hb' x y)]; simp only [map_mul, map_add]
lemma mul {f g : KK} {φ γ : ℝ → ℝ → ℝ} (hf : Rep f φ) (hg : Rep g γ) :
    Rep (f * g) (fun x y => φ x y * γ x y) := by
  obtain ⟨a, b, hb, rfl, h⟩ := hf
  obtain ⟨a', b', hb', rfl, h'⟩ := hg
  refine ⟨a * a', b * b', fun x y => by rw [map_mul]; exact mul_ne_zero (hb x y) (hb' x y), ?_, ?_⟩
  · rw [div_mul_div_comm]; simp only [ι, map_mul]
  · intro x y; show φ x y * γ x y = _; rw [h, h', div_mul_div_comm]; simp only [map_mul]
lemma const (r : ℝ) : Rep (algebraMap ℝ KK r) (fun _ _ => r) := by
  have := poly (C (C r))
  rw [← ι_C] at this
  simpa using this
lemma neg {f : KK} {φ : ℝ → ℝ → ℝ} (hf : Rep f φ) : Rep (-f) (fun x y => -φ x y) := by
  have := (const (-1)).mul hf
  simpa using this
lemma sub {f g : KK} {φ γ : ℝ → ℝ → ℝ} (hf : Rep f φ) (hg : Rep g γ) :
    Rep (f - g) (fun x y => φ x y - γ x y) := by
  have := hf.add hg.neg
  simpa only [← sub_eq_add_neg] using this
lemma pow {f : KK} {φ : ℝ → ℝ → ℝ} (hf : Rep f φ) (n : ℕ) : Rep (f ^ n) (fun x y => φ x y ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf
lemma aeval {f : KK} {φ : ℝ → ℝ → ℝ} (hf : Rep f φ) (P : ℝ[X]) :
    Rep (Polynomial.aeval f P) (fun x y => P.eval (φ x y)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, eval_add] using hp.add hq
  | monomial n a =>
    have := (const a).mul (hf.pow n)
    simpa only [aeval_monomial, eval_monomial] using this
lemma zero_val {φ : ℝ → ℝ → ℝ} (h : Rep 0 φ) (x y : ℝ) : φ x y = 0 := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  have h3 : ι a = 0 := by
    have := ι_ne (ev_ne hb)
    rcases div_eq_zero_iff.mp h1.symm with h | h
    · exact h
    · exact absurd h this
  have : a = 0 := by
    by_contra h4; exact ι_ne h4 h3
  rw [h2, this]; simp
end Rep

/-! ### Jacobian -/

lemma alg_kill {S : Subalgebra ℝ KK} (hS : Algebra.IsAlgebraic S KK) (D : Derivation ℝ KK KK)
    (h : ∀ s ∈ S, D s = 0) (f : KK) : D f = 0 := by
  let D' : Derivation S KK KK := Derivation.mk'
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro s a
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, h _ s.2]
        simp [Subalgebra.smul_def] }
    (fun a b => D.leibniz a b)
  have key : ∀ n : ℕ, ∀ p : S[X], p ≠ 0 → p.natDegree = n → aeval f p = 0 → D f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hn h0
      by_cases hd : derivative p = 0
      · exfalso
        have h1 : p.natDegree = 0 := derivative_eq_zero.mp hd
        rw [eq_C_of_natDegree_eq_zero h1, Polynomial.aeval_C] at h0
        apply hp
        rw [eq_C_of_natDegree_eq_zero h1]
        have : p.coeff 0 = 0 := by
          apply Subtype.ext
          simpa using h0
        rw [this, C_0]
      · have h1 := D'.map_aeval p f
        rw [h0, map_zero] at h1
        rcases smul_eq_zero.mp h1.symm with h2 | h2
        · refine ih _ ?_ _ hd rfl h2
          rw [← hn]
          refine natDegree_derivative_lt fun h3 => hd ?_
          rw [eq_C_of_natDegree_eq_zero h3, derivative_C]
        · exact h2
  obtain ⟨p, hp, h0⟩ := hS.isAlgebraic f
  exact key _ p hp rfl h0

lemma trdeg_KK : Algebra.trdeg ℝ KK = 2 := by
  have h1 : Algebra.trdeg ℝ AA = 2 := by
    rw [← trdeg_add_eq ℝ ℝ[X] (A := AA), Polynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg AA KK = 0 := by
    have : Algebra.IsAlgebraic AA KK := IsLocalization.isAlgebraic KK (nonZeroDivisors AA)
    exact trdeg_eq_zero
  rw [← trdeg_add_eq ℝ AA (A := KK), h1, h2, add_zero]

lemma Kx_x : Kx xK = 1 := by rw [Kx_ι, dx_C]; simp [ι]
lemma Kx_y : Kx yK = 0 := by rw [Kx_ι, dx_Y]; simp [ι]
lemma Ky_x : Ky xK = 0 := by rw [Ky_ι, dy_apply]; simp [ι]
lemma Ky_y : Ky yK = 1 := by rw [Ky_ι, dy_apply]; simp [ι]

theorem J_ne {G H : KK} (ai : AlgebraicIndependent ℝ ![G, H]) :
    Kx G * Ky H - Ky G * Kx H ≠ 0 := by
  intro hJ
  have hb := ai.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [trdeg_KK]; simp)
  have halg := hb.isAlgebraic
  have kill : ∀ D : Derivation ℝ KK KK, D G = 0 → D H = 0 → ∀ f, D f = 0 := by
    intro D h1 h2
    refine alg_kill halg D fun s hs => ?_
    have := Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (s := Set.range ![G, H]) (by
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · simpa using h1
      · simpa using h2) hs
    simpa using this
  have k1 := kill (Ky G • Kx - Kx G • Ky) (by simp; ring) (by simp; linear_combination -hJ)
  have k2 := kill (Ky H • Kx - Kx H • Ky) (by simp; linear_combination hJ) (by simp; ring)
  have a1 := k1 xK
  have a2 := k1 yK
  have a3 := k2 xK
  have a4 := k2 yK
  simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, Kx_x, Kx_y, Ky_x, Ky_y,
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at a1 a2 a3 a4
  have := kill Kx a2 a4 xK
  rw [Kx_x] at this
  exact one_ne_zero this

/-! ### the shape of H -/

structure Dat (F : ℝ[X]) (G H L μ : KK) : Prop where
  J : Kx G * Ky H - Ky G * Kx H ≠ 0
  E : DK F H * (H - aeval G F) = -(G * DK F G)
  G0 : G ≠ 0
  W0 : H - aeval G F ≠ 0
  m0 : μ ≠ 0
  hL : L * (H - aeval G F) = DK F G
  hm : DK F μ = μ * (FK (derivative F) - aeval G (derivative F) * L)

lemma mkDat {F : ℝ[X]} {G H : KK} (J : Kx G * Ky H - Ky G * Kx H ≠ 0)
    (E : DK F H * (H - aeval G F) = -(G * DK F G)) : ∃ L μ, Dat F G H L μ := by
  have hx : xK ≠ 0 := ι_ne X_ne
  have G0 : G ≠ 0 := by rintro rfl; simp at J
  have hdx : Kx (aeval G F) = aeval G (derivative F) * Kx G := by simp
  have hdy : Ky (aeval G F) = aeval G (derivative F) * Ky G := by simp
  have W0 : H - aeval G F ≠ 0 := by
    intro h
    have : H = aeval G F := sub_eq_zero.mp h
    rw [this, hdx, hdy] at J
    exact J (by ring)
  set P := aeval G (derivative F) with hP
  set W := H - aeval G F with hW
  have hWx : Kx W = Kx H - P * Kx G := by rw [hW, map_sub, hdx]
  have hWy : Ky W = Ky H - P * Ky G := by rw [hW, map_sub, hdy]
  set L := DK F G / W with hLd
  have hL : L * W = DK F G := by rw [hLd]; field_simp
  have hL' : DK F H = - (L * G) := by
    apply mul_right_cancel₀ W0
    rw [E]; linear_combination G * hL
  set μ := (Kx H * W + G * Kx G) / xK with hμ
  have e1 : Kx H * W + G * Kx G = μ * xK := by rw [hμ]; field_simp
  have e2 : Ky H * W + G * Ky G = μ * (yK - FK F) := by
    apply mul_left_cancel₀ hx
    rw [DK_apply, DK_apply] at E
    linear_combination -E + (yK - FK F) * e1
  have hJ : Kx G * Ky H - Ky G * Kx H = L * μ := by
    apply mul_left_cancel₀ hx
    rw [DK_apply] at hL hL'
    linear_combination L * e1 - Kx G * hL' - Kx H * hL
  have m0 : μ ≠ 0 := by
    intro h; rw [h, mul_zero] at hJ; exact J hJ
  refine ⟨L, μ, J, E, G0, W0, m0, hL, ?_⟩
  have f1 := congrArg Ky e1
  have f2 := congrArg Kx e2
  have hFx : Kx (FK F) = FK (derivative F) := by rw [Kx_ι, dx_C]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hWx, hWy, Kx_x, Kx_y, Ky_x, Ky_y, hFx,
    Kcomm] at f1 f2
  rw [DK_apply]
  linear_combination f1 - f2 - P * hJ

theorem H_poly {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {G H L μ : KK} (h : Dat F G H L μ) :
    ∃ p : ℝ[X], H = ι (p.map C) := by
  have h1 : ∃ a : AA, H = ι a := by
    apply regular_poly
    intro q hq
    exact (VD_prime F hF hq).pole F hF h.E h.G0 h.W0 h.m0
      (mul_mem (mem_Oq q) (mem_Oq _)) h.hL h.hm
  have h2 : H ∈ Oinf := by
    have hx : xK ≠ 0 := ι_ne X_ne
    refine (VD_inf F hF).pole F hF (φ := xK⁻¹ ^ (F.natDegree - 2) * FK (derivative F))
      (L := xK⁻¹ ^ (F.natDegree - 2) * L) ?_ h.G0 h.W0 h.m0 ?_ ?_ ?_
    · rw [Dinf_apply, Dinf_apply]; linear_combination xK⁻¹ ^ (F.natDegree - 2) * h.E
    · refine ⟨C (derivative F), C X ^ (F.natDegree - 1), pow_ne_zero _ X_ne, ?_, ?_⟩
      · rw [ddx_C, ddx_pow, ddx_X, mul_one]; exact natDegree_derivative_le F
      · rw [show F.natDegree - 1 = (F.natDegree - 2) + 1 by omega]
        simp only [FK, xK, ι, map_pow, inv_pow] at *
        field_simp
        ring
    · rw [Dinf_apply]; linear_combination xK⁻¹ ^ (F.natDegree - 2) * h.hL
    · rw [Dinf_apply]; linear_combination xK⁻¹ ^ (F.natDegree - 2) * h.hm
  obtain ⟨a, rfl⟩ := h1
  have h3 : ddx a = 0 := by
    by_cases ha : a = 0
    · rw [ha]; exact ddx_zero
    obtain ⟨c, b, hb, hd, e⟩ := h2
    have e1 : a * b = c := by
      apply ι_inj
      rw [eq_div_iff (ι_ne hb)] at e
      simpa only [ι, map_mul] using e
    rw [← e1, ddx_mul ha hb] at hd
    omega
  refine ⟨(swap (R := ℝ) a).coeff 0, ?_⟩
  congr 1
  have h4 := eq_C_of_natDegree_eq_zero h3
  apply (swap (R := ℝ)).injective
  rw [swap_map_C]; exact h4

/-! ### the shape of G -/

lemma ddx_dvd {q c : AA} (h : q ∣ c) (hc : c ≠ 0) : ddx q ≤ ddx c := by
  obtain ⟨r, rfl⟩ := h
  rw [ddx_mul (left_ne_zero_of_mul hc) (right_ne_zero_of_mul hc)]; omega

lemma prim0 (b : AA) : b ≠ 0 → (∀ q, Prime q → q ∣ b → ddx q = 0) → ddx b = 0 := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ _
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have h1 := ddx_mul (left_ne_zero_of_mul (hy ▸ one_ne_zero)) (right_ne_zero_of_mul (hy ▸ one_ne_zero))
    rw [hy, ddx_one] at h1; omega
  | h₃ a p ha hp ih =>
    intro h1 h2
    rw [ddx_mul hp.ne_zero ha, h2 p hp (dvd_mul_right _ _),
      ih ha (fun q hq hqa => h2 q hq (hqa.mul_left _))]

lemma X_prime : Prime (C X : AA) := prime_C_iff.mpr prime_X

lemma ddx0_map {a : AA} (h : ddx a = 0) : ∃ p : ℝ[X], a = p.map C := by
  refine ⟨(swap (R := ℝ) a).coeff 0, ?_⟩
  have h4 := eq_C_of_natDegree_eq_zero h
  apply (swap (R := ℝ)).injective
  rw [swap_map_C]; exact h4

lemma ddx_map (p : ℝ[X]) : ddx (p.map C) = 0 := by
  unfold ddx; rw [swap_map_C]; exact natDegree_C _

lemma ev_swap (x y : ℝ) (a : AA) : ev x y a = ev y x (swap (R := ℝ) a) := by
  have := aevalAeval_swap (R := ℝ) (A := ℝ) y x a
  simp only [coe_aevalAeval_eq_evalEval] at this
  exact this.symm

lemma ev_map (x y : ℝ) (p : ℝ[X]) : ev x y (p.map C) = p.eval y := evalEval_map_C x y p

theorem G_shape {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {G : KK} {h : ℝ[X]} (hh : derivative h ≠ 0)
    (E : G * DK F G = (xK * ι ((derivative h).map C)) * (ι (h.map C) - aeval G F))
    (hG0 : G ≠ 0) (hGx : Kx G ≠ 0) {P0 Q0 : AA} (hQ0 : ∀ x y, ev x y Q0 ≠ 0) (hG : G = ι P0 / ι Q0) :
    ∃ p q : ℝ[X], p ≠ 0 ∧ (∀ y, q.eval y ≠ 0) ∧ G = ι (C X * p.map C) / ι (q.map C) := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  obtain ⟨P, Q', hrel, e⟩ := IsFractionRing.exists_reduced_fraction AA G
  have hQn : (Q' : AA) ≠ 0 := nonZeroDivisors.coe_ne_zero Q'
  rw [IsFractionRing.mk'_eq_div] at e
  set Q : AA := (Q' : AA) with hQdef
  have e : G = ι P / ι Q := e.symm
  have hPn : P ≠ 0 := by rintro rfl; apply hG0; rw [e]; simp [ι]
  have hQd : Q ∣ Q0 := by
    have h1 := e.symm.trans hG
    rw [div_eq_div_iff (ι_ne hQn) (ι_ne (ev_ne hQ0))] at h1
    have h2 : P * Q0 = P0 * Q := ι_inj (by simpa only [ι, map_mul] using h1)
    exact hrel.symm.dvd_of_dvd_mul_left (h2 ▸ dvd_mul_left _ _)
  have hQ : ∀ x y, ev x y Q ≠ 0 := by
    intro x y h1
    obtain ⟨r, hr⟩ := hQd
    apply hQ0 x y; rw [hr, map_mul, h1, zero_mul]
  -- auxiliary elements in y only
  have hh1 : (derivative h).map (C : ℝ →+* ℝ[X]) ≠ 0 := (Polynomial.map_ne_zero_iff C_injective).mpr hh
  set c0 : AA := (h - C (F.eval 0)).map C with hc0
  have hc0n : c0 ≠ 0 := by
    refine (Polynomial.map_ne_zero_iff C_injective).mpr fun h1 => hh ?_
    rw [sub_eq_zero.mp h1, derivative_C]
  have hc0e : ι (h.map C) - algebraMap ℝ KK (F.eval 0) = ι c0 := by
    rw [ι_C, hc0]; simp only [ι, Polynomial.map_sub, map_sub, Polynomial.map_C]
  have nd : ∀ {q c : AA}, 0 < ddx q → c ≠ 0 → ddx c = 0 → ¬ q ∣ c := by
    intro q c h1 h2 h3 h4
    have := ddx_dvd h4 h2; omega
  have hψ0 : ∀ q (hq : Prime q), 0 < ddx q → ¬ q ∣ C X →
      Ho (Oq q hq) (ι q) (xK * ι ((derivative h).map C)) 0 := by
    intro q hq h1 h2
    have := ho_unit (hq := hq) (a := C X * (derivative h).map C)
      (fun h3 => (hq.dvd_or_dvd h3).elim h2 (nd h1 hh1 (ddx_map _)))
    simpa only [ι, map_mul] using this
  -- primes of P
  have hPpr : ∀ q (hq : Prime q), 0 < ddx q → q ∣ P → q ∣ C X ∧ ∀ n b, ¬ q ∣ b → P = q ^ n * b → n = 1 := by
    intro q hq h1 h2
    have hqQ : ¬ q ∣ Q := fun h3 => hq.not_isUnit (hrel h2 h3)
    have V := VD_prime F hF hq
    have hGo : ∀ (n : ℕ) (b : AA), ¬ q ∣ b → P = q ^ n * b → 1 ≤ n ∧ Ho (Oq q hq) (ι q) G n := by
      intro n b hb hn
      refine ⟨?_, ?_⟩
      · by_contra h3
        have : n = 0 := by omega
        rw [this, pow_zero, one_mul] at hn
        exact hb (hn ▸ h2)
      · have h4 : Ho (Oq q hq) (ι q) (ι P) n := by
          refine ⟨ι b, mem_Oq b, inv_mem_Oq hb, ι_ne (by rintro rfl; exact hb (dvd_zero _)), ?_⟩
          rw [hn]; simp [ι]
        have := V.hmul h4 (V.hinv (ho_unit (hq := hq) hqQ))
        rw [e, div_eq_mul_inv]; simpa using this
    have hcu : Ho (Oq q hq) (ι q) (ι (h.map C) - algebraMap ℝ KK (F.eval 0)) 0 := by
      rw [hc0e]; exact ho_unit (nd h1 hc0n (ddx_map _))
    obtain ⟨n, b, hb, hn, _⟩ := ho_poly hq hPn
    have hqX : q ∣ C X := by
      by_contra h3
      obtain ⟨h4, h5⟩ := hGo n b hb hn
      have := V.Gzero F E h5 (by omega) (hψ0 q hq h1 h3) hcu
      omega
    refine ⟨hqX, fun n b hb hn => ?_⟩
    obtain ⟨h4, h5⟩ := hGo n b hb hn
    obtain ⟨k, b', hb', hk, hk'⟩ := ho_poly hq X_ne
    have hb'n : b' ≠ 0 := by rintro rfl; exact hb' (dvd_zero _)
    have hk1 : k = 1 := by
      have h6 : k ≠ 0 := by
        rintro rfl; rw [pow_zero, one_mul] at hk; exact hb' (hk ▸ hqX)
      have h7 := ddx_X
      rw [hk, ddx_mul (pow_ne_zero _ hq.ne_zero) hb'n, ddx_pow] at h7
      have : k * 1 ≤ k * ddx q := Nat.mul_le_mul_left _ h1
      omega
    have hψ1 := V.hmul hk' (ho_unit (hq := hq) (nd h1 hh1 (ddx_map _)))
    have := V.Gzero F E h5 (by omega) hψ1 hcu
    omega
  -- P = X^e * b
  obtain ⟨m, b, hb, hm, _⟩ := ho_poly X_prime hPn
  have hbn : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hb0 : ddx b = 0 := by
    refine prim0 b hbn fun q hq hqb => ?_
    by_contra h1
    obtain ⟨h2, _⟩ := hPpr q hq (by omega) (hm ▸ hqb.mul_left _)
    exact hb ((hq.associated_of_dvd X_prime h2).symm.dvd.trans hqb)
  have hm1 : m ≤ 1 := by
    by_contra h1
    have := (hPpr (C X) X_prime (by rw [ddx_X]; exact one_pos)
      (hm ▸ (dvd_pow_self _ (by omega)).mul_right _)).2 m b hb hm
    omega
  have hPd : ddx P = m := by
    rw [hm, ddx_mul (pow_ne_zero _ X_ne) hbn, ddx_pow, ddx_X, hb0]; ring
  -- primes of Q
  have hQpr : ∀ q (hq : Prime q), 0 < ddx q → q ∣ Q → F.natDegree = 3 := by
    intro q hq h1 h2
    have hqP : ¬ q ∣ P := fun h3 => hq.not_isUnit (hrel h3 h2)
    have hqX : ¬ q ∣ C X := by
      intro h3
      obtain ⟨r, hr⟩ := (hq.associated_of_dvd X_prime h3).symm.dvd.trans h2
      apply hQ 0 0
      rw [hr, map_mul]; simp
    have V := VD_prime F hF hq
    obtain ⟨n, b, hb, hn, hn'⟩ := ho_poly hq hQn
    have hn1 : 1 ≤ n := by
      by_contra h3
      have : n = 0 := by omega
      rw [this, pow_zero, one_mul] at hn
      exact hb (hn ▸ h2)
    have h5 : Ho (Oq q hq) (ι q) G (-(n : ℤ)) := by
      have := V.hmul (ho_unit (hq := hq) hqP) (V.hinv hn')
      rw [e, div_eq_mul_inv]; simpa using this
    have h6 := V.Gpole F hF0 E h5 (by omega) (by omega) (hψ0 q hq h1 hqX) (mem_Oq _)
    have h7 : ((F.natDegree : ℤ) - 2) * n = 1 := by linear_combination h6
    have h8 : (1 : ℤ) ≤ n := by exact_mod_cast hn1
    have h9 : (3 : ℤ) ≤ F.natDegree := by exact_mod_cast hF
    have : (F.natDegree : ℤ) - 2 ≤ 1 := by nlinarith
    omega
  have hQ0' : ddx Q = 0 := by
    by_cases hF3 : F.natDegree = 3
    · have V := VD_inf F hF
      have hle : ddx Q ≤ 1 := by
        by_contra hcon
        have h5 := ho_inf hPn hQn
        rw [← e] at h5
        have hcu : Ho Oinf xK⁻¹ (ι (h.map C) - algebraMap ℝ KK (F.eval 0)) 0 := by
          have h7 := ho_inf hc0n one_ne_zero
          have h8 : ddx c0 = 0 := ddx_map _
          rw [ddx_one, h8] at h7
          rw [hc0e]
          simpa [ι] using h7
        have hψ : Ho Oinf xK⁻¹ (xK⁻¹ ^ (F.natDegree - 2) * (xK * ι ((derivative h).map C))) 0 := by
          have := ho_inf hh1 one_ne_zero
          have h8 : xK ≠ 0 := ι_ne X_ne
          have h9 : xK⁻¹ ^ (F.natDegree - 2) * (xK * ι ((derivative h).map C)) = ι ((derivative h).map C) := by
            rw [hF3, show 3 - 2 = 1 from rfl, pow_one]; field_simp
          rw [h9]
          simpa [ddx_one, ddx_map, ι] using this
        have E' : G * Dinf F G = (xK⁻¹ ^ (F.natDegree - 2) * (xK * ι ((derivative h).map C))) *
            (ι (h.map C) - aeval G F) := by
          rw [Dinf_apply]; linear_combination xK⁻¹ ^ (F.natDegree - 2) * E
        have := V.Gzero F E' h5 (by omega) hψ hcu
        omega
      by_contra hne
      have hQ1 : (swap (R := ℝ) Q).natDegree = 1 := by unfold ddx at hle hne; omega
      have hs := eq_X_add_C_of_natDegree_le_one hQ1.le
      set b1 := (swap (R := ℝ) Q).coeff 1
      set b0 := (swap (R := ℝ) Q).coeff 0
      have hb1 : b1 ≠ 0 := by
        have h1 : (swap (R := ℝ) Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (sw_ne hQn)
        unfold leadingCoeff at h1; rwa [hQ1] at h1
      obtain ⟨y0, hy0⟩ : ∃ y0, b1.eval y0 ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hb1 (Polynomial.funext (by simpa using hcon))
      apply hQ (-(b0.eval y0) / b1.eval y0) y0
      rw [ev_swap, hs]
      simp only [ev, coe_evalEvalRingHom, evalEval_add, evalEval_mul, evalEval_C, evalEval_X]
      field_simp; ring
    · refine prim0 Q hQn fun q hq hqQ => ?_
      by_contra h1
      exact hF3 (hQpr q hq (by omega) hqQ)
  obtain ⟨q, hq⟩ := ddx0_map hQ0'
  obtain ⟨p, hp⟩ := ddx0_map hb0
  have hm' : m = 1 := by
    by_contra h1
    have : m = 0 := by omega
    rw [this, pow_zero, one_mul] at hm
    apply hGx
    have hd : ∀ r : ℝ[X], dx (r.map C) = 0 := by
      intro r
      apply (swap (R := ℝ)).injective
      rw [sw_dx, swap_map_C, derivative_C, map_zero]
    rw [e, Derivation.leibniz_div, Kx_ι, Kx_ι, hm, hp, hq, hd, hd]
    simp [ι]
  refine ⟨p, q, ?_, ?_, ?_⟩
  · rintro rfl; apply hbn; rw [hp]; simp
  · intro y; have := hQ 0 y; rwa [hq, ev_map] at this
  · rw [e, hm, hm', pow_one, hp, hq]

/-! ### final real identity -/
theorem real_final {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {p q h : ℝ[X]} (hp : p ≠ 0)
    (hq : ∀ y, q.eval y ≠ 0) (hh : derivative h ≠ 0) (w : ℝ → ℝ)
    (E : ∀ x y, x * (p.eval y / q.eval y) * ((y - F.eval x) * (p.eval y / q.eval y) - x ^ 2 * w y) =
      x * (derivative h).eval y * (h.eval y - F.eval (x * (p.eval y / q.eval y)))) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ y, p.eval y / q.eval y = σ) ∧
      ∀ y, h.eval y = F.eval 0 + σ ^ F.natDegree * (y - F.eval 0) := by
  set n := F.natDegree with hn
  have hF0 : F ≠ 0 := by rintro rfl; simp at hn; omega
  have hq0 : q ≠ 0 := by rintro rfl; exact hq 0 (by simp)
  have co : ∀ y, (p.eval y / q.eval y) ^ 2 * (y - F.eval 0) = (derivative h).eval y * (h.eval y - F.eval 0) ∧
      (p.eval y / q.eval y) ^ 2 = (derivative h).eval y * (p.eval y / q.eval y) ^ n := by
    intro y
    set κ := p.eval y / q.eval y
    set η := (derivative h).eval y
    let R : ℝ[X] := C (κ ^ 2) * (C y - F) - C (κ * w y) * X ^ 2 - C η * (C (h.eval y) - F.comp (C κ * X))
    have hR : X * R = 0 := by
      apply Polynomial.funext
      intro x
      have := E x y
      simp only [R, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_comp, eval_zero]
      rw [mul_comm κ x]
      linear_combination this
    have hR0 : R = 0 := (mul_eq_zero.mp hR).resolve_left X_ne_zero
    have c0 := congrArg (fun r => coeff r 0) hR0
    have cn := congrArg (fun r => coeff r n) hR0
    have hn0 : n ≠ 0 := by omega
    have hn2 : n ≠ 2 := by omega
    simp only [R, coeff_sub, coeff_C_mul, coeff_C, coeff_X_pow, comp_C_mul_X_coeff, coeff_zero,
      hn0, hn2, if_true, if_false, pow_zero, mul_one] at c0 cn
    have hl : F.coeff n ≠ 0 := by simpa [hn] using hF0
    rw [coeff_zero_eq_eval_zero] at c0
    constructor
    · simp at c0; linear_combination c0
    · apply mul_right_cancel₀ hl
      linear_combination -cn
  obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have p1 : q ^ (k + 1) = derivative h * p ^ (k + 1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    apply Polynomial.funext
    intro y
    have h1 := (co y).2
    have h2 := hq y
    rw [hk] at h1
    simp only [eval_mul, eval_pow]
    rw [div_pow, div_pow] at h1
    field_simp at h1
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination h1
  have p2 : p ^ n * (X - C (F.eval 0)) = q ^ n * (h - C (F.eval 0)) := by
    have h3 : p ^ 2 * (X - C (F.eval 0)) = derivative h * (h - C (F.eval 0)) * q ^ 2 := by
      apply Polynomial.funext
      intro y
      have h1 := (co y).1
      have h2 := hq y
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      field_simp at h1
      linear_combination h1
    rw [hk]
    linear_combination p ^ (k+1) * h3 - (h - C (F.eval 0)) * q ^ 2 * p1
  obtain ⟨hhn, hhd⟩ := natDegree_of_deriv rfl hh
  have hhc : (h - C (F.eval 0)).natDegree = h.natDegree := natDegree_sub_C
  have hhc0 : h - C (F.eval 0) ≠ 0 := by
    intro h1; rw [h1] at hhc; simp at hhc; omega
  have d1 := congrArg natDegree p1
  have d2 := congrArg natDegree p2
  rw [natDegree_mul hh (pow_ne_zero _ hp), natDegree_pow, natDegree_pow] at d1
  rw [natDegree_mul (pow_ne_zero _ hp) (X_sub_C_ne_zero _), natDegree_mul (pow_ne_zero _ hq0) hhc0,
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, hhc, hhd] at d2
  have hdeg : (derivative h).natDegree = 0 := by
    by_contra h1
    have h2 : p.natDegree < q.natDegree := by
      by_contra h3
      have := Nat.mul_le_mul_left (k+1) (not_lt.mp h3)
      omega
    have := Nat.mul_le_mul_left n h2.le
    omega
  obtain ⟨η, hη⟩ : ∃ η, derivative h = C η := ⟨_, eq_C_of_natDegree_eq_zero hdeg⟩
  have hη0 : η ≠ 0 := by rintro rfl; apply hh; rw [hη, C_0]
  have r1 : ∀ y, η * (p.eval y / q.eval y) ^ (k+1) = 1 := by
    intro y
    have h1 := congrArg (eval y) p1
    rw [hη] at h1
    simp only [eval_mul, eval_pow, eval_C] at h1
    rw [div_pow]
    have := pow_ne_zero (k+1) (hq y)
    field_simp; exact h1.symm
  set σ0 := p.eval 0 / q.eval 0 with hσ0
  have r2 : ∀ y, |p.eval y / q.eval y| = |σ0| := by
    intro y
    have h1 : (p.eval y / q.eval y) ^ (k+1) = σ0 ^ (k+1) :=
      mul_left_cancel₀ hη0 ((r1 y).trans (r1 0).symm)
    have h2 := congrArg abs h1
    rw [abs_pow, abs_pow] at h2
    exact (pow_left_inj₀ (abs_nonneg _) (abs_nonneg _) (by omega)).mp h2
  have r3 : (p - C σ0 * q) * (p + C σ0 * q) = 0 := by
    apply Polynomial.funext
    intro y
    have h1 := r2 y
    have h2 := hq y
    have h3 := congrArg (· ^ 2) h1
    simp only [sq_abs] at h3
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_zero]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 h2)] at h3
    linear_combination h3
  obtain ⟨σ, hσ⟩ : ∃ σ, p = C σ * q := by
    rcases mul_eq_zero.mp r3 with h1 | h1
    · exact ⟨σ0, sub_eq_zero.mp h1⟩
    · exact ⟨-σ0, by rw [C_neg]; linear_combination h1⟩
  have r4 : ∀ y, p.eval y / q.eval y = σ := by
    intro y; rw [hσ]; simp [hq y]
  have r5 : ∀ y, h.eval y = F.eval 0 + σ ^ n * (y - F.eval 0) := by
    intro y
    have h1 := congrArg (eval y) p2
    simp only [hσ, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
    have h2 := pow_ne_zero n (hq y)
    apply mul_left_cancel₀ h2
    linear_combination -h1
  refine ⟨σ, ?_, r4, r5⟩
  have h6 : h = C (F.eval 0) + C (σ ^ n) * (X - C (F.eval 0)) := by
    apply Polynomial.funext; intro y; rw [r5 y]; simp
  have h7 : η = σ ^ n := by
    have h8 := congrArg derivative h6
    rw [hη] at h8
    simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X, zero_add,
      zero_mul, sub_zero, mul_one] at h8
    exact C_injective h8
  have h8 := r1 0
  rw [r4, h7, hk, ← pow_add] at h8
  have h9 : |σ| ^ (k + 3 + (k + 1)) = 1 ^ (k + 3 + (k + 1)) := by rw [← abs_pow, h8]; simp
  have h10 : |σ| = 1 := (pow_left_inj₀ (abs_nonneg _) zero_le_one (by omega)).mp h9
  exact eq_or_eq_neg_of_abs_eq h10

end OMA.P_mo_307496
end

section
open Polynomial Polynomial.Bivariate Set Filter Topology
namespace OMA.P_mo_307496

/-! ### periodic orbits are not algebraic -/

lemma ev_chain {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) (a : AA) (t : ℝ) :
    HasDerivAt (fun t => ev (x t) (y t) a) (ev (x t) (y t) (DD F a)) t := by
  have hF : ∀ (P : ℝ[X]) (x y : ℝ), ev x y (C P) = P.eval x := fun P x y => evalEval_C x y P
  have hY : ∀ (x y : ℝ), ev x y Y = y := fun x y => evalEval_X x y
  induction a using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have h1 := ((a.hasDerivAt (x t)).comp t (h.1 t)).mul ((h.2 t).pow n)
    have h2 : (fun t => ev (x t) (y t) (C a * Y ^ n)) = fun t => a.eval (x t) * (y t) ^ n := by
      funext t; rw [map_mul, map_pow, hF, hY]
    rw [h2]
    refine HasDerivAt.congr_deriv (f := fun t => a.eval (x t) * (y t) ^ n) h1 ?_
    rw [DD_apply, Derivation.leibniz, Derivation.leibniz_pow, dx_Y, dx_C]
    simp only [smul_zero, mul_zero, zero_add, smul_eq_mul, derivative_mul, derivative_C, derivative_X_pow,
      zero_mul, map_sub, map_mul, map_pow, hF, hY, eval_X, map_natCast, Function.comp]
    simp only [Pi.pow_apply]
    ring

lemma pdiv (a : AA) (ha : 1 ≤ a.natDegree) : ∀ (n : ℕ) (b : AA), b.natDegree ≤ n →
    ∃ (k : ℕ) (q r : AA), C (a.leadingCoeff ^ k) * b = q * a + r ∧ r.natDegree < a.natDegree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b hb
    by_cases h : b.natDegree < a.natDegree
    · exact ⟨0, 0, b, by simp, h⟩
    push Not at h
    set b' : AA := C a.leadingCoeff * b - C b.leadingCoeff * Y ^ (b.natDegree - a.natDegree) * a with hb'
    have h1 : b'.natDegree ≤ b.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have h2 : (C b.leadingCoeff * Y ^ (b.natDegree - a.natDegree) * a).coeff N =
          b.leadingCoeff * a.coeff (N - (b.natDegree - a.natDegree)) := by
        rw [mul_assoc, coeff_C_mul, show N = (N - (b.natDegree - a.natDegree)) + (b.natDegree - a.natDegree) by omega,
          coeff_X_pow_mul]; simp
      rw [hb', coeff_sub, coeff_C_mul, h2]
      by_cases h3 : N = b.natDegree
      · rw [h3, show b.natDegree - (b.natDegree - a.natDegree) = a.natDegree by omega]
        simp only [coeff_natDegree]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < N),
          coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < N - (b.natDegree - a.natDegree))]; simp
    obtain ⟨k, q, r, e, hr⟩ := ih (b.natDegree - 1) (by omega) b' h1
    refine ⟨k + 1, q + C (a.leadingCoeff ^ k) * (C b.leadingCoeff * Y ^ (b.natDegree - a.natDegree)), r, ?_, hr⟩
    rw [hb'] at e
    rw [pow_succ, C_mul]
    linear_combination e

theorem nonalg {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) (a : AA)
    (ha : ∀ t, ev (x t) (y t) a = 0) : a = 0 := by
  by_contra ha0
  have hx : ∀ c : ℝ[X], (∀ t, c.eval (x t) = 0) → c = 0 := by
    intro c hc
    obtain ⟨t0, h0, _⟩ := h.maxpt
    obtain ⟨t1, h1⟩ := h.nc
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := uIcc (x t0) (x t1)) ?_ ?_
    · intro s hs
      obtain ⟨t, _, e⟩ := intermediate_value_uIcc (h.sol.cx.continuousOn (s := uIcc t0 t1)) hs
      rw [← e]; exact hc t
    · rw [h0]
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · rw [uIcc_of_ge h2.le]; exact Icc_infinite h2
      · rw [uIcc_of_le h2.le]; exact Icc_infinite h2
  -- minimal degree element
  let I : AA → Prop := fun a => a ≠ 0 ∧ ∀ t, ev (x t) (y t) a = 0
  have hI : ∃ n, ∃ a, I a ∧ a.natDegree = n := ⟨_, a, ⟨ha0, ha⟩, rfl⟩
  classical
  obtain ⟨m, ⟨hm0, hmI⟩, hmd⟩ := Nat.find_spec hI
  have hmin : ∀ r, I r → m.natDegree ≤ r.natDegree := by
    intro r hr; rw [hmd]; exact Nat.find_min' hI ⟨r, hr, rfl⟩
  have hm1 : 1 ≤ m.natDegree := by
    by_contra h1
    have h2 := eq_C_of_natDegree_eq_zero (show m.natDegree = 0 by omega)
    apply hm0
    rw [h2, hx (m.coeff 0) (fun t => ?_), C_0]
    have := hmI t
    rw [h2] at this
    simpa [ev] using this
  -- a prime factor of positive degree
  obtain ⟨q, hq, hqm, hqd⟩ : ∃ q, Prime q ∧ q ∣ m ∧ 1 ≤ q.natDegree := by
    by_contra hcon
    push Not at hcon
    have : ∀ b : AA, b ≠ 0 → (∀ q, Prime q → q ∣ b → q.natDegree < 1) → b.natDegree = 0 := by
      intro b
      induction b using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx => intro _ _; exact natDegree_eq_zero_of_isUnit hx
      | h₃ a p ha hp ih =>
        intro h1 h2
        have h3 := h2 p hp (dvd_mul_right _ _)
        rw [natDegree_mul hp.ne_zero ha, ih ha (fun q hq hqa => h2 q hq (hqa.mul_left _))]; omega
    have := this m hm0 hcon
    omega
  have hall : ∀ b, (∀ t, ev (x t) (y t) b = 0) → q ∣ b := by
    intro b hb
    obtain ⟨k, c, r, e, hr⟩ := pdiv m hm1 _ b le_rfl
    have hr0 : r = 0 := by
      by_contra h1
      have := hmin r ⟨h1, fun t => by
        have h2 := congrArg (ev (x t) (y t)) e
        rw [map_mul, map_add, map_mul, hb, hmI] at h2
        simpa using h2.symm⟩
      omega
    rw [hr0, add_zero] at e
    have h1 : q ∣ C (m.leadingCoeff ^ k) * b := e ▸ hqm.mul_left c
    refine (hq.dvd_or_dvd h1).resolve_left fun h2 => ?_
    have h3 : (C (m.leadingCoeff ^ k) : AA) ≠ 0 :=
      C_ne_zero.mpr (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hm0))
    have := natDegree_le_of_dvd h2 h3
    rw [natDegree_C] at this; omega
  -- descend on multiplicity
  have hdesc : ∀ (n : ℕ) (b c : AA), ¬ q ∣ c → b = q ^ n * c → (∀ t, ev (x t) (y t) b = 0) → False := by
    intro n
    induction n with
    | zero => intro b c hc hb h0; rw [pow_zero, one_mul] at hb; exact hc (hb ▸ hall b h0)
    | succ n ih =>
      intro b c hc hb h0
      refine ih (DD F b) (((n + 1 : ℕ) : AA) * c * DD F q + q * DD F c) ?_ ?_ ?_
      · intro h1
        have h2 := (dvd_add_left (dvd_mul_right q (DD F c))).mp h1
        rcases hq.dvd_or_dvd h2 with h3 | h3
        · rcases hq.dvd_or_dvd h3 with h4 | h4
          · have h5 : ((n + 1 : ℕ) : AA) = C (C ((n + 1 : ℕ) : ℝ)) := by simp
            have h6 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [h5] at h4
            have := natDegree_le_of_dvd h4 (C_ne_zero.mpr (C_ne_zero.mpr h6))
            rw [natDegree_C] at this; omega
          · exact hc h4
        · exact hq.not_isUnit (odani F hF q hq.ne_zero h3)
      · rw [hb, Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
      · intro t
        have h1 := ev_chain h.sol b t
        have h2 : (fun t => ev (x t) (y t) b) = fun _ => 0 := funext h0
        rw [h2] at h1
        exact h1.unique (hasDerivAt_const t 0)
  obtain ⟨n, c, hc, e⟩ := WfDvdMonoid.max_power_factor ha0 hq.irreducible
  exact hdesc n a c hc e ha

/-! ### Rep along a solution -/
lemma Rep.deriv {F : ℝ[X]} {x y : ℝ → ℝ} (h : LS F x y) {f : KK} {φ : ℝ → ℝ → ℝ} (hf : Rep f φ) :
    ∃ ψ, Rep (DK F f) ψ ∧ ∀ t, HasDerivAt (fun t => φ (x t) (y t)) (ψ (x t) (y t)) t := by
  obtain ⟨a, b, hb, rfl, h1⟩ := hf
  refine ⟨fun x y => (ev x y (DD F a) * ev x y b - ev x y a * ev x y (DD F b)) / ev x y b ^ 2,
    ⟨DD F a * b - a * DD F b, b ^ 2, fun x y => by rw [map_pow]; exact pow_ne_zero _ (hb x y), ?_, ?_⟩, ?_⟩
  · rw [Derivation.leibniz_div, DK_ι, DK_ι]
    simp only [ι, map_mul, map_sub, map_pow, smul_eq_mul]
    rw [inv_pow, div_eq_inv_mul]; ring
  · intro x y; simp only [map_mul, map_sub, map_pow]
  · intro t
    simp only [h1]
    exact (ev_chain h a t).div (ev_chain h b t) (hb _ _)

lemma Rep.zero_of {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T)
    {f : KK} {φ : ℝ → ℝ → ℝ} (hf : Rep f φ) (h0 : ∀ t, φ (x t) (y t) = 0) : f = 0 := by
  obtain ⟨a, b, hb, rfl, h1⟩ := hf
  have : a = 0 := by
    apply nonalg hF h
    intro t
    have := h0 t
    rw [h1] at this
    exact (div_eq_zero_iff.mp this).resolve_right (hb _ _)
  rw [this]; simp [ι]

lemma mv_ev (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ev x y ((equivMvPolynomial ℝ).symm p) = MvPolynomial.eval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    fin_cases i <;> simp [ev]

/-- the main classification -/
theorem classify {F : ℝ[X]} (hF : 3 ≤ F.natDegree) {x y x' y' : ℝ → ℝ} {T T' : ℝ}
    (h : PS F x y T) (h' : PS F x' y' T') {G H : KK} {γ θ : ℝ → ℝ → ℝ}
    (hG : Rep G γ) (hH : Rep H θ) (hr : ∀ t, ∃ s, γ (x t) (y t) = x' s ∧ θ (x t) (y t) = y' s)
    (hs : ∀ s, ∃ t, γ (x t) (y t) = x' s ∧ θ (x t) (y t) = y' s) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x y, γ x y = σ * x ∧
      θ x y = F.eval 0 + σ ^ F.natDegree * (y - F.eval 0) := by
  -- tangency identity
  obtain ⟨γ', hG', dG⟩ := hG.deriv h.sol
  obtain ⟨θ', hH', dH⟩ := hH.deriv h.sol
  have E : DK F H * (H - aeval G F) + G * DK F G = 0 :=
    Rep.zero_of hF h ((hH'.mul (hH.sub (hG.aeval F))).add (hG.mul hG'))
      (fun t => tangent (g0 := fun t => γ (x t) (y t)) (g1 := fun t => θ (x t) (y t)) h' (dG t) (dH t) hr)
  -- independence
  have ai : AlgebraicIndependent ℝ ![G, H] := by
    rw [algebraicIndependent_iff]
    intro p hp
    have hR : Rep (MvPolynomial.aeval ![G, H] p) (fun x y => MvPolynomial.eval ![γ x y, θ x y] p) := by
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a => simpa using Rep.const a
      | add p q hp hq => simpa only [map_add] using hp.add hq
      | mul_X p i hp =>
        simp only [map_mul]
        refine hp.mul ?_
        fin_cases i
        · simpa using hG
        · simpa using hH
    rw [hp] at hR
    have h1 := nonalg hF h' ((equivMvPolynomial ℝ).symm p) (by
      intro s
      obtain ⟨t, e1, e2⟩ := hs s
      rw [mv_ev, ← e1, ← e2]
      exact hR.zero_val _ _)
    simpa using h1
  have J := J_ne ai
  obtain ⟨L, μ, hd⟩ := mkDat (F := F) J (eq_neg_of_add_eq_zero_left E)
  obtain ⟨p1, hp1⟩ := H_poly hF hd
  have kH : Kx H = 0 := by
    have hd : dx (p1.map C) = 0 := by
      apply (swap (R := ℝ)).injective
      rw [sw_dx, swap_map_C, derivative_C, map_zero]
    rw [hp1, Kx_ι, hd]; simp [ι]
  have kH' : Ky H = ι ((derivative p1).map C) := by
    rw [hp1, Ky_ι, dy_apply, derivative_map]
  have hdp : derivative p1 ≠ 0 := by
    intro h1; apply J; rw [kH, kH', h1]; simp [ι]
  have hGx : Kx G ≠ 0 := by
    intro h1; apply J; rw [kH, h1]; ring
  have E2 : G * DK F G = (xK * ι ((derivative p1).map C)) * (ι (p1.map C) - aeval G F) := by
    rw [← kH', ← hp1]
    have : DK F H = - (xK * Ky H) := by rw [DK_apply, kH]; ring
    rw [this] at E
    linear_combination E
  obtain ⟨P0, Q0, hQ0, eG, _⟩ := id hG
  obtain ⟨p, q, hp0, hq0, eG2⟩ := G_shape hF hdp E2 hd.G0 hGx hQ0 eG
  -- values
  have vH : ∀ x y, θ x y = p1.eval y := by
    intro x y
    have h1 := hH.sub (Rep.poly (p1.map C))
    rw [hp1, sub_self] at h1
    have := h1.zero_val x y
    rw [ev_map] at this; linarith
  have rG2 : Rep G (fun x y => x * (p.eval y / q.eval y)) :=
    ⟨C X * p.map C, q.map C, fun x y => by rw [ev_map]; exact hq0 y, eG2, fun x y => by
      rw [map_mul, ev_map, ev_map]; simp [ev]; ring⟩
  have vG : ∀ x y, γ x y = x * (p.eval y / q.eval y) := by
    intro x y
    have h1 := hG.sub rG2
    rw [sub_self] at h1
    have := h1.zero_val x y
    linarith
  -- pointwise identity
  have hw : Rep (DK F G) (fun x y => (y - F.eval x) * (p.eval y / q.eval y) -
      x ^ 2 * (((derivative p).eval y * q.eval y - p.eval y * (derivative q).eval y) / q.eval y ^ 2)) := by
    refine ⟨((Y - C F) * p.map C) * q.map C - C X ^ 2 * ((derivative p).map C * q.map C - p.map C * (derivative q).map C),
      (q.map C) ^ 2, fun x y => by rw [map_pow, ev_map]; exact pow_ne_zero _ (hq0 y), ?_, ?_⟩
    · have hd : ∀ r : ℝ[X], dx (r.map C) = 0 := by
        intro r
        apply (swap (R := ℝ)).injective
        rw [sw_dx, swap_map_C, derivative_C, map_zero]
      have e1 : DD F (C X * p.map C) = (Y - C F) * p.map C - C X ^ 2 * (derivative p).map C := by
        rw [DD_apply, Derivation.leibniz, hd, dx_C, derivative_mul, derivative_map]
        simp; ring
      have e2 : DD F (q.map C) = - (C X * (derivative q).map C) := by
        rw [DD_apply, hd, derivative_map]; ring
      rw [eG2, Derivation.leibniz_div, DK_ι, DK_ι, e1, e2]
      simp only [ι, map_mul, map_sub, map_pow, smul_eq_mul, map_neg]
      rw [inv_pow, div_eq_inv_mul]; ring
    · intro x y
      have hF' : ev x y (C F) = F.eval x := evalEval_C x y F
      have hX' : ev x y (C X) = x := by simp [ev]
      have hY' : ev x y Y = y := evalEval_X x y
      simp only [map_mul, map_sub, map_pow, ev_map, hF', hX', hY']
      have := hq0 y
      field_simp
  have rE := (rG2.mul hw).sub (((Rep.poly (C X)).mul (Rep.poly ((derivative p1).map C))).mul
    ((Rep.poly (p1.map C)).sub (rG2.aeval F)))
  rw [E2, sub_self] at rE
  obtain ⟨σ, h1, h2, h3⟩ := real_final hF hp0 hq0 hdp _ (fun x y => by
    have := rE.zero_val x y
    simp only [ev_map] at this
    rw [show ev x y (C X) = x by simp [ev]] at this
    exact sub_eq_zero.mp this)
  refine ⟨σ, h1, fun x y => ⟨?_, ?_⟩⟩
  · rw [vG, h2]; ring
  · rw [vH, h3]

/-! ### final assembly -/

lemma orbit_PS {F : ℝ[X]} {Γ : Set Plane} (h : IsPeriodicOrbit F Γ) :
    ∃ x y T, PS F x y T ∧ Γ = range fun t => (![x t, y t] : Plane) := by
  obtain ⟨u, T, hT, hp, ⟨s, t, hst⟩, hu, rfl⟩ := h
  have hu' : ∀ t, HasDerivAt (fun t => u t 0) (u t 1 - F.eval (u t 0)) t ∧
      HasDerivAt (fun t => u t 1) (-u t 0) t := by
    intro t
    have := hasDerivAt_pi.mp (hu t)
    exact ⟨by simpa [vectorField] using this 0, by simpa [vectorField] using this 1⟩
  refine ⟨fun t => u t 0, fun t => u t 1, T, ⟨⟨fun t => (hu' t).1, fun t => (hu' t).2⟩, hT,
    fun t => by simp only [hp t], fun t => by simp only [hp t], ?_⟩, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hst
    have h1 : ∀ a b, u a 1 = u b 1 := by
      refine is_const_of_deriv_eq_zero (fun t => (hu' t).2.differentiableAt) (fun t => ?_)
      rw [(hu' t).2.deriv, hcon t, neg_zero]
    ext i; fin_cases i
    · exact (hcon s).trans (hcon t).symm
    · exact h1 s t
  · congr 1; funext t; ext i; fin_cases i <;> rfl

lemma PS_orbit {F : ℝ[X]} {x y : ℝ → ℝ} {T : ℝ} (h : PS F x y T) :
    IsPeriodicOrbit F (range fun t => (![x t, y t] : Plane)) := by
  refine ⟨fun t => ![x t, y t], T, h.Tpos, fun t => by simp [h.px t, h.py t], ?_, ?_, rfl⟩
  · obtain ⟨s, hs, _⟩ := h.maxpt
    obtain ⟨t, ht⟩ := h.nc
    refine ⟨s, t, fun he => ht ?_⟩
    have := congrFun he 0
    simp at this; rw [← this, hs]
  · intro t
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [vectorField] using h.sol.1 t
    · simpa [vectorField] using h.sol.2 t

lemma no_cycle_even {F : ℝ[X]} (hev : ∀ s, F.eval (-s) = F.eval s) {Γ : Set Plane}
    (h : IsLimitCycle F Γ) : False := by
  obtain ⟨h1, U, hU, hΓ, hiso⟩ := h
  obtain ⟨x, y, T, hP, rfl⟩ := orbit_PS h1
  have hc : Continuous fun p : ℝ × ℝ => (![p.1, p.2] : Plane) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  obtain ⟨x', y', T', hP', hin, t, ht⟩ := even_not_isolated hev hP _ (hU.preimage hc)
    (fun t => hΓ (mem_range_self t))
  have h2 := hiso _ (PS_orbit hP') (by rintro _ ⟨t, rfl⟩; exact hin t)
  have h3 : (![x' t, y' t] : Plane) ∈ range fun t => (![x t, y t] : Plane) := by
    rw [← h2]; exact mem_range_self t
  obtain ⟨s, hs⟩ := h3
  exact ht s (by simpa using congrFun hs 1)

lemma orbit_eq {F : ℝ[X]} {x y x' y' : ℝ → ℝ} {T T' : ℝ} (h : PS F x y T) (h' : PS F x' y' T')
    {s s' : ℝ} (e1 : x s = x' s') (e2 : y s = y' s') :
    (range fun t => (![x t, y t] : Plane)) = range fun t => (![x' t, y' t] : Plane) := by
  have hu := h.uniq h' e1 e2
  ext z; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t - s + s', ?_⟩
    have := hu (t - s)
    rw [sub_add_cancel] at this
    simp only [this.1, this.2]
  · rintro ⟨t, rfl⟩
    refine ⟨t - s' + s, ?_⟩
    have := hu (t - s')
    rw [sub_add_cancel] at this
    simp only [this.1, this.2]

end OMA.P_mo_307496

open OMA.P_mo_307496 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307496.main) := by
  rintro ⟨F, Γ₁, Γ₂, g, h1, h2, hne, hg, himg⟩
  have hrat : IsRationalMap g := by
    rcases hg with ⟨p, hp⟩ | hg
    · exact ⟨p, fun _ => 1, by simp, by simpa using hp⟩
    · exact hg
  by_cases hF : 3 ≤ F.natDegree
  swap
  · have hq : ∀ s, F.eval s = F.coeff 2 * s ^ 2 + F.coeff 1 * s + F.coeff 0 := by
      intro s
      rw [eval_eq_sum_range' (show F.natDegree < 3 by omega)]
      simp [Finset.sum_range_succ]; ring
    by_cases hb : F.coeff 1 = 0
    · exact no_cycle_even (fun s => by rw [hq, hq, hb]; ring) h1
    · obtain ⟨x, y, T, hP, _⟩ := orbit_PS h1.1
      exact quad_no_per hq hb hP
  obtain ⟨x, y, T, hP, e1⟩ := orbit_PS h1.1
  obtain ⟨x', y', T', hP', e2⟩ := orbit_PS h2.1
  obtain ⟨p, q, hq, hgv⟩ := hrat
  have rep : ∀ i, Rep (ι ((equivMvPolynomial ℝ).symm (p i)) / ι ((equivMvPolynomial ℝ).symm (q i)))
      (fun x y => g ![x, y] i) := fun i =>
    ⟨_, _, fun x y => by rw [mv_ev]; exact hq _ i, rfl, fun x y => by rw [mv_ev, mv_ev]; exact hgv _ i⟩
  obtain ⟨σ, hσ, hv⟩ := classify hF hP hP' (rep 0) (rep 1)
    (by
      intro t
      have : g ![x t, y t] ∈ Γ₂ := by
        rw [← himg, e1]; exact Set.mem_image_of_mem g (Set.mem_range_self t)
      rw [e2] at this
      obtain ⟨s, hs⟩ := this
      exact ⟨s, by rw [← hs]; rfl, by rw [← hs]; rfl⟩)
    (by
      intro s
      have : (![x' s, y' s] : Plane) ∈ g '' Γ₁ := by
        rw [himg, e2]; exact Set.mem_range_self s
      rw [e1] at this
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := this
      exact ⟨t, by simp only [ht]; rfl, by simp only [ht]; rfl⟩)
  have meet : ∀ t t', x t' = σ * x t → y t' = F.eval 0 + σ ^ F.natDegree * (y t - F.eval 0) → False := by
    intro t t' a1 a2
    apply hne
    have : g ![x t, y t] ∈ Γ₂ := by
      rw [← himg, e1]; exact Set.mem_image_of_mem g (Set.mem_range_self t)
    rw [e2] at this
    obtain ⟨s, hs⟩ := this
    have b1 : x' s = g ![x t, y t] 0 := by rw [← hs]; rfl
    have b2 : y' s = g ![x t, y t] 1 := by rw [← hs]; rfl
    rw [(hv _ _).1] at b1
    rw [(hv _ _).2] at b2
    rw [e1, e2]
    exact orbit_eq hP hP' (a1.trans b1.symm) (a2.trans b2.symm)
  rcases hσ with rfl | rfl
  · exact meet 0 0 (by ring) (by rw [one_pow]; ring)
  · rcases Nat.even_or_odd F.natDegree with he | ho
    · obtain ⟨t0, h0, _⟩ := hP.maxpt
      exact meet t0 t0 (by rw [h0]; ring) (by rw [he.neg_one_pow]; ring)
    · obtain ⟨t, t', c1, c2⟩ := refl_meet hP
      exact meet t' t (by rw [c1]; ring) (by rw [ho.neg_one_pow, c2]; ring)
end
