import OMAStatements.S_mo_324627

open OMA.S_mo_324627
open MvPolynomial

namespace OMA.P_mo_324627

/-! ### Candidate quartic and its quadric generators -/

noncomputable def Q0 : Forms := X 0 ^ 2 + X 3 ^ 2 + X 4 ^ 2
noncomputable def Q1 : Forms := X 1 ^ 2 + X 3 ^ 2 + 2 * X 4 ^ 2
noncomputable def Q2 : Forms := X 2 ^ 2 + X 3 ^ 2 + 3 * X 4 ^ 2
noncomputable def F : Forms := Q0 ^ 2 + Q1 ^ 2 + Q2 ^ 2

lemma Q0_hom : Q0.IsHomogeneous 2 := by
  unfold Q0
  have h0 : (X (0 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 5)).pow 2
  have h3 : (X (3 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (3 : Fin 5)).pow 2
  have h4 : (X (4 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (4 : Fin 5)).pow 2
  exact (h0.add h3).add h4

lemma Q1_hom : Q1.IsHomogeneous 2 := by
  unfold Q1
  have h1 : (X (1 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (1 : Fin 5)).pow 2
  have h3 : (X (3 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (3 : Fin 5)).pow 2
  have h4 : (2 * X (4 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    have h4' : (X (4 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (4 : Fin 5)).pow 2
    have h2 : (C (2 : ℂ) : Forms).IsHomogeneous 0 := isHomogeneous_C (Fin 5) (2 : ℂ)
    simpa [zero_add, map_ofNat] using h2.mul h4'
  exact (h1.add h3).add h4

lemma Q2_hom : Q2.IsHomogeneous 2 := by
  unfold Q2
  have h2 : (X (2 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (2 : Fin 5)).pow 2
  have h3 : (X (3 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (3 : Fin 5)).pow 2
  have h4 : (3 * X (4 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
    have h4' : (X (4 : Fin 5) ^ 2 : Forms).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (4 : Fin 5)).pow 2
    have h3c : (C (3 : ℂ) : Forms).IsHomogeneous 0 := isHomogeneous_C (Fin 5) (3 : ℂ)
    simpa [zero_add, map_ofNat] using h3c.mul h4'
  exact (h2.add h3).add h4

lemma F_hom : F.IsHomogeneous 4 := by
  unfold F
  have h0 : (Q0 ^ 2).IsHomogeneous 4 := by simpa using Q0_hom.pow 2
  have h1 : (Q1 ^ 2).IsHomogeneous 4 := by simpa using Q1_hom.pow 2
  have h2 : (Q2 ^ 2).IsHomogeneous 4 := by simpa using Q2_hom.pow 2
  exact (h0.add h1).add h2

/-! ### Partial derivatives and singular cone -/

lemma pderiv_X_sq (i j : Fin 5) :
    pderiv i (X j ^ 2 : Forms) = if j = i then 2 * X j else 0 := by
  rw [Derivation.leibniz_pow]
  simp only [Nat.cast_ofNat, pow_one, pderiv_X, Pi.single_apply]
  split_ifs <;> ring


lemma pderiv_two_mul (i : Fin 5) (p : Forms) : pderiv i (2 * p) = 2 * pderiv i p := by
  rw [show (2 : Forms) = C (2 : ℂ) from (map_ofNat C 2).symm, pderiv_C_mul]

lemma pderiv_three_mul (i : Fin 5) (p : Forms) : pderiv i (3 * p) = 3 * pderiv i p := by
  rw [show (3 : Forms) = C (3 : ℂ) from (map_ofNat C 3).symm, pderiv_C_mul]

lemma pderiv_Q0 (i : Fin 5) :
    pderiv i Q0 =
      (if (0 : Fin 5) = i then 2 * X 0 else 0) +
      (if (3 : Fin 5) = i then 2 * X 3 else 0) +
      (if (4 : Fin 5) = i then 2 * X 4 else 0) := by
  unfold Q0
  rw [map_add, map_add, pderiv_X_sq, pderiv_X_sq, pderiv_X_sq]

lemma pderiv_Q1 (i : Fin 5) :
    pderiv i Q1 =
      (if (1 : Fin 5) = i then 2 * X 1 else 0) +
      (if (3 : Fin 5) = i then 2 * X 3 else 0) +
      2 * (if (4 : Fin 5) = i then 2 * X 4 else 0) := by
  unfold Q1
  rw [map_add, map_add, pderiv_two_mul, pderiv_X_sq, pderiv_X_sq, pderiv_X_sq]

lemma pderiv_Q2 (i : Fin 5) :
    pderiv i Q2 =
      (if (2 : Fin 5) = i then 2 * X 2 else 0) +
      (if (3 : Fin 5) = i then 2 * X 3 else 0) +
      3 * (if (4 : Fin 5) = i then 2 * X 4 else 0) := by
  unfold Q2
  rw [map_add, map_add, pderiv_three_mul, pderiv_X_sq, pderiv_X_sq, pderiv_X_sq]

lemma pderiv_F (i : Fin 5) :
    pderiv i F = 2 * Q0 * pderiv i Q0 + 2 * Q1 * pderiv i Q1 + 2 * Q2 * pderiv i Q2 := by
  unfold F
  rw [pow_two, pow_two, pow_two, map_add, map_add, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz]
  simp only [smul_eq_mul]
  ring


lemma eval_Q0 (x : Coordinates) : eval x Q0 = x 0 ^ 2 + x 3 ^ 2 + x 4 ^ 2 := by
  simp [Q0]

lemma eval_Q1 (x : Coordinates) : eval x Q1 = x 1 ^ 2 + x 3 ^ 2 + 2 * x 4 ^ 2 := by
  simp [Q1]

lemma eval_Q2 (x : Coordinates) : eval x Q2 = x 2 ^ 2 + x 3 ^ 2 + 3 * x 4 ^ 2 := by
  simp [Q2]

lemma eval_pderiv_F_0 (x : Coordinates) : eval x (pderiv 0 F) = 4 * x 0 * eval x Q0 := by
  rw [pderiv_F, pderiv_Q0, pderiv_Q1, pderiv_Q2]
  simp [eval_Q0, eval_Q1, eval_Q2]
  ring

lemma eval_pderiv_F_1 (x : Coordinates) : eval x (pderiv 1 F) = 4 * x 1 * eval x Q1 := by
  rw [pderiv_F, pderiv_Q0, pderiv_Q1, pderiv_Q2]
  simp [eval_Q0, eval_Q1, eval_Q2]
  ring

lemma eval_pderiv_F_2 (x : Coordinates) : eval x (pderiv 2 F) = 4 * x 2 * eval x Q2 := by
  rw [pderiv_F, pderiv_Q0, pderiv_Q1, pderiv_Q2]
  simp [eval_Q0, eval_Q1, eval_Q2]
  ring

lemma eval_pderiv_F_3 (x : Coordinates) :
    eval x (pderiv 3 F) = 4 * x 3 * (eval x Q0 + eval x Q1 + eval x Q2) := by
  rw [pderiv_F, pderiv_Q0, pderiv_Q1, pderiv_Q2]
  simp [eval_Q0, eval_Q1, eval_Q2]
  ring

lemma eval_pderiv_F_4 (x : Coordinates) :
    eval x (pderiv 4 F) = 4 * x 4 * (eval x Q0 + 2 * eval x Q1 + 3 * eval x Q2) := by
  rw [pderiv_F, pderiv_Q0, pderiv_Q1, pderiv_Q2]
  simp [eval_Q0, eval_Q1, eval_Q2]
  ring

lemma mem_singularCone_iff (x : Coordinates) :
    x ∈ singularCone F ↔ eval x Q0 = 0 ∧ eval x Q1 = 0 ∧ eval x Q2 = 0 := by
  constructor
  · rintro ⟨_, hder⟩
    have h0 := hder 0
    have h1 := hder 1
    have h2 := hder 2
    have h3 := hder 3
    have h4 := hder 4
    rw [eval_pderiv_F_0] at h0
    rw [eval_pderiv_F_1] at h1
    rw [eval_pderiv_F_2] at h2
    rw [eval_pderiv_F_3] at h3
    rw [eval_pderiv_F_4] at h4
    have h0' : x 0 = 0 ∨ eval x Q0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact Or.inl h'
      · exact Or.inr h
    have h1' : x 1 = 0 ∨ eval x Q1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact Or.inl h'
      · exact Or.inr h
    have h2' : x 2 = 0 ∨ eval x Q2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact Or.inl h'
      · exact Or.inr h
    have h3' : x 3 = 0 ∨ eval x Q0 + eval x Q1 + eval x Q2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact Or.inl h'
      · exact Or.inr h
    have h4' : x 4 = 0 ∨ eval x Q0 + 2 * eval x Q1 + 3 * eval x Q2 = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exact Or.inl h'
      · exact Or.inr h
    have hq0 := eval_Q0 x
    have hq1 := eval_Q1 x
    have hq2 := eval_Q2 x
    rcases h3' with hx3 | h33 <;> rcases h4' with hx4 | h44
    · rw [hx3, hx4] at hq0 hq1 hq2
      refine ⟨?_, ?_, ?_⟩
      · rcases h0' with hx0 | h00
        · rw [hx0] at hq0; linear_combination hq0
        · exact h00
      · rcases h1' with hx1 | h11
        · rw [hx1] at hq1; linear_combination hq1
        · exact h11
      · rcases h2' with hx2 | h22
        · rw [hx2] at hq2; linear_combination hq2
        · exact h22
    · rw [hx3] at hq0 hq1 hq2
      rcases h0' with hx0 | h00 <;> rcases h1' with hx1 | h11 <;> rcases h2' with hx2 | h22
      · rw [hx0] at hq0; rw [hx1] at hq1; rw [hx2] at hq2
        have hx4sq : x 4 ^ 2 = 0 := by linear_combination (h44 - hq0 - 2 * hq1 - 3 * hq2) / 14
        exact ⟨by linear_combination hq0 + hx4sq, by linear_combination hq1 + 2 * hx4sq,
          by linear_combination hq2 + 3 * hx4sq⟩
      · rw [hx0] at hq0; rw [hx1] at hq1
        have hx4sq : x 4 ^ 2 = 0 := by linear_combination (h44 - hq0 - 2 * hq1 - 3 * h22) / 5
        exact ⟨by linear_combination hq0 + hx4sq, by linear_combination hq1 + 2 * hx4sq, h22⟩
      · rw [hx0] at hq0; rw [hx2] at hq2
        have hx4sq : x 4 ^ 2 = 0 := by linear_combination (h44 - hq0 - 2 * h11 - 3 * hq2) / 10
        exact ⟨by linear_combination hq0 + hx4sq, h11, by linear_combination hq2 + 3 * hx4sq⟩
      · rw [hx0] at hq0
        exact ⟨by linear_combination h44 - 2 * h11 - 3 * h22, h11, h22⟩
      · rw [hx1] at hq1; rw [hx2] at hq2
        have hx4sq : x 4 ^ 2 = 0 := by linear_combination (h44 - h00 - 2 * hq1 - 3 * hq2) / 13
        exact ⟨h00, by linear_combination hq1 + 2 * hx4sq, by linear_combination hq2 + 3 * hx4sq⟩
      · rw [hx1] at hq1
        exact ⟨h00, by linear_combination (h44 - h00 - 3 * h22) / 2, h22⟩
      · rw [hx2] at hq2
        exact ⟨h00, h11, by linear_combination (h44 - h00 - 2 * h11) / 3⟩
      · exact ⟨h00, h11, h22⟩
    · rw [hx4] at hq0 hq1 hq2
      rcases h0' with hx0 | h00 <;> rcases h1' with hx1 | h11 <;> rcases h2' with hx2 | h22
      · rw [hx0] at hq0; rw [hx1] at hq1; rw [hx2] at hq2
        have hx3sq : x 3 ^ 2 = 0 := by linear_combination (h33 - hq0 - hq1 - hq2) / 3
        exact ⟨by linear_combination hq0 + hx3sq, by linear_combination hq1 + hx3sq,
          by linear_combination hq2 + hx3sq⟩
      · rw [hx0] at hq0; rw [hx1] at hq1
        have hx3sq : x 3 ^ 2 = 0 := by linear_combination (h33 - hq0 - hq1 - h22) / 2
        exact ⟨by linear_combination hq0 + hx3sq, by linear_combination hq1 + hx3sq, h22⟩
      · rw [hx0] at hq0; rw [hx2] at hq2
        have hx3sq : x 3 ^ 2 = 0 := by linear_combination (h33 - hq0 - h11 - hq2) / 2
        exact ⟨by linear_combination hq0 + hx3sq, h11, by linear_combination hq2 + hx3sq⟩
      · exact ⟨by linear_combination h33 - h11 - h22, h11, h22⟩
      · rw [hx1] at hq1; rw [hx2] at hq2
        have hx3sq : x 3 ^ 2 = 0 := by linear_combination (h33 - h00 - hq1 - hq2) / 2
        exact ⟨h00, by linear_combination hq1 + hx3sq, by linear_combination hq2 + hx3sq⟩
      · exact ⟨h00, by linear_combination h33 - h00 - h22, h22⟩
      · exact ⟨h00, h11, by linear_combination h33 - h00 - h11⟩
      · exact ⟨h00, h11, h22⟩
    · rcases h0' with hx0 | h00 <;> rcases h1' with hx1 | h11 <;> rcases h2' with hx2 | h22
      · rw [hx0] at hq0; rw [hx1] at hq1; rw [hx2] at hq2
        have hx4sq : x 4 ^ 2 = 0 := by
          linear_combination ((h44 - 2 * h33) + hq0 - hq2) / 2
        have hx3sq : x 3 ^ 2 = 0 := by
          linear_combination (h33 - hq0 - hq1 - hq2 - 6 * hx4sq) / 3
        exact ⟨by linear_combination hq0 + hx3sq + hx4sq,
          by linear_combination hq1 + hx3sq + 2 * hx4sq,
          by linear_combination hq2 + hx3sq + 3 * hx4sq⟩
      · exact ⟨by linear_combination 2 * h33 - h44 + h22,
          by linear_combination h44 - h33 - 2 * h22, h22⟩
      · exact ⟨by linear_combination (3 * h33 - h44 - h11) / 2, h11,
          by linear_combination (h44 - h33 - h11) / 2⟩
      · exact ⟨by linear_combination h33 - h11 - h22, h11, h22⟩
      · exact ⟨h00, by linear_combination 3 * h33 - h44 - 2 * h00,
          by linear_combination h44 - 2 * h33 + h00⟩
      · exact ⟨h00, by linear_combination h33 - h00 - h22, h22⟩
      · exact ⟨h00, h11, by linear_combination h33 - h00 - h11⟩
      · exact ⟨h00, h11, h22⟩
  · rintro ⟨hq0, hq1, hq2⟩
    refine ⟨?_, fun i => ?_⟩
    · simp [F, hq0, hq1, hq2]
    · rw [pderiv_F]
      simp [hq0, hq1, hq2]

/-! ### Hessian rank three away from the origin -/

def jacM (x : Coordinates) : Matrix (Fin 3) (Fin 5) ℂ :=
  Matrix.of fun k j =>
    match k with
    | 0 => if j = 0 then x 0 else if j = 3 then x 3 else if j = 4 then x 4 else 0
    | 1 => if j = 1 then x 1 else if j = 3 then x 3 else if j = 4 then 2 * x 4 else 0
    | 2 => if j = 2 then x 2 else if j = 3 then x 3 else if j = 4 then 3 * x 4 else 0

lemma eval_pderiv_Q_eq_two_jacM (x : Coordinates) (j : Fin 5) :
    eval x (pderiv j Q0) = 2 * jacM x 0 j ∧
    eval x (pderiv j Q1) = 2 * jacM x 1 j ∧
    eval x (pderiv j Q2) = 2 * jacM x 2 j := by
  fin_cases j <;> simp [pderiv_Q0, pderiv_Q1, pderiv_Q2, jacM] <;> ring

lemma hessianAt_eq_smul_mul (x : Coordinates) (hx : x ∈ singularCone F) :
    hessianAt F x = (8 : ℂ) • ((jacM x).transpose * jacM x) := by
  rcases (mem_singularCone_iff x).mp hx with ⟨hq0, hq1, hq2⟩
  ext i j
  simp only [hessianAt, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
  rw [pderiv_F]
  simp only [map_add]
  have hterm : ∀ Q : Forms, eval x Q = 0 →
      eval x (pderiv i (2 * Q * pderiv j Q)) = 2 * eval x (pderiv i Q) * eval x (pderiv j Q) := by
    intro Q hQ
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    have h2 : (2 : Forms) = C (2 : ℂ) := (map_ofNat C 2).symm
    rw [h2, pderiv_C_mul]
    simp [hQ]
    ring
  rw [hterm Q0 hq0, hterm Q1 hq1, hterm Q2 hq2]
  rcases eval_pderiv_Q_eq_two_jacM x i with ⟨hi0, hi1, hi2⟩
  rcases eval_pderiv_Q_eq_two_jacM x j with ⟨hj0, hj1, hj2⟩
  rw [hi0, hi1, hi2, hj0, hj1, hj2]
  ring

/-! ### Irreducibility of F -/

lemma not_isSquare_biquadratic {α β γ : ℂ} (hα : α ≠ 0) (hdisc : β ^ 2 ≠ α * γ) :
    ¬ IsSquare (Polynomial.C α * Polynomial.X ^ 4 + Polynomial.C (2 * β) * Polynomial.X ^ 2 +
      Polynomial.C γ) := by
  rintro ⟨p, hp⟩
  have hq : Polynomial.C α * Polynomial.X ^ 4 + Polynomial.C (2 * β) * Polynomial.X ^ 2 +
      Polynomial.C γ = p * p := hp
  have hdeg_lhs : (Polynomial.C α * Polynomial.X ^ 4 + Polynomial.C (2 * β) * Polynomial.X ^ 2 +
      Polynomial.C γ).natDegree = 4 := by
    have h4 : (Polynomial.C α * Polynomial.X ^ 4 : Polynomial ℂ).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul_X_pow 4 α hα]
    have h2 : (Polynomial.C (2 * β) * Polynomial.X ^ 2 + Polynomial.C γ : Polynomial ℂ).natDegree < 4 := by
      calc (Polynomial.C (2 * β) * Polynomial.X ^ 2 + Polynomial.C γ : Polynomial ℂ).natDegree
          ≤ max (Polynomial.C (2 * β) * Polynomial.X ^ 2 : Polynomial ℂ).natDegree
                (Polynomial.C γ : Polynomial ℂ).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 2 0 := by
            apply max_le_max
            · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
            · simp
        _ < 4 := by decide
    have h2' : (Polynomial.C (2 * β) * Polynomial.X ^ 2 + Polynomial.C γ : Polynomial ℂ).natDegree <
        (Polynomial.C α * Polynomial.X ^ 4 : Polynomial ℂ).natDegree := by
      rw [h4]; exact h2
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2', h4]
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    rw [hq] at hdeg_lhs
    simp at hdeg_lhs
  have hp_deg : p.natDegree = 2 := by
    have hmul : (p * p).natDegree = p.natDegree + p.natDegree :=
      Polynomial.natDegree_mul hp_ne hp_ne
    rw [← hq, hdeg_lhs] at hmul
    omega
  set r := p.coeff 2
  set s := p.coeff 1
  set u := p.coeff 0
  have hp_eq : p = Polynomial.C r * Polynomial.X ^ 2 + Polynomial.C s * Polynomial.X + Polynomial.C u := by
    ext n
    rcases n with _ | _ | _ | n
    · simp [u]
    · simp [s]
    · simp [r]
    · have hgt : p.natDegree < n + 3 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp [Polynomial.coeff_X_pow]
  rw [hp_eq] at hq
  have hc4 := congr_arg (fun f => Polynomial.coeff f 4) hq
  have hc3 := congr_arg (fun f => Polynomial.coeff f 3) hq
  have hc2 := congr_arg (fun f => Polynomial.coeff f 2) hq
  have hc0 := congr_arg (fun f => Polynomial.coeff f 0) hq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Polynomial.coeff_X] at hc4 hc3 hc2 hc0
  norm_num at hc4 hc3 hc2 hc0
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0] at hc4
    exact hα (by simpa using hc4)
  have hs : s = 0 := by
    have : 2 * r * s = 0 := by linear_combination -hc3
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · norm_num at h'
      · exact (hr h').elim
    · exact h
  rw [hs] at hc2
  have hru : r * u = β := by linear_combination -hc2 / 2
  apply hdisc
  linear_combination -(r * u + β) * hru - u ^ 2 * hc4 - α * hc0


lemma quartic_coeffs {R : Type*} [CommRing R] (B2 c u1 u0 v1 v0 : R)
    (h : (Polynomial.X ^ 4 + Polynomial.C B2 * Polynomial.X ^ 2 + Polynomial.C c : Polynomial R) =
      (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0) *
      (Polynomial.X ^ 2 + Polynomial.C v1 * Polynomial.X + Polynomial.C v0)) :
    u1 + v1 = 0 ∧ u0 + v0 + u1 * v1 = B2 ∧ u1 * v0 + u0 * v1 = 0 ∧ u0 * v0 = c := by
  have H : (Polynomial.X ^ 2 + Polynomial.C u1 * Polynomial.X + Polynomial.C u0) *
      (Polynomial.X ^ 2 + Polynomial.C v1 * Polynomial.X + Polynomial.C v0) =
      Polynomial.X ^ 4 + Polynomial.C (u1 + v1) * Polynomial.X ^ 3 +
        Polynomial.C (u0 + v0 + u1 * v1) * Polynomial.X ^ 2 +
        Polynomial.C (u1 * v0 + u0 * v1) * Polynomial.X + Polynomial.C (u0 * v0) := by
    simp only [map_add, map_mul]
    ring
  rw [H] at h
  have h3 := congr_arg (fun f => Polynomial.coeff f 3) h
  have h2 := congr_arg (fun f => Polynomial.coeff f 2) h
  have h1 := congr_arg (fun f => Polynomial.coeff f 1) h
  have h0 := congr_arg (fun f => Polynomial.coeff f 0) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_C, Polynomial.coeff_X] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · first | exact h3 | exact h3.symm | linear_combination h3 | linear_combination -h3
  · first | exact h2 | exact h2.symm | linear_combination h2 | linear_combination -h2
  · first | exact h1 | exact h1.symm | linear_combination h1 | linear_combination -h1
  · first | exact h0 | exact h0.symm | linear_combination h0 | linear_combination -h0

lemma biquad_irreducible {R : Type*} [CommRing R] [IsDomain R] (b c half : R)
    (hhalf : half * half * 4 = 1)
    (h1 : ¬ IsSquare (b ^ 2 - c)) (h2 : ¬ IsSquare c) :
    Irreducible (Polynomial.X ^ 4 + Polynomial.C (2 * b) * Polynomial.X ^ 2 + Polynomial.C c :
      Polynomial R) := by
  have hP_monic : (Polynomial.X ^ 4 + Polynomial.C (2 * b) * Polynomial.X ^ 2 + Polynomial.C c :
      Polynomial R).Monic := by monicity!
  have hP_deg : (Polynomial.X ^ 4 + Polynomial.C (2 * b) * Polynomial.X ^ 2 + Polynomial.C c :
      Polynomial R).natDegree = 4 := by compute_degree!
  obtain ⟨P, hP⟩ : ∃ P : Polynomial R,
      P = Polynomial.X ^ 4 + Polynomial.C (2 * b) * Polynomial.X ^ 2 + Polynomial.C c := ⟨_, rfl⟩
  rw [← hP] at hP_monic hP_deg ⊢
  have hP1 : P ≠ 1 := by
    intro h
    rw [h] at hP_deg
    simp at hP_deg
  rw [hP_monic.irreducible_iff_lt_natDegree_lt hP1]
  intro q hq_monic hq_deg hq_dvd
  rw [hP_deg] at hq_deg
  simp only [Finset.mem_Ioc] at hq_deg
  have hq12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
  obtain ⟨h, hh⟩ := hq_dvd
  rcases hq12 with hq1 | hq2
  · have hq_eq := hq_monic.eq_X_add_C hq1
    have heval : P.eval (-(q.coeff 0)) = 0 := by
      rw [hh, hq_eq]
      simp
    have heval' : (-(q.coeff 0)) ^ 4 + 2 * b * (-(q.coeff 0)) ^ 2 + c = 0 := by
      rw [hP] at heval
      simpa using heval
    exact h1 ⟨(q.coeff 0) ^ 2 + b, by linear_combination -heval'⟩
  · have hh_monic : h.Monic := hq_monic.of_mul_monic_left (hh ▸ hP_monic)
    have hh2 : h.natDegree = 2 := by
      have := hq_monic.natDegree_mul hh_monic
      rw [← hh, hP_deg, hq2] at this
      omega
    have hq_eq : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
        Polynomial.C (q.coeff 0) := by
      conv_lhs => rw [hq_monic.as_sum, hq2]
      simp [Finset.sum_range_succ]
      ring
    have hh_eq : h = Polynomial.X ^ 2 + Polynomial.C (h.coeff 1) * Polynomial.X +
        Polynomial.C (h.coeff 0) := by
      conv_lhs => rw [hh_monic.as_sum, hh2]
      simp [Finset.sum_range_succ]
      ring
    rw [hP, hq_eq, hh_eq] at hh
    obtain ⟨e1, e2, e3, e4⟩ :=
      quartic_coeffs (2 * b) c (q.coeff 1) (q.coeff 0) (h.coeff 1) (h.coeff 0) hh
    have hmul0 : q.coeff 1 * (h.coeff 0 - q.coeff 0) = 0 := by
      linear_combination e3 - q.coeff 0 * e1
    rcases mul_eq_zero.mp hmul0 with hu1 | hv0u0
    · have h2b : q.coeff 0 + h.coeff 0 = 2 * b := by linear_combination e2 - h.coeff 1 * hu1
      have hsq : (q.coeff 0 - h.coeff 0) ^ 2 = 4 * (b ^ 2 - c) := by
        linear_combination (q.coeff 0 + h.coeff 0 + 2 * b) * h2b - 4 * e4
      exact h1 ⟨half * (q.coeff 0 - h.coeff 0), by
        linear_combination (-(half * half)) * hsq - (b ^ 2 - c) * hhalf⟩
    · exact h2 ⟨q.coeff 0, by linear_combination (q.coeff 0) * hv0u0 - e4⟩

noncomputable def bB : MvPolynomial (Fin 4) ℂ := X 2 ^ 2 + X 3 ^ 2
noncomputable def q1B : MvPolynomial (Fin 4) ℂ := X 0 ^ 2 + X 2 ^ 2 + 2 * X 3 ^ 2
noncomputable def q2B : MvPolynomial (Fin 4) ℂ := X 1 ^ 2 + X 2 ^ 2 + 3 * X 3 ^ 2
noncomputable def cB : MvPolynomial (Fin 4) ℂ := bB ^ 2 + q1B ^ 2 + q2B ^ 2

noncomputable def evB : MvPolynomial (Fin 4) ℂ →+* Polynomial ℂ :=
  (MvPolynomial.aeval ![0, 0, Polynomial.X, 1] : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] Polynomial ℂ).toRingHom

lemma evB_X0 : evB (X 0) = 0 := by simp [evB]
lemma evB_X1 : evB (X 1) = 0 := by simp [evB]
lemma evB_X2 : evB (X 2) = Polynomial.X := by simp [evB]
lemma evB_X3 : evB (X 3) = 1 := by simp [evB]

lemma not_sq_disc_B : ¬ IsSquare (bB ^ 2 - cB) := by
  intro hsq
  have hsq' : IsSquare (evB (bB ^ 2 - cB)) := hsq.map evB
  have hev : evB (bB ^ 2 - cB) = Polynomial.C (-2 : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C (2 * (-5 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C (-13 : ℂ) := by
    simp only [bB, cB, q1B, q2B, map_sub, map_add, map_pow, map_mul, map_ofNat, map_neg,
      evB_X0, evB_X1, evB_X2, evB_X3]
    ring
  rw [hev] at hsq'
  exact not_isSquare_biquadratic (by norm_num) (by norm_num) hsq'

lemma not_sq_c_B : ¬ IsSquare cB := by
  intro hsq
  have hsq' : IsSquare (evB cB) := hsq.map evB
  have hev : evB cB = Polynomial.C (3 : ℂ) * Polynomial.X ^ 4 +
      Polynomial.C (2 * (6 : ℂ)) * Polynomial.X ^ 2 + Polynomial.C (14 : ℂ) := by
    simp only [bB, cB, q1B, q2B, map_sub, map_add, map_pow, map_mul, map_ofNat, map_neg,
      evB_X0, evB_X1, evB_X2, evB_X3]
    ring
  rw [hev] at hsq'
  exact not_isSquare_biquadratic (by norm_num) (by norm_num) hsq'

lemma F_irreducible : Irreducible F := by
  let e := MvPolynomial.finSuccEquiv ℂ 4
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  have heF : e F = Polynomial.X ^ 4 + Polynomial.C (2 * bB) * Polynomial.X ^ 2 +
      Polynomial.C cB := by
    have h1 : (1 : Fin 5) = (0 : Fin 4).succ := rfl
    have h2 : (2 : Fin 5) = (1 : Fin 4).succ := rfl
    have h3 : (3 : Fin 5) = (2 : Fin 4).succ := rfl
    have h4 : (4 : Fin 5) = (3 : Fin 4).succ := rfl
    have hQ0 : e Q0 = Polynomial.X ^ 2 + Polynomial.C bB := by
      simp only [e, Q0, bB, h3, h4, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero,
        MvPolynomial.finSuccEquiv_X_succ]
      ring
    have hQ1 : e Q1 = Polynomial.C q1B := by
      simp only [e, Q1, q1B, h1, h3, h4, map_add, map_pow, map_mul, map_ofNat,
        MvPolynomial.finSuccEquiv_X_succ]
    have hQ2 : e Q2 = Polynomial.C q2B := by
      simp only [e, Q2, q2B, h2, h3, h4, map_add, map_pow, map_mul, map_ofNat,
        MvPolynomial.finSuccEquiv_X_succ]
    have hF : e F = (e Q0) ^ 2 + (e Q1) ^ 2 + (e Q2) ^ 2 := by simp [F]
    rw [hF, hQ0, hQ1, hQ2]
    simp only [cB, map_add, map_pow, map_mul, map_ofNat]
    ring
  change Irreducible (e F)
  rw [heF]
  refine biquad_irreducible bB cB (C (1 / 2 : ℂ)) ?_ not_sq_disc_B not_sq_c_B
  rw [← map_mul, show (4 : MvPolynomial (Fin 4) ℂ) = C (4 : ℂ) from (map_ofNat C 4).symm,
    ← map_mul]
  norm_num


/-! ### Quadratic extension tower for the coordinate ring of the singular cone -/

structure QuadExt (R : Type*) (d : R) where
  re : R
  im : R

namespace QuadExt

variable {R : Type*} {d : R}

lemma ext {x y : QuadExt R d} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp only at hre him; rw [hre, him]

section Ring
variable [CommRing R]

instance : Zero (QuadExt R d) := ⟨⟨0, 0⟩⟩
instance : One (QuadExt R d) := ⟨⟨1, 0⟩⟩
instance : Add (QuadExt R d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QuadExt R d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub (QuadExt R d) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul (QuadExt R d) := ⟨fun x y => ⟨x.re * y.re + d * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : QuadExt R d).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadExt R d).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadExt R d).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadExt R d).im = 0 := rfl
@[simp] lemma add_re (x y : QuadExt R d) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadExt R d) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadExt R d) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadExt R d) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadExt R d) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadExt R d) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadExt R d) : (x * y).re = x.re * y.re + d * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadExt R d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing (QuadExt R d) where
  add_assoc a b c := by apply QuadExt.ext <;> simp [add_assoc]
  zero_add a := by apply QuadExt.ext <;> simp
  add_zero a := by apply QuadExt.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply QuadExt.ext <;> simp
  add_comm a b := by apply QuadExt.ext <;> simp [add_comm]
  left_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  right_distrib a b c := by apply QuadExt.ext <;> simp <;> ring
  zero_mul a := by apply QuadExt.ext <;> simp
  mul_zero a := by apply QuadExt.ext <;> simp
  mul_assoc a b c := by apply QuadExt.ext <;> simp <;> ring
  one_mul a := by apply QuadExt.ext <;> simp
  mul_one a := by apply QuadExt.ext <;> simp
  mul_comm a b := by apply QuadExt.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply QuadExt.ext <;> simp [sub_eq_add_neg]

def of (r : R) : QuadExt R d := ⟨r, 0⟩
def gen : QuadExt R d := ⟨0, 1⟩

@[simp] lemma of_re (r : R) : (of r : QuadExt R d).re = r := rfl
@[simp] lemma of_im (r : R) : (of r : QuadExt R d).im = 0 := rfl
@[simp] lemma gen_re : (gen : QuadExt R d).re = 0 := rfl
@[simp] lemma gen_im : (gen : QuadExt R d).im = 1 := rfl

lemma gen_sq : (gen : QuadExt R d) ^ 2 = of d := by
  apply QuadExt.ext <;> simp [sq]

def ofHom : R →+* QuadExt R d where
  toFun := of
  map_one' := rfl
  map_mul' x y := by apply QuadExt.ext <;> simp
  map_zero' := rfl
  map_add' x y := by apply QuadExt.ext <;> simp

instance [Algebra ℂ R] : Algebra ℂ (QuadExt R d) :=
  RingHom.toAlgebra ((ofHom (d := d)).comp (algebraMap ℂ R))

@[simp] lemma smul_re [Algebra ℂ R] (c : ℂ) (x : QuadExt R d) : (c • x).re = c • x.re := by
  change (of (algebraMap ℂ R c) * x).re = _
  simp [Algebra.smul_def]

@[simp] lemma smul_im [Algebra ℂ R] (c : ℂ) (x : QuadExt R d) : (c • x).im = c • x.im := by
  change (of (algebraMap ℂ R c) * x).im = _
  simp [Algebra.smul_def]

def map {S : Type*} [CommRing S] {d' : S} (f : R →+* S) (hf : f d = d') :
    QuadExt R d →+* QuadExt S d' where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by apply QuadExt.ext <;> simp
  map_mul' x y := by apply QuadExt.ext <;> simp [hf]
  map_zero' := by apply QuadExt.ext <;> simp
  map_add' x y := by apply QuadExt.ext <;> simp

lemma map_injective {S : Type*} [CommRing S] {d' : S} (f : R →+* S) (hf : f d = d')
    (hinj : Function.Injective f) : Function.Injective (map f hf) := by
  intro x y h
  apply QuadExt.ext
  · exact hinj (congr_arg QuadExt.re h)
  · exact hinj (congr_arg QuadExt.im h)

end Ring

section Field
variable {K : Type*} [Field K] {d : K}

lemma norm_ne_zero (hd : ∀ x : K, x ^ 2 ≠ d) {z : QuadExt K d} (hz : z ≠ 0) :
    z.re ^ 2 - d * z.im ^ 2 ≠ 0 := by
  intro h0
  by_cases him : z.im = 0
  · have hre : z.re = 0 := by
      have : z.re ^ 2 = 0 := by simpa [him] using h0
      exact sq_eq_zero_iff.mp this
    exact hz (by apply QuadExt.ext <;> assumption)
  · apply hd (z.re / z.im)
    rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
    linear_combination h0

noncomputable def toField (hd : ∀ x : K, x ^ 2 ≠ d) : Field (QuadExt K d) where
  inv z :=
    let n := z.re ^ 2 - d * z.im ^ 2
    ⟨z.re / n, -z.im / n⟩
  mul_inv_cancel z hz := by
    have hn := norm_ne_zero hd hz
    apply QuadExt.ext
    · simp only [mul_re, one_re]
      field_simp [hn]
      ring
    · simp only [mul_im, one_im]
      field_simp [hn]
      ring
  inv_zero := by apply QuadExt.ext <;> simp
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg QuadExt.re h)⟩
  nnqsmul := _
  qsmul := _

lemma not_isSquare_of (h2 : (2 : K) ≠ 0) {e : K}
    (he : ∀ x : K, x ^ 2 ≠ e) (hde : ∀ x : K, x ^ 2 ≠ d * e) :
    ∀ z : QuadExt K d, z ^ 2 ≠ of e := by
  intro z hz
  have hre : z.re ^ 2 + d * z.im ^ 2 = e := by
    have := congr_arg QuadExt.re hz
    simp only [sq, mul_re, of_re] at this
    linear_combination this
  have him : 2 * z.re * z.im = 0 := by
    have := congr_arg QuadExt.im hz
    simp only [sq, mul_im, of_im] at this
    linear_combination this
  rcases mul_eq_zero.mp him with h | him0
  · rcases mul_eq_zero.mp h with h20 | hre0
    · exact h2 h20
    · rw [hre0] at hre
      apply hde (d * z.im)
      linear_combination d * hre
  · rw [him0] at hre
    exact he z.re (by simpa using hre)

end Field

end QuadExt

/-! ### Base ring A = ℂ[u, v] and field of fractions K -/

abbrev A2Var := MvPolynomial (Fin 2) ℂ
abbrev K2Var := FractionRing A2Var

noncomputable def L0 : A2Var := -(X 0 ^ 2 + X 1 ^ 2)
noncomputable def L1 : A2Var := -(X 0 ^ 2 + 2 * X 1 ^ 2)
noncomputable def L2 : A2Var := -(X 0 ^ 2 + 3 * X 1 ^ 2)

noncomputable def l0 : K2Var := algebraMap A2Var K2Var L0
noncomputable def l1 : K2Var := algebraMap A2Var K2Var L1
noncomputable def l2 : K2Var := algebraMap A2Var K2Var L2

abbrev A1 := QuadExt A2Var L0
abbrev A2 := QuadExt A1 (QuadExt.of L1)
abbrev A3 := QuadExt A2 (QuadExt.of (QuadExt.of L2))

abbrev K1 := QuadExt K2Var l0
abbrev K2 := QuadExt K1 (QuadExt.of l1)
abbrev K3 := QuadExt K2 (QuadExt.of (QuadExt.of l2))

lemma L0_ne_zero : L0 ≠ 0 := by
  intro h
  have := congr_arg (eval ![1, 0]) h
  simp [L0] at this

lemma L1_ne_zero : L1 ≠ 0 := by
  intro h
  have := congr_arg (eval ![1, 0]) h
  simp [L1] at this

lemma L2_ne_zero : L2 ≠ 0 := by
  intro h
  have := congr_arg (eval ![1, 0]) h
  simp [L2] at this

/-! ### Non-squareness of nonempty products of L0, L1, L2 in K2Var -/

abbrev F1Var := FractionRing (Polynomial ℂ)

noncomputable def finOneEquivPoly : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun _ => Polynomial.X)
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)))
    (by ext; simp)
    (by ext i; fin_cases i; simp)

noncomputable def embA : A2Var →+* Polynomial F1Var :=
  (Polynomial.mapRingHom ((algebraMap (Polynomial ℂ) F1Var).comp finOneEquivPoly.toRingHom)).comp
    (MvPolynomial.finSuccEquiv ℂ 1).toRingHom

lemma embA_injective : Function.Injective embA := by
  have hinj1 : Function.Injective ((algebraMap (Polynomial ℂ) F1Var).comp finOneEquivPoly.toRingHom) :=
    fun x y h => finOneEquivPoly.injective (IsFractionRing.injective (Polynomial ℂ) F1Var h)
  exact (Polynomial.map_injective _ hinj1).comp (MvPolynomial.finSuccEquiv ℂ 1).injective

noncomputable def tF1 : F1Var := algebraMap (Polynomial ℂ) F1Var Polynomial.X

lemma tF1_ne_zero : tF1 ≠ 0 := by
  intro h
  have h1 : (Polynomial.X : Polynomial ℂ) = 0 :=
    IsFractionRing.injective (Polynomial ℂ) F1Var (by rw [map_zero]; exact h)
  exact Polynomial.X_ne_zero h1

lemma embA_X0 : embA (X 0) = Polynomial.X := by
  simp [embA, MvPolynomial.finSuccEquiv_X_zero]

lemma embA_X1 : embA (X 1) = Polynomial.C tF1 := by
  change Polynomial.map _ (MvPolynomial.finSuccEquiv ℂ 1 (X (Fin.succ 0))) = Polynomial.C tF1
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  change algebraMap (Polynomial ℂ) F1Var (finOneEquivPoly (X 0)) = tF1
  simp [finOneEquivPoly, tF1]

lemma embA_Lm (m : ℂ) :
    embA (-(X 0 ^ 2 + C m * X 1 ^ 2)) =
      -(Polynomial.X ^ 2 + Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2)) := by
  simp only [map_neg, map_add, map_pow, map_mul, embA_X0, embA_X1]
  have hC : embA (C m) = Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m)) := by
    simp [embA, MvPolynomial.finSuccEquiv_apply, finOneEquivPoly]
  rw [hC, ← map_pow, ← map_mul]

lemma rootMultiplicity_quad_self {m : ℂ} (hm : m ≠ 0) :
    ∃ a : F1Var, a ^ 2 = -(algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2) ∧
      Polynomial.rootMultiplicity a
        (-(Polynomial.X ^ 2 + Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2))) = 1 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-m) (by norm_num : 0 < 2)
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0] at hα; exact hm (by linear_combination hα)
  let a : F1Var := algebraMap (Polynomial ℂ) F1Var (Polynomial.C α) * tF1
  have ha_sq : a ^ 2 = -(algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2) := by
    simp only [a, mul_pow, ← map_pow, hα, map_neg]
    ring
  have ha_ne : a ≠ 0 := by
    refine mul_ne_zero ?_ tF1_ne_zero
    intro h0
    have h1 : Polynomial.C α = 0 :=
      IsFractionRing.injective (Polynomial ℂ) F1Var (by rw [map_zero]; exact h0)
    exact hα_ne (Polynomial.C_eq_zero.mp h1)
  refine ⟨a, ha_sq, ?_⟩
  have hfac : -(Polynomial.X ^ 2 + Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2)) =
      (Polynomial.X - Polynomial.C a) * (-(Polynomial.X + Polynomial.C a)) := by
    have : Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2) =
        -Polynomial.C (a ^ 2) := by rw [ha_sq, map_neg, neg_neg]
    rw [this, map_pow]
    ring
  rw [hfac]
  have h1 : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have h2 : -(Polynomial.X + Polynomial.C a) ≠ 0 := by
    intro h0
    have h0' : Polynomial.X + Polynomial.C a = 0 := neg_eq_zero.mp h0
    have := congr_arg Polynomial.leadingCoeff h0'
    simp at this
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2)]
  have hrm1 : Polynomial.rootMultiplicity a (Polynomial.X - Polynomial.C a) = 1 := by
    simpa using Polynomial.rootMultiplicity_X_sub_C (x := a) (y := a)
  have hrm2 : Polynomial.rootMultiplicity a (-(Polynomial.X + Polynomial.C a)) = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    simp only [Polynomial.IsRoot.def, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    have h2ne : (2 : F1Var) ≠ 0 := by
      intro h20
      have h2p : (2 : Polynomial ℂ) = 0 :=
        IsFractionRing.injective (Polynomial ℂ) F1Var (by rw [map_ofNat, map_zero]; exact h20)
      have := congr_arg (fun f => Polynomial.coeff f 0) h2p
      norm_num at this
    rw [show -(a + a) = -(2 * a) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero h2ne ha_ne)
  omega

lemma rootMultiplicity_quad_other {m m' : ℂ} (hne : m ≠ m') {a : F1Var}
    (ha : a ^ 2 = -(algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2)) :
    Polynomial.rootMultiplicity a
      (-(Polynomial.X ^ 2 + Polynomial.C (algebraMap (Polynomial ℂ) F1Var (Polynomial.C m') * tF1 ^ 2))) = 0 := by
  apply Polynomial.rootMultiplicity_eq_zero
  simp only [Polynomial.IsRoot.def, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, ha]
  have hsub : -( -(algebraMap (Polynomial ℂ) F1Var (Polynomial.C m) * tF1 ^ 2) +
      algebraMap (Polynomial ℂ) F1Var (Polynomial.C m') * tF1 ^ 2) =
      algebraMap (Polynomial ℂ) F1Var (Polynomial.C (m - m')) * tF1 ^ 2 := by
    rw [map_sub, map_sub]; ring
  rw [hsub]
  refine mul_ne_zero ?_ (pow_ne_zero 2 tF1_ne_zero)
  intro h0
  have h1 : Polynomial.C (m - m') = 0 :=
    IsFractionRing.injective (Polynomial ℂ) F1Var (by rw [map_zero]; exact h0)
  exact hne (sub_eq_zero.mp (Polynomial.C_eq_zero.mp h1))

lemma not_isSquare_prod_K (c0 c1 c2 : Bool) (h : c0 || c1 || c2) :
    ∀ x : K2Var, x ^ 2 ≠ (if c0 then l0 else 1) * (if c1 then l1 else 1) * (if c2 then l2 else 1) := by
  intro x hx
  obtain ⟨⟨p, q⟩, hq_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A2Var) x
  have hq_ne : (q : A2Var) ≠ 0 := nonZeroDivisors.ne_zero q.2
  let P : A2Var := (if c0 then L0 else 1) * (if c1 then L1 else 1) * (if c2 then L2 else 1)
  have hP_ne : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · cases c0 <;> simp [L0_ne_zero]
    · cases c1 <;> simp [L1_ne_zero]
    · cases c2 <;> simp [L2_ne_zero]
  have hP_map : algebraMap A2Var K2Var P =
      (if c0 then l0 else 1) * (if c1 then l1 else 1) * (if c2 then l2 else 1) := by
    simp only [P, map_mul, l0, l1, l2]
    cases c0 <;> cases c1 <;> cases c2 <;> simp
  have hx_mul : algebraMap A2Var K2Var (q : A2Var) * x = algebraMap A2Var K2Var p := by
    dsimp only at hq_eq
    rw [← hq_eq, IsLocalization.mk'_spec']
  have hA_eq : p ^ 2 = (q : A2Var) ^ 2 * P := by
    apply IsFractionRing.injective A2Var K2Var
    simp only [map_pow, map_mul, hP_map, ← hx_mul, ← hx]
    ring
  have hemb := congr_arg embA hA_eq
  simp only [map_pow, map_mul] at hemb
  have hq_emb_ne : embA (q : A2Var) ≠ 0 := fun h0 => hq_ne (embA_injective (by simpa using h0))
  have hP_emb_ne : embA P ≠ 0 := fun h0 => hP_ne (embA_injective (by simpa using h0))
  have hp_emb_ne : embA p ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hemb
    exact mul_ne_zero (pow_ne_zero 2 hq_emb_ne) hP_emb_ne hemb.symm
  have hL0 : L0 = -(X 0 ^ 2 + C (1 : ℂ) * X 1 ^ 2) := by simp [L0]
  have hL1 : L1 = -(X 0 ^ 2 + C (2 : ℂ) * X 1 ^ 2) := by simp [L1, map_ofNat]
  have hL2 : L2 = -(X 0 ^ 2 + C (3 : ℂ) * X 1 ^ 2) := by simp [L2, map_ofNat]
  have hodd : ∀ a : F1Var, Polynomial.rootMultiplicity a (embA P) = 1 → False := by
    intro a ha1
    have hrm := congr_arg (Polynomial.rootMultiplicity a) hemb
    rw [sq, sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hp_emb_ne hp_emb_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hq_emb_ne hq_emb_ne) hP_emb_ne),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hq_emb_ne hq_emb_ne), ha1] at hrm
    omega
  have hP_emb : embA P =
      embA (if c0 then L0 else 1) * embA (if c1 then L1 else 1) * embA (if c2 then L2 else 1) := by
    simp only [P, map_mul]
  have hne0 : embA (if c0 then L0 else 1) ≠ 0 := by
    cases c0
    · simp
    · exact fun h0 => L0_ne_zero (embA_injective (by rw [map_zero]; exact h0))
  have hne1 : embA (if c1 then L1 else 1) ≠ 0 := by
    cases c1
    · simp
    · exact fun h0 => L1_ne_zero (embA_injective (by rw [map_zero]; exact h0))
  have hne2 : embA (if c2 then L2 else 1) ≠ 0 := by
    cases c2
    · simp
    · exact fun h0 => L2_ne_zero (embA_injective (by rw [map_zero]; exact h0))
  have hrm_one : ∀ a : F1Var, Polynomial.rootMultiplicity a (1 : Polynomial F1Var) = 0 :=
    fun a => Polynomial.rootMultiplicity_eq_zero (by simp)
  cases c0
  · cases c1
    · cases c2
      · simp at h
      · obtain ⟨a, ha_sq, ha_rm⟩ := rootMultiplicity_quad_self (m := 3) (by norm_num)
        apply hodd a
        rw [hP_emb, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hne0 hne1) hne2),
          Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hne1)]
        simp only [Bool.false_eq_true, ↓reduceIte, map_one, hrm_one, zero_add]
        rw [hL2, embA_Lm, ha_rm]
    · obtain ⟨a, ha_sq, ha_rm⟩ := rootMultiplicity_quad_self (m := 2) (by norm_num)
      apply hodd a
      rw [hP_emb, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hne0 hne1) hne2),
        Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hne1)]
      simp only [Bool.false_eq_true, ↓reduceIte, map_one, hrm_one, zero_add]
      rw [hL1, embA_Lm, ha_rm]
      cases c2
      · simp [hrm_one]
      · simp only [↓reduceIte, hL2, embA_Lm]
        rw [rootMultiplicity_quad_other (m := 2) (m' := 3) (by norm_num) ha_sq]
  · obtain ⟨a, ha_sq, ha_rm⟩ := rootMultiplicity_quad_self (m := 1) (by norm_num)
    apply hodd a
    rw [hP_emb, Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hne0 hne1) hne2),
      Polynomial.rootMultiplicity_mul (mul_ne_zero hne0 hne1)]
    simp only [↓reduceIte]
    rw [hL0, embA_Lm, ha_rm]
    have hrm1 : Polynomial.rootMultiplicity a (embA (if c1 then L1 else 1)) = 0 := by
      cases c1
      · simp [hrm_one]
      · simp only [↓reduceIte, hL1, embA_Lm]
        exact rootMultiplicity_quad_other (m := 1) (m' := 2) (by norm_num) ha_sq
    have hrm2 : Polynomial.rootMultiplicity a (embA (if c2 then L2 else 1)) = 0 := by
      cases c2
      · simp [hrm_one]
      · simp only [↓reduceIte, hL2, embA_Lm]
        exact rootMultiplicity_quad_other (m := 1) (m' := 3) (by norm_num) ha_sq
    omega

lemma two_ne_zero_K2Var : (2 : K2Var) ≠ 0 := by
  intro h
  have h2a : (2 : A2Var) = 0 :=
    IsFractionRing.injective A2Var K2Var (by rw [map_ofNat, map_zero]; exact h)
  have h2c : (2 : ℂ) = 0 := by
    simpa [map_ofNat] using congr_arg (eval 0) h2a
  norm_num at h2c

noncomputable instance instFieldK1 : Field K1 :=
  QuadExt.toField (by simpa using not_isSquare_prod_K true false false rfl)

lemma two_ne_zero_K1 : (2 : K1) ≠ 0 := by
  intro h
  have h2of : (2 : K1) = QuadExt.of (2 : K2Var) := (map_ofNat (QuadExt.ofHom (d := l0)) 2).symm
  rw [h2of] at h
  exact two_ne_zero_K2Var (congr_arg QuadExt.re h)

noncomputable instance instFieldK2 : Field K2 :=
  QuadExt.toField (QuadExt.not_isSquare_of two_ne_zero_K2Var
    (by simpa using not_isSquare_prod_K false true false rfl)
    (by simpa using not_isSquare_prod_K true true false rfl))

noncomputable instance instFieldK3 : Field K3 :=
  QuadExt.toField (QuadExt.not_isSquare_of two_ne_zero_K1
    (QuadExt.not_isSquare_of two_ne_zero_K2Var
      (by simpa using not_isSquare_prod_K false false true rfl)
      (by simpa using not_isSquare_prod_K true false true rfl))
    (fun x hx => by
      have hmul : (QuadExt.of l1 : K1) * QuadExt.of l2 = QuadExt.of (l1 * l2) := by
        apply QuadExt.ext <;> simp
      have hx' : x ^ 2 = QuadExt.of (l1 * l2) := hx.trans hmul
      exact QuadExt.not_isSquare_of two_ne_zero_K2Var
        (by simpa using not_isSquare_prod_K false true true rfl)
        (by simpa [mul_assoc] using not_isSquare_prod_K true true true rfl) x hx'))

noncomputable def incl1 : A1 →+* K1 := QuadExt.map (algebraMap A2Var K2Var) rfl
noncomputable def incl2 : A2 →+* K2 :=
  QuadExt.map incl1 (QuadExt.ext rfl (map_zero _))
noncomputable def incl3 : A3 →+* K3 :=
  QuadExt.map incl2 (QuadExt.ext (QuadExt.ext rfl (map_zero _)) (QuadExt.ext (map_zero _) (map_zero _)))

lemma incl3_injective : Function.Injective incl3 :=
  QuadExt.map_injective _ _ (QuadExt.map_injective _ _
    (QuadExt.map_injective _ _ (IsFractionRing.injective A2Var K2Var)))

/-! ### Normal form algebra map ψ : Forms →ₐ[ℂ] A3 and lift : A3 →ₗ[ℂ] Forms -/

noncomputable def g0 : A3 := QuadExt.of (QuadExt.of QuadExt.gen)
noncomputable def g1 : A3 := QuadExt.of QuadExt.gen
noncomputable def g2 : A3 := QuadExt.gen
noncomputable def g3 : A3 := QuadExt.of (QuadExt.of (QuadExt.of (X 0)))
noncomputable def g4 : A3 := QuadExt.of (QuadExt.of (QuadExt.of (X 1)))

noncomputable def ψ : Forms →ₐ[ℂ] A3 :=
  MvPolynomial.aeval ![g0, g1, g2, g3, g4]

lemma ψ_X0 : ψ (X 0) = g0 := by simp [ψ]
lemma ψ_X1 : ψ (X 1) = g1 := by simp [ψ]
lemma ψ_X2 : ψ (X 2) = g2 := by simp [ψ]
lemma ψ_X3 : ψ (X 3) = g3 := by simp [ψ]
lemma ψ_X4 : ψ (X 4) = g4 := by simp [ψ]

lemma A3_ext {x y : A3}
    (h1 : x.re.re.re = y.re.re.re) (h2 : x.re.re.im = y.re.re.im)
    (h3 : x.re.im.re = y.re.im.re) (h4 : x.re.im.im = y.re.im.im)
    (h5 : x.im.re.re = y.im.re.re) (h6 : x.im.re.im = y.im.re.im)
    (h7 : x.im.im.re = y.im.im.re) (h8 : x.im.im.im = y.im.im.im) : x = y := by
  apply QuadExt.ext <;> apply QuadExt.ext <;> apply QuadExt.ext <;> assumption

noncomputable def embed2 : A2Var →ₐ[ℂ] Forms :=
  MvPolynomial.aeval ![X (3 : Fin 5), X (4 : Fin 5)]

noncomputable def coordsFun (a : A3) (b : Bool × Bool × Bool) : A2Var :=
  let a2 := if b.2.2 then a.im else a.re
  let a1 := if b.2.1 then a2.im else a2.re
  if b.1 then a1.im else a1.re

noncomputable def coordsInv (f : Bool × Bool × Bool → A2Var) : A3 :=
  ⟨⟨⟨f (false, false, false), f (true, false, false)⟩,
    ⟨f (false, true, false), f (true, true, false)⟩⟩,
   ⟨⟨f (false, false, true), f (true, false, true)⟩,
    ⟨f (false, true, true), f (true, true, true)⟩⟩⟩

noncomputable def coords : A3 ≃ₗ[ℂ] (Bool × Bool × Bool → A2Var) where
  toFun := coordsFun
  map_add' x y := by ext ⟨b0, b1, b2⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl
  map_smul' c x := by ext ⟨b0, b1, b2⟩; cases b0 <;> cases b1 <;> cases b2 <;> simp [coordsFun]
  invFun := coordsInv
  left_inv x := by apply A3_ext <;> rfl
  right_inv f := by ext ⟨b0, b1, b2⟩; cases b0 <;> cases b1 <;> cases b2 <;> rfl

noncomputable def monB (b : Bool × Bool × Bool) : Forms :=
  (if b.1 then X 0 else 1) * (if b.2.1 then X 1 else 1) * (if b.2.2 then X 2 else 1)

noncomputable def lift : A3 →ₗ[ℂ] Forms where
  toFun a := ∑ b : Bool × Bool × Bool, embed2 (coords a b) * monB b
  map_add' x y := by
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [map_smul, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

lemma ψ_embed2 (p : A2Var) : ψ (embed2 p) = QuadExt.of (QuadExt.of (QuadExt.of p)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [embed2, aeval_C, AlgHom.commutes]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    apply A3_ext <;> simp
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    fin_cases i
    · have h0 : ψ (embed2 (X 0)) = g3 := by simp [embed2, ψ_X3]
      change QuadExt.of (QuadExt.of (QuadExt.of p)) * ψ (embed2 (X 0)) =
        QuadExt.of (QuadExt.of (QuadExt.of (p * X 0)))
      rw [h0]
      apply A3_ext <;> simp [g3]
    · have h1 : ψ (embed2 (X 1)) = g4 := by simp [embed2, ψ_X4]
      change QuadExt.of (QuadExt.of (QuadExt.of p)) * ψ (embed2 (X 1)) =
        QuadExt.of (QuadExt.of (QuadExt.of (p * X 1)))
      rw [h1]
      apply A3_ext <;> simp [g4]

lemma ψ_lift (a : A3) : ψ (lift a) = a := by
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, ψ_embed2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, monB, Bool.false_eq_true, ↓reduceIte,
    map_mul, map_one, ψ_X0, ψ_X1, ψ_X2, g0, g1, g2]
  apply A3_ext <;> simp [coords, coordsFun]

lemma sub_lift_ψ_mem_span (f : Forms) :
    f - lift (ψ f) ∈ Ideal.span ({Q0, Q1, Q2} : Set Forms) := by
  set I := Ideal.span ({Q0, Q1, Q2} : Set Forms)
  have hQ0 : Q0 ∈ I := Ideal.subset_span (by simp)
  have hQ1 : Q1 ∈ I := Ideal.subset_span (by simp)
  have hQ2 : Q2 ∈ I := Ideal.subset_span (by simp)
  have hX0sq : X (0 : Fin 5) ^ 2 - embed2 L0 ∈ I := by
    have : X (0 : Fin 5) ^ 2 - embed2 L0 = Q0 := by simp [Q0, embed2, L0]; ring
    rw [this]; exact hQ0
  have hX1sq : X (1 : Fin 5) ^ 2 - embed2 L1 ∈ I := by
    have : X (1 : Fin 5) ^ 2 - embed2 L1 = Q1 := by simp [Q1, embed2, L1, map_ofNat]; ring
    rw [this]; exact hQ1
  have hX2sq : X (2 : Fin 5) ^ 2 - embed2 L2 ∈ I := by
    have : X (2 : Fin 5) ^ 2 - embed2 L2 = Q2 := by simp [Q2, embed2, L2, map_ofNat]; ring
    rw [this]; exact hQ2
  have hmul_lift : ∀ (a : A3) (i : Fin 5), lift a * X i - lift (a * ψ (X i)) ∈ I := by
    intro a i
    fin_cases i
    · change lift a * X 0 - lift (a * ψ (X 0)) ∈ I
      have : lift a * X 0 - lift (a * ψ (X 0)) =
        (embed2 (coords a (true, false, false)) +
         embed2 (coords a (true, true, false)) * X 1 +
         embed2 (coords a (true, false, true)) * X 2 +
         embed2 (coords a (true, true, true)) * X 1 * X 2) * (X 0 ^ 2 - embed2 L0) := by
        simp [lift, Fintype.sum_prod_type, monB, ψ_X0, g0, coords, coordsFun]
        ring
      rw [this]
      exact Ideal.mul_mem_left I _ hX0sq
    · change lift a * X 1 - lift (a * ψ (X 1)) ∈ I
      have : lift a * X 1 - lift (a * ψ (X 1)) =
        (embed2 (coords a (false, true, false)) +
         embed2 (coords a (true, true, false)) * X 0 +
         embed2 (coords a (false, true, true)) * X 2 +
         embed2 (coords a (true, true, true)) * X 0 * X 2) * (X 1 ^ 2 - embed2 L1) := by
        simp [lift, Fintype.sum_prod_type, monB, ψ_X1, g1, coords, coordsFun]
        ring
      rw [this]
      exact Ideal.mul_mem_left I _ hX1sq
    · change lift a * X 2 - lift (a * ψ (X 2)) ∈ I
      have : lift a * X 2 - lift (a * ψ (X 2)) =
        (embed2 (coords a (false, false, true)) +
         embed2 (coords a (true, false, true)) * X 0 +
         embed2 (coords a (false, true, true)) * X 1 +
         embed2 (coords a (true, true, true)) * X 0 * X 1) * (X 2 ^ 2 - embed2 L2) := by
        simp [lift, Fintype.sum_prod_type, monB, ψ_X2, g2, coords, coordsFun]
        ring
      rw [this]
      exact Ideal.mul_mem_left I _ hX2sq
    · change lift a * X 3 - lift (a * ψ (X 3)) ∈ I
      have : lift a * X 3 - lift (a * ψ (X 3)) = 0 := by
        simp [lift, Fintype.sum_prod_type, monB, ψ_X3, g3, coords, coordsFun,
          embed2]
        ring
      rw [this]; exact I.zero_mem
    · change lift a * X 4 - lift (a * ψ (X 4)) ∈ I
      have : lift a * X 4 - lift (a * ψ (X 4)) = 0 := by
        simp [lift, Fintype.sum_prod_type, monB, ψ_X4, g4, coords, coordsFun,
          embed2]
        ring
      rw [this]; exact I.zero_mem
  induction f using MvPolynomial.induction_on with
  | C c =>
    have : C c - lift (ψ (C c)) = 0 := by
      have hC : ψ (C c) = QuadExt.of (QuadExt.of (QuadExt.of (C c))) := by
        simpa [embed2] using ψ_embed2 (C c)
      rw [hC]
      simp [lift, Fintype.sum_prod_type, monB, coords, coordsFun, embed2]
    rw [this]; exact I.zero_mem
  | add p q hp hq =>
    have : (p + q) - lift (ψ (p + q)) = (p - lift (ψ p)) + (q - lift (ψ q)) := by
      rw [map_add, map_add]; ring
    rw [this]; exact I.add_mem hp hq
  | mul_X p i hp =>
    have : p * X i - lift (ψ (p * X i)) =
        (p - lift (ψ p)) * X i + (lift (ψ p) * X i - lift (ψ p * ψ (X i))) := by
      rw [map_mul]; ring
    rw [this]
    exact I.add_mem (Ideal.mul_mem_right _ I hp) (hmul_lift (ψ p) i)

/-! ### Vanishing ideal equals ker ψ and is prime -/

lemma eval_lift_zero_on_S {a : A3} (h : ∀ x ∈ singularCone F, eval x (lift a) = 0) : a = 0 := by
  have hcoord : ∀ b : Bool × Bool × Bool, coords a b = 0 := by
    intro b
    have hprod : coords a b * L0 * L1 * L2 = 0 := by
      apply MvPolynomial.funext
      intro y
      simp only [map_mul, map_zero]
      by_cases hy0 : eval y L0 = 0
      · simp [hy0]
      by_cases hy1 : eval y L1 = 0
      · simp [hy1]
      by_cases hy2 : eval y L2 = 0
      · simp [hy2]
      obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (eval y L0) (by norm_num : 0 < 2)
      obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_pow_nat_eq (eval y L1) (by norm_num : 0 < 2)
      obtain ⟨r2, hr2⟩ := IsAlgClosed.exists_pow_nat_eq (eval y L2) (by norm_num : 0 < 2)
      have hr0_ne : r0 ≠ 0 := fun h0 => hy0 (by rw [← hr0, h0]; norm_num)
      have hr1_ne : r1 ≠ 0 := fun h0 => hy1 (by rw [← hr1, h0]; norm_num)
      have hr2_ne : r2 ≠ 0 := fun h0 => hy2 (by rw [← hr2, h0]; norm_num)
      let sgn : Bool → ℂ := fun t => if t then -1 else 1
      let pt : Bool × Bool × Bool → Coordinates := fun s =>
        ![sgn s.1 * r0, sgn s.2.1 * r1, sgn s.2.2 * r2, y 0, y 1]
      have hpt_mem : ∀ s, pt s ∈ singularCone F := by
        intro s
        rw [mem_singularCone_iff]
        have hs0 : (sgn s.1) ^ 2 = 1 := by cases s.1 <;> simp [sgn]
        have hs1 : (sgn s.2.1) ^ 2 = 1 := by cases s.2.1 <;> simp [sgn]
        have hs2 : (sgn s.2.2) ^ 2 = 1 := by cases s.2.2 <;> simp [sgn]
        refine ⟨?_, ?_, ?_⟩
        · rw [eval_Q0]
          simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.cons_val_four,
            Matrix.tail_cons, Matrix.head_cons, mul_pow, hs0, one_mul, hr0]
          simp [L0]
        · rw [eval_Q1]
          simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_three,
            Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, mul_pow, hs1, one_mul, hr1]
          simp [L1]
        · rw [eval_Q2]
          simp only [pt, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
            Matrix.tail_cons, Matrix.head_cons, mul_pow, hs2, one_mul, hr2]
          simp [L2]
      let chi : Bool × Bool × Bool → Bool × Bool × Bool → ℂ := fun c s =>
        (if c.1 && s.1 then -1 else 1) *
        (if c.2.1 && s.2.1 then -1 else 1) *
        (if c.2.2 && s.2.2 then -1 else 1)
      have heval_pt : ∀ s, eval (pt s) (lift a) =
          ∑ c : Bool × Bool × Bool, eval y (coords a c) *
            ((if c.1 then r0 else 1) * (if c.2.1 then r1 else 1) * (if c.2.2 then r2 else 1)) *
            chi c s := by
        intro s
        simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul]
        apply Finset.sum_congr rfl
        intro c _
        have hemb : eval (pt s) (embed2 (coords a c)) = eval y (coords a c) := by
          have : (eval (pt s)).comp embed2.toRingHom = eval y := by
            ext i
            · simp [embed2]
            · fin_cases i <;> simp [embed2, pt]
          exact RingHom.congr_fun this (coords a c)
        rw [hemb]
        simp only [monB, map_mul, chi, sgn, pt]
        rcases c with ⟨c0, c1, c2⟩
        rcases s with ⟨s0, s1, s2⟩
        cases c0 <;> cases c1 <;> cases c2 <;> cases s0 <;> cases s1 <;> cases s2 <;>
          simp
      have hsum0 : ∑ s : Bool × Bool × Bool, chi b s * eval (pt s) (lift a) = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        rw [h (pt s) (hpt_mem s), mul_zero]
      have horth : ∀ c : Bool × Bool × Bool,
          (∑ s : Bool × Bool × Bool, chi b s * chi c s) = if c = b then 8 else 0 := by
        intro c
        rcases b with ⟨b0, b1, b2⟩
        rcases c with ⟨c0, c1, c2⟩
        cases b0 <;> cases b1 <;> cases b2 <;> cases c0 <;> cases c1 <;> cases c2 <;>
          simp [chi, Fintype.sum_prod_type] <;> norm_num
      have havg : (8 : ℂ) * (eval y (coords a b) *
          ((if b.1 then r0 else 1) * (if b.2.1 then r1 else 1) * (if b.2.2 then r2 else 1))) = 0 := by
        have hswap : ∑ s : Bool × Bool × Bool, chi b s * eval (pt s) (lift a) =
            ∑ c : Bool × Bool × Bool,
              eval y (coords a c) *
              ((if c.1 then r0 else 1) * (if c.2.1 then r1 else 1) * (if c.2.2 then r2 else 1)) *
              (∑ s : Bool × Bool × Bool, chi b s * chi c s) := by
          simp_rw [heval_pt, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro s _
          ring
        rw [hswap] at hsum0
        simp_rw [horth] at hsum0
        rw [Finset.sum_eq_single b] at hsum0
        · simp only [↓reduceIte] at hsum0
          linear_combination hsum0
        · intro c _ hcb
          simp [hcb]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      have hrb : (if b.1 then r0 else 1) * (if b.2.1 then r1 else 1) * (if b.2.2 then r2 else 1) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
        · cases b.1 <;> simp [hr0_ne]
        · cases b.2.1 <;> simp [hr1_ne]
        · cases b.2.2 <;> simp [hr2_ne]
      have hcb : eval y (coords a b) = 0 := by
        rcases mul_eq_zero.mp havg with h8 | hrest
        · norm_num at h8
        · rcases mul_eq_zero.mp hrest with hval | hrb0
          · exact hval
          · exact (hrb hrb0).elim
      simp [hcb]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · rcases mul_eq_zero.mp h3 with h5 | h6
        · exact h5
        · exact (L0_ne_zero h6).elim
      · exact (L1_ne_zero h4).elim
    · exact (L2_ne_zero h2).elim
  apply coords.injective
  ext b
  simp [hcoord b]

lemma ker_eval_eq_ker_ψ :
    RingHom.ker (evaluationOn (singularCone F)).toRingHom = RingHom.ker ψ.toRingHom := by
  ext f
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmem := sub_lift_ψ_mem_span f
  have hspan_le : Ideal.span ({Q0, Q1, Q2} : Set Forms) ≤
      RingHom.ker (evaluationOn (singularCone F)).toRingHom := by
    rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ext ⟨x, hx⟩
    have hxq := (mem_singularCone_iff x).mp hx
    have hev : evaluationOn (singularCone F) g ⟨x, hx⟩ = eval x g := by
      have : (Pi.evalRingHom (fun _ : singularCone F => ℂ) ⟨x, hx⟩).comp
          (evaluationOn (singularCone F)).toRingHom = eval x := by
        ext i <;> simp [evaluationOn]
      exact RingHom.congr_fun this g
    rw [hev]
    rcases hg with rfl | rfl | rfl
    · exact hxq.1
    · exact hxq.2.1
    · exact hxq.2.2
  have hdiff : evaluationOn (singularCone F) (f - lift (ψ f)) = 0 := hspan_le hmem
  have heq : evaluationOn (singularCone F) f = evaluationOn (singularCone F) (lift (ψ f)) := by
    exact sub_eq_zero.mp (by simpa [map_sub] using hdiff)
  constructor
  · intro hf
    rw [hf] at heq
    apply eval_lift_zero_on_S
    intro x hx
    have hev : evaluationOn (singularCone F) (lift (ψ f)) ⟨x, hx⟩ = eval x (lift (ψ f)) := by
      have : (Pi.evalRingHom (fun _ : singularCone F => ℂ) ⟨x, hx⟩).comp
          (evaluationOn (singularCone F)).toRingHom = eval x := by
        ext i <;> simp [evaluationOn]
      exact RingHom.congr_fun this (lift (ψ f))
    rw [← hev, ← heq]
    rfl
  · intro hf
    rw [heq, hf, map_zero, map_zero]

lemma ker_eval_isPrime : (RingHom.ker (evaluationOn (singularCone F)).toRingHom).IsPrime := by
  rw [ker_eval_eq_ker_ψ]
  have hker : RingHom.ker ψ.toRingHom = RingHom.ker (incl3.comp ψ.toRingHom) := by
    ext f
    simp only [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro h; rw [h, map_zero]
      rfl
    · intro h; exact incl3_injective (by rw [map_zero]; exact h)
  rw [hker]
  exact RingHom.ker_isPrime (incl3.comp ψ.toRingHom)

/-! ### Hilbert function computation -/

def weight (b : Bool × Bool × Bool) : ℕ :=
  (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) + (if b.2.2 then 1 else 0)

lemma embed2_isHomogeneous {p : A2Var} {k : ℕ} (hp : p.IsHomogeneous k) :
    (embed2 p).IsHomogeneous k := by
  rw [as_sum p, map_sum]
  apply IsHomogeneous.sum
  intro d hd
  have hdm : d 0 + d 1 = k := by
    have hdeg := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
  have hmon : monomial d (coeff d p) = C (coeff d p) * X 0 ^ d 0 * X 1 ^ d 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_two, mul_assoc]
  rw [hmon, map_mul, map_mul, map_pow, map_pow]
  have hC : (embed2 (C (coeff d p))).IsHomogeneous 0 := by
    simp [embed2, isHomogeneous_C]
  have h0 : (embed2 (X 0) ^ d 0).IsHomogeneous (d 0) := by
    simpa [embed2] using (isHomogeneous_X ℂ (3 : Fin 5)).pow (d 0)
  have h1 : (embed2 (X 1) ^ d 1).IsHomogeneous (d 1) := by
    simpa [embed2] using (isHomogeneous_X ℂ (4 : Fin 5)).pow (d 1)
  simpa [zero_add, hdm] using (hC.mul h0).mul h1

lemma monB_isHomogeneous (b : Bool × Bool × Bool) : (monB b).IsHomogeneous (weight b) := by
  rcases b with ⟨b0, b1, b2⟩
  unfold monB weight
  have h0 : (if b0 then (X 0 : Forms) else 1).IsHomogeneous (if b0 then 1 else 0) := by
    cases b0 <;> simp [isHomogeneous_one, isHomogeneous_X]
  have h1 : (if b1 then (X 1 : Forms) else 1).IsHomogeneous (if b1 then 1 else 0) := by
    cases b1 <;> simp [isHomogeneous_one, isHomogeneous_X]
  have h2 : (if b2 then (X 2 : Forms) else 1).IsHomogeneous (if b2 then 1 else 0) := by
    cases b2 <;> simp [isHomogeneous_one, isHomogeneous_X]
  exact (h0.mul h1).mul h2

lemma L0_hom : L0.IsHomogeneous 2 := by
  unfold L0
  have h0 : (X (0 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have h1 : (X (1 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow 2
  exact (h0.add h1).neg

lemma L1_hom : L1.IsHomogeneous 2 := by
  unfold L1
  have h0 : (X (0 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have h1 : (2 * X (1 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    have h1' : (X (1 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow 2
    have h2 : (C (2 : ℂ) : A2Var).IsHomogeneous 0 := isHomogeneous_C (Fin 2) (2 : ℂ)
    simpa [zero_add, map_ofNat] using h2.mul h1'
  exact (h0.add h1).neg

lemma L2_hom : L2.IsHomogeneous 2 := by
  unfold L2
  have h0 : (X (0 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have h1 : (3 * X (1 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
    have h1' : (X (1 : Fin 2) ^ 2 : A2Var).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow 2
    have h3 : (C (3 : ℂ) : A2Var).IsHomogeneous 0 := isHomogeneous_C (Fin 2) (3 : ℂ)
    simpa [zero_add, map_ofNat] using h3.mul h1'
  exact (h0.add h1).neg

lemma coords_ψ_embed2_mul_monB (p : A2Var) (a b : Bool × Bool × Bool) :
    coords (ψ (embed2 p * monB a)) b = if b = a then p else 0 := by
  have hlift : lift (coords.symm (fun x => if x = a then p else 0)) = embed2 p * monB a := by
    simp only [lift, LinearMap.coe_mk, AddHom.coe_mk, coords.apply_symm_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [← hlift, ψ_lift, coords.apply_symm_apply]

lemma ψ_monomial_hom (d : Fin 5 →₀ ℕ) (c : ℂ) (m : ℕ) (hd : ∑ i, d i = m)
    (b : Bool × Bool × Bool) :
    (coords (ψ (monomial d c)) b).IsHomogeneous (m - weight b) := by
  have hmon : monomial d c =
      C c * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2 * X 3 ^ d 3 * X 4 ^ d 4 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [Fin.prod_univ_five, mul_assoc]
  have hψ : ψ (monomial d c) =
      ψ (C c) * g0 ^ d 0 * g1 ^ d 1 * g2 ^ d 2 * g3 ^ d 3 * g4 ^ d 4 := by
    rw [hmon]
    simp only [map_mul, map_pow, ψ_X0, ψ_X1, ψ_X2, ψ_X3, ψ_X4]
  have hg0_sq : g0 ^ 2 = ψ (embed2 L0) := by
    rw [ψ_embed2]; apply A3_ext <;> simp [g0, sq]
  have hg1_sq : g1 ^ 2 = ψ (embed2 L1) := by
    rw [ψ_embed2]; apply A3_ext <;> simp [g1, sq]
  have hg2_sq : g2 ^ 2 = ψ (embed2 L2) := by
    rw [ψ_embed2]; apply A3_ext <;> simp [g2, sq]
  have hpow_split : ∀ (g : A3) (L : A2Var) (n : ℕ), g ^ 2 = ψ (embed2 L) →
      g ^ n = ψ (embed2 (L ^ (n / 2))) * (if n % 2 != 0 then g else 1) := by
    intro g L n hsq
    have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, hsq, ← map_pow, ← map_pow]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]
    · simp [h1]
  have hp0 := hpow_split g0 L0 (d 0) hg0_sq
  have hp1 := hpow_split g1 L1 (d 1) hg1_sq
  have hp2 := hpow_split g2 L2 (d 2) hg2_sq
  have hg3 : g3 ^ d 3 = ψ (embed2 (X 0 ^ d 3)) := by
    simp [embed2, ψ_X3]
  have hg4 : g4 ^ d 4 = ψ (embed2 (X 1 ^ d 4)) := by
    simp [embed2, ψ_X4]
  have hC : ψ (C c) = ψ (embed2 (C c)) := by simp [embed2]
  let a : Bool × Bool × Bool := (d 0 % 2 != 0, d 1 % 2 != 0, d 2 % 2 != 0)
  let base : A2Var :=
    C c * L0 ^ (d 0 / 2) * L1 ^ (d 1 / 2) * L2 ^ (d 2 / 2) * X 0 ^ d 3 * X 1 ^ d 4
  have hψ_eq : ψ (monomial d c) = ψ (embed2 base * monB a) := by
    rw [hψ, hC, hp0, hp1, hp2, hg3, hg4]
    have hm0 : ψ (if a.1 then X 0 else 1) = if a.1 then g0 else 1 := by
      cases a.1 <;> simp [ψ_X0]
    have hm1 : ψ (if a.2.1 then X 1 else 1) = if a.2.1 then g1 else 1 := by
      cases a.2.1 <;> simp [ψ_X1]
    have hm2 : ψ (if a.2.2 then X 2 else 1) = if a.2.2 then g2 else 1 := by
      cases a.2.2 <;> simp [ψ_X2]
    have hmonB : ψ (monB a) =
        (if d 0 % 2 != 0 then g0 else 1) *
        (if d 1 % 2 != 0 then g1 else 1) *
        (if d 2 % 2 != 0 then g2 else 1) := by
      simp only [monB, map_mul, hm0, hm1, hm2, a]
    rw [map_mul, hmonB]
    simp only [base, map_mul]
    ac_rfl
  rw [hψ_eq, coords_ψ_embed2_mul_monB]
  split_ifs with hba
  · subst hba
    have hd_sum : d 0 + d 1 + d 2 + d 3 + d 4 = m := by
      simpa [Fin.sum_univ_five] using hd
    have hwa : weight a = d 0 % 2 + d 1 % 2 + d 2 % 2 := by
      simp only [weight, a]
      have h0 : (if (d 0 % 2 != 0) = true then 1 else 0) = d 0 % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (d 0) with h | h <;> simp [h]
      have h1 : (if (d 1 % 2 != 0) = true then 1 else 0) = d 1 % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (d 1) with h | h <;> simp [h]
      have h2 : (if (d 2 % 2 != 0) = true then 1 else 0) = d 2 % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (d 2) with h | h <;> simp [h]
      rw [h0, h1, h2]
    have hdeg_eq : 2 * (d 0 / 2) + 2 * (d 1 / 2) + 2 * (d 2 / 2) + d 3 + d 4 = m - weight a := by
      omega
    have hdeg_base : base.IsHomogeneous
        (2 * (d 0 / 2) + 2 * (d 1 / 2) + 2 * (d 2 / 2) + d 3 + d 4) := by
      have h0 := isHomogeneous_C (Fin 2) c
      have h1 := L0_hom.pow (d 0 / 2)
      have h2 := L1_hom.pow (d 1 / 2)
      have h3 := L2_hom.pow (d 2 / 2)
      have h4 := (isHomogeneous_X ℂ (0 : Fin 2)).pow (d 3)
      have h5 := (isHomogeneous_X ℂ (1 : Fin 2)).pow (d 4)
      simpa [base, zero_add, one_mul, add_assoc] using ((((h0.mul h1).mul h2).mul h3).mul h4).mul h5
    rwa [← hdeg_eq]
  · exact isHomogeneous_zero _ _ _

lemma ψ_homogeneous {f : Forms} {m : ℕ} (hf : f.IsHomogeneous m) (b : Bool × Bool × Bool) :
    (coords (ψ f) b).IsHomogeneous (m - weight b) := by
  have hsum : f = ∑ d ∈ f.support, monomial d (coeff d f) := as_sum f
  rw [hsum, map_sum, map_sum, Finset.sum_apply]
  apply IsHomogeneous.sum
  intro d hd
  have hdm : ∑ i, d i = m := by
    have hdeg := hf (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
  exact ψ_monomial_hom d (coeff d f) m hdm b

lemma lift_homogeneous {a : A3} {m : ℕ} (hm : 3 ≤ m)
    (ha : ∀ b : Bool × Bool × Bool, (coords a b).IsHomogeneous (m - weight b)) :
    (lift a).IsHomogeneous m := by
  simp only [lift, LinearMap.coe_mk, AddHom.coe_mk]
  apply IsHomogeneous.sum
  intro b _
  have hw : weight b ≤ 3 := by
    rcases b with ⟨b0, b1, b2⟩; cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hmul := (embed2_isHomogeneous (ha b)).mul (monB_isHomogeneous b)
  rwa [Nat.sub_add_cancel (hw.trans hm)] at hmul

noncomputable def homogeneousSubmoduleFin2Equiv (k : ℕ) :
    (Fin (k + 1) → ℂ) ≃ₗ[ℂ] MvPolynomial.homogeneousSubmodule (Fin 2) ℂ k where
  toFun c :=
    ⟨∑ i : Fin (k + 1), C (c i) * X 0 ^ (i : ℕ) * X 1 ^ (k - (i : ℕ)), by
      rw [mem_homogeneousSubmodule]
      apply IsHomogeneous.sum
      intro i _
      have hC := isHomogeneous_C (Fin 2) (c i)
      have h0 : (X (0 : Fin 2) ^ (i : ℕ) : A2Var).IsHomogeneous (i : ℕ) := by
        simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow (i : ℕ)
      have h1 : (X (1 : Fin 2) ^ (k - (i : ℕ)) : A2Var).IsHomogeneous (k - (i : ℕ)) := by
        simpa using (isHomogeneous_X ℂ (1 : Fin 2)).pow (k - (i : ℕ))
      have hmul := (hC.mul h0).mul h1
      have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.2
      simpa [zero_add, Nat.add_sub_of_le hi] using hmul⟩
  map_add' c1 c2 := by
    ext; simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext; simp [smul_eq_C_mul, mul_assoc, Finset.mul_sum]
  invFun p i := p.1.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ)))
  left_inv c := by
    ext j
    simp only [coeff_sum]
    have hterm : ∀ i : Fin (k + 1),
        coeff (Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (k - (j : ℕ)))
          (C (c i) * X (0 : Fin 2) ^ (i : ℕ) * X (1 : Fin 2) ^ (k - (i : ℕ))) =
        if i = j then c i else 0 := by
      intro i
      have hmon : (C (c i) * X (0 : Fin 2) ^ (i : ℕ) * X (1 : Fin 2) ^ (k - (i : ℕ)) : A2Var) =
          monomial (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ))) (c i) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_two, mul_assoc]
      rw [hmon, coeff_monomial]
      have hiff : (Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (k - (i : ℕ)) =
          Finsupp.single 0 (j : ℕ) + Finsupp.single 1 (k - (j : ℕ))) ↔ i = j := by
        constructor
        · intro h1
          have h0 := DFunLike.congr_fun h1 0
          simp at h0
          exact Fin.ext h0
        · rintro rfl; rfl
      simp only [hiff]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  right_inv p := by
    ext d
    simp only [coeff_sum]
    have hterm : ∀ i : Fin (k + 1),
        coeff d (C (coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ))) p.1) *
          X (0 : Fin 2) ^ (i : ℕ) * X (1 : Fin 2) ^ (k - (i : ℕ))) =
        if Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ)) = d
        then coeff d p.1 else 0 := by
      intro i
      have hmon : (C (coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ))) p.1) *
          X (0 : Fin 2) ^ (i : ℕ) * X (1 : Fin 2) ^ (k - (i : ℕ)) : A2Var) =
          monomial (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ)))
            (coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (k - (i : ℕ))) p.1) := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_two, mul_assoc]
      rw [hmon, coeff_monomial]
      split_ifs with h
      · rw [h]
      · rfl
    simp_rw [hterm]
    by_cases hpd : coeff d p.1 = 0
    · simp [hpd]
    · have hdeg : d 0 + d 1 = k := by
        have hhom := (mem_homogeneousSubmodule _ _).mp p.2 hpd
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hhom
      have hd0 : d 0 < k + 1 := by omega
      have huniq : ∀ i : Fin (k + 1),
          (Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single 1 (k - (i : ℕ)) = d) ↔
          i = ⟨d 0, hd0⟩ := by
        intro i
        constructor
        · intro h
          have h0 := DFunLike.congr_fun h 0
          simp at h0
          exact Fin.ext h0
        · rintro rfl
          ext j; fin_cases j <;> (simp; try omega)
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma finite_homogeneousSubmodule_fin2 (k : ℕ) :
    Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ k) :=
  Module.Finite.equiv (homogeneousSubmoduleFin2Equiv k)

lemma finrank_homogeneousSubmodule_fin2 (k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ k) = k + 1 := by
  rw [← (homogeneousSubmoduleFin2Equiv k).finrank_eq, Module.finrank_fin_fun]

lemma hilbertFunction_eq (m : ℕ) (hm : 3 ≤ m) :
    hilbertFunction (singularCone F) m + 5 = 8 * m + 1 := by
  let T1 := (evaluationOn (singularCone F)).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m).subtype
  let T2 := ψ.toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m).subtype
  have hker : LinearMap.ker T1 = LinearMap.ker T2 := by
    ext ⟨f, hf⟩
    simp only [T1, T2, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply]
    have := SetLike.ext_iff.mp ker_eval_eq_ker_ψ f
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using this
  have hrange_eq : Module.finrank ℂ (LinearMap.range T1) = Module.finrank ℂ (LinearMap.range T2) := by
    have e1 := T1.quotKerEquivRange
    have e2 := T2.quotKerEquivRange
    have e3 : (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m ⧸ LinearMap.ker T1) ≃ₗ[ℂ]
        (MvPolynomial.homogeneousSubmodule (Fin 5) ℂ m ⧸ LinearMap.ker T2) :=
      Submodule.quotEquivOfEq _ _ hker
    exact (e1.symm.trans (e3.trans e2)).finrank_eq
  change Module.finrank ℂ (LinearMap.range T1) + 5 = 8 * m + 1
  rw [hrange_eq]
  let e : LinearMap.range T2 ≃ₗ[ℂ]
      (∀ b : Bool × Bool × Bool, MvPolynomial.homogeneousSubmodule (Fin 2) ℂ (m - weight b)) :=
    { toFun := fun x b =>
        ⟨coords x.1 b, by
          rcases x.2 with ⟨⟨f, hf⟩, hfx⟩
          rw [← hfx]
          exact ψ_homogeneous hf b⟩
      map_add' := fun x y => by ext b; simp
      map_smul' := fun c x => by ext b; simp
      invFun := fun g =>
        ⟨coords.symm (fun b => (g b).1), by
          refine ⟨⟨lift (coords.symm (fun b => (g b).1)), ?_⟩, ?_⟩
          · rw [mem_homogeneousSubmodule]
            apply lift_homogeneous hm
            intro b
            rw [coords.apply_symm_apply]
            exact (mem_homogeneousSubmodule _ _).mp (g b).2
          · simp [T2, ψ_lift]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun g => by ext b; simp }
  have : ∀ b : Bool × Bool × Bool,
      Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ (m - weight b)) :=
    fun b => finite_homogeneousSubmodule_fin2 (m - weight b)
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_homogeneousSubmodule_fin2]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, Bool.false_eq_true, ↓reduceIte]
  omega

lemma hessian_rank_eq_three (x : Coordinates) (hx : x ∈ singularCone F) (hne : x ≠ 0) :
    (hessianAt F x).rank = 3 := by
  have hH := hessianAt_eq_smul_mul x hx
  have hle : (hessianAt F x).rank ≤ 3 := by
    have h8 : (8 : ℂ) ∈ nonZeroDivisors ℂ := mem_nonZeroDivisors_of_ne_zero (by norm_num)
    rw [hH, Matrix.rank_smul_of_mem_nonZeroDivisors _ h8]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_height (jacM x))
  have hge : 3 ≤ (hessianAt F x).rank := by
    have hsub : ∀ f : Fin 3 → Fin 5, ((jacM x).submatrix id f).det ≠ 0 →
        3 ≤ (hessianAt F x).rank := by
      intro f hdet
      let N : Matrix (Fin 3) (Fin 3) ℂ := (jacM x).submatrix id f
      have hsubeq : (hessianAt F x).submatrix f f = (8 : ℂ) • (N.transpose * N) := by
        rw [hH]
        ext a b
        simp [N, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, smul_eq_mul]
      have hdetH : ((hessianAt F x).submatrix f f).det ≠ 0 := by
        rw [hsubeq, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
        simp only [Fintype.card_fin]
        exact mul_ne_zero (by norm_num) (mul_ne_zero hdet hdet)
      have hrank : ((hessianAt F x).submatrix f f).rank = 3 := by
        simpa using Matrix.rank_of_det_ne_zero hdetH
      calc 3 = ((hessianAt F x).submatrix f f).rank := hrank.symm
        _ ≤ (hessianAt F x).rank := Matrix.rank_submatrix_le _ _ _
    rcases (mem_singularCone_iff x).mp hx with ⟨hq0, hq1, hq2⟩
    rw [eval_Q0] at hq0
    rw [eval_Q1] at hq1
    rw [eval_Q2] at hq2
    by_cases h0 : x 0 = 0
    · have h34 : x 3 ≠ 0 ∧ x 4 ≠ 0 := by
        by_contra h
        push Not at h
        by_cases h3 : x 3 = 0
        · have h4 : x 4 = 0 := by
            have : x 4 ^ 2 = 0 := by linear_combination hq0 - h0 * x 0 - h3 * x 3
            exact sq_eq_zero_iff.mp this
          have h1 : x 1 = 0 :=
            sq_eq_zero_iff.mp (by linear_combination hq1 - h3 * x 3 - 2 * h4 * x 4)
          have h2 : x 2 = 0 :=
            sq_eq_zero_iff.mp (by linear_combination hq2 - h3 * x 3 - 3 * h4 * x 4)
          apply hne; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]
        · have h4 := h h3
          have : x 3 ^ 2 = 0 := by linear_combination hq0 - h0 * x 0 - h4 * x 4
          exact h3 (sq_eq_zero_iff.mp this)
      have h1 : x 1 ≠ 0 := by
        intro h1
        have : x 4 ^ 2 = 0 := by linear_combination hq1 - hq0 - h1 * x 1 + h0 * x 0
        exact h34.2 (sq_eq_zero_iff.mp this)
      have h2 : x 2 ≠ 0 := by
        intro h2
        have : 2 * x 4 ^ 2 = 0 := by linear_combination hq2 - hq0 - h2 * x 2 + h0 * x 0
        exact h34.2 (sq_eq_zero_iff.mp (by linear_combination this / 2))
      apply hsub ![1, 2, 3]
      have hdet_eq : ((jacM x).submatrix id ![1, 2, 3]).det = x 1 * x 2 * x 3 := by
        rw [Matrix.det_fin_three]
        simp [jacM]
        ring
      rw [hdet_eq]
      exact mul_ne_zero (mul_ne_zero h1 h2) h34.1
    · by_cases h1 : x 1 = 0
      · have h34 : x 3 ≠ 0 ∧ x 4 ≠ 0 := by
          by_contra h
          push Not at h
          by_cases h3 : x 3 = 0
          · have h4 : x 4 = 0 := by
              have : 2 * x 4 ^ 2 = 0 := by linear_combination hq1 - h1 * x 1 - h3 * x 3
              exact sq_eq_zero_iff.mp (by linear_combination this / 2)
            have h0' : x 0 = 0 :=
              sq_eq_zero_iff.mp (by linear_combination hq0 - h3 * x 3 - h4 * x 4)
            exact h0 h0'
          · have h4 := h h3
            have : x 3 ^ 2 = 0 := by linear_combination hq1 - h1 * x 1 - 2 * h4 * x 4
            exact h3 (sq_eq_zero_iff.mp this)
        have h2 : x 2 ≠ 0 := by
          intro h2
          have : x 4 ^ 2 = 0 := by linear_combination hq2 - hq1 - h2 * x 2 + h1 * x 1
          exact h34.2 (sq_eq_zero_iff.mp this)
        apply hsub ![0, 2, 3]
        have hdet_eq : ((jacM x).submatrix id ![0, 2, 3]).det = -(x 0 * x 2 * x 3) := by
          rw [Matrix.det_fin_three]
          simp [jacM]
          ring
        rw [hdet_eq]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h0 h2) h34.1)
      · by_cases h2 : x 2 = 0
        · have h3 : x 3 ≠ 0 := by
            intro h3
            have h4 : x 4 = 0 := by
              have : 3 * x 4 ^ 2 = 0 := by linear_combination hq2 - h2 * x 2 - h3 * x 3
              exact sq_eq_zero_iff.mp (by linear_combination this / 3)
            have h0' : x 0 = 0 :=
              sq_eq_zero_iff.mp (by linear_combination hq0 - h3 * x 3 - h4 * x 4)
            exact h0 h0'
          apply hsub ![0, 1, 3]
          have hdet_eq : ((jacM x).submatrix id ![0, 1, 3]).det = x 0 * x 1 * x 3 := by
            rw [Matrix.det_fin_three]
            simp [jacM]
          rw [hdet_eq]
          exact mul_ne_zero (mul_ne_zero h0 h1) h3
        · apply hsub ![0, 1, 2]
          have hdet_eq : ((jacM x).submatrix id ![0, 1, 2]).det = x 0 * x 1 * x 2 := by
            rw [Matrix.det_fin_three]
            simp [jacM]
          rw [hdet_eq]
          exact mul_ne_zero (mul_ne_zero h0 h1) h2
  exact le_antisymm hle hge

end OMA.P_mo_324627

theorem OMA.solution : type_of% @OMA.S_mo_324627.main := by
  refine ⟨4, OMA.P_mo_324627.F, Or.inr rfl, OMA.P_mo_324627.F_hom,
    OMA.P_mo_324627.F_irreducible, OMA.P_mo_324627.ker_eval_isPrime,
    OMA.P_mo_324627.hessian_rank_eq_three, 8, 5, 3, by decide, by decide,
    OMA.P_mo_324627.hilbertFunction_eq⟩
