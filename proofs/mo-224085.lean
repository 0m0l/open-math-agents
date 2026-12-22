import OMAStatements.S_mo_224085

namespace OMA.X_mo_224085

open MvPolynomial

lemma key (u w : MvPolynomial (Fin 2) ℚ) (c d : ℚ) (q : MvPolynomial (Fin 2) ℚ) :
    ∃ k₁ k₂ : MvPolynomial (Fin 2) ℚ,
      bind₁ ![u + C c, w + C d] q = C (eval ![c, d] q) + u * k₁ + w * k₂ := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a₁, a₂, ha⟩ := hp
    obtain ⟨b₁, b₂, hb⟩ := hq
    refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
    rw [map_add, ha, hb, eval_add, C_add]; ring
  | mul_X p i hp =>
    obtain ⟨a₁, a₂, ha⟩ := hp
    rw [map_mul, bind₁_X_right, ha, eval_mul, eval_X, C_mul]
    fin_cases i
    · refine ⟨a₁ * (u + C c) + C (eval ![c, d] p), a₂ * (u + C c), ?_⟩
      simp; ring
    · refine ⟨a₁ * (w + C d), a₂ * (w + C d) + C (eval ![c, d] p), ?_⟩
      simp; ring

lemma eval_line (P v : Fin 2 → ℚ) (t : ℚ) (F : MvPolynomial (Fin 2) ℚ) :
    Polynomial.eval t (OMA.S_mo_224085.line P v F) = eval (fun i => P i + v i * t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [OMA.S_mo_224085.line]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, eval_X]
    simp [OMA.S_mo_224085.line]

end OMA.X_mo_224085

open OMA.X_mo_224085 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_224085.main := by
  intro p q r s a b c d M f g T
  refine ⟨fun hf => ?_, fun P v hdeg => ?_⟩
  · by_contra hno
    push Not at hno
    have hconst : ∀ Q : Fin 2 → ℚ, eval Q f = eval 0 f := by
      intro Q
      have h0 := hno 0 Q
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
      have e1 := eval_line 0 Q 1 f
      have e0 := eval_line 0 Q 0 f
      rw [hC, Polynomial.eval_C] at e1 e0
      simp only [Pi.zero_apply, zero_add, mul_one, mul_zero] at e1 e0
      have : (fun i => Q i) = Q := rfl
      rw [this] at e1
      have h00 : (fun _ : Fin 2 => (0 : ℚ)) = 0 := rfl
      rw [h00] at e0
      rw [← e1, ← e0]
    have hfC : f = C (eval 0 f) := by
      apply MvPolynomial.funext; intro Q
      rw [hconst Q, eval_C]
    rw [hfC, totalDegree_C] at hf
    exact lt_irrefl 0 hf
  · set line := OMA.S_mo_224085.line P v
    obtain ⟨k₁, k₂, hk⟩ := key (r * f) (s * f) c d g
    have hg : eval ![c, d] g = 0 := by simp [g]
    have hT : T = C M + f * (r * k₁ + s * k₂) := by
      simp only [T, hk, hg, C_0, zero_add]; ring
    have hφ : line f ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    have hlT : line T = Polynomial.C M + line f * line (r * k₁ + s * k₂) := by
      rw [hT, map_add, map_mul]; simp [line, OMA.S_mo_224085.line]
    rw [hlT]
    set φ := line f
    set x := (Polynomial.C M + φ * line (r * k₁ + s * k₂)) % φ
    have hdvd : φ ∣ x - Polynomial.C M := by
      have h := EuclideanDomain.mod_add_div (Polynomial.C M + φ * line (r * k₁ + s * k₂)) φ
      refine ⟨line (r * k₁ + s * k₂) - (Polynomial.C M + φ * line (r * k₁ + s * k₂)) / φ, ?_⟩
      have : x = Polynomial.C M + φ * line (r * k₁ + s * k₂) -
          φ * ((Polynomial.C M + φ * line (r * k₁ + s * k₂)) / φ) := by
        simp only [x]; linear_combination h
      rw [this]; ring
    have hdx : x.degree < φ.degree := Polynomial.degree_mod_lt _ hφ
    have hdC : (Polynomial.C M).degree < φ.degree := by
      calc (Polynomial.C M).degree ≤ 0 := Polynomial.degree_C_le
        _ < φ.degree := by
          rw [Polynomial.degree_eq_natDegree hφ]; exact_mod_cast hdeg
    have hlt : (x - Polynomial.C M).degree < φ.degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdx hdC)
    have := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hlt
    exact (sub_eq_zero.mp this).symm
