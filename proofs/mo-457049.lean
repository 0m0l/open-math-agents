import OMAStatements.S_mo_457049

namespace OMA.P_mo_457049

open OMA.S_mo_457049

private instance instDecAdm {Obj : Type*} (R : Obj → Obj → Obj → Prop)
    [∀ a b c, Decidable (R a b c)] (a b c d e f : Obj) : Decidable (Admissible R a b c d e f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private def e0 : EvenObj 2 := ⟨0, by decide⟩
private def e2 : EvenObj 2 := ⟨2, by decide⟩

private lemma evenObj2_cases (x : EvenObj 2) : x = e0 ∨ x = e2 := by
  rcases x with ⟨⟨v, hv⟩, h2⟩
  interval_cases v <;> [exact Or.inl rfl; (simp at h2); exact Or.inr rfl]

private lemma sum_evenObj2 (φ : EvenObj 2 → ℂ) : (∑ f : EvenObj 2, φ f) = φ e0 + φ e2 := by
  let e : Bool ≃ EvenObj 2 :=
    { toFun := fun b => if b then e0 else e2, invFun := fun x => decide (x = e0),
      left_inv := fun b => by cases b <;> decide,
      right_inv := fun x => by rcases evenObj2_cases x with rfl | rfl <;> decide }
  rw [← Fintype.sum_equiv e (fun b => φ (e b)) φ (fun _ => rfl)]; simp [e]

private def vecSol (s : ℂ) (hs : s ^ 2 = 1) : FSol (EvenObj 2) (N_even 2) (evenZero 2) where
  F a b c d e f :=
    if Admissible (N_even 2) a b c d e f then (if a = e2 ∧ b = e2 ∧ c = e2 then s else 1) else 0
  vanish _ _ _ _ _ _ h := if_neg h
  nonzero _ _ _ _ _ _ h := by
    rw [if_pos h]; split_ifs
    · intro h0; rw [h0] at hs; norm_num at hs
    · exact one_ne_zero
  unit_norm a b c d e f h hu := by
    rw [if_pos h, if_neg]
    rintro ⟨rfl, rfl, rfl⟩; rcases hu with h0 | h0 | h0 <;> exact absurd h0 (by decide)
  pentagon a b c d e h m k g ha hb hc hd he hf hg := by
    rw [sum_evenObj2]
    rcases evenObj2_cases a with rfl | rfl <;> rcases evenObj2_cases b with rfl | rfl <;>
      rcases evenObj2_cases e with rfl | rfl <;> first | exact absurd ha (by decide) |
      (rcases evenObj2_cases c with rfl | rfl <;> rcases evenObj2_cases h with rfl | rfl <;>
        first | exact absurd hb (by decide) |
        (rcases evenObj2_cases d with rfl | rfl <;> rcases evenObj2_cases m with rfl | rfl <;>
          first | exact absurd hc (by decide) |
          (rcases evenObj2_cases k with rfl | rfl <;>
            first | exact absurd hd (by decide) | exact absurd he (by decide) |
            (rcases evenObj2_cases g with rfl | rfl <;>
              first | exact absurd hf (by decide) | exact absurd hg (by decide) |
              (simp only [Admissible, N_even, N, e0, e2, Fin.val_zero, Fin.val_two,
                Subtype.mk.injEq, Fin.reduceEq]; norm_num; try linear_combination hs)))))
  inv a b c d := by
    refine ⟨fun _ _ => if a = e2 ∧ b = e2 ∧ c = e2 then s⁻¹ else 1, fun e₁ e₂ h1 h2 h3 h4 => ?_⟩
    have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; norm_num at hs
    rw [sum_evenObj2]
    rcases evenObj2_cases a with rfl | rfl <;> rcases evenObj2_cases b with rfl | rfl <;>
      rcases evenObj2_cases e₁ with rfl | rfl <;> first | exact absurd h1 (by decide) |
      (rcases evenObj2_cases c with rfl | rfl <;> rcases evenObj2_cases d with rfl | rfl <;>
        first | exact absurd h2 (by decide) |
        (rcases evenObj2_cases e₂ with rfl | rfl <;>
          first | exact absurd h3 (by decide) | exact absurd h4 (by decide) |
          (simp only [Admissible, N_even, N, e0, e2, Fin.val_zero, Fin.val_two,
            Subtype.mk.injEq, Fin.reduceEq]; norm_num; try (rw [mul_inv_cancel₀ hs0]))))

private lemma even2_F222_eq {C₁ C₂ : FSol (EvenObj 2) (N_even 2) (evenZero 2)}
    (heq : FusionEquiv (N_even 2) C₁ C₂) :
    C₂.F e2 e2 e2 e2 e0 e0 = C₁.F e2 e2 e2 e2 e0 e0 := by
  rcases heq with ⟨σ, g, hσu, _, hg0, hF⟩
  have hσ0 : σ e0 = e0 := hσu
  have hσ2 : σ e2 = e2 := by
    rcases evenObj2_cases (σ e2) with h0 | h2
    · exact absurd (σ.injective (h0.trans hσ0.symm)) (by decide)
    · exact h2
  have had2 : Admissible (N_even 2) e2 e0 e2 e0 e2 e2 := by decide
  have h1 := hF _ _ _ _ _ _ (by decide : Admissible (N_even 2) e2 e2 e2 e2 e0 e0)
  have h2 := hF _ _ _ _ _ _ had2
  simp only [hσ0, hσ2] at h1 h2
  rw [C₁.unit_norm _ _ _ _ _ _ had2 (Or.inr (Or.inl rfl)),
    C₂.unit_norm _ _ _ _ _ _ had2 (Or.inr (Or.inl rfl)), one_mul, one_mul] at h2
  have hg_220 : g e2 e2 e0 ≠ 0 := hg0 _ _ _ (by decide)
  have hg_202 : g e2 e0 e2 ≠ 0 := hg0 _ _ _ (by decide)
  have hge : g e2 e0 e2 = g e0 e2 e2 := mul_right_cancel₀ hg_220 h2
  rw [← hge] at h1
  have hmul : (C₂.F e2 e2 e2 e2 e0 e0 - C₁.F e2 e2 e2 e2 e0 e0) * (g e2 e2 e0 * g e2 e0 e2) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with hsub | h0
  · linear_combination hsub
  · exact absurd h0 (mul_ne_zero hg_220 hg_202)

private lemma su2_2_F222 (D : FSol (Fin 3) (N 2) 0) : D.F 2 2 2 2 0 0 = 1 := by
  have hp := D.pentagon 1 2 2 2 1 1 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_neg (by decide),
    D.unit_norm 1 0 2 1 1 2 (by decide) (Or.inr (Or.inl rfl)),
    D.unit_norm 1 2 0 1 1 2 (by decide) (Or.inr (Or.inr rfl))] at hp
  exact mul_left_cancel₀ (D.nonzero 1 2 2 1 1 0 (by decide)) (by linear_combination hp)

private lemma fsol_even2_eq (C₁ C₂ : FSol (EvenObj 2) (N_even 2) (evenZero 2))
    (hF : C₁.F = C₂.F) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only at hF; subst hF; rfl

private lemma psu2_2_card :
    Nat.card (Quotient (fusionSetoid (EvenObj 2) (N_even 2) (evenZero 2))) = 2 := by
  let vp := vecSol 1 (by norm_num)
  let vn := vecSol (-1) (by norm_num)
  have hclass : ∀ C : FSol (EvenObj 2) (N_even 2) (evenZero 2), C = vp ∨ C = vn := by
    intro C
    have hp := C.pentagon e2 e2 e2 e2 e0 e2 e0 e0 e2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [sum_evenObj2, if_pos (by decide), if_neg (by decide), add_zero,
      C.unit_norm e2 e0 e2 e0 e2 e2 (by decide) (Or.inr (Or.inl rfl)),
      C.unit_norm e0 e2 e2 e0 e2 e0 (by decide) (Or.inl rfl),
      C.unit_norm e2 e2 e0 e0 e0 e2 (by decide) (Or.inr (Or.inr rfl))] at hp
    have hsq : C.F e2 e2 e2 e2 e0 e0 = 1 ∨ C.F e2 e2 e2 e2 e0 e0 = -1 := by
      have : (C.F e2 e2 e2 e2 e0 e0 - 1) * (C.F e2 e2 e2 e2 e0 e0 + 1) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linear_combination h1
    have hfun : ∀ (s : ℂ) (hs : s ^ 2 = 1), C.F e2 e2 e2 e2 e0 e0 = s → C = vecSol s hs := by
      intro s hs hval
      refine fsol_even2_eq C (vecSol s hs) ?_
      funext a b c d e f
      by_cases had : Admissible (N_even 2) a b c d e f
      · by_cases hu : a = evenZero 2 ∨ b = evenZero 2 ∨ c = evenZero 2
        · exact (C.unit_norm _ _ _ _ _ _ had hu).trans ((vecSol s hs).unit_norm _ _ _ _ _ _ had hu).symm
        · rcases evenObj2_cases a with rfl | rfl <;> rcases evenObj2_cases b with rfl | rfl <;>
            rcases evenObj2_cases c with rfl | rfl <;>
            try (exfalso; apply hu; decide)
          rcases evenObj2_cases d with rfl | rfl <;> rcases evenObj2_cases e with rfl | rfl <;>
            rcases evenObj2_cases f with rfl | rfl <;>
            first | exact absurd had (by decide) |
              (rw [hval]; simp only [vecSol, if_pos had, if_true, and_self])
      · exact (C.vanish _ _ _ _ _ _ had).trans ((vecSol s hs).vanish _ _ _ _ _ _ had).symm
    rcases hsq with hs | hs
    · exact Or.inl (hfun 1 (by norm_num) hs)
    · exact Or.inr (hfun (-1) (by norm_num) hs)
  let f : Bool → Quotient (fusionSetoid (EvenObj 2) (N_even 2) (evenZero 2)) :=
    fun b => Quotient.mk _ (if b then vp else vn)
  have hbij : Function.Bijective f := by
    refine ⟨fun b₁ b₂ hb => ?_, fun q => ?_⟩
    · cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hb ⊢
      · have := even2_F222_eq (Quotient.exact hb)
        simp only [vp, vn, vecSol, if_pos (show Admissible (N_even 2) e2 e2 e2 e2 e0 e0 by decide)] at this
        norm_num at this
      · have := even2_F222_eq (Quotient.exact hb)
        simp only [vp, vn, vecSol, if_pos (show Admissible (N_even 2) e2 e2 e2 e2 e0 e0 by decide)] at this
        norm_num at this
    · induction q using Quotient.ind with
      | _ C => rcases hclass C with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij)]; simp

private def canonF (x : ℂ) (a b c d e f : Fin 3) : ℂ :=
  if a = 1 ∧ b = 1 ∧ c = 1 then (if e = 2 ∧ f = 2 then -x else x)
  else if (a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1) then -1
  else 1

private lemma su2_2_canon (D : FSol (Fin 3) (N 2) 0) :
    2 * (D.F 1 1 1 1 0 0) ^ 2 = 1 ∧
    ∃ g : Fin 3 → Fin 3 → Fin 3 → ℂ, (∀ a b c, N 2 a b c → g a b c ≠ 0) ∧
      ∀ a b c d e f, Admissible (N 2) a b c d e f →
        canonF (D.F 1 1 1 1 0 0) a b c d e f * g a b e * g e c d =
          D.F a b c d e f * g b c f * g a f d := by
  have hu := D.unit_norm
  have h1222 : D.F 2 2 2 2 0 0 = 1 := su2_2_F222 D
  have h1122 : D.F 1 1 2 2 0 1 * D.F 1 1 2 0 2 1 * D.F 1 2 2 1 1 0 = 1 := by
    have hp := D.pentagon 1 1 2 2 0 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide),
      hu 0 2 2 0 2 0 (by decide) (Or.inl rfl), hu 1 1 0 0 0 1 (by decide) (Or.inr (Or.inr rfl))] at hp
    linear_combination hp
  have h1221_0 : D.F 1 2 2 1 1 0 * D.F 2 2 1 1 0 1 = D.F 1 2 1 0 1 1 ^ 2 := by
    have hp := D.pentagon 1 2 2 1 1 1 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_neg (by decide),
      hu 1 0 1 0 1 1 (by decide) (Or.inr (Or.inl rfl))] at hp
    linear_combination hp
  have h1112 : D.F 1 1 1 1 0 0 * D.F 1 1 2 2 0 1 = D.F 1 1 1 1 0 2 := by
    have hp := D.pentagon 1 1 1 2 0 1 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_neg (by decide),
      hu 1 0 2 1 1 2 (by decide) (Or.inr (Or.inl rfl)), hu 0 1 2 1 1 1 (by decide) (Or.inl rfl)] at hp
    linear_combination hp
  have h1121_0 : D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 0 * D.F 1 2 1 0 1 1 = D.F 1 1 1 1 0 0 := by
    have hp := D.pentagon 1 1 2 1 0 2 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide),
      hu 0 2 1 1 2 1 (by decide) (Or.inl rfl)] at hp
    linear_combination hp
  have h1121_2 : D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 2 * D.F 1 2 1 2 1 1 = D.F 1 1 1 1 0 2 := by
    have hp := D.pentagon 1 1 2 1 0 2 1 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide),
      hu 0 2 1 1 2 1 (by decide) (Or.inl rfl)] at hp
    linear_combination hp
  have h1111_0 : D.F 1 1 1 1 0 0 ^ 2 + D.F 1 1 1 1 0 2 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 2 0 = 1 := by
    have hp := D.pentagon 1 1 1 1 0 1 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_pos (by decide),
      hu 1 0 1 0 1 1 (by decide) (Or.inr (Or.inl rfl)), hu 0 1 1 0 1 0 (by decide) (Or.inl rfl),
      hu 1 1 0 0 0 1 (by decide) (Or.inr (Or.inr rfl))] at hp
    linear_combination hp
  have h1212 : D.F 1 2 1 0 1 1 * D.F 1 1 2 2 0 1 * D.F 2 1 2 1 1 1 = D.F 1 1 2 2 0 1 * D.F 1 2 1 2 1 1 := by
    have hp := D.pentagon 1 2 1 2 1 0 2 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide)] at hp
    linear_combination hp
  have h2121 : D.F 2 1 2 1 1 1 * D.F 2 1 1 0 1 2 * D.F 1 2 1 2 1 1 = D.F 1 2 1 0 1 1 * D.F 2 1 1 0 1 2 := by
    have hp := D.pentagon 2 1 2 1 1 1 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide)] at hp
    linear_combination hp
  have hnz_02 : D.F 1 1 1 1 0 2 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have hnz_1122 : D.F 1 1 2 2 0 1 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have hnz_1210 : D.F 1 2 1 0 1 1 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have hnz_122 : D.F 1 2 2 1 1 0 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have hnz_1120 : D.F 1 1 2 0 2 1 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have hnz_2110 : D.F 2 1 1 0 1 2 ≠ 0 := D.nonzero _ _ _ _ _ _ (by decide)
  have h121_mul : D.F 1 2 1 0 1 1 * D.F 2 1 2 1 1 1 = D.F 1 2 1 2 1 1 :=
    mul_left_cancel₀ hnz_1122 (by linear_combination h1212)
  have h212_sq : D.F 2 1 2 1 1 1 ^ 2 = 1 := by
    have h1 : D.F 1 2 1 0 1 1 * D.F 2 1 2 1 1 1 ^ 2 = D.F 1 2 1 0 1 1 := by
      apply mul_right_cancel₀ hnz_2110
      calc D.F 1 2 1 0 1 1 * D.F 2 1 2 1 1 1 ^ 2 * D.F 2 1 1 0 1 2
          = D.F 2 1 2 1 1 1 * D.F 2 1 1 0 1 2 * (D.F 1 2 1 0 1 1 * D.F 2 1 2 1 1 1) := by ring
        _ = D.F 2 1 2 1 1 1 * D.F 2 1 1 0 1 2 * D.F 1 2 1 2 1 1 := by rw [h121_mul]
        _ = D.F 1 2 1 0 1 1 * D.F 2 1 1 0 1 2 := h2121
    exact mul_left_cancel₀ hnz_1210 (by linear_combination h1)
  have hdet : D.F 1 1 1 1 0 0 * D.F 1 1 1 1 2 2 - D.F 1 1 1 1 0 2 * D.F 1 1 1 1 2 0 ≠ 0 := by
    obtain ⟨G, hG⟩ := D.inv 1 1 1 1
    have h02 := hG 0 2 (by decide) (by decide) (by decide) (by decide)
    have h22 := hG 2 2 (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_pos (by decide)] at h02 h22
    simp only [Fin.reduceEq, ↓reduceIte, add_zero] at h02 h22
    intro hzero
    have hc : (D.F 1 1 1 1 0 0 * D.F 1 1 1 1 2 2 - D.F 1 1 1 1 0 2 * D.F 1 1 1 1 2 0) * G 2 2 =
        -D.F 1 1 1 1 2 0 * 0 + D.F 1 1 1 1 0 0 * 1 := by
      calc (D.F 1 1 1 1 0 0 * D.F 1 1 1 1 2 2 - D.F 1 1 1 1 0 2 * D.F 1 1 1 1 2 0) * G 2 2
          = D.F 1 1 1 1 0 0 * (D.F 1 1 1 1 2 0 * G 0 2 + D.F 1 1 1 1 2 2 * G 2 2) -
            D.F 1 1 1 1 2 0 * (D.F 1 1 1 1 0 0 * G 0 2 + D.F 1 1 1 1 0 2 * G 2 2) := by ring
        _ = D.F 1 1 1 1 0 0 * 1 - D.F 1 1 1 1 2 0 * 0 := by rw [h02, h22]
        _ = -D.F 1 1 1 1 2 0 * 0 + D.F 1 1 1 1 0 0 * 1 := by ring
    rw [hzero, zero_mul] at hc
    exact D.nonzero 1 1 1 1 0 0 (by decide) (by linear_combination -hc)
  have h212 : D.F 2 1 2 1 1 1 = -1 := by
    have hfac : (D.F 2 1 2 1 1 1 - 1) * (D.F 2 1 2 1 1 1 + 1) = 0 := by linear_combination h212_sq
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exfalso; apply hdet
      have h212_1 : D.F 2 1 2 1 1 1 = 1 := by linear_combination h1
      have h121_eq : D.F 1 2 1 2 1 1 = D.F 1 2 1 0 1 1 := by
        linear_combination h121_mul.symm + D.F 1 2 1 0 1 1 * h212_1
      apply mul_right_cancel₀ (mul_ne_zero hnz_1122 (D.nonzero 1 2 1 2 1 1 (by decide)))
      calc (D.F 1 1 1 1 0 0 * D.F 1 1 1 1 2 2 - D.F 1 1 1 1 0 2 * D.F 1 1 1 1 2 0) *
            (D.F 1 1 2 2 0 1 * D.F 1 2 1 2 1 1)
          = D.F 1 1 1 1 0 0 * (D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 2 * D.F 1 2 1 2 1 1) -
            D.F 1 1 1 1 0 2 * (D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 0 * D.F 1 2 1 0 1 1) := by rw [← h121_eq]; ring
        _ = D.F 1 1 1 1 0 0 * D.F 1 1 1 1 0 2 - D.F 1 1 1 1 0 2 * D.F 1 1 1 1 0 0 := by rw [h1121_2, h1121_0]
        _ = 0 * (D.F 1 1 2 2 0 1 * D.F 1 2 1 2 1 1) := by ring
    · linear_combination h1
  have h121_neg : D.F 1 2 1 2 1 1 = -D.F 1 2 1 0 1 1 := by
    linear_combination h121_mul.symm + D.F 1 2 1 0 1 1 * h212
  have h2f00 : 2 * (D.F 1 1 1 1 0 0) ^ 2 = 1 := by
    have hprod : D.F 1 1 1 1 0 2 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 2 0 = D.F 1 1 1 1 0 0 ^ 2 := by
      apply mul_right_cancel₀ hnz_1122
      calc D.F 1 1 1 1 0 2 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 2 0 * D.F 1 1 2 2 0 1
          = (D.F 1 1 1 1 0 0 * D.F 1 1 2 2 0 1) * (D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 0 * D.F 1 2 1 0 1 1) := by rw [h1112]; ring
        _ = D.F 1 1 1 1 0 0 ^ 2 * D.F 1 1 2 2 0 1 := by rw [h1121_0]; ring
    linear_combination h1111_0 - hprod
  have h1111_e2 : D.F 1 1 1 1 2 0 * D.F 1 1 1 1 0 2 +
      D.F 1 1 1 1 2 2 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 2 2 = D.F 2 1 1 0 1 2 * D.F 1 1 2 0 2 1 := by
    have hp := D.pentagon 1 1 1 1 2 1 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_pos (by decide), if_neg (by decide), if_pos (by decide),
      hu 1 0 1 0 1 1 (by decide) (Or.inr (Or.inl rfl))] at hp
    linear_combination hp
  have h211_0 : D.F 2 1 1 0 1 2 * D.F 1 2 1 0 1 1 = D.F 1 1 2 2 0 1 * D.F 1 2 2 1 1 0 := by
    have hmul : (D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1) ^ 2 * (D.F 2 1 1 0 1 2 * D.F 1 1 2 0 2 1) =
        D.F 1 1 2 2 0 1 ^ 2 * D.F 1 2 1 0 1 1 := by
      rw [← h1111_e2]
      calc (D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1) ^ 2 *
            (D.F 1 1 1 1 2 0 * D.F 1 1 1 1 0 2 + D.F 1 1 1 1 2 2 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 2 2)
          = D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1 * (D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 0 * D.F 1 2 1 0 1 1) *
              D.F 1 1 1 1 0 2 +
            D.F 1 2 1 0 1 1 * (- (D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 2 * D.F 1 2 1 2 1 1)) ^ 2 := by
              rw [h121_neg]; ring
        _ = D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1 * D.F 1 1 1 1 0 0 * (D.F 1 1 1 1 0 0 * D.F 1 1 2 2 0 1) +
            D.F 1 2 1 0 1 1 * (D.F 1 1 1 1 0 0 * D.F 1 1 2 2 0 1) ^ 2 := by
              rw [h1121_0, h1121_2, ← h1112]; ring
        _ = D.F 1 1 2 2 0 1 ^ 2 * D.F 1 2 1 0 1 1 * (2 * D.F 1 1 1 1 0 0 ^ 2) := by ring
        _ = D.F 1 1 2 2 0 1 ^ 2 * D.F 1 2 1 0 1 1 := by rw [h2f00, mul_one]
    have hmul2 : D.F 2 1 1 0 1 2 * D.F 1 2 1 0 1 1 * D.F 1 1 2 0 2 1 = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 hnz_1122) (mul_left_cancel₀ hnz_1210 (by linear_combination hmul))
    apply mul_right_cancel₀ hnz_1120
    calc D.F 2 1 1 0 1 2 * D.F 1 2 1 0 1 1 * D.F 1 1 2 0 2 1 = 1 := hmul2
      _ = D.F 1 1 2 2 0 1 * D.F 1 2 2 1 1 0 * D.F 1 1 2 0 2 1 := by linear_combination -h1122
  have h211_2 : D.F 2 2 1 1 0 1 * D.F 2 1 1 0 1 2 * D.F 2 1 1 2 1 0 = 1 := by
    have hp := D.pentagon 2 2 1 1 0 1 0 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [Fin.sum_univ_three, if_neg (by decide), if_pos (by decide), if_neg (by decide),
      hu 0 1 1 0 1 0 (by decide) (Or.inl rfl), hu 2 2 0 0 0 2 (by decide) (Or.inr (Or.inr rfl))] at hp
    linear_combination hp
  let g : Fin 3 → Fin 3 → Fin 3 → ℂ := fun a b c =>
    if a = 1 ∧ b = 2 ∧ c = 1 then D.F 1 2 1 0 1 1
    else if a = 2 ∧ b = 2 ∧ c = 0 then D.F 1 2 1 0 1 1 ^ 2 / D.F 1 2 2 1 1 0
    else if a = 1 ∧ b = 1 ∧ c = 2 then (D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1)⁻¹
    else 1
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h0l : ∀ x y : Fin 3, N 2 0 x y → x = y := by decide
  have h0r : ∀ x y : Fin 3, N 2 x 0 y → x = y := by decide
  have hg0l : ∀ x y : Fin 3, g 0 x y = 1 := fun x y => by
    dsimp only [g]; rw [if_neg (fun h => h01 h.1), if_neg (fun h => h02 h.1), if_neg (fun h => h01 h.1)]
  have hg0m : ∀ x y : Fin 3, g x 0 y = 1 := fun x y => by
    dsimp only [g]; rw [if_neg (fun h => h02 h.2.1), if_neg (fun h => h02 h.2.1), if_neg (fun h => h01 h.2.1)]
  refine ⟨h2f00, g, fun a b c _ => ?_, fun a b c d e f had => ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> (
      dsimp only [g]
      try (rw [if_pos (by decide)]; exact hnz_1210)
      try (rw [if_neg (by decide), if_pos (by decide)]; exact div_ne_zero (pow_ne_zero 2 hnz_1210) hnz_122)
      try (rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact inv_ne_zero (mul_ne_zero hnz_1122 hnz_1210))
      try (rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact one_ne_zero))
  · by_cases hunit : a = 0 ∨ b = 0 ∨ c = 0
    · have hne1 : ¬ (a = 1 ∧ b = 1 ∧ c = 1) := by rintro ⟨rfl, rfl, rfl⟩; simp at hunit
      have hne2 : ¬ ((a = 1 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 1)) := by
        rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> simp at hunit
      rw [hu _ _ _ _ _ _ had hunit, canonF, if_neg hne1, if_neg hne2]
      simp only [one_mul]
      rcases hunit with rfl | rfl | rfl
      · rcases h0l b e had.1 with rfl; rcases h0l f d had.2.2.2 with rfl
        rw [hg0l, hg0l, one_mul, mul_one]
      · rcases h0r a e had.1 with rfl; rcases h0l c f had.2.2.1 with rfl
        rw [hg0m, hg0l]
      · rcases h0r e d had.2.1 with rfl; rcases h0r b f had.2.2.1 with rfl
        rw [hg0m, hg0m, mul_one, one_mul]
    · push Not at hunit
      rcases hunit with ⟨ha0, hb0, hc0⟩
      have h12 : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
      have h012 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      have h22' : D.F 1 1 1 1 0 0 = -(D.F 1 1 1 1 2 2 * D.F 1 2 1 0 1 1) := by
        apply mul_right_cancel₀ hnz_1122
        calc D.F 1 1 1 1 0 0 * D.F 1 1 2 2 0 1 = D.F 1 1 1 1 0 2 := h1112
          _ = D.F 1 1 2 2 0 1 * D.F 1 1 1 1 2 2 * D.F 1 2 1 2 1 1 := h1121_2.symm
          _ = -(D.F 1 1 1 1 2 2 * D.F 1 2 1 0 1 1) * D.F 1 1 2 2 0 1 := by rw [h121_neg]; ring
      have h211 : D.F 2 1 1 2 1 0 * D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1 = 1 := by
        apply mul_right_cancel₀ (D.nonzero 2 2 1 1 0 1 (by decide))
        apply mul_right_cancel₀ (D.nonzero 2 1 1 0 1 2 (by decide))
        calc D.F 2 1 1 2 1 0 * D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1 * D.F 2 2 1 1 0 1 * D.F 2 1 1 0 1 2
            = (D.F 2 2 1 1 0 1 * D.F 2 1 1 0 1 2 * D.F 2 1 1 2 1 0) * (D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1) := by ring
          _ = D.F 1 1 2 2 0 1 * D.F 1 2 1 0 1 1 := by rw [h211_2, one_mul]
          _ = D.F 1 1 2 2 0 1 * D.F 1 2 2 1 1 0 * D.F 2 2 1 1 0 1 / D.F 1 2 1 0 1 1 := by field_simp; rw [h1221_0]
          _ = (D.F 2 1 1 0 1 2 * D.F 1 2 1 0 1 1) * D.F 2 2 1 1 0 1 / D.F 1 2 1 0 1 1 := by rw [h211_0]
          _ = D.F 2 2 1 1 0 1 * D.F 2 1 1 0 1 2 := by field_simp
          _ = 1 * D.F 2 2 1 1 0 1 * D.F 2 1 1 0 1 2 := by ring
      rcases h12 a ha0 with rfl | rfl <;>
        rcases h12 b hb0 with rfl | rfl <;>
        rcases h12 c hc0 with rfl | rfl <;>
        rcases h012 e with rfl | rfl | rfl <;> (try exact absurd had.1 (by decide)) <;>
        rcases h012 f with rfl | rfl | rfl <;> (try exact absurd had.2.2.1 (by decide)) <;>
        rcases h012 d with rfl | rfl | rfl <;> (try exact absurd had (by decide)) <;>
        (dsimp only [canonF, g];
         simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two];
         norm_num)
      all_goals first
        | rfl
        | (field_simp; done)
        | (rw [← h1112]; field_simp; done)
        | (rw [← h1121_0]; field_simp; (try ring); done)
        | (rw [h22']; field_simp; done)
        | (field_simp; linear_combination -h1122)
        | (rw [h121_neg]; field_simp; done)
        | (field_simp; (try ring); done)
        | (field_simp; linear_combination -h211_0)
        | (rw [h212]; field_simp; done)
        | (field_simp; linear_combination -h1221_0)
        | (rw [h1222]; field_simp; done)
        | (field_simp; linear_combination -h211)

private lemma su2_2_same_canon {D₁ D₂ : FSol (Fin 3) (N 2) 0}
    (heq : D₁.F 1 1 1 1 0 0 = D₂.F 1 1 1 1 0 0) : FusionEquiv (N 2) D₁ D₂ := by
  obtain ⟨_, g₁, hg1, hF1⟩ := su2_2_canon D₁
  obtain ⟨_, g₂, hg2, hF2⟩ := su2_2_canon D₂
  refine ⟨Equiv.refl _, fun a b c => g₁ a b c / g₂ a b c, rfl, fun _ _ _ => Iff.rfl,
    fun a b c h => div_ne_zero (hg1 a b c h) (hg2 a b c h), fun a b c d e f had => ?_⟩
  have h1 := hF1 a b c d e f had; have h2 := hF2 a b c d e f had; rw [← heq] at h2
  have hg2_1 := hg2 a b e had.1; have hg2_2 := hg2 e c d had.2.1
  have hg2_3 := hg2 b c f had.2.2.1; have hg2_4 := hg2 a f d had.2.2.2
  simp only [Equiv.refl_apply]; field_simp
  linear_combination -(g₁ a b e * g₁ e c d) * h2 + (g₂ a b e * g₂ e c d) * h1

private lemma su2_2_card_le :
    Nat.card (Quotient (fusionSetoid (Fin 3) (N 2) 0)) ≤ 2 := by
  classical
  by_cases hne : Nonempty (Quotient (fusionSetoid (Fin 3) (N 2) 0))
  · obtain ⟨q₀⟩ := hne
    let sPos : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let sNeg : ℂ := -((1 / Real.sqrt 2 : ℝ) : ℂ)
    let pick (s : ℂ) : Quotient (fusionSetoid (Fin 3) (N 2) 0) :=
      if h : ∃ D : FSol (Fin 3) (N 2) 0, D.F 1 1 1 1 0 0 = s then Quotient.mk _ h.choose else q₀
    let f : Bool → Quotient (fusionSetoid (Fin 3) (N 2) 0) := fun b => if b then pick sPos else pick sNeg
    have hsurj : Function.Surjective f := fun q => by
      induction q using Quotient.ind with
      | _ D =>
        have h2 := (su2_2_canon D).1
        have hs2 : 2 * sPos ^ 2 = 1 := by
          simp only [sPos]; norm_cast; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hsq : D.F 1 1 1 1 0 0 = sPos ∨ D.F 1 1 1 1 0 0 = sNeg := by
          have hmul : (D.F 1 1 1 1 0 0 - sPos) * (D.F 1 1 1 1 0 0 + sPos) = 0 := by
            linear_combination (h2 - hs2) / 2
          rcases mul_eq_zero.mp hmul with h1 | h1
          · left; linear_combination h1
          · right; simp only [sNeg]; linear_combination h1
        rcases hsq with hsp | hsn
        · refine ⟨true, ?_⟩
          have hex : ∃ D' : FSol (Fin 3) (N 2) 0, D'.F 1 1 1 1 0 0 = sPos := ⟨D, hsp⟩
          simp only [f, ↓reduceIte, pick, dif_pos hex]
          exact @Quotient.sound _ (fusionSetoid (Fin 3) (N 2) 0) _ _
            (su2_2_same_canon (hex.choose_spec.trans hsp.symm))
        · refine ⟨false, ?_⟩
          have hex : ∃ D' : FSol (Fin 3) (N 2) 0, D'.F 1 1 1 1 0 0 = sNeg := ⟨D, hsn⟩
          simp only [f, Bool.false_eq_true, ↓reduceIte, pick, dif_pos hex]
          exact @Quotient.sound _ (fusionSetoid (Fin 3) (N 2) 0) _ _
            (su2_2_same_canon (hex.choose_spec.trans hsn.symm))
    have : Finite (Quotient (fusionSetoid (Fin 3) (N 2) 0)) := Finite.of_surjective f hsurj
    let _ := Fintype.ofFinite (Quotient (fusionSetoid (Fin 3) (N 2) 0))
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_surjective f hsurj).trans_eq Fintype.card_bool
  · have := not_nonempty_iff.mp hne; simp

end OMA.P_mo_457049

open OMA.S_mo_457049 OMA.P_mo_457049 in
theorem OMA.solution : type_of% @OMA.S_mo_457049.main := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨D, hEq⟩ := h1 2 (by norm_num) (vecSol (-1) (by norm_num))
    have hF := even2_F222_eq hEq
    have hD : (restrictEven 2 D).F e2 e2 e2 e2 e0 e0 = 1 := su2_2_F222 D
    simp only [vecSol, if_pos (show Admissible (N_even 2) e2 e2 e2 e2 e0 e0 by decide)] at hF
    rw [hD] at hF; norm_num at hF
  · have heq := h2 2 (by norm_num)
    rw [psu2_2_card] at heq
    have hle : Nat.card (Quotient (fusionSetoid (Fin (2 + 1)) (N 2) 0)) ≤ 2 := su2_2_card_le
    omega
