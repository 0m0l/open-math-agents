import OMAStatements.S_mo_417259
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_417259.main := by
  intro X _ _ P Q p q c s hcs hs hPc hQc hpP hqQ hPp hQq
  constructor
  · rintro ⟨h, F, -, hP, hQ, hp, hq⟩
    refine ⟨h, ?_, ?_, ?_⟩
    · intro a
      rw [← hP a, ← hQ a]
    · intro a b hab
      rw [← hQ a, ← hQ b]
      have e := congrArg Prod.snd (((hP a).trans (hpP a b hab)).trans (hP b).symm)
      have := hp a b hab
      simp only at e ⊢
      rw [e]
      have := mul_lt_mul_of_pos_left this hs
      linarith
    · intro a b hab
      rw [← hP a, ← hP b]
      have e := congrArg Prod.snd (((hQ a).trans (hqQ _ _ hab)).trans (hQ b).symm)
      have hi := hq a b hab
      simp only at e ⊢
      have key : (F a).2.1 - (F b).2.1 =
          s * ((s * (F a).2.1 - c * (F a).2.2) - (s * (F b).2.1 - c * (F b).2.2)) +
          c * ((c * (F a).2.1 + s * (F a).2.2) - (c * (F b).2.1 + s * (F b).2.2)) := by
        linear_combination (-((F a).2.1 - (F b).2.1)) * hcs
      have : 0 < s * ((s * (F a).2.1 - c * (F a).2.2) - (s * (F b).2.1 - c * (F b).2.2)) :=
        mul_pos hs (by linarith)
      rw [e, sub_self, mul_zero, add_zero] at key
      linarith
  · rintro ⟨h, h1, h2, h3⟩
    let F : X → ℝ × (ℝ × ℝ) := fun a => ((P a).1, ((P a).2, ((Q (h a)).2 - c * (P a).2) / s))
    have hsne : s ≠ 0 := hs.ne'
    have hFc : Continuous F := by
      refine (continuous_fst.comp hPc).prodMk ((continuous_snd.comp hPc).prodMk ?_)
      exact ((continuous_snd.comp (hQc.comp h.continuous)).sub
        (continuous_const.mul (continuous_snd.comp hPc))).div_const _
    have hinj : Function.Injective F := by
      intro a b hab
      by_contra hne
      have e1 := congrArg Prod.fst hab
      have e2 := congrArg (fun z => z.2.1) hab
      have e3 := congrArg (fun z => z.2.2) hab
      simp only [F] at e1 e2 e3
      have hPab : P a = P b := Prod.ext e1 e2
      rw [e2, div_left_inj' hsne] at e3
      have hQ2 : (Q (h a)).2 = (Q (h b)).2 := by linarith
      rcases hPp a b hne hPab with hab' | hab'
      · have := h2 a b hab'; linarith
      · have := h2 b a hab'; linarith
    have key : ∀ y z : ℝ, s * y - c * ((z - c * y) / s) = (y - c * z) / s := by
      intro y z
      field_simp
      linear_combination y * hcs
    refine ⟨h, F, (hFc.isClosedEmbedding hinj).isEmbedding, fun a => rfl, ?_, ?_, ?_⟩
    · intro a
      refine Prod.ext (h1 a) ?_
      simp only [F]
      field_simp
      ring
    · intro a b hab
      have hPab := hpP a b hab
      have := h2 a b hab
      simp only [F]
      rw [hPab]
      exact div_lt_div_of_pos_right (by linarith) hs
    · intro a b hab
      have hQab := hqQ _ _ hab
      have := h3 a b hab
      simp only [F]
      rw [key, key, hQab]
      exact div_lt_div_of_pos_right (by linarith) hs
