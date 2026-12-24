import OMAStatements.S_mo_339800
import Mathlib

namespace OMA.P_mo_339800
open OMA.S_mo_339800

theorem form_line {d : ℕ} (a : Fin d → ℂ) (lam x : ℂ) :
    form a x (lam * x) = (∏ i, (lam - a i)) * x ^ d := by
  unfold form
  have : ∀ i, lam * x - a i * x = (lam - a i) * x := fun i => by ring
  simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem form_zero {d : ℕ} (a : Fin d → ℂ) (y : ℂ) : form a 0 y = y ^ d := by
  unfold form
  simp

theorem form_eq_zero {d : ℕ} (a : Fin d → ℂ) (x y : ℂ) :
    form a x y = 0 ↔ ∃ i, y = a i * x := by
  unfold form
  rw [Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end OMA.P_mo_339800

/-- If `AD = BC` the substitution factors through one linear form `L`, and the form becomes a
nonzero multiple of `L^d`. If `AD ≠ BC`, the zero line of `L` maps to a line `Y = aᵢX`, while the
preimage of `(1, aⱼ)` must also lie on it, forcing `aᵢ = aⱼ`. The concrete form is the case `A = D = 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_339800.main := by
  intro d hd a ha
  have hd2 : ∃ i j : Fin d, i ≠ j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have part1 : ∀ A B C D : ℂ, (∃ s t : ℂ, OMA.S_mo_339800.form a (A*s+B*t) (C*s+D*t) ≠ 0) →
      (OMA.S_mo_339800.single d (fun s t => OMA.S_mo_339800.form a (A*s+B*t) (C*s+D*t)) ↔
        A*D-B*C = 0) := by
    intro A B C D ⟨s0, t0, hne⟩
    constructor
    · rintro ⟨c, l, m, hc, hlm, hF⟩
      by_contra hΔ
      have h0 := hF m (-l)
      have hz : (l * m + m * -l) = 0 := by ring
      rw [hz, zero_pow (by omega), mul_zero, OMA.P_mo_339800.form_eq_zero] at h0
      obtain ⟨i, hi⟩ := h0
      have hX0 : A * m + B * -l ≠ 0 := by
        intro hX
        rw [hX, mul_zero] at hi
        have hl : (A * D - B * C) * l = 0 := by linear_combination C * hX - A * hi
        have hm : (A * D - B * C) * m = 0 := by linear_combination D * hX - B * hi
        rcases mul_eq_zero.mp hl with h | h
        · exact hΔ h
        rcases mul_eq_zero.mp hm with h' | h'
        · exact hΔ h'
        rcases hlm with h1 | h1
        · exact h1 h
        · exact h1 h'
      have hj : ∃ j, j ≠ i := by
        obtain ⟨p, q, hpq⟩ := hd2
        by_cases hp : p = i
        · exact ⟨q, fun h => hpq (hp.trans h.symm)⟩
        · exact ⟨p, hp⟩
      obtain ⟨j, hji⟩ := hj
      set s1 := (D - B * a j) / (A * D - B * C)
      set t1 := (A * a j - C) / (A * D - B * C)
      have hX1 : A * s1 + B * t1 = 1 := by
        simp only [s1, t1]
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq hΔ]; ring
      have hY1 : C * s1 + D * t1 = a j := by
        simp only [s1, t1]
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hΔ]; ring
      have h1 := hF s1 t1
      simp only at h1
      rw [hX1, hY1] at h1
      have hz1 : OMA.S_mo_339800.form a 1 (a j) = 0 :=
        (OMA.P_mo_339800.form_eq_zero a 1 (a j)).mpr ⟨j, by ring⟩
      rw [hz1] at h1
      have hL : l * s1 + m * t1 = 0 := by
        rcases mul_eq_zero.mp h1.symm with h | h
        · exact absurd h hc
        · exact pow_eq_zero_iff (by omega) |>.mp h
      have key : (a j - a i) * (A * m + B * -l) = 0 := by
        have e : (A * D - B * C) * (l * s1 + m * t1) = a j * (A * m + B * -l) - (C * m + D * -l) := by
          simp only [s1, t1]
          rw [mul_div_assoc', mul_div_assoc', ← add_div, mul_div_cancel₀ _ hΔ]; ring
        rw [hL, mul_zero] at e
        linear_combination -e + hi
      rcases mul_eq_zero.mp key with h | h
      · exact hji (ha (sub_eq_zero.mp h))
      · exact hX0 h
    · intro hΔ
      by_cases hAB : A = 0 ∧ B = 0
      · obtain ⟨rfl, rfl⟩ := hAB
        refine ⟨1, C, D, one_ne_zero, ?_, fun s t => ?_⟩
        · by_contra h
          push Not at h
          obtain ⟨rfl, rfl⟩ := h
          apply hne
          simp [OMA.P_mo_339800.form_zero, zero_pow (show d ≠ 0 by omega)]
        · simp [OMA.P_mo_339800.form_zero]
      · obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, C = lam * A ∧ D = lam * B := by
          by_cases hA : A = 0
          · have hB : B ≠ 0 := fun hB => hAB ⟨hA, hB⟩
            refine ⟨D / B, ?_, ?_⟩
            · subst hA
              have : B * C = 0 := by linear_combination -hΔ
              rcases mul_eq_zero.mp this with h | h
              · exact absurd h hB
              · rw [h, mul_zero]
            · field_simp
          · refine ⟨C / A, ?_, ?_⟩
            · field_simp
            · field_simp; linear_combination hΔ
        have hG : ∀ s t, OMA.S_mo_339800.form a (A*s+B*t) (C*s+D*t)
            = (∏ i, (lam - a i)) * (A*s+B*t) ^ d := by
          intro s t
          rw [← OMA.P_mo_339800.form_line]
          congr 1
          rw [hlam.1, hlam.2]; ring
        refine ⟨∏ i, (lam - a i), A, B, ?_, ?_, fun s t => hG s t⟩
        · intro h0
          apply hne
          rw [hG, h0, zero_mul]
        · by_contra h; push Not at h; exact hAB h
  refine ⟨part1, fun s t => by simp [OMA.P_mo_339800.form_zero], ?_⟩
  intro hs
  have h1 := (part1 1 0 0 1 ⟨0, 1, by
      simp only [mul_zero, mul_one, zero_add, add_zero]
      rw [OMA.P_mo_339800.form_zero]; simp⟩).mp
  have : (1:ℂ) * 1 - 0 * 0 ≠ 0 := by norm_num
  apply this
  apply h1
  have hfun : (fun s t => OMA.S_mo_339800.form a (1*s+0*t) (0*s+1*t)) = OMA.S_mo_339800.form a := by
    funext s t; simp
  rw [hfun]; exact hs
