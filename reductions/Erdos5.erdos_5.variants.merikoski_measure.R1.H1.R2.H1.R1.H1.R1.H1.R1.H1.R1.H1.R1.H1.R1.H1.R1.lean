import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Siegel's theorem at exponent 1/4 along the Estermann-Goldfeld proof:
- H1: the Goldfeld lemma. Let χ₁ be real primitive of conductor d₁ and β in [99/100, 1).
  Suppose either L(β, χ₁) = 0, or no real primitive character has a real zero in [β, 1).
  Then F = ζ L(χ₁) L(χ) L(χ χ₁) satisfies F(β) ≤ 0 for every real primitive χ of another
  conductor d, so its residue at 1 is at least c (1 - β) (d d₁)^(-E (1 - β)).
  The residue is at most A (d d₁)^(1/16) ‖L(1, χ₁)‖ ‖L(1, χ)‖, because
  L(1, χ χ₁) is O(log² (d d₁)). The constants E, c, A are absolute.
- H2: a real primitive character of conductor 3 exists (the Legendre symbol mod 3).
The main proof picks β₀ = max (99/100) (1 - 1/(16 E)). If some real primitive χ₁ has a
real zero in [β₀, 1), it uses that χ₁ (the ineffective step). Otherwise it uses the
character of conductor 3 and β = β₀. Then E (1 - β) ≤ 1/16 gives the bound d^(-1/8)
for d ≠ d₁. The finitely many characters of conductor d₁ have L(1, χ) ≠ 0 by Mathlib.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Real Finset Function
open scoped Topology BigOperators

-- Goldfeld's lemma with the upper bound for L(1, χ χ₁) folded in.
def H1 : Prop :=
  ∃ E c A : ℝ, 0 < E ∧ 0 < c ∧ 0 < A ∧
    ∀ (d₁ : ℕ) [NeZero d₁], 2 < d₁ →
    ∀ χ₁ : DirichletCharacter ℂ d₁, χ₁.IsPrimitive → χ₁ ^ 2 = 1 →
    ∀ β : ℝ, 99 / 100 ≤ β → β < 1 →
    (χ₁.LFunction (β : ℂ) = 0 ∨
      ∀ (d' : ℕ) [NeZero d'], 2 < d' →
        ∀ ψ : DirichletCharacter ℂ d', ψ.IsPrimitive → ψ ^ 2 = 1 →
          ∀ σ : ℝ, β ≤ σ → σ < 1 → ψ.LFunction (σ : ℂ) ≠ 0) →
    ∀ (d : ℕ) [NeZero d], 2 < d → d ≠ d₁ →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      c * (1 - β) * ((d : ℝ) * d₁) ^ (-(E * (1 - β))) ≤
        A * ((d : ℝ) * d₁) ^ (1 / 16 : ℝ) * ‖χ₁.LFunction 1‖ * ‖χ.LFunction 1‖

-- A real primitive character of conductor 3 exists.
def H2 : Prop :=
  ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ ^ 2 = 1

lemma ne_one_of_prim {d : ℕ} [NeZero d] (hd : 2 < d) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 : χ.conductor = 1 := by
    rw [h]
    exact DirichletCharacter.conductor_one
  rw [DirichletCharacter.isPrimitive_def] at hχ
  omega

lemma exists_min_norm (d₁ : ℕ) [NeZero d₁] :
    ∃ m : ℝ, 0 < m ∧ ∀ χ : DirichletCharacter ℂ d₁, χ ≠ 1 → m ≤ ‖χ.LFunction 1‖ := by
  classical
  let f : DirichletCharacter ℂ d₁ → ℝ := fun χ => if χ = 1 then 1 else ‖χ.LFunction 1‖
  have hf : ∀ χ, 0 < f χ := by
    intro χ
    by_cases h : χ = 1
    · simp only [f, if_pos h, zero_lt_one]
    · simp only [f, if_neg h]
      exact norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero h)
  have hne : (Finset.univ : Finset (DirichletCharacter ℂ d₁)).Nonempty :=
    ⟨1, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f, (Finset.lt_inf'_iff hne).mpr fun χ _ => hf χ, ?_⟩
  intro χ hχ
  have h1 : Finset.univ.inf' hne f ≤ f χ := Finset.inf'_le f (Finset.mem_univ χ)
  have h2 : f χ = ‖χ.LFunction 1‖ := if_neg hχ
  rw [← h2]
  exact h1

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨E, c, A, hE, hc, hA, hG⟩ ⟨χ₃, hχ₃p, hχ₃s⟩
  set β₀ : ℝ := max (99 / 100) (1 - 1 / (16 * E)) with hβ₀
  have hβ₀1 : β₀ < 1 := by
    have : 0 < 1 / (16 * E) := by positivity
    exact max_lt (by norm_num) (by linarith)
  obtain ⟨d₁, inst₁, hd₁, χ₁, hp₁, hs₁, β, hβ0, hβ1, hW⟩ :
      ∃ (d₁ : ℕ) (_ : NeZero d₁), 2 < d₁ ∧ ∃ χ₁ : DirichletCharacter ℂ d₁,
        χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧
        (χ₁.LFunction (β : ℂ) = 0 ∨
          ∀ (d' : ℕ) [NeZero d'], 2 < d' →
            ∀ ψ : DirichletCharacter ℂ d', ψ.IsPrimitive → ψ ^ 2 = 1 →
              ∀ σ : ℝ, β ≤ σ → σ < 1 → ψ.LFunction (σ : ℂ) ≠ 0) := by
    by_cases hex : ∃ (d₁ : ℕ) (_ : NeZero d₁), 2 < d₁ ∧ ∃ χ₁ : DirichletCharacter ℂ d₁,
        χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ ∃ β : ℝ, β₀ ≤ β ∧ β < 1 ∧ χ₁.LFunction (β : ℂ) = 0
    · obtain ⟨d₁, i, hd, χ₁, hp, hs, β, h0, h1, hz⟩ := hex
      exact ⟨d₁, i, hd, χ₁, hp, hs, β, h0, h1, Or.inl hz⟩
    · refine ⟨3, inferInstance, by norm_num, χ₃, hχ₃p, hχ₃s, β₀, le_rfl, hβ₀1, Or.inr ?_⟩
      intro d' _ hd' ψ hψp hψs σ hσ hσ1 hz
      exact hex ⟨d', inferInstance, hd', ψ, hψp, hψs, σ, hσ, hσ1, hz⟩
  have h99 : 99 / 100 ≤ β := le_trans (le_max_left _ _) hβ0
  have hgap : 0 < 1 - β := by linarith
  have hEβ : E * (1 - β) ≤ 1 / 16 := by
    have h1 : 1 - 1 / (16 * E) ≤ β := le_trans (le_max_right _ _) hβ0
    have h2 : 1 - β ≤ 1 / (16 * E) := by linarith
    have h3 : E * (1 - β) ≤ E * (1 / (16 * E)) := mul_le_mul_of_nonneg_left h2 hE.le
    have h4 : E * (1 / (16 * E)) = 1 / 16 := by field_simp
    linarith
  obtain ⟨m, hm, hmin⟩ := exists_min_norm d₁
  have hL₁ : 0 < ‖χ₁.LFunction 1‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero (ne_one_of_prim hd₁ hp₁))
  have hd₁pos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
  set κ : ℝ := c * (1 - β) * (d₁ : ℝ) ^ (-(1 / 8 : ℝ)) / (A * ‖χ₁.LFunction 1‖) with hκ
  have hκpos : 0 < κ := by positivity
  refine ⟨min κ m, lt_min hκpos hm, ?_⟩
  intro d _ hd χ hp hs
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hq0 : 0 ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hdpos.le _
  have hq1 : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hd1 (by norm_num)
  by_cases hdd : d = d₁
  · subst hdd
    have hχ1 : χ ≠ 1 := ne_one_of_prim hd hp
    have hmχ : m ≤ ‖χ.LFunction 1‖ := hmin χ hχ1
    calc min κ m * (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ m * 1 :=
          mul_le_mul (min_le_right _ _) hq1 hq0 hm.le
      _ = m := mul_one m
      _ ≤ ‖χ.LFunction 1‖ := hmχ
  · have key := hG d₁ hd₁ χ₁ hp₁ hs₁ β h99 hβ1 hW d hd hdd χ hp hs
    set X : ℝ := (d : ℝ) * d₁ with hX
    have hXpos : 0 < X := mul_pos hdpos hd₁pos
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ d₁ := by exact_mod_cast (by omega : 1 ≤ d₁)
      nlinarith
    have hmono : X ^ (-(1 / 16 : ℝ)) ≤ X ^ (-(E * (1 - β))) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hv : 0 < X ^ (-(1 / 16 : ℝ)) := Real.rpow_pos_of_pos hXpos _
    have hvv : X ^ (-(1 / 16 : ℝ)) * X ^ (-(1 / 16 : ℝ)) = X ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have huv : X ^ (1 / 16 : ℝ) * X ^ (-(1 / 16 : ℝ)) = 1 := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have hX8 : X ^ (-(1 / 8 : ℝ)) =
        (d : ℝ) ^ (-(1 / 8 : ℝ)) * (d₁ : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [hX, Real.mul_rpow hdpos.le hd₁pos.le]
    have hd48 : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (d : ℝ) ^ (-(1 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    set Lχ : ℝ := ‖χ.LFunction 1‖ with hLχ
    set L₁ : ℝ := ‖χ₁.LFunction 1‖ with hL₁def
    have hcβ : 0 < c * (1 - β) := mul_pos hc hgap
    have k1 : c * (1 - β) * X ^ (-(1 / 16 : ℝ)) ≤ A * X ^ (1 / 16 : ℝ) * L₁ * Lχ :=
      le_trans (mul_le_mul_of_nonneg_left hmono hcβ.le) key
    have k2 : c * (1 - β) * X ^ (-(1 / 16 : ℝ)) * X ^ (-(1 / 16 : ℝ)) ≤
        A * X ^ (1 / 16 : ℝ) * L₁ * Lχ * X ^ (-(1 / 16 : ℝ)) :=
      mul_le_mul_of_nonneg_right k1 hv.le
    have k3 : c * (1 - β) * ((d : ℝ) ^ (-(1 / 8 : ℝ)) * (d₁ : ℝ) ^ (-(1 / 8 : ℝ))) ≤
        A * L₁ * Lχ := by
      have e1 : c * (1 - β) * X ^ (-(1 / 16 : ℝ)) * X ^ (-(1 / 16 : ℝ)) =
          c * (1 - β) * ((d : ℝ) ^ (-(1 / 8 : ℝ)) * (d₁ : ℝ) ^ (-(1 / 8 : ℝ))) := by
        rw [mul_assoc (c * (1 - β)), hvv, hX8]
      have e2 : A * X ^ (1 / 16 : ℝ) * L₁ * Lχ * X ^ (-(1 / 16 : ℝ)) = A * L₁ * Lχ := by
        calc A * X ^ (1 / 16 : ℝ) * L₁ * Lχ * X ^ (-(1 / 16 : ℝ))
            = A * L₁ * Lχ * (X ^ (1 / 16 : ℝ) * X ^ (-(1 / 16 : ℝ))) := by ring
          _ = A * L₁ * Lχ := by rw [huv, mul_one]
      rw [← e1, ← e2]
      exact k2
    have hAL : 0 < A * L₁ := mul_pos hA hL₁
    have ha0 : 0 ≤ (d : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hdpos.le _
    calc min κ m * (d : ℝ) ^ (-(1 / 4 : ℝ)) ≤ κ * (d : ℝ) ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul (min_le_left _ _) hd48 hq0 hκpos.le
      _ = c * (1 - β) * ((d : ℝ) ^ (-(1 / 8 : ℝ)) * (d₁ : ℝ) ^ (-(1 / 8 : ℝ))) / (A * L₁) := by
          rw [hκ]
          ring
      _ ≤ Lχ := by
          rw [div_le_iff₀ hAL]
          linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
