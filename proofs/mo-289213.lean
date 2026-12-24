import OMAStatements.S_mo_289213
import Mathlib

open OMA.S_mo_289213

namespace OMA.P_mo_289213

variable {K : Type*} [Field K] {d : K}

lemma disc_aff (z : QuadExt K d) :
    discForm (phiAff z) = 4 * d * z.im ^ 2 := by
  unfold discForm phiAff qNorm qTrace
  dsimp
  ring

lemma image_square (h2 : (2 : K) ≠ 0) {P : K × K × K}
    (h : ∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z)) :
    ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2 := by
  obtain ⟨z, hz, c, hc, hP⟩ := h
  have hD : discForm (phiAff z) = c ^ 2 * discForm P := by
    rw [hP]
    unfold discForm
    dsimp
    ring
  rw [disc_aff] at hD
  refine ⟨2 * z.im / c, div_ne_zero (mul_ne_zero h2 hz) hc, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hc)
  rw [← hD]
  field_simp
  ring

lemma square_image (h2 : (2 : K) ≠ 0) {P : K × K × K} (hZ : P.2.2 ≠ 0)
    (h : ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2) :
    ∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨y, hy, hD⟩ := h
  change Z ≠ 0 at hZ
  change Y ^ 2 - 4 * X * Z = d * y ^ 2 at hD
  refine ⟨⟨Y / (2 * Z), y / (2 * Z)⟩, div_ne_zero hy (mul_ne_zero h2 hZ),
    Z⁻¹, inv_ne_zero hZ, ?_⟩
  simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination hD
  · field_simp
  · field_simp

lemma orbit (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (z w : QuadExt K d) :
    phiAff z = phiAff w ↔ w = z ∨ w = qConj z := by
  constructor
  · intro h
    have hx : z.re = w.re := mul_left_cancel₀ h2 (congrArg (fun P : K × K × K => P.2.1) h)
    have hn : z.re ^ 2 - d * z.im ^ 2 = w.re ^ 2 - d * w.im ^ 2 :=
      congrArg Prod.fst h
    have hy : w.im ^ 2 = z.im ^ 2 := by
      apply mul_left_cancel₀ hd
      rw [hx] at hn
      linear_combination hn
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with hy | hy
    · left
      cases z
      cases w
      simp_all
    · right
      cases z
      cases w
      simp_all [qConj]
  · rintro (rfl | rfl)
    · rfl
    · simp [phiAff, qNorm, qTrace, qConj]

end OMA.P_mo_289213

open OMA.P_mo_289213

theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    have hd0 : d ≠ 0 := by simpa using (hd 0).symm
    refine ⟨fun z => ?_, orbit h2 hd0, fun z => ⟨disc_aff z, ?_⟩, fun P hZ => ?_⟩
    · simp [phiAff, qConj, qNorm, qTrace]
    · rw [disc_aff]
      have h4 : (4 : K) ≠ 0 := by
        convert mul_ne_zero h2 h2 using 1 <;> ring
      simp [h4, hd0]
    · exact ⟨image_square h2, square_image h2 hZ⟩
  · intro K _ h2 d
    refine ⟨?_, ?_, ?_⟩
    · intro p q z
      constructor <;>
        simp only [shuffledExpr, qAdd, qMul, qSub, qConj, qOfBase, secantLine,
          phiAff, qNorm, qTrace] <;> ring
    · intro p q hpq
      refine ⟨?_, ?_, ?_⟩
      · simp [secantLine, phiAff, qOfBase, qNorm, qTrace] <;> ring
      · simp [secantLine, phiAff, qOfBase, qNorm, qTrace] <;> ring
      · intro α β γ hp hq
        simp [phiAff, qNorm, qTrace, qOfBase] at hp hq
        have hf : (p - q) * (α * (p + q) + 2 * β) = 0 := by
          linear_combination hp - hq
        have hlin := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hpq)
        let l := α / 2
        have hα : α = 2 * l := by
          dsimp [l]
          field_simp
        have hβ : β = -(p + q) * l := by
          apply mul_left_cancel₀ h2
          linear_combination hlin - (p + q) * hα
        refine ⟨l, hα, hβ, ?_⟩
        linear_combination hp - p ^ 2 * hα - 2 * p * hβ
    · intro α β γ
      simp [phiHom, phiAff, qNorm, qTrace, qAdd, qMul, qConj, qOfBase]
      intro h z
      simp [h]
  · intro K _ d a b c e
    constructor
    · intro u v
      simp only [mobiusAct, phiHom, pgl3Act, qNorm, qAdd, qSmul, qMul, qConj, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · intro P
      simp only [discForm, pgl3Act]
      ring
  · intro K _ h2 d₁ d₂ _ _ hsep P h
    obtain ⟨y₁, _, h₁⟩ := image_square h2 h.1
    obtain ⟨y₂, hy₂, h₂⟩ := image_square h2 h.2
    apply hsep (y₁ / y₂)
    apply mul_right_cancel₀ (pow_ne_zero 2 hy₂)
    calc
      (y₁ / y₂) ^ 2 * d₁ * y₂ ^ 2 = d₁ * y₁ ^ 2 := by
        field_simp
      _ = d₂ * y₂ ^ 2 := h₁.symm.trans h₂
  · have hD : discForm ((1 : ℚ), (0 : ℚ), (2 : ℚ)) = -8 := by norm_num [discForm]
    refine ⟨fun s hs => ?_, fun s hs => ?_, hD, ?_, ?_⟩
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg s]
    · exact square_image (by norm_num) (by norm_num) ⟨2, by norm_num, by norm_num [hD]⟩
    · intro h
      obtain ⟨y, _, hy⟩ := image_square (by norm_num) h
      rw [hD] at hy
      have h8 : ¬ IsSquare (8 : ℚ) := by norm_num
      exact h8 ⟨y, by linear_combination -hy⟩
