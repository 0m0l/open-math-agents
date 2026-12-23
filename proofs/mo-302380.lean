import OMAStatements.S_mo_302380
import Mathlib
namespace OMA.P_mo_302380
open OMA.S_mo_302380 Cardinal

theorem noSurj (I : Type) (j : ℂ → I) (hj : Function.Injective j) (H : Type)
    (coeffs : H → (ℕ → ℂ)) (hc : Function.Injective coeffs) :
    ¬ ∃ f : H → Dual I, Function.Surjective f := by
  rintro ⟨f, hf⟩
  have h1 : #H ≤ 𝔠 := by
    refine (mk_le_of_injective hc).trans ?_
    rw [mk_arrow, mk_complex]; simp
  have h2 : #(Dual I) ≤ #H := mk_le_of_surjective hf
  have h3 : #(Dual I) = #ℂ ^ #I := by
    rw [← mk_congr (Finsupp.llift ℂ ℂ ℂ I).toEquiv, mk_arrow]; simp
  have h4 : #ℂ ≤ #I := mk_le_of_injective hj
  have h5 : (2 : Cardinal) ^ 𝔠 ≤ #ℂ ^ #I := by
    rw [← mk_complex]
    calc (2 : Cardinal) ^ #ℂ ≤ #ℂ ^ #ℂ :=
          power_le_power_right (by rw [mk_complex]; exact (nat_lt_continuum 2).le)
      _ ≤ #ℂ ^ #I := power_le_power_left (by rw [mk_complex]; exact continuum_ne_zero) h4
  have := cantor 𝔠
  rw [← h3] at h5
  exact absurd (h5.trans (h2.trans h1)) (not_le.mpr this)
end OMA.P_mo_302380

/-- Cardinality: #Dual I = 𝔠^#I ≥ 2^𝔠 > 𝔠 ≥ #H; the field entries are explicit square roots. -/
theorem OMA.solution : type_of% @OMA.S_mo_302380.main := by
  refine ⟨fun I j hj => ⟨OMA.P_mo_302380.noSurj I j hj ℂ (fun z _ => z)
      (fun a b h => congrFun h 0),
    OMA.P_mo_302380.noSurj I j hj _ (fun x n => x n) (fun a b h => lp.ext h),
    fun H c hc => OMA.P_mo_302380.noSurj I j hj H c hc⟩, fun m n => ?_, ?_, ?_, fun C => ?_⟩
  · simp only [OMA.S_mo_302380.fieldEntry]; exact add_comm _ _
  · simp [OMA.S_mo_302380.fieldEntry]
  · simp [OMA.S_mo_302380.fieldEntry]
  · refine ⟨⌈C ^ 2⌉₊ + 1, ⌈C ^ 2⌉₊, ?_⟩
    have e : OMA.S_mo_302380.fieldEntry (⌈C ^ 2⌉₊ + 1) ⌈C ^ 2⌉₊ = Real.sqrt ((⌈C ^ 2⌉₊ : ℝ) + 1) := by
      simp [OMA.S_mo_302380.fieldEntry]; omega
    rw [e]
    rcases lt_or_ge C 0 with hC | hC
    · exact hC.trans_le (Real.sqrt_nonneg _)
    · rw [Real.lt_sqrt hC]
      have := Nat.le_ceil (C ^ 2)
      linarith
