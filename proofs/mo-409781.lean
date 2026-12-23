import OMAStatements.S_mo_409781
import Mathlib

theorem OMA.mo409781_rec {F : Type*} [Field F] (n : ℕ) (b : ℕ → F) (v : F) (hv : v ≠ 0) :
    OMA.S_mo_409781.Recurs n (fun x => v * b x) ↔ OMA.S_mo_409781.Recurs n b := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun x hx => ?_⟩
    have := h x hx
    simp only at this
    apply mul_left_cancel₀ hv
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun x hx => ?_⟩
    simp only
    rw [h x hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem OMA.mo409781_mul_norm {F : Type} [Field F] [Fintype F] (ψ : MulChar F ℂ) (v : F)
    (hv : v ≠ 0) : ‖ψ v‖ = 1 := by
  have hpow : v ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one v hv
  have hc : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F); omega
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hc.ne').mp ?_
  rw [← norm_pow, ← map_pow, hpow, map_one, norm_one]

theorem OMA.mo409781_mul_le {F : Type} [Field F] [Fintype F] (ψ : MulChar F ℂ) (v : F) :
    ‖ψ v‖ ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    by_cases h : ψ 0 = 0
    · rw [h, norm_zero]; exact zero_le_one
    · rw [MulChar.map_nonunit ψ not_isUnit_zero, norm_zero]; exact zero_le_one
  · exact (OMA.mo409781_mul_norm ψ v hv).le

theorem OMA.solution : type_of% @OMA.S_mo_409781.main := by
  intro F _ _ _ χ ψ _ _ n t b hb htb
  refine ⟨fun a _ _ => ⟨?_, ?_⟩, fun v hv => ⟨?_, ?_, ?_, ?_⟩⟩
  · refine (norm_sum_le _ _).trans ?_
    simp only [AddChar.norm_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact le_refl _
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ OMA.S_mo_409781.support t b, ‖ψ (a x / b x)‖
        ≤ ∑ x ∈ OMA.S_mo_409781.support t b, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => OMA.mo409781_mul_le ψ _
      _ = _ := by simp
  · refine ⟨(OMA.mo409781_rec n b v hv).2 hb.1, fun k hk h => hb.2 k hk ((OMA.mo409781_rec k b v hv).1 h)⟩
  · refine ⟨htb.1, fun x hx => ?_, fun s hs hst h => htb.2.2 s hs hst fun x hx => ?_⟩
    · simp only; rw [htb.2.1 x hx]
    · exact mul_left_cancel₀ hv (h x hx)
  · have : ∀ x ∈ OMA.S_mo_409781.support t b, χ ((v * b x) / b x) = χ v := by
      intro x hx
      have hbx : b x ≠ 0 := (Finset.mem_filter.1 hx).2
      rw [mul_div_assoc, div_self hbx, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, norm_mul, AddChar.norm_apply,
      mul_one, Complex.norm_natCast]
  · have : ∀ x ∈ OMA.S_mo_409781.support t b, ψ ((v * b x) / b x) = ψ v := by
      intro x hx
      have hbx : b x ≠ 0 := (Finset.mem_filter.1 hx).2
      rw [mul_div_assoc, div_self hbx, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, norm_mul,
      OMA.mo409781_mul_norm ψ v hv, mul_one, Complex.norm_natCast]
