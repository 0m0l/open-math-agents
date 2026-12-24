import OMAStatements.S_mo_437428
import Mathlib

private lemma char_unit_norm {G : Type} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖(χ g : ℂ)‖ = 1 := by
  have hord : 0 < orderOf g := orderOf_pos g
  have hpow : (χ g : ℂ) ^ orderOf g = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hnp : ‖(χ g : ℂ)‖ ^ orderOf g = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_lt_pow_left₀ hlt (norm_nonneg _) hord.ne'
    rw [one_pow] at this; linarith
  · have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1) hord.ne'
    rw [one_pow] at this; linarith

theorem OMA.solution : type_of% @OMA.S_mo_437428.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ χ
    have hcomp : (Abelianization.lift χ).comp Abelianization.of = χ :=
      Abelianization.lift.symm_apply_apply χ
    refine ⟨Abelianization.lift χ, hcomp, fun ψ hψ ↦ ?_⟩
    exact MonoidHom.ext fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H g =>
        have hg := congrArg (fun f : G →* ℂˣ ↦ f g) hψ
        exact hg.trans (congrArg (fun f : G →* ℂˣ ↦ f g) hcomp).symm
  · intro G _ _ χ g
    have hn : ‖(χ g : ℂ)‖ = 1 := char_unit_norm χ g
    refine ⟨hn, ?_⟩
    have hmul : (χ g : ℂ) * starRingEnd ℂ (χ g : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
    have hinv : (χ g : ℂ) * (χ g⁻¹ : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    exact mul_left_cancel₀ (χ g).ne_zero (hinv.trans hmul.symm)
  · intro G _ _ χ
    constructor
    · have h1 : ∀ g : G, (χ g : ℂ) * starRingEnd ℂ (χ g : ℂ) = 1 := fun g ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, char_unit_norm χ g]; norm_num
      simp [h1]
    · intro hne
      have hex : ∃ h : G, (χ h : ℂ) ≠ 1 := by
        by_contra hall; push Not at hall
        apply hne; ext g; exact hall g
      obtain ⟨h, hh⟩ := hex
      set S : ℂ := ∑ g : G, (χ g : ℂ)
      have hshift : (χ h : ℂ) * S = S := by
        dsimp only [S]; rw [Finset.mul_sum]
        calc ∑ g : G, (χ h : ℂ) * (χ g : ℂ)
            = ∑ g : G, (χ (h * g) : ℂ) := Finset.sum_congr rfl fun g _ ↦ by
                rw [map_mul, Units.val_mul]
          _ = ∑ g : G, (χ g : ℂ) :=
                Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ rfl
      have hzero : ((χ h : ℂ) - 1) * S = 0 := by linear_combination hshift
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hh)
  · intro p hp s hs ζ hζ h0
    have heq : ζ * (((p : ℝ) ^ (-s) : ℝ) : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt : (p : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hnn : 0 ≤ (p : ℝ) ^ (-s) := Real.rpow_nonneg (by linarith) (-s)
    have hn := congrArg norm heq
    rw [norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_one] at hn
    linarith
