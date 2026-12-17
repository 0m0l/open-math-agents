import OMAStatements.S_mo_255707
import Mathlib

namespace OMA.W273

open OMA.S_mo_255707 MeasureTheory Filter

def cst (t : ℝ) : Fin 1 → ℝ := fun _ => t

theorem cst_eta (x : Fin 1 → ℝ) : cst (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem upd (x : Fin 1 → ℝ) (t : ℝ) : Function.update x 0 t = cst t := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [cst]

def a1 : Fin 1 → ℕ := fun _ => 1

theorem pdo1 (a : (Fin 1 → ℕ) → (Fin 1 → ℝ) → ℝ) (f : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    applyPDO {a1} a f x = a a1 x * deriv (fun s => f (cst s)) (x 0) := by
  simp only [applyPDO, Finset.sum_singleton]
  change a a1 x * deriv (fun t => f (Function.update x 0 t)) (x 0) = _
  simp only [upd]

theorem pdo2 (a : (Fin 1 → ℕ) → (Fin 1 → ℝ) → ℝ) (f : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    applyPDOTranspose {a1} a f x =
      (-1 : ℝ) ^ (multiOrder a1) * deriv (fun s => a a1 (cst s) * f (cst s)) (x 0) := by
  simp only [applyPDOTranspose, Finset.sum_singleton]
  change (-1 : ℝ) ^ (multiOrder a1) *
    deriv (fun t => a a1 (Function.update x 0 t) * f (Function.update x 0 t)) (x 0) = _
  simp only [upd]

noncomputable def HH (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

noncomputable def uu (x : Fin 1 → ℝ) : ℝ := HH (x 0)

theorem HH_meas : Measurable HH := by
  unfold HH
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem uu_meas : Measurable uu := HH_meas.comp (measurable_pi_apply 0)

theorem ibp (ψ : ℝ → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    ∫ t, HH t * (-1 * deriv (fun s => s * ψ s) t) = 0 := by
  set G : ℝ → ℝ := fun s => s * ψ s with hG
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_id.mul hs
  have hGc : HasCompactSupport G := hc.mul_left
  have hd : ∀ t, HasDerivAt G (deriv G t) t := fun t =>
    ((hGs.differentiable (by simp)) t).hasDerivAt
  have hdc : Continuous (deriv G) := hGs.continuous_deriv (by simp)
  have hint : Integrable (deriv G) := hdc.integrable_of_hasCompactSupport hGc.deriv
  have htend : Tendsto G atTop (nhds 0) := by
    have h1 : G =ᶠ[cocompact ℝ] 0 := by
      rw [← coclosedCompact_eq_cocompact]
      exact hasCompactSupport_iff_eventuallyEq.1 hGc
    have h2 : G =ᶠ[atTop] 0 := atTop_le_cocompact h1
    exact tendsto_const_nhds.congr' h2.symm
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (hGs.continuous.continuousWithinAt) (fun x _ => hd x) hint.integrableOn htend
  have hG0 : G 0 = 0 := by simp [hG]
  rw [hG0, sub_zero] at key
  have h3 : (fun t => HH t * (-1 * deriv G t)) =
      (Set.Ici (0 : ℝ)).indicator (fun t => -deriv G t) := by
    funext t
    by_cases ht : 0 ≤ t
    · simp [HH, ht]
    · simp [HH, ht]
  rw [h3, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_neg, key,
    neg_zero]

theorem aux4 : ¬ (type_of% @OMA.S_mo_255707.main) := by
  intro h
  have hW : IsWkpLoc (Set.univ : Set (Fin 1 → ℝ)) 0 1 uu (fun _ => uu) := by
    refine ⟨rfl, ?_⟩
    intro β hβ
    have hβ0 : β = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [multiOrder] at hβ
      simpa using hβ
    subst hβ0
    refine ⟨?_, ?_⟩
    · intro K hK _
      refine Integrable.mono' (g := fun _ => (1 : ℝ))
        (integrableOn_const (hs := hK.measure_lt_top.ne)) ?_ (ae_of_all _ ?_)
      · exact ((uu_meas.abs).pow_const (1 : ℝ)).aestronglyMeasurable
      · intro x
        simp only [uu, HH, Real.rpow_one]
        split_ifs <;> simp
    · intro φ _
      change ∫ x, uu x * φ x = (-1 : ℝ) ^ (multiOrder (0 : Fin 1 → ℕ)) * ∫ x, uu x * φ x
      simp [multiOrder]
  have hdist : ∀ φ : (Fin 1 → ℝ) → ℝ, IsTestFun Set.univ φ →
      ∫ x, uu x * applyPDOTranspose {a1} (fun _ x => x 0) φ x = 0 := by
    rintro φ ⟨hφs, hφc, -⟩
    set ψ : ℝ → ℝ := fun s => φ (cst s) with hψ
    have hcst : ContDiff ℝ (⊤ : ℕ∞) cst := contDiff_pi.2 (fun _ => contDiff_id)
    have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := hφs.comp hcst
    have hψc : HasCompactSupport ψ := by
      have h1 := hφc.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ).symm
      have h2 : φ ∘ (Homeomorph.funUnique (Fin 1) ℝ).symm = ψ := by
        funext s
        simp only [Function.comp, hψ]
        congr 1
      rwa [h2] at h1
    have h3 : (fun x => uu x * applyPDOTranspose {a1} (fun _ x => x 0) φ x) =
        fun x => (fun t => HH t * (-1 * deriv (fun s => s * ψ s) t))
          ((MeasurableEquiv.funUnique (Fin 1) ℝ) x) := by
      funext x
      simp only [pdo2, uu, cst]
      have h4 : multiOrder a1 = 1 := by simp [multiOrder, a1]
      rw [h4]
      simp [hψ]
    rw [h3]
    exact ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp' _).trans (ibp ψ hψs hψc)
  obtain ⟨uSeq, hsm, hL, hconv⟩ := h 1 le_rfl Set.univ isOpen_univ {a1} (fun _ x => x 0)
    (fun _ _ => (contDiff_apply ℝ ℝ (0 : Fin 1)).contDiffOn) 0 1 le_rfl uu (fun _ => uu) hW hdist
  have hconst : ∀ j, ∃ c : ℝ, ∀ x, uSeq j x = c := by
    intro j
    set w : ℝ → ℝ := fun s => uSeq j (cst s) with hw
    have hcst : ContDiff ℝ (⊤ : ℕ∞) cst := contDiff_pi.2 (fun _ => contDiff_id)
    have hws : ContDiff ℝ (⊤ : ℕ∞) w := (contDiffOn_univ.1 (hsm j)).comp hcst
    have hdc : Continuous (deriv w) := hws.continuous_deriv (by simp)
    have hne : ∀ t : ℝ, t ∈ ({0}ᶜ : Set ℝ) → t ∈ {t | deriv w t = 0} := by
      intro t ht
      have h1 := hL j (cst t) (Set.mem_univ _)
      simp only [pdo1] at h1
      have h2 : cst t 0 = t := rfl
      rw [h2] at h1
      rcases mul_eq_zero.1 h1 with h1 | h1
      · exact absurd h1 ht
      · exact h1
    have hcl : IsClosed {t | deriv w t = 0} := isClosed_eq hdc continuous_const
    have hall : ∀ t, deriv w t = 0 := by
      intro t
      have h1 := hcl.closure_subset_iff.2 hne
      rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at h1
      exact h1 (Set.mem_univ t)
    refine ⟨w 0, fun x => ?_⟩
    have h1 := is_const_of_deriv_eq_zero (hws.differentiable (by simp)) hall (x 0) 0
    simp only [hw, cst_eta] at h1
    simpa [hw] using h1
  choose c hc using hconst
  have hK : ∀ (lo : ℝ) (v : ℝ), (∀ x ∈ Set.Icc (cst lo) (cst (lo + 1)), uu x = v) →
      Tendsto (fun j => |c j - v|) atTop (nhds 0) := by
    intro lo v hv
    have h1 := hconv (Set.Icc (cst lo) (cst (lo + 1))) isCompact_Icc (Set.subset_univ _) 0
      (by simp [multiOrder])
    have h4 : (volume.real (Set.Icc (cst lo) (cst (lo + 1)))) = 1 := by
      rw [Measure.real, Real.volume_Icc_pi_toReal]
      · simp [cst]
      · intro i
        simp [cst]
    refine h1.congr (fun j => ?_)
    refine (setIntegral_congr_fun (g := fun _ => |c j - v|) measurableSet_Icc
      (fun x hx => ?_)).trans ?_
    · change |uSeq j x - uu x| ^ (1 : ℝ) = |c j - v|
      simp only [hc, hv x hx, Real.rpow_one]
    · rw [setIntegral_const, h4, one_smul]
  have hA := hK 0 1 (by
    intro x hx
    have h1 : cst 0 0 ≤ x 0 := hx.1 0
    have h2 : (0 : ℝ) ≤ x 0 := h1
    simp [uu, HH, h2])
  have hB := hK (-2) 0 (by
    intro x hx
    have h1 : x 0 ≤ cst (-2 + 1) 0 := hx.2 0
    have h2 : x 0 ≤ -2 + 1 := h1
    have h3 : ¬ (0 : ℝ) ≤ x 0 := by linarith
    simp [uu, HH, h3])
  have hsum := hA.add hB
  have hge : (1 : ℝ) ≤ 0 + 0 := ge_of_tendsto' hsum (fun j => by
    have := abs_sub_abs_le_abs_sub (c j - 0) (c j - 1)
    have h5 := abs_add_le (c j - 0) (-(c j - 1))
    rw [abs_neg] at h5
    have h6 : c j - 0 + -(c j - 1) = 1 := by ring
    rw [h6, abs_one] at h5
    linarith)
  linarith

end OMA.W273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255707.main) := OMA.W273.aux4
