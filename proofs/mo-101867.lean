import OMAStatements.S_mo_101867
import Mathlib

open MeasureTheory

private lemma bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (h : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have ht := h.const_mul (2*m)
  have hn : 0 ≤ ∫ x, ((f x ^ 2 - (2*m)*f x) + m^2) ∂μ := integral_nonneg (fun x => by change 0 ≤ f x ^ 2 - 2*m*f x + m^2; nlinarith [sq_nonneg (f x - m)])
  have hu : Integrable (fun x => f x ^ 2 - (2*m)*f x) μ := hs.sub ht
  rw [integral_add hu (integrable_const (m^2)), integral_sub hs ht, integral_const_mul] at hn
  simp at hn
  change m^2 ≤ _
  dsimp [m] at *
  linarith only [hn]

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hi hs hn hmin hc a
  have eqsq (b : A) (hb : ∀ d, (∫ x, L b x ∂μ) ≤ ∫ x, L d x ∂μ) :
      (∫ x, L b x ^ 2 ∂μ) = (∫ x, L b x ∂μ)^2 := by
    obtain ⟨c, he⟩ := hc b hb
    have he' : (fun x => L b x ^ 2) =ᵐ[μ] fun _ => c^2 := he.mono (fun x hx => congrArg (fun t : ℝ => t^2) hx)
    simp [integral_congr_ae he', integral_congr_ae he]
  constructor
  · intro ha b
    rw [eqsq a ha]
    exact (pow_le_pow_left₀ (integral_nonneg_of_ae (hn a)) (ha b) 2).trans (bound μ _ (hi b) (hs b))
  · intro ha b
    obtain ⟨d, hd⟩ := hmin
    have h := (bound μ _ (hi a) (hs a)).trans (ha d)
    rw [eqsq d hd] at h
    have hp := integral_nonneg_of_ae (hn d)
    exact le_trans (by nlinarith [sq_nonneg ((∫ x, L a x ∂μ) - ∫ x, L d x ∂μ)] : (∫ x, L a x ∂μ) ≤ ∫ x, L d x ∂μ) (hd b)
