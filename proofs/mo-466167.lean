import OMAStatements.S_mo_466167
import Mathlib
open MeasureTheory Set OMA.S_mo_466167

theorem OMA.solution : type_of% @OMA.S_mo_466167.main := by
  intro d hd Λ ho hb hn Ω _ P _ T ν K A B hT hν hK hA hB hsmall q g₁ g₂ hq hg X G M hLp hE hM hIto t ht
  have path : ∀ᵐ ω ∂P, energy Λ (X t ω) ≤ energy Λ (X 0 ω) + t * (volume.real Λ * (K * A)) + M t ω := by
    filter_upwards [hIto t ht] with ω ⟨hsp, htm, he⟩
    have := intervalIntegral.integral_mono_on ht.1 htm intervalIntegrable_const fun s hs => (setIntegral_mono_on (hsp s hs) (integrableOn_const hb.measure_lt_top.ne) ho.measurableSet fun x hx => show _ ≤ K * A by
      obtain ⟨h1, h2⟩ := hg s ⟨hs.1, hs.2.trans ht.2⟩ (G s ω x)
      have := (hq x hx).2
      unfold rate; nlinarith [sq_nonneg (g₂ s (G s ω x)), sq_nonneg ‖G s ω x‖]).trans_eq (setIntegral_const _)
    simp at this
    linarith
  have h0 := (hE 0 ⟨le_rfl, hT.le⟩).add (integrable_const (t * (volume.real Λ * (K * A))))
  obtain ⟨hm, hm0⟩ := hM t ht
  have := integral_mono_ae (hE t ht) (by exact h0.add hm) path
  rw [integral_add (by exact h0) hm, integral_add (hE 0 ⟨le_rfl, hT.le⟩) (integrable_const _), hm0] at this
  simpa [mul_assoc] using this
