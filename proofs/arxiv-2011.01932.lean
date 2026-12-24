import OMAStatements.S_arxiv_2011_01932
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01932.main := by
  intro m μ D h v hm hμ hD hh0 hv0 hh hv h0 v0 hpos
  have hDc : ContinuousOn D (Ioi 0) := hD.continuousOn
  have hcont_h : ContinuousOn h (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with h' | h'
    · subst h'; exact hh0
    · exact (hh t h').continuousAt.continuousWithinAt
  have hcont_v : ContinuousOn v (Ici 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with h' | h'
    · subst h'; exact hv0
    · exact (hv t h').continuousAt.continuousWithinAt
  have hmaps : MapsTo h (Ici 0) (Ioi 0) := by
    intro t ht
    rcases (mem_Ici.mp ht).eq_or_lt with h' | h'
    · subst h'; exact h0
    · exact hpos t h'
  have ha : ContinuousOn (fun t => μ / m * D (h t)) (Ici 0) :=
    continuousOn_const.mul (hDc.comp hcont_h hmaps)
  -- the velocity stays negative
  have hneg : ∀ T : ℝ, 0 ≤ T → v T < 0 := by
    intro T hT
    by_contra hcon
    push Not at hcon
    set S : Set ℝ := Icc 0 T ∩ {t | 0 ≤ v t} with hSdef
    have hSc : IsClosed S := by
      have := (hcont_v.mono (fun x hx => hx.1 : Icc 0 T ⊆ Ici 0)).preimage_isClosed_of_isClosed
        isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
      simpa [hSdef, preimage] using this
    have hSne : S.Nonempty := ⟨T, ⟨⟨hT, le_rfl⟩, hcon⟩⟩
    have hSb : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
    set τ := sInf S with hτdef
    have hτS : τ ∈ S := hSc.csInf_mem hSne hSb
    have hτ0 : 0 ≤ τ := hτS.1.1
    have hτpos : 0 < τ := by
      rcases hτ0.eq_or_lt with h' | h'
      · exfalso
        have := hτS.2
        rw [← h'] at this
        simp only [mem_ofPred_eq] at this
        linarith
      · exact h'
    have hbefore : ∀ t ∈ Ico 0 τ, v t < 0 := by
      intro t ht
      by_contra hc
      push Not at hc
      have : τ ≤ t := csInf_le hSb ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, hc⟩
      linarith [ht.2]
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
      (ha.mono Icc_subset_Ici_self)
    set φ : ℝ → ℝ := fun t => v t * Real.exp (K * t) with hφ
    have hφc : ContinuousOn φ (Icc 0 τ) :=
      (hcont_v.mono Icc_subset_Ici_self).mul (Continuous.continuousOn (by fun_prop))
    have hφd : ∀ t ∈ Ioo 0 τ, HasDerivAt φ
        ((-(μ / m) * D (h t) * v t) * Real.exp (K * t) + v t * (Real.exp (K * t) * K)) t := by
      intro t ht
      have h1 := hv t ht.1
      have h2 : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * t) * K) t := by
        have := ((hasDerivAt_id t).const_mul K).exp
        simpa using this
      exact h1.mul h2
    have hanti : AntitoneOn φ (Icc 0 τ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τ) hφc
      · intro t ht
        rw [interior_Icc] at ht
        exact (hφd t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hφd t ht).deriv]
        have hvt : v t < 0 := hbefore t ⟨ht.1.le, ht.2⟩
        have hat : μ / m * D (h t) ≤ K := by
          have := hK t ⟨ht.1.le, ht.2.le⟩
          rw [Real.norm_eq_abs] at this
          exact (le_abs_self _).trans this
        have he : 0 < Real.exp (K * t) := Real.exp_pos _
        have : (-(μ / m) * D (h t) * v t) * Real.exp (K * t) + v t * (Real.exp (K * t) * K)
            = Real.exp (K * t) * (v t * (K - μ / m * D (h t))) := by ring
        rw [this]
        apply mul_nonpos_of_nonneg_of_nonpos he.le
        exact mul_nonpos_of_nonpos_of_nonneg hvt.le (by linarith)
    have := hanti ⟨le_rfl, hτ0⟩ ⟨hτ0, le_rfl⟩ hτ0
    simp only [hφ, mul_zero, Real.exp_zero, mul_one] at this
    have hvτ : 0 ≤ v τ := hτS.2
    have : 0 ≤ v τ * Real.exp (K * τ) := mul_nonneg hvτ (Real.exp_pos _).le
    linarith
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) hcont_h
  intro x hx
  rw [interior_Ici] at hx
  rw [(hh x hx).deriv]
  exact hneg x (le_of_lt hx)
