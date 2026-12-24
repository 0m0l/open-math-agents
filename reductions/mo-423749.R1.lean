import OMAStatements.S_mo_423749

/-!
Credit: @bigdegenenergy.
Under CH the three infima are squeezed between the first uncountable cardinal and
 the continuum. Off CH it suffices to transfer non-Q witnesses from the widest
 class (second-countable T₁ spaces) to the narrowest class (separable metrizable
 spaces), without increasing their cardinality.
-/

namespace OMA.R_mo_423749_R1

open OMA.S_mo_423749 (IsQSpace q0Card q1Card q2Card)
open Cardinal
open scoped Cardinal Topology

private theorem real_not_Q : ¬ IsQSpace ℝ := by
  intro h
  have hRat : Set.range ((↑) : ℚ → ℝ) ∈ residual ℝ :=
    residual_of_dense_Gδ (h _) (Rat.denseRange_cast (𝕜 := ℝ))
  have hBoth := Filter.inter_mem hRat eventually_residual_irrational
  obtain ⟨x, ⟨⟨q, rfl⟩, hi⟩⟩ := (dense_of_mem_residual hBoth).nonempty
  exact q.not_irrational hi

private theorem t1_lower_bound (X : Type) [TopologicalSpace X] [T1Space X]
    (h : ¬ IsQSpace X) : ℵ₁ ≤ Cardinal.mk X := by
  apply aleph_one_le_iff.mpr
  apply lt_of_not_ge
  intro hx
  letI : Countable X := mk_le_aleph0_iff.mp hx
  apply h
  intro s
  simpa only [compl_compl] using (Set.to_countable sᶜ).isGδ_compl

private theorem q0_upper_bound : q0Card ≤ 𝔠 := by
  unfold q0Card
  exact csInf_le' ⟨ℝ, inferInstance, inferInstance, inferInstance, real_not_Q, mk_real⟩

private theorem q1_le_q2 : q1Card ≤ q2Card := by
  unfold q1Card q2Card
  apply csInf_le_csInf'
  · exact ⟨𝔠, ℝ, inferInstance, inferInstance, inferInstance, real_not_Q, mk_real⟩
  · rintro c ⟨X, t, hcount, hT2, hQ, hc⟩
    letI : TopologicalSpace X := t
    letI : T2Space X := hT2
    exact ⟨X, t, hcount, inferInstance, hQ, hc⟩

private theorem q2_le_q0 : q2Card ≤ q0Card := by
  unfold q2Card q0Card
  apply csInf_le_csInf'
  · exact ⟨𝔠, ℝ, inferInstance, inferInstance, inferInstance, real_not_Q, mk_real⟩
  · rintro c ⟨X, t, hm, hs, hQ, hc⟩
    let : TopologicalSpace X := t
    have : TopologicalSpace.MetrizableSpace X := hm
    have : TopologicalSpace.SeparableSpace X := hs
    have hT2 : T2Space X := inferInstance
    have hsecond : SecondCountableTopology X := by
      let := TopologicalSpace.pseudoMetrizableSpaceUniformity X
      have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated X
      exact UniformSpace.secondCountable_of_separable X
    exact ⟨X, t, hsecond, hT2, hQ, hc⟩

private theorem aleph_one_le_q1 : ℵ₁ ≤ q1Card := by
  unfold q1Card
  apply le_csInf
  · exact ⟨𝔠, ℝ, inferInstance, inferInstance, inferInstance, real_not_Q, mk_real⟩
  · rintro c ⟨X, t, _, hT1, hQ, hc⟩
    letI : TopologicalSpace X := t
    letI : T1Space X := hT1
    exact hc ▸ t1_lower_bound X hQ

/-- Under CH all three thresholds attain the continuum. -/
def H1 : Prop :=
  Cardinal.continuum.{0} = ℵ₁ → q0Card = 𝔠 ∧ q1Card = 𝔠 ∧ q2Card = 𝔠

/-- Off CH, a non-Q witness of size below the continuum in the second-countable
T₁ class can be replaced by a separable metrizable non-Q witness of no larger
cardinality. At or above the continuum, the real line already suffices. -/
def H2 : Prop :=
  Cardinal.continuum.{0} ≠ ℵ₁ →
    ∀ (X : Type) (t : TopologicalSpace X),
      Cardinal.mk X < 𝔠 → @SecondCountableTopology X t → @T1Space X t → ¬ @IsQSpace X t →
        ∃ (Y : Type) (u : TopologicalSpace Y),
          @TopologicalSpace.MetrizableSpace Y u ∧ @TopologicalSpace.SeparableSpace Y u ∧
            ¬ @IsQSpace Y u ∧ Cardinal.mk Y ≤ Cardinal.mk X

/-- A countable T₁ space is Q, while the real line is not Q by the Baire theorem. -/
theorem continuum_hypothesis_case : H1 := by
  intro hCH
  have hlo : 𝔠 ≤ q1Card := hCH.symm ▸ aleph_one_le_q1
  exact ⟨le_antisymm q0_upper_bound (hlo.trans (q1_le_q2.trans q2_le_q0)),
    le_antisymm (q1_le_q2.trans (q2_le_q0.trans q0_upper_bound)) hlo,
    le_antisymm (q2_le_q0.trans q0_upper_bound) (hlo.trans q1_le_q2)⟩

/-- Combine the CH computation with the non-CH witness-transfer problem. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_423749.main := by
  intro h1 h2
  by_cases hCH : Cardinal.continuum.{0} = ℵ₁
  · obtain ⟨h0, h1', h2'⟩ := h1 hCH
    exact ⟨h1'.trans h0.symm, h2'.trans h0.symm⟩
  · have h01 : q0Card ≤ q1Card := by
      unfold q1Card
      apply le_csInf
      · exact ⟨𝔠, ℝ, inferInstance, inferInstance, inferInstance, real_not_Q, mk_real⟩
      · rintro c ⟨X, t, hcount, hT1, hQ, hc⟩
        rw [← hc]
        by_cases hsmall : Cardinal.mk X < 𝔠
        · obtain ⟨Y, u, hm, hs, hnQ, hle⟩ := h2 hCH X t hsmall hcount hT1 hQ
          have hy : q0Card ≤ Cardinal.mk Y := by
            unfold q0Card
            exact csInf_le' ⟨Y, u, hm, hs, hnQ, rfl⟩
          exact hy.trans hle
        · exact q0_upper_bound.trans (le_of_not_gt hsmall)
    exact ⟨le_antisymm (q1_le_q2.trans q2_le_q0) h01,
      le_antisymm q2_le_q0 (h01.trans q1_le_q2)⟩

end OMA.R_mo_423749_R1
