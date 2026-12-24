import OMAStatements.S_arxiv_2104_05842
import Mathlib

namespace OMA_H_S
open scoped BigOperators

theorem orbit (X : Type) (O : Finset X) (N k : ℕ) (hN : 1 ≤ N)
    (B : Fin N → Set X) (x : Fin N → Fin k → X → ℂ) (C h : ℝ)
    [∀ α, DecidablePred (· ∈ B α)]
    (hO : O.Nonempty) (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hcov : ∀ s ∈ O, ∃ α : Fin N, s ∈ B α)
    (hx : ∀ α : Fin N, ∀ s ∈ O.filter (· ∈ B α), ∀ i : Fin k, 0 < ‖x α i s‖ ∧ ‖x α i s‖ < 1)
    (hs : ∀ α : Fin N, ∀ i : Fin k,
      ∑ s ∈ O.filter (· ∈ B α), (-Real.log ‖x α i s‖) ≤ C * (O.card : ℝ) * h) :
    ∃ α : Fin N, ∀ (d : DecidablePred (fun s => ∀ i : Fin k,
        Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h)) < ‖x α i s‖ ∧ ‖x α i s‖ < 1)),
      O.card ≤ 2 * N * ((O.filter (· ∈ B α)).filter (fun s => ∀ i : Fin k,
        Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h)) < ‖x α i s‖ ∧ ‖x α i s‖ < 1)).card := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hpig : ∃ α : Fin N, O.card ≤ N * (O.filter (· ∈ B α)).card := by
    by_contra hc
    push Not at hc
    have h1 : O.card ≤ ∑ α : Fin N, (O.filter (· ∈ B α)).card := by
      refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
      intro s hs'
      obtain ⟨α, hα⟩ := hcov s hs'
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨α, hs', hα⟩
    have h2 : ∑ α : Fin N, N * (O.filter (· ∈ B α)).card < ∑ _α : Fin N, O.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun α _ => hc α)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact absurd (Nat.lt_of_mul_lt_mul_left h2) (not_lt.mpr h1)
  obtain ⟨α, hα⟩ := hpig
  refine ⟨α, fun d => ?_⟩
  set Oa := O.filter (· ∈ B α) with hOa
  set P : X → Prop := fun s => ∀ i : Fin k,
        Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h)) < ‖x α i s‖ ∧ ‖x α i s‖ < 1 with hP
  have hsplit := Finset.card_filter_add_card_filter_not (s := Oa) P
  have hbad : 2 * N * (Oa.filter (fun s => ¬ P s)).card ≤ O.card := by
    set bad := Oa.filter (fun s => ¬ P s) with hbd
    have hsub : bad ⊆ Oa := Finset.filter_subset _ _
    have hnn : ∀ s ∈ Oa, ∀ i, 0 ≤ -Real.log ‖x α i s‖ := by
      intro s hs' i
      have := hx α s hs' i
      have := Real.log_neg this.1 this.2
      linarith
    have hbig : ∀ s ∈ bad, 2 * (k : ℝ) * (N : ℝ) * C * h ≤ ∑ i, -Real.log ‖x α i s‖ := by
      intro s hs'
      rw [hbd, Finset.mem_filter] at hs'
      obtain ⟨h1, h2⟩ := hs'
      simp only [hP, not_forall] at h2
      obtain ⟨i, hi⟩ := h2
      have hi' : ‖x α i s‖ ≤ Real.exp (-(2 * (k : ℝ) * (N : ℝ) * C * h)) := by
        by_contra hc
        exact hi ⟨not_le.mp hc, (hx α s h1 i).2⟩
      have := Real.log_le_log (hx α s h1 i).1 hi'
      rw [Real.log_exp] at this
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => hnn s h1 j) (Finset.mem_univ i))
      linarith
    have htot : (bad.card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h) ≤ (k : ℝ) * (C * (O.card : ℝ) * h) := by
      calc (bad.card : ℝ) * (2 * (k : ℝ) * (N : ℝ) * C * h)
          = ∑ _s ∈ bad, (2 * (k : ℝ) * (N : ℝ) * C * h) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ bad, ∑ i, -Real.log ‖x α i s‖ := Finset.sum_le_sum hbig
        _ ≤ ∑ s ∈ Oa, ∑ i, -Real.log ‖x α i s‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun s hs' _ => Finset.sum_nonneg (fun i _ => hnn s hs' i))
        _ = ∑ i, ∑ s ∈ Oa, -Real.log ‖x α i s‖ := Finset.sum_comm
        _ ≤ ∑ _i : Fin k, C * (O.card : ℝ) * h := Finset.sum_le_sum (fun i _ => hs α i)
        _ = (k : ℝ) * (C * (O.card : ℝ) * h) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos bad.card with h0 | h0
    · rw [h0]; simp
    obtain ⟨s, hsb⟩ := Finset.card_pos.mp h0
    have hk : 0 < k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hbd, Finset.mem_filter] at hsb
      apply hsb.2
      intro i
      exact absurd i.2 (by omega)
    have hCh : 0 < C * h := by
      rcases (mul_nonneg hC hh).lt_or_eq with h1 | h1
      · exact h1
      exfalso
      have h2 := hs α ⟨0, hk⟩
      have h3 : C * (O.card : ℝ) * h = 0 := by
        have : C * (O.card : ℝ) * h = (C * h) * O.card := by ring
        rw [this, ← h1, zero_mul]
      rw [h3] at h2
      have h4 : 0 < ∑ s ∈ Oa, -Real.log ‖x α ⟨0, hk⟩ s‖ := by
        refine Finset.sum_pos (fun t ht => ?_) ⟨s, hsub hsb⟩
        have := hx α t ht ⟨0, hk⟩
        have := Real.log_neg this.1 this.2
        linarith
      exact absurd h2 (not_le.mpr h4)
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hpos : 0 < (k : ℝ) * (C * h) := mul_pos hk' hCh
    have : ((2 * N * bad.card : ℕ) : ℝ) ≤ (O.card : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hpos
      push_cast
      nlinarith [htot]
    exact_mod_cast this
  have e : (Oa.filter P).card + (Oa.filter (fun s => ¬ P s)).card = Oa.card := hsplit
  have : 2 * O.card ≤ 2 * N * Oa.card := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hα
  rw [← e, Nat.mul_add] at this
  have goal : O.card ≤ 2 * N * (Oa.filter P).card := by omega
  convert goal

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_05842.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X O N k hN B x C h hO hC hh hcov hx hs ε
    obtain ⟨α, hα⟩ := OMA_H_S.orbit X O N k hN B x C h hO hC hh hcov hx hs
    exact ⟨α, hα _⟩
  · intro X O A f hAO hf
    have hz : ∀ z : ℂ, max 0 (Real.log ‖z⁻¹‖) = max 0 (-Real.log ‖z‖) := by
      intro z; rw [norm_inv, Real.log_inv]
    refine ⟨hz, ?_⟩
    refine le_trans (Finset.sum_le_sum (fun s _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hAO (fun s _ _ => le_max_left _ _))
    rw [hz]; exact le_max_right _ _
  · intro X ι _ S O N k hN B x C h hC hh hdis hU hne hcov hx hs ε inPoly
    have hsub : ∀ j, O j ⊆ S := by
      intro j s hs'
      rw [← hU, Finset.mem_biUnion]
      exact ⟨j, Finset.mem_univ _, hs'⟩
    have key : ∀ j : ι, ∃ α : Fin N,
        (O j).card ≤ 2 * N * ((O j).filter (fun s => inPoly α s)).card := by
      intro j
      obtain ⟨α, hα⟩ := OMA_H_S.orbit X (O j) N k hN B x C h (hne j) hC hh
        (fun s hs' => hcov s (hsub j hs'))
        (fun α s hs' i => by
          rw [Finset.mem_filter] at hs'
          exact hx α s (Finset.mem_filter.mpr ⟨hsub j hs'.1, hs'.2⟩) i)
        (hs j)
      refine ⟨α, le_trans (hα (Classical.decPred _)) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
      intro s hs'
      simp only [Finset.mem_filter] at hs' ⊢
      exact ⟨hs'.1.1, hs'.1.2, hs'.2⟩
    choose a ha using key
    have hcard : S.card = ∑ j, (O j).card := by
      rw [← hU, Finset.card_biUnion hdis]
    have hfil : ∀ (p : X → Prop) [DecidablePred p], (S.filter p).card = ∑ j, ((O j).filter p).card := by
      intro p _
      rw [← hU, Finset.filter_biUnion, Finset.card_biUnion]
      intro i hi j hj hij
      exact Finset.disjoint_filter_filter (hdis hi hj hij)
    have hunion : S.card ≤ 2 * N * (S.filter (fun s => ∃ α : Fin N, inPoly α s)).card := by
      rw [hfil, Finset.mul_sum, hcard]
      refine Finset.sum_le_sum (fun j _ => le_trans (ha j) (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)))
      intro s hs'
      simp only [Finset.mem_filter] at hs' ⊢
      exact ⟨hs'.1, a j, hs'.2⟩
    refine ⟨hunion, ?_⟩
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have h1 : S.card ≤ ∑ α : Fin N, 2 * N * (S.filter (fun s => inPoly α s)).card := by
      have : ∀ α : Fin N, 2 * N * (S.filter (fun s => inPoly α s)).card
          = ∑ j, 2 * N * ((O j).filter (fun s => inPoly α s)).card := by
        intro α; rw [hfil, Finset.mul_sum]
      simp only [this]
      rw [Finset.sum_comm, hcard]
      exact Finset.sum_le_sum (fun j _ => le_trans (ha j)
        (Finset.single_le_sum (f := fun α => 2 * N * ((O j).filter (fun s => inPoly α s)).card)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a j))))
    obtain ⟨α, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun α : Fin N => (S.filter (fun s => inPoly α s)).card) Finset.univ_nonempty
    refine ⟨α, le_trans h1 ?_⟩
    refine le_trans (Finset.sum_le_sum (fun β _ => Nat.mul_le_mul_left (2 * N) (hmax β (Finset.mem_univ _)))) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_of_eq (by ring)
