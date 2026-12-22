import OMAStatements.S_mo_371093
import Mathlib

/-! Shortening of #156511. Compare the terms on a finite prefix and use
dominated convergence for the rest. No evaluation of the tails is needed. -/

open OMA.S_mo_371093 Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_371093.main := by
  classical
  intro X _ U ho hu
  let w (k : ℕ) := (1 / 2 : ℝ) ^ (k + 1)
  let a (x : X) (k : ℕ) := w k * fn U k x
  have hw : Summable w := by
    simpa [w, pow_succ] using summable_geometric_two.mul_right ((1 / 2 : ℝ))
  have pos (k) : 0 ≤ w k := by unfold w; positivity
  have zero {x k} (h : x ∈ closure (U k)) : a x k = 0 := by
    simp [a, fn, indicator, h]
  have full {x k} (h : x ∉ closure (U k)) : a x k = w k := by
    simp [a, fn, indicator, h]
  have bound (x k) : a x k ∈ Icc 0 (w k) := by
    by_cases h : x ∈ closure (U k)
    · simp [zero h, pos]
    · simp [full h, pos]
  have sum (x) : Summable (a x) :=
    Summable.of_nonneg_of_le (fun k => (bound x k).1) (fun k => (bound x k).2) hw
  -- The first missing closure stays missing, as do all later ones.
  have lower (x : X) : ∀ᶠ y in 𝓝 x, fSum U x ≤ fSum U y := by
    by_cases h : ∃ k, x ∉ closure (U k)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (Nat.find_spec h)] with y hy
      apply (sum x).tsum_le_tsum _ (sum y)
      intro k
      rcases lt_or_ge k (Nat.find h) with hlt | hge
      · rw [zero (not_not.mp (Nat.find_min h hlt))]
        exact (bound y k).1
      · rw [full (show y ∉ closure (U k) from fun h' => hy (closure_mono (hu hge) h'))]
        exact (bound x k).2
    · push Not at h
      refine Eventually.of_forall fun y => (sum x).tsum_le_tsum (fun k => ?_) (sum y)
      exact (zero (h k)).trans_le (bound y k).1
  refine ⟨fun x _ hr => (lower x).mono fun _ h => hr.trans_le h, fun x => le_antisymm ?_ ?_⟩
  · -- Upper bound. Keep the first n terms and allow all later terms their full weight.
    let b (n k : ℕ) := if k < n then a x k else w k
    have dom (n k) : ‖b n k‖ ≤ w k := by
      rw [Real.norm_eq_abs, abs_le]
      unfold b
      split <;> constructor <;> linarith [(bound x k).1, (bound x k).2, pos k]
    have lim : Tendsto (fun n => ∑' k, b n k) atTop (𝓝 (fSum U x)) := by
      refine tendsto_tsum_of_dominated_convergence (f := b) (g := a x) hw
        (fun k => ?_) (Eventually.of_forall dom)
      exact tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn => (if_pos hn).symm)
    -- Any finite prefix has an open set accumulating at x where no term increases.
    have near (n : ℕ) : ∃ V, IsOpen V ∧ x ∈ closure V ∧
        ∀ z ∈ V, ∀ k < n, a z k ≤ a x k := by
      induction n with
      | zero => exact ⟨univ, isOpen_univ, by simp, by simp⟩
      | succ n ih =>
        by_cases hx : x ∈ closure (U n)
        · refine ⟨U n, ho n, hx, fun z hz k hk => ?_⟩
          rw [zero (subset_closure (hu (Nat.le_of_lt_succ hk) hz))]
          exact (bound x k).1
        · obtain ⟨V, hV, hxV, h⟩ := ih
          refine ⟨V, hV, hxV, fun z hz k hk => ?_⟩
          rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hlt
          · rw [full hx]; exact (bound z _).2
          · exact h z hz k hlt
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (continuous_coe_real_ereal.continuousAt.tendsto.comp lim) fun n => ?_
    obtain ⟨V, hV, hxV, h⟩ := near n
    refine iSup₂_le fun s hs => ?_
    obtain ⟨y,hys,hy⟩ := mem_closure_iff_nhds.mp hxV s hs
    refine iInf₂_le_of_le y hys (iInf₂_le_of_le V (hV.mem_nhds hy) (iSup₂_le fun z hz => ?_))
    refine EReal.coe_le_coe_iff.mpr ((sum z).tsum_le_tsum (fun k => ?_) (hw.of_norm_bounded (dom n)))
    unfold b
    split
    · exact h z hz k ‹_›
    · exact (bound z k).2
  · refine le_iSup₂_of_le _ (lower x) (le_iInf₂ fun y hy => le_iInf₂ fun s hs => ?_)
    exact le_iSup₂_of_le y (mem_of_mem_nhds hs) (EReal.coe_le_coe_iff.mpr hy)
