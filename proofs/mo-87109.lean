import OMAStatements.S_mo_87109

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_87109.main := by
  intro X _ μ _ T hT hTs _ _ n W hW hdisj _ A hA hAfin
  have hmeas (z : ℤ) : Measurable (⇑(T ^ z)) := by
    induction z using Int.induction_on with
    | zero => exact measurable_id
    | succ i ih => rw [zpow_add_one, Equiv.Perm.coe_mul]; exact ih.comp hT.measurable
    | pred i ih => rw [zpow_sub_one, Equiv.Perm.coe_mul]; exact ih.comp hTs
  let B i := A ∩ (T ^ n i) '' W
  have hBm i : MeasurableSet (B i) := hA.inter <| by
    rw [Equiv.image_eq_preimage_symm, ← Equiv.Perm.inv_def, ← zpow_neg]; exact hmeas _ hW
  have hsum : ∑' i, μ (B i) ≠ ⊤ := by
    rw [← measure_iUnion (fun i j h => (hdisj i j h).mono Set.inter_subset_right Set.inter_subset_right) hBm]
    exact ne_top_of_le_ne_top hAfin.ne (measure_mono (Set.iUnion_subset fun i => Set.inter_subset_left))
  have hk (k : ℕ) : ∀ᵐ x ∂μ, ∀ᶠ i in Filter.atTop, x ∉ (⇑T)^[(n i - n k).toNat] ⁻¹' B i :=
    ae_eventually_notMem (ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum fun i =>
      (hT.iterate _).measure_preimage_le _))
  filter_upwards [ae_all_iff.2 hk] with x hx _ k ⟨w, hwW, e⟩
  subst e
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hx k)
  refine (Set.finite_lt_nat N).subset fun i ⟨hlt, hiA⟩ => not_le.1 fun hiN => hN i hiN ?_
  have key : (⇑T)^[(n i - n k).toNat] ((T ^ n k) w) = (T ^ (n i - n k)) ((T ^ n k) w) := by
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  exact ⟨key ▸ hiA, w, hwW, by rw [key, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]⟩
