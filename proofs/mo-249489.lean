import OMAStatements.S_mo_249489

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  intro X E f l hl hf hs
  have lim (x : X) : ∃ a : ℂ, a ≠ 0 ∧
      Tendsto (fun n : ℕ => f (E^[n] x) / l ^ n) atTop (nhds a) := by
    let u (n : ℕ) := (f (E^[n + 1] x) / f (E^[n] x) - l) / l
    have hu : Summable (fun n => ‖u n‖) := by
      simpa only [u, norm_div] using (hs x).div_const ‖l‖
    have ratio (n : ℕ) : 1 + u n = f (E^[n + 1] x) / f (E^[n] x) / l := by
      unfold u
      rw [sub_div, div_self hl]
      ring
    have hn (n : ℕ) : 1 + u n ≠ 0 := by
      rw [ratio]
      exact div_ne_zero (div_ne_zero (hf _) (hf _)) hl
    refine ⟨f x * ∏' n, (1 + u n), mul_ne_zero (hf x)
      (tprod_one_add_ne_zero_of_summable hn hu), ?_⟩
    have tel (n : ℕ) :
        f x * ∏ i ∈ Finset.range n, (1 + u i) = f (E^[n] x) / l ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ih, ratio, pow_succ]
        field_simp [hf, hl]
    simpa only [tel] using ((multipliable_one_add_of_summable hu).tendsto_prod_tprod_nat.const_mul (f x))
  choose ψ hψ using lim
  refine ⟨ψ, hψ, fun x => tendsto_nhds_unique (hψ (E x)).2 ?_⟩
  have h := ((hψ x).2.comp (tendsto_add_atTop_nat 1)).const_mul l
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Function.iterate_succ_apply, pow_succ]
  field_simp
