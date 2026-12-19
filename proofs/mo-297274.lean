import OMAStatements.S_mo_297274

-- Problem: length and trace asymptotics (MathOverflow 297274)
-- Upstream: statements/mo-297274.lean (declaration OMA.S_mo_297274.main)
-- Since |T| + 2 = (e^(L/4) + e^(-L/4))^2, we have L ≤ 2 log(|T| + 2) ≤ L + 2 log 4.
-- Either side of the equivalence bounds the diverging sum over F by a multiple of r,
-- so r → ∞ and the bounded difference divided by r tends to 0.

open Filter Topology Real

theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL hT hsum r hr v hv
  have hlow : ∀ s i, L s i ≤ 2 * Real.log (|T s i| + 2) := by
    intro s i
    have h1 : Real.exp (L s i / 2) ≤ |T s i| + 2 := by
      rw [hT, Real.cosh_eq]
      have := Real.exp_pos (-(L s i / 2))
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hup : ∀ s i, 2 * Real.log (|T s i| + 2) ≤ L s i + 2 * Real.log 4 := by
    intro s i
    have hx : 0 ≤ L s i / 2 := by linarith [hL s i]
    have e1 : Real.exp (-(L s i / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    have e2 : 1 ≤ Real.exp (L s i / 2) := Real.one_le_exp hx
    have h1 : |T s i| + 2 ≤ 4 * Real.exp (L s i / 2) := by
      rw [hT, Real.cosh_eq]
      linarith
    have hpos : 0 < |T s i| + 2 := by positivity
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  have key : ∀ Y : A → I → ℝ, (∀ s i, L s i ≤ Y s i) →
      (∀ i, Tendsto (fun s => Y s i / r s) p (𝓝 (v i))) → Tendsto r p atTop := by
    intro Y hY h
    have hev : ∀ᶠ s in p, ∀ i ∈ F, Y s i / r s ≤ v i + 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact (h i).eventually (eventually_le_nhds (by linarith : v i < v i + 1))
    set C := max (∑ i ∈ F, (v i + 1)) 1 with hCdef
    have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h2 : Tendsto (fun s => (∑ i ∈ F, L s i) / C) p atTop := hsum.atTop_div_const hC
    refine tendsto_atTop_mono' p ?_ h2
    filter_upwards [hev] with s hs
    rw [div_le_iff₀ hC]
    have h3 : ∑ i ∈ F, L s i ≤ (∑ i ∈ F, (v i + 1)) * r s := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have := hs i hi
      rw [div_le_iff₀ (hr s)] at this
      linarith [hY s i]
    have h4 : (∑ i ∈ F, (v i + 1)) * r s ≤ C * r s :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hr s).le
    linarith [mul_comm C (r s)]
  have hdiff : Tendsto r p atTop → ∀ i,
      Tendsto (fun s => (2 * Real.log (|T s i| + 2) - L s i) / r s) p (𝓝 0) := by
    intro hr' i
    have h0 : Tendsto (fun s => 2 * Real.log 4 / r s) p (𝓝 0) :=
      tendsto_const_nhds.div_atTop hr'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    · intro s
      exact div_nonneg (by linarith [hlow s i]) (hr s).le
    · intro s
      exact div_le_div_of_nonneg_right (by linarith [hup s i]) (hr s).le
  constructor
  · intro h
    have hr' := key L (fun _ _ => le_rfl) h
    intro i
    have := (h i).add (hdiff hr' i)
    rw [add_zero] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    have := (hr s).ne'
    field_simp
    ring
  · intro h
    have hr' := key _ hlow h
    intro i
    have := (h i).sub (hdiff hr' i)
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    have := (hr s).ne'
    field_simp
    ring
