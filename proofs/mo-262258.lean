import OMAStatements.S_mo_262258

-- Problem: mo-262258
-- Statement: statements/mo-262258.lean (declaration OMA.S_mo_262258.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory in
theorem mo262258_sum_eq {Ω : Type*} {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (hx : ∀ i j ω, x j i ω = star (x i j ω)) (ω : Ω) :
    ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2),
        (if p.1 = p.2 then (1:ℝ) else 2) * OMA.S_mo_262258.square x p ω := by
  classical
  have hg : ∀ p : Fin n × Fin n, (x p.1 p.2 ω * x p.2 p.1 ω).re = OMA.S_mo_262258.square x p ω := by
    intro p
    rw [hx p.1 p.2 ω]
    simp [OMA.S_mo_262258.square, Complex.mul_conj, Complex.normSq_apply, mul_comm]
  have hsw : ∀ p : Fin n × Fin n,
      OMA.S_mo_262258.square x p.swap ω = OMA.S_mo_262258.square x p ω := by
    intro p
    simp only [OMA.S_mo_262258.square, Prod.fst_swap, Prod.snd_swap]
    rw [hx p.1 p.2 ω]
    simp
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re =
      ∑ p : Fin n × Fin n, OMA.S_mo_262258.square x p ω := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hg (i, j)))
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 ≤ p.2)]
  have h2 : ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ p.1 ≤ p.2),
      OMA.S_mo_262258.square x p ω =
      ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)).filter
        (fun p => p.1 ≠ p.2), OMA.S_mo_262258.square x p ω := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      refine ⟨(not_le.1 hp).le, ?_⟩
      exact (not_le.1 hp).ne
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact not_le.2 (lt_of_le_of_ne hp.1 hp.2)
    · intro p _; simp
    · intro p _; simp
    · intro p _; exact (hsw p).symm
  rw [h2, Finset.sum_filter (s := Finset.filter (fun p : Fin n × Fin n => p.1 ≤ p.2) Finset.univ) (p := fun p => p.1 ≠ p.2)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : p.1 = p.2 <;> simp [h]
  ring

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hx
  refine ⟨fun k _ hw => ?_, fun hsq hind => ?_⟩
  · exact variance_fun_sum (X := fun w => OMA.S_mo_262258.walk x w) (μ := μ) hw
  · classical
    set U := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2) with hU
    set c : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then (1:ℝ) else 2 with hc
    have hfun : (fun ω => ∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
        ∑ p ∈ U, (fun ω => c p * OMA.S_mo_262258.square x p ω) := by
      funext ω
      rw [mo262258_sum_eq x hx ω, Finset.sum_apply]
    rw [hfun]
    have hmem : ∀ p ∈ U, MemLp (fun ω => c p * OMA.S_mo_262258.square x p ω) 2 μ :=
      fun p _ => (hsq p).const_mul (c p)
    rw [IndepFun.variance_sum hmem]
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [variance_const_mul]
      by_cases h : p.1 = p.2
      · simp [hc, h]
      · simp only [hc, h, if_false]; norm_num
    · intro p hp q hq hpq
      simp only [hU, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      have := (hind p q hp hq hpq).comp (φ := fun t => c p * t) (ψ := fun t => c q * t)
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
      exact this
