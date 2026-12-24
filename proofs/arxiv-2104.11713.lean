import OMAStatements.S_arxiv_2104_11713

open scoped BigOperators

lemma OMA.aux_prod_zpow {ι : Type*} (s : Finset ι) (x : ℂˣ) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

lemma OMA.aux_part2 (n : ℕ) (a : Fin (n + 1) → ℕ) (b₀ : ℤ) (b : Fin (n + 1) → ℤ)
    (m : Fin (n + 1) → ℤ) (hm : ∀ i, b₀ = b i + m i * a i) :
    OMA.S_arxiv_2104_11713.CharacterWeight a b₀ b (b₀ - ∑ i, m i) := by
  intro t₀ t ht
  have key : ∀ i, t i ^ b i = t i ^ b₀ * (t₀ * ∏ j, t j) ^ (-m i) := by
    intro i
    have hb : b i = b₀ + (a i : ℤ) * (-m i) := by rw [hm i]; ring
    rw [hb, zpow_add, zpow_mul, zpow_natCast, ht i]
  simp_rw [key]
  rw [Finset.prod_mul_distrib, Finset.prod_zpow, OMA.aux_prod_zpow, Finset.sum_neg_distrib,
    sub_eq_add_neg, zpow_add (t₀ * ∏ j, t j), mul_zpow t₀ (∏ j, t j) b₀, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11713.main := by
  intro n a ha b₀ b
  refine ⟨⟨?_, ?_⟩, OMA.aux_part2 n a b₀ b⟩
  · rintro ⟨u, hu⟩ i
    have h0 : a i ≠ 0 := by have := ha i; omega
    have hp := (Complex.isPrimitiveRoot_exp (a i) h0).isUnit_unit h0
    set ζ := ((Complex.isPrimitiveRoot_exp (a i) h0).isUnit h0).unit
    classical
    have hprod : ∏ j, Pi.mulSingle i ζ j = ζ := by
      rw [Fintype.prod_eq_single i (fun j hj => Pi.mulSingle_eq_of_ne hj _)]; simp
    have hchi : ζ⁻¹ * ∏ j, Pi.mulSingle i ζ j = 1 := by rw [hprod]; simp
    have := hu ζ⁻¹ (Pi.mulSingle i ζ) (by
      intro j
      rw [hchi]
      by_cases hj : j = i
      · subst hj; simpa using hp.pow_eq_one
      · simp [Pi.mulSingle_eq_of_ne hj])
    rw [hchi, one_zpow, Fintype.prod_eq_single i (fun j hj => by
      simp [Pi.mulSingle_eq_of_ne hj])] at this
    simp only [Pi.mulSingle_eq_same, inv_zpow', ← zpow_add] at this
    have h2 := (hp.zpow_eq_one_iff_dvd _).1 this
    have e : b₀ - b i = -(-b₀ + b i) := by ring
    rw [e, dvd_neg]; exact h2
  · intro h
    choose m hm using h
    exact ⟨_, OMA.aux_part2 n a b₀ b m (fun i => by linear_combination hm i)⟩
