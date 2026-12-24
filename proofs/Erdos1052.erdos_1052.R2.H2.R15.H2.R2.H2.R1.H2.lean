import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R2.H2.R6.H2.R2.lean#L63-L85 (via LTS Wiki)
private lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt

private lemma bounded_first :
    ∀ A B k : ℕ, 0 < A → 0 < B → ∃ M : ℕ,
      ∀ x : ℕ, 0 < x → ∀ S : Finset ℕ, S.card ≤ k → (∀ p ∈ S, 0 < p) →
        (x+1)*A*(∏ p ∈ S, (1+p)) = B*x*∏ p ∈ S, p → x ≤ M := by
  classical
  intro A B K hA _hB
  have bounds (k : ℕ) := ((finite_product_level (k + 1) ((B : ℚ) / A)).image
    (fun y => y 0)).bddAbove
  choose M hM using bounds
  refine ⟨(Finset.range (K + 1)).sup M, ?_⟩
  intro x hx S hk hS he
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let y : Fin (S.card + 1) → ℕ := Fin.cons x (fun j => (e j).val)
  have hy (j) : 0 < y j := by
    cases j using Fin.cases with
    | zero => exact hx
    | succ j => simpa [y] using hS _ (e j).property
  have transport (f : ℕ → ℕ) : (∏ j, f (y j)) = f x * ∏ i ∈ S, f i := by
    rw [Fin.prod_univ_succ]
    simp only [y, Fin.cons_zero, Fin.cons_succ]
    rw [e.prod_comp (fun i => f i.val), Finset.prod_coe_sort S f]
  have he' : (∏ j, (1 + y j)) * A = B * ∏ j, y j := by
    rw [transport (fun a => 1 + a), show (∏ j, y j) = x * ∏ i ∈ S, i from transport id,
      add_comm 1 x, ← mul_assoc B, ← he]
    ac_rfl
  apply le_trans _ (Finset.le_sup (f := M) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  apply hM S.card
  refine ⟨y, ⟨hy, ?_⟩, rfl⟩
  calc
    _ = ∏ i, ((1 + (y i : ℚ)) / y i) := by
      apply Finset.prod_congr rfl
      intro i _
      have h : (y i : ℚ) ≠ 0 := by exact_mod_cast (hy i).ne'
      field_simp
      ring
    _ = (B : ℚ) / A := by
      rw [Finset.prod_div_distrib, div_eq_div_iff]
      · exact_mod_cast he'
      · exact_mod_cast (Finset.prod_pos (s := Finset.univ) (f := y) (fun i _ => hy i)).ne'
      · exact_mod_cast hA.ne'

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R1.H2 := by
  intro c N hc _
  let A := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun q _ => by positivity
  obtain ⟨M, hM⟩ := bounded_first A (2*c) N hA (Nat.mul_pos (by decide) hc.pos)
  refine ⟨M, ?_⟩
  intro k _ large b u S _ _ primes balance hN
  have shift : u = (2^(2*k)+1)*A :=
    FixedCoreOddLayers.sigma_power_two_times (a := 2*k) (by omega) hc hc.pos.ne'
  rw [shift] at balance
  change (2^(2*k)+1)*A*(∏ p ∈ S, (1+p)) = 2*(2^(2*k)*c)*∏ p ∈ S, p at balance
  have bound := hM (2^(2*k)) (by positivity) S hN (fun p hp => (primes p hp).1.pos)
    (balance.trans (by ac_rfl))
  have hk : 2*k < 2^(2*k) := Nat.lt_two_pow_self
  omega
