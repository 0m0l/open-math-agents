import OMAStatements.S_oeis_a165545

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma not_contains_of_le_three {n : ℕ} (hn : n ≤ 3)
    (σ : Equiv.Perm (Fin n)) (p : Fin 4 → Fin 4) :
    ¬ OMA.S_oeis_a165545.Contains σ p := by
  rintro ⟨f, hf, _⟩
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hf.injective
  simp only [Fintype.card_fin] at hcard
  omega

private lemma a_eq_factorial_of_le_three {n : ℕ} (hn : n ≤ 3) :
    OMA.S_oeis_a165545.a n = Nat.factorial n := by
  unfold OMA.S_oeis_a165545.a
  have hset :
      {σ : Equiv.Perm (Fin n) |
        ¬ OMA.S_oeis_a165545.Contains σ ![1, 2, 3, 0] ∧
        ¬ OMA.S_oeis_a165545.Contains σ ![2, 3, 1, 0]} = Set.univ := by
    ext σ
    simp [not_contains_of_le_three hn]
  rw [hset, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private lemma a_small_values :
    OMA.S_oeis_a165545.a 0 = 1 ∧
    OMA.S_oeis_a165545.a 1 = 1 ∧
    OMA.S_oeis_a165545.a 2 = 2 ∧
    OMA.S_oeis_a165545.a 3 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a_eq_factorial_of_le_three (by omega)]; decide
  · rw [a_eq_factorial_of_le_three (by omega)]; decide
  · rw [a_eq_factorial_of_le_three (by omega)]; decide
  · rw [a_eq_factorial_of_le_three (by omega)]; decide

private def directSum {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

private lemma directSum_apply_castAdd {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (x : Fin m) :
    directSum σ τ (Fin.castAdd n x) = Fin.castAdd n (σ x) := by
  unfold directSum
  rw [← finSumFinEquiv_apply_left]
  simp [finSumFinEquiv_apply_left]

private lemma directSum_apply_natAdd {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (y : Fin n) :
    directSum σ τ (Fin.natAdd m y) = Fin.natAdd m (τ y) := by
  unfold directSum
  rw [← finSumFinEquiv_apply_right]
  simp [finSumFinEquiv_apply_right]

private lemma directSum_injective (m n : ℕ) :
    Function.Injective (fun pair : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) =>
      directSum pair.1 pair.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ heq
  change directSum σ₁ τ₁ = directSum σ₂ τ₂ at heq
  refine Prod.ext (Equiv.ext fun x => Fin.ext ?_) (Equiv.ext fun y => Fin.ext ?_)
  · have h := congrArg (fun ρ => (ρ (Fin.castAdd n x)).val) heq
    simpa [directSum_apply_castAdd] using h
  · dsimp only
    have h := congrArg (fun ρ => (ρ (Fin.natAdd m y)).val) heq
    rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.val_natAdd, Fin.val_natAdd] at h
    omega

private lemma contains_directSum_imp {m n : ℕ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (p : Fin 4 → Fin 4) (hp : p 3 < p 0)
    (hc : OMA.S_oeis_a165545.Contains (directSum σ τ) p) :
    OMA.S_oeis_a165545.Contains σ p ∨ OMA.S_oeis_a165545.Contains τ p := by
  rcases hc with ⟨f, hf_mono, hf_ord⟩
  have hf30 : directSum σ τ (f 3) < directSum σ τ (f 0) := (hf_ord 3 0).mpr hp
  by_cases h3 : (f 3).val < m
  · left
    have hall : ∀ a : Fin 4, (f a).val < m := by
      intro a
      have ha3 : a ≤ 3 := by omega
      rcases eq_or_lt_of_le ha3 with rfl | hlt
      · exact h3
      · exact lt_trans (hf_mono hlt) h3
    let g : Fin 4 → Fin m := fun a => ⟨(f a).val, hall a⟩
    have hfg : ∀ a : Fin 4, f a = Fin.castAdd n (g a) := by
      intro a
      ext
      rfl
    refine ⟨g, ?_, ?_⟩
    · intro a b hab
      exact hf_mono hab
    · intro a b
      rw [← hf_ord a b, hfg a, hfg b, directSum_apply_castAdd, directSum_apply_castAdd]
      simp only [Fin.lt_def, Fin.val_castAdd]
  · right
    have h0 : m ≤ (f 0).val := by
      by_contra h0lt
      have h0lt' : (f 0).val < m := by omega
      let x₀ : Fin m := ⟨(f 0).val, h0lt'⟩
      let y₃ : Fin n := ⟨(f 3).val - m, by omega⟩
      have hf0_eq : f 0 = Fin.castAdd n x₀ := by
        ext
        rfl
      have hf3_eq : f 3 = Fin.natAdd m y₃ := by
        ext
        simp [y₃]
        omega
      rw [hf0_eq, hf3_eq, directSum_apply_castAdd, directSum_apply_natAdd] at hf30
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hf30
      have := (σ x₀).isLt
      omega
    have hall : ∀ a : Fin 4, m ≤ (f a).val := by
      intro a
      have h0a : (0 : Fin 4) ≤ a := Fin.zero_le a
      rcases eq_or_lt_of_le h0a with h | hlt
      · rw [← h]
        exact h0
      · exact le_trans h0 (le_of_lt (hf_mono hlt))
    let g : Fin 4 → Fin n := fun a => ⟨(f a).val - m, by have := (f a).isLt; have := hall a; omega⟩
    have hfg : ∀ a : Fin 4, f a = Fin.natAdd m (g a) := by
      intro a
      ext
      have := hall a
      simp [g]
      omega
    refine ⟨g, ?_, ?_⟩
    · intro a b hab
      have hlt : (f a).val < (f b).val := hf_mono hab
      have := hall a
      have := hall b
      simp only [Fin.lt_def, g]
      omega
    · intro a b
      rw [← hf_ord a b, hfg a, hfg b, directSum_apply_natAdd, directSum_apply_natAdd]
      simp only [Fin.lt_def, Fin.val_natAdd]
      omega

private lemma a_mul_le_a_add (m n : ℕ) :
    OMA.S_oeis_a165545.a m * OMA.S_oeis_a165545.a n ≤ OMA.S_oeis_a165545.a (m + n) := by
  unfold OMA.S_oeis_a165545.a
  let S_m := {σ : Equiv.Perm (Fin m) |
    ¬ OMA.S_oeis_a165545.Contains σ ![1, 2, 3, 0] ∧
    ¬ OMA.S_oeis_a165545.Contains σ ![2, 3, 1, 0]}
  let S_n := {τ : Equiv.Perm (Fin n) |
    ¬ OMA.S_oeis_a165545.Contains τ ![1, 2, 3, 0] ∧
    ¬ OMA.S_oeis_a165545.Contains τ ![2, 3, 1, 0]}
  let S_mn := {ρ : Equiv.Perm (Fin (m + n)) |
    ¬ OMA.S_oeis_a165545.Contains ρ ![1, 2, 3, 0] ∧
    ¬ OMA.S_oeis_a165545.Contains ρ ![2, 3, 1, 0]}
  change S_m.ncard * S_n.ncard ≤ S_mn.ncard
  rw [← Set.ncard_prod, ← Set.ncard_image_of_injective (S_m ×ˢ S_n) (directSum_injective m n)]
  refine Set.ncard_le_ncard ?_
  rintro ρ ⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro hc
    rcases contains_directSum_imp σ τ ![1, 2, 3, 0] (by decide) hc with h | h
    · exact hσ.1 h
    · exact hτ.1 h
  · intro hc
    rcases contains_directSum_imp σ τ ![2, 3, 1, 0] (by decide) hc with h | h
    · exact hσ.2 h
    · exact hτ.2 h

private lemma one_le_a (n : ℕ) : 1 ≤ OMA.S_oeis_a165545.a n := by
  induction n with
  | zero =>
    rw [a_small_values.1]
  | succ n ih =>
    have hmul := a_mul_le_a_add n 1
    rw [a_small_values.2.1, mul_one] at hmul
    exact le_trans ih hmul

private lemma six_pow_le_a_three_mul (k : ℕ) :
    6 ^ k ≤ OMA.S_oeis_a165545.a (3 * k) := by
  induction k with
  | zero =>
    simp [a_small_values.1]
  | succ k ih =>
    have hmul := a_mul_le_a_add (3 * k) 3
    rw [a_small_values.2.2.2] at hmul
    have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
    rw [pow_succ, h3]
    exact le_trans (Nat.mul_le_mul_right 6 ih) hmul

private lemma coeff_iterate_deriv' (k : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (OMA.S_oeis_a165545.deriv'^[k] f) =
      (∏ m ∈ Finset.range k, ((n : ℚ) + 1 + (m : ℚ))) * PowerSeries.coeff (n + k) f := by
  induction k generalizing f n with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (OMA.S_oeis_a165545.deriv' f) n]
    unfold OMA.S_oeis_a165545.deriv'
    rw [PowerSeries.coeff_mk, Finset.prod_range_succ]
    have hn : n + k + 1 = n + (k + 1) := by omega
    rw [hn]
    push_cast
    ring

private lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    (((∑ x ∈ s, f x : Polynomial ℚ)) : PowerSeries ℚ) =
      ∑ x ∈ s, ((f x : Polynomial ℚ) : PowerSeries ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma monic_rising_poly (c : ℚ) (k : ℕ) :
    (∏ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ)))).Monic ∧
    (∏ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ)))).natDegree = k := by
  have hmon : ∀ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (c + (m : ℚ))).Monic :=
    fun m _ => Polynomial.monic_X_add_C (c + (m : ℚ))
  refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
  rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
  trans ∑ _i ∈ Finset.range k, 1
  · refine Finset.sum_congr rfl fun m _ => Polynomial.natDegree_X_add_C (c + (m : ℚ))
  · simp

private lemma dfinite_implies_rat_precursive {u : ℕ → ℚ}
    (hdf : OMA.S_oeis_a165545.DFinite (PowerSeries.mk u)) :
    ∃ r : ℕ, ∃ q : Fin (r + 1) → Polynomial ℚ, (∃ j, q j ≠ 0) ∧
      ∀ n : ℕ, ∑ j : Fin (r + 1), (q j).eval (n : ℚ) * u (n + j.val) = 0 := by
  classical
  rcases hdf with ⟨d, p, ⟨i_nz, hi_nz⟩, hode⟩
  let M : ℕ := Finset.univ.sup fun i : Fin (d + 1) => (p i).natDegree
  have hdeg_le : ∀ i : Fin (d + 1), (p i).natDegree ≤ M :=
    fun i => Finset.le_sup (f := fun i : Fin (d + 1) => (p i).natDegree) (Finset.mem_univ i)
  let r : ℕ := M + d
  let rising : ℕ → ℕ → Polynomial ℚ := fun s k =>
    ∏ m ∈ Finset.range k, (Polynomial.X + Polynomial.C (((M - s : ℕ) : ℚ) + 1 + (m : ℚ)))
  let q : Fin (r + 1) → Polynomial ℚ := fun j =>
    ∑ i : Fin (d + 1),
      ∑ s ∈ (Finset.range (M + 1)).filter (fun s => M - s + i.val = j.val),
        Polynomial.C ((p i).coeff s) * rising s i.val
  refine ⟨r, q, ?_, ?_⟩
  · let S : Finset (Fin (d + 1) × ℕ) :=
      (Finset.univ ×ˢ Finset.range (M + 1)).filter (fun x => (p x.1).coeff x.2 ≠ 0)
    have hS_ne : S.Nonempty := by
      have hex : ∃ s, (p i_nz).coeff s ≠ 0 := by
        by_contra hall
        apply hi_nz
        ext s
        by_contra hne
        exact hall ⟨s, hne⟩
      rcases hex with ⟨s₀, hs₀⟩
      have hs₀_le : s₀ ≤ M := le_trans (Polynomial.le_natDegree_of_ne_zero hs₀) (hdeg_le i_nz)
      exact ⟨(i_nz, s₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩, hs₀⟩⟩
    obtain ⟨x₁, hx₁_mem, hx₁_sup⟩ :=
      Finset.exists_mem_eq_sup S hS_ne (fun x => M - x.2 + x.1.val)
    let j_max : ℕ := S.sup (fun x => M - x.2 + x.1.val)
    let S_top : Finset (Fin (d + 1) × ℕ) := S.filter (fun x => M - x.2 + x.1.val = j_max)
    have hStop_ne : S_top.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁_mem, hx₁_sup.symm⟩⟩
    obtain ⟨x_max, hxmax_mem, hxmax_sup⟩ :=
      Finset.exists_mem_eq_sup S_top hStop_ne (fun x => x.1.val)
    rcases x_max with ⟨i_max, s_max⟩
    have hxmax_S : (i_max, s_max) ∈ S := (Finset.mem_filter.mp hxmax_mem).1
    have hxmax_j : M - s_max + i_max.val = j_max := (Finset.mem_filter.mp hxmax_mem).2
    have hs_max_lt : s_max < M + 1 :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxmax_S).1).2
    have hcoeff_nz : (p i_max).coeff s_max ≠ 0 := (Finset.mem_filter.mp hxmax_S).2
    have hj_lt : j_max < r + 1 := by
      have := i_max.isLt
      dsimp [r]
      omega
    let j₀ : Fin (r + 1) := ⟨j_max, hj_lt⟩
    refine ⟨j₀, ?_⟩
    intro hq0
    have hcoeff_q0 : (q j₀).coeff i_max.val = 0 := by rw [hq0, Polynomial.coeff_zero]
    dsimp only [q] at hcoeff_q0
    rw [Polynomial.finsetSum_coeff] at hcoeff_q0
    have hsum_eq :
        (∑ i : Fin (d + 1),
          (∑ s ∈ (Finset.range (M + 1)).filter (fun s => M - s + i.val = j_max),
            Polynomial.C ((p i).coeff s) * rising s i.val).coeff i_max.val) =
        (p i_max).coeff s_max := by
      rw [Finset.sum_eq_single i_max]
      · have hfilt_eq :
            (Finset.range (M + 1)).filter (fun s => M - s + i_max.val = j_max) = {s_max} := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hsM, hjeq⟩
            omega
          · rintro rfl
            exact ⟨hs_max_lt, hxmax_j⟩
        rw [hfilt_eq, Finset.sum_singleton, Polynomial.coeff_C_mul]
        obtain ⟨hmon, hdeg⟩ := monic_rising_poly (((M - s_max : ℕ) : ℚ) + 1) i_max.val
        have hlc : (rising s_max i_max.val).coeff i_max.val = 1 := by
          have hlead : (rising s_max i_max.val).leadingCoeff = 1 := hmon.leadingCoeff
          rw [Polynomial.leadingCoeff] at hlead
          have hd : (rising s_max i_max.val).natDegree = i_max.val := hdeg
          rwa [hd] at hlead
        rw [hlc, mul_one]
      · intro i _ hi_ne
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hs
        rw [Polynomial.coeff_C_mul]
        by_cases hpc : (p i).coeff s = 0
        · rw [hpc, zero_mul]
        · have his_S : (i, s) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hs.1⟩, hpc⟩
          have his_top : (i, s) ∈ S_top := Finset.mem_filter.mpr ⟨his_S, hs.2⟩
          have hi_le : i.val ≤ i_max.val := by
            have hle := Finset.le_sup (f := fun x : Fin (d + 1) × ℕ => x.1.val) his_top
            rw [hxmax_sup] at hle
            exact hle
          have hi_lt : i.val < i_max.val := by
            have hne_val : i.val ≠ i_max.val := fun hv => hi_ne (Fin.ext hv)
            omega
          obtain ⟨_, hdeg⟩ := monic_rising_poly (((M - s : ℕ) : ℚ) + 1) i.val
          have hcz : (rising s i.val).coeff i_max.val = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [rising]; omega)
          rw [hcz, mul_zero]
      · intro him
        exact False.elim (him (Finset.mem_univ i_max))
    exact hcoeff_nz (hsum_eq.symm.trans hcoeff_q0)
  · intro n
    have hc0 : PowerSeries.coeff (n + M)
        (∑ i : Fin (d + 1), ((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] (PowerSeries.mk u))) = 0 := by
      rw [hode, map_zero]
    rw [map_sum] at hc0
    have hterm : ∀ i : Fin (d + 1),
        PowerSeries.coeff (n + M) (((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] (PowerSeries.mk u))) =
        ∑ s ∈ Finset.range (M + 1),
          (p i).coeff s * (rising s i.val).eval (n : ℚ) * u (n + (M - s + i.val)) := by
      intro i
      have hp_sum : p i = ∑ s ∈ Finset.range (M + 1), Polynomial.C ((p i).coeff s) * Polynomial.X ^ s := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using
          Polynomial.as_sum_range' (p i) (M + 1) (Nat.lt_succ_of_le (hdeg_le i))
      conv_lhs => rw [hp_sum]
      rw [coe_poly_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      push_cast
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          if_pos (by omega : s ≤ n + M), coeff_iterate_deriv', PowerSeries.coeff_mk]
      have hsub : n + M - s = n + (M - s) := by omega
      have hidx : n + (M - s) + i.val = n + (M - s + i.val) := by omega
      rw [hsub, hidx]
      have heval : (rising s i.val).eval (n : ℚ) =
          ∏ m ∈ Finset.range i.val, ((((n + (M - s) : ℕ) : ℚ)) + 1 + (m : ℚ)) := by
        dsimp [rising]
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun m _ => ?_
        simp [add_assoc]
      rw [heval]
      ring
    simp_rw [hterm] at hc0
    rw [← hc0]
    dsimp only [q]
    simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    have hpart :
        ∑ j : Fin (r + 1),
          ∑ s ∈ (Finset.range (M + 1)).filter (fun s => M - s + i.val = j.val),
            (Polynomial.C ((p i).coeff s) * rising s i.val).eval (n : ℚ) * u (n + j.val) =
        ∑ s ∈ Finset.range (M + 1),
          (p i).coeff s * (rising s i.val).eval (n : ℚ) * u (n + (M - s + i.val)) := by
      trans ∑ j : Fin (r + 1),
          ∑ s ∈ (Finset.range (M + 1)).filter (fun s => M - s + i.val = j.val),
            (p i).coeff s * (rising s i.val).eval (n : ℚ) * u (n + (M - s + i.val))
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_filter] at hs
        rw [hs.2, Polynomial.eval_mul, Polynomial.eval_C]
      · rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, hsM, _⟩
            exact hsM
          · intro hsM
            have hjlt : M - s + i.val < r + 1 := by
              have := i.isLt
              dsimp [r]
              omega
            exact ⟨⟨M - s + i.val, hjlt⟩, hsM, rfl⟩
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
          rw [Finset.mem_filter] at hs₁ hs₂
          exact hne (Fin.ext (hs₁.2.symm.trans hs₂.2))
    exact hpart.symm

private lemma rat_precursive_implies_int_precursive {u : ℕ → ℤ} {r : ℕ}
    {q : Fin (r + 1) → Polynomial ℚ} (hq_nz : ∃ j, q j ≠ 0)
    (hrec : ∀ n : ℕ, ∑ j : Fin (r + 1), (q j).eval (n : ℚ) * (u (n + j.val) : ℚ) = 0) :
    ∃ qZ : Fin (r + 1) → Polynomial ℤ, (∃ j, qZ j ≠ 0) ∧
      ∀ n : ℕ, ∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) = 0 := by
  classical
  let D : ℕ := ∏ j : Fin (r + 1), ∏ k ∈ (q j).support, ((q j).coeff k).den
  have hD_pos : 0 < D := by
    refine Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => ((q j).coeff k).pos
  let qZ : Fin (r + 1) → Polynomial ℤ := fun j =>
    ∑ k ∈ (q j).support,
      Polynomial.monomial k (((D / ((q j).coeff k).den : ℕ) : ℤ) * ((q j).coeff k).num)
  have hmap : ∀ j : Fin (r + 1),
      Polynomial.map (Int.castRingHom ℚ) (qZ j) = Polynomial.C (D : ℚ) * q j := by
    intro j
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    dsimp only [qZ]
    rw [Polynomial.finsetSum_coeff, map_sum]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k ∈ (q j).support
    · rw [Finset.sum_eq_single k
            (fun b _ hb => by rw [if_neg hb, map_zero])
            (fun h => False.elim (h hk)),
          if_pos rfl]
      have hdvd_inner : ((q j).coeff k).den ∣ ∏ m ∈ (q j).support, ((q j).coeff m).den :=
        Finset.dvd_prod_of_mem _ hk
      have hdvd_D : ((q j).coeff k).den ∣ D :=
        dvd_trans hdvd_inner (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      rcases hdvd_D with ⟨t, ht⟩
      have hden_pos : 0 < ((q j).coeff k).den := ((q j).coeff k).pos
      have hdiv : D / ((q j).coeff k).den = t := by
        rw [ht, Nat.mul_div_cancel_left t hden_pos]
      rw [hdiv]
      simp only [Int.coe_castRingHom]
      push_cast
      have hrat : (((q j).coeff k).den : ℚ) * (q j).coeff k = (((q j).coeff k).num : ℚ) := by
        rw [mul_comm]
        exact Rat.mul_den_eq_num ((q j).coeff k)
      have hDt : (D : ℚ) = (((q j).coeff k).den : ℚ) * (t : ℚ) := by exact_mod_cast ht
      rw [hDt]
      calc
        (t : ℚ) * (((q j).coeff k).num : ℚ) = (t : ℚ) * ((((q j).coeff k).den : ℚ) * (q j).coeff k) := by
          rw [hrat]
        _ = (((q j).coeff k).den : ℚ) * (t : ℚ) * (q j).coeff k := by ring
    · have hk0 : (q j).coeff k = 0 := by
        by_contra hnz
        exact hk (Polynomial.mem_support_iff.mpr hnz)
      have hsum0 :
          ∑ b ∈ (q j).support,
            (Int.castRingHom ℚ) (if b = k then (((D / ((q j).coeff b).den : ℕ) : ℤ) * ((q j).coeff b).num) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbk : b ≠ k := fun heq => hk (heq ▸ hb)
        rw [if_neg hbk, map_zero]
      rw [hsum0, hk0, mul_zero]
  refine ⟨qZ, ?_, ?_⟩
  · rcases hq_nz with ⟨j₀, hj₀⟩
    refine ⟨j₀, ?_⟩
    intro h0
    have hm := hmap j₀
    rw [h0, Polynomial.map_zero] at hm
    have hD_ne : (Polynomial.C (D : ℚ)) ≠ 0 := by
      simp [Nat.pos_iff_ne_zero.mp hD_pos]
    rcases mul_eq_zero.mp hm.symm with h | h
    · exact hD_ne h
    · exact hj₀ h
  · intro n
    have hz : ((∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) : ℤ) : ℚ) = 0 := by
      push_cast
      have heval : ∀ j : Fin (r + 1),
          (((qZ j).eval (n : ℤ) : ℤ) : ℚ) = (D : ℚ) * (q j).eval (n : ℚ) := by
        intro j
        have hm := congrArg (Polynomial.eval (n : ℚ)) (hmap j)
        rw [Polynomial.eval_mul, Polynomial.eval_C] at hm
        have hcast : (Polynomial.map (Int.castRingHom ℚ) (qZ j)).eval (n : ℚ) =
            (((qZ j).eval (n : ℤ) : ℤ) : ℚ) := by
          simp
        exact hcast.symm.trans hm
      calc
        ∑ j : Fin (r + 1), (((qZ j).eval (n : ℤ) : ℤ) : ℚ) * (u (n + j.val) : ℚ)
            = ∑ j : Fin (r + 1), (D : ℚ) * ((q j).eval (n : ℚ) * (u (n + j.val) : ℚ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [heval j, mul_assoc]
        _ = (D : ℚ) * ∑ j : Fin (r + 1), (q j).eval (n : ℚ) * (u (n + j.val) : ℚ) := by
          rw [← Finset.mul_sum]
        _ = 0 := by rw [hrec n, mul_zero]
    exact_mod_cast hz

private lemma deriv'_add (g₁ g₂ : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (g₁ + g₂) =
      OMA.S_oeis_a165545.deriv' g₁ + OMA.S_oeis_a165545.deriv' g₂ := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp [mul_add]

private lemma deriv'_zero : OMA.S_oeis_a165545.deriv' 0 = 0 := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp

private lemma deriv'_C_mul (c : ℚ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (PowerSeries.C c * g) =
      PowerSeries.C c * OMA.S_oeis_a165545.deriv' g := by
  ext n
  unfold OMA.S_oeis_a165545.deriv'
  simp [mul_left_comm]

private lemma deriv'_X_pow_mul (k : ℕ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' (PowerSeries.X ^ k * g) =
      PowerSeries.C (k : ℚ) * PowerSeries.X ^ (k - 1) * g +
        PowerSeries.X ^ k * OMA.S_oeis_a165545.deriv' g := by
  rcases k with _ | k
  · simp
  · ext n
    unfold OMA.S_oeis_a165545.deriv'
    rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul']
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', Nat.add_sub_cancel]
    by_cases hkn : k + 1 ≤ n
    · rw [if_pos (by omega : k + 1 ≤ n + 1), if_pos (by omega : k ≤ n), if_pos hkn]
      have h1 : n + 1 - (k + 1) = n - k := by omega
      have h2 : n - (k + 1) + 1 = n - k := by omega
      have hcast : ((n - (k + 1) : ℕ) : ℚ) + 1 = (n : ℚ) - (k : ℚ) := by
        have hsub : n - (k + 1) = n - k - 1 := by omega
        have hk1 : 1 ≤ n - k := by omega
        rw [hsub, Nat.cast_sub hk1, Nat.cast_sub (by omega : k ≤ n)]
        push_cast
        ring
      rw [h1, h2, hcast]
      push_cast
      ring
    · by_cases hkeq : n = k
      · subst hkeq
        simp
      · have hlt : n < k := by omega
        rw [if_neg (by omega : ¬ k + 1 ≤ n + 1), if_neg (by omega : ¬ k ≤ n), if_neg hkn]
        ring

private lemma deriv'_poly_mul (P : Polynomial ℚ) (g : PowerSeries ℚ) :
    OMA.S_oeis_a165545.deriv' ((P : PowerSeries ℚ) * g) =
      ((Polynomial.derivative P : Polynomial ℚ) : PowerSeries ℚ) * g +
        (P : PowerSeries ℚ) * OMA.S_oeis_a165545.deriv' g := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    push_cast
    rw [add_mul, deriv'_add, ih₁, ih₂, Polynomial.derivative_add]
    push_cast
    ring
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    push_cast
    rw [mul_assoc, deriv'_C_mul, deriv'_X_pow_mul]
    ring

private def IsDiffOp (D : ℕ) (L : PowerSeries ℚ → PowerSeries ℚ) : Prop :=
  ∃ p : Fin (D + 1) → Polynomial ℚ,
    ∀ h : PowerSeries ℚ,
      L h = ∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] h)

private lemma isDiffOp_id : IsDiffOp 0 id := by
  refine ⟨fun _ => 1, fun h => ?_⟩
  simp

private lemma isDiffOp_zero (D : ℕ) : IsDiffOp D (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => ?_⟩
  simp

private lemma isDiffOp_mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D₁ L) : IsDiffOp D₂ L := by
  induction hD with
  | refl => exact hL
  | @step m _ ih =>
    rcases ih with ⟨p, hp⟩
    refine ⟨fun i => if hi : i.val ≤ m then p ⟨i.val, by omega⟩ else 0, fun h => ?_⟩
    rw [hp h]
    symm
    rw [Fin.sum_univ_castSucc]
    dsimp only
    rw [dif_neg (by rw [Fin.val_last]; omega)]
    simp only [Polynomial.coe_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Fin.castSucc j).val ≤ m := by rw [Fin.val_castSucc]; omega
    rw [dif_pos hj]
    rfl

private lemma isDiffOp_add {D : ℕ} {L₁ L₂ : PowerSeries ℚ → PowerSeries ℚ}
    (h₁ : IsDiffOp D L₁) (h₂ : IsDiffOp D L₂) :
    IsDiffOp D (fun h => L₁ h + L₂ h) := by
  rcases h₁ with ⟨p₁, hp₁⟩
  rcases h₂ with ⟨p₂, hp₂⟩
  refine ⟨fun i => p₁ i + p₂ i, fun h => ?_⟩
  dsimp only
  rw [hp₁ h, hp₂ h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma isDiffOp_poly_mul {D : ℕ} (Q : Polynomial ℚ) {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp D (fun h => (Q : PowerSeries ℚ) * L h) := by
  rcases hL with ⟨p, hp⟩
  refine ⟨fun i => Q * p i, fun h => ?_⟩
  dsimp only
  rw [hp h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma isDiffOp_deriv' {D : ℕ} {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp (D + 1) (fun h => OMA.S_oeis_a165545.deriv' (L h)) := by
  rcases hL with ⟨p, hp⟩
  have hsum : ∀ (k : ℕ) (F : Fin k → PowerSeries ℚ),
      OMA.S_oeis_a165545.deriv' (∑ i : Fin k, F i) = ∑ i : Fin k, OMA.S_oeis_a165545.deriv' (F i) := by
    intro k F
    induction k with
    | zero => simp [deriv'_zero]
    | succ k ih => rw [Fin.sum_univ_castSucc, deriv'_add, ih, Fin.sum_univ_castSucc]
  let q₁ : Fin (D + 2) → Polynomial ℚ :=
    fun i => if hi : i.val ≤ D then Polynomial.derivative (p ⟨i.val, by omega⟩) else 0
  let q₂ : Fin (D + 2) → Polynomial ℚ :=
    fun i => if hi : 1 ≤ i.val then p ⟨i.val - 1, by omega⟩ else 0
  refine ⟨fun i => q₁ i + q₂ i, fun h => ?_⟩
  dsimp only
  rw [hp h, hsum]
  have hstep :
      ∑ i : Fin (D + 1),
        OMA.S_oeis_a165545.deriv' (((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h)) =
      (∑ i : Fin (D + 1),
        ((Polynomial.derivative (p i) : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h)) +
      (∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val + 1] h)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv'_poly_mul, Function.iterate_succ_apply']
  rw [hstep]
  have hs1 :
      ∑ j : Fin (D + 2),
        ((q₁ j : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[j.val] h) =
      ∑ i : Fin (D + 1),
        ((Polynomial.derivative (p i) : Polynomial ℚ) : PowerSeries ℚ) *
          (OMA.S_oeis_a165545.deriv'^[i.val] h) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : q₁ (Fin.last (D + 1)) = 0 := by
      simp [q₁]
    rw [hlast]
    simp only [Polynomial.coe_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hqi : q₁ (Fin.castSucc i) = Polynomial.derivative (p i) := by
      dsimp [q₁]
      rw [if_pos (by omega)]
    rw [hqi, Fin.val_castSucc]
  have hs2 :
      ∑ j : Fin (D + 2),
        ((q₂ j : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[j.val] h) =
      ∑ i : Fin (D + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val + 1] h) := by
    rw [Fin.sum_univ_succ]
    have h0 : q₂ 0 = 0 := by simp [q₂]
    rw [h0]
    simp only [Polynomial.coe_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [q₂]
  rw [← hs1, ← hs2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private lemma isDiffOp_iterate_deriv' (r : ℕ) {D : ℕ} {L : PowerSeries ℚ → PowerSeries ℚ}
    (hL : IsDiffOp D L) : IsDiffOp (D + r) (fun h => OMA.S_oeis_a165545.deriv'^[r] (L h)) := by
  induction r with
  | zero => simpa using hL
  | succ r ih =>
    have hstep := isDiffOp_deriv' ih
    have heq : (fun h => OMA.S_oeis_a165545.deriv' (OMA.S_oeis_a165545.deriv'^[r] (L h))) =
        (fun h => OMA.S_oeis_a165545.deriv'^[r + 1] (L h)) := by
      ext h
      rw [Function.iterate_succ_apply']
    rw [heq] at hstep
    exact hstep

private noncomputable def eulerOp (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.X * OMA.S_oeis_a165545.deriv' g

private lemma coeff_eulerOp (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (eulerOp g) = (m : ℚ) * PowerSeries.coeff m g := by
  unfold eulerOp OMA.S_oeis_a165545.deriv'
  have hX : (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X ^ 1 := (pow_one _).symm
  rw [hX, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_mk]
  split_ifs with hm
  · have hm1 : m - 1 + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
      rw [Nat.cast_sub hm]
      push_cast
      ring
    rw [hm1, hcast]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

private lemma coeff_iterate_eulerOp (k : ℕ) (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (eulerOp^[k] g) = (m : ℚ) ^ k * PowerSeries.coeff m g := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (eulerOp g), coeff_eulerOp, pow_succ]
    ring

private lemma isDiffOp_iterate_eulerOp (k : ℕ) : IsDiffOp k (eulerOp^[k]) := by
  induction k with
  | zero => exact isDiffOp_id
  | succ k ih =>
    have h1 := isDiffOp_deriv' ih
    have h2 := isDiffOp_poly_mul Polynomial.X h1
    have heq : (fun h => ((Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) *
        OMA.S_oeis_a165545.deriv' (eulerOp^[k] h)) = eulerOp^[k + 1] := by
      ext h
      rw [Function.iterate_succ_apply', Polynomial.coe_X]
      rfl
    rwa [heq] at h2

private noncomputable def evalEuler (P : Polynomial ℚ) (g : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    PowerSeries.C (P.coeff k) * (eulerOp^[k] g)

private lemma coeff_evalEuler (P : Polynomial ℚ) (g : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (evalEuler P g) = P.eval (m : ℚ) * PowerSeries.coeff m g := by
  unfold evalEuler
  rw [map_sum]
  have hp_sum : P = ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)
  conv_rhs => rw [hp_sum, Polynomial.eval_finsetSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_C_mul, coeff_iterate_eulerOp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]

private lemma isDiffOp_finset_sum {ι : Type*} (s : Finset ι) (D : ℕ)
    (F : ι → PowerSeries ℚ → PowerSeries ℚ) (hF : ∀ x ∈ s, IsDiffOp D (F x)) :
    IsDiffOp D (fun h => ∑ x ∈ s, F x h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiffOp_zero D
  | @insert a s ha ih =>
    have ha_op := hF a (Finset.mem_insert_self a s)
    have hs_op := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
    have hadd := isDiffOp_add ha_op hs_op
    have heq : (fun h => F a h + ∑ x ∈ s, F x h) = (fun h => ∑ x ∈ insert a s, F x h) := by
      ext h
      rw [Finset.sum_insert ha]
    rwa [heq] at hadd

private lemma isDiffOp_evalEuler (P : Polynomial ℚ) : IsDiffOp P.natDegree (evalEuler P) := by
  unfold evalEuler
  refine isDiffOp_finset_sum (Finset.range (P.natDegree + 1)) P.natDegree _ ?_
  intro k hk
  rw [Finset.mem_range] at hk
  have hk_op := isDiffOp_mono (by omega : k ≤ P.natDegree) (isDiffOp_iterate_eulerOp k)
  simpa using isDiffOp_poly_mul (Polynomial.C (P.coeff k)) hk_op

private lemma exists_nat_eval_ne_zero {P : Polynomial ℤ} (hP : P ≠ 0) :
    ∃ n : ℕ, P.eval (n : ℤ) ≠ 0 := by
  by_contra hall
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinf : (Set.range (fun n : ℕ => (n : ℤ))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  refine hinf.mono ?_
  rintro x ⟨n, rfl⟩
  change P.eval (n : ℤ) = 0
  by_contra hne
  exact hall ⟨n, hne⟩

private lemma int_precursive_implies_dfinite {u : ℕ → ℤ} {r : ℕ}
    {qZ : Fin (r + 1) → Polynomial ℤ} (hq_nz : ∃ j, qZ j ≠ 0)
    (hrec : ∀ n : ℕ, ∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) = 0) :
    OMA.S_oeis_a165545.DFinite (PowerSeries.mk fun n => (u n : ℚ)) := by
  let qQ : Fin (r + 1) → Polynomial ℚ := fun j => Polynomial.map (Int.castRingHom ℚ) (qZ j)
  let P : Fin (r + 1) → Polynomial ℚ := fun j =>
    (qQ j).comp (Polynomial.X - Polynomial.C (j.val : ℚ))
  let M : ℕ := Finset.univ.sup fun j : Fin (r + 1) => (P j).natDegree
  let G : PowerSeries ℚ → PowerSeries ℚ := fun h =>
    ∑ j : Fin (r + 1), PowerSeries.X ^ (r - j.val) * evalEuler (P j) h
  let L : PowerSeries ℚ → PowerSeries ℚ := fun h => OMA.S_oeis_a165545.deriv'^[r] (G h)
  have hG_op : IsDiffOp M G := by
    refine isDiffOp_finset_sum Finset.univ M _ ?_
    intro j _
    have hj_deg : (P j).natDegree ≤ M :=
      Finset.le_sup (f := fun j : Fin (r + 1) => (P j).natDegree) (Finset.mem_univ j)
    have hP_op := isDiffOp_mono hj_deg (isDiffOp_evalEuler (P j))
    have hX_op := isDiffOp_poly_mul (Polynomial.X ^ (r - j.val)) hP_op
    simpa using hX_op
  obtain ⟨p, hp⟩ := isDiffOp_iterate_deriv' r hG_op
  let f : PowerSeries ℚ := PowerSeries.mk fun n => (u n : ℚ)
  have hcoeff_G : ∀ h : PowerSeries ℚ, ∀ n : ℕ,
      PowerSeries.coeff (n + r) (G h) =
        ∑ j : Fin (r + 1), (((qZ j).eval (n : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n + j.val) h := by
    intro h n
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjle : r - j.val ≤ n + r := by omega
    have hsub : n + r - (r - j.val) = n + j.val := by have := j.isLt; omega
    rw [PowerSeries.coeff_X_pow_mul', if_pos hjle, hsub, coeff_evalEuler]
    have hevalP : (P j).eval ((n + j.val : ℕ) : ℚ) = (((qZ j).eval (n : ℤ) : ℤ) : ℚ) := by
      dsimp only [P, qQ]
      rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hnj : (((n + j.val : ℕ) : ℚ) - (j.val : ℚ)) = (n : ℚ) := by
        push_cast
        ring
      rw [hnj]
      simp
    rw [hevalP]
  have hLf : L f = 0 := by
    ext n
    dsimp only [L]
    rw [coeff_iterate_deriv', hcoeff_G f n, map_zero]
    have hsum0 : ∑ j : Fin (r + 1), (((qZ j).eval (n : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n + j.val) f = 0 := by
      dsimp only [f]
      simp only [PowerSeries.coeff_mk]
      have hz : ((∑ j : Fin (r + 1), (qZ j).eval (n : ℤ) * u (n + j.val) : ℤ) : ℚ) = 0 := by
        rw [hrec n, Int.cast_zero]
      simpa using hz
    rw [hsum0, mul_zero]
  have hp_nz : ∃ i, p i ≠ 0 := by
    rcases hq_nz with ⟨j₀, hj₀⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_eval_ne_zero hj₀
    let htest : PowerSeries ℚ := PowerSeries.X ^ (n₀ + j₀.val)
    have hL_ne : L htest ≠ 0 := by
      intro hL0
      have hc : PowerSeries.coeff n₀ (L htest) = 0 := by rw [hL0, map_zero]
      dsimp only [L] at hc
      rw [coeff_iterate_deriv', hcoeff_G htest n₀] at hc
      have hsingle :
          ∑ j : Fin (r + 1), (((qZ j).eval (n₀ : ℤ) : ℤ) : ℚ) * PowerSeries.coeff (n₀ + j.val) htest =
            (((qZ j₀).eval (n₀ : ℤ) : ℤ) : ℚ) := by
        rw [Finset.sum_eq_single j₀]
        · dsimp only [htest]
          have h1 : PowerSeries.X ^ (n₀ + j₀.val) = (PowerSeries.X : PowerSeries ℚ) ^ (n₀ + j₀.val) * 1 :=
            (mul_one _).symm
          rw [h1, PowerSeries.coeff_X_pow_mul', if_pos (le_refl _), Nat.sub_self,
              PowerSeries.coeff_one, if_pos rfl, mul_one]
        · intro j _ hj_ne
          dsimp only [htest]
          have h1 : PowerSeries.X ^ (n₀ + j₀.val) = (PowerSeries.X : PowerSeries ℚ) ^ (n₀ + j₀.val) * 1 :=
            (mul_one _).symm
          rw [h1, PowerSeries.coeff_X_pow_mul']
          split_ifs with hle
          · have hne_sub : n₀ + j.val - (n₀ + j₀.val) ≠ 0 := by
              have hval_ne : j.val ≠ j₀.val := fun hv => hj_ne (Fin.ext hv)
              omega
            rw [PowerSeries.coeff_one, if_neg hne_sub, mul_zero]
          · rw [mul_zero]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j₀))
      rw [hsingle] at hc
      have hprod_pos : 0 < ∏ m ∈ Finset.range r, ((n₀ : ℚ) + 1 + (m : ℚ)) :=
        Finset.prod_pos fun m _ => by positivity
      have heval_nz : (((qZ j₀).eval (n₀ : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hn₀
      exact mul_ne_zero (ne_of_gt hprod_pos) heval_nz hc
    by_contra hall_zero
    apply hL_ne
    have hp_test : L htest = ∑ i : Fin (M + r + 1),
        ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] htest) :=
      hp htest
    rw [hp_test]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi0 : p i = 0 := by
      by_contra hpi
      exact hall_zero ⟨i, hpi⟩
    rw [hi0, Polynomial.coe_zero, zero_mul]
  refine ⟨M + r, p, hp_nz, ?_⟩
  have hp_f : L f = ∑ i : Fin (M + r + 1),
      ((p i : Polynomial ℚ) : PowerSeries ℚ) * (OMA.S_oeis_a165545.deriv'^[i.val] f) :=
    hp f
  exact hp_f.symm.trans hLf

private lemma not_int_precursive_order_zero :
    ¬ ∃ qZ : Fin 1 → Polynomial ℤ, (∃ j, qZ j ≠ 0) ∧
      ∀ n : ℕ, ∑ j : Fin 1, (qZ j).eval (n : ℤ) * (OMA.S_oeis_a165545.a (n + j.val) : ℤ) = 0 := by
  rintro ⟨qZ, ⟨j₀, hj₀⟩, hrec⟩
  have hj0 : j₀ = 0 := Fin.ext (by omega)
  subst hj0
  obtain ⟨n₀, hn₀⟩ := exists_nat_eval_ne_zero hj₀
  have hr := hrec n₀
  rw [Fin.sum_univ_one] at hr
  simp only [Fin.val_zero, add_zero] at hr
  have ha_pos : (0 : ℤ) < (OMA.S_oeis_a165545.a n₀ : ℤ) := by
    have := one_le_a n₀
    omega
  exact mul_ne_zero hn₀ (ne_of_gt ha_pos) hr

private lemma main_from_hyps
    (h1 : ¬ ∃ q : Fin 2 → Polynomial ℤ, (∃ j, q j ≠ 0) ∧
      ∀ n : ℕ, (q 0).eval (n : ℤ) * (OMA.S_oeis_a165545.a n : ℤ) +
        (q 1).eval (n : ℤ) * (OMA.S_oeis_a165545.a (n + 1) : ℤ) = 0)
    (h2 : ∀ r : ℕ, 2 ≤ r →
      ¬ ∃ q : Fin (r + 1) → Polynomial ℤ, (∃ j, q j ≠ 0) ∧
        ∀ n : ℕ, ∑ j : Fin (r + 1),
          (q j).eval (n : ℤ) * (OMA.S_oeis_a165545.a (n + j.val) : ℤ) = 0) :
    type_of% @OMA.S_oeis_a165545.main := by
  intro hdf
  let uZ : ℕ → ℤ := fun n => (OMA.S_oeis_a165545.a n : ℤ)
  have hdf' : OMA.S_oeis_a165545.DFinite (PowerSeries.mk fun n => (uZ n : ℚ)) := by
    simpa [uZ] using hdf
  obtain ⟨r, qQ, hqQ_nz, hqQ_rec⟩ := dfinite_implies_rat_precursive hdf'
  obtain ⟨qZ, hqZ_nz, hqZ_rec⟩ := rat_precursive_implies_int_precursive (u := uZ) hqQ_nz hqQ_rec
  rcases r with _ | _ | r'
  · exact not_int_precursive_order_zero ⟨qZ, hqZ_nz, hqZ_rec⟩
  · apply h1
    refine ⟨qZ, hqZ_nz, fun n => ?_⟩
    have hr := hqZ_rec n
    rw [Fin.sum_univ_two] at hr
    simpa [uZ] using hr
  · exact h2 (r' + 2) (by omega) ⟨qZ, hqZ_nz, hqZ_rec⟩

namespace OMA.R_oeis_a165545_R1

/-- Non-existence of a nontrivial first-order (hypergeometric) integer-polynomial linear recurrence for a(n). -/
def H1 : Prop :=
  ¬ ∃ q : Fin 2 → Polynomial ℤ, (∃ j, q j ≠ 0) ∧
    ∀ n : ℕ, (q 0).eval (n : ℤ) * (OMA.S_oeis_a165545.a n : ℤ) +
      (q 1).eval (n : ℤ) * (OMA.S_oeis_a165545.a (n + 1) : ℤ) = 0

/-- Non-existence of a nontrivial integer-polynomial linear recurrence of order r ≥ 2 for a(n). -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ¬ ∃ q : Fin (r + 1) → Polynomial ℤ, (∃ j, q j ≠ 0) ∧
      ∀ n : ℕ, ∑ j : Fin (r + 1),
        (q j).eval (n : ℤ) * (OMA.S_oeis_a165545.a (n + j.val) : ℤ) = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a165545.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a165545.main) :
    H1 ∧ H2 := by
  have _hexp := @six_pow_le_a_three_mul
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq_nz, hrec⟩
    apply hmain
    have hdf := int_precursive_implies_dfinite (r := 1) hq_nz (u := fun n => (OMA.S_oeis_a165545.a n : ℤ))
      (fun n => by rw [Fin.sum_univ_two]; simpa using hrec n)
    simpa using hdf
  · intro r _
    rintro ⟨q, hq_nz, hrec⟩
    apply hmain
    have hdf := int_precursive_implies_dfinite hq_nz (u := fun n => (OMA.S_oeis_a165545.a n : ℤ)) hrec
    simpa using hdf

end OMA.R_oeis_a165545_R1
