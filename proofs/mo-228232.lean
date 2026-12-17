import OMAStatements.S_mo_228232

namespace OMA.S_mo_228232_Proof

open Filter OMA.S_mo_228232

private noncomputable def resSet (k : ℕ) (S : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k.factorial).filter (fun r => ∃ x ∈ S, x % k.factorial = r)

private noncomputable def resDens (k : ℕ) (S : Set ℕ) : ℝ :=
  ((resSet k S).card : ℝ) / (k.factorial : ℝ)

private noncomputable def buckApprox (n : ℕ) (S : Set ℕ) : ℝ := by
  classical
  exact if n = 0 then 0 else
    (insert n ((Finset.Ico 1 n).filter (fun k =>
      resDens k (S ∩ Set.Icc 1 (n - 1)) < resDens k S))).sup'
      (Finset.insert_nonempty _ _) (fun k => resDens k S)

private lemma resSet_mono {k : ℕ} {S T : Set ℕ} (h : S ⊆ T) :
    resSet k S ⊆ resSet k T := by
  classical
  intro r hr
  simp only [resSet, Finset.mem_filter] at hr ⊢
  rcases hr with ⟨hr1, x, hx, hmod⟩
  exact ⟨hr1, x, h hx, hmod⟩

private lemma resDens_mono {k : ℕ} {S T : Set ℕ} (h : S ⊆ T) :
    resDens k S ≤ resDens k T := by
  unfold resDens
  gcongr
  exact resSet_mono h

private lemma resDens_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (S : Set ℕ) :
    resDens k₂ S ≤ resDens k₁ S := by
  classical
  have hdvd : k₁.factorial ∣ k₂.factorial := Nat.factorial_dvd_factorial hk
  rcases hdvd with ⟨q, hq⟩
  have hm1_pos : 0 < k₁.factorial := Nat.factorial_pos k₁
  have hcard : (resSet k₂ S).card ≤ q * (resSet k₁ S).card := by
    have hsub : resSet k₂ S ⊆
        (resSet k₁ S).biUnion (fun b => (Finset.range q).image (fun j => b + j * k₁.factorial)) := by
      intro r hr
      simp only [resSet, Finset.mem_filter, Finset.mem_range] at hr
      rcases hr with ⟨hr_lt, x, hxS, hmod⟩
      rw [Finset.mem_biUnion]
      refine ⟨r % k₁.factorial, ?_, ?_⟩
      · simp only [resSet, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt r hm1_pos, x, hxS, ?_⟩
        rw [← hmod, hq, Nat.mod_mul_right_mod]
      · rw [Finset.mem_image]
        refine ⟨r / k₁.factorial, ?_, ?_⟩
        · rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hm1_pos]
          linarith [hq]
        · have := Nat.mod_add_div r k₁.factorial
          linarith
    calc (resSet k₂ S).card
        ≤ ((resSet k₁ S).biUnion
            (fun b => (Finset.range q).image (fun j => b + j * k₁.factorial))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ resSet k₁ S, ((Finset.range q).image (fun j => b + j * k₁.factorial)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ resSet k₁ S, q := by
          apply Finset.sum_le_sum
          intro b _
          exact (Finset.card_image_le).trans_eq (Finset.card_range q)
      _ = (resSet k₁ S).card * q := by simp
      _ = q * (resSet k₁ S).card := mul_comm _ _
  unfold resDens
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((resSet k₂ S).card : ℝ) ≤ (q : ℝ) * ((resSet k₁ S).card : ℝ) := by
    exact_mod_cast hcard
  have hqcast : (k₂.factorial : ℝ) = (k₁.factorial : ℝ) * (q : ℝ) := by
    exact_mod_cast hq
  rw [hqcast]
  nlinarith [Nat.cast_nonneg (α := ℝ) k₁.factorial]

private lemma ncard_inter_Icc_le_n (A : Set ℕ) (n : ℕ) :
    ((A ∩ Set.Icc 1 n).ncard : ℝ) ≤ n := by
  have hsub : A ∩ Set.Icc 1 n ⊆ (Finset.Icc 1 n : Set ℕ) := by
    intro x hx
    exact Finset.mem_Icc.mpr hx.2
  have h1 : (A ∩ Set.Icc 1 n).ncard ≤ (Finset.Icc 1 n : Set ℕ).ncard :=
    Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
  exact_mod_cast (h1.trans (by omega))

private lemma density_ratio_le_one (A : Set ℕ) (n : ℕ) :
    ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (by positivity)]
    exact ncard_inter_Icc_le_n A n

private lemma density_ratio_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n := by
  positivity

private lemma upperDensity_nonneg (A : Set ℕ) : 0 ≤ upperDensity A := by
  unfold upperDensity
  apply Filter.le_limsup_of_le
  · exact ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => density_ratio_le_one A n))⟩
  · intro b hb
    rcases hb.exists with ⟨n, hn⟩
    exact (density_ratio_nonneg A n).trans hn

private lemma mem_periodic_union_iff {m : ℕ} (R : Finset ℕ)
    (hR : R ⊆ Finset.range m) {x : ℕ} (hx : 1 ≤ x) :
    x ∈ (⋃ r ∈ R, AP (if r = 0 then m else r) m) ↔ x % m ∈ R := by
  simp only [Set.mem_iUnion, AP, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, k, rfl⟩
    have hr_lt : r < m := Finset.mem_range.mp (hR hr)
    by_cases hr0 : r = 0
    · subst hr0
      simp only [ite_true, Nat.add_mul_mod_self_right, Nat.mod_self]
      exact hr
    · simp only [hr0, ite_false, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      exact hr
  · intro hxm
    refine ⟨x % m, hxm, ?_⟩
    by_cases h0 : x % m = 0
    · simp only [h0, ite_true]
      have hdvd : m ∣ x := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨t, rfl⟩
      have ht : 1 ≤ t := by
        rcases eq_or_ne t 0 with rfl | ht0
        · simp at hx
        · omega
      refine ⟨t - 1, ?_⟩
      zify [ht]
      ring
    · simp only [h0, ite_false]
      refine ⟨x / m, ?_⟩
      have := Nat.mod_add_div x m
      linarith

private lemma div_pred_mul_add_res {m x : ℕ} (hm : 1 ≤ m) (hx : 1 ≤ x) :
    (x - 1) / m * m + (if x % m = 0 then m else x % m) = x := by
  by_cases h0 : x % m = 0
  · simp only [h0, ite_true]
    have hdvd : m ∣ x := Nat.dvd_of_mod_eq_zero h0
    rcases hdvd with ⟨t, rfl⟩
    have ht : 1 ≤ t := by
      rcases eq_or_ne t 0 with rfl | ht0
      · simp at hx
      · omega
    have hmt : 1 ≤ m * t := Nat.mul_pos hm ht
    have hsub : m * t - 1 = (m - 1) + (t - 1) * m := by
      zify [hm, ht, hmt]
      ring
    have hdiv : (m * t - 1) / m = t - 1 := by
      rw [hsub, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]
    zify [ht]
    ring
  · simp only [h0, ite_false]
    have hdm := Nat.div_add_mod x m
    have hml := Nat.mod_lt x hm
    have hsub : x - 1 = (x % m - 1) + (x / m) * m := by
      have h1 : 1 ≤ x % m := Nat.pos_of_ne_zero h0
      zify [hx, h1]
      have : (x : ℤ) = (m : ℤ) * (x / m : ℤ) + (x % m : ℤ) := by exact_mod_cast hdm.symm
      linarith
    have hdiv : (x - 1) / m = x / m := by
      rw [hsub, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hdiv]
    linarith

private lemma card_periodic_block {m : ℕ} (hm : 1 ≤ m) (R : Finset ℕ)
    (hR : R ⊆ Finset.range m) (q : ℕ) :
    ((Finset.Icc 1 (q * m)).filter (fun x => x % m ∈ R)).card = q * R.card := by
  classical
  have hbij : ((Finset.range q) ×ˢ R).card =
      ((Finset.Icc 1 (q * m)).filter (fun x => x % m ∈ R)).card := by
    apply Finset.card_bij (fun p _ => p.1 * m + (if p.2 = 0 then m else p.2))
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨hj, hr⟩
      have hr_lt : p.2 < m := Finset.mem_range.mp (hR hr)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · split_ifs <;> omega
      · split_ifs
        · have : p.1 + 1 ≤ q := by omega
          nlinarith
        · have : p.1 + 1 ≤ q := by omega
          nlinarith
      · split_ifs with h0
        · rw [Nat.mul_add_mod_self_right, Nat.mod_self, ← h0]; exact hr
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]; exact hr
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have hr1 : p₁.2 < m := Finset.mem_range.mp (hR hp₁.2)
      have hr2 : p₂.2 < m := Finset.mem_range.mp (hR hp₂.2)
      have hmod1 : (p₁.1 * m + (if p₁.2 = 0 then m else p₁.2)) % m = p₁.2 := by
        split_ifs with h0
        · rw [Nat.mul_add_mod_self_right, Nat.mod_self, h0]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1]
      have hmod2 : (p₂.1 * m + (if p₂.2 = 0 then m else p₂.2)) % m = p₂.2 := by
        split_ifs with h0
        · rw [Nat.mul_add_mod_self_right, Nat.mod_self, h0]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2]
      have hp2_eq : p₁.2 = p₂.2 := by rw [← hmod1, heq, hmod2]
      have hp1_mul : p₁.1 * m = p₂.1 * m := by
        rw [hp2_eq] at heq
        omega
      have hp1_eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right hm hp1_mul
      exact Prod.ext hp1_eq hp2_eq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hxq⟩, hxm⟩
      refine ⟨((x - 1) / m, x % m), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range]
        refine ⟨?_, hxm⟩
        rw [Nat.div_lt_iff_lt_mul hm]
        omega
      · exact div_pred_mul_add_res hm hx1
  rw [← hbij, Finset.card_product, Finset.card_range]

private lemma tendsto_periodic_density {m : ℕ} (hm : 1 ≤ m) (R : Finset ℕ)
    (hR : R ⊆ Finset.range m) :
    Tendsto (fun n : ℕ =>
      ((((⋃ r ∈ R, AP (if r = 0 then m else r) m) ∩ Set.Icc 1 n).ncard : ℝ) / n))
      atTop (nhds ((R.card : ℝ) / m)) := by
  set A := ⋃ r ∈ R, AP (if r = 0 then m else r) m
  have hncard : ∀ n : ℕ, (A ∩ Set.Icc 1 n).ncard =
      ((Finset.Icc 1 n).filter (fun x => x % m ∈ R)).card := by
    intro n
    have hset : A ∩ Set.Icc 1 n = ↑((Finset.Icc 1 n).filter (fun x => x % m ∈ R)) := by
      ext x
      simp only [Finset.coe_filter, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
        Finset.mem_Icc]
      constructor
      · rintro ⟨hxA, hx1, hxn⟩
        exact ⟨⟨hx1, hxn⟩, (mem_periodic_union_iff R hR hx1).mp hxA⟩
      · rintro ⟨⟨hx1, hxn⟩, hxm⟩
        exact ⟨(mem_periodic_union_iff R hR hx1).mpr hxm, hx1, hxn⟩
    rw [hset, Set.ncard_coe_finset]
  have hbounds : ∀ n : ℕ, 1 ≤ n →
      (((n / m : ℕ) : ℝ) * (R.card : ℝ)) / n ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ∧
      ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ ((((n / m + 1 : ℕ) : ℝ) * (R.card : ℝ)) / n) := by
    intro n hn
    rw [hncard n]
    have hlo : (Finset.Icc 1 (n / m * m)).filter (fun x => x % m ∈ R) ⊆
        (Finset.Icc 1 n).filter (fun x => x % m ∈ R) := by
      apply Finset.filter_subset_filter
      apply Finset.Icc_subset_Icc_right
      exact Nat.div_mul_le_self n m
    have hhi : (Finset.Icc 1 n).filter (fun x => x % m ∈ R) ⊆
        (Finset.Icc 1 ((n / m + 1) * m)).filter (fun x => x % m ∈ R) := by
      apply Finset.filter_subset_filter
      apply Finset.Icc_subset_Icc_right
      have hdm := Nat.div_add_mod n m
      have hml := Nat.mod_lt n hm
      nlinarith
    have h1 := Finset.card_le_card hlo
    have h2 := Finset.card_le_card hhi
    rw [card_periodic_block hm R hR (n / m)] at h1
    rw [card_periodic_block hm R hR (n / m + 1)] at h2
    constructor
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h1
    · apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h2
  have hlo_bound : ∀ n : ℕ, 1 ≤ n →
      (R.card : ℝ) / m - (R.card : ℝ) / n ≤ ((A ∩ Set.Icc 1 n).ncard : ℝ) / n := by
    intro n hn
    have h1 := (hbounds n hn).1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hdiv : (n : ℝ) ≤ (((n / m : ℕ) : ℝ) + 1) * m := by
      have hdm := Nat.div_add_mod n m
      have hml := Nat.mod_lt n hm
      have hcast : (n : ℝ) = (m : ℝ) * ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) := by
        exact_mod_cast hdm.symm
      have hmod_le : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast le_of_lt hml
      linarith
    have hle1 : (R.card : ℝ) / m ≤ (((n / m : ℕ) : ℝ) + 1) * (R.card : ℝ) / n := by
      rw [div_le_div_iff₀ hm_pos hn_pos]
      have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℝ) R.card)
      linarith
    have hle : (R.card : ℝ) / m - (R.card : ℝ) / n ≤ (((n / m : ℕ) : ℝ) * (R.card : ℝ)) / n := by
      rw [add_mul, one_mul, add_div] at hle1
      linarith
    exact hle.trans h1
  have hhi_bound : ∀ n : ℕ, 1 ≤ n →
      ((A ∩ Set.Icc 1 n).ncard : ℝ) / n ≤ (R.card : ℝ) / m + (R.card : ℝ) / n := by
    intro n hn
    have h2 := (hbounds n hn).2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hdiv : ((n / m : ℕ) : ℝ) * m ≤ n := by
      exact_mod_cast Nat.div_mul_le_self n m
    have hle : ((((n / m + 1 : ℕ) : ℝ) * (R.card : ℝ)) / n) ≤
        (R.card : ℝ) / m + (R.card : ℝ) / n := by
      push_cast
      rw [add_mul, one_mul, add_div]
      have h1 : ((n / m : ℕ) : ℝ) * (R.card : ℝ) / n ≤ (R.card : ℝ) / m := by
        rw [div_le_div_iff₀ hn_pos hm_pos]
        have := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℝ) R.card)
        linarith
      linarith
    exact h2.trans hle
  have h_inv : Tendsto (fun n : ℕ => (R.card : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_lo_lim : Tendsto (fun n : ℕ => (R.card : ℝ) / m - (R.card : ℝ) / (n : ℝ))
      atTop (nhds ((R.card : ℝ) / m)) := by
    simpa using tendsto_const_nhds.sub h_inv
  have h_hi_lim : Tendsto (fun n : ℕ => (R.card : ℝ) / m + (R.card : ℝ) / (n : ℝ))
      atTop (nhds ((R.card : ℝ) / m)) := by
    simpa using tendsto_const_nhds.add h_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim
    (Filter.eventually_atTop.mpr ⟨1, hlo_bound⟩)
    (Filter.eventually_atTop.mpr ⟨1, hhi_bound⟩)

private lemma upperDensity_periodic {m : ℕ} (hm : 1 ≤ m) (R : Finset ℕ)
    (hR : R ⊆ Finset.range m) :
    upperDensity (⋃ r ∈ R, AP (if r = 0 then m else r) m) = (R.card : ℝ) / m :=
  (tendsto_periodic_density hm R hR).limsup_eq

private lemma upperBuck_bddBelow (X : Set ℕ) :
    BddBelow {δ : ℝ | ∃ A : Set ℕ, IsAPUnion A ∧ X ⊆ A ∧ δ = upperDensity A} := by
  refine ⟨0, ?_⟩
  rintro δ ⟨A, _, _, rfl⟩
  exact upperDensity_nonneg A

private lemma upperBuck_le_resDens {X : Set ℕ} (hX : ∀ x ∈ X, 1 ≤ x) (k : ℕ) :
    upperBuck X ≤ resDens k X := by
  classical
  set m := k.factorial
  have hm : 1 ≤ m := Nat.factorial_pos k
  set R := resSet k X
  have hR : R ⊆ Finset.range m := Finset.filter_subset _ _
  set A := ⋃ r ∈ R, AP (if r = 0 then m else r) m
  have hAP : IsAPUnion A := by
    refine ⟨R.image (fun r => (if r = 0 then m else r, m)), ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      constructor
      · split_ifs <;> omega
      · exact hm
    · ext x
      simp [A]
  have hsub : X ⊆ A := by
    intro x hx
    rw [mem_periodic_union_iff R hR (hX x hx)]
    simp only [R, resSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt x hm, x, hx, rfl⟩
  have hdens : upperDensity A = resDens k X := by
    rw [upperDensity_periodic hm R hR]
    rfl
  unfold upperBuck
  exact csInf_le (upperBuck_bddBelow X) ⟨A, hAP, hsub, hdens.symm⟩

private lemma exists_resDens_le_upperDensity {X A : Set ℕ} (hAP : IsAPUnion A) (hXA : X ⊆ A) :
    ∃ k ≥ 1, resDens k X ≤ upperDensity A := by
  classical
  rcases hAP with ⟨I, hI, rfl⟩
  set k := max 1 (I.sup Prod.snd)
  have hk1 : 1 ≤ k := le_max_left _ _
  refine ⟨k, hk1, ?_⟩
  set m := k.factorial
  have hm : 1 ≤ m := Nat.factorial_pos k
  set R_A : Finset ℕ := (Finset.range m).filter (fun r => ∃ p ∈ I, r % p.2 = p.1 % p.2)
  have hR_sub : resSet k X ⊆ R_A := by
    intro r hr
    simp only [resSet, Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hr_lt, x, hxX, hxm⟩
    have hxA := hXA hxX
    simp only [Set.mem_iUnion, AP, Set.mem_ofPred_eq] at hxA
    rcases hxA with ⟨p, hpI, t, rfl⟩
    simp only [R_A, Finset.mem_filter, Finset.mem_range]
    refine ⟨hr_lt, p, hpI, ?_⟩
    have hp2_le : p.2 ≤ k := (Finset.le_sup (f := Prod.snd) hpI).trans (le_max_right _ _)
    have hdvd : p.2 ∣ m := Nat.dvd_factorial (hI p hpI).2 hp2_le
    rw [← hxm, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_right]
  have hdens_le : resDens k X ≤ (R_A.card : ℝ) / m := by
    unfold resDens
    gcongr
  set A' := ⋃ r ∈ R_A, AP (if r = 0 then m else r) m
  set M := I.sup Prod.fst
  have hA'_sub : ∀ x ∈ A', M ≤ x → x ∈ ⋃ p ∈ I, AP p.1 p.2 := by
    intro x hxA' hxM
    have hx1 : 1 ≤ x := by
      simp only [A', Set.mem_iUnion, AP, Set.mem_ofPred_eq] at hxA'
      rcases hxA' with ⟨r, _, t, rfl⟩
      split_ifs <;> omega
    have hxm : x % m ∈ R_A := (mem_periodic_union_iff R_A (Finset.filter_subset _ _) hx1).mp hxA'
    simp only [R_A, Finset.mem_filter, Finset.mem_range] at hxm
    rcases hxm with ⟨_, p, hpI, hmod⟩
    have hp2_le : p.2 ≤ k := (Finset.le_sup (f := Prod.snd) hpI).trans (le_max_right _ _)
    have hdvd : p.2 ∣ m := Nat.dvd_factorial (hI p hpI).2 hp2_le
    rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
    have hp1_le : p.1 ≤ x := (Finset.le_sup (f := Prod.fst) hpI).trans hxM
    simp only [Set.mem_iUnion, AP, Set.mem_ofPred_eq]
    refine ⟨p, hpI, (x - p.1) / p.2, ?_⟩
    have hdvd_sub : p.2 ∣ x - p.1 := by
      refine ⟨x / p.2 - p.1 / p.2, ?_⟩
      have h1 := Nat.div_add_mod x p.2
      have h2 := Nat.div_add_mod p.1 p.2
      rw [Nat.mul_sub_left_distrib]
      omega
    have hmul := Nat.mul_div_cancel' hdvd_sub
    rw [mul_comm] at hmul
    omega
  have hncard_le : ∀ n : ℕ, 1 ≤ n →
      ((A' ∩ Set.Icc 1 n).ncard : ℝ) / n - (M : ℝ) / n ≤
        (((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard : ℝ) / n := by
    intro n hn
    rw [← sub_div]
    have hsub_union : A' ∩ Set.Icc 1 n ⊆
        ((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n) ∪ (Finset.Icc 1 M : Set ℕ) := by
      intro x ⟨hxA', hxIcc⟩
      by_cases hxM : M ≤ x
      · left; exact ⟨hA'_sub x hxA' hxM, hxIcc⟩
      · right; exact Finset.mem_Icc.mpr ⟨hxIcc.1, by omega⟩
    have hfin1 : ((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).Finite :=
      (Set.finite_Icc 1 n).subset Set.inter_subset_right
    have hfin2 : (Finset.Icc 1 M : Set ℕ).Finite := Finset.finite_toSet _
    have hcard : (A' ∩ Set.Icc 1 n).ncard ≤
        ((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard + M := by
      calc (A' ∩ Set.Icc 1 n).ncard
          ≤ (((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n) ∪ (Finset.Icc 1 M : Set ℕ)).ncard :=
            Set.ncard_le_ncard hsub_union (hfin1.union hfin2)
        _ ≤ ((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard + (Finset.Icc 1 M : Set ℕ).ncard :=
            Set.ncard_union_le _ _
        _ ≤ ((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard + M := by
            rw [Set.ncard_coe_finset, Nat.card_Icc]
            omega
    have hcast : ((A' ∩ Set.Icc 1 n).ncard : ℝ) - M ≤
        (((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard : ℝ) := by
      have : ((A' ∩ Set.Icc 1 n).ncard : ℝ) ≤
          (((⋃ p ∈ I, AP p.1 p.2) ∩ Set.Icc 1 n).ncard : ℝ) + M := by exact_mod_cast hcard
      linarith
    exact div_le_div_of_nonneg_right hcast (by positivity)
  have hlim_lhs : Tendsto (fun n : ℕ => ((A' ∩ Set.Icc 1 n).ncard : ℝ) / n - (M : ℝ) / n)
      atTop (nhds ((R_A.card : ℝ) / m)) := by
    have h1 := tendsto_periodic_density hm R_A (Finset.filter_subset _ _)
    have h2 : Tendsto (fun n : ℕ => (M : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hRA_le : (R_A.card : ℝ) / m ≤ upperDensity (⋃ p ∈ I, AP p.1 p.2) := by
    rw [← hlim_lhs.limsup_eq]
    unfold upperDensity
    exact Filter.limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, hncard_le⟩)
      (hu := hlim_lhs.isBoundedUnder_ge.isCoboundedUnder_le)
      (hv := ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n =>
        density_ratio_le_one (⋃ p ∈ I, AP p.1 p.2) n))⟩)
  exact hdens_le.trans hRA_le

private lemma exists_resDens_lt_upperBuck_add {X : Set ℕ} (hX : ∀ x ∈ X, 1 ≤ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k ≥ 1, resDens k X < upperBuck X + ε := by
  have hne : {δ : ℝ | ∃ A : Set ℕ, IsAPUnion A ∧ X ⊆ A ∧ δ = upperDensity A}.Nonempty := by
    refine ⟨upperDensity (AP 1 1), AP 1 1, ?_, ?_, rfl⟩
    · refine ⟨{(1, 1)}, by simp, by simp⟩
    · intro x hx
      refine ⟨x - 1, ?_⟩
      have := hX x hx
      omega
  rcases Real.lt_sInf_add_pos hne hε with ⟨δ, ⟨A, hAP, hXA, rfl⟩, hδ⟩
  rcases exists_resDens_le_upperDensity hAP hXA with ⟨k, hk, hk_le⟩
  exact ⟨k, hk, lt_of_le_of_lt hk_le hδ⟩

private lemma eventually_resDens_eq (k : ℕ) (X : Set ℕ) (hX : ∀ x ∈ X, 1 ≤ x) :
    ∃ N : ℕ, ∀ n ≥ N, resDens k (X ∩ Set.Icc 1 n) = resDens k X := by
  classical
  have hpick : ∀ r ∈ resSet k X, ∃ x ∈ X, x % k.factorial = r := by
    intro r hr
    simp only [resSet, Finset.mem_filter] at hr
    exact hr.2
  choose g hgX hgmod using hpick
  set N := (resSet k X).attach.sup (fun r => g r.1 r.2)
  refine ⟨N, fun n hn => ?_⟩
  unfold resDens
  congr 1
  congr 1
  congr 1
  apply Finset.Subset.antisymm (resSet_mono Set.inter_subset_left)
  intro r hr
  simp only [resSet, Finset.mem_filter] at hr ⊢
  refine ⟨hr.1, g r (by simp [resSet, hr]), ?_, hgmod r (by simp [resSet, hr])⟩
  refine ⟨hgX r (by simp [resSet, hr]), hX _ (hgX r (by simp [resSet, hr])), ?_⟩
  have hle : g r (by simp [resSet, hr]) ≤ N :=
    Finset.le_sup (f := fun r : {r // r ∈ resSet k X} => g r.1 r.2)
      (Finset.mem_attach _ ⟨r, by simp [resSet, hr]⟩)
  exact hle.trans hn

private lemma inter_Icc_inter_Icc_pred (X : Set ℕ) (n : ℕ) :
    (X ∩ Set.Icc 1 n) ∩ Set.Icc 1 (n - 1) = X ∩ Set.Icc 1 (n - 1) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hx, _, _⟩, h1, h2⟩
    exact ⟨hx, h1, h2⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨⟨hx, h1, by omega⟩, h1, h2⟩

theorem main_proof : ∃ f : ℕ → Set ℕ → ℝ, ∀ X : Set ℕ, (∀ x ∈ X, 1 ≤ x) →
    ((upperBuck X : ℝ) : EReal) =
      limsup (fun n : ℕ => ((f n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop := by
  refine ⟨buckApprox, fun X hX => le_antisymm ?_ ?_⟩
  · -- Lower bound: upperBuck X ≤ limsup
    apply Filter.le_limsup_of_frequently_le _ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    set k := max 1 N
    have hk1 : 1 ≤ k := le_max_left _ _
    have hN_le : N ≤ k := le_max_right _ _
    classical
    have hex : ∃ n : ℕ, resDens k (X ∩ Set.Icc 1 n) = resDens k X := by
      rcases eventually_resDens_eq k X hX with ⟨M, hM⟩
      exact ⟨M, hM M le_rfl⟩
    set n₀ := Nat.find hex
    have hn₀ : resDens k (X ∩ Set.Icc 1 n₀) = resDens k X := Nat.find_spec hex
    by_cases hle : n₀ ≤ k
    · refine ⟨k, hN_le, ?_⟩
      have hdk : resDens k (X ∩ Set.Icc 1 k) = resDens k X := by
        apply le_antisymm (resDens_mono Set.inter_subset_left)
        rw [← hn₀]
        apply resDens_mono
        exact Set.inter_subset_inter_right X (Set.Icc_subset_Icc_right hle)
      have happrox : resDens k (X ∩ Set.Icc 1 k) ≤ buckApprox k (X ∩ Set.Icc 1 k) := by
        unfold buckApprox
        rw [if_neg (by omega)]
        exact Finset.le_sup' (f := fun j => resDens j (X ∩ Set.Icc 1 k))
          (Finset.mem_insert_self k _)
      have hle_real : upperBuck X ≤ buckApprox k (X ∩ Set.Icc 1 k) :=
        (upperBuck_le_resDens hX k).trans (hdk ▸ happrox)
      exact EReal.coe_le_coe_iff.mpr hle_real
    · push Not at hle
      refine ⟨n₀, hN_le.trans (le_of_lt hle), ?_⟩
      have hn₀_pos : n₀ ≠ 0 := by omega
      have hlt : resDens k (X ∩ Set.Icc 1 (n₀ - 1)) < resDens k (X ∩ Set.Icc 1 n₀) := by
        rw [hn₀]
        have hne : resDens k (X ∩ Set.Icc 1 (n₀ - 1)) ≠ resDens k X :=
          Nat.find_min hex (by omega)
        exact lt_of_le_of_ne (resDens_mono Set.inter_subset_left) hne
      have hmem : k ∈ insert n₀ ((Finset.Ico 1 n₀).filter (fun j =>
          resDens j ((X ∩ Set.Icc 1 n₀) ∩ Set.Icc 1 (n₀ - 1)) <
            resDens j (X ∩ Set.Icc 1 n₀))) := by
        rw [Finset.mem_insert]
        right
        rw [Finset.mem_filter, Finset.mem_Ico, inter_Icc_inter_Icc_pred]
        exact ⟨⟨hk1, hle⟩, hlt⟩
      have happrox : resDens k (X ∩ Set.Icc 1 n₀) ≤ buckApprox n₀ (X ∩ Set.Icc 1 n₀) := by
        unfold buckApprox
        rw [if_neg hn₀_pos]
        exact Finset.le_sup' (f := fun j => resDens j (X ∩ Set.Icc 1 n₀)) hmem
      have hle_real : upperBuck X ≤ buckApprox n₀ (X ∩ Set.Icc 1 n₀) :=
        (upperBuck_le_resDens hX k).trans (hn₀ ▸ happrox)
      exact EReal.coe_le_coe_iff.mpr hle_real
  · -- Upper bound: limsup ≤ upperBuck X
    have hbound : ∀ ε : ℝ, 0 < ε →
        limsup (fun n : ℕ => ((buckApprox n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop ≤
          ((upperBuck X + ε : ℝ) : EReal) := by
      intro ε hε
      rcases exists_resDens_lt_upperBuck_add hX hε with ⟨k₀, _, hk₀_lt⟩
      classical
      have hstab : ∀ k < k₀, ∃ N : ℕ, ∀ n ≥ N, resDens k (X ∩ Set.Icc 1 n) = resDens k X :=
        fun k _ => eventually_resDens_eq k X hX
      choose N_fn hN_fn using hstab
      set N := max k₀ ((Finset.range k₀).attach.sup
        (fun k => N_fn k.1 (Finset.mem_range.mp k.2))) + 1
      have hev : ∀ᶠ n in atTop,
          ((buckApprox n (X ∩ Set.Icc 1 n) : ℝ) : EReal) ≤
            ((upperBuck X + ε : ℝ) : EReal) := by
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn => ?_⟩
        rw [EReal.coe_le_coe_iff]
        have hn_ne : n ≠ 0 := by omega
        unfold buckApprox
        rw [if_neg hn_ne]
        apply Finset.sup'_le
        intro k hk
        rw [Finset.mem_insert] at hk
        rcases hk with hk_eq | hk
        · rw [hk_eq]
          have hk0_le : k₀ ≤ n := by omega
          calc resDens n (X ∩ Set.Icc 1 n)
              ≤ resDens n X := resDens_mono Set.inter_subset_left
            _ ≤ resDens k₀ X := resDens_antitone hk0_le X
            _ ≤ upperBuck X + ε := le_of_lt hk₀_lt
        · rw [Finset.mem_filter, Finset.mem_Ico, inter_Icc_inter_Icc_pred] at hk
          rcases hk with ⟨⟨_, _⟩, hlt⟩
          have hk0_le : k₀ ≤ k := by
            by_contra hlt_k0
            push Not at hlt_k0
            have hNk_le : N_fn k hlt_k0 ≤ n - 1 := by
              have h1 : N_fn k hlt_k0 ≤
                  (Finset.range k₀).attach.sup (fun j => N_fn j.1 (Finset.mem_range.mp j.2)) :=
                Finset.le_sup (f := fun j : {j // j ∈ Finset.range k₀} =>
                  N_fn j.1 (Finset.mem_range.mp j.2))
                  (Finset.mem_attach _ ⟨k, Finset.mem_range.mpr hlt_k0⟩)
              omega
            have h1 := hN_fn k hlt_k0 (n - 1) hNk_le
            have h2 := hN_fn k hlt_k0 n (by omega)
            linarith
          calc resDens k (X ∩ Set.Icc 1 n)
              ≤ resDens k X := resDens_mono Set.inter_subset_left
            _ ≤ resDens k₀ X := resDens_antitone hk0_le X
            _ ≤ upperBuck X + ε := le_of_lt hk₀_lt
      exact Filter.limsup_le_of_le (by isBoundedDefault) hev
    cases hL : limsup (fun n : ℕ => ((buckApprox n (X ∩ Set.Icc 1 n) : ℝ) : EReal)) atTop using EReal.rec with
    | bot => exact bot_le
    | top =>
      have h1 := hbound 1 one_pos
      rw [hL] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      apply le_of_forall_pos_le_add
      intro ε hε
      have h1 := hbound ε hε
      rw [hL, EReal.coe_le_coe_iff] at h1
      exact h1

end OMA.S_mo_228232_Proof

theorem OMA.solution : type_of% @OMA.S_mo_228232.main :=
  OMA.S_mo_228232_Proof.main_proof
