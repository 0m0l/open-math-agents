import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R2.H1,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R51.H1.R3.H1.R1.H1.R2.H1.lean (LTS 239d1ae). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos142.erdos_142.variants.lower.R51.H1.R3.H1.R1.H1.R2.H1.lean (via LTS Wiki)

-- Step Erdos142.erdos_142.variants.lower.R51.H1.R3.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R51.H1.R3.H1.R1.H1.R2
-- Credit: @longvvy
-- H1 :=

open Filter

private lemma greedy_step_icc {m : ℕ} {A U : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 (2 ^ m))
    (hU_sub : U ⊆ Finset.Icc 1 (2 ^ m))
    (_hA_ne : A.Nonempty) (_hU_ne : U.Nonempty) :
    ∃ s : ℕ, 2 ^ (m + 1) * (U.filter (fun x => ∀ y ∈ A, y + 2 ^ m ≠ x + s)).card ≤
      (2 ^ (m + 1) - A.card) * U.card := by
  classical
  let T := Finset.Ico 1 (2 ^ (m + 1))
  have hT_ne : T.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ]; linarith⟩⟩
  have hT_card : T.card ≤ 2 ^ (m + 1) := by
    rw [Nat.card_Ico]; exact Nat.sub_le _ _
  have hmaps : ∀ p ∈ U ×ˢ A, p.2 + 2 ^ m - p.1 ∈ T := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    have hx' := Finset.mem_Icc.mp (hU_sub hx)
    have hy' := Finset.mem_Icc.mp (hA_sub hy)
    refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
    rw [pow_succ]; omega
  have hsum_eq : (U ×ˢ A).card =
      ∑ s ∈ T, ((U ×ˢ A).filter (fun p => p.2 + 2 ^ m - p.1 = s)).card := by
    simp only [Finset.card_eq_sum_ones]
    exact (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => 1)).symm
  have hfiber_le : ∀ s ∈ T,
      ((U ×ˢ A).filter (fun p => p.2 + 2 ^ m - p.1 = s)).card ≤
        (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card := by
    intro s hs
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpUA, hsub⟩
      rcases Finset.mem_product.mp hpUA with ⟨hx, hy⟩
      have hx' := Finset.mem_Icc.mp (hU_sub hx)
      have hy' := Finset.mem_Icc.mp (hA_sub hy)
      exact Finset.mem_filter.mpr ⟨hx, ⟨p.2, hy, by omega⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨hp₁UA, hsub₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hp₂UA, hsub₂⟩
      rcases Finset.mem_product.mp hp₁UA with ⟨hx₁, hy₁⟩
      rcases Finset.mem_product.mp hp₂UA with ⟨hx₂, hy₂⟩
      have hx₁' := Finset.mem_Icc.mp (hU_sub hx₁)
      have hx₂' := Finset.mem_Icc.mp (hU_sub hx₂)
      have hy₁' := Finset.mem_Icc.mp (hA_sub hy₁)
      have hy₂' := Finset.mem_Icc.mp (hA_sub hy₂)
      ext
      · exact heq
      · omega
  have hsum_le : U.card * A.card ≤
      ∑ s ∈ T, (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card := by
    calc U.card * A.card = (U ×ˢ A).card := (Finset.card_product U A).symm
      _ = ∑ s ∈ T, ((U ×ˢ A).filter (fun p => p.2 + 2 ^ m - p.1 = s)).card := hsum_eq
      _ ≤ ∑ s ∈ T, (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card :=
          Finset.sum_le_sum hfiber_le
  obtain ⟨s, _hsT, hsmax⟩ :=
    Finset.exists_max_image T (fun s => (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card) hT_ne
  have hcov : U.card * A.card ≤
      2 ^ (m + 1) * (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card := by
    have h1 : U.card * A.card ≤
        T.card * (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card := by
      calc U.card * A.card
          ≤ ∑ t ∈ T, (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + t)).card := hsum_le
        _ ≤ ∑ _t ∈ T, (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card :=
            Finset.sum_le_sum (fun t ht => hsmax t ht)
        _ = T.card * (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card := by
            rw [Finset.sum_const, smul_eq_mul]
    exact h1.trans (Nat.mul_le_mul_right _ hT_card)
  have hsplit : (U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card +
      (U.filter (fun x => ¬ ∃ y ∈ A, y + 2 ^ m = x + s)).card = U.card :=
    Finset.card_filter_add_card_filter_not (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)
  have hfilt_eq : U.filter (fun x => ∀ y ∈ A, y + 2 ^ m ≠ x + s) =
      U.filter (fun x => ¬ ∃ y ∈ A, y + 2 ^ m = x + s) := by
    ext x
    simp
  refine ⟨s, ?_⟩
  rw [hfilt_eq]
  have hA_le : A.card ≤ 2 ^ (m + 1) := by
    have h1 : A.card ≤ (Finset.Icc 1 (2 ^ m)).card := Finset.card_le_card hA_sub
    rw [Nat.card_Icc] at h1
    rw [pow_succ]; omega
  zify [hA_le] at hcov ⊢
  have hsplit_z : ((U.filter (fun x => ∃ y ∈ A, y + 2 ^ m = x + s)).card : ℤ) +
      ((U.filter (fun x => ¬ ∃ y ∈ A, y + 2 ^ m = x + s)).card : ℤ) = (U.card : ℤ) := by
    exact_mod_cast hsplit
  nlinarith

private lemma nat_pow_ge_two_mul_icc {N s q : ℕ} (hs : s < N) (hq : N ≤ q * s) :
    2 * (N - s) ^ q ≤ N ^ q := by
  have hbin : ∀ (a b m : ℕ), a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m := by
    intro a b m
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have h1 : a ^ (m + 1) + (m + 1) * a ^ m * b ≤ (a + b) ^ (m + 1) := ih
        calc a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b
            ≤ a * (a ^ (m + 1) + (m + 1) * a ^ m * b) + b * a ^ (m + 1) := by
              ring_nf; nlinarith
          _ ≤ a * (a + b) ^ (m + 1) + b * (a + b) ^ (m + 1) := by
              gcongr
              exact Nat.le_add_right a b
          _ = (a + b) ^ (m + 2) := by ring
  have hN_eq : N - s + s = N := by omega
  have h1 := hbin (N - s) s q
  rw [hN_eq] at h1
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp at hq
    omega
  have ha : (N - s) ^ q ≤ q * (N - s) ^ (q - 1) * s := by
    calc (N - s) ^ q = (N - s) ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq_pos]
      _ = (N - s) ^ (q - 1) * (N - s) := by rw [pow_succ]
      _ ≤ (N - s) ^ (q - 1) * (q * s) := Nat.mul_le_mul_left _ (by omega)
      _ = q * (N - s) ^ (q - 1) * s := by ring
  omega

private lemma greedy_cover_icc {m : ℕ} {A U : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 (2 ^ m))
    (hU_sub : U ⊆ Finset.Icc 1 (2 ^ m))
    (hA_ne : A.Nonempty) (r : ℕ) :
    ∃ shifts : List ℕ, shifts.length = r ∧
      2 ^ ((m + 1) * r) *
        (U.filter (fun x => ∀ s ∈ shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + s)).card ≤
      (2 ^ (m + 1) - A.card) ^ r * U.card := by
  induction r generalizing U with
  | zero =>
    exact ⟨[], rfl, by simp⟩
  | succ r ih =>
    by_cases hU_ne : U.Nonempty
    · obtain ⟨s, hs⟩ := greedy_step_icc hA_sub hU_sub hA_ne hU_ne
      let U' := U.filter (fun x => ∀ y ∈ A, y + 2 ^ m ≠ x + s)
      have hU'_sub : U' ⊆ Finset.Icc 1 (2 ^ m) := (Finset.filter_subset _ _).trans hU_sub
      obtain ⟨shifts, hlen, hrec⟩ := ih hU'_sub
      refine ⟨s :: shifts, by simp [hlen], ?_⟩
      have hfilt : U.filter (fun x => ∀ t ∈ s :: shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + t) =
          U'.filter (fun x => ∀ t ∈ shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + t) := by
        ext x
        simp only [Finset.mem_filter, U', List.mem_cons, forall_eq_or_imp, and_assoc]
      rw [hfilt]
      calc 2 ^ ((m + 1) * (r + 1)) *
            (U'.filter (fun x => ∀ t ∈ shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + t)).card
          = 2 ^ (m + 1) * (2 ^ ((m + 1) * r) *
              (U'.filter (fun x => ∀ t ∈ shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + t)).card) := by
            have hpow : 2 ^ ((m + 1) * (r + 1)) = 2 ^ (m + 1) * 2 ^ ((m + 1) * r) := by
              rw [mul_add, mul_one, pow_add, mul_comm]
            rw [hpow, mul_assoc]
        _ ≤ 2 ^ (m + 1) * ((2 ^ (m + 1) - A.card) ^ r * U'.card) :=
            Nat.mul_le_mul_left _ hrec
        _ = (2 ^ (m + 1) - A.card) ^ r * (2 ^ (m + 1) * U'.card) := by ring
        _ ≤ (2 ^ (m + 1) - A.card) ^ r * ((2 ^ (m + 1) - A.card) * U.card) :=
            Nat.mul_le_mul_left _ hs
        _ = (2 ^ (m + 1) - A.card) ^ (r + 1) * U.card := by
            rw [pow_succ]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hU_ne
      subst hU_ne
      refine ⟨List.replicate (r + 1) 0, by simp, by simp⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R3_H1_R1_H1_R1.H1 := by
  classical
  filter_upwards [eventually_ge_atTop 2] with m hm
  intro A hA hmass
  have hmass_nat : 2 ^ m ≤ A.card * (m + 1) ^ 4 := by exact_mod_cast hmass
  have hA_pos : 0 < A.card := by
    by_contra h0
    have hzero : A.card = 0 := by omega
    rw [hzero, zero_mul] at hmass_nat
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp hA_pos
  have hA_le_pow : A.card ≤ 2 ^ m := by
    have h1 : A.card ≤ (Finset.Icc 1 (2 ^ m)).card := Finset.card_le_card hA
    simpa [Nat.card_Icc] using h1
  have hs_lt : A.card < 2 ^ (m + 1) := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    rw [pow_succ]; omega
  let q := 2 ^ (m + 1) / A.card + 1
  have hqs_ge : 2 ^ (m + 1) ≤ q * A.card := by
    have := Nat.lt_div_mul_add hA_pos (a := 2 ^ (m + 1))
    dsimp [q]
    nlinarith
  have hq_le : q ≤ 2 * (m + 1) ^ 4 + 1 := by
    dsimp [q]
    have hdiv : 2 ^ (m + 1) / A.card ≤ 2 * (m + 1) ^ 4 := by
      apply Nat.div_le_of_le_mul
      rw [pow_succ]
      nlinarith
    omega
  let r := (m + 1) * q
  have hr_pos : 0 < r := by
    have hq_pos : 1 ≤ q := Nat.le_add_left 1 _
    positivity
  have hr_le : r ≤ (m + 1) ^ 6 := by
    dsimp [r]
    have hpow5 : 2 * (m + 1) ^ 5 + (m + 1) ≤ (m + 1) ^ 6 := by
      have hm3 : 3 ≤ m + 1 := by omega
      have h1 : (m + 1) ^ 6 = (m + 1) * (m + 1) ^ 5 := by ring
      have h2 : (m + 1) ≤ (m + 1) ^ 5 := by
        calc m + 1 = (m + 1) * 1 := by ring
          _ ≤ (m + 1) * (m + 1) ^ 4 := Nat.mul_le_mul_left _ (Nat.one_le_pow 4 _ (by omega))
          _ = (m + 1) ^ 5 := by ring
      nlinarith
    calc (m + 1) * q ≤ (m + 1) * (2 * (m + 1) ^ 4 + 1) := Nat.mul_le_mul_left _ hq_le
      _ = 2 * (m + 1) ^ 5 + (m + 1) := by ring
      _ ≤ (m + 1) ^ 6 := hpow5
  have hhalf : 2 * (2 ^ (m + 1) - A.card) ^ q ≤ 2 ^ ((m + 1) * q) := by
    rw [pow_mul]
    exact nat_pow_ge_two_mul_icc hs_lt hqs_ge
  obtain ⟨shifts, hlen, hcov⟩ := greedy_cover_icc hA (Finset.Subset.refl _) hA_ne r
  have hpow_le : 2 ^ (m + 1) * (2 ^ (m + 1) - A.card) ^ r ≤
      2 ^ ((m + 1) * r) := by
    have hr_eq : (2 ^ (m + 1) - A.card) ^ r = ((2 ^ (m + 1) - A.card) ^ q) ^ (m + 1) := by
      dsimp [r]; rw [mul_comm, pow_mul]
    have hpow2 : 2 ^ ((m + 1) * r) = (2 ^ ((m + 1) * q)) ^ (m + 1) := by
      dsimp [r]; rw [mul_comm (m + 1) ((m + 1) * q), pow_mul]
    rw [hr_eq, hpow2]
    calc 2 ^ (m + 1) * ((2 ^ (m + 1) - A.card) ^ q) ^ (m + 1)
        = (2 * (2 ^ (m + 1) - A.card) ^ q) ^ (m + 1) := by rw [mul_pow]
      _ ≤ (2 ^ ((m + 1) * q)) ^ (m + 1) := Nat.pow_le_pow_left hhalf (m + 1)
  let R := (Finset.Icc 1 (2 ^ m)).filter (fun x => ∀ s ∈ shifts, ∀ y ∈ A, y + 2 ^ m ≠ x + s)
  have hR_zero : 2 ^ (m + 1) * R.card ≤ 2 ^ m := by
    have h1 : 2 ^ (m + 1) * (2 ^ ((m + 1) * r) * R.card) ≤
        2 ^ (m + 1) * ((2 ^ (m + 1) - A.card) ^ r * (Finset.Icc 1 (2 ^ m)).card) :=
      Nat.mul_le_mul_left _ hcov
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2 : 2 ^ ((m + 1) * r) * (2 ^ (m + 1) * R.card) ≤ 2 ^ ((m + 1) * r) * 2 ^ m := by
      calc 2 ^ ((m + 1) * r) * (2 ^ (m + 1) * R.card)
          = 2 ^ (m + 1) * (2 ^ ((m + 1) * r) * R.card) := by ring
        _ ≤ 2 ^ (m + 1) * ((2 ^ (m + 1) - A.card) ^ r * 2 ^ m) := h1
        _ = (2 ^ (m + 1) * (2 ^ (m + 1) - A.card) ^ r) * 2 ^ m := by ring
        _ ≤ 2 ^ ((m + 1) * r) * 2 ^ m := Nat.mul_le_mul_right _ hpow_le
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have hR_card_zero : R.card = 0 := by
    have hlt : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
    by_contra hne
    have : 1 ≤ R.card := Nat.pos_of_ne_zero hne
    have : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * R.card := Nat.le_mul_of_pos_right _ this
    omega
  have hR_empty : R = ∅ := Finset.card_eq_zero.mp hR_card_zero
  have hcover_all : ∀ x ∈ Finset.Icc 1 (2 ^ m),
      ∃ i : Fin ((m + 1) ^ 6), ∃ y ∈ A, y + 2 ^ m = x + shifts.getD i.1 0 := by
    intro x hx
    have hx_not : x ∉ R := by rw [hR_empty]; simp
    simp only [R, Finset.mem_filter, hx, true_and, not_forall, not_not] at hx_not
    obtain ⟨s, hs_mem, y, hyA, heq⟩ := hx_not
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hs_mem
    have hidx_r : idx < r := by omega
    refine ⟨⟨idx, lt_of_lt_of_le hidx_r hr_le⟩, y, hyA, ?_⟩
    rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
    exact heq
  let c : ℕ → Fin ((m + 1) ^ 6) := fun x =>
    if hx : x ∈ Finset.Icc 1 (2 ^ m) then Classical.choose (hcover_all x hx)
    else ⟨0, lt_of_lt_of_le hr_pos hr_le⟩
  let t : Fin ((m + 1) ^ 6) → ℤ := fun i => (shifts.getD i.1 0 : ℤ) - (2 ^ m : ℤ)
  refine ⟨c, t, ?_⟩
  intro x hx
  have hc_eq : c x = Classical.choose (hcover_all x hx) := dif_pos hx
  obtain ⟨y, hyA, hy_eq⟩ := Classical.choose_spec (hcover_all x hx)
  refine ⟨y, hyA, ?_⟩
  have hy_eq' : y + 2 ^ m = x + shifts.getD (c x).1 0 := by
    simpa [hc_eq] using hy_eq
  have hy_z : (y : ℤ) + (2 ^ m : ℤ) = (x : ℤ) + (shifts.getD (c x).1 0 : ℤ) := by
    exact_mod_cast hy_eq'
  dsimp [t]
  linarith
