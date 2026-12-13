import OMAStatements.S_mo_507826

section
open OMA.S_mo_507826 MeasureTheory Classical ENNReal

private def period : ℕ → ℕ
  | 0 => 1
  | n + 1 => 100 * 2 ^ n * period n

private lemma period_pos (n : ℕ) : 0 < period n := by
  induction n with | zero => decide | succ n ih => simp only [period]; positivity

private lemma period_dvd_of_le {m n : ℕ} (h : m ≤ n) : period m ∣ period n := by
  induction h with
  | refl => exact dvd_rfl
  | @step k _ ih => exact ih.trans ⟨100 * 2 ^ k, by simp [period, mul_comm]⟩

private lemma period_ge_succ (n : ℕ) : n + 1 ≤ period n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2 ≤ 100 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    calc n + 2 ≤ 2 * (n + 1) := by omega
      _ ≤ (100 * 2 ^ n) * period n := Nat.mul_le_mul h1 ih

private lemma stage_witness (i : ℤ) :
    (i + (period i.natAbs : ℤ)) % (period (i.natAbs + 1) : ℤ) < 4 * (period i.natAbs : ℤ) := by
  have hpn : (i.natAbs : ℤ) < period i.natAbs := by exact_mod_cast period_ge_succ i.natAbs
  have hmul : 2 ≤ 100 * 2 ^ i.natAbs := by have := Nat.one_le_two_pow (n := i.natAbs); omega
  have hmod_lt : 2 * (period i.natAbs : ℤ) ≤ period (i.natAbs + 1) := by
    exact_mod_cast Nat.mul_le_mul_right (period i.natAbs) hmul
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private noncomputable def stage (k : ℤ) : ℕ :=
  @Nat.find (fun n => (k + (period n : ℤ)) % (period (n + 1) : ℤ) < 4 * (period n : ℤ))
    (Classical.decPred _) ⟨k.natAbs, stage_witness k⟩

private lemma stage_spec (k : ℤ) :
    (k + (period (stage k) : ℤ)) % (period (stage k + 1) : ℤ) < 4 * (period (stage k) : ℤ) :=
  @Nat.find_spec (fun n => (k + (period n : ℤ)) % (period (n + 1) : ℤ) < 4 * (period n : ℤ))
    (Classical.decPred _) ⟨k.natAbs, stage_witness k⟩

private lemma stage_le_of_lt {k : ℤ} {n : ℕ}
    (h : (k + (period n : ℤ)) % (period (n + 1) : ℤ) < 4 * (period n : ℤ)) : stage k ≤ n :=
  @Nat.find_min' (fun m => (k + (period m : ℤ)) % (period (m + 1) : ℤ) < 4 * (period m : ℤ))
    (Classical.decPred _) ⟨k.natAbs, stage_witness k⟩ n h

private lemma stage_lt_of_not {k : ℤ} {n : ℕ} (h : n < stage k) :
    4 * (period n : ℤ) ≤ (k + (period n : ℤ)) % (period (n + 1) : ℤ) :=
  not_lt.mp (@Nat.find_min (fun m => (k + (period m : ℤ)) % (period (m + 1) : ℤ) < 4 * (period m : ℤ))
    (Classical.decPred _) ⟨k.natAbs, stage_witness k⟩ n h)

private noncomputable def toeplitz (k : ℤ) : Bool :=
  decide (2 * (period (stage k) : ℤ) ≤
      (k + (period (stage k) : ℤ)) % (period (stage k + 1) : ℤ) ∧
    (k + (period (stage k) : ℤ)) % (period (stage k + 1) : ℤ) < 3 * (period (stage k) : ℤ))

private lemma toeplitz_add_period {k : ℤ} {N : ℕ} (hk : stage k ≤ N) (m : ℤ) :
    toeplitz (k + m * (period (N + 1) : ℤ)) = toeplitz k := by
  have hmod : ∀ n ≤ N, ((k + m * (period (N + 1) : ℤ)) + (period n : ℤ)) % (period (n + 1) : ℤ) =
      (k + (period n : ℤ)) % (period (n + 1) : ℤ) := by
    intro n hn
    obtain ⟨q, hq⟩ := period_dvd_of_le (Nat.succ_le_succ hn)
    have hqZ : (period (N + 1) : ℤ) = (period (n + 1) : ℤ) * q := by exact_mod_cast hq
    rw [show (k + m * (period (N + 1) : ℤ)) + (period n : ℤ) =
        (k + (period n : ℤ)) + (m * q) * (period (n + 1) : ℤ) by rw [hqZ]; ring]
    exact Int.add_mul_emod_self_right _ _ _
  have hst : stage (k + m * (period (N + 1) : ℤ)) = stage k := by
    refine le_antisymm (stage_le_of_lt ?_) (by
      by_contra hlt; rw [not_le] at hlt
      have hbad := stage_lt_of_not hlt
      rw [← hmod _ (hlt.le.trans hk)] at hbad
      exact absurd (stage_spec _) (not_lt.mpr hbad))
    rw [hmod (stage k) hk]; exact stage_spec k
  simp only [toeplitz, hst, hmod (stage k) hk]

private lemma toeplitz_regularlyRecurrent : IsRegularlyRecurrent toeplitz := by
  intro U hU hxU
  obtain ⟨F, V, hV, hFV⟩ := isOpen_pi_iff.mp hU toeplitz hxU
  let N : ℕ := F.sup Int.natAbs
  have : NeZero (period (N + 1)) := ⟨(period_pos _).ne'⟩
  have hfin : Finite (ℤ ⧸ AddSubgroup.zmultiples (period (N + 1) : ℤ)) :=
    Finite.of_equiv (ZMod (period (N + 1)))
      (Int.quotientZMultiplesNatEquivZMod (period (N + 1))).toEquiv.symm
  refine ⟨AddSubgroup.zmultiples (period (N + 1) : ℤ),
    @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfin, fun h hh => ?_⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  refine hFV fun i hi => ?_
  have hle : stage i ≤ N := (stage_le_of_lt (stage_witness i)).trans (Finset.le_sup hi)
  have heq : shift (m * (period (N + 1) : ℤ)) toeplitz i = toeplitz i :=
    toeplitz_add_period hle m
  rw [smul_eq_mul, heq]; exact (hV i hi).2

private lemma mod_lt_count_le (a M b : ℕ) (hM : 0 < M) (q : ℕ) :
    ((Finset.Ico (a : ℤ) (a + q * M : ℤ)).filter
      fun k => k % (M : ℤ) < (b : ℤ)).card ≤ q * b := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico (a : ℤ) (a + ↑(q + 1) * M : ℤ) =
        Finset.Ico (a : ℤ) (a + M : ℤ) ∪ Finset.Ico ((a + M : ℕ) : ℤ) ((a + M : ℕ) + q * M : ℤ) := by
      have hqM : (0 : ℤ) ≤ ↑q * ↑M := by positivity
      ext k; simp only [Finset.mem_union, Finset.mem_Ico]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; push_cast; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint]
    · let f : ℤ → ℕ := fun k => (k % (M : ℤ)).toNat
      have hinj : Set.InjOn f (Finset.Ico (a : ℤ) (a + M : ℤ)) := fun x hx y hy hxy => by
        rw [Finset.mem_coe, Finset.mem_Ico] at hx hy
        have hfx : (f x : ℤ) = x % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))
        have hfy : (f y : ℤ) = y % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))
        have hmod_eq : x % M = y % M := by rw [← hfx, ← hfy, hxy]
        have hdvd : (M : ℤ) ∣ x - y := Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
        obtain ⟨t, ht⟩ := hdvd
        have ht0 : t = 0 := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : t ≤ -1 := by omega
            have : (M : ℤ) * t ≤ -(M : ℤ) := by nlinarith
            linarith [hx.1, hy.2, ht]
          · have h1 : 1 ≤ t := by omega
            have : (M : ℤ) ≤ (M : ℤ) * t := by nlinarith
            linarith [hx.2, hy.1, ht]
        rw [← sub_eq_zero, ht, ht0, mul_zero]
      have himg : ((Finset.Ico (a : ℤ) (a + M : ℤ)).filter fun k => k % (M : ℤ) < (b : ℤ)).image f ⊆
          Finset.range b := by
        intro r hr; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr; rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr (Int.toNat_lt (Int.emod_nonneg _ (by exact_mod_cast hM.ne')) |>.mpr hk.2)
      have hblock : ((Finset.Ico (a : ℤ) (a + M : ℤ)).filter fun k => k % (M : ℤ) < (b : ℤ)).card ≤ b := by
        rw [← Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
        exact (Finset.card_le_card himg).trans_eq (Finset.card_range b)
      calc _ ≤ b + q * b := add_le_add hblock (ih (a + M))
        _ = (q + 1) * b := by ring
    · exact Finset.disjoint_left.mpr fun k hk1 hk2 => by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk1 hk2; push_cast at hk2; omega

private lemma stage_lt_density (n a : ℕ) :
    ((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k => stage k < n).card * 100 ≤ 8 * period n := by
  have hsub : (Finset.Ico (a : ℤ) (a + period n : ℤ)).filter (fun k => stage k < n) ⊆
      (Finset.range n).biUnion fun j => (Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
        (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ) := fun k hk => by
    rw [Finset.mem_filter] at hk
    exact Finset.mem_biUnion.mpr ⟨stage k, Finset.mem_range.mpr hk.2, Finset.mem_filter.mpr ⟨hk.1, stage_spec k⟩⟩
  have hbound : ∀ j ∈ Finset.range n, ((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
      (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ)).card * (100 * 2 ^ j) ≤ 4 * period n := by
    intro j hj; rw [Finset.mem_range] at hj; obtain ⟨q, hq⟩ := period_dvd_of_le hj
    have hqZ : (period n : ℤ) = (q : ℤ) * (period (j + 1) : ℤ) := by exact_mod_cast hq.trans (mul_comm _ _)
    have hshift_eq : ((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
        (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ)).card =
        ((Finset.Ico ((a + period j : ℕ) : ℤ) ((a + period j : ℕ) + q * period (j + 1) : ℤ)).filter
          fun m => m % (period (j + 1) : ℤ) < ((4 * period j : ℕ) : ℤ)).card :=
      Finset.card_bij (fun k _ => k + (period j : ℤ))
        (fun k hk => by rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨⟨by push_cast; omega, by push_cast; rw [← hqZ]; omega⟩, by simpa using hk.2⟩)
        (fun _ _ _ _ h => by omega)
        (fun m hm => by rw [Finset.mem_filter, Finset.mem_Ico] at hm; exact ⟨m - (period j : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by push_cast at hm; omega, by push_cast at hm; rw [hqZ]; omega⟩, by simpa using hm.2⟩, by omega⟩)
    rw [hshift_eq]
    have hle := mod_lt_count_le (a + period j) (period (j + 1)) (4 * period j) (period_pos _) q
    calc _ ≤ (q * (4 * period j)) * (100 * 2 ^ j) := Nat.mul_le_mul_right _ hle
      _ = 4 * (period (j + 1) * q) := by simp only [period]; ring
      _ = 4 * period n := by rw [← hq]
  have hsum : ((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k => stage k < n).card * 100 ≤
      ∑ j ∈ Finset.range n, (((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
        (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ)).card * 100) := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right 100 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
  have hrat : (∑ j ∈ Finset.range n, (((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
      (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ)).card * 100 : ℝ)) ≤ 8 * (period n : ℝ) := by
    calc ∑ j ∈ Finset.range n, _ ≤ ∑ j ∈ Finset.range n, (4 * (period n : ℝ)) * (2⁻¹ : ℝ) ^ j :=
          Finset.sum_le_sum fun j hj => by
            have hbR : (((Finset.Ico (a : ℤ) (a + period n : ℤ)).filter fun k =>
                (k + (period j : ℤ)) % (period (j + 1) : ℤ) < 4 * (period j : ℤ)).card : ℝ) *
                (100 * (2 : ℝ) ^ j) ≤ 4 * (period n : ℝ) := by exact_mod_cast hbound j hj
            have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
            linarith [hbR]
      _ = 4 * (period n : ℝ) * ∑ j ∈ Finset.range n, (2⁻¹ : ℝ) ^ j := by rw [Finset.mul_sum]
      _ ≤ 4 * (period n : ℝ) * 2 := by
          gcongr
          rw [geom_sum_eq (by norm_num : (2⁻¹ : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
          have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n := by positivity
          linarith
      _ = 8 * (period n : ℝ) := by ring
  exact_mod_cast hsum.trans (by exact_mod_cast hrat)

private lemma toeplitz_density (n : ℕ) :
    92 * period n ≤ ((Finset.Ico (period n : ℤ) (2 * period n : ℤ)).filter fun k => toeplitz k = true).card * 100 ∧
    ((Finset.Ico (2 * period n : ℤ) (3 * period n : ℤ)).filter fun k => toeplitz k = true).card * 100 ≤ 8 * period n := by
  have hmul : 4 ≤ 100 * 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
  have hmod_lt : 4 * (period n : ℤ) ≤ period (n + 1) := by exact_mod_cast Nat.mul_le_mul_right (period n) hmul
  have hsub1 : (Finset.Ico (period n : ℤ) (2 * period n : ℤ)).filter (fun k => toeplitz k = false) ⊆
      (Finset.Ico (period n : ℤ) (2 * period n : ℤ)).filter (fun k => stage k < n) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; refine ⟨⟨hk.1.1, hk.1.2⟩, ?_⟩
    by_contra hnot; have hge := not_lt.mp hnot
    have hmv : (k + (period n : ℤ)) % (period (n + 1) : ℤ) = k + (period n : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have heq : stage k = n := le_antisymm (stage_le_of_lt (by rw [hmv]; omega)) hge
    have ht : toeplitz k = true := by simp only [toeplitz, heq, hmv, decide_eq_true_eq]; omega
    rw [ht] at hk; cases hk.2
  have hsub2 : (Finset.Ico (2 * period n : ℤ) (3 * period n : ℤ)).filter (fun k => toeplitz k = true) ⊆
      (Finset.Ico ((2 * period n : ℕ) : ℤ) ((2 * period n : ℕ) + period n : ℤ)).filter (fun k => stage k < n) := by
    intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; refine ⟨⟨by push_cast; omega, by push_cast; omega⟩, ?_⟩
    by_contra hnot; have hge := not_lt.mp hnot
    have hmv : (k + (period n : ℤ)) % (period (n + 1) : ℤ) = k + (period n : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have heq : stage k = n := le_antisymm (stage_le_of_lt (by rw [hmv]; omega)) hge
    have hf : toeplitz k = false := by simp only [toeplitz, heq, hmv, decide_eq_false_iff_not, not_and]; omega
    rw [hf] at hk; cases hk.2
  have h1 : ((Finset.Ico (period n : ℤ) (2 * period n : ℤ)).filter fun k => stage k < n).card * 100 ≤ 8 * period n := by
    simpa [two_mul] using stage_lt_density n (period n)
  have hfalse1 : ((Finset.Ico (period n : ℤ) (2 * period n : ℤ)).filter fun k => toeplitz k = false).card * 100 ≤ 8 * period n :=
    (Nat.mul_le_mul_right 100 (Finset.card_le_card hsub1)).trans h1
  have hpart := (Finset.Ico (period n : ℤ) (2 * period n : ℤ)).card_filter_add_card_filter_not
    (fun k => toeplitz k = true)
  simp only [Bool.not_eq_true, Int.card_Ico] at hpart
  have hlen : ((2 * (period n : ℤ) - (period n : ℤ)).toNat) = period n := by omega
  rw [hlen] at hpart
  have hd2 := (Nat.mul_le_mul_right 100 (Finset.card_le_card hsub2)).trans (stage_lt_density n (2 * period n))
  refine ⟨by omega, hd2⟩

private def cylBox (n : ℕ) (S : Finset (Finset.Icc (-n : ℤ) n → Bool)) : Set (ℤ → Bool) :=
  {y : ℤ → Bool | (fun i : Finset.Icc (-n : ℤ) n => y i.1) ∈ S}

private abbrev CylCode := Σ n : ℕ, Finset (Finset.Icc (-n : ℤ) n → Bool)

private def cylFamily : Set (Set (ℤ → Bool)) := Set.range fun c : CylCode => cylBox c.1 c.2

private lemma cylBox_lift {n m : ℕ} (hnm : n ≤ m) (S : Finset (Finset.Icc (-n : ℤ) n → Bool)) :
    ∃ S' : Finset (Finset.Icc (-m : ℤ) m → Bool), cylBox n S = cylBox m S' := by
  let res : (Finset.Icc (-m : ℤ) m → Bool) → (Finset.Icc (-n : ℤ) n → Bool) := fun w i =>
    w ⟨i.1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega, by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩
  exact ⟨Finset.univ.filter fun w => res w ∈ S, by ext y; simp [cylBox, res]⟩

private lemma isSetRing_cylFamily : IsSetRing cylFamily where
  empty_mem := ⟨⟨0, ∅⟩, by ext y; simp [cylBox]⟩
  union_mem := by
    rintro _ _ ⟨⟨n₁, S₁⟩, rfl⟩ ⟨⟨n₂, S₂⟩, rfl⟩
    obtain ⟨S₁', h₁⟩ := cylBox_lift (le_max_left n₁ n₂) S₁
    obtain ⟨S₂', h₂⟩ := cylBox_lift (le_max_right n₁ n₂) S₂
    refine ⟨⟨max n₁ n₂, S₁' ∪ S₂'⟩, ?_⟩; dsimp only; rw [h₁, h₂]; ext y; simp [cylBox]
  sdiff_mem := by
    rintro _ _ ⟨⟨n₁, S₁⟩, rfl⟩ ⟨⟨n₂, S₂⟩, rfl⟩
    obtain ⟨S₁', h₁⟩ := cylBox_lift (le_max_left n₁ n₂) S₁
    obtain ⟨S₂', h₂⟩ := cylBox_lift (le_max_right n₁ n₂) S₂
    refine ⟨⟨max n₁ n₂, S₁' \ S₂'⟩, ?_⟩; dsimp only; rw [h₁, h₂]; ext y; simp [cylBox]

private lemma isClopen_cylBox (n : ℕ) (S : Finset (Finset.Icc (-n : ℤ) n → Bool)) : IsClopen (cylBox n S) :=
  (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply i.1)

private lemma pi_eq_generateFrom_cylFamily :
    (inferInstance : MeasurableSpace (ℤ → Bool)) = MeasurableSpace.generateFrom cylFamily := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨i, S, _, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨⟨i.natAbs,
      Finset.univ.filter fun w => w ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ ∈ S⟩, ?_⟩
    ext y; simp [cylBox]
  · rintro _ ⟨⟨n, S⟩, rfl⟩; exact (isClopen_cylBox n S).isOpen.measurableSet

private lemma shift_preimage_mem_cylFamily (g : ℤ) {s : Set (ℤ → Bool)} (hs : s ∈ cylFamily) :
    shift g ⁻¹' s ∈ cylFamily := by
  rcases hs with ⟨⟨n, S⟩, rfl⟩
  let m : ℕ := n + g.natAbs
  have hm : (m : ℤ) = (n : ℤ) + (g.natAbs : ℤ) := by push_cast [m]; rfl
  let res : (Finset.Icc (-m : ℤ) m → Bool) → (Finset.Icc (-n : ℤ) n → Bool) := fun w i =>
    w ⟨i.1 + g, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; rcases Int.natAbs_eq g with hg | hg <;> rw [hm] <;> omega,
      by have := (Finset.mem_Icc.mp i.2).2; rcases Int.natAbs_eq g with hg | hg <;> rw [hm] <;> omega⟩⟩
  refine ⟨⟨m, Finset.univ.filter fun w => res w ∈ S⟩, ?_⟩; ext y; simp [cylBox, shift, res]

private lemma exists_invariant_limit_measure (a : ℕ → ℕ) :
    ∃ (μ : Measure (ℤ → Bool)) (φ : ℕ → ℕ), StrictMono φ ∧
      IsProbabilityMeasure μ ∧ μ (closure (Set.range fun g : ℤ => shift g toeplitz))ᶜ = 0 ∧
      (∀ g : ℤ, MeasurePreserving (shift g) μ μ) ∧ ∀ s ∈ cylFamily,
        Filter.Tendsto (fun N => (((Finset.Ico (a (φ N) : ℤ) (a (φ N) + period (φ N) : ℤ)).filter
          fun k => shift k toeplitz ∈ s).card : ℝ) / (period (φ N) : ℝ)) Filter.atTop (nhds (μ s).toReal) := by
  let emp : ℕ → Set (ℤ → Bool) → ℝ := fun N s =>
    (((Finset.Ico (a N : ℤ) (a N + period N : ℤ)).filter fun k => shift k toeplitz ∈ s).card : ℝ) / (period N : ℝ)
  have hemp_mem : ∀ N s, emp N s ∈ Set.Icc (0 : ℝ) 1 := fun N s => by
    have hcard : ((Finset.Ico (a N : ℤ) (a N + period N : ℤ)).filter
        fun k => shift k toeplitz ∈ s).card ≤ period N := by
      simpa [Int.card_Ico] using Finset.card_filter_le (Finset.Ico (a N : ℤ) (a N + period N : ℤ)) _
    have hp : (0 : ℝ) < period N := by exact_mod_cast period_pos N
    exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr (by exact_mod_cast hcard)⟩
  let F : ℕ → (CylCode → Set.Icc (0 : ℝ) 1) := fun N c => ⟨emp N (cylBox c.1 c.2), hemp_mem N _⟩
  obtain ⟨L, φ, hφ, htend⟩ := CompactSpace.tendsto_subseq F
  let limVal : Set (ℤ → Bool) → ℝ := fun s => if hs : s ∈ cylFamily then (L (Classical.choose hs) : ℝ) else 0
  have hlim_tend : ∀ s ∈ cylFamily, Filter.Tendsto (fun N => emp (φ N) s) Filter.atTop (nhds (limVal s)) := by
    intro s hs; simp only [limVal, dif_pos hs]
    have h1 : Filter.Tendsto (fun N => (F (φ N) (Classical.choose hs) : ℝ)) Filter.atTop (nhds (L (Classical.choose hs) : ℝ)) :=
      (continuous_subtype_val.tendsto (L (Classical.choose hs))).comp ((tendsto_pi_nhds.mp htend) (Classical.choose hs))
    simpa [F, Classical.choose_spec hs] using h1
  have hlim_nn : ∀ s, 0 ≤ limVal s := fun s => by
    by_cases hs : s ∈ cylFamily <;> simp [limVal, hs]; exact (L (Classical.choose hs)).2.1
  let m : AddContent ℝ≥0∞ cylFamily :=
    { toFun := fun s => ENNReal.ofReal (limVal s)
      empty' := by
        have h0 := hlim_tend ∅ isSetRing_cylFamily.empty_mem
        have hz : (fun N => emp (φ N) ∅) = fun _ => 0 := by ext N; simp [emp]
        rw [hz] at h0; simp [← tendsto_const_nhds_iff.mp h0]
      sUnion' := by
        intro I hI_sub hI_dis hI_mem
        have hemp_sum : ∀ M, emp M (⋃₀ ↑I) = ∑ u ∈ I, emp M u := fun M => by
          simp only [emp, ← Finset.sum_div]; congr 1
          have hdis' : (I : Set (Set (ℤ → Bool))).PairwiseDisjoint
              fun u => (Finset.Ico (a M : ℤ) (a M + period M : ℤ)).filter fun k => shift k toeplitz ∈ u :=
            fun u hu v hv huv => Finset.disjoint_filter.mpr fun k _ hku hkv => (hI_dis hu hv huv).le_bot ⟨hku, hkv⟩
          have hflt : (Finset.Ico (a M : ℤ) (a M + period M : ℤ)).filter
              (fun k => shift k toeplitz ∈ ⋃₀ (I : Set (Set (ℤ → Bool)))) =
              I.biUnion fun u => (Finset.Ico (a M : ℤ) (a M + period M : ℤ)).filter fun k => shift k toeplitz ∈ u := by
            ext k; simp only [Finset.mem_filter, Finset.mem_biUnion, Set.mem_sUnion, Finset.mem_coe]
            exact ⟨fun ⟨hk, u, hu, hku⟩ => ⟨u, hu, hk, hku⟩, fun ⟨u, hu, hk, hku⟩ => ⟨hk, u, hu, hku⟩⟩
          rw [hflt, Finset.card_biUnion hdis']; push_cast; rfl
        have ht1 := hlim_tend (⋃₀ ↑I) hI_mem; simp_rw [hemp_sum] at ht1
        have heq := tendsto_nhds_unique ht1 (tendsto_finsetSum I fun u hu => hlim_tend u (hI_sub hu))
        rw [heq, ENNReal.ofReal_sum_of_nonneg (fun u _ => hlim_nn u)] }
  have hm_sub : m.IsSigmaSubadditive := by
    intro f hf hf_mem
    have hs_mem := hf_mem
    rcases hs_mem with ⟨⟨n, S⟩, hs_eq⟩
    have hs_comp : IsCompact (⋃ i, f i) := by rw [← hs_eq]; exact (isClopen_cylBox n S).isClosed.isCompact
    have hf_open : ∀ i, IsOpen (f i) := fun i => by rcases hf i with ⟨⟨ni, Si⟩, hi_eq⟩; rw [← hi_eq]; exact (isClopen_cylBox ni Si).isOpen
    obtain ⟨t, ht⟩ := hs_comp.elim_finite_subcover f hf_open Set.Subset.rfl
    have hsub : (⋃ i, f i) ⊆ ⋃₀ (t.image f : Set (Set (ℤ → Bool))) := fun y hy => by
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ht hy); exact ⟨f i, Finset.mem_image_of_mem f hi, hyi⟩
    have h1 := addContent_le_sum_of_subset_sUnion (m := m) isSetRing_cylFamily.isSetSemiring (J := t.image f)
      (fun _ hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hf i) hf_mem hsub
    have h2 : (∑ u ∈ t.image f, m u) ≤ ∑ i ∈ t, m (f i) := by
      clear ht hsub h1
      induction t using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.image_insert, Finset.sum_insert ha]
        by_cases hmem : f a ∈ s.image f
        · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans le_add_self
        · rw [Finset.sum_insert hmem]; gcongr
    exact h1.trans (h2.trans (ENNReal.sum_le_tsum t))
  let μ : Measure (ℤ → Bool) := m.measure isSetRing_cylFamily.isSetSemiring pi_eq_generateFrom_cylFamily.le hm_sub
  have hμ_eq : ∀ s ∈ cylFamily, μ s = m s := fun s hs =>
    m.measure_eq isSetRing_cylFamily.isSetSemiring pi_eq_generateFrom_cylFamily hm_sub hs
  have huniv_mem : Set.univ ∈ cylFamily := ⟨⟨0, Finset.univ⟩, by ext y; simp [cylBox]⟩
  have hμ_univ : μ Set.univ = 1 := by
    rw [hμ_eq Set.univ huniv_mem]
    have h0 := hlim_tend Set.univ huniv_mem
    have hone : (fun N => emp (φ N) Set.univ) = fun _ => 1 := by
      ext N; simp [emp, Int.card_Ico, div_self (by exact_mod_cast (period_pos _).ne' : (period (φ N) : ℝ) ≠ 0)]
    rw [hone] at h0
    have h1 : limVal Set.univ = 1 := (tendsto_const_nhds_iff.mp h0).symm
    change ENNReal.ofReal (limVal Set.univ) = 1
    rw [h1]; norm_num
  have hprob : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_supp : μ (closure (Set.range fun g : ℤ => shift g toeplitz))ᶜ = 0 := by
    let X := closure (Set.range fun g : ℤ => shift g toeplitz)
    have hnull : ∀ c : {c : CylCode // cylBox c.1 c.2 ⊆ Xᶜ}, μ (cylBox c.1.1 c.1.2) = 0 := by
      rintro ⟨c, hc⟩; rw [hμ_eq _ ⟨c, rfl⟩]
      have h0 := hlim_tend (cylBox c.1 c.2) ⟨c, rfl⟩
      have hdis : (fun N => emp (φ N) (cylBox c.1 c.2)) = fun _ => 0 := by
        ext N; have hflt : (Finset.Ico (a (φ N) : ℤ) (a (φ N) + period (φ N) : ℤ)).filter
            (fun k => shift k toeplitz ∈ cylBox c.1 c.2) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun k _ hm => hc hm (subset_closure ⟨k, rfl⟩)
        simp [emp, hflt]
      rw [hdis] at h0
      have h0' : limVal (cylBox c.1 c.2) = 0 := (tendsto_const_nhds_iff.mp h0).symm
      change ENNReal.ofReal (limVal (cylBox c.1 c.2)) = 0
      rw [h0']; norm_num
    have hcov : Xᶜ = ⋃ c : {c : CylCode // cylBox c.1 c.2 ⊆ Xᶜ}, cylBox c.1.1 c.1.2 := by
      refine subset_antisymm (fun y hy => ?_) (Set.iUnion_subset fun c => c.2)
      obtain ⟨F, V, hV, hFV⟩ := isOpen_pi_iff.mp isClosed_closure.isOpen_compl y hy
      let n : ℕ := F.sup Int.natAbs
      have hi_mem : ∀ i ∈ F, i ∈ Finset.Icc (-n : ℤ) n := fun i hi => by
        have hle : (i.natAbs : ℤ) ≤ n := by exact_mod_cast Finset.le_sup hi
        exact Finset.mem_Icc.mpr (by rcases Int.natAbs_eq i with h | h <;> constructor <;> omega)
      let S : Finset (Finset.Icc (-n : ℤ) n → Bool) := Finset.univ.filter fun w =>
        ∀ i (hi : i ∈ F), w ⟨i, hi_mem i hi⟩ ∈ V i
      refine Set.mem_iUnion.mpr ⟨⟨⟨n, S⟩, fun z hz => hFV fun i hi => by
        simp only [cylBox, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, S] at hz
        exact hz i hi⟩, ?_⟩
      change (fun i : Finset.Icc (-n : ℤ) n => y i.1) ∈ S
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun i hi => (hV i hi).2⟩
    rw [hcov]; exact measure_iUnion_null hnull
  have hshift1 : MeasurePreserving (shift 1) μ μ := by
    have hcont1 : Continuous (shift 1) := continuous_pi fun h => continuous_apply (h + 1)
    refine ⟨hcont1.measurable, MeasureTheory.ext_of_generate_finite cylFamily pi_eq_generateFrom_cylFamily
      (fun _ hs _ ht _ => isSetRing_cylFamily.isSetSemiring.inter_mem _ hs _ ht) (fun s hs => ?_)
      (by rw [Measure.map_apply hcont1.measurable MeasurableSet.univ, Set.preimage_univ, hμ_univ])⟩
    have hs_meas : MeasurableSet s := by
      convert MeasurableSpace.measurableSet_generateFrom hs; exact pi_eq_generateFrom_cylFamily
    rw [Measure.map_apply hcont1.measurable hs_meas,
      hμ_eq _ (shift_preimage_mem_cylFamily 1 hs), hμ_eq _ hs]
    have hdiff : ∀ N, |emp (φ N) (shift 1 ⁻¹' s) - emp (φ N) s| ≤ 2 / (period (φ N) : ℝ) := fun N => by
      let A := Finset.Ico (a (φ N) : ℤ) (a (φ N) + period (φ N) : ℤ)
      let B := Finset.Ico ((a (φ N) : ℤ) + 1) ((a (φ N) : ℤ) + period (φ N) + 1)
      have hbij : (A.filter fun k => shift (k + 1) toeplitz ∈ s).card = (B.filter fun m => shift m toeplitz ∈ s).card :=
        Finset.card_bij (fun k _ => k + 1)
          (fun k hk => by rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢; exact ⟨⟨by omega, by omega⟩, hk.2⟩)
          (fun _ _ _ _ h => by omega)
          (fun m hm => by rw [Finset.mem_filter, Finset.mem_Ico] at hm; exact ⟨m - 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by simpa using hm.2⟩, by omega⟩)
      have hpre_eq : emp (φ N) (shift 1 ⁻¹' s) = ((B.filter fun m => shift m toeplitz ∈ s).card : ℝ) / (period (φ N) : ℝ) := by
        simp only [emp, Set.mem_preimage]
        have hsh : ∀ k : ℤ, shift 1 (shift k toeplitz) = shift (k + 1) toeplitz :=
          fun k => by ext h; simp only [shift]; exact congrArg toeplitz (by ring)
        dsimp only [A, B] at hbij
        simp_rw [hsh, hbij]; rfl
      have hAB : (A.filter fun m => shift m toeplitz ∈ s).card ≤ (B.filter fun m => shift m toeplitz ∈ s).card + 1 := by
        have hsub : A ⊆ B ∪ {(a (φ N) : ℤ)} := fun m hm => by simp only [A, B, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hm ⊢; omega
        calc (A.filter _).card ≤ ((B ∪ {(a (φ N) : ℤ)}).filter _).card := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
          _ ≤ (B.filter _).card + (({(a (φ N) : ℤ)} : Finset ℤ).filter _).card := by rw [Finset.filter_union]; exact Finset.card_union_le _ _
          _ ≤ (B.filter _).card + 1 := by gcongr; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
      have hBA : (B.filter fun m => shift m toeplitz ∈ s).card ≤ (A.filter fun m => shift m toeplitz ∈ s).card + 1 := by
        have hsub : B ⊆ A ∪ {(a (φ N) : ℤ) + period (φ N)} := fun m hm => by simp only [A, B, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hm ⊢; omega
        calc (B.filter _).card ≤ ((A ∪ {(a (φ N) : ℤ) + period (φ N)}).filter _).card := Finset.card_le_card (Finset.filter_subset_filter _ hsub)
          _ ≤ (A.filter _).card + (({(a (φ N) : ℤ) + period (φ N)} : Finset ℤ).filter _).card := by rw [Finset.filter_union]; exact Finset.card_union_le _ _
          _ ≤ (A.filter _).card + 1 := by gcongr; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_singleton _)
      have hp : (0 : ℝ) < (period (φ N) : ℝ) := by exact_mod_cast period_pos (φ N)
      rw [hpre_eq, ← sub_div, abs_div, abs_of_pos hp]
      have hcZ : |((B.filter fun m => shift m toeplitz ∈ s).card : ℤ) -
          ((A.filter fun m => shift m toeplitz ∈ s).card : ℤ)| ≤ 2 := by rw [abs_le]; constructor <;> omega
      have hcR : |((B.filter fun m => shift m toeplitz ∈ s).card : ℝ) -
          ((A.filter fun m => shift m toeplitz ∈ s).card : ℝ)| ≤ 2 := by exact_mod_cast hcZ
      exact div_le_div_of_nonneg_right hcR hp.le
    have hzero_lim : Filter.Tendsto (fun N => 2 / (period (φ N) : ℝ)) Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop)
      exact_mod_cast (hφ.id_le N).trans ((Nat.le_succ _).trans (period_ge_succ (φ N)))
    have heq := tendsto_nhds_unique ((hlim_tend _ (shift_preimage_mem_cylFamily 1 hs)).sub (hlim_tend s hs))
      (squeeze_zero_norm hdiff hzero_lim)
    change ENNReal.ofReal (limVal (shift 1 ⁻¹' s)) = ENNReal.ofReal (limVal s)
    rw [sub_eq_zero.mp heq]
  have hshift_all : ∀ g : ℤ, MeasurePreserving (shift g) μ μ := by
    have hcont_g : ∀ g : ℤ, Continuous (shift g) := fun g => continuous_pi fun h => continuous_apply (h + g)
    let e : (ℤ → Bool) ≃ᵐ (ℤ → Bool) := ⟨⟨shift 1, shift (-1), fun y => by ext h; simp [shift], fun y => by ext h; simp [shift]⟩,
      (hcont_g 1).measurable, (hcont_g (-1)).measurable⟩
    have hshift_neg1 : MeasurePreserving (shift (-1)) μ μ := hshift1.symm e
    intro g; cases g with
    | ofNat n =>
      have heq : shift (n : ℤ) = (shift 1)^[n] := by
        induction n with | zero => ext y h; simp [shift] | succ n ih => ext y h; rw [Function.iterate_succ_apply']; simp [← ih, shift]; ring_nf
      rw [Int.ofNat_eq_natCast, heq]; exact hshift1.iterate n
    | negSucc n =>
      have heq : shift (Int.negSucc n) = (shift (-1))^[n + 1] := by
        induction n with
        | zero => ext y h; simp [shift, Int.negSucc_eq]
        | succ n ih =>
          ext y h; rw [Function.iterate_succ_apply, ← ih]
          simp only [shift, Int.negSucc_eq]; congr 1; push_cast; ring
      rw [heq]; exact hshift_neg1.iterate (n + 1)
  refine ⟨μ, φ, hφ, hprob, hμ_supp, hshift_all, fun s hs => ?_⟩
  rw [hμ_eq s hs]
  change Filter.Tendsto (fun N => emp (φ N) s) Filter.atTop (nhds (ENNReal.ofReal (limVal s)).toReal)
  rw [ENNReal.toReal_ofReal (hlim_nn s)]
  exact hlim_tend s hs

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507826.main) := by
  intro h
  obtain ⟨μ₀, _, huniq⟩ := h toeplitz toeplitz_regularlyRecurrent
  obtain ⟨μ₁, φ₁, _, hprob₁, hsupp₁, hpres₁, htend₁⟩ := exists_invariant_limit_measure period
  obtain ⟨μ₂, φ₂, _, hprob₂, hsupp₂, hpres₂, htend₂⟩ := exists_invariant_limit_measure (fun n => 2 * period n)
  have heq : μ₁ = μ₂ := (huniq μ₁ ⟨hprob₁, hsupp₁, hpres₁⟩).trans (huniq μ₂ ⟨hprob₂, hsupp₂, hpres₂⟩).symm
  let B₀ : Set (ℤ → Bool) := cylBox 0 (Finset.univ.filter fun w => w ⟨0, by simp⟩ = true)
  have hB₀ : B₀ ∈ cylFamily := ⟨⟨0, Finset.univ.filter fun w => w ⟨0, by simp⟩ = true⟩, rfl⟩
  have hmem : ∀ k, shift k toeplitz ∈ B₀ ↔ toeplitz k = true := fun k => by simp [B₀, cylBox, shift]
  have hlb : ∀ N, (92 / 100 : ℝ) ≤ (((Finset.Ico (period (φ₁ N) : ℤ) (period (φ₁ N) + period (φ₁ N) : ℤ)).filter
      fun k => shift k toeplitz ∈ B₀).card : ℝ) / (period (φ₁ N) : ℝ) := fun N => by
    simp_rw [hmem]; have hp : (0 : ℝ) < period (φ₁ N) := by exact_mod_cast period_pos (φ₁ N)
    rw [div_le_div_iff₀ (by norm_num) hp, show Finset.Ico (period (φ₁ N) : ℤ) (period (φ₁ N) + period (φ₁ N) : ℤ) =
      Finset.Ico (period (φ₁ N) : ℤ) (2 * period (φ₁ N) : ℤ) by ext k; simp only [Finset.mem_Ico]; omega]
    exact_mod_cast (toeplitz_density (φ₁ N)).1
  have hub : ∀ N, (((Finset.Ico ((2 * period (φ₂ N) : ℕ) : ℤ) ((2 * period (φ₂ N) : ℕ) + period (φ₂ N) : ℤ)).filter
      fun k => shift k toeplitz ∈ B₀).card : ℝ) / (period (φ₂ N) : ℝ) ≤ (8 / 100 : ℝ) := fun N => by
    simp_rw [hmem]; have hp : (0 : ℝ) < period (φ₂ N) := by exact_mod_cast period_pos (φ₂ N)
    rw [div_le_div_iff₀ hp (by norm_num), show Finset.Ico ((2 * period (φ₂ N) : ℕ) : ℤ) ((2 * period (φ₂ N) : ℕ) + period (φ₂ N) : ℤ) =
      Finset.Ico (2 * period (φ₂ N) : ℤ) (3 * period (φ₂ N) : ℤ) by ext k; simp only [Finset.mem_Ico]; push_cast; omega]
    exact_mod_cast (toeplitz_density (φ₂ N)).2
  have h1_ge : (92 / 100 : ℝ) ≤ (μ₁ B₀).toReal :=
    ge_of_tendsto (htend₁ B₀ hB₀) (Filter.Eventually.of_forall hlb)
  have h2_le : (μ₂ B₀).toReal ≤ (8 / 100 : ℝ) :=
    le_of_tendsto (htend₂ B₀ hB₀) (Filter.Eventually.of_forall hub)
  rw [heq] at h1_ge; linarith
end
