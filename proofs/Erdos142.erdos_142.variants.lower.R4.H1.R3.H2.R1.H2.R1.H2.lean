import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R4.H1.R3.H2.R1.H2.R2.H2.lean (LTS 239d1ae). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/239d1aef4f58100cd864b100c7289cb969a4fa30/proofs/Erdos142.erdos_142.variants.lower.R4.H1.R3.H2.R1.H2.R2.H2.lean (via LTS Wiki)

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R3.H2.R1.H2.R2.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R3.H2.R1.H2.R2
-- Credit: @longvvy
-- H2 :=

open Filter Real

private lemma sqrt4_bounds (N : ℕ) :
    let n1 := Nat.sqrt N
    let n2 := Nat.sqrt n1
    let n3 := Nat.sqrt n2
    let M := Nat.sqrt n3
    M ^ 16 ≤ N ∧ N < (M + 1) ^ 16 := by
  intro n1 n2 n3 M
  have hM_le : M ^ 2 ≤ n3 := by simpa [sq] using Nat.sqrt_le n3
  have hn3_le : n3 ^ 2 ≤ n2 := by simpa [sq] using Nat.sqrt_le n2
  have hn2_le : n2 ^ 2 ≤ n1 := by simpa [sq] using Nat.sqrt_le n1
  have hn1_le : n1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have hM_lt : n3 < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n3
  have hn3_lt : n2 < (n3 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n2
  have hn2_lt : n1 < (n2 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n1
  have hn1_lt : N < (n1 + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
  constructor
  · calc M ^ 16 = (((M ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ ((n3 ^ 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left hM_le 2) 2) 2
      _ ≤ (n2 ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hn3_le 2) 2
      _ ≤ n1 ^ 2 := Nat.pow_le_pow_left hn2_le 2
      _ ≤ N := hn1_le
  · have h3 : n3 + 1 ≤ (M + 1) ^ 2 := hM_lt
    have h2 : n2 + 1 ≤ (M + 1) ^ 4 := by
      calc n2 + 1 ≤ (n3 + 1) ^ 2 := hn3_lt
        _ ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
        _ = (M + 1) ^ 4 := by ring
    have h1 : n1 + 1 ≤ (M + 1) ^ 8 := by
      calc n1 + 1 ≤ (n2 + 1) ^ 2 := hn2_lt
        _ ≤ ((M + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = (M + 1) ^ 8 := by ring
    calc N < (n1 + 1) ^ 2 := hn1_lt
      _ ≤ ((M + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (M + 1) ^ 16 := by ring

private lemma le_sqrt4_of_pow16_le {K N : ℕ} (h : K ^ 16 ≤ N) :
    K ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) := by
  refine Nat.le_sqrt.mpr ?_
  calc K * K = K ^ 2 := by ring
    _ ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr ?_
  calc K ^ 2 * K ^ 2 = K ^ 4 := by ring
    _ ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr ?_
  calc K ^ 4 * K ^ 4 = K ^ 8 := by ring
    _ ≤ Nat.sqrt N := Nat.le_sqrt.mpr ?_
  calc K ^ 8 * K ^ 8 = K ^ 16 := by ring
    _ ≤ N := h

private lemma log_bound_step {N M : ℕ} (hM64 : 64 ≤ M) (hM16 : M ^ 16 ≤ N)
    (hN_lt_M16 : N < (M + 1) ^ 16) :
    16 * Real.log (N : ℝ) ^ 8 ≤ (M : ℝ) ^ 12 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN_gt_1 : 1 < N := by
    calc 1 < 64 := by decide
      _ ≤ M := hM64
      _ ≤ M ^ 16 := Nat.le_self_pow (by decide) M
      _ ≤ N := hM16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN_gt_1)
  have hlogN_rpow : Real.log (N : ℝ) ≤ 32 * (N : ℝ) ^ (1 / 32 : ℝ) := by
    have hrpos : (0 : ℝ) < (N : ℝ) ^ (1 / 32 : ℝ) := by positivity
    have hlog1 : Real.log ((N : ℝ) ^ (1 / 32 : ℝ)) ≤ (N : ℝ) ^ (1 / 32 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hrpos
    rw [Real.log_rpow hN_pos] at hlog1
    linarith
  have hN_lt_2M : (N : ℝ) < (2 * (M : ℝ)) ^ 16 := by
    have h1 : (M + 1) ^ 16 ≤ (2 * M) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    have h2 : N < (2 * M) ^ 16 := hN_lt_M16.trans_le h1
    exact_mod_cast h2
  have hN_rpow_le : (N : ℝ) ^ (1 / 32 : ℝ) ≤ (2 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
    calc (N : ℝ) ^ (1 / 32 : ℝ) ≤ ((2 * (M : ℝ)) ^ 16) ^ (1 / 32 : ℝ) :=
          Real.rpow_le_rpow hN_pos.le hN_lt_2M.le (by norm_num)
      _ = (2 * (M : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (2 * (M : ℝ)) 16, ← Real.rpow_mul (by positivity)]
          norm_num
  have hlog_sq : Real.log (N : ℝ) ^ 2 ≤ 2048 * (M : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ 32 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ) :=
      hlogN_rpow.trans (mul_le_mul_of_nonneg_left hN_rpow_le (by norm_num))
    have h2 : Real.log (N : ℝ) ^ 2 ≤ (32 * (2 * (M : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogN_pos.le h1 2
    have h3 : ((2 * (M : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = 2 * (M : ℝ) := by
      rw [← Real.rpow_natCast ((2 * (M : ℝ)) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    calc Real.log (N : ℝ) ^ 2 ≤ 32 ^ 2 * ((2 * (M : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
          simpa [mul_pow] using h2
      _ = 2048 * (M : ℝ) := by rw [h3]; ring
  have hlog8 : Real.log (N : ℝ) ^ 8 ≤ (2048 * (M : ℝ)) ^ 4 := by
    calc Real.log (N : ℝ) ^ 8 = (Real.log (N : ℝ) ^ 2) ^ 4 := by ring
      _ ≤ (2048 * (M : ℝ)) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) hlog_sq 4
  have h4096 : (2 : ℝ) * 2048 ≤ (M : ℝ) ^ 2 := by
    have h64 : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM64
    calc (2 : ℝ) * 2048 = 64 * 64 := by norm_num
      _ ≤ (M : ℝ) * (M : ℝ) := mul_le_mul h64 h64 (by norm_num) hM_pos.le
      _ = (M : ℝ) ^ 2 := by ring
  have h16_2048 : 16 * (2048 : ℝ) ^ 4 ≤ (M : ℝ) ^ 8 := by
    calc 16 * (2048 : ℝ) ^ 4 = ((2 : ℝ) * 2048) ^ 4 := by ring
      _ ≤ ((M : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) h4096 4
      _ = (M : ℝ) ^ 8 := by ring
  calc 16 * Real.log (N : ℝ) ^ 8 ≤ 16 * (2048 * (M : ℝ)) ^ 4 :=
        mul_le_mul_of_nonneg_left hlog8 (by norm_num)
    _ = (16 * (2048 : ℝ) ^ 4) * (M : ℝ) ^ 4 := by ring
    _ ≤ (M : ℝ) ^ 8 * (M : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h16_2048 (by positivity)
    _ = (M : ℝ) ^ 12 := by ring

private lemma sum_P_eq {M S N : ℕ} {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N) :
    let Xs : Finset ℤ := Finset.Icc (1 - ((M * S : ℕ) : ℤ)) (N : ℤ)
    let Ss : Finset ℕ := Finset.Icc 1 S
    let Ω := Xs ×ˢ Ss
    let P : ℤ × ℕ → Finset ℕ := fun p =>
      (Finset.Icc 1 M).filter (fun t : ℕ => ∃ y ∈ A, (y : ℤ) = p.1 + (t : ℤ) * (p.2 : ℤ))
    ∑ p ∈ Ω, (P p).card = M * S * A.card := by
  intro Xs Ss Ω P
  let LHS := (Ω ×ˢ Finset.Icc 1 M).filter (fun z : (ℤ × ℕ) × ℕ => z.2 ∈ P z.1)
  have hLHS : ∑ p ∈ Ω, (P p).card = LHS.card := by
    dsimp [LHS]
    rw [Finset.card_filter]
    rw [Finset.sum_product (f := fun z : (ℤ × ℕ) × ℕ => if z.2 ∈ P z.1 then 1 else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext t
    exact ⟨fun ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, ht⟩, fun ht => (Finset.mem_filter.mp ht).2⟩
  let RHS := A ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 S)
  have hbij : LHS.card = RHS.card := by
    refine Finset.card_bij (fun z _ => (Int.toNat (z.1.1 + (z.2 : ℤ) * (z.1.2 : ℤ)), (z.2, z.1.2)))
      ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzmem, hzP⟩
      rcases Finset.mem_product.mp hzmem with ⟨hpΩ, htM⟩
      rcases Finset.mem_product.mp hpΩ with ⟨_, hsS⟩
      rcases (Finset.mem_filter.mp hzP).2 with ⟨y, hyA, hy_eq⟩
      have hy_nat : Int.toNat (z.1.1 + (z.2 : ℤ) * (z.1.2 : ℤ)) = y := by
        rw [← hy_eq]; simp
      rw [hy_nat]
      exact Finset.mem_product.mpr ⟨hyA, Finset.mem_product.mpr ⟨htM, hsS⟩⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      rcases Finset.mem_filter.mp hz₁ with ⟨_, hzP₁⟩
      rcases Finset.mem_filter.mp hz₂ with ⟨_, hzP₂⟩
      rcases (Finset.mem_filter.mp hzP₁).2 with ⟨y₁, _, hy₁⟩
      rcases (Finset.mem_filter.mp hzP₂).2 with ⟨y₂, _, hy₂⟩
      have ht_eq : z₁.2 = z₂.2 := congrArg (fun u => u.2.1) heq
      have hs_eq : z₁.1.2 = z₂.1.2 := congrArg (fun u => u.2.2) heq
      have hy_eq_nat : Int.toNat (z₁.1.1 + (z₁.2 : ℤ) * (z₁.1.2 : ℤ)) =
          Int.toNat (z₂.1.1 + (z₂.2 : ℤ) * (z₂.1.2 : ℤ)) := congrArg Prod.fst heq
      rw [← hy₁, ← hy₂] at hy_eq_nat
      simp only [Int.toNat_natCast] at hy_eq_nat
      have hx_eq : z₁.1.1 = z₂.1.1 := by
        have : z₁.1.1 + (z₁.2 : ℤ) * (z₁.1.2 : ℤ) = z₂.1.1 + (z₂.2 : ℤ) * (z₂.1.2 : ℤ) := by
          rw [← hy₁, ← hy₂, hy_eq_nat]
        rw [ht_eq, hs_eq] at this
        linarith
      ext
      · exact hx_eq
      · exact hs_eq
      · exact ht_eq
    · intro u hu
      rcases Finset.mem_product.mp hu with ⟨hyA, hts⟩
      rcases Finset.mem_product.mp hts with ⟨htM, hsS⟩
      have hy_bds := Finset.mem_Icc.mp (hA_sub hyA)
      have ht_bds := Finset.mem_Icc.mp htM
      have hs_bds := Finset.mem_Icc.mp hsS
      let x : ℤ := (u.1 : ℤ) - (u.2.1 : ℤ) * (u.2.2 : ℤ)
      have hts_le : u.2.1 * u.2.2 ≤ M * S := Nat.mul_le_mul ht_bds.2 hs_bds.2
      have hx_mem : x ∈ Xs := by
        apply Finset.mem_Icc.mpr
        constructor
        · dsimp [x]
          have : ((u.2.1 * u.2.2 : ℕ) : ℤ) ≤ ((M * S : ℕ) : ℤ) := Int.ofNat_le.mpr hts_le
          push_cast at this ⊢
          linarith [hy_bds.1]
        · dsimp [x]
          have h0 : (0 : ℤ) ≤ ((u.2.1 * u.2.2 : ℕ) : ℤ) := Int.natCast_nonneg _
          push_cast at h0
          linarith [hy_bds.2]
      refine ⟨((x, u.2.2), u.2.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx_mem, hsS⟩, htM⟩, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨htM, ⟨u.1, hyA, ?_⟩⟩
        dsimp [x]; ring
      · have hx_eq : x + (u.2.1 : ℤ) * (u.2.2 : ℤ) = (u.1 : ℤ) := by dsimp [x]; ring
        ext
        · simp [hx_eq]
        · rfl
        · rfl
  rw [hLHS, hbij]
  dsimp [RHS]
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  ring

private lemma sum_Q_le {M S N k : ℕ} (hk : 3 ≤ k) {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N) :
    let Xs : Finset ℤ := Finset.Icc (1 - ((M * S : ℕ) : ℤ)) (N : ℤ)
    let Ss : Finset ℕ := Finset.Icc 1 S
    let Ω := Xs ×ˢ Ss
    let P : ℤ × ℕ → Finset ℕ := fun p =>
      (Finset.Icc 1 M).filter (fun t : ℕ => ∃ y ∈ A, (y : ℤ) = p.1 + (t : ℤ) * (p.2 : ℤ))
    let Q : ℤ × ℕ → Finset (ℕ × ℕ) := fun p =>
      (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => ∀ i < k, q.1 + i * q.2 ∈ P p)
    let APs := (Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A
    ∑ p ∈ Ω, (Q p).card ≤ M ^ 2 * APs.card := by
  intro Xs Ss Ω P Q APs
  let LHS := (Ω ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).filter fun z : (ℤ × ℕ) × (ℕ × ℕ) => z.2 ∈ Q z.1
  have hLHS : ∑ p ∈ Ω, (Q p).card = LHS.card := by
    dsimp [LHS]
    rw [Finset.card_filter]
    rw [Finset.sum_product (f := fun z : (ℤ × ℕ) × (ℕ × ℕ) => if z.2 ∈ Q z.1 then 1 else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext q
    exact ⟨fun hq => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, hq⟩, fun hq => (Finset.mem_filter.mp hq).2⟩
  let RHS := APs ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)
  have hinj : LHS.card ≤ RHS.card := by
    refine Finset.card_le_card_of_injOn
      (fun z => ((Int.toNat (z.1.1 + (z.2.1 : ℤ) * (z.1.2 : ℤ)), z.2.2 * z.1.2), z.2)) ?_ ?_
    · intro z hz
      dsimp only
      rcases Finset.mem_filter.mp hz with ⟨hzmem, hzQ⟩
      rcases Finset.mem_product.mp hzmem with ⟨hpΩ, hqMM⟩
      rcases Finset.mem_product.mp hpΩ with ⟨_, hsS⟩
      have hs_pos : 0 < z.1.2 := (Finset.mem_Icc.mp hsS).1
      have hq := (Finset.mem_filter.mp hzQ).2
      have h0 := hq 0 (by omega)
      simp only [zero_mul, add_zero] at h0
      rcases (Finset.mem_filter.mp h0).2 with ⟨y0, hy0A, hy0_eq⟩
      have hy0_nat : Int.toNat (z.1.1 + (z.2.1 : ℤ) * (z.1.2 : ℤ)) = y0 := by
        rw [← hy0_eq]; simp
      rw [hy0_nat]
      have hy0_bds := Finset.mem_Icc.mp (hA_sub hy0A)
      have hap : ∀ i < k, y0 + i * (z.2.2 * z.1.2) ∈ A := by
        intro i hi
        have hiP := hq i hi
        rcases (Finset.mem_filter.mp hiP).2 with ⟨yi, hyiA, hyi_eq⟩
        have heq_z : (yi : ℤ) = (y0 : ℤ) + (i : ℤ) * ((z.2.2 * z.1.2 : ℕ) : ℤ) := by
          rw [hyi_eq, hy0_eq]
          push_cast
          ring
        have heq_n : yi = y0 + i * (z.2.2 * z.1.2) := by exact_mod_cast heq_z
        rwa [← heq_n]
      have h1_in := Finset.mem_Icc.mp (hA_sub (hap 1 (by omega)))
      have hd_le : z.2.2 * z.1.2 ≤ N := by omega
      have hdr : z.2.2 * z.1.2 < N + 1 := Nat.lt_succ_of_le hd_le
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hy0_bds, Finset.mem_range.mpr hdr⟩, hap⟩, hqMM⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      rcases Finset.mem_filter.mp hz₁ with ⟨_, hzQ₁⟩
      rcases Finset.mem_filter.mp hz₂ with ⟨_, hzQ₂⟩
      have hq_eq : z₁.2 = z₂.2 := congrArg (fun u => u.2) heq
      have hd_pos : 0 < z₁.2.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hzQ₁).1).2).1
      have hmul_eq : z₁.2.2 * z₁.1.2 = z₂.2.2 * z₂.1.2 := congrArg (fun u => u.1.2) heq
      have hd_eq : z₁.2.2 = z₂.2.2 := congrArg Prod.snd hq_eq
      rw [← hd_eq] at hmul_eq
      have hs_eq : z₁.1.2 = z₂.1.2 := Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
      have h0₁ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hzQ₁).2 0 (by omega))).2
      have h0₂ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hzQ₂).2 0 (by omega))).2
      rcases h0₁ with ⟨y₁, _, hy₁⟩
      rcases h0₂ with ⟨y₂, _, hy₂⟩
      simp only [zero_mul, add_zero] at hy₁ hy₂
      have hy_nat : Int.toNat (z₁.1.1 + (z₁.2.1 : ℤ) * (z₁.1.2 : ℤ)) =
          Int.toNat (z₂.1.1 + (z₂.2.1 : ℤ) * (z₂.1.2 : ℤ)) := congrArg (fun u => u.1.1) heq
      rw [← hy₁, ← hy₂] at hy_nat
      simp only [Int.toNat_natCast] at hy_nat
      have ha_eq : z₁.2.1 = z₂.2.1 := congrArg Prod.fst hq_eq
      have hx_eq : z₁.1.1 = z₂.1.1 := by
        have : z₁.1.1 + (z₁.2.1 : ℤ) * (z₁.1.2 : ℤ) = z₂.1.1 + (z₂.2.1 : ℤ) * (z₂.1.2 : ℤ) := by
          rw [← hy₁, ← hy₂, hy_nat]
        rw [ha_eq, hs_eq] at this
        linarith
      exact Prod.ext (Prod.ext hx_eq hs_eq) hq_eq
  rw [hLHS]
  refine hinj.trans ?_
  dsimp [RHS]
  rw [Finset.card_product, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq, mul_comm]

private lemma real_contradiction {N M S cardΩ cardA cardAP : ℕ} {sumB : ℝ}
    (hM64 : 64 ≤ M) (hM16 : M ^ 16 ≤ N) (hN_lt_M16 : N < (M + 1) ^ 16)
    (hN_log : 8 * 32 ^ 5 ≤ Real.log (N : ℝ))
    (hMS_le : M * S ≤ N) (hN_le_2MS : N ≤ 2 * M * S) (hΩ_card : cardΩ ≤ 2 * N * S)
    (hA_dense : (N : ℝ) ≤ Real.log (N : ℝ) ^ 4 * (cardA : ℝ))
    (hAP_bound : cardAP ^ 2 < N ^ 3)
    (hsum_B : sumB < (cardΩ : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 5))
    (hsum_PBQ : (M : ℝ) * (S : ℝ) * (cardA : ℝ) ≤ sumB + (M : ℝ) ^ 2 * (cardAP : ℝ)) :
    False := by
  have hM2 : 2 ≤ M := by omega
  have hN1 : 1 < N := by
    calc 1 < 64 := by decide
      _ ≤ M := hM64
      _ ≤ M ^ 16 := Nat.le_self_pow (by decide) M
      _ ≤ N := hM16
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN1)
  have hN_le_M32 : (N : ℝ) ≤ (M : ℝ) ^ 32 := by
    have hM1 : M + 1 ≤ M * M := by
      have : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM2
      omega
    have hM1' : M + 1 ≤ M ^ 2 := by simpa [sq] using hM1
    have h16 : (M + 1) ^ 16 ≤ M ^ 32 := by
      calc (M + 1) ^ 16 ≤ (M ^ 2) ^ 16 := Nat.pow_le_pow_left hM1' 16
        _ = M ^ 32 := by ring
    exact_mod_cast hN_lt_M16.le.trans h16
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hS_nonneg : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog_NM : Real.log (N : ℝ) ≤ 32 * Real.log (M : ℝ) := by
    calc Real.log (N : ℝ) ≤ Real.log ((M : ℝ) ^ 32) := Real.log_le_log hN_pos_r hN_le_M32
      _ = 32 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogM_ge : (8 * 32 ^ 4 : ℝ) ≤ Real.log (M : ℝ) := by linarith
  have hlog_pow : 8 * Real.log (N : ℝ) ^ 4 ≤ Real.log (M : ℝ) ^ 5 := by
    have h1 : Real.log (N : ℝ) ^ 4 ≤ (32 * Real.log (M : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlogN_pos.le hlog_NM 4
    have h2 : 8 * (32 * Real.log (M : ℝ)) ^ 4 = (8 * 32 ^ 4) * Real.log (M : ℝ) ^ 4 := by ring
    have h3 : (8 * 32 ^ 4 : ℝ) * Real.log (M : ℝ) ^ 4 ≤ Real.log (M : ℝ) * Real.log (M : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right hlogM_ge (pow_nonneg hlogM_pos.le 4)
    have h4 : Real.log (M : ℝ) * Real.log (M : ℝ) ^ 4 = Real.log (M : ℝ) ^ 5 := by ring
    linarith
  have hterm1 : (cardΩ : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) ≤ (N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4) := by
    have hΩ_real : (cardΩ : ℝ) ≤ 2 * (N : ℝ) * (S : ℝ) := by exact_mod_cast hΩ_card
    have hMS_real : (M : ℝ) * (S : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMS_le
    have hdiv_nn : 0 ≤ (M : ℝ) / Real.log (M : ℝ) ^ 5 :=
      div_nonneg hM_nonneg (pow_nonneg hlogM_pos.le 5)
    have h1 : (cardΩ : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) ≤
        (2 * (N : ℝ) * (S : ℝ)) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) :=
      mul_le_mul_of_nonneg_right hΩ_real hdiv_nn
    have h2 : (2 * (N : ℝ) * (S : ℝ)) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) =
        2 * (N : ℝ) * ((M : ℝ) * (S : ℝ)) / Real.log (M : ℝ) ^ 5 := by ring
    have h2N_nn : 0 ≤ 2 * (N : ℝ) := mul_nonneg (by norm_num) hN_nonneg
    have h3a : 2 * (N : ℝ) * ((M : ℝ) * (S : ℝ)) ≤ 2 * (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hMS_real h2N_nn
    have h3 : 2 * (N : ℝ) * ((M : ℝ) * (S : ℝ)) / Real.log (M : ℝ) ^ 5 ≤
        2 * (N : ℝ) * (N : ℝ) / Real.log (M : ℝ) ^ 5 :=
      div_le_div_of_nonneg_right h3a (pow_nonneg hlogM_pos.le 5)
    have h4 : 2 * (N : ℝ) * (N : ℝ) / Real.log (M : ℝ) ^ 5 = 2 * (N : ℝ) ^ 2 / Real.log (M : ℝ) ^ 5 := by ring
    have h5 : 2 * (N : ℝ) ^ 2 / Real.log (M : ℝ) ^ 5 ≤ 2 * (N : ℝ) ^ 2 / (8 * Real.log (N : ℝ) ^ 4) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_pos (by norm_num) (pow_pos hlogN_pos 4)) hlog_pow
    have h6 : 2 * (N : ℝ) ^ 2 / (8 * Real.log (N : ℝ) ^ 4) = (N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4) := by ring
    linarith
  have hLHS_ge : (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ) ^ 4) ≤ (M : ℝ) * (S : ℝ) * (cardA : ℝ) := by
    have h2MS : (N : ℝ) ≤ 2 * (M : ℝ) * (S : ℝ) := by exact_mod_cast hN_le_2MS
    have h2MS_nn : 0 ≤ 2 * (M : ℝ) * (S : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hM_nonneg) hS_nonneg
    have h1 : (N : ℝ) * (N : ℝ) ≤ (2 * (M : ℝ) * (S : ℝ)) * (Real.log (N : ℝ) ^ 4 * (cardA : ℝ)) :=
      mul_le_mul h2MS hA_dense hN_nonneg h2MS_nn
    have h1' : (N : ℝ) ^ 2 ≤ (2 * (M : ℝ) * (S : ℝ)) * (Real.log (N : ℝ) ^ 4 * (cardA : ℝ)) := by
      rw [sq]; exact h1
    rw [div_le_iff₀ (mul_pos (by norm_num) (pow_pos hlogN_pos 4))]
    linarith [h1']
  have hterm2_gt : (N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4) < (M : ℝ) ^ 2 * (cardAP : ℝ) := by
    linarith [show (N : ℝ) ^ 2 / (2 * Real.log (N : ℝ) ^ 4) =
      (N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4) + (N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4) by ring]
  have hsq : ((N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4)) ^ 2 < ((M : ℝ) ^ 2 * (cardAP : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hterm2_gt (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hlogN_pos.le 4))) (by norm_num)
  have hAP_real : (cardAP : ℝ) ^ 2 < (N : ℝ) ^ 3 := by exact_mod_cast hAP_bound
  have h16log8_le : 16 * Real.log (N : ℝ) ^ 8 ≤ (M : ℝ) ^ 12 :=
    log_bound_step hM64 hM16 hN_lt_M16
  have hM16_r : (M : ℝ) ^ 16 ≤ (N : ℝ) := by exact_mod_cast hM16
  have hcontra1 : (N : ℝ) ^ 4 < ((M : ℝ) ^ 4 * (N : ℝ) ^ 3) * (16 * Real.log (N : ℝ) ^ 8) := by
    have hsq1 : (N : ℝ) ^ 4 / (16 * Real.log (N : ℝ) ^ 8) = ((N : ℝ) ^ 2 / (4 * Real.log (N : ℝ) ^ 4)) ^ 2 := by ring
    have hsq2 : ((M : ℝ) ^ 2 * (cardAP : ℝ)) ^ 2 < (M : ℝ) ^ 4 * (N : ℝ) ^ 3 := by
      calc ((M : ℝ) ^ 2 * (cardAP : ℝ)) ^ 2 = (M : ℝ) ^ 4 * (cardAP : ℝ) ^ 2 := by ring
        _ < (M : ℝ) ^ 4 * (N : ℝ) ^ 3 :=
            mul_lt_mul_of_pos_left hAP_real (pow_pos hM_pos_r 4)
    have hlt := hsq1.symm ▸ hsq.trans hsq2
    exact (div_lt_iff₀ (mul_pos (by norm_num) (pow_pos hlogN_pos 8))).mp hlt
  have hcontra2 : ((M : ℝ) ^ 4 * (N : ℝ) ^ 3) * (16 * Real.log (N : ℝ) ^ 8) ≤ (N : ℝ) ^ 4 := by
    calc ((M : ℝ) ^ 4 * (N : ℝ) ^ 3) * (16 * Real.log (N : ℝ) ^ 8)
        ≤ ((M : ℝ) ^ 4 * (N : ℝ) ^ 3) * (M : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_left h16log8_le (mul_nonneg (pow_nonneg hM_nonneg 4) (pow_nonneg hN_nonneg 3))
      _ = (M : ℝ) ^ 16 * (N : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hM16_r (pow_nonneg hN_nonneg 3)
      _ = (N : ℝ) ^ 4 := by ring
  linarith

private lemma comb_core {k L N M : ℕ} (hk : 3 ≤ k) (hML : L ≤ M) (hM64 : 64 ≤ M)
    (hM16 : M ^ 16 ≤ N) (hN_lt_M16 : N < (M + 1) ^ 16)
    (hN_log : 8 * 32 ^ 5 ≤ Real.log (N : ℝ))
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hA_dense : (N : ℝ) ≤ Real.log (N : ℝ) ^ 4 * (A.card : ℝ))
    (hAP_bound : (((Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter
      fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A).card) ^ 2 < N ^ 3) :
    ∃ M ≥ L, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 M ∧
      (M : ℝ) ≤ Real.log (M : ℝ) ^ 5 * (B.card : ℝ) ∧
      ∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ B := by
  classical
  have hM2 : 2 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  have hN_ge_M2 : 2 * M ≤ N := by
    have h1 : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM2
    have h1' : 2 * M ≤ M ^ 2 := by rw [sq]; exact h1
    have h2 : M ^ 2 ≤ M ^ 16 := Nat.pow_le_pow_right hM_pos (by decide)
    exact h1'.trans (h2.trans hM16)
  have hN_pos : 0 < N := by omega
  let S := N / M
  have hMS_le : M * S ≤ N := Nat.mul_div_le N M
  have hN_lt_MS : N < M * (S + 1) := by
    rw [mul_add, mul_one, mul_comm M S]
    exact Nat.lt_div_mul_add hM_pos
  have hMN : M ≤ N := by omega
  have hS_pos : 0 < S := Nat.div_pos hMN hM_pos
  have hN_le_2MS : N ≤ 2 * M * S := by
    have h1 : N ≤ M * S + M := by
      have : N < M * S + M := by linarith [hN_lt_MS]
      omega
    have h2 : M ≤ M * S := Nat.le_mul_of_pos_right M hS_pos
    calc N ≤ M * S + M := h1
      _ ≤ M * S + M * S := Nat.add_le_add_left h2 _
      _ = 2 * M * S := by ring
  let Xs : Finset ℤ := Finset.Icc (1 - ((M * S : ℕ) : ℤ)) (N : ℤ)
  let Ss : Finset ℕ := Finset.Icc 1 S
  let Ω := Xs ×ˢ Ss
  have hXs_card : Xs.card ≤ 2 * N := by
    rw [Int.card_Icc]
    have hle : (N : ℤ) + 1 - (1 - ((M * S : ℕ) : ℤ)) = ((N + M * S : ℕ) : ℤ) := by push_cast; ring
    rw [hle]
    simp only [Int.toNat_natCast]
    omega
  have hSs_card : Ss.card = S := by simp [Ss]
  have hΩ_card : Ω.card ≤ 2 * N * S := by
    rw [Finset.card_product, hSs_card]
    exact Nat.mul_le_mul_right S hXs_card
  have hΩ_ne : Ω.Nonempty := by
    refine ⟨(1 - ((M * S : ℕ) : ℤ), 1), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_Icc.mpr
      have h0 : (0 : ℤ) ≤ ((M * S : ℕ) : ℤ) := Int.natCast_nonneg _
      have hN1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN_pos
      constructor <;> linarith
    · exact Finset.mem_Icc.mpr ⟨le_rfl, hS_pos⟩
  let P : ℤ × ℕ → Finset ℕ := fun p =>
    (Finset.Icc 1 M).filter (fun t : ℕ => ∃ y ∈ A, (y : ℤ) = p.1 + (t : ℤ) * (p.2 : ℤ))
  let B : ℤ × ℕ → Finset ℕ := fun p =>
    (P p).filter (fun a' => ¬ ∃ d' ∈ Finset.Icc 1 M, ∀ i < k, a' + i * d' ∈ P p)
  let Q : ℤ × ℕ → Finset (ℕ × ℕ) := fun p =>
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun q => ∀ i < k, q.1 + i * q.2 ∈ P p)
  have hB_sub : ∀ p, B p ⊆ Finset.Icc 1 M := fun p => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hB_free : ∀ p, ∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ B p := by
    intro p a d hd
    by_contra! hall
    have haB : a ∈ B p := by simpa using hall 0 (by omega)
    have haP : a ∈ P p := (Finset.mem_filter.mp haB).1
    have haI : a ∈ Finset.Icc 1 M := (Finset.mem_filter.mp haP).1
    have hadB : a + 1 * d ∈ B p := hall 1 (by omega)
    have hadI : a + 1 * d ∈ Finset.Icc 1 M := (Finset.mem_filter.mp (Finset.mem_filter.mp hadB).1).1
    have hdM : d ∈ Finset.Icc 1 M := by
      rw [Finset.mem_Icc] at haI hadI ⊢
      omega
    have hallP : ∀ i < k, a + i * d ∈ P p := fun i hi => (Finset.mem_filter.mp (hall i hi)).1
    exact (Finset.mem_filter.mp haB).2 ⟨d, hdM, hallP⟩
  have hcard_PBQ : ∀ p, (P p).card ≤ (B p).card + (Q p).card := by
    intro p
    have hsplit := Finset.card_filter_add_card_filter_not (s := P p)
      (fun a' => ¬ ∃ d' ∈ Finset.Icc 1 M, ∀ i < k, a' + i * d' ∈ P p)
    simp only [not_not] at hsplit
    have hsurj : ((P p).filter (fun a' => ∃ d' ∈ Finset.Icc 1 M, ∀ i < k, a' + i * d' ∈ P p)).card ≤ (Q p).card := by
      apply Finset.card_le_card_of_surjOn Prod.fst
      intro a' ha'
      rcases Finset.mem_filter.mp ha' with ⟨haP, ⟨d', hd', hall⟩⟩
      have haI : a' ∈ Finset.Icc 1 M := (Finset.mem_filter.mp haP).1
      exact ⟨(a', d'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haI, hd'⟩, hall⟩, rfl⟩
    change (B p).card + _ = (P p).card at hsplit
    omega
  have hsum_P : ∑ p ∈ Ω, (P p).card = M * S * A.card := sum_P_eq hA_sub
  let APs := (Finset.Icc 1 N ×ˢ Finset.range (N + 1)).filter fun p : ℕ × ℕ => ∀ i < k, p.1 + i * p.2 ∈ A
  have hsum_Q : ∑ p ∈ Ω, (Q p).card ≤ M ^ 2 * APs.card := sum_Q_le hk hA_sub
  by_contra! hbad
  have hB_lt : ∀ p ∈ Ω, ((B p).card : ℝ) < (M : ℝ) / Real.log (M : ℝ) ^ 5 := by
    intro p _
    have h1 := hbad M hML (B p) (hB_sub p)
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hM2)
    have h2 : Real.log (M : ℝ) ^ 5 * ((B p).card : ℝ) < (M : ℝ) := by
      by_contra! hle
      rcases h1 hle with ⟨a, d, hd, hAP⟩
      rcases hB_free p a d hd with ⟨i, hi, hnot⟩
      exact hnot (hAP i hi)
    exact (lt_div_iff₀ (pow_pos hlogM_pos 5)).2 (by linarith)
  have hsum_B : ∑ p ∈ Ω, ((B p).card : ℝ) < (Ω.card : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) := by
    calc ∑ p ∈ Ω, ((B p).card : ℝ) < ∑ _p ∈ Ω, ((M : ℝ) / Real.log (M : ℝ) ^ 5) :=
          Finset.sum_lt_sum_of_nonempty hΩ_ne hB_lt
      _ = (Ω.card : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 5) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_PBQ : (M : ℝ) * (S : ℝ) * (A.card : ℝ) ≤ (∑ p ∈ Ω, ((B p).card : ℝ)) + (M : ℝ) ^ 2 * (APs.card : ℝ) := by
    have h1 : M * S * A.card ≤ ∑ p ∈ Ω, (B p).card + ∑ p ∈ Ω, (Q p).card := by
      calc M * S * A.card = ∑ p ∈ Ω, (P p).card := hsum_P.symm
        _ ≤ ∑ p ∈ Ω, ((B p).card + (Q p).card) := Finset.sum_le_sum fun p _ => hcard_PBQ p
        _ = ∑ p ∈ Ω, (B p).card + ∑ p ∈ Ω, (Q p).card := Finset.sum_add_distrib
    have h2 : M * S * A.card ≤ ∑ p ∈ Ω, (B p).card + M ^ 2 * APs.card := h1.trans (Nat.add_le_add_left hsum_Q _)
    exact_mod_cast h2
  exact real_contradiction hM64 hM16 hN_lt_M16 hN_log hMS_le hN_le_2MS hΩ_card hA_dense hAP_bound hsum_B hsum_PBQ

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1.H2 := by
  intro k hk L
  have hlog_ge : ∀ᶠ N : ℕ in atTop, (8 * 32 ^ 5 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hbig_ge : ∀ᶠ N : ℕ in atTop, ((64 : ℝ) ^ 16) ≤ (N : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((64 : ℝ) ^ 16)
  filter_upwards [eventually_ge_atTop (L ^ 16), hbig_ge, hlog_ge]
    with N hN_L hN_big hN_log
  intro A hA_sub hA_dense hAP_bound
  have h64_nat : 64 ^ 16 ≤ N := by exact_mod_cast hN_big
  have hML : L ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) := le_sqrt4_of_pow16_le hN_L
  have hM64 : 64 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) := le_sqrt4_of_pow16_le h64_nat
  have hBds := sqrt4_bounds N
  exact comb_core hk hML hM64 hBds.1 hBds.2 hN_log hA_sub hA_dense hAP_bound
