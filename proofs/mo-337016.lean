import OMAStatements.S_mo_337016

open OMA.S_mo_337016

namespace OMA.P_mo_337016

/-! ### Ideal & nilpotence helpers -/

lemma pow_mem_ideal_pow {R : Type*} [CommRing R] {I : Ideal R} {x : R} (hx : x ∈ I) (k : ℕ) :
    x ^ k ∈ I ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mem_mul ih hx

lemma pow_eq_zero_of_ideal_pow_eq_zero {R : Type*} [CommRing R] {I : Ideal R} {N k : ℕ}
    (hI : I ^ N = 0) (hk : N ≤ k) {x : R} (hx : x ∈ I) : x ^ k = 0 := by
  have h1 : x ^ k ∈ I ^ k := pow_mem_ideal_pow hx k
  have h2 : I ^ k ≤ I ^ N := Ideal.pow_le_pow_right hk
  have h3 : x ^ k ∈ (0 : Ideal R) := hI ▸ h2 h1
  exact Ideal.mem_bot.mp h3

lemma mul_three_eq_zero {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    {a b c : R} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) : a * b * c = 0 := by
  have hmem : a * b * c ∈ I ^ 3 := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, pow_add, pow_add, pow_one]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc
  rw [hI] at hmem
  exact Ideal.mem_bot.mp hmem

lemma nat_pow_ge_self {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc k + 1 ≤ p ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (Nat.one_le_pow k p (by omega)) _
      _ = p ^ k * 2 := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      _ = p ^ (k + 1) := by rw [pow_succ]

lemma prime_pow_ge_add_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : k + 1 ≤ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc k + 1 + 1 ≤ p ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ p ^ k + p ^ k := Nat.add_le_add_left (Nat.one_le_pow k p (by omega)) _
      _ = p ^ k * 2 := by ring
      _ ≤ p ^ k * p := Nat.mul_le_mul_left _ hp
      _ = p ^ (k + 1) := by rw [pow_succ]

/-! ### Pillar 1: Truncated exponential & logarithm over a nilpotent ℚ-algebra -/

lemma truncExp_zero {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ} (hN : 1 ≤ N) :
    truncExp N (0 : R) = 1 := by
  unfold truncExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    rw [zero_pow hm, smul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (by omega)) h0

lemma truncExp_mem_formalGm {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    (hN : 1 ≤ N) {z : R} (hz : z ∈ I) : IsFormalGm I (truncExp N z) := by
  unfold IsFormalGm truncExp
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, add_sub_cancel_right]
  refine I.sum_mem fun m _ => ?_
  rw [Algebra.smul_def]
  exact I.mul_mem_left _ (by rw [pow_succ]; exact I.mul_mem_left _ hz)

lemma truncExp_add {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    (hI : I ^ N = 0) {x y : R} (hx : x ∈ I) (hy : y ∈ I) :
    truncExp N (x + y) = truncExp N x * truncExp N y := by
  unfold truncExp
  -- Expand LHS using binomial theorem
  have hterm : ∀ m ∈ Finset.range N,
      ((1 : ℚ) / (m.factorial : ℚ)) • (x + y) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        (((1 : ℚ) / (k.factorial : ℚ)) • x ^ k) *
        (((1 : ℚ) / ((m - k).factorial : ℚ)) • y ^ (m - k)) := by
    intro m _
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_mul_smul_comm]
    have hchoose : (m.choose k : ℚ) * ((1 : ℚ) / (m.factorial : ℚ)) =
        ((1 : ℚ) / (k.factorial : ℚ)) * ((1 : ℚ) / ((m - k).factorial : ℚ)) := by
      have hfac : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) = (m.factorial : ℚ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmk0 : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hk0, hmk0, hm0]
      linarith
    rw [Algebra.smul_def, Algebra.smul_def,
      show (m.choose k : R) = algebraMap ℚ R (m.choose k : ℚ) by simp]
    have hmul : algebraMap ℚ R (1 / (m.factorial : ℚ)) * (x ^ k * y ^ (m - k) * algebraMap ℚ R (m.choose k : ℚ)) =
        (algebraMap ℚ R (m.choose k : ℚ) * algebraMap ℚ R (1 / (m.factorial : ℚ))) * (x ^ k * y ^ (m - k)) := by ring
    rw [hmul, ← map_mul, hchoose]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_mul_sum]
  -- Compare antidiagonal sum with square sum (terms with i + j ≥ N vanish)
  symm
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) (fun p => p.1 + p.2 < N)]
  have hzero : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
      (((1 : ℚ) / (p.1.factorial : ℚ)) • x ^ p.1) *
      (((1 : ℚ) / (p.2.factorial : ℚ)) • y ^ p.2) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hge : N ≤ p.1 + p.2 := by
      have := (Finset.mem_filter.mp hp).2; omega
    rw [smul_mul_smul_comm]
    have hmem : x ^ p.1 * y ^ p.2 ∈ I ^ (p.1 + p.2) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (pow_mem_ideal_pow hx p.1) (pow_mem_ideal_pow hy p.2)
    have hmem0 : x ^ p.1 * y ^ p.2 ∈ (0 : Ideal R) := hI ▸ Ideal.pow_le_pow_right hge hmem
    rw [Ideal.mem_bot.mp hmem0, smul_zero]
  rw [hzero, add_zero]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨hp.2, by omega⟩
  · intro p1 _ p2 _ heq
    have h1 : p1.1 + p1.2 = p2.1 + p2.2 := congrArg Sigma.fst heq
    have h2 : p1.1 = p2.1 := by simpa using congrArg Sigma.snd heq
    exact Prod.ext h2 (by omega)
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    refine ⟨(s.2, s.1 - s.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · exact Sigma.ext (by dsimp; omega) (by simp)
  · intro p _
    simp

lemma truncExp_sum {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    (hN : 1 ≤ N) (hI : I ^ N = 0) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ∈ I) :
    truncExp N (∑ i ∈ s, f i) = ∏ i ∈ s, truncExp N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncExp_zero hN]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have haI : f a ∈ I := hf a (Finset.mem_insert_self a s)
    have hsI : ∑ i ∈ s, f i ∈ I := I.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [truncExp_add hI haI hsI, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

noncomputable def truncLog {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (a : R) : R :=
  ∑ m ∈ Finset.range N,
    if m = 0 then 0 else (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) • a ^ m

lemma truncLog_mem {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    {a : R} (ha : a ∈ I) : truncLog N a ∈ I := by
  unfold truncLog
  refine I.sum_mem fun m _ => ?_
  split_ifs with hm
  · exact I.zero_mem
  · rw [Algebra.smul_def]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact I.mul_mem_left _ (by rw [pow_succ]; exact I.mul_mem_left _ ha)

/-- `truncExp N` is injective on `I` when `I ^ N = 0`. -/
lemma truncExp_eq_one_iff {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    (hN : 1 ≤ N) (hI : I ^ N = 0) {z : R} (hz : z ∈ I) :
    truncExp N z = 1 ↔ z = 0 := by
  constructor
  · intro h
    -- Prove by induction on k that z ∈ I ^ k
    have hpow : ∀ k, z ∈ I ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        unfold truncExp at h
        rw [Finset.sum_range_succ'] at h
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul] at h
        have h0 : ∑ m ∈ Finset.range N', ((1 : ℚ) / ((m + 1).factorial : ℚ)) • z ^ (m + 1) = 0 := by
          linear_combination h
        cases N' with
        | zero =>
          rw [pow_one] at hI
          rw [hI] at hz
          rw [Ideal.mem_bot.mp hz]
          exact (I ^ (k + 1)).zero_mem
        | succ N'' =>
          rw [Finset.sum_range_succ'] at h0
          simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul, pow_one] at h0
          have hz_eq : z = - ∑ m ∈ Finset.range N'',
              ((1 : ℚ) / ((m + 2).factorial : ℚ)) • z ^ (m + 2) := by
            linear_combination h0
          rw [hz_eq]
          refine (I ^ (k + 1)).neg_mem ((I ^ (k + 1)).sum_mem fun m _ => ?_)
          rw [Algebra.smul_def]
          refine (I ^ (k + 1)).mul_mem_left _ ?_
          have hmem : z ^ (m + 2) ∈ I ^ (k + 1) := by
            have h1 : z ^ (m + 2) = z ^ m * z * z := by ring
            rw [h1, pow_succ]
            exact Ideal.mul_mem_mul ((I ^ k).mul_mem_left _ ih) hz
          exact hmem
    have hNmem : z ∈ I ^ N := hpow N
    rw [hI] at hNmem
    exact Ideal.mem_bot.mp hNmem
  · rintro rfl
    exact truncExp_zero hN

/-- `truncExp N` is surjective onto `1 + I`: for any `a ∈ I`, there exists `z ∈ I` with
    `truncExp N z = 1 + a`. Constructed via Newton/fixed-point iteration `z_{t+1} = z_t + ...`
    (or directly via `truncExp N (z + δ) = truncExp N z * truncExp N δ`). -/
lemma exists_truncExp_eq {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {N : ℕ}
    (hN : 1 ≤ N) (hI : I ^ N = 0) {a : R} (ha : a ∈ I) :
    ∃ z ∈ I, truncExp N z = 1 + a := by
  -- Induction on k: ∃ z ∈ I, (1 + a) - truncExp N z ∈ I ^ k
  have hstep : ∀ k, ∃ z ∈ I, (1 + a) - truncExp N z ∈ I ^ k := by
    intro k
    induction k with
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | succ k ih =>
      rcases ih with ⟨z, hz, hdiff⟩
      -- Let u = truncExp N (-z) * (1 + a) - 1 ∈ I ^ k ∩ I
      let e_neg := truncExp N (-z)
      have he_neg_inv : e_neg * truncExp N z = 1 := by
        rw [← truncExp_add hI (I.neg_mem hz) hz, neg_add_cancel, truncExp_zero hN]
      let δ := e_neg * ((1 + a) - truncExp N z)
      have hδ_k : δ ∈ I ^ k := (I ^ k).mul_mem_left _ hdiff
      have hδ_I : δ ∈ I := by
        have h1 : (1 + a) - truncExp N z ∈ I := by
          have hgm := truncExp_mem_formalGm hN hz
          unfold IsFormalGm at hgm
          have : (1 + a) - truncExp N z = a - (truncExp N z - 1) := by ring
          rw [this]
          exact I.sub_mem ha hgm
        exact I.mul_mem_left _ h1
      refine ⟨z + δ, I.add_mem hz hδ_I, ?_⟩
      rw [truncExp_add hI hz hδ_I]
      -- truncExp N δ = 1 + δ + higher, where higher ∈ I ^ (k + 1)
      have hhigher : truncExp N δ - (1 + δ) ∈ I ^ (k + 1) := by
        unfold truncExp
        obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
        cases N' with
        | zero =>
          rw [pow_one] at hI
          rw [hI] at hδ_I
          rw [Ideal.mem_bot.mp hδ_I]
          simp
        | succ N'' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul, pow_one]
          have hsub : (∑ x ∈ Finset.range N'', ((1 : ℚ) / ((x + 2).factorial : ℚ)) • δ ^ (x + 2)) +
              δ + 1 - (1 + δ) =
              ∑ x ∈ Finset.range N'', ((1 : ℚ) / ((x + 2).factorial : ℚ)) • δ ^ (x + 2) := by ring
          rw [hsub]
          refine (I ^ (k + 1)).sum_mem fun m _ => ?_
          rw [Algebra.smul_def]
          refine (I ^ (k + 1)).mul_mem_left _ ?_
          have h1 : δ ^ (m + 2) = δ ^ m * δ * δ := by ring
          rw [h1, pow_succ]
          exact Ideal.mul_mem_mul ((I ^ k).mul_mem_left _ hδ_k) hδ_I
      have hid : (1 + a) - truncExp N z * truncExp N δ =
          - truncExp N z * (truncExp N δ - (1 + δ)) := by
        have hmul : truncExp N z * δ = (1 + a) - truncExp N z := by
          dsimp only [δ]
          rw [← mul_assoc, mul_comm (truncExp N z) e_neg, he_neg_inv, one_mul]
        linear_combination -hmul
      rw [hid]
      exact (I ^ (k + 1)).mul_mem_left _ hhigher
  rcases hstep N with ⟨z, hz, hdiff⟩
  rw [hI] at hdiff
  exact ⟨z, hz, by linear_combination -(Ideal.mem_bot.mp hdiff)⟩

/-! ### Pillar 1: Artin–Hasse & Witt exponential over nilpotent ℚ-algebras -/

lemma artinHasseLog_mem {R : Type*} [CommRing R] [Algebra ℚ R] {I : Ideal R} {p N : ℕ}
    [Fact p.Prime] {x : R} (hx : x ∈ I) : artinHasseLog p N x ∈ I := by
  unfold artinHasseLog
  refine I.sum_mem fun k _ => ?_
  rw [Algebra.smul_def]
  have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
  obtain ⟨m, hm⟩ : ∃ m, p ^ k = m + 1 := ⟨p ^ k - 1, by omega⟩
  rw [hm, pow_succ]
  exact I.mul_mem_left _ (I.mul_mem_left _ hx)

lemma artinHasseLog_zero {R : Type*} [CommRing R] [Algebra ℚ R] {p N : ℕ} [Fact p.Prime] :
    artinHasseLog p N (0 : R) = 0 := by
  unfold artinHasseLog
  refine Finset.sum_eq_zero fun k _ => ?_
  have hne : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : p.Prime).ne_zero
  rw [zero_pow hne, smul_zero]

lemma artinHasseExp_zero {R : Type*} [CommRing R] [Algebra ℚ R] {p N : ℕ} [Fact p.Prime]
    (hN : 1 ≤ N) : artinHasseExp p N (0 : R) = 1 := by
  unfold artinHasseExp
  rw [artinHasseLog_zero, truncExp_zero hN]

lemma wittGhostSum_eq_sum_artinHasseLog {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {I : Ideal R} {N M : ℕ} (hI : I ^ N = 0)
    {ξ : WittVector p R} (hξ : HasNilpSupport p I M ξ) :
    wittGhostSum p N M ξ = ∑ n ∈ Finset.range M, artinHasseLog p N (ξ.coeff n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold wittGhostSum artinHasseLog
  -- Expand ghostComponent m ξ = ∑ i ∈ range (m + 1), p^i * (ξ.coeff i)^(p^(m-i))
  have hgh : ∀ m, ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m ξ =
      ∑ n ∈ Finset.range (m + 1), ((1 : ℚ) / ((p : ℚ) ^ (m - n))) • (ξ.coeff n) ^ (p ^ (m - n)) := by
    intro m
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [Algebra.smul_def, ← mul_assoc, show (p : R) ^ n = algebraMap ℚ R ((p : ℚ) ^ n) by simp,
      ← map_mul, ← Algebra.smul_def]
    congr 1
    have hpow : (p : ℚ) ^ m = (p : ℚ) ^ n * (p : ℚ) ^ (m - n) := by
      rw [← pow_add, Nat.add_sub_of_le hnm]
    rw [hpow]
    field_simp [hp0]
  simp_rw [hgh]
  -- Swap sums via Finset.sum_sigma'
  rw [Finset.sum_sigma', Finset.sum_sigma']
  -- Filter LHS to n < M and m - n < N
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun s : Σ _ : ℕ, ℕ => s.2 < M ∧ s.1 - s.2 < N)]
  have hzero : ∑ s ∈ ((Finset.range (M + N)).sigma (fun m => Finset.range (m + 1))).filter
      (fun s => ¬ (s.2 < M ∧ s.1 - s.2 < N)),
      ((1 : ℚ) / ((p : ℚ) ^ (s.1 - s.2))) • (ξ.coeff s.2) ^ (p ^ (s.1 - s.2)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hnot := (Finset.mem_filter.mp hs).2
    by_cases hM : s.2 < M
    · have hNle : N ≤ s.1 - s.2 := by omega
      have hpow_ge : N ≤ p ^ (s.1 - s.2) := le_trans hNle (nat_pow_ge_self hp2 (s.1 - s.2))
      rw [pow_eq_zero_of_ideal_pow_eq_zero hI hpow_ge (hξ.1 s.2), smul_zero]
    · have h0 : ξ.coeff s.2 = 0 := hξ.2 s.2 (by omega)
      rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun s _ => ⟨s.2, s.1 - s.2⟩) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs ⊢
    exact hs.2
  · intro s1 hs1 s2 hs2 heq
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hs1 hs2
    have h2 : s1.2 = s2.2 := congrArg Sigma.fst heq
    have h1 : s1.1 - s1.2 = s2.1 - s2.2 := by simpa using congrArg Sigma.snd heq
    exact Sigma.ext (by omega) (by simp [h2])
  · intro t ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht
    refine ⟨⟨t.1 + t.2, t.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, ⟨ht.1, by omega⟩⟩
    · exact Sigma.ext rfl (by simp)
  · intro _ _; rfl

lemma ghostComponent_mem_ideal {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] {I : Ideal R}
    {ξ : WittVector p R} (hξ : ∀ n, ξ.coeff n ∈ I) (m : ℕ) :
    WittVector.ghostComponent m ξ ∈ I := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast]
  refine I.sum_mem fun n _ => ?_
  have hpos : 1 ≤ p ^ (m - n) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ : ∃ k, p ^ (m - n) = k + 1 := ⟨p ^ (m - n) - 1, by omega⟩
  rw [hk, pow_succ]
  exact I.mul_mem_left _ (I.mul_mem_left _ (hξ n))

lemma ghostComponent_eq_zero_of_support {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {I : Ideal R} {N M : ℕ} (hI : I ^ N = 0)
    {ξ : WittVector p R} (hξ : HasNilpSupport p I M ξ) {m : ℕ} (hm : M + N ≤ m) :
    WittVector.ghostComponent m ξ = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hn : n < M
  · have hNle : N ≤ p ^ (m - n) := le_trans (by omega) (nat_pow_ge_self hp2 (m - n))
    rw [pow_eq_zero_of_ideal_pow_eq_zero hI hNle (hξ.1 n), mul_zero]
  · rw [hξ.2 n (by omega), zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

lemma coeff_mem_ideal_of_ghost_mem {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {ξ : WittVector p R} (hgh : ∀ m, WittVector.ghostComponent m ξ ∈ I) :
    ∀ n, ξ.coeff n ∈ I := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hgn : WittVector.ghostComponent n ξ ∈ I := hgh n
    rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow] at hgn
    simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast] at hgn
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hgn
    have hprev : ∑ i ∈ Finset.range n, (p : R) ^ i * ξ.coeff i ^ p ^ (n - i) ∈ I := by
      refine I.sum_mem fun i hi => ?_
      have hpos : 1 ≤ p ^ (n - i) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
      obtain ⟨k, hk⟩ : ∃ k, p ^ (n - i) = k + 1 := ⟨p ^ (n - i) - 1, by omega⟩
      rw [hk, pow_succ]
      exact I.mul_mem_left _ (I.mul_mem_left _ (ih i (Finset.mem_range.mp hi)))
    have hpn : (p : R) ^ n * ξ.coeff n ∈ I := by
      have := I.sub_mem hgn hprev
      simpa using this
    have hunit : ((1 : ℚ) / ((p : ℚ) ^ n)) • ((p : R) ^ n * ξ.coeff n) = ξ.coeff n := by
      rw [Algebra.smul_def, ← mul_assoc]
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have h1 : (algebraMap ℚ R) (1 / (p : ℚ) ^ n) * (p : R) ^ n = 1 := by
        rw [show (p : R) ^ n = algebraMap ℚ R ((p : ℚ) ^ n) by simp, ← map_mul]
        simp [hp0]
      rw [h1, one_mul]
    rw [← hunit, Algebra.smul_def]
    exact I.mul_mem_left _ hpn

lemma coeff_eq_zero_of_ghost_zero {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N K : ℕ} (hI : I ^ N = 0)
    {ξ : WittVector p R} (hξI : ∀ n, ξ.coeff n ∈ I)
    (hgh : ∀ m, K ≤ m → WittVector.ghostComponent m ξ = 0) :
    ∀ n, K + N ≤ n → ξ.coeff n = 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Prove by induction on d that for all n ≥ K + d, ξ.coeff n ∈ I ^ (d + 2)
  have hstep : ∀ d n, K + d ≤ n → ξ.coeff n ∈ I ^ (d + 2) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro n hn
      have hgn : WittVector.ghostComponent n ξ = 0 := hgh n (by omega)
      rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow] at hgn
      simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast] at hgn
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hgn
      have hpn_eq : (p : R) ^ n * ξ.coeff n =
          - ∑ i ∈ Finset.range n, (p : R) ^ i * ξ.coeff i ^ p ^ (n - i) := by
        linear_combination hgn
      have hsum_mem : ∑ i ∈ Finset.range n, (p : R) ^ i * ξ.coeff i ^ p ^ (n - i) ∈ I ^ (d + 2) := by
        refine (I ^ (d + 2)).sum_mem fun i hi => ?_
        have hin : i < n := Finset.mem_range.mp hi
        refine (I ^ (d + 2)).mul_mem_left _ ?_
        by_cases hiK : i < K
        · have hge : d + 2 ≤ p ^ (n - i) := by
            have h1 : d + 1 ≤ n - i := by omega
            exact le_trans (by omega) (prime_pow_ge_add_one hp2 (n - i))
          exact Ideal.pow_le_pow_right hge (pow_mem_ideal_pow (hξI i) (p ^ (n - i)))
        · by_cases hiKd : i < K + d
          · let j := i - K
            have hj : j < d := by omega
            have hmem_j : ξ.coeff i ∈ I ^ (j + 2) := ih j hj i (by omega)
            have hpow_j : ξ.coeff i ^ p ^ (n - i) ∈ (I ^ (j + 2)) ^ p ^ (n - i) :=
              pow_mem_ideal_pow hmem_j (p ^ (n - i))
            rw [← pow_mul] at hpow_j
            have hge : d + 2 ≤ (j + 2) * p ^ (n - i) := by
              have h1 : d - j + 1 ≤ p ^ (n - i) := by
                have hni : d - j ≤ n - i := by omega
                exact le_trans (by omega) (prime_pow_ge_add_one hp2 (n - i))
              have h2 : d + 2 ≤ (j + 2) * (d - j + 1) := by
                have hdj : j + (d - j) = d := by omega
                nlinarith
              exact le_trans h2 (Nat.mul_le_mul_left (j + 2) h1)
            exact Ideal.pow_le_pow_right hge hpow_j
          · cases hd : d with
            | zero =>
              have hge : 2 ≤ p ^ (n - i) := le_trans (by omega) (prime_pow_ge_add_one hp2 (n - i))
              exact Ideal.pow_le_pow_right hge (pow_mem_ideal_pow (hξI i) (p ^ (n - i)))
            | succ d' =>
              have hmem_d' : ξ.coeff i ∈ I ^ (d' + 2) := ih d' (by omega) i (by omega)
              have hpow_d' : ξ.coeff i ^ p ^ (n - i) ∈ (I ^ (d' + 2)) ^ p ^ (n - i) :=
                pow_mem_ideal_pow hmem_d' (p ^ (n - i))
              rw [← pow_mul] at hpow_d'
              have hge : d' + 3 ≤ (d' + 2) * p ^ (n - i) := by
                have h2 : 2 ≤ p ^ (n - i) := le_trans (by omega) (prime_pow_ge_add_one hp2 (n - i))
                nlinarith
              exact Ideal.pow_le_pow_right hge hpow_d'
      have hpn_mem : (p : R) ^ n * ξ.coeff n ∈ I ^ (d + 2) := by
        rw [hpn_eq]; exact (I ^ (d + 2)).neg_mem hsum_mem
      have hunit : ((1 : ℚ) / ((p : ℚ) ^ n)) • ((p : R) ^ n * ξ.coeff n) = ξ.coeff n := by
        rw [Algebra.smul_def, ← mul_assoc]
        have h1 : (algebraMap ℚ R) (1 / (p : ℚ) ^ n) * (p : R) ^ n = 1 := by
          rw [show (p : R) ^ n = algebraMap ℚ R ((p : ℚ) ^ n) by simp, ← map_mul]
          simp [hp0]
        rw [h1, one_mul]
      rw [← hunit, Algebra.smul_def]
      exact (I ^ (d + 2)).mul_mem_left _ hpn_mem
  intro n hn
  have hmem : ξ.coeff n ∈ I ^ (N + 2) := hstep N n hn
  have hmem0 : ξ.coeff n ∈ (0 : Ideal R) :=
    hI ▸ Ideal.pow_le_pow_right (by omega : N ≤ N + 2) hmem
  exact Ideal.mem_bot.mp hmem0

lemma witt_add_mem_ideal {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {ξ η : WittVector p R} (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) :
    ∀ n, (ξ + η).coeff n ∈ I := by
  refine coeff_mem_ideal_of_ghost_mem fun m => ?_
  rw [map_add]
  exact I.add_mem (ghostComponent_mem_ideal hξ m) (ghostComponent_mem_ideal hη m)

lemma ghostComponent_injective_of_algebra_rat {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    [Algebra ℚ R] {ξ η : WittVector p R}
    (h : ∀ m, WittVector.ghostComponent m ξ = WittVector.ghostComponent m η) : ξ = η := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hgn := h n
    rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow] at hgn
    simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast] at hgn
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hgn
    have hsum : ∑ i ∈ Finset.range n, (p : R) ^ i * ξ.coeff i ^ p ^ (n - i) =
        ∑ i ∈ Finset.range n, (p : R) ^ i * η.coeff i ^ p ^ (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi)]
    have hpn : (p : R) ^ n * ξ.coeff n = (p : R) ^ n * η.coeff n := by
      linear_combination hgn - hsum
    have hmul := congrArg (fun x => (algebraMap ℚ R) (1 / (p : ℚ) ^ n) * x) hpn
    rw [← mul_assoc, ← mul_assoc] at hmul
    have h1 : (algebraMap ℚ R) (1 / (p : ℚ) ^ n) * (p : R) ^ n = 1 := by
      rw [show (p : R) ^ n = algebraMap ℚ R ((p : ℚ) ^ n) by simp, ← map_mul]
      simp [hp0]
    rw [h1, one_mul, one_mul] at hmul
    exact hmul

/-- Over a `ℚ`-algebra, any sequence of target ghost components `g : ℕ → R` is realized by a
    unique Witt vector `η : WittVector p R`. -/
noncomputable def wittOfGhostAux (p : ℕ) {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : ℕ → R) (n : ℕ) : R :=
  ((1 : ℚ) / ((p : ℚ) ^ n)) •
    (g n - ∑ i : Fin n, (p : R) ^ i.val * (wittOfGhostAux p g i.val) ^ p ^ (n - i.val))

noncomputable def wittOfGhost {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : ℕ → R) : WittVector p R :=
  WittVector.mk p (wittOfGhostAux p g)

lemma ghostComponent_wittOfGhost {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : ℕ → R) (m : ℕ) : WittVector.ghostComponent m (wittOfGhost (p := p) g) = g m := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one]
  have hcoeff : (wittOfGhost (p := p) g).coeff m =
      ((1 : ℚ) / ((p : ℚ) ^ m)) •
        (g m - ∑ i ∈ Finset.range m, (p : R) ^ i * (wittOfGhost (p := p) g).coeff i ^ p ^ (m - i)) := by
    unfold wittOfGhost
    simp only [WittVector.coeff_mk]
    rw [wittOfGhostAux]
    congr 2
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_range.mp hi)]
  rw [hcoeff, Algebra.smul_def, ← mul_assoc, mul_comm ((p : R) ^ m)]
  have h1 : (algebraMap ℚ R) (1 / (p : ℚ) ^ m) * (p : R) ^ m = 1 := by
    rw [show (p : R) ^ m = algebraMap ℚ R ((p : ℚ) ^ m) by simp, ← map_mul]
    simp [hp0]
  rw [h1, one_mul]
  ring

lemma id_sub_V_injective {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (ξ : WittVector p R) (h : ξ - WittVector.verschiebung ξ = 0) : ξ = 0 := by
  have heq : ξ = WittVector.verschiebung ξ := sub_eq_zero.mp h
  ext n
  induction n with
  | zero =>
    rw [heq, WittVector.verschiebung_coeff_zero, WittVector.zero_coeff]
  | succ n ih =>
    rw [heq, WittVector.verschiebung_coeff_succ, ih, WittVector.zero_coeff, WittVector.zero_coeff]

/-- Solving `artinHasseLog p N x = z` for `x ∈ I` given `z ∈ I` when `I ^ N = 0`. -/
lemma exists_artinHasseLog_eq {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra ℚ R]
    {I : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hI : I ^ N = 0) {z : R} (hz : z ∈ I) :
    ∃ x ∈ I, artinHasseLog p N x = z := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Fixed-point iteration: x_{t+1} = z - ∑_{1 ≤ k < N} p^{-k} x_t^{p^k}
  let F : R → R := fun x =>
    z - ∑ k ∈ Finset.range (N - 1), ((1 : ℚ) / ((p : ℚ) ^ (k + 1))) • x ^ (p ^ (k + 1))
  have hF_mem : ∀ x ∈ I, F x ∈ I := by
    intro x hx
    refine I.sub_mem hz (I.sum_mem fun k _ => ?_)
    rw [Algebra.smul_def]
    have hpos : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
    obtain ⟨m, hm⟩ : ∃ m, p ^ (k + 1) = m + 1 := ⟨p ^ (k + 1) - 1, by omega⟩
    rw [hm]
    exact I.mul_mem_left _ (by rw [pow_succ]; exact I.mul_mem_left _ hx)
  have hF_lip : ∀ k x y, x ∈ I → y ∈ I → x - y ∈ I ^ k → F x - F y ∈ I ^ (k + 1) := by
    intro k x y hx hy hxy
    have hsub : F x - F y =
        - ∑ j ∈ Finset.range (N - 1),
          ((1 : ℚ) / ((p : ℚ) ^ (j + 1))) • (x ^ (p ^ (j + 1)) - y ^ (p ^ (j + 1))) := by
      dsimp only [F]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub, ← smul_neg, neg_sub]
    rw [hsub]
    refine (I ^ (k + 1)).neg_mem ((I ^ (k + 1)).sum_mem fun j _ => ?_)
    rw [Algebra.smul_def]
    refine (I ^ (k + 1)).mul_mem_left _ ?_
    have hge2 : 2 ≤ p ^ (j + 1) := le_trans hp2 (Nat.le_self_pow (Nat.succ_ne_zero j) p)
    obtain ⟨m, hm⟩ : ∃ m, p ^ (j + 1) = m + 2 := ⟨p ^ (j + 1) - 2, by omega⟩
    rw [hm]
    -- x^(m+2) - y^(m+2) = (x - y) * ∑_{i < m+2} x^i * y^(m+1-i), and each term in the sum is in I
    have hfac : x ^ (m + 2) - y ^ (m + 2) =
        (x - y) * ∑ i ∈ Finset.range (m + 2), x ^ i * y ^ (m + 1 - i) :=
      (geom_sum₂_mul x y (m + 2)).symm.trans (mul_comm _ _)
    rw [hfac, pow_succ]
    refine Ideal.mul_mem_mul hxy (I.sum_mem fun i hi => ?_)
    have hi' : i < m + 2 := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [pow_zero, one_mul, Nat.sub_zero, pow_succ]
      exact I.mul_mem_left _ hy
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [pow_succ]
      exact I.mul_mem_right _ (I.mul_mem_left _ hx)
  let seq : ℕ → R := Nat.rec 0 (fun _ prev => F prev)
  have hseq_mem : ∀ t, seq t ∈ I := by
    intro t
    induction t with
    | zero => exact I.zero_mem
    | succ t ih => exact hF_mem _ ih
  have hseq_diff : ∀ t, seq (t + 1) - seq t ∈ I ^ (t + 1) := by
    intro t
    induction t with
    | zero =>
      change F 0 - 0 ∈ I ^ 1
      rw [sub_zero, pow_one]
      exact hF_mem 0 I.zero_mem
    | succ t ih =>
      exact hF_lip (t + 1) (seq (t + 1)) (seq t) (hseq_mem (t + 1)) (hseq_mem t) ih
  refine ⟨seq N, hseq_mem N, ?_⟩
  have hfix : F (seq N) = seq N := by
    have hmem : seq (N + 1) - seq N ∈ I ^ (N + 1) := hseq_diff N
    have hmem0 : seq (N + 1) - seq N ∈ (0 : Ideal R) :=
      hI ▸ Ideal.pow_le_pow_right (by omega : N ≤ N + 1) hmem
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem0)
  unfold artinHasseLog
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_one, div_one, one_smul]
  dsimp only [F] at hfix
  simp only [Nat.add_sub_cancel] at hfix
  linear_combination -hfix

private lemma ghostComponent_verschiebung_zero' {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (η : WittVector p R) : WittVector.ghostComponent 0 (WittVector.verschiebung η) = 0 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp [WittVector.verschiebung_coeff_zero]

private lemma ghostComponent_verschiebung_succ' {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (η : WittVector p R) (m : ℕ) :
    WittVector.ghostComponent (m + 1) (WittVector.verschiebung η) =
      (p : R) * WittVector.ghostComponent m η := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    wittPolynomial_eq_sum_C_mul_X_pow, wittPolynomial_eq_sum_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast]
  rw [Finset.sum_range_succ', WittVector.verschiebung_coeff_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WittVector.verschiebung_coeff_succ, Nat.succ_sub_succ, pow_succ', mul_assoc]

theorem pillar1 :
    ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra ℚ R]
      (I : Ideal R) (N : ℕ), 1 ≤ N → I ^ N = 0 →
      (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
        wittExpQ p N M ξ = truncExp N (wittGhostSum p N M ξ) ∧
        IsFormalGm I (wittExpQ p N M ξ)) ∧
      (∀ (M1 M2 : ℕ) (ξ : WittVector p R),
        HasNilpSupport p I M1 ξ → HasNilpSupport p I M2 ξ →
        wittExpQ p N M1 ξ = wittExpQ p N M2 ξ) ∧
      (∀ (M : ℕ) (ξ η : WittVector p R),
        HasNilpSupport p I M ξ → HasNilpSupport p I M η →
        HasNilpSupport p I (M + 2 * N) (ξ + η) ∧
        wittExpQ p N (M + 2 * N) (ξ + η) = wittExpQ p N M ξ * wittExpQ p N M η) ∧
      (∀ ξ : WittVector p R, IsNilpWitt p I ξ →
        ξ - WittVector.verschiebung ξ = 0 → ξ = 0) ∧
      (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
        (wittExpQ p N M ξ = 1 ↔
          ∃ η : WittVector p R, IsNilpWitt p I η ∧ ξ = η - WittVector.verschiebung η)) ∧
      (∃ s : R → WittVector p R,
        (∀ a ∈ I, HasNilpSupport p I 1 (s a) ∧ wittExpQ p N 1 (s a) = 1 + a) ∧
        (∀ a ∈ I, ∀ b ∈ I,
          wittExpQ p N (1 + 2 * N) (s a + s b) - 1 = a + b + a * b)) := by
  intro p _ R _ _ I N hN hI
  have h1a : ∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
      wittExpQ p N M ξ = truncExp N (wittGhostSum p N M ξ) ∧
      IsFormalGm I (wittExpQ p N M ξ) := by
    intro M ξ hξ
    have heq : wittExpQ p N M ξ = truncExp N (wittGhostSum p N M ξ) := by
      unfold wittExpQ artinHasseExp
      rw [wittGhostSum_eq_sum_artinHasseLog hI hξ]
      symm
      exact truncExp_sum hN hI (Finset.range M) (fun n => artinHasseLog p N (ξ.coeff n))
        (fun n _ => artinHasseLog_mem (hξ.1 n))
    refine ⟨heq, ?_⟩
    rw [heq]
    refine truncExp_mem_formalGm hN ?_
    rw [wittGhostSum_eq_sum_artinHasseLog hI hξ]
    exact I.sum_mem fun n _ => artinHasseLog_mem (hξ.1 n)
  have h1b : ∀ (M1 M2 : ℕ) (ξ : WittVector p R),
      HasNilpSupport p I M1 ξ → HasNilpSupport p I M2 ξ →
      wittExpQ p N M1 ξ = wittExpQ p N M2 ξ := by
    intro M1 M2 ξ h1 h2
    have hgrow : ∀ M K, M ≤ K → HasNilpSupport p I M ξ → wittExpQ p N M ξ = wittExpQ p N K ξ := by
      intro M K hMK hM
      unfold wittExpQ
      refine Finset.prod_subset (Finset.range_mono hMK) fun n _ hn => ?_
      have hge : M ≤ n := by simp only [Finset.mem_range] at hn; omega
      rw [hM.2 n hge, artinHasseExp_zero hN]
    rw [hgrow M1 (max M1 M2) (le_max_left _ _) h1, ← hgrow M2 (max M1 M2) (le_max_right _ _) h2]
  have h1c : ∀ (M : ℕ) (ξ η : WittVector p R),
      HasNilpSupport p I M ξ → HasNilpSupport p I M η →
      HasNilpSupport p I (M + 2 * N) (ξ + η) ∧
      wittExpQ p N (M + 2 * N) (ξ + η) = wittExpQ p N M ξ * wittExpQ p N M η := by
    intro M ξ η hξ hη
    have hIadd : ∀ n, (ξ + η).coeff n ∈ I := witt_add_mem_ideal hξ.1 hη.1
    have hgh0 : ∀ m, M + N ≤ m → WittVector.ghostComponent m (ξ + η) = 0 := by
      intro m hm
      rw [map_add, ghostComponent_eq_zero_of_support hI hξ hm,
        ghostComponent_eq_zero_of_support hI hη hm, add_zero]
    have hsupp : HasNilpSupport p I (M + 2 * N) (ξ + η) := by
      refine ⟨hIadd, fun n hn => coeff_eq_zero_of_ghost_zero hI hIadd hgh0 n (by omega)⟩
    refine ⟨hsupp, ?_⟩
    rw [(h1a (M + 2 * N) (ξ + η) hsupp).1, (h1a M ξ hξ).1, (h1a M η hη).1]
    have hgh_sum : wittGhostSum p N (M + 2 * N) (ξ + η) =
        wittGhostSum p N M ξ + wittGhostSum p N M η := by
      unfold wittGhostSum
      have hsplit : ∀ (ζ : WittVector p R), HasNilpSupport p I M ζ →
          ∑ m ∈ Finset.range (M + 2 * N + N), ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m ζ =
          ∑ m ∈ Finset.range (M + N), ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m ζ := by
        intro ζ hζ
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm => ?_
        have hge : M + N ≤ m := by simp only [Finset.mem_range] at hm; omega
        rw [ghostComponent_eq_zero_of_support hI hζ hge, smul_zero]
      simp_rw [map_add, smul_add, Finset.sum_add_distrib]
      rw [hsplit ξ hξ, hsplit η hη]
    rw [hgh_sum]
    have hmemξ : wittGhostSum p N M ξ ∈ I := by
      rw [wittGhostSum_eq_sum_artinHasseLog hI hξ]
      exact I.sum_mem fun n _ => artinHasseLog_mem (hξ.1 n)
    have hmemη : wittGhostSum p N M η ∈ I := by
      rw [wittGhostSum_eq_sum_artinHasseLog hI hη]
      exact I.sum_mem fun n _ => artinHasseLog_mem (hη.1 n)
    exact truncExp_add hI hmemξ hmemη
  refine ⟨h1a, h1b, h1c, ?_, ?_, ?_⟩
  · -- 1d. Injectivity of id - V
    intro ξ _ h
    exact id_sub_V_injective ξ h
  · -- 1e. Exactness: ker(Φ) = Im(id - V)
    intro M ξ hξ
    constructor
    · intro hΦ
      rw [(h1a M ξ hξ).1] at hΦ
      have hmemξ : wittGhostSum p N M ξ ∈ I := by
        rw [wittGhostSum_eq_sum_artinHasseLog hI hξ]
        exact I.sum_mem fun n _ => artinHasseLog_mem (hξ.1 n)
      have hsum0 : wittGhostSum p N M ξ = 0 := (truncExp_eq_one_iff hN hI hmemξ).mp hΦ
      -- Define target ghost components g m = p^m * ∑_{k ≤ m} p^{-k} w_k(ξ)
      let g : ℕ → R := fun m =>
        (p : R) ^ m * ∑ k ∈ Finset.range (m + 1),
          ((1 : ℚ) / ((p : ℚ) ^ k)) • WittVector.ghostComponent k ξ
      let η : WittVector p R := wittOfGhost (p := p) g
      have hghη : ∀ m, WittVector.ghostComponent m η = g m := ghostComponent_wittOfGhost g
      have hηI : ∀ n, η.coeff n ∈ I := by
        refine coeff_mem_ideal_of_ghost_mem fun m => ?_
        rw [hghη m]
        refine I.mul_mem_left _ (I.sum_mem fun k _ => ?_)
        rw [Algebra.smul_def]
        exact I.mul_mem_left _ (ghostComponent_mem_ideal hξ.1 k)
      have hghη0 : ∀ m, M + N ≤ m → WittVector.ghostComponent m η = 0 := by
        intro m hm
        rw [hghη m]
        dsimp only [g]
        have hsum_eq : ∑ k ∈ Finset.range (m + 1),
            ((1 : ℚ) / ((p : ℚ) ^ k)) • WittVector.ghostComponent k ξ = wittGhostSum p N M ξ := by
          unfold wittGhostSum
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
          have hge : M + N ≤ k := by simp only [Finset.mem_range] at hk; omega
          rw [ghostComponent_eq_zero_of_support hI hξ hge, smul_zero]
        rw [hsum_eq, hsum0, mul_zero]
      refine ⟨η, ⟨hηI, M + 2 * N, fun n hn => coeff_eq_zero_of_ghost_zero hI hηI hghη0 n (by omega)⟩, ?_⟩
      refine ghostComponent_injective_of_algebra_rat fun m => ?_
      rw [map_sub, hghη m]
      cases m with
      | zero =>
        rw [ghostComponent_verschiebung_zero', sub_zero]
        dsimp only [g]
        simp
      | succ m =>
        rw [ghostComponent_verschiebung_succ', hghη m]
        dsimp only [g]
        rw [Finset.sum_range_succ, mul_add]
        have h1 : (p : R) ^ (m + 1) * (((1 : ℚ) / ((p : ℚ) ^ (m + 1))) • WittVector.ghostComponent (m + 1) ξ) =
            WittVector.ghostComponent (m + 1) ξ := by
          rw [Algebra.smul_def, ← mul_assoc, mul_comm ((p : R) ^ (m + 1))]
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
          have hinv : (algebraMap ℚ R) (1 / (p : ℚ) ^ (m + 1)) * (p : R) ^ (m + 1) = 1 := by
            rw [show (p : R) ^ (m + 1) = algebraMap ℚ R ((p : ℚ) ^ (m + 1)) by simp, ← map_mul]
            simp [hp0]
          rw [hinv, one_mul]
        rw [h1, pow_succ', mul_assoc]
        ring
    · rintro ⟨η, ⟨hηI, M', hM'⟩, rfl⟩
      have hηsupp : HasNilpSupport p I M' η := ⟨hηI, hM'⟩
      have hVsupp : HasNilpSupport p I (M' + 1) (WittVector.verschiebung η) := by
        refine ⟨fun n => ?_, fun n hn => ?_⟩
        · cases n with
          | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
          | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
        · cases n with
          | zero => omega
          | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hM' n (by omega)
      -- Use ghost sum directly at K = max M (M' + 1)
      let K := max M (M' + 1)
      have hξK : HasNilpSupport p I K (η - WittVector.verschiebung η) :=
        ⟨hξ.1, fun n hn => hξ.2 n (by omega)⟩
      rw [h1b M K _ hξ hξK, (h1a K _ hξK).1]
      have hgh0 : wittGhostSum p N K (η - WittVector.verschiebung η) = 0 := by
        unfold wittGhostSum
        simp_rw [map_sub, smul_sub, Finset.sum_sub_distrib]
        have hVsum : ∑ m ∈ Finset.range (K + N),
            ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m (WittVector.verschiebung η) =
            ∑ m ∈ Finset.range (K + N),
            ((1 : ℚ) / ((p : ℚ) ^ m)) • WittVector.ghostComponent m η := by
          obtain ⟨T, hT⟩ : ∃ T, K + N = T + 1 := ⟨K + N - 1, by omega⟩
          rw [hT, Finset.sum_range_succ', ghostComponent_verschiebung_zero', smul_zero, add_zero]
          rw [Finset.sum_range_succ]
          have hlast : WittVector.ghostComponent T η = 0 :=
            ghostComponent_eq_zero_of_support hI hηsupp (by omega)
          rw [hlast, smul_zero, add_zero]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [ghostComponent_verschiebung_succ', Algebra.smul_def, ← mul_assoc,
            show (p : R) = algebraMap ℚ R (p : ℚ) by simp, ← map_mul, ← Algebra.smul_def]
          congr 1
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
          rw [pow_succ]
          field_simp [hp0]
        rw [hVsum, sub_self]
      rw [hgh0, truncExp_zero hN]
  · -- 1f. Section s and formal group law X + Y + X * Y
    classical
    let s : R → WittVector p R := fun a =>
      if ha : a ∈ I then
        let z := Classical.choose (exists_truncExp_eq hN hI ha)
        let hz := (Classical.choose_spec (exists_truncExp_eq hN hI ha)).1
        singleWitt p (Classical.choose (exists_artinHasseLog_eq (p := p) hN hI hz))
      else 0
    have hs : ∀ a ∈ I, HasNilpSupport p I 1 (s a) ∧ wittExpQ p N 1 (s a) = 1 + a := by
      intro a ha
      dsimp only [s]
      rw [dif_pos ha]
      let z := Classical.choose (exists_truncExp_eq hN hI ha)
      have hz := Classical.choose_spec (exists_truncExp_eq hN hI ha)
      let x := Classical.choose (exists_artinHasseLog_eq (p := p) hN hI hz.1)
      have hx := Classical.choose_spec (exists_artinHasseLog_eq (p := p) hN hI hz.1)
      refine ⟨⟨fun n => ?_, fun n hn => ?_⟩, ?_⟩
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        split_ifs
        · exact hx.1
        · exact I.zero_mem
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        rw [if_neg (by omega)]
      · unfold wittExpQ artinHasseExp singleWitt
        simp only [Finset.range_one, Finset.prod_singleton, WittVector.coeff_mk, ↓reduceIte]
        rw [hx.2, hz.2]
    refine ⟨s, hs, fun a ha b hb => ?_⟩
    have hmul := (h1c 1 (s a) (s b) (hs a ha).1 (hs b hb).1).2
    rw [hmul, (hs a ha).2, (hs b hb).2]
    ring

/-! ### Pillar 2: Universal Witt addition mod `I ^ 3 = 0` -/

private lemma wittAdd_coeff_zero_eval {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (ξ η : WittVector p R) : (ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0 :=
  WittVector.add_coeff_zero ξ η

/-- A polynomial `f : MvPolynomial σ ℤ` lies in `I_univ ^ k` (generated by all variables)
    iff every monomial in `f.support` has total degree ≥ `k`.
    In particular, if `(c : ℤ) • f ∈ I_univ ^ k` with `c ≠ 0`, then `f ∈ I_univ ^ k`. -/
private def degAtLeast {σ : Type*} (k : ℕ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ d ∈ f.support, k ≤ d.sum (fun _ e => e)

private lemma degAtLeast_zero {σ : Type*} (k : ℕ) : degAtLeast k (0 : MvPolynomial σ ℤ) := by
  intro d hd; simp at hd

private lemma degAtLeast_add {σ : Type*} {k : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : degAtLeast k f) (hg : degAtLeast k g) : degAtLeast k (f + g) := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hf d h
  · exact hg d h

private lemma degAtLeast_neg {σ : Type*} {k : ℕ} {f : MvPolynomial σ ℤ}
    (hf : degAtLeast k f) : degAtLeast k (-f) := by
  intro d hd
  rw [MvPolynomial.support_neg] at hd
  exact hf d hd

private lemma degAtLeast_sub {σ : Type*} {k : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : degAtLeast k f) (hg : degAtLeast k g) : degAtLeast k (f - g) := by
  rw [sub_eq_add_neg]; exact degAtLeast_add hf (degAtLeast_neg hg)

private lemma degAtLeast_mul {σ : Type*} {k₁ k₂ : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : degAtLeast k₁ f) (hg : degAtLeast k₂ g) : degAtLeast (k₁ + k₂) (f * g) := by
  classical
  intro d hd
  have hmem := MvPolynomial.support_mul f g hd
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨d1, hd1, d2, hd2, rfl⟩
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.add_le_add (hf d1 hd1) (hg d2 hd2)

private lemma degAtLeast_mul_left {σ : Type*} {k : ℕ} (c : MvPolynomial σ ℤ)
    {f : MvPolynomial σ ℤ} (hf : degAtLeast k f) : degAtLeast k (c * f) := by
  have h0 : degAtLeast 0 c := fun _ _ => Nat.zero_le _
  simpa using degAtLeast_mul h0 hf

private lemma degAtLeast_pow {σ : Type*} {k : ℕ} {f : MvPolynomial σ ℤ}
    (hf : degAtLeast k f) (m : ℕ) : degAtLeast (k * m) (f ^ m) := by
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ]
    exact degAtLeast_mul ih hf

private lemma degAtLeast_mono {σ : Type*} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {f : MvPolynomial σ ℤ} (hf : degAtLeast k₂ f) : degAtLeast k₁ f :=
  fun d hd => le_trans hle (hf d hd)

private lemma degAtLeast_X {σ : Type*} (i : σ) : degAtLeast 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  intro d hd
  rw [MvPolynomial.support_X] at hd
  rw [Finset.mem_singleton.mp hd]
  simp

private lemma degAtLeast_of_nat_mul {σ : Type*} {k c : ℕ} (hc : c ≠ 0)
    {f : MvPolynomial σ ℤ} (h : degAtLeast k ((c : MvPolynomial σ ℤ) * f)) : degAtLeast k f := by
  intro d hd
  apply h d
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [show (c : MvPolynomial σ ℤ) = MvPolynomial.C (c : ℤ) from rfl, MvPolynomial.coeff_C_mul]
  exact mul_ne_zero (Int.natCast_ne_zero.mpr hc) hd

private lemma degAtLeast_sum {σ ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, degAtLeast k (f i)) : degAtLeast k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degAtLeast_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degAtLeast_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma aeval_eq_zero_of_degAtLeast {σ : Type*} {R : Type*} [CommRing R] {I : Ideal R}
    {k : ℕ} (hI : I ^ k = 0) (v : σ → R) (hv : ∀ i, v i ∈ I)
    {f : MvPolynomial σ ℤ} (hf : degAtLeast k f) :
    MvPolynomial.aeval v f = 0 := by
  classical
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have hmem : d.prod (fun i e => v i ^ e) ∈ I ^ (d.sum fun _ e => e) := by
    rw [Finsupp.prod, Finsupp.sum]
    clear hf hd
    induction d.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (pow_mem_ideal_pow (hv a) (d a)) ih
  have hmem0 : d.prod (fun i e => v i ^ e) ∈ (0 : Ideal R) :=
    hI ▸ Ideal.pow_le_pow_right (hf d hd) hmem
  rw [Ideal.mem_bot.mp hmem0, mul_zero]

private lemma wittAdd_ghost_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
      (WittVector.wittAdd p i) ^ p ^ (n - i) =
    (∑ i ∈ Finset.range (n + 1), ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
      (MvPolynomial.X (0, i)) ^ p ^ (n - i)) +
    (∑ i ∈ Finset.range (n + 1), ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
      (MvPolynomial.X (1, i)) ^ p ^ (n - i)) := by
  let X0 : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (fun i => MvPolynomial.X (0, i))
  let X1 : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ) := WittVector.mk p (fun i => MvPolynomial.X (1, i))
  have hcoeff : ∀ i, (X0 + X1).coeff i = WittVector.wittAdd p i := by
    intro i
    rw [WittVector.add_coeff]
    have hfun : (fun (ij : Fin 2 × ℕ) => Matrix.vecCons X0.coeff (Matrix.vecCons X1.coeff Matrix.vecEmpty) ij.1 ij.2) =
        (MvPolynomial.X : Fin 2 × ℕ → MvPolynomial (Fin 2 × ℕ) ℤ) := by
      funext ⟨j, k⟩
      fin_cases j <;> rfl
    change MvPolynomial.aeval (fun ij : Fin 2 × ℕ => Matrix.vecCons X0.coeff (Matrix.vecCons X1.coeff Matrix.vecEmpty) ij.1 ij.2)
      (WittVector.wittAdd p i) = WittVector.wittAdd p i
    rw [hfun]
    exact MvPolynomial.aeval_X_left_apply (WittVector.wittAdd p i)
  have hgh : WittVector.ghostComponent n (X0 + X1) =
      WittVector.ghostComponent n X0 + WittVector.ghostComponent n X1 := map_add _ X0 X1
  simp only [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul,
    map_pow, MvPolynomial.aeval_X, map_natCast, hcoeff] at hgh
  exact hgh

private lemma wittAdd_degAtLeast_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    degAtLeast 1 (WittVector.wittAdd p n) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hbind := wittAdd_ghost_eq p n
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
    simp only [Nat.sub_self, pow_zero, pow_one] at hbind
    have heq : ((p ^ n : ℕ) : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p n =
        (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
            (MvPolynomial.X (0, i)) ^ p ^ (n - i) +
          ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ n) * MvPolynomial.X (0, n)) +
        (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
            (MvPolynomial.X (1, i)) ^ p ^ (n - i) +
          ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ n) * MvPolynomial.X (1, n)) -
        ∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
            (WittVector.wittAdd p i) ^ p ^ (n - i) := by
      simp only [Nat.cast_pow]
      linear_combination hbind
    refine degAtLeast_of_nat_mul (pow_ne_zero n hp0) ?_
    rw [heq]
    refine degAtLeast_sub (degAtLeast_add ?_ ?_) ?_
    · refine degAtLeast_add (degAtLeast_sum _ _ fun i _ => degAtLeast_mul_left _ ?_)
        (degAtLeast_mul_left _ (degAtLeast_X _))
      exact degAtLeast_mono (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)
        (by simpa using degAtLeast_pow (degAtLeast_X (0, i)) (p ^ (n - i)))
    · refine degAtLeast_add (degAtLeast_sum _ _ fun i _ => degAtLeast_mul_left _ ?_)
        (degAtLeast_mul_left _ (degAtLeast_X _))
      exact degAtLeast_mono (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)
        (by simpa using degAtLeast_pow (degAtLeast_X (1, i)) (p ^ (n - i)))
    · refine degAtLeast_sum _ _ fun i hi => degAtLeast_mul_left _ ?_
      exact degAtLeast_mono (Nat.one_le_pow _ p (Fact.out : p.Prime).pos)
        (by simpa using degAtLeast_pow (ih i (Finset.mem_range.mp hi)) (p ^ (n - i)))

private lemma wittAdd_two_mod_cube (n : ℕ) :
    degAtLeast 3 (WittVector.wittAdd 2 n -
      match n with
      | 0 => (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ)
      | k + 1 => (MvPolynomial.X (0, k + 1) + MvPolynomial.X (1, k + 1) -
          MvPolynomial.X (0, k) * MvPolynomial.X (1, k) : MvPolynomial (Fin 2 × ℕ) ℤ)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hbind := wittAdd_ghost_eq 2 n
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
    simp only [Nat.sub_self, pow_zero, pow_one] at hbind
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul] at hbind
      rw [hbind, sub_self]
      exact degAtLeast_zero 3
    | succ k =>
      refine degAtLeast_of_nat_mul (pow_ne_zero (k + 1) (by decide : (2 : ℕ) ≠ 0)) ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
      simp only [Nat.add_sub_cancel_left, pow_one] at hbind
      have hdiff : ((2 ^ (k + 1) : ℕ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
            (WittVector.wittAdd 2 (k + 1) -
              (MvPolynomial.X (0, k + 1) + MvPolynomial.X (1, k + 1) -
                MvPolynomial.X (0, k) * MvPolynomial.X (1, k))) =
          (∑ i ∈ Finset.range k, ((2 : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
              (MvPolynomial.X (0, i)) ^ 2 ^ (k + 1 - i)) +
          (∑ i ∈ Finset.range k, ((2 : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
              (MvPolynomial.X (1, i)) ^ 2 ^ (k + 1 - i)) -
          (∑ i ∈ Finset.range k, ((2 : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
              (WittVector.wittAdd 2 i) ^ 2 ^ (k + 1 - i)) -
          ((2 : MvPolynomial (Fin 2 × ℕ) ℤ) ^ k) *
            ((WittVector.wittAdd 2 k) ^ 2 - (MvPolynomial.X (0, k) + MvPolynomial.X (1, k)) ^ 2) := by
        simp only [Nat.cast_pow, Nat.cast_ofNat]
        linear_combination hbind
      rw [hdiff]
      have htail : ∀ (f : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ), (∀ i, degAtLeast 1 (f i)) →
          degAtLeast 3 (∑ i ∈ Finset.range k, ((2 : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
            (f i) ^ 2 ^ (k + 1 - i)) := by
        intro f hf
        refine degAtLeast_sum _ _ fun i hi => degAtLeast_mul_left _ ?_
        have hik : i < k := Finset.mem_range.mp hi
        have hge : 3 ≤ 2 ^ (k + 1 - i) := by
          have h2 : 2 ≤ k + 1 - i := by omega
          have : 2 ^ 2 ≤ 2 ^ (k + 1 - i) := Nat.pow_le_pow_right (by decide) h2
          omega
        exact degAtLeast_mono hge (by simpa using degAtLeast_pow (hf i) (2 ^ (k + 1 - i)))
      refine degAtLeast_sub (degAtLeast_sub (degAtLeast_add
        (htail _ fun i => degAtLeast_X (0, i))
        (htail _ fun i => degAtLeast_X (1, i)))
        (htail _ fun i => wittAdd_degAtLeast_one 2 i)) ?_
      refine degAtLeast_mul_left _ ?_
      have hdeg2 : degAtLeast 2 (WittVector.wittAdd 2 k - (MvPolynomial.X (0, k) + MvPolynomial.X (1, k))) := by
        have hih := ih k (Nat.lt_succ_self k)
        cases k with
        | zero => exact degAtLeast_mono (by decide : 2 ≤ 3) hih
        | succ k' =>
          have hrewrite : WittVector.wittAdd 2 (k' + 1) - (MvPolynomial.X (0, k' + 1) + MvPolynomial.X (1, k' + 1)) =
              (WittVector.wittAdd 2 (k' + 1) -
                (MvPolynomial.X (0, k' + 1) + MvPolynomial.X (1, k' + 1) -
                  MvPolynomial.X (0, k') * MvPolynomial.X (1, k'))) -
              MvPolynomial.X (0, k') * MvPolynomial.X (1, k') := by ring
          rw [hrewrite]
          exact degAtLeast_sub (degAtLeast_mono (by decide : 2 ≤ 3) hih)
            (degAtLeast_mul (degAtLeast_X _) (degAtLeast_X _))
      have hfac : (WittVector.wittAdd 2 k) ^ 2 - (MvPolynomial.X (0, k) + MvPolynomial.X (1, k)) ^ 2 =
          (WittVector.wittAdd 2 k - (MvPolynomial.X (0, k) + MvPolynomial.X (1, k))) *
          (WittVector.wittAdd 2 k + (MvPolynomial.X (0, k) + MvPolynomial.X (1, k))) := by ring
      rw [hfac]
      exact degAtLeast_mul hdeg2 (degAtLeast_add (wittAdd_degAtLeast_one 2 k)
        (degAtLeast_add (degAtLeast_X _) (degAtLeast_X _)))

private lemma wittAdd_odd_mod_cube (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    degAtLeast 3 (WittVector.wittAdd p n - (MvPolynomial.X (0, n) + MvPolynomial.X (1, n))) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hbind := wittAdd_ghost_eq p n
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at hbind
  simp only [Nat.sub_self, pow_zero, pow_one] at hbind
  refine degAtLeast_of_nat_mul (pow_ne_zero n hp0) ?_
  have hdiff : ((p ^ n : ℕ) : MvPolynomial (Fin 2 × ℕ) ℤ) *
        (WittVector.wittAdd p n - (MvPolynomial.X (0, n) + MvPolynomial.X (1, n))) =
      (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
          (MvPolynomial.X (0, i)) ^ p ^ (n - i)) +
      (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
          (MvPolynomial.X (1, i)) ^ p ^ (n - i)) -
      (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
          (WittVector.wittAdd p i) ^ p ^ (n - i)) := by
    simp only [Nat.cast_pow]
    linear_combination hbind
  rw [hdiff]
  have htail : ∀ (f : ℕ → MvPolynomial (Fin 2 × ℕ) ℤ), (∀ i, degAtLeast 1 (f i)) →
      degAtLeast 3 (∑ i ∈ Finset.range n, ((p : MvPolynomial (Fin 2 × ℕ) ℤ) ^ i) *
        (f i) ^ p ^ (n - i)) := by
    intro f hf
    refine degAtLeast_sum _ _ fun i hi => degAtLeast_mul_left _ ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hge : 3 ≤ p ^ (n - i) := le_trans hp3 (Nat.le_self_pow (by omega) p)
    exact degAtLeast_mono hge (by simpa using degAtLeast_pow (hf i) (p ^ (n - i)))
  exact degAtLeast_sub (degAtLeast_add
    (htail _ fun i => degAtLeast_X (0, i))
    (htail _ fun i => degAtLeast_X (1, i)))
    (htail _ fun i => wittAdd_degAtLeast_one p i)

lemma witt2_add_cube {R : Type*} [CommRing R] {I : Ideal R} (hI : I ^ 3 = 0)
    (ξ η : WittVector 2 R) (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) :
    (ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0 ∧
    ∀ n, (ξ + η).coeff (n + 1) = ξ.coeff (n + 1) + η.coeff (n + 1) - ξ.coeff n * η.coeff n := by
  refine ⟨WittVector.add_coeff_zero ξ η, fun n => ?_⟩
  have h0 := aeval_eq_zero_of_degAtLeast hI
    (fun ij : Fin 2 × ℕ => Matrix.vecCons ξ.coeff (Matrix.vecCons η.coeff Matrix.vecEmpty) ij.1 ij.2)
    (fun ⟨j, k⟩ => by fin_cases j <;> simp [hξ, hη])
    (wittAdd_two_mod_cube (n + 1))
  rw [map_sub, map_sub, map_add, map_mul] at h0
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  have hadd : (ξ + η).coeff (n + 1) =
      MvPolynomial.aeval
        (fun ij : Fin 2 × ℕ => Matrix.vecCons ξ.coeff (Matrix.vecCons η.coeff Matrix.vecEmpty) ij.1 ij.2)
        (WittVector.wittAdd 2 (n + 1)) := by
    rw [WittVector.add_coeff]
    rfl
  rw [← hadd] at h0
  exact sub_eq_zero.mp h0

lemma wittOdd_add_cube {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {R : Type*} [CommRing R]
    {I : Ideal R} (hI : I ^ 3 = 0)
    (ξ η : WittVector p R) (hξ : ∀ n, ξ.coeff n ∈ I) (hη : ∀ n, η.coeff n ∈ I) :
    ∀ n, (ξ + η).coeff n = ξ.coeff n + η.coeff n := by
  intro n
  have h0 := aeval_eq_zero_of_degAtLeast hI
    (fun ij : Fin 2 × ℕ => Matrix.vecCons ξ.coeff (Matrix.vecCons η.coeff Matrix.vecEmpty) ij.1 ij.2)
    (fun ⟨j, k⟩ => by fin_cases j <;> simp [hξ, hη])
    (wittAdd_odd_mod_cube p hp n)
  rw [map_sub, map_add] at h0
  simp only [MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
  have hadd : (ξ + η).coeff n =
      MvPolynomial.aeval
        (fun ij : Fin 2 × ℕ => Matrix.vecCons ξ.coeff (Matrix.vecCons η.coeff Matrix.vecEmpty) ij.1 ij.2)
        (WittVector.wittAdd p n) := by
    rw [WittVector.add_coeff]
    rfl
  rw [← hadd] at h0
  exact sub_eq_zero.mp h0

/-! ### Pillar 2a: Integral cube-zero display sequence for p = 2 -/

theorem pillar2a :
    ∀ (R : Type) [CommRing R] (I : Ideal R), I ^ 3 = 0 →
      (∀ ξ η : WittVector 2 R, (∀ n, ξ.coeff n ∈ I) → (∀ n, η.coeff n ∈ I) →
        (ξ + η).coeff 0 = ξ.coeff 0 + η.coeff 0 ∧
        ∀ n, (ξ + η).coeff (n + 1) = ξ.coeff (n + 1) + η.coeff (n + 1) - ξ.coeff n * η.coeff n) ∧
      (∀ (M : ℕ) (ξ η : WittVector 2 R),
        HasNilpSupport 2 I M ξ → HasNilpSupport 2 I M η →
        HasNilpSupport 2 I (M + 1) (ξ + η) ∧
        wittExp2Cube (M + 1) (ξ + η) = wittExp2Cube M ξ * wittExp2Cube M η) ∧
      (∀ (M : ℕ) (ξ : WittVector 2 R), HasNilpSupport 2 I M ξ →
        IsFormalGm I (wittExp2Cube M ξ) ∧
        (wittExp2Cube M ξ = 1 ↔
          ∃ η : WittVector 2 R, IsNilpWitt 2 I η ∧ ξ = η - WittVector.verschiebung η)) ∧
      (∀ a ∈ I, ∀ b ∈ I,
        wittExp2Cube 1 (singleWitt 2 (a - a ^ 2)) = 1 + a ∧
        wittExp2Cube 2 (singleWitt 2 (a - a ^ 2) + singleWitt 2 (b - b ^ 2)) - 1 =
          a + b + a * b) := by
  intro R _ I hI
  have hadd := fun ξ η hξ hη => witt2_add_cube hI ξ η hξ hη
  have hmul_hom : ∀ (M : ℕ) (ξ η : WittVector 2 R),
      HasNilpSupport 2 I M ξ → HasNilpSupport 2 I M η →
      HasNilpSupport 2 I (M + 1) (ξ + η) ∧
      wittExp2Cube (M + 1) (ξ + η) = wittExp2Cube M ξ * wittExp2Cube M η := by
    intro M ξ η hξ hη
    have hc := hadd ξ η hξ.1 hη.1
    have hsupp : HasNilpSupport 2 I (M + 1) (ξ + η) := by
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · cases n with
        | zero => rw [hc.1]; exact I.add_mem (hξ.1 0) (hη.1 0)
        | succ n => rw [hc.2 n]; exact I.sub_mem (I.add_mem (hξ.1 _) (hη.1 _)) (I.mul_mem_left _ (hη.1 _))
      · cases n with
        | zero => omega
        | succ n =>
          rw [hc.2 n, hξ.2 (n + 1) (by omega), hη.2 (n + 1) (by omega), hξ.2 n (by omega)]
          ring
    refine ⟨hsupp, ?_⟩
    -- Factor each term: 1 + (a + b - c) + (a + b - c)^2 = (1 + a + b + (a+b)^2) * (1 - c)
    -- when a, b ∈ I and c ∈ I^2
    have hfactor : ∀ n,
        1 + (ξ + η).coeff n + ((ξ + η).coeff n) ^ 2 =
        (1 + (ξ.coeff n + η.coeff n) + (ξ.coeff n + η.coeff n) ^ 2) *
          (if n = 0 then 1 else 1 - ξ.coeff (n - 1) * η.coeff (n - 1)) := by
      intro n
      cases n with
      | zero => simp [hc.1]
      | succ n =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [hc.2 n]
        set a := ξ.coeff (n + 1)
        set b := η.coeff (n + 1)
        set c := ξ.coeff n
        set d := η.coeff n
        have h1 : c * d * a = 0 := mul_three_eq_zero hI (hξ.1 n) (hη.1 n) (hξ.1 (n + 1))
        have h2 : c * d * b = 0 := mul_three_eq_zero hI (hξ.1 n) (hη.1 n) (hη.1 (n + 1))
        have h3 : c * d * c = 0 := mul_three_eq_zero hI (hξ.1 n) (hη.1 n) (hξ.1 n)
        linear_combination (a + b - 1) * (h1 + h2) + d * h3
    unfold wittExp2Cube
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib]
    have hfirst : ∏ n ∈ Finset.range (M + 1),
        (1 + (ξ.coeff n + η.coeff n) + (ξ.coeff n + η.coeff n) ^ 2) =
        ∏ n ∈ Finset.range M, (1 + (ξ.coeff n + η.coeff n) + (ξ.coeff n + η.coeff n) ^ 2) := by
      rw [Finset.prod_range_succ, hξ.2 M (le_refl M), hη.2 M (le_refl M)]
      ring
    have hsecond : ∏ n ∈ Finset.range (M + 1),
        (if n = 0 then 1 else 1 - ξ.coeff (n - 1) * η.coeff (n - 1)) =
        ∏ n ∈ Finset.range M, (1 - ξ.coeff n * η.coeff n) := by
      rw [Finset.prod_range_succ']
      simp
    rw [hfirst, hsecond, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    set a := ξ.coeff n
    set b := η.coeff n
    have h1 : a * b * a = 0 := mul_three_eq_zero hI (hξ.1 n) (hη.1 n) (hξ.1 n)
    have h2 : a * b * b = 0 := mul_three_eq_zero hI (hξ.1 n) (hη.1 n) (hη.1 n)
    linear_combination -(a + 3 * b + 2) * h1 - (b + 2) * h2
  have hgm : ∀ (M : ℕ) (ξ : WittVector 2 R), (∀ n, ξ.coeff n ∈ I) → IsFormalGm I (wittExp2Cube M ξ) := by
    intro M ξ hξ
    unfold IsFormalGm wittExp2Cube
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ]
      set P := ∏ n ∈ Finset.range M, (1 + ξ.coeff n + (ξ.coeff n) ^ 2)
      set a := ξ.coeff M
      have heq : P * (1 + a + a ^ 2) - 1 = (P - 1) + P * (a + a ^ 2) := by ring
      rw [heq]
      exact I.add_mem ih (I.mul_mem_left _ (I.add_mem (hξ M) (by rw [sq]; exact I.mul_mem_left _ (hξ M))))
  refine ⟨hadd, hmul_hom, ?_, ?_⟩
  · -- Exactness for p = 2
    intro M ξ hξ
    refine ⟨hgm M ξ hξ.1, ?_⟩
    constructor
    · intro h1
      -- Define η recursively so that η = ξ + V η:
      -- η 0 = ξ 0, η (k + 1) = ξ (k + 1) + η k - ξ k * (if k = 0 then 0 else η (k - 1))
      let η_seq : ℕ → R := Nat.rec (ξ.coeff 0) fun k prev =>
        ξ.coeff (k + 1) + prev - (if k = 0 then 0 else ξ.coeff k * (Nat.rec (ξ.coeff 0) (fun _ _ => 0) 0))
      -- Cleaner: use a pair recursion (η_k, η_{k-1})!
      let pairSeq : ℕ → R × R := Nat.rec (ξ.coeff 0, 0) fun k p =>
        (ξ.coeff (k + 1) + p.1 - ξ.coeff k * p.2, p.1)
      let η : WittVector 2 R := WittVector.mk 2 (fun k => (pairSeq k).1)
      have hη0 : η.coeff 0 = ξ.coeff 0 := rfl
      have hpair_snd : ∀ k, (pairSeq (k + 1)).2 = η.coeff k := fun _ => rfl
      have hη_succ : ∀ k, η.coeff (k + 1) = ξ.coeff (k + 1) + η.coeff k - ξ.coeff k * (pairSeq k).2 :=
        fun _ => rfl
      have hηI : ∀ k, η.coeff k ∈ I ∧ (pairSeq k).2 ∈ I := by
        intro k
        induction k with
        | zero => exact ⟨hξ.1 0, I.zero_mem⟩
        | succ k ih =>
          refine ⟨?_, ih.1⟩
          rw [hη_succ k]
          exact I.sub_mem (I.add_mem (hξ.1 (k + 1)) ih.1) (I.mul_mem_left _ ih.2)
      -- Key invariant: wittExp2Cube (k + 1) ξ = 1 + η.coeff k + (η.coeff k)^2 - ξ.coeff k * (pairSeq k).2
      have hinv : ∀ k, wittExp2Cube (k + 1) ξ =
          1 + η.coeff k + (η.coeff k) ^ 2 - ξ.coeff k * (pairSeq k).2 := by
        intro k
        induction k with
        | zero =>
          unfold wittExp2Cube
          simp [hη0, pairSeq]
        | succ k ih =>
          unfold wittExp2Cube at ih ⊢
          rw [Finset.prod_range_succ, ih, hη_succ k, hpair_snd k]
          set a := η.coeff k
          set b := ξ.coeff (k + 1)
          set c := ξ.coeff k
          set d := (pairSeq k).2
          have ha : a ∈ I := (hηI k).1
          have hb : b ∈ I := hξ.1 (k + 1)
          have hc : c ∈ I := hξ.1 k
          have hd : d ∈ I := (hηI k).2
          have h_aab : a * a * b = 0 := mul_three_eq_zero hI ha ha hb
          have h_abb : a * b * b = 0 := mul_three_eq_zero hI ha hb hb
          have h_cdb : c * d * b = 0 := mul_three_eq_zero hI hc hd hb
          have h_cda : c * d * a = 0 := mul_three_eq_zero hI hc hd ha
          have h_cdc : c * d * c = 0 := mul_three_eq_zero hI hc hd hc
          linear_combination h_aab + h_abb + (1 - b) * h_cdb + b * h_aab + 2 * h_cda - d * h_cdc
      -- At k = M: ξ.coeff M = 0 and wittExp2Cube (M + 1) ξ = wittExp2Cube M ξ = 1
      have hPM : wittExp2Cube (M + 1) ξ = 1 := by
        unfold wittExp2Cube at h1 ⊢
        rw [Finset.prod_range_succ, hξ.2 M (le_refl M)]
        simpa using h1
      have hηM : η.coeff M = 0 := by
        have hM := hinv M
        rw [hPM, hξ.2 M (le_refl M), zero_mul, sub_zero] at hM
        have hsum0 : η.coeff M + (η.coeff M) ^ 2 = 0 := by linear_combination -hM
        have hcube : (η.coeff M) ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) (hηI M).1
        have hsq : (η.coeff M) ^ 2 = 0 := by
          have : (η.coeff M) ^ 2 + (η.coeff M) ^ 3 = 0 := by
            linear_combination η.coeff M * hsum0
          linear_combination this - hcube
        linear_combination hsum0 - hsq
      have hη_zero : ∀ k, M ≤ k → η.coeff k = 0 := by
        intro k hk
        obtain ⟨d, rfl⟩ : ∃ d, k = M + d := ⟨k - M, by omega⟩
        clear hk
        induction d with
        | zero => exact hηM
        | succ d ih =>
          rw [show M + (d + 1) = (M + d) + 1 by omega, hη_succ (M + d),
            hξ.2 (M + d + 1) (by omega), hξ.2 (M + d) (by omega), ih]
          ring
      -- Verify ξ = η - V η, i.e., η = ξ + V η
      have hV_I : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
        cases n with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
        | succ n => rw [WittVector.verschiebung_coeff_succ]; exact (hηI n).1
      have heq : η = ξ + WittVector.verschiebung η := by
        have hadd_V := hadd ξ (WittVector.verschiebung η) hξ.1 hV_I
        ext n
        cases n with
        | zero =>
          rw [hadd_V.1, WittVector.verschiebung_coeff_zero, add_zero, hη0]
        | succ n =>
          rw [hadd_V.2 n, WittVector.verschiebung_coeff_succ, hη_succ n]
          cases n with
          | zero => rw [WittVector.verschiebung_coeff_zero]; rfl
          | succ n => rw [WittVector.verschiebung_coeff_succ]; rfl
      refine ⟨η, ⟨fun n => (hηI n).1, M, hη_zero⟩, ?_⟩
      exact eq_sub_of_add_eq heq.symm
    · rintro ⟨η, ⟨hηI, M', hM'⟩, rfl⟩
      let K := max M M'
      have hηK : HasNilpSupport 2 I K η := ⟨hηI, fun n hn => hM' n (by omega)⟩
      have hVK : HasNilpSupport 2 I (K + 1) (WittVector.verschiebung η) := by
        refine ⟨fun n => ?_, fun n hn => ?_⟩
        · cases n with
          | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
          | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
        · cases n with
          | zero => omega
          | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hM' n (by omega)
      have hξK : HasNilpSupport 2 I (K + 1) (η - WittVector.verschiebung η) :=
        ⟨hξ.1, fun n hn => hξ.2 n (by omega)⟩
      have hgrow : ∀ (A B : ℕ) (ζ : WittVector 2 R), A ≤ B → HasNilpSupport 2 I A ζ →
          wittExp2Cube A ζ = wittExp2Cube B ζ := by
        intro A B ζ hAB hA
        unfold wittExp2Cube
        refine Finset.prod_subset (Finset.range_mono hAB) fun n _ hn => ?_
        have hge : A ≤ n := by simp only [Finset.mem_range] at hn; omega
        rw [hA.2 n hge]; ring
      have hV_eq : wittExp2Cube (K + 1) (WittVector.verschiebung η) = wittExp2Cube K η := by
        unfold wittExp2Cube
        rw [Finset.prod_range_succ', WittVector.verschiebung_coeff_zero]
        simp [WittVector.verschiebung_coeff_succ]
      have hmul := (hmul_hom (K + 1) (η - WittVector.verschiebung η) (WittVector.verschiebung η) hξK hVK).2
      rw [sub_add_cancel] at hmul
      rw [← hgrow K (K + 1 + 1) η (by omega) hηK, hV_eq, ← hgrow M (K + 1) _ (by omega) hξ] at hmul
      -- Cancel wittExp2Cube K η (a unit in 1 + I)
      set u := wittExp2Cube K η
      have huI : u - 1 ∈ I := hgm K η hηI
      have hinv : u * (1 - (u - 1) + (u - 1) ^ 2) = 1 := by
        have h3 : (u - 1) ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) huI
        linear_combination h3
      have hmul' := congrArg (fun x => x * (1 - (u - 1) + (u - 1) ^ 2)) hmul
      rw [mul_assoc, hinv, mul_one] at hmul'
      exact hmul'.symm
  · -- Section & formal group law for p = 2
    intro a ha b hb
    have h1 : wittExp2Cube 1 (singleWitt 2 (a - a ^ 2)) = 1 + a := by
      unfold wittExp2Cube singleWitt
      simp only [Finset.range_one, Finset.prod_singleton, WittVector.coeff_mk, ↓reduceIte]
      have h3 : a ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) ha
      have h4 : a ^ 4 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (by decide : 3 ≤ 4) ha
      linear_combination -2 * h3 + h4
    have h1b : wittExp2Cube 1 (singleWitt 2 (b - b ^ 2)) = 1 + b := by
      unfold wittExp2Cube singleWitt
      simp only [Finset.range_one, Finset.prod_singleton, WittVector.coeff_mk, ↓reduceIte]
      have h3 : b ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) hb
      have h4 : b ^ 4 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (by decide : 3 ≤ 4) hb
      linear_combination -2 * h3 + h4
    have hs : ∀ x ∈ I, HasNilpSupport 2 I 1 (singleWitt 2 (x - x ^ 2)) := by
      intro x hx
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem hx (by rw [sq]; exact I.mul_mem_left _ hx)
        · exact I.zero_mem
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        rw [if_neg (by omega)]
    refine ⟨h1, ?_⟩
    rw [(hmul_hom 1 _ _ (hs a ha) (hs b hb)).2, h1, h1b]
    ring

/-! ### Pillar 2b: Integral cube-zero display sequence for odd primes p ≥ 3 -/

theorem pillar2b :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (R : Type) [CommRing R] (u2 : Rˣ), (u2 : R) = 2 →
      ∀ (I : Ideal R), I ^ 3 = 0 →
      (∀ ξ η : WittVector p R, (∀ n, ξ.coeff n ∈ I) → (∀ n, η.coeff n ∈ I) →
        ∀ n, (ξ + η).coeff n = ξ.coeff n + η.coeff n) ∧
      (∀ (M : ℕ) (ξ η : WittVector p R),
        HasNilpSupport p I M ξ → HasNilpSupport p I M η →
        HasNilpSupport p I M (ξ + η) ∧
        wittExpOddCube p M u2 (ξ + η) = wittExpOddCube p M u2 ξ * wittExpOddCube p M u2 η) ∧
      (∀ (M : ℕ) (ξ : WittVector p R), HasNilpSupport p I M ξ →
        IsFormalGm I (wittExpOddCube p M u2 ξ) ∧
        (wittExpOddCube p M u2 ξ = 1 ↔
          ∃ η : WittVector p R, IsNilpWitt p I η ∧ ξ = η - WittVector.verschiebung η)) ∧
      (∀ a ∈ I, ∀ b ∈ I,
        wittExpOddCube p 1 u2 (singleWitt p (a - u2.inv * a ^ 2)) = 1 + a ∧
        wittExpOddCube p 1 u2
          (singleWitt p (a - u2.inv * a ^ 2) + singleWitt p (b - u2.inv * b ^ 2)) - 1 =
          a + b + a * b) := by
  intro p _ hp R _ u2 hu2 I hI
  have h2inv : 2 * u2.inv = 1 := by rw [← hu2]; exact u2.val_inv
  have hadd := fun ξ η hξ hη => wittOdd_add_cube hp hI ξ η hξ hη
  have hpair_mul : ∀ a b, a ∈ I → b ∈ I →
      1 + (a + b) + u2.inv * (a + b) ^ 2 =
      (1 + a + u2.inv * a ^ 2) * (1 + b + u2.inv * b ^ 2) := by
    intro a b ha hb
    have h1 : a * a * b = 0 := mul_three_eq_zero hI ha ha hb
    have h2 : a * b * b = 0 := mul_three_eq_zero hI ha hb hb
    linear_combination a * b * h2inv - u2.inv * h1 - u2.inv * h2 - u2.inv * u2.inv * b * h1
  have hmul_hom : ∀ (M : ℕ) (ξ η : WittVector p R),
      HasNilpSupport p I M ξ → HasNilpSupport p I M η →
      HasNilpSupport p I M (ξ + η) ∧
      wittExpOddCube p M u2 (ξ + η) = wittExpOddCube p M u2 ξ * wittExpOddCube p M u2 η := by
    intro M ξ η hξ hη
    have hc := hadd ξ η hξ.1 hη.1
    refine ⟨⟨fun n => by rw [hc n]; exact I.add_mem (hξ.1 n) (hη.1 n),
      fun n hn => by rw [hc n, hξ.2 n hn, hη.2 n hn, add_zero]⟩, ?_⟩
    unfold wittExpOddCube
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [hc n]
    exact hpair_mul _ _ (hξ.1 n) (hη.1 n)
  have hsum_formula : ∀ (M : ℕ) (ξ : WittVector p R), (∀ n, ξ.coeff n ∈ I) →
      wittExpOddCube p M u2 ξ =
        1 + (∑ n ∈ Finset.range M, ξ.coeff n) + u2.inv * (∑ n ∈ Finset.range M, ξ.coeff n) ^ 2 := by
    intro M ξ hξ
    unfold wittExpOddCube
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ, ih]
      exact (hpair_mul _ _ (I.sum_mem fun n _ => hξ n) (hξ M)).symm
  have hgm : ∀ (M : ℕ) (ξ : WittVector p R), (∀ n, ξ.coeff n ∈ I) →
      IsFormalGm I (wittExpOddCube p M u2 ξ) := by
    intro M ξ hξ
    unfold IsFormalGm
    rw [hsum_formula M ξ hξ]
    set S := ∑ n ∈ Finset.range M, ξ.coeff n
    have hS : S ∈ I := I.sum_mem fun n _ => hξ n
    have heq : 1 + S + u2.inv * S ^ 2 - 1 = S + u2.inv * S ^ 2 := by ring
    rw [heq]
    exact I.add_mem hS (I.mul_mem_left _ (by rw [sq]; exact I.mul_mem_left _ hS))
  refine ⟨hadd, hmul_hom, ?_, ?_⟩
  · -- Exactness for odd prime p ≥ 3
    intro M ξ hξ
    refine ⟨hgm M ξ hξ.1, ?_⟩
    constructor
    · intro h1
      rw [hsum_formula M ξ hξ.1] at h1
      set S := ∑ n ∈ Finset.range M, ξ.coeff n
      have hSI : S ∈ I := I.sum_mem fun n _ => hξ.1 n
      have hsum0 : S + u2.inv * S ^ 2 = 0 := by linear_combination h1
      have hS3 : S ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) hSI
      have hS2 : S ^ 2 = 0 := by
        have : S ^ 2 + u2.inv * S ^ 3 = 0 := by linear_combination S * hsum0
        linear_combination this - u2.inv * hS3
      have hS0 : S = 0 := by linear_combination hsum0 - u2.inv * hS2
      let η : WittVector p R := WittVector.mk p (fun k => ∑ n ∈ Finset.range (k + 1), ξ.coeff n)
      have hηI : ∀ k, η.coeff k ∈ I := fun k => by
        dsimp only [η]; rw [WittVector.coeff_mk]; exact I.sum_mem fun n _ => hξ.1 n
      have hη0 : ∀ k, M ≤ k → η.coeff k = 0 := by
        intro k hk
        dsimp only [η]
        simp only [WittVector.coeff_mk]
        have hsub : S = ∑ n ∈ Finset.range (k + 1), ξ.coeff n := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
          exact hξ.2 n (by simp only [Finset.mem_range] at hn; omega)
        rw [← hsub, hS0]
      have hV_I : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
        cases n with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
        | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
      have heq : η = ξ + WittVector.verschiebung η := by
        ext n
        rw [hadd ξ (WittVector.verschiebung η) hξ.1 hV_I n]
        cases n with
        | zero => simp [η, WittVector.verschiebung_coeff_zero]
        | succ n =>
          simp only [η, WittVector.coeff_mk, WittVector.verschiebung_coeff_succ, Finset.sum_range_succ]
          ring
      refine ⟨η, ⟨hηI, M, hη0⟩, eq_sub_of_add_eq heq.symm⟩
    · rintro ⟨η, ⟨hηI, M', hM'⟩, rfl⟩
      let K := max M (M' + 1)
      have hV_I : ∀ n, (WittVector.verschiebung η).coeff n ∈ I := fun n => by
        cases n with
        | zero => rw [WittVector.verschiebung_coeff_zero]; exact I.zero_mem
        | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hηI n
      have hsum_eq : ∑ n ∈ Finset.range M, (η - WittVector.verschiebung η).coeff n = 0 := by
        have h1 : ∑ n ∈ Finset.range M, (η - WittVector.verschiebung η).coeff n =
            ∑ n ∈ Finset.range K, (η - WittVector.verschiebung η).coeff n := by
          refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun n _ hn => ?_
          exact hξ.2 n (by simp only [Finset.mem_range] at hn; omega)
        rw [h1]
        have hcoeff : ∀ n, (η - WittVector.verschiebung η).coeff n =
            η.coeff n - (WittVector.verschiebung η).coeff n := by
          intro n
          have := hadd (η - WittVector.verschiebung η) (WittVector.verschiebung η) hξ.1 hV_I n
          rw [sub_add_cancel] at this
          linear_combination -this
        simp_rw [hcoeff]
        rw [Finset.sum_sub_distrib]
        obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [hK', Finset.sum_range_succ, Finset.sum_range_succ',
          WittVector.verschiebung_coeff_zero, add_zero]
        simp only [WittVector.verschiebung_coeff_succ]
        rw [hM' K' (by omega), add_zero, sub_self]
      rw [hsum_formula M _ hξ.1, hsum_eq]
      ring
  · -- Section & formal group law for odd prime p ≥ 3
    intro a ha b hb
    have h1 : ∀ x ∈ I, wittExpOddCube p 1 u2 (singleWitt p (x - u2.inv * x ^ 2)) = 1 + x := by
      intro x hx
      unfold wittExpOddCube singleWitt
      simp only [Finset.range_one, Finset.prod_singleton, WittVector.coeff_mk, ↓reduceIte]
      have h3 : x ^ 3 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (le_refl 3) hx
      have h4 : x ^ 4 = 0 := pow_eq_zero_of_ideal_pow_eq_zero hI (by decide : 3 ≤ 4) hx
      linear_combination -2 * u2.inv * u2.inv * h3 + u2.inv * u2.inv * u2.inv * h4
    have hs : ∀ x ∈ I, HasNilpSupport p I 1 (singleWitt p (x - u2.inv * x ^ 2)) := by
      intro x hx
      refine ⟨fun n => ?_, fun n hn => ?_⟩
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        split_ifs
        · exact I.sub_mem hx (I.mul_mem_left _ (by rw [sq]; exact I.mul_mem_left _ hx))
        · exact I.zero_mem
      · unfold singleWitt; simp only [WittVector.coeff_mk]
        rw [if_neg (by omega)]
    refine ⟨h1 a ha, ?_⟩
    rw [(hmul_hom 1 _ _ (hs a ha) (hs b hb)).2, h1 a ha, h1 b hb]
    ring

/-! ### Pillar 3: Concrete instantiation on `N = p (ℤ / p³ℤ)` -/

theorem pillar3 :
    ∀ (p : ℕ) [Fact p.Prime],
      (Ideal.span ({(p : ZMod (p ^ 3))} : Set (ZMod (p ^ 3)))) ^ 3 = 0 ∧
      (p ≠ 2 → ∃ u2 : (ZMod (p ^ 3))ˣ, (u2 : ZMod (p ^ 3)) = 2) := by
  intro p _
  constructor
  · rw [Ideal.span_singleton_pow]
    have h0 : ((p : ZMod (p ^ 3)) ^ 3) = 0 := by
      norm_cast
      exact ZMod.natCast_self (p ^ 3)
    rw [h0]; simp
  · intro hp2
    have hcop : Nat.Coprime 2 (p ^ 3) := by
      refine Nat.Coprime.pow_right 3 ?_
      exact (Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).mpr hp2.symm
    exact ⟨ZMod.unitOfCoprime 2 hcop, ZMod.coe_unitOfCoprime 2 hcop⟩

end OMA.P_mo_337016

theorem OMA.solution : type_of% @OMA.S_mo_337016.main :=
  ⟨OMA.P_mo_337016.pillar1, OMA.P_mo_337016.pillar2a, OMA.P_mo_337016.pillar2b, OMA.P_mo_337016.pillar3⟩
