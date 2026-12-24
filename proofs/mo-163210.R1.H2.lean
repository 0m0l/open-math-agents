import OMAReductions.R_mo_163210_R1

namespace OMA.P_mo_163210_R1_H2

open OMA.S_mo_163210 OMA.R_mo_163210_R1 Filter Topology
open scoped ENNReal BigOperators

section BlockBasis

variable {𝕜 : Type} [RCLike 𝕜]

private abbrev L2 (α : Type) := lp (fun _ : α => 𝕜) 2

/-- Reindexing `lp` along an equivalence `e : α ≃ β` is a linear isometry equivalence. -/
private noncomputable def lpCongr {α β : Type} (e : α ≃ β) : L2 (𝕜 := 𝕜) α ≃ₗᵢ[𝕜] L2 (𝕜 := 𝕜) β :=
  have hmem : ∀ {γ δ : Type} (f : γ ≃ δ) (x : L2 (𝕜 := 𝕜) γ),
      Memℓp (fun d => x (f.symm d)) 2 := fun f x => by
    have hx := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hx ⊢
    exact (f.symm.summable_iff (f := fun c => ‖x c‖ ^ (2 : ℝ≥0∞).toReal)).mpr hx
  { toFun := fun x => ⟨fun b => x (e.symm b), hmem e x⟩
    invFun := fun y => ⟨fun a => y (e a), hmem e.symm y⟩
    left_inv := fun x => by ext a; simp
    right_inv := fun y => by ext b; simp
    map_add' := fun x y => by
      ext b
      change (x + y) (e.symm b) = x (e.symm b) + y (e.symm b)
      simp
    map_smul' := fun c x => by
      ext b
      change (c • x) (e.symm b) = c * x (e.symm b)
      simp
    norm_map' := fun x => by
      have hsq : ‖(⟨fun b => x (e.symm b), hmem e x⟩ : L2 (𝕜 := 𝕜) β)‖ ^ 2 = ‖x‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
          (⟨fun b => x (e.symm b), hmem e x⟩ : L2 (𝕜 := 𝕜) β)
        have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
        rw [h1, h2]
        exact e.symm.tsum_eq (fun a => ‖x a‖ ^ 2)
      change ‖(⟨fun b => x (e.symm b), hmem e x⟩ : L2 (𝕜 := 𝕜) β)‖ = ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg (⟨fun b => x (e.symm b), hmem e x⟩ : L2 (𝕜 := 𝕜) β)] }

/-- For `L2 ℕ`, `‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2`. -/
private lemma lp2_norm_sq (x : L2 (𝕜 := 𝕜) ℕ) :
    ‖x‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  simpa using h

/-- For `L2 ℕ`, `Summable (fun k => ‖x k‖ ^ 2)`. -/
private lemma lp2_summable_sq (x : L2 (𝕜 := 𝕜) ℕ) :
    Summable (fun k : ℕ => ‖x k‖ ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

/-- Coordinate bound `‖x k‖ ≤ ‖x‖`. -/
private lemma lp2_coord_le_norm (x : L2 (𝕜 := 𝕜) ℕ) (k : ℕ) : ‖x k‖ ≤ ‖x‖ :=
  lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) x k

/-- Construct an element of `L2 ℕ` from a finitely supported function. -/
private noncomputable def ofFinSupp (f : ℕ → 𝕜) (M : ℕ) (hf : ∀ k, M ≤ k → f k = 0) :
    L2 (𝕜 := 𝕜) ℕ :=
  ⟨f, by
    show Memℓp f 2
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    refine summable_of_ne_finset_zero (s := Finset.range M) fun k hk => ?_
    have hge : M ≤ k := by simp only [Finset.mem_range, not_lt] at hk; exact hk
    simp [hf k hge]⟩

/-- Truncation of `x : L2 ℕ` to indices `< M`. -/
private noncomputable def trunc (x : L2 (𝕜 := 𝕜) ℕ) (M : ℕ) : L2 (𝕜 := 𝕜) ℕ :=
  ofFinSupp (fun k => if k < M then x k else 0) M (fun k hk => by simp [not_lt.mpr hk])

/-- `trunc x M → x` in `L2 ℕ` as `M → ∞`. -/
private lemma tendsto_trunc (x : L2 (𝕜 := 𝕜) ℕ) :
    Tendsto (fun M => trunc x M) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Summable (fun k : ℕ => ‖x k‖ ^ 2) := lp2_summable_sq x
  have htend : Tendsto (fun M => ∑ k ∈ Finset.range M, ‖x k‖ ^ 2) atTop (𝓝 (∑' k, ‖x k‖ ^ 2)) :=
    hsum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun M hM => ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖trunc x M - x‖ ^ 2 = (∑' k, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 := by
    rw [lp2_norm_sq]
    have hsplit : ∑' k, ‖x k‖ ^ 2 =
        (∑ k ∈ Finset.range M, ‖x k‖ ^ 2) + ∑' k, ‖(trunc x M - x) k‖ ^ 2 := by
      have h1 : ∀ k : ℕ, ‖x k‖ ^ 2 =
          (if k < M then ‖x k‖ ^ 2 else 0) + ‖(trunc x M - x) k‖ ^ 2 := by
        intro k
        rw [lp.coeFn_sub, Pi.sub_apply]
        by_cases hk : k < M
        · simp [trunc, ofFinSupp, hk]
        · simp [trunc, ofFinSupp, hk]
      have hs1 : Summable (fun k : ℕ => if k < M then ‖x k‖ ^ 2 else 0) :=
        summable_of_ne_finset_zero (s := Finset.range M) fun k hk => by
          simp only [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk]
      have hs2 : Summable (fun k : ℕ => ‖(trunc x M - x) k‖ ^ 2) := lp2_summable_sq (trunc x M - x)
      conv_lhs =>
        rw [show (fun k => ‖x k‖ ^ 2) = fun k => (if k < M then ‖x k‖ ^ 2 else 0) + ‖(trunc x M - x) k‖ ^ 2
          from funext h1]
      rw [hs1.tsum_add hs2]
      have hsum1 : (∑' k : ℕ, if k < M then ‖x k‖ ^ 2 else 0) = ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range M)]
        · exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.mp hk]
        · intro k hk; simp only [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk]
      rw [hsum1]
    linarith
  have hlt : ‖trunc x M - x‖ ^ 2 < ε ^ 2 := by
    have hdist := hN M hM
    rw [Real.dist_eq] at hdist
    have hge : 0 ≤ ‖trunc x M - x‖ ^ 2 := sq_nonneg _
    rw [hdiff_sq] at hge ⊢
    have habs : |((∑ k ∈ Finset.range M, ‖x k‖ ^ 2) - ∑' k, ‖x k‖ ^ 2)| =
        (∑' k, ‖x k‖ ^ 2) - ∑ k ∈ Finset.range M, ‖x k‖ ^ 2 := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  nlinarith [norm_nonneg (trunc x M - x)]

/-- Right shift by `N` on `L2 ℕ`: `(shift N x) k = if k < N then 0 else x (k - N)`. -/
private noncomputable def shift (N : ℕ) : L2 (𝕜 := 𝕜) ℕ →L[𝕜] L2 (𝕜 := 𝕜) ℕ :=
  have hmem : ∀ x : L2 (𝕜 := 𝕜) ℕ, Memℓp (fun k => if k < N then (0 : 𝕜) else x (k - N)) 2 := fun x => by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    have hs := lp2_summable_sq x
    have hs' : Summable (fun k : ℕ => ‖(if k < N then (0 : 𝕜) else x (k - N))‖ ^ 2) := by
      rw [← summable_nat_add_iff N]
      simpa using hs
    simpa using hs'
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => if k < N then 0 else x (k - N), hmem x⟩
      map_add' := fun x y => by
        ext k
        change (if k < N then (0 : 𝕜) else (x + y) (k - N)) =
          (if k < N then 0 else x (k - N)) + (if k < N then 0 else y (k - N))
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext k
        change (if k < N then (0 : 𝕜) else (c • x) (k - N)) =
          c * (if k < N then 0 else x (k - N))
        split_ifs <;> simp }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖(⟨fun k => if k < N then 0 else x (k - N), hmem x⟩ : L2 (𝕜 := 𝕜) ℕ)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [lp2_norm_sq, lp2_norm_sq]
        have hs : Summable (fun k : ℕ => ‖(if k < N then (0 : 𝕜) else x (k - N))‖ ^ 2) := by
          rw [← summable_nat_add_iff N]; simpa using lp2_summable_sq x
        rw [← hs.sum_add_tsum_nat_add N]
        have hzero : ∑ k ∈ Finset.range N, ‖(if k < N then (0 : 𝕜) else x (k - N))‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          simp [Finset.mem_range.mp hk]
        rw [hzero, zero_add]
        congr 1; funext k; simp
      change ‖(⟨fun k => if k < N then 0 else x (k - N), hmem x⟩ : L2 (𝕜 := 𝕜) ℕ)‖ ≤ ‖x‖
      nlinarith [norm_nonneg x, norm_nonneg (⟨fun k => if k < N then 0 else x (k - N), hmem x⟩ : L2 (𝕜 := 𝕜) ℕ)])

private lemma norm_shift (N : ℕ) (x : L2 (𝕜 := 𝕜) ℕ) : ‖shift (𝕜 := 𝕜) N x‖ = ‖x‖ := by
  have hsq : ‖shift (𝕜 := 𝕜) N x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lp2_norm_sq, lp2_norm_sq]
    have hs : Summable (fun k : ℕ => ‖(shift (𝕜 := 𝕜) N x) k‖ ^ 2) := lp2_summable_sq _
    rw [← hs.sum_add_tsum_nat_add N]
    have hzero : ∑ k ∈ Finset.range N, ‖(shift (𝕜 := 𝕜) N x) k‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp [shift, Finset.mem_range.mp hk]
    rw [hzero, zero_add]
    congr 1; funext k; simp [shift]
  nlinarith [norm_nonneg (shift (𝕜 := 𝕜) N x), norm_nonneg x]

private lemma shift_eq_zero_of_lt (N : ℕ) (x : L2 (𝕜 := 𝕜) ℕ) {k : ℕ} (hk : k < N) :
    (shift (𝕜 := 𝕜) N x) k = 0 := by
  simp [shift, hk]

/-- Given a sequence of strictly increasing cutoffs `N` (`N 0 = 0`, `N n < N (n + 1)`),
every `k : ℕ` lies in a unique block `[N n, N (n + 1))`. -/
private lemma exists_unique_block (N : ℕ → ℕ) (hN0 : N 0 = 0)
    (hNmono : ∀ n, N n < N (n + 1)) (k : ℕ) :
    ∃! n : ℕ, N n ≤ k ∧ k < N (n + 1) := by
  have hge : ∀ n, n ≤ N n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have := hNmono n; omega
  have hex : ∃ n, k < N (n + 1) := ⟨k, by have := hge (k + 1); omega⟩
  let n := Nat.find hex
  have hlt : k < N (n + 1) := Nat.find_spec hex
  have hle : N n ≤ k := by
    cases hn : n with
    | zero => rw [hN0]; exact Nat.zero_le k
    | succ m =>
      have := Nat.find_min hex (show m < n by omega)
      omega
  refine ⟨n, ⟨hle, hlt⟩, fun m ⟨hm1, hm2⟩ => ?_⟩
  have hstrict : StrictMono N := strictMono_nat_of_lt_succ hNmono
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : N (m + 1) ≤ N n := hstrict.monotone (by omega)
    omega
  · have : N (n + 1) ≤ N m := hstrict.monotone (by omega)
    omega

/-- Block-basis coordinatewise isometry `U : L2 ℕ →L[𝕜] L2 ℕ`. -/
private noncomputable def blockIso (N : ℕ → ℕ) (hN0 : N 0 = 0)
    (hNmono : ∀ n, N n < N (n + 1)) (u : ℕ → L2 (𝕜 := 𝕜) ℕ)
    (hsupp : ∀ n k, k < N n ∨ N (n + 1) ≤ k → u n k = 0)
    (hnorm : ∀ n, ‖u n‖ = 1) :
    L2 (𝕜 := 𝕜) ℕ →L[𝕜] L2 (𝕜 := 𝕜) ℕ :=
  let idx (k : ℕ) : ℕ := (exists_unique_block N hN0 hNmono k).choose
  have hidx : ∀ k, N (idx k) ≤ k ∧ k < N (idx k + 1) :=
    fun k => (exists_unique_block N hN0 hNmono k).choose_spec.1
  have hidx_eq : ∀ n k, N n ≤ k → k < N (n + 1) → idx k = n :=
    fun n k h1 h2 => ((exists_unique_block N hN0 hNmono k).choose_spec.2 n ⟨h1, h2⟩).symm
  have hu_sum : ∀ n, ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖u n k‖ ^ 2 = 1 := by
    intro n
    have h1 := lp2_norm_sq (u n)
    rw [hnorm n, one_pow] at h1
    rw [tsum_eq_sum (s := Finset.Ico (N n) (N (n + 1)))] at h1
    · exact h1.symm
    · intro k hk
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
      rw [hsupp n k hk]; simp
  have hmem : ∀ a : L2 (𝕜 := 𝕜) ℕ,
      Memℓp (fun k => a (idx k) * u (idx k) k) 2 := by
    intro a
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    -- Bounded partial sums over `Finset.range (N M)`!
    refine summable_of_sum_range_le (c := ‖a‖ ^ 2) (fun k => sq_nonneg _) fun M => ?_
    have hle_NM : M ≤ N M := by
      clear a
      induction M with
      | zero => omega
      | succ m ih => have := hNmono m; omega
    calc ∑ k ∈ Finset.range M, ‖a (idx k) * u (idx k) k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (N M), ‖a (idx k) * u (idx k) k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_NM) (fun _ _ _ => sq_nonneg _)
      _ = ∑ n ∈ Finset.range M, ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a (idx k) * u (idx k) k‖ ^ 2 := by
          clear hle_NM
          induction M with
          | zero => simp [hN0]
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih]
            have hle : N m ≤ N (m + 1) := (hNmono m).le
            rw [← Finset.sum_range_add_sum_Ico _ hle]
      _ = ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hcongr : ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a (idx k) * u (idx k) k‖ ^ 2 =
              ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a n‖ ^ 2 * ‖u n k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            rw [hidx_eq n k hk.1 hk.2, norm_mul, mul_pow]
          rw [hcongr, ← Finset.mul_sum, hu_sum n, mul_one]
      _ ≤ ∑' n, ‖a n‖ ^ 2 := (lp2_summable_sq a).sum_le_tsum _ (fun _ _ => sq_nonneg _)
      _ = ‖a‖ ^ 2 := (lp2_norm_sq a).symm
  LinearMap.mkContinuous
    { toFun := fun a => ⟨fun k => a (idx k) * u (idx k) k, hmem a⟩
      map_add' := fun a b => by
        ext k
        change (a + b) (idx k) * u (idx k) k =
          a (idx k) * u (idx k) k + b (idx k) * u (idx k) k
        simp [add_mul]
      map_smul' := fun c a => by
        ext k
        change (c • a) (idx k) * u (idx k) k = c * (a (idx k) * u (idx k) k)
        simp [mul_assoc] }
    1
    (fun a => by
      rw [one_mul]
      have hsq : ‖(⟨fun k => a (idx k) * u (idx k) k, hmem a⟩ : L2 (𝕜 := 𝕜) ℕ)‖ ^ 2 ≤ ‖a‖ ^ 2 := by
        rw [lp2_norm_sq]
        refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun M => ?_
        have hle_NM : M ≤ N M := by
          clear a
          induction M with
          | zero => omega
          | succ m ih => have := hNmono m; omega
        calc ∑ k ∈ Finset.range M, ‖a (idx k) * u (idx k) k‖ ^ 2
            ≤ ∑ k ∈ Finset.range (N M), ‖a (idx k) * u (idx k) k‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_NM) (fun _ _ _ => sq_nonneg _)
          _ = ∑ n ∈ Finset.range M, ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a (idx k) * u (idx k) k‖ ^ 2 := by
              clear hle_NM
              induction M with
              | zero => simp [hN0]
              | succ m ih =>
                rw [Finset.sum_range_succ, ← ih]
                rw [← Finset.sum_range_add_sum_Ico _ (hNmono m).le]
          _ = ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 := by
              refine Finset.sum_congr rfl fun n _ => ?_
              have hcongr : ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a (idx k) * u (idx k) k‖ ^ 2 =
                  ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a n‖ ^ 2 * ‖u n k‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [Finset.mem_Ico] at hk
                rw [hidx_eq n k hk.1 hk.2, norm_mul, mul_pow]
              rw [hcongr, ← Finset.mul_sum, hu_sum n, mul_one]
          _ ≤ ∑' n, ‖a n‖ ^ 2 := (lp2_summable_sq a).sum_le_tsum _ (fun _ _ => sq_nonneg _)
          _ = ‖a‖ ^ 2 := (lp2_norm_sq a).symm
      change ‖(⟨fun k => a (idx k) * u (idx k) k, hmem a⟩ : L2 (𝕜 := 𝕜) ℕ)‖ ≤ ‖a‖
      nlinarith [norm_nonneg a, norm_nonneg (⟨fun k => a (idx k) * u (idx k) k, hmem a⟩ : L2 (𝕜 := 𝕜) ℕ)])

private lemma blockIso_partial_sum (N : ℕ → ℕ) (hN0 : N 0 = 0)
    (hNmono : ∀ n, N n < N (n + 1)) (u : ℕ → L2 (𝕜 := 𝕜) ℕ)
    (hsupp : ∀ n k, k < N n ∨ N (n + 1) ≤ k → u n k = 0)
    (hnorm : ∀ n, ‖u n‖ = 1) (a : L2 (𝕜 := 𝕜) ℕ) (M : ℕ) :
    trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M) =
      ∑ n ∈ Finset.range M, a n • u n := by
  ext k
  simp only [trunc, ofFinSupp, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hk : k < N M
  · simp only [hk, ↓reduceIte, blockIso, LinearMap.mkContinuous_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let n₀ := (exists_unique_block N hN0 hNmono k).choose
    have hn₀ : N n₀ ≤ k ∧ k < N (n₀ + 1) := (exists_unique_block N hN0 hNmono k).choose_spec.1
    have hn₀_lt : n₀ < M := by
      have hstrict : StrictMono N := strictMono_nat_of_lt_succ hNmono
      by_contra hge
      push Not at hge
      have : N M ≤ N n₀ := hstrict.monotone hge
      omega
    rw [Finset.sum_eq_single n₀]
    · intro n _ hne
      have hout : k < N n ∨ N (n + 1) ≤ k := by
        have hstrict : StrictMono N := strictMono_nat_of_lt_succ hNmono
        rcases lt_or_gt_of_ne hne with h | h
        · right; exact le_trans (hstrict.monotone (by omega)) hn₀.1
        · left; exact lt_of_lt_of_le hn₀.2 (hstrict.monotone (by omega))
      rw [hsupp n k hout, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn₀_lt) hnot
  · simp only [hk, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    have hstrict : StrictMono N := strictMono_nat_of_lt_succ hNmono
    have hle : N (n + 1) ≤ k := by
      have h1 : N (n + 1) ≤ N M := hstrict.monotone (by have := Finset.mem_range.mp hn; omega)
      omega
    rw [hsupp n k (Or.inr hle), mul_zero]

private lemma blockIso_norm_eq (N : ℕ → ℕ) (hN0 : N 0 = 0)
    (hNmono : ∀ n, N n < N (n + 1)) (u : ℕ → L2 (𝕜 := 𝕜) ℕ)
    (hsupp : ∀ n k, k < N n ∨ N (n + 1) ≤ k → u n k = 0)
    (hnorm : ∀ n, ‖u n‖ = 1) (a : L2 (𝕜 := 𝕜) ℕ) :
    ‖blockIso N hN0 hNmono u hsupp hnorm a‖ = ‖a‖ := by
  have hsq : ‖blockIso N hN0 hNmono u hsupp hnorm a‖ ^ 2 = ‖a‖ ^ 2 := by
    have h1 : Tendsto (fun M => ‖trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M)‖ ^ 2)
        atTop (𝓝 (‖blockIso N hN0 hNmono u hsupp hnorm a‖ ^ 2)) := by
      have hN_atTop : Tendsto N atTop atTop :=
        (strictMono_nat_of_lt_succ hNmono).tendsto_atTop
      have ht := (tendsto_trunc (blockIso N hN0 hNmono u hsupp hnorm a)).comp hN_atTop
      exact (continuous_norm.pow 2).continuousAt.tendsto.comp ht
    have h2 : ∀ M, ‖trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M)‖ ^ 2 =
        ∑ n ∈ Finset.range M, ‖a n‖ ^ 2 := by
      intro M
      rw [lp2_norm_sq]
      rw [tsum_eq_sum (s := Finset.range (N M))]
      · have hsplit : ∀ m, ∑ k ∈ Finset.range (N m),
            ‖(trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M)) k‖ ^ 2 =
            ∑ n ∈ Finset.range m, ∑ k ∈ Finset.Ico (N n) (N (n + 1)),
              ‖(trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M)) k‖ ^ 2 := by
          intro m
          induction m with
          | zero => simp [hN0]
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih, ← Finset.sum_range_add_sum_Ico _ (hNmono m).le]
        rw [hsplit M]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hstrict : StrictMono N := strictMono_nat_of_lt_succ hNmono
        have hNM : N (n + 1) ≤ N M := hstrict.monotone (by have := Finset.mem_range.mp hn; omega)
        have hu_sum : ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖u n k‖ ^ 2 = 1 := by
          have h := lp2_norm_sq (u n)
          rw [hnorm n, one_pow] at h
          rw [tsum_eq_sum (s := Finset.Ico (N n) (N (n + 1)))] at h
          · exact h.symm
          · intro k hk
            rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
            rw [hsupp n k hk]; simp
        have hcongr : ∑ k ∈ Finset.Ico (N n) (N (n + 1)),
            ‖(trunc (blockIso N hN0 hNmono u hsupp hnorm a) (N M)) k‖ ^ 2 =
            ∑ k ∈ Finset.Ico (N n) (N (n + 1)), ‖a n‖ ^ 2 * ‖u n k‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hkM : k < N M := lt_of_lt_of_le hk.2 hNM
          have hidx_eq : (exists_unique_block N hN0 hNmono k).choose = n :=
            ((exists_unique_block N hN0 hNmono k).choose_spec.2 n hk).symm
          simp only [trunc, ofFinSupp, hkM, ↓reduceIte, blockIso, LinearMap.mkContinuous_apply,
            LinearMap.coe_mk, AddHom.coe_mk, norm_mul, mul_pow]
          rw [hidx_eq]
        rw [hcongr, ← Finset.mul_sum, hu_sum, mul_one]
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        simp [trunc, ofFinSupp, not_lt.mpr hk]
    have h3 : Tendsto (fun M => ∑ n ∈ Finset.range M, ‖a n‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2)) := by
      rw [lp2_norm_sq]
      exact (lp2_summable_sq a).hasSum.tendsto_sum_nat
    simp_rw [h2] at h1
    exact tendsto_nhds_unique h1 h3
  nlinarith [norm_nonneg (blockIso N hN0 hNmono u hsupp hnorm a), norm_nonneg a]

/-- Core theorem for `Γ = ℕ`. -/
private lemma main_nat
    (Y Z : Type) [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Y] [CompleteSpace Z]
    (hY : ¬ ContainsCopy 𝕜 (L2 (𝕜 := 𝕜) ℕ) Y)
    (hZ : ¬ ContainsCopy 𝕜 (L2 (𝕜 := 𝕜) ℕ) Z) :
    ¬ ContainsCopy 𝕜 (L2 (𝕜 := 𝕜) ℕ) (Y × Z) := by
  rintro ⟨T, c, hc, hT⟩
  let T₁ : L2 (𝕜 := 𝕜) ℕ →L[𝕜] Y := (ContinuousLinearMap.fst 𝕜 Y Z).comp T
  let T₂ : L2 (𝕜 := 𝕜) ℕ →L[𝕜] Z := (ContinuousLinearMap.snd 𝕜 Y Z).comp T
  -- Step 1: On every tail `{w | ∀ k < N, w k = 0}`, `T₁` cannot be bounded below (else `ContainsCopy L2 Y`).
  have hsmall_tail : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ w : L2 (𝕜 := 𝕜) ℕ, (∀ k < N, w k = 0) ∧ ‖w‖ = 1 ∧ ‖T₁ w‖ < ε := by
    intro N ε hε
    by_contra hno
    push Not at hno
    apply hY
    refine ⟨T₁.comp (shift N), ε, hε, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : L2 (𝕜 := 𝕜) ℕ := (‖x‖⁻¹ : 𝕜) • shift N x
      have hw_tail : ∀ k < N, w k = 0 := fun k hk => by
        simp [w, shift_eq_zero_of_lt N x hk]
      have hw_norm : ‖w‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos, norm_shift,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hge := hno w hw_tail hw_norm
      have hT1w : ‖T₁ w‖ = ‖x‖⁻¹ * ‖T₁ (shift N x)‖ := by
        simp [w, map_smul, norm_smul, norm_inv]
      rw [hT1w] at hge
      have := mul_le_mul_of_nonneg_left hge hnorm_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul] at this
      simpa [mul_comm] using this
  -- Step 2: By density of `trunc`, find finitely supported unit vector in `[N, M)` with `‖T₁ u‖ < ε`.
  have hsmall_block : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ (M : ℕ) (u : L2 (𝕜 := 𝕜) ℕ),
        N < M ∧ (∀ k, k < N ∨ M ≤ k → u k = 0) ∧ ‖u‖ = 1 ∧ ‖T₁ u‖ < ε := by
    intro N ε hε
    obtain ⟨w, hw_tail, hw_norm, hw_T1⟩ := hsmall_tail N (ε / 2) (by linarith)
    have ht_norm : Tendsto (fun M => ‖trunc w M‖) atTop (𝓝 1) := by
      rw [← hw_norm]; exact (tendsto_trunc w).norm
    have ht_T1 : Tendsto (fun M => ‖T₁ (trunc w M)‖) atTop (𝓝 ‖T₁ w‖) :=
      ((T₁.continuous.tendsto w).comp (tendsto_trunc w)).norm
    have ht_quot : Tendsto (fun M => ‖T₁ (trunc w M)‖ / ‖trunc w M‖) atTop (𝓝 (‖T₁ w‖ / 1)) :=
      ht_T1.div ht_norm one_ne_zero
    rw [div_one] at ht_quot
    have hev1 : ∀ᶠ M in atTop, 0 < ‖trunc w M‖ :=
      ht_norm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hev2 : ∀ᶠ M in atTop, ‖T₁ (trunc w M)‖ / ‖trunc w M‖ < ε :=
      ht_quot.eventually (Iio_mem_nhds (by linarith))
    have hev3 : ∀ᶠ M in atTop, N < M := eventually_gt_atTop N
    obtain ⟨M, hM1, hM2, hM3⟩ := (hev1.and (hev2.and hev3)).exists
    let u : L2 (𝕜 := 𝕜) ℕ := (‖trunc w M‖⁻¹ : 𝕜) • trunc w M
    refine ⟨M, u, hM3, ?_, ?_, ?_⟩
    · intro k hk
      rcases hk with hlt | hge
      · simp [u, trunc, ofFinSupp, hw_tail k hlt]
      · simp [u, trunc, ofFinSupp, not_lt.mpr hge]
    · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hM1, inv_mul_cancel₀ hM1.ne']
    · rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hM1, inv_mul_eq_div]
      exact hM2
  -- Step 3: Recursively construct strictly increasing cutoffs `N` and block vectors `u`.
  let seq : ℕ → ℕ × L2 (𝕜 := 𝕜) ℕ := fun n =>
    Nat.rec (0, 0) (fun k prev =>
      let h := hsmall_block prev.1 (c / 2 ^ (k + 2)) (by positivity)
      (h.choose, h.choose_spec.choose)) n
  let N : ℕ → ℕ := fun n => (seq n).1
  let u : ℕ → L2 (𝕜 := 𝕜) ℕ := fun n => (seq (n + 1)).2
  have hN0 : N 0 = 0 := rfl
  have hspec : ∀ n, N n < N (n + 1) ∧
      (∀ k, k < N n ∨ N (n + 1) ≤ k → u n k = 0) ∧
      ‖u n‖ = 1 ∧ ‖T₁ (u n)‖ < c / 2 ^ (n + 2) := by
    intro n
    exact (hsmall_block (seq n).1 (c / 2 ^ (n + 2)) (by positivity)).choose_spec.choose_spec
  have hNmono : ∀ n, N n < N (n + 1) := fun n => (hspec n).1
  have hsupp : ∀ n k, k < N n ∨ N (n + 1) ≤ k → u n k = 0 := fun n => (hspec n).2.1
  have hnorm : ∀ n, ‖u n‖ = 1 := fun n => (hspec n).2.2.1
  have hT1_u : ∀ n, ‖T₁ (u n)‖ < c / 2 ^ (n + 2) := fun n => (hspec n).2.2.2
  -- Step 4: Block isometry `U : L2 ℕ →L[𝕜] L2 ℕ` gives `‖T₁ (U a)‖ ≤ (c / 2) * ‖a‖`
  let U := blockIso N hN0 hNmono u hsupp hnorm
  have hT1_U : ∀ a : L2 (𝕜 := 𝕜) ℕ, ‖T₁ (U a)‖ ≤ (c / 2) * ‖a‖ := by
    intro a
    have ht : Tendsto (fun M => ‖T₁ (trunc (U a) (N M))‖) atTop (𝓝 ‖T₁ (U a)‖) := by
      have hN_atTop : Tendsto N atTop atTop := (strictMono_nat_of_lt_succ hNmono).tendsto_atTop
      exact ((T₁.continuous.tendsto (U a)).comp ((tendsto_trunc (U a)).comp hN_atTop)).norm
    refine le_of_tendsto ht (Eventually.of_forall fun M => ?_)
    rw [blockIso_partial_sum, map_sum]
    calc ‖∑ n ∈ Finset.range M, T₁ (a n • u n)‖
        ≤ ∑ n ∈ Finset.range M, ‖T₁ (a n • u n)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.range M, ‖a n‖ * ‖T₁ (u n)‖ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [map_smul, norm_smul]
      _ ≤ ∑ n ∈ Finset.range M, ‖a‖ * (c / 2 ^ (n + 2)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact mul_le_mul (lp2_coord_le_norm a n) (hT1_u n).le (norm_nonneg _) (norm_nonneg _)
      _ = ‖a‖ * ∑ n ∈ Finset.range M, c / 2 ^ (n + 2) := by rw [← Finset.mul_sum]
      _ ≤ ‖a‖ * (c / 2) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hgeom : ∑ n ∈ Finset.range M, c / 2 ^ (n + 2) =
              (c / 4) * ∑ n ∈ Finset.range M, ((1 : ℝ) / 2) ^ n := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [one_div_pow, pow_add]
            ring
          rw [hgeom, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have hpow_nn : 0 ≤ ((1 : ℝ) / 2) ^ M := by positivity
          have hfrac : (((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1) =
              2 - 2 * ((1 : ℝ) / 2) ^ M := by ring
          rw [hfrac]
          nlinarith
      _ = (c / 2) * ‖a‖ := mul_comm _ _
  -- Step 5: Therefore `c * ‖a‖ ≤ ‖T₂ (U a)‖` for all `a`, contradicting `hZ`!
  apply hZ
  refine ⟨T₂.comp U, c, hc, fun a => ?_⟩
  have hUa : c * ‖a‖ ≤ ‖T (U a)‖ := by
    have := hT (U a)
    rwa [blockIso_norm_eq] at this
  have hmax : ‖T (U a)‖ = max ‖T₁ (U a)‖ ‖T₂ (U a)‖ := rfl
  rw [hmax] at hUa
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hlt : ‖T₁ (U a)‖ < c * ‖a‖ := lt_of_le_of_lt (hT1_U a) (by nlinarith)
    rcases max_cases ‖T₁ (U a)‖ ‖T₂ (U a)‖ with ⟨h1, _⟩ | ⟨h2, _⟩
    · linarith
    · simpa [ContinuousLinearMap.comp_apply, h2] using hUa

end BlockBasis

end OMA.P_mo_163210_R1_H2

theorem OMA.solution : OMA.R_mo_163210_R1.H2 := by
  intro 𝕜 _ Γ _ _ Y Z _ _ _ _ _ _ hY hZ hYZ
  have : Encodable Γ := Encodable.ofCountable Γ
  have : Denumerable Γ := Denumerable.ofEncodableOfInfinite Γ
  let e : Γ ≃ ℕ := Denumerable.eqv Γ
  let iso : lp (fun _ : Γ => 𝕜) 2 ≃ₗᵢ[𝕜] lp (fun _ : ℕ => 𝕜) 2 :=
    OMA.P_mo_163210_R1_H2.lpCongr e
  have transfer : ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace 𝕜 W],
      OMA.S_mo_163210.ContainsCopy 𝕜 (lp (fun _ : Γ => 𝕜) 2) W ↔
      OMA.S_mo_163210.ContainsCopy 𝕜 (lp (fun _ : ℕ => 𝕜) 2) W := by
    intro W _ _
    constructor
    · rintro ⟨T, c, hc, hT⟩
      refine ⟨T.comp iso.symm.toLinearIsometry.toContinuousLinearMap, c, hc, fun w => ?_⟩
      simpa using hT (iso.symm w)
    · rintro ⟨T, c, hc, hT⟩
      refine ⟨T.comp iso.toLinearIsometry.toContinuousLinearMap, c, hc, fun w => ?_⟩
      simpa using hT (iso w)
  exact OMA.P_mo_163210_R1_H2.main_nat Y Z
    (fun h => hY ((transfer Y).mpr h))
    (fun h => hZ ((transfer Z).mpr h))
    ((transfer (Y × Z)).mp hYZ)
