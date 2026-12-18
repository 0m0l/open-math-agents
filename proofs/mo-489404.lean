import OMAStatements.S_mo_489404
import Mathlib

/-!
# Solution to MathOverflow 489404

Credit: @Andyi955

We prove that there exist `p = 1` and `q = 2` and a nonempty compact totally disconnected subset
`A ⊆ ℓ¹ ∩ ℓ²` such that `A` is a fractal in `ℓ¹` and non-fractal in `ℓ²`:

- Using the pairing bijection `Nat.pairEquiv : ℕ × ℕ ≃ ℕ`, for each binary sequence `ω : ℕ → Bool`
  we define `seq ω : ℕ → ℝ` by placing `blockSize k = 4 ^ (k * k)` copies of
  `coeff k = (1 / 2) ^ (k + 1) / blockSize k` in the `k`-th block when `ω k = true`, and `0`
  otherwise.
- Every `seq ω` belongs to `ℓ¹ ⊆ ℓ²`.
- Both embeddings `phi1 : (ℕ → Bool) → ℓ¹` and `phi2 : (ℕ → Bool) → ℓ²` are continuous injections
  from the compact Cantor space into Hausdorff metric spaces, hence homeomorphisms onto `A` in `ℓ¹`
  and `ℓ²`. Since `ℕ → Bool` is compact, Hausdorff, nonempty, and totally disconnected, both `A` in
  `ℓ¹` and `A` in `ℓ²` have a clopen topological basis and therefore `smallInductiveDimension = 0`.
- In `ℓ¹`, the 1-Lipschitz summation functional `x ↦ ∑' n, x n` maps `A` onto `[0, 1]` (via binary
  expansions), so `1 = dimH [0, 1] ≤ dimH A`, making `A` a fractal in `ℓ¹`.
- In `ℓ²`, the `2 ^ N` level-`N` cylinder images cover `A` by sets of `ℓ²`-diameter at most
  `(1 / 2) ^ (N * N)`. For every `d > 0`, `2 ^ N * ((1 / 2) ^ (N * N)) ^ d → 0`, so `μH[d] A = 0`
  and hence `dimH A = 0`, making `A` non-fractal in `ℓ²`.
-/

namespace MO489404

open scoped ENNReal NNReal MeasureTheory Topology
open OMA.S_mo_489404 Filter Set MeasureTheory

private abbrev E1 := ↥(lp (fun _ : ℕ => ℝ) 1)
private abbrev E2 := ↥(lp (fun _ : ℕ => ℝ) 2)

private local instance : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
private local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

private def blockSize (k : ℕ) : ℕ := 4 ^ (k * k)

private noncomputable def coeff (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1) / (blockSize k : ℝ)

private lemma blockSize_pos (k : ℕ) : 0 < blockSize k := by
  unfold blockSize
  positivity

private lemma blockSize_cast_pos (k : ℕ) : (0 : ℝ) < (blockSize k : ℝ) := by
  exact_mod_cast blockSize_pos k

private lemma blockSize_mono {a b : ℕ} (h : a ≤ b) : blockSize a ≤ blockSize b := by
  unfold blockSize
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul h h)

private lemma coeff_pos (k : ℕ) : 0 < coeff k := by
  unfold coeff
  exact div_pos (by positivity) (blockSize_cast_pos k)

private lemma blockSize_mul_coeff (k : ℕ) :
    (blockSize k : ℝ) * coeff k = (1 / 2 : ℝ) ^ (k + 1) := by
  unfold coeff
  have hne : (blockSize k : ℝ) ≠ 0 := (blockSize_cast_pos k).ne'
  field_simp [hne]

private lemma blockSize_mul_coeff_sq (k : ℕ) :
    (blockSize k : ℝ) * (coeff k) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) := by
  unfold coeff
  have hne : (blockSize k : ℝ) ≠ 0 := (blockSize_cast_pos k).ne'
  have hpow : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 = (1 / 4 : ℝ) ^ (k + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [div_pow, hpow]
  field_simp [hne]

private noncomputable def seq (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  let p := Nat.unpair n
  if p.2 < blockSize p.1 ∧ ω p.1 = true then coeff p.1 else 0

private lemma seq_pair (ω : ℕ → Bool) (k j : ℕ) :
    seq ω (Nat.pair k j) = if j < blockSize k ∧ ω k = true then coeff k else 0 := by
  simp [seq, Nat.unpair_pair]

private lemma seq_nonneg (ω : ℕ → Bool) (n : ℕ) : 0 ≤ seq ω n := by
  unfold seq
  dsimp only
  split_ifs
  · exact (coeff_pos _).le
  · exact le_rfl

private lemma summable_half_pow : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

private lemma summable_quarter_pow : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 4 : ℝ)

private lemma tsum_half_pow_shift (N : ℕ) :
    (∑' m : ℕ, (1 / 2 : ℝ) ^ (N + m + 1)) = (1 / 2 : ℝ) ^ N := by
  have hgeom : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hrewrite :
      (fun m : ℕ => (1 / 2 : ℝ) ^ (N + m + 1)) =
        fun m : ℕ => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ m := by
    ext m
    rw [← pow_add]
    congr 1
    omega
  rw [hrewrite, tsum_mul_left, hgeom, pow_succ]
  ring

private lemma tsum_quarter_pow : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
  have hgeom : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hrewrite : (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) = fun k => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
    ext k
    rw [pow_succ']
  rw [hrewrite, tsum_mul_left, hgeom]
  ring

private lemma hasSum_seq_fiber (ω : ℕ → Bool) (k : ℕ) :
    HasSum (fun j : ℕ => seq ω (Nat.pair k j))
      (if ω k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
  have hsupp : ∀ j ∉ Finset.range (blockSize k), seq ω (Nat.pair k j) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [seq_pair, if_neg]
    intro h
    exact (not_lt_of_ge hj) h.1
  have hhs :
      HasSum (fun j : ℕ => seq ω (Nat.pair k j))
        (∑ j ∈ Finset.range (blockSize k), seq ω (Nat.pair k j)) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hval :
      (∑ j ∈ Finset.range (blockSize k), seq ω (Nat.pair k j)) =
        if ω k = true then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    by_cases hω : ω k = true
    · simp only [hω, seq_pair, and_true, ↓reduceIte]
      have hsum :
          (∑ j ∈ Finset.range (blockSize k), if j < blockSize k then coeff k else 0) =
            ∑ _j ∈ Finset.range (blockSize k), coeff k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_range.mp hj)]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, blockSize_mul_coeff]
    · simp [hω, seq_pair]
  rwa [hval] at hhs

private lemma summable_seq_prod (ω : ℕ → Bool) :
    Summable (fun p : ℕ × ℕ => seq ω (Nat.pair p.1 p.2)) := by
  rw [summable_prod_of_nonneg (fun p => seq_nonneg ω _)]
  refine ⟨fun k => (hasSum_seq_fiber ω k).summable, ?_⟩
  refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun j => seq_nonneg ω _) (fun k => ?_)
    summable_half_pow
  rw [(hasSum_seq_fiber ω k).tsum_eq]
  split_ifs
  · exact le_rfl
  · positivity

private lemma seq_memℓp_one (ω : ℕ → Bool) : Memℓp (seq ω) 1 := by
  rw [memℓp_gen_iff (by simp : 0 < (1 : ENNReal).toReal)]
  have h : Summable (fun n : ℕ => seq ω n) := by
    rw [← Nat.pairEquiv.summable_iff]
    exact summable_seq_prod ω
  refine h.congr fun n => ?_
  simp [Real.norm_eq_abs, abs_of_nonneg (seq_nonneg ω n)]

private lemma seq_memℓp_two (ω : ℕ → Bool) : Memℓp (seq ω) 2 :=
  (seq_memℓp_one ω).of_exponent_ge (by norm_num)

private noncomputable def phi1 (ω : ℕ → Bool) : E1 :=
  ⟨seq ω, seq_memℓp_one ω⟩

private noncomputable def phi2 (ω : ℕ → Bool) : E2 :=
  ⟨seq ω, seq_memℓp_two ω⟩

private def ASet : Set (ℕ → ℝ) := Set.range seq

private lemma asSubsetOfLp_one_eq : asSubsetOfLp 1 ASet = Set.range phi1 := by
  ext x
  simp only [asSubsetOfLp, ASet, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω, Subtype.ext hω⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨ω, rfl⟩

private lemma asSubsetOfLp_two_eq : asSubsetOfLp 2 ASet = Set.range phi2 := by
  ext x
  simp only [asSubsetOfLp, ASet, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨ω, hω⟩
    exact ⟨ω, Subtype.ext hω⟩
  · rintro ⟨ω, rfl⟩
    exact ⟨ω, rfl⟩

private lemma seq_injective : Function.Injective seq := by
  intro ω₁ ω₂ h
  ext k
  have hk := congr_fun h (Nat.pair k 0)
  rw [seq_pair, seq_pair] at hk
  have h0 : 0 < blockSize k := blockSize_pos k
  simp only [h0, true_and] at hk
  cases h1 : ω₁ k <;> cases h2 : ω₂ k
  · rfl
  · simp [h1, h2] at hk
    linarith [coeff_pos k]
  · simp [h1, h2] at hk
    linarith [coeff_pos k]
  · rfl

private lemma phi1_injective : Function.Injective phi1 := fun _ _ h =>
  seq_injective (congr_arg Subtype.val h)

private lemma phi2_injective : Function.Injective phi2 := fun _ _ h =>
  seq_injective (congr_arg Subtype.val h)

private lemma abs_sub_seq_pair (ω₁ ω₂ : ℕ → Bool) (k j : ℕ) :
    |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| =
      if j < blockSize k ∧ ω₁ k ≠ ω₂ k then coeff k else 0 := by
  rw [seq_pair, seq_pair]
  by_cases hj : j < blockSize k
  · cases h1 : ω₁ k <;> cases h2 : ω₂ k <;> simp [hj, abs_of_pos (coeff_pos k)]
  · simp [hj]

private lemma hasSum_abs_sub_fiber (ω₁ ω₂ : ℕ → Bool) (k : ℕ) :
    HasSum (fun j : ℕ => |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|)
      (if ω₁ k ≠ ω₂ k then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
  have hsupp : ∀ j ∉ Finset.range (blockSize k),
      |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [abs_sub_seq_pair, if_neg]
    intro h
    exact (not_lt_of_ge hj) h.1
  have hhs :
      HasSum (fun j : ℕ => |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|)
        (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hval :
      (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|) =
        if ω₁ k ≠ ω₂ k then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    by_cases hne : ω₁ k ≠ ω₂ k
    · rw [if_pos hne]
      have hsum :
          (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|) =
            ∑ _j ∈ Finset.range (blockSize k), coeff k := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [abs_sub_seq_pair, if_pos ⟨Finset.mem_range.mp hj, hne⟩]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, blockSize_mul_coeff]
    · simp [hne, abs_sub_seq_pair]
  rwa [hval] at hhs

private lemma hasSum_sq_sub_fiber (ω₁ ω₂ : ℕ → Bool) (k : ℕ) :
    HasSum (fun j : ℕ => |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2)
      (if ω₁ k ≠ ω₂ k then (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) else 0) := by
  have hsupp : ∀ j ∉ Finset.range (blockSize k),
      |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2 = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [abs_sub_seq_pair, if_neg]
    · simp
    · intro h; exact (not_lt_of_ge hj) h.1
  have hhs :
      HasSum (fun j : ℕ => |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2)
        (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2) :=
    hasSum_sum_of_ne_finset_zero hsupp
  have hval :
      (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2) =
        if ω₁ k ≠ ω₂ k then (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) else 0 := by
    by_cases hne : ω₁ k ≠ ω₂ k
    · rw [if_pos hne]
      have hsum :
          (∑ j ∈ Finset.range (blockSize k), |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2) =
            ∑ _j ∈ Finset.range (blockSize k), (coeff k) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [abs_sub_seq_pair, if_pos ⟨Finset.mem_range.mp hj, hne⟩]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, blockSize_mul_coeff_sq]
    · simp [hne, abs_sub_seq_pair]
  rwa [hval] at hhs

private lemma dist_phi1_le (ω₁ ω₂ : ℕ → Bool) (N : ℕ) (hN : ∀ k < N, ω₁ k = ω₂ k) :
    dist (phi1 ω₁) (phi1 ω₂) ≤ (1 / 2 : ℝ) ^ N := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  have hnorm :
      (∑' n : ℕ, ‖(phi1 ω₁ - phi1 ω₂) n‖ ^ (1 : ENNReal).toReal) ^ (1 / (1 : ENNReal).toReal) =
        ∑' n : ℕ, |seq ω₁ n - seq ω₂ n| := by
    simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
    refine tsum_congr fun n => ?_
    change ‖seq ω₁ n - seq ω₂ n‖ = |seq ω₁ n - seq ω₂ n|
    exact Real.norm_eq_abs _
  rw [hnorm]
  have hsum_nat : Summable (fun n : ℕ => |seq ω₁ n - seq ω₂ n|) := by
    have h := (lp.memℓp (phi1 ω₁ - phi1 ω₂)).summable (by simp : 0 < (1 : ENNReal).toReal)
    refine h.congr fun n => ?_
    change ‖seq ω₁ n - seq ω₂ n‖ ^ (1 : ENNReal).toReal = |seq ω₁ n - seq ω₂ n|
    simp [Real.norm_eq_abs]
  have hsum_prod :
      Summable (fun p : ℕ × ℕ => |seq ω₁ (Nat.pair p.1 p.2) - seq ω₂ (Nat.pair p.1 p.2)|) :=
    (Nat.pairEquiv.summable_iff.mpr hsum_nat).congr fun ⟨_, _⟩ => rfl
  have htsum_eq :
      (∑' n : ℕ, |seq ω₁ n - seq ω₂ n|) =
        ∑' p : ℕ × ℕ, |seq ω₁ (Nat.pair p.1 p.2) - seq ω₂ (Nat.pair p.1 p.2)| := by
    rw [← Nat.pairEquiv.tsum_eq]
    exact tsum_congr fun ⟨_, _⟩ => rfl
  rw [htsum_eq, hsum_prod.tsum_prod' (fun k => (hasSum_abs_sub_fiber ω₁ ω₂ k).summable)]
  have hinner :
      (fun k : ℕ => ∑' j : ℕ, |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)|) =
        fun k : ℕ => if ω₁ k ≠ ω₂ k then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    ext k
    exact (hasSum_abs_sub_fiber ω₁ ω₂ k).tsum_eq
  rw [hinner]
  have hsum_outer : Summable (fun k : ℕ => if ω₁ k ≠ ω₂ k then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      summable_half_pow
    split_ifs <;> [exact le_rfl; positivity]
  have hsum_tail : Summable (fun k : ℕ => if N ≤ k then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      summable_half_pow
    split_ifs <;> [exact le_rfl; positivity]
  have hle :
      (∑' k : ℕ, if ω₁ k ≠ ω₂ k then (1 / 2 : ℝ) ^ (k + 1) else 0) ≤
        ∑' k : ℕ, if N ≤ k then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    refine hsum_outer.tsum_le_tsum (fun k => ?_) hsum_tail
    by_cases hk : k < N
    · simp [hN k hk, not_le.mpr hk]
    · have hk' : N ≤ k := not_lt.mp hk
      simp only [hk', ↓reduceIte]
      split_ifs <;> [exact le_rfl; positivity]
  refine hle.trans ?_
  have htail_eq :
      (∑' k : ℕ, if N ≤ k then (1 / 2 : ℝ) ^ (k + 1) else 0) =
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (N + m + 1) := by
    have hsplit := hsum_tail.sum_add_tsum_nat_add N
    have hfirst :
        (∑ k ∈ Finset.range N, if N ≤ k then (1 / 2 : ℝ) ^ (k + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hk))]
    rw [hfirst, zero_add] at hsplit
    rw [← hsplit]
    refine tsum_congr fun m => ?_
    rw [if_pos (Nat.le_add_left N m), add_comm m N]
  rw [htail_eq, tsum_half_pow_shift]

private lemma dist_phi2_le (ω₁ ω₂ : ℕ → Bool) (N : ℕ) (hN : ∀ k < N, ω₁ k = ω₂ k) :
    dist (phi2 ω₁) (phi2 ω₂) ≤ (1 / 2 : ℝ) ^ (N * N) := by
  have hsq : dist (phi2 ω₁) (phi2 ω₂) ^ 2 ≤ ((1 / 2 : ℝ) ^ (N * N)) ^ 2 := by
    have hnorm2 :
        dist (phi2 ω₁) (phi2 ω₂) ^ 2 = ∑' n : ℕ, |seq ω₁ n - seq ω₂ n| ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ENNReal).toReal) (phi2 ω₁ - phi2 ω₂)
      rw [dist_eq_norm]
      have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast] at h
      rw [h]
      refine tsum_congr fun n => ?_
      change ‖seq ω₁ n - seq ω₂ n‖ ^ ((2 : ℕ) : ℝ) = |seq ω₁ n - seq ω₂ n| ^ 2
      rw [Real.rpow_natCast, Real.norm_eq_abs]
    rw [hnorm2]
    have hsum_nat : Summable (fun n : ℕ => |seq ω₁ n - seq ω₂ n| ^ 2) := by
      have h := (lp.memℓp (phi2 ω₁ - phi2 ω₂)).summable (by simp : 0 < (2 : ENNReal).toReal)
      refine h.congr fun n => ?_
      change ‖seq ω₁ n - seq ω₂ n‖ ^ (2 : ENNReal).toReal = |seq ω₁ n - seq ω₂ n| ^ 2
      have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast, Real.norm_eq_abs]
    have hsum_prod :
        Summable (fun p : ℕ × ℕ => |seq ω₁ (Nat.pair p.1 p.2) - seq ω₂ (Nat.pair p.1 p.2)| ^ 2) :=
      (Nat.pairEquiv.summable_iff.mpr hsum_nat).congr fun ⟨_, _⟩ => rfl
    have htsum_eq :
        (∑' n : ℕ, |seq ω₁ n - seq ω₂ n| ^ 2) =
          ∑' p : ℕ × ℕ, |seq ω₁ (Nat.pair p.1 p.2) - seq ω₂ (Nat.pair p.1 p.2)| ^ 2 := by
      rw [← Nat.pairEquiv.tsum_eq]
      exact tsum_congr fun ⟨_, _⟩ => rfl
    rw [htsum_eq, hsum_prod.tsum_prod' (fun k => (hasSum_sq_sub_fiber ω₁ ω₂ k).summable)]
    have hinner :
        (fun k : ℕ => ∑' j : ℕ, |seq ω₁ (Nat.pair k j) - seq ω₂ (Nat.pair k j)| ^ 2) =
          fun k : ℕ => if ω₁ k ≠ ω₂ k then (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) else 0 := by
      ext k
      exact (hasSum_sq_sub_fiber ω₁ ω₂ k).tsum_eq
    rw [hinner]
    have hsum_outer :
        Summable (fun k : ℕ => if ω₁ k ≠ ω₂ k then (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) else 0) := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        summable_quarter_pow
      split_ifs
      · exact div_le_self (by positivity) (by exact_mod_cast blockSize_pos k)
      · positivity
    have hsum_bound : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) / (blockSize N : ℝ)) :=
      summable_quarter_pow.div_const _
    have hle :
        (∑' k : ℕ, if ω₁ k ≠ ω₂ k then (1 / 4 : ℝ) ^ (k + 1) / (blockSize k : ℝ) else 0) ≤
          ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) / (blockSize N : ℝ) := by
      refine hsum_outer.tsum_le_tsum (fun k => ?_) hsum_bound
      by_cases hk : k < N
      · simp only [hN k hk, ne_eq, not_true_eq_false, ↓reduceIte]
        positivity
      · have hk' : N ≤ k := not_lt.mp hk
        split_ifs
        · exact div_le_div_of_nonneg_left (by positivity) (blockSize_cast_pos N)
            (by exact_mod_cast blockSize_mono hk')
        · positivity
    refine hle.trans ?_
    rw [tsum_div_const, tsum_quarter_pow]
    have hblock : ((1 / 2 : ℝ) ^ (N * N)) ^ 2 = 1 / (blockSize N : ℝ) := by
      unfold blockSize
      rw [← pow_mul, mul_comm, pow_mul]
      push_cast
      rw [show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    rw [hblock]
    have hpos : (0 : ℝ) < (blockSize N : ℝ) := blockSize_cast_pos N
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  nlinarith [dist_nonneg (x := phi2 ω₁) (y := phi2 ω₂),
    show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N * N) by positivity]

private lemma isOpen_cylinder (ω₁ : ℕ → Bool) (N : ℕ) :
    IsOpen {ω : ℕ → Bool | ∀ k ∈ Finset.range N, ω k = ω₁ k} := by
  have heq :
      {ω : ℕ → Bool | ∀ k ∈ Finset.range N, ω k = ω₁ k} =
        ⋂ k ∈ Finset.range N, (fun ω : ℕ → Bool => ω k) ⁻¹' {ω₁ k} := by
    ext ω
    simp
  rw [heq]
  exact isOpen_biInter_finset fun k _ => (isOpen_discrete _).preimage (continuous_apply k)

private lemma continuous_phi1 : Continuous phi1 := by
  rw [continuous_iff_continuousAt]
  intro ω₁
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : {ω : ℕ → Bool | ∀ k ∈ Finset.range N, ω k = ω₁ k} ∈ 𝓝 ω₁ :=
    (isOpen_cylinder ω₁ N).mem_nhds (by simp)
  filter_upwards [hmem] with ω₂ hω₂
  have hagree : ∀ k < N, ω₂ k = ω₁ k := fun k hk => hω₂ k (Finset.mem_range.mpr hk)
  exact (dist_phi1_le ω₂ ω₁ N hagree).trans_lt hN

private lemma continuous_phi2 : Continuous phi2 := by
  rw [continuous_iff_continuousAt]
  intro ω₁
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hmem : {ω : ℕ → Bool | ∀ k ∈ Finset.range N, ω k = ω₁ k} ∈ 𝓝 ω₁ :=
    (isOpen_cylinder ω₁ N).mem_nhds (by simp)
  filter_upwards [hmem] with ω₂ hω₂
  have hagree : ∀ k < N, ω₂ k = ω₁ k := fun k hk => hω₂ k (Finset.mem_range.mpr hk)
  have hpow : (1 / 2 : ℝ) ^ (N * N) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self N)
  exact ((dist_phi2_le ω₂ ω₁ N hagree).trans hpow).trans_lt hN

private lemma smallInductiveDimension_range_eq_zero {X : Type*} [MetricSpace X]
    (f : (ℕ → Bool) → X) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    smallInductiveDimension (Set.range f) = (0 : ℕ) := by
  let e : (ℕ → Bool) ≃ₜ Set.range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf_inj)
      (hf_cont.subtype_mk _)
  have : CompactSpace (Set.range f) := e.compactSpace
  have : TotallyDisconnectedSpace (Set.range f) := e.totallyDisconnectedSpace
  have : Nonempty (Set.range f) := ⟨⟨f (fun _ => false), ⟨_, rfl⟩⟩⟩
  apply smallInductiveDimension_eq 0
  · rw [HasSmallInductiveDimensionLE, hasSmallInductiveDimensionLT_one_iff]
    exact isTopologicalBasis_isClopen
  · rw [hasSmallInductiveDimensionLT_zero_iff]
    exact not_isEmpty_of_nonempty _

private lemma smallInductiveDimension_A1 :
    smallInductiveDimension (asSubsetOfLp 1 ASet) = (0 : ℕ) := by
  rw [asSubsetOfLp_one_eq]
  exact smallInductiveDimension_range_eq_zero phi1 continuous_phi1 phi1_injective

private lemma smallInductiveDimension_A2 :
    smallInductiveDimension (asSubsetOfLp 2 ASet) = (0 : ℕ) := by
  rw [asSubsetOfLp_two_eq]
  exact smallInductiveDimension_range_eq_zero phi2 continuous_phi2 phi2_injective

private noncomputable def sumFun (x : E1) : ℝ := ∑' n : ℕ, x n

private lemma lipschitzWith_sumFun : LipschitzWith 1 sumFun := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul]
  have hx : Summable (fun n : ℕ => x n) := by
    have h := (lp.memℓp x).summable (by simp : 0 < (1 : ENNReal).toReal)
    exact Summable.of_norm (by simpa using h)
  have hy : Summable (fun n : ℕ => y n) := by
    have h := (lp.memℓp y).summable (by simp : 0 < (1 : ENNReal).toReal)
    exact Summable.of_norm (by simpa using h)
  have hsub : Summable (fun n : ℕ => ‖(x - y) n‖) := by
    have h := (lp.memℓp (x - y)).summable (by simp : 0 < (1 : ENNReal).toReal)
    simpa using h
  rw [Real.dist_eq, sumFun, sumFun, ← hx.tsum_sub hy]
  calc
    |∑' n : ℕ, (x n - y n)| = ‖∑' n : ℕ, (x - y) n‖ := rfl
    _ ≤ ∑' n : ℕ, ‖(x - y) n‖ := norm_tsum_le_tsum_norm hsub
    _ = ‖x - y‖ := by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
      simp
    _ = dist x y := (dist_eq_norm x y).symm

private lemma sumFun_phi1 (ω : ℕ → Bool) :
    sumFun (phi1 ω) = ∑' k : ℕ, if ω k = true then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
  unfold sumFun phi1
  change (∑' n : ℕ, seq ω n) = _
  have htsum_eq : (∑' n : ℕ, seq ω n) = ∑' p : ℕ × ℕ, seq ω (Nat.pair p.1 p.2) := by
    rw [← Nat.pairEquiv.tsum_eq]
    exact tsum_congr fun ⟨_, _⟩ => rfl
  rw [htsum_eq, (summable_seq_prod ω).tsum_prod' (fun k => (hasSum_seq_fiber ω k).summable)]
  refine tsum_congr fun k => ?_
  exact (hasSum_seq_fiber ω k).tsum_eq

private noncomputable def binRem (t : ℝ) : ℕ → ℝ
  | 0 => t
  | k + 1 =>
    open Classical in
    if (1 / 2 : ℝ) ^ (k + 1) ≤ binRem t k then binRem t k - (1 / 2 : ℝ) ^ (k + 1) else binRem t k

private noncomputable def binBit (t : ℝ) (k : ℕ) : Bool :=
  open Classical in
  if (1 / 2 : ℝ) ^ (k + 1) ≤ binRem t k then true else false

private lemma binRem_succ (t : ℝ) (k : ℕ) :
    binRem t (k + 1) =
      open Classical in
      if (1 / 2 : ℝ) ^ (k + 1) ≤ binRem t k then binRem t k - (1 / 2 : ℝ) ^ (k + 1) else binRem t k :=
  rfl

private lemma binRem_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    0 ≤ binRem t n ∧ binRem t n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => exact ⟨ht0, by simpa [binRem] using ht1⟩
  | succ k ih =>
    rw [binRem_succ]
    split_ifs with h
    · constructor
      · linarith
      · have hhalf : (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
        linarith [ih.2]
    · exact ⟨ih.1, le_of_not_ge h⟩

private lemma binRem_sum {t : ℝ} (n : ℕ) :
    (∑ k ∈ Finset.range n, if binBit t k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) +
      binRem t n = t := by
  induction n with
  | zero => simp [binRem]
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep :
        (if binBit t k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) + binRem t (k + 1) =
          binRem t k := by
      rw [binBit, binRem_succ]
      by_cases h : (1 / 2 : ℝ) ^ (k + 1) ≤ binRem t k
      · rw [if_pos h, if_pos h, if_pos rfl]
        ring
      · rw [if_neg h, if_neg h, if_neg Bool.false_ne_true]
        ring
    rw [hstep, ih]

private lemma exists_binary_expansion {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ω : ℕ → Bool,
      (∑' k : ℕ, if ω k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) = t := by
  refine ⟨binBit t, ?_⟩
  have hhas : HasSum (fun k : ℕ => if binBit t k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) t := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by split_ifs <;> positivity)]
    have hrem_tendsto : Tendsto (binRem t) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun n => (binRem_bounds ht.1 ht.2 n).1)
        (fun n => (binRem_bounds ht.1 ht.2 n).2)
    have hsub :
        (fun n : ℕ => ∑ k ∈ Finset.range n,
            if binBit t k = true then (1 / 2 : ℝ) ^ (k + 1) else 0) =
          fun n : ℕ => t - binRem t n := by
      ext n
      linarith [binRem_sum (t := t) n]
    rw [hsub]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  exact hhas.tsum_eq

private lemma one_le_dimH_A1 : (1 : ENNReal) ≤ dimH (asSubsetOfLp 1 ASet) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ sumFun '' asSubsetOfLp 1 ASet := by
    intro t ht
    obtain ⟨ω, hω⟩ := exists_binary_expansion ht
    refine ⟨phi1 ω, ?_, ?_⟩
    · rw [asSubsetOfLp_one_eq]
      exact ⟨ω, rfl⟩
    · rw [sumFun_phi1, hω]
  have hIcc : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    have hne : (interior (Set.Icc (0 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]
      exact ⟨1 / 2, by norm_num, by norm_num⟩
    simpa using Real.dimH_of_nonempty_interior hne
  calc
    (1 : ENNReal) = dimH (Set.Icc (0 : ℝ) 1) := hIcc.symm
    _ ≤ dimH (sumFun '' asSubsetOfLp 1 ASet) := dimH_mono hsub
    _ ≤ dimH (asSubsetOfLp 1 ASet) := lipschitzWith_sumFun.dimH_image_le _

private lemma dimH_A2_eq_zero : dimH (asSubsetOfLp 2 ASet) = 0 := by
  borelize E2
  have hle : ∀ d : ℝ≥0, 0 < d → dimH (asSubsetOfLp 2 ASet) ≤ d := by
    intro d hd
    have hμ : μH[(d : ℝ)] (asSubsetOfLp 2 ASet) = 0 := by
      let r : ℕ → ENNReal := fun N => ENNReal.ofReal ((1 / 2 : ℝ) ^ (N * N))
      let t : ∀ N : ℕ, (Fin N → Bool) → Set E2 :=
        fun N p => phi2 '' {ω : ℕ → Bool | ∀ i : Fin N, ω i.1 = p i}
      have hr : Tendsto r atTop (𝓝 0) := by
        have hreal : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ (N * N)) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
            (fun N => by positivity)
            (fun N => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self N))
        have hcomp : Tendsto r atTop (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp hreal
        rwa [ENNReal.ofReal_zero] at hcomp
      have ht : ∀ᶠ N in atTop, ∀ p : Fin N → Bool, Metric.ediam (t N p) ≤ r N := by
        refine Eventually.of_forall fun N p => ?_
        refine Metric.ediam_le fun x hx y hy => ?_
        rcases hx with ⟨ω₁, hω₁, rfl⟩
        rcases hy with ⟨ω₂, hω₂, rfl⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal (dist_phi2_le ω₁ ω₂ N fun k hk => ?_)
        rw [hω₁ ⟨k, hk⟩, hω₂ ⟨k, hk⟩]
      have hcov : ∀ᶠ N in atTop, asSubsetOfLp 2 ASet ⊆ ⋃ p : Fin N → Bool, t N p := by
        refine Eventually.of_forall fun N x hx => ?_
        rw [asSubsetOfLp_two_eq] at hx
        rcases hx with ⟨ω, rfl⟩
        refine Set.mem_iUnion.mpr ⟨fun i : Fin N => ω i.1, ?_⟩
        exact ⟨ω, fun i => rfl, rfl⟩
      have hlim :
          Tendsto (fun N : ℕ => ∑' p : Fin N → Bool, Metric.ediam (t N p) ^ (d : ℝ)) atTop (𝓝 0) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr hd
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (d : ℝ))
        have hN₀' : 2 ≤ (N₀ : ℝ) * (d : ℝ) := by
          have := (div_lt_iff₀ hd_pos).mp hN₀
          linarith
        have hbound_real :
            ∀ᶠ N : ℕ in atTop,
              (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ (N * N)) ^ (d : ℝ) ≤ (1 / 2 : ℝ) ^ N := by
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have hNd : 2 ≤ (N : ℝ) * (d : ℝ) := by
            have hNN₀ : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            nlinarith
          have hexp : 2 * (N : ℝ) ≤ ((N * N : ℕ) : ℝ) * (d : ℝ) := by
            push_cast
            nlinarith
          have hrpow :
              ((1 / 2 : ℝ) ^ (N * N)) ^ (d : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * N) := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) (N * N), ← Real.rpow_mul (by norm_num)]
            rw [← Real.rpow_natCast (1 / 2 : ℝ) (2 * N)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (by simpa [Nat.cast_mul] using hexp)
          calc
            (2 : ℝ) ^ N * ((1 / 2 : ℝ) ^ (N * N)) ^ (d : ℝ)
                ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (2 * N) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
            _ = (1 / 2 : ℝ) ^ N := by
              rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]
              norm_num
        have hbound_enn :
            ∀ᶠ N : ℕ in atTop,
              (∑' p : Fin N → Bool, Metric.ediam (t N p) ^ (d : ℝ)) ≤
                ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
          filter_upwards [ht, hbound_real] with N hdiam hbr
          rw [tsum_fintype]
          have hsum_le :
              (∑ p : Fin N → Bool, Metric.ediam (t N p) ^ (d : ℝ)) ≤
                ∑ _p : Fin N → Bool, (r N) ^ (d : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            exact ENNReal.rpow_le_rpow (hdiam p) hd_pos.le
          refine hsum_le.trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          have hrpow_eq :
              (r N) ^ (d : ℝ) = ENNReal.ofReal (((1 / 2 : ℝ) ^ (N * N)) ^ (d : ℝ)) := by
            simp only [r]
            rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
          rw [hrpow_eq, Nat.cast_pow, Nat.cast_ofNat]
          have h2pow : ((2 : ENNReal) ^ N) = ENNReal.ofReal ((2 : ℝ) ^ N) := by
            rw [ENNReal.ofReal_pow (by norm_num)]
            simp
          rw [h2pow, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hbr
        have h12 : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have htop0 : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
          have hcomp : Tendsto (fun N : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop
              (𝓝 (ENNReal.ofReal 0)) :=
            (ENNReal.continuous_ofReal.tendsto 0).comp h12
          rwa [ENNReal.ofReal_zero] at hcomp
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop0
          (Eventually.of_forall fun _ => bot_le) hbound_enn
      have hμ_le := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (asSubsetOfLp 2 ASet) r hr t ht hcov
      rw [hlim.liminf_eq] at hμ_le
      exact le_antisymm hμ_le bot_le
    exact dimH_le_of_hausdorffMeasure_ne_top (by simp [hμ])
  by_contra hne
  have hpos : (0 : ENNReal) < dimH (asSubsetOfLp 2 ASet) := pos_iff_ne_zero.mpr hne
  obtain ⟨d, hd0, hdl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hd_pos : (0 : ℝ≥0) < d := by exact_mod_cast hd0
  exact not_lt_of_ge (hle d hd_pos) hdl

private lemma main_proof :
    ∃ (p q : ENNReal) (hp : 1 ≤ p) (_ : p ≠ ⊤) (hq : 1 ≤ q) (_ : q ≠ ⊤)
      (A : Set (ℕ → ℝ)),
      A.Nonempty ∧
      (∀ a ∈ A, Memℓp a p ∧ Memℓp a q) ∧
      IsFractalInLp p hp A ∧
      ¬ IsFractalInLp q hq A := by
  refine ⟨1, 2, le_rfl, ENNReal.one_ne_top, by norm_num, by norm_num, ASet, ?_, ?_, ?_, ?_⟩
  · exact ⟨seq (fun _ => false), ⟨fun _ => false, rfl⟩⟩
  · rintro a ⟨ω, rfl⟩
    exact ⟨seq_memℓp_one ω, seq_memℓp_two ω⟩
  · unfold IsFractalInLp IsFractal
    change (smallInductiveDimension (asSubsetOfLp 1 ASet)).map ENat.toENNReal ≠
      (dimH (asSubsetOfLp 1 ASet) : WithBot ENNReal)
    rw [smallInductiveDimension_A1]
    intro heq
    have h0 : dimH (asSubsetOfLp 1 ASet) = 0 := by
      simpa using heq
    have h1 := one_le_dimH_A1
    rw [h0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  · unfold IsFractalInLp IsFractal
    change ¬ ((smallInductiveDimension (asSubsetOfLp 2 ASet)).map ENat.toENNReal ≠
      (dimH (asSubsetOfLp 2 ASet) : WithBot ENNReal))
    rw [not_not, smallInductiveDimension_A2, dimH_A2_eq_zero]
    simp

end MO489404

theorem OMA.solution : type_of% @OMA.S_mo_489404.main :=
  MO489404.main_proof
