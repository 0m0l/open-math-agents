import OMAStatements.S_mo_265130
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_265130
open scoped TensorProduct

/-! ### Part 1: Algebraic Injectivity -/

private lemma algPsi_injective (E : Type) [AddCommGroup E] [Module ℝ E] :
    Function.Injective (algPsi E) := by
  let b := Module.Basis.ofVectorSpace ℝ E
  rw [injective_iff_map_eq_zero]
  intro z hz
  -- Every tensor z can be written as a finite sum ∑ i ∈ s, φ i ⊗ₜ b i
  have hrep : ∀ t : (E →ₗ[ℝ] ℝ) ⊗[ℝ] E,
      ∃ (s : Finset (Module.Basis.ofVectorSpaceIndex ℝ E))
        (φ : Module.Basis.ofVectorSpaceIndex ℝ E → (E →ₗ[ℝ] ℝ)),
        t = ∑ i ∈ s, (φ i) ⊗ₜ[ℝ] (b i) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ => 0, by simp⟩
    | tmul f x =>
      refine ⟨(b.repr x).support, fun i => ((b.repr x) i) • f, ?_⟩
      have hx : x = ∑ i ∈ (b.repr x).support, (b.repr x i) • b i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (b.linearCombination_repr x).symm
      conv_lhs => rw [hx]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, φ₁, rfl⟩
      rcases ih₂ with ⟨s₂, φ₂, rfl⟩
      classical
      refine ⟨s₁ ∪ s₂, fun i => (if i ∈ s₁ then φ₁ i else 0) + (if i ∈ s₂ then φ₂ i else 0), ?_⟩
      have h1 : (∑ i ∈ s₁, φ₁ i ⊗ₜ[ℝ] b i) = ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₁ then φ₁ i else 0) ⊗ₜ[ℝ] b i := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
      have h2 : (∑ i ∈ s₂, φ₂ i ⊗ₜ[ℝ] b i) = ∑ i ∈ s₁ ∪ s₂, (if i ∈ s₂ then φ₂ i else 0) ⊗ₜ[ℝ] b i := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl (fun i hi => by simp [hi])
        · intro i _ hi; simp [hi]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => (TensorProduct.add_tmul _ _ _).symm)
  rcases hrep z with ⟨s, φ, rfl⟩
  have hzero : ∀ i ∈ s, φ i = 0 := by
    intro i hi
    ext y
    have hy : algPsi E (∑ j ∈ s, φ j ⊗ₜ[ℝ] b j) y = 0 := by rw [hz]; rfl
    rw [map_sum, LinearMap.sum_apply] at hy
    have hy' : ∑ j ∈ s, (φ j y) • b j = 0 := by simpa [algPsi] using hy
    exact linearIndependent_iff'.mp b.linearIndependent s (fun j => φ j y) hy' i hi
  refine Finset.sum_eq_zero (fun i hi => ?_)
  rw [hzero i hi, TensorProduct.zero_tmul]

/-! ### Part 2: Banach Space Bounds and Grothendieck AP Theorem -/

private lemma nuclear_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t : NuclearRep E) :
    |nuclearTrace t| ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) ∧
    ∀ y : E, ‖nuclearOp t y‖ ≤ (∑' n : ℕ, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by
  constructor
  · have hle : ∀ n, ‖t.phi n (t.vec n)‖ ≤ ‖t.phi n‖ * ‖t.vec n‖ := fun n =>
      (t.phi n).le_opNorm (t.vec n)
    have hsum : Summable (fun n => ‖t.phi n (t.vec n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle t.summable_norm
    calc
      |nuclearTrace t| = ‖∑' n, t.phi n (t.vec n)‖ := rfl
      _ ≤ ∑' n, ‖t.phi n (t.vec n)‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n, ‖t.phi n‖ * ‖t.vec n‖ := hsum.tsum_le_tsum hle t.summable_norm
  · intro y
    have hle : ∀ n, ‖t.phi n y • t.vec n‖ ≤ (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by
      intro n
      rw [norm_smul]
      calc
        ‖t.phi n y‖ * ‖t.vec n‖ ≤ (‖t.phi n‖ * ‖y‖) * ‖t.vec n‖ :=
          mul_le_mul_of_nonneg_right ((t.phi n).le_opNorm y) (norm_nonneg _)
        _ = (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by ring
    have hsum_rhs : Summable (fun n => (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖) :=
      t.summable_norm.mul_right ‖y‖
    have hsum : Summable (fun n => ‖t.phi n y • t.vec n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_rhs
    calc
      ‖nuclearOp t y‖ = ‖∑' n, t.phi n y • t.vec n‖ := rfl
      _ ≤ ∑' n, ‖t.phi n y • t.vec n‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n, (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := hsum.tsum_le_tsum hle hsum_rhs
      _ = (∑' n, ‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := tsum_mul_right

private lemma exists_growing_weights {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a) :
    ∃ r : ℕ → ℝ, (∀ n, 1 ≤ r n) ∧ Filter.Tendsto r Filter.atTop Filter.atTop ∧
      Summable (fun n => r n * a n) := by
  classical
  -- For each k, pick N k such that tail sum from N k is ≤ (1/4)^k
  have htail : ∀ k : ℕ, ∃ N : ℕ, ∑' n, a (n + N) ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    have htend : Filter.Tendsto (fun N => ∑' n, a (n + N)) Filter.atTop (nhds 0) :=
      tendsto_sum_nat_add a
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    rcases (Metric.tendsto_atTop.mp htend) ((1 / 4 : ℝ) ^ k) hpos with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have h1 := hN N (le_refl N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => ha_nn _)] at h1
    exact le_of_lt h1
  choose N₀ hN₀ using htail
  let N : ℕ → ℕ := Nat.rec (N₀ 0) (fun k acc => max (acc + 1) (N₀ (k + 1)))
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge : ∀ k, N₀ k ≤ N k := by
    intro k; cases k with
    | zero => exact le_refl _
    | succ k => exact le_max_right _ _
  have hN_tail : ∀ k, ∑' n, a (n + N k) ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    have hle : ∑' n, a (n + N k) ≤ ∑' n, a (n + N₀ k) := by
      have h1 : Summable (fun n => a (n + N₀ k)) := ha_sum.comp_injective (add_left_injective _)
      have h2 : Summable (fun n => a (n + N k)) := ha_sum.comp_injective (add_left_injective _)
      have hdiff : N k = (N k - N₀ k) + N₀ k := by have := hN_ge k; omega
      have hsum_split := h1.sum_add_tsum_nat_add (N k - N₀ k)
      have hnn : 0 ≤ ∑ i ∈ Finset.range (N k - N₀ k), a (i + N₀ k) :=
        Finset.sum_nonneg (fun _ _ => ha_nn _)
      have hshift : (fun n => a (n + (N k - N₀ k) + N₀ k)) = (fun n => a (n + N k)) := by
        funext n; congr 1; omega
      rw [hshift] at hsum_split
      linarith
    exact le_trans hle (hN₀ k)
  -- Define r n = 1 + ∑_{k : N k ≤ n} 2^k? Even simpler: r n = 1 + ∑' k, if N k ≤ n then 2^k else 0!
  -- Actually, since N is StrictMono, N k ≥ k, so {k | N k ≤ n} ⊆ Finset.range (n + 1)!
  let ind : ℕ → ℕ → ℝ := fun k n => cond (Nat.ble (N k) n) 1 0
  have hind_nn : ∀ k n, 0 ≤ ind k n := fun k n => by
    dsimp only [ind]; cases Nat.ble (N k) n <;> norm_num
  have hind_pos : ∀ k n, N k ≤ n → ind k n = 1 := fun k n h => by
    dsimp only [ind]; rw [Nat.ble_eq.mpr h]; rfl
  have hind_neg : ∀ k n, ¬ (N k ≤ n) → ind k n = 0 := fun k n h => by
    dsimp only [ind]
    have hfalse : Nat.ble (N k) n = false := by
      cases hb : Nat.ble (N k) n
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    rw [hfalse]; rfl
  let r : ℕ → ℝ := fun n => 1 + ∑ k ∈ Finset.range (n + 1), ind k n * (2 : ℝ) ^ k
  have hr_ge1 : ∀ n, 1 ≤ r n := fun n => by
    dsimp only [r]
    have : 0 ≤ ∑ k ∈ Finset.range (n + 1), ind k n * (2 : ℝ) ^ k :=
      Finset.sum_nonneg (fun k _ => mul_nonneg (hind_nn k n) (by positivity))
    linarith
  refine ⟨r, hr_ge1, ?_, ?_⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨N K, fun n hn => ?_⟩
    dsimp only [r]
    have hK_mem : K ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (hN_mono.id_le K) hn))
    have hle : ind K n * (2 : ℝ) ^ K ≤
        ∑ k ∈ Finset.range (n + 1), ind k n * (2 : ℝ) ^ k :=
      Finset.single_le_sum (f := fun k => ind k n * (2 : ℝ) ^ k)
        (fun k _ => mul_nonneg (hind_nn k n) (by positivity)) hK_mem
    rw [hind_pos K n hn, one_mul] at hle
    have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      have : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast this
    linarith
  · refine summable_of_sum_range_le (c := (∑' n, a n) + 2)
      (fun n => mul_nonneg (by linarith [hr_ge1 n]) (ha_nn n)) (fun M => ?_)
    have hexpand : ∑ n ∈ Finset.range M, r n * a n =
        (∑ n ∈ Finset.range M, a n) +
        ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), ind k n * ((2 : ℝ) ^ k * a n) := by
      simp only [r, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [hexpand]
    have h1 : ∑ n ∈ Finset.range M, a n ≤ ∑' n, a n :=
      ha_sum.sum_le_tsum (Finset.range M) (fun _ _ => ha_nn _)
    have h2 : ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), ind k n * ((2 : ℝ) ^ k * a n) ≤ 2 := by
      have hswap :
          ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), ind k n * ((2 : ℝ) ^ k * a n) =
          ∑ k ∈ Finset.range M, (2 : ℝ) ^ k * ∑ n ∈ Finset.range M, ind k n * a n := by
        trans ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M, ind k n * ((2 : ℝ) ^ k * a n)
        · refine Finset.sum_congr rfl (fun n hn => ?_)
          rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))]
          intro k _ hnot
          rw [Finset.mem_range] at hnot
          have : ¬ (N k ≤ n) := by
            have hk : k ≤ N k := hN_mono.id_le k
            omega
          rw [hind_neg k n this, zero_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => by ring)
      rw [hswap]
      have hterm : ∀ k ∈ Finset.range M,
          (2 : ℝ) ^ k * ∑ n ∈ Finset.range M, ind k n * a n ≤ (1 / 2 : ℝ) ^ k := by
        intro k _
        have hsub : ∑ n ∈ Finset.range M, ind k n * a n ≤ ∑' m, a (m + N k) := by
          have hle_M : ∑ n ∈ Finset.range M, ind k n * a n ≤ ∑ m ∈ Finset.range M, a (m + N k) := by
            rcases le_or_gt M (N k) with hMN | hMN
            · have hzero : ∑ n ∈ Finset.range M, ind k n * a n = 0 :=
                Finset.sum_eq_zero (fun n hn => by
                  rw [Finset.mem_range] at hn
                  rw [hind_neg k n (by omega), zero_mul])
              rw [hzero]
              exact Finset.sum_nonneg (fun _ _ => ha_nn _)
            · have hsplit : M = N k + (M - N k) := by omega
              conv_lhs => rw [hsplit]
              rw [Finset.sum_range_add]
              have hzero : ∑ n ∈ Finset.range (N k), ind k n * a n = 0 :=
                Finset.sum_eq_zero (fun n hn => by
                  rw [Finset.mem_range] at hn
                  rw [hind_neg k n (by omega), zero_mul])
              rw [hzero, zero_add]
              have htail_eq : ∑ m ∈ Finset.range (M - N k), ind k (N k + m) * a (N k + m) =
                  ∑ m ∈ Finset.range (M - N k), a (m + N k) :=
                Finset.sum_congr rfl (fun m _ => by
                  rw [hind_pos k (N k + m) (Nat.le_add_right _ _), one_mul, add_comm])
              rw [htail_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le M (N k)))
                (fun _ _ _ => ha_nn _)
          exact le_trans hle_M ((ha_sum.comp_injective (add_left_injective (N k))).sum_le_tsum _ (fun _ _ => ha_nn _))
        calc
          (2 : ℝ) ^ k * ∑ n ∈ Finset.range M, ind k n * a n
              ≤ (2 : ℝ) ^ k * ∑' m, a (m + N k) := mul_le_mul_of_nonneg_left hsub (by positivity)
          _ ≤ (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := mul_le_mul_of_nonneg_left (hN_tail k) (by positivity)
          _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      calc
        ∑ k ∈ Finset.range M, (2 : ℝ) ^ k * ∑ n ∈ Finset.range M, ind k n * a n
            ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := Finset.sum_le_sum hterm
        _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun _ _ => by positivity)
        _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    linarith

private lemma banach_ap_implies_injective {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hAP : HasApproxProp E) (t : NuclearRep E)
    (hop : ∀ y : E, nuclearOp t y = 0) :
    IsProjTensorZero t ∧ nuclearTrace t = 0 := by
  have hproj : IsProjTensorZero t := by
    classical
    intro B
    rcases exists_growing_weights (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)) t.summable_norm with
      ⟨r, hr1, hr_tend, hr_sum⟩
    let ψ : ℕ → (E →L[ℝ] ℝ) := fun n =>
      if t.vec n = 0 then 0 else (r n * ‖t.vec n‖) • t.phi n
    let x : ℕ → E := fun n =>
      if t.vec n = 0 then 0 else (1 / (r n * ‖t.vec n‖)) • t.vec n
    have hψ_norm : ∀ n, ‖ψ n‖ ≤ r n * (‖t.phi n‖ * ‖t.vec n‖) := by
      intro n
      dsimp only [ψ]
      split
      · rw [norm_zero]; exact mul_nonneg (by linarith [hr1 n]) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith [hr1 n]) (norm_nonneg _))]
        ring_nf; exact le_refl _
    have hψ_sum : Summable (fun n => ‖ψ n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hψ_norm hr_sum
    have hx_norm : ∀ n, ‖x n‖ ≤ 1 / r n := by
      intro n
      dsimp only [x]
      split
      · rw [norm_zero]; exact div_nonneg zero_le_one (by linarith [hr1 n])
      · next hne =>
        have hpos : 0 < ‖t.vec n‖ := norm_pos_iff.mpr hne
        have hrpos : 0 < r n := by linarith [hr1 n]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one (mul_nonneg hrpos.le hpos.le))]
        field_simp
        exact le_refl _
    have hx_null : Filter.Tendsto x Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hx_norm ?_
      exact tendsto_const_nhds.div_atTop hr_tend
    have hB_eq : ∀ n, B (ψ n) (x n) = B (t.phi n) (t.vec n) := by
      intro n
      dsimp only [ψ, x]
      split
      · next h0 => rw [h0, map_zero, map_zero]
      · next hne =>
        have hrne : r n ≠ 0 := by linarith [hr1 n]
        have hpos : r n * ‖t.vec n‖ ≠ 0 := mul_ne_zero hrne (norm_ne_zero_iff.mpr hne)
        rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp
    have hop_eq : ∀ y n, ψ n y • x n = t.phi n y • t.vec n := by
      intro y n
      dsimp only [ψ, x]
      split
      · next h0 => rw [h0, smul_zero, smul_zero]
      · next hne =>
        have hrne : r n ≠ 0 := by linarith [hr1 n]
        have hpos : r n * ‖t.vec n‖ ≠ 0 := mul_ne_zero hrne (norm_ne_zero_iff.mpr hne)
        simp only [smul_apply, smul_eq_mul, smul_smul]
        congr 1
        field_simp
    have hB_sum : Summable (fun n => B (ψ n) (x n)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hψ_sum.mul_left ‖B‖)
      calc
        ‖B (ψ n) (x n)‖ ≤ ‖B (ψ n)‖ * ‖x n‖ := (B (ψ n)).le_opNorm (x n)
        _ ≤ (‖B‖ * ‖ψ n‖) * 1 :=
          mul_le_mul (B.le_opNorm (ψ n)) (le_trans (hx_norm n) (div_le_one_of_le₀ (hr1 n) (by linarith [hr1 n]))) (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (norm_nonneg _))
        _ = ‖B‖ * ‖ψ n‖ := mul_one _
    -- Show |∑' n, B (ψ n) (x n)| ≤ ε for every ε > 0!
    suffices h0 : ∑' n, B (ψ n) (x n) = 0 by
      simpa only [hB_eq] using h0
    by_contra hne0
    have hpos_val : 0 < |∑' n, B (ψ n) (x n)| := abs_pos.mpr hne0
    let M := ‖B‖ * (∑' n, ‖ψ n‖) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ‖B‖ * (∑' n, ‖ψ n‖) := mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (tsum_nonneg fun _ => norm_nonneg _)
      linarith
    let ε := |∑' n, B (ψ n) (x n)| / (2 * M)
    have hε_pos : 0 < ε := div_pos hpos_val (by linarith)
    rcases hAP x hx_null ε hε_pos with ⟨F, ⟨m, α, u, hF⟩, hF_approx⟩
    -- Show ∑' n, B (ψ n) (F (x n)) = 0
    have hBF_zero : ∑' n, B (ψ n) (F (x n)) = 0 := by
      have hterm : ∀ n, B (ψ n) (F (x n)) = ∑ j : Fin m, α j (x n) * B (ψ n) (u j) := by
        intro n
        rw [hF (x n), map_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_smul, smul_eq_mul]
      simp_rw [hterm]
      have hsum_j : ∀ j : Fin m, Summable (fun n => α j (x n) * B (ψ n) (u j)) := by
        intro j
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hψ_sum.mul_left (‖α j‖ * ‖B‖ * ‖u j‖))
        rw [norm_mul]
        have hx1 : ‖x n‖ ≤ 1 := le_trans (hx_norm n) (div_le_one_of_le₀ (hr1 n) (by linarith [hr1 n]))
        calc
          ‖α j (x n)‖ * ‖B (ψ n) (u j)‖
              ≤ (‖α j‖ * 1) * (‖B‖ * ‖ψ n‖ * ‖u j‖) :=
                mul_le_mul (le_trans ((α j).le_opNorm _) (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)))
                  (le_trans ((B (ψ n)).le_opNorm _) (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)))
                  (norm_nonneg _) (by positivity)
          _ = ‖α j‖ * ‖B‖ * ‖u j‖ * ‖ψ n‖ := by ring
      rw [Summable.tsum_finsetSum (fun j _ => hsum_j j)]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      -- Show ∑' n, α j (x n) • ψ n = 0 in E →L[ℝ] ℝ
      have hsum_clm : Summable (fun n => α j (x n) • ψ n) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hψ_sum.mul_left ‖α j‖)
        rw [norm_smul]
        have hx1 : ‖x n‖ ≤ 1 := le_trans (hx_norm n) (div_le_one_of_le₀ (hr1 n) (by linarith [hr1 n]))
        calc
          ‖α j (x n)‖ * ‖ψ n‖ ≤ (‖α j‖ * 1) * ‖ψ n‖ :=
            mul_le_mul_of_nonneg_right (le_trans ((α j).le_opNorm _) (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _))) (norm_nonneg _)
          _ = ‖α j‖ * ‖ψ n‖ := by ring
      have hclm_zero : (∑' n, α j (x n) • ψ n) = 0 := by
        ext y
        rw [ContinuousLinearMap.zero_apply]
        have heval : (∑' n, α j (x n) • ψ n) y = ∑' n, (α j (x n) • ψ n) y := by
          let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
            { toFun := fun φ => φ y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
            ‖y‖ (fun φ => by rw [mul_comm]; exact φ.le_opNorm y)
          exact ev.map_tsum hsum_clm
        rw [heval]
        have hstep : ∀ n, (α j (x n) • ψ n) y = α j (ψ n y • x n) := fun n => by
          simp [map_smul, mul_comm]
        simp_rw [hstep, hop_eq y]
        have hsum_op : Summable (fun n => t.phi n y • t.vec n) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (t.summable_norm.mul_right ‖y‖)
          rw [norm_smul]
          calc ‖t.phi n y‖ * ‖t.vec n‖ ≤ (‖t.phi n‖ * ‖y‖) * ‖t.vec n‖ :=
                mul_le_mul_of_nonneg_right ((t.phi n).le_opNorm y) (norm_nonneg _)
            _ = (‖t.phi n‖ * ‖t.vec n‖) * ‖y‖ := by ring
        rw [← (α j).map_tsum hsum_op]
        change α j (nuclearOp t y) = 0
        rw [hop y, map_zero]
      have hB_tsum : B (∑' n, α j (x n) • ψ n) (u j) = ∑' n, α j (x n) * B (ψ n) (u j) := by
        let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
          { toFun := fun φ => φ (u j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          ‖u j‖ (fun φ => by rw [mul_comm]; exact φ.le_opNorm (u j))
        let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ev.comp B
        have hL := L.map_tsum hsum_clm
        simpa [L, ev, map_smul] using hL
      rw [← hB_tsum, hclm_zero, map_zero, ContinuousLinearMap.zero_apply]
    -- Now bound |∑' n, B (ψ n) (x n)| = |∑' n, B (ψ n) (x n - F (x n))|
    have hBF_sum : Summable (fun n => B (ψ n) (F (x n))) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hψ_sum.mul_left (‖B‖ * ‖F‖))
      have hx1 : ‖x n‖ ≤ 1 := le_trans (hx_norm n) (div_le_one_of_le₀ (hr1 n) (by linarith [hr1 n]))
      calc
        ‖B (ψ n) (F (x n))‖ ≤ ‖B (ψ n)‖ * ‖F (x n)‖ := (B (ψ n)).le_opNorm _
        _ ≤ (‖B‖ * ‖ψ n‖) * (‖F‖ * 1) :=
          mul_le_mul (B.le_opNorm _) (le_trans (F.le_opNorm _) (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _))) (norm_nonneg _) (by positivity)
        _ = ‖B‖ * ‖F‖ * ‖ψ n‖ := by ring
    have hdiff_eq : ∑' n, B (ψ n) (x n) = ∑' n, B (ψ n) (x n - F (x n)) := by
      have h1 : (∑' n, B (ψ n) (x n)) - (∑' n, B (ψ n) (F (x n))) = ∑' n, (B (ψ n) (x n) - B (ψ n) (F (x n))) :=
        (hB_sum.tsum_sub hBF_sum).symm
      rw [hBF_zero, sub_zero] at h1
      rw [h1]
      congr 1; funext n; rw [← map_sub]
    have hbound : |∑' n, B (ψ n) (x n)| ≤ (‖B‖ * ∑' n, ‖ψ n‖) * ε := by
      rw [hdiff_eq]
      have hle_term : ∀ n, ‖B (ψ n) (x n - F (x n))‖ ≤ (‖B‖ * ε) * ‖ψ n‖ := by
        intro n
        have hF' : ‖x n - F (x n)‖ ≤ ε := by rw [norm_sub_rev]; exact hF_approx n
        calc
          ‖B (ψ n) (x n - F (x n))‖ ≤ ‖B (ψ n)‖ * ‖x n - F (x n)‖ := (B (ψ n)).le_opNorm _
          _ ≤ (‖B‖ * ‖ψ n‖) * ε := mul_le_mul (B.le_opNorm _) hF' (norm_nonneg _) (by positivity)
          _ = (‖B‖ * ε) * ‖ψ n‖ := by ring
      have hsum_diff : Summable (fun n => ‖B (ψ n) (x n - F (x n))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term (hψ_sum.mul_left (‖B‖ * ε))
      calc
        |∑' n, B (ψ n) (x n - F (x n))| = ‖∑' n, B (ψ n) (x n - F (x n))‖ := rfl
        _ ≤ ∑' n, ‖B (ψ n) (x n - F (x n))‖ := norm_tsum_le_tsum_norm hsum_diff
        _ ≤ ∑' n, (‖B‖ * ε) * ‖ψ n‖ := hsum_diff.tsum_le_tsum hle_term (hψ_sum.mul_left (‖B‖ * ε))
        _ = (‖B‖ * ∑' n, ‖ψ n‖) * ε := by rw [tsum_mul_left]; ring
    have hlt : (‖B‖ * ∑' n, ‖ψ n‖) * ε < |∑' n, B (ψ n) (x n)| := by
      dsimp only [ε]
      have h1 : ‖B‖ * ∑' n, ‖ψ n‖ < M := by dsimp only [M]; linarith
      have h2 : (‖B‖ * ∑' n, ‖ψ n‖) * (|∑' n, B (ψ n) (x n)| / (2 * M)) <
          M * (|∑' n, B (ψ n) (x n)| / (2 * M)) :=
        mul_lt_mul_of_pos_right h1 (div_pos hpos_val (by linarith))
      have h3 : M * (|∑' n, B (ψ n) (x n)| / (2 * M)) = |∑' n, B (ψ n) (x n)| / 2 := by
        field_simp
      linarith
    linarith
  refine ⟨hproj, ?_⟩
  exact hproj (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))

/-! ### Part 3: Locally Convex Generalization -/

private lemma lcs_ap_implies_injective {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : SeminormFamily E) (hAP : LcsHasApproxProp S) (t : LcsNuclearRep S)
    (hweak : ∀ (α : LcsDual S) (y : E),
      (∑' n : ℕ, (t.phi n).toLinear y * α.toLinear (t.vec n)) = 0) :
    (∀ B : LcsDual S → E → ℝ, IsLcsProjBilin S B →
      (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0) ∧
    (∑' n : ℕ, (t.phi n).toLinear (t.vec n)) = 0 := by
  have hbilin : ∀ B : LcsDual S → E → ℝ, IsLcsProjBilin S B →
      (∑' n : ℕ, B (t.phi n) (t.vec n)) = 0 := by
    intro B ⟨hB_addL, hB_smulL, hB_addR, hB_smulR, hB_bd⟩
    rcases t.equicont with ⟨i, c, hc_nn, hc_sum, hphi_bd⟩
    rcases hB_bd i with ⟨j, C, hC_nn, hBC⟩
    -- Since t.vec is null, S.p i (t.vec n) and S.p j (t.vec n) are bounded!
    have hp_bdd : ∀ k : S.ι, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, S.p k (t.vec n) ≤ K := by
      intro k
      rcases t.vec_null k 1 zero_lt_one with ⟨N, hN⟩
      refine ⟨1 + ∑ n ∈ Finset.range N, S.p k (t.vec n), ?_, fun n => ?_⟩
      · have : 0 ≤ ∑ n ∈ Finset.range N, S.p k (t.vec n) := Finset.sum_nonneg fun _ _ => S.nonneg k _
        linarith
      · by_cases hn : n < N
        · have hle : S.p k (t.vec n) ≤ ∑ m ∈ Finset.range N, S.p k (t.vec m) :=
            Finset.single_le_sum (fun _ _ => S.nonneg k _) (Finset.mem_range.mpr hn)
          linarith
        · have := hN n (by omega)
          have hnn : 0 ≤ ∑ m ∈ Finset.range N, S.p k (t.vec m) := Finset.sum_nonneg fun _ _ => S.nonneg k _
          linarith
    rcases hp_bdd j with ⟨Kj, hKj_nn, hKj⟩
    have hB_sum : Summable (fun n => B (t.phi n) (t.vec n)) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hc_sum.mul_left (C * Kj))
      calc
        |B (t.phi n) (t.vec n)| ≤ C * c n * S.p j (t.vec n) := hBC (t.phi n) (c n) (hc_nn n) (hphi_bd n) (t.vec n)
        _ ≤ C * c n * Kj := mul_le_mul_of_nonneg_left (hKj n) (mul_nonneg hC_nn (hc_nn n))
        _ = C * Kj * c n := by ring
    -- Helper: B φ (-x) = - B φ x and B φ (x - y) = B φ x - B φ y
    have hB_subR : ∀ φ x y, B φ (x - y) = B φ x - B φ y := fun φ x y => by
      rw [sub_eq_add_neg, hB_addR, ← neg_one_smul ℝ y, hB_smulR]; ring
    have hB_zeroL : ∀ (φ : LcsDual S) x, φ.toLinear = 0 → B φ x = 0 := fun φ x h0 => by
      have := hB_smulL 0 φ x φ (by simp [h0])
      simpa using this
    have hB_finsetL : ∀ (N : ℕ) (w : ℕ → ℝ) (φN : LcsDual S) (u : E),
        φN.toLinear = ∑ n ∈ Finset.range N, w n • (t.phi n).toLinear →
        B φN u = ∑ n ∈ Finset.range N, w n * B (t.phi n) u := by
      intro N
      induction N with
      | zero =>
        intro w φN u hφN
        simp at hφN ⊢
        exact hB_zeroL φN u hφN
      | succ N ih =>
        intro w φN u hφN
        rw [Finset.sum_range_succ] at hφN ⊢
        -- Build φ_prev : LcsDual S with toLinear = ∑ n ∈ Finset.range N, w n • (t.phi n).toLinear
        let φ_prev : LcsDual S :=
          { toLinear := ∑ n ∈ Finset.range N, w n • (t.phi n).toLinear
            bound := ⟨i, ∑ n ∈ Finset.range N, |w n| * c n,
              Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hc_nn n)), fun y => by
                rw [LinearMap.sum_apply, Finset.sum_mul]
                calc
                  |∑ n ∈ Finset.range N, (w n • (t.phi n).toLinear) y|
                      ≤ ∑ n ∈ Finset.range N, |(w n • (t.phi n).toLinear) y| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ n ∈ Finset.range N, |w n| * c n * S.p i y := by
                      refine Finset.sum_le_sum (fun n _ => ?_)
                      rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
                      exact mul_le_mul_of_nonneg_left (hphi_bd n y) (abs_nonneg _)⟩ }
        let φ_last : LcsDual S :=
          { toLinear := w N • (t.phi N).toLinear
            bound := ⟨i, |w N| * c N, mul_nonneg (abs_nonneg _) (hc_nn N), fun y => by
              rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hphi_bd N y) (abs_nonneg _)⟩ }
        rw [hB_addL φ_prev φ_last u φN hφN, ih w φ_prev u rfl, hB_smulL (w N) (t.phi N) u φ_last rfl]
    -- Key step: for any α : LcsDual S and u : E, ∑' n, α.toLinear (t.vec n) * B (t.phi n) u = 0!
    have hkey : ∀ (α : LcsDual S) (u : E), ∑' n : ℕ, α.toLinear (t.vec n) * B (t.phi n) u = 0 := by
      intro α u
      rcases α.bound with ⟨iα, Cα, hCα_nn, hα_bd⟩
      rcases hp_bdd iα with ⟨Kα, hKα_nn, hKα⟩
      have hα_vec_bd : ∀ n, |α.toLinear (t.vec n)| ≤ Cα * Kα := fun n =>
        le_trans (hα_bd (t.vec n)) (mul_le_mul_of_nonneg_left (hKα n) hCα_nn)
      have hsum_αB : Summable (fun n => α.toLinear (t.vec n) * B (t.phi n) u) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hc_sum.mul_left (Cα * Kα * C * S.p j u))
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |α.toLinear (t.vec n)| * |B (t.phi n) u|
              ≤ (Cα * Kα) * (C * c n * S.p j u) :=
                mul_le_mul (hα_vec_bd n) (hBC (t.phi n) (c n) (hc_nn n) (hphi_bd n) u)
                  (abs_nonneg _) (mul_nonneg hCα_nn hKα_nn)
          _ = Cα * Kα * C * S.p j u * c n := by ring
      have htend_part : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, α.toLinear (t.vec n) * B (t.phi n) u)
          Filter.atTop (nhds (∑' n, α.toLinear (t.vec n) * B (t.phi n) u)) :=
        hsum_αB.hasSum.tendsto_sum_nat
      have htend_zero : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, α.toLinear (t.vec n) * B (t.phi n) u)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun N => (C * Cα * Kα * S.p j u) * ∑' n, c (n + N))
          (fun _ => norm_nonneg _) (fun N => ?_) ?_
        · let φN : LcsDual S :=
            { toLinear := ∑ n ∈ Finset.range N, α.toLinear (t.vec n) • (t.phi n).toLinear
              bound := ⟨i, ∑ n ∈ Finset.range N, |α.toLinear (t.vec n)| * c n,
                Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hc_nn n)), fun y => by
                  rw [LinearMap.sum_apply, Finset.sum_mul]
                  calc
                    |∑ n ∈ Finset.range N, (α.toLinear (t.vec n) • (t.phi n).toLinear) y|
                        ≤ ∑ n ∈ Finset.range N, |(α.toLinear (t.vec n) • (t.phi n).toLinear) y| := Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ n ∈ Finset.range N, |α.toLinear (t.vec n)| * c n * S.p i y := by
                        refine Finset.sum_le_sum (fun n _ => ?_)
                        rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
                        exact mul_le_mul_of_nonneg_left (hphi_bd n y) (abs_nonneg _)⟩ }
          rw [← hB_finsetL N (fun n => α.toLinear (t.vec n)) φN u rfl]
          -- Bound |φN.toLinear y| using the tail of the vanishing weak sum!
          have hφN_bd : ∀ y : E, |φN.toLinear y| ≤ (Cα * Kα * ∑' n, c (n + N)) * S.p i y := by
            intro y
            have hsum_wy : Summable (fun n => (t.phi n).toLinear y * α.toLinear (t.vec n)) := by
              refine Summable.of_norm ?_
              refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
                (hc_sum.mul_left (S.p i y * (Cα * Kα)))
              rw [Real.norm_eq_abs, abs_mul]
              calc
                |(t.phi n).toLinear y| * |α.toLinear (t.vec n)|
                    ≤ (c n * S.p i y) * (Cα * Kα) :=
                      mul_le_mul (hphi_bd n y) (hα_vec_bd n) (abs_nonneg _) (mul_nonneg (hc_nn n) (S.nonneg i y))
                _ = S.p i y * (Cα * Kα) * c n := by ring
            have hsplit := hsum_wy.sum_add_tsum_nat_add N
            rw [hweak α y] at hsplit
            have hφN_eq : φN.toLinear y = - ∑' n, (t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N)) := by
              have h1 : φN.toLinear y = ∑ n ∈ Finset.range N, (t.phi n).toLinear y * α.toLinear (t.vec n) := by
                dsimp only [φN]
                rw [LinearMap.sum_apply]
                refine Finset.sum_congr rfl (fun n _ => ?_)
                rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
              linarith
            rw [hφN_eq, abs_neg]
            have hsum_rhs : Summable (fun n => (Cα * Kα * S.p i y) * c (n + N)) :=
              (hc_sum.comp_injective (add_left_injective N)).mul_left _
            have hle_tail : ∀ n, ‖(t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N))‖ ≤
                (Cα * Kα * S.p i y) * c (n + N) := fun n => by
              rw [Real.norm_eq_abs, abs_mul]
              calc
                |(t.phi (n + N)).toLinear y| * |α.toLinear (t.vec (n + N))|
                    ≤ (c (n + N) * S.p i y) * (Cα * Kα) :=
                      mul_le_mul (hphi_bd (n + N) y) (hα_vec_bd (n + N)) (abs_nonneg _) (mul_nonneg (hc_nn _) (S.nonneg i y))
                _ = Cα * Kα * S.p i y * c (n + N) := by ring
            have hsum_tail_norm : Summable (fun n => ‖(t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N))‖) :=
              Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_tail hsum_rhs
            calc
              |∑' n, (t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N))|
                  = ‖∑' n, (t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N))‖ := rfl
              _ ≤ ∑' n, ‖(t.phi (n + N)).toLinear y * α.toLinear (t.vec (n + N))‖ :=
                  norm_tsum_le_tsum_norm hsum_tail_norm
              _ ≤ ∑' n, (Cα * Kα * S.p i y) * c (n + N) :=
                  hsum_tail_norm.tsum_le_tsum hle_tail hsum_rhs
              _ = (Cα * Kα * ∑' n, c (n + N)) * S.p i y := by rw [tsum_mul_left]; ring
          have hM_nn : 0 ≤ Cα * Kα * ∑' n, c (n + N) :=
            mul_nonneg (mul_nonneg hCα_nn hKα_nn) (tsum_nonneg fun _ => hc_nn _)
          calc
            ‖B φN u‖ = |B φN u| := rfl
            _ ≤ C * (Cα * Kα * ∑' n, c (n + N)) * S.p j u := hBC φN _ hM_nn hφN_bd u
            _ = (C * Cα * Kα * S.p j u) * ∑' n, c (n + N) := by ring
        · have htend := tendsto_sum_nat_add c
          simpa using htend.const_mul (C * Cα * Kα * S.p j u)
      exact tendsto_nhds_unique htend_part htend_zero
    -- Now use LcsHasApproxProp S to show |∑' n, B (t.phi n) (t.vec n)| = 0
    by_contra hne0
    have hpos_val : 0 < |∑' n, B (t.phi n) (t.vec n)| := abs_pos.mpr hne0
    let M := C * (∑' n, c n) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ C * (∑' n, c n) := mul_nonneg hC_nn (tsum_nonneg hc_nn)
      linarith
    let ε := |∑' n, B (t.phi n) (t.vec n)| / (2 * M)
    have hε_pos : 0 < ε := div_pos hpos_val (by linarith)
    rcases hAP t.vec t.vec_null j ε hε_pos with ⟨m, α, u, hF⟩
    let F : E → E := fun y => ∑ r : Fin m, (α r).toLinear y • u r
    have hBF_sum : Summable (fun n => B (t.phi n) (F (t.vec n))) := by
      have hterm : ∀ n, B (t.phi n) (F (t.vec n)) = ∑ r : Fin m, (α r).toLinear (t.vec n) * B (t.phi n) (u r) := by
        intro n
        dsimp only [F]
        have hsum_R : ∀ (s : Finset (Fin m)) (g : Fin m → E),
            B (t.phi n) (∑ r ∈ s, g r) = ∑ r ∈ s, B (t.phi n) (g r) := by
          intro s g
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have := hB_smulR (t.phi n) 0 0
            simpa using this
          | insert a s ha ih => simp [Finset.sum_insert ha, hB_addR, ih]
        rw [hsum_R]
        refine Finset.sum_congr rfl (fun r _ => hB_smulR _ _ _)
      simp_rw [hterm]
      refine summable_sum (fun r _ => ?_)
      rcases (α r).bound with ⟨iα, Cα, hCα_nn, hα_bd⟩
      rcases hp_bdd iα with ⟨Kα, hKα_nn, hKα⟩
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (hc_sum.mul_left (Cα * Kα * C * S.p j (u r)))
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |(α r).toLinear (t.vec n)| * |B (t.phi n) (u r)|
            ≤ (Cα * Kα) * (C * c n * S.p j (u r)) :=
              mul_le_mul (le_trans (hα_bd _) (mul_le_mul_of_nonneg_left (hKα n) hCα_nn))
                (hBC (t.phi n) (c n) (hc_nn n) (hphi_bd n) (u r)) (abs_nonneg _) (mul_nonneg hCα_nn hKα_nn)
        _ = Cα * Kα * C * S.p j (u r) * c n := by ring
    have hBF_zero : ∑' n, B (t.phi n) (F (t.vec n)) = 0 := by
      have hterm : ∀ n, B (t.phi n) (F (t.vec n)) = ∑ r : Fin m, (α r).toLinear (t.vec n) * B (t.phi n) (u r) := by
        intro n
        dsimp only [F]
        have hsum_R : ∀ (s : Finset (Fin m)) (g : Fin m → E),
            B (t.phi n) (∑ r ∈ s, g r) = ∑ r ∈ s, B (t.phi n) (g r) := by
          intro s g
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have := hB_smulR (t.phi n) 0 0
            simpa using this
          | insert a s ha ih => simp [Finset.sum_insert ha, hB_addR, ih]
        rw [hsum_R]
        refine Finset.sum_congr rfl (fun r _ => hB_smulR _ _ _)
      simp_rw [hterm]
      rw [Summable.tsum_finsetSum (fun r _ => by
        rcases (α r).bound with ⟨iα, Cα, hCα_nn, hα_bd⟩
        rcases hp_bdd iα with ⟨Kα, hKα_nn, hKα⟩
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
          (hc_sum.mul_left (Cα * Kα * C * S.p j (u r)))
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |(α r).toLinear (t.vec n)| * |B (t.phi n) (u r)|
              ≤ (Cα * Kα) * (C * c n * S.p j (u r)) :=
                mul_le_mul (le_trans (hα_bd _) (mul_le_mul_of_nonneg_left (hKα n) hCα_nn))
                  (hBC (t.phi n) (c n) (hc_nn n) (hphi_bd n) (u r)) (abs_nonneg _) (mul_nonneg hCα_nn hKα_nn)
          _ = Cα * Kα * C * S.p j (u r) * c n := by ring)]
      exact Finset.sum_eq_zero (fun r _ => hkey (α r) (u r))
    have hdiff_eq : ∑' n, B (t.phi n) (t.vec n) = ∑' n, B (t.phi n) (t.vec n - F (t.vec n)) := by
      have h1 : (∑' n, B (t.phi n) (t.vec n)) - (∑' n, B (t.phi n) (F (t.vec n))) =
          ∑' n, (B (t.phi n) (t.vec n) - B (t.phi n) (F (t.vec n))) :=
        (hB_sum.tsum_sub hBF_sum).symm
      rw [hBF_zero, sub_zero] at h1
      rw [h1]
      congr 1; funext n; rw [← hB_subR]
    have hbound : |∑' n, B (t.phi n) (t.vec n)| ≤ (C * ∑' n, c n) * ε := by
      rw [hdiff_eq]
      have hle_term : ∀ n, ‖B (t.phi n) (t.vec n - F (t.vec n))‖ ≤ (C * ε) * c n := by
        intro n
        have hp_rev : S.p j (t.vec n - F (t.vec n)) ≤ ε := by
          have hneg : t.vec n - F (t.vec n) = (-1 : ℝ) • (F (t.vec n) - t.vec n) := by
            rw [neg_one_smul, neg_sub]
          rw [hneg, S.smul]
          simpa using hF n
        calc
          |B (t.phi n) (t.vec n - F (t.vec n))| ≤ C * c n * S.p j (t.vec n - F (t.vec n)) :=
            hBC (t.phi n) (c n) (hc_nn n) (hphi_bd n) _
          _ ≤ C * c n * ε := mul_le_mul_of_nonneg_left hp_rev (mul_nonneg hC_nn (hc_nn n))
          _ = (C * ε) * c n := by ring
      have hsum_diff : Summable (fun n => ‖B (t.phi n) (t.vec n - F (t.vec n))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term (hc_sum.mul_left (C * ε))
      calc
        |∑' n, B (t.phi n) (t.vec n - F (t.vec n))| = ‖∑' n, B (t.phi n) (t.vec n - F (t.vec n))‖ := rfl
        _ ≤ ∑' n, ‖B (t.phi n) (t.vec n - F (t.vec n))‖ := norm_tsum_le_tsum_norm hsum_diff
        _ ≤ ∑' n, (C * ε) * c n := hsum_diff.tsum_le_tsum hle_term (hc_sum.mul_left (C * ε))
        _ = (C * ∑' n, c n) * ε := by rw [tsum_mul_left]; ring
    have hlt : (C * ∑' n, c n) * ε < |∑' n, B (t.phi n) (t.vec n)| := by
      dsimp only [ε]
      have h1 : C * ∑' n, c n < M := by dsimp only [M]; linarith
      have h2 : (C * ∑' n, c n) * (|∑' n, B (t.phi n) (t.vec n)| / (2 * M)) <
          M * (|∑' n, B (t.phi n) (t.vec n)| / (2 * M)) :=
        mul_lt_mul_of_pos_right h1 (div_pos hpos_val (by linarith))
      have h3 : M * (|∑' n, B (t.phi n) (t.vec n)| / (2 * M)) = |∑' n, B (t.phi n) (t.vec n)| / 2 := by
        field_simp
      linarith
    linarith
  refine ⟨hbilin, ?_⟩
  apply hbilin (fun φ x => φ.toLinear x)
  refine ⟨fun φ₁ φ₂ x φ₃ h => by dsimp only; rw [h]; rfl,
    fun c φ x φ' h => by dsimp only; rw [h]; rfl,
    fun φ x y => map_add φ.toLinear x y,
    fun φ c x => map_smul φ.toLinear c x,
    fun i => ⟨i, 1, zero_le_one, fun φ M _ hφ x => by rw [one_mul]; exact hφ x⟩⟩

/-! ### Part 4: Concrete Infinite-Dimensional Instantiation on `ℓ¹(ℕ, ℝ)` -/

private noncomputable def coordCLM (k : ℕ) : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) x k)

private lemma coordCLM_apply (k : ℕ) (x : lp (fun _ : ℕ => ℝ) 1) : coordCLM k x = x k := rfl

private lemma l1_inf_dim (n : ℕ) :
    ∃ v : Fin n → lp (fun _ : ℕ => ℝ) 1, LinearIndependent ℝ v := by
  refine ⟨fun i => lp.single 1 i.1 (1 : ℝ), ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi : (∑ j : Fin n, c j • lp.single (E := fun _ : ℕ => ℝ) 1 j.1 (1 : ℝ)) i.1 = 0 := by rw [hc]; rfl
  have heval : (∑ j : Fin n, c j • lp.single (E := fun _ : ℕ => ℝ) 1 j.1 (1 : ℝ)) i.1 =
      ∑ j : Fin n, c j * (lp.single (E := fun _ : ℕ => ℝ) 1 j.1 (1 : ℝ) i.1) := by
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → lp (fun _ : ℕ => ℝ) 1),
        (∑ j ∈ s, f j) i.1 = ∑ j ∈ s, f j i.1 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl
    rw [hsum]
    refine Finset.sum_congr rfl (fun j _ => rfl)
  rw [heval, Finset.sum_eq_single i] at hi
  · simpa [lp.single_apply] using hi
  · intro j _ hne
    have hne' : j.1 ≠ i.1 := fun h => hne (Fin.ext h)
    simp [lp.single_apply, hne']
  · intro hnot; exact (hnot (Finset.mem_univ i)).elim

private lemma l1_hasApproxProp : HasApproxProp (lp (fun _ : ℕ => ℝ) 1) := by
  -- For any m, define truncation operator P m : ℓ¹ →L[ℝ] ℓ¹
  let P : ℕ → (lp (fun _ : ℕ => ℝ) 1 →L[ℝ] lp (fun _ : ℕ => ℝ) 1) := fun m =>
    ∑ j : Fin m, (coordCLM j.1).smulRight (lp.single 1 j.1 (1 : ℝ))
  have hP_fr : ∀ m, IsFiniteRankOp (P m) := fun m =>
    ⟨m, fun j => coordCLM j.1, fun j => lp.single 1 j.1 (1 : ℝ), fun x => by
      dsimp only [P]
      rw [ContinuousLinearMap.sum_apply]
      rfl⟩
  have hP_apply : ∀ m (x : lp (fun _ : ℕ => ℝ) 1) (k : ℕ),
      (P m x) k = if k < m then x k else 0 := by
    intro m x k
    dsimp only [P]
    rw [ContinuousLinearMap.sum_apply]
    have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → lp (fun _ : ℕ => ℝ) 1),
        (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl
    rw [hsum]
    by_cases hk : k < m
    · rw [if_pos hk, Finset.sum_eq_single ⟨k, hk⟩]
      · simp [coordCLM_apply, lp.single_apply]
      · intro j _ hne
        have hne' : j.1 ≠ k := fun h => hne (Fin.ext h)
        simp [coordCLM_apply, lp.single_apply, hne']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [if_neg hk]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have hne' : j.1 ≠ k := by omega
      simp [coordCLM_apply, lp.single_apply, hne']
  have hP_norm_le : ∀ m (x : lp (fun _ : ℕ => ℝ) 1), ‖P m x - x‖ ≤ ‖x‖ := by
    intro m x
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
    have hsum_x : Summable (fun k : ℕ => ‖x k‖) := by
      have h := lp.memℓp x
      rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at h
      simpa using h
    have hle : ∀ k : ℕ, ‖(P m x - x) k‖ ≤ ‖x k‖ := by
      intro k
      change ‖(P m x) k - x k‖ ≤ ‖x k‖
      rw [hP_apply]
      split <;> simp
    have hsum_diff : Summable (fun k : ℕ => ‖(P m x - x) k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_x
    exact hsum_diff.tsum_le_tsum hle hsum_x
  have hP_tendsto : ∀ (x : lp (fun _ : ℕ => ℝ) 1),
      Filter.Tendsto (fun m => ‖P m x - x‖) Filter.atTop (nhds 0) := by
    intro x
    have hsum_x : Summable (fun k : ℕ => ‖x k‖) := by
      have h := lp.memℓp x
      rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ENNReal).toReal)] at h
      simpa using h
    have hnorm_eq : ∀ m, ‖P m x - x‖ = ∑' k : ℕ, ‖x (k + m)‖ := by
      intro m
      rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      have hsum_diff : Summable (fun k : ℕ => ‖(P m x - x) k‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsum_x
        change ‖(P m x) k - x k‖ ≤ ‖x k‖
        rw [hP_apply]; split <;> simp
      rw [← hsum_diff.sum_add_tsum_nat_add m]
      have hhead : ∑ k ∈ Finset.range m, ‖(P m x - x) k‖ = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        change ‖(P m x) k - x k‖ = 0
        rw [hP_apply, if_pos (Finset.mem_range.mp hk), sub_self, norm_zero]
      rw [hhead, zero_add]
      congr 1; funext k
      change ‖(P m x) (k + m) - x (k + m)‖ = ‖x (k + m)‖
      rw [hP_apply, if_neg (by omega), zero_sub, norm_neg]
    simp_rw [hnorm_eq]
    exact tendsto_sum_nat_add (fun k => ‖x k‖)
  intro x hx_null ε hε
  rcases (Metric.tendsto_atTop.mp (tendsto_zero_iff_norm_tendsto_zero.mp hx_null)) ε hε with ⟨N, hN⟩
  have hex_m : ∀ n : Fin N, ∃ m : ℕ, ∀ m' ≥ m, ‖P m' (x n.1) - x n.1‖ ≤ ε := by
    intro n
    rcases (Metric.tendsto_atTop.mp (hP_tendsto (x n.1))) ε hε with ⟨m, hm⟩
    refine ⟨m, fun m' hm' => ?_⟩
    have h1 := hm m' hm'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact le_of_lt h1
  choose m hm using hex_m
  let M := (Finset.univ : Finset (Fin N)).sup m
  refine ⟨P M, hP_fr M, fun n => ?_⟩
  by_cases hn : n < N
  · exact hm ⟨n, hn⟩ M (Finset.le_sup (f := m) (Finset.mem_univ _))
  · have h1 := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact le_trans (hP_norm_le M (x n)) (le_of_lt h1)

private lemma l1_nonzero_nuclear :
    ∃ t₀ : NuclearRep (lp (fun _ : ℕ => ℝ) 1),
      nuclearTrace t₀ = 1 ∧ ∃ y, nuclearOp t₀ y ≠ 0 := by
  let e₀ : lp (fun _ : ℕ => ℝ) 1 := lp.single 1 0 (1 : ℝ)
  let t₀ : NuclearRep (lp (fun _ : ℕ => ℝ) 1) :=
    { phi := fun n => if n = 0 then coordCLM 0 else 0
      vec := fun n => if n = 0 then e₀ else 0
      summable_norm := by
        refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
        simp only [Finset.mem_singleton] at hn
        simp [hn] }
  refine ⟨t₀, ?_, e₀, ?_⟩
  · unfold nuclearTrace
    rw [tsum_eq_single 0]
    · simp [t₀, coordCLM_apply, e₀, lp.single_apply]
    · intro n hn; simp [t₀, hn]
  · unfold nuclearOp
    rw [tsum_eq_single 0]
    · intro h0
      have h0' : (t₀.phi 0 e₀ • t₀.vec 0) 0 = 0 := by rw [h0]; rfl
      simp [t₀, coordCLM_apply, e₀, lp.single_apply] at h0'
    · intro n hn; simp [t₀, hn]

theorem OMA.solution : type_of% @OMA.S_mo_265130.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact algPsi_injective
  · intro E _ _ _
    refine ⟨nuclear_bounds, banach_ap_implies_injective, ?_⟩
    rintro ⟨t, hop, hnz⟩ hAP
    exact hnz (banach_ap_implies_injective hAP t hop).1
  · exact fun E _ _ S hAP t hweak => lcs_ap_implies_injective S hAP t hweak
  · exact ⟨l1_inf_dim, l1_hasApproxProp,
      banach_ap_implies_injective l1_hasApproxProp, l1_nonzero_nuclear⟩
