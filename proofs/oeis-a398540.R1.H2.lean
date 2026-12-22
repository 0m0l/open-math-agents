import OMAReductions.R_oeis_a398540_R1
import Mathlib

-- Credit: @minimumnz

noncomputable section


namespace A398540Wiener

open Filter Topology Finset

structure L1Seq where
  toLp : lp (fun _ : ℕ => ℂ) 1

namespace L1Seq

instance : CoeFun L1Seq (fun _ => ℕ → ℂ) where
  coe f := (f.toLp : ℕ → ℂ)

lemma ext {f g : L1Seq} (h : ∀ n, f n = g n) : f = g := by
  cases f with | mk a =>
  cases g with | mk b =>
  congr 1
  exact lp.ext (funext h)

lemma summable_norm (f : L1Seq) : Summable (fun n => ‖f n‖) := by
  have h := (lp.memℓp f.toLp).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa [ENNReal.toReal_one] using h

lemma summable (f : L1Seq) : Summable (fun n => f n) :=
  Summable.of_norm (summable_norm f)

instance : Zero L1Seq := ⟨⟨0⟩⟩
instance : Add L1Seq := ⟨fun f g => ⟨f.toLp + g.toLp⟩⟩
instance : Neg L1Seq := ⟨fun f => ⟨-f.toLp⟩⟩
instance : Sub L1Seq := ⟨fun f g => ⟨f.toLp - g.toLp⟩⟩
instance : SMul ℕ L1Seq := ⟨fun n f => ⟨n • f.toLp⟩⟩
instance : SMul ℤ L1Seq := ⟨fun n f => ⟨n • f.toLp⟩⟩
instance : SMul ℂ L1Seq := ⟨fun c f => ⟨c • f.toLp⟩⟩
instance : SMul ℝ L1Seq := ⟨fun c f => ⟨(c : ℂ) • f.toLp⟩⟩

@[simp] lemma zero_apply (n : ℕ) : (0 : L1Seq) n = 0 := rfl
@[simp] lemma add_apply (f g : L1Seq) (n : ℕ) : (f + g) n = f n + g n := rfl
@[simp] lemma neg_apply (f : L1Seq) (n : ℕ) : (-f) n = -f n := rfl
@[simp] lemma sub_apply (f g : L1Seq) (n : ℕ) : (f - g) n = f n - g n := rfl
@[simp] lemma smul_apply (c : ℂ) (f : L1Seq) (n : ℕ) : (c • f) n = c * f n := rfl

def toLpEquiv : L1Seq ≃+ lp (fun _ : ℕ => ℂ) 1 where
  toFun := L1Seq.toLp
  invFun := L1Seq.mk
  left_inv f := by cases f; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance : AddCommGroup L1Seq :=
  toLpEquiv.injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Norm L1Seq := ⟨fun f => ‖f.toLp‖⟩

lemma norm_def (f : L1Seq) : ‖f‖ = ‖f.toLp‖ := rfl

instance : MetricSpace L1Seq :=
  MetricSpace.induced L1Seq.toLp toLpEquiv.injective inferInstance

instance : NormedAddCommGroup L1Seq where
  dist_eq f g := dist_eq_norm_neg_add f.toLp g.toLp

lemma norm_eq_tsum (f : L1Seq) : ‖f‖ = ∑' n, ‖f n‖ := by
  rw [norm_def]
  have h := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal) f.toLp
  simpa using h

lemma toLp_isometry : Isometry L1Seq.toLp := fun _ _ => rfl

instance : CompleteSpace L1Seq :=
  (completeSpace_iff_isComplete_range toLp_isometry.isUniformInducing).mpr
    (by
      rw [show Set.range L1Seq.toLp = Set.univ from Set.eq_univ_of_forall fun x => ⟨⟨x⟩, rfl⟩]
      exact isComplete_univ)

instance : Module ℂ L1Seq where
  one_smul f := ext fun n => one_mul (f n)
  mul_smul a b f := ext fun n => mul_assoc a b (f n)
  smul_zero a := ext fun _ => mul_zero a
  smul_add a f g := ext fun n => mul_add a (f n) (g n)
  add_smul a b f := ext fun n => add_mul a b (f n)
  zero_smul _ := ext fun _ => zero_mul _

instance : NormedSpace ℂ L1Seq where
  norm_smul_le c f := norm_smul_le c f.toLp

def ofSummable (f : ℕ → ℂ) (hf : Summable (fun n => ‖f n‖)) : L1Seq :=
  ⟨⟨f, by
    change Memℓp f 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
    simpa [ENNReal.toReal_one] using hf⟩⟩

@[simp] lemma ofSummable_apply (f : ℕ → ℂ) (hf : Summable (fun n => ‖f n‖)) (n : ℕ) :
    ofSummable f hf n = f n := rfl

def cauchySeq (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

lemma cauchy_partial_le {f g : ℕ → ℂ} (N : ℕ) :
    ∑ n ∈ range N, ‖cauchySeq f g n‖ ≤
      (∑ i ∈ range N, ‖f i‖) * (∑ j ∈ range N, ‖g j‖) := by
  calc
    ∑ n ∈ range N, ‖cauchySeq f g n‖
      ≤ ∑ n ∈ range N, ∑ i ∈ range (n + 1), ‖f i‖ * ‖g (n - i)‖ := by
        refine sum_le_sum fun n _ => ?_
        exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by rw [norm_mul])
    _ = ∑ q ∈ (range N).sigma (fun n => range (n + 1)), ‖f q.2‖ * ‖g (q.1 - q.2)‖ := by
        rw [sum_sigma']
    _ = ∑ p ∈ (range N ×ˢ range N).filter (fun p => p.1 + p.2 < N), ‖f p.1‖ * ‖g p.2‖ := by
        symm
        refine sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_range] at hp
          simp only [mem_sigma, mem_range]
          exact ⟨hp.2, by omega⟩
        · intro p₁ _ p₂ _ h
          simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨h1, h2⟩
          have h2' : p₁.1 = p₂.1 := eq_of_heq h2
          ext <;> omega
        · intro q hq
          rcases q with ⟨n, i⟩
          simp only [mem_sigma, mem_range] at hq
          refine ⟨(i, n - i), ?_, ?_⟩
          · simp only [mem_filter, mem_product, mem_range]
            omega
          · exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro p _
          dsimp
          rw [Nat.add_sub_cancel_left]
    _ ≤ ∑ p ∈ range N ×ˢ range N, ‖f p.1‖ * ‖g p.2‖ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (∑ i ∈ range N, ‖f i‖) * (∑ j ∈ range N, ‖g j‖) := by
        rw [sum_mul_sum, ← sum_product']

lemma cauchy_summable (f g : L1Seq) :
    Summable (fun n => ‖cauchySeq f g n‖) ∧
      (∑' n, ‖cauchySeq f g n‖) ≤ ‖f‖ * ‖g‖ := by
  have hf := summable_norm f
  have hg := summable_norm g
  have hbound : ∀ N, ∑ n ∈ range N, ‖cauchySeq f g n‖ ≤ ‖f‖ * ‖g‖ := by
    intro N
    refine (cauchy_partial_le N).trans ?_
    rw [norm_eq_tsum f, norm_eq_tsum g]
    exact mul_le_mul (hf.sum_le_tsum (range N) fun _ _ => norm_nonneg _)
      (hg.sum_le_tsum (range N) fun _ _ => norm_nonneg _)
      (sum_nonneg fun _ _ => norm_nonneg _)
      (tsum_nonneg fun _ => norm_nonneg _)
  have hsum : Summable (fun n => ‖cauchySeq f g n‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbound⟩

instance : Mul L1Seq := ⟨fun f g => ofSummable (cauchySeq f g) (cauchy_summable f g).1⟩

@[simp] lemma mul_apply (f g : L1Seq) (n : ℕ) :
    (f * g) n = ∑ i ∈ range (n + 1), f i * g (n - i) := rfl

def single (k : ℕ) (c : ℂ) : L1Seq := ⟨lp.single 1 k c⟩

@[simp] lemma single_apply (k : ℕ) (c : ℂ) (n : ℕ) :
    single k c n = if n = k then c else 0 := by
  change (lp.single 1 k c : ℕ → ℂ) n = _
  rw [lp.coeFn_single]
  by_cases h : n = k <;> simp [h]

lemma norm_single (k : ℕ) (c : ℂ) : ‖single k c‖ = ‖c‖ := by
  rw [norm_eq_tsum, tsum_eq_single k]
  · simp [single_apply]
  · intro n hn; simp [single_apply, hn]

instance : One L1Seq := ⟨single 0 1⟩

lemma one_apply (n : ℕ) : (1 : L1Seq) n = if n = 0 then 1 else 0 :=
  single_apply 0 1 n

lemma cauchy_comm (f g : ℕ → ℂ) (n : ℕ) : cauchySeq f g n = cauchySeq g f n := by
  dsimp [cauchySeq]
  rw [← sum_range_reflect (fun i => f i * g (n - i)), Nat.succ_sub_one]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show n - (n - i) = i by omega, mul_comm]

lemma cauchy_assoc (f g h : ℕ → ℂ) (n : ℕ) :
    cauchySeq (cauchySeq f g) h n = cauchySeq f (cauchySeq g h) n := by
  dsimp [cauchySeq]
  simp_rw [sum_mul, mul_sum, mul_assoc]
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨a, b⟩
    simp only [mem_sigma, mem_range] at hx ⊢
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases x₁ with ⟨a₁, b₁⟩
    rcases x₂ with ⟨a₂, b₂⟩
    simp only [mem_sigma, mem_range] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨h1, h2⟩
    have h2' : a₁ - b₁ = a₂ - b₂ := eq_of_heq h2
    subst h1
    congr
    omega
  · intro y hy
    rcases y with ⟨u, v⟩
    simp only [mem_sigma, mem_range] at hy
    refine ⟨⟨u + v, u⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · simp
  · intro x hx
    rcases x with ⟨a, b⟩
    simp only [mem_sigma, mem_range] at hx
    dsimp
    have hsub : n - b - (a - b) = n - a := by omega
    rw [hsub]

instance : CommRing L1Seq where
  mul_assoc f g h := ext fun n => cauchy_assoc f g h n
  one_mul f := ext fun n => by
    rw [mul_apply, sum_eq_single 0]
    · simp [one_apply]
    · intro i _ hi; simp [one_apply, hi]
    · intro h; exact (h (mem_range.mpr (Nat.zero_lt_succ n))).elim
  mul_one f := ext fun n => by
    rw [mul_apply, sum_eq_single n]
    · simp [one_apply]
    · intro i hi hne
      have : n - i ≠ 0 := by rw [mem_range] at hi; omega
      simp [one_apply, this]
    · intro h; exact (h (mem_range.mpr (Nat.lt_succ_self n))).elim
  zero_mul f := ext fun n => by simp [mul_apply]
  mul_zero f := ext fun n => by simp [mul_apply]
  left_distrib f g h := ext fun n => by
    simp only [mul_apply, add_apply, mul_add, sum_add_distrib]
  right_distrib f g h := ext fun n => by
    simp only [mul_apply, add_apply, add_mul, sum_add_distrib]
  mul_comm f g := ext fun n => cauchy_comm f g n

instance : NormedCommRing L1Seq where
  dist_eq f g := dist_eq_norm_neg_add f.toLp g.toLp
  norm_mul_le f g := by
    rw [norm_eq_tsum (f * g)]
    exact (cauchy_summable f g).2
  mul_comm := mul_comm

instance : NormOneClass L1Seq where
  norm_one := by
    change ‖single 0 1‖ = 1
    simpa using norm_single 0 (1 : ℂ)

instance : Algebra ℂ L1Seq :=
  Algebra.ofModule
    (fun c f g => ext fun n => by
      simp only [smul_apply, mul_apply, mul_sum]
      exact sum_congr rfl fun _ _ => by ring)
    (fun c f g => ext fun n => by
      simp only [smul_apply, mul_apply, mul_sum]
      exact sum_congr rfl fun _ _ => by ring)

instance : NormedAlgebra ℂ L1Seq where
  norm_smul_le c f := norm_smul_le c f.toLp

lemma single_one_pow (k : ℕ) : (single 1 1) ^ k = single k 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    refine ext fun n => ?_
    rw [mul_apply, single_apply]
    by_cases hn : n = k + 1
    · subst hn
      rw [if_pos rfl, sum_eq_single k]
      · simp [single_apply]
      · intro i _ hne
        simp [single_apply, hne]
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · rw [if_neg hn]
      refine sum_eq_zero fun i hi => ?_
      by_cases hik : i = k
      · subst hik
        have hne1 : n - i ≠ 1 := by rw [mem_range] at hi; omega
        simp [single_apply, hne1]
      · simp [single_apply, hik]

lemma smul_single (c : ℂ) (k : ℕ) : c • single k 1 = single k c :=
  ext fun n => by simp [single_apply]

lemma tendsto_partial_sums (f : L1Seq) :
    Tendsto (fun N => ∑ k ∈ range N, (f k) • (single 1 1) ^ k) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf := summable_norm f
  have htail : Tendsto (fun N => ∑' k, ‖f (k + N)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun k => ‖f k‖)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail) ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  let S : L1Seq := ∑ k ∈ range N, (f k) • (single 1 1) ^ k
  have hS_apply : ∀ n, S n = if n < N then f n else 0 := by
    intro n
    dsimp [S]
    have hsum_apply : ∀ (s : Finset ℕ) (g : ℕ → L1Seq), (∑ k ∈ s, g k) n = ∑ k ∈ s, g k n := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => simp [sum_insert ha, ih]
    rw [hsum_apply]
    simp_rw [single_one_pow, smul_single, single_apply]
    by_cases hn : n < N
    · rw [if_pos hn, sum_eq_single n]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact (h (mem_range.mpr hn)).elim
    · rw [if_neg hn]
      refine sum_eq_zero fun k hk => ?_
      rw [mem_range] at hk
      have : n ≠ k := by omega
      simp [this]
  have hdiff : ∀ n, ‖(S - f) n‖ = if n < N then 0 else ‖f n‖ := by
    intro n
    have hval : (S - f) n = S n - f n := rfl
    rw [hval, hS_apply]
    by_cases h : n < N
    · rw [if_pos h, if_pos h, sub_self, norm_zero]
    · rw [if_neg h, if_neg h, zero_sub, norm_neg]
  rw [norm_eq_tsum, show (fun n => ‖(S - f) n‖) = (fun n => if n < N then 0 else ‖f n‖) from funext hdiff]
  have hsub : Summable (fun n => if n < N then (0 : ℝ) else ‖f n‖) :=
    hf.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> [exact norm_nonneg (f n); exact le_rfl])
  have hshift := hsub.sum_add_tsum_nat_add N
  have hzero : ∑ i ∈ range N, (if i < N then (0 : ℝ) else ‖f i‖) = 0 :=
    sum_eq_zero fun i hi => if_pos (mem_range.mp hi)
  have hge : ∀ k, (if k + N < N then (0 : ℝ) else ‖f (k + N)‖) = ‖f (k + N)‖ :=
    fun k => if_neg (by omega)
  rw [← hshift, hzero, zero_add]
  simp_rw [hge]
  have hN' := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at hN'
  exact hN'

def evalDisk (z : ℂ) (f : L1Seq) : ℂ := ∑' n, f n * z ^ n

lemma summable_evalDisk (f : L1Seq) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable (fun n => f n * z ^ n) := by
  refine Summable.of_norm ?_
  refine (summable_norm f).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

lemma character_eq_evalDisk (φ : WeakDual.characterSpace ℂ L1Seq) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ f : L1Seq, φ f = evalDisk z f := by
  let z := φ (single 1 1)
  have hz : ‖z‖ ≤ 1 := by
    have h1 := AlgHom.norm_apply_le_self (WeakDual.CharacterSpace.toAlgHom φ) (single 1 1)
    have h2 : ‖single 1 1‖ = 1 := by simpa using norm_single 1 (1 : ℂ)
    simpa [z, h2] using h1
  refine ⟨z, hz, fun f => ?_⟩
  have hcont : Tendsto (fun N => φ (∑ k ∈ range N, (f k) • (single 1 1) ^ k)) atTop (𝓝 (φ f)) :=
    (WeakDual.CharacterSpace.toCLM φ).continuous.tendsto f |>.comp (tendsto_partial_sums f)
  have heq : ∀ N, φ (∑ k ∈ range N, (f k) • (single 1 1) ^ k) = ∑ k ∈ range N, f k * z ^ k := by
    intro N
    change (WeakDual.CharacterSpace.toAlgHom φ) _ = _
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, map_pow, smul_eq_mul]
    rfl
  simp_rw [heq] at hcont
  have hsum : Tendsto (fun N => ∑ k ∈ range N, f k * z ^ k) atTop (𝓝 (evalDisk z f)) :=
    (summable_evalDisk f hz).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hcont hsum

theorem wiener_holomorphic (h : L1Seq) (hnz : ∀ z : ℂ, ‖z‖ ≤ 1 → evalDisk z h ≠ 0) :
    ∃ g : L1Seq, h * g = 1 := by
  have hu : IsUnit h := by
    by_contra hnu
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
    obtain ⟨z, hz, heval⟩ := character_eq_evalDisk φ
    rw [heval h] at hφ
    exact hnz z hz hφ
  rcases isUnit_iff_exists_inv.mp hu with ⟨g, hg⟩
  exact ⟨g, hg⟩

end L1Seq

theorem conv_tendsto_zero {g u : ℕ → ℂ} (hg : Summable (fun n => ‖g n‖))
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ range (n + 1), g i * u (n - i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbu : Bornology.IsBounded (Set.range u) :=
    Metric.isBounded_range_of_tendsto u hu
  obtain ⟨M, hM⟩ := hbu.exists_pos_norm_le
  have hMpos : 0 < M := hM.1
  have hMu : ∀ k, ‖u k‖ ≤ M := fun k => hM.2 (u k) ⟨k, rfl⟩
  have htail : Tendsto (fun K => ∑' i, ‖g (i + K)‖) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun i => ‖g i‖)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail) (ε / (2 * M)) (by positivity)
  have hK' := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] at hK'
  let G : ℝ := (∑' i, ‖g i‖) + 1
  have hGpos : 0 < G := by
    have : 0 ≤ ∑' i, ‖g i‖ := tsum_nonneg fun _ => norm_nonneg _
    dsimp [G]; linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hu) (ε / (2 * G)) (by positivity)
  refine ⟨K + N₀, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hsplit : range (n + 1) = range K ∪ Ico K (n + 1) := by
    ext i
    simp only [mem_range, mem_union, mem_Ico]
    omega
  rw [hsplit, sum_union (disjoint_left.mpr fun i h1 h2 => by
    simp only [mem_range, mem_Ico] at h1 h2; omega)]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have h1 : ‖∑ i ∈ range K, g i * u (n - i)‖ ≤ (∑ i ∈ range K, ‖g i‖) * (ε / (2 * G)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [mem_range] at hi
    have hni : N₀ ≤ n - i := by omega
    simpa using (hN₀ (n - i) hni).le
  have h1' : (∑ i ∈ range K, ‖g i‖) * (ε / (2 * G)) < ε / 2 := by
    have hle : ∑ i ∈ range K, ‖g i‖ < G := by
      have := hg.sum_le_tsum (range K) fun _ _ => norm_nonneg _
      dsimp [G]; linarith
    calc
      (∑ i ∈ range K, ‖g i‖) * (ε / (2 * G)) < G * (ε / (2 * G)) :=
        mul_lt_mul_of_pos_right hle (by positivity)
      _ = ε / 2 := by field_simp [hGpos.ne']
  have h2 : ‖∑ i ∈ Ico K (n + 1), g i * u (n - i)‖ ≤ (∑' j, ‖g (j + K)‖) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ i ∈ Ico K (n + 1), ‖g i * u (n - i)‖
        ≤ ∑ i ∈ Ico K (n + 1), ‖g i‖ * M :=
          sum_le_sum fun i _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMu _) (norm_nonneg _)
      _ = (∑ j ∈ range (n + 1 - K), ‖g (j + K)‖) * M := by
          rw [← sum_mul, sum_Ico_eq_sum_range]
          congr 1
          exact sum_congr rfl fun j _ => by rw [add_comm K j]
      _ ≤ (∑' j, ‖g (j + K)‖) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hMpos.le
          exact (hg.comp_injective (add_left_injective K)).sum_le_tsum _ fun _ _ => norm_nonneg _
  have h2' : (∑' j, ‖g (j + K)‖) * M < ε / 2 := by
    calc
      (∑' j, ‖g (j + K)‖) * M < (ε / (2 * M)) * M :=
        mul_lt_mul_of_pos_right hK' hMpos
      _ = ε / 2 := by field_simp [hMpos.ne']
  linarith

end A398540Wiener

namespace A398540Mod2

open Filter Topology Finset

lemma mvt_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Set.Icc a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hle t (interior_subset ht))
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab

-- 1. Universal power series term-by-term differentiation on {z : ℂ | ‖z‖ < 1} and (-1, 1)

lemma linear_pow_le {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * r ^ n ≤ δ⁻¹ * (r + δ) ^ (n + 1) := by
  have hmem : n ∈ range (n + 2) := mem_range.mpr (by omega)
  have hle : r ^ n * δ ^ (n + 1 - n) * ((n + 1).choose n : ℝ) ≤
      ∑ k ∈ range (n + 2), r ^ k * δ ^ (n + 1 - k) * ((n + 1).choose k : ℝ) :=
    single_le_sum (f := fun k => r ^ k * δ ^ (n + 1 - k) * ((n + 1).choose k : ℝ))
      (fun _ _ => by positivity) hmem
  rw [← add_pow, show n + 1 - n = 1 by omega, pow_one, Nat.choose_succ_self_right] at hle
  rw [le_inv_mul_iff₀ hδ]
  nlinarith

lemma quad_pow_le {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (m : ℕ) :
    (((m + 2).choose 2 : ℕ) : ℝ) * r ^ m ≤ (δ ^ 2)⁻¹ * (r + δ) ^ (m + 2) := by
  have hmem : m ∈ range (m + 3) := mem_range.mpr (by omega)
  have hle : r ^ m * δ ^ (m + 2 - m) * ((m + 2).choose m : ℝ) ≤
      ∑ k ∈ range (m + 3), r ^ k * δ ^ (m + 2 - k) * ((m + 2).choose k : ℝ) :=
    single_le_sum (f := fun k => r ^ k * δ ^ (m + 2 - k) * ((m + 2).choose k : ℝ))
      (fun _ _ => by positivity) hmem
  have hsymm : (m + 2).choose m = (m + 2).choose 2 := by
    simpa [show m + 2 - m = 2 by omega] using (Nat.choose_symm (by omega : m ≤ m + 2)).symm
  rw [← add_pow, show m + 2 - m = 2 by omega, hsymm] at hle
  rw [le_inv_mul_iff₀ (pow_pos hδ 2)]
  nlinarith

lemma summable_deriv_series {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => ((n + 1 : ℕ) : ℝ) * ‖u (n + 1)‖ * r ^ n) := by
  let δ := (1 - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ1 : r + δ < 1 := by dsimp [δ]; linarith
  have hsum : Summable (fun n => ‖u (n + 1)‖ * (r + δ) ^ (n + 1)) :=
    (hu (r + δ) (by linarith) hρ1).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hsum.mul_left δ⁻¹)
  have hb := linear_pow_le hr0 hδ n
  calc
    ((n + 1 : ℕ) : ℝ) * ‖u (n + 1)‖ * r ^ n
      = ‖u (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
    _ ≤ ‖u (n + 1)‖ * (δ⁻¹ * (r + δ) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = δ⁻¹ * (‖u (n + 1)‖ * (r + δ) ^ (n + 1)) := by ring

lemma summable_quad_series {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun m => ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) := by
  let δ := (1 - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ' : ρ + δ < 1 := by dsimp [δ]; linarith
  have hsum : Summable (fun m => ‖u (m + 2)‖ * (ρ + δ) ^ (m + 2)) :=
    (hu (ρ + δ) (by linarith) hρ').comp_injective (fun a b h => by omega)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hsum.mul_left (δ ^ 2)⁻¹)
  have hb := quad_pow_le hρ0 hδ m
  calc
    ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m
      = ‖u (m + 2)‖ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) := by ring
    _ ≤ ‖u (m + 2)‖ * ((δ ^ 2)⁻¹ * (ρ + δ) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (δ ^ 2)⁻¹ * (‖u (m + 2)‖ * (ρ + δ) ^ (m + 2)) := by ring

lemma pow_taylor_rem_bound {z w : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (m : ℕ) :
    ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖ ≤
      (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans hz
  induction m with
  | zero =>
    have hid : w ^ 2 - z ^ 2 - ((2 : ℕ) : ℂ) * z ^ 1 * (w - z) = (w - z) ^ 2 := by
      push_cast; ring
    rw [hid, norm_pow, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, one_mul]
  | succ m ih =>
    have hid : w ^ (m + 3) - z ^ (m + 3) - ((m + 3 : ℕ) : ℂ) * z ^ (m + 2) * (w - z) =
        w * (w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)) +
        ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z) ^ 2 := by
      push_cast; ring
    have hch : (((m + 3).choose 2 : ℕ) : ℝ) = (((m + 2).choose 2 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) := by
      rw [show m + 3 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have h1 : ‖w‖ * ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖ ≤
        ρ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) :=
      mul_le_mul hw ih (norm_nonneg _) hρ
    have h2 : ((m + 2 : ℕ) : ℝ) * ‖z‖ ^ (m + 1) * ‖w - z‖ ^ 2 ≤
        ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := by
      gcongr
    calc
      _ ≤ ρ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) +
            ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := add_le_add h1 h2
      _ = (((m + 3).choose 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := by
          rw [hch, pow_succ]; ring

theorem hasDerivAt_powerSeries_complex {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => ∑' n, u n * w ^ n)
      (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) z := by
  let ρ := (1 + ‖z‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hQ := summable_quad_series hu hρ0 hρ1
  let M := ∑' m, ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    ((Asymptotics.isLittleO_pow_sub_sub z (by decide : 1 < 2)).mono le_rfl)
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, Metric.eventually_nhds_iff.mpr ⟨ρ - ‖z‖, by linarith, fun w hw => ?_⟩⟩
  have hwρ : ‖w‖ ≤ ρ := by
    have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    rw [dist_eq_norm] at hw
    linarith
  have hsum_w : Summable (fun n => u n * w ^ n) := by
    refine Summable.of_norm ((hu ρ hρ0 hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwρ n) (norm_nonneg _)
  have hsum_z : Summable (fun n => u n * z ^ n) := by
    refine Summable.of_norm ((hu ρ hρ0 hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ.le n) (norm_nonneg _)
  have hsum_d : Summable (fun n => ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) := by
    refine Summable.of_norm ((summable_deriv_series hu hρ0 hρ1).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ.le n) (by positivity)
  have hsum_d' : Summable (fun n => (((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z)) :=
    hsum_d.mul_right (w - z)
  have hshift_w := hsum_w.sum_add_tsum_nat_add 2
  have hshift_z := hsum_z.sum_add_tsum_nat_add 2
  have hshift_d := hsum_d'.sum_add_tsum_nat_add 1
  have hd_mul : (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z) =
      ∑' n, (((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z) := (hsum_d.tsum_mul_right (w - z)).symm
  let rem (m : ℕ) : ℂ :=
    u (m + 2) * (w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z))
  have hrem_eq : (∑' n, u n * w ^ n) - (∑' n, u n * z ^ n) -
      (w - z) • (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) = ∑' m, rem m := by
    rw [smul_eq_mul, mul_comm (w - z), hd_mul, ← hshift_w, ← hshift_z, ← hshift_d]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
      Nat.cast_one, one_mul]
    have h1 := (hsum_w.comp_injective (add_left_injective 2)).tsum_sub
      (hsum_z.comp_injective (add_left_injective 2))
    have h2 := ((hsum_w.comp_injective (add_left_injective 2)).sub
      (hsum_z.comp_injective (add_left_injective 2))).tsum_sub
      (hsum_d'.comp_injective (add_left_injective 1))
    dsimp only [Function.comp_def] at h1 h2
    have hfun : (fun m => u (m + 2) * w ^ (m + 2) - u (m + 2) * z ^ (m + 2) -
        (((m + 1 + 1 : ℕ) : ℂ) * u (m + 1 + 1) * z ^ (m + 1)) * (w - z)) = rem := by
      ext m; dsimp [rem]; push_cast; ring
    rw [← hfun, h2, h1]
    ring
  rw [hrem_eq, norm_pow, norm_norm]
  have hrem_norm : ∀ m, ‖rem m‖ ≤
      (‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) * ‖w - z‖ ^ 2 := by
    intro m
    dsimp [rem]
    rw [norm_mul]
    calc
      ‖u (m + 2)‖ * ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖
        ≤ ‖u (m + 2)‖ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_taylor_rem_bound hzρ.le hwρ m) (norm_nonneg _)
      _ = _ := by ring
  have hrem_sum : Summable (fun m => ‖rem m‖) :=
    (hQ.mul_right (‖w - z‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hrem_norm
  calc
    ‖∑' m, rem m‖ ≤ ∑' m, ‖rem m‖ := norm_tsum_le_tsum_norm hrem_sum
    _ ≤ ∑' m, (‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) * ‖w - z‖ ^ 2 :=
        hrem_sum.tsum_le_tsum hrem_norm (hQ.mul_right (‖w - z‖ ^ 2))
    _ = M * ‖w - z‖ ^ 2 := hQ.tsum_mul_right _

theorem hasDerivAt_powerSeries_real {u : ℕ → ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |u n| * r ^ n))
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => ∑' n, u n * t ^ n)
      (∑' n, ((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n) x := by
  have huC : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖(u n : ℂ)‖ * r ^ n) := by
    intro r hr0 hr1
    simpa [Complex.norm_real, Real.norm_eq_abs] using hu r hr0 hr1
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hdC := hasDerivAt_powerSeries_complex huC hxC
  have hcomp : HasDerivAt (fun t : ℝ => ∑' n, (u n : ℂ) * (t : ℂ) ^ n)
      ((∑' n, ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) * 1) x :=
    hdC.comp x Complex.ofRealCLM.hasDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  have hfun : (Complex.reCLM ∘ fun t : ℝ => ∑' n, (u n : ℂ) * (t : ℂ) ^ n) =
      fun t : ℝ => ∑' n, u n * t ^ n := by
    ext t
    dsimp
    have : (fun n => (u n : ℂ) * (t : ℂ) ^ n) = fun n => ((u n * t ^ n : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [this, ← Complex.ofReal_tsum]
    rfl
  have hval : Complex.reCLM ((∑' n, ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) * 1) =
      ∑' n, ((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n := by
    rw [mul_one]
    have : (fun n => ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) =
        fun n => ((((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [this, ← Complex.ofReal_tsum]
    rfl
  rwa [hfun, hval] at hre

-- 2. Geometric envelope, radius R, and normalized recurrence a_n

lemma v_envelope {v : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hv0 : 0 < v 0)
    (hK : ∀ i j, c ≤ K i j ∧ K i j ≤ 1)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * v (m + 1) =
      ∑ i ∈ range (m + 1), K i (m - i) * v i * v (m - i)) :
    ∀ n : ℕ, c ^ n * (v 0) ^ (n + 1) ≤ v n ∧ v n ≤ (v 0) ^ (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · simp
    · have hpos : ∀ i ≤ m, 0 ≤ v i := fun i hi =>
        (mul_nonneg (pow_nonneg hc.le i) (pow_nonneg hv0.le (i + 1))).trans (ih i (by omega)).1
      have hlo : ∑ i ∈ range (m + 1), c ^ (m + 1) * (v 0) ^ (m + 2) ≤
          ∑ i ∈ range (m + 1), K i (m - i) * v i * v (m - i) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have hi1 := (ih i (by omega)).1
        have hi2 := (ih (m - i) (by omega)).1
        have hKi := (hK i (m - i)).1
        calc
          c ^ (m + 1) * (v 0) ^ (m + 2)
            = c * (c ^ i * (v 0) ^ (i + 1)) * (c ^ (m - i) * (v 0) ^ (m - i + 1)) := by
                have h1 : m + 1 = 1 + i + (m - i) := by omega
                have h2 : m + 2 = (i + 1) + (m - i + 1) := by omega
                rw [h1, h2, pow_add, pow_add, pow_add, pow_one]
                ring
          _ ≤ K i (m - i) * v i * v (m - i) := by
                have hmul1 : c * (c ^ i * (v 0) ^ (i + 1)) ≤ K i (m - i) * v i :=
                  mul_le_mul hKi hi1 (by positivity) (hc.le.trans hKi)
                exact mul_le_mul hmul1 hi2 (by positivity)
                  (mul_nonneg (hc.le.trans hKi) (hpos i (by omega)))
      have hhi : ∑ i ∈ range (m + 1), K i (m - i) * v i * v (m - i) ≤
          ∑ i ∈ range (m + 1), (v 0) ^ (m + 2) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have hi1 := (ih i (by omega)).2
        have hi2 := (ih (m - i) (by omega)).2
        have hKi := (hK i (m - i)).2
        calc
          K i (m - i) * v i * v (m - i)
            ≤ 1 * (v 0) ^ (i + 1) * (v 0) ^ (m - i + 1) := by
                have hm1 : K i (m - i) * v i ≤ 1 * (v 0) ^ (i + 1) :=
                  mul_le_mul hKi hi1 (hpos i (by omega)) zero_le_one
                exact mul_le_mul hm1 hi2 (hpos (m - i) (by omega)) (by positivity)
          _ = (v 0) ^ (m + 2) := by
                rw [one_mul, ← pow_add]
                congr 1; omega
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hlo hhi
      rw [← hrec m] at hlo hhi
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      exact ⟨le_of_mul_le_mul_left hlo hm1, le_of_mul_le_mul_left hhi hm1⟩

def ConvSet (v : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ Summable (fun n => v n * x ^ n)}

lemma exists_normalized_radius {v : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hv0 : 0 < v 0)
    (hK : ∀ i j, c ≤ K i j ∧ K i j ≤ 1)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * v (m + 1) =
      ∑ i ∈ range (m + 1), K i (m - i) * v i * v (m - i)) :
    ∃ R : ℝ, 0 < R ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => (R ^ (n + 1) * v n) * r ^ n)) ∧
      (∀ s : ℝ, 1 < s → ¬ Summable (fun n => (R ^ (n + 1) * v n) * s ^ n)) := by
  have henv := v_envelope hc hv0 hK hrec
  have hvpos : ∀ n, 0 < v n := fun n => lt_of_lt_of_le (by positivity) (henv n).1
  let S := ConvSet v
  have hx0_mem : (2 * v 0)⁻¹ ∈ S := by
    refine ⟨by positivity, ?_⟩
    have hg : Summable (fun n : ℕ => v 0 * ((2 : ℝ)⁻¹) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (v 0)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hvpos n).le (by positivity)) (fun n => ?_) hg
    calc
      v n * ((2 * v 0)⁻¹) ^ n ≤ (v 0) ^ (n + 1) * ((2 * v 0)⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right (henv n).2 (by positivity)
      _ = v 0 * (v 0 * (2 * v 0)⁻¹) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow]
      _ = v 0 * ((2 : ℝ)⁻¹) ^ n := by
        congr 2
        field_simp [hv0.ne']
  have hS_ne : S.Nonempty := ⟨(2 * v 0)⁻¹, hx0_mem⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(c * v 0)⁻¹, fun x hx => ?_⟩
    by_contra! hgt
    have hcx : 1 ≤ c * v 0 * x := by
      have hpos : 0 < c * v 0 := mul_pos hc hv0
      rw [inv_lt_iff_one_lt_mul₀' hpos] at hgt
      linarith
    have hge : ∀ n, v 0 ≤ v n * x ^ n := by
      intro n
      calc
        v 0 = v 0 * 1 ^ n := by simp
        _ ≤ v 0 * (c * v 0 * x) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hcx n) hv0.le
        _ = (c ^ n * (v 0) ^ (n + 1)) * x ^ n := by
          rw [pow_succ', mul_pow, mul_pow]
          ring
        _ ≤ v n * x ^ n := mul_le_mul_of_nonneg_right (henv n).1 (pow_nonneg hx.1 n)
    have ht := hx.2.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (v 0 / 2) (by positivity)
    have hN' := hN N le_rfl
    have hvn_nonneg : 0 ≤ v N * x ^ N := hv0.le.trans (hge N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hvn_nonneg] at hN'
    linarith [hge N]
  let R := sSup S
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_csSup hS_bdd hx0_mem)
  refine ⟨R, hR_pos, ?_, ?_⟩
  · intro r hr0 hr1
    have hlt : r * R < R := by nlinarith
    obtain ⟨x, hxS, hrx⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    have hsum : Summable (fun n => R * (v n * x ^ n)) := hxS.2.mul_left R
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (pow_nonneg hR_pos.le _) (hvpos n).le) (pow_nonneg hr0 n))
      (fun n => ?_) hsum
    calc
      (R ^ (n + 1) * v n) * r ^ n = R * (v n * (r * R) ^ n) := by
        rw [pow_succ', mul_pow]; ring
      _ ≤ R * (v n * x ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ hR_pos.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrx.le n) (hvpos n).le
  · intro s hs hsum
    have hmem : s * R ∈ S := by
      refine ⟨by positivity, ?_⟩
      have h1 := hsum.mul_left R⁻¹
      refine h1.congr fun n => ?_
      rw [pow_succ', mul_pow]
      field_simp [hR_pos.ne']
    have hle : s * R ≤ R := le_csSup hS_bdd hmem
    nlinarith

-- 3. Vandermonde binomial lower bound A(r) >= (1 - r)⁻¹ on [0, 1)

lemma shifted_coeff_summable {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n => (n.choose k : ℝ) * a n * r ^ (n - k)) := by
  let δ := (1 - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ1 : r + δ < 1 := by dsimp [δ]; linarith
  have hg : Summable (fun n => (δ ^ k)⁻¹ * (a n * (r + δ) ^ n)) :=
    (hsum (r + δ) (by linarith) hρ1).mul_left (δ ^ k)⁻¹
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha n)) (pow_nonneg hr0 _))
    (fun n => ?_) hg
  by_cases hnk : k ≤ n
  · have hmem : n - k ∈ range (n + 1) := mem_range.mpr (by omega)
    have hle : r ^ (n - k) * δ ^ (n - (n - k)) * (n.choose (n - k) : ℝ) ≤
        ∑ j ∈ range (n + 1), r ^ j * δ ^ (n - j) * (n.choose j : ℝ) :=
      single_le_sum (f := fun j => r ^ j * δ ^ (n - j) * (n.choose j : ℝ))
        (fun _ _ => by positivity) hmem
    have hch : n.choose (n - k) = n.choose k := Nat.choose_symm hnk
    rw [← add_pow, show n - (n - k) = k by omega, hch] at hle
    have hle' : (n.choose k : ℝ) * r ^ (n - k) ≤ (δ ^ k)⁻¹ * (r + δ) ^ n := by
      rw [le_inv_mul_iff₀ (pow_pos hδ k)]
      nlinarith
    calc
      (n.choose k : ℝ) * a n * r ^ (n - k) = a n * ((n.choose k : ℝ) * r ^ (n - k)) := by ring
      _ ≤ a n * ((δ ^ k)⁻¹ * (r + δ) ^ n) := mul_le_mul_of_nonneg_left hle' (ha n)
      _ = (δ ^ k)⁻¹ * (a n * (r + δ) ^ n) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le k))
      (mul_nonneg (ha n) (pow_nonneg (by linarith) n))

lemma vandermonde_divergence_bound {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (hnot : ∀ s : ℝ, 1 < s → ¬ Summable (fun n => a n * s ^ n))
    (hrec_le : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) ≤ ∑ i ∈ range (m + 1), a i * a (m - i))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r)⁻¹ ≤ ∑' n, a n * r ^ n := by
  have ha0 : ∀ n, 0 ≤ a n := fun n => (ha n).le
  let f (k n : ℕ) : ℝ := (n.choose k : ℝ) * a n * r ^ (n - k)
  have hf_nn : ∀ k n, 0 ≤ f k n := fun k n =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha0 n)) (pow_nonneg hr0 _)
  let b (k : ℕ) : ℝ := ∑' n, f k n
  have hb_sum : ∀ k, Summable (f k) := shifted_coeff_summable ha0 hsum hr0 hr1
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k => tsum_nonneg (hf_nn k)
  have hb0_eq : b 0 = ∑' n, a n * r ^ n := by
    dsimp [b, f]
    congr 1; ext n; simp
  have hb0_pos : 0 < b 0 := by
    have h0 : f 0 0 ≤ b 0 := (hb_sum 0).le_tsum 0 (fun j _ => hf_nn 0 j)
    have hf00 : f 0 0 = a 0 := by simp [f]
    rw [hf00] at h0
    exact lt_of_lt_of_le (ha 0) h0
  have hb_rec : ∀ k : ℕ, ((k : ℝ) + 1) * b (k + 1) ≤ ∑ p ∈ range (k + 1), b p * b (k - p) := by
    intro k
    have hpartial : ∀ M : ℕ,
        ((k : ℝ) + 1) * ∑ n ∈ range (M + 1), f (k + 1) n ≤
          ∑ p ∈ range (k + 1), b p * b (k - p) := by
      intro M
      have hstep1 : ((k : ℝ) + 1) * ∑ n ∈ range (M + 1), f (k + 1) n =
          ∑ m ∈ range M, (m.choose k : ℝ) * (((m : ℝ) + 1) * a (m + 1)) * r ^ (m - k) := by
        dsimp [f]
        rw [sum_range_succ' (fun n => (n.choose (k + 1) : ℝ) * a n * r ^ (n - (k + 1)))]
        simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        have hch : ((k : ℝ) + 1) * ((m + 1).choose (k + 1) : ℝ) =
            ((m : ℝ) + 1) * (m.choose k : ℝ) := by
          exact_mod_cast (by
            have := Nat.add_one_mul_choose_eq m k
            linarith : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k)
        rw [Nat.succ_sub_succ]
        calc
          ((k : ℝ) + 1) * (((m + 1).choose (k + 1) : ℝ) * a (m + 1) * r ^ (m - k))
            = (((k : ℝ) + 1) * ((m + 1).choose (k + 1) : ℝ)) * a (m + 1) * r ^ (m - k) := by ring
          _ = (((m : ℝ) + 1) * (m.choose k : ℝ)) * a (m + 1) * r ^ (m - k) := by rw [hch]
          _ = (m.choose k : ℝ) * (((m : ℝ) + 1) * a (m + 1)) * r ^ (m - k) := by ring
      rw [hstep1]
      calc
        ∑ m ∈ range M, (m.choose k : ℝ) * (((m : ℝ) + 1) * a (m + 1)) * r ^ (m - k)
          ≤ ∑ m ∈ range M, (m.choose k : ℝ) * (∑ i ∈ range (m + 1), a i * a (m - i)) * r ^ (m - k) := by
            refine sum_le_sum fun m _ => ?_
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hrec_le m) (Nat.cast_nonneg _)) (pow_nonneg hr0 _)
        _ = ∑ q ∈ (range M).sigma (fun m => range (m + 1)),
              (q.1.choose k : ℝ) * (a q.2 * a (q.1 - q.2)) * r ^ (q.1 - k) := by
            simp_rw [mul_sum, sum_mul]
            rw [sum_sigma']
        _ = ∑ uv ∈ (range M ×ˢ range M).filter (fun uv => uv.1 + uv.2 < M),
              ((uv.1 + uv.2).choose k : ℝ) * (a uv.1 * a uv.2) * r ^ (uv.1 + uv.2 - k) := by
            symm
            refine sum_bij (fun uv _ => ⟨uv.1 + uv.2, uv.1⟩) ?_ ?_ ?_ ?_
            · intro uv huv
              simp only [mem_filter, mem_product, mem_range] at huv
              simp only [mem_sigma, mem_range]
              exact ⟨huv.2, by omega⟩
            · intro uv₁ _ uv₂ _ heq
              simp only [Sigma.mk.inj_iff] at heq
              rcases heq with ⟨h1, h2⟩
              have h2' : uv₁.1 = uv₂.1 := eq_of_heq h2
              ext <;> omega
            · intro q hq
              rcases q with ⟨m, i⟩
              simp only [mem_sigma, mem_range] at hq
              refine ⟨(i, m - i), ?_, Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
              simp only [mem_filter, mem_product, mem_range]
              omega
            · intro uv _
              dsimp
              rw [Nat.add_sub_cancel_left]
        _ ≤ ∑ uv ∈ range M ×ˢ range M,
              ((uv.1 + uv.2).choose k : ℝ) * (a uv.1 * a uv.2) * r ^ (uv.1 + uv.2 - k) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun uv _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (ha0 _) (ha0 _)))
                (pow_nonneg hr0 _))
        _ = ∑ p ∈ range (k + 1),
              (∑ i ∈ range M, f p i) * (∑ j ∈ range M, f (k - p) j) := by
            have hvand : ∀ i j : ℕ, ((i + j).choose k : ℝ) * (a i * a j) * r ^ (i + j - k) =
                ∑ p ∈ range (k + 1), f p i * f (k - p) j := by
              intro i j
              dsimp [f]
              have hchoose : ((i + j).choose k : ℝ) =
                  ∑ p ∈ range (k + 1), (i.choose p : ℝ) * (j.choose (k - p) : ℝ) := by
                rw [Nat.add_choose_eq]
                push_cast
                rw [← Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun p q => (i.choose p : ℝ) * (j.choose q : ℝ))]
              rw [hchoose, sum_mul, sum_mul]
              refine sum_congr rfl fun p hp => ?_
              rw [mem_range] at hp
              by_cases hip : p ≤ i
              · by_cases hjk : k - p ≤ j
                · have hexp : i + j - k = (i - p) + (j - (k - p)) := by omega
                  rw [hexp, pow_add]
                  ring
                · rw [Nat.choose_eq_zero_of_lt (by omega : j < k - p)]
                  simp
              · rw [Nat.choose_eq_zero_of_lt (by omega : i < p)]
                simp
            simp_rw [hvand]
            rw [sum_comm]
            refine sum_congr rfl fun p _ => ?_
            rw [sum_product, sum_mul]
            exact sum_congr rfl fun i _ => by dsimp; exact (mul_sum _ _ _).symm
        _ ≤ ∑ p ∈ range (k + 1), b p * b (k - p) := by
            refine sum_le_sum fun p _ => ?_
            exact mul_le_mul
              ((hb_sum p).sum_le_tsum (range M) fun i _ => hf_nn p i)
              ((hb_sum (k - p)).sum_le_tsum (range M) fun j _ => hf_nn (k - p) j)
              (sum_nonneg fun j _ => hf_nn (k - p) j)
              (hb_nonneg p)
    have hlim : Tendsto
        (fun M => ((k : ℝ) + 1) * ∑ n ∈ range (M + 1), f (k + 1) n)
        atTop (𝓝 (((k : ℝ) + 1) * b (k + 1))) :=
      (((hb_sum (k + 1)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _)
    exact le_of_tendsto hlim (Eventually.of_forall hpartial)
  have hb_pow : ∀ k : ℕ, b k ≤ (b 0) ^ (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · simp
      · have hle : ∑ p ∈ range (k + 1), b p * b (k - p) ≤
            ∑ p ∈ range (k + 1), (b 0) ^ (k + 2) := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_range] at hp
          calc
            b p * b (k - p) ≤ (b 0) ^ (p + 1) * (b 0) ^ (k - p + 1) :=
              mul_le_mul (ih p (by omega)) (ih (k - p) (by omega))
                (hb_nonneg _) (pow_nonneg (hb_nonneg 0) _)
            _ = (b 0) ^ (k + 2) := by rw [← pow_add]; congr 1; omega
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
        have htot := (hb_rec k).trans hle
        have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        exact le_of_mul_le_mul_left htot hkpos
  rw [← hb0_eq]
  by_contra! hlt
  have hrpos : 0 < 1 - r := by linarith
  have hinv : 1 - r < (b 0)⁻¹ := (lt_inv_comm₀ hrpos hb0_pos).mpr hlt
  let δ := ((b 0)⁻¹ + (1 - r)) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ * b 0 < 1 := by
    have h1 : δ < (b 0)⁻¹ := by dsimp [δ]; linarith
    have h2 := mul_lt_mul_of_pos_right h1 hb0_pos
    rwa [inv_mul_cancel₀ hb0_pos.ne'] at h2
  have hrδ_gt : 1 < r + δ := by dsimp [δ]; linarith
  have hconv : Summable (fun n => a n * (r + δ) ^ n) := by
    refine summable_of_sum_range_le (c := ∑' k : ℕ, b 0 * (δ * b 0) ^ k)
      (fun n => mul_nonneg (ha0 n) (pow_nonneg (by linarith) n)) fun M => ?_
    calc
      ∑ n ∈ range M, a n * (r + δ) ^ n
        = ∑ n ∈ range M, ∑ k ∈ range (n + 1), f k n * δ ^ k := by
          refine sum_congr rfl fun n _ => ?_
          dsimp [f]
          rw [add_comm r δ, add_pow, mul_sum]
          refine sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ range M, δ ^ k * ∑ n ∈ range M, f k n := by
          rw [sum_sigma']
          calc
            ∑ q ∈ (range M).sigma (fun n => range (n + 1)), f q.2 q.1 * δ ^ q.2
              = ∑ p ∈ (range M ×ˢ range M).filter (fun p => p.2 ≤ p.1), f p.2 p.1 * δ ^ p.2 := by
                refine sum_bij (fun q _ => (q.1, q.2)) ?_ ?_ ?_ ?_
                · intro q hq
                  simp only [mem_sigma, mem_range] at hq
                  simp only [mem_filter, mem_product, mem_range]
                  omega
                · intro q₁ _ q₂ _ h
                  simp only [Prod.mk.injEq] at h
                  exact Sigma.ext h.1 (heq_of_eq h.2)
                · intro p hp
                  simp only [mem_filter, mem_product, mem_range] at hp
                  exact ⟨⟨p.1, p.2⟩, by simp only [mem_sigma, mem_range]; omega, rfl⟩
                · intro _ _; rfl
            _ ≤ ∑ p ∈ range M ×ˢ range M, f p.2 p.1 * δ ^ p.2 :=
                sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  (fun p _ _ => mul_nonneg (hf_nn p.2 p.1) (pow_nonneg hδ_pos.le _))
            _ = ∑ k ∈ range M, δ ^ k * ∑ n ∈ range M, f k n := by
                rw [sum_product, sum_comm]
                refine sum_congr rfl fun k _ => ?_
                rw [mul_sum]
                exact sum_congr rfl fun n _ => by ring
      _ ≤ ∑ k ∈ range M, δ ^ k * b k := by
          refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            ((hb_sum k).sum_le_tsum (range M) fun n _ => hf_nn k n) (pow_nonneg hδ_pos.le k)
      _ ≤ ∑ k ∈ range M, b 0 * (δ * b 0) ^ k := by
          refine sum_le_sum fun k _ => ?_
          calc
            δ ^ k * b k ≤ δ ^ k * (b 0) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (hb_pow k) (pow_nonneg hδ_pos.le k)
            _ = b 0 * (δ * b 0) ^ k := by rw [pow_succ', mul_pow]; ring
      _ ≤ ∑' k : ℕ, b 0 * (δ * b 0) ^ k :=
          ((summable_geometric_of_lt_one (by positivity) hδ_lt).mul_left (b 0)).sum_le_tsum
            (range M) (fun _ _ => by positivity)
  exact hnot (r + δ) hrδ_gt hconv

-- 4. Cauchy product of convergent real/complex power series on (-1, 1) / {‖z‖ < 1}

lemma tsum_cauchy_mul_complex {u w : ℕ → ℂ}
    (hu : Summable (fun n => ‖u n‖)) (hw : Summable (fun n => ‖w n‖)) :
    Summable (fun m => ∑ i ∈ range (m + 1), u i * w (m - i)) ∧
      (∑' m, ∑ i ∈ range (m + 1), u i * w (m - i)) = (∑' i, u i) * (∑' j, w j) := by
  have hu' : Summable u := Summable.of_norm hu
  have hw' : Summable w := Summable.of_norm hw
  have hnorm : Summable (fun p : ℕ × ℕ => ‖u p.1 * w p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hu hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact ⟨summable_sum_mul_range_of_summable_mul (Summable.of_norm hnorm),
    (hu'.tsum_mul_tsum_eq_tsum_sum_range hw' (Summable.of_norm hnorm)).symm⟩

lemma tsum_cauchy_powerSeries_real {u w : ℕ → ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |u n| * r ^ n))
    (hw : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |w n| * r ^ n))
    {x : ℝ} (hx : |x| < 1) :
    Summable (fun m => |(∑ i ∈ range (m + 1), u i * w (m - i))| * |x| ^ m) ∧
      (∑' m, (∑ i ∈ range (m + 1), u i * w (m - i)) * x ^ m) =
        (∑' i, u i * x ^ i) * (∑' j, w j * x ^ j) := by
  have huC : Summable (fun n => ‖((u n * x ^ n : ℝ) : ℂ)‖) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow] using hu |x| (abs_nonneg x) hx
  have hwC : Summable (fun n => ‖((w n * x ^ n : ℝ) : ℂ)‖) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow] using hw |x| (abs_nonneg x) hx
  have hmul := tsum_cauchy_mul_complex huC hwC
  have hnorm_sum : Summable (fun m => |(∑ i ∈ range (m + 1), u i * w (m - i))| * |x| ^ m) := by
    have hu_abs := hu |x| (abs_nonneg x) hx
    have hw_abs := hw |x| (abs_nonneg x) hx
    have hC2 := tsum_cauchy_mul_complex
      (u := fun n => ((|u n| * |x| ^ n : ℝ) : ℂ))
      (w := fun n => ((|w n| * |x| ^ n : ℝ) : ℂ))
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hu_abs)
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using hw_abs)
    have hreal : Summable (fun m => ∑ i ∈ range (m + 1), (|u i| * |x| ^ i) * (|w (m - i)| * |x| ^ (m - i))) := by
      have hre := Complex.reCLM.summable hC2.1
      refine hre.congr fun m => ?_
      have : (∑ i ∈ range (m + 1), ((|u i| * |x| ^ i : ℝ) : ℂ) * ((|w (m - i)| * |x| ^ (m - i) : ℝ) : ℂ)) =
          ((∑ i ∈ range (m + 1), (|u i| * |x| ^ i) * (|w (m - i)| * |x| ^ (m - i)) : ℝ) : ℂ) := by
        push_cast; rfl
      change (∑ i ∈ range (m + 1), ((|u i| * |x| ^ i : ℝ) : ℂ) * ((|w (m - i)| * |x| ^ (m - i) : ℝ) : ℂ)).re = _
      rw [this, Complex.ofReal_re]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hreal
    calc
      |(∑ i ∈ range (m + 1), u i * w (m - i))| * |x| ^ m
        ≤ (∑ i ∈ range (m + 1), |u i| * |w (m - i)|) * |x| ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => abs_mul _ _))
      _ = ∑ i ∈ range (m + 1), (|u i| * |x| ^ i) * (|w (m - i)| * |x| ^ (m - i)) := by
          rw [sum_mul]
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          have hpow : |x| ^ m = |x| ^ i * |x| ^ (m - i) := by
            rw [← pow_add, show i + (m - i) = m by omega]
          rw [hpow]; ring
  refine ⟨hnorm_sum, ?_⟩
  have hre := congrArg Complex.re hmul.2
  have hlhs : (∑' m, ∑ i ∈ range (m + 1), ((u i * x ^ i : ℝ) : ℂ) * ((w (m - i) * x ^ (m - i) : ℝ) : ℂ)).re =
      ∑' m, (∑ i ∈ range (m + 1), u i * w (m - i)) * x ^ m := by
    have : (fun m => ∑ i ∈ range (m + 1), ((u i * x ^ i : ℝ) : ℂ) * ((w (m - i) * x ^ (m - i) : ℝ) : ℂ)) =
        fun m => (((∑ i ∈ range (m + 1), u i * w (m - i)) * x ^ m : ℝ) : ℂ) := by
      ext m
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hpow : (x : ℂ) ^ m = (x : ℂ) ^ i * (x : ℂ) ^ (m - i) := by
        rw [← pow_add, show i + (m - i) = m by omega]
      rw [hpow]; ring
    rw [this, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs : ((∑' i, ((u i * x ^ i : ℝ) : ℂ)) * (∑' j, ((w j * x ^ j : ℝ) : ℂ))).re =
      (∑' i, u i * x ^ i) * (∑' j, w j * x ^ j) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hre

-- 5. Asymptotic (1 - r) A(r) -> 1, E(r) <= C₂ (1 - log(1 - r)) / (1 - r), and Y ∈ ℓ¹(ℕ)

lemma real_asymptotics_and_Y_l1
    {a : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c : ℝ} (_hc : 0 < c) (ha : ∀ n, 0 < a n)
    (hK : ∀ i j, c ≤ K i j ∧ K i j ≤ 1 ∧ 1 - K i j ≤ 2 / ((i : ℝ) + 1) + 2 / ((j : ℝ) + 1))
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) =
      ∑ i ∈ range (m + 1), K i (m - i) * a i * a (m - i))
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (ha_not : ∀ s : ℝ, 1 < s → ¬ Summable (fun n => a n * s ^ n)) :
    let e : ℕ → ℝ := fun m => (∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)
    let A : ℝ → ℝ := fun r => ∑' n, a n * r ^ n
    let J : ℝ → ℝ := fun r => ∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)
    let E : ℝ → ℝ := fun r => ∑' m, e m * r ^ m
    (∀ m, 0 ≤ e m ∧ e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m => e m * r ^ m)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r)⁻¹ ≤ A r) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → 0 ≤ E r ∧ r * E r ≤ 4 * A r * J r) ∧
    Tendsto (fun r => J r / A r) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun r => (1 - r) * A r) (𝓝[<] 1) (𝓝 1) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 →
        A r ≤ C₁ / (1 - r) ∧ E r ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r)) := by
  intro e A J E
  have ha0 : ∀ n, 0 ≤ a n := fun n => (ha n).le
  have ha_abs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |a n| * r ^ n) := by
    intro r hr0 hr1
    simpa [abs_of_pos (ha _)] using ha_sum r hr0 hr1
  have he_bounds : ∀ m, 0 ≤ e m ∧ e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) := by
    intro m
    have he_eq : e m = ∑ i ∈ range (m + 1), (1 - K i (m - i)) * a i * a (m - i) := by
      dsimp [e]
      rw [hrec m, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [he_eq]
    refine ⟨sum_nonneg fun i _ => ?_, ?_⟩
    · have h1 := (hK i (m - i)).2.1
      exact mul_nonneg (mul_nonneg (by linarith) (ha0 i)) (ha0 (m - i))
    · calc
        ∑ i ∈ range (m + 1), (1 - K i (m - i)) * a i * a (m - i)
          ≤ ∑ i ∈ range (m + 1),
              (2 / ((i : ℝ) + 1) + 2 / (((m - i : ℕ) : ℝ) + 1)) * a i * a (m - i) := by
            refine sum_le_sum fun i _ => ?_
            have h1 := (hK i (m - i)).2.2
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (ha0 i)) (ha0 (m - i))
        _ = (∑ i ∈ range (m + 1), 2 * ((a i / ((i : ℝ) + 1)) * a (m - i))) +
              (∑ i ∈ range (m + 1), 2 * (a i * (a (m - i) / (((m - i : ℕ) : ℝ) + 1)))) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => by ring
        _ = 2 * (∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) +
              2 * (∑ i ∈ range (m + 1), a i * (a (m - i) / (((m - i : ℕ) : ℝ) + 1))) := by
            rw [← mul_sum, ← mul_sum]
        _ = 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) := by
            have hrev : (∑ i ∈ range (m + 1), a i * (a (m - i) / (((m - i : ℕ) : ℝ) + 1))) =
                ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) := by
              rw [← sum_range_reflect (fun i => a i * (a (m - i) / (((m - i : ℕ) : ℝ) + 1))),
                Nat.succ_sub_one]
              refine sum_congr rfl fun i hi => ?_
              rw [mem_range] at hi
              rw [show m - (m - i) = i by omega, mul_comm]
            rw [hrev]; ring
  have hj_abs : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |a n / ((n : ℝ) + 1)| * r ^ n) := by
    intro r hr0 hr1
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (ha_abs r hr0 hr1)
    rw [abs_of_pos (div_pos (ha n) (by positivity)), abs_of_pos (ha n)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
    exact div_le_self (ha0 n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m => e m * r ^ m) := by
    intro r hr0 hr1
    have hconv := (tsum_cauchy_powerSeries_real hj_abs ha_abs (x := r)
      (by rwa [abs_of_nonneg hr0])).1
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (he_bounds m).1 (pow_nonneg hr0 m)) (fun m => ?_) (hconv.mul_left 4)
    have hnn : 0 ≤ ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) :=
      sum_nonneg fun i _ => mul_nonneg (div_nonneg (ha0 i) (by positivity)) (ha0 _)
    rw [abs_of_nonneg hnn, abs_of_nonneg hr0]
    calc
      e m * r ^ m ≤ (4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) * r ^ m :=
        mul_le_mul_of_nonneg_right (he_bounds m).2 (pow_nonneg hr0 m)
      _ = 4 * ((∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) * r ^ m) := by ring
  have hrec_le : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) ≤ ∑ i ∈ range (m + 1), a i * a (m - i) := by
    intro m; linarith [(he_bounds m).1]
  have hA_ge : ∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r)⁻¹ ≤ A r :=
    fun r hr0 hr1 => vandermonde_divergence_bound ha ha_sum ha_not hrec_le hr0 hr1
  have hA_pos : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 < A r := fun r hr0 hr1 =>
    lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hA_ge r hr0 hr1)
  have hA_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 → A r₁ ≤ A r₂ := by
    intro r₁ r₂ hr1 h12 hr2
    exact (ha_sum r₁ hr1 (h12.trans_lt hr2)).tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr1 h12 n) (ha0 n))
      (ha_sum r₂ (hr1.trans h12) hr2)
  have hE_le : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 ≤ E r ∧ r * E r ≤ 4 * A r * J r := by
    intro r hr0 hr1
    refine ⟨tsum_nonneg fun m => mul_nonneg (he_bounds m).1 (pow_nonneg hr0 m), ?_⟩
    have hconv := tsum_cauchy_powerSeries_real hj_abs ha_abs (x := r) (by rwa [abs_of_nonneg hr0])
    have hJ_eq : J r = r * ∑' i, (a i / ((i : ℝ) + 1)) * r ^ i := by
      dsimp [J]
      have h1 : (fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) =
          fun n => r * ((a n / ((n : ℝ) + 1)) * r ^ n) := by
        ext n; rw [pow_succ]; ring
      rw [h1, tsum_mul_left]
    have hconv_sum : Summable (fun m => (∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) * r ^ m) := by
      refine hconv.1.congr fun m => ?_
      have hnn : 0 ≤ ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) :=
        sum_nonneg fun i _ => mul_nonneg (div_nonneg (ha0 i) (by positivity)) (ha0 _)
      rw [abs_of_nonneg hnn, abs_of_nonneg hr0]
    calc
      r * E r = ∑' m, r * (e m * r ^ m) := ((he_sum r hr0 hr1).tsum_mul_left r).symm
      _ ≤ ∑' m, (4 * r) * ((∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) * r ^ m) := by
          refine ((he_sum r hr0 hr1).mul_left r).tsum_le_tsum (fun m => ?_) (hconv_sum.mul_left (4 * r))
          calc
            r * (e m * r ^ m) ≤ r * ((4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i)) * r ^ m) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (he_bounds m).2 (pow_nonneg hr0 m)) hr0
            _ = _ := by ring
      _ = (4 * r) * ((∑' i, (a i / ((i : ℝ) + 1)) * r ^ i) * A r) := by
          rw [hconv_sum.tsum_mul_left, hconv.2]
      _ = 4 * A r * J r := by rw [hJ_eq]; ring
  have hJ_deriv : ∀ r : ℝ, |r| < 1 → HasDerivAt J (A r) r := by
    intro r hr
    let jSeq : ℕ → ℝ := fun n => if n = 0 then 0 else a (n - 1) / (n : ℝ)
    have hjSeq_abs : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → Summable (fun n => |jSeq n| * ρ ^ n) := by
      intro ρ hρ0 hρ1
      rw [← summable_nat_add_iff 1]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((hj_abs ρ hρ0 hρ1).mul_right ρ)
      dsimp [jSeq]
      rw [pow_succ]
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [this]
      linarith
    have hd := hasDerivAt_powerSeries_real hjSeq_abs hr
    have hev : (fun t : ℝ => ∑' n, jSeq n * t ^ n) =ᶠ[𝓝 r] J := by
      filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hr] with t ht
      change |t| < 1 at ht
      have hs : Summable (fun n => jSeq n * t ^ n) := by
        refine Summable.of_norm ?_
        simpa [Real.norm_eq_abs, abs_mul, abs_pow] using hjSeq_abs |t| (abs_nonneg t) ht
      rw [← hs.sum_add_tsum_nat_add 1]
      simp only [sum_range_one, jSeq, ↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]
      dsimp [J]
      congr 1; ext n; push_cast; ring
    have hd_val : (∑' n, ((n + 1 : ℕ) : ℝ) * jSeq (n + 1) * r ^ n) = A r := by
      dsimp [A, jSeq]
      congr 1; ext n
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hd_val] at hd
    exact hd.congr_of_eventuallyEq hev.symm
  have hA_deriv : ∀ r : ℝ, 0 ≤ r → r < 1 → HasDerivAt A (A r ^ 2 - E r) r := by
    intro r hr0 hr1
    have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
    have hd := hasDerivAt_powerSeries_real ha_abs hr
    have hconv := (tsum_cauchy_powerSeries_real ha_abs ha_abs hr).2
    have hsum_d : Summable (fun m => ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) := by
      refine Summable.of_norm ?_
      have := summable_deriv_series (u := fun n => (a n : ℂ))
        (fun ρ hρ0 hρ1 => by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha _)] using ha_sum ρ hρ0 hρ1)
        hr0 hr1
      refine this.congr fun m => ?_
      have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha0 _)) (pow_nonneg hr0 _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha _)]
    have hadd : (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) + E r = A r ^ 2 := by
      dsimp [E, A]
      rw [← hsum_d.tsum_add (he_sum r hr0 hr1), sq, ← hconv]
      congr 1; ext m
      dsimp [e]
      push_cast; ring
    have hval : (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) = A r ^ 2 - E r := by linarith
    rwa [hval] at hd
  have hJ_bound : ∀ {r₀ r : ℝ}, 0 ≤ r₀ → r₀ ≤ r → r < 1 →
      J r ≤ r₀ * A r₀ + (1 - r₀) * A r := by
    intro r₀ r hr0 hrr hr1
    have hJ0 : J 0 = 0 := by simp [J]
    have hmvt1 : J r₀ - J 0 ≤ A r₀ * (r₀ - 0) :=
      mvt_le_of_hasDerivAt_le hr0
        (fun t ht => hJ_deriv t (by rw [abs_of_nonneg ht.1]; linarith [ht.2]))
        (fun t ht => hA_mono ht.1 ht.2 (hrr.trans_lt hr1))
    have hmvt2 : J r - J r₀ ≤ A r * (r - r₀) :=
      mvt_le_of_hasDerivAt_le hrr
        (fun t ht => hJ_deriv t (by rw [abs_of_nonneg (hr0.trans ht.1)]; linarith [ht.2]))
        (fun t ht => hA_mono (hr0.trans ht.1) ht.2 hr1)
    have : A r * (r - r₀) ≤ (1 - r₀) * A r := by nlinarith [hA_pos r (hr0.trans hrr) hr1]
    linarith
  have hJA_zero : Tendsto (fun r => J r / A r) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r₀ := max (0 : ℝ) (1 - ε / 2)
    have hr0_nn : 0 ≤ r₀ := le_max_left _ _
    have hr0_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
    have h1_sub : 1 - r₀ ≤ ε / 2 := by
      have : 1 - ε / 2 ≤ r₀ := le_max_right _ _
      linarith
    let δ := min (1 - r₀) ((ε / 2) / (A r₀ + 1))
    have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith [hA_pos r₀ hr0_nn hr0_lt]))
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1)] with r hr
    simp only [Set.mem_Ioo] at hr
    have hr0_le : r₀ ≤ r := by
      have : δ ≤ 1 - r₀ := min_le_left _ _
      linarith
    have hr_nn : 0 ≤ r := hr0_nn.trans hr0_le
    have hJ_nn : 0 ≤ J r := tsum_nonneg fun n =>
      mul_nonneg (div_nonneg (ha0 n) (by positivity)) (pow_nonneg hr_nn _)
    have hAr_pos := hA_pos r hr_nn hr.2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hJ_nn hAr_pos.le)]
    have hjb := hJ_bound hr0_nn hr0_le hr.2
    have hdiv : J r / A r ≤ (r₀ * A r₀) / A r + (1 - r₀) := by
      rw [div_le_iff₀ hAr_pos]
      calc
        J r ≤ r₀ * A r₀ + (1 - r₀) * A r := hjb
        _ = ((r₀ * A r₀) / A r + (1 - r₀)) * A r := by field_simp [hAr_pos.ne']
    have h1r : 1 - r < (ε / 2) / (A r₀ + 1) := by
      have : δ ≤ (ε / 2) / (A r₀ + 1) := min_le_right _ _
      linarith
    have hfirst : (r₀ * A r₀) / A r < ε / 2 := by
      have hAr_ge := hA_ge r hr_nn hr.2
      have hinv_le : (A r)⁻¹ ≤ 1 - r := by
        have := inv_anti₀ (inv_pos.mpr (by linarith : 0 < 1 - r)) hAr_ge
        simpa using this
      calc
        (r₀ * A r₀) / A r = (r₀ * A r₀) * (A r)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (1 * A r₀) * (1 - r) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hr0_lt.le (hA_pos r₀ hr0_nn hr0_lt).le)
            hinv_le (inv_nonneg.mpr hAr_pos.le) (by linarith [hA_pos r₀ hr0_nn hr0_lt])
        _ < (A r₀ + 1) * ((ε / 2) / (A r₀ + 1)) := by
          rw [one_mul]
          refine mul_lt_mul'' (by linarith) h1r (hA_pos r₀ hr0_nn hr0_lt).le (by linarith)
        _ = ε / 2 := by
          have hne : A r₀ + 1 ≠ 0 := by linarith [hA_pos r₀ hr0_nn hr0_lt]
          field_simp [hne]
    linarith
  have hEA_zero : Tendsto (fun r => E r / A r ^ 2) (𝓝[<] 1) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hJA_zero.const_mul (8 : ℝ))
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      exact div_nonneg (hE_le r (by linarith [hr.1]) hr.2).1 (sq_nonneg _)
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
      have hr0 : 0 ≤ r := by linarith [hr.1]
      have hAr := hA_pos r hr0 hr.2
      have hEr := (hE_le r hr0 hr.2).2
      rw [div_le_iff₀ (sq_pos_of_pos hAr)]
      have : E r ≤ 8 * A r * J r := by
        have : (1 / 2 : ℝ) * E r ≤ r * E r :=
          mul_le_mul_of_nonneg_right hr.1.le (hE_le r hr0 hr.2).1
        have : 0 ≤ A r * J r := mul_nonneg hAr.le
          (tsum_nonneg fun n => mul_nonneg (div_nonneg (ha0 n) (by positivity)) (pow_nonneg hr0 _))
        linarith
      calc
        E r ≤ 8 * A r * J r := this
        _ = (8 * (J r / A r)) * A r ^ 2 := by field_simp [hAr.ne']
  have hA_asymp : Tendsto (fun r => (1 - r) * A r) (𝓝[<] 1) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let η := min (1 / 2 : ℝ) (ε / (2 * (1 + ε)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_half : η ≤ 1 / 2 := min_le_left _ _
    have hev := (Metric.tendsto_nhds.mp hEA_zero) η hη_pos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let r₁ := max (1 / 2 : ℝ) (1 - δ / 2)
    have hr1_lt : r₁ < 1 := max_lt (by norm_num) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hr1_lt] with r hr
    simp only [Set.mem_Ioo] at hr
    have hr_nn : 0 ≤ r := by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2), hr.1]
    have hlo : 1 ≤ (1 - r) * A r := by
      have := mul_le_mul_of_nonneg_left (hA_ge r hr_nn hr.2) (by linarith : 0 ≤ 1 - r)
      rwa [mul_inv_cancel₀ (by linarith)] at this
    have hg_deriv : ∀ t ∈ Set.Ico r 1, HasDerivAt (fun x => (A x)⁻¹) (-(1 - E t / A t ^ 2)) t := by
      intro t ht
      have ht_nn : 0 ≤ t := hr_nn.trans ht.1
      have hAt := hA_pos t ht_nn ht.2
      have hd := (hA_deriv t ht_nn ht.2).inv hAt.ne'
      have hval : -(A t ^ 2 - E t) / A t ^ 2 = -(1 - E t / A t ^ 2) := by
        field_simp [hAt.ne']
      rwa [hval] at hd
    have hg_le : ∀ s ∈ Set.Ioo r 1, (1 - η) * (s - r) ≤ (A r)⁻¹ - (A s)⁻¹ := by
      intro s hs
      have hmvt : (A s)⁻¹ - (A r)⁻¹ ≤ (-(1 - η)) * (s - r) :=
        mvt_le_of_hasDerivAt_le hs.1.le
          (fun t ht => hg_deriv t ⟨ht.1, ht.2.trans_lt hs.2⟩)
          (fun t ht => by
            have hdist : dist t 1 < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith [ht.2, hs.2])]
              have : 1 - δ / 2 ≤ r₁ := le_max_right _ _
              linarith [hr.1, ht.1]
            have hEA_t := hδ hdist (Set.mem_Iio.mpr (ht.2.trans_lt hs.2))
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (div_nonneg (hE_le t (hr_nn.trans ht.1) (ht.2.trans_lt hs.2)).1 (sq_nonneg _))] at hEA_t
            linarith)
      linarith
    have hAinv_zero : Tendsto (fun s => (A s)⁻¹) (𝓝[<] 1) (𝓝 0) := by
      have h1s : Tendsto (fun s : ℝ => 1 - s) (𝓝[<] 1) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ => 1 - s) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ h1s
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
        exact inv_nonneg.mpr (hA_pos s hs.1.le hs.2).le
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
        have := inv_anti₀ (inv_pos.mpr (by linarith [hs.2])) (hA_ge s hs.1.le hs.2)
        simpa using this
    have hlim_le : (1 - η) * (1 - r) ≤ (A r)⁻¹ := by
      have h1 : Tendsto (fun s : ℝ => (1 - η) * (s - r)) (𝓝[<] 1) (𝓝 ((1 - η) * (1 - r))) :=
        ((tendsto_id.sub tendsto_const_nhds).const_mul (1 - η)).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ => (A r)⁻¹ - (A s)⁻¹) (𝓝[<] 1) (𝓝 ((A r)⁻¹ - 0)) :=
        tendsto_const_nhds.sub hAinv_zero
      rw [sub_zero] at h2
      have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
      exact hg_le s hs
    have hhi : (1 - r) * A r ≤ (1 - η)⁻¹ := by
      have hAr := hA_pos r hr_nn hr.2
      have h1η : 0 < 1 - η := by linarith
      have hm := mul_le_mul_of_nonneg_right hlim_le hAr.le
      rw [inv_mul_cancel₀ hAr.ne'] at hm
      rw [le_inv_comm₀ (mul_pos (by linarith) hAr) h1η, inv_eq_one_div, le_div_iff₀ (mul_pos (by linarith) hAr)]
      nlinarith
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have hinv_sub : (1 - η)⁻¹ - 1 < ε := by
      have h1η : 1 / 2 ≤ 1 - η := by linarith
      have hpos1η : 0 < 1 - η := by linarith
      have : (1 - η)⁻¹ - 1 = η / (1 - η) := by field_simp [hpos1η.ne']; ring
      rw [this, div_lt_iff₀ hpos1η]
      have : η ≤ ε / (2 * (1 + ε)) := min_le_right _ _
      have hlt1 : ε / (2 * (1 + ε)) < ε / 2 := by
        refine div_lt_div_of_pos_left hε (by norm_num) ?_
        linarith
      nlinarith
    linarith
  have hupper : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ r : ℝ, 0 ≤ r → r < 1 →
        A r ≤ C₁ / (1 - r) ∧ E r ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r) := by
    have hev := (Metric.tendsto_nhds.mp hA_asymp) 1 zero_lt_one
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    let r₀ := max (1 / 2 : ℝ) (1 - δ / 2)
    have hr0_nn : 0 ≤ r₀ := by linarith [le_max_left (1 / 2 : ℝ) (1 - δ / 2)]
    have hr0_lt : r₀ < 1 := max_lt (by norm_num) (by linarith)
    let C₁ := max 2 (A r₀ + 1)
    have hC1_pos : 0 < C₁ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hA_ub : ∀ r : ℝ, 0 ≤ r → r < 1 → A r ≤ C₁ / (1 - r) := by
      intro r hr0 hr1
      rw [le_div_iff₀ (by linarith)]
      by_cases hrr : r ≤ r₀
      · calc
          A r * (1 - r) ≤ A r₀ * 1 :=
            mul_le_mul (hA_mono hr0 hrr hr0_lt) (by linarith) (by linarith) (hA_pos r₀ hr0_nn hr0_lt).le
          _ ≤ C₁ := by dsimp [C₁]; linarith [le_max_right (2 : ℝ) (A r₀ + 1)]
      · push Not at hrr
        have hdist : dist r 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : 1 - δ / 2 ≤ r₀ := le_max_right _ _
          linarith
        have hb := hδ hdist (Set.mem_Iio.mpr hr1)
        rw [Real.dist_eq] at hb
        have : (1 - r) * A r < 2 := by linarith [(abs_lt.mp hb).2]
        have : (2 : ℝ) ≤ C₁ := le_max_left _ _
        linarith
    have hJ_log : ∀ r : ℝ, 0 ≤ r → r < 1 → J r ≤ -C₁ * Real.log (1 - r) := by
      intro r hr0 hr1
      let φ (t : ℝ) : ℝ := J t + C₁ * Real.log (1 - t)
      have hφ0 : φ 0 = 0 := by simp [φ, J]
      have hφ_deriv : ∀ t ∈ Set.Icc 0 r, HasDerivAt φ (A t - C₁ / (1 - t)) t := by
        intro t ht
        have hd1 := hJ_deriv t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hd2 : HasDerivAt (fun x => C₁ * Real.log (1 - x)) (C₁ * ((-1) / (1 - t))) t :=
          (hsub.log (by linarith [ht.2])).const_mul C₁
        have hsum_d := hd1.add hd2
        have hval : A t + C₁ * ((-1) / (1 - t)) = A t - C₁ / (1 - t) := by ring
        rwa [hval] at hsum_d
      have hmvt : φ r - φ 0 ≤ 0 * (r - 0) :=
        mvt_le_of_hasDerivAt_le hr0 hφ_deriv
          (fun t ht => by linarith [hA_ub t ht.1 (ht.2.trans_lt hr1)])
      dsimp [φ] at hmvt hφ0
      linarith
    let C₂ := max (8 * C₁ ^ 2) (E (1 / 2) + 1)
    have hC2_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hE_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ < 1 → E r₁ ≤ E r₂ := by
      intro r₁ r₂ hr1 h12 hr2
      exact (he_sum r₁ hr1 (h12.trans_lt hr2)).tsum_le_tsum
        (fun m => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr1 h12 m) (he_bounds m).1)
        (he_sum r₂ (hr1.trans h12) hr2)
    refine ⟨C₁, C₂, hC1_pos, hC2_pos, fun r hr0 hr1 => ⟨hA_ub r hr0 hr1, ?_⟩⟩
    have hlog_nn : 0 ≤ -Real.log (1 - r) := by
      rw [neg_nonneg]
      exact Real.log_nonpos (by linarith) (by linarith)
    have hL_ge1 : 1 ≤ 1 - Real.log (1 - r) := by linarith
    by_cases hr_half : r ≤ 1 / 2
    · have h1 : E r ≤ E (1 / 2) := hE_mono hr0 hr_half (by norm_num)
      have h2 : E (1 / 2) ≤ C₂ := by
        have := le_max_right (8 * C₁ ^ 2) (E (1 / 2) + 1)
        linarith
      have h3 : C₂ ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r) := by
        rw [le_div_iff₀ (by linarith)]
        calc
          C₂ * (1 - r) ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (by linarith) hC2_pos.le
          _ ≤ C₂ * (1 - Real.log (1 - r)) := mul_le_mul_of_nonneg_left hL_ge1 hC2_pos.le
      linarith
    · push Not at hr_half
      have hEr : E r ≤ 8 * A r * J r := by
        have h1 : (1 / 2 : ℝ) * E r ≤ r * E r :=
          mul_le_mul_of_nonneg_right hr_half.le (hE_le r hr0 hr1).1
        have h2 := (hE_le r hr0 hr1).2
        linarith
      have hAub := hA_ub r hr0 hr1
      have hJub := hJ_log r hr0 hr1
      have hJ_nn : 0 ≤ J r := tsum_nonneg fun n =>
        mul_nonneg (div_nonneg (ha0 n) (by positivity)) (pow_nonneg hr0 _)
      calc
        E r ≤ 8 * A r * J r := hEr
        _ ≤ 8 * (C₁ / (1 - r)) * (-C₁ * Real.log (1 - r)) := by
            have hm1 : 8 * A r ≤ 8 * (C₁ / (1 - r)) := by linarith
            exact mul_le_mul hm1 hJub hJ_nn (by positivity)
        _ ≤ (8 * C₁ ^ 2) * (1 - Real.log (1 - r)) / (1 - r) := by
            have h1r : 0 < 1 - r := by linarith
            rw [show 8 * (C₁ / (1 - r)) * (-C₁ * Real.log (1 - r)) =
              (8 * C₁ ^ 2 * (-Real.log (1 - r))) / (1 - r) by ring]
            refine div_le_div_of_nonneg_right ?_ h1r.le
            nlinarith
        _ ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r) := by
            refine div_le_div_of_nonneg_right ?_ (by linarith)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  exact ⟨he_bounds, he_sum, hA_ge, hE_le, hJA_zero, hA_asymp, hupper⟩

-- 6. Recursive Y sequence y_n, second-order recurrence Y'' = E Y, and polynomial Gronwall l^1 bound

def ySeq (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => -(∑ i ∈ range (n + 1), a i * ySeq a (n - i)) / ((n : ℝ) + 1)

lemma ySeq_zero (a : ℕ → ℝ) : ySeq a 0 = 1 := by simp [ySeq]

lemma ySeq_first_rec (a : ℕ → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * ySeq a (n + 1) = -∑ i ∈ range (n + 1), a i * ySeq a (n - i) := by
  rw [ySeq]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

lemma ySeq_second_rec (a : ℕ → ℝ) (n : ℕ) :
    let e := fun m : ℕ => (∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)
    (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ySeq a (n + 2) =
      ∑ k ∈ range (n + 1), e k * ySeq a (n - k) := by
  intro e
  have h1 := ySeq_first_rec a (n + 1)
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast] at h1
  have hmul : (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ySeq a (n + 2) =
      -((n : ℝ) + 1) * ∑ i ∈ range (n + 2), a i * ySeq a (n + 1 - i) := by
    calc
      (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ySeq a (n + 2)
        = ((n : ℝ) + 1) * (((n : ℝ) + 2) * ySeq a (n + 2)) := by ring
      _ = ((n : ℝ) + 1) * (-∑ i ∈ range (n + 2), a i * ySeq a (n + 1 - i)) := by rw [h1]
      _ = _ := by ring
  rw [hmul, neg_mul]
  have hsplit : ((n : ℝ) + 1) * ∑ i ∈ range (n + 2), a i * ySeq a (n + 1 - i) =
      (∑ i ∈ range (n + 2), (i : ℝ) * a i * ySeq a (n + 1 - i)) +
      (∑ i ∈ range (n + 2), a i * (((n + 1 - i : ℕ) : ℝ) * ySeq a (n + 1 - i))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hni : ((n + 1 - i : ℕ) : ℝ) = (n : ℝ) + 1 - (i : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hni]; ring
  rw [hsplit]
  have hpart1 : ∑ i ∈ range (n + 2), (i : ℝ) * a i * ySeq a (n + 1 - i) =
      ∑ k ∈ range (n + 1), (((k : ℝ) + 1) * a (k + 1)) * ySeq a (n - k) := by
    rw [sum_range_succ' (fun i => (i : ℝ) * a i * ySeq a (n + 1 - i))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ]
    refine sum_congr rfl fun k _ => by push_cast; ring
  have hpart2 : ∑ i ∈ range (n + 2), a i * (((n + 1 - i : ℕ) : ℝ) * ySeq a (n + 1 - i)) =
      -∑ k ∈ range (n + 1), (∑ i ∈ range (k + 1), a i * a (k - i)) * ySeq a (n - k) := by
    rw [sum_range_succ (fun i => a i * (((n + 1 - i : ℕ) : ℝ) * ySeq a (n + 1 - i)))]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hrec_sub : ∀ i ∈ range (n + 1),
        a i * (((n + 1 - i : ℕ) : ℝ) * ySeq a (n + 1 - i)) =
        -∑ j ∈ range (n - i + 1), a i * a j * ySeq a (n - i - j) := by
      intro i hi
      rw [mem_range] at hi
      have hni : n + 1 - i = (n - i) + 1 := by omega
      rw [hni]
      have hf := ySeq_first_rec a (n - i)
      have hcast2 : ((n - i + 1 : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast2, hf, mul_neg, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl hrec_sub, sum_neg_distrib]
    congr 1
    simp_rw [sum_mul]
    rw [sum_sigma', sum_sigma']
    refine sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rcases x with ⟨i, j⟩
      simp only [mem_sigma, mem_range] at hx ⊢
      omega
    · intro x₁ _ x₂ _ heq
      rcases x₁ with ⟨i₁, j₁⟩
      rcases x₂ with ⟨i₂, j₂⟩
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨h1, h2⟩
      have h2' : i₁ = i₂ := eq_of_heq h2
      subst h2'
      congr
      omega
    · intro y hy
      rcases y with ⟨k, i⟩
      simp only [mem_sigma, mem_range] at hy
      refine ⟨⟨i, k - i⟩, ?_, Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
      simp only [mem_sigma, mem_range]
      omega
    · intro x hx
      rcases x with ⟨i, j⟩
      simp only [mem_sigma, mem_range] at hx
      dsimp
      rw [Nat.add_sub_cancel_left, show n - i - j = n - (i + j) by omega]
  rw [hpart1, hpart2]
  rw [neg_add_rev, neg_neg, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  dsimp [e]; ring

def yMajorant (a₀ : ℝ) (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a₀
  | n + 2 => (∑ k ∈ range (n + 1), e k * yMajorant a₀ e (n - k)) /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))

lemma yMajorant_nonneg {a₀ : ℝ} {e : ℕ → ℝ} (ha0 : 0 ≤ a₀) (he : ∀ k, 0 ≤ e k) :
    ∀ n, 0 ≤ yMajorant a₀ e n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [yMajorant]
    · simpa [yMajorant] using ha0
    · simp only [yMajorant]
      refine div_nonneg (sum_nonneg fun k hk => ?_) (by positivity)
      rw [mem_range] at hk
      exact mul_nonneg (he k) (ih (n - k) (by omega))

lemma abs_ySeq_le_yMajorant {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (he : ∀ k, 0 ≤ (∑ i ∈ range (k + 1), a i * a (k - i)) - ((k : ℝ) + 1) * a (k + 1)) :
    let e := fun k : ℕ => (∑ i ∈ range (k + 1), a i * a (k - i)) - ((k : ℝ) + 1) * a (k + 1)
    ∀ n, |ySeq a n| ≤ yMajorant (a 0) e n := by
  intro e n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [ySeq, yMajorant]
    · have h1 := ySeq_first_rec a 0
      simp only [Nat.cast_zero, zero_add, one_mul, range_one, sum_singleton, Nat.sub_zero,
        ySeq_zero, mul_one] at h1
      rw [h1, abs_neg, abs_of_nonneg ha0]
      simp [yMajorant]
    · have h2 := ySeq_second_rec a n
      dsimp only at h2
      have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
      have hy2 : ySeq a (n + 2) =
          (∑ k ∈ range (n + 1), e k * ySeq a (n - k)) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        rw [eq_div_iff hpos.ne', mul_comm]
        exact h2
      rw [hy2, abs_div, abs_of_pos hpos, yMajorant]
      refine div_le_div_of_nonneg_right ?_ hpos.le
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      rw [mem_range] at hk
      rw [abs_mul, abs_of_nonneg (he k)]
      exact mul_le_mul_of_nonneg_left (ih (n - k) (by omega)) (he k)

theorem summable_abs_ySeq {a : ℕ → ℝ} (ha0 : 0 ≤ a 0)
    (he : ∀ k, 0 ≤ (∑ i ∈ range (k + 1), a i * a (k - i)) - ((k : ℝ) + 1) * a (k + 1))
    (he_sum : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun m => ((∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)) * r ^ m))
    {C₂ : ℝ} (hC2 : 0 < C₂)
    (hE_ub : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∑' m, ((∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)) * r ^ m) ≤
        C₂ * (1 - Real.log (1 - r)) / (1 - r)) :
    Summable (fun n => |ySeq a n|) := by
  let e : ℕ → ℝ := fun m => (∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)
  let E : ℝ → ℝ := fun r => ∑' m, e m * r ^ m
  let yp : ℕ → ℝ := yMajorant (a 0) e
  have hyp_nn : ∀ n, 0 ≤ yp n := yMajorant_nonneg ha0 he
  have hmaj : ∀ n, |ySeq a n| ≤ yp n := abs_ySeq_le_yMajorant ha0 he
  let M_Y : ℝ := (1 + a 0) * Real.exp (2 * C₂)
  suffices hsum_yp : Summable yp from
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hmaj hsum_yp
  refine summable_of_sum_range_le (c := M_Y) hyp_nn fun N => ?_
  let P (t : ℝ) : ℝ := ∑ n ∈ range N, yp n * t ^ n
  let P1 (t : ℝ) : ℝ := ∑ n ∈ range N, (n : ℝ) * yp n * t ^ (n - 1)
  let P2 (t : ℝ) : ℝ := ∑ n ∈ range N, (n : ℝ) * ((n - 1 : ℕ) : ℝ) * yp n * t ^ (n - 2)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (P1 t) t := by
    intro t
    dsimp [P, P1]
    refine HasDerivAt.fun_sum fun n _ => ?_
    rcases n with _ | n
    · simpa using hasDerivAt_const t (yp 0 * 1)
    · have hd := (hasDerivAt_pow (n + 1) t).const_mul (yp (n + 1))
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd
  have hP1_deriv : ∀ t : ℝ, HasDerivAt P1 (P2 t) t := by
    intro t
    dsimp [P1, P2]
    refine HasDerivAt.fun_sum fun n _ => ?_
    rcases n with _ | _ | n
    · simpa using hasDerivAt_const t (0 : ℝ)
    · simpa using hasDerivAt_const t ((1 : ℝ) * yp 1 * 1)
    · change HasDerivAt (fun x : ℝ => ((n + 2 : ℕ) : ℝ) * yp (n + 2) * x ^ (n + 1))
        (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * yp (n + 2) * t ^ n) t
      have hd := (hasDerivAt_pow (n + 1) t).const_mul (((n + 2 : ℕ) : ℝ) * yp (n + 2))
      have heq : ((n + 2 : ℕ) : ℝ) * yp (n + 2) * (((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1)) =
          ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * yp (n + 2) * t ^ n := by
        have hsub : n + 1 - 1 = n := rfl
        rw [hsub]
        ring
      rwa [heq] at hd
  have hP2_le : ∀ t : ℝ, 0 ≤ t → t < 1 → P2 t ≤ E t * P t := by
    intro t ht0 ht1
    by_cases hN2 : N ≤ 2
    · have hzero : P2 t = 0 := by
        dsimp [P2]
        refine sum_eq_zero fun n hn => ?_
        rw [mem_range] at hn
        rcases n with _ | _ | n
        · simp
        · simp
        · omega
      rw [hzero]
      exact mul_nonneg (tsum_nonneg fun m => mul_nonneg (he m) (pow_nonneg ht0 m))
        (sum_nonneg fun n _ => mul_nonneg (hyp_nn n) (pow_nonneg ht0 n))
    · push Not at hN2
      have hP2_eq : P2 t = ∑ m ∈ range (N - 2),
          (∑ k ∈ range (m + 1), e k * yp (m - k)) * t ^ m := by
        dsimp [P2]
        have hN_eq : N = 2 + (N - 2) := by omega
        conv_lhs => rw [hN_eq]
        rw [sum_range_add (fun n => (n : ℝ) * ((n - 1 : ℕ) : ℝ) * yp n * t ^ (n - 2)) 2 (N - 2)]
        have hz2 : ∑ n ∈ range 2, (n : ℝ) * ((n - 1 : ℕ) : ℝ) * yp n * t ^ (n - 2) = 0 := by
          simp [sum_range_succ]
        rw [hz2, zero_add]
        refine sum_congr rfl fun m _ => ?_
        have hpos : (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≠ 0 := by positivity
        have hyp_m : yp (2 + m) = (∑ k ∈ range (m + 1), e k * yp (m - k)) /
            (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
          rw [add_comm 2 m]
          simp only [yp, yMajorant]
        rw [hyp_m, show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega]
        push_cast
        field_simp [hpos]
        ring
      rw [hP2_eq]
      calc
        ∑ m ∈ range (N - 2), (∑ k ∈ range (m + 1), e k * yp (m - k)) * t ^ m
          = ∑ q ∈ (range (N - 2)).sigma (fun m => range (m + 1)),
              (e q.2 * t ^ q.2) * (yp (q.1 - q.2) * t ^ (q.1 - q.2)) := by
            simp_rw [sum_mul]
            rw [sum_sigma']
            refine sum_congr rfl fun q hq => ?_
            rcases q with ⟨m, k⟩
            simp only [mem_sigma, mem_range] at hq
            have hpow : t ^ m = t ^ k * t ^ (m - k) := by
              rw [← pow_add, show k + (m - k) = m by omega]
            rw [hpow]; ring
        _ = ∑ uv ∈ (range (N - 2) ×ˢ range N).filter (fun uv => uv.1 + uv.2 < N - 2),
              (e uv.1 * t ^ uv.1) * (yp uv.2 * t ^ uv.2) := by
            symm
            refine sum_bij (fun uv _ => ⟨uv.1 + uv.2, uv.1⟩) ?_ ?_ ?_ ?_
            · intro uv huv
              simp only [mem_filter, mem_product, mem_range] at huv
              simp only [mem_sigma, mem_range]
              exact ⟨huv.2, by omega⟩
            · intro uv₁ _ uv₂ _ heq
              simp only [Sigma.mk.inj_iff] at heq
              rcases heq with ⟨h1, h2⟩
              have h2' : uv₁.1 = uv₂.1 := eq_of_heq h2
              ext <;> omega
            · intro q hq
              rcases q with ⟨m, k⟩
              simp only [mem_sigma, mem_range] at hq
              refine ⟨(k, m - k), ?_, Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
              simp only [mem_filter, mem_product, mem_range]
              omega
            · intro uv _
              dsimp
              rw [Nat.add_sub_cancel_left]
        _ ≤ ∑ uv ∈ range (N - 2) ×ˢ range N, (e uv.1 * t ^ uv.1) * (yp uv.2 * t ^ uv.2) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun uv _ _ => mul_nonneg (mul_nonneg (he _) (pow_nonneg ht0 _))
                (mul_nonneg (hyp_nn _) (pow_nonneg ht0 _)))
        _ = (∑ k ∈ range (N - 2), e k * t ^ k) * P t := by
            dsimp [P]
            rw [sum_product, sum_mul]
            exact sum_congr rfl fun k _ => by dsimp; exact (mul_sum _ _ _).symm
        _ ≤ E t * P t := by
            refine mul_le_mul_of_nonneg_right ?_
              (sum_nonneg fun n _ => mul_nonneg (hyp_nn n) (pow_nonneg ht0 n))
            exact (he_sum t ht0 ht1).sum_le_tsum (range (N - 2))
              fun k _ => mul_nonneg (he k) (pow_nonneg ht0 k)
  let W (t : ℝ) : ℝ := P t + (1 - t) * P1 t
  let ψ (t : ℝ) : ℝ := C₂ * ((1 - t) * Real.log (1 - t) + 2 * t)
  let Φ (t : ℝ) : ℝ := W t * Real.exp (-ψ t)
  have hW0 : W 0 ≤ 1 + a 0 := by
    have hP0 : P 0 ≤ 1 := by
      dsimp only [P]
      rcases N with _ | N'
      · simp
      · rw [sum_range_succ' (fun n => yp n * (0 : ℝ) ^ n)]
        simp [yp, yMajorant]
    have hP10 : P1 0 ≤ a 0 := by
      dsimp only [P1]
      rcases N with _ | _ | N'
      · simpa using ha0
      · simp [ha0]
      · rw [sum_range_succ' (fun n => (n : ℝ) * yp n * (0 : ℝ) ^ (n - 1))]
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ' (fun n => ((n + 1 : ℕ) : ℝ) * yp (n + 1) * (0 : ℝ) ^ n)]
        simp [yp, yMajorant]
    dsimp [W]; linarith
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_le : ∀ t : ℝ, 0 ≤ t → t < 1 → ψ t ≤ 2 * C₂ := by
    intro t ht0 ht1
    dsimp [ψ]
    have hlog : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have h1 : (1 - t) * Real.log (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog
    nlinarith
  have hΦ_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht0 ht1
    have hW_d : HasDerivAt W ((1 - t) * P2 t) t := by
      have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd_prod := hd_sub.mul (hP1_deriv t)
      have hadd := (hP_deriv t).add hd_prod
      have hval : P1 t + ((-1) * P1 t + (1 - t) * P2 t) = (1 - t) * P2 t := by ring
      rwa [hval] at hadd
    have hψ_d : HasDerivAt ψ (C₂ * (1 - Real.log (1 - t))) t := by
      have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t :=
        hd_sub.log (by linarith)
      have hd_mul := hd_sub.mul hd_log
      have hd_2t : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) t :=
        (hasDerivAt_id' t).const_mul (2 : ℝ)
      have htot := (hd_mul.add hd_2t).const_mul C₂
      have hne : 1 - t ≠ 0 := by linarith
      have hval : C₂ * (((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) + 2 * 1) =
          C₂ * (1 - Real.log (1 - t)) := by field_simp [hne]; ring
      rwa [hval] at htot
    have hexp_d : HasDerivAt (fun x => Real.exp (-ψ x)) (-C₂ * (1 - Real.log (1 - t)) * Real.exp (-ψ t)) t := by
      have hneg : HasDerivAt (fun x => -ψ x) (-(C₂ * (1 - Real.log (1 - t)))) t := hψ_d.neg
      have hexp := hneg.exp
      have hval : Real.exp (-ψ t) * -(C₂ * (1 - Real.log (1 - t))) =
          -C₂ * (1 - Real.log (1 - t)) * Real.exp (-ψ t) := by ring
      rwa [hval] at hexp
    refine ⟨((1 - t) * P2 t - C₂ * (1 - Real.log (1 - t)) * W t) * Real.exp (-ψ t), ?_, ?_⟩
    · have hprod := hW_d.mul hexp_d
      have hval : (1 - t) * P2 t * Real.exp (-ψ t) +
          W t * (-C₂ * (1 - Real.log (1 - t)) * Real.exp (-ψ t)) =
          ((1 - t) * P2 t - C₂ * (1 - Real.log (1 - t)) * W t) * Real.exp (-ψ t) := by ring
      rwa [hval] at hprod
    · refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
      have hP_nn : 0 ≤ P t := sum_nonneg fun n _ => mul_nonneg (hyp_nn n) (pow_nonneg ht0 n)
      have hP1_nn : 0 ≤ P1 t := sum_nonneg fun n _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hyp_nn n)) (pow_nonneg ht0 _)
      have hPW : P t ≤ W t := by
        dsimp [W]
        linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hP1_nn]
      have h1 : (1 - t) * P2 t ≤ (1 - t) * (E t * P t) :=
        mul_le_mul_of_nonneg_left (hP2_le t ht0 ht1) (by linarith)
      have h2 : (1 - t) * E t ≤ C₂ * (1 - Real.log (1 - t)) :=
        (le_div_iff₀' (by linarith : 0 < 1 - t)).mp (hE_ub t ht0 ht1)
      have h3 : (1 - t) * (E t * P t) ≤ C₂ * (1 - Real.log (1 - t)) * P t := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h2 hP_nn
      have hL_nn : 0 ≤ C₂ * (1 - Real.log (1 - t)) :=
        mul_nonneg hC2.le
          (by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)])
      have h4 : C₂ * (1 - Real.log (1 - t)) * P t ≤ C₂ * (1 - Real.log (1 - t)) * W t :=
        mul_le_mul_of_nonneg_left hPW hL_nn
      linarith
  have hP_le_MY : ∀ t : ℝ, 0 ≤ t → t < 1 → P t ≤ M_Y := by
    intro t ht0 ht1
    choose d hd hd_le using fun s (hs : s ∈ Set.Icc 0 t) =>
      hΦ_deriv s hs.1 (hs.2.trans_lt ht1)
    have hmvt : Φ t - Φ 0 ≤ 0 * (t - 0) :=
      mvt_le_of_hasDerivAt_le (f := Φ) (f' := fun s => if h : s ∈ Set.Icc 0 t then d s h else 0)
        ht0
        (fun s hs => by simp only [dif_pos hs]; exact hd s hs)
        (fun s hs => by simp only [dif_pos hs]; exact hd_le s hs)
    have hΦ_le : Φ t ≤ 1 + a 0 := by
      dsimp [Φ] at hmvt
      rw [hψ0, neg_zero, Real.exp_zero, mul_one] at hmvt
      linarith
    have hW_le : W t ≤ (1 + a 0) * Real.exp (ψ t) := by
      have := mul_le_mul_of_nonneg_right hΦ_le (Real.exp_pos (ψ t)).le
      dsimp [Φ] at this
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
    have hP1_nn : 0 ≤ P1 t := sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hyp_nn n)) (pow_nonneg ht0 _)
    have hPW : P t ≤ W t := by
      dsimp [W]; linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) hP1_nn]
    calc
      P t ≤ W t := hPW
      _ ≤ (1 + a 0) * Real.exp (ψ t) := hW_le
      _ ≤ (1 + a 0) * Real.exp (2 * C₂) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hψ_le t ht0 ht1)) (by linarith)
  have hP_cont : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) := by
    have hc : Continuous P := continuous_finsetSum _ fun n _ =>
      continuous_const.mul (continuous_pow n)
    exact hc.continuousWithinAt
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hP1_le : P 1 ≤ M_Y := by
    refine le_of_tendsto hP_cont ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hP_le_MY t ht.1.le ht.2
  simpa [P] using hP1_le

end A398540Mod2

namespace A398540Mod3

open Filter Topology Finset

-- Self-contained bridge of already-verified Mod2 power series & MVT helpers
section Mod2Bridge

lemma mvt_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Set.Icc a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hle t (interior_subset ht))
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab

lemma linear_pow_le {r δ : ℝ} (_hr : 0 ≤ r) (hδ : 0 < δ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * r ^ n ≤ δ⁻¹ * (r + δ) ^ (n + 1) := by
  have hmem : n ∈ range (n + 2) := mem_range.mpr (by omega)
  have hle : r ^ n * δ ^ (n + 1 - n) * ((n + 1).choose n : ℝ) ≤
      ∑ k ∈ range (n + 2), r ^ k * δ ^ (n + 1 - k) * ((n + 1).choose k : ℝ) :=
    single_le_sum (f := fun k => r ^ k * δ ^ (n + 1 - k) * ((n + 1).choose k : ℝ))
      (fun _ _ => by positivity) hmem
  rw [← add_pow, show n + 1 - n = 1 by omega, pow_one, Nat.choose_succ_self_right] at hle
  rw [le_inv_mul_iff₀ hδ]
  nlinarith

lemma quad_pow_le {r δ : ℝ} (_hr : 0 ≤ r) (hδ : 0 < δ) (m : ℕ) :
    (((m + 2).choose 2 : ℕ) : ℝ) * r ^ m ≤ (δ ^ 2)⁻¹ * (r + δ) ^ (m + 2) := by
  have hmem : m ∈ range (m + 3) := mem_range.mpr (by omega)
  have hle : r ^ m * δ ^ (m + 2 - m) * ((m + 2).choose m : ℝ) ≤
      ∑ k ∈ range (m + 3), r ^ k * δ ^ (m + 2 - k) * ((m + 2).choose k : ℝ) :=
    single_le_sum (f := fun k => r ^ k * δ ^ (m + 2 - k) * ((m + 2).choose k : ℝ))
      (fun _ _ => by positivity) hmem
  have hsymm : (m + 2).choose m = (m + 2).choose 2 := by
    simpa [show m + 2 - m = 2 by omega] using (Nat.choose_symm (by omega : m ≤ m + 2)).symm
  rw [← add_pow, show m + 2 - m = 2 by omega, hsymm] at hle
  rw [le_inv_mul_iff₀ (pow_pos hδ 2)]
  nlinarith

lemma summable_deriv_series {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => ((n + 1 : ℕ) : ℝ) * ‖u (n + 1)‖ * r ^ n) := by
  let δ := (1 - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ1 : r + δ < 1 := by dsimp [δ]; linarith
  have hsum : Summable (fun n => ‖u (n + 1)‖ * (r + δ) ^ (n + 1)) :=
    (hu (r + δ) (by linarith) hρ1).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hsum.mul_left δ⁻¹)
  have hb := linear_pow_le hr0 hδ n
  calc
    ((n + 1 : ℕ) : ℝ) * ‖u (n + 1)‖ * r ^ n
      = ‖u (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * r ^ n) := by ring
    _ ≤ ‖u (n + 1)‖ * (δ⁻¹ * (r + δ) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = δ⁻¹ * (‖u (n + 1)‖ * (r + δ) ^ (n + 1)) := by ring

lemma summable_quad_series {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable (fun m => ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) := by
  let δ := (1 - ρ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hρ' : ρ + δ < 1 := by dsimp [δ]; linarith
  have hsum : Summable (fun m => ‖u (m + 2)‖ * (ρ + δ) ^ (m + 2)) :=
    (hu (ρ + δ) (by linarith) hρ').comp_injective (fun a b h => by omega)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hsum.mul_left (δ ^ 2)⁻¹)
  have hb := quad_pow_le hρ0 hδ m
  calc
    ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m
      = ‖u (m + 2)‖ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) := by ring
    _ ≤ ‖u (m + 2)‖ * ((δ ^ 2)⁻¹ * (ρ + δ) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = (δ ^ 2)⁻¹ * (‖u (m + 2)‖ * (ρ + δ) ^ (m + 2)) := by ring

lemma pow_taylor_rem_bound {z w : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (m : ℕ) :
    ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖ ≤
      (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2 := by
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans hz
  induction m with
  | zero =>
    have hid : w ^ 2 - z ^ 2 - ((2 : ℕ) : ℂ) * z ^ 1 * (w - z) = (w - z) ^ 2 := by
      push_cast; ring
    rw [hid, norm_pow, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, one_mul]
  | succ m ih =>
    have hid : w ^ (m + 3) - z ^ (m + 3) - ((m + 3 : ℕ) : ℂ) * z ^ (m + 2) * (w - z) =
        w * (w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)) +
        ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z) ^ 2 := by
      push_cast; ring
    have hch : (((m + 3).choose 2 : ℕ) : ℝ) = (((m + 2).choose 2 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) := by
      rw [show m + 3 = (m + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have h1 : ‖w‖ * ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖ ≤
        ρ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) :=
      mul_le_mul hw ih (norm_nonneg _) hρ
    have h2 : ((m + 2 : ℕ) : ℝ) * ‖z‖ ^ (m + 1) * ‖w - z‖ ^ 2 ≤
        ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := by
      gcongr
    calc
      _ ≤ ρ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) +
            ((m + 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := add_le_add h1 h2
      _ = (((m + 3).choose 2 : ℕ) : ℝ) * ρ ^ (m + 1) * ‖w - z‖ ^ 2 := by
          rw [hch, pow_succ]; ring

theorem hasDerivAt_powerSeries_complex {u : ℕ → ℂ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖u n‖ * r ^ n))
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w : ℂ => ∑' n, u n * w ^ n)
      (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) z := by
  let ρ := (1 + ‖z‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hzρ : ‖z‖ < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hQ := summable_quad_series hu hρ0 hρ1
  let M := ∑' m, ‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    ((Asymptotics.isLittleO_pow_sub_sub z (by decide : 1 < 2)).mono le_rfl)
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, Metric.eventually_nhds_iff.mpr ⟨ρ - ‖z‖, by linarith, fun w hw => ?_⟩⟩
  have hwρ : ‖w‖ ≤ ρ := by
    have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
    rw [dist_eq_norm] at hw
    linarith
  have hsum_w : Summable (fun n => u n * w ^ n) := by
    refine Summable.of_norm ((hu ρ hρ0 hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwρ n) (norm_nonneg _)
  have hsum_z : Summable (fun n => u n * z ^ n) := by
    refine Summable.of_norm ((hu ρ hρ0 hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzρ.le n) (norm_nonneg _)
  have hsum_d : Summable (fun n => ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) := by
    refine Summable.of_norm ((summable_deriv_series hu (norm_nonneg z) hz).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have hsum_d' : Summable (fun n => (((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z)) :=
    hsum_d.mul_right (w - z)
  have hshift_w := hsum_w.sum_add_tsum_nat_add 2
  have hshift_z := hsum_z.sum_add_tsum_nat_add 2
  have hshift_d := hsum_d'.sum_add_tsum_nat_add 1
  have hd_mul : (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z) =
      ∑' n, (((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) * (w - z) := (hsum_d.tsum_mul_right (w - z)).symm
  let rem (m : ℕ) : ℂ :=
    u (m + 2) * (w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z))
  have hrem_eq : (∑' n, u n * w ^ n) - (∑' n, u n * z ^ n) -
      (w - z) • (∑' n, ((n + 1 : ℕ) : ℂ) * u (n + 1) * z ^ n) = ∑' m, rem m := by
    rw [smul_eq_mul, mul_comm (w - z), hd_mul, ← hshift_w, ← hshift_z, ← hshift_d]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, mul_one,
      Nat.cast_one, one_mul]
    have h1 := (hsum_w.comp_injective (add_left_injective 2)).tsum_sub
      (hsum_z.comp_injective (add_left_injective 2))
    have h2 := ((hsum_w.comp_injective (add_left_injective 2)).sub
      (hsum_z.comp_injective (add_left_injective 2))).tsum_sub
      (hsum_d'.comp_injective (add_left_injective 1))
    dsimp only [Function.comp_def] at h1 h2
    have hfun : (fun m => u (m + 2) * w ^ (m + 2) - u (m + 2) * z ^ (m + 2) -
        (((m + 1 + 1 : ℕ) : ℂ) * u (m + 1 + 1) * z ^ (m + 1)) * (w - z)) = rem := by
      ext m; dsimp [rem]; push_cast; ring
    rw [← hfun, h2, h1]
    ring
  rw [hrem_eq, norm_pow, norm_norm]
  have hrem_norm : ∀ m, ‖rem m‖ ≤
      (‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) * ‖w - z‖ ^ 2 := by
    intro m
    dsimp [rem]
    rw [norm_mul]
    calc
      ‖u (m + 2)‖ * ‖w ^ (m + 2) - z ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * z ^ (m + 1) * (w - z)‖
        ≤ ‖u (m + 2)‖ * ((((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m * ‖w - z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (pow_taylor_rem_bound hzρ.le hwρ m) (norm_nonneg _)
      _ = _ := by ring
  have hrem_sum : Summable (fun m => ‖rem m‖) :=
    (hQ.mul_right (‖w - z‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) hrem_norm
  calc
    ‖∑' m, rem m‖ ≤ ∑' m, ‖rem m‖ := norm_tsum_le_tsum_norm hrem_sum
    _ ≤ ∑' m, (‖u (m + 2)‖ * (((m + 2).choose 2 : ℕ) : ℝ) * ρ ^ m) * ‖w - z‖ ^ 2 :=
        hrem_sum.tsum_le_tsum hrem_norm (hQ.mul_right (‖w - z‖ ^ 2))
    _ = M * ‖w - z‖ ^ 2 := hQ.tsum_mul_right _

theorem hasDerivAt_powerSeries_real {u : ℕ → ℝ}
    (hu : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |u n| * r ^ n))
    {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun t : ℝ => ∑' n, u n * t ^ n)
      (∑' n, ((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n) x := by
  have huC : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖(u n : ℂ)‖ * r ^ n) := by
    intro r hr0 hr1
    simpa [Complex.norm_real, Real.norm_eq_abs] using hu r hr0 hr1
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hdC := hasDerivAt_powerSeries_complex huC hxC
  have hcomp : HasDerivAt (fun t : ℝ => ∑' n, (u n : ℂ) * (t : ℂ) ^ n)
      ((∑' n, ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) * 1) x :=
    hdC.comp x Complex.ofRealCLM.hasDerivAt
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hcomp
  have hfun : (Complex.reCLM ∘ fun t : ℝ => ∑' n, (u n : ℂ) * (t : ℂ) ^ n) =
      fun t : ℝ => ∑' n, u n * t ^ n := by
    ext t
    dsimp
    have : (fun n => (u n : ℂ) * (t : ℂ) ^ n) = fun n => ((u n * t ^ n : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [this, ← Complex.ofReal_tsum]
    rfl
  have hval : Complex.reCLM ((∑' n, ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) * 1) =
      ∑' n, ((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n := by
    rw [mul_one]
    have : (fun n => ((n + 1 : ℕ) : ℂ) * (u (n + 1) : ℂ) * (x : ℂ) ^ n) =
        fun n => ((((n + 1 : ℕ) : ℝ) * u (n + 1) * x ^ n : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [this, ← Complex.ofReal_tsum]
    rfl
  rwa [hfun, hval] at hre

lemma tsum_cauchy_mul_complex {u w : ℕ → ℂ}
    (hu : Summable (fun n => ‖u n‖)) (hw : Summable (fun n => ‖w n‖)) :
    Summable (fun m => ∑ i ∈ range (m + 1), u i * w (m - i)) ∧
      (∑' m, ∑ i ∈ range (m + 1), u i * w (m - i)) = (∑' i, u i) * (∑' j, w j) := by
  have hu' : Summable u := Summable.of_norm hu
  have hw' : Summable w := Summable.of_norm hw
  have hnorm : Summable (fun p : ℕ × ℕ => ‖u p.1 * w p.2‖) := by
    simp_rw [norm_mul]
    exact Summable.mul_of_nonneg hu hw (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact ⟨summable_sum_mul_range_of_summable_mul (Summable.of_norm hnorm),
    (hu'.tsum_mul_tsum_eq_tsum_sum_range hw' (Summable.of_norm hnorm)).symm⟩

end Mod2Bridge

-- 1. Calculus and trig-free unit-circle helpers

lemma norm_sub_le_of_hasDerivAt_le {f f' : ℝ → ℂ} {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hf' : ∀ x ∈ Set.Ico a b, HasDerivAt f (f' x) x)
    (hB : ContinuousOn B (Set.Icc a b))
    (hB' : ∀ x ∈ Set.Ico a b, HasDerivAt B (B' x) x)
    (hbound : ∀ x ∈ Set.Ico a b, ‖f' x‖ ≤ B' x) :
    ‖f b - f a‖ ≤ B b - B a := by
  let g : ℝ → ℂ := fun x => f x - f a
  let G : ℝ → ℝ := fun x => B x - B a
  have hg : ContinuousOn g (Set.Icc a b) := hf.sub continuousOn_const
  have hg' : ∀ x ∈ Set.Ico a b, HasDerivWithinAt g (f' x) (Set.Ici x) x :=
    fun x hx => ((hf' x hx).sub_const (f a)).hasDerivWithinAt
  have hG : ContinuousOn G (Set.Icc a b) := hB.sub continuousOn_const
  have hG' : ∀ x ∈ Set.Ico a b, HasDerivWithinAt G (B' x) (Set.Ici x) x :=
    fun x hx => ((hB' x hx).sub_const (B a)).hasDerivWithinAt
  have ha0 : ‖g a‖ ≤ G a := by simp [g, G]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' hg hg' ha0 hG hG' hbound
    (Set.right_mem_Icc.mpr hab)

lemma one_sub_log_le_rpow {x p : ℝ} (hx : 0 < x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - Real.log x ≤ (1 / p) * x ^ (-p) := by
  have hy : 0 < x ^ (-p) := Real.rpow_pos_of_pos hx (-p)
  have hlog : Real.log (x ^ (-p)) ≤ x ^ (-p) - 1 := Real.log_le_sub_one_of_pos hy
  rw [Real.log_rpow hx (-p)] at hlog
  have hp_inv : 1 ≤ 1 / p := one_le_one_div hp0 hp1
  have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / p)
  have hcancel : (1 / p) * (-p * Real.log x) = - Real.log x := by field_simp [hp0.ne']
  rw [hcancel, mul_sub, mul_one] at hm
  linarith

lemma continuous_neg_div_one_sub_rpow {C p : ℝ} (hp : 0 < p) :
    Continuous (fun t : ℝ => -(C / p) * (1 - t) ^ p) :=
  continuous_const.mul ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp.le)

lemma hasDerivAt_neg_div_one_sub_rpow {C p t : ℝ} (hp : 0 < p) (ht : t < 1) :
    HasDerivAt (fun x : ℝ => -(C / p) * (1 - x) ^ p) (C * (1 - t) ^ (p - 1)) t := by
  have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
  have hd_rpow : HasDerivAt (fun y : ℝ => y ^ p) (p * (1 - t) ^ (p - 1)) (1 - t) :=
    Real.hasDerivAt_rpow_const (Or.inl (by linarith : 1 - t ≠ 0))
  have hcomp : HasDerivAt (fun x : ℝ => (1 - x) ^ p) ((p * (1 - t) ^ (p - 1)) * (-1)) t :=
    hd_rpow.comp t hd_sub
  have hmul := hcomp.const_mul (-(C / p))
  have hval : -(C / p) * (p * (1 - t) ^ (p - 1) * -1) = C * (1 - t) ^ (p - 1) := by
    field_simp [hp.ne']
  rwa [hval] at hmul

lemma two_mul_one_sub_re_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    2 * (1 - w.re) = ‖1 - w‖ ^ 2 := by
  have hsq1 : w.re * w.re + w.im * w.im = 1 := by
    have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
    simpa [Complex.normSq_apply] using h1
  have hsq2 : ‖1 - w‖ ^ 2 = (1 - w.re) * (1 - w.re) + (-w.im) * (-w.im) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
  rw [hsq2]
  linarith

lemma unit_d_bounds {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let d : ℕ → ℝ := fun n => 1 - (ζ ^ (n + 1)).re
    (∀ n, 0 ≤ d n ∧ d n ≤ 2) ∧
    (∀ i j, d (i + j + 1) ≤ 2 * (d i + d j)) ∧
    (∀ m, ‖1 - ζ‖ ^ 2 / 4 ≤ d (m + 1) + d m) := by
  intro d
  have hpow_norm : ∀ k : ℕ, ‖ζ ^ k‖ = 1 := fun k => by rw [norm_pow, hζ, one_pow]
  have hd_eq : ∀ n : ℕ, 2 * d n = ‖1 - ζ ^ (n + 1)‖ ^ 2 :=
    fun n => two_mul_one_sub_re_of_norm_one (hpow_norm (n + 1))
  refine ⟨fun n => ?_, fun i j => ?_, fun m => ?_⟩
  · have hre_le : |(ζ ^ (n + 1)).re| ≤ 1 := by
      have := Complex.abs_re_le_norm (ζ ^ (n + 1))
      rwa [hpow_norm] at this
    rw [abs_le] at hre_le
    dsimp [d]
    exact ⟨by linarith, by linarith⟩
  · have hid : (1 : ℂ) - ζ ^ (i + j + 1 + 1) =
        (1 - ζ ^ (i + 1)) + ζ ^ (i + 1) * (1 - ζ ^ (j + 1)) := by
      rw [show i + j + 1 + 1 = (i + 1) + (j + 1) by omega, pow_add]
      ring
    have htri : ‖1 - ζ ^ (i + j + 1 + 1)‖ ≤ ‖1 - ζ ^ (i + 1)‖ + ‖1 - ζ ^ (j + 1)‖ := by
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hpow_norm, one_mul]
    have hsq : ‖1 - ζ ^ (i + j + 1 + 1)‖ ^ 2 ≤
        2 * (‖1 - ζ ^ (i + 1)‖ ^ 2 + ‖1 - ζ ^ (j + 1)‖ ^ 2) := by
      have hnn := norm_nonneg (1 - ζ ^ (i + j + 1 + 1))
      have h1 : ‖1 - ζ ^ (i + j + 1 + 1)‖ ^ 2 ≤ (‖1 - ζ ^ (i + 1)‖ + ‖1 - ζ ^ (j + 1)‖) ^ 2 :=
        pow_le_pow_left₀ hnn htri 2
      have h2 : 0 ≤ (‖1 - ζ ^ (i + 1)‖ - ‖1 - ζ ^ (j + 1)‖) ^ 2 := sq_nonneg _
      nlinarith
    have := hd_eq (i + j + 1)
    have := hd_eq i
    have := hd_eq j
    linarith
  · have hid : (1 : ℂ) - ζ = (1 - ζ ^ (m + 1 + 1)) - ζ * (1 - ζ ^ (m + 1)) := by
      rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
      ring
    have htri : ‖1 - ζ‖ ≤ ‖1 - ζ ^ (m + 1 + 1)‖ + ‖1 - ζ ^ (m + 1)‖ := by
      rw [hid]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, hζ, one_mul]
    have hsq : ‖1 - ζ‖ ^ 2 ≤ 2 * (‖1 - ζ ^ (m + 1 + 1)‖ ^ 2 + ‖1 - ζ ^ (m + 1)‖ ^ 2) := by
      have h1 : ‖1 - ζ‖ ^ 2 ≤ (‖1 - ζ ^ (m + 1 + 1)‖ + ‖1 - ζ ^ (m + 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖1 - ζ ^ (m + 1 + 1)‖ - ‖1 - ζ ^ (m + 1)‖) ^ 2 := sq_nonneg _
      nlinarith
    have := hd_eq (m + 1)
    have := hd_eq m
    linarith

-- 2. Complex disk continuation, ODE identities, exp(-J_ℂ) formula, and 15/16-Hölder continuity

lemma disk_Y_ode_and_holder
    {a e y : ℕ → ℝ} {C₂ : ℝ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (he_nn : ∀ m, 0 ≤ e m)
    (he_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m => e m * r ^ m))
    (hy0 : y 0 = 1)
    (hy_rec1 : ∀ n : ℕ, ((n : ℝ) + 1) * y (n + 1) = - ∑ i ∈ range (n + 1), a i * y (n - i))
    (hy_rec2 : ∀ n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * y (n + 2) =
      ∑ k ∈ range (n + 1), e k * y (n - k))
    (hy_sum : Summable (fun n => |y n|))
    (hC2 : 0 < C₂)
    (hA_lb : ∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r)⁻¹ ≤ ∑' n, a n * r ^ n)
    (hE_ub : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∑' m, e m * r ^ m) ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r)) :
    let YC : ℂ → ℂ := fun z => ∑' n, (y n : ℂ) * z ^ n
    let YC1 : ℂ → ℂ := fun z => ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n
    let YC2 : ℂ → ℂ := fun z =>
      ∑' n, ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * z ^ n
    let AC : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n
    let JC : ℂ → ℂ := fun z => ∑' n, ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * z ^ (n + 1)
    let EC : ℂ → ℂ := fun z => ∑' m, (e m : ℂ) * z ^ m
    let M_Y : ℝ := ∑' n, |y n|
    0 < M_Y ∧
    ContinuousOn YC (Metric.closedBall (0 : ℂ) 1) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → ‖YC z‖ ≤ M_Y) ∧
    (∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt YC (YC1 z) z ∧
      HasDerivAt YC1 (YC2 z) z ∧
      HasDerivAt JC (AC z) z ∧
      YC1 z = - AC z * YC z ∧
      YC2 z = EC z * YC z ∧
      YC z = Complex.exp (- JC z) ∧
      YC z ≠ 0 ∧
      ‖EC z‖ ≤ C₂ * (1 - Real.log (1 - ‖z‖)) / (1 - ‖z‖)) ∧
    YC 1 = 0 ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖YC1 z‖ ≤ C₃ * (1 - Real.log (1 - ‖z‖)) ^ 2) ∧
    (∃ C_H : ℝ, 0 < C_H ∧ ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖YC z - YC w‖ ≤ C_H * ‖z - w‖ ^ (15 / 16 : ℝ)) := by
  intro YC YC1 YC2 AC JC EC M_Y
  have hMY_pos : 0 < M_Y := by
    have h0 : |y 0| ≤ M_Y := hy_sum.le_tsum 0 fun _ _ => abs_nonneg _
    rw [hy0, abs_one] at h0
    linarith
  have hYC_cont : ContinuousOn YC (Metric.closedBall (0 : ℂ) 1) := by
    refine continuousOn_tsum
      (fun n => continuousOn_const.mul (continuous_pow n).continuousOn) hy_sum fun n z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
  have hYC_le : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖YC z‖ ≤ M_Y := by
    intro z hz
    have hterm : ∀ n, ‖(y n : ℂ) * z ^ n‖ ≤ |y n| := fun n => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    have hsum : Summable (fun n => ‖(y n : ℂ) * z ^ n‖) :=
      hy_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hy_sum)
  have hu_Y : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖(y n : ℂ)‖ * r ^ n) := by
    intro r hr0 hr1
    refine hy_sum.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hr0 hr1.le)
  have hu_Y1 : ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n => ‖((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ)‖ * r ^ n) := by
    intro r hr0 hr1
    have hd := summable_deriv_series hu_Y hr0 hr1
    refine hd.congr fun n => ?_
    rw [norm_mul, Complex.norm_natCast]
  let uJ : ℕ → ℂ
    | 0 => 0
    | n + 1 => ((a n / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu_J : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖uJ n‖ * r ^ n) := by
    intro r hr0 hr1
    rw [← summable_nat_add_iff 1]
    have hsum_a : Summable (fun n => a n * r ^ (n + 1)) := by
      have : (fun n => a n * r ^ (n + 1)) = fun n => r * (a n * r ^ n) := by
        ext n; rw [pow_succ]; ring
      rw [this]
      exact (ha_sum r hr0 hr1).mul_left r
    refine hsum_a.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    dsimp [uJ]
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (ha_pos n) (by positivity))]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 _)
    exact div_le_self (ha_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hJC_eq : ∀ z : ℂ, ‖z‖ < 1 → (∑' n, uJ n * z ^ n) = JC z := by
    intro z hz
    have hs : Summable (fun n => uJ n * z ^ n) := by
      refine Summable.of_norm ((hu_J ‖z‖ (norm_nonneg z) hz).congr fun n => ?_)
      rw [norm_mul, norm_pow]
    rw [hs.tsum_eq_zero_add]
    simp [uJ, JC]
  have hdisk : ∀ z : ℂ, ‖z‖ < 1 →
      HasDerivAt YC (YC1 z) z ∧
      HasDerivAt YC1 (YC2 z) z ∧
      HasDerivAt JC (AC z) z ∧
      YC1 z = - AC z * YC z ∧
      YC2 z = EC z * YC z ∧
      ‖EC z‖ ≤ C₂ * (1 - Real.log (1 - ‖z‖)) / (1 - ‖z‖) := by
    intro z hz
    have hdY : HasDerivAt YC (YC1 z) z := hasDerivAt_powerSeries_complex hu_Y hz
    have hdY1 : HasDerivAt YC1 (YC2 z) z := by
      have hd := hasDerivAt_powerSeries_complex hu_Y1 hz
      have hval : (∑' n, ((n + 1 : ℕ) : ℂ) * (((n + 1 + 1 : ℕ) : ℂ) * (y (n + 1 + 1) : ℂ)) * z ^ n) =
          YC2 z := by
        dsimp [YC2]
        exact tsum_congr fun n => by ring
      rwa [hval] at hd
    have hdJ : HasDerivAt JC (AC z) z := by
      have hd := hasDerivAt_powerSeries_complex hu_J hz
      have hval : (∑' n, ((n + 1 : ℕ) : ℂ) * uJ (n + 1) * z ^ n) = AC z := by
        dsimp [AC, uJ]
        refine tsum_congr fun n => ?_
        have hne : ((n : ℂ) + 1) ≠ 0 := by
          exact_mod_cast (by positivity : ((n : ℝ) + 1) ≠ 0)
        push_cast
        field_simp [hne]
      rw [hval] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds z (by linarith : 0 < 1 - ‖z‖)] with w hw
      have hw1 : ‖w‖ < 1 := by
        have : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by simpa using norm_add_le z (w - z)
        rw [Metric.mem_ball, dist_eq_norm] at hw
        linarith
      exact (hJC_eq w hw1).symm
    have hnorm_a : Summable (fun n => ‖(a n : ℂ) * z ^ n‖) := by
      refine (ha_sum ‖z‖ (norm_nonneg z) hz).congr fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos n)]
    have hnorm_y : Summable (fun n => ‖(y n : ℂ) * z ^ n‖) := by
      refine (hu_Y ‖z‖ (norm_nonneg z) hz).congr fun n => ?_
      rw [norm_mul, norm_pow]
    have hnorm_e : Summable (fun m => ‖(e m : ℂ) * z ^ m‖) := by
      refine (he_sum ‖z‖ (norm_nonneg z) hz).congr fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (he_nn m)]
    have hc1 := (tsum_cauchy_mul_complex hnorm_a hnorm_y).2
    have hYC1_eq : YC1 z = - AC z * YC z := by
      rw [neg_mul, ← neg_eq_iff_eq_neg, ← hc1]
      dsimp [YC1]
      have h1 : - ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n =
          ∑' n, (- (((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n)) := tsum_neg.symm
      rw [h1]
      refine tsum_congr fun n => ?_
      have hr1 := congrArg (fun x : ℝ => (x : ℂ) * z ^ n) (hy_rec1 n)
      have hlhs : ((((n : ℝ) + 1) * y (n + 1) : ℝ) : ℂ) * z ^ n =
          ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n := by push_cast; ring
      have hrhs : ((- ∑ i ∈ range (n + 1), a i * y (n - i) : ℝ) : ℂ) * z ^ n =
          - ∑ i ∈ range (n + 1), ((a i : ℂ) * z ^ i) * ((y (n - i) : ℂ) * z ^ (n - i)) := by
        push_cast
        rw [neg_mul, Finset.sum_mul]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hpow : z ^ n = z ^ i * z ^ (n - i) := by
          rw [← pow_add, show i + (n - i) = n by omega]
        rw [hpow]; ring
      rw [hlhs, hrhs] at hr1
      rw [hr1, neg_neg]
    have hc2 := (tsum_cauchy_mul_complex hnorm_e hnorm_y).2
    have hYC2_eq : YC2 z = EC z * YC z := by
      rw [← hc2]
      dsimp [YC2]
      refine tsum_congr fun n => ?_
      have hr2 := congrArg (fun x : ℝ => (x : ℂ) * z ^ n) (hy_rec2 n)
      have hlhs : ((((n : ℝ) + 1) * ((n : ℝ) + 2) * y (n + 2) : ℝ) : ℂ) * z ^ n =
          ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * z ^ n := by push_cast; ring
      have hrhs : ((∑ k ∈ range (n + 1), e k * y (n - k) : ℝ) : ℂ) * z ^ n =
          ∑ k ∈ range (n + 1), ((e k : ℂ) * z ^ k) * ((y (n - k) : ℂ) * z ^ (n - k)) := by
        push_cast
        rw [Finset.sum_mul]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        have hpow : z ^ n = z ^ k * z ^ (n - k) := by
          rw [← pow_add, show k + (n - k) = n by omega]
        rw [hpow]; ring
      rwa [hlhs, hrhs] at hr2
    have hEC_le : ‖EC z‖ ≤ C₂ * (1 - Real.log (1 - ‖z‖)) / (1 - ‖z‖) := by
      have h1 : ‖EC z‖ ≤ ∑' m, ‖(e m : ℂ) * z ^ m‖ := norm_tsum_le_tsum_norm hnorm_e
      have h2 : (∑' m, ‖(e m : ℂ) * z ^ m‖) = ∑' m, e m * ‖z‖ ^ m := by
        refine tsum_congr fun m => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (he_nn m)]
      rw [h2] at h1
      exact h1.trans (hE_ub ‖z‖ (norm_nonneg z) hz)
    exact ⟨hdY, hdY1, hdJ, hYC1_eq, hYC2_eq, hEC_le⟩
  have hexp : ∀ z : ℂ, ‖z‖ < 1 → YC z = Complex.exp (- JC z) ∧ YC z ≠ 0 := by
    intro z hz
    let g : ℝ → ℂ := fun t => YC ((t : ℂ) * z) * Complex.exp (JC ((t : ℂ) * z))
    have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have htz : ‖(t : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg z]
      rcases hdisk ((t : ℂ) * z) htz with ⟨hdY, _, hdJ, hYC1_eq, _, _⟩
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
      have hd1 : HasDerivAt (fun s : ℝ => YC ((s : ℂ) * z)) (YC1 ((t : ℂ) * z) * z) t := by
        simpa [Function.comp_def] using hdY.comp t hlin
      have hd2 : HasDerivAt (fun s : ℝ => JC ((s : ℂ) * z)) (AC ((t : ℂ) * z) * z) t := by
        simpa [Function.comp_def] using hdJ.comp t hlin
      have hd3 : HasDerivAt (fun s : ℝ => Complex.exp (JC ((s : ℂ) * z)))
          (Complex.exp (JC ((t : ℂ) * z)) * (AC ((t : ℂ) * z) * z)) t := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp t hd2
      have hprod := hd1.mul hd3
      have hval : (YC1 ((t : ℂ) * z) * z) * Complex.exp (JC ((t : ℂ) * z)) +
          YC ((t : ℂ) * z) * (Complex.exp (JC ((t : ℂ) * z)) * (AC ((t : ℂ) * z) * z)) = 0 := by
        rw [hYC1_eq]; ring
      rwa [hval] at hprod
    have hdiff : ‖g 1 - g 0‖ ≤ 0 * ‖(1 : ℝ) - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht => (hg_d t ht).hasDerivWithinAt)
        (fun _ _ => by simp) (convex_Icc 0 1)
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hdiff
    have hg0 : g 0 = 1 := by
      dsimp [g, YC, JC]
      rw [zero_mul]
      have hY0 : (∑' n : ℕ, (y n : ℂ) * (0 : ℂ) ^ n) = 1 := by
        rw [tsum_eq_single 0]
        · simp [hy0]
        · intro n hn; simp [zero_pow hn]
      have hJ0 : (∑' n : ℕ, ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * (0 : ℂ) ^ (n + 1)) = 0 := by
        simp
      rw [hY0, hJ0, Complex.exp_zero, mul_one]
    have hg1 : YC z * Complex.exp (JC z) = 1 := by
      simpa [g] using hdiff.trans hg0
    have heq : YC z = Complex.exp (- JC z) := by
      have := congrArg (fun w => w * Complex.exp (- JC z)) hg1
      rwa [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, one_mul] at this
    exact ⟨heq, heq.symm ▸ Complex.exp_ne_zero _⟩
  have hYC_one : YC 1 = 0 := by
    let J : ℝ → ℝ := fun r => ∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)
    have hJ_lb : ∀ r : ℝ, 0 ≤ r → r < 1 → - Real.log (1 - r) ≤ J r := by
      intro r hr0 hr1
      let f : ℝ → ℝ := fun s => - Real.log (1 - s) - J s
      have hf_d : ∀ s ∈ Set.Icc 0 r, HasDerivAt f ((1 - s)⁻¹ - (∑' n, a n * s ^ n)) s := by
        intro s hs
        have hs1 : s < 1 := hs.2.trans_lt hr1
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
        have hd_log : HasDerivAt (fun x : ℝ => - Real.log (1 - x)) ((1 - s)⁻¹) s := by
          have := (hd_sub.log (by linarith : 1 - s ≠ 0)).neg
          have hval : -((-1) / (1 - s)) = (1 - s)⁻¹ := by ring
          rwa [hval] at this
        have hsC : ‖(s : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs1
        have hdJC := (hdisk (s : ℂ) hsC).2.2.1
        have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          (hdJC.comp s Complex.ofRealCLM.hasDerivAt)
        change HasDerivAt (fun x : ℝ => (JC (x : ℂ)).re) ((AC (s : ℂ) * 1).re) s at hcomp
        have hfun : (fun x : ℝ => (JC (x : ℂ)).re) = J := by
          ext x; dsimp [JC, J]
          have : (fun n => ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (n + 1)) =
              fun n => (((a n / ((n : ℝ) + 1)) * x ^ (n + 1) : ℝ) : ℂ) := by
            ext n; push_cast; rfl
          rw [this, ← Complex.ofReal_tsum]; rfl
        have hval : (AC (s : ℂ) * 1).re = ∑' n, a n * s ^ n := by
          rw [mul_one]; dsimp [AC]
          have : (fun n => (a n : ℂ) * (s : ℂ) ^ n) =
              fun n => ((a n * s ^ n : ℝ) : ℂ) := by
            ext n; push_cast; rfl
          rw [this, ← Complex.ofReal_tsum]; rfl
        rw [hfun, hval] at hcomp
        exact hd_log.sub hcomp
      have hmvt := mvt_le_of_hasDerivAt_le (C := 0) hr0 hf_d fun s hs => by
        linarith [hA_lb s hs.1 (hs.2.trans_lt hr1)]
      have hf0 : f 0 = 0 := by simp [f, J]
      dsimp [f] at hmvt
      linarith
    have hnorm_r : ∀ r : ℝ, 0 ≤ r → r < 1 → ‖YC (r : ℂ)‖ ≤ 1 - r := by
      intro r hr0 hr1
      have hrC : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
      rw [(hexp (r : ℂ) hrC).1, Complex.norm_exp]
      have hre : (- JC (r : ℂ)).re = - J r := by
        rw [Complex.neg_re]; congr 1
        dsimp [JC, J]
        have : (fun n => ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * (r : ℂ) ^ (n + 1)) =
            fun n => (((a n / ((n : ℝ) + 1)) * r ^ (n + 1) : ℝ) : ℂ) := by
          ext n; push_cast; rfl
        rw [this, ← Complex.ofReal_tsum]; rfl
      rw [hre]
      calc
        Real.exp (- J r) ≤ Real.exp (Real.log (1 - r)) :=
          Real.exp_le_exp.mpr (by linarith [hJ_lb r hr0 hr1])
        _ = 1 - r := Real.exp_log (by linarith)
    have hcont1 : Tendsto (fun r : ℝ => ‖YC (r : ℂ)‖) (𝓝[<] 1) (𝓝 ‖YC 1‖) := by
      have hc1 : ContinuousWithinAt YC (Metric.closedBall (0 : ℂ) 1) 1 :=
        hYC_cont 1 (by simp)
      have hmap : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1)
          (𝓝[Metric.closedBall (0 : ℂ) 1] (1 : ℂ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1]
        exact hr.2.le
      exact (hc1.tendsto.comp hmap).norm
    have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hlim0 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => (1 : ℝ) - r) (𝓝[<] 1) (𝓝 ((1 : ℝ) - 1)) :=
        (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      simpa using h1
    have hle0 : ‖YC 1‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto hcont1 hlim0 ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hnorm_r r hr.1.le hr.2
    exact norm_le_zero_iff.mp hle0
  let C₃ : ℝ := a 0 + M_Y * C₂ / 2
  have hC3_pos : 0 < C₃ := by
    have := ha_pos 0
    dsimp [C₃]; positivity
  have hYC1_ub : ∀ z : ℂ, ‖z‖ < 1 → ‖YC1 z‖ ≤ C₃ * (1 - Real.log (1 - ‖z‖)) ^ 2 := by
    intro z hz
    have hYC1_0 : ‖YC1 0‖ = a 0 := by
      have h0 : YC1 0 = - AC 0 * YC 0 := (hdisk 0 (by simp)).2.2.2.1
      have hY0 : YC 0 = 1 := by
        dsimp [YC]
        rw [tsum_eq_single 0]
        · simp [hy0]
        · intro n hn; simp [zero_pow hn]
      have hA0 : AC 0 = (a 0 : ℂ) := by
        dsimp [AC]
        rw [tsum_eq_single 0]
        · simp
        · intro n hn; simp [zero_pow hn]
      rw [h0, hY0, hA0, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ha_pos 0)]
    by_cases hz0 : z = 0
    · subst hz0
      simp [C₃, hYC1_0]
      positivity
    · let r : ℝ := ‖z‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hz0
      let u : ℂ := z / (r : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u, r]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          div_self hr_pos.ne']
      have hzu : (r : ℂ) * u = z := by
        dsimp [u]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        exact mul_div_cancel₀ z hrC
      let f : ℝ → ℂ := fun t => YC1 ((t : ℂ) * u)
      let B : ℝ → ℝ := fun t => (M_Y * C₂ / 2) * (1 - Real.log (1 - t)) ^ 2
      have hf_d : ∀ t ∈ Set.Icc 0 r, HasDerivAt f (YC2 ((t : ℂ) * u) * u) t := by
        intro t ht
        have htu : ‖(t : ℂ) * u‖ < 1 := by
          rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ht.1]
          exact ht.2.trans_lt hz
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
        exact ((hdisk ((t : ℂ) * u) htu).2.1).comp t hlin
      have hB_d : ∀ t ∈ Set.Icc 0 r,
          HasDerivAt B (M_Y * C₂ * (1 - Real.log (1 - t)) / (1 - t)) t := by
        intro t ht
        have ht1 : t < 1 := ht.2.trans_lt hz
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
        have hd_in : HasDerivAt (fun x : ℝ => 1 - Real.log (1 - x)) ((1 - t)⁻¹) t := by
          have := (hd_sub.log (by linarith : 1 - t ≠ 0)).const_sub (1 : ℝ)
          have hval : -((-1) / (1 - t)) = (1 - t)⁻¹ := by ring
          rwa [hval] at this
        have hd_sq := (hd_in.pow 2).const_mul (M_Y * C₂ / 2)
        have hne : 1 - t ≠ 0 := by linarith
        have hval : (M_Y * C₂ / 2) * (((2 : ℕ) : ℝ) * (1 - Real.log (1 - t)) ^ (2 - 1) * (1 - t)⁻¹) =
            M_Y * C₂ * (1 - Real.log (1 - t)) / (1 - t) := by
          push_cast; field_simp [hne]
        rwa [hval] at hd_sq
      have hmvt : ‖f r - f 0‖ ≤ B r - B 0 :=
        norm_sub_le_of_hasDerivAt_le hr_pos.le
          (fun t ht => (hf_d t ht).continuousAt.continuousWithinAt)
          (fun t ht => hf_d t ⟨ht.1, ht.2.le⟩)
          (fun t ht => (hB_d t ht).continuousAt.continuousWithinAt)
          (fun t ht => hB_d t ⟨ht.1, ht.2.le⟩)
          (fun t ht => by
            have ht0 : 0 ≤ t := ht.1
            have ht1 : t < 1 := ht.2.trans hz
            have htu_norm : ‖(t : ℂ) * u‖ = t := by
              rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ht0]
            have htu1 : ‖(t : ℂ) * u‖ < 1 := by rw [htu_norm]; exact ht1
            rcases hdisk ((t : ℂ) * u) htu1 with ⟨_, _, _, _, hYC2_eq, hEC_le⟩
            rw [htu_norm] at hEC_le
            rw [norm_mul, hu_norm, mul_one, hYC2_eq, norm_mul]
            calc
              ‖EC ((t : ℂ) * u)‖ * ‖YC ((t : ℂ) * u)‖
                ≤ (C₂ * (1 - Real.log (1 - t)) / (1 - t)) * M_Y :=
                  mul_le_mul hEC_le (hYC_le _ htu1.le) (norm_nonneg _)
                    (div_nonneg (mul_nonneg hC2.le
                      (by linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)]))
                      (by linarith))
              _ = M_Y * C₂ * (1 - Real.log (1 - t)) / (1 - t) := by ring)
      have hf_r : f r = YC1 z := by dsimp [f]; rw [hzu]
      have hf_0 : f 0 = YC1 0 := by simp [f]
      have hB_0 : 0 ≤ M_Y * C₂ / 2 * (1 - Real.log (1 - 0)) ^ 2 := by positivity
      have h1_sq : 1 ≤ (1 - Real.log (1 - r)) ^ 2 := by
        have hlog : Real.log (1 - r) ≤ 0 :=
          Real.log_nonpos (by linarith : 0 ≤ 1 - r) (by linarith : 1 - r ≤ 1)
        nlinarith
      have htri : ‖YC1 z‖ ≤ ‖YC1 0‖ + ‖YC1 z - YC1 0‖ := by
        simpa using norm_add_le (YC1 0) (YC1 z - YC1 0)
      change ‖f r - f 0‖ ≤ B r - B 0 at hmvt
      rw [hf_r, hf_0] at hmvt
      rw [hYC1_0] at htri
      dsimp [B, C₃, r] at hmvt h1_sq ⊢
      nlinarith [ha_pos 0, hB_0]
  have hYC1_rpow : ∀ z : ℂ, ‖z‖ < 1 →
      ‖YC1 z‖ ≤ 1024 * C₃ * (1 - ‖z‖) ^ (-(1 / 16 : ℝ)) := by
    intro z hz
    have hlog := one_sub_log_le_rpow (x := 1 - ‖z‖) (p := 1 / 32)
      (by linarith) (by norm_num) (by norm_num)
    have hlog_nn : 0 ≤ 1 - Real.log (1 - ‖z‖) := by
      have hnn_z : 0 ≤ ‖z‖ := norm_nonneg z
      linarith [Real.log_nonpos (by linarith : 0 ≤ 1 - ‖z‖) (by linarith : 1 - ‖z‖ ≤ 1)]
    have hsq : (1 - Real.log (1 - ‖z‖)) ^ 2 ≤ (32 * (1 - ‖z‖) ^ (-(1 / 32 : ℝ))) ^ 2 := by
      have h32 : (1 : ℝ) / (1 / 32) = 32 := by norm_num
      rw [h32] at hlog
      exact pow_le_pow_left₀ hlog_nn hlog 2
    have hrp : ((1 - ‖z‖) ^ (-(1 / 32 : ℝ))) ^ 2 = (1 - ‖z‖) ^ (-(1 / 16 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ 1 - ‖z‖)]
      norm_num
    calc
      ‖YC1 z‖ ≤ C₃ * (1 - Real.log (1 - ‖z‖)) ^ 2 := hYC1_ub z hz
      _ ≤ C₃ * (32 * (1 - ‖z‖) ^ (-(1 / 32 : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hC3_pos.le
      _ = 1024 * C₃ * ((1 - ‖z‖) ^ (-(1 / 32 : ℝ))) ^ 2 := by ring
      _ = 1024 * C₃ * (1 - ‖z‖) ^ (-(1 / 16 : ℝ)) := by rw [hrp]
  have hrad_holder : ∀ (z : ℂ) (s : ℝ), ‖z‖ ≤ 1 → 0 ≤ s → s ≤ 1 →
      ‖YC z - YC ((s : ℂ) * z)‖ ≤ (16384 / 15) * C₃ * (1 - s) ^ (15 / 16 : ℝ) := by
    intro z s hz hs0 hs1
    let f : ℝ → ℂ := fun t => YC ((t : ℂ) * z)
    let B : ℝ → ℝ := fun t => -((1024 * C₃) / (15 / 16)) * (1 - t) ^ (15 / 16 : ℝ)
    have hf_cont : ContinuousOn f (Set.Icc s 1) := by
      refine hYC_cont.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) ?_
      intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hs0.trans ht.1)]
      nlinarith [ht.2, norm_nonneg z]
    have hB_cont : ContinuousOn B (Set.Icc s 1) :=
      (continuous_neg_div_one_sub_rpow (by norm_num : (0 : ℝ) < 15 / 16)).continuousOn
    have hmvt := norm_sub_le_of_hasDerivAt_le hs1 hf_cont
      (fun t ht => by
        have ht0 : 0 ≤ t := hs0.trans ht.1
        have ht1 : t < 1 := ht.2
        have htz : ‖(t : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
          nlinarith [norm_nonneg z]
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
        simpa [f, Function.comp_def] using ((hdisk ((t : ℂ) * z) htz).1).comp t hlin)
      hB_cont
      (fun t ht => hasDerivAt_neg_div_one_sub_rpow (C := 1024 * C₃) (p := 15 / 16)
        (by norm_num) ht.2)
      (fun t ht => by
        have ht0 : 0 ≤ t := hs0.trans ht.1
        have ht1 : t < 1 := ht.2
        have htz_le : ‖(t : ℂ) * z‖ ≤ t := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
          exact mul_le_of_le_one_right ht0 hz
        have htz1 : ‖(t : ℂ) * z‖ < 1 := htz_le.trans_lt ht1
        rw [norm_mul]
        calc
          ‖YC1 ((t : ℂ) * z)‖ * ‖z‖ ≤ ‖YC1 ((t : ℂ) * z)‖ * 1 :=
            mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          _ ≤ 1024 * C₃ * (1 - ‖(t : ℂ) * z‖) ^ (-(1 / 16 : ℝ)) := by
            rw [mul_one]; exact hYC1_rpow _ htz1
          _ ≤ 1024 * C₃ * (1 - t) ^ ((15 / 16 : ℝ) - 1) := by
            have hexp_eq : (-(1 / 16 : ℝ)) = (15 / 16 : ℝ) - 1 := by norm_num
            rw [hexp_eq]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num))
    have hf1 : f 1 = YC z := by simp [f]
    have hB1 : B 1 = 0 := by
      dsimp [B]
      rw [sub_self, Real.zero_rpow (by norm_num), mul_zero]
    rw [hf1, hB1, zero_sub] at hmvt
    refine hmvt.trans (le_of_eq ?_)
    dsimp [B]; ring
  let C_H : ℝ := 2 * M_Y + 4096 * C₃
  have hCH_pos : 0 < C_H := by dsimp [C_H]; positivity
  have hholder : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖YC z - YC w‖ ≤ C_H * ‖z - w‖ ^ (15 / 16 : ℝ) := by
    intro z w hz hw
    let δ : ℝ := ‖z - w‖
    have hδ0 : 0 ≤ δ := norm_nonneg _
    by_cases hδ_zero : δ = 0
    · have hzw : z = w := sub_eq_zero.mp (norm_eq_zero.mp hδ_zero)
      subst hzw
      simp
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      by_cases hδ1 : 1 ≤ δ
      · have h1 : 1 ≤ δ ^ (15 / 16 : ℝ) := Real.one_le_rpow hδ1 (by norm_num)
        have h2 : ‖YC z - YC w‖ ≤ 2 * M_Y := by
          calc
            ‖YC z - YC w‖ ≤ ‖YC z‖ + ‖YC w‖ := norm_sub_le _ _
            _ ≤ M_Y + M_Y := add_le_add (hYC_le z hz) (hYC_le w hw)
            _ = 2 * M_Y := by ring
        calc
          ‖YC z - YC w‖ ≤ 2 * M_Y * 1 := by linarith
          _ ≤ 2 * M_Y * δ ^ (15 / 16 : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ C_H * δ ^ (15 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right (by dsimp [C_H]; linarith) (by positivity)
      · push Not at hδ1
        let s : ℝ := 1 - δ
        have hs0 : 0 < s := by dsimp [s]; linarith
        have hs1 : s < 1 := by dsimp [s]; linarith
        have hseg1 : ‖YC z - YC ((s : ℂ) * z)‖ ≤ (16384 / 15) * C₃ * δ ^ (15 / 16 : ℝ) := by
          simpa [s] using hrad_holder z s hz hs0.le hs1.le
        have hseg3 : ‖YC w - YC ((s : ℂ) * w)‖ ≤ (16384 / 15) * C₃ * δ ^ (15 / 16 : ℝ) := by
          simpa [s] using hrad_holder w s hw hs0.le hs1.le
        have hseg2 : ‖YC ((s : ℂ) * z) - YC ((s : ℂ) * w)‖ ≤ 1024 * C₃ * δ ^ (15 / 16 : ℝ) := by
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := Metric.closedBall (0 : ℂ) s) (f := YC) (f' := YC1)
            (x := (s : ℂ) * w) (y := (s : ℂ) * z)
            (C := 1024 * C₃ * δ ^ (-(1 / 16 : ℝ)))
            (fun u hu => by
              rw [Metric.mem_closedBall, dist_zero_right] at hu
              exact ((hdisk u (hu.trans_lt hs1)).1).hasDerivWithinAt)
            (fun u hu => by
              rw [Metric.mem_closedBall, dist_zero_right] at hu
              calc
                ‖YC1 u‖ ≤ 1024 * C₃ * (1 - ‖u‖) ^ (-(1 / 16 : ℝ)) :=
                  hYC1_rpow u (hu.trans_lt hs1)
                _ ≤ 1024 * C₃ * δ ^ (-(1 / 16 : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact Real.rpow_le_rpow_of_nonpos hδ_pos (by dsimp [s] at hu; linarith)
                    (by norm_num))
            (convex_closedBall (0 : ℂ) s)
            (by rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hs0]; exact mul_le_of_le_one_right hs0.le hw)
            (by rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos hs0]; exact mul_le_of_le_one_right hs0.le hz)
          have hdist : ‖(s : ℂ) * z - (s : ℂ) * w‖ ≤ δ := by
            rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
            exact mul_le_of_le_one_left hδ0 hs1.le
          have hrp : δ ^ (-(1 / 16 : ℝ)) * δ = δ ^ (15 / 16 : ℝ) := by
            rw [show (15 / 16 : ℝ) = -(1 / 16 : ℝ) + 1 by norm_num,
              Real.rpow_add hδ_pos, Real.rpow_one]
          calc
            ‖YC ((s : ℂ) * z) - YC ((s : ℂ) * w)‖
              ≤ 1024 * C₃ * δ ^ (-(1 / 16 : ℝ)) * ‖(s : ℂ) * z - (s : ℂ) * w‖ := hmvt
            _ ≤ 1024 * C₃ * δ ^ (-(1 / 16 : ℝ)) * δ :=
                mul_le_mul_of_nonneg_left hdist (by positivity)
            _ = 1024 * C₃ * δ ^ (15 / 16 : ℝ) := by rw [mul_assoc, hrp]
        have htri : ‖YC z - YC w‖ ≤
            ‖YC z - YC ((s : ℂ) * z)‖ + ‖YC ((s : ℂ) * z) - YC ((s : ℂ) * w)‖ +
            ‖YC w - YC ((s : ℂ) * w)‖ := by
          have h1 := norm_add_le (YC z - YC ((s : ℂ) * z)) (YC ((s : ℂ) * z) - YC w)
          have h2 := norm_sub_le (YC ((s : ℂ) * z) - YC ((s : ℂ) * w)) (YC w - YC ((s : ℂ) * w))
          have hid1 : (YC z - YC ((s : ℂ) * z)) + (YC ((s : ℂ) * z) - YC w) = YC z - YC w := by ring
          have hid2 : (YC ((s : ℂ) * z) - YC ((s : ℂ) * w)) - (YC w - YC ((s : ℂ) * w)) =
              YC ((s : ℂ) * z) - YC w := by ring
          rw [hid1] at h1
          rw [hid2] at h2
          linarith
        have htot : (16384 / 15 + 1024 + 16384 / 15) * C₃ ≤ C_H := by
          dsimp [C_H]
          nlinarith [hMY_pos, hC3_pos]
        have hrp_nn : 0 ≤ δ ^ (15 / 16 : ℝ) := Real.rpow_nonneg hδ0 _
        nlinarith [mul_le_mul_of_nonneg_right htot hrp_nn]
  refine ⟨hMY_pos, hYC_cont, hYC_le, fun z hz => ?_, hYC_one,
    ⟨C₃, hC3_pos, hYC1_ub⟩, ⟨C_H, hCH_pos, hholder⟩⟩
  rcases hdisk z hz with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hexp z hz with ⟨h7, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h7, h8, h6⟩

-- 3. Radial first-order expansion at any boundary zero ‖ζ‖ = 1, YC ζ = 0, and d_ζ ≠ 0

lemma boundary_zero_radial_asymptotic
    {a e y : ℕ → ℝ} {C₂ C_H : ℝ} {ζ : ℂ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (hC2 : 0 < C₂) (hCH : 0 < C_H)
    (hA_lim : Tendsto (fun r : ℝ => (1 - r) * (∑' n, a n * r ^ n)) (𝓝[<] 1) (𝓝 1))
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 →
      let YC : ℂ → ℂ := fun w => ∑' n, (y n : ℂ) * w ^ n
      let YC1 : ℂ → ℂ := fun w => ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * w ^ n
      let YC2 : ℂ → ℂ := fun w =>
        ∑' n, ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * w ^ n
      let AC : ℂ → ℂ := fun w => ∑' n, (a n : ℂ) * w ^ n
      let JC : ℂ → ℂ := fun w => ∑' n, ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * w ^ (n + 1)
      let EC : ℂ → ℂ := fun w => ∑' m, (e m : ℂ) * w ^ m
      HasDerivAt YC (YC1 z) z ∧
      HasDerivAt YC1 (YC2 z) z ∧
      HasDerivAt JC (AC z) z ∧
      YC1 z = - AC z * YC z ∧
      YC2 z = EC z * YC z ∧
      YC z = Complex.exp (- JC z) ∧
      YC z ≠ 0 ∧
      ‖EC z‖ ≤ C₂ * (1 - Real.log (1 - ‖z‖)) / (1 - ‖z‖))
    (hYC_cont : ContinuousOn (fun w : ℂ => ∑' n, (y n : ℂ) * w ^ n) (Metric.closedBall (0 : ℂ) 1))
    (hholder : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖(∑' n, (y n : ℂ) * z ^ n) - (∑' n, (y n : ℂ) * w ^ n)‖ ≤ C_H * ‖z - w‖ ^ (15 / 16 : ℝ))
    (hζ_norm : ‖ζ‖ = 1)
    (hYC_ζ : (∑' n, (y n : ℂ) * ζ ^ n) = 0) :
    let YC : ℂ → ℂ := fun w => ∑' n, (y n : ℂ) * w ^ n
    let YC1 : ℂ → ℂ := fun w => ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * w ^ n
    let AC : ℂ → ℂ := fun w => ∑' n, (a n : ℂ) * w ^ n
    ∃ (d_ζ : ℂ) (C₆ : ℝ), d_ζ ≠ 0 ∧ 0 < C₆ ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 →
        ‖YC1 ((r : ℂ) * ζ) - d_ζ‖ ≤ C₆ * (1 - r) ^ (7 / 8 : ℝ) ∧
        ‖YC ((r : ℂ) * ζ) + d_ζ * ζ * ((1 - r : ℝ) : ℂ)‖ ≤ C₆ * (1 - r) ^ (15 / 8 : ℝ)) ∧
      Tendsto (fun r : ℝ => (1 - r) * (ζ * AC ((r : ℂ) * ζ)).re) (𝓝[<] 1) (𝓝 1) := by
  intro YC YC1 AC
  let YC2 : ℂ → ℂ := fun w =>
    ∑' n, ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * w ^ n
  let JC : ℂ → ℂ := fun w => ∑' n, ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * w ^ (n + 1)
  let EC : ℂ → ℂ := fun w => ∑' m, (e m : ℂ) * w ^ m
  let K₂ : ℝ := 16 * C₂ * C_H
  have hK2_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hYC2_rad : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖YC2 ((r : ℂ) * ζ)‖ ≤ K₂ * (1 - r) ^ (-(1 / 8 : ℝ)) := by
    intro r hr0 hr1
    have hr_norm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hr1' : ‖(r : ℂ) * ζ‖ < 1 := by rw [hr_norm]; exact hr1
    rcases hdisk ((r : ℂ) * ζ) hr1' with ⟨_, _, _, _, hYC2_eq, _, _, hEC_le⟩
    change YC2 ((r : ℂ) * ζ) = EC ((r : ℂ) * ζ) * YC ((r : ℂ) * ζ) at hYC2_eq
    change ‖EC ((r : ℂ) * ζ)‖ ≤ _ at hEC_le
    rw [hr_norm] at hEC_le
    have hY_rad : ‖YC ((r : ℂ) * ζ)‖ ≤ C_H * (1 - r) ^ (15 / 16 : ℝ) := by
      have h1 := hholder ((r : ℂ) * ζ) ζ (by rw [hr_norm]; exact hr1.le) (by rw [hζ_norm])
      rw [hYC_ζ, sub_zero] at h1
      have hdist : ‖(r : ℂ) * ζ - ζ‖ = 1 - r := by
        have : (r : ℂ) * ζ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) := by push_cast; ring
        rw [this, norm_neg, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rwa [hdist] at h1
    have hlog := one_sub_log_le_rpow (x := 1 - r) (p := 1 / 16)
      (by linarith) (by norm_num) (by norm_num)
    have h16 : (1 : ℝ) / (1 / 16) = 16 := by norm_num
    rw [h16] at hlog
    have hEC_rpow : ‖EC ((r : ℂ) * ζ)‖ ≤ 16 * C₂ * (1 - r) ^ (-(17 / 16 : ℝ)) := by
      calc
        ‖EC ((r : ℂ) * ζ)‖ ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r) := hEC_le
        _ ≤ C₂ * (16 * (1 - r) ^ (-(1 / 16 : ℝ))) / (1 - r) := by
          gcongr
        _ = 16 * C₂ * ((1 - r) ^ (-(1 / 16 : ℝ)) * (1 - r) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
        _ = 16 * C₂ * (1 - r) ^ (-(17 / 16 : ℝ)) := by
          rw [← Real.rpow_add (by linarith : 0 < 1 - r)]; norm_num
    rw [hYC2_eq, norm_mul]
    calc
      ‖EC ((r : ℂ) * ζ)‖ * ‖YC ((r : ℂ) * ζ)‖
        ≤ (16 * C₂ * (1 - r) ^ (-(17 / 16 : ℝ))) * (C_H * (1 - r) ^ (15 / 16 : ℝ)) :=
          mul_le_mul hEC_rpow hY_rad (norm_nonneg _) (by positivity)
      _ = K₂ * ((1 - r) ^ (-(17 / 16 : ℝ)) * (1 - r) ^ (15 / 16 : ℝ)) := by dsimp [K₂]; ring
      _ = K₂ * (1 - r) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add (by linarith : 0 < 1 - r)]; norm_num
  have hdiff_YC1 : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s < 1 →
      ‖YC1 ((s : ℂ) * ζ) - YC1 ((r : ℂ) * ζ)‖ ≤ (8 / 7) * K₂ * (1 - r) ^ (7 / 8 : ℝ) := by
    intro r s hr0 hrs hs1
    let f : ℝ → ℂ := fun t => YC1 ((t : ℂ) * ζ)
    let B : ℝ → ℝ := fun t => -(K₂ / (7 / 8)) * (1 - t) ^ (7 / 8 : ℝ)
    have hf_d : ∀ t ∈ Set.Icc r s, HasDerivAt f (YC2 ((t : ℂ) * ζ) * ζ) t := by
      intro t ht
      have htz : ‖(t : ℂ) * ζ‖ < 1 := by
        rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr0.trans ht.1)]
        exact ht.2.trans_lt hs1
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * ζ) ζ t := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const ζ
      exact ((hdisk ((t : ℂ) * ζ) htz).2.1).comp t hlin
    have hmvt := norm_sub_le_of_hasDerivAt_le hrs
      (fun t ht => (hf_d t ht).continuousAt.continuousWithinAt)
      (fun t ht => hf_d t ⟨ht.1, ht.2.le⟩)
      (continuous_neg_div_one_sub_rpow (by norm_num : (0 : ℝ) < 7 / 8)).continuousOn
      (fun t ht => hasDerivAt_neg_div_one_sub_rpow (C := K₂) (p := 7 / 8)
        (by norm_num) (ht.2.trans hs1))
      (fun t ht => by
        rw [norm_mul, hζ_norm, mul_one]
        have h := hYC2_rad t (hr0.trans ht.1) (ht.2.trans hs1)
        have hexp_eq : (-(1 / 8 : ℝ)) = (7 / 8 : ℝ) - 1 := by norm_num
        rwa [hexp_eq] at h)
    have hBs_nn : 0 ≤ (1 - s) ^ (7 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
    dsimp [f, B] at hmvt
    nlinarith
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hcauchy : Cauchy (Filter.map (fun r : ℝ => YC1 ((r : ℂ) * ζ)) (𝓝[<] 1)) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let δ : ℝ := min (1 / 2) ((ε / (4 * K₂)) ^ (8 / 7 : ℝ))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt1 : 1 - δ < 1 := by linarith
    refine ⟨YC1 '' (fun r : ℝ => (r : ℂ) * ζ) '' Set.Ioo (1 - δ) 1,
      Filter.image_mem_map (Filter.image_mem_map (Ioo_mem_nhdsLT hδ_lt1)), ?_⟩
    intro u hu v hv
    rcases hu with ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hv with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have hr0 : 0 ≤ r := by
      have h1 := hr.1
      have h2 : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    have hs0 : 0 ≤ s := by
      have h1 := hs.1
      have h2 : δ ≤ 1 / 2 := min_le_left _ _
      linarith
    have hrad_small : ∀ t : ℝ, t ∈ Set.Ioo (1 - δ) 1 →
        (8 / 7) * K₂ * (1 - t) ^ (7 / 8 : ℝ) < ε / 2 := by
      intro t ht
      have h1 : 1 - t < δ := by linarith [ht.1]
      have h2 : δ ≤ (ε / (4 * K₂)) ^ (8 / 7 : ℝ) := min_le_right _ _
      have h3 : (1 - t) ^ (7 / 8 : ℝ) ≤ ((ε / (4 * K₂)) ^ (8 / 7 : ℝ)) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (by linarith [ht.2]) (h1.le.trans h2) (by norm_num)
      rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (4 * K₂))] at h3
      have hexp1 : (8 / 7 : ℝ) * (7 / 8 : ℝ) = 1 := by norm_num
      rw [hexp1, Real.rpow_one] at h3
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (8 / 7) * K₂)
      have hsimp : (8 / 7) * K₂ * (ε / (4 * K₂)) = (2 / 7) * ε := by
        field_simp [hK2_pos.ne']; ring
      rw [hsimp] at hmul
      linarith
    rw [dist_eq_norm]
    rcases le_total r s with hrs | hsr
    · calc
        ‖YC1 ((r : ℂ) * ζ) - YC1 ((s : ℂ) * ζ)‖
          = ‖YC1 ((s : ℂ) * ζ) - YC1 ((r : ℂ) * ζ)‖ := norm_sub_rev _ _
        _ ≤ (8 / 7) * K₂ * (1 - r) ^ (7 / 8 : ℝ) := hdiff_YC1 r s hr0 hrs hs.2
        _ < ε / 2 := hrad_small r hr
        _ < ε := by linarith
    · calc
        ‖YC1 ((r : ℂ) * ζ) - YC1 ((s : ℂ) * ζ)‖
          ≤ (8 / 7) * K₂ * (1 - s) ^ (7 / 8 : ℝ) := hdiff_YC1 s r hs0 hsr hr.2
        _ < ε / 2 := hrad_small s hs
        _ < ε := by linarith
  rcases cauchy_map_iff_exists_tendsto.mp hcauchy with ⟨d_ζ, hd_lim⟩
  let C₆ : ℝ := 2 * K₂
  have hC6_pos : 0 < C₆ := by dsimp [C₆]; positivity
  have hYC1_err : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖YC1 ((r : ℂ) * ζ) - d_ζ‖ ≤ C₆ * (1 - r) ^ (7 / 8 : ℝ) := by
    intro r hr0 hr1
    have hlim_norm : Tendsto (fun s : ℝ => ‖YC1 ((s : ℂ) * ζ) - YC1 ((r : ℂ) * ζ)‖)
        (𝓝[<] 1) (𝓝 ‖d_ζ - YC1 ((r : ℂ) * ζ)‖) :=
      (hd_lim.sub tendsto_const_nhds).norm
    have hle : ‖d_ζ - YC1 ((r : ℂ) * ζ)‖ ≤ (8 / 7) * K₂ * (1 - r) ^ (7 / 8 : ℝ) := by
      refine le_of_tendsto hlim_norm ?_
      filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
      exact hdiff_YC1 r s hr0 hs.1.le hs.2
    rw [norm_sub_rev] at hle
    refine hle.trans ?_
    dsimp [C₆]
    have : 0 ≤ (1 - r) ^ (7 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hYC_err : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ‖YC ((r : ℂ) * ζ) + d_ζ * ζ * ((1 - r : ℝ) : ℂ)‖ ≤ C₆ * (1 - r) ^ (15 / 8 : ℝ) := by
    intro r hr0 hr1
    let f : ℝ → ℂ := fun t => YC ((t : ℂ) * ζ) - d_ζ * ζ * ((t : ℂ) - 1)
    let B : ℝ → ℝ := fun t => -(C₆ / (15 / 8)) * (1 - t) ^ (15 / 8 : ℝ)
    have hf_cont : ContinuousOn f (Set.Icc r 1) := by
      refine (hYC_cont.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) ?_).sub
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.sub continuousOn_const))
      intro t ht
      dsimp
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hζ_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hr0.trans ht.1)]
      exact ht.2
    have hmvt := norm_sub_le_of_hasDerivAt_le hr1.le hf_cont
      (fun t ht => by
        have htz : ‖(t : ℂ) * ζ‖ < 1 := by
          rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hr0.trans ht.1)]
          exact ht.2
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * ζ) ζ t := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const ζ
        have hd1 : HasDerivAt (fun x : ℝ => YC ((x : ℂ) * ζ)) (YC1 ((t : ℂ) * ζ) * ζ) t := by
          simpa [YC, YC1, Function.comp_def] using ((hdisk ((t : ℂ) * ζ) htz).1).comp t hlin
        have hd2 : HasDerivAt (fun x : ℝ => d_ζ * ζ * ((x : ℂ) - 1)) (d_ζ * ζ) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt.sub_const (1 : ℂ)).const_mul (d_ζ * ζ)
        exact hd1.sub hd2)
      (continuous_neg_div_one_sub_rpow (by norm_num : (0 : ℝ) < 15 / 8)).continuousOn
      (fun t ht => hasDerivAt_neg_div_one_sub_rpow (C := C₆) (p := 15 / 8)
        (by norm_num) ht.2)
      (fun t ht => by
        have hid : YC1 ((t : ℂ) * ζ) * ζ - d_ζ * ζ = (YC1 ((t : ℂ) * ζ) - d_ζ) * ζ := by ring
        rw [hid, norm_mul, hζ_norm, mul_one]
        have h := hYC1_err t (hr0.trans ht.1) ht.2
        have hexp_eq : (7 / 8 : ℝ) = (15 / 8 : ℝ) - 1 := by norm_num
        rwa [hexp_eq] at h)
    change ‖f 1 - f r‖ ≤ B 1 - B r at hmvt
    have hf1 : f 1 = 0 := by simp [f, YC, hYC_ζ]
    have hB1 : B 1 = 0 := by
      dsimp [B]
      rw [sub_self, Real.zero_rpow (by norm_num), mul_zero]
    rw [hf1, hB1, zero_sub, zero_sub, norm_neg] at hmvt
    have hfr : f r = YC ((r : ℂ) * ζ) + d_ζ * ζ * ((1 - r : ℝ) : ℂ) := by
      dsimp [f]; push_cast; ring
    rw [hfr] at hmvt
    refine hmvt.trans ?_
    dsimp [B]
    have : 0 ≤ (1 - r) ^ (15 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hd_ne : d_ζ ≠ 0 := by
    intro hd0
    let A : ℝ → ℝ := fun r => ∑' n, a n * r ^ n
    let J : ℝ → ℝ := fun r => ∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)
    have hA_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), (1 - r) * A r < 9 / 8 :=
      hA_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 9 / 8))
    rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ioo_subset] at hA_ev
    rcases hA_ev with ⟨l, hl1, hsub⟩
    let r₀ : ℝ := max (1 / 2) l
    have hr0_pos : 0 < r₀ := by dsimp [r₀]; positivity
    have hr0_lt1 : r₀ < 1 := max_lt (by norm_num) hl1
    let r₁ : ℝ := (r₀ + 1) / 2
    have hr1_pos : 0 < r₁ := by dsimp [r₁]; linarith
    have hr1_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
    have hlr1 : l < r₁ := by
      have : l ≤ r₀ := le_max_right _ _
      dsimp [r₁]; linarith
    have hJ_ub : ∀ r : ℝ, r₁ ≤ r → r < 1 →
        J r ≤ (J r₁ + (9 / 8) * Real.log (1 - r₁)) - (9 / 8) * Real.log (1 - r) := by
      intro r hrr1 hr1
      let g : ℝ → ℝ := fun s => J s + (9 / 8) * Real.log (1 - s)
      have hg_d : ∀ s ∈ Set.Icc r₁ r, HasDerivAt g (A s - (9 / 8) / (1 - s)) s := by
        intro s hs
        have hs1 : s < 1 := hs.2.trans_lt hr1
        have hs0 : 0 ≤ s := hr1_pos.le.trans hs.1
        have hsC : ‖(s : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]; exact hs1
        have hdJC := (hdisk (s : ℂ) hsC).2.2.1
        have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
          (hdJC.comp s Complex.ofRealCLM.hasDerivAt)
        change HasDerivAt (fun x : ℝ => (JC (x : ℂ)).re) ((AC (s : ℂ) * 1).re) s at hcomp
        have hfun : (fun x : ℝ => (JC (x : ℂ)).re) = J := by
          ext x; dsimp [JC, J]
          have : (fun n => ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ) ^ (n + 1)) =
              fun n => (((a n / ((n : ℝ) + 1)) * x ^ (n + 1) : ℝ) : ℂ) := by
            ext n; push_cast; rfl
          rw [this, ← Complex.ofReal_tsum]; rfl
        have hval : (AC (s : ℂ) * 1).re = A s := by
          rw [mul_one]; dsimp [AC, A]
          have : (fun n => (a n : ℂ) * (s : ℂ) ^ n) =
              fun n => ((a n * s ^ n : ℝ) : ℂ) := by
            ext n; push_cast; rfl
          rw [this, ← Complex.ofReal_tsum]; rfl
        rw [hfun, hval] at hcomp
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
        have hd_log := ((hd_sub.log (by linarith : 1 - s ≠ 0)).const_mul (9 / 8 : ℝ))
        have htot := hcomp.add hd_log
        have hval2 : A s + (9 / 8 : ℝ) * ((-1) / (1 - s)) = A s - (9 / 8) / (1 - s) := by ring
        rwa [hval2] at htot
      have hmvt := mvt_le_of_hasDerivAt_le (C := 0) hrr1 hg_d fun s hs => by
        have hs1 : s < 1 := hs.2.trans_lt hr1
        have hsl : l < s := hlr1.trans_le hs.1
        have hlt := (le_div_iff₀' (by linarith : 0 < 1 - s)).mpr (hsub ⟨hsl, hs1⟩).le
        linarith
      dsimp [g] at hmvt
      linarith
    let C₀ : ℝ := J r₁ + (9 / 8) * Real.log (1 - r₁)
    let c_exp : ℝ := Real.exp (-C₀)
    have hcexp_pos : 0 < c_exp := Real.exp_pos _
    let δ : ℝ := min ((1 - r₁) / 2) ((c_exp / (2 * C₆)) ^ (4 / 3 : ℝ))
    have hδ_pos : 0 < δ := by
      have : 0 < 1 - r₁ := by linarith
      dsimp [δ]; positivity
    let r : ℝ := 1 - δ
    have hrr1 : r₁ ≤ r := by
      have : δ ≤ (1 - r₁) / 2 := min_le_left _ _
      dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := hr1_pos.le.trans hrr1
    have hY_lb : c_exp * (1 - r) ^ (9 / 8 : ℝ) ≤ ‖YC ((r : ℂ) * ζ)‖ := by
      have hr_norm : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
      have hr1' : ‖(r : ℂ) * ζ‖ < 1 := by rw [hr_norm]; exact hr_lt1
      have hexp_eq := (hdisk ((r : ℂ) * ζ) hr1').2.2.2.2.2.1
      change YC ((r : ℂ) * ζ) = Complex.exp (- JC ((r : ℂ) * ζ)) at hexp_eq
      rw [hexp_eq, Complex.norm_exp]
      have hJC_norm : ‖JC ((r : ℂ) * ζ)‖ ≤ J r := by
        have hsum_J : Summable (fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) := by
          have : (fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) =
              fun n => r * ((a n / ((n : ℝ) + 1)) * r ^ n) := by
            ext n; rw [pow_succ]; ring
          rw [this]
          refine ((ha_sum r hr0 hr_lt1).of_nonneg_of_le
            (fun n => mul_nonneg (div_nonneg (ha_pos n).le (by positivity)) (pow_nonneg hr0 n))
            fun n => ?_).mul_left r
          exact mul_le_mul_of_nonneg_right
            (div_le_self (ha_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_nonneg hr0 n)
        have hterm : ∀ n, ‖((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * ((r : ℂ) * ζ) ^ (n + 1)‖ =
            (a n / ((n : ℝ) + 1)) * r ^ (n + 1) := fun n => by
          rw [norm_mul, norm_pow, hr_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos (ha_pos n) (by positivity))]
        have hnorm_sum : Summable (fun n =>
            ‖((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * ((r : ℂ) * ζ) ^ (n + 1)‖) :=
          hsum_J.congr fun n => (hterm n).symm
        refine (norm_tsum_le_tsum_norm hnorm_sum).trans (le_of_eq ?_)
        exact tsum_congr hterm
      have hre_lb : - C₀ + (9 / 8) * Real.log (1 - r) ≤ (- JC ((r : ℂ) * ζ)).re := by
        have h1 : (JC ((r : ℂ) * ζ)).re ≤ ‖JC ((r : ℂ) * ζ)‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        have h2 := hJ_ub r hrr1 hr_lt1
        rw [Complex.neg_re]
        dsimp [C₀]
        linarith
      calc
        c_exp * (1 - r) ^ (9 / 8 : ℝ)
          = Real.exp (-C₀) * Real.exp ((9 / 8) * Real.log (1 - r)) := by
            rw [Real.rpow_def_of_pos (by linarith : 0 < 1 - r), mul_comm (Real.log (1 - r))]
        _ = Real.exp (-C₀ + (9 / 8) * Real.log (1 - r)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((- JC ((r : ℂ) * ζ)).re) := Real.exp_le_exp.mpr hre_lb
    have hY_ub : ‖YC ((r : ℂ) * ζ)‖ ≤ C₆ * (1 - r) ^ (15 / 8 : ℝ) := by
      have h := hYC_err r hr0 hr_lt1
      rwa [hd0, zero_mul, zero_mul, add_zero] at h
    have hineq : c_exp * (1 - r) ^ (9 / 8 : ℝ) ≤ C₆ * (1 - r) ^ (15 / 8 : ℝ) :=
      hY_lb.trans hY_ub
    have hsplit : (1 - r) ^ (15 / 8 : ℝ) = (1 - r) ^ (3 / 4 : ℝ) * (1 - r) ^ (9 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith : 0 < 1 - r)]; norm_num
    rw [hsplit, ← mul_assoc] at hineq
    have hpos98 : 0 < (1 - r) ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hle_c : c_exp ≤ C₆ * (1 - r) ^ (3 / 4 : ℝ) := le_of_mul_le_mul_right hineq hpos98
    have h1mr : 1 - r = δ := by dsimp [r]; ring
    have hδ_le : δ ≤ (c_exp / (2 * C₆)) ^ (4 / 3 : ℝ) := min_le_right _ _
    have hrp34 : (1 - r) ^ (3 / 4 : ℝ) ≤ c_exp / (2 * C₆) := by
      rw [h1mr]
      calc
        δ ^ (3 / 4 : ℝ) ≤ ((c_exp / (2 * C₆)) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hδ_pos.le hδ_le (by norm_num)
        _ = c_exp / (2 * C₆) := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ c_exp / (2 * C₆))]
          norm_num
    have hmul : C₆ * (1 - r) ^ (3 / 4 : ℝ) ≤ c_exp / 2 := by
      have := mul_le_mul_of_nonneg_left hrp34 hC6_pos.le
      have hsimp : C₆ * (c_exp / (2 * C₆)) = c_exp / 2 := by
        field_simp [hC6_pos.ne']
      rwa [hsimp] at this
    linarith
  have hAC_lim : Tendsto (fun r : ℝ => (1 - r) * (ζ * AC ((r : ℂ) * ζ)).re) (𝓝[<] 1) (𝓝 1) := by
    have hquot_lim : Tendsto (fun r : ℝ => YC ((r : ℂ) * ζ) / ((1 - r : ℝ) : ℂ))
        (𝓝[<] 1) (𝓝 (- (d_ζ * ζ))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 : Tendsto (fun r : ℝ => C₆ * (1 - r) ^ (7 / 8 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => C₆ * (1 - r) ^ (7 / 8 : ℝ)) :=
          continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
            fun _ => Or.inr (by norm_num))
        have hval : C₆ * (1 - (1 : ℝ)) ^ (7 / 8 : ℝ) = 0 := by
          rw [sub_self, Real.zero_rpow (by norm_num), mul_zero]
        simpa [hval] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h0.eventually (gt_mem_nhds hε)] with r hr hlt
      rw [dist_eq_norm]
      have hne : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr.2])
      have hid : YC ((r : ℂ) * ζ) / ((1 - r : ℝ) : ℂ) - (- (d_ζ * ζ)) =
          (YC ((r : ℂ) * ζ) + d_ζ * ζ * ((1 - r : ℝ) : ℂ)) / ((1 - r : ℝ) : ℂ) := by
        field_simp [hne]; ring
      rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
      have herr := hYC_err r hr.1.le hr.2
      have hsplit : (1 - r) ^ (15 / 8 : ℝ) = (1 - r) ^ (7 / 8 : ℝ) * (1 - r) := by
        rw [show (15 / 8 : ℝ) = (7 / 8 : ℝ) + 1 by norm_num,
          Real.rpow_add (by linarith [hr.2] : 0 < 1 - r), Real.rpow_one]
      calc
        ‖YC ((r : ℂ) * ζ) + d_ζ * ζ * ((1 - r : ℝ) : ℂ)‖ / (1 - r)
          ≤ (C₆ * (1 - r) ^ (15 / 8 : ℝ)) / (1 - r) :=
            div_le_div_of_nonneg_right herr (by linarith [hr.2])
        _ = C₆ * (1 - r) ^ (7 / 8 : ℝ) := by
            rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ (by linarith [hr.2])]
        _ < ε := hlt
    have hnum_lim : Tendsto (fun r : ℝ => - (YC1 ((r : ℂ) * ζ) * ζ))
        (𝓝[<] 1) (𝓝 (- (d_ζ * ζ))) :=
      (hd_lim.mul tendsto_const_nhds).neg
    have hdz_ne : - (d_ζ * ζ) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hd_ne (by intro h0; simp [h0] at hζ_norm))
    have hdiv_lim : Tendsto
        (fun r : ℝ => (- (YC1 ((r : ℂ) * ζ) * ζ)) / (YC ((r : ℂ) * ζ) / ((1 - r : ℝ) : ℂ)))
        (𝓝[<] 1) (𝓝 ((- (d_ζ * ζ)) / (- (d_ζ * ζ)))) :=
      hnum_lim.div hquot_lim hdz_ne
    rw [div_self hdz_ne] at hdiv_lim
    have hre_lim := (Complex.continuous_re.tendsto (1 : ℂ)).comp hdiv_lim
    simp only [Function.comp_def, Complex.one_re] at hre_lim
    refine hre_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_norm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
    have hr1' : ‖(r : ℂ) * ζ‖ < 1 := by rw [hr_norm]; exact hr.2
    rcases hdisk ((r : ℂ) * ζ) hr1' with ⟨_, _, _, hYC1_eq, _, _, hY_ne, _⟩
    change YC1 ((r : ℂ) * ζ) = - AC ((r : ℂ) * ζ) * YC ((r : ℂ) * ζ) at hYC1_eq
    change YC ((r : ℂ) * ζ) ≠ 0 at hY_ne
    have hne1r : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr.2])
    have hid : (- (YC1 ((r : ℂ) * ζ) * ζ)) / (YC ((r : ℂ) * ζ) / ((1 - r : ℝ) : ℂ)) =
        ((1 - r : ℝ) : ℂ) * (ζ * AC ((r : ℂ) * ζ)) := by
      rw [hYC1_eq]
      field_simp [hY_ne, hne1r]
    rw [hid, Complex.re_ofReal_mul]
  exact ⟨d_ζ, C₆, hd_ne, hC6_pos, fun r hr0 hr1 => ⟨hYC1_err r hr0 hr1, hYC_err r hr0 hr1⟩, hAC_lim⟩

-- 4. Competing singularity exclusion: ‖ζ‖ = 1, ζ ≠ 1 ⟹ YC ζ ≠ 0

lemma no_competing_boundary_zero
    {a e y : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c C₂ C_H : ℝ} {ζ : ℂ}
    (hc : 0 < c)
    (ha_pos : ∀ n, 0 < a n)
    (hK_lb : ∀ i j, c ≤ K i j)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) =
      ∑ i ∈ range (m + 1), K i (m - i) * a i * a (m - i))
    (he_def : ∀ m : ℕ, e m = (∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1))
    (he_bounds : ∀ m, 0 ≤ e m ∧
      e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i))
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (he_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m => e m * r ^ m))
    (hA_lb : ∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r)⁻¹ ≤ ∑' n, a n * r ^ n)
    (hJA_lim : Tendsto (fun r : ℝ =>
      (∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) / (∑' n, a n * r ^ n)) (𝓝[<] 1) (𝓝 0))
    (hA_lim : Tendsto (fun r : ℝ => (1 - r) * (∑' n, a n * r ^ n)) (𝓝[<] 1) (𝓝 1))
    (hC2 : 0 < C₂) (hCH : 0 < C_H)
    (hdisk : ∀ z : ℂ, ‖z‖ < 1 →
      let YC : ℂ → ℂ := fun w => ∑' n, (y n : ℂ) * w ^ n
      let YC1 : ℂ → ℂ := fun w => ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * w ^ n
      let YC2 : ℂ → ℂ := fun w =>
        ∑' n, ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * w ^ n
      let AC : ℂ → ℂ := fun w => ∑' n, (a n : ℂ) * w ^ n
      let JC : ℂ → ℂ := fun w => ∑' n, ((a n / ((n : ℝ) + 1) : ℝ) : ℂ) * w ^ (n + 1)
      let EC : ℂ → ℂ := fun w => ∑' m, (e m : ℂ) * w ^ m
      HasDerivAt YC (YC1 z) z ∧
      HasDerivAt YC1 (YC2 z) z ∧
      HasDerivAt JC (AC z) z ∧
      YC1 z = - AC z * YC z ∧
      YC2 z = EC z * YC z ∧
      YC z = Complex.exp (- JC z) ∧
      YC z ≠ 0 ∧
      ‖EC z‖ ≤ C₂ * (1 - Real.log (1 - ‖z‖)) / (1 - ‖z‖))
    (hYC_cont : ContinuousOn (fun w : ℂ => ∑' n, (y n : ℂ) * w ^ n) (Metric.closedBall (0 : ℂ) 1))
    (hholder : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖(∑' n, (y n : ℂ) * z ^ n) - (∑' n, (y n : ℂ) * w ^ n)‖ ≤ C_H * ‖z - w‖ ^ (15 / 16 : ℝ))
    (hζ_norm : ‖ζ‖ = 1) (hζ_ne : ζ ≠ 1) :
    (∑' n, (y n : ℂ) * ζ ^ n) ≠ 0 := by
  intro hYC_ζ
  rcases boundary_zero_radial_asymptotic ha_pos ha_sum hC2 hCH hA_lim hdisk hYC_cont hholder
    hζ_norm hYC_ζ with ⟨_, _, _, _, _, hAC_lim⟩
  let A : ℝ → ℝ := fun r => ∑' n, a n * r ^ n
  let J : ℝ → ℝ := fun r => ∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)
  let E : ℝ → ℝ := fun r => ∑' m, e m * r ^ m
  let AC : ℂ → ℂ := fun w => ∑' n, (a n : ℂ) * w ^ n
  let EC : ℂ → ℂ := fun w => ∑' m, (e m : ℂ) * w ^ m
  let d : ℕ → ℝ := fun n => 1 - (ζ ^ (n + 1)).re
  rcases unit_d_bounds hζ_norm with ⟨hd_02, hd_sub, hd_consec⟩
  change ∀ n, 0 ≤ d n ∧ d n ≤ 2 at hd_02
  change ∀ i j, d (i + j + 1) ≤ 2 * (d i + d j) at hd_sub
  change ∀ m, ‖1 - ζ‖ ^ 2 / 4 ≤ d (m + 1) + d m at hd_consec
  let D : ℝ → ℝ := fun r => ∑' n, (a n * d n) * r ^ n
  let D1 : ℝ → ℝ := fun r => ∑' m, (((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1))) * r ^ m
  let UD : ℝ → ℝ := fun r => ∑' n, ((a n / ((n : ℝ) + 1)) * d n) * r ^ (n + 1)
  have hd_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |a n * d n| * r ^ n) := by
    intro r hr0 hr1
    refine ((ha_sum r hr0 hr1).mul_left 2).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [abs_of_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1)]
    have ha_nn : 0 ≤ a n := (ha_pos n).le
    calc
      (a n * d n) * r ^ n ≤ (a n * 2) * r ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd_02 n).2 ha_nn) (pow_nonneg hr0 n)
      _ = 2 * (a n * r ^ n) := by ring
  let uUD : ℕ → ℝ
    | 0 => 0
    | n + 1 => (a n / ((n : ℝ) + 1)) * d n
  have huUD_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => |uUD n| * r ^ n) := by
    intro r hr0 hr1
    rw [← summable_nat_add_iff 1]
    refine (((ha_sum r hr0 hr1).mul_left (2 * r))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    dsimp [uUD]
    rw [abs_of_nonneg (mul_nonneg (div_pos (ha_pos n) (by positivity)).le (hd_02 n).1), pow_succ]
    have hdiv : a n / ((n : ℝ) + 1) ≤ a n :=
      div_le_self (ha_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      (a n / ((n : ℝ) + 1)) * d n * (r ^ n * r)
        ≤ a n * 2 * (r ^ n * r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hdiv (hd_02 n).2 (hd_02 n).1 (ha_pos n).le
      _ = 2 * r * (a n * r ^ n) := by ring
  have hD_deriv : ∀ r : ℝ, 0 ≤ r → r < 1 → HasDerivAt D (D1 r) r := by
    intro r hr0 hr1
    exact hasDerivAt_powerSeries_real hd_sum (by rw [abs_of_nonneg hr0]; exact hr1)
  have hUD_deriv : ∀ r : ℝ, 0 ≤ r → r < 1 → HasDerivAt UD (D r) r := by
    intro r hr0 hr1
    have hd := hasDerivAt_powerSeries_real huUD_sum (by rw [abs_of_nonneg hr0]; exact hr1)
    have hval : (∑' n, ((n + 1 : ℕ) : ℝ) * uUD (n + 1) * r ^ n) = D r := by
      dsimp [uUD, D]
      refine tsum_congr fun n => ?_
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hne]
    rw [hval] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds r (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < 1 - r))]
      with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx_lt := abs_lt.mp (hx.trans_le (min_le_left _ _))
    have hx_lt2 := abs_lt.mp (hx.trans_le (min_le_right _ _))
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsx : Summable (fun n => uUD n * x ^ n) :=
      Summable.of_abs ((huUD_sum |x| (abs_nonneg x) hx_abs).congr fun n => by rw [abs_mul, abs_pow])
    rw [hsx.tsum_eq_zero_add]
    simp [uUD, UD]
  have hcauchy_nn : ∀ {u w : ℕ → ℝ}, (∀ n, 0 ≤ u n) → (∀ n, 0 ≤ w n) →
      Summable u → Summable w →
      Summable (fun m => ∑ i ∈ range (m + 1), u i * w (m - i)) ∧
        (∑' m, ∑ i ∈ range (m + 1), u i * w (m - i)) = (∑' i, u i) * (∑' j, w j) := by
    intro u w hu0 hw0 hu hw
    have hm := Summable.mul_of_nonneg hu hw hu0 hw0
    exact ⟨summable_sum_mul_range_of_summable_mul hm,
      (hu.tsum_mul_tsum_eq_tsum_sum_range hw hm).symm⟩
  have hD_eq : ∀ r : ℝ, 0 ≤ r → r < 1 → D r = A r - (ζ * AC ((r : ℂ) * ζ)).re := by
    intro r hr0 hr1
    have hsumC0 : Summable (fun n => (a n : ℂ) * ((r : ℂ) * ζ) ^ n) := by
      refine Summable.of_norm ((ha_sum r hr0 hr1).congr fun n => ?_)
      rw [norm_mul, norm_pow, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ha_pos n), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hre : (ζ * AC ((r : ℂ) * ζ)).re = ∑' n, (a n * (ζ ^ (n + 1)).re) * r ^ n := by
      dsimp [AC]
      rw [← hsumC0.tsum_mul_left ζ]
      have hmap := Complex.reCLM.map_tsum (hsumC0.mul_left ζ)
      change (∑' n, ζ * ((a n : ℂ) * ((r : ℂ) * ζ) ^ n)).re =
        ∑' n, (ζ * ((a n : ℂ) * ((r : ℂ) * ζ) ^ n)).re at hmap
      rw [hmap]
      refine tsum_congr fun n => ?_
      have hid : ζ * ((a n : ℂ) * ((r : ℂ) * ζ) ^ n) =
          ((a n * r ^ n : ℝ) : ℂ) * ζ ^ (n + 1) := by
        rw [mul_pow, pow_succ]; push_cast; ring
      rw [hid, Complex.re_ofReal_mul]
      ring
    have hsum_re : Summable (fun n => (a n * (ζ ^ (n + 1)).re) * r ^ n) := by
      refine Summable.of_abs ((ha_sum r hr0 hr1).of_nonneg_of_le (fun _ => by positivity) fun n => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (ha_pos n), abs_pow, abs_of_nonneg hr0]
      have h1 : |(ζ ^ (n + 1)).re| ≤ 1 := by
        have := Complex.abs_re_le_norm (ζ ^ (n + 1))
        rwa [norm_pow, hζ_norm, one_pow] at this
      have ha_nn : 0 ≤ a n := (ha_pos n).le
      calc
        a n * |(ζ ^ (n + 1)).re| * r ^ n ≤ a n * 1 * r ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ha_nn) (pow_nonneg hr0 n)
        _ = a n * r ^ n := by ring
    rw [hre, ← (ha_sum r hr0 hr1).tsum_sub hsum_re]
    dsimp [D, d]
    exact tsum_congr fun n => by ring
  have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have h1mD_lim : Tendsto (fun r : ℝ => (1 - r) * D r) (𝓝[<] 1) (𝓝 0) := by
    have hsub := hA_lim.sub hAC_lim
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hD_eq r hr.1.le hr.2]
    ring
  have hD_nn : ∀ r : ℝ, 0 ≤ r → r < 1 → 0 ≤ D r := fun r hr0 _ =>
    tsum_nonneg fun n => mul_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1) (pow_nonneg hr0 n)
  have hD_mono : ∀ r s : ℝ, 0 ≤ r → r ≤ s → s < 1 → D r ≤ D s := by
    intro r s hr0 hrs hs1
    have hs0 : 0 ≤ s := hr0.trans hrs
    have hsum_r : Summable (fun n => (a n * d n) * r ^ n) :=
      (hd_sum r hr0 (hrs.trans_lt hs1)).congr fun n => by
        rw [abs_of_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1)]
    have hsum_s : Summable (fun n => (a n * d n) * s ^ n) :=
      (hd_sum s hs0 hs1).congr fun n => by
        rw [abs_of_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1)]
    exact hsum_r.tsum_le_tsum
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrs n)
        (mul_nonneg (ha_pos n).le (hd_02 n).1))
      hsum_s
  have hD_atTop : Tendsto D (𝓝[<] 1) atTop := by
    let α : ℝ := c * a 0
    have hα_pos : 0 < α := mul_pos hc (ha_pos 0)
    let γ : ℝ := α * (‖1 - ζ‖ ^ 2 / 4)
    have hγ_pos : 0 < γ := by
      have hne : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne.symm
      have hnorm : 0 < ‖1 - ζ‖ := norm_pos_iff.mpr hne
      dsimp [γ]; positivity
    have hD1_lb : ∀ r : ℝ, 0 ≤ r → r < 1 → γ * (1 - r)⁻¹ ≤ D1 r + α * D r := by
      intro r hr0 hr1
      have hsum_D1 : Summable (fun m => (((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1))) * r ^ m) := by
        have hd1 := summable_deriv_series
          (u := fun n => ((a n * d n : ℝ) : ℂ))
          (fun t ht0 ht1 => by
            simpa [Complex.norm_real, Real.norm_eq_abs] using hd_sum t ht0 ht1)
          hr0 hr1
        refine hd1.congr fun m => ?_
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (ha_pos _).le (hd_02 _).1)]
      have hsum_D : Summable (fun m => (a m * d m) * r ^ m) :=
        (hd_sum r hr0 hr1).congr fun m => by
          rw [abs_of_nonneg (mul_nonneg (ha_pos m).le (hd_02 m).1)]
      have hterm : ∀ m : ℕ, γ * (a m * r ^ m) ≤
          (((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1))) * r ^ m +
          α * ((a m * d m) * r ^ m) := by
        intro m
        have hrec_m := hrec m
        have h0_le : c * a 0 * a m ≤ ((m : ℝ) + 1) * a (m + 1) := by
          rw [hrec_m]
          have hmem : (0 : ℕ) ∈ range (m + 1) := mem_range.mpr (by omega)
          have hsingle := single_le_sum
            (f := fun i => K i (m - i) * a i * a (m - i))
            (fun i _ => mul_nonneg (mul_nonneg (hc.le.trans (hK_lb i (m - i))) (ha_pos i).le)
              (ha_pos (m - i)).le)
            hmem
          rw [Nat.sub_zero] at hsingle
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hK_lb 0 m) (ha_pos 0).le) (ha_pos m).le).trans hsingle
        have hm_mul := mul_le_mul_of_nonneg_right h0_le (hd_02 (m + 1)).1
        have hcast : ((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1)) =
            (((m : ℝ) + 1) * a (m + 1)) * d (m + 1) := by push_cast; ring
        have hcon := hd_consec m
        have hr_nn : 0 ≤ r ^ m := pow_nonneg hr0 m
        have hstep : γ * a m ≤ ((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1)) + α * (a m * d m) := by
          rw [hcast]
          have hcon_mul := mul_le_mul_of_nonneg_left hcon (mul_nonneg hα_pos.le (ha_pos m).le)
          have h0_α : α * a m * d (m + 1) ≤ (((m : ℝ) + 1) * a (m + 1)) * d (m + 1) := by
            simpa [α, mul_assoc] using hm_mul
          dsimp [γ]
          linarith
        have := mul_le_mul_of_nonneg_right hstep hr_nn
        linarith
      calc
        γ * (1 - r)⁻¹ ≤ γ * A r := mul_le_mul_of_nonneg_left (hA_lb r hr0 hr1) hγ_pos.le
        _ = ∑' m, γ * (a m * r ^ m) := ((ha_sum r hr0 hr1).tsum_mul_left γ).symm
        _ ≤ ∑' m, ((((m + 1 : ℕ) : ℝ) * (a (m + 1) * d (m + 1))) * r ^ m +
              α * ((a m * d m) * r ^ m)) :=
            ((ha_sum r hr0 hr1).mul_left γ).tsum_le_tsum hterm (hsum_D1.add (hsum_D.mul_left α))
        _ = D1 r + α * D r := by
            rw [hsum_D1.tsum_add (hsum_D.mul_left α), hsum_D.tsum_mul_left α]
    have hD_log_lb : ∀ r : ℝ, 0 ≤ r → r < 1 →
        Real.exp (-α) * γ * (- Real.log (1 - r)) ≤ D r := by
      intro r hr0 hr1
      let g : ℝ → ℝ := fun s => - γ * Real.log (1 - s) - Real.exp (α * s) * D s
      have hg_d : ∀ s ∈ Set.Icc 0 r,
          HasDerivAt g (γ * (1 - s)⁻¹ - Real.exp (α * s) * (D1 s + α * D s)) s := by
        intro s hs
        have hs1 : s < 1 := hs.2.trans_lt hr1
        have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
          simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
        have hd1 : HasDerivAt (fun x : ℝ => - γ * Real.log (1 - x)) (γ * (1 - s)⁻¹) s := by
          have := ((hd_sub.log (by linarith : 1 - s ≠ 0)).const_mul (-γ))
          have hval : -γ * ((-1) / (1 - s)) = γ * (1 - s)⁻¹ := by ring
          rwa [hval] at this
        have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (α * x)) (Real.exp (α * s) * α) s := by
          have hlin : HasDerivAt (fun x : ℝ => α * x) α s := by
            simpa using (hasDerivAt_id' s).const_mul α
          exact hlin.exp
        have hd_prod := hd_exp.mul (hD_deriv s hs.1 hs1)
        have htot := hd1.sub hd_prod
        have hval : γ * (1 - s)⁻¹ - (Real.exp (α * s) * α * D s + Real.exp (α * s) * D1 s) =
            γ * (1 - s)⁻¹ - Real.exp (α * s) * (D1 s + α * D s) := by ring
        rwa [hval] at htot
      have hmvt := mvt_le_of_hasDerivAt_le (C := 0) hr0 hg_d fun s hs => by
        have hs1 : s < 1 := hs.2.trans_lt hr1
        have h1 : 1 ≤ Real.exp (α * s) := Real.one_le_exp (mul_nonneg hα_pos.le hs.1)
        have h2 := hD1_lb s hs.1 hs1
        have hnn : 0 ≤ D1 s + α * D s :=
          (mul_nonneg hγ_pos.le (inv_nonneg.mpr (by linarith))).trans h2
        have h3 : 1 * (D1 s + α * D s) ≤ Real.exp (α * s) * (D1 s + α * D s) :=
          mul_le_mul_of_nonneg_right h1 hnn
        linarith
      have hg0 : g 0 ≤ 0 := by
        dsimp [g]
        simp only [sub_zero, Real.log_one, mul_zero, Real.exp_zero, one_mul, zero_sub,
          neg_nonpos]
        exact hD_nn 0 le_rfl zero_lt_one
      have hexp_le : Real.exp (α * r) * D r ≤ Real.exp α * D r :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith)) (hD_nn r hr0 hr1)
      dsimp [g] at hmvt
      have hstep : - γ * Real.log (1 - r) ≤ Real.exp α * D r := by linarith
      have hm := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-α)).le
      have hrhs : Real.exp (-α) * (Real.exp α * D r) = D r := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hrhs] at hm
      linarith
    rw [Filter.tendsto_atTop]
    intro B
    let B' : ℝ := max B 1
    let c₁ : ℝ := Real.exp (-α) * γ
    have hc1_pos : 0 < c₁ := by dsimp [c₁]; positivity
    let δ : ℝ := min (1 / 2) (Real.exp (-(B' / c₁)))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1)] with r hr
    have hr0 : 0 ≤ r := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hr.1]
    have h1mr : 1 - r < Real.exp (-(B' / c₁)) :=
      lt_of_lt_of_le (by linarith [hr.1]) (min_le_right _ _)
    have hlog_lt : Real.log (1 - r) < -(B' / c₁) := by
      calc
        Real.log (1 - r) < Real.log (Real.exp (-(B' / c₁))) :=
          Real.log_lt_log (by linarith [hr.2]) h1mr
        _ = -(B' / c₁) := Real.log_exp _
    have hmul := mul_le_mul_of_nonneg_left (by linarith : B' / c₁ ≤ - Real.log (1 - r)) hc1_pos.le
    have hcancel : c₁ * (B' / c₁) = B' := by field_simp [hc1_pos.ne']
    rw [hcancel] at hmul
    have hB : B ≤ B' := le_max_left _ _
    exact hB.trans (hmul.trans (hD_log_lb r hr0 hr.2))
  have hUD_D_lim : Tendsto (fun r : ℝ => UD r / D r) (𝓝[<] 1) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r₁ : ℝ := max (1 / 2) (1 - ε / 3)
    have hr1_pos : 0 < r₁ := by dsimp [r₁]; positivity
    have hr1_lt1 : r₁ < 1 := max_lt (by norm_num) (by linarith)
    have h1mr1 : 1 - r₁ ≤ ε / 3 := by
      have : 1 - ε / 3 ≤ r₁ := le_max_right _ _
      linarith
    have hD_big : ∀ᶠ r in 𝓝[<] (1 : ℝ), max 1 (3 * (UD r₁ + 1) / ε) ≤ D r :=
      hD_atTop.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [Ioo_mem_nhdsLT hr1_lt1, hD_big] with r hr hDr
    have hr0 : 0 ≤ r := (hr1_pos.trans hr.1).le
    have hDr_pos : 0 < D r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hDr)
    have hUD_nn : 0 ≤ UD r :=
      tsum_nonneg fun n => mul_nonneg (mul_nonneg (div_pos (ha_pos n) (by positivity)).le
        (hd_02 n).1) (pow_nonneg hr0 _)
    have hUDr1_nn : 0 ≤ UD r₁ :=
      tsum_nonneg fun n => mul_nonneg (mul_nonneg (div_pos (ha_pos n) (by positivity)).le
        (hd_02 n).1) (pow_nonneg hr1_pos.le _)
    have hmvt := mvt_le_of_hasDerivAt_le (C := D r) hr.1.le
      (fun s hs => hUD_deriv s (hr1_pos.le.trans hs.1) (hs.2.trans_lt hr.2))
      (fun s hs => hD_mono s r (hr1_pos.le.trans hs.1) hs.2 hr.2)
    have hUD_le : UD r ≤ UD r₁ + D r * (ε / 3) := by
      have : r - r₁ ≤ ε / 3 := by linarith [hr.2]
      nlinarith [mul_le_mul_of_nonneg_left this hDr_pos.le]
    have hquot_le : UD r / D r ≤ UD r₁ / D r + ε / 3 := by
      have := div_le_div_of_nonneg_right hUD_le hDr_pos.le
      rwa [add_div, mul_div_cancel_left₀ _ hDr_pos.ne'] at this
    have hfirst_lt : UD r₁ / D r < ε / 2 := by
      rw [div_lt_iff₀ hDr_pos]
      have h2 : 3 * (UD r₁ + 1) / ε ≤ D r := (le_max_right _ _).trans hDr
      have hm := mul_le_mul_of_nonneg_right h2 hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at hm
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hUD_nn hDr_pos.le)]
    linarith
  have hD1_diff : ∀ r : ℝ, 0 < r → r < 1 →
      (2 * A r - D r) * D r - (8 * UD r * A r + 8 * J r * D r) / r ≤ D1 r := by
    intro r hr0 hr1
    have hA_sq : A r * A r =
        (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) + E r := by
      rcases hcauchy_nn (u := fun n => a n * r ^ n) (w := fun n => a n * r ^ n)
        (fun n => mul_nonneg (ha_pos n).le (pow_nonneg hr0.le n))
        (fun n => mul_nonneg (ha_pos n).le (pow_nonneg hr0.le n))
        (ha_sum r hr0.le hr1) (ha_sum r hr0.le hr1) with ⟨hcsum, hceq⟩
      have hsum_A1 : Summable (fun m => ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) := by
        have hd := summable_deriv_series (u := fun n => (a n : ℂ))
          (fun t ht0 ht1 => by
            simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _)] using ha_sum t ht0 ht1)
          hr0.le hr1
        refine hd.congr fun m => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _)]
      rw [← hceq, ← hsum_A1.tsum_add (he_sum r hr0.le hr1)]
      refine tsum_congr fun m => ?_
      have hm_eq := he_def m
      have hconv : (∑ i ∈ range (m + 1), (a i * r ^ i) * (a (m - i) * r ^ (m - i))) =
          (∑ i ∈ range (m + 1), a i * a (m - i)) * r ^ m := by
        rw [Finset.sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hpow : r ^ m = r ^ i * r ^ (m - i) := by
          rw [← pow_add, show i + (m - i) = m by omega]
        rw [hpow]; ring
      rw [hconv, hm_eq]
      push_cast
      ring
    have hAC_sq : ((ζ * AC ((r : ℂ) * ζ)) ^ 2).re =
        (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * (ζ ^ (m + 2)).re * r ^ m) +
        (ζ ^ 2 * EC ((r : ℂ) * ζ)).re := by
      have hnormC : Summable (fun n => ‖(a n : ℂ) * ((r : ℂ) * ζ) ^ n‖) := by
        refine (ha_sum r hr0.le hr1).congr fun n => ?_
        rw [norm_mul, norm_pow, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (ha_pos n), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      rcases tsum_cauchy_mul_complex hnormC hnormC with ⟨hcsumC, hceqC⟩
      have h1 : (ζ * AC ((r : ℂ) * ζ)) ^ 2 = ζ ^ 2 * (AC ((r : ℂ) * ζ) * AC ((r : ℂ) * ζ)) := by ring
      rw [h1, ← hceqC, ← hcsumC.tsum_mul_left (ζ ^ 2)]
      have hmapC := Complex.reCLM.map_tsum (hcsumC.mul_left (ζ ^ 2))
      change (∑' m, ζ ^ 2 * ∑ i ∈ range (m + 1),
          ((a i : ℂ) * ((r : ℂ) * ζ) ^ i) * ((a (m - i) : ℂ) * ((r : ℂ) * ζ) ^ (m - i))).re =
        ∑' m, (ζ ^ 2 * ∑ i ∈ range (m + 1),
          ((a i : ℂ) * ((r : ℂ) * ζ) ^ i) * ((a (m - i) : ℂ) * ((r : ℂ) * ζ) ^ (m - i))).re at hmapC
      rw [hmapC]
      have hsum_A1C : Summable (fun m => ((m + 1 : ℕ) : ℝ) * a (m + 1) * (ζ ^ (m + 2)).re * r ^ m) := by
        have hd := summable_deriv_series (u := fun n => (a n : ℂ))
          (fun t ht0 ht1 => by
            simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _)] using ha_sum t ht0 ht1)
          hr0.le hr1
        refine Summable.of_abs (hd.of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _), abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (ha_pos _), abs_pow, abs_of_pos hr0]
        have hre1 : |(ζ ^ (m + 2)).re| ≤ 1 := by
          have := Complex.abs_re_le_norm (ζ ^ (m + 2))
          rwa [norm_pow, hζ_norm, one_pow] at this
        have ha1_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * a (m + 1) := mul_nonneg (Nat.cast_nonneg _) (ha_pos _).le
        calc
          ((m + 1 : ℕ) : ℝ) * a (m + 1) * |(ζ ^ (m + 2)).re| * r ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * a (m + 1) * 1 * r ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre1 ha1_nn) (pow_nonneg hr0.le m)
          _ = ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m := by ring
      have hsum_EC0 : Summable (fun m => (e m : ℂ) * ((r : ℂ) * ζ) ^ m) := by
        refine Summable.of_norm ((he_sum r hr0.le hr1).congr fun m => ?_)
        rw [norm_mul, norm_pow, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (he_bounds m).1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hEC_re : (ζ ^ 2 * EC ((r : ℂ) * ζ)).re = ∑' m, e m * (ζ ^ (m + 2)).re * r ^ m := by
        dsimp [EC]
        rw [← hsum_EC0.tsum_mul_left (ζ ^ 2)]
        have hmapE := Complex.reCLM.map_tsum (hsum_EC0.mul_left (ζ ^ 2))
        change (∑' m, ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m)).re =
          ∑' m, (ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m)).re at hmapE
        rw [hmapE]
        refine tsum_congr fun m => ?_
        have hid : ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m) =
            ((e m * r ^ m : ℝ) : ℂ) * ζ ^ (m + 2) := by
          rw [mul_pow, pow_add]; push_cast; ring
        rw [hid, Complex.re_ofReal_mul]; ring
      have hsum_ECre : Summable (fun m => e m * (ζ ^ (m + 2)).re * r ^ m) := by
        refine Summable.of_abs ((he_sum r hr0.le hr1).of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (he_bounds m).1, abs_pow, abs_of_pos hr0]
        have hre1 : |(ζ ^ (m + 2)).re| ≤ 1 := by
          have := Complex.abs_re_le_norm (ζ ^ (m + 2))
          rwa [norm_pow, hζ_norm, one_pow] at this
        calc
          e m * |(ζ ^ (m + 2)).re| * r ^ m ≤ e m * 1 * r ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre1 (he_bounds m).1) (pow_nonneg hr0.le m)
          _ = e m * r ^ m := by ring
      rw [hEC_re, ← hsum_A1C.tsum_add hsum_ECre]
      refine tsum_congr fun m => ?_
      have hconv : (∑ i ∈ range (m + 1),
          ((a i : ℂ) * ((r : ℂ) * ζ) ^ i) * ((a (m - i) : ℂ) * ((r : ℂ) * ζ) ^ (m - i))) =
          (((∑ i ∈ range (m + 1), a i * a (m - i)) * r ^ m : ℝ) : ℂ) * ζ ^ m := by
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hp1 : (r : ℂ) ^ m = (r : ℂ) ^ i * (r : ℂ) ^ (m - i) := by
          rw [← pow_add, show i + (m - i) = m by omega]
        have hp2 : ζ ^ m = ζ ^ i * ζ ^ (m - i) := by
          rw [← pow_add, show i + (m - i) = m by omega]
        rw [mul_pow, mul_pow, hp1, hp2]; ring
      change (ζ ^ 2 * ∑ i ∈ range (m + 1), _).re = _
      rw [hconv]
      have hid2 : ζ ^ 2 * ((((∑ i ∈ range (m + 1), a i * a (m - i)) * r ^ m : ℝ) : ℂ) * ζ ^ m) =
          (((∑ i ∈ range (m + 1), a i * a (m - i)) * r ^ m : ℝ) : ℂ) * ζ ^ (m + 2) := by
        rw [pow_add]; ring
      rw [hid2, Complex.re_ofReal_mul]
      have hm_eq := he_def m
      rw [hm_eq]
      push_cast
      ring
    have hD1_identity : D1 r = (A r * A r - ((ζ * AC ((r : ℂ) * ζ)) ^ 2).re) -
        (E r - (ζ ^ 2 * EC ((r : ℂ) * ζ)).re) := by
      have hsum_A1 : Summable (fun m => ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) := by
        have hd := summable_deriv_series (u := fun n => (a n : ℂ))
          (fun t ht0 ht1 => by
            simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _)] using ha_sum t ht0 ht1)
          hr0.le hr1
        refine hd.congr fun m => ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos _)]
      have hsum_A1re : Summable (fun m => ((m + 1 : ℕ) : ℝ) * a (m + 1) * (ζ ^ (m + 2)).re * r ^ m) := by
        refine Summable.of_abs (hsum_A1.of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_pos (ha_pos _), abs_pow, abs_of_pos hr0]
        have hre1 : |(ζ ^ (m + 2)).re| ≤ 1 := by
          have := Complex.abs_re_le_norm (ζ ^ (m + 2))
          rwa [norm_pow, hζ_norm, one_pow] at this
        have ha1_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) * a (m + 1) := mul_nonneg (Nat.cast_nonneg _) (ha_pos _).le
        calc
          ((m + 1 : ℕ) : ℝ) * a (m + 1) * |(ζ ^ (m + 2)).re| * r ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * a (m + 1) * 1 * r ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre1 ha1_nn) (pow_nonneg hr0.le m)
          _ = ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m := by ring
      have hD1_sub : D1 r = (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * r ^ m) -
          (∑' m, ((m + 1 : ℕ) : ℝ) * a (m + 1) * (ζ ^ (m + 2)).re * r ^ m) := by
        rw [← hsum_A1.tsum_sub hsum_A1re]
        dsimp [D1, d]
        exact tsum_congr fun m => by ring
      linarith [hA_sq, hAC_sq, hD1_sub]
    have hmain_lb : (2 * A r - D r) * D r ≤ A r * A r - ((ζ * AC ((r : ℂ) * ζ)) ^ 2).re := by
      let X : ℂ := ζ * AC ((r : ℂ) * ζ)
      have hX_re : X.re = A r - D r := by dsimp [X]; linarith [hD_eq r hr0.le hr1]
      have hX_sq : (X ^ 2).re ≤ (A r - D r) * (A r - D r) := by
        rw [sq, Complex.mul_re, hX_re]
        nlinarith [sq_nonneg X.im]
      dsimp [X] at hX_sq
      nlinarith [hX_sq]
    have herr_ub : E r - (ζ ^ 2 * EC ((r : ℂ) * ζ)).re ≤
        (8 * UD r * A r + 8 * J r * D r) / r := by
      have hsum_EC0 : Summable (fun m => (e m : ℂ) * ((r : ℂ) * ζ) ^ m) := by
        refine Summable.of_norm ((he_sum r hr0.le hr1).congr fun m => ?_)
        rw [norm_mul, norm_pow, norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (he_bounds m).1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hEC_re : (ζ ^ 2 * EC ((r : ℂ) * ζ)).re = ∑' m, e m * (ζ ^ (m + 2)).re * r ^ m := by
        dsimp [EC]
        rw [← hsum_EC0.tsum_mul_left (ζ ^ 2)]
        have hmapE := Complex.reCLM.map_tsum (hsum_EC0.mul_left (ζ ^ 2))
        change (∑' m, ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m)).re =
          ∑' m, (ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m)).re at hmapE
        rw [hmapE]
        refine tsum_congr fun m => ?_
        have hid : ζ ^ 2 * ((e m : ℂ) * ((r : ℂ) * ζ) ^ m) =
            ((e m * r ^ m : ℝ) : ℂ) * ζ ^ (m + 2) := by
          rw [mul_pow, pow_add]; push_cast; ring
        rw [hid, Complex.re_ofReal_mul]; ring
      have hsum_ECre : Summable (fun m => e m * (ζ ^ (m + 2)).re * r ^ m) := by
        refine Summable.of_abs ((he_sum r hr0.le hr1).of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (he_bounds m).1, abs_pow, abs_of_pos hr0]
        have hre1 : |(ζ ^ (m + 2)).re| ≤ 1 := by
          have := Complex.abs_re_le_norm (ζ ^ (m + 2))
          rwa [norm_pow, hζ_norm, one_pow] at this
        calc
          e m * |(ζ ^ (m + 2)).re| * r ^ m ≤ e m * 1 * r ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre1 (he_bounds m).1) (pow_nonneg hr0.le m)
          _ = e m * r ^ m := by ring
      have hdiff_E : r * (E r - (ζ ^ 2 * EC ((r : ℂ) * ζ)).re) =
          ∑' m, e m * d (m + 1) * r ^ (m + 1) := by
        rw [hEC_re, ← (he_sum r hr0.le hr1).tsum_sub hsum_ECre,
          ← ((he_sum r hr0.le hr1).sub hsum_ECre).tsum_mul_left r]
        dsimp [d]
        refine tsum_congr fun m => by rw [pow_succ]; ring
      have hsum_UD : Summable (fun n => ((a n / ((n : ℝ) + 1)) * d n) * r ^ (n + 1)) := by
        have := (huUD_sum r hr0.le hr1).comp_injective Nat.succ_injective
        refine this.congr fun n => ?_
        dsimp [uUD]
        rw [abs_of_nonneg (mul_nonneg (div_pos (ha_pos n) (by positivity)).le (hd_02 n).1)]
      have hsum_J : Summable (fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) := by
        have : (fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) =
            fun n => r * ((a n / ((n : ℝ) + 1)) * r ^ n) := by ext n; rw [pow_succ]; ring
        rw [this]
        refine ((ha_sum r hr0.le hr1).of_nonneg_of_le
          (fun n => mul_nonneg (div_nonneg (ha_pos n).le (by positivity)) (pow_nonneg hr0.le n))
          fun n => ?_).mul_left r
        exact mul_le_mul_of_nonneg_right
          (div_le_self (ha_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_nonneg hr0.le n)
      have hsum_D : Summable (fun n => (a n * d n) * r ^ n) :=
        (hd_sum r hr0.le hr1).congr fun n => by
          rw [abs_of_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1)]
      rcases hcauchy_nn
        (u := fun n => ((a n / ((n : ℝ) + 1)) * d n) * r ^ (n + 1))
        (w := fun n => a n * r ^ n)
        (fun n => mul_nonneg (mul_nonneg (div_nonneg (ha_pos n).le (by positivity)) (hd_02 n).1)
          (pow_nonneg hr0.le _))
        (fun n => mul_nonneg (ha_pos n).le (pow_nonneg hr0.le _))
        hsum_UD (ha_sum r hr0.le hr1) with ⟨hcs1, hceq1⟩
      rcases hcauchy_nn
        (u := fun n => (a n / ((n : ℝ) + 1)) * r ^ (n + 1))
        (w := fun n => (a n * d n) * r ^ n)
        (fun n => mul_nonneg (div_nonneg (ha_pos n).le (by positivity)) (pow_nonneg hr0.le _))
        (fun n => mul_nonneg (mul_nonneg (ha_pos n).le (hd_02 n).1) (pow_nonneg hr0.le _))
        hsum_J hsum_D with ⟨hcs2, hceq2⟩
      have hterm_ed : ∀ m : ℕ, e m * d (m + 1) * r ^ (m + 1) ≤
          8 * (∑ i ∈ range (m + 1), (((a i / ((i : ℝ) + 1)) * d i) * r ^ (i + 1)) * (a (m - i) * r ^ (m - i))) +
          8 * (∑ i ∈ range (m + 1), ((a i / ((i : ℝ) + 1)) * r ^ (i + 1)) * ((a (m - i) * d (m - i)) * r ^ (m - i))) := by
        intro m
        have he_m := (he_bounds m).2
        have hmul_d := mul_le_mul_of_nonneg_right he_m (hd_02 (m + 1)).1
        have hstep : e m * d (m + 1) ≤
            8 * (∑ i ∈ range (m + 1), ((a i / ((i : ℝ) + 1)) * d i) * a (m - i)) +
            8 * (∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * (a (m - i) * d (m - i))) := by
          calc
            e m * d (m + 1)
              ≤ ∑ i ∈ range (m + 1), 4 * ((a i / ((i : ℝ) + 1)) * a (m - i)) * d (m + 1) := by
                rw [mul_sum, Finset.sum_mul] at hmul_d
                exact hmul_d
            _ ≤ ∑ i ∈ range (m + 1),
                  (8 * (((a i / ((i : ℝ) + 1)) * d i) * a (m - i)) +
                   8 * ((a i / ((i : ℝ) + 1)) * (a (m - i) * d (m - i)))) := by
                refine sum_le_sum fun i hi => ?_
                rw [mem_range] at hi
                have hdm : d (m + 1) ≤ 2 * (d i + d (m - i)) := by
                  have := hd_sub i (m - i)
                  rwa [show i + (m - i) + 1 = m + 1 by omega] at this
                have hnn : 0 ≤ 4 * ((a i / ((i : ℝ) + 1)) * a (m - i)) := by
                  have := ha_pos i; have := ha_pos (m - i); positivity
                have := mul_le_mul_of_nonneg_left hdm hnn
                linarith
            _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have hrm1 := mul_le_mul_of_nonneg_right hstep (pow_nonneg hr0.le (m + 1))
        refine hrm1.trans (le_of_eq ?_)
        rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> congr 1 <;> refine sum_congr rfl fun i hi => ?_
        · rw [mem_range] at hi
          have hpow : r ^ (m + 1) = r ^ (i + 1) * r ^ (m - i) := by
            rw [← pow_add, show i + 1 + (m - i) = m + 1 by omega]
          rw [hpow]; ring
        · rw [mem_range] at hi
          have hpow : r ^ (m + 1) = r ^ (i + 1) * r ^ (m - i) := by
            rw [← pow_add, show i + 1 + (m - i) = m + 1 by omega]
          rw [hpow]; ring
      have hsum_ed : Summable (fun m => e m * d (m + 1) * r ^ (m + 1)) := by
        refine ((hcs1.mul_left 8).add (hcs2.mul_left 8)).of_nonneg_of_le
          (fun m => mul_nonneg (mul_nonneg (he_bounds m).1 (hd_02 (m + 1)).1)
            (pow_nonneg hr0.le _)) hterm_ed
      rw [le_div_iff₀' hr0, hdiff_E]
      calc
        ∑' m, e m * d (m + 1) * r ^ (m + 1)
          ≤ ∑' m, (8 * (∑ i ∈ range (m + 1), (((a i / ((i : ℝ) + 1)) * d i) * r ^ (i + 1)) * (a (m - i) * r ^ (m - i))) +
                   8 * (∑ i ∈ range (m + 1), ((a i / ((i : ℝ) + 1)) * r ^ (i + 1)) * ((a (m - i) * d (m - i)) * r ^ (m - i)))) :=
            hsum_ed.tsum_le_tsum hterm_ed ((hcs1.mul_left 8).add (hcs2.mul_left 8))
        _ = 8 * UD r * A r + 8 * J r * D r := by
            rw [(hcs1.mul_left 8).tsum_add (hcs2.mul_left 8), hcs1.tsum_mul_left 8,
              hcs2.tsum_mul_left 8, hceq1, hceq2]
            dsimp [UD, A, J, D]
            ring
    linarith [hD1_identity, hmain_lb, herr_ub]
  have hmain_coeff_lim : Tendsto (fun r : ℝ => (1 - r) * (2 * A r - D r)) (𝓝[<] 1) (𝓝 2) := by
    have h1 := (hA_lim.const_mul 2).sub h1mD_lim
    have hval : 2 * (1 : ℝ) - 0 = 2 := by norm_num
    rw [hval] at h1
    exact h1.congr fun r => by ring
  have herr_coeff_lim : Tendsto
      (fun r : ℝ => (1 - r) * ((8 * (UD r / D r) + 8 * (J r / A r)) * A r / r))
      (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 8 * (UD r / D r) + 8 * (J r / A r)) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hUD_D_lim.const_mul 8).add (hJA_lim.const_mul 8)
    have h2 : Tendsto (fun r : ℝ => (1 - r) * A r / r) (𝓝[<] 1) (𝓝 1) := by
      have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hdiv := hA_lim.div hid one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have h3 := h1.mul h2
    rw [zero_mul] at h3
    exact h3.congr fun r => by ring
  have hgev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      0 < r ∧ r < 1 ∧ 1 ≤ D r ∧ 7 / 4 < (1 - r) * (2 * A r - D r) ∧
      (1 - r) * ((8 * (UD r / D r) + 8 * (J r / A r)) * A r / r) < 1 / 4 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
      hD_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
      hmain_coeff_lim.eventually (lt_mem_nhds (by norm_num : (7 / 4 : ℝ) < 2)),
      herr_coeff_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))]
      with r hr hD1 hm he
    exact ⟨hr.1, hr.2, hD1, hm, he⟩
  rw [Filter.Eventually, mem_nhdsLT_iff_exists_Ioo_subset] at hgev
  rcases hgev with ⟨l, hl1, hsub⟩
  let r₂ : ℝ := (max (1 / 2) l + 1) / 2
  have hr2_in : r₂ ∈ Set.Ioo l 1 := by
    have : l ≤ max (1 / 2) l := le_max_right _ _
    have : max (1 / 2) l < 1 := max_lt (by norm_num) hl1
    dsimp [r₂]; constructor <;> linarith
  have hr2_prop := hsub hr2_in
  let g : ℝ → ℝ := fun r => (1 - r) ^ (3 / 2 : ℝ) * D r
  have hg2_pos : 0 < g r₂ := by
    dsimp [g]
    exact mul_pos (Real.rpow_pos_of_pos (by linarith [hr2_in.2]) _) (by linarith [hr2_prop.2.2.1])
  have hg_mono : ∀ r : ℝ, r₂ ≤ r → r < 1 → g r₂ ≤ g r := by
    intro r hrr2 hr1
    let φ : ℝ → ℝ := fun s => - g s
    have hφ_d : ∀ s ∈ Set.Icc r₂ r, HasDerivAt φ
        (- ((1 - s) ^ (1 / 2 : ℝ) * ((1 - s) * D1 s - (3 / 2) * D s))) s := by
      intro s hs
      have hs_in : s ∈ Set.Ioo l 1 := ⟨hr2_in.1.trans_le hs.1, hs.2.trans_lt hr1⟩
      have hs_p := hsub hs_in
      have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
        simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
      have hd_rp : HasDerivAt (fun x : ℝ => (1 - x) ^ (3 / 2 : ℝ))
          (((3 / 2 : ℝ) * (1 - s) ^ ((3 / 2 : ℝ) - 1)) * (-1)) s :=
        (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hs_p.2.1] : 1 - s ≠ 0))).comp s hd_sub
      have hd_prod := (hd_rp.mul (hD_deriv s hs_p.1.le hs_p.2.1)).neg
      have hsplit : (1 - s) ^ (3 / 2 : ℝ) = (1 - s) ^ (1 / 2 : ℝ) * (1 - s) := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
          Real.rpow_add (by linarith [hs_p.2.1] : 0 < 1 - s), Real.rpow_one]
      have hexp1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      have hval : -(((3 / 2 : ℝ) * (1 - s) ^ ((3 / 2 : ℝ) - 1) * -1) * D s +
          (1 - s) ^ (3 / 2 : ℝ) * D1 s) =
          -((1 - s) ^ (1 / 2 : ℝ) * ((1 - s) * D1 s - (3 / 2) * D s)) := by
        rw [hexp1, hsplit]; ring
      rwa [hval] at hd_prod
    have hmvt := mvt_le_of_hasDerivAt_le (C := 0) hrr2 hφ_d fun s hs => by
      have hs_in : s ∈ Set.Ioo l 1 := ⟨hr2_in.1.trans_le hs.1, hs.2.trans_lt hr1⟩
      rcases hsub hs_in with ⟨hs0, hs1, hDs1, hmain_s, herr_s⟩
      have hDs_pos : 0 < D s := by linarith
      have hAs_pos : 0 < A s :=
        lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hA_lb s hs0.le hs1)
      have hdiff_s := hD1_diff s hs0 hs1
      have hrew : (8 * UD s * A s + 8 * J s * D s) / s =
          ((8 * (UD s / D s) + 8 * (J s / A s)) * A s / s) * D s := by
        field_simp [hDs_pos.ne', hAs_pos.ne', hs0.ne']
      rw [hrew] at hdiff_s
      have hmul1s := mul_le_mul_of_nonneg_left hdiff_s (by linarith : 0 ≤ 1 - s)
      have hlb : (3 / 2) * D s ≤ (1 - s) * D1 s := by
        have h1 : (7 / 4) * D s < ((1 - s) * (2 * A s - D s)) * D s :=
          mul_lt_mul_of_pos_right hmain_s hDs_pos
        have h2 : ((1 - s) * ((8 * (UD s / D s) + 8 * (J s / A s)) * A s / s)) * D s <
            (1 / 4) * D s :=
          mul_lt_mul_of_pos_right herr_s hDs_pos
        linarith
      have hrp_nn : 0 ≤ (1 - s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      nlinarith [mul_nonneg hrp_nn (by linarith : 0 ≤ (1 - s) * D1 s - (3 / 2) * D s)]
    dsimp [φ] at hmvt
    linarith
  have hcontra_ev : ∀ᶠ r in 𝓝[<] (1 : ℝ), (1 - r) * D r < g r₂ :=
    h1mD_lim.eventually (gt_mem_nhds hg2_pos)
  have hmem : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo r₂ 1 ∧ (1 - r) * D r < g r₂ := by
    filter_upwards [Ioo_mem_nhdsLT hr2_in.2, hcontra_ev] with r hr1 hr2
    exact ⟨hr1, hr2⟩
  rcases hmem.exists with ⟨r, ⟨hrr2, hr1⟩, hlt⟩
  have hgr := hg_mono r hrr2.le hr1
  have hr_in : r ∈ Set.Ioo l 1 := ⟨hr2_in.1.trans hrr2, hr1⟩
  have hDr_pos : 0 < D r := by linarith [(hsub hr_in).2.2.1]
  have hr0 : 0 < r := (hsub hr_in).1
  have hrpow_le : (1 - r) ^ (3 / 2 : ℝ) ≤ 1 - r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (x := 1 - r) (y := 3 / 2) (z := 1)
        (by linarith) (by linarith) (by norm_num)
  have hge : g r₂ ≤ (1 - r) * D r :=
    hgr.trans (mul_le_mul_of_nonneg_right hrpow_le hDr_pos.le)
  linarith

-- 5. Full 2D first-order expansion at z = 1, continuous quotient Q, and disk lower bound

theorem boundary_singularity_analysis
    {a e y : ℕ → ℝ} {K : ℕ → ℕ → ℝ} {c C₂ : ℝ}
    (hc : 0 < c)
    (ha_pos : ∀ n, 0 < a n)
    (hK_lb : ∀ i j, c ≤ K i j)
    (hrec : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) =
      ∑ i ∈ range (m + 1), K i (m - i) * a i * a (m - i))
    (he_def : ∀ m : ℕ, e m = (∑ i ∈ range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1))
    (he_bounds : ∀ m, 0 ≤ e m ∧
      e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i))
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (he_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun m => e m * r ^ m))
    (hy0 : y 0 = 1)
    (hy_rec1 : ∀ n : ℕ, ((n : ℝ) + 1) * y (n + 1) = - ∑ i ∈ range (n + 1), a i * y (n - i))
    (hy_rec2 : ∀ n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * y (n + 2) =
      ∑ k ∈ range (n + 1), e k * y (n - k))
    (hy_sum : Summable (fun n => |y n|))
    (hC2 : 0 < C₂)
    (hA_lb : ∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r)⁻¹ ≤ ∑' n, a n * r ^ n)
    (hE_ub : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∑' m, e m * r ^ m) ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r))
    (hJA_lim : Tendsto (fun r : ℝ =>
      (∑' n, (a n / ((n : ℝ) + 1)) * r ^ (n + 1)) / (∑' n, a n * r ^ n)) (𝓝[<] 1) (𝓝 0))
    (hA_lim : Tendsto (fun r : ℝ => (1 - r) * (∑' n, a n * r ^ n)) (𝓝[<] 1) (𝓝 1)) :
    let YC : ℂ → ℂ := fun z => ∑' n, (y n : ℂ) * z ^ n
    let YC1 : ℂ → ℂ := fun z => ∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n
    let AC : ℂ → ℂ := fun z => ∑' n, (a n : ℂ) * z ^ n
    YC 1 = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → YC z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ < 1 → YC1 z = - AC z * YC z) ∧
    (∃ C₃ : ℝ, 0 < C₃ ∧ ∀ z : ℂ, ‖z‖ < 1 →
      ‖YC1 z‖ ≤ C₃ * (1 - Real.log (1 - ‖z‖)) ^ 2) ∧
    (∃ (d₁ : ℂ) (C₁₀ c₀ : ℝ), d₁ ≠ 0 ∧ 0 < C₁₀ ∧ 0 < c₀ ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖YC z - d₁ * (z - 1)‖ ≤ C₁₀ * ‖z - 1‖ ^ (5 / 4 : ℝ)) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → c₀ * ‖1 - z‖ ≤ ‖YC z‖)) := by
  intro YC YC1 AC
  rcases disk_Y_ode_and_holder ha_pos ha_sum (fun m => (he_bounds m).1) he_sum hy0 hy_rec1
    hy_rec2 hy_sum hC2 hA_lb hE_ub with
    ⟨hMY_pos, hYC_cont, hYC_le, hdisk, hYC_one, ⟨C₃, hC3_pos, hYC1_ub⟩, ⟨C_H, hCH_pos, hholder⟩⟩
  change YC 1 = 0 at hYC_one
  change ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖YC z - YC w‖ ≤ C_H * ‖z - w‖ ^ (15 / 16 : ℝ) at hholder
  have hY_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → YC z ≠ 0 := by
    intro z hz hne
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact (hdisk z hlt).2.2.2.2.2.2.1
    · exact no_competing_boundary_zero hc ha_pos hK_lb hrec he_def he_bounds ha_sum he_sum
        hA_lb hJA_lim hA_lim hC2 hCH_pos hdisk hYC_cont hholder heq hne
  rcases boundary_zero_radial_asymptotic ha_pos ha_sum hC2 hCH_pos hA_lim hdisk hYC_cont hholder
    (by simp : ‖(1 : ℂ)‖ = 1) hYC_one with ⟨d₁, C₆, hd1_ne, hC6_pos, hrad1, _⟩
  let YC2 : ℂ → ℂ := fun z =>
    ∑' n, ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) * z ^ n
  let EC : ℂ → ℂ := fun z => ∑' m, (e m : ℂ) * z ^ m
  let M_Y : ℝ := ∑' n, |y n|
  let K_far : ℝ := (M_Y + 2 * ‖d₁‖) * 2 ^ (5 / 4 : ℝ)
  let M₂ : ℝ := 96 * C₂ * C_H
  let M₃ : ℝ := 6 * M₂ + C₆
  let C₁₀ : ℝ := K_far + C_H + ‖d₁‖ + M₃ + C₆ + 1
  have hC10_pos : 0 < C₁₀ := by
    dsimp [C₁₀, K_far, M₃, M₂]
    positivity
  have h2d_exp : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖YC z - d₁ * (z - 1)‖ ≤ C₁₀ * ‖z - 1‖ ^ (5 / 4 : ℝ) := by
    intro z hz
    let δ : ℝ := ‖z - 1‖
    have hδ0 : 0 ≤ δ := norm_nonneg _
    by_cases hδ_zero : δ = 0
    · have hz1 : z = 1 := sub_eq_zero.mp (norm_eq_zero.mp hδ_zero)
      subst hz1
      simp [hYC_one, Real.zero_rpow (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
      by_cases hδ_half : 1 / 2 ≤ δ
      · have h1 : (2 : ℝ)⁻¹ ^ (5 / 4 : ℝ) ≤ δ ^ (5 / 4 : ℝ) := by
          refine Real.rpow_le_rpow (by norm_num) ?_ (by norm_num)
          linarith
        have hinv : (2 : ℝ) ^ (5 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (5 / 4 : ℝ) = 1 := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
        have h1_le : 1 ≤ 2 ^ (5 / 4 : ℝ) * δ ^ (5 / 4 : ℝ) := by
          rw [← hinv]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hzm1 : ‖z - 1‖ ≤ 2 := by
          calc
            ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by simp [hz]
            _ = 2 := by norm_num
        have hub : ‖YC z - d₁ * (z - 1)‖ ≤ M_Y + 2 * ‖d₁‖ := by
          calc
            ‖YC z - d₁ * (z - 1)‖ ≤ ‖YC z‖ + ‖d₁ * (z - 1)‖ := norm_sub_le _ _
            _ = ‖YC z‖ + ‖d₁‖ * ‖z - 1‖ := by rw [norm_mul]
            _ ≤ M_Y + ‖d₁‖ * 2 := add_le_add (hYC_le z hz)
                (mul_le_mul_of_nonneg_left hzm1 (norm_nonneg _))
            _ = M_Y + 2 * ‖d₁‖ := by ring
        calc
          ‖YC z - d₁ * (z - 1)‖ ≤ (M_Y + 2 * ‖d₁‖) * 1 := by linarith
          _ ≤ (M_Y + 2 * ‖d₁‖) * (2 ^ (5 / 4 : ℝ) * δ ^ (5 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = K_far * δ ^ (5 / 4 : ℝ) := by dsimp [K_far]; ring
          _ ≤ C₁₀ * δ ^ (5 / 4 : ℝ) := by
              have hnn : 0 ≤ C_H + ‖d₁‖ + M₃ + C₆ + 1 := by dsimp [M₃, M₂]; positivity
              exact mul_le_mul_of_nonneg_right (by dsimp [C₁₀]; linarith) (by positivity)
      · push Not at hδ_half
        have hδ_lt1 : δ < 1 := by linarith
        let s : ℝ := 1 - δ ^ (4 / 3 : ℝ)
        have hδ43_pos : 0 < δ ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hδ_pos _
        have hδ43_le_δ : δ ^ (4 / 3 : ℝ) ≤ δ := by
          nth_rw 2 [← Real.rpow_one δ]
          exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
        have hs0 : 0 < s := by dsimp [s]; linarith
        have hs1 : s < 1 := by dsimp [s]; linarith
        have h1ms : 1 - s = δ ^ (4 / 3 : ℝ) := by dsimp [s]; ring
        let f : ℂ → ℂ := fun w => YC w - d₁ * (w - 1)
        have hseg1 : ‖f z - f ((s : ℂ) * z)‖ ≤ (C_H + ‖d₁‖) * δ ^ (5 / 4 : ℝ) := by
          have hid : f z - f ((s : ℂ) * z) =
              (YC z - YC ((s : ℂ) * z)) - d₁ * (z - (s : ℂ) * z) := by
            dsimp [f]; ring
          have hdist_sz : ‖z - (s : ℂ) * z‖ ≤ δ ^ (4 / 3 : ℝ) := by
            have : z - (s : ℂ) * z = ((1 - s : ℝ) : ℂ) * z := by push_cast; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
              h1ms]
            exact mul_le_of_le_one_right hδ43_pos.le hz
          have hsz_norm : ‖(s : ℂ) * z‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
            exact mul_le_one₀ hs1.le (norm_nonneg z) hz
          have hh := hholder z ((s : ℂ) * z) hz hsz_norm
          have hrp1 : ‖z - (s : ℂ) * z‖ ^ (15 / 16 : ℝ) ≤ δ ^ (5 / 4 : ℝ) := by
            calc
              ‖z - (s : ℂ) * z‖ ^ (15 / 16 : ℝ)
                ≤ (δ ^ (4 / 3 : ℝ)) ^ (15 / 16 : ℝ) :=
                  Real.rpow_le_rpow (norm_nonneg _) hdist_sz (by norm_num)
              _ = δ ^ (5 / 4 : ℝ) := by
                  rw [← Real.rpow_mul hδ0]; norm_num
          have hrp2 : δ ^ (4 / 3 : ℝ) ≤ δ ^ (5 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
          rw [hid]
          calc
            ‖(YC z - YC ((s : ℂ) * z)) - d₁ * (z - (s : ℂ) * z)‖
              ≤ ‖YC z - YC ((s : ℂ) * z)‖ + ‖d₁‖ * ‖z - (s : ℂ) * z‖ := by
                simpa [norm_mul] using norm_sub_le (YC z - YC ((s : ℂ) * z)) (d₁ * (z - (s : ℂ) * z))
            _ ≤ C_H * δ ^ (5 / 4 : ℝ) + ‖d₁‖ * δ ^ (5 / 4 : ℝ) :=
                add_le_add (hh.trans (mul_le_mul_of_nonneg_left hrp1 hCH_pos.le))
                  (mul_le_mul_of_nonneg_left (hdist_sz.trans hrp2) (norm_nonneg _))
            _ = (C_H + ‖d₁‖) * δ ^ (5 / 4 : ℝ) := by ring
        have hseg3 : ‖f (s : ℂ)‖ ≤ C₆ * δ ^ (5 / 4 : ℝ) := by
          have hr := (hrad1 s hs0.le hs1).2
          simp only [mul_one] at hr
          have hid : f (s : ℂ) = YC (s : ℂ) + d₁ * ((1 - s : ℝ) : ℂ) := by
            dsimp [f]; push_cast; ring
          rw [hid]
          refine hr.trans ?_
          rw [h1ms, ← Real.rpow_mul hδ0]
          refine mul_le_mul_of_nonneg_left ?_ hC6_pos.le
          exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
        let S : Set ℂ := Metric.closedBall (0 : ℂ) s ∩ Metric.closedBall (1 : ℂ) (3 * δ)
        have hS_conv : Convex ℝ S :=
          (convex_closedBall (0 : ℂ) s).inter (convex_closedBall (1 : ℂ) (3 * δ))
        have hs_mem : (s : ℂ) ∈ S := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hs0]
          · rw [Metric.mem_closedBall, dist_eq_norm]
            have : (s : ℂ) - 1 = -((1 - s : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
              h1ms]
            linarith
        have hsz_mem : (s : ℂ) * z ∈ S := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hs0]
            exact mul_le_of_le_one_right hs0.le hz
          · rw [Metric.mem_closedBall, dist_eq_norm]
            have hid : (s : ℂ) * z - 1 = (s : ℂ) * (z - 1) - ((1 - s : ℝ) : ℂ) := by
              push_cast; ring
            rw [hid]
            calc
              ‖(s : ℂ) * (z - 1) - ((1 - s : ℝ) : ℂ)‖
                ≤ ‖(s : ℂ) * (z - 1)‖ + ‖((1 - s : ℝ) : ℂ)‖ := norm_sub_le _ _
              _ = s * δ + (1 - s) := by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
                  Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
              _ ≤ 1 * δ + δ := by nlinarith
              _ ≤ 3 * δ := by linarith
        have hYC2_on_S : ∀ v ∈ S, ‖YC2 v‖ ≤ M₂ * δ ^ (-(7 / 16 : ℝ)) := by
          intro v hv
          rcases hv with ⟨hv0, hv1⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hv0
          rw [Metric.mem_closedBall, dist_eq_norm] at hv1
          have hv_lt1 : ‖v‖ < 1 := hv0.trans_lt hs1
          rcases hdisk v hv_lt1 with ⟨_, _, _, _, hYC2_eq, _, _, hEC_le⟩
          change YC2 v = EC v * YC v at hYC2_eq
          change ‖EC v‖ ≤ C₂ * (1 - Real.log (1 - ‖v‖)) / (1 - ‖v‖) at hEC_le
          have h1mv : δ ^ (4 / 3 : ℝ) ≤ 1 - ‖v‖ := by linarith
          have hlog := one_sub_log_le_rpow (x := 1 - ‖v‖) (p := 1 / 32)
            (by linarith) (by norm_num) (by norm_num)
          have h32 : (1 : ℝ) / (1 / 32) = 32 := by norm_num
          rw [h32] at hlog
          have hEC_v : ‖EC v‖ ≤ 32 * C₂ * δ ^ (-(11 / 8 : ℝ)) := by
            calc
              ‖EC v‖ ≤ C₂ * (1 - Real.log (1 - ‖v‖)) / (1 - ‖v‖) := hEC_le
              _ ≤ C₂ * (32 * (1 - ‖v‖) ^ (-(1 / 32 : ℝ))) / (1 - ‖v‖) := by gcongr
              _ = 32 * C₂ * ((1 - ‖v‖) ^ (-(1 / 32 : ℝ)) * (1 - ‖v‖) ^ (-1 : ℝ)) := by
                rw [Real.rpow_neg_one]; ring
              _ = 32 * C₂ * (1 - ‖v‖) ^ (-(33 / 32 : ℝ)) := by
                rw [← Real.rpow_add (by linarith : 0 < 1 - ‖v‖)]; norm_num
              _ ≤ 32 * C₂ * (δ ^ (4 / 3 : ℝ)) ^ (-(33 / 32 : ℝ)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Real.rpow_le_rpow_of_nonpos hδ43_pos h1mv (by norm_num)
              _ = 32 * C₂ * δ ^ (-(11 / 8 : ℝ)) := by
                rw [← Real.rpow_mul hδ0]; norm_num
          have hYC_v : ‖YC v‖ ≤ 3 * C_H * δ ^ (15 / 16 : ℝ) := by
            have hh := hholder v 1 hv_lt1.le (by simp)
            rw [hYC_one, sub_zero] at hh
            calc
              ‖YC v‖ ≤ C_H * ‖v - 1‖ ^ (15 / 16 : ℝ) := hh
              _ ≤ C_H * (3 * δ) ^ (15 / 16 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (norm_nonneg _) hv1 (by norm_num)) hCH_pos.le
              _ = C_H * (3 : ℝ) ^ (15 / 16 : ℝ) * δ ^ (15 / 16 : ℝ) := by
                  rw [Real.mul_rpow (by norm_num) hδ0]; ring
              _ ≤ 3 * C_H * δ ^ (15 / 16 : ℝ) := by
                  have h3 : (3 : ℝ) ^ (15 / 16 : ℝ) ≤ 3 := by
                    simpa only [Real.rpow_one] using
                      Real.rpow_le_rpow_of_exponent_le (x := 3) (y := 15 / 16) (z := 1)
                        (by norm_num) (by norm_num)
                  have hm := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h3 hCH_pos.le) (Real.rpow_nonneg hδ0 (15 / 16 : ℝ))
                  linarith
          rw [hYC2_eq, norm_mul]
          calc
            ‖EC v‖ * ‖YC v‖
              ≤ (32 * C₂ * δ ^ (-(11 / 8 : ℝ))) * (3 * C_H * δ ^ (15 / 16 : ℝ)) :=
                mul_le_mul hEC_v hYC_v (norm_nonneg _) (by positivity)
            _ = M₂ * (δ ^ (-(11 / 8 : ℝ)) * δ ^ (15 / 16 : ℝ)) := by dsimp [M₂]; ring
            _ = M₂ * δ ^ (-(7 / 16 : ℝ)) := by
                rw [← Real.rpow_add hδ_pos]; norm_num
        have hYC1_on_S : ∀ u ∈ S, ‖YC1 u - d₁‖ ≤ M₃ * δ ^ (1 / 4 : ℝ) := by
          intro u hu
          have hmvt1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := S) (f := YC1) (f' := YC2) (C := M₂ * δ ^ (-(7 / 16 : ℝ)))
            (fun v hv => ((hdisk v (by
              have hv0 := hv.1
              rw [Metric.mem_closedBall, dist_zero_right] at hv0
              exact hv0.trans_lt hs1)).2.1).hasDerivWithinAt)
            hYC2_on_S hS_conv hs_mem hu
          have hdist_us : ‖u - (s : ℂ)‖ ≤ 6 * δ := by
            have hu1 := hu.2
            have hs1_ball := hs_mem.2
            rw [Metric.mem_closedBall, dist_eq_norm] at hu1 hs1_ball
            have hid : u - (s : ℂ) = (u - 1) - ((s : ℂ) - 1) := by ring
            rw [hid]
            linarith [norm_sub_le (u - 1) ((s : ℂ) - 1)]
          have h1 : ‖YC1 u - YC1 (s : ℂ)‖ ≤ 6 * M₂ * δ ^ (1 / 4 : ℝ) := by
            calc
              ‖YC1 u - YC1 (s : ℂ)‖
                ≤ M₂ * δ ^ (-(7 / 16 : ℝ)) * (6 * δ) :=
                  hmvt1.trans (mul_le_mul_of_nonneg_left hdist_us (by dsimp [M₂]; positivity))
              _ = 6 * M₂ * (δ ^ (-(7 / 16 : ℝ)) * δ ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = 6 * M₂ * δ ^ (9 / 16 : ℝ) := by
                  rw [← Real.rpow_add hδ_pos]; norm_num
              _ ≤ 6 * M₂ * δ ^ (1 / 4 : ℝ) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by dsimp [M₂]; positivity)
                  exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
          have h2 : ‖YC1 (s : ℂ) - d₁‖ ≤ C₆ * δ ^ (1 / 4 : ℝ) := by
            have hr := (hrad1 s hs0.le hs1).1
            simp only [mul_one] at hr
            refine hr.trans ?_
            rw [h1ms, ← Real.rpow_mul hδ0]
            refine mul_le_mul_of_nonneg_left ?_ hC6_pos.le
            exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le (by norm_num)
          calc
            ‖YC1 u - d₁‖ ≤ ‖YC1 u - YC1 (s : ℂ)‖ + ‖YC1 (s : ℂ) - d₁‖ := by
              simpa using norm_add_le (YC1 u - YC1 (s : ℂ)) (YC1 (s : ℂ) - d₁)
            _ ≤ 6 * M₂ * δ ^ (1 / 4 : ℝ) + C₆ * δ ^ (1 / 4 : ℝ) := add_le_add h1 h2
            _ = M₃ * δ ^ (1 / 4 : ℝ) := by dsimp [M₃]; ring
        have hseg2 : ‖f ((s : ℂ) * z) - f (s : ℂ)‖ ≤ M₃ * δ ^ (5 / 4 : ℝ) := by
          have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (s := S) (f := f) (f' := fun u => YC1 u - d₁)
            (C := M₃ * δ ^ (1 / 4 : ℝ))
            (fun u hu => by
              have hu0 := hu.1
              rw [Metric.mem_closedBall, dist_zero_right] at hu0
              have hd1 := (hdisk u (hu0.trans_lt hs1)).1
              have hd2 : HasDerivAt (fun w : ℂ => d₁ * (w - 1)) d₁ u := by
                simpa using ((hasDerivAt_id' u).sub_const (1 : ℂ)).const_mul d₁
              exact (hd1.sub hd2).hasDerivWithinAt)
            hYC1_on_S hS_conv hs_mem hsz_mem
          have hdist_sz : ‖(s : ℂ) * z - (s : ℂ)‖ ≤ δ := by
            have : (s : ℂ) * z - (s : ℂ) = (s : ℂ) * (z - 1) := by ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
            exact mul_le_of_le_one_left hδ0 hs1.le
          calc
            ‖f ((s : ℂ) * z) - f (s : ℂ)‖
              ≤ M₃ * δ ^ (1 / 4 : ℝ) * δ :=
                hmvt2.trans (mul_le_mul_of_nonneg_left hdist_sz (by dsimp [M₃, M₂]; positivity))
            _ = M₃ * (δ ^ (1 / 4 : ℝ) * δ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
            _ = M₃ * δ ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hδ_pos]; norm_num
        have htri : ‖f z‖ ≤ ‖f z - f ((s : ℂ) * z)‖ + ‖f ((s : ℂ) * z) - f (s : ℂ)‖ + ‖f (s : ℂ)‖ := by
          have h1 := norm_add_le (f z - f ((s : ℂ) * z)) (f ((s : ℂ) * z))
          have h2 := norm_add_le (f ((s : ℂ) * z) - f (s : ℂ)) (f (s : ℂ))
          have hid1 : (f z - f ((s : ℂ) * z)) + f ((s : ℂ) * z) = f z := by ring
          have hid2 : (f ((s : ℂ) * z) - f (s : ℂ)) + f (s : ℂ) = f ((s : ℂ) * z) := by ring
          rw [hid1] at h1
          rw [hid2] at h2
          linarith
        have htot : C_H + ‖d₁‖ + M₃ + C₆ ≤ C₁₀ := by
          have : 0 ≤ K_far := by dsimp [K_far]; positivity
          dsimp [C₁₀]
          linarith
        have hrp_nn : 0 ≤ δ ^ (5 / 4 : ℝ) := Real.rpow_nonneg hδ0 _
        dsimp [f] at htri hseg1 hseg2 hseg3
        nlinarith [mul_le_mul_of_nonneg_right htot hrp_nn]
  let Q : ℂ → ℂ := fun z => if z = 1 then -d₁ else YC z / (1 - z)
  have hQ_cont : ContinuousOn Q (Metric.closedBall (0 : ℂ) 1) := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let δ : ℝ := (ε / (C₁₀ + 1)) ^ (4 : ℝ)
      refine ⟨δ, by dsimp [δ]; positivity, fun w hw hdist => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      rw [dist_eq_norm] at hdist ⊢
      by_cases hw1 : w = 1
      · subst hw1; simp [Q, hε]
      · simp only [Q, if_neg hw1, if_pos rfl]
        have h1mw : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
        have hid : YC w / (1 - w) - (-d₁) = (YC w - d₁ * (w - 1)) / (1 - w) := by
          field_simp [h1mw]
          ring
        rw [hid, norm_div, norm_sub_rev 1 w]
        have h2d := h2d_exp w hw
        have hw_pos : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
        have hsplit : ‖w - 1‖ ^ (5 / 4 : ℝ) = ‖w - 1‖ ^ (1 / 4 : ℝ) * ‖w - 1‖ := by
          rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num,
            Real.rpow_add hw_pos, Real.rpow_one]
        have hrp_lt : ‖w - 1‖ ^ (1 / 4 : ℝ) < ε / (C₁₀ + 1) := by
          calc
            ‖w - 1‖ ^ (1 / 4 : ℝ) < δ ^ (1 / 4 : ℝ) :=
              Real.rpow_lt_rpow (norm_nonneg _) hdist (by norm_num)
            _ = ε / (C₁₀ + 1) := by
              dsimp [δ]
              rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (C₁₀ + 1))]
              norm_num
        calc
          ‖YC w - d₁ * (w - 1)‖ / ‖w - 1‖
            ≤ (C₁₀ * ‖w - 1‖ ^ (5 / 4 : ℝ)) / ‖w - 1‖ :=
              div_le_div_of_nonneg_right h2d hw_pos.le
          _ = C₁₀ * ‖w - 1‖ ^ (1 / 4 : ℝ) := by
              rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ hw_pos.ne']
          _ ≤ C₁₀ * (ε / (C₁₀ + 1)) :=
              mul_le_mul_of_nonneg_left hrp_lt.le hC10_pos.le
          _ < (C₁₀ + 1) * (ε / (C₁₀ + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
    · have hcont_div : ContinuousWithinAt (fun w : ℂ => YC w / (1 - w))
          (Metric.closedBall (0 : ℂ) 1) z :=
        (hYC_cont z hz).div (continuousWithinAt_const.sub continuousWithinAt_id)
          (sub_ne_zero.mpr (Ne.symm hz1))
      refine hcont_div.congr_of_eventuallyEq ?_ (by simp [Q, hz1])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz1)] with w hw
      simp [Q, hw]
  have hQ_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q z ≠ 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hz1 : z = 1
    · simp [Q, hz1, hd1_ne]
    · simp only [Q, if_neg hz1]
      exact div_ne_zero (hY_ne z hz hz1) (sub_ne_zero.mpr (Ne.symm hz1))
  have hnormQ_cont : ContinuousOn (fun z => ‖Q z‖) (Metric.closedBall (0 : ℂ) 1) :=
    continuous_norm.comp_continuousOn hQ_cont
  rcases (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, by simp⟩ hnormQ_cont with ⟨z₀, hz₀, hmin⟩
  let c₀ : ℝ := ‖Q z₀‖
  have hc0_pos : 0 < c₀ := norm_pos_iff.mpr (hQ_ne z₀ hz₀)
  have hlb_all : ∀ z : ℂ, ‖z‖ ≤ 1 → c₀ * ‖1 - z‖ ≤ ‖YC z‖ := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1; simp
    · have hle : c₀ ≤ ‖Q z‖ := hmin (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
      simp only [Q, if_neg hz1, norm_div] at hle
      exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1)))).mp hle
  exact ⟨hYC_one, hY_ne, fun z hz => (hdisk z hz).2.2.2.1, ⟨C₃, hC3_pos, hYC1_ub⟩,
    ⟨d₁, C₁₀, c₀, hd1_ne, hC10_pos, hc0_pos, h2d_exp, hlb_all⟩⟩

end A398540Mod3

namespace A398540Mod4

open Filter Topology Finset MeasureTheory

-- 1. Cauchy integral estimate on [-π, π] and a_n = O((1 + log(n + 2))^3)

lemma mvt_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Set.Icc a b, f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  refine Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hle t (interior_subset ht))
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab

lemma norm_exp_I_mul (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have : (Complex.I * (θ : ℂ)).re = 0 := by simp
  rw [this, Real.exp_zero]

lemma integral_exp_int_mul_I (m : ℤ) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
    if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [if_neg hm]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc_ne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun θ => Complex.exp (c * (θ : ℂ)) / c
    have hF_d : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (c * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul c)
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp θ hlin
      have hdiv := hexp.div_const c
      rwa [mul_div_cancel_right₀ _ hc_ne] at hdiv
    have hcont : Continuous (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d (hcont.intervalIntegrable _ _)]
    dsimp [F]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have hid : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [hid, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, mul_one]
    rw [hper, sub_self]

lemma cauchy_coeff_formula {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    {r : ℝ} (hr0 : 0 < r) (hr_sum : Summable (fun k => a k * r ^ k)) (n : ℕ) :
    ((2 * Real.pi * a n * r ^ n : ℝ) : ℂ) =
      ∫ θ : ℝ in (-Real.pi)..Real.pi,
        (∑' k, (a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ)) := by
  let g : ℕ → ℝ → ℂ := fun k θ =>
    ((a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
      Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))
  let f : ℝ → ℂ := fun θ => ∑' k, g k θ
  have hg_cont : ∀ k, Continuous (g k) := fun k =>
    (continuous_const.mul ((continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).pow k)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_norm : ∀ k θ, ‖g k θ‖ = a k * r ^ k := by
    intro k θ
    dsimp [g]
    have hne1 : ‖Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have : (- Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero]
    rw [norm_mul, hne1, mul_one, norm_mul, norm_pow, norm_mul, norm_exp_I_mul, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos k),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hf_cont : Continuous f :=
    continuous_tsum hg_cont hr_sum fun k θ => (hg_norm k θ).le
  have hf_eq : ∀ θ : ℝ,
      (∑' k, (a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
        Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ)) = f θ := by
    intro θ
    have hs : Summable (fun k => (a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
      refine Summable.of_norm (hr_sum.congr fun k => ?_)
      rw [norm_mul, norm_pow, norm_mul, norm_exp_I_mul, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos k),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (hs.tsum_mul_right _).symm
  simp_rw [hf_eq]
  have hg_int : ∀ k, (∫ θ : ℝ in (-Real.pi)..Real.pi, g k θ) =
      if k = n then ((2 * Real.pi * a n * r ^ n : ℝ) : ℂ) else 0 := by
    intro k
    have hg_rew : ∀ θ : ℝ, g k θ =
        ((a k * r ^ k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
      intro θ
      dsimp [g]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have h1 : (a k : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ)))) *
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) =
          ((a k : ℂ) * (r : ℂ) ^ k) *
            (Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) := by ring
      rw [h1, ← Complex.exp_add]
      push_cast
      congr 1
      congr 1
      ring
    simp_rw [hg_rew, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases hkn : k = n
    · subst hkn
      simp only [sub_self, ↓reduceIte]
      push_cast; ring
    · have hsub_ne : (k : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by omega)
      simp [hkn, hsub_ne]
  let I_val : ℂ := ∫ θ : ℝ in (-Real.pi)..Real.pi, f θ
  let target : ℂ := ((2 * Real.pi * a n * r ^ n : ℝ) : ℂ)
  suffices hzero : ‖I_val - target‖ ≤ 0 from
    (sub_eq_zero.mp (norm_le_zero_iff.mp hzero)).symm
  have htail_lim : Tendsto (fun N : ℕ => (∑' k, a (k + N) * r ^ (k + N)) * (2 * Real.pi))
      atTop (𝓝 0) := by
    have h0 := tendsto_sum_nat_add (fun k => a k * r ^ k)
    simpa using h0.mul_const (2 * Real.pi)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htail_lim ?_
  filter_upwards [Filter.eventually_gt_atTop n] with N hNn
  have hpart_int : (∫ θ : ℝ in (-Real.pi)..Real.pi, ∑ k ∈ range N, g k θ) = target := by
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hg_cont k).intervalIntegrable _ _)]
    simp_rw [hg_int]
    rw [sum_ite_eq' (range N) n]
    simp [mem_range.mpr hNn, target]
  have hsub_int : I_val - target =
      ∫ θ : ℝ in (-Real.pi)..Real.pi, (f θ - ∑ k ∈ range N, g k θ) := by
    dsimp [I_val]
    rw [← hpart_int, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
      ((continuous_finsetSum _ fun k _ => hg_cont k).intervalIntegrable _ _)]
  rw [hsub_int]
  have hrem_bound : ∀ θ ∈ Set.uIoc (-Real.pi) Real.pi,
      ‖f θ - ∑ k ∈ range N, g k θ‖ ≤ ∑' k, a (k + N) * r ^ (k + N) := by
    intro θ _
    have hs_θ : Summable (fun k => g k θ) :=
      Summable.of_norm (hr_sum.congr fun k => (hg_norm k θ).symm)
    have hsplit := hs_θ.sum_add_tsum_nat_add N
    have hdiff : f θ - ∑ k ∈ range N, g k θ = ∑' k, g (k + N) θ := by
      dsimp [f]; linear_combination -hsplit
    have hs_tail : Summable (fun k => ‖g (k + N) θ‖) :=
      (hr_sum.comp_injective (add_left_injective N)).congr fun k => (hg_norm (k + N) θ).symm
    rw [hdiff]
    refine (norm_tsum_le_tsum_norm hs_tail).trans (le_of_eq ?_)
    exact tsum_congr fun k => hg_norm (k + N) θ
  have hlen : |Real.pi - (-Real.pi)| = 2 * Real.pi := by
    have hpi := Real.pi_pos
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hrem_bound).trans (by rw [hlen])

lemma chord_denom_lb {r θ : ℝ} (hr_half : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ_lo : -Real.pi ≤ θ) (hθ_hi : θ ≤ Real.pi) :
    ((1 - r) + |θ| / Real.pi) / 2 ≤
      ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
  let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : (1 - z).re = 1 - r * Real.cos θ := by
    rw [Complex.sub_re, Complex.one_re]
    dsimp [z]
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (1 - z).im = - (r * Real.sin θ) := by
    rw [Complex.sub_im, Complex.one_im]
    dsimp [z]
    rw [hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hnorm_sq : ‖1 - z‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcs := Real.sin_sq_add_cos_sq θ
    have hc2 := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at hc2
    have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hhalf_abs : |θ| / 2 ≤ Real.pi / 2 := by
    have : |θ| ≤ Real.pi := abs_le.mpr ⟨hθ_lo, hθ_hi⟩
    linarith
  have hsin_lb : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    have hhalf0 : 0 ≤ |θ| / 2 := by positivity
    have hm := Real.mul_le_sin hhalf0 hhalf_abs
    have h1 : 2 / Real.pi * (|θ| / 2) = |θ| / Real.pi := by ring
    rw [h1] at hm
    have hsin_eq : Real.sin (|θ| / 2) = |Real.sin (θ / 2)| := by
      have hpi := Real.pi_pos
      rcases le_total 0 θ with hnn | hnp
      · rw [abs_of_nonneg hnn]
        have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by rw [abs_of_nonneg hnn] at hhalf_abs; linarith)
        exact (abs_of_nonneg hsin_nn).symm
      · rw [abs_of_nonpos hnp]
        have hrew : -θ / 2 = -(θ / 2) := by ring
        rw [hrew, Real.sin_neg]
        have hsin_nn : 0 ≤ -Real.sin (θ / 2) := by
          rw [← Real.sin_neg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by rw [abs_of_nonpos hnp] at hhalf_abs; linarith)
        rw [← abs_neg (Real.sin (θ / 2)), abs_of_nonneg hsin_nn]
    rwa [hsin_eq] at hm
  have hsin_sq : (|θ| / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2))]
    exact pow_le_pow_left₀ (by positivity) hsin_lb 2
  have hsq_lb : (((1 - r) + |θ| / Real.pi) / 2) ^ 2 ≤ ‖1 - z‖ ^ 2 := by
    rw [hnorm_sq]
    have h1 : 2 * (|θ| / Real.pi) ^ 2 ≤ 4 * r * Real.sin (θ / 2) ^ 2 := by
      have hr2 : 2 ≤ 4 * r := by linarith
      calc
        2 * (|θ| / Real.pi) ^ 2 ≤ (4 * r) * (|θ| / Real.pi) ^ 2 :=
          mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
        _ ≤ (4 * r) * Real.sin (θ / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hsin_sq (by linarith)
    have h2 : 0 ≤ ((1 - r) - |θ| / Real.pi) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (|θ| / Real.pi) ^ 2 := sq_nonneg _
    nlinarith
  have hlhs_nn : 0 ≤ ((1 - r) + |θ| / Real.pi) / 2 := by
    have := Real.pi_pos
    positivity
  nlinarith [norm_nonneg (1 - z), sq_nonneg (‖1 - z‖ - ((1 - r) + |θ| / Real.pi) / 2)]

lemma cauchy_an_log_cubed
    {a y : ℕ → ℝ} {C₃ c₀ : ℝ}
    (ha_pos : ∀ n, 0 < a n)
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => a n * r ^ n))
    (hC3 : 0 < C₃) (hc0 : 0 < c₀)
    (hODE : ∀ z : ℂ, ‖z‖ < 1 →
      (∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n) =
        - (∑' n, (a n : ℂ) * z ^ n) * (∑' n, (y n : ℂ) * z ^ n))
    (hYC1_ub : ∀ z : ℂ, ‖z‖ < 1 →
      ‖∑' n, ((n + 1 : ℕ) : ℂ) * (y (n + 1) : ℂ) * z ^ n‖ ≤
        C₃ * (1 - Real.log (1 - ‖z‖)) ^ 2)
    (hYC_lb : ∀ z : ℂ, ‖z‖ ≤ 1 →
      c₀ * ‖1 - z‖ ≤ ‖∑' n, (y n : ℂ) * z ^ n‖) :
    ∃ C₁₂ : ℝ, 0 < C₁₂ ∧
      ∀ n : ℕ, a n ≤ C₁₂ * (1 + Real.log ((n : ℝ) + 2)) ^ 3 := by
  let C₁₂ : ℝ := 2 * Real.exp 1 * (C₃ / c₀)
  refine ⟨C₁₂, by dsimp [C₁₂]; positivity, fun n => ?_⟩
  let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hr_half : 1 / 2 ≤ r := by
    dsimp [r]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    dsimp [r]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have h1mr : 1 - r = 1 / ((n : ℝ) + 2) := by dsimp [r]; ring
  have hLr : 1 - Real.log (1 - r) = 1 + Real.log ((n : ℝ) + 2) := by
    rw [h1mr, one_div, Real.log_inv]
    ring
  have hcauchy := congrArg (‖·‖) (cauchy_coeff_formula ha_pos hr0 (ha_sum r hr0.le hr1) n)
  have hlhs_norm : ‖((2 * Real.pi * a n * r ^ n : ℝ) : ℂ)‖ = 2 * Real.pi * a n * r ^ n := by
    have hpi := Real.pi_pos
    have han := ha_pos n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hlhs_norm] at hcauchy
  let f : ℝ → ℂ := fun θ =>
    (∑' k, (a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
      Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))
  let K : ℝ := 2 * (C₃ / c₀) * (1 - Real.log (1 - r)) ^ 2
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let g_maj : ℝ → ℝ := fun θ => K / ((1 - r) + |θ| / Real.pi)
  have hf_cont : Continuous f := by
    have hg_cont : ∀ k : ℕ, Continuous (fun θ : ℝ =>
        ((a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))) := fun k =>
      (continuous_const.mul ((continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).pow k)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hsum_f : Continuous (fun θ : ℝ => ∑' k : ℕ,
        ((a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) *
          Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))) := by
      refine continuous_tsum hg_cont (ha_sum r hr0.le hr1) fun k θ => ?_
      have hne1 : ‖Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : (- Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp
        rw [this, Real.exp_zero]
      rw [norm_mul, hne1, mul_one, norm_mul, norm_pow, norm_mul, norm_exp_I_mul, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos k),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine hsum_f.congr fun θ => ?_
    have hs : Summable (fun k => (a k : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k) := by
      refine Summable.of_norm ((ha_sum r hr0.le hr1).congr fun k => ?_)
      rw [norm_mul, norm_pow, norm_mul, norm_exp_I_mul, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha_pos k),
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hs.tsum_mul_right _
  have hg_cont : Continuous g_maj := by
    refine continuous_const.div
      (continuous_const.add (continuous_abs.div_const Real.pi)) fun θ => ?_
    have hpi := Real.pi_pos
    have : 0 < 1 - r := by linarith
    have : 0 ≤ |θ| / Real.pi := by positivity
    linarith
  have hf_le_g : ∀ θ : ℝ, -Real.pi ≤ θ → θ ≤ Real.pi → ‖f θ‖ ≤ g_maj θ := by
    intro θ hlo hhi
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_norm : ‖z‖ = r := by
      dsimp [z]
      rw [norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hz_lt1 : ‖z‖ < 1 := by rw [hz_norm]; exact hr1
    have hne1 : ‖Complex.exp (- Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have : (- Complex.I * (n : ℂ) * (θ : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero]
    have hfn : ‖f θ‖ = ‖∑' k, (a k : ℂ) * z ^ k‖ := by
      dsimp [f, z]; rw [norm_mul, hne1, mul_one]
    have hode_z := congrArg (‖·‖) (hODE z hz_lt1)
    rw [norm_mul, norm_neg] at hode_z
    have h1mz_lb := chord_denom_lb hr_half hr1 hlo hhi
    have hpi := Real.pi_pos
    have hden_pos : 0 < (1 - r) + |θ| / Real.pi := by
      have : 0 < 1 - r := by linarith
      have : 0 ≤ |θ| / Real.pi := by positivity
      linarith
    have h1mz_pos : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) h1mz_lb
    have hYz_lb : c₀ * (((1 - r) + |θ| / Real.pi) / 2) ≤ ‖∑' k, (y k : ℂ) * z ^ k‖ :=
      (mul_le_mul_of_nonneg_left h1mz_lb hc0.le).trans (hYC_lb z hz_lt1.le)
    have hY1_ub := hYC1_ub z hz_lt1
    rw [hz_norm] at hY1_ub
    rw [hfn]
    dsimp [g_maj, K]
    rw [le_div_iff₀ hden_pos]
    have hmul1 := mul_le_mul_of_nonneg_left hYz_lb (norm_nonneg (∑' k, (a k : ℂ) * z ^ k))
    rw [← hode_z] at hmul1
    have hstep : ‖∑' k, (a k : ℂ) * z ^ k‖ * (c₀ * (((1 - r) + |θ| / Real.pi) / 2)) ≤
        C₃ * (1 - Real.log (1 - r)) ^ 2 := hmul1.trans hY1_ub
    have hdiv_c0 := (le_div_iff₀ (by positivity : 0 < c₀ / 2)).mpr
      (by linarith : ‖∑' k, (a k : ℂ) * z ^ k‖ * ((1 - r) + |θ| / Real.pi) * (c₀ / 2) ≤
        C₃ * (1 - Real.log (1 - r)) ^ 2)
    refine hdiv_c0.trans (le_of_eq ?_)
    field_simp [hc0.ne']
  have hint_norm : ‖∫ θ : ℝ in (-Real.pi)..Real.pi, f θ‖ ≤
      ∫ θ : ℝ in (-Real.pi)..Real.pi, g_maj θ := by
    have hpi := Real.pi_pos
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
      (hg_cont.intervalIntegrable _ _)
    exact Filter.Eventually.of_forall fun θ hθ => hf_le_g θ hθ.1.le hθ.2
  have hg_int_ub : (∫ θ : ℝ in (-Real.pi)..Real.pi, g_maj θ) ≤
      2 * Real.pi * K * (1 - Real.log (1 - r)) := by
    have hpi := Real.pi_pos
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hg_cont.intervalIntegrable (-Real.pi) 0) (hg_cont.intervalIntegrable 0 Real.pi)]
    have hright : (∫ θ : ℝ in (0 : ℝ)..Real.pi, g_maj θ) ≤
        Real.pi * K * (1 - Real.log (1 - r)) := by
      let g_pos : ℝ → ℝ := fun θ => K / ((1 - r) + θ / Real.pi)
      have hpos_cont : ContinuousOn g_pos (Set.uIcc 0 Real.pi) := by
        rw [Set.uIcc_of_le hpi.le]
        refine continuousOn_const.div
          (continuousOn_const.add (continuousOn_id.div_const Real.pi)) fun θ hθ => ?_
        have : 0 < 1 - r := by linarith
        have : 0 ≤ θ / Real.pi := div_nonneg hθ.1 hpi.le
        linarith
      have hcongr : (∫ θ : ℝ in (0 : ℝ)..Real.pi, g_maj θ) =
          ∫ θ : ℝ in (0 : ℝ)..Real.pi, g_pos θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le hpi.le] at hθ
        dsimp [g_maj, g_pos]
        rw [abs_of_nonneg hθ.1]
      let G_pos : ℝ → ℝ := fun θ => Real.pi * K * Real.log ((1 - r) + θ / Real.pi)
      have hG_d : ∀ θ ∈ Set.uIcc 0 Real.pi, HasDerivAt G_pos (g_pos θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hpi.le] at hθ
        have hden : 0 < (1 - r) + θ / Real.pi := by
          have : 0 < 1 - r := by linarith
          have : 0 ≤ θ / Real.pi := div_nonneg hθ.1 hpi.le
          linarith
        have hlin : HasDerivAt (fun x : ℝ => (1 - r) + x / Real.pi) (1 / Real.pi) θ := by
          simpa using ((hasDerivAt_id' θ).div_const Real.pi).const_add (1 - r)
        have hlog := (hlin.log hden.ne').const_mul (Real.pi * K)
        have hval : Real.pi * K * ((1 / Real.pi) / ((1 - r) + θ / Real.pi)) = g_pos θ := by
          dsimp [g_pos]; field_simp [hpi.ne', hden.ne']
        rwa [hval] at hlog
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d
        (hpos_cont.intervalIntegrable)]
      dsimp [G_pos]
      rw [div_self hpi.ne', zero_div, add_zero]
      have hlog2 : Real.log ((1 - r) + 1) ≤ 1 := by
        have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < (1 - r) + 1)
        linarith
      nlinarith [mul_nonneg hpi.le hK_nn]
    have hleft : (∫ θ : ℝ in (-Real.pi)..(0 : ℝ), g_maj θ) ≤
        Real.pi * K * (1 - Real.log (1 - r)) := by
      let g_neg : ℝ → ℝ := fun θ => K / ((1 - r) - θ / Real.pi)
      have hneg_cont : ContinuousOn g_neg (Set.uIcc (-Real.pi) 0) := by
        rw [Set.uIcc_of_le (by linarith)]
        refine continuousOn_const.div
          (continuousOn_const.sub (continuousOn_id.div_const Real.pi)) fun θ hθ => ?_
        have : 0 < 1 - r := by linarith
        have : 0 ≤ -θ / Real.pi := div_nonneg (by linarith [hθ.2]) hpi.le
        have hrew : (1 - r) - θ / Real.pi = (1 - r) + (-θ / Real.pi) := by ring
        linarith
      have hcongr : (∫ θ : ℝ in (-Real.pi)..(0 : ℝ), g_maj θ) =
          ∫ θ : ℝ in (-Real.pi)..(0 : ℝ), g_neg θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by linarith)] at hθ
        dsimp [g_maj, g_neg]
        rw [abs_of_nonpos hθ.2, neg_div, ← sub_eq_add_neg]
      let G_neg : ℝ → ℝ := fun θ => - Real.pi * K * Real.log ((1 - r) - θ / Real.pi)
      have hG_d : ∀ θ ∈ Set.uIcc (-Real.pi) 0, HasDerivAt G_neg (g_neg θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le (by linarith)] at hθ
        have hden : 0 < (1 - r) - θ / Real.pi := by
          have : 0 < 1 - r := by linarith
          have : 0 ≤ -θ / Real.pi := div_nonneg (by linarith [hθ.2]) hpi.le
          have hrew : (1 - r) - θ / Real.pi = (1 - r) + (-θ / Real.pi) := by ring
          linarith
        have hlin : HasDerivAt (fun x : ℝ => (1 - r) - x / Real.pi) (-(1 / Real.pi)) θ := by
          simpa using ((hasDerivAt_id' θ).div_const Real.pi).const_sub (1 - r)
        have hlog := (hlin.log hden.ne').const_mul (- Real.pi * K)
        have hval : - Real.pi * K * (-(1 / Real.pi) / ((1 - r) - θ / Real.pi)) = g_neg θ := by
          dsimp [g_neg]; field_simp [hpi.ne', hden.ne']
        rwa [hval] at hlog
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d
        (hneg_cont.intervalIntegrable)]
      dsimp [G_neg]
      rw [zero_div, sub_zero, neg_div, sub_neg_eq_add, div_self hpi.ne']
      have hlog2 : Real.log ((1 - r) + 1) ≤ 1 := by
        have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < (1 - r) + 1)
        linarith
      nlinarith [mul_nonneg hpi.le hK_nn]
    linarith
  have han_rn : a n * r ^ n ≤ 2 * (C₃ / c₀) * (1 + Real.log ((n : ℝ) + 2)) ^ 3 := by
    have htot : 2 * Real.pi * a n * r ^ n ≤ 2 * Real.pi * K * (1 - Real.log (1 - r)) :=
      hcauchy.le.trans (hint_norm.trans hg_int_ub)
    have hpi2 : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
    have h1 : a n * r ^ n ≤ K * (1 - Real.log (1 - r)) := by
      refine le_of_mul_le_mul_left ?_ hpi2
      linarith
    refine h1.trans (le_of_eq ?_)
    dsimp [K]
    rw [hLr]; ring
  have hrn_lb : Real.exp (-1) ≤ r ^ n := by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr_eq : r = (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ := by
      dsimp [r]
      field_simp [hn1_pos.ne', hn2_pos.ne']
      ring
    have hrec_le : (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ n ≤ Real.exp 1 := by
      have h1 : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
        field_simp [hn1_pos.ne']; ring
      have h2 : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
        linarith [Real.add_one_le_exp (1 / ((n : ℝ) + 1))]
      rw [h1]
      calc
        (1 + 1 / ((n : ℝ) + 1)) ^ n ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ n :=
          pow_le_pow_left₀ (by positivity) h2 n
        _ = Real.exp ((n : ℝ) * (1 / ((n : ℝ) + 1))) := (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          rw [mul_one_div, div_le_one hn1_pos]
          linarith
    rw [hr_eq, inv_pow, Real.exp_neg]
    exact inv_anti₀ (pow_pos (by positivity) n) hrec_le
  have hmul_e := mul_le_mul_of_nonneg_left han_rn (Real.exp_pos 1).le
  have hge : a n ≤ Real.exp 1 * (a n * r ^ n) := by
    have hm := mul_le_mul_of_nonneg_left hrn_lb (mul_nonneg (Real.exp_pos 1).le (ha_pos n).le)
    have hcancel : Real.exp 1 * a n * Real.exp (-1) = a n := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    linarith
  refine hge.trans (hmul_e.trans (le_of_eq ?_))
  dsimp [C₁₂]; ring

-- 2. Coefficient cascade, summation by parts, and h ∈ ℓ¹ with (n + 1) h(n + 1) → 0

lemma harmonic_le_one_add_log (m : ℕ) :
    (∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1)) ≤ 1 + Real.log ((m : ℝ) + 2) := by
  have hstrong : ∀ m : ℕ,
      (∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1)) ≤ 1 + Real.log ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : 1 / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
        have hexp := Real.add_one_le_exp (- (1 / ((k : ℝ) + 2)))
        have hquot : - (1 / ((k : ℝ) + 2)) + 1 = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
          field_simp [hk2_pos.ne']; ring
        rw [hquot] at hexp
        have hlog := Real.log_le_log (div_pos hk1_pos hk2_pos) hexp
        rw [Real.log_exp, Real.log_div hk1_pos.ne' hk2_pos.ne'] at hlog
        linarith
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  refine (hstrong m).trans ?_
  linarith [Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) + 1)
    (by linarith : (m : ℝ) + 1 ≤ (m : ℝ) + 2)]

lemma log_seven_le_rpow_one_eighth (k : ℕ) :
    (1 + Real.log ((k : ℝ) + 2)) ^ 7 ≤ (128 : ℝ) ^ 7 * ((k : ℝ) + 1) ^ (1 / 8 : ℝ) := by
  let x : ℝ := (k : ℝ) + 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_ge1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : 1 + Real.log x ≤ 64 * x ^ (1 / 64 : ℝ) := by
    have hy : 0 < x ^ (1 / 64 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have h1 := Real.log_le_sub_one_of_pos hy
    rw [Real.log_rpow hx_pos] at h1
    nlinarith [Real.one_le_rpow hx_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 64)]
  have hx_le : x ≤ 2 * ((k : ℝ) + 1) := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrp_le : x ^ (1 / 64 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ (1 / 64 : ℝ) := by
    calc
      x ^ (1 / 64 : ℝ) ≤ (2 * ((k : ℝ) + 1)) ^ (1 / 64 : ℝ) :=
        Real.rpow_le_rpow hx_pos.le hx_le (by norm_num)
      _ = (2 : ℝ) ^ (1 / 64 : ℝ) * ((k : ℝ) + 1) ^ (1 / 64 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((k : ℝ) + 1) ^ (1 / 64 : ℝ) := by
        have h2 : (2 : ℝ) ^ (1 / 64 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (x := 2) (y := 1 / 64) (z := 1)
              (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hbase : 1 + Real.log x ≤ 128 * ((k : ℝ) + 1) ^ (1 / 64 : ℝ) := by linarith
  have hnn : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx_ge1]
  calc
    (1 + Real.log x) ^ 7 ≤ (128 * ((k : ℝ) + 1) ^ (1 / 64 : ℝ)) ^ 7 :=
      pow_le_pow_left₀ hnn hbase 7
    _ = (128 : ℝ) ^ 7 * (((k : ℝ) + 1) ^ (1 / 64 : ℝ)) ^ 7 := by ring
    _ = (128 : ℝ) ^ 7 * ((k : ℝ) + 1) ^ (7 / 64 : ℝ) := by
      rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ (1 / 64 : ℝ)) 7,
        ← Real.rpow_mul (by positivity : 0 ≤ (k : ℝ) + 1)]
      norm_num
    _ ≤ (128 : ℝ) ^ 7 * ((k : ℝ) + 1) ^ (1 / 8 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

lemma rpow_tail_sum_le {p : ℝ} (hp : 1 < p) (n N : ℕ) :
    (∑ k ∈ range N, (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-p)) ≤
      (1 / (p - 1)) * ((n : ℝ) + 1) ^ (-(p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) + 1) ^ (-p) ≤ (1 / (p - 1)) * ((m : ℝ) ^ (-(p - 1)) - ((m : ℝ) + 1) ^ (-(p - 1))) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    let φ : ℝ → ℝ := fun t => (1 / (p - 1)) * t ^ (-(p - 1))
    have hφ_d : ∀ t ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
        HasDerivAt φ (- (t ^ (-p))) t := by
      intro t ht
      have ht_pos : 0 < t := hm_pos.trans_le ht.1
      have hd := (Real.hasDerivAt_rpow_const (p := -(p - 1)) (Or.inl ht_pos.ne')).const_mul
        (1 / (p - 1))
      have hval : (1 / (p - 1)) * (-(p - 1) * t ^ (-(p - 1) - 1)) = - (t ^ (-p)) := by
        have hexp : -(p - 1) - 1 = -p := by ring
        rw [hexp]; field_simp [hp1.ne']
      rwa [hval] at hd
    have hmvt := mvt_le_of_hasDerivAt_le (C := - (((m : ℝ) + 1) ^ (-p)))
      (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) hφ_d fun t ht => by
        refine neg_le_neg ?_
        exact Real.rpow_le_rpow_of_nonpos (hm_pos.trans_le ht.1) ht.2 (by linarith)
    dsimp [φ] at hmvt
    linarith
  have htele : (∑ k ∈ range N,
      (1 / (p - 1)) * ((((k + n + 1 : ℕ) : ℝ)) ^ (-(p - 1)) -
        (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(p - 1)))) =
      (1 / (p - 1)) * (((n : ℝ) + 1) ^ (-(p - 1)) - (((N + n + 1 : ℕ) : ℝ)) ^ (-(p - 1))) := by
    induction N with
    | zero =>
      simp only [range_zero, sum_empty, zero_add]
      push_cast; ring
    | succ M ih =>
      rw [sum_range_succ, ih]
      push_cast; ring
  calc
    (∑ k ∈ range N, (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-p))
      ≤ ∑ k ∈ range N,
          (1 / (p - 1)) * ((((k + n + 1 : ℕ) : ℝ)) ^ (-(p - 1)) -
            (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(p - 1))) :=
        sum_le_sum fun k _ => hstep (k + n + 1) (by omega)
    _ = (1 / (p - 1)) * (((n : ℝ) + 1) ^ (-(p - 1)) - (((N + n + 1 : ℕ) : ℝ)) ^ (-(p - 1))) := htele
    _ ≤ (1 / (p - 1)) * ((n : ℝ) + 1) ^ (-(p - 1)) := by
        have hnn : 0 ≤ (((N + n + 1 : ℕ) : ℝ)) ^ (-(p - 1)) := by positivity
        nlinarith [div_pos zero_lt_one hp1]

lemma rpow_neg_seven_eighths_sum_le (n : ℕ) :
    (∑ j ∈ range (n + 1), ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ))) ≤
      32 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by
  have hstep : ∀ j : ℕ,
      ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤
        16 * (((j : ℝ) + 2) ^ (1 / 8 : ℝ) - ((j : ℝ) + 1) ^ (1 / 8 : ℝ)) := by
    intro j
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj2_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    let ψ : ℝ → ℝ := fun t => - 8 * t ^ (1 / 8 : ℝ)
    have hψ_d : ∀ t ∈ Set.Icc ((j : ℝ) + 1) ((j : ℝ) + 2),
        HasDerivAt ψ (- (t ^ (-(7 / 8 : ℝ)))) t := by
      intro t ht
      have ht_pos : 0 < t := hj1_pos.trans_le ht.1
      have hd := (Real.hasDerivAt_rpow_const (p := 1 / 8) (Or.inl ht_pos.ne')).const_mul (-8 : ℝ)
      have hval : (-8 : ℝ) * ((1 / 8 : ℝ) * t ^ ((1 / 8 : ℝ) - 1)) = - (t ^ (-(7 / 8 : ℝ))) := by
        have hexp : (1 / 8 : ℝ) - 1 = -(7 / 8 : ℝ) := by norm_num
        rw [hexp]; ring
      rwa [hval] at hd
    have hmvt := mvt_le_of_hasDerivAt_le
      (C := - (((j : ℝ) + 2) ^ (-(7 / 8 : ℝ))))
      (by linarith : (j : ℝ) + 1 ≤ (j : ℝ) + 2) hψ_d fun t ht => by
        refine neg_le_neg ?_
        exact Real.rpow_le_rpow_of_nonpos (hj1_pos.trans_le ht.1) ht.2 (by norm_num)
    dsimp [ψ] at hmvt
    have h1 : ((j : ℝ) + 2) ^ (-(7 / 8 : ℝ)) ≤
        8 * (((j : ℝ) + 2) ^ (1 / 8 : ℝ) - ((j : ℝ) + 1) ^ (1 / 8 : ℝ)) := by linarith
    have h2_le : (j : ℝ) + 2 ≤ 2 * ((j : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hratio : ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ)) ≤ 2 * ((j : ℝ) + 2) ^ (-(7 / 8 : ℝ)) := by
      have hr1 : (2 * ((j : ℝ) + 1)) ^ (-(7 / 8 : ℝ)) ≤ ((j : ℝ) + 2) ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hj2_pos h2_le (by norm_num)
      rw [Real.mul_rpow (by norm_num) hj1_pos.le] at hr1
      have hm := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ 2 ^ (7 / 8 : ℝ))
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hm
      have hz : (7 / 8 : ℝ) + -(7 / 8 : ℝ) = 0 := by norm_num
      rw [hz, Real.rpow_zero, one_mul] at hm
      have h2pow : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (x := 2) (y := 7 / 8) (z := 1)
            (by norm_num) (by norm_num)
      exact hm.trans (mul_le_mul_of_nonneg_right h2pow (by positivity))
    linarith
  have htele : (∑ j ∈ range (n + 1),
      16 * (((j : ℝ) + 2) ^ (1 / 8 : ℝ) - ((j : ℝ) + 1) ^ (1 / 8 : ℝ))) =
      16 * (((n : ℝ) + 2) ^ (1 / 8 : ℝ) - 1) := by
    induction n with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, Real.one_rpow]
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast; ring
  have hrp2 : ((n : ℝ) + 2) ^ (1 / 8 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by
    have hle : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      ((n : ℝ) + 2) ^ (1 / 8 : ℝ) ≤ (2 * ((n : ℝ) + 1)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hle (by norm_num)
      _ = (2 : ℝ) ^ (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by
        have h2 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (x := 2) (y := 1 / 8) (z := 1)
              (by norm_num) (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    (∑ j ∈ range (n + 1), ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ)))
      ≤ ∑ j ∈ range (n + 1),
          16 * (((j : ℝ) + 2) ^ (1 / 8 : ℝ) - ((j : ℝ) + 1) ^ (1 / 8 : ℝ)) :=
        sum_le_sum fun j _ => hstep j
    _ = 16 * (((n : ℝ) + 2) ^ (1 / 8 : ℝ) - 1) := htele
    _ ≤ 32 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by linarith

lemma sum_by_parts_diff (F w : ℕ → ℝ) (n N : ℕ) :
    (∑ j ∈ range N, (F (n + j + 1) - F (n + j)) * w (n + j)) =
      F (n + N) * w (n + N) - F n * w n +
        ∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1)) := by
  induction N with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

lemma h_l1_and_deriv_c0
    {a e y : ℕ → ℝ} {C₁₂ : ℝ}
    (hC12 : 0 < C₁₂)
    (ha_ub : ∀ n, a n ≤ C₁₂ * (1 + Real.log ((n : ℝ) + 2)) ^ 3)
    (ha_pos : ∀ n, 0 < a n)
    (he_bounds : ∀ m, 0 ≤ e m ∧
      e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i))
    (hy0 : y 0 = 1)
    (hy_rec2 : ∀ n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * y (n + 2) =
      ∑ k ∈ range (n + 1), e k * y (n - k))
    (hy_sum : Summable (fun n => |y n|))
    (hYC_one : (∑' n, (y n : ℂ) * (1 : ℂ) ^ n) = 0) :
    let h : ℕ → ℝ := fun n => ∑ k ∈ range (n + 1), y k
    Summable (fun n => |h n|) ∧
      Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * h (n + 1)) atTop (𝓝 0) := by
  intro h
  let Λ : ℕ → ℝ := fun n => 1 + Real.log ((n : ℝ) + 2)
  have hΛ_ge1 : ∀ n, 1 ≤ Λ n := fun n => by
    dsimp [Λ]
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 2)]
  have hΛ_mono : ∀ {i n : ℕ}, i ≤ n → Λ i ≤ Λ n := by
    intro i n hin
    dsimp [Λ]
    have hle : (i : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
      linarith
    linarith [Real.log_le_log (by positivity) hle]
  let C₁₃ : ℝ := 4 * C₁₂ ^ 2 * (128 : ℝ) ^ 7
  have hC13_pos : 0 < C₁₃ := by dsimp [C₁₃]; positivity
  have he_Λ : ∀ m : ℕ, e m ≤ 4 * C₁₂ ^ 2 * (Λ m) ^ 7 := by
    intro m
    have hΛm_nn : 0 ≤ Λ m := by linarith [hΛ_ge1 m]
    calc
      e m ≤ 4 * ∑ i ∈ range (m + 1), (a i / ((i : ℝ) + 1)) * a (m - i) := (he_bounds m).2
      _ ≤ 4 * ∑ i ∈ range (m + 1),
            ((C₁₂ * (Λ m) ^ 3) / ((i : ℝ) + 1)) * (C₁₂ * (Λ m) ^ 3) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
        rw [mem_range] at hi
        have hai : a i ≤ C₁₂ * (Λ m) ^ 3 :=
          (ha_ub i).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [hΛ_ge1 i]) (hΛ_mono (by omega)) 3) hC12.le)
        have ham : a (m - i) ≤ C₁₂ * (Λ m) ^ 3 :=
          (ha_ub (m - i)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [hΛ_ge1 (m - i)]) (hΛ_mono (by omega)) 3) hC12.le)
        exact mul_le_mul (div_le_div_of_nonneg_right hai (by positivity)) ham
          (ha_pos (m - i)).le (by positivity)
      _ = 4 * C₁₂ ^ 2 * (Λ m) ^ 6 * ∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) := by
        have : (∑ i ∈ range (m + 1),
            ((C₁₂ * (Λ m) ^ 3) / ((i : ℝ) + 1)) * (C₁₂ * (Λ m) ^ 3)) =
            C₁₂ ^ 2 * (Λ m) ^ 6 * ∑ i ∈ range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
        rw [this]; ring
      _ ≤ 4 * C₁₂ ^ 2 * (Λ m) ^ 6 * (Λ m) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (by positivity)
      _ = 4 * C₁₂ ^ 2 * (Λ m) ^ 7 := by ring
  have he_rpow : ∀ m : ℕ, e m ≤ C₁₃ * ((m : ℝ) + 1) ^ (1 / 8 : ℝ) := by
    intro m
    calc
      e m ≤ 4 * C₁₂ ^ 2 * (Λ m) ^ 7 := he_Λ m
      _ ≤ 4 * C₁₂ ^ 2 * ((128 : ℝ) ^ 7 * ((m : ℝ) + 1) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left (log_seven_le_rpow_one_eighth m) (by positivity)
      _ = C₁₃ * ((m : ℝ) + 1) ^ (1 / 8 : ℝ) := by dsimp [C₁₃]; ring
  let M_Y : ℝ := ∑' n, |y n|
  have hMY_pos : 0 < M_Y := by
    have h0 : |y 0| ≤ M_Y := hy_sum.le_tsum 0 fun _ _ => abs_nonneg _
    rw [hy0, abs_one] at h0
    linarith
  let C₁₅ : ℝ := |y 0| + |y 1| * (2 : ℝ) ^ (15 / 8 : ℝ) + 9 * C₁₃ * M_Y + 1
  have hC15_pos : 0 < C₁₅ := by dsimp [C₁₅]; positivity
  have hy_rpow : ∀ k : ℕ, |y k| ≤ C₁₅ * ((k : ℝ) + 1) ^ (-(15 / 8 : ℝ)) := by
    intro k
    rcases k with _ | _ | n
    · simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      have : 0 ≤ |y 1| * (2 : ℝ) ^ (15 / 8 : ℝ) + 9 * C₁₃ * M_Y + 1 := by positivity
      dsimp [C₁₅]; linarith
    · have h12 : (((Nat.succ 0 : ℕ) : ℝ) + 1) = 2 := by push_cast; norm_num
      rw [h12]
      have hmul : |y 1| * (2 : ℝ) ^ (15 / 8 : ℝ) * (2 : ℝ) ^ (-(15 / 8 : ℝ)) = |y 1| := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (15 / 8 : ℝ) + -(15 / 8 : ℝ) = 0 by norm_num, Real.rpow_zero, mul_one]
      have hrest : 0 ≤ |y 0| + 9 * C₁₃ * M_Y + 1 := by positivity
      calc
        |y 1| = (|y 1| * (2 : ℝ) ^ (15 / 8 : ℝ)) * (2 : ℝ) ^ (-(15 / 8 : ℝ)) := hmul.symm
        _ ≤ C₁₅ * (2 : ℝ) ^ (-(15 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C₁₅]; linarith) (by positivity)
    · have hrec := congrArg abs (hy_rec2 n)
      have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
      rw [abs_mul, abs_of_pos hden_pos] at hrec
      have hsum_le : |∑ i ∈ range (n + 1), e i * y (n - i)| ≤
          C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y := by
        calc
          |∑ i ∈ range (n + 1), e i * y (n - i)|
            ≤ ∑ i ∈ range (n + 1), |e i * y (n - i)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ range (n + 1),
                (C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ)) * |y (n - i)| := by
              refine sum_le_sum fun i hi => ?_
              rw [mem_range] at hi
              rw [abs_mul, abs_of_nonneg (he_bounds i).1]
              refine mul_le_mul_of_nonneg_right ((he_rpow i).trans ?_) (abs_nonneg _)
              refine mul_le_mul_of_nonneg_left ?_ hC13_pos.le
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              have : (i : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ n + 2)
              linarith
          _ = C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) *
                ∑ i ∈ range (n + 1), |y (n - i)| := (mul_sum _ _ _).symm
          _ = C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) *
                ∑ j ∈ range (n + 1), |y j| := by
              rw [← sum_range_reflect (fun j => |y j|) (n + 1)]
              simp only [Nat.add_sub_cancel_right]
          _ ≤ C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y :=
              mul_le_mul_of_nonneg_left
                (hy_sum.sum_le_tsum (range (n + 1)) fun _ _ => abs_nonneg _) (by positivity)
      have hden_lb : ((((n + 2 : ℕ) : ℝ) + 1) ^ 2) / 9 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hyn2 : |y (n + 2)| ≤ 9 * C₁₃ * M_Y * (((n + 2 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ)) := by
        have h1 : |y (n + 2)| ≤
            (C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y) /
              (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          rw [le_div_iff₀' hden_pos, hrec]
          exact hsum_le
        have hpos_sq : (0 : ℝ) < ((((n + 2 : ℕ) : ℝ) + 1) ^ 2) / 9 := by positivity
        have h2 : (C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y) /
              (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤
            (C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y) /
              (((((n + 2 : ℕ) : ℝ) + 1) ^ 2) / 9) :=
          div_le_div_of_nonneg_left (by positivity) hpos_sq hden_lb
        refine h1.trans (h2.trans (le_of_eq ?_))
        have hbase_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) + 1 := by positivity
        have hrp_div : (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) / ((((n + 2 : ℕ) : ℝ) + 1) ^ 2) =
            (((n + 2 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hbase_pos]
          norm_num
        calc
          (C₁₃ * (((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) * M_Y) /
              (((((n + 2 : ℕ) : ℝ) + 1) ^ 2) / 9)
            = 9 * C₁₃ * M_Y *
                ((((n + 2 : ℕ) : ℝ) + 1) ^ (1 / 8 : ℝ) / ((((n + 2 : ℕ) : ℝ) + 1) ^ 2)) := by
              field_simp [hbase_pos.ne']
          _ = 9 * C₁₃ * M_Y * (((n + 2 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ)) := by rw [hrp_div]
      refine hyn2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ |y 0| + |y 1| * (2 : ℝ) ^ (15 / 8 : ℝ) + 1 := by positivity
      dsimp [C₁₅]; linarith
  have hy_tsum_zero : (∑' n, y n) = 0 := by
    have hre := congrArg Complex.re hYC_one
    simp only [one_pow, mul_one, Complex.zero_re] at hre
    rw [← Complex.ofReal_tsum, Complex.ofReal_re] at hre
    exact hre
  have hh_tail : ∀ n : ℕ, h n = - ∑' k, y (k + (n + 1)) := by
    intro n
    have hsum_y : Summable y := Summable.of_abs hy_sum
    have hsplit := hsum_y.sum_add_tsum_nat_add (n + 1)
    rw [hy_tsum_zero] at hsplit
    dsimp [h]
    linarith
  let C₁₆ : ℝ := (8 / 7) * C₁₅
  have hC16_pos : 0 < C₁₆ := by dsimp [C₁₆]; positivity
  have hh_first_ub : ∀ n : ℕ, |h n| ≤ C₁₆ * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) := by
    intro n
    rw [hh_tail n, abs_neg]
    have hs_tail : Summable (fun k => |y (k + (n + 1))|) :=
      hy_sum.comp_injective (add_left_injective (n + 1))
    have hs_tail_norm : Summable (fun k => ‖y (k + (n + 1))‖) := by
      simpa only [Real.norm_eq_abs] using hs_tail
    have hnorm_le : |∑' k, y (k + (n + 1))| ≤ ∑' k, |y (k + (n + 1))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail_norm
    refine hnorm_le.trans ?_
    have hmaj_sum : Summable (fun k => C₁₅ * (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ))) := by
      refine (summable_of_sum_range_le
        (c := (1 / ((15 / 8 : ℝ) - 1)) * ((n : ℝ) + 1) ^ (-((15 / 8 : ℝ) - 1)))
        (fun _ => by positivity)
        (fun N => rpow_tail_sum_le (by norm_num : (1 : ℝ) < 15 / 8) n N)).mul_left C₁₅
    have hle1 : (∑' k, |y (k + (n + 1))|) ≤
        ∑' k, C₁₅ * (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ)) :=
      hs_tail.tsum_le_tsum (fun k => by simpa [Nat.add_assoc] using hy_rpow (k + (n + 1))) hmaj_sum
    refine hle1.trans ?_
    have hmaj0 : Summable (fun k => (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ))) :=
      summable_of_sum_range_le
        (c := (1 / ((15 / 8 : ℝ) - 1)) * ((n : ℝ) + 1) ^ (-((15 / 8 : ℝ) - 1)))
        (fun _ => by positivity)
        (fun N => rpow_tail_sum_le (by norm_num : (1 : ℝ) < 15 / 8) n N)
    rw [hmaj0.tsum_mul_left]
    have htsum_ub : (∑' k, (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ))) ≤
        (8 / 7) * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) := by
      have h1 : (1 : ℝ) / ((15 / 8 : ℝ) - 1) = 8 / 7 := by norm_num
      have h2 : -((15 / 8 : ℝ) - 1) = -(7 / 8 : ℝ) := by norm_num
      refine le_of_tendsto hmaj0.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N => ?_)
      have hb := rpow_tail_sum_le (by norm_num : (1 : ℝ) < 15 / 8) n N
      rwa [h1, h2] at hb
    calc
      C₁₅ * (∑' k, (((k + n + 1 : ℕ) : ℝ) + 1) ^ (-(15 / 8 : ℝ)))
        ≤ C₁₅ * ((8 / 7) * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left htsum_ub hC15_pos.le
      _ = C₁₆ * ((n : ℝ) + 1) ^ (-(7 / 8 : ℝ)) := by dsimp [C₁₆]; ring
  let f_seq : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), e i * h (n - i)
  let F : ℕ → ℝ
    | 0 => 0
    | k + 1 => f_seq k
  let C₁₈ : ℝ := 32 * C₁₃ * C₁₆
  have hC18_pos : 0 < C₁₈ := by dsimp [C₁₈]; positivity
  have hF_ub : ∀ m : ℕ, |F m| ≤ C₁₈ * ((m : ℝ) + 1) ^ (1 / 4 : ℝ) := by
    intro m
    rcases m with _ | n
    · simp only [F, abs_zero, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
      exact hC18_pos.le
    · dsimp [F, f_seq]
      calc
        |∑ i ∈ range (n + 1), e i * h (n - i)|
          ≤ ∑ i ∈ range (n + 1), |e i * h (n - i)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (n + 1),
              (C₁₃ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ)) *
                (C₁₆ * (((n - i : ℕ) : ℝ) + 1) ^ (-(7 / 8 : ℝ))) := by
            refine sum_le_sum fun i hi => ?_
            rw [mem_range] at hi
            rw [abs_mul, abs_of_nonneg (he_bounds i).1]
            have hei : e i ≤ C₁₃ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) := by
              refine (he_rpow i).trans (mul_le_mul_of_nonneg_left ?_ hC13_pos.le)
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              have : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : i ≤ n)
              linarith
            exact mul_le_mul hei (hh_first_ub (n - i)) (abs_nonneg _) (by positivity)
        _ = C₁₃ * C₁₆ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) *
              ∑ i ∈ range (n + 1), (((n - i : ℕ) : ℝ) + 1) ^ (-(7 / 8 : ℝ)) := by
            rw [mul_sum]
            exact sum_congr rfl fun i _ => by ring
        _ = C₁₃ * C₁₆ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) *
              ∑ j ∈ range (n + 1), ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ)) := by
            rw [← sum_range_reflect (fun j => ((j : ℝ) + 1) ^ (-(7 / 8 : ℝ))) (n + 1)]
            simp only [Nat.add_sub_cancel_right]
        _ ≤ C₁₃ * C₁₆ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) * (32 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_neg_seven_eighths_sum_le n) (by positivity)
        _ = C₁₈ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
            have hrp : ((n : ℝ) + 1) ^ (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) =
                ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; norm_num
            dsimp [C₁₈]
            calc
              C₁₃ * C₁₆ * ((n : ℝ) + 1) ^ (1 / 8 : ℝ) * (32 * ((n : ℝ) + 1) ^ (1 / 8 : ℝ))
                = 32 * C₁₃ * C₁₆ * (((n : ℝ) + 1) ^ (1 / 8 : ℝ) * ((n : ℝ) + 1) ^ (1 / 8 : ℝ)) := by ring
              _ = 32 * C₁₃ * C₁₆ * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) := by rw [hrp]
        _ ≤ C₁₈ * (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hC18_pos.le
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            push_cast; linarith
  let w : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hy_eq_F : ∀ k : ℕ, y (k + 2) = (F (k + 1) - F k) * w k := by
    intro k
    have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    dsimp [w]
    rw [mul_one_div, eq_div_iff hden_pos.ne', mul_comm]
    rcases k with _ | m
    · have hr0 := hy_rec2 0
      simp only [Nat.cast_zero, zero_add, one_mul, range_one, sum_singleton, Nat.sub_zero,
        F, f_seq, h, sub_zero] at hr0 ⊢
      exact hr0
    · have hrm := hy_rec2 (m + 1)
      dsimp only [F, f_seq]
      have hdiff_h : ∀ j : ℕ, h (j + 1) - h j = y (j + 1) := fun j => by
        dsimp [h]; rw [sum_range_succ]; ring
      have hf_diff : (∑ i ∈ range (m + 2), e i * h (m + 1 - i)) -
          (∑ i ∈ range (m + 1), e i * h (m - i)) =
          ∑ i ∈ range (m + 2), e i * y (m + 1 - i) := by
        rw [sum_range_succ (fun i => e i * h (m + 1 - i)) (m + 1),
          sum_range_succ (fun i => e i * y (m + 1 - i)) (m + 1),
          Nat.sub_self]
        have hh0 : h 0 = y 0 := by simp [h]
        rw [hh0, add_sub_right_comm, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hsub : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub, ← mul_sub, hdiff_h]
      rw [hf_diff]
      exact hrm
  let C₁₉ : ℝ := 5 * C₁₈
  have hC19_pos : 0 < C₁₉ := by dsimp [C₁₉]; positivity
  have hh_second_ub : ∀ n : ℕ, |h (n + 1)| ≤ C₁₉ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
    intro n
    have htail_eq : h (n + 1) = - ∑' j, y (n + j + 2) := by
      have := hh_tail (n + 1)
      rw [this]
      congr 1
      refine tsum_congr fun j => ?_
      congr 1; omega
    rw [htail_eq, abs_neg]
    have hs_y : Summable (fun j => y (n + j + 2)) :=
      (Summable.of_abs hy_sum).comp_injective (fun a b hab => by omega)
    have hlim_part : Tendsto (fun N : ℕ => |∑ j ∈ range N, y (n + j + 2)|)
        atTop (𝓝 |∑' j, y (n + j + 2)|) :=
      hs_y.hasSum.tendsto_sum_nat.abs
    refine le_of_tendsto hlim_part (Filter.Eventually.of_forall fun N => ?_)
    have hrew : (∑ j ∈ range N, y (n + j + 2)) =
        ∑ j ∈ range N, (F (n + j + 1) - F (n + j)) * w (n + j) :=
      sum_congr rfl fun j _ => hy_eq_F (n + j)
    rw [hrew, sum_by_parts_diff F w n N]
    have hterm_bdy : ∀ m : ℕ, |F m * w m| ≤ C₁₈ * ((m : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
      intro m
      rw [abs_mul]
      have hw_pos : 0 < w m := by dsimp [w]; positivity
      rw [abs_of_pos hw_pos]
      have hw_le : w m ≤ ((m : ℝ) + 1) ^ (-2 : ℝ) := by
        dsimp [w]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsq : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) := by nlinarith
        have h1 : 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ 1 / (((m : ℝ) + 1) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hsq
        have h2 : 1 / (((m : ℝ) + 1) ^ 2) = ((m : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [one_div, ← Real.rpow_natCast _ 2, ← Real.rpow_neg hm1.le]
          norm_num
        exact h1.trans (le_of_eq h2)
      calc
        |F m| * w m ≤ (C₁₈ * ((m : ℝ) + 1) ^ (1 / 4 : ℝ)) * (((m : ℝ) + 1) ^ (-2 : ℝ)) :=
          mul_le_mul (hF_ub m) hw_le hw_pos.le (by positivity)
        _ = C₁₈ * (((m : ℝ) + 1) ^ (1 / 4 : ℝ) * ((m : ℝ) + 1) ^ (-2 : ℝ)) := by ring
        _ = C₁₈ * ((m : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; norm_num
    have hb1 : |F (n + N) * w (n + N)| ≤ C₁₈ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
      refine (hterm_bdy (n + N)).trans (mul_le_mul_of_nonneg_left ?_ hC18_pos.le)
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      have : (n : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right n N)
      linarith
    have hb2 : |F n * w n| ≤ C₁₈ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := hterm_bdy n
    have hb3 : |∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1))| ≤
        3 * C₁₈ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
      calc
        |∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1))|
          ≤ ∑ j ∈ range N, |F (n + j + 1) * (w (n + j) - w (n + j + 1))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range N, (4 * C₁₈) * (((j + n + 1 : ℕ) : ℝ) + 1) ^ (-(11 / 4 : ℝ)) := by
            refine sum_le_sum fun j _ => ?_
            let m : ℕ := n + j
            have hm_eq : j + n + 1 = m + 1 := by dsimp [m]; omega
            rw [hm_eq]
            change |F (m + 1) * (w m - w (m + 1))| ≤ _
            have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
            have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
            have hw_diff : w m - w (m + 1) =
                2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
              dsimp [w]
              have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
              have hcast2 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
              rw [hcast, hcast2]
              field_simp [hm1.ne', hm2.ne', hm3.ne']
              ring
            have hw_diff_pos : 0 < w m - w (m + 1) := by rw [hw_diff]; positivity
            rw [abs_mul, abs_of_pos hw_diff_pos]
            have hF_m1 := hF_ub (m + 1)
            have hcast_m1 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
            have hden_cube2 : ((((m + 1 : ℕ) : ℝ) + 1) ^ 3) / 2 ≤
                ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
              rw [hcast_m1]
              have hnn_m : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hquad : ((m : ℝ) + 2) ^ 2 ≤ 2 * (((m : ℝ) + 1) * ((m : ℝ) + 3)) := by
                nlinarith
              nlinarith [mul_le_mul_of_nonneg_left hquad hm2.le]
            have hpos_cube : (0 : ℝ) < ((((m + 1 : ℕ) : ℝ) + 1) ^ 3) / 2 := by positivity
            have hw_diff_le : w m - w (m + 1) ≤ 4 * (((m + 1 : ℕ) : ℝ) + 1) ^ (-3 : ℝ) := by
              rw [hw_diff]
              have h1 : 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ≤
                  2 / (((((m + 1 : ℕ) : ℝ) + 1) ^ 3) / 2) :=
                div_le_div_of_nonneg_left (by norm_num) hpos_cube hden_cube2
              have hm11_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
              have h2 : 2 / (((((m + 1 : ℕ) : ℝ) + 1) ^ 3) / 2) =
                  4 * (1 / ((((m + 1 : ℕ) : ℝ) + 1) ^ 3)) := by
                field_simp [hm11_pos.ne']
                ring
              have h3 : 1 / ((((m + 1 : ℕ) : ℝ) + 1) ^ 3) =
                  (((m + 1 : ℕ) : ℝ) + 1) ^ (-3 : ℝ) := by
                rw [one_div, ← Real.rpow_natCast _ 3, ← Real.rpow_neg hm11_pos.le]
                norm_num
              rw [h2, h3] at h1
              exact h1
            calc
              |F (m + 1)| * (w m - w (m + 1))
                ≤ (C₁₈ * (((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ)) *
                    (4 * (((m + 1 : ℕ) : ℝ) + 1) ^ (-3 : ℝ)) :=
                  mul_le_mul hF_m1 hw_diff_le hw_diff_pos.le (by positivity)
              _ = (4 * C₁₈) *
                    ((((m + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) *
                      (((m + 1 : ℕ) : ℝ) + 1) ^ (-3 : ℝ)) := by ring
              _ = (4 * C₁₈) * (((m + 1 : ℕ) : ℝ) + 1) ^ (-(11 / 4 : ℝ)) := by
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1)]
                  norm_num
        _ = (4 * C₁₈) * ∑ j ∈ range N, (((j + n + 1 : ℕ) : ℝ) + 1) ^ (-(11 / 4 : ℝ)) :=
            (mul_sum _ _ _).symm
        _ ≤ (4 * C₁₈) * ((1 / ((11 / 4 : ℝ) - 1)) * ((n : ℝ) + 1) ^ (-((11 / 4 : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left
              (rpow_tail_sum_le (by norm_num : (1 : ℝ) < 11 / 4) n N) (by positivity)
        _ ≤ 3 * C₁₈ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
            have h1 : (1 : ℝ) / ((11 / 4 : ℝ) - 1) = 4 / 7 := by norm_num
            have h2 : -((11 / 4 : ℝ) - 1) = -(7 / 4 : ℝ) := by norm_num
            rw [h1, h2]
            have hrp_nn : 0 ≤ ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by positivity
            nlinarith
    have htri : |F (n + N) * w (n + N) - F n * w n +
        ∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1))| ≤
        |F (n + N) * w (n + N)| + |F n * w n| +
          |∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1))| := by
      have h1 := abs_add_le (F (n + N) * w (n + N) - F n * w n)
        (∑ j ∈ range N, F (n + j + 1) * (w (n + j) - w (n + j + 1)))
      have h2 := abs_sub (F (n + N) * w (n + N)) (F n * w n)
      linarith
    dsimp [C₁₉]
    linarith
  have hh_sum : Summable (fun n => |h n|) := by
    rw [← summable_nat_add_iff 1]
    refine summable_of_sum_range_le
      (c := C₁₉ * (1 + (1 / ((7 / 4 : ℝ) - 1)) * (1 : ℝ) ^ (-((7 / 4 : ℝ) - 1))))
      (fun _ => abs_nonneg _) fun N => ?_
    rcases N with _ | M
    · simp; positivity
    · rw [sum_range_succ' (fun k => |h (k + 1)|)]
      have h0 := hh_second_ub 0
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
      have hrest : (∑ k ∈ range M, |h (k + 1 + 1)|) ≤
          C₁₉ * ((1 / ((7 / 4 : ℝ) - 1)) * (1 : ℝ) ^ (-((7 / 4 : ℝ) - 1))) := by
        calc
          (∑ k ∈ range M, |h (k + 1 + 1)|)
            ≤ ∑ k ∈ range M, C₁₉ * (((k + 0 + 1 : ℕ) : ℝ) + 1) ^ (-(7 / 4 : ℝ)) := by
              refine sum_le_sum fun k _ => ?_
              simpa [Nat.add_zero] using hh_second_ub (k + 1)
          _ = C₁₉ * ∑ k ∈ range M, (((k + 0 + 1 : ℕ) : ℝ) + 1) ^ (-(7 / 4 : ℝ)) :=
              (mul_sum _ _ _).symm
          _ ≤ C₁₉ * ((1 / ((7 / 4 : ℝ) - 1)) * (((0 : ℕ) : ℝ) + 1) ^ (-((7 / 4 : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left
                (rpow_tail_sum_le (by norm_num : (1 : ℝ) < 7 / 4) 0 M) hC19_pos.le
          _ = _ := by push_cast; norm_num
      linarith
  have hderiv_c0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * h (n + 1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let N₀ : ℕ := Nat.ceil ((2 * C₁₉ / ε) ^ (4 / 3 : ℝ)) + 1
    refine ⟨N₀, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast1]
    have hub : ((n : ℝ) + 1) * |h (n + 1)| ≤ C₁₉ * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
      calc
        ((n : ℝ) + 1) * |h (n + 1)|
          ≤ ((n : ℝ) + 1) * (C₁₉ * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hh_second_ub n) hn1_pos.le
        _ = C₁₉ * (((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ (-(7 / 4 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = C₁₉ * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
            rw [← Real.rpow_add hn1_pos]; norm_num
    have hn_ge : (2 * C₁₉ / ε) ^ (4 / 3 : ℝ) ≤ (n : ℝ) + 1 := by
      have h1 : (2 * C₁₉ / ε) ^ (4 / 3 : ℝ) ≤ (Nat.ceil ((2 * C₁₉ / ε) ^ (4 / 3 : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h3 : (Nat.ceil ((2 * C₁₉ / ε) ^ (4 / 3 : ℝ)) : ℝ) + 1 = (N₀ : ℝ) := by
        dsimp [N₀]; push_cast; ring
      linarith
    have hrp_le : ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤ ε / (2 * C₁₉) := by
      have hbase_pos : 0 < (2 * C₁₉ / ε) ^ (4 / 3 : ℝ) := by positivity
      calc
        ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ))
          ≤ ((2 * C₁₉ / ε) ^ (4 / 3 : ℝ)) ^ (-(3 / 4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hbase_pos hn_ge (by norm_num)
        _ = (2 * C₁₉ / ε) ^ (-1 : ℝ) := by
            rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * C₁₉ / ε)]
            norm_num
        _ = ε / (2 * C₁₉) := by
            rw [Real.rpow_neg_one, inv_div]
    calc
      ((n : ℝ) + 1) * |h (n + 1)|
        ≤ C₁₉ * ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := hub
      _ ≤ C₁₉ * (ε / (2 * C₁₉)) := mul_le_mul_of_nonneg_left hrp_le hC19_pos.le
      _ = ε / 2 := by field_simp [hC19_pos.ne']
      _ < ε := by linarith
  exact ⟨hh_sum, hderiv_c0⟩

-- 3. Wiener 1/f inversion, formal power series cancellation, and a_n → 1

lemma cauchy_conv_assoc (u v w : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ range (n + 1), (∑ j ∈ range (i + 1), u j * v (i - j)) * w (n - i)) =
      ∑ j ∈ range (n + 1), u j * (∑ k ∈ range (n - j + 1), v k * w (n - j - k)) := by
  calc
    (∑ i ∈ range (n + 1), (∑ j ∈ range (i + 1), u j * v (i - j)) * w (n - i))
      = ∑ p ∈ (range (n + 1)).sigma (fun i => range (i + 1)),
          u p.2 * v (p.1 - p.2) * w (n - p.1) := by
        simp_rw [Finset.sum_mul]
        rw [sum_sigma']
    _ = ∑ q ∈ (range (n + 1)).sigma (fun j => range (n - j + 1)),
          u q.1 * (v q.2 * w (n - q.1 - q.2)) := by
        refine sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_sigma, mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [mem_sigma, mem_range] at hp₁ hp₂
          simp only [Sigma.mk.inj_iff] at heq
          rcases heq with ⟨h1, h2⟩
          have h2' : p₁.1 - p₁.2 = p₂.1 - p₂.2 := eq_of_heq h2
          exact Sigma.ext (by omega) (heq_of_eq h1)
        · intro q hq
          simp only [mem_sigma, mem_range] at hq
          refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
          · simp only [mem_sigma, mem_range]; omega
          · exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
        · intro p hp
          simp only [mem_sigma, mem_range] at hp
          have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
          dsimp
          rw [hsub, mul_assoc]
    _ = ∑ j ∈ range (n + 1), u j * (∑ k ∈ range (n - j + 1), v k * w (n - j - k)) := by
        symm
        simp_rw [mul_sum]
        rw [sum_sigma']

theorem wiener_transfer_an_tendsto_one
    {a y h : ℕ → ℝ} {d₁ : ℂ} {C₁₀ : ℝ}
    (hwiener : ∀ {f : ℕ → ℂ}, Summable (fun n => ‖f n‖) →
      (∀ z : ℂ, ‖z‖ ≤ 1 → (∑' n, f n * z ^ n) ≠ 0) →
      ∃ g : ℕ → ℂ, Summable (fun n => ‖g n‖) ∧
        ∀ n : ℕ, ∑ i ∈ range (n + 1), f i * g (n - i) = if n = 0 then 1 else 0)
    (hconv : ∀ {g u : ℕ → ℂ}, Summable (fun n => ‖g n‖) →
      Tendsto u atTop (𝓝 0) →
      Tendsto (fun n => ∑ i ∈ range (n + 1), g i * u (n - i)) atTop (𝓝 0))
    (hy0 : y 0 = 1)
    (hy_rec1 : ∀ n : ℕ, ((n : ℝ) + 1) * y (n + 1) = - ∑ i ∈ range (n + 1), a i * y (n - i))
    (hy_sum : Summable (fun n => |y n|))
    (hh_def : ∀ n : ℕ, h n = ∑ k ∈ range (n + 1), y k)
    (hh_sum : Summable (fun n => |h n|))
    (hh_deriv_c0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * h (n + 1)) atTop (𝓝 0))
    (hYC_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → (∑' n, (y n : ℂ) * z ^ n) ≠ 0)
    (hd1_ne : d₁ ≠ 0) (hC10 : 0 < C₁₀)
    (h2d_exp : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(∑' n, (y n : ℂ) * z ^ n) - d₁ * (z - 1)‖ ≤ C₁₀ * ‖z - 1‖ ^ (5 / 4 : ℝ)) :
    Tendsto a atTop (𝓝 1) := by
  let hC : ℕ → ℂ := fun n => (h n : ℂ)
  let YC : ℂ → ℂ := fun z => ∑' n, (y n : ℂ) * z ^ n
  let HC : ℂ → ℂ := fun z => ∑' n, hC n * z ^ n
  have hhC_sum : Summable (fun n => ‖hC n‖) := by
    refine hh_sum.congr fun n => ?_
    dsimp [hC]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hfactor : ∀ z : ℂ, ‖z‖ ≤ 1 → (1 - z) * HC z = YC z := by
    intro z hz
    have hpart : ∀ N : ℕ,
        (1 - z) * (∑ n ∈ range (N + 1), hC n * z ^ n) =
          (∑ k ∈ range (N + 1), (y k : ℂ) * z ^ k) - hC N * z ^ (N + 1) := by
      intro N
      induction N with
      | zero =>
        simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one]
        have hh0 : hC 0 = (y 0 : ℂ) := by simp [hC, hh_def 0]
        rw [hh0]; ring
      | succ M ih =>
        rw [sum_range_succ _ (M + 1), mul_add, ih, sum_range_succ _ (M + 1)]
        have hdiff : hC (M + 1) - hC M = (y (M + 1) : ℂ) := by
          dsimp [hC]
          rw [hh_def (M + 1), hh_def M, sum_range_succ]
          push_cast; ring
        rw [← hdiff, pow_succ z (M + 1)]
        ring
    have hs_H : Summable (fun n => hC n * z ^ n) := by
      refine Summable.of_norm (hhC_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    have hs_Y : Summable (fun k => (y k : ℂ) * z ^ k) := by
      refine Summable.of_norm (hy_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    have hlim_lhs : Tendsto (fun N : ℕ => (1 - z) * (∑ n ∈ range (N + 1), hC n * z ^ n))
        atTop (𝓝 ((1 - z) * HC z)) :=
      ((hs_H.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (1 - z))
    have hrem_zero : Tendsto (fun N : ℕ => hC N * z ^ (N + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0 : Tendsto (fun N : ℕ => ‖hC N‖) atTop (𝓝 0) := hhC_sum.tendsto_atTop_zero
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    have hlim_rhs : Tendsto
        (fun N : ℕ => (∑ k ∈ range (N + 1), (y k : ℂ) * z ^ k) - hC N * z ^ (N + 1))
        atTop (𝓝 (YC z)) := by
      simpa using (hs_Y.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub hrem_zero
    simp_rw [hpart] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hHC_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → HC z ≠ 0 := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1
      have hHC_cont : ContinuousOn HC (Metric.closedBall (0 : ℂ) 1) := by
        refine continuousOn_tsum
          (fun n => continuousOn_const.mul (continuous_pow n).continuousOn) hhC_sum fun n w hw => ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg w) hw)
      have hlim1 : Tendsto (fun r : ℝ => HC (r : ℂ)) (𝓝[<] 1) (𝓝 (HC 1)) := by
        have hc1 : ContinuousWithinAt HC (Metric.closedBall (0 : ℂ) 1) 1 := hHC_cont 1 (by simp)
        have hmap : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] 1)
            (𝓝[Metric.closedBall (0 : ℂ) 1] (1 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
          rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr.1]
          exact hr.2.le
        exact hc1.tendsto.comp hmap
      have hlim2 : Tendsto (fun r : ℝ => HC (r : ℂ)) (𝓝[<] 1) (𝓝 (-d₁)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        let δ : ℝ := min (1 / 2) ((ε / (C₁₀ + 1)) ^ (4 : ℝ))
        have hδ_pos : 0 < δ := by dsimp [δ]; positivity
        filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1)] with r hr
        have hr0 : 0 < r := by
          have : δ ≤ 1 / 2 := min_le_left _ _
          linarith [hr.1]
        have hr_norm : ‖(r : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr.2.le
        have hfac := hfactor (r : ℂ) hr_norm
        have h1mr_ne : (1 : ℂ) - (r : ℂ) ≠ 0 := by
          have : ((1 - r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr.2])
          simpa using this
        have hHC_eq : HC (r : ℂ) = YC (r : ℂ) / (1 - (r : ℂ)) :=
          eq_div_of_mul_eq h1mr_ne (by rw [mul_comm]; exact hfac)
        rw [dist_eq_norm, hHC_eq]
        have hid : YC (r : ℂ) / (1 - (r : ℂ)) - (-d₁) =
            (YC (r : ℂ) - d₁ * ((r : ℂ) - 1)) / (1 - (r : ℂ)) := by
          field_simp [h1mr_ne]; ring
        have h1mr_norm : ‖(1 : ℂ) - (r : ℂ)‖ = 1 - r := by
          have : (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
        have hrm1_norm : ‖(r : ℂ) - 1‖ = 1 - r := by
          rw [norm_sub_rev]; exact h1mr_norm
        rw [hid, norm_div, h1mr_norm]
        have h2d := h2d_exp (r : ℂ) hr_norm
        rw [hrm1_norm] at h2d
        have hsplit : (1 - r) ^ (5 / 4 : ℝ) = (1 - r) ^ (1 / 4 : ℝ) * (1 - r) := by
          rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num,
            Real.rpow_add (by linarith [hr.2] : 0 < 1 - r), Real.rpow_one]
        have hrp_lt : (1 - r) ^ (1 / 4 : ℝ) < ε / (C₁₀ + 1) := by
          have h1 : 1 - r < (ε / (C₁₀ + 1)) ^ (4 : ℝ) :=
            lt_of_lt_of_le (by linarith [hr.1]) (min_le_right _ _)
          calc
            (1 - r) ^ (1 / 4 : ℝ) < ((ε / (C₁₀ + 1)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_lt_rpow (by linarith [hr.2]) h1 (by norm_num)
            _ = ε / (C₁₀ + 1) := by
              rw [← Real.rpow_mul (by positivity : 0 ≤ ε / (C₁₀ + 1))]; norm_num
        calc
          ‖YC (r : ℂ) - d₁ * ((r : ℂ) - 1)‖ / (1 - r)
            ≤ (C₁₀ * (1 - r) ^ (5 / 4 : ℝ)) / (1 - r) :=
              div_le_div_of_nonneg_right h2d (by linarith [hr.2])
          _ = C₁₀ * (1 - r) ^ (1 / 4 : ℝ) := by
              rw [hsplit, ← mul_assoc, mul_div_cancel_right₀ _ (by linarith [hr.2])]
          _ ≤ C₁₀ * (ε / (C₁₀ + 1)) :=
              mul_le_mul_of_nonneg_left hrp_lt.le hC10.le
          _ < (C₁₀ + 1) * (ε / (C₁₀ + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)
      have : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
      have heq : HC 1 = -d₁ := tendsto_nhds_unique hlim1 hlim2
      rw [heq]
      exact neg_ne_zero.mpr hd1_ne
    · intro h0
      have hfac := hfactor z hz
      rw [h0, mul_zero] at hfac
      exact hYC_ne z hz hz1 hfac.symm
  obtain ⟨g, hg_sum, hg_inv⟩ := hwiener hhC_sum hHC_ne
  let hd : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) * hC (n + 1)
  let W : ℕ → ℂ := fun n =>
    (∑ i ∈ range (n + 1), (a i : ℂ) * hC (n - i)) + hd n
  have hW_zero : W 0 = hC 0 := by
    dsimp [W, hd, hC]
    simp only [sum_singleton, Nat.sub_zero, Nat.cast_one, one_mul]
    have hr0 := hy_rec1 0
    simp only [Nat.cast_zero, zero_add, one_mul, range_one, sum_singleton, Nat.sub_zero] at hr0
    rw [hh_def 1, hh_def 0]
    simp only [range_one, sum_singleton, sum_range_succ, hy0, mul_one] at hr0 ⊢
    push_cast
    have hr0C := congrArg (fun x : ℝ => (x : ℂ)) hr0
    push_cast at hr0C
    linear_combination hr0C
  have hW_diff : ∀ n : ℕ, W (n + 1) - W n = hC (n + 1) := by
    intro n
    dsimp [W, hd]
    have hdiff_h : ∀ j : ℕ, hC (j + 1) - hC j = (y (j + 1) : ℂ) := fun j => by
      dsimp [hC]; rw [hh_def (j + 1), hh_def j, sum_range_succ]; push_cast; ring
    have hconv_diff : (∑ i ∈ range (n + 2), (a i : ℂ) * hC (n + 1 - i)) -
        (∑ i ∈ range (n + 1), (a i : ℂ) * hC (n - i)) =
        - (((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ)) := by
      rw [sum_range_succ (fun i => (a i : ℂ) * hC (n + 1 - i)) (n + 1), Nat.sub_self]
      have hh0 : hC 0 = (y 0 : ℂ) := by simp [hC, hh_def 0]
      rw [hh0, add_sub_right_comm, ← sum_sub_distrib]
      have h1 : (∑ x ∈ range (n + 1), ((a x : ℂ) * hC (n + 1 - x) - (a x : ℂ) * hC (n - x))) +
          (a (n + 1) : ℂ) * (y 0 : ℂ) =
          ∑ i ∈ range (n + 2), (a i : ℂ) * (y (n + 1 - i) : ℂ) := by
        rw [sum_range_succ (fun i => (a i : ℂ) * (y (n + 1 - i) : ℂ)) (n + 1), Nat.sub_self]
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub, ← mul_sub, hdiff_h]
      rw [h1]
      have hrn := congrArg (fun x : ℝ => (x : ℂ)) (hy_rec1 (n + 1))
      push_cast at hrn ⊢
      linear_combination hrn
    have hhd_diff : ((n + 2 : ℕ) : ℂ) * hC (n + 2) - ((n + 1 : ℕ) : ℂ) * hC (n + 1) =
        hC (n + 1) + ((n + 2 : ℕ) : ℂ) * (y (n + 2) : ℂ) := by
      have := hdiff_h (n + 1)
      push_cast at this ⊢
      linear_combination ((n : ℂ) + 2) * this
    linear_combination hconv_diff + hhd_diff
  let U : ℕ → ℂ := fun n => ∑ i ∈ range (n + 1), W i * g (n - i)
  have hU_one : ∀ n : ℕ, U n = 1 := by
    intro n
    induction n with
    | zero =>
      simp only [U, zero_add, range_one, sum_singleton, Nat.sub_zero, hW_zero]
      have h0 := hg_inv 0
      simpa using h0
    | succ m ih =>
      have hdiff_U : U (m + 1) - U m = 0 := by
        dsimp [U]
        rw [sum_range_succ' (fun i => W i * g (m + 1 - i)), Nat.sub_zero,
          add_comm _ (W 0 * g (m + 1)), add_sub_assoc, ← sum_sub_distrib, hW_zero]
        have hrew : (∑ x ∈ range (m + 1), (W (x + 1) * g (m + 1 - (x + 1)) - W x * g (m - x))) =
            ∑ x ∈ range (m + 1), hC (x + 1) * g (m + 1 - (x + 1)) := by
          refine sum_congr rfl fun x _ => ?_
          have hsub : m + 1 - (x + 1) = m - x := by omega
          rw [hsub, ← sub_mul, hW_diff]
        have hsum_succ := sum_range_succ' (fun i => hC i * g (m + 1 - i)) (m + 1)
        rw [Nat.sub_zero] at hsum_succ
        rw [hrew, add_comm (hC 0 * g (m + 1)), ← hsum_succ]
        simpa using hg_inv (m + 1)
      linear_combination hdiff_U + ih
  have hU_eq : ∀ n : ℕ, U n = (a n : ℂ) + ∑ i ∈ range (n + 1), g i * hd (n - i) := by
    intro n
    dsimp [U, W]
    simp_rw [add_mul]
    rw [sum_add_distrib]
    have hfirst : (∑ i ∈ range (n + 1), (∑ j ∈ range (i + 1), (a j : ℂ) * hC (i - j)) * g (n - i)) =
        (a n : ℂ) := by
      rw [cauchy_conv_assoc (fun j => (a j : ℂ)) hC g n]
      have hinner : ∀ j ∈ range (n + 1),
          (a j : ℂ) * (∑ k ∈ range (n - j + 1), hC k * g (n - j - k)) =
            if j = n then (a n : ℂ) else 0 := by
        intro j hj
        rw [mem_range] at hj
        rw [hg_inv (n - j)]
        by_cases hjn : j = n
        · subst hjn; simp
        · have hne : n - j ≠ 0 := by omega
          simp [hjn, hne]
      rw [sum_congr rfl hinner, sum_ite_eq' (range (n + 1)) n]
      simp
    have hsecond : (∑ i ∈ range (n + 1), hd i * g (n - i)) =
        ∑ i ∈ range (n + 1), g i * hd (n - i) := by
      rw [← sum_range_reflect (fun i => g i * hd (n - i)) (n + 1)]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have hsub1 : n + 1 - 1 - i = n - i := by omega
      have hsub2 : n - (n - i) = i := by omega
      rw [hsub1, hsub2, mul_comm]
    rw [hfirst, hsecond]
  have hhd_c0 : Tendsto hd atTop (𝓝 0) := by
    have hC0 := (Complex.continuous_ofReal.tendsto 0).comp hh_deriv_c0
    simp only [Complex.ofReal_zero] at hC0
    refine hC0.congr fun n => ?_
    dsimp [hd, hC]; push_cast; rfl
  have hconv_zero : Tendsto (fun n => ∑ i ∈ range (n + 1), g i * hd (n - i)) atTop (𝓝 0) :=
    hconv hg_sum hhd_c0
  have haC_lim : Tendsto (fun n => (a n : ℂ)) atTop (𝓝 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℂ)).sub hconv_zero
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    have hu1 := hU_one n
    rw [hU_eq n] at hu1
    linear_combination -hu1
  have hare := (Complex.continuous_re.tendsto (1 : ℂ)).comp haC_lim
  simp only [Complex.one_re] at hare
  exact hare.congr fun n => Complex.ofReal_re (a n)

end A398540Mod4

end

theorem OMA.solution : OMA.R_oeis_a398540_R1.H2 := by
  intro v K c hc hv0 hK hrec
  have hK12 : ∀ i j, c ≤ K i j ∧ K i j ≤ 1 := fun i j => ⟨(hK i j).1, (hK i j).2.1⟩
  have henv := A398540Mod2.v_envelope hc hv0 hK12 hrec
  have hv_pos : ∀ n, 0 < v n := fun n => lt_of_lt_of_le (by positivity) (henv n).1
  rcases A398540Mod2.exists_normalized_radius hc hv0 hK12 hrec with ⟨R, hR_pos, ha_sum, ha_not⟩
  let a : ℕ → ℝ := fun n => R ^ (n + 1) * v n
  have ha_pos : ∀ n, 0 < a n := fun n => mul_pos (pow_pos hR_pos (n + 1)) (hv_pos n)
  have ha_rec : ∀ m : ℕ, ((m : ℝ) + 1) * a (m + 1) =
      ∑ i ∈ Finset.range (m + 1), K i (m - i) * a i * a (m - i) := by
    intro m
    dsimp [a]
    have hm : R ^ (m + 2) * (((m : ℝ) + 1) * v (m + 1)) =
        R ^ (m + 2) * (∑ i ∈ Finset.range (m + 1), K i (m - i) * v i * v (m - i)) := by
      rw [hrec m]
    have hlhs : R ^ (m + 2) * (((m : ℝ) + 1) * v (m + 1)) =
        ((m : ℝ) + 1) * (R ^ (m + 1 + 1) * v (m + 1)) := by ring
    rw [hlhs, Finset.mul_sum] at hm
    refine hm.trans (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have hexp : m + 2 = (i + 1) + (m - i + 1) := by omega
    rw [hexp, pow_add]
    ring
  let e : ℕ → ℝ := fun m =>
    (∑ i ∈ Finset.range (m + 1), a i * a (m - i)) - ((m : ℝ) + 1) * a (m + 1)
  rcases A398540Mod2.real_asymptotics_and_Y_l1 hc ha_pos hK ha_rec ha_sum ha_not with
    ⟨he_bounds, he_sum, hA_lb, _, hJA_lim, hA_lim, ⟨_, C₂, _, hC2, hAE_ub⟩⟩
  have hE_ub : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (∑' m, e m * r ^ m) ≤ C₂ * (1 - Real.log (1 - r)) / (1 - r) :=
    fun r hr0 hr1 => (hAE_ub r hr0 hr1).2
  let y : ℕ → ℝ := A398540Mod2.ySeq a
  have hy0 : y 0 = 1 := A398540Mod2.ySeq_zero a
  have hy_rec1 : ∀ n : ℕ, ((n : ℝ) + 1) * y (n + 1) =
      - ∑ i ∈ Finset.range (n + 1), a i * y (n - i) := A398540Mod2.ySeq_first_rec a
  have hy_rec2 : ∀ n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * y (n + 2) =
      ∑ k ∈ Finset.range (n + 1), e k * y (n - k) := A398540Mod2.ySeq_second_rec a
  have hy_sum : Summable (fun n => |y n|) :=
    A398540Mod2.summable_abs_ySeq (ha_pos 0).le (fun k => (he_bounds k).1) he_sum hC2 hE_ub
  rcases A398540Mod3.boundary_singularity_analysis hc ha_pos (fun i j => (hK i j).1) ha_rec
    (fun _ => rfl) he_bounds ha_sum he_sum hy0 hy_rec1 hy_rec2 hy_sum hC2 hA_lb hE_ub hJA_lim hA_lim
    with ⟨hYC_one, hYC_ne, hODE, ⟨C₃, hC3, hYC1_ub⟩, ⟨d₁, C₁₀, c₀, hd1_ne, hC10, hc0, h2d_exp, hYC_lb⟩⟩
  rcases A398540Mod4.cauchy_an_log_cubed ha_pos ha_sum hC3 hc0 hODE hYC1_ub hYC_lb with
    ⟨C₁₂, hC12, ha_ub⟩
  let h : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), y k
  rcases A398540Mod4.h_l1_and_deriv_c0 hC12 ha_ub ha_pos he_bounds hy0 hy_rec2 hy_sum hYC_one with
    ⟨hh_sum, hh_deriv_c0⟩
  have hwiener : ∀ {f : ℕ → ℂ}, Summable (fun n => ‖f n‖) →
      (∀ z : ℂ, ‖z‖ ≤ 1 → (∑' n, f n * z ^ n) ≠ 0) →
      ∃ g : ℕ → ℂ, Summable (fun n => ‖g n‖) ∧
        ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), f i * g (n - i) = if n = 0 then 1 else 0 := by
    intro f hf hnz
    let F : A398540Wiener.L1Seq := A398540Wiener.L1Seq.ofSummable f hf
    rcases A398540Wiener.L1Seq.wiener_holomorphic F hnz with ⟨G, hFG⟩
    refine ⟨fun n => G n, A398540Wiener.L1Seq.summable_norm G, fun n => ?_⟩
    have hn := congrArg (fun x : A398540Wiener.L1Seq => x n) hFG
    simpa [F, A398540Wiener.L1Seq.mul_apply, A398540Wiener.L1Seq.one_apply] using hn
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 1) :=
    A398540Mod4.wiener_transfer_an_tendsto_one
      (fun hf hnz => hwiener hf hnz)
      (fun hg hu => A398540Wiener.conv_tendsto_zero hg hu)
      hy0 hy_rec1 hy_sum (fun _ => rfl) hh_sum hh_deriv_c0 hYC_ne hd1_ne hC10 h2d_exp
  refine ⟨R⁻¹, inv_pos.mpr hR_pos, ?_⟩
  refine ha_tendsto.congr fun n => ?_
  dsimp [a]
  rw [inv_pow, div_inv_eq_mul, mul_comm]
