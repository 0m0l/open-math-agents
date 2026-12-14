import OMAReductions.R_mo_281138_R1

/-!
# Linear Mean and Gaussian Limit for Leaf Count at Fixed Value (`mo-281138.R1.H4`)

We prove `OMA.R_mo_281138_R1.H4`: for uniform legal arithmetic formulas of value `n`,
1. `mean (fiber value n) leaves / n` converges to a positive limit `μ > 0`, and
2. `leaves` satisfies `affineContinuous (fiber value) leaves` with a standard Gaussian limit.

The proof uses bivariate generating functions `G(z, u) = u z + G(z, u)^2 + M(z, u)` where
`M(z, u)` encodes multiplicative decompositions (`d * (n / d) = n`). Because the additive term
dominates, `M(z, u)` is analytic on a strictly larger disk `|z| < √ρ₀`, allowing an elementary
contraction-mapping construction of the dominant square-root singularity `ρ(θ) = exp(-w(θ))`,
uniform `ℓ¹_r` power-series factorization `1 - 2 G(z, e^{i θ}) = √(1 - z / ρ(θ)) · S(z, θ)`,
a complex transfer lemma, and Lévy's continuity theorem (`ProbabilityMeasure.tendsto_of_tendsto_charFun`).
-/

namespace MO281138H4

open OMA.S_mo_281138 Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section

/- ### Section 1: Combinatorial recurrences for `fiber value n` -/

lemma leaves_pos (t : Formula) : 1 ≤ leaves t := by
  induction t with
  | one => simp [leaves]
  | add x y ihx ihy => simp [leaves]; omega
  | mul x y ihx ihy => simp [leaves]; omega

lemma leaves_le_value_of_legal {t : Formula} (ht : legal t = true) : leaves t ≤ value t := by
  induction t with
  | one => simp [leaves, value]
  | add x y ihx ihy =>
    simp only [legal, Bool.and_eq_true] at ht
    simp only [leaves, value]
    have := ihx ht.1
    have := ihy ht.2
    omega
  | mul x y ihx ihy =>
    simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at ht
    simp only [leaves, value]
    have hx := ihx ht.1.1.1
    have hy := ihy ht.1.1.2
    have h1 : 2 ≤ value x := ht.1.2
    have h2 : 2 ≤ value y := ht.2
    nlinarith

lemma value_pos_of_legal {t : Formula} (ht : legal t = true) : 1 ≤ value t :=
  le_trans (leaves_pos t) (leaves_le_value_of_legal ht)

lemma mem_bounded_of_leaves_le {t : Formula} {n : ℕ} (h : leaves t ≤ n) : t ∈ bounded n := by
  induction t generalizing n with
  | one =>
    cases n with
    | zero => simp [bounded]
    | succ k => simp [bounded]
  | add x y ihx ihy =>
    simp only [leaves] at h
    have hx := leaves_pos x
    have hy := leaves_pos y
    cases n with
    | zero => omega
    | succ k =>
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      right; left
      exact ⟨(x, y), ⟨ihx (by omega), ihy (by omega)⟩, rfl⟩
  | mul x y ihx ihy =>
    simp only [leaves] at h
    have hx := leaves_pos x
    have hy := leaves_pos y
    cases n with
    | zero => omega
    | succ k =>
      simp only [bounded, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.product_eq_sprod, Finset.mem_product]
      right; right
      exact ⟨(x, y), ⟨ihx (by omega), ihy (by omega)⟩, rfl⟩

lemma mem_fiber_value_iff {n : ℕ} {t : Formula} :
    t ∈ fiber value n ↔ legal t = true ∧ value t = n := by
  simp only [fiber, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨hleg, hval⟩
    refine ⟨mem_bounded_of_leaves_le ?_, hleg, hval⟩
    exact hval ▸ leaves_le_value_of_legal hleg

lemma fiber_value_zero : fiber value 0 = ∅ := by
  ext t
  simp only [mem_fiber_value_iff, Finset.notMem_empty, iff_false, not_and]
  intro hleg hval
  have := value_pos_of_legal hleg
  omega

lemma fiber_value_one : fiber value 1 = {.one} := by
  ext t
  simp only [mem_fiber_value_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hleg, hval⟩
    cases t with
    | one => rfl
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [value] at hval
      have := value_pos_of_legal hleg.1
      have := value_pos_of_legal hleg.2
      omega
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [value] at hval
      have : 2 ≤ value x := hleg.1.2
      have : 2 ≤ value y := hleg.2
      nlinarith
  · rintro rfl
    simp [legal, value]

lemma exists_mulPairs_fn : ∃ f : ℕ → Finset (Formula × Formula), ∀ n,
    f n = (n.divisors.filter fun d => 1 < d ∧ d < n).biUnion fun d =>
      fiber value d ×ˢ fiber value (n / d) :=
  ⟨_, fun _ => rfl⟩

/-- Proper-divisor multiplication pairs whose product of values equals `n`. -/
def mulPairs : ℕ → Finset (Formula × Formula) := exists_mulPairs_fn.choose

lemma mulPairs_def (n : ℕ) :
    mulPairs n = (n.divisors.filter fun d => 1 < d ∧ d < n).biUnion fun d =>
      fiber value d ×ˢ fiber value (n / d) :=
  exists_mulPairs_fn.choose_spec n

/-- Additive pairs whose sum of values equals `n`. -/
def addPairs (n : ℕ) : Finset (Formula × Formula) :=
  (Finset.Ico 1 n).biUnion fun k =>
    fiber value k ×ˢ fiber value (n - k)

lemma mem_mulPairs_iff {n : ℕ} {p : Formula × Formula} :
    p ∈ mulPairs n ↔
      legal p.1 = true ∧ legal p.2 = true ∧
      1 < value p.1 ∧ 1 < value p.2 ∧ value p.1 * value p.2 = n := by
  rcases p with ⟨x, y⟩
  simp only [mulPairs_def, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_divisors,
    Finset.mem_product, mem_fiber_value_iff]
  constructor
  · rintro ⟨d, ⟨⟨hd, hn0⟩, h1d, hdn⟩, ⟨hxleg, hxv⟩, ⟨hyleg, hyv⟩⟩
    refine ⟨hxleg, hyleg, by omega, ?_, ?_⟩
    · have hprod : d * (n / d) = n := Nat.mul_div_cancel' hd
      by_contra hle
      have hy1 : value y ≤ 1 := by omega
      have hypos := value_pos_of_legal hyleg
      have : value y = 1 := by omega
      have : n / d = 1 := by omega
      rw [this, mul_one] at hprod
      omega
    · rw [hxv, hyv, Nat.mul_div_cancel' hd]
  · rintro ⟨hxleg, hyleg, hxv, hyv, hprod⟩
    have hn0 : n ≠ 0 := by nlinarith
    have hd : value x ∣ n := ⟨value y, hprod.symm⟩
    have hxn : value x < n := by nlinarith
    refine ⟨value x, ⟨⟨hd, hn0⟩, hxv, hxn⟩, ⟨hxleg, rfl⟩, ⟨hyleg, ?_⟩⟩
    exact (Nat.div_eq_of_eq_mul_right (by omega) hprod.symm).symm

lemma mem_addPairs_iff {n : ℕ} {p : Formula × Formula} :
    p ∈ addPairs n ↔
      legal p.1 = true ∧ legal p.2 = true ∧ value p.1 + value p.2 = n := by
  rcases p with ⟨x, y⟩
  simp only [addPairs, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_product, mem_fiber_value_iff]
  constructor
  · rintro ⟨k, hk, ⟨hxleg, hxv⟩, ⟨hyleg, hyv⟩⟩
    exact ⟨hxleg, hyleg, by omega⟩
  · rintro ⟨hxleg, hyleg, hsum⟩
    have hx := value_pos_of_legal hxleg
    have hy := value_pos_of_legal hyleg
    exact ⟨value x, ⟨hx, by omega⟩, ⟨hxleg, rfl⟩, ⟨hyleg, by omega⟩⟩

lemma mulPairs_eq_empty_of_lt_four {n : ℕ} (hn : n < 4) : mulPairs n = ∅ := by
  ext p
  simp only [mem_mulPairs_iff, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, h1, h2, hprod⟩
  nlinarith

lemma fiber_value_decomp {n : ℕ} (hn : 2 ≤ n) :
    fiber value n =
      (addPairs n).image (fun p => Formula.add p.1 p.2) ∪
      (mulPairs n).image (fun p => Formula.mul p.1 p.2) := by
  ext t
  simp only [mem_fiber_value_iff, Finset.mem_union, Finset.mem_image, mem_addPairs_iff,
    mem_mulPairs_iff]
  constructor
  · rintro ⟨hleg, hval⟩
    cases t with
    | one => simp [value] at hval; omega
    | add x y =>
      simp only [legal, Bool.and_eq_true] at hleg
      simp only [value] at hval
      exact Or.inl ⟨(x, y), ⟨hleg.1, hleg.2, hval⟩, rfl⟩
    | mul x y =>
      simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at hleg
      simp only [value] at hval
      exact Or.inr ⟨(x, y), ⟨hleg.1.1.1, hleg.1.1.2, hleg.1.2, hleg.2, hval⟩, rfl⟩
  · rintro (⟨⟨x, y⟩, ⟨hx, hy, hs⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy, h1, h2, hp⟩, rfl⟩)
    · exact ⟨by simp [legal, hx, hy], hs⟩
    · exact ⟨by simp [legal, hx, hy, h1, h2], hp⟩

lemma disjoint_add_mul_image (n : ℕ) :
    Disjoint ((addPairs n).image fun p => Formula.add p.1 p.2)
             ((mulPairs n).image fun p => Formula.mul p.1 p.2) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ht1
  obtain ⟨q, _, h⟩ := Finset.mem_image.mp ht2
  cases h

lemma add_pair_inj : Function.Injective (fun p : Formula × Formula => Formula.add p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases h; rfl

lemma mul_pair_inj : Function.Injective (fun p : Formula × Formula => Formula.mul p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases h; rfl

lemma addPairs_disj (n : ℕ) :
    ((Finset.Ico 1 n : Set ℕ)).PairwiseDisjoint (fun k => fiber value k ×ˢ fiber value (n - k)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product, mem_fiber_value_iff, mem_fiber_value_iff] at hp1 hp2
  exact hne (hp1.1.2.symm.trans hp2.1.2)

lemma mulPairs_disj (n : ℕ) :
    ((n.divisors.filter fun d => 1 < d ∧ d < n : Set ℕ)).PairwiseDisjoint
      (fun d => fiber value d ×ˢ fiber value (n / d)) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_product, mem_fiber_value_iff, mem_fiber_value_iff] at hp1 hp2
  exact hne (hp1.1.2.symm.trans hp2.1.2)

/-- Natural-number counts and leaf sums on `fiber value n`. -/
def gNat (n : ℕ) : ℕ := (fiber value n).card
lemma card_fiber_value (n : ℕ) : (fiber value n).card = gNat n := rfl
def mNat (n : ℕ) : ℕ := (mulPairs n).card
def lNat (n : ℕ) : ℕ := ∑ t ∈ fiber value n, leaves t
def mlNat (n : ℕ) : ℕ := ∑ p ∈ mulPairs n, (leaves p.1 + leaves p.2)

/-- Complex bivariate counting polynomials `g_n(u)` and `m_n(u)`. -/
def gSeq (u : ℂ) (n : ℕ) : ℂ := ∑ t ∈ fiber value n, u ^ leaves t
def mSeq (u : ℂ) (n : ℕ) : ℂ := ∑ p ∈ mulPairs n, u ^ (leaves p.1 + leaves p.2)

lemma gNat_zero : gNat 0 = 0 := by simp [gNat, fiber_value_zero]
lemma gNat_one : gNat 1 = 1 := by simp [gNat, fiber_value_one]
lemma lNat_zero : lNat 0 = 0 := by simp [lNat, fiber_value_zero]
lemma lNat_one : lNat 1 = 1 := by simp [lNat, fiber_value_one, leaves]
lemma mNat_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : mNat n = 0 := by
  simp [mNat, mulPairs_eq_empty_of_lt_four hn]
lemma mlNat_eq_zero_of_lt_four {n : ℕ} (hn : n < 4) : mlNat n = 0 := by
  simp [mlNat, mulPairs_eq_empty_of_lt_four hn]

lemma gSeq_zero (u : ℂ) : gSeq u 0 = 0 := by simp [gSeq, fiber_value_zero]
lemma gSeq_one (u : ℂ) : gSeq u 1 = u := by simp [gSeq, fiber_value_one, leaves]
lemma mSeq_eq_zero_of_lt_four (u : ℂ) {n : ℕ} (hn : n < 4) : mSeq u n = 0 := by
  simp [mSeq, mulPairs_eq_empty_of_lt_four hn]

lemma gSeq_one_arg (n : ℕ) : gSeq 1 n = (gNat n : ℂ) := by
  simp [gSeq, gNat]

lemma mSeq_one_arg (n : ℕ) : mSeq 1 n = (mNat n : ℂ) := by
  simp [mSeq, mNat]

lemma norm_gSeq_le {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖gSeq u n‖ ≤ (gNat n : ℝ) := by
  unfold gSeq gNat
  calc
    ‖∑ t ∈ fiber value n, u ^ leaves t‖ ≤ ∑ t ∈ fiber value n, ‖u ^ leaves t‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ fiber value n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg u) hu
    _ = ((fiber value n).card : ℝ) := by simp

lemma norm_mSeq_le {u : ℂ} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖mSeq u n‖ ≤ (mNat n : ℝ) := by
  unfold mSeq mNat
  calc
    ‖∑ p ∈ mulPairs n, u ^ (leaves p.1 + leaves p.2)‖
      ≤ ∑ p ∈ mulPairs n, ‖u ^ (leaves p.1 + leaves p.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ mulPairs n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg u) hu
    _ = ((mulPairs n).card : ℝ) := by simp

lemma mNat_eq_sum_divisors (n : ℕ) :
    mNat n = ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), gNat d * gNat (n / d) := by
  unfold mNat gNat
  rw [mulPairs_def, Finset.card_biUnion (mulPairs_disj n)]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.card_product]

lemma gSeq_rec (u : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    gSeq u n = (∑ k ∈ Finset.range (n + 1), gSeq u k * gSeq u (n - k)) + mSeq u n := by
  unfold gSeq
  rw [fiber_value_decomp hn, Finset.sum_union (disjoint_add_mul_image n),
    Finset.sum_image (fun _ _ _ _ h => add_pair_inj h),
    Finset.sum_image (fun _ _ _ _ h => mul_pair_inj h)]
  congr 1
  · unfold addPairs
    rw [Finset.sum_biUnion (addPairs_disj n)]
    have hprod : ∀ k ∈ Finset.Ico 1 n,
        (∑ p ∈ fiber value k ×ˢ fiber value (n - k), u ^ leaves (Formula.add p.1 p.2)) =
        gSeq u k * gSeq u (n - k) := by
      intro k _
      simp only [leaves, pow_add, Finset.sum_product, gSeq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hprod]
    apply Finset.sum_subset
    · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k hk hnot
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico] at hnot
      by_cases hk0 : k = 0
      · subst hk0; simp [gSeq_zero]
      · have hkn : k = n := by omega
        subst hkn; simp [gSeq_zero]

lemma gNat_rec {n : ℕ} (hn : 2 ≤ n) :
    gNat n = (∑ k ∈ Finset.range (n + 1), gNat k * gNat (n - k)) + mNat n := by
  have h := gSeq_rec 1 hn
  simp only [gSeq_one_arg, mSeq_one_arg] at h
  exact_mod_cast h

lemma lNat_rec {n : ℕ} (hn : 2 ≤ n) :
    lNat n = 2 * (∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k)) + mlNat n := by
  unfold lNat
  rw [fiber_value_decomp hn, Finset.sum_union (disjoint_add_mul_image n),
    Finset.sum_image (fun _ _ _ _ h => add_pair_inj h),
    Finset.sum_image (fun _ _ _ _ h => mul_pair_inj h)]
  congr 1
  · unfold addPairs
    rw [Finset.sum_biUnion (addPairs_disj n)]
    have hprod : ∀ k ∈ Finset.Ico 1 n,
        (∑ p ∈ fiber value k ×ˢ fiber value (n - k), leaves (Formula.add p.1 p.2)) =
        lNat k * gNat (n - k) + gNat k * lNat (n - k) := by
      intro k _
      simp only [leaves, Finset.sum_product, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        ← Finset.mul_sum, lNat, gNat]
      ring
    rw [Finset.sum_congr rfl hprod, Finset.sum_add_distrib]
    have hsub1 : (∑ k ∈ Finset.Ico 1 n, lNat k * gNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k) := by
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hnot
        by_cases hk0 : k = 0
        · subst hk0; simp [lNat_zero]
        · have hkn : k = n := by omega
          subst hkn; simp [gNat_zero]
    have hsub2 : (∑ k ∈ Finset.Ico 1 n, gNat k * lNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), gNat k * lNat (n - k) := by
      apply Finset.sum_subset
      · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
      · intro k hk hnot
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Ico] at hnot
        by_cases hk0 : k = 0
        · subst hk0; simp [gNat_zero]
        · have hkn : k = n := by omega
          subst hkn; simp [lNat_zero]
    have hrev : (∑ k ∈ Finset.range (n + 1), gNat k * lNat (n - k)) =
        ∑ k ∈ Finset.range (n + 1), lNat k * gNat (n - k) := by
      rw [← Finset.sum_range_reflect (fun k => gNat k * lNat (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, mul_comm]
    rw [hsub1, hsub2, hrev]
    unfold lNat
    ring

-- End of Section 1 combinatorics.

lemma sum_range_three (f : ℕ → ℕ) : ∑ k ∈ Finset.range (2 + 1), f k = f 0 + f 1 + f 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

lemma sum_range_four (f : ℕ → ℕ) : ∑ k ∈ Finset.range (3 + 1), f k = f 0 + f 1 + f 2 + f 3 := by
  rw [Finset.sum_range_succ, sum_range_three]

lemma sum_range_five (f : ℕ → ℕ) : ∑ k ∈ Finset.range (4 + 1), f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_range_succ, sum_range_four]

lemma rec_val_2 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (h2 : f 2 = (∑ k ∈ Finset.range (2 + 1), f k * f (2 - k)) + 0) : f 2 = 1 := by
  rw [sum_range_three (fun k => f k * f (2 - k))] at h2
  simp only [h0, h1] at h2
  omega

lemma rec_val_3 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 1)
    (h3 : f 3 = (∑ k ∈ Finset.range (3 + 1), f k * f (3 - k)) + 0) : f 3 = 2 := by
  rw [sum_range_four (fun k => f k * f (3 - k))] at h3
  simp only [h0, h1, h2] at h3
  omega

lemma rec_val_4 (f : ℕ → ℕ) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 1) (h3 : f 3 = 2)
    (h4 : f 4 = (∑ k ∈ Finset.range (4 + 1), f k * f (4 - k)) + 1) : f 4 = 6 := by
  rw [sum_range_five (fun k => f k * f (4 - k))] at h4
  simp only [h0, h1, h2, h3] at h4
  omega

lemma gNat_two : gNat 2 = 1 :=
  rec_val_2 gNat gNat_zero gNat_one (by
    rw [← mNat_eq_zero_of_lt_four (by omega : 2 < 4)]
    exact gNat_rec (n := 2) le_rfl)

lemma gNat_three : gNat 3 = 2 :=
  rec_val_3 gNat gNat_zero gNat_one gNat_two (by
    rw [← mNat_eq_zero_of_lt_four (by omega : 3 < 4)]
    exact gNat_rec (n := 3) (by omega))

lemma mNat_four : mNat 4 = 1 := by
  rw [mNat_eq_sum_divisors]
  have hdiv : (Nat.divisors 4).filter (fun d => 1 < d ∧ d < 4) = {2} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, h1, h4⟩
      interval_cases d
      · rfl
      · exfalso; exact absurd hd (by omega)
    · rintro rfl; exact ⟨⟨by norm_num, by norm_num⟩, by omega, by omega⟩
  rw [hdiv, Finset.sum_singleton, gNat_two]

lemma gNat_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ gNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; simp [gNat_one]
    · have h2 : 2 ≤ n := by omega
      have hrec := gNat_rec h2
      have hterm : gNat 1 * gNat (n - 1) ≤ ∑ k ∈ Finset.range (n + 1), gNat k * gNat (n - k) :=
        Finset.single_le_sum (f := fun k => gNat k * gNat (n - k)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      have hprev := ih (n - 1) (by omega) (by omega)
      rw [gNat_one, one_mul] at hterm
      omega

lemma gNat_supermul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) : gNat a * gNat b ≤ gNat (a + b) := by
  have hrec := gNat_rec (n := a + b) (by omega)
  have hterm : gNat a * gNat (a + b - a) ≤
      ∑ k ∈ Finset.range (a + b + 1), gNat k * gNat (a + b - k) :=
    Finset.single_le_sum (f := fun k => gNat k * gNat (a + b - k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.add_sub_cancel_left] at hterm
  omega

lemma gNat_lower_exp : ∀ n : ℕ, 1 ≤ n → ((5 / 2 : ℝ) ^ n) / 25 ≤ (gNat n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 1 => rw [gNat_one]; norm_num
    | 2 => rw [gNat_two]; norm_num
    | 3 => rw [gNat_three]; norm_num
    | 4 =>
      have h4 : gNat 4 = 6 :=
        rec_val_4 gNat gNat_zero gNat_one gNat_two gNat_three (by
          have h := gNat_rec (n := 4) (by omega)
          rw [mNat_four] at h
          exact h)
      rw [h4]; norm_num
    | k + 5 =>
      have hrec := gNat_rec (n := k + 5) (by omega)
      have hsum_ge : gNat 1 * gNat (k + 4) + gNat 2 * gNat (k + 3) +
          gNat (k + 3) * gNat 2 + gNat (k + 4) * gNat 1 ≤
          ∑ j ∈ Finset.range (k + 5 + 1), gNat j * gNat (k + 5 - j) := by
        have hsub : ({1, 2, k + 3, k + 4} : Finset ℕ) ⊆ Finset.range (k + 5 + 1) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]; omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => gNat j * gNat (k + 5 - j))
          hsub (fun _ _ _ => Nat.zero_le _)
        have hne1 : (1 : ℕ) ∉ ({2, k + 3, k + 4} : Finset ℕ) := by simp
        have hne2 : (2 : ℕ) ∉ ({k + 3, k + 4} : Finset ℕ) := by simp
        have hne3 : k + 3 ∉ ({k + 4} : Finset ℕ) := by simp
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
          Finset.sum_singleton] at hle
        have hsub1 : k + 5 - 1 = k + 4 := by omega
        have hsub2 : k + 5 - 2 = k + 3 := by omega
        have hsub3 : k + 5 - (k + 3) = 2 := by omega
        have hsub4 : k + 5 - (k + 4) = 1 := by omega
        rw [hsub1, hsub2, hsub3, hsub4] at hle
        omega
      have hgt : 2 * gNat (k + 4) + 2 * gNat (k + 3) ≤ gNat (k + 5) := by
        rw [gNat_one, gNat_two] at hsum_ge
        omega
      have h3 := ih (k + 4) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      have hcast : (2 : ℝ) * (gNat (k + 4) : ℝ) + 2 * (gNat (k + 3) : ℝ) ≤ (gNat (k + 5) : ℝ) := by
        exact_mod_cast hgt
      have hpow3 : (5 / 2 : ℝ) ^ (k + 4) = (5 / 2 : ℝ) * (5 / 2 : ℝ) ^ (k + 3) := by
        rw [pow_succ']
      have hpow4 : (5 / 2 : ℝ) ^ (k + 5) = (25 / 4 : ℝ) * (5 / 2 : ℝ) ^ (k + 3) := by
        rw [pow_succ', pow_succ']; ring
      rw [hpow3] at h3
      rw [hpow4]
      have hp : (0 : ℝ) ≤ (5 / 2 : ℝ) ^ (k + 3) := by positivity
      linarith

lemma mulPairs_leaves_le {n : ℕ} {p : Formula × Formula} (hp : p ∈ mulPairs n) :
    leaves p.1 + leaves p.2 ≤ n := by
  rw [mem_mulPairs_iff] at hp
  have h1 := leaves_le_value_of_legal hp.1
  have h2 := leaves_le_value_of_legal hp.2.1
  have hv1 : 2 ≤ value p.1 := hp.2.2.1
  have hv2 : 2 ≤ value p.2 := hp.2.2.2.1
  have hprod : value p.1 * value p.2 = n := hp.2.2.2.2
  nlinarith

lemma mlNat_le (n : ℕ) : mlNat n ≤ n * mNat n := by
  unfold mlNat mNat
  calc
    ∑ p ∈ mulPairs n, (leaves p.1 + leaves p.2) ≤ ∑ _p ∈ mulPairs n, n :=
      Finset.sum_le_sum fun p hp => mulPairs_leaves_le hp
    _ = (mulPairs n).card * n := by simp
    _ = n * (mulPairs n).card := mul_comm _ _

lemma exists_mem_mulPairs_six :
    ∃ p ∈ mulPairs 6, leaves p.1 + leaves p.2 = 5 := by
  let t2 : Formula := Formula.add Formula.one Formula.one
  let t3 : Formula := Formula.add t2 Formula.one
  refine ⟨(t2, t3), ?_, by simp [t2, t3, leaves]⟩
  rw [mem_mulPairs_iff]
  simp [t2, t3, legal, value]

/- ### Section 2: Elementary radius `ρ₀`, bounds `23/100 ≤ ρ₀ < 1/4`, and `4(ρ₀ + M(ρ₀)) = 1` -/

lemma sum_gNat_at_23_100 :
    ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * (23 / 100 : ℝ) ^ n) ≤ 1 / 2 := by
  set r : ℝ := 23 / 100
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have hr_le : r ≤ 1 / 4 := by dsimp [r]; norm_num
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N = 0
    · subst hN; simp [gNat_zero]
    by_cases hN1 : N = 1
    · subst hN1; rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gNat_zero, gNat_one]; dsimp [r]; norm_num
    -- Split `∑_{n=0}^N g_n r^n` into `n = 1`, `add` convolution, and `mul` convolution.
    have hsplit :
        (∑ n ∈ Finset.range (N + 1), (gNat n : ℝ) * r ^ n) =
        r +
        (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n, ((gNat k : ℝ) * r ^ k) *
          ((gNat (n - k) : ℝ) * r ^ (n - k)))) +
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) := by
      have hrange : Finset.range (N + 1) = {0, 1} ∪ Finset.Icc 2 N := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [Finset.mem_Icc] at hx2; omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hrec := gNat_rec hn'.1
      have hcast : (gNat n : ℝ) =
          (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
        exact_mod_cast hrec
      rw [hcast, add_mul]
      congr 1
      rw [Finset.sum_mul]
      have hsub : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n) =
          ∑ k ∈ Finset.Ico 1 n, (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n := by
        symm
        apply Finset.sum_subset
        · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
        · intro k hk hnot
          rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
          by_cases hk0 : k = 0
          · subst hk0; simp [gNat_zero]
          · have hkn : k = n := by omega
            subst hkn; simp [gNat_zero]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Ico.mp hk
      rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    -- Bound the additive double sum by `S_N^2 ≤ 1/4`.
    have hadd_le :
        (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
          ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) ≤
        (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 := by
      let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) =
          ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n => (Finset.Ico 1 n).image fun k => (k, n - k)),
            f p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_image]
          intro a ha b hb hab
          exact congrArg Prod.fst hab
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hp2
          rw [Finset.mem_Ico] at hk₁ hk₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          omega
      rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hk
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro _ _ _; dsimp [f]; positivity
    -- Bound the multiplicative double sum by `r^4 + r * (1/2 - r)^2`.
    have hmul_le :
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤ r ^ 4 + r * (1 / 2 - r) ^ 2 := by
      let S2 := (Finset.Ico 2 N) ×ˢ (Finset.Ico 2 N)
      have hS2_sum : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ≤ 1 / 2 - r := by
        have hrange : Finset.range N = {0, 1} ∪ Finset.Ico 2 N := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Ico]; omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 N) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rw [Finset.mem_Ico] at hx2; omega
        have h1 := ih
        rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton] at h1
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add] at h1
        linarith
      let g : ℕ × ℕ → ℝ := fun p => (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r ^ (p.1 * p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) =
          ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n =>
            (n.divisors.filter fun d => 1 < d ∧ d < n).image fun d => (d, n / d)), g p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [mNat_eq_sum_divisors, Nat.cast_sum, Finset.sum_mul, Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro d hd
            have hd' := (Finset.mem_filter.mp hd).1
            have hdiv := (Nat.mem_divisors.mp hd').1
            dsimp [g]
            rw [Nat.cast_mul, Nat.mul_div_cancel' hdiv]
          · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hp2
          have hdiv1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
          have hdiv2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          have hn1 : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' hdiv1
          have hn2 : d₂ * (n₂ / d₂) = n₂ := Nat.mul_div_cancel' hdiv2
          rw [h1] at hn2 h2
          rw [h2] at hn2
          exact hne (hn1.symm.trans hn2)
      have hsub : (Finset.Icc 2 N).biUnion (fun n =>
          (n.divisors.filter fun d => 1 < d ∧ d < n).image fun d => (d, n / d)) ⊆ S2 := by
        intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp'
        have hn' := Finset.mem_Icc.mp hn
        obtain ⟨hddiv, h1d, hdn⟩ := Finset.mem_filter.mp hd
        have hdvd := (Nat.mem_divisors.mp hddiv).1
        have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have h2q : 2 ≤ n / d := by nlinarith
        have hqn : n / d < n := by nlinarith
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1d, by omega⟩,
          Finset.mem_Ico.mpr ⟨h2q, by omega⟩⟩
      calc
        (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤ ∑ p ∈ S2, g p := by
          rw [hlhs]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [g]; positivity)
        _ ≤ r ^ 4 + r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
          have hpoint : ∀ p ∈ S2,
              g p ≤ (if p = (2, 2) then r ^ 4 else 0) +
                r * (((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)) := by
            intro p hp
            have hp' := Finset.mem_product.mp hp
            have ha := Finset.mem_Ico.mp hp'.1
            have hb := Finset.mem_Ico.mp hp'.2
            dsimp [g]
            by_cases h22 : p = (2, 2)
            · rw [if_pos h22, h22]
              simp only [gNat_two, Nat.cast_one, one_mul]
              have hnn : 0 ≤ r * (r ^ 2 * r ^ 2) := by positivity
              have h22' : (2 : ℕ) * 2 = 4 := rfl
              rw [h22']; linarith
            · rw [if_neg h22, zero_add]
              have hexp : p.1 + p.2 + 1 ≤ p.1 * p.2 := by
                rcases p with ⟨a, b⟩
                dsimp at ha hb h22 ⊢
                have hne : a ≠ 2 ∨ b ≠ 2 := by
                  by_contra h; push Not at h; exact h22 (Prod.ext h.1 h.2)
                rcases hne with hne | hne
                · have ha3 : 3 ≤ a := by omega
                  nlinarith
                · have hb3 : 3 ≤ b := by omega
                  nlinarith
              have hpow : r ^ (p.1 * p.2) ≤ r ^ (p.1 + p.2 + 1) :=
                pow_le_pow_of_le_one hr_pos.le (by dsimp [r]; norm_num) hexp
              have hrw : r ^ (p.1 + p.2 + 1) = r * (r ^ p.1 * r ^ p.2) := by
                rw [pow_succ, pow_add]; ring
              rw [hrw] at hpow
              calc
                (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r ^ (p.1 * p.2)
                  ≤ (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * (r * (r ^ p.1 * r ^ p.2)) :=
                    mul_le_mul_of_nonneg_left hpow (by positivity)
                _ = r * ((gNat p.1 : ℝ) * r ^ p.1 * ((gNat p.2 : ℝ) * r ^ p.2)) := by ring
          calc
            ∑ p ∈ S2, g p ≤ ∑ p ∈ S2, ((if p = (2, 2) then r ^ 4 else 0) +
                r * (((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2))) :=
              Finset.sum_le_sum hpoint
            _ = (∑ p ∈ S2, if p = (2, 2) then r ^ 4 else 0) +
                r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul_sum,
                ← Finset.sum_product']
            _ ≤ r ^ 4 + r * (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a) ^ 2 := by
              have hite : (∑ p ∈ S2, if p = (2, 2) then r ^ 4 else 0) ≤ r ^ 4 := by
                rw [Finset.sum_ite_eq']
                split_ifs
                · exact le_rfl
                · positivity
              linarith
        _ ≤ r ^ 4 + r * (1 / 2 - r) ^ 2 := by
          have hnn : 0 ≤ ∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * r ^ a :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hsq := pow_le_pow_left₀ hnn hS2_sum 2
          nlinarith
    have hS_nn : 0 ≤ ∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hS_sq : (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS_nn ih 2
    rw [hsplit]
    have hnum : r + (1 / 2 : ℝ) ^ 2 + (r ^ 4 + r * (1 / 2 - r) ^ 2) ≤ 1 / 2 := by
      dsimp [r]; norm_num
    linarith

lemma gNat_upper_exp (n : ℕ) : (gNat n : ℝ) ≤ (100 / 23 : ℝ) ^ n := by
  have h := sum_gNat_at_23_100 (n + 1)
  have hsingle : (gNat n : ℝ) * (23 / 100 : ℝ) ^ n ≤
      ∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (23 / 100 : ℝ) ^ k :=
    Finset.single_le_sum (f := fun k => (gNat k : ℝ) * (23 / 100 : ℝ) ^ k)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have h1 : (gNat n : ℝ) * (23 / 100 : ℝ) ^ n ≤ 1 := by linarith
  have hpos : (0 : ℝ) < (23 / 100 : ℝ) ^ n := by positivity
  have hinv : (100 / 23 : ℝ) ^ n = 1 / ((23 / 100 : ℝ) ^ n) := by
    rw [one_div, ← inv_pow]; norm_num
  rw [hinv, le_div_iff₀ hpos]
  exact h1

/-- Exponential growth rate `L = sup_{n ≥ 1} gNat(n)^{1/n}` and convergence radius `ρ₀ = L⁻¹`. -/
def growthSet : Set ℝ := {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (gNat n : ℝ) ^ (1 / (n : ℝ))}
def growthRate : ℝ := sSup growthSet
def ρ₀ : ℝ := growthRate⁻¹

lemma growthSet_nonempty : growthSet.Nonempty := ⟨1, 1, le_rfl, by simp [gNat_one]⟩

lemma growthSet_bddAbove : BddAbove growthSet := by
  refine ⟨100 / 23, ?_⟩
  rintro x ⟨n, hn, rfl⟩
  have h1 := gNat_upper_exp n
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ ((100 / 23 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = ((100 / 23 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
    _ = 100 / 23 := by
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one]

lemma growthRate_le : growthRate ≤ 100 / 23 :=
  csSup_le growthSet_nonempty (by
    rintro x ⟨n, hn, rfl⟩
    exact growthSet_bddAbove.choose_spec |> fun _ => by
      have h1 := gNat_upper_exp n
      have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      calc
        (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ ((100 / 23 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ = ((100 / 23 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast]
        _ = 100 / 23 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one])

lemma growthRate_ge_five_halves : (5 / 2 : ℝ) ≤ growthRate := by
  by_contra hlt
  push Not at hlt
  have hgt : 0 < (5 / 2 : ℝ) - growthRate := by linarith
  -- Since `(1 / 25)^(1/n) → 1`, pick `n` with `(5 / 2) * (1 / 25)^(1/n) > growthRate`.
  have htend : Tendsto (fun n : ℕ => (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ)))) atTop (𝓝 (5 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 / 25 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ((1 / 25 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num)).tendsto.comp h0
    rw [Real.rpow_zero] at h1
    simpa using tendsto_const_nhds.mul h1
  have hev := (tendsto_order.mp htend).1 growthRate hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hn1 := hN N le_rfl
  set n := N
  have hmem : (gNat n : ℝ) ^ (1 / (n : ℝ)) ∈ growthSet := ⟨n, hn1.2, rfl⟩
  have hle_sup : (gNat n : ℝ) ^ (1 / (n : ℝ)) ≤ growthRate := le_csSup growthSet_bddAbove hmem
  have hlow := gNat_lower_exp n hn1.2
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1.2
  have hpow_low : (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ))) ≤ (gNat n : ℝ) ^ (1 / (n : ℝ)) := by
    have hrew : ((5 / 2 : ℝ) ^ n) / 25 = (5 / 2 : ℝ) ^ (n : ℝ) * (1 / 25 : ℝ) := by
      rw [Real.rpow_natCast]; ring
    rw [hrew] at hlow
    calc
      (5 / 2 : ℝ) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ)))
        = ((5 / 2 : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) * ((1 / 25 : ℝ) ^ (1 / (n : ℝ))) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hn'.ne', Real.rpow_one]
      _ = ((5 / 2 : ℝ) ^ (n : ℝ) * (1 / 25 : ℝ)) ^ (1 / (n : ℝ)) :=
          (Real.mul_rpow (by positivity) (by norm_num)).symm
      _ ≤ (gNat n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow (by positivity) hlow (by positivity)
  linarith [hn1.1]

lemma growthRate_pos : 0 < growthRate := by linarith [growthRate_ge_five_halves]

lemma ρ₀_pos : 0 < ρ₀ := inv_pos.mpr growthRate_pos

lemma ρ₀_ge : (23 / 100 : ℝ) ≤ ρ₀ := by
  unfold ρ₀
  rw [show (23 / 100 : ℝ) = (100 / 23 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ growthRate_pos growthRate_le

lemma ρ₀_le_two_fifths : ρ₀ ≤ 2 / 5 := by
  unfold ρ₀
  rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) growthRate_ge_five_halves

lemma gNat_le_ρ₀_inv_pow (n : ℕ) : (gNat n : ℝ) ≤ ρ₀⁻¹ ^ n := by
  cases n with
  | zero => simp [gNat_zero]
  | succ k =>
    have hmem : (gNat (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ∈ growthSet :=
      ⟨k + 1, Nat.succ_pos k, rfl⟩
    have hle : (gNat (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ growthRate :=
      le_csSup growthSet_bddAbove hmem
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hle hpos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one,
      Real.rpow_natCast] at hpow
    simpa [ρ₀] using hpow

lemma not_summable_gNat_of_gt {r : ℝ} (hr : ρ₀ < r) :
    ¬ Summable fun n : ℕ => (gNat n : ℝ) * r ^ n := by
  intro hsum
  have hr_pos : 0 < r := lt_trans ρ₀_pos hr
  have hinv_lt : r⁻¹ < growthRate := by
    have := inv_strictAnti₀ ρ₀_pos hr
    simpa [ρ₀] using this
  obtain ⟨x, ⟨m, hm, rfl⟩, hx⟩ := exists_lt_of_lt_csSup growthSet_nonempty hinv_lt
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpow : (r⁻¹) ^ m < (gNat m : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hx hm'
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm'.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1
  have hgt1 : 1 < (gNat m : ℝ) * r ^ m := by
    rw [inv_pow] at hpow
    have h1 := mul_lt_mul_of_pos_right hpow (pow_pos hr_pos m)
    rwa [inv_mul_cancel₀ (pow_ne_zero m hr_pos.ne')] at h1
  have hge1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ (gNat (k * m) : ℝ) * r ^ (k * m) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; simpa using hgt1.le
      · have hj1 : 1 ≤ j := by omega
        have hsup := gNat_supermul (j * m) m (by nlinarith) hm
        have hcast : (gNat (j * m) : ℝ) * (gNat m : ℝ) ≤ (gNat (j * m + m) : ℝ) := by
          exact_mod_cast hsup
        rw [Nat.succ_mul, pow_add]
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ ((gNat (j * m) : ℝ) * r ^ (j * m)) * ((gNat m : ℝ) * r ^ m) :=
            mul_le_mul (ih hj1) hgt1.le (by positivity) (by positivity)
          _ = ((gNat (j * m) : ℝ) * (gNat m : ℝ)) * (r ^ (j * m) * r ^ m) := by ring
          _ ≤ (gNat (j * m + m) : ℝ) * (r ^ (j * m) * r ^ m) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
  have htend := hsum.tendsto_atTop_zero
  have hlt_half := (tendsto_order.mp htend).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt_half
  have hkm : N ≤ (N + 1) * m := by nlinarith
  have h1 := hge1 (N + 1) (by omega)
  have h2 := hN ((N + 1) * m) hkm
  linarith

lemma summable_gNat_of_lt {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ₀) :
    Summable fun n : ℕ => (gNat n : ℝ) * r ^ n := by
  have hρ := ρ₀_pos
  have hratio_lt : r / ρ₀ < 1 := (div_lt_one ρ₀_pos).mpr hr
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hratio_lt)
  have hle := gNat_le_ρ₀_inv_pow n
  calc
    (gNat n : ℝ) * r ^ n ≤ ρ₀⁻¹ ^ n * r ^ n := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (r / ρ₀) ^ n := by rw [← mul_pow, inv_mul_eq_div]

lemma mNat_le_bound (n : ℕ) :
    (mNat n : ℝ) ≤ (n : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by
  have hρ := ρ₀_pos
  by_cases hn : n < 4
  · rw [mNat_eq_zero_of_lt_four hn]; simp; positivity
  rw [mNat_eq_sum_divisors, Nat.cast_sum]
  have hterm : ∀ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
      ((gNat d * gNat (n / d) : ℕ) : ℝ) ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by
    intro d hd
    obtain ⟨hddiv, h1d, hdn⟩ := Finset.mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hddiv).1
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have h2q : 2 ≤ n / d := by nlinarith
    have hsum_le : 2 * (d + n / d) ≤ n + 4 := by
      have h2 : ((d : ℤ) - 2) * ((n / d : ℤ) - 2) ≥ 0 := by
        have hd2 : (2 : ℤ) ≤ d := by exact_mod_cast h1d
        have hq2 : (2 : ℤ) ≤ n / d := by exact_mod_cast h2q
        nlinarith
      have hpz : (d : ℤ) * (n / d : ℤ) = (n : ℤ) := by exact_mod_cast hprod
      have hz : (2 : ℤ) * ((d : ℤ) + (n / d : ℤ)) ≤ (n : ℤ) + 4 := by nlinarith
      exact_mod_cast hz
    rw [Nat.cast_mul]
    have h1 := gNat_le_ρ₀_inv_pow d
    have h2 := gNat_le_ρ₀_inv_pow (n / d)
    have hρ1 : 1 ≤ ρ₀⁻¹ := by
      rw [one_le_inv₀ ρ₀_pos]
      linarith [ρ₀_le_two_fifths]
    have hsq1 : (ρ₀⁻¹ ^ (d + n / d)) ^ 2 ≤ (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) ^ 2 := by
      have hsqrt_sq : ((Real.sqrt ρ₀)⁻¹) ^ 2 = ρ₀⁻¹ := by
        rw [inv_pow, Real.sq_sqrt ρ₀_pos.le]
      calc
        (ρ₀⁻¹ ^ (d + n / d)) ^ 2 = ρ₀⁻¹ ^ (2 * (d + n / d)) := by rw [← pow_mul, mul_comm]
        _ ≤ ρ₀⁻¹ ^ (n + 4) := pow_le_pow_right₀ hρ1 hsum_le
        _ = (ρ₀⁻¹ ^ 2) ^ 2 * ρ₀⁻¹ ^ n := by rw [pow_add, ← pow_mul]; ring
        _ = (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) ^ 2 := by
          rw [mul_pow, ← pow_mul ((Real.sqrt ρ₀)⁻¹), mul_comm n 2, pow_mul, hsqrt_sq]
    have hle_exp : ρ₀⁻¹ ^ (d + n / d) ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp hsq1
    calc
      (gNat d : ℝ) * (gNat (n / d) : ℝ) ≤ ρ₀⁻¹ ^ d * ρ₀⁻¹ ^ (n / d) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ρ₀⁻¹ ^ (d + n / d) := (pow_add _ _ _).symm
      _ ≤ ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := hle_exp
  calc
    ∑ d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n), ((gNat d * gNat (n / d) : ℕ) : ℝ)
      ≤ ∑ _d ∈ n.divisors.filter (fun d => 1 < d ∧ d < n),
          (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := Finset.sum_le_sum hterm
    _ = ((n.divisors.filter (fun d => 1 < d ∧ d < n)).card : ℝ) *
          (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := by simp
    _ ≤ (n : ℝ) * (ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : n.divisors.filter (fun d => 1 < d ∧ d < n) ⊆ Finset.range n := by
        intro d hd; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hd).2.2
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range n)
    _ = (n : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ n := by ring

lemma summable_poly_mNat {r : ℝ} (k : ℕ) (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (mNat n : ℝ) * r ^ n := by
  have hq_pos : 0 ≤ r / Real.sqrt ρ₀ := by positivity
  have hq_lt : r / Real.sqrt ρ₀ < 1 := (div_lt_one (Real.sqrt_pos.mpr ρ₀_pos)).mpr hr
  -- Bound `n^(k+1) * q^n` by a geometric series with ratio `(1 + q)/2 < 1`.
  set q : ℝ := r / Real.sqrt ρ₀
  have hq2_lt : (q + 1) / 2 < 1 := by linarith
  have hq2_pos : 0 < (q + 1) / 2 := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (k + 1) * (q / ((q + 1) / 2)) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) (by positivity)
    exact (div_lt_one hq2_pos).mpr (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 zero_lt_one)
  rw [← summable_nat_add_iff N]
  have hdom : Summable fun j : ℕ => ρ₀⁻¹ ^ 2 * ((q + 1) / 2) ^ (j + N) :=
    ((summable_geometric_of_lt_one hq2_pos.le hq2_lt).comp_injective
      (fun a b h => by omega)).mul_left (ρ₀⁻¹ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_) hdom
  have hm := mNat_le_bound (j + N)
  have h1 : ((j + N : ℕ) : ℝ) ^ (k + 1) * q ^ (j + N) ≤ ((q + 1) / 2) ^ (j + N) := by
    have hj := hN (j + N) (by omega)
    rw [div_pow] at hj
    have hpos : (0 : ℝ) < ((q + 1) / 2) ^ (j + N) := pow_pos hq2_pos _
    have := mul_le_mul_of_nonneg_right hj.le hpos.le
    rw [mul_assoc, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    exact this
  calc
    ((j + N : ℕ) : ℝ) ^ k * (mNat (j + N) : ℝ) * r ^ (j + N)
      ≤ ((j + N : ℕ) : ℝ) ^ k * (((j + N : ℕ) : ℝ) * ρ₀⁻¹ ^ 2 * (Real.sqrt ρ₀)⁻¹ ^ (j + N)) *
          r ^ (j + N) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ρ₀⁻¹ ^ 2 * (((j + N : ℕ) : ℝ) ^ (k + 1) * q ^ (j + N)) := by
        dsimp [q]; rw [pow_succ, div_pow, inv_pow]; ring
    _ ≤ ρ₀⁻¹ ^ 2 * ((q + 1) / 2) ^ (j + N) := mul_le_mul_of_nonneg_left h1 (by positivity)

lemma ρ₀_lt_sqrt_ρ₀ : ρ₀ < Real.sqrt ρ₀ := by
  have h1 : ρ₀ ^ 2 < ρ₀ := by nlinarith [ρ₀_pos, ρ₀_le_two_fifths]
  rw [Real.lt_sqrt ρ₀_pos.le]
  exact h1

lemma eq_four_mul_ρ₀_add_M :
    4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) = 1 := by
  have hM_sum (r : ℝ) (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
      Summable fun n : ℕ => (mNat n : ℝ) * r ^ n := by
    simpa using summable_poly_mNat 0 hr0 hr
  -- First show `4 * (r + M(r)) ≤ 1` for every `r ∈ (0, ρ₀)`.
  have hle_below : ∀ r : ℝ, 0 ≤ r → r < ρ₀ →
      4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ 1 := by
    intro r hr0 hr
    have hG_sum := summable_gNat_of_lt hr0 hr
    have hM_s := hM_sum r hr0 (lt_trans hr ρ₀_lt_sqrt_ρ₀)
    have hG_eq : (∑' n : ℕ, (gNat n : ℝ) * r ^ n) =
        r + (∑' n : ℕ, (gNat n : ℝ) * r ^ n) ^ 2 + ∑' n : ℕ, (mNat n : ℝ) * r ^ n := by
      have hsq : (∑' n : ℕ, (gNat n : ℝ) * r ^ n) ^ 2 =
          ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)) := by
        rw [sq]
        apply tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
        · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using hG_sum
        · simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0] using hG_sum
      have hconv_sum : Summable fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
          ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)) := by
        refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
          (fun n => ?_) hG_sum
        by_cases hn : n < 2
        · interval_cases n
          · simp [gNat_zero]
          · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [gNat_zero, gNat_one]
            positivity
        · have hrec : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) ≤ (gNat n : ℝ) := by
            have := gNat_rec (n := n) (by omega)
            have hcast : (gNat n : ℝ) =
                (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
              exact_mod_cast this
            linarith [show (0 : ℝ) ≤ (mNat n : ℝ) by positivity]
          have hrew : (∑ k ∈ Finset.range (n + 1),
              ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k))) =
              (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) * r ^ n := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k hk
            have hk' := Finset.mem_range.mp hk
            rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hrec (by positivity)
      rw [hsq, add_assoc, ← hconv_sum.tsum_add hM_s]
      rw [hG_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hG_sum).tsum_eq_zero_add]
      have hrhs_s := hconv_sum.add hM_s
      rw [hrhs_s.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hrhs_s).tsum_eq_zero_add]
      have h0 : (∑ k ∈ Finset.range (0 + 1), (gNat k : ℝ) * r ^ k * ((gNat (0 - k) : ℝ) * r ^ (0 - k))) +
          (mNat 0 : ℝ) * r ^ 0 = 0 := by
        simp [gNat_zero, mNat_eq_zero_of_lt_four (by omega : 0 < 4)]
      have h1 : (∑ k ∈ Finset.range (1 + 1), (gNat k : ℝ) * r ^ k * ((gNat (1 - k) : ℝ) * r ^ (1 - k))) +
          (mNat 1 : ℝ) * r = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [gNat_zero, mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add, h0]
      rw [h1, zero_add]
      congr 1
      apply tsum_congr
      intro k
      have hrec := gNat_rec (n := k + 2) (by omega)
      have hcast : (gNat (k + 2) : ℝ) =
          (∑ j ∈ Finset.range (k + 2 + 1), (gNat j : ℝ) * (gNat (k + 2 - j) : ℝ)) + (mNat (k + 2) : ℝ) := by
        exact_mod_cast hrec
      rw [show k + 1 + 1 = k + 2 by omega, hcast, add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show r ^ (k + 2) = r ^ j * r ^ (k + 2 - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    nlinarith [sq_nonneg (1 - 2 * ∑' n : ℕ, (gNat n : ℝ) * r ^ n)]
  -- Continuity of `r ↦ 4 * (r + M(r))` on `[0, r_mid]` where `ρ₀ < r_mid < √ρ₀`.
  set r_mid : ℝ := (ρ₀ + Real.sqrt ρ₀) / 2
  have hρ_lt_mid : ρ₀ < r_mid := by dsimp [r_mid]; linarith [ρ₀_lt_sqrt_ρ₀]
  have hmid_lt_sqrt : r_mid < Real.sqrt ρ₀ := by dsimp [r_mid]; linarith [ρ₀_lt_sqrt_ρ₀]
  have hM_cont : ContinuousOn (fun r : ℝ => ∑' n : ℕ, (mNat n : ℝ) * r ^ n) (Set.Icc 0 r_mid) := by
    have hdom := hM_sum r_mid (by linarith [ρ₀_pos]) hmid_lt_sqrt
    refine continuousOn_tsum (u := fun n => (mNat n : ℝ) * r_mid ^ n)
      (fun n => (continuous_const.mul (continuous_pow n)).continuousOn) hdom ?_
    intro n r hr
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hr.1]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 n) (by positivity)
  have hΦ_cont : ContinuousOn (fun r : ℝ => 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n))
      (Set.Icc 0 r_mid) :=
    continuousOn_const.mul (continuousOn_id.add hM_cont)
  -- Take `r → ρ₀⁻` to obtain `4 * (ρ₀ + M(ρ₀)) ≤ 1`.
  have hle : 4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) ≤ 1 := by
    have hseq : Tendsto (fun k : ℕ => ρ₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 ρ₀) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact h.congr fun k => by dsimp [Function.comp]; push_cast; ring_nf
      have h1 := (tendsto_const_nhds (x := ρ₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
      simpa using h1
    have hmem : ∀ k : ℕ, ρ₀ * (1 - 1 / ((k : ℝ) + 2)) ∈ Set.Icc 0 r_mid := by
      intro k
      have hk : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      have hk0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      constructor
      · exact mul_nonneg ρ₀_pos.le (by linarith)
      · have : ρ₀ * (1 - 1 / ((k : ℝ) + 2)) ≤ ρ₀ := by nlinarith [ρ₀_pos]
        linarith
    have hlim := (hΦ_cont.continuousWithinAt ⟨ρ₀_pos.le, hρ_lt_mid.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq (Eventually.of_forall hmem))
    refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hk0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact hle_below _ (hmem k).1 (by nlinarith [ρ₀_pos])
  -- Show `4 * (ρ₀ + M(ρ₀)) ≥ 1` by contradiction: if `< 1`, `G(r)` converges for some `r > ρ₀`.
  by_contra hne
  have hlt : 4 * (ρ₀ + ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n) < 1 := lt_of_le_of_ne hle hne
  have hnhds : ∀ᶠ r in 𝓝[Set.Icc 0 r_mid] ρ₀,
      4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) < 1 :=
    (hΦ_cont.continuousWithinAt ⟨ρ₀_pos.le, hρ_lt_mid.le⟩).eventually (Iio_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  set r : ℝ := min r_mid (ρ₀ + ε / 2)
  have hr_gt : ρ₀ < r := lt_min hρ_lt_mid (by linarith)
  have hr_mem : r ∈ Set.Icc 0 r_mid := ⟨by linarith [ρ₀_pos], min_le_left _ _⟩
  have hr_dist : r ∈ Metric.ball ρ₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hr_gt)]
    have : r ≤ ρ₀ + ε / 2 := min_le_right _ _
    linarith
  have hr_lt1 : 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) < 1 := hball ⟨hr_dist, hr_mem⟩
  have hr0 : 0 ≤ r := hr_mem.1
  have hM_s := hM_sum r hr0 (lt_of_le_of_lt hr_mem.2 hmid_lt_sqrt)
  -- Partial sums of `G(r)` are bounded by `1/2`, contradicting `not_summable_gNat_of_gt`.
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * r ^ n) ≤ 1 / 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      by_cases hN : N = 0
      · subst hN; simp [gNat_zero]
      by_cases hN1 : N = 1
      · subst hN1; rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add]
        have hM_nn : 0 ≤ ∑' n : ℕ, (mNat n : ℝ) * r ^ n := tsum_nonneg fun _ => by positivity
        linarith
      have hsplit :
          (∑ n ∈ Finset.range (N + 1), (gNat n : ℝ) * r ^ n) =
          r +
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n, ((gNat k : ℝ) * r ^ k) *
            ((gNat (n - k) : ℝ) * r ^ (n - k)))) +
          (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) := by
        have hrange : Finset.range (N + 1) = {0, 1} ∪ Finset.Icc 2 N := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_Icc]; omega
        have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 N) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rw [Finset.mem_Icc] at hx2; omega
        rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
        simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
          zero_add]
        rw [add_assoc, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        have hrec := gNat_rec hn'.1
        have hcast : (gNat n : ℝ) =
            (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ)) + (mNat n : ℝ) := by
          exact_mod_cast hrec
        rw [hcast, add_mul]
        congr 1
        rw [Finset.sum_mul]
        have hsub : (∑ k ∈ Finset.range (n + 1), (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n) =
            ∑ k ∈ Finset.Ico 1 n, (gNat k : ℝ) * (gNat (n - k) : ℝ) * r ^ n := by
          symm
          apply Finset.sum_subset
          · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
          · intro k hk hnot
            rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
            by_cases hk0 : k = 0
            · subst hk0; simp [gNat_zero]
            · have hkn : k = n := by omega
              subst hkn; simp [gNat_zero]
        rw [hsub]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        rw [show r ^ n = r ^ k * r ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        ring
      have hadd_le :
          (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
            ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) ≤
          (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 := by
        let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
        have hlhs :
            (∑ n ∈ Finset.Icc 2 N, (∑ k ∈ Finset.Ico 1 n,
              ((gNat k : ℝ) * r ^ k) * ((gNat (n - k) : ℝ) * r ^ (n - k)))) =
            ∑ p ∈ (Finset.Icc 2 N).biUnion (fun n => (Finset.Ico 1 n).image fun k => (k, n - k)),
              f p := by
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_image]
            intro a _ b _ hab; exact congrArg Prod.fst hab
          · intro n₁ _ n₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hp2
            rw [Finset.mem_Ico] at hk₁ hk₂
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            dsimp at h1 h2
            omega
        rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp'
          rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hk
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro _ _ _; dsimp [f]; positivity
      have hM_le : (∑ n ∈ Finset.Icc 2 N, (mNat n : ℝ) * r ^ n) ≤
          ∑' n : ℕ, (mNat n : ℝ) * r ^ n :=
        hM_s.sum_le_tsum _ (fun _ _ => by positivity)
      have hS_sq : (∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a) ^ 2 ≤ 1 / 4 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.range N, (gNat a : ℝ) * r ^ a :=
          Finset.sum_nonneg fun _ _ => by positivity
        have := pow_le_pow_left₀ hnn ih 2
        linarith
      rw [hsplit]; linarith
  have hsum_r : Summable fun n : ℕ => (gNat n : ℝ) * r ^ n :=
    summable_of_sum_range_le (fun _ => by positivity) hpart
  exact not_summable_gNat_of_gt hr_gt hsum_r

lemma ρ₀_lt_quarter : ρ₀ < 1 / 4 := by
  have hρ := ρ₀_pos
  have hM_s : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
    simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hM4 : (mNat 4 : ℝ) * ρ₀ ^ 4 ≤ ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n :=
    hM_s.le_tsum 4 (fun _ _ => by positivity)
  rw [mNat_four, Nat.cast_one, one_mul] at hM4
  have hpos4 : 0 < ρ₀ ^ 4 := pow_pos ρ₀_pos 4
  linarith [eq_four_mul_ρ₀_add_M]

lemma sum_gNat_at_ρ₀_le : ∀ N : ℕ, (∑ n ∈ Finset.range N, (gNat n : ℝ) * ρ₀ ^ n) ≤ 1 / 2 := by
  intro N
  have hlim : Tendsto (fun k : ℕ =>
      ∑ n ∈ Finset.range N, (gNat n : ℝ) * (ρ₀ * (1 - 1 / ((k : ℝ) + 2))) ^ n) atTop
      (𝓝 (∑ n ∈ Finset.range N, (gNat n : ℝ) * ρ₀ ^ n)) := by
    have h0 : Tendsto (fun k : ℕ => ρ₀ * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 ρ₀) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact h.congr fun k => by dsimp [Function.comp]; push_cast; ring_nf
      have h2 := (tendsto_const_nhds (x := ρ₀)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      simpa using h2
    exact tendsto_finsetSum _ fun n _ => tendsto_const_nhds.mul (h0.pow n)
  refine le_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  set r : ℝ := ρ₀ * (1 - 1 / ((k : ℝ) + 2))
  have hr0 : 0 ≤ r := by
    dsimp [r]; apply mul_nonneg ρ₀_pos.le
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    linarith
  have hr_lt : r < ρ₀ := by
    dsimp [r]; have : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    nlinarith [ρ₀_pos]
  have hM_s : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
    simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hM_sr : Summable fun n : ℕ => (mNat n : ℝ) * r ^ n := by
    simpa using summable_poly_mNat 0 hr0 (lt_trans hr_lt ρ₀_lt_sqrt_ρ₀)
  have h4 : 4 * (r + ∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ 1 := by
    have hM_le : (∑' n : ℕ, (mNat n : ℝ) * r ^ n) ≤ ∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n :=
      hM_sr.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0 hr_lt.le n) (by positivity)) hM_s
    linarith [eq_four_mul_ρ₀_add_M]
  -- Induction on `M ≤ N` gives `∑_{n < M} g_n r^n ≤ 1/2`.
  suffices ∀ M : ℕ, (∑ n ∈ Finset.range M, (gNat n : ℝ) * r ^ n) ≤ 1 / 2 from this N
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp [gNat_zero]
    by_cases hM1 : M = 1
    · subst hM1; rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      have : 0 ≤ ∑' n : ℕ, (mNat n : ℝ) * r ^ n := tsum_nonneg fun _ => by positivity
      linarith
    have hsplit :
        (∑ n ∈ Finset.range (M + 1), (gNat n : ℝ) * r ^ n) =
        r +
        (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n, ((gNat j : ℝ) * r ^ j) *
          ((gNat (n - j) : ℝ) * r ^ (n - j)))) +
        (∑ n ∈ Finset.Icc 2 M, (mNat n : ℝ) * r ^ n) := by
      have hrange : Finset.range (M + 1) = {0, 1} ∪ Finset.Icc 2 M := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Icc]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 M) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rw [Finset.mem_Icc] at hx2; omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
        zero_add]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hrec := gNat_rec hn'.1
      have hcast : (gNat n : ℝ) =
          (∑ j ∈ Finset.range (n + 1), (gNat j : ℝ) * (gNat (n - j) : ℝ)) + (mNat n : ℝ) := by
        exact_mod_cast hrec
      rw [hcast, add_mul]
      congr 1
      rw [Finset.sum_mul]
      have hsub : (∑ j ∈ Finset.range (n + 1), (gNat j : ℝ) * (gNat (n - j) : ℝ) * r ^ n) =
          ∑ j ∈ Finset.Ico 1 n, (gNat j : ℝ) * (gNat (n - j) : ℝ) * r ^ n := by
        symm
        apply Finset.sum_subset
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j hj hnot
          rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
          by_cases hj0 : j = 0
          · subst hj0; simp [gNat_zero]
          · have hjn : j = n := by omega
            subst hjn; simp [gNat_zero]
      rw [hsub]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_Ico.mp hj
      rw [show r ^ n = r ^ j * r ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    have hadd_le :
        (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n,
          ((gNat j : ℝ) * r ^ j) * ((gNat (n - j) : ℝ) * r ^ (n - j)))) ≤
        (∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a) ^ 2 := by
      let f : ℕ × ℕ → ℝ := fun p => ((gNat p.1 : ℝ) * r ^ p.1) * ((gNat p.2 : ℝ) * r ^ p.2)
      have hlhs :
          (∑ n ∈ Finset.Icc 2 M, (∑ j ∈ Finset.Ico 1 n,
            ((gNat j : ℝ) * r ^ j) * ((gNat (n - j) : ℝ) * r ^ (n - j)))) =
          ∑ p ∈ (Finset.Icc 2 M).biUnion (fun n => (Finset.Ico 1 n).image fun j => (j, n - j)),
            f p := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_image]
          intro a _ b _ hab; exact congrArg Prod.fst hab
        · intro n₁ _ n₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hp2
          rw [Finset.mem_Ico] at hj₁ hj₂
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp at h1 h2
          omega
      rw [hlhs, sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n, hn, hp'⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
        rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico] at hj
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro _ _ _; dsimp [f]; positivity
    have hM_le : (∑ n ∈ Finset.Icc 2 M, (mNat n : ℝ) * r ^ n) ≤
        ∑' n : ℕ, (mNat n : ℝ) * r ^ n :=
      hM_sr.sum_le_tsum _ (fun _ _ => by positivity)
    have hS_sq : (∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a) ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ ∑ a ∈ Finset.range M, (gNat a : ℝ) * r ^ a :=
        Finset.sum_nonneg fun _ _ => by positivity
      have := pow_le_pow_left₀ hnn ih 2
      linarith
    rw [hsplit]; linarith

lemma summable_gNat_at_ρ₀ : Summable fun n : ℕ => (gNat n : ℝ) * ρ₀ ^ n :=
  have hρ := ρ₀_pos
  summable_of_sum_range_le (fun _ => by positivity) sum_gNat_at_ρ₀_le

lemma tsum_gNat_at_ρ₀_le : (∑' n : ℕ, (gNat n : ℝ) * ρ₀ ^ n) ≤ 1 / 2 :=
  summable_gNat_at_ρ₀.tsum_le_of_sum_range_le sum_gNat_at_ρ₀_le

lemma tsum_gNat_tail_at_ρ₀_le : (∑' n : ℕ, (gNat (n + 2) : ℝ) * ρ₀ ^ (n + 2)) ≤ 27 / 100 := by
  have hsum := summable_gNat_at_ρ₀
  have hsplit := hsum.tsum_eq_zero_add
  have hsplit2 := ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add
  have htot := tsum_gNat_at_ρ₀_le
  rw [hsplit, hsplit2] at htot
  simp only [gNat_zero, Nat.cast_zero, zero_mul, gNat_one, Nat.cast_one, pow_one, one_mul,
    zero_add] at htot
  have hshift : (∑' n : ℕ, (gNat (n + 2) : ℝ) * ρ₀ ^ (n + 2)) =
      ∑' n : ℕ, (gNat (n + 1 + 1) : ℝ) * ρ₀ ^ (n + 1 + 1) := rfl
  rw [hshift]
  linarith [ρ₀_ge]

/- ### Section 3: Complex root `w(θ)` via contraction mapping and quadratic Taylor expansion -/

def w₀ : ℝ := -Real.log ρ₀
def r₁ : ℝ := (21 / 20 : ℝ) * ρ₀
def r₂ : ℝ := (11 / 10 : ℝ) * ρ₀

lemma r₁_pos : 0 < r₁ := mul_pos (by norm_num) ρ₀_pos
lemma r₂_pos : 0 < r₂ := mul_pos (by norm_num) ρ₀_pos

lemma r₂_lt_sqrt_ρ₀ : r₂ < Real.sqrt ρ₀ := by
  rw [Real.lt_sqrt r₂_pos.le]
  unfold r₂
  nlinarith [ρ₀_pos, ρ₀_lt_quarter]

lemma r₁_lt_r₂ : r₁ < r₂ := by unfold r₁ r₂; linarith [ρ₀_pos]

lemma r₁_lt_sqrt_ρ₀ : r₁ < Real.sqrt ρ₀ := lt_trans r₁_lt_r₂ r₂_lt_sqrt_ρ₀

lemma exp_neg_w₀ : Real.exp (-w₀) = ρ₀ := by
  unfold w₀; rw [neg_neg, Real.exp_log ρ₀_pos]

lemma cexp_neg_w₀ : Complex.exp (-(w₀ : ℂ)) = (ρ₀ : ℂ) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, exp_neg_w₀]

/-- Real parameters `AVal`, `BVal`, `μVal`, `CVal`, `σSqVal`, `σVal` for the mean and CLT. -/
def AVal : ℝ := 4 * (ρ₀ + ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n)
def BVal : ℝ := 4 * (ρ₀ + ∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n)
def μVal : ℝ := BVal / AVal
def CVal : ℝ :=
  4 * ((1 - μVal) ^ 2 * ρ₀ +
    ∑' n : ℕ, (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n)
def σSqVal : ℝ := CVal / AVal
def σVal : ℝ := Real.sqrt σSqVal

lemma summable_mlNat_at_r {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Real.sqrt ρ₀) :
    Summable fun n : ℕ => (mlNat n : ℝ) * r ^ n := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_poly_mNat 1 hr0 hr)
  have h := mlNat_le n
  have hcast : (mlNat n : ℝ) ≤ (n : ℝ) * (mNat n : ℝ) := by exact_mod_cast h
  simpa [pow_one] using mul_le_mul_of_nonneg_right hcast (by positivity)

lemma summable_var_terms :
    Summable fun n : ℕ =>
      (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
  have hρ := ρ₀_pos
  have hdom : Summable fun n : ℕ =>
      (1 + |μVal|) ^ 2 * ((n : ℝ) ^ 2 * (mNat n : ℝ) * ρ₀ ^ n) :=
    (summable_poly_mNat 2 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg ρ₀_pos.le _)) (fun n => ?_) hdom
  have hle : (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) ≤
      ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) * (mNat n : ℝ) := by
    calc
      ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2
        ≤ ∑ _p ∈ mulPairs n, ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hlp : ((leaves p.1 + leaves p.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast mulPairs_leaves_le hp
          have habs : |(leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal| ≤
              (1 + |μVal|) * (n : ℝ) := by
            calc
              |(leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal|
                ≤ |(leaves p.1 + leaves p.2 : ℝ)| + |(n : ℝ) * μVal| := abs_sub _ _
              _ = (leaves p.1 + leaves p.2 : ℝ) + (n : ℝ) * |μVal| := by
                rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              _ ≤ (n : ℝ) + (n : ℝ) * |μVal| := by push_cast at hlp; linarith
              _ = (1 + |μVal|) * (n : ℝ) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rw [sq_abs, mul_pow] at hsq
          exact hsq
      _ = ((mulPairs n).card : ℝ) * ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) := by simp
      _ = ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2) * (mNat n : ℝ) := by unfold mNat; ring
  calc
    (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n
      ≤ ((1 + |μVal|) ^ 2 * (n : ℝ) ^ 2 * (mNat n : ℝ)) * ρ₀ ^ n :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = (1 + |μVal|) ^ 2 * ((n : ℝ) ^ 2 * (mNat n : ℝ) * ρ₀ ^ n) := by ring

lemma AVal_pos : 0 < AVal := by
  unfold AVal
  have hρ := ρ₀_pos
  have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := tsum_nonneg fun _ => by positivity
  linarith [ρ₀_pos]

lemma BVal_pos : 0 < BVal := by
  unfold BVal
  have hρ := ρ₀_pos
  have hnn : 0 ≤ ∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n := tsum_nonneg fun _ => by positivity
  linarith [ρ₀_pos]

lemma μVal_pos : 0 < μVal := div_pos BVal_pos AVal_pos

lemma CVal_pos : 0 < CVal := by
  unfold CVal
  obtain ⟨p₀, hp₀, hlp₀⟩ := exists_mem_mulPairs_six
  have h6_gen : ∀ (k : ℕ) (S : Finset (Formula × Formula)) (p : Formula × Formula),
      k = 6 → S = mulPairs k → p ∈ S → leaves p.1 + leaves p.2 = 5 →
      (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 ≤
        ∑' n : ℕ, (∑ q ∈ mulPairs n, ((leaves q.1 + leaves q.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
    intro k S p hk hS hp hlp
    have hts := summable_var_terms.le_tsum k (fun _ _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg ρ₀_pos.le _))
    rw [← hS] at hts
    have h1 := Finset.single_le_sum
      (f := fun q : Formula × Formula => ((leaves q.1 + leaves q.2 : ℝ) - (k : ℝ) * μVal) ^ 2)
      (fun _ _ => sq_nonneg _) hp
    have hcast : (leaves p.1 : ℝ) + (leaves p.2 : ℝ) = 5 := by exact_mod_cast hlp
    have hkc : (k : ℝ) = 6 := by exact_mod_cast hk
    have hpow : ρ₀ ^ k = ρ₀ ^ 6 := by rw [hk]
    have h1' : (5 - 6 * μVal) ^ 2 = ((leaves p.1 + leaves p.2 : ℝ) - (k : ℝ) * μVal) ^ 2 := by
      rw [hcast, hkc]
    rw [← h1'] at h1
    rw [← hpow]
    exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg ρ₀_pos.le k)).trans hts
  have h6 := h6_gen 6 (mulPairs 6) p₀ rfl rfl hp₀ hlp₀
  have hpair : 0 < (1 - μVal) ^ 2 * ρ₀ + (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 := by
    by_cases hμ1 : μVal = 1
    · rw [hμ1]
      have : 0 < ρ₀ ^ 6 := pow_pos ρ₀_pos 6
      nlinarith
    · have hsq1 : 0 < (1 - μVal) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hμ1))
      have h1 : 0 < (1 - μVal) ^ 2 * ρ₀ := mul_pos hsq1 ρ₀_pos
      have h2 : 0 ≤ (5 - 6 * μVal) ^ 2 * ρ₀ ^ 6 := mul_nonneg (sq_nonneg _) (pow_nonneg ρ₀_pos.le 6)
      linarith
  linarith

lemma σSqVal_pos : 0 < σSqVal := div_pos CVal_pos AVal_pos
lemma σVal_pos : 0 < σVal := Real.sqrt_pos.mpr σSqVal_pos

/-- Elementary complex exponential Lipschitz and Taylor remainder bounds. -/
lemma norm_cexp_sub_cexp_le (u v : ℂ) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ * Real.exp (max u.re v.re) := by
  have hdiff : ∀ z ∈ segment ℝ v u, HasDerivAt Complex.exp (Complex.exp z) z :=
    fun z _ => Complex.hasDerivAt_exp z
  have hbound : ∀ z ∈ segment ℝ v u, ‖Complex.exp z‖ ≤ Real.exp (max u.re v.re) := by
    intro z hz
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    calc
      a * v.re + b * u.re ≤ a * max u.re v.re + b * max u.re v.re :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      _ = max u.re v.re := by rw [← add_mul, hab, one_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := segment ℝ v u) (f := Complex.exp) (f' := Complex.exp)
    (fun z hz => (hdiff z hz).hasDerivWithinAt) hbound (convex_segment v u)
    (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  simpa [mul_comm] using h

lemma norm_cexp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have h := norm_cexp_sub_cexp_le (Complex.I * (x : ℂ)) 0
  simp only [Complex.exp_zero, sub_zero, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Complex.zero_re, max_self, Real.exp_zero, mul_one,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

lemma norm_cexp_sub_quad_le (z : ℂ) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 * Real.exp ‖z‖ := by
  have hsum : HasSum (fun k : ℕ => z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) z
  have htail : HasSum (fun k : ℕ => z ^ (k + 3) / ((k + 3).factorial : ℂ))
      (Complex.exp z - (1 + z + z ^ 2 / 2)) := by
    have h1 := (hasSum_nat_add_iff' 3).mpr hsum
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1
    simpa [Nat.factorial, add_assoc] using h1
  have hnorm_sum : Summable fun k : ℕ => ‖z‖ ^ 3 * (‖z‖ ^ k / (k.factorial : ℝ)) := by
    exact (Real.summable_pow_div_factorial ‖z‖).mul_left (‖z‖ ^ 3)
  have htail_norm : Summable fun k : ℕ => ‖z ^ (k + 3) / ((k + 3).factorial : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hnorm_sum
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [pow_add, mul_comm (‖z‖ ^ k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)
  have h1 := norm_tsum_le_tsum_norm htail_norm
  rw [htail.tsum_eq] at h1
  calc
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖
      ≤ ∑' k : ℕ, ‖z ^ (k + 3) / ((k + 3).factorial : ℂ)‖ := h1
    _ ≤ ∑' k : ℕ, ‖z‖ ^ 3 * (‖z‖ ^ k / (k.factorial : ℝ)) := by
      refine htail_norm.tsum_le_tsum (fun k => ?_) hnorm_sum
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      rw [pow_add, mul_comm (‖z‖ ^ k), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)
    _ = ‖z‖ ^ 3 * Real.exp ‖z‖ := by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
      congr 1
      exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖z‖).tsum_eq

/-- Characteristic equation function `Φ(w, θ) = 4 (e^{i θ - w} + M(e^{-w}, e^{i θ})) - 1`. -/
def ΦFun (w : ℂ) (θ : ℝ) : ℂ :=
  4 * (Complex.exp (Complex.I * (θ : ℂ) - w) +
    ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w))) - 1

/-- Contraction operator `T_θ(w) = w + AVal⁻¹ * Φ(w, θ)`. -/
def TMap (θ : ℝ) (w : ℂ) : ℂ := w + ((AVal : ℂ)⁻¹) * ΦFun w θ

lemma norm_cexp_neg_le {w : ℂ} {η : ℝ} (hw : w ∈ Metric.closedBall (w₀ : ℂ) η)
    (hη : η ≤ 1 / 20) : Real.exp (-w.re) ≤ r₂ := by
  have hre : w₀ - η ≤ w.re := by
    have hdist : ‖w - (w₀ : ℂ)‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h1 : |w.re - w₀| ≤ η := by
      calc
        |w.re - w₀| = |(w - (w₀ : ℂ)).re| := by simp
        _ ≤ ‖w - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
        _ ≤ η := hdist
    linarith [(abs_le.mp h1).1]
  calc
    Real.exp (-w.re) ≤ Real.exp (-(w₀ - η)) := Real.exp_le_exp.mpr (by linarith)
    _ = ρ₀ * Real.exp η := by rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, exp_neg_w₀]
    _ ≤ ρ₀ * Real.exp (1 / 20) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hη) ρ₀_pos.le
    _ ≤ ρ₀ * (11 / 10 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ ρ₀_pos.le
      have h1 := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by norm_num)
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
      simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at h1
      norm_num at h1
      linarith [(abs_le.mp h1).2]
    _ = r₂ := by unfold r₂; ring

lemma summable_Φ_terms {w : ℂ} {η : ℝ} (θ : ℝ) (hw : w ∈ Metric.closedBall (w₀ : ℂ) η)
    (hη : η ≤ 1 / 20) :
    Summable fun n : ℕ =>
      ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w))‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using summable_poly_mNat 0 r₂_pos.le r₂_lt_sqrt_ρ₀)
  rw [norm_mul, Complex.norm_exp]
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]; simp
  have hre : (-((n : ℂ) * w)).re = (n : ℝ) * (-w.re) := by simp
  rw [hre, Real.exp_nat_mul]
  exact mul_le_mul (norm_mSeq_le hu n)
    (pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw hη) n)
    (by positivity) (by positivity)

lemma norm_cexp_neg_mul_linear_rem {n : ℕ} {w₁ w₂ : ℂ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 20)
    (hw₁ : w₁ ∈ Metric.closedBall (w₀ : ℂ) η) (hw₂ : w₂ ∈ Metric.closedBall (w₀ : ℂ) η) :
    ‖(Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
      (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)‖ ≤
    η * (n : ℝ) ^ 2 * r₂ ^ n * ‖w₁ - w₂‖ := by
  let f : ℂ → ℂ := fun z => Complex.exp (-((n : ℂ) * z)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * z
  let f' : ℂ → ℂ := fun z => -(n : ℂ) * (Complex.exp (-((n : ℂ) * z)) - (ρ₀ : ℂ) ^ n)
  have hderiv : ∀ z : ℂ, HasDerivAt f (f' z) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℂ => -((n : ℂ) * z)) (-(n : ℂ)) z := by
      simpa [neg_mul] using (hasDerivAt_id z).const_mul (-(n : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-((n : ℂ) * z)))
        (Complex.exp (-((n : ℂ) * z)) * -(n : ℂ)) z := h1.cexp
    have h3 : HasDerivAt (fun z : ℂ => (n : ℂ) * (ρ₀ : ℂ) ^ n * z) ((n : ℂ) * (ρ₀ : ℂ) ^ n) z := by
      simpa using (hasDerivAt_id z).const_mul ((n : ℂ) * (ρ₀ : ℂ) ^ n)
    have hsum_eq : Complex.exp (-((n : ℂ) * z)) * -(n : ℂ) + (n : ℂ) * (ρ₀ : ℂ) ^ n = f' z := by
      dsimp [f']; ring
    rw [← hsum_eq]
    exact h2.add h3
  have hbound : ∀ z ∈ Metric.closedBall (w₀ : ℂ) η, ‖f' z‖ ≤ η * (n : ℝ) ^ 2 * r₂ ^ n := by
    intro z hz
    dsimp [f']
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    have hρn : (ρ₀ : ℂ) ^ n = Complex.exp (-((n : ℂ) * (w₀ : ℂ))) := by
      rw [← cexp_neg_w₀, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hρn]
    have hlip := norm_cexp_sub_cexp_le (-((n : ℂ) * z)) (-((n : ℂ) * (w₀ : ℂ)))
    have hdist : ‖z - (w₀ : ℂ)‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hdiff : ‖-((n : ℂ) * z) - -((n : ℂ) * (w₀ : ℂ))‖ ≤ (n : ℝ) * η := by
      rw [show -((n : ℂ) * z) - -((n : ℂ) * (w₀ : ℂ)) = -(n : ℂ) * (z - (w₀ : ℂ)) by ring,
        norm_mul, norm_neg, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg n)
    have hexp_max : Real.exp (max (-((n : ℂ) * z)).re (-((n : ℂ) * (w₀ : ℂ))).re) ≤ r₂ ^ n := by
      have h1 : Real.exp (-((n : ℂ) * z)).re ≤ r₂ ^ n := by
        rw [show (-((n : ℂ) * z)).re = (n : ℝ) * (-z.re) by simp, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hz hη) n
      have h2 : Real.exp (-((n : ℂ) * (w₀ : ℂ))).re ≤ r₂ ^ n := by
        rw [show (-((n : ℂ) * (w₀ : ℂ))).re = (n : ℝ) * (-w₀) by simp,
          Real.exp_nat_mul, exp_neg_w₀]
        exact pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
      rcases le_total (-((n : ℂ) * z)).re (-((n : ℂ) * (w₀ : ℂ))).re with hle | hle
      · rwa [max_eq_right hle]
      · rwa [max_eq_left hle]
    calc
      (n : ℝ) * ‖Complex.exp (-((n : ℂ) * z)) - Complex.exp (-((n : ℂ) * (w₀ : ℂ)))‖
        ≤ (n : ℝ) * (((n : ℝ) * η) * r₂ ^ n) :=
          mul_le_mul_of_nonneg_left
            (hlip.trans (mul_le_mul hdiff hexp_max (Real.exp_nonneg _) (by positivity)))
            (Nat.cast_nonneg n)
      _ = η * (n : ℝ) ^ 2 * r₂ ^ n := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Metric.closedBall (w₀ : ℂ) η) (f := f) (f' := f')
    (fun z _ => (hderiv z).hasDerivWithinAt) hbound (convex_closedBall _ _) hw₂ hw₁
  simpa only [f, show (Complex.exp (-((n : ℂ) * w₁)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * w₁) -
      (Complex.exp (-((n : ℂ) * w₂)) + (n : ℂ) * (ρ₀ : ℂ) ^ n * w₂) =
      (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
        (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂) by ring] using hmv

lemma norm_mSeq_sub_mNat_le (θ : ℝ) (n : ℕ) :
    ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)‖ ≤ |θ| * (n : ℝ) * (mNat n : ℝ) := by
  rw [mSeq, ← mSeq_one_arg, mSeq, ← Finset.sum_sub_distrib]
  calc
    ‖∑ p ∈ mulPairs n, ((Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) -
        (1 : ℂ) ^ (leaves p.1 + leaves p.2))‖
      ≤ ∑ p ∈ mulPairs n, ‖(Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) - 1‖ := by
        simpa using norm_sum_le (mulPairs n) (fun p =>
          (Complex.exp (Complex.I * (θ : ℂ))) ^ (leaves p.1 + leaves p.2) - 1)
    _ ≤ ∑ _p ∈ mulPairs n, (|θ| * (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Complex.exp_nat_mul, show ((leaves p.1 + leaves p.2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) =
        Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) * θ : ℝ) by push_cast; ring]
      have h1 := norm_cexp_I_mul_sub_one_le (((leaves p.1 + leaves p.2 : ℕ) : ℝ) * θ)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h1
      have h2 : ((leaves p.1 + leaves p.2 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast mulPairs_leaves_le hp
      exact h1.trans (by rw [mul_comm |θ|]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg θ))
    _ = ((mulPairs n).card : ℝ) * (|θ| * (n : ℝ)) := by simp
    _ = |θ| * (n : ℝ) * (mNat n : ℝ) := by unfold mNat; ring

lemma ΦFun_at_zero : ΦFun (w₀ : ℂ) 0 = 0 := by
  unfold ΦFun
  have h1 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ) - (w₀ : ℂ)) = (ρ₀ : ℂ) := by
    simp [cexp_neg_w₀]
  have h2 : (∑' n : ℕ, mSeq (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) n *
      Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) = ((∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mSeq_one_arg]
    rw [show -((n : ℂ) * (w₀ : ℂ)) = (n : ℂ) * (-(w₀ : ℂ)) by ring,
      Complex.exp_nat_mul, cexp_neg_w₀]
    push_cast; rfl
  rw [h1, h2]
  have hreal : (4 : ℂ) * ((ρ₀ : ℂ) + ((∑' n : ℕ, (mNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ)) = (1 : ℂ) := by
    rw [← Complex.ofReal_add, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      eq_four_mul_ρ₀_add_M, Complex.ofReal_one]
  rw [hreal, sub_self]

/-- Existence of a uniform contraction radius `η₀` and angle threshold `δ₀` for `TMap`. -/
lemma exists_contraction_params :
    ∃ η₀ δ₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 20 ∧ 0 < δ₀ ∧
      (∀ θ : ℝ, |θ| ≤ δ₀ → ∀ w₁ w₂ : ℂ,
        w₁ ∈ Metric.closedBall (w₀ : ℂ) η₀ → w₂ ∈ Metric.closedBall (w₀ : ℂ) η₀ →
        ‖TMap θ w₁ - TMap θ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖) ∧
      (∀ θ : ℝ, |θ| ≤ δ₀ → ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ ≤ η₀ / 2) := by
  have hr2p := r₂_pos
  have hM2 := summable_poly_mNat 2 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM1 : Summable fun n : ℕ => (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := by
    simpa [pow_one] using summable_poly_mNat 1 r₂_pos.le r₂_lt_sqrt_ρ₀
  set S2 : ℝ := r₂ + ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n
  set S1 : ℝ := r₂ + ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n
  have hS2_pos : 0 < S2 := by
    dsimp [S2]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    linarith
  have hS1_pos : 0 < S1 := by
    dsimp [S1]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    linarith
  set η₀ : ℝ := min (1 / 20) (AVal / (16 * S2))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (div_pos AVal_pos (by positivity))
  have hη₀_le : η₀ ≤ 1 / 20 := min_le_left _ _
  set δ₀ : ℝ := min η₀ (η₀ * AVal / (8 * S1))
  have hδ₀_pos : 0 < δ₀ := lt_min hη₀_pos (div_pos (mul_pos hη₀_pos AVal_pos) (by positivity))
  refine ⟨η₀, δ₀, hη₀_pos, hη₀_le, hδ₀_pos, ?_, ?_⟩
  · intro θ hθ w₁ w₂ hw₁ hw₂
    have hθ_le_η : |θ| ≤ η₀ := hθ.trans (min_le_left _ _)
    have hs1 := (summable_Φ_terms θ hw₁ hη₀_le).of_norm
    have hs2 := (summable_Φ_terms θ hw₂ hη₀_le).of_norm
    have hA_sum : Summable fun n : ℕ => (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂) := by
      refine Summable.of_norm ?_
      have hdom := (summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀).mul_right ‖w₁ - w₂‖
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
      simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ρ₀_pos]
      exact le_of_eq (by ring)
    have hA_val : (AVal : ℂ) * (w₁ - w₂) =
        4 * ((ρ₀ : ℂ) * (w₁ - w₂) +
          ∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)) := by
      unfold AVal
      push_cast
      rw [mul_assoc, add_mul, tsum_mul_right]
    have hdiff_eq : TMap θ w₁ - TMap θ w₂ =
        (AVal : ℂ)⁻¹ * (4 * (
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
          ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
          ∑' n : ℕ, (
            (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))))) := by
      unfold TMap ΦFun
      have hA_ne : (AVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr AVal_pos.ne'
      have htsum_eq :
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) +
          (∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)) =
          ∑' n : ℕ, (
            (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))) := by
        rw [← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_add hA_sum]
        apply tsum_congr; intro n; ring
      have hexp1 : Complex.exp (Complex.I * (θ : ℂ) - w₁) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-w₁) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      have hexp2 : Complex.exp (Complex.I * (θ : ℂ) - w₂) =
          Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-w₂) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      calc
        w₁ + (AVal : ℂ)⁻¹ * (4 * (Complex.exp (Complex.I * (θ : ℂ) - w₁) +
            ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) - 1) -
          (w₂ + (AVal : ℂ)⁻¹ * (4 * (Complex.exp (Complex.I * (θ : ℂ) - w₂) +
            ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) - 1))
          = (AVal : ℂ)⁻¹ * ((AVal : ℂ) * (w₁ - w₂) +
              4 * ((Complex.exp (Complex.I * (θ : ℂ) - w₁) - Complex.exp (Complex.I * (θ : ℂ) - w₂)) +
              ((∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
               (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂)))))) := by
            field_simp; ring
        _ = (AVal : ℂ)⁻¹ * (4 * (
              (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
              ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
              ((∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₁))) -
               (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * w₂))) +
               ∑' n : ℕ, (n : ℂ) * (mNat n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))) := by
            rw [hA_val, hexp1, hexp2]; ring
        _ = _ := by rw [htsum_eq]
    rw [hdiff_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos,
      norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    -- Bound each piece by `S2 * (η₀ + |θ|) * ‖w₁ - w₂‖`.
    have h1 : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂))‖ ≤
        |θ| * r₂ * ‖w₁ - w₂‖ := by
      rw [norm_mul]
      have ha := norm_cexp_I_mul_sub_one_le θ
      have hb := norm_cexp_sub_cexp_le (-w₁) (-w₂)
      have hmax : Real.exp (max (-w₁).re (-w₂).re) ≤ r₂ := by
        rcases le_total (-w₁).re (-w₂).re with hle | hle
        · rw [max_eq_right hle]; simpa using norm_cexp_neg_le hw₂ hη₀_le
        · rw [max_eq_left hle]; simpa using norm_cexp_neg_le hw₁ hη₀_le
      have hsub : ‖-w₁ - -w₂‖ = ‖w₁ - w₂‖ := by rw [show -w₁ - -w₂ = -(w₁ - w₂) by ring, norm_neg]
      rw [hsub] at hb
      calc
        ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ * ‖Complex.exp (-w₁) - Complex.exp (-w₂)‖
          ≤ |θ| * (‖w₁ - w₂‖ * r₂) :=
            mul_le_mul ha (hb.trans (mul_le_mul_of_nonneg_left hmax (norm_nonneg _)))
              (norm_nonneg _) (abs_nonneg _)
        _ = |θ| * r₂ * ‖w₁ - w₂‖ := by ring
    have h2 : ‖(Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)‖ ≤
        η₀ * r₂ * ‖w₁ - w₂‖ := by
      have := norm_cexp_neg_mul_linear_rem (n := 1) hη₀_pos.le hη₀_le hw₁ hw₂
      simpa using this
    have hterm_le : ∀ n : ℕ,
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ ≤
        ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      have ha1 := norm_mSeq_sub_mNat_le θ n
      have ha2 : ‖Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))‖ ≤
          (n : ℝ) * ‖w₁ - w₂‖ * r₂ ^ n := by
        have hlip := norm_cexp_sub_cexp_le (-((n : ℂ) * w₁)) (-((n : ℂ) * w₂))
        have hsub : ‖-((n : ℂ) * w₁) - -((n : ℂ) * w₂)‖ = (n : ℝ) * ‖w₁ - w₂‖ := by
          rw [show -((n : ℂ) * w₁) - -((n : ℂ) * w₂) = -(n : ℂ) * (w₁ - w₂) by ring,
            norm_mul, norm_neg, Complex.norm_natCast]
        rw [hsub] at hlip
        have hmax : Real.exp (max (-((n : ℂ) * w₁)).re (-((n : ℂ) * w₂)).re) ≤ r₂ ^ n := by
          have hb1 : Real.exp (-((n : ℂ) * w₁)).re ≤ r₂ ^ n := by
            rw [show (-((n : ℂ) * w₁)).re = (n : ℝ) * (-w₁.re) by simp, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw₁ hη₀_le) n
          have hb2 : Real.exp (-((n : ℂ) * w₂)).re ≤ r₂ ^ n := by
            rw [show (-((n : ℂ) * w₂)).re = (n : ℝ) * (-w₂.re) by simp, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_nonneg _) (norm_cexp_neg_le hw₂ hη₀_le) n
          rcases le_total (-((n : ℂ) * w₁)).re (-((n : ℂ) * w₂)).re with hle | hle
          · rwa [max_eq_right hle]
          · rwa [max_eq_left hle]
        exact hlip.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
      have hb := norm_cexp_neg_mul_linear_rem (n := n) hη₀_pos.le hη₀_le hw₁ hw₂
      calc
        _ ≤ ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂)))‖ +
            ‖(mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ := norm_add_le _ _
        _ ≤ (|θ| * (n : ℝ) * (mNat n : ℝ)) * ((n : ℝ) * ‖w₁ - w₂‖ * r₂ ^ n) +
            (mNat n : ℝ) * (η₀ * (n : ℝ) ^ 2 * r₂ ^ n * ‖w₁ - w₂‖) := by
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          exact add_le_add (mul_le_mul ha1 ha2 (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
        _ = ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) := by ring
    have htsum_norm : Summable fun n : ℕ =>
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hM2.mul_left _)
    have h3 : ‖∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
          (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
        (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ ≤
        ((|θ| + η₀) * ‖w₁ - w₂‖) * ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
              (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂))‖ := norm_tsum_le_tsum_norm htsum_norm
        _ ≤ ∑' n : ℕ, ((|θ| + η₀) * ‖w₁ - w₂‖) * ((n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n) :=
          htsum_norm.tsum_le_tsum hterm_le (hM2.mul_left _)
        _ = _ := tsum_mul_left
    have htot : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂)) +
        ((Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)) +
        ∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
            (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
          (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
            (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ ≤
        (|θ| + η₀) * S2 * ‖w₁ - w₂‖ := by
      calc
        _ ≤ ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (Complex.exp (-w₁) - Complex.exp (-w₂))‖ +
            ‖(Complex.exp (-w₁) - Complex.exp (-w₂)) + (ρ₀ : ℂ) * (w₁ - w₂)‖ +
            ‖∑' n : ℕ, ((mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) *
                (Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
              (mNat n : ℂ) * ((Complex.exp (-((n : ℂ) * w₁)) - Complex.exp (-((n : ℂ) * w₂))) +
                (n : ℂ) * (ρ₀ : ℂ) ^ n * (w₁ - w₂)))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ |θ| * r₂ * ‖w₁ - w₂‖ + η₀ * r₂ * ‖w₁ - w₂‖ +
            ((|θ| + η₀) * ‖w₁ - w₂‖) * ∑' n : ℕ, (n : ℝ) ^ 2 * (mNat n : ℝ) * r₂ ^ n :=
          add_le_add (add_le_add h1 h2) h3
        _ = (|θ| + η₀) * S2 * ‖w₁ - w₂‖ := by dsimp [S2]; ring
    have hη_bound : 4 * (|θ| + η₀) * S2 ≤ (1 / 2 : ℝ) * AVal := by
      have hle_a : η₀ ≤ AVal / (16 * S2) := min_le_right _ _
      have hmul : 16 * S2 * η₀ ≤ AVal := by
        have := (le_div_iff₀ (show (0 : ℝ) < 16 * S2 by positivity)).mp hle_a
        linarith
      nlinarith
    have hAp := AVal_pos
    calc
      AVal⁻¹ * (4 * ‖_‖) ≤ AVal⁻¹ * (4 * ((|θ| + η₀) * S2 * ‖w₁ - w₂‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot (by norm_num)) (by positivity)
      _ = AVal⁻¹ * (4 * (|θ| + η₀) * S2) * ‖w₁ - w₂‖ := by ring
      _ ≤ AVal⁻¹ * ((1 / 2 : ℝ) * AVal) * ‖w₁ - w₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_bound (by positivity)) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by field_simp [AVal_pos.ne']
  · intro θ hθ
    have hθ_le : |θ| ≤ η₀ * AVal / (8 * S1) := hθ.trans (min_le_right _ _)
    have hsub : TMap θ (w₀ : ℂ) - (w₀ : ℂ) = (AVal : ℂ)⁻¹ * (ΦFun (w₀ : ℂ) θ - ΦFun (w₀ : ℂ) 0) := by
      unfold TMap; rw [ΦFun_at_zero]; ring
    rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos]
    have hsθ := (summable_Φ_terms θ (Metric.mem_closedBall_self hη₀_pos.le) hη₀_le).of_norm
    have hs0 := (summable_Φ_terms 0 (Metric.mem_closedBall_self hη₀_pos.le) hη₀_le).of_norm
    have hΦ_diff : ΦFun (w₀ : ℂ) θ - ΦFun (w₀ : ℂ) 0 =
        4 * ((Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) +
          ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n) := by
      unfold ΦFun
      have hts : (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) -
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) n * Complex.exp (-((n : ℂ) * (w₀ : ℂ)))) =
          ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n := by
        rw [← hsθ.tsum_sub hs0]
        apply tsum_congr
        intro n
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mSeq_one_arg]
        rw [show -((n : ℂ) * (w₀ : ℂ)) = (n : ℂ) * (-(w₀ : ℂ)) by ring,
          Complex.exp_nat_mul, cexp_neg_w₀]
        ring
      have h1 : Complex.exp (Complex.I * (θ : ℂ) - (w₀ : ℂ)) - Complex.exp (Complex.I * ((0 : ℝ) : ℂ) - (w₀ : ℂ)) =
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) := by
        rw [sub_eq_add_neg (Complex.I * (θ : ℂ)) (w₀ : ℂ), Complex.exp_add, cexp_neg_w₀]
        simp [cexp_neg_w₀]; ring
      linear_combination (4 : ℂ) * h1 + (4 : ℂ) * hts
    rw [hΦ_diff, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hterm : ∀ n : ℕ,
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      have h1 := norm_mSeq_sub_mNat_le θ n
      have h2 : ρ₀ ^ n ≤ r₂ ^ n := pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
      calc
        ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)‖ * ρ₀ ^ n
          ≤ (|θ| * (n : ℝ) * (mNat n : ℝ)) * r₂ ^ n :=
            mul_le_mul h1 h2 (pow_nonneg ρ₀_pos.le n) (by positivity)
        _ = |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) := by ring
    have htnorm : Summable fun n : ℕ =>
        ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hM1.mul_left _)
    have hsum_le : ‖∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖(mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ :=
          norm_tsum_le_tsum_norm htnorm
        _ ≤ ∑' n : ℕ, |θ| * ((n : ℝ) * (mNat n : ℝ) * r₂ ^ n) :=
          htnorm.tsum_le_tsum hterm (hM1.mul_left _)
        _ = _ := tsum_mul_left
    have hfirst : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ)‖ ≤ |θ| * r₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      exact mul_le_mul (norm_cexp_I_mul_sub_one_le θ) (by unfold r₂; linarith [ρ₀_pos])
        ρ₀_pos.le (abs_nonneg _)
    have hinner : ‖(Complex.exp (Complex.I * (θ : ℂ)) - 1) * (ρ₀ : ℂ) +
        ∑' n : ℕ, (mSeq (Complex.exp (Complex.I * (θ : ℂ))) n - (mNat n : ℂ)) * (ρ₀ : ℂ) ^ n‖ ≤
        |θ| * S1 := by
      calc
        _ ≤ |θ| * r₂ + |θ| * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * r₂ ^ n :=
          (norm_add_le _ _).trans (add_le_add hfirst hsum_le)
        _ = |θ| * S1 := by dsimp [S1]; ring
    have hθ_bound : 4 * |θ| * S1 ≤ η₀ * AVal / 2 := by
      have := (le_div_iff₀ (show (0 : ℝ) < 8 * S1 by positivity)).mp hθ_le
      linarith
    have hAp := AVal_pos
    calc
      AVal⁻¹ * (4 * ‖_‖) ≤ AVal⁻¹ * (4 * (|θ| * S1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner (by norm_num)) (by positivity)
      _ = AVal⁻¹ * (4 * |θ| * S1) := by ring
      _ ≤ AVal⁻¹ * (η₀ * AVal / 2) := mul_le_mul_of_nonneg_left hθ_bound (by positivity)
      _ = η₀ / 2 := by field_simp [AVal_pos.ne']

/-- The fixed contraction parameters and the unique complex root `wRoot θ`. -/
def η₀ : ℝ := exists_contraction_params.choose
def δ₀ : ℝ := exists_contraction_params.choose_spec.choose

lemma η₀_pos : 0 < η₀ := exists_contraction_params.choose_spec.choose_spec.1
lemma η₀_le : η₀ ≤ 1 / 20 := exists_contraction_params.choose_spec.choose_spec.2.1
lemma δ₀_pos : 0 < δ₀ := exists_contraction_params.choose_spec.choose_spec.2.2.1

lemma TMap_lip {θ : ℝ} (hθ : |θ| ≤ δ₀) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ Metric.closedBall (w₀ : ℂ) η₀) (hw₂ : w₂ ∈ Metric.closedBall (w₀ : ℂ) η₀) :
    ‖TMap θ w₁ - TMap θ w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ :=
  exists_contraction_params.choose_spec.choose_spec.2.2.2.1 θ hθ w₁ w₂ hw₁ hw₂

lemma TMap_center_le {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ ≤ η₀ / 2 :=
  exists_contraction_params.choose_spec.choose_spec.2.2.2.2 θ hθ

lemma TMap_mapsTo {θ : ℝ} (hθ : |θ| ≤ δ₀) {w : ℂ}
    (hw : w ∈ Metric.closedBall (w₀ : ℂ) η₀) :
    TMap θ w ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
  calc
    ‖TMap θ w - (w₀ : ℂ)‖ = ‖(TMap θ w - TMap θ (w₀ : ℂ)) + (TMap θ (w₀ : ℂ) - (w₀ : ℂ))‖ := by
      congr 1; ring
    _ ≤ ‖TMap θ w - TMap θ (w₀ : ℂ)‖ + ‖TMap θ (w₀ : ℂ) - (w₀ : ℂ)‖ := norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖w - (w₀ : ℂ)‖ + η₀ / 2 :=
      add_le_add (TMap_lip hθ (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
        (Metric.mem_closedBall_self η₀_pos.le)) (TMap_center_le hθ)
    _ ≤ (1 / 2 : ℝ) * η₀ + η₀ / 2 := by linarith
    _ = η₀ := by ring

def TMapBall (θ : ℝ) (hθ : |θ| ≤ δ₀) :
    Metric.closedBall (w₀ : ℂ) η₀ → Metric.closedBall (w₀ : ℂ) η₀ :=
  fun w => ⟨TMap θ w.1, TMap_mapsTo hθ w.2⟩

lemma TMapBall_contracting {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    ContractingWith (1 / 2 : NNReal) (TMapBall θ hθ) := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa [TMapBall, Subtype.dist_eq, dist_eq_norm] using TMap_lip hθ x.2 y.2

def wRoot (θ : ℝ) : ℂ :=
  if hθ : |θ| ≤ δ₀ then
    haveI : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    haveI : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    ((TMapBall_contracting hθ).fixedPoint (TMapBall θ hθ)).1
  else (w₀ : ℂ)

lemma wRoot_mem {θ : ℝ} (hθ : |θ| ≤ δ₀) : wRoot θ ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
  unfold wRoot
  rw [dif_pos hθ]
  exact Subtype.coe_prop _

lemma ΦFun_wRoot {θ : ℝ} (hθ : |θ| ≤ δ₀) : ΦFun (wRoot θ) θ = 0 := by
  have hfix : TMap θ (wRoot θ) = wRoot θ := by
    unfold wRoot
    rw [dif_pos hθ]
    have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    exact congrArg Subtype.val ((TMapBall_contracting hθ).fixedPoint_isFixedPt)
  unfold TMap at hfix
  have hA : (AVal : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr AVal_pos.ne')
  have h0 : (AVal : ℂ)⁻¹ * ΦFun (wRoot θ) θ = 0 := by linear_combination hfix
  exact (mul_eq_zero.mp h0).resolve_left hA

lemma wRoot_zero : wRoot 0 = (w₀ : ℂ) := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hfix : TMap 0 (w₀ : ℂ) = (w₀ : ℂ) := by unfold TMap; rw [ΦFun_at_zero]; ring
  unfold wRoot
  rw [dif_pos h0]
  have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
  have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
    Metric.isClosed_closedBall.completeSpace_coe
  have huniq := (TMapBall_contracting h0).fixedPoint_unique
    (x := ⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩) (by
      show TMapBall 0 h0 ⟨(w₀ : ℂ), _⟩ = ⟨(w₀ : ℂ), _⟩
      exact Subtype.ext hfix)
  exact (congrArg Subtype.val huniq).symm

/-- Quadratic Taylor approximation `wApprox θ = w₀ + I * μVal * θ - (σSqVal / 2) * θ^2`. -/
def wApprox (θ : ℝ) : ℂ :=
  (w₀ : ℂ) + Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2

lemma wRoot_taylor_cubic :
    ∃ δ₁ K₃ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧ 0 ≤ K₃ ∧
      ∀ θ : ℝ, |θ| ≤ δ₁ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3 := by
  have hρ := ρ₀_pos
  have hr2p := r₂_pos
  have hAp := AVal_pos
  have hμp := μVal_pos
  have hσp := σSqVal_pos
  set M_c : ℝ := 1 + μVal + σSqVal / 2
  have hMc_pos : 0 < M_c := by dsimp [M_c]; linarith
  set δ₁ : ℝ := min δ₀ (min 1 (min (η₀ / (2 * M_c)) (1 / (20 * M_c))))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min δ₀_pos (lt_min zero_lt_one (lt_min ?_ ?_))
    · exact div_pos η₀_pos (by positivity)
    · exact div_pos zero_lt_one (by positivity)
  have hδ₁_le : δ₁ ≤ δ₀ := min_le_left _ _
  have hM3 := summable_poly_mNat 3 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM2 := summable_poly_mNat 2 r₂_pos.le r₂_lt_sqrt_ρ₀
  set E_c : ℝ := M_c ^ 3 + (1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2
  have hEc_nn : 0 ≤ E_c := by dsimp [E_c]; positivity
  set K₃ : ℝ := 8 * AVal⁻¹ * E_c * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)
  have hK3_nn : 0 ≤ K₃ := by
    dsimp [K₃]
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n := tsum_nonneg fun _ => by positivity
    positivity
  refine ⟨δ₁, K₃, hδ₁_pos, hδ₁_le, hK3_nn, ?_⟩
  intro θ hθ
  have hθ_δ₀ : |θ| ≤ δ₀ := hθ.trans hδ₁_le
  have hθ_1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ_η : |θ| ≤ η₀ / (2 * M_c) :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ_20 : |θ| ≤ 1 / (20 * M_c) :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have happrox_mem : wApprox θ ∈ Metric.closedBall (w₀ : ℂ) η₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : wApprox θ - (w₀ : ℂ) =
        Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hsub]
    calc
      ‖Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖
        ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
          norm_sub_le _ _
      _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
      _ ≤ M_c * |θ| := by
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        dsimp [M_c]; nlinarith [abs_nonneg θ, σSqVal_pos]
      _ ≤ η₀ := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * M_c by positivity)).mp hθ_η
        linarith [η₀_pos]
  -- By the contraction property, `‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖`.
  have hcontr : ‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := by
    have : Nonempty (Metric.closedBall (w₀ : ℂ) η₀) := ⟨⟨(w₀ : ℂ), Metric.mem_closedBall_self η₀_pos.le⟩⟩
    have : CompleteSpace (Metric.closedBall (w₀ : ℂ) η₀) :=
      Metric.isClosed_closedBall.completeSpace_coe
    have hdist := (TMapBall_contracting hθ_δ₀).dist_fixedPoint_le ⟨wApprox θ, happrox_mem⟩
    have h1 : ‖wRoot θ - wApprox θ‖ =
        dist (⟨wApprox θ, happrox_mem⟩ : Metric.closedBall (w₀ : ℂ) η₀)
          ((TMapBall_contracting hθ_δ₀).fixedPoint (TMapBall θ hθ_δ₀)) := by
      rw [Subtype.dist_eq, dist_comm, dist_eq_norm]
      unfold wRoot; rw [dif_pos hθ_δ₀]
    rw [h1]
    have h2 : dist (⟨wApprox θ, happrox_mem⟩ : Metric.closedBall (w₀ : ℂ) η₀)
        (TMapBall θ hθ_δ₀ ⟨wApprox θ, happrox_mem⟩) = AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      dsimp [TMapBall, TMap]
      rw [show wApprox θ - (wApprox θ + (AVal : ℂ)⁻¹ * ΦFun (wApprox θ) θ) =
        -((AVal : ℂ)⁻¹ * ΦFun (wApprox θ) θ) by ring, norm_neg, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos AVal_pos]
    rw [h2] at hdist
    have hden : (1 - ((1 / 2 : NNReal) : ℝ)) = 1 / 2 := by norm_num
    rw [hden] at hdist
    linarith
  -- Helper: bound the cubic remainder of `e^{I * k * θ - n * (wApprox θ - w₀)}`.
  have hrem_single : ∀ (n k : ℕ), k ≤ n →
      ‖Complex.exp (Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) -
        (1 + Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - ((k : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ *
        ρ₀ ^ n ≤ E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by
    intro n k hkn
    set a : ℝ := (k : ℝ) - (n : ℝ) * μVal
    set b : ℝ := (n : ℝ) * (σSqVal / 2)
    set z : ℂ := Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2
    have ha_le : |a| ≤ (1 + μVal) * (n : ℝ) := by
      dsimp [a]
      calc
        |(k : ℝ) - (n : ℝ) * μVal| ≤ |(k : ℝ)| + |(n : ℝ) * μVal| := abs_sub _ _
        _ = (k : ℝ) + (n : ℝ) * μVal := by
          rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_pos μVal_pos]
        _ ≤ (n : ℝ) + (n : ℝ) * μVal := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
        _ = (1 + μVal) * (n : ℝ) := by ring
    have hz_le : ‖z‖ ≤ M_c * (n : ℝ) * |θ| := by
      dsimp [z]
      calc
        ‖Complex.I * (a : ℂ) * (θ : ℂ) + (b : ℂ) * (θ : ℂ) ^ 2‖
          ≤ ‖Complex.I * (a : ℂ) * (θ : ℂ)‖ + ‖(b : ℂ) * (θ : ℂ) ^ 2‖ := norm_add_le _ _
        _ = |a| * |θ| + b * |θ| ^ 2 := by
          have hb_nn : 0 ≤ b := by dsimp [b]; positivity
          simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hb_nn]
        _ ≤ (1 + μVal) * (n : ℝ) * |θ| + (n : ℝ) * (σSqVal / 2) * |θ| := by
          have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
          have h1 : |a| * |θ| ≤ (1 + μVal) * (n : ℝ) * |θ| :=
            mul_le_mul_of_nonneg_right ha_le (abs_nonneg θ)
          have h2 : b * |θ| ^ 2 ≤ (n : ℝ) * (σSqVal / 2) * |θ| := by
            dsimp [b]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        _ = M_c * (n : ℝ) * |θ| := by dsimp [M_c]; ring
    have hsplit_z :
        (1 + z + z ^ 2 / 2) -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2) =
        Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4 := by
      dsimp [z, b]; push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((a : ℂ) ^ 2 * (θ : ℂ) ^ 2 / 2) * hI2
    have hpoly_le : ‖(1 + z + z ^ 2 / 2) -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤
        ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 := by
      rw [hsplit_z]
      have hb_nn : 0 ≤ b := by dsimp [b]; positivity
      have h43 : |θ| ^ 4 ≤ |θ| ^ 3 := by
        rw [show |θ| ^ 4 = |θ| ^ 3 * |θ| by ring]
        exact mul_le_of_le_one_right (by positivity) hθ_1
      calc
        ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3 + ((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖
          ≤ ‖Complex.I * (a : ℂ) * (b : ℂ) * (θ : ℂ) ^ 3‖ + ‖((b : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖ :=
            norm_add_le _ _
        _ = |a| * b * |θ| ^ 3 + (b ^ 2 / 2) * |θ| ^ 4 := by
          simp only [norm_mul, norm_pow, norm_div, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hb_nn, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ ((1 + μVal) * (n : ℝ)) * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 +
            (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 3 := by
          dsimp [b]
          have h1 : |a| * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 ≤
              ((1 + μVal) * (n : ℝ)) * ((n : ℝ) * (σSqVal / 2)) * |θ| ^ 3 := by
            gcongr
          have h2 : (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 4 ≤
              (((n : ℝ) * (σSqVal / 2)) ^ 2 / 2) * |θ| ^ 3 := by
            gcongr
          linarith
        _ = ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 := by ring
    have hexp_bound : Real.exp ‖z‖ * ρ₀ ^ n ≤ r₂ ^ n := by
      have h1 : ‖z‖ ≤ (n : ℝ) * (1 / 20 : ℝ) := by
        have := (le_div_iff₀ (show (0 : ℝ) < 20 * M_c by positivity)).mp hθ_20
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : Real.exp (1 / 20 : ℝ) ≤ 11 / 10 := by
        have hb := Real.exp_bound (x := (1 / 20 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
        simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at hb
        norm_num at hb
        linarith [(abs_le.mp hb).2]
      calc
        Real.exp ‖z‖ * ρ₀ ^ n ≤ Real.exp ((n : ℝ) * (1 / 20 : ℝ)) * ρ₀ ^ n :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (by positivity)
        _ = (Real.exp (1 / 20 : ℝ) * ρ₀) ^ n := by rw [Real.exp_nat_mul, mul_pow]
        _ ≤ ((11 / 10 : ℝ) * ρ₀) ^ n :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h2 ρ₀_pos.le) n
        _ = r₂ ^ n := rfl
    have htri : ‖Complex.exp z -
        (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ ≤
        ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ +
        ‖(1 + z + z ^ 2 / 2) -
          (1 + Complex.I * (a : ℂ) * (θ : ℂ) +
            ((((n : ℝ) * σSqVal - a ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub (Complex.exp z) (1 + z + z ^ 2 / 2) _
    have hz3 : ‖z‖ ^ 3 ≤ M_c ^ 3 * (n : ℝ) ^ 3 * |θ| ^ 3 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hz_le 3
      simpa [mul_pow] using this
    have hρ_le_r2 : ρ₀ ^ n ≤ r₂ ^ n :=
      pow_le_pow_left₀ ρ₀_pos.le (by unfold r₂; linarith [ρ₀_pos]) n
    have hn2_le_n3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      cases n with
      | zero => simp
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]
    calc
      ‖Complex.exp z - _‖ * ρ₀ ^ n
        ≤ (‖z‖ ^ 3 * Real.exp ‖z‖ +
            ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3) * ρ₀ ^ n := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact htri.trans (add_le_add (norm_cexp_sub_quad_le z) hpoly_le)
      _ = ‖z‖ ^ 3 * (Real.exp ‖z‖ * ρ₀ ^ n) +
          ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 * ρ₀ ^ n := by ring
      _ ≤ (M_c ^ 3 * (n : ℝ) ^ 3 * |θ| ^ 3) * r₂ ^ n +
          ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 3 * |θ| ^ 3 * r₂ ^ n := by
        apply add_le_add
        · exact mul_le_mul hz3 hexp_bound (by positivity) (by positivity)
        · have h1 : (n : ℝ) ^ 2 * ρ₀ ^ n ≤ (n : ℝ) ^ 3 * r₂ ^ n :=
            mul_le_mul hn2_le_n3 hρ_le_r2 (by positivity) (by positivity)
          have hcoef : 0 ≤ ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3 := by
            positivity
          calc
            ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 2 * |θ| ^ 3 * ρ₀ ^ n
              = (((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3) * ((n : ℝ) ^ 2 * ρ₀ ^ n) := by ring
            _ ≤ (((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * |θ| ^ 3) * ((n : ℝ) ^ 3 * r₂ ^ n) :=
                mul_le_mul_of_nonneg_left h1 hcoef
            _ = ((1 + μVal) * (σSqVal / 2) + (σSqVal / 2) ^ 2 / 2) * (n : ℝ) ^ 3 * |θ| ^ 3 * r₂ ^ n := by ring
      _ = E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by dsimp [E_c]; ring
  -- Now express `ΦFun (wApprox θ) θ` as 4 times the sum of those cubic remainders!
  have hΦ_bound : ‖ΦFun (wApprox θ) θ‖ ≤
      4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)) := by
    let rem (n k : ℕ) : ℂ :=
      (Complex.exp (Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) -
        (1 + Complex.I * ((k : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
          ((((n : ℝ) * σSqVal - ((k : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2)) *
        (ρ₀ : ℂ) ^ n
    have hrem_norm : ∀ (n k : ℕ), k ≤ n →
        ‖rem n k‖ ≤ E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n) := by
      intro n k hkn
      dsimp [rem]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
      exact hrem_single n k hkn
    have hΦ_eq : ΦFun (wApprox θ) θ =
        4 * (rem 1 1 + ∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) := by
      have hM0_ρ : Summable fun n : ℕ => (mNat n : ℝ) * ρ₀ ^ n := by
        simpa using summable_poly_mNat 0 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
      have hM1_ρ : Summable fun n : ℕ => (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := by
        simpa [pow_one] using summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
      let c0 (n : ℕ) : ℝ := (mNat n : ℝ) * ρ₀ ^ n
      let c1 (n : ℕ) : ℝ := ((mlNat n : ℝ) - (n : ℝ) * (mNat n : ℝ) * μVal) * ρ₀ ^ n
      let c2 (n : ℕ) : ℝ :=
        ((n : ℝ) * (mNat n : ℝ) * σSqVal -
          ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n
      have hs_exp := (summable_Φ_terms θ happrox_mem η₀_le).of_norm
      have hs_c0 : Summable fun n : ℕ => (c0 n : ℂ) := Complex.ofRealCLM.summable hM0_ρ
      have hs_c1_real : Summable c1 := by
        have h1 := summable_mlNat_at_r ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
        have h2 := hM1_ρ.mul_right μVal
        exact (h1.sub h2).congr fun n => by dsimp [c1]; ring
      have hs_c1 : Summable fun n : ℕ => Complex.I * (θ : ℂ) * (c1 n : ℂ) :=
        (Complex.ofRealCLM.summable hs_c1_real).mul_left _
      have hs_c2_real : Summable c2 := by
        have h1 := hM1_ρ.mul_right σSqVal
        have h2 := summable_var_terms
        exact (h1.sub h2).congr fun n => by dsimp [c2]; ring
      have hs_c2 : Summable fun n : ℕ => ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ) :=
        (Complex.ofRealCLM.summable hs_c2_real).mul_left _
      have hterm_id : ∀ n : ℕ,
          (∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) =
          mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ)) -
          (c0 n : ℂ) - Complex.I * (θ : ℂ) * (c1 n : ℂ) - ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ) := by
        intro n
        dsimp [rem, c0, c1, c2]
        rw [← Finset.sum_mul]
        have h1 : (∑ p ∈ mulPairs n,
            Complex.exp (Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) +
              (((n : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2)) * (ρ₀ : ℂ) ^ n =
            mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ)) := by
          unfold mSeq
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p _
          rw [← Complex.exp_nat_mul, ← cexp_neg_w₀, ← Complex.exp_nat_mul, ← Complex.exp_add,
            ← Complex.exp_add]
          congr 1
          unfold wApprox; push_cast; ring
        have h2 : (∑ p ∈ mulPairs n, (1 : ℂ)) = (mNat n : ℂ) := by simp [mNat]
        have h3 : (∑ p ∈ mulPairs n,
            Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ)) =
            Complex.I * (θ : ℂ) * ((mlNat n : ℂ) - (n : ℂ) * (mNat n : ℂ) * (μVal : ℂ)) := by
          have hml : (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℕ) : ℂ)) = (mlNat n : ℂ) := by
            unfold mlNat; push_cast; rfl
          have hterm3 : ∀ p : Formula × Formula,
              Complex.I * (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal : ℝ) * (θ : ℂ) =
              Complex.I * (θ : ℂ) * (((leaves p.1 + leaves p.2 : ℕ) : ℂ) - (n : ℂ) * (μVal : ℂ)) := by
            intro p; push_cast; ring
          rw [Finset.sum_congr rfl (fun p _ => hterm3 p), ← Finset.mul_sum,
            Finset.sum_sub_distrib, hml, Finset.sum_const, nsmul_eq_mul]
          unfold mNat; ring
        have h4 : (∑ p ∈ mulPairs n,
            ((((n : ℝ) * σSqVal - (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ) *
              (θ : ℂ) ^ 2) =
            ((θ : ℂ) ^ 2 / 2) *
              ((((n : ℝ) * (mNat n : ℝ) * σSqVal -
                ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) : ℝ) : ℂ) := by
          rw [← Finset.sum_mul]
          have hs4 : (∑ p ∈ mulPairs n,
              ((((n : ℝ) * σSqVal - (((leaves p.1 + leaves p.2 : ℕ) : ℝ) - (n : ℝ) * μVal) ^ 2) / 2 : ℝ) : ℂ)) =
              (((((n : ℝ) * (mNat n : ℝ) * σSqVal -
                ∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) / 2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sum]
            congr 1
            rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            unfold mNat; push_cast; ring
          rw [hs4, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sub_mul, add_mul, add_mul, h1, h2, h3, h4]
        simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]
        ring
      have hts_rem : (∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)) =
          (∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wApprox θ))) -
          (∑' n : ℕ, (c0 n : ℂ)) -
          (∑' n : ℕ, Complex.I * (θ : ℂ) * (c1 n : ℂ)) -
          (∑' n : ℕ, ((θ : ℂ) ^ 2 / 2) * (c2 n : ℂ)) := by
        rw [tsum_congr hterm_id,
          ((hs_exp.sub hs_c0).sub hs_c1).tsum_sub hs_c2,
          (hs_exp.sub hs_c0).tsum_sub hs_c1,
          hs_exp.tsum_sub hs_c0]
      have hrem1 : rem 1 1 =
          Complex.exp (Complex.I * (θ : ℂ) - wApprox θ) - (ρ₀ : ℂ) -
          Complex.I * (θ : ℂ) * ((((1 : ℝ) - μVal) * ρ₀ : ℝ) : ℂ) -
          ((θ : ℂ) ^ 2 / 2) * (((σSqVal - (1 - μVal) ^ 2) * ρ₀ : ℝ) : ℂ) := by
        dsimp [rem]
        simp only [Nat.cast_one]
        have hexp : Complex.exp (Complex.I * ((1 : ℝ) - (1 : ℝ) * μVal : ℝ) * (θ : ℂ) +
            (((1 : ℝ) * (σSqVal / 2) : ℝ) : ℂ) * (θ : ℂ) ^ 2) * (ρ₀ : ℂ) ^ 1 =
            Complex.exp (Complex.I * (θ : ℂ) - wApprox θ) := by
          rw [pow_one, ← cexp_neg_w₀, ← Complex.exp_add]
          congr 1; unfold wApprox; push_cast; ring
        rw [sub_mul, hexp]
        simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      -- Zero cancellations for `θ^0`, `θ^1`, `θ^2`:
      have hc0_zero : 4 * ((ρ₀ : ℂ) + ∑' n : ℕ, (c0 n : ℂ)) = 1 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add,
          show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
        dsimp [c0]
        rw [eq_four_mul_ρ₀_add_M, Complex.ofReal_one]
      have hc1_zero : ((((1 : ℝ) - μVal) * ρ₀ : ℝ) : ℂ) + ∑' n : ℕ, (c1 n : ℂ) = 0 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add, ← Complex.ofReal_zero]
        congr 1
        have h1 := summable_mlNat_at_r ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
        have h2 := hM1_ρ.mul_right μVal
        have heq : (∑' n : ℕ, c1 n) =
            (∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n) - μVal * ∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n := by
          rw [tsum_congr (fun n => by dsimp [c1]; ring : ∀ n, c1 n =
            (mlNat n : ℝ) * ρ₀ ^ n - (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n * μVal),
            h1.tsum_sub h2, tsum_mul_right, mul_comm]
        rw [heq]
        have hμ : μVal * AVal = BVal := div_mul_cancel₀ BVal AVal_pos.ne'
        unfold AVal BVal at hμ
        linarith
      have hc2_zero : (((σSqVal - (1 - μVal) ^ 2) * ρ₀ : ℝ) : ℂ) + ∑' n : ℕ, (c2 n : ℂ) = 0 := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_add, ← Complex.ofReal_zero]
        congr 1
        have h1 := hM1_ρ.mul_right σSqVal
        have h2 := summable_var_terms
        have heq : (∑' n : ℕ, c2 n) =
            σSqVal * (∑' n : ℕ, (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n) -
            ∑' n : ℕ, (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n := by
          rw [tsum_congr (fun n => by dsimp [c2]; ring : ∀ n, c2 n =
            (n : ℝ) * (mNat n : ℝ) * ρ₀ ^ n * σSqVal -
            (∑ p ∈ mulPairs n, ((leaves p.1 + leaves p.2 : ℝ) - (n : ℝ) * μVal) ^ 2) * ρ₀ ^ n),
            h1.tsum_sub h2, tsum_mul_right, mul_comm]
        rw [heq]
        have hσ : σSqVal * AVal = CVal := div_mul_cancel₀ CVal AVal_pos.ne'
        unfold AVal CVal at hσ
        linarith
      rw [hrem1, hts_rem, tsum_mul_left, tsum_mul_left]
      unfold ΦFun
      linear_combination hc0_zero + (4 : ℂ) * (Complex.I * (θ : ℂ)) * hc1_zero +
        (4 : ℂ) * ((θ : ℂ) ^ 2 / 2) * hc2_zero
    rw [hΦ_eq, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    have hrem1_le : ‖rem 1 1‖ ≤ E_c * |θ| ^ 3 * r₂ := by
      simpa using hrem_norm 1 1 le_rfl
    have hremn_le : ∀ n : ℕ, ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ ≤
        (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) := by
      intro n
      calc
        ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖
          ≤ ∑ p ∈ mulPairs n, ‖rem n (leaves p.1 + leaves p.2)‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ mulPairs n, (E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n)) :=
          Finset.sum_le_sum fun p hp => hrem_norm n _ (mulPairs_leaves_le hp)
        _ = ((mulPairs n).card : ℝ) * (E_c * |θ| ^ 3 * ((n : ℝ) ^ 3 * r₂ ^ n)) := by simp
        _ = (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) := by unfold mNat; ring
    have hts_norm : Summable fun n : ℕ => ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hremn_le (hM3.mul_left _)
    have hsum_le : ‖∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ ≤
        (E_c * |θ| ^ 3) * ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n := by
      calc
        _ ≤ ∑' n : ℕ, ‖∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖ :=
          norm_tsum_le_tsum_norm hts_norm
        _ ≤ ∑' n : ℕ, (E_c * |θ| ^ 3) * ((n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) :=
          hts_norm.tsum_le_tsum hremn_le (hM3.mul_left _)
        _ = _ := tsum_mul_left
    calc
      4 * ‖rem 1 1 + ∑' n : ℕ, ∑ p ∈ mulPairs n, rem n (leaves p.1 + leaves p.2)‖
        ≤ 4 * (E_c * |θ| ^ 3 * r₂ +
            (E_c * |θ| ^ 3) * ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hrem1_le hsum_le)) (by norm_num)
      _ = 4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n)) := by ring
  calc
    ‖wRoot θ - wApprox θ‖ ≤ 2 * AVal⁻¹ * ‖ΦFun (wApprox θ) θ‖ := hcontr
    _ ≤ 2 * AVal⁻¹ * (4 * (E_c * |θ| ^ 3 * (r₂ + ∑' n : ℕ, (n : ℝ) ^ 3 * (mNat n : ℝ) * r₂ ^ n))) :=
      mul_le_mul_of_nonneg_left hΦ_bound (by positivity)
    _ = K₃ * |θ| ^ 3 := by dsimp [K₃]; ring

/- ### Section 4: Binomial series, uniform `ℓ¹_{r₁}` factorization, and square root `SSeries θ` -/

def cCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) - 1) / (2 * ((n : ℝ) + 1))) * cCoeff n

def dCoeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1))) * dCoeff n

lemma cCoeff_neg {n : ℕ} (hn : 1 ≤ n) : cCoeff n < 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp only [cCoeff]; norm_num
    | succ m =>
      have hm : cCoeff (m + 1) < 0 := ih (by omega)
      simp only [cCoeff]
      have hpos : 0 < (2 * ((m + 1 : ℕ) : ℝ) - 1) / (2 * (((m + 1 : ℕ) : ℝ) + 1)) := by
        apply div_pos <;> push_cast <;> linarith
      exact mul_neg_of_pos_of_neg hpos hm

lemma abs_cCoeff_le_one (n : ℕ) : |cCoeff n| ≤ 1 := by
  induction n with
  | zero => simp [cCoeff]
  | succ k ih =>
    rw [cCoeff, abs_mul]
    have hfac : |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| ≤ 1 := by
      rw [abs_le]
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      constructor
      · rw [le_div_iff₀ hd]; linarith
      · rw [div_le_iff₀ hd]; linarith
    calc
      |(2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))| * |cCoeff k| ≤ 1 * 1 :=
        mul_le_mul hfac ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_nonneg (n : ℕ) : 0 ≤ dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih => rw [dCoeff]; exact mul_nonneg (by positivity) ih

lemma dCoeff_pos (n : ℕ) : 0 < dCoeff n := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih => rw [dCoeff]; exact mul_pos (by positivity) ih

lemma dCoeff_le_one (n : ℕ) : dCoeff n ≤ 1 := by
  induction n with
  | zero => simp [dCoeff]
  | succ k ih =>
    rw [dCoeff]
    have hfac : (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc
      (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) * dCoeff k ≤ 1 * 1 :=
        mul_le_mul hfac ih (dCoeff_nonneg k) zero_le_one
      _ = 1 := one_mul 1

lemma dCoeff_eq_mul_neg_cCoeff {n : ℕ} (hn : 1 ≤ n) :
    dCoeff n = (2 * (n : ℝ) - 1) * (-cCoeff n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [dCoeff, cCoeff]; norm_num
    | succ m =>
      have hm := ih (by omega)
      rw [dCoeff, cCoeff, hm]
      push_cast
      have hd : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp
      ring

lemma neg_cCoeff_mul_sq_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (-cCoeff m) * (m : ℝ) ^ 2 ≤ (-cCoeff n) * (n : ℝ) ^ 2 := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk : 1 ≤ k := le_trans hm hmk
    have hc : 0 < -cCoeff k := neg_pos.mpr (cCoeff_neg hk)
    have hstep : (-cCoeff k) * (k : ℝ) ^ 2 ≤ (-cCoeff (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [cCoeff, neg_mul_eq_mul_neg]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hd : 0 < 2 * ((k : ℝ) + 1) := by positivity
      have hratio : (k : ℝ) ^ 2 ≤
          ((2 * (k : ℝ) - 1) / (2 * ((k : ℝ) + 1))) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; rw [div_mul_eq_mul_div, le_div_iff₀ hd]; nlinarith
      nlinarith
    exact ih.trans hstep

lemma neg_cCoeff_lower {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) ^ 2) ≤ -cCoeff n := by
  have h := neg_cCoeff_mul_sq_mono (le_refl 1) hn
  have hc1 : -cCoeff 1 = 1 / 2 := by simp [cCoeff]; norm_num
  rw [hc1] at h
  have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma abs_cCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |cCoeff (n - k) / cCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  have h1 := neg_cCoeff_mul_sq_mono hnk (Nat.sub_le n k)
  have hcn : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg (by omega))
  have hcnk : 0 < -cCoeff (n - k) := neg_pos.mpr (cCoeff_neg hnk)
  have h2 : |cCoeff (n - k) / cCoeff n| = (-cCoeff (n - k)) / (-cCoeff n) := by
    rw [← neg_div_neg_eq, abs_of_pos (div_pos hcnk hcn)]
  rw [h2, div_le_iff₀ hcn]
  have hhalf : (n : ℝ) ≤ 2 * ((n - k : ℕ) : ℝ) := by
    have : n ≤ 2 * (n - k) := by omega
    exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ 4 * ((n - k : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpos_nk : 0 < ((n - k : ℕ) : ℝ) ^ 2 := by positivity
  nlinarith

lemma tendsto_cCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => cCoeff (n - k) / cCoeff n) atTop (𝓝 1) := by
  induction k with
  | zero =>
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_self (cCoeff_neg hn).ne]
  | succ k ih =>
    have hstep : Tendsto (fun n : ℕ => cCoeff (n - (k + 1)) / cCoeff (n - k)) atTop (𝓝 1) := by
      have hlim : Tendsto (fun m : ℕ => (2 * ((m : ℝ) + 1)) / (2 * (m : ℝ) - 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => (2 + 2 / (m : ℝ)) / (2 - 1 / (m : ℝ))) atTop
            (𝓝 ((2 + 2 * 0) / (2 - 1 * 0))) := by
          refine Tendsto.div ?_ ?_ (by norm_num)
          · exact tendsto_const_nhds.add (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
          · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
              (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
        have h2 : (2 + 2 * (0 : ℝ)) / (2 - 1 * 0) = 1 := by norm_num
        rw [h2] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with m hm
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden : 2 * (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          linarith
        field_simp
      have hcomp := hlim.comp (tendsto_sub_atTop_nat (k + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      have hcnk : cCoeff (n - (k + 1)) ≠ 0 := (cCoeff_neg (by omega)).ne
      have hnum : (2 * ((n - (k + 1) : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ ((n - (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ n - (k + 1) by omega)
        linarith
      have hden : (2 * (((n - (k + 1) : ℕ) : ℝ) + 1)) ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      rw [hnk, cCoeff]
      field_simp
    have hmul := hstep.mul ih
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 2)] with n hn
    have hne : cCoeff (n - k) ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp

lemma dCoeff_lower {n : ℕ} (hn : 1 ≤ n) : 1 / (2 * (n : ℝ) ^ 2) ≤ dCoeff n := by
  rw [dCoeff_eq_mul_neg_cCoeff hn]
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2 := neg_cCoeff_lower hn
  have h3 : 0 < -cCoeff n := neg_pos.mpr (cCoeff_neg hn)
  nlinarith

lemma abs_dCoeff_ratio_le_four {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n / 2) :
    |dCoeff (n - k) / dCoeff n| ≤ 4 := by
  have hnk : 1 ≤ n - k := by omega
  rw [dCoeff_eq_mul_neg_cCoeff hnk, dCoeff_eq_mul_neg_cCoeff (by omega)]
  have hnum_le : 2 * ((n - k : ℕ) : ℝ) - 1 ≤ 2 * (n : ℝ) - 1 := by
    have : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
    linarith
  have hnum_pos : 0 < 2 * ((n - k : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk
    linarith
  have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hfac : (2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1) ≤ 1 :=
    (div_le_one hden_pos).mpr hnum_le
  have hrew : (2 * ((n - k : ℕ) : ℝ) - 1) * -cCoeff (n - k) / ((2 * (n : ℝ) - 1) * -cCoeff n) =
      ((2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1)) * (cCoeff (n - k) / cCoeff n) := by
    have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
    field_simp
  rw [hrew, abs_mul, abs_of_pos (div_pos hnum_pos hden_pos)]
  calc
    _ ≤ 1 * 4 := mul_le_mul hfac (abs_cCoeff_ratio_le_four hn hk) (abs_nonneg _) zero_le_one
    _ = 4 := one_mul 4

lemma tendsto_dCoeff_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => dCoeff (n - k) / dCoeff n) atTop (𝓝 1) := by
  have hlin : Tendsto (fun n : ℕ => (2 * ((n - k : ℕ) : ℝ) - 1) / (2 * (n : ℝ) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (2 - (2 * (k : ℝ) + 1) / (n : ℝ)) / (2 - 1 / (n : ℝ))) atTop
        (𝓝 ((2 - (2 * (k : ℝ) + 1) * 0) / (2 - 1 * 0))) := by
      refine Tendsto.div ?_ ?_ (by norm_num)
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
    have h2 : (2 - (2 * (k : ℝ) + 1) * 0) / (2 - 1 * 0) = 1 := by norm_num
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith
    rw [hsub]; field_simp; ring
  have hmul := hlin.mul (tendsto_cCoeff_ratio k)
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  rw [dCoeff_eq_mul_neg_cCoeff (by omega), dCoeff_eq_mul_neg_cCoeff (by omega)]
  have hcn : cCoeff n ≠ 0 := (cCoeff_neg (by omega)).ne
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  field_simp

lemma coeff_mul_range {R : Type*} [Semiring R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

lemma coeff_X_mul {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) = if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  cases n with
  | zero => simp [coeff_mul_range, PowerSeries.coeff_X]
  | succ m =>
    rw [coeff_mul_range]
    have h1 : 1 ∈ Finset.range (m + 1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; exact absurd h1 h

lemma coeff_rescale_eq {R : Type*} [CommSemiring R] (a : R) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a f) = PowerSeries.coeff n f * a ^ n := by
  rw [PowerSeries.coeff_rescale, mul_comm]

def cSeriesR : PowerSeries ℝ := PowerSeries.mk cCoeff
def dSeriesR : PowerSeries ℝ := PowerSeries.mk dCoeff
def cSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (cCoeff n : ℂ)
def dSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (dCoeff n : ℂ)

lemma cSeriesR_sq : cSeriesR * cSeriesR = 1 - PowerSeries.X := by
  have hdiff : PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ cSeriesR = -cSeriesR := by
    apply PowerSeries.ext
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub, map_neg]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, cSeriesR, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, cCoeff]; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, cCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp; ring
  have hP : (1 - PowerSeries.X) * PowerSeries.derivative ℝ (cSeriesR * cSeriesR) = -(cSeriesR * cSeriesR) := by
    have hleib := (PowerSeries.derivative ℝ).leibniz cSeriesR cSeriesR
    have h2 : PowerSeries.derivative ℝ (cSeriesR * cSeriesR) =
        PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ cSeriesR * cSeriesR := by
      rw [hleib, smul_eq_mul]
      have hC2 : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
      rw [hC2]; ring
    rw [h2]
    calc
      (1 - PowerSeries.X) * (PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ cSeriesR * cSeriesR)
        = (PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ cSeriesR) * cSeriesR := by ring
      _ = (-cSeriesR) * cSeriesR := by rw [hdiff]
      _ = -(cSeriesR * cSeriesR) := by ring
  set P : PowerSeries ℝ := cSeriesR * cSeriesR
  have hP_rec (n : ℕ) : (n + 1 : ℝ) * PowerSeries.coeff (n + 1) P = ((n : ℝ) - 1) * PowerSeries.coeff n P := by
    have h := congrArg (PowerSeries.coeff n) hP
    rw [sub_mul, one_mul, map_sub, map_neg, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h ⊢; linarith
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        PowerSeries.coeff_derivative] at h ⊢
      push_cast at h ⊢; linarith
  have hP0 : PowerSeries.coeff 0 P = 1 := by simp [P, coeff_mul_range, cSeriesR, cCoeff]
  have hP1 : PowerSeries.coeff 1 P = -1 := by
    have h := hP_rec 0; simp only [Nat.cast_zero, zero_add, zero_sub, hP0] at h; linarith
  have hP2 : PowerSeries.coeff 2 P = 0 := by
    have h := hP_rec 1; simp only [Nat.cast_one, sub_self, zero_mul] at h; linarith
  have hP_ge2 : ∀ m : ℕ, PowerSeries.coeff (m + 2) P = 0 := by
    intro m
    induction m with
    | zero => exact hP2
    | succ m ih =>
      have h := hP_rec (m + 2); rw [ih, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [hP0]
  | succ m =>
    cases m with
    | zero => simp [hP1, PowerSeries.coeff_X]
    | succ k => simp [hP_ge2 k, PowerSeries.coeff_X]

lemma dSeriesR_sq_coeff (n : ℕ) : PowerSeries.coeff n (dSeriesR * dSeriesR) = 1 := by
  have hdiff : PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ dSeriesR = dSeriesR := by
    apply PowerSeries.ext; intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, sub_mul, one_mul, map_sub]
    simp only [PowerSeries.coeff_derivative, coeff_X_mul, dSeriesR, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add, mul_one, dCoeff]; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, dCoeff]
      push_cast
      have hden : (2 * ((m : ℝ) + 1 + 1)) ≠ 0 := by positivity
      field_simp; ring
  have hQ : (1 - PowerSeries.X) * PowerSeries.derivative ℝ (dSeriesR * dSeriesR) = dSeriesR * dSeriesR := by
    have hleib := (PowerSeries.derivative ℝ).leibniz dSeriesR dSeriesR
    have h2 : PowerSeries.derivative ℝ (dSeriesR * dSeriesR) =
        PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ dSeriesR * dSeriesR := by
      rw [hleib, smul_eq_mul]
      have hC2 : PowerSeries.C (2 : ℝ) = (2 : PowerSeries ℝ) := map_ofNat (PowerSeries.C (R := ℝ)) 2
      rw [hC2]; ring
    rw [h2]
    calc
      (1 - PowerSeries.X) * (PowerSeries.C (2 : ℝ) * PowerSeries.derivative ℝ dSeriesR * dSeriesR)
        = (PowerSeries.C (2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.derivative ℝ dSeriesR) * dSeriesR := by ring
      _ = dSeriesR * dSeriesR := by rw [hdiff]
  set Q : PowerSeries ℝ := dSeriesR * dSeriesR
  induction n with
  | zero => simp [Q, coeff_mul_range, dSeriesR, dCoeff]
  | succ m ih =>
    have h := congrArg (PowerSeries.coeff m) hQ
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, coeff_X_mul] at h
    cases m with
    | zero => simp only [ite_true, sub_zero, Nat.cast_zero, zero_add] at h; rw [ih] at h; linarith
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        PowerSeries.coeff_derivative] at h
      rw [ih] at h; push_cast at h
      have hpos : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
      nlinarith

lemma eq_of_sq_eq_of_const_one {f g : PowerSeries ℂ}
    (hf0 : PowerSeries.coeff 0 f = 1) (hg0 : PowerSeries.coeff 0 g = 1)
    (hsq : f * f = g * g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hf0, hg0]
    | succ m =>
      have h := congrArg (PowerSeries.coeff (m + 1)) hsq
      rw [coeff_mul_range, coeff_mul_range] at h
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
        Finset.sum_range_succ'] at h
      have hmid : (∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m + 1 - (k + 1)) f) =
          ∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) g * PowerSeries.coeff (m + 1 - (k + 1)) g := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k + 1) (by omega), ih (m + 1 - (k + 1)) (by omega)]
      simp only [Nat.sub_self, Nat.sub_zero, hf0, hg0, one_mul, mul_one] at h
      rw [hmid] at h
      have h2 : (2 : ℂ) * (PowerSeries.coeff (m + 1) f - PowerSeries.coeff (m + 1) g) = 0 := by
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))

lemma cSeriesC_sq : cSeriesC * cSeriesC = 1 - PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  have h := congrArg (fun x : ℝ => (x : ℂ)) (congrArg (PowerSeries.coeff n) cSeriesR_sq)
  rw [coeff_mul_range] at h
  rw [coeff_mul_range]
  simp only [cSeriesR, cSeriesC, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X] at h ⊢
  push_cast at h
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1] at h ⊢ <;> exact h

lemma dSeriesC_sq_coeff (n : ℕ) : PowerSeries.coeff n (dSeriesC * dSeriesC) = 1 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (dSeriesR_sq_coeff n)
  rw [coeff_mul_range] at h
  rw [coeff_mul_range]
  simp only [dSeriesR, dSeriesC, PowerSeries.coeff_mk] at h ⊢
  push_cast at h
  exact h

lemma cSeriesC_mul_dSeriesC : cSeriesC * dSeriesC = 1 := by
  apply eq_of_sq_eq_of_const_one
  · simp [coeff_mul_range, cSeriesC, dSeriesC, cCoeff, dCoeff]
  · simp
  · rw [show (cSeriesC * dSeriesC) * (cSeriesC * dSeriesC) =
        (cSeriesC * cSeriesC) * (dSeriesC * dSeriesC) by ring, cSeriesC_sq, one_mul]
    apply PowerSeries.ext
    intro n
    rw [sub_mul, one_mul, map_sub, coeff_X_mul, dSeriesC_sq_coeff]
    cases n with
    | zero => simp
    | succ m => simp [dSeriesC_sq_coeff]

lemma rescale_cSeriesC_sq (μ : ℂ) :
    PowerSeries.rescale μ cSeriesC * PowerSeries.rescale μ cSeriesC =
      1 - PowerSeries.C μ * PowerSeries.X := by
  rw [← map_mul, cSeriesC_sq, map_sub, map_one, PowerSeries.rescale_X]

lemma rescale_cSeriesC_mul_dSeriesC (μ : ℂ) :
    PowerSeries.rescale μ cSeriesC * PowerSeries.rescale μ dSeriesC = 1 := by
  rw [← map_mul, cSeriesC_mul_dSeriesC, map_one]

/-- Complex generating series `GSeries u`, `MSeries u`, `QSeries θ`, `HSeries θ`, `WSeries θ`. -/
def GSeries (u : ℂ) : PowerSeries ℂ := PowerSeries.mk (gSeq u)
def MSeries (u : ℂ) : PowerSeries ℂ := PowerSeries.mk (mSeq u)
def LSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (lNat n : ℂ)
def MLSeriesC : PowerSeries ℂ := PowerSeries.mk fun n => (mlNat n : ℂ)

lemma GSeries_eq (u : ℂ) :
    GSeries u = PowerSeries.C u * PowerSeries.X + GSeries u * GSeries u + MSeries u := by
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_mul_range]
  simp only [GSeries, MSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [gSeq_zero, mSeq_eq_zero_of_lt_four u (by omega : 0 < 4)]
  | succ m =>
    cases m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [gSeq_zero, gSeq_one, mSeq_eq_zero_of_lt_four u (by omega : 1 < 4)]
    | succ k =>
      have hne : ¬ (k + 1 + 1 = 1) := by omega
      simp only [hne, ite_false, mul_zero, zero_add]
      exact gSeq_rec u (n := k + 2) (by omega)

lemma GSeries_quad (u : ℂ) :
    (1 - PowerSeries.C (2 : ℂ) * GSeries u) * (1 - PowerSeries.C (2 : ℂ) * GSeries u) =
      1 - PowerSeries.C (4 * u) * PowerSeries.X - PowerSeries.C (4 : ℂ) * MSeries u := by
  have h := GSeries_eq u
  have hC2 : PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 2
  have hC4 : PowerSeries.C (4 : ℂ) = (4 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 4
  have hC4u : PowerSeries.C (4 * u) = (4 : PowerSeries ℂ) * PowerSeries.C u := by
    rw [map_mul, hC4]
  rw [hC2, hC4, hC4u]
  linear_combination -(4 : PowerSeries ℂ) * h

lemma LSeriesC_eq :
    (1 - PowerSeries.C (2 : ℂ) * GSeries 1) * LSeriesC = PowerSeries.X + MLSeriesC := by
  have hL : LSeriesC = PowerSeries.X + PowerSeries.C (2 : ℂ) * (GSeries 1 * LSeriesC) + MLSeriesC := by
    apply PowerSeries.ext
    intro n
    rw [map_add, map_add, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, coeff_mul_range]
    simp only [GSeries, LSeriesC, MLSeriesC, PowerSeries.coeff_mk, gSeq_one_arg]
    cases n with
    | zero =>
      simp [lNat_zero, mlNat_eq_zero_of_lt_four (by omega : 0 < 4)]
    | succ m =>
      cases m with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [gNat_zero, lNat_zero, lNat_one, mlNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      | succ k =>
        have hrec := lNat_rec (n := k + 2) (by omega)
        have hcast : (lNat (k + 2) : ℂ) =
            2 * (∑ j ∈ Finset.range (k + 2 + 1), (lNat j : ℂ) * (gNat (k + 2 - j) : ℂ)) +
              (mlNat (k + 2) : ℂ) := by
          exact_mod_cast hrec
        have hrev : (∑ j ∈ Finset.range (k + 2 + 1), (gNat j : ℂ) * (lNat (k + 2 - j) : ℂ)) =
            ∑ j ∈ Finset.range (k + 2 + 1), (lNat j : ℂ) * (gNat (k + 2 - j) : ℂ) := by
          rw [← Finset.sum_range_reflect (fun j => (gNat j : ℂ) * (lNat (k + 2 - j) : ℂ)) (k + 2 + 1)]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [show k + 2 + 1 - 1 - j = k + 2 - j by omega,
            show k + 2 - (k + 2 - j) = j by omega, mul_comm]
        have hne : ¬ (k + 1 + 1 = 1) := by omega
        simp only [hne, ite_false, zero_add]
        rw [show k + 1 + 1 = k + 2 by omega, hrev, hcast]
  have hC2 : PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := map_ofNat (PowerSeries.C (R := ℂ)) 2
  rw [hC2] at hL ⊢
  linear_combination hL

def ρRoot (θ : ℝ) : ℂ := Complex.exp (-wRoot θ)
def invρRoot (θ : ℝ) : ℂ := Complex.exp (wRoot θ)

lemma ρRoot_mul_invρRoot (θ : ℝ) : ρRoot θ * invρRoot θ = 1 := by
  unfold ρRoot invρRoot; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

lemma ρRoot_zero : ρRoot 0 = (ρ₀ : ℂ) := by
  unfold ρRoot; rw [wRoot_zero, cexp_neg_w₀]

lemma invρRoot_zero : invρRoot 0 = (ρ₀⁻¹ : ℂ) := by
  have h := ρRoot_mul_invρRoot 0
  rw [ρRoot_zero] at h
  exact eq_inv_of_mul_eq_one_right h

def QSeries (θ : ℝ) : PowerSeries ℂ :=
  1 - PowerSeries.C (4 * Complex.exp (Complex.I * (θ : ℂ))) * PowerSeries.X -
    PowerSeries.C (4 : ℂ) * MSeries (Complex.exp (Complex.I * (θ : ℂ)))

def hCoeff (θ : ℝ) (j : ℕ) : ℂ :=
  ∑' k : ℕ, (-PowerSeries.coeff (k + j + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)

def HSeries (θ : ℝ) : PowerSeries ℂ := PowerSeries.mk (hCoeff θ)
def WSeries (θ : ℝ) : PowerSeries ℂ := HSeries θ - 1

lemma coeff_QSeries_ge_two (θ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (QSeries θ) = -4 * mSeq (Complex.exp (Complex.I * (θ : ℂ))) n := by
  unfold QSeries MSeries
  simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    PowerSeries.coeff_mk]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp only [h0, h1, ite_false, mul_zero, sub_zero, zero_sub]
  ring

lemma coeff_QSeries_one (θ : ℝ) :
    PowerSeries.coeff 1 (QSeries θ) = -4 * Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold QSeries MSeries
  simp [PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    mSeq_eq_zero_of_lt_four _ (by omega : 1 < 4)]

lemma coeff_QSeries_zero (θ : ℝ) : PowerSeries.coeff 0 (QSeries θ) = 1 := by
  unfold QSeries MSeries
  simp [mSeq_eq_zero_of_lt_four _ (by omega : 0 < 4)]

lemma summable_hCoeff_terms {θ : ℝ} (hθ : |θ| ≤ δ₀) (j : ℕ) :
    Summable fun k : ℕ => ‖(-PowerSeries.coeff (k + j + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ := by
  rw [← summable_nat_add_iff 1]
  have hM0 : Summable fun n : ℕ => (mNat n : ℝ) * r₂ ^ n := by
    simpa using summable_poly_mNat 0 r₂_pos.le r₂_lt_sqrt_ρ₀
  have hM : Summable fun k : ℕ => (mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1) :=
    hM0.comp_injective (show Function.Injective (fun k : ℕ => k + 1 + j + 1) from fun a b h => by dsimp at h; omega)
  have hdom : Summable fun k : ℕ => (4 * r₂⁻¹ ^ j) * ((mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1)) :=
    hM.mul_left _
  have hr2p := r₂_pos
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  rw [coeff_QSeries_ge_two θ (by omega), norm_mul, norm_neg, norm_mul, norm_neg,
    show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow]
  have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
  have hρle : ‖ρRoot θ‖ ≤ r₂ := by
    unfold ρRoot; rw [Complex.norm_exp]
    simpa using norm_cexp_neg_le (wRoot_mem hθ) η₀_le
  have hpow_rw : r₂ ^ (k + 1 + 1) = r₂⁻¹ ^ j * r₂ ^ (k + 1 + j + 1) := by
    rw [show k + 1 + j + 1 = j + (k + 1 + 1) by omega, pow_add r₂ j (k + 1 + 1), ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ r₂_pos.ne', one_pow, one_mul]
  calc
    4 * ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) (k + 1 + j + 1)‖ * ‖ρRoot θ‖ ^ (k + 1 + 1)
      ≤ 4 * (mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_mSeq_le hu _) (by norm_num))
          (pow_le_pow_left₀ (norm_nonneg _) hρle _) (by positivity) (by positivity)
    _ = (4 * r₂⁻¹ ^ j) * ((mNat (k + 1 + j + 1) : ℝ) * r₂ ^ (k + 1 + j + 1)) := by
        rw [hpow_rw]; ring

lemma hCoeff_zero {θ : ℝ} (hθ : |θ| ≤ δ₀) : hCoeff θ 0 = 1 := by
  unfold hCoeff
  have hsum := (summable_hCoeff_terms hθ 0).of_norm
  rw [hsum.tsum_eq_zero_add]
  have h0 : (-PowerSeries.coeff (0 + 0 + 1) (QSeries θ)) * ρRoot θ ^ (0 + 1) =
      4 * Complex.exp (Complex.I * (θ : ℂ) - wRoot θ) := by
    rw [show 0 + 0 + 1 = 1 by rfl, coeff_QSeries_one, pow_one, sub_eq_add_neg, Complex.exp_add]
    unfold ρRoot; ring
  have htail : (∑' k : ℕ, (-PowerSeries.coeff (k + 1 + 0 + 1) (QSeries θ)) * ρRoot θ ^ (k + 1 + 1)) =
      4 * ∑' n : ℕ, mSeq (Complex.exp (Complex.I * (θ : ℂ))) n * Complex.exp (-((n : ℂ) * wRoot θ)) := by
    have hs := (summable_Φ_terms θ (wRoot_mem hθ) η₀_le).of_norm
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
    simp only [mSeq_eq_zero_of_lt_four _ (by omega : 0 < 4),
      mSeq_eq_zero_of_lt_four _ (by omega : 1 < 4), zero_mul, zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [show k + 1 + 0 + 1 = k + 2 by omega, show k + 1 + 1 = k + 2 by omega,
      coeff_QSeries_ge_two θ (by omega)]
    unfold ρRoot
    rw [← Complex.exp_nat_mul, show ((k + 2 : ℕ) : ℂ) * -wRoot θ = -(((k + 2 : ℕ) : ℂ) * wRoot θ) by ring]
    ring
  rw [h0, htail]
  have hΦ := ΦFun_wRoot hθ
  unfold ΦFun at hΦ
  linear_combination hΦ

lemma HSeries_factor {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    (1 - PowerSeries.C (invρRoot θ) * PowerSeries.X) * HSeries θ = QSeries θ := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul]
  simp only [HSeries, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp [hCoeff_zero hθ, coeff_QSeries_zero]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    have hs := (summable_hCoeff_terms hθ m).of_norm
    have hshift : hCoeff θ m =
        (-PowerSeries.coeff (m + 1) (QSeries θ)) * ρRoot θ +
        ρRoot θ * hCoeff θ (m + 1) := by
      unfold hCoeff
      rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
      congr 1
      · simp
      · apply tsum_congr
        intro k
        rw [show k + 1 + m + 1 = k + (m + 1) + 1 by omega, pow_succ']
        ring
    rw [hshift]
    have hmul : invρRoot θ * ρRoot θ = 1 := by rw [mul_comm, ρRoot_mul_invρRoot]
    linear_combination (PowerSeries.coeff (m + 1) (QSeries θ) - hCoeff θ (m + 1)) * hmul

/-- Uniform `θ`-independent majorant `wBound` on `WSeries θ` for `|θ| ≤ δ₂`, with `‖wBound‖_{r₁} ≤ 1/2`. -/
def wBound (j : ℕ) : ℝ :=
  if j = 0 then 0 else 4 * ∑' k : ℕ, (mNat (k + j + 1) : ℝ) * r₁ ^ (k + 1)

def WBoundSeries : PowerSeries ℝ := PowerSeries.mk wBound

lemma wBound_nonneg (j : ℕ) : 0 ≤ wBound j := by
  unfold wBound
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg r₁_pos.le _))

lemma wBound_factor_le_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hne22 : ¬(a = 2 ∧ b = 2)) (hne23 : ¬(a = 2 ∧ b = 3)) (hne32 : ¬(a = 3 ∧ b = 2)) :
    ((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b) ≤ 1 := by
  have h2b : ∀ m : ℕ, 4 ≤ m → ((2 * (m : ℝ) - 1) * (21 / 20 : ℝ) ^ (2 * m) * (1 / 4 : ℝ) ^ (m - 2)) ≤ 1 := by
    intro m hm
    have hbase : ∀ k : ℕ, 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) ≤ 1 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : 16 * (2 * ((k + 1 + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 1 + 4) ≤
            16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) := by
          rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ]
          have h1 : (2 * (((k + 4 : ℕ) : ℝ) + 1) - 1) * (3 / 10 : ℝ) ≤ 2 * ((k + 4 : ℕ) : ℝ) - 1 := by
            push_cast; linarith
          have hnn : (0 : ℝ) ≤ (3 / 10 : ℝ) ^ (k + 4) := by positivity
          push_cast at h1 ⊢
          nlinarith
        exact hstep.trans ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hrew : (1 / 4 : ℝ) ^ (k + 4 - 2) = 16 * (1 / 4 : ℝ) ^ (k + 4) := by
      have h1 : k + 4 = (k + 4 - 2) + 2 := by omega
      conv_rhs => rw [h1, pow_add]
      ring
    rw [hrew, pow_mul]
    have hrat : ((21 / 20 : ℝ) ^ 2 * (1 / 4 : ℝ)) ≤ 3 / 10 := by norm_num
    calc
      (2 * ((k + 4 : ℕ) : ℝ) - 1) * ((21 / 20 : ℝ) ^ 2) ^ (k + 4) * (16 * (1 / 4 : ℝ) ^ (k + 4))
        = 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (((21 / 20 : ℝ) ^ 2 * (1 / 4 : ℝ)) ^ (k + 4)) := by
          rw [mul_pow]; ring
      _ ≤ 16 * (2 * ((k + 4 : ℕ) : ℝ) - 1) * (3 / 10 : ℝ) ^ (k + 4) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hrat _)
          have : (4 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ k + 4 by omega)
          linarith
      _ ≤ 1 := hbase k
  by_cases ha2 : a = 2
  · subst ha2
    have hb4 : 4 ≤ b := by omega
    have hsub : 2 * b - 2 - b = b - 2 := by omega
    rw [hsub]
    simpa [Nat.cast_mul] using h2b b hb4
  by_cases hb2 : b = 2
  · subst hb2
    have ha4 : 4 ≤ a := by omega
    have hsub : a * 2 - a - 2 = a - 2 := by omega
    rw [hsub, mul_comm a 2]
    simpa [Nat.cast_mul, mul_comm] using h2b a ha4
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hexp : a * b ≤ 3 * (a * b - a - b) := by
    have h1 : a + b ≤ a * b := by nlinarith
    have h2 : 3 * (a + b) ≤ 2 * (a * b) := by nlinarith
    omega
  have hN9 : 9 ≤ a * b := by nlinarith
  have hcube : ∀ N : ℕ, 9 ≤ N → ((N : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ N ≤ 1 := by
    intro N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    clear hN
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hstep : (((k + 1 + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 1 + 9) ≤
          (((k + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) := by
        rw [show k + 1 + 9 = (k + 9) + 1 by omega, pow_succ]
        have hbase : (((k + 9 : ℕ) : ℝ) + 1 - 1) ^ 3 * (1 / 3 : ℝ) ≤ (((k + 9 : ℕ) : ℝ) - 1) ^ 3 := by
          have hk : (9 : ℝ) ≤ ((k + 9 : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ k + 9 by omega)
          nlinarith [sq_nonneg (((k + 9 : ℕ) : ℝ) - 9)]
        have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (k + 9) := by positivity
        push_cast
        calc
          ((k : ℝ) + 9 + 1 - 1) ^ 3 * ((1 / 3 : ℝ) ^ (k + 9) * (1 / 3))
            = (((k + 9 : ℕ) : ℝ) + 1 - 1) ^ 3 * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ (k + 9) := by push_cast; ring
          _ ≤ (((k + 9 : ℕ) : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) :=
              mul_le_mul_of_nonneg_right hbase hnn
          _ = ((k : ℝ) + 9 - 1) ^ 3 * (1 / 3 : ℝ) ^ (k + 9) := by push_cast; ring
      exact hstep.trans ih
  have hpow3 : (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3 ≤ 1 := by
    have hq : ((21 / 20 : ℝ) ^ 3 * (1 / 4 : ℝ)) ≤ 1 / 3 := by norm_num
    have h4le : (1 / 4 : ℝ) ^ (3 * (a * b - a - b)) ≤ (1 / 4 : ℝ) ^ (a * b) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    calc
      (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3
        = ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3) ^ (a * b) * (1 / 4 : ℝ) ^ (3 * (a * b - a - b)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (a * b) 3, pow_mul, mul_comm (a * b - a - b) 3]
      _ ≤ ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b) := by
          apply mul_le_mul_of_nonneg_left h4le
          have h1 : (1 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast (show 1 ≤ a * b by omega)
          have : (0 : ℝ) ≤ (a * b : ℝ) - 1 := by linarith
          positivity
      _ = ((a * b : ℝ) - 1) ^ 3 * ((21 / 20 : ℝ) ^ 3 * (1 / 4 : ℝ)) ^ (a * b) := by
          rw [mul_pow]; ring
      _ ≤ ((a * b : ℝ) - 1) ^ 3 * (1 / 3 : ℝ) ^ (a * b) := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _)
          have h1 : (1 : ℝ) ≤ (a * b : ℝ) := by exact_mod_cast (show 1 ≤ a * b by omega)
          have : (0 : ℝ) ≤ (a * b : ℝ) - 1 := by linarith
          positivity
      _ ≤ 1 := by simpa [Nat.cast_mul] using hcube (a * b) hN9
  by_contra hgt
  push Not at hgt
  have : 1 ^ 3 < (((a * b : ℝ) - 1) * (21 / 20 : ℝ) ^ (a * b) * (1 / 4 : ℝ) ^ (a * b - a - b)) ^ 3 :=
    pow_lt_pow_left₀ hgt zero_le_one (by norm_num)
  linarith

lemma wBound_l1_le_half :
    Summable (fun j : ℕ => wBound j * r₁ ^ j) ∧ (∑' j : ℕ, wBound j * r₁ ^ j) ≤ 1 / 2 := by
  have hr1p := r₁_pos
  have hM1 : Summable fun k : ℕ => (k : ℝ) * (mNat k : ℝ) * r₁ ^ k := by
    simpa [pow_one] using summable_poly_mNat 1 r₁_pos.le r₁_lt_sqrt_ρ₀
  -- First bound `∑_{k < N} ((k : ℝ) - 1) * mNat k * r₁ ^ k ≤ 1 / 8`.
  have hM_bound : ∀ N : ℕ, (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
    intro N
    let S2 := (Finset.Ico 2 N) ×ˢ (Finset.Ico 2 N)
    let g : ℕ × ℕ → ℝ := fun p => ((p.1 * p.2 : ℝ) - 1) * (gNat p.1 : ℝ) * (gNat p.2 : ℝ) * r₁ ^ (p.1 * p.2)
    have hlhs :
        (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) =
        ∑ p ∈ (Finset.Ico 4 N).biUnion (fun k =>
          (k.divisors.filter fun d => 1 < d ∧ d < k).image fun d => (d, k / d)), g p := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro k _
        rw [mNat_eq_sum_divisors, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro d hd
          have hdiv := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hprod : d * (k / d) = k := Nat.mul_div_cancel' hdiv
          dsimp [g]
          rw [hprod, Nat.cast_mul]
          have hc : ((d : ℝ) * ((k / d : ℕ) : ℝ)) = (k : ℝ) := by exact_mod_cast hprod
          rw [hc]; ring
        · intro d₁ _ d₂ _ h; exact congrArg Prod.fst h
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hp2
        have hdiv1 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hdiv2 := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        dsimp at h1 h2
        have hn1 : d₁ * (k₁ / d₁) = k₁ := Nat.mul_div_cancel' hdiv1
        have hn2 : d₂ * (k₂ / d₂) = k₂ := Nat.mul_div_cancel' hdiv2
        rw [h1] at hn2 h2
        rw [h2] at hn2
        exact hne (hn1.symm.trans hn2)
    have hsub : (Finset.Ico 4 N).biUnion (fun k =>
        (k.divisors.filter fun d => 1 < d ∧ d < k).image fun d => (d, k / d)) ⊆ S2 := by
      intro p hp
      obtain ⟨k, hk, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hp'
      have hk' := Finset.mem_Ico.mp hk
      obtain ⟨hddiv, h1d, hdk⟩ := Finset.mem_filter.mp hd
      have hprod : d * (k / d) = k := Nat.mul_div_cancel' (Nat.mem_divisors.mp hddiv).1
      have h2q : 2 ≤ k / d := by nlinarith
      have hqk : k / d < k := by nlinarith
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1d, by omega⟩,
        Finset.mem_Ico.mpr ⟨h2q, by omega⟩⟩
    have hS2_sum : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) ≤ 27 / 100 := by
      have h1 : (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) =
          ∑ k ∈ Finset.range (N - 2), (gNat (k + 2) : ℝ) * ρ₀ ^ (k + 2) := by
        apply Finset.sum_nbij (fun a => a - 2)
        · intro a ha; rw [Finset.mem_Ico] at ha; exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; dsimp only at hab; omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro a ha
          rw [Finset.mem_Ico] at ha
          rw [Nat.sub_add_cancel ha.1]
      rw [h1]
      have htail_sum : Summable fun k : ℕ => (gNat (k + 2) : ℝ) * ρ₀ ^ (k + 2) :=
        (summable_nat_add_iff 2).mpr summable_gNat_at_ρ₀
      exact (htail_sum.sum_le_tsum _ (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg ρ₀_pos.le _))).trans tsum_gNat_tail_at_ρ₀_le
    have hpoint : ∀ p ∈ S2,
        g p ≤ (if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
              (if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
              (if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
              ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2) := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      have ha := (Finset.mem_Ico.mp hp'.1).1
      have hb := (Finset.mem_Ico.mp hp'.2).1
      have hρ := ρ₀_pos
      have hρq := ρ₀_lt_quarter
      dsimp [g]
      by_cases h22 : p = (2, 2)
      · rw [if_pos h22, h22]
        have hn1 : ((2, 2) : ℕ × ℕ) ≠ (2, 3) := by decide
        have hn2 : ((2, 2) : ℕ × ℕ) ≠ (3, 2) := by decide
        rw [if_neg hn1, if_neg hn2, add_zero, add_zero]
        simp only [gNat_two, Nat.cast_one, one_mul, Nat.cast_ofNat]
        have hr1_le : r₁ ^ (2 * 2) ≤ (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 := by
          unfold r₁; rw [show 2 * 2 = 4 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 4) (by norm_num)
        have hnn : 0 ≤ ρ₀ ^ 2 * ρ₀ ^ 2 := by positivity
        linarith
      by_cases h23 : p = (2, 3)
      · rw [if_neg h22, if_pos h23, h23]
        have hn2 : ((2, 3) : ℕ × ℕ) ≠ (3, 2) := by decide
        rw [if_neg hn2, zero_add, add_zero]
        simp only [gNat_two, gNat_three, Nat.cast_one, Nat.cast_ofNat, one_mul]
        have hr1_le : r₁ ^ (2 * 3) ≤ (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
          unfold r₁; rw [show 2 * 3 = 6 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 6) (by norm_num)
        have hnn : 0 ≤ ρ₀ ^ 2 * (2 * ρ₀ ^ 3) := by positivity
        linarith
      by_cases h32 : p = (3, 2)
      · rw [if_neg h22, if_neg h23, if_pos h32, h32]
        simp only [zero_add, gNat_two, gNat_three, Nat.cast_one, Nat.cast_ofNat, mul_one]
        have hr1_le : r₁ ^ (3 * 2) ≤ (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
          unfold r₁; rw [show 3 * 2 = 6 by rfl, mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le 6) (by norm_num)
        have hnn : 0 ≤ 2 * ρ₀ ^ 3 * ρ₀ ^ 2 := by positivity
        linarith
      rw [if_neg h22, if_neg h23, if_neg h32, zero_add, zero_add, zero_add]
      have hne22 : ¬(p.1 = 2 ∧ p.2 = 2) := fun ⟨h1, h2⟩ => h22 (Prod.ext h1 h2)
      have hne23 : ¬(p.1 = 2 ∧ p.2 = 3) := fun ⟨h1, h2⟩ => h23 (Prod.ext h1 h2)
      have hne32 : ¬(p.1 = 3 ∧ p.2 = 2) := fun ⟨h1, h2⟩ => h32 (Prod.ext h1 h2)
      have hfac := wBound_factor_le_one ha hb hne22 hne23 hne32
      have hab_ge : p.1 + p.2 ≤ p.1 * p.2 := by nlinarith
      have hpow_split : r₁ ^ (p.1 * p.2) =
          (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) * (ρ₀ ^ p.1 * ρ₀ ^ p.2) := by
        unfold r₁
        rw [mul_pow, mul_assoc, ← pow_add, ← pow_add,
          show p.1 * p.2 - p.1 - p.2 + (p.1 + p.2) = p.1 * p.2 by omega]
      have hρ_pow : ρ₀ ^ (p.1 * p.2 - p.1 - p.2) ≤ (1 / 4 : ℝ) ^ (p.1 * p.2 - p.1 - p.2) :=
        pow_le_pow_left₀ ρ₀_pos.le ρ₀_lt_quarter.le _
      have hfac' : ((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) ≤ 1 := by
        have h1 : 0 ≤ ((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) := by
          have : (4 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) := by
            have ha' : (2 : ℝ) ≤ p.1 := by exact_mod_cast ha
            have hb' : (2 : ℝ) ≤ p.2 := by exact_mod_cast hb
            nlinarith
          have : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) - 1 := by linarith
          positivity
        exact (mul_le_mul_of_nonneg_left hρ_pow h1).trans hfac
      rw [hpow_split]
      calc
        ((p.1 * p.2 : ℝ) - 1) * (gNat p.1 : ℝ) * (gNat p.2 : ℝ) *
            ((21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2) * (ρ₀ ^ p.1 * ρ₀ ^ p.2))
          = (((p.1 * p.2 : ℝ) - 1) * (21 / 20 : ℝ) ^ (p.1 * p.2) * ρ₀ ^ (p.1 * p.2 - p.1 - p.2)) *
            (((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) := by ring
        _ ≤ 1 * (((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) :=
            mul_le_mul_of_nonneg_right hfac' (by positivity)
        _ = ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2) := one_mul _
    calc
      (∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k)
        ≤ ∑ p ∈ S2, g p := by
          rw [hlhs]
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => ?_)
          have hp' := Finset.mem_product.mp hp
          have ha' : (2 : ℝ) ≤ p.1 := by exact_mod_cast (Finset.mem_Ico.mp hp'.1).1
          have hb' : (2 : ℝ) ≤ p.2 := by exact_mod_cast (Finset.mem_Ico.mp hp'.2).1
          dsimp [g]
          have : (0 : ℝ) ≤ (p.1 : ℝ) * (p.2 : ℝ) - 1 := by nlinarith
          positivity
      _ ≤ ∑ p ∈ S2, ((if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
            (if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
            (if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
            ((gNat p.1 : ℝ) * ρ₀ ^ p.1) * ((gNat p.2 : ℝ) * ρ₀ ^ p.2)) :=
          Finset.sum_le_sum hpoint
      _ = (∑ p ∈ S2, if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) +
          (∑ p ∈ S2, if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
          (∑ p ∈ S2, if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) +
          (∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            sq, Finset.sum_mul_sum, ← Finset.sum_product']
      _ ≤ 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 +
          10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 +
          10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 +
          (27 / 100 : ℝ) ^ 2 := by
          have hi1 : (∑ p ∈ S2, if p = (2, 2) then 3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 else 0) ≤
              3 * (21 / 20 : ℝ) ^ 4 * (1 / 4 : ℝ) ^ 4 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hi2 : (∑ p ∈ S2, if p = (2, 3) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) ≤
              10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hi3 : (∑ p ∈ S2, if p = (3, 2) then 10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 else 0) ≤
              10 * (21 / 20 : ℝ) ^ 6 * (1 / 4 : ℝ) ^ 6 := by
            rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
          have hnn : 0 ≤ ∑ a ∈ Finset.Ico 2 N, (gNat a : ℝ) * ρ₀ ^ a :=
            Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ρ₀_pos.le _)
          have hsq := pow_le_pow_left₀ hnn hS2_sum 2
          linarith
      _ ≤ 1 / 8 := by norm_num
  -- Now relate `∑_{j < M} wBound j * r₁^j` to `4 * ∑_{k ≥ 4} (k - 1) * mNat k * r₁^k ≤ 1 / 2`.
  have hM_sum_sub : Summable fun k : ℕ => ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
    have h0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    exact (hM1.sub h0).congr fun k => by ring
  have hM_tsum_le : (∑' k : ℕ, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
    have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) ≤ 1 / 8 := by
      intro N
      by_cases hN4 : N ≤ 4
      · have h0 : (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [mNat_eq_zero_of_lt_four (by omega)]; simp
        rw [h0]; norm_num
      · have heq : (∑ k ∈ Finset.range N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k) =
            ∑ k ∈ Finset.Ico 4 N, ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
          symm
          apply Finset.sum_subset
          · intro k hk; rw [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
          · intro k hk hnot
            rw [Finset.mem_range] at hk; rw [Finset.mem_Ico] at hnot
            rw [mNat_eq_zero_of_lt_four (by omega)]; simp
        rw [heq]; exact hM_bound N
    exact hM_sum_sub.tsum_le_of_sum_range_le hpart
  have hw_part : ∀ M : ℕ, (∑ j ∈ Finset.range M, wBound j * r₁ ^ j) ≤ 1 / 2 := by
    intro M
    have hj_eq : ∀ j ∈ Finset.Ico 1 M,
        wBound j * r₁ ^ j = 4 * ∑' k : ℕ, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      unfold wBound
      rw [if_neg (by omega), mul_assoc, ← tsum_mul_right]
      congr 1
      have hs0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
        simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
      have hs_ite : Summable fun k : ℕ => if j < k then (mNat k : ℝ) * r₁ ^ k else 0 :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exact le_rfl; positivity) hs0
      rw [← hs_ite.sum_add_tsum_nat_add (j + 1)]
      have hzero : (∑ k ∈ Finset.range (j + 1), if j < k then (mNat k : ℝ) * r₁ ^ k else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_range] at hk; rw [if_neg (by omega)]
      rw [hzero, zero_add]
      apply tsum_congr
      intro k
      rw [if_pos (by omega), mul_assoc, ← pow_add, show k + 1 + j = k + (j + 1) by omega,
        show k + j + 1 = k + (j + 1) by omega]
    have hsplit : (∑ j ∈ Finset.range M, wBound j * r₁ ^ j) =
        ∑ j ∈ Finset.Ico 1 M, wBound j * r₁ ^ j := by
      cases M with
      | zero => simp
      | succ m =>
        symm
        apply Finset.sum_subset
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr hj.2
        · intro j hj hnot
          rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot
          have hj0 : j = 0 := by omega
          subst hj0; simp [wBound]
    rw [hsplit, Finset.sum_congr rfl hj_eq, ← Finset.mul_sum]
    have hs0 : Summable fun k : ℕ => (mNat k : ℝ) * r₁ ^ k := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    have hsum_comm :
        (∑ j ∈ Finset.Ico 1 M, ∑' k : ℕ, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0)) =
        ∑' k : ℕ, ∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) := by
      rw [Summable.tsum_finsetSum]
      intro j _
      exact Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs; exact le_rfl; positivity) hs0
    rw [hsum_comm]
    have hpoint_k : ∀ k : ℕ,
        (∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0)) ≤
        ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by
      intro k
      by_cases hk4 : k < 4
      · rw [mNat_eq_zero_of_lt_four hk4]; simp
      have hcard : ((Finset.Ico 1 M).filter (· < k)).card ≤ k - 1 := by
        have hsub : (Finset.Ico 1 M).filter (· < k) ⊆ Finset.Ico 1 k := by
          intro j hj
          obtain ⟨hjm, hjk⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hjm).1, hjk⟩
        exact (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 k)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (((Finset.Ico 1 M).filter (· < k)).card : ℝ) ≤ (k : ℝ) - 1 := by
        have h1 : (((Finset.Ico 1 M).filter (· < k)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
      calc
        _ ≤ ((k : ℝ) - 1) * ((mNat k : ℝ) * r₁ ^ k) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = ((k : ℝ) - 1) * (mNat k : ℝ) * r₁ ^ k := by ring
    have hs_lhs : Summable fun k : ℕ =>
        ∑ j ∈ Finset.Ico 1 M, (if j < k then (mNat k : ℝ) * r₁ ^ k else 0) :=
      Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        hpoint_k hM_sum_sub
    have hle := (hs_lhs.tsum_le_tsum hpoint_k hM_sum_sub).trans hM_tsum_le
    linarith
  have hsum : Summable fun j : ℕ => wBound j * r₁ ^ j :=
    summable_of_sum_range_le (fun j => mul_nonneg (wBound_nonneg j) (pow_nonneg r₁_pos.le j)) hw_part
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hw_part⟩

/-- Choose `δ₂ ≤ δ₁` so that for all `|θ| ≤ δ₂`, `‖ρRoot θ‖ ≤ r₁` and `103/100 ≤ ‖invρRoot θ‖ * r₁`. -/
lemma exists_δ₂ :
    ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ₀ ∧
      (∀ θ : ℝ, |θ| ≤ δ₂ → ‖ρRoot θ‖ ≤ r₁) ∧
      (∀ θ : ℝ, |θ| ≤ δ₂ → (103 / 100 : ℝ) ≤ ‖invρRoot θ‖ * r₁) ∧
      (∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ θ : ℝ, |θ| ≤ δ₂ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3) := by
  obtain ⟨δ₁, K₃, hδ₁_pos, hδ₁_le, hK3_nn, htaylor⟩ := wRoot_taylor_cubic
  set M_w : ℝ := μVal + (σSqVal / 2) + K₃
  have hMw_pos : 0 < M_w := by dsimp [M_w]; linarith [μVal_pos, σSqVal_pos]
  -- For `|wRoot θ - w₀| ≤ 1/100`, `exp(1/100) ≤ 102/100` and `exp(-1/100) ≥ 99/100`.
  set δ₂ : ℝ := min δ₁ (min 1 (1 / (100 * M_w)))
  have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (lt_min zero_lt_one (div_pos zero_lt_one (by positivity)))
  have hδ₂_le1 : δ₂ ≤ δ₁ := min_le_left _ _
  refine ⟨δ₂, hδ₂_pos, hδ₂_le1.trans hδ₁_le, ?_, ?_, ⟨K₃, hK3_nn, fun θ hθ => htaylor θ (hθ.trans hδ₂_le1)⟩⟩
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθM : |θ| ≤ 1 / (100 * M_w) := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hw_dist : ‖wRoot θ - (w₀ : ℂ)‖ ≤ 1 / 100 := by
      have h1 := htaylor θ (hθ.trans hδ₂_le1)
      have h2 : ‖wApprox θ - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θ| := by
        have hsub : wApprox θ - (w₀ : ℂ) =
            Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
          unfold wApprox; ring
        rw [hsub]
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        calc
          _ ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
            norm_sub_le _ _
          _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
          _ ≤ (μVal + σSqVal / 2) * |θ| := by nlinarith [σSqVal_pos]
      have h3 : |θ| ^ 3 ≤ |θ| := by
        have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
        nlinarith [abs_nonneg θ]
      have htri : ‖wRoot θ - (w₀ : ℂ)‖ ≤ ‖wRoot θ - wApprox θ‖ + ‖wApprox θ - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hMle : M_w * |θ| ≤ 1 / 100 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 100 * M_w by positivity)).mp hθM
        linarith
      dsimp [M_w] at hMle
      nlinarith
    have hre : w₀ - 1 / 100 ≤ (wRoot θ).re := by
      have h1 : |(wRoot θ).re - w₀| ≤ 1 / 100 := by
        calc
          |(wRoot θ).re - w₀| = |(wRoot θ - (w₀ : ℂ)).re| := by simp
          _ ≤ ‖wRoot θ - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 100 := hw_dist
      linarith [(abs_le.mp h1).1]
    unfold ρRoot
    rw [Complex.norm_exp, Complex.neg_re]
    calc
      Real.exp (-(wRoot θ).re) ≤ Real.exp (-(w₀ - 1 / 100)) := Real.exp_le_exp.mpr (by linarith)
      _ = ρ₀ * Real.exp (1 / 100) := by
        rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, exp_neg_w₀]
      _ ≤ ρ₀ * (21 / 20 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ ρ₀_pos.le
        have hb := Real.exp_bound (x := (1 / 100 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
        simp only [pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_one] at hb
        norm_num at hb
        linarith [(abs_le.mp hb).2]
      _ = r₁ := by unfold r₁; ring
  · intro θ hθ
    have hθ1 : |θ| ≤ 1 := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθM : |θ| ≤ 1 / (100 * M_w) := hθ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hw_dist : ‖wRoot θ - (w₀ : ℂ)‖ ≤ 1 / 100 := by
      have h1 := htaylor θ (hθ.trans hδ₂_le1)
      have h2 : ‖wApprox θ - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θ| := by
        have hsub : wApprox θ - (w₀ : ℂ) =
            Complex.I * (μVal : ℂ) * (θ : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2 := by
          unfold wApprox; ring
        rw [hsub]
        have hsq : |θ| ^ 2 ≤ |θ| := by nlinarith [abs_nonneg θ]
        calc
          _ ≤ ‖Complex.I * (μVal : ℂ) * (θ : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θ : ℂ) ^ 2‖ :=
            norm_sub_le _ _
          _ = μVal * |θ| + (σSqVal / 2) * |θ| ^ 2 := by
            simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
          _ ≤ (μVal + σSqVal / 2) * |θ| := by nlinarith [σSqVal_pos]
      have h3 : |θ| ^ 3 ≤ |θ| := by
        have hsq : |θ| ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ]
        nlinarith [abs_nonneg θ]
      have htri : ‖wRoot θ - (w₀ : ℂ)‖ ≤ ‖wRoot θ - wApprox θ‖ + ‖wApprox θ - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hMle : M_w * |θ| ≤ 1 / 100 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 100 * M_w by positivity)).mp hθM
        linarith
      dsimp [M_w] at hMle
      nlinarith
    have hre : w₀ - 1 / 100 ≤ (wRoot θ).re := by
      have h1 : |(wRoot θ).re - w₀| ≤ 1 / 100 := by
        calc
          |(wRoot θ).re - w₀| = |(wRoot θ - (w₀ : ℂ)).re| := by simp
          _ ≤ ‖wRoot θ - (w₀ : ℂ)‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 100 := hw_dist
      linarith [(abs_le.mp h1).1]
    unfold invρRoot
    rw [Complex.norm_exp]
    have hexp_ge : Real.exp (-(1 / 100 : ℝ)) ≥ 99 / 100 := by
      have h1 := Real.add_one_le_exp (-(1 / 100 : ℝ))
      linarith
    have hexp_w0 : Real.exp w₀ = ρ₀⁻¹ := by
      unfold w₀; rw [Real.exp_neg, Real.exp_log ρ₀_pos]
    calc
      (103 / 100 : ℝ) ≤ (99 / 100 : ℝ) * (21 / 20 : ℝ) := by norm_num
      _ = (ρ₀⁻¹ * (99 / 100 : ℝ)) * r₁ := by unfold r₁; field_simp [ρ₀_pos.ne']
      _ ≤ (ρ₀⁻¹ * Real.exp (-(1 / 100 : ℝ))) * r₁ := by
          apply mul_le_mul_of_nonneg_right _ r₁_pos.le
          exact mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr ρ₀_pos.le)
      _ = Real.exp (w₀ - 1 / 100) * r₁ := by
          rw [sub_eq_add_neg, Real.exp_add, hexp_w0]
      _ ≤ Real.exp (wRoot θ).re * r₁ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) r₁_pos.le

def δ₂ : ℝ := exists_δ₂.choose

lemma δ₂_pos : 0 < δ₂ := exists_δ₂.choose_spec.1
lemma δ₂_le_δ₀ : δ₂ ≤ δ₀ := exists_δ₂.choose_spec.2.1
lemma norm_ρRoot_le_r₁ {θ : ℝ} (hθ : |θ| ≤ δ₂) : ‖ρRoot θ‖ ≤ r₁ :=
  exists_δ₂.choose_spec.2.2.1 θ hθ
lemma norm_invρRoot_mul_r₁_ge {θ : ℝ} (hθ : |θ| ≤ δ₂) : (103 / 100 : ℝ) ≤ ‖invρRoot θ‖ * r₁ :=
  exists_δ₂.choose_spec.2.2.2.1 θ hθ
lemma wRoot_taylor_on_δ₂ :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ θ : ℝ, |θ| ≤ δ₂ → ‖wRoot θ - wApprox θ‖ ≤ K₃ * |θ| ^ 3 :=
  exists_δ₂.choose_spec.2.2.2.2

lemma norm_coeff_WSeries_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (j : ℕ) :
    ‖PowerSeries.coeff j (WSeries θ)‖ ≤ wBound j := by
  have hθ0 : |θ| ≤ δ₀ := hθ.trans δ₂_le_δ₀
  unfold WSeries HSeries
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  cases j with
  | zero =>
    simp [hCoeff_zero hθ0, wBound]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sub_zero]
    unfold hCoeff wBound
    rw [if_neg (by omega)]
    have hnorm := summable_hCoeff_terms hθ0 (m + 1)
    have hM_shift : Summable fun k : ℕ => 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by
      have h0 : Summable fun n : ℕ => (mNat n : ℝ) * r₁ ^ n := by
        simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
      have h1 := (summable_nat_add_iff (m + 2)).mpr h0
      have h2 := h1.mul_left (4 * r₁⁻¹ ^ (m + 1))
      refine h2.congr fun k => ?_
      have hr : r₁ ^ (k + (m + 2)) = r₁ ^ (m + 1) * r₁ ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hr, show k + (m + 2) = k + (m + 1) + 1 by omega]
      have hne : r₁ ^ (m + 1) ≠ 0 := pow_ne_zero _ r₁_pos.ne'
      rw [inv_pow]; field_simp
    have hle : ∀ k : ℕ, ‖(-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ ≤
        4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by
      intro k
      rw [coeff_QSeries_ge_two θ (by omega), norm_mul, norm_neg, norm_mul, norm_neg,
        show ‖(4 : ℂ)‖ = 4 by norm_num, norm_pow]
      have hu : ‖Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
      have h1 := norm_mSeq_le hu (k + (m + 1) + 1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hθ) (k + 1)
      calc
        4 * ‖mSeq (Complex.exp (Complex.I * (θ : ℂ))) (k + (m + 1) + 1)‖ * ‖ρRoot θ‖ ^ (k + 1)
          ≤ 4 * (mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
        _ = 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) := by ring
    calc
      ‖∑' k : ℕ, (-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖
        ≤ ∑' k : ℕ, ‖(-PowerSeries.coeff (k + (m + 1) + 1) (QSeries θ)) * ρRoot θ ^ (k + 1)‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' k : ℕ, 4 * ((mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1)) :=
          hnorm.tsum_le_tsum hle hM_shift
      _ = 4 * ∑' k : ℕ, (mNat (k + (m + 1) + 1) : ℝ) * r₁ ^ (k + 1) := tsum_mul_left

lemma coeff_pow_eq_zero_of_const_zero {R : Type*} [CommRing R] {U : PowerSeries R}
    (hU0 : PowerSeries.coeff 0 U = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (U ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases hkn : k = n
    · subst hkn; rw [Nat.sub_self, hU0, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Formal square root `SSeries θ = ∑ cCoeff m * (-WSeries θ)^m` and inverse square root `InvSSeries0`. -/
def SSeries (θ : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), (cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)

def InvSSeries0 : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), (dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)

def geomW0 : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n ((-WSeries 0) ^ m)

lemma coeff_zero_neg_WSeries {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    PowerSeries.coeff 0 (-WSeries θ) = 0 := by
  simp [WSeries, HSeries, hCoeff_zero hθ]

lemma SSeries_sq {θ : ℝ} (hθ : |θ| ≤ δ₀) : SSeries θ * SSeries θ = HSeries θ := by
  set U : PowerSeries ℂ := -WSeries θ
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries hθ
  apply PowerSeries.ext
  intro n
  rw [coeff_mul_range]
  simp only [SSeries, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) =
        ∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_eq_zero_of_const_zero hU0 (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), (cCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (cCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (cCoeff i : ℂ) * (cCoeff j : ℂ) *
            (PowerSeries.coeff k (U ^ i) * PowerSeries.coeff (n - k) (U ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) *
          PowerSeries.coeff n (U ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) *
            PowerSeries.coeff n (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            (cCoeff p.1 : ℂ) * (cCoeff p.2 : ℂ) * PowerSeries.coeff n (U ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (cCoeff i : ℂ) * (cCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) m]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm
      rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ _ hnot
        have hgt : n < i + j := by
          by_contra hle; push Not at hle; apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_pow_eq_zero_of_const_zero hU0 hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  have hc_conv : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), (cCoeff i : ℂ) * (cCoeff (m - i) : ℂ)) =
      if m = 0 then 1 else if m = 1 then -1 else 0 := by
    intro m
    have h := congrArg (PowerSeries.coeff m) cSeriesC_sq
    rw [coeff_mul_range] at h
    simp only [cSeriesC, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_X] at h
    rw [h]
    cases m with
    | zero => simp
    | succ k => cases k <;> simp
  simp_rw [hc_conv]
  cases n with
  | zero =>
    rw [Finset.sum_range_one]
    simp [HSeries, hCoeff_zero hθ]
  | succ k =>
    rw [Finset.sum_range_succ']
    have hrest : (∑ m ∈ Finset.range (k + 1),
        (if m + 1 = 0 then (1 : ℂ) else if m + 1 = 1 then -1 else 0) *
          PowerSeries.coeff (k + 1) (U ^ (m + 1))) = -PowerSeries.coeff (k + 1) U := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
    rw [hrest]
    simp only [ite_true, pow_zero, one_mul, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ite_false, add_zero]
    dsimp [U]; unfold WSeries
    simp [PowerSeries.coeff_one]

lemma InvSSeries0_sq : InvSSeries0 * InvSSeries0 = geomW0 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  set U : PowerSeries ℂ := -WSeries 0
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries h0
  apply PowerSeries.ext; intro n
  rw [coeff_mul_range]
  simp only [InvSSeries0, geomW0, PowerSeries.coeff_mk]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ Finset.range (k + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) =
        ∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    rw [coeff_pow_eq_zero_of_const_zero hU0 (by omega), mul_zero]
  have h1 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (k + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n - k + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) := by
    apply Finset.sum_congr rfl; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hext k (by omega), hext (n - k) (by omega)]
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j))) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j)) := by
    have hmul_sum (k : ℕ) :
        (∑ i ∈ Finset.range (n + 1), (dCoeff i : ℂ) * PowerSeries.coeff k (U ^ i)) *
        (∑ j ∈ Finset.range (n + 1), (dCoeff j : ℂ) * PowerSeries.coeff (n - k) (U ^ j)) =
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (dCoeff i : ℂ) * (dCoeff j : ℂ) *
            (PowerSeries.coeff k (U ^ i) * PowerSeries.coeff (n - k) (U ^ j)) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      ring
    simp_rw [hmul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.mul_sum, ← coeff_mul_range, ← pow_add]
  rw [h2]
  have h3 :
      (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) =
      ∑ m ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ)) *
          PowerSeries.coeff n (U ^ m) := by
    have hdiag :
        (∑ m ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ)) *
            PowerSeries.coeff n (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            (dCoeff p.1 : ℂ) * (dCoeff p.2 : ℂ) * PowerSeries.coeff n (U ^ (p.1 + p.2)) := by
      apply Finset.sum_congr rfl; intro m _
      rw [Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (dCoeff i : ℂ) * (dCoeff j : ℂ) * PowerSeries.coeff n (U ^ (i + j))) m]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_sub_cancel' (by omega)]
    rw [hdiag, ← Finset.sum_biUnion]
    · symm; rw [← Finset.sum_product']
      apply Finset.sum_subset
      · intro ⟨i, j⟩ hij
        obtain ⟨m, hm, hijm⟩ := Finset.mem_biUnion.mp hij
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hijm
        rw [Finset.mem_range] at hm
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro ⟨i, j⟩ _ hnot
        have hgt : n < i + j := by
          by_contra hle; push Not at hle; apply hnot
          exact Finset.mem_biUnion.mpr ⟨i + j, Finset.mem_range.mpr (by omega),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        rw [coeff_pow_eq_zero_of_const_zero hU0 hgt, mul_zero]
    · intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
  rw [h3]
  apply Finset.sum_congr rfl; intro m _
  have hd : ∑ i ∈ Finset.range (m + 1), (dCoeff i : ℂ) * (dCoeff (m - i) : ℂ) = 1 := by
    simpa [coeff_mul_range, dSeriesC] using dSeriesC_sq_coeff m
  rw [hd, one_mul]

lemma HSeries0_mul_geomW0 : HSeries 0 * geomW0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  set U : PowerSeries ℂ := -WSeries 0
  have hU0 : PowerSeries.coeff 0 U = 0 := coeff_zero_neg_WSeries h0
  have hH : HSeries 0 = 1 - U := by dsimp [U]; unfold WSeries; ring
  rw [hH]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, coeff_mul_range]
  simp only [geomW0, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  have hext (k : ℕ) (hk : k ≤ n) :
      (∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
        ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff (n - k) (U ^ m) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro m _ hm; rw [Finset.mem_range] at hm
    exact coeff_pow_eq_zero_of_const_zero hU0 (by omega)
  have h1 :
      (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k U *
        ∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
      ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (U ^ (m + 1)) := by
    have h1a :
        (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k U *
          ∑ m ∈ Finset.range (n - k + 1), PowerSeries.coeff (n - k) (U ^ m)) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff k U * PowerSeries.coeff (n - k) (U ^ m) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [hext k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Finset.mul_sum]
    rw [h1a, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [← coeff_mul_range, ← pow_succ']
  rw [h1, Finset.sum_range_succ (fun m => PowerSeries.coeff n (U ^ (m + 1))) n,
    coeff_pow_eq_zero_of_const_zero hU0 (Nat.lt_succ_self n), add_zero,
    Finset.sum_range_succ' (fun m => PowerSeries.coeff n (U ^ m)) n]
  simp only [pow_zero, PowerSeries.coeff_one]; ring

lemma SSeries0_mul_InvSSeries0 : SSeries 0 * InvSSeries0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  apply eq_of_sq_eq_of_const_one
  · simp [coeff_mul_range, SSeries, InvSSeries0, cCoeff, dCoeff]
  · simp
  · rw [show (SSeries 0 * InvSSeries0) * (SSeries 0 * InvSSeries0) =
        (SSeries 0 * SSeries 0) * (InvSSeries0 * InvSSeries0) by ring,
      SSeries_sq h0, InvSSeries0_sq, HSeries0_mul_geomW0, one_mul]

lemma GSeries_factor {θ : ℝ} (hθ : |θ| ≤ δ₀) :
    1 - PowerSeries.C (2 : ℂ) * GSeries (Complex.exp (Complex.I * (θ : ℂ))) =
      PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ := by
  apply eq_of_sq_eq_of_const_one
  · simp [GSeries, gSeq_zero]
  · simp [coeff_mul_range, cSeriesC, SSeries, cCoeff]
  · rw [GSeries_quad,
      show (PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ) *
          (PowerSeries.rescale (invρRoot θ) cSeriesC * SSeries θ) =
        (PowerSeries.rescale (invρRoot θ) cSeriesC * PowerSeries.rescale (invρRoot θ) cSeriesC) *
          (SSeries θ * SSeries θ) by ring,
      rescale_cSeriesC_sq, SSeries_sq hθ, HSeries_factor hθ]
    rfl

lemma LSeriesC_factor :
    LSeriesC = PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC *
      (InvSSeries0 * (PowerSeries.X + MLSeriesC)) := by
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hG := GSeries_factor h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, invρRoot_zero] at hG
  have hL := LSeriesC_eq
  rw [hG] at hL
  have hmul := congrArg (fun p => PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * InvSSeries0 * p) hL
  have hid : PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * InvSSeries0 *
      (PowerSeries.rescale (ρ₀⁻¹ : ℂ) cSeriesC * SSeries 0) = 1 := by
    calc
      _ = (PowerSeries.rescale (ρ₀⁻¹ : ℂ) cSeriesC * PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC) *
          (SSeries 0 * InvSSeries0) := by ring
      _ = 1 * 1 := by rw [rescale_cSeriesC_mul_dSeriesC, SSeries0_mul_InvSSeries0]
      _ = 1 := one_mul 1
  rw [← mul_assoc, hid, one_mul] at hmul
  rw [hmul]; ring

/- ### Section 5: Uniform `ℓ¹_{r₁}` bounds, transfer lemmas, and Part 1 (linear mean) -/

def L1SummableC (r : ℝ) (f : PowerSeries ℂ) : Prop :=
  Summable fun n : ℕ => ‖PowerSeries.coeff n f‖ * r ^ n

lemma l1C_eval_summable_norm {r : ℝ} {f : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hz : ‖z‖ ≤ r) :
    Summable fun n : ℕ => ‖PowerSeries.coeff n f * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)

lemma l1C_eval_summable {r : ℝ} {f : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hz : ‖z‖ ≤ r) :
    Summable fun n : ℕ => PowerSeries.coeff n f * z ^ n :=
  (l1C_eval_summable_norm hf hz).of_norm

lemma l1C_mul {r : ℝ} (hr : 0 ≤ r) {f g : PowerSeries ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) :
    L1SummableC r (f * g) := by
  refine summable_of_sum_range_le (fun _ => by positivity) (c :=
    (∑' i : ℕ, ‖PowerSeries.coeff i f‖ * r ^ i) * (∑' j : ℕ, ‖PowerSeries.coeff j g‖ * r ^ j)) ?_
  intro N
  have h1 : (∑ n ∈ Finset.range N, ‖PowerSeries.coeff n (f * g)‖ * r ^ n) ≤
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k)) := by
    apply Finset.sum_le_sum; intro n _
    rw [coeff_mul_range]
    calc
      ‖∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖ * r ^ n
        ≤ (∑ k ∈ Finset.range (n + 1), ‖PowerSeries.coeff k f * PowerSeries.coeff (n - k) g‖) * r ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr n)
      _ = ∑ k ∈ Finset.range (n + 1),
            (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [norm_mul, show r ^ n = r ^ k * r ^ (n - k) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
          ring
  have h2 : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
        (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k))) ≤
      (∑ i ∈ Finset.range N, ‖PowerSeries.coeff i f‖ * r ^ i) *
      (∑ j ∈ Finset.range N, ‖PowerSeries.coeff j g‖ * r ^ j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hbi : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          (‖PowerSeries.coeff k f‖ * r ^ k) * (‖PowerSeries.coeff (n - k) g‖ * r ^ (n - k))) =
        ∑ p ∈ (Finset.range N).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          (‖PowerSeries.coeff p.1 f‖ * r ^ p.1) * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro n _
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (‖PowerSeries.coeff i f‖ * r ^ i) * (‖PowerSeries.coeff j g‖ * r ^ j)) n).symm
      · intro n₁ _ n₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
        exact hne (hp1.symm.trans hp2)
    rw [hbi]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
      rw [Finset.mem_range] at hn
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    · intro _ _ _; positivity
  have h3 : (∑ i ∈ Finset.range N, ‖PowerSeries.coeff i f‖ * r ^ i) *
      (∑ j ∈ Finset.range N, ‖PowerSeries.coeff j g‖ * r ^ j) ≤
      (∑' i : ℕ, ‖PowerSeries.coeff i f‖ * r ^ i) * (∑' j : ℕ, ‖PowerSeries.coeff j g‖ * r ^ j) := by
    exact mul_le_mul (hf.sum_le_tsum _ fun _ _ => by positivity)
      (hg.sum_le_tsum _ fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
      (tsum_nonneg fun _ => by positivity)
  exact h1.trans (h2.trans h3)

lemma l1C_eval_mul {r : ℝ} {f g : PowerSeries ℂ} {z : ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) (hz : ‖z‖ ≤ r) :
    (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) =
      (∑' i : ℕ, PowerSeries.coeff i f * z ^ i) * (∑' j : ℕ, PowerSeries.coeff j g * z ^ j) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (l1C_eval_summable_norm hf hz) (l1C_eval_summable_norm hg hz)]
  apply tsum_congr; intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

lemma l1C_one (r : ℝ) : L1SummableC r (1 : PowerSeries ℂ) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_one, hn]

lemma l1C_X (r : ℝ) : L1SummableC r (PowerSeries.X : PowerSeries ℂ) := by
  refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
  simp only [Finset.mem_singleton] at hn
  simp [PowerSeries.coeff_X, hn]

lemma l1C_add {r : ℝ} (hr : 0 ≤ r) {f g : PowerSeries ℂ}
    (hf : L1SummableC r f) (hg : L1SummableC r g) :
    L1SummableC r (f + g) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hf.add hg)
  rw [map_add]
  calc
    ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
      ≤ (‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖) * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr n)
    _ = ‖PowerSeries.coeff n f‖ * r ^ n + ‖PowerSeries.coeff n g‖ * r ^ n := add_mul _ _ _

lemma l1C_MLSeriesC : L1SummableC r₁ MLSeriesC := by
  unfold L1SummableC MLSeriesC
  simpa [PowerSeries.coeff_mk] using summable_mlNat_at_r r₁_pos.le r₁_lt_sqrt_ρ₀

lemma coeff_WBoundSeries_pow_nonneg (m n : ℕ) :
    0 ≤ PowerSeries.coeff n (WBoundSeries ^ m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_nonneg; intro k _
    exact mul_nonneg (ih k) (by simpa [WBoundSeries] using wBound_nonneg (n - k))

lemma norm_coeff_neg_WSeries_pow_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (m n : ℕ) :
    ‖PowerSeries.coeff n ((-WSeries θ) ^ m)‖ ≤ PowerSeries.coeff n (WBoundSeries ^ m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ, coeff_mul_range, coeff_mul_range]
    calc
      ‖∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k ((-WSeries θ) ^ m) * PowerSeries.coeff (n - k) (-WSeries θ)‖
        ≤ ∑ k ∈ Finset.range (n + 1),
            ‖PowerSeries.coeff k ((-WSeries θ) ^ m) * PowerSeries.coeff (n - k) (-WSeries θ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k (WBoundSeries ^ m) * PowerSeries.coeff (n - k) WBoundSeries := by
          apply Finset.sum_le_sum; intro k _
          rw [norm_mul, map_neg, norm_neg]
          exact mul_le_mul (ih k) (by simpa [WBoundSeries] using norm_coeff_WSeries_le hθ (n - k))
            (norm_nonneg _) (coeff_WBoundSeries_pow_nonneg m k)

lemma l1_WBoundSeries_pow (m : ℕ) :
    Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n) ∧
      (∑' n : ℕ, PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n) ≤ (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    have hsum : Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ 0) * r₁ ^ n) := by
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      simp only [Finset.mem_singleton] at hn
      simp [pow_zero, PowerSeries.coeff_one, hn]
    refine ⟨hsum, ?_⟩
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [pow_zero, PowerSeries.coeff_one, hn]
  | succ m ih =>
    obtain ⟨hsum_m, hle_m⟩ := ih
    have hsum_w : Summable (fun j : ℕ => PowerSeries.coeff j WBoundSeries * r₁ ^ j) := by
      simpa [WBoundSeries] using wBound_l1_le_half.1
    have hle_w : (∑' j : ℕ, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤ 1 / 2 := by
      simpa [WBoundSeries] using wBound_l1_le_half.2
    have hpart (N : ℕ) :
        (∑ n ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) ≤
          (1 / 2 : ℝ) ^ (m + 1) := by
      have h1 : (∑ n ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) =
          ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
              (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k)) := by
        apply Finset.sum_congr rfl; intro n _
        rw [pow_succ, coeff_mul_range, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [show r₁ ^ n = r₁ ^ k * r₁ ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
        ring
      have h2 : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
            (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
              (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k))) ≤
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
          (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hbi : (∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              (PowerSeries.coeff k (WBoundSeries ^ m) * r₁ ^ k) *
                (PowerSeries.coeff (n - k) WBoundSeries * r₁ ^ (n - k))) =
            ∑ p ∈ (Finset.range N).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
              (PowerSeries.coeff p.1 (WBoundSeries ^ m) * r₁ ^ p.1) *
                (PowerSeries.coeff p.2 WBoundSeries * r₁ ^ p.2) := by
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro n _
            exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j => (PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
                (PowerSeries.coeff j WBoundSeries * r₁ ^ j)) n).symm
          · intro n₁ _ n₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp1 hp2
            exact hne (hp1.symm.trans hp2)
        rw [hbi]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
          rw [Finset.mem_range] at hn
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpn
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        · intro p _ _
          exact mul_nonneg
            (mul_nonneg (coeff_WBoundSeries_pow_nonneg m p.1) (pow_nonneg r₁_pos.le _))
            (mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg p.2) (pow_nonneg r₁_pos.le _))
      have h3 : (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) *
          (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤
          (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := by
        have hm1 : (∑ i ∈ Finset.range N, PowerSeries.coeff i (WBoundSeries ^ m) * r₁ ^ i) ≤
            (1 / 2 : ℝ) ^ m :=
          (hsum_m.sum_le_tsum _ fun i _ =>
            mul_nonneg (coeff_WBoundSeries_pow_nonneg m i) (pow_nonneg r₁_pos.le _)).trans hle_m
        have hw1 : (∑ j ∈ Finset.range N, PowerSeries.coeff j WBoundSeries * r₁ ^ j) ≤ 1 / 2 :=
          (hsum_w.sum_le_tsum _ fun j _ =>
            mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg j) (pow_nonneg r₁_pos.le _)).trans hle_w
        exact mul_le_mul hm1 hw1
          (Finset.sum_nonneg fun j _ =>
            mul_nonneg (by simpa [WBoundSeries] using wBound_nonneg j) (pow_nonneg r₁_pos.le _))
          (by positivity)
      rw [h1, pow_succ]
      exact h2.trans h3
    have hsum_succ : Summable (fun n : ℕ => PowerSeries.coeff n (WBoundSeries ^ (m + 1)) * r₁ ^ n) :=
      summable_of_sum_range_le
        (fun n => mul_nonneg (coeff_WBoundSeries_pow_nonneg (m + 1) n) (pow_nonneg r₁_pos.le _))
        hpart
    exact ⟨hsum_succ, hsum_succ.tsum_le_of_sum_range_le hpart⟩

lemma abs_cCoeff_le_dCoeff (m : ℕ) : |cCoeff m| ≤ dCoeff m := by
  cases m with
  | zero => simp [cCoeff, dCoeff]
  | succ k =>
    have hk : 1 ≤ k + 1 := by omega
    rw [abs_of_neg (cCoeff_neg hk), dCoeff_eq_mul_neg_cCoeff hk]
    have h1 : (1 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    have h2 : 0 < -cCoeff (k + 1) := neg_pos.mpr (cCoeff_neg hk)
    nlinarith

def sBound (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), |cCoeff m| * PowerSeries.coeff n (WBoundSeries ^ m)

def dBound (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m)

lemma sBound_nonneg (n : ℕ) : 0 ≤ sBound n :=
  Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (coeff_WBoundSeries_pow_nonneg m n)

lemma dBound_nonneg (n : ℕ) : 0 ≤ dBound n :=
  Finset.sum_nonneg fun m _ => mul_nonneg (dCoeff_pos m).le (coeff_WBoundSeries_pow_nonneg m n)

lemma sBound_le_dBound (n : ℕ) : sBound n ≤ dBound n :=
  Finset.sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_right (abs_cCoeff_le_dCoeff m) (coeff_WBoundSeries_pow_nonneg m n)

lemma sum_dBound_r₁_le (N : ℕ) : (∑ n ∈ Finset.range N, dBound n * r₁ ^ n) ≤ 2 := by
  have h1 : (∑ n ∈ Finset.range N, dBound n * r₁ ^ n) ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
    apply Finset.sum_le_sum; intro n hn
    have hn' := Finset.mem_range.mp hn
    unfold dBound
    rw [Finset.sum_mul]
    calc
      ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n
        ≤ ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
          apply Finset.sum_le_sum; intro m _
          have hnn : 0 ≤ PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n :=
            mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)
          have := mul_le_mul_of_nonneg_right (dCoeff_le_one m) hnn
          simpa [mul_assoc] using this
      _ ≤ ∑ m ∈ Finset.range N, PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun m _ _ => mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)
  calc
    (∑ n ∈ Finset.range N, dBound n * r₁ ^ n)
      ≤ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          PowerSeries.coeff n (WBoundSeries ^ m) * r₁ ^ n := by
        rw [Finset.sum_comm]; exact h1
    _ ≤ ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m := by
        apply Finset.sum_le_sum; intro m _
        obtain ⟨hsm, hlem⟩ := l1_WBoundSeries_pow m
        exact (hsm.sum_le_tsum _ fun n _ =>
          mul_nonneg (coeff_WBoundSeries_pow_nonneg m n) (pow_nonneg r₁_pos.le _)).trans hlem
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
    _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma summable_dBound_r₁ : Summable fun n : ℕ => dBound n * r₁ ^ n :=
  summable_of_sum_range_le (fun n => mul_nonneg (dBound_nonneg n) (pow_nonneg r₁_pos.le _))
    sum_dBound_r₁_le

lemma summable_sBound_r₁ : Summable fun n : ℕ => sBound n * r₁ ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (sBound_nonneg n) (pow_nonneg r₁_pos.le _))
    (fun n => mul_le_mul_of_nonneg_right (sBound_le_dBound n) (pow_nonneg r₁_pos.le _))
    summable_dBound_r₁

lemma tsum_sBound_r₁_le : (∑' n : ℕ, sBound n * r₁ ^ n) ≤ 2 :=
  (summable_sBound_r₁.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (sBound_le_dBound n) (pow_nonneg r₁_pos.le _))
    summable_dBound_r₁).trans (summable_dBound_r₁.tsum_le_of_sum_range_le sum_dBound_r₁_le)

lemma norm_coeff_SSeries_le {θ : ℝ} (hθ : |θ| ≤ δ₂) (n : ℕ) :
    ‖PowerSeries.coeff n (SSeries θ)‖ ≤ sBound n := by
  unfold SSeries sBound
  rw [PowerSeries.coeff_mk]
  calc
    ‖∑ m ∈ Finset.range (n + 1), (cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(cCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries θ) ^ m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), |cCoeff m| * PowerSeries.coeff n (WBoundSeries ^ m) := by
        apply Finset.sum_le_sum; intro m _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_coeff_neg_WSeries_pow_le hθ m n) (abs_nonneg _)

lemma l1C_SSeries {θ : ℝ} (hθ : |θ| ≤ δ₂) : L1SummableC r₁ (SSeries θ) := by
  have hr1 := r₁_pos
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (norm_coeff_SSeries_le hθ n) (pow_nonneg r₁_pos.le _))
    summable_sBound_r₁

lemma l1C_InvSSeries0 : L1SummableC r₁ InvSSeries0 := by
  have hr1 := r₁_pos
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_dBound_r₁
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg r₁_pos.le _)
  unfold InvSSeries0 dBound
  rw [PowerSeries.coeff_mk]
  calc
    ‖∑ m ∈ Finset.range (n + 1), (dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖(dCoeff m : ℂ) * PowerSeries.coeff n ((-WSeries 0) ^ m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1), dCoeff m * PowerSeries.coeff n (WBoundSeries ^ m) := by
        apply Finset.sum_le_sum; intro m _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dCoeff_pos m)]
        exact mul_le_mul_of_nonneg_left (norm_coeff_neg_WSeries_pow_le h0 m n) (dCoeff_pos m).le

lemma l1C_HSeries0 : L1SummableC r₁ (HSeries 0) := by
  have hr1 := r₁_pos
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  have hW : L1SummableC r₁ (WSeries 0) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (norm_coeff_WSeries_le h0 n) (pow_nonneg r₁_pos.le _))
      wBound_l1_le_half.1
  have hH : HSeries 0 = 1 + WSeries 0 := by unfold WSeries; ring
  rw [hH]
  exact l1C_add r₁_pos.le (l1C_one r₁) hW

lemma double_tsum_add_one_eq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable fun m : ℕ => (m : ℝ) * a m) :
    (∑' j : ℕ, ∑' k : ℕ, a (k + j + 1)) = ∑' m : ℕ, (m : ℝ) * a m := by
  have hrow_sum (j : ℕ) : Summable fun k : ℕ => a (k + j + 1) := by
    have h1 : Summable fun m : ℕ => a (m + 1) := by
      refine Summable.of_nonneg_of_le (fun _ => ha _) (fun m => ?_)
        ((summable_nat_add_iff 1).mpr hsum)
      have hge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
      nlinarith [ha (m + 1)]
    have h2 := (summable_nat_add_iff j).mpr h1
    refine h2.congr fun k => rfl
  have hupper_row (N : ℕ) :
      (∑ j ∈ Finset.range N, ∑' k : ℕ, a (k + j + 1)) ≤ ∑' m : ℕ, (m : ℝ) * a m := by
    rw [← Summable.tsum_finsetSum (fun j _ => hrow_sum j)]
    refine (summable_sum fun j _ => hrow_sum j).tsum_le_of_sum_range_le fun K => ?_
    rw [Finset.sum_comm]
    have hsub : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range K, a (k + j + 1)) ≤
        ∑ m ∈ Finset.range (N + K + 1), (m : ℝ) * a m := by
      have hfib : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range K, a (k + j + 1)) =
          ∑ m ∈ Finset.range (N + K + 1),
            ∑ p ∈ ((Finset.range N).product (Finset.range K)).filter (fun p => p.2 + p.1 + 1 = m),
              a m := by
        rw [← Finset.sum_product', ← Finset.product_eq_sprod]
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.2 + p.1 + 1)
          (t := Finset.range (N + K + 1))]
        · apply Finset.sum_congr rfl; intro m _
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        · intro p hp
          rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          exact Finset.mem_range.mpr (by omega)
      rw [hfib]
      apply Finset.sum_le_sum; intro m _
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (ha m)
      have hcard : (((Finset.range N).product (Finset.range K)).filter
          (fun p => p.2 + p.1 + 1 = m)).card ≤ m := by
        have hsub' : ((Finset.range N).product (Finset.range K)).filter (fun p => p.2 + p.1 + 1 = m) ⊆
            (Finset.range m).image (fun j => (j, m - 1 - j)) := by
          intro ⟨j, k⟩ hp
          have hpm := (Finset.mem_filter.mp hp).2
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega),
            Prod.ext rfl (by omega)⟩
        exact (Finset.card_le_card hsub').trans (Finset.card_image_le.trans (by simp))
      exact_mod_cast hcard
    exact hsub.trans (hsum.sum_le_tsum _ fun m _ => mul_nonneg (Nat.cast_nonneg _) (ha m))
  have houter_sum : Summable fun j : ℕ => ∑' k : ℕ, a (k + j + 1) :=
    summable_of_sum_range_le (fun j => tsum_nonneg fun k => ha _) hupper_row
  apply le_antisymm
  · exact houter_sum.tsum_le_of_sum_range_le hupper_row
  · refine hsum.tsum_le_of_sum_range_le fun M => ?_
    have hlow : (∑ m ∈ Finset.range M, (m : ℝ) * a m) =
        ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1) := by
      have h1 : (∑ m ∈ Finset.range M, (m : ℝ) * a m) =
          ∑ m ∈ Finset.range M, ∑ _j ∈ Finset.range m, a m := by
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1]
      have h2 : (∑ m ∈ Finset.range M, ∑ _j ∈ Finset.range m, a m) =
          ∑ p ∈ ((Finset.range M).product (Finset.range M)).filter (fun p => p.1 < p.2), a p.2 := by
        rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [← Finset.sum_filter]
        congr 1
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have h3 : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1)) =
          ∑ p ∈ ((Finset.range M).product (Finset.range M)).filter (fun p => p.1 < p.2), a p.2 := by
        rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun k => k + j + 1) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro k₁ _ k₂ _ h; dsimp at h; omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm
          exact ⟨m - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
        · intro k _; rfl
      rw [h2, h3]
    rw [hlow]
    calc
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (M - 1 - j), a (k + j + 1)
        ≤ ∑ j ∈ Finset.range M, ∑' k : ℕ, a (k + j + 1) :=
          Finset.sum_le_sum fun j _ => (hrow_sum j).sum_le_tsum _ fun _ _ => ha _
      _ ≤ ∑' j : ℕ, ∑' k : ℕ, a (k + j + 1) :=
          houter_sum.sum_le_tsum _ fun _ _ => tsum_nonneg fun _ => ha _

lemma HSeries0_eval :
    (∑' j : ℕ, PowerSeries.coeff j (HSeries 0) * (ρ₀ : ℂ) ^ j) = (AVal : ℂ) := by
  have hρp := ρ₀_pos
  let qPos : ℕ → ℝ := fun m => if m = 1 then 4 else if 2 ≤ m then 4 * (mNat m : ℝ) else 0
  have hqPos_nn : ∀ m, 0 ≤ qPos m * ρ₀ ^ m := by
    intro m; dsimp [qPos]; split_ifs <;> positivity
  have hqPos_eq : ∀ m, 1 ≤ m → -PowerSeries.coeff m (QSeries 0) = (qPos m : ℂ) := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      rw [coeff_QSeries_one 0]; dsimp [qPos]; simp
    · have hm2 : 2 ≤ m := by omega
      rw [coeff_QSeries_ge_two 0 hm2]; dsimp [qPos]
      simp only [hm1, hm2, ite_false, ite_true, mul_zero, Complex.exp_zero, mSeq_one_arg]
      push_cast; ring
  have hM1 : Summable fun m : ℕ => (m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m := by
    simpa [pow_one] using summable_poly_mNat 1 ρ₀_pos.le ρ₀_lt_sqrt_ρ₀
  have hqSum : Summable fun m : ℕ => (m : ℝ) * (qPos m * ρ₀ ^ m) := by
    have hdom : Summable fun m : ℕ =>
        (if m = 1 then 4 * ρ₀ else 0) + 4 * ((m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m) := by
      refine Summable.add ?_ (hM1.mul_left 4)
      refine summable_of_ne_finset_zero (s := {1}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      simp [hm]
    refine hdom.congr fun m => ?_
    dsimp [qPos]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; simp [mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
      · have hm2 : 2 ≤ m := by omega
        simp only [hm1, hm2, ite_false, ite_true, zero_add]
        ring
  have hterm (j : ℕ) :
      PowerSeries.coeff j (HSeries 0) * (ρ₀ : ℂ) ^ j =
        ((∑' k : ℕ, qPos (k + j + 1) * ρ₀ ^ (k + j + 1) : ℝ) : ℂ) := by
    unfold HSeries
    rw [PowerSeries.coeff_mk, hCoeff, ← tsum_mul_right, Complex.ofReal_tsum]
    apply tsum_congr; intro k
    rw [ρRoot_zero, hqPos_eq (k + j + 1) (by omega)]
    rw [show (k + j + 1 : ℕ) = (k + 1) + j by omega, pow_add]
    push_cast; ring
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, double_tsum_add_one_eq hqPos_nn hqSum]
  congr 1
  have hsplit : (∑' m : ℕ, (m : ℝ) * (qPos m * ρ₀ ^ m)) =
      (∑' m : ℕ, (if m = 1 then 4 * ρ₀ else 0)) +
      (∑' m : ℕ, 4 * ((m : ℝ) * (mNat m : ℝ) * ρ₀ ^ m)) := by
    rw [← Summable.tsum_add]
    · apply tsum_congr; intro m; dsimp [qPos]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · by_cases hm1 : m = 1
        · subst hm1; simp [mNat_eq_zero_of_lt_four (by omega : 1 < 4)]
        · have hm2 : 2 ≤ m := by omega
          simp only [hm1, hm2, ite_false, ite_true, zero_add]; ring
    · refine summable_of_ne_finset_zero (s := {1}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm; simp [hm]
    · exact hM1.mul_left 4
  have hpt1 : (∑' m : ℕ, (if m = 1 then 4 * ρ₀ else 0)) = 4 * ρ₀ := by
    rw [tsum_eq_single 1]
    · simp
    · intro m hm; simp [hm]
  rw [hsplit, hpt1, tsum_mul_left]
  unfold AVal; ring

def S0Eval : ℂ := ∑' n : ℕ, PowerSeries.coeff n (SSeries 0) * (ρ₀ : ℂ) ^ n
def InvS0Eval : ℂ := ∑' n : ℕ, PowerSeries.coeff n InvSSeries0 * (ρ₀ : ℂ) ^ n

lemma norm_ρ₀_le_r₁ : ‖(ρ₀ : ℂ)‖ ≤ r₁ := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
  unfold r₁; linarith [ρ₀_pos]

lemma S0Eval_mul_InvS0Eval : S0Eval * InvS0Eval = 1 := by
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  unfold S0Eval InvS0Eval
  rw [← l1C_eval_mul (l1C_SSeries h0) l1C_InvSSeries0 norm_ρ₀_le_r₁, SSeries0_mul_InvSSeries0]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [PowerSeries.coeff_one, hn]

lemma S0Eval_ne_zero : S0Eval ≠ 0 :=
  left_ne_zero_of_mul_eq_one S0Eval_mul_InvS0Eval

lemma S0Eval_sq : S0Eval * S0Eval = (AVal : ℂ) := by
  have h0 : |(0 : ℝ)| ≤ δ₂ := by simpa using δ₂_pos.le
  have h0' : |(0 : ℝ)| ≤ δ₀ := h0.trans δ₂_le_δ₀
  unfold S0Eval
  rw [← l1C_eval_mul (l1C_SSeries h0) (l1C_SSeries h0) norm_ρ₀_le_r₁, SSeries_sq h0', HSeries0_eval]

lemma X_add_MLSeriesC_eval :
    (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X + MLSeriesC) * (ρ₀ : ℂ) ^ n) =
      ((BVal / 4 : ℝ) : ℂ) := by
  have hsumX := l1C_eval_summable (l1C_X r₁) norm_ρ₀_le_r₁
  have hsumM := l1C_eval_summable l1C_MLSeriesC norm_ρ₀_le_r₁
  have hadd : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X + MLSeriesC) * (ρ₀ : ℂ) ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * (ρ₀ : ℂ) ^ n) +
      (∑' n : ℕ, PowerSeries.coeff n MLSeriesC * (ρ₀ : ℂ) ^ n) := by
    rw [← hsumX.tsum_add hsumM]
    apply tsum_congr; intro n
    rw [map_add, add_mul]
  rw [hadd]
  have hX : (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * (ρ₀ : ℂ) ^ n) = (ρ₀ : ℂ) := by
    rw [tsum_eq_single 1]
    · simp
    · intro n hn; simp [PowerSeries.coeff_X, hn]
  have hM : (∑' n : ℕ, PowerSeries.coeff n MLSeriesC * (ρ₀ : ℂ) ^ n) =
      ((∑' n : ℕ, (mlNat n : ℝ) * ρ₀ ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr; intro n
    unfold MLSeriesC; simp
  rw [hX, hM]
  unfold BVal
  push_cast; ring

lemma tendsto_sq_mul_pow_half_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * q ^ (n / 2)) atTop (𝓝 0) := by
  have hinv : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
  have hbase : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 / (q⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 hinv
  have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; exact ⟨2 * b, fun n hn => by omega⟩
  have hcomp := (hbase.comp hdiv).const_mul (9 : ℝ)
  rw [mul_zero] at hcomp
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hcomp
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_le : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  have hsq : (n : ℝ) ^ 2 ≤ 9 * ((n / 2 : ℕ) : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
    nlinarith
  have hqpow : q ^ (n / 2) = ((q⁻¹) ^ (n / 2))⁻¹ := by rw [inv_pow, inv_inv]
  dsimp [Function.comp]
  rw [hqpow, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

lemma tendsto_mul_rescale_dSeriesC {g : PowerSeries ℂ} (hg : L1SummableC r₁ g) :
    Tendsto (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC * g) /
          ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))
      atTop (𝓝 (∑' k : ℕ, PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) := by
  let head : ℕ → ℕ → ℂ := fun n k =>
    if k ≤ n / 2 then
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)
    else 0
  let tail : ℕ → ℂ := fun n =>
    ∑ k ∈ Finset.Ioc (n / 2) n,
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)
  have hhead_tendsto : Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop
      (𝓝 (∑' k : ℕ, PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) := by
    refine tendsto_tsum_of_dominated_convergence (hg.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ => ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) atTop
          (𝓝 (((1 : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_dCoeff_ratio k)).mul
          tendsto_const_nhds
      rw [Complex.ofReal_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp [head]; rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2] with n hn k
      have hr1 := r₁_pos
      have hρp := ρ₀_pos
      dsimp [head]
      split_ifs with hk
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos]
        have h1 := abs_dCoeff_ratio_le_four hn hk
        have h2 : ρ₀ ^ k ≤ r₁ ^ k := pow_le_pow_left₀ ρ₀_pos.le (by unfold r₁; linarith [ρ₀_pos]) k
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity) (by norm_num)
      · rw [norm_zero]; positivity
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hr1 := r₁_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := ∑' k : ℕ, ‖PowerSeries.coeff k g‖ * r₁ ^ k
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => by positivity
    have hq0 : (0 : ℝ) < 20 / 21 := by norm_num
    have hq1 : (20 / 21 : ℝ) < 1 := by norm_num
    have hlim : Tendsto (fun n : ℕ => (2 * M) * ((n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_sq_mul_pow_half_zero hq0 hq1).const_mul (2 * M)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp [tail]
    have hdn : 1 / (2 * (n : ℝ) ^ 2) ≤ dCoeff n := dCoeff_lower (by omega)
    have hinv_dn : (dCoeff n)⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ (dCoeff_pos n) (by positivity)]
      simpa [one_div] using hdn
    have hρr : ρ₀ = (20 / 21 : ℝ) * r₁ := by unfold r₁; ring
    calc
      ‖∑ k ∈ Finset.Ioc (n / 2) n,
          ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)‖
        ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            ‖((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos ρ₀_pos, hρr, mul_pow]
          have hrat : |dCoeff (n - k) / dCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
            rw [abs_of_pos (div_pos (dCoeff_pos _) (dCoeff_pos _)), div_eq_mul_inv]
            calc
              dCoeff (n - k) * (dCoeff n)⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
                mul_le_mul (dCoeff_le_one _) hinv_dn (inv_nonneg.mpr (dCoeff_pos _).le) zero_le_one
              _ = 2 * (n : ℝ) ^ 2 := one_mul _
          have hpow : (20 / 21 : ℝ) ^ k ≤ (20 / 21 : ℝ) ^ (n / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          calc
            |dCoeff (n - k) / dCoeff n| * (‖PowerSeries.coeff k g‖ * ((20 / 21 : ℝ) ^ k * r₁ ^ k))
              = (|dCoeff (n - k) / dCoeff n| * (20 / 21 : ℝ) ^ k) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) := by ring
            _ ≤ (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * (‖PowerSeries.coeff k g‖ * r₁ ^ k) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hrat hpow (by positivity) (by positivity)) (by positivity)
      _ = (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) *
            ∑ k ∈ Finset.Ioc (n / 2) n, ‖PowerSeries.coeff k g‖ * r₁ ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) * M :=
          mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
      _ = (2 * M) * ((n : ℝ) ^ 2 * (20 / 21 : ℝ) ^ (n / 2)) := by ring
  have hsum := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) = ∑ k ∈ Finset.range (n / 2 + 1),
      ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl; intro k hk
      dsimp [head]; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk
      dsimp [head]; rw [if_neg (by rw [Finset.mem_range] at hk; omega)]
  rw [hhead_fin]
  dsimp [tail]
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1),
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) +
      (∑ k ∈ Finset.Ioc (n / 2) n,
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((dCoeff (n - k) / dCoeff n : ℝ) : ℂ) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  rw [hsplit]
  rw [coeff_mul_range, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k => PowerSeries.coeff k (PowerSeries.rescale (ρ₀⁻¹ : ℂ) dSeriesC) *
    PowerSeries.coeff (n - k) g / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) (n + 1)]
  apply Finset.sum_congr rfl; intro k hk
  have hk' := Finset.mem_range.mp hk
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, coeff_rescale_eq]
  simp only [dSeriesC, PowerSeries.coeff_mk, Complex.ofReal_div]
  have hdn0 : (dCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dCoeff_pos n).ne'
  have hρ0 : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ρ₀_pos.ne'
  have hpow : (ρ₀⁻¹ : ℂ) ^ (n - k) / (ρ₀⁻¹ : ℂ) ^ n = (ρ₀ : ℂ) ^ k := by
    rw [show (ρ₀⁻¹ : ℂ) ^ n = (ρ₀⁻¹ : ℂ) ^ (n - k) * (ρ₀⁻¹ : ℂ) ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : (ρ₀⁻¹ : ℂ) ^ (n - k) ≠ 0 := pow_ne_zero _ (inv_ne_zero hρ0)
    have h2 : (ρ₀⁻¹ : ℂ) ^ k = ((ρ₀ : ℂ) ^ k)⁻¹ := inv_pow (ρ₀ : ℂ) k
    rw [div_mul_eq_div_div, div_self h1, h2, one_div, inv_inv]
  symm
  calc
    (dCoeff (n - k) : ℂ) * (ρ₀⁻¹ : ℂ) ^ (n - k) * PowerSeries.coeff k g /
        ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)
      = ((dCoeff (n - k) : ℂ) / (dCoeff n : ℂ)) *
          (PowerSeries.coeff k g * ((ρ₀⁻¹ : ℂ) ^ (n - k) / (ρ₀⁻¹ : ℂ) ^ n)) := by ring
    _ = ((dCoeff (n - k) : ℂ) / (dCoeff n : ℂ)) * (PowerSeries.coeff k g * (ρ₀ : ℂ) ^ k) := by
          rw [hpow]

lemma tendsto_wRoot_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n => wRoot (θSeq n)) atTop (𝓝 (w₀ : ℂ)) := by
  obtain ⟨K₃, hK3_nn, htaylor⟩ := wRoot_taylor_on_δ₂
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => (K₃ + μVal + σSqVal / 2) * |θSeq n|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |θSeq n|) atTop (𝓝 0) := by
      have h := continuous_abs.continuousAt.tendsto.comp hθ
      simpa [Function.comp_def] using h
    simpa using h0.const_mul (K₃ + μVal + σSqVal / 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hev : ∀ᶠ n in atTop, |θSeq n| ≤ min δ₂ 1 := by
    have hball : Metric.ball (0 : ℝ) (min δ₂ 1) ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 (lt_min δ₂_pos zero_lt_one)
    filter_upwards [hθ hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  filter_upwards [hev] with n hn
  have hδ : |θSeq n| ≤ δ₂ := hn.trans (min_le_left _ _)
  have h1 : |θSeq n| ≤ 1 := hn.trans (min_le_right _ _)
  have hsq : |θSeq n| ^ 2 ≤ |θSeq n| := by nlinarith [abs_nonneg (θSeq n)]
  have hcub : |θSeq n| ^ 3 ≤ |θSeq n| := by nlinarith [abs_nonneg (θSeq n)]
  have happrox : ‖wApprox (θSeq n) - (w₀ : ℂ)‖ ≤ (μVal + σSqVal / 2) * |θSeq n| := by
    have hsub : wApprox (θSeq n) - (w₀ : ℂ) =
        Complex.I * (μVal : ℂ) * (θSeq n : ℂ) - ((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hsub]
    calc
      _ ≤ ‖Complex.I * (μVal : ℂ) * (θSeq n : ℂ)‖ + ‖((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2‖ :=
        norm_sub_le _ _
      _ = μVal * |θSeq n| + (σSqVal / 2) * |θSeq n| ^ 2 := by
        simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos μVal_pos, abs_of_pos (half_pos σSqVal_pos)]
      _ ≤ (μVal + σSqVal / 2) * |θSeq n| := by nlinarith [σSqVal_pos]
  calc
    ‖wRoot (θSeq n) - (w₀ : ℂ)‖
      ≤ ‖wRoot (θSeq n) - wApprox (θSeq n)‖ + ‖wApprox (θSeq n) - (w₀ : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K₃ * |θSeq n| ^ 3 + (μVal + σSqVal / 2) * |θSeq n| :=
        add_le_add (htaylor _ hδ) happrox
    _ ≤ (K₃ + μVal + σSqVal / 2) * |θSeq n| := by nlinarith

lemma tendsto_ρRoot_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n => ρRoot (θSeq n)) atTop (𝓝 (ρ₀ : ℂ)) := by
  have h := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp
    (tendsto_wRoot_of_tendsto_zero hθ)
  simpa [ρRoot, cexp_neg_w₀, Function.comp_def] using h

lemma tendsto_mSeq_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => mSeq (Complex.exp (Complex.I * (θSeq n : ℂ))) m) atTop (𝓝 (mNat m : ℂ)) := by
  have hexp : Tendsto (fun n => Complex.exp (Complex.I * (θSeq n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
    have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hθ
  rw [← mSeq_one_arg]
  unfold mSeq
  exact tendsto_finsetSum (mulPairs m) fun p _ => hexp.pow _

lemma tendsto_hCoeff_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun n => hCoeff (θSeq n) j) atTop (𝓝 (hCoeff 0 j)) := by
  unfold hCoeff
  let bound : ℕ → ℝ := fun k =>
    4 * (if k + j + 1 = 1 then 1 else (mNat (k + j + 1) : ℝ)) * r₁ ^ (k + 1)
  have hsum_bound : Summable bound := by
    have hM0 : Summable fun m : ℕ => (mNat m : ℝ) * r₁ ^ m := by
      simpa using summable_poly_mNat 0 r₁_pos.le r₁_lt_sqrt_ρ₀
    have hM1 : Summable fun k : ℕ => 4 * ((mNat (k + j + 1) : ℝ) * r₁ ^ (k + 1)) := by
      have hshift := (summable_nat_add_iff (j + 1)).mpr hM0
      refine (hshift.mul_left (4 * r₁⁻¹ ^ j)).congr fun k => ?_
      have hr : r₁ ^ (k + (j + 1)) = r₁ ^ j * r₁ ^ (k + 1) := by rw [← pow_add]; congr 1; omega
      rw [hr, show k + (j + 1) = k + j + 1 by omega, inv_pow]
      have hne : r₁ ^ j ≠ 0 := pow_ne_zero _ r₁_pos.ne'
      field_simp
    have hpt : Summable fun k : ℕ => if k + j + 1 = 1 then 4 * r₁ ^ (k + 1) else 0 := by
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      simp only [Finset.mem_singleton] at hk
      rw [if_neg (by omega)]
    refine (hpt.add hM1).congr fun k => ?_
    dsimp [bound]
    split_ifs with h1
    · have hm : mNat (k + j + 1) = 0 := by rw [h1]; exact mNat_eq_zero_of_lt_four (by omega)
      simp [hm]
    · ring
  refine tendsto_tsum_of_dominated_convergence hsum_bound ?_ ?_
  · intro k
    have hρ := (tendsto_ρRoot_of_tendsto_zero hθ).pow (k + 1)
    rw [← ρRoot_zero] at hρ
    have hQ : Tendsto (fun n => -PowerSeries.coeff (k + j + 1) (QSeries (θSeq n))) atTop
        (𝓝 (-PowerSeries.coeff (k + j + 1) (QSeries 0))) := by
      by_cases h1 : k + j + 1 = 1
      · simp only [h1, coeff_QSeries_one]
        have hexp : Tendsto (fun n => Complex.exp (Complex.I * (θSeq n : ℂ))) atTop (𝓝 (1 : ℂ)) := by
          have hc : Continuous fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hθ
        simpa using (hexp.const_mul (-4 : ℂ)).neg
      · have h2 : 2 ≤ k + j + 1 := by omega
        simp only [coeff_QSeries_ge_two _ h2]
        have hm := tendsto_mSeq_of_tendsto_zero hθ (k + j + 1)
        simpa [mSeq_one_arg] using (hm.const_mul (-4 : ℂ)).neg
    exact hQ.mul hρ
  · have hev : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
      have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
      filter_upwards [hθ hball] with n hn
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
      exact hn.le
    filter_upwards [hev] with n hn k
    rw [norm_mul, norm_neg, norm_pow]
    dsimp [bound]
    have hρle : ‖ρRoot (θSeq n)‖ ^ (k + 1) ≤ r₁ ^ (k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hn) _
    have hu : ‖Complex.exp (Complex.I * (θSeq n : ℂ))‖ ≤ 1 := by rw [Complex.norm_exp]; simp
    split_ifs with h1
    · rw [h1, coeff_QSeries_one, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      have hu1 : ‖Complex.exp (Complex.I * (θSeq n : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [hu1, mul_one]
      exact mul_le_mul_of_nonneg_left hρle (by norm_num)
    · have h2 : 2 ≤ k + j + 1 := by omega
      rw [coeff_QSeries_ge_two _ h2, norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_mSeq_le hu _) (by norm_num))
        hρle (by positivity) (by positivity)

lemma tendsto_coeff_SSeries_of_tendsto_zero {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => PowerSeries.coeff k (SSeries (θSeq n))) atTop
      (𝓝 (PowerSeries.coeff k (SSeries 0))) := by
  have hW (j : ℕ) : Tendsto (fun n => PowerSeries.coeff j (-WSeries (θSeq n))) atTop
      (𝓝 (PowerSeries.coeff j (-WSeries 0))) := by
    unfold WSeries HSeries
    simp only [map_neg, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    exact ((tendsto_hCoeff_of_tendsto_zero hθ j).sub tendsto_const_nhds).neg
  have hpow (m : ℕ) : ∀ j : ℕ,
      Tendsto (fun n => PowerSeries.coeff j ((-WSeries (θSeq n)) ^ m)) atTop
        (𝓝 (PowerSeries.coeff j ((-WSeries 0) ^ m))) := by
    induction m with
    | zero => intro j; simp [pow_zero]
    | succ m ih =>
      intro j
      simp_rw [pow_succ, coeff_mul_range]
      exact tendsto_finsetSum (Finset.range (j + 1)) fun i _ => (ih i).mul (hW (j - i))
  unfold SSeries
  simp only [PowerSeries.coeff_mk]
  exact tendsto_finsetSum (Finset.range (k + 1)) fun m _ => (hpow m k).const_mul _

lemma tendsto_mul_rescale_cSeriesC_uniform {θSeq : ℕ → ℝ} (hθ : Tendsto θSeq atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
        PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) /
          ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n))
      atTop (𝓝 S0Eval) := by
  let head : ℕ → ℕ → ℂ := fun n k =>
    if k ≤ n / 2 then
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)
    else 0
  let tail : ℕ → ℂ := fun n =>
    ∑ k ∈ Finset.Ioc (n / 2) n,
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)
  have hev_δ : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
    have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
    filter_upwards [hθ hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hhead_tendsto : Tendsto (fun n : ℕ => ∑' k : ℕ, head n k) atTop (𝓝 S0Eval) := by
    unfold S0Eval
    refine tendsto_tsum_of_dominated_convergence (summable_sBound_r₁.mul_left 4) ?_ ?_
    · intro k
      have h1 : Tendsto (fun n : ℕ =>
          ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
            (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) atTop
          (𝓝 (((1 : ℝ) : ℂ) * (PowerSeries.coeff k (SSeries 0) * (ρ₀ : ℂ) ^ k))) :=
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_cCoeff_ratio k)).mul
          ((tendsto_coeff_SSeries_of_tendsto_zero hθ k).mul
            ((tendsto_ρRoot_of_tendsto_zero hθ).pow k))
      rw [Complex.ofReal_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      dsimp [head]; rw [if_pos (by omega)]
    · filter_upwards [eventually_ge_atTop 2, hev_δ] with n hn hδ k
      dsimp [head]
      split_ifs with hk
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow]
        have h1 := abs_cCoeff_ratio_le_four hn hk
        have h2 := norm_coeff_SSeries_le hδ k
        have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_ρRoot_le_r₁ hδ) k
        exact mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (sBound_nonneg k))
          (by positivity) (by norm_num)
      · rw [norm_zero]; exact mul_nonneg (by norm_num)
          (mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k))
  have htail_tendsto : Tendsto tail atTop (𝓝 0) := by
    have hr1 := r₁_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := ∑' k : ℕ, sBound k * r₁ ^ k
    have hM_nn : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k)
    have hq0 : (0 : ℝ) < 100 / 103 := by norm_num
    have hq1 : (100 / 103 : ℝ) < 1 := by norm_num
    have hlim : Tendsto (fun n : ℕ => (2 * M) * ((n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)))
        atTop (𝓝 0) := by
      simpa using (tendsto_sq_mul_pow_half_zero hq0 hq1).const_mul (2 * M)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop 2, hev_δ] with n hn hδ
    dsimp [tail]
    have hcn_pos : 0 < |cCoeff n| := abs_pos.mpr (cCoeff_neg (by omega)).ne
    have hcn_low : 1 / (2 * (n : ℝ) ^ 2) ≤ |cCoeff n| := by
      rw [abs_of_neg (cCoeff_neg (by omega))]
      exact neg_cCoeff_lower (by omega)
    have hinv_cn : |cCoeff n|⁻¹ ≤ 2 * (n : ℝ) ^ 2 := by
      rw [inv_le_comm₀ hcn_pos (by positivity)]
      simpa [one_div] using hcn_low
    have hρ_ratio : ‖ρRoot (θSeq n)‖ ≤ (100 / 103 : ℝ) * r₁ := by
      have hmul : ‖ρRoot (θSeq n)‖ * ‖invρRoot (θSeq n)‖ = 1 := by
        rw [← norm_mul, ρRoot_mul_invρRoot, norm_one]
      have hge := norm_invρRoot_mul_r₁_ge hδ
      have hinv_pos : 0 < ‖invρRoot (θSeq n)‖ := by
        unfold invρRoot; rw [Complex.norm_exp]; exact Real.exp_pos _
      have h1 : ‖ρRoot (θSeq n)‖ = ‖invρRoot (θSeq n)‖⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [h1]
      have h2 : (103 / 100 : ℝ) * ‖invρRoot (θSeq n)‖⁻¹ ≤ r₁ := by
        have := mul_le_mul_of_nonneg_right hge (inv_nonneg.mpr hinv_pos.le)
        rw [mul_comm (‖invρRoot (θSeq n)‖) r₁, mul_assoc, mul_inv_cancel₀ hinv_pos.ne', mul_one] at this
        exact this
      linarith
    calc
      ‖∑ k ∈ Finset.Ioc (n / 2) n,
          ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
            (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)‖
        ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            ‖((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
              (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc (n / 2) n,
            (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * (sBound k * r₁ ^ k) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_Ioc.mp hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow]
          have hrat : |cCoeff (n - k) / cCoeff n| ≤ 2 * (n : ℝ) ^ 2 := by
            rw [abs_div, div_eq_mul_inv]
            calc
              |cCoeff (n - k)| * |cCoeff n|⁻¹ ≤ 1 * (2 * (n : ℝ) ^ 2) :=
                mul_le_mul (abs_cCoeff_le_one _) hinv_cn (inv_nonneg.mpr hcn_pos.le) zero_le_one
              _ = 2 * (n : ℝ) ^ 2 := one_mul _
          have hpow : ‖ρRoot (θSeq n)‖ ^ k ≤ (100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k := by
            have hr1 := r₁_pos
            calc
              ‖ρRoot (θSeq n)‖ ^ k ≤ ((100 / 103 : ℝ) * r₁) ^ k :=
                pow_le_pow_left₀ (norm_nonneg _) hρ_ratio k
              _ = (100 / 103 : ℝ) ^ k * r₁ ^ k := mul_pow _ _ _
              _ ≤ (100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
          calc
            |cCoeff (n - k) / cCoeff n| * (‖PowerSeries.coeff k (SSeries (θSeq n))‖ * ‖ρRoot (θSeq n)‖ ^ k)
              ≤ (2 * (n : ℝ) ^ 2) * (sBound k * ((100 / 103 : ℝ) ^ (n / 2) * r₁ ^ k)) :=
                mul_le_mul hrat
                  (mul_le_mul (norm_coeff_SSeries_le hδ k) hpow (by positivity) (sBound_nonneg k))
                  (by positivity) (by positivity)
            _ = (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * (sBound k * r₁ ^ k) := by ring
      _ = (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) *
            ∑ k ∈ Finset.Ioc (n / 2) n, sBound k * r₁ ^ k := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) * M :=
          mul_le_mul_of_nonneg_left
            (summable_sBound_r₁.sum_le_tsum _ fun k _ => mul_nonneg (sBound_nonneg k) (pow_nonneg r₁_pos.le k))
            (by positivity)
      _ = (2 * M) * ((n : ℝ) ^ 2 * (100 / 103 : ℝ) ^ (n / 2)) := by ring
  have hsum := hhead_tendsto.add htail_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hhead_fin : (∑' k : ℕ, head n k) = ∑ k ∈ Finset.range (n / 2 + 1),
      ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
        (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by
    rw [tsum_eq_sum (s := Finset.range (n / 2 + 1))]
    · apply Finset.sum_congr rfl; intro k hk
      dsimp [head]; rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k hk
      dsimp [head]; rw [if_neg (by rw [Finset.mem_range] at hk; omega)]
  rw [hhead_fin]
  dsimp [tail]
  have hsplit : (∑ k ∈ Finset.range (n / 2 + 1),
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) +
      (∑ k ∈ Finset.Ioc (n / 2) n,
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((cCoeff (n - k) / cCoeff n : ℝ) : ℂ) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  rw [hsplit]
  rw [coeff_mul_range, Finset.sum_div]
  rw [← Finset.sum_range_reflect (fun k =>
    PowerSeries.coeff k (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC) *
      PowerSeries.coeff (n - k) (SSeries (θSeq n)) /
      ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)) (n + 1)]
  apply Finset.sum_congr rfl; intro k hk
  have hk' := Finset.mem_range.mp hk
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, coeff_rescale_eq]
  simp only [cSeriesC, PowerSeries.coeff_mk, Complex.ofReal_div]
  have hinv0 : invρRoot (θSeq n) ≠ 0 := by unfold invρRoot; exact Complex.exp_ne_zero _
  have hpow : invρRoot (θSeq n) ^ (n - k) / invρRoot (θSeq n) ^ n = ρRoot (θSeq n) ^ k := by
    rw [show invρRoot (θSeq n) ^ n = invρRoot (θSeq n) ^ (n - k) * invρRoot (θSeq n) ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    have h1 : invρRoot (θSeq n) ^ (n - k) ≠ 0 := pow_ne_zero _ hinv0
    have h2 : (invρRoot (θSeq n))⁻¹ = ρRoot (θSeq n) :=
      (eq_inv_of_mul_eq_one_left (ρRoot_mul_invρRoot (θSeq n))).symm
    rw [div_mul_eq_div_div, div_self h1, one_div, ← inv_pow, h2]
  symm
  calc
    (cCoeff (n - k) : ℂ) * invρRoot (θSeq n) ^ (n - k) * PowerSeries.coeff k (SSeries (θSeq n)) /
        ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)
      = ((cCoeff (n - k) : ℂ) / (cCoeff n : ℂ)) *
          (PowerSeries.coeff k (SSeries (θSeq n)) *
            (invρRoot (θSeq n) ^ (n - k) / invρRoot (θSeq n) ^ n)) := by ring
    _ = ((cCoeff (n - k) : ℂ) / (cCoeff n : ℂ)) *
          (PowerSeries.coeff k (SSeries (θSeq n)) * ρRoot (θSeq n) ^ k) := by rw [hpow]

lemma mean_leaves_tendsto :
    Tendsto (fun n : ℕ => mean (fiber value n) leaves / (n : ℝ)) atTop (𝓝 μVal) := by
  have hL1_rhs : L1SummableC r₁ (InvSSeries0 * (PowerSeries.X + MLSeriesC)) :=
    l1C_mul r₁_pos.le l1C_InvSSeries0 (l1C_add r₁_pos.le (l1C_X r₁) l1C_MLSeriesC)
  have hnum : Tendsto (fun n : ℕ =>
      (lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) atTop
      (𝓝 (InvS0Eval * ((BVal / 4 : ℝ) : ℂ))) := by
    have htr := tendsto_mul_rescale_dSeriesC hL1_rhs
    have heval : (∑' k : ℕ, PowerSeries.coeff k (InvSSeries0 * (PowerSeries.X + MLSeriesC)) * (ρ₀ : ℂ) ^ k) =
        InvS0Eval * ((BVal / 4 : ℝ) : ℂ) := by
      rw [l1C_eval_mul l1C_InvSSeries0 (l1C_add r₁_pos.le (l1C_X r₁) l1C_MLSeriesC) norm_ρ₀_le_r₁,
        X_add_MLSeriesC_eval]
      rfl
    rw [heval] at htr
    refine htr.congr fun n => ?_
    rw [← LSeriesC_factor]
    simp [LSeriesC]
  have hden : Tendsto (fun n : ℕ =>
      (-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) atTop (𝓝 S0Eval) := by
    have htr := tendsto_mul_rescale_cSeriesC_uniform (θSeq := fun _ => (0 : ℝ)) tendsto_const_nhds
    refine htr.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
    have hG := GSeries_factor h0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, invρRoot_zero] at hG
    rw [invρRoot_zero, ← hG, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    have hn0 : n ≠ 0 := by omega
    simp [GSeries, gSeq_one_arg, hn0]
  have hlin : Tendsto (fun n : ℕ => ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ)))) atTop (𝓝 (4 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ => 2 * (2 * (n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 4) := by
      have h1 : Tendsto (fun n : ℕ => (4 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 (4 - 2 * 0)) :=
        tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul 2)
      rw [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def] using h2
  have hquot : Tendsto (fun n : ℕ =>
      (((lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) /
        ((-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))) *
      ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ))))
      atTop (𝓝 ((InvS0Eval * ((BVal / 4 : ℝ) : ℂ) / S0Eval) * (4 : ℂ))) :=
    (hnum.div hden S0Eval_ne_zero).mul hlin
  have hlim_eq : (InvS0Eval * ((BVal / 4 : ℝ) : ℂ) / S0Eval) * (4 : ℂ) = (μVal : ℂ) := by
    have hA : (AVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr AVal_pos.ne'
    have hinv : InvS0Eval = S0Eval⁻¹ := eq_inv_of_mul_eq_one_right S0Eval_mul_InvS0Eval
    rw [hinv]
    unfold μVal
    push_cast
    calc
      S0Eval⁻¹ * ((BVal : ℂ) / 4) / S0Eval * 4 = (BVal : ℂ) / (S0Eval * S0Eval) := by
        field_simp [S0Eval_ne_zero]
      _ = (BVal : ℂ) / (AVal : ℂ) := by rw [S0Eval_sq]
  rw [hlim_eq] at hquot
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hquot
  simp only [Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hg0 : (gNat n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := gNat_pos hn; omega)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcn0 : (cCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cCoeff_neg hn).ne
  have hdn0 : (dCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (dCoeff_pos n).ne'
  have hρn0 : (ρ₀⁻¹ : ℂ) ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr ρ₀_pos.ne'))
  have hdc : (dCoeff n : ℂ) = (2 * (n : ℂ) - 1) * (-(cCoeff n : ℂ)) := by
    have h := dCoeff_eq_mul_neg_cCoeff hn
    exact_mod_cast h
  have hmean_eq : ((mean (fiber value n) leaves / (n : ℝ) : ℝ) : ℂ) =
      (lNat n : ℂ) / ((gNat n : ℂ) * (n : ℂ)) := by
    unfold mean
    have hl : (∑ t ∈ fiber value n, (leaves t : ℝ)) = (lNat n : ℝ) := by
      unfold lNat; push_cast; rfl
    have hg : ((fiber value n).card : ℝ) = (gNat n : ℝ) := by rw [card_fiber_value]
    rw [hl, hg, div_div]
    push_cast; rfl
  have halg :
      (((lNat n : ℂ) / ((dCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n)) /
        ((-(2 : ℂ) * (gNat n : ℂ)) / ((cCoeff n : ℂ) * (ρ₀⁻¹ : ℂ) ^ n))) *
      ((((2 * (2 * (n : ℝ) - 1) / (n : ℝ) : ℝ) : ℂ))) =
      ((mean (fiber value n) leaves / (n : ℝ) : ℝ) : ℂ) := by
    rw [hmean_eq, hdc]
    have h2n : (2 * (n : ℂ) - 1) ≠ 0 := by
      have h : (2 * (n : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact_mod_cast h
    push_cast
    field_simp [hg0, hn0, hcn0, hρn0, h2n]
    exact mul_div_cancel_right₀ _ (by simpa [one_div] using hρn0)
  dsimp [Function.comp]
  rw [halg, Complex.ofReal_re]

/- ### Section 6: Characteristic function limit, Lévy continuity, Portmanteau, and Part 2 (CLT) -/

def aSeq (n : ℕ) : ℝ := if n = 0 then 1 else σVal * Real.sqrt (n : ℝ)
def bSeq (n : ℕ) : ℝ := μVal * (n : ℝ)

lemma aSeq_pos (n : ℕ) : 0 < aSeq n := by
  unfold aSeq
  split_ifs with h
  · exact zero_lt_one
  · exact mul_pos σVal_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)))

lemma aSeq_eq_of_pos {n : ℕ} (hn : 1 ≤ n) : aSeq n = σVal * Real.sqrt (n : ℝ) := by
  unfold aSeq; rw [if_neg (by omega)]

def stdLeaf (n : ℕ) (t : Formula) : ℝ := ((leaves t : ℝ) - bSeq n) / aSeq n

def empMeasure (n : ℕ) : MeasureTheory.Measure ℝ :=
  if n = 0 then MeasureTheory.Measure.dirac 0
  else ((gNat n : ENNReal)⁻¹) • ∑ t ∈ fiber value n, MeasureTheory.Measure.dirac (stdLeaf n t)

lemma empMeasure_isProb (n : ℕ) : MeasureTheory.IsProbabilityMeasure (empMeasure n) := by
  unfold empMeasure
  split_ifs with h0
  · exact MeasureTheory.Measure.dirac.isProbabilityMeasure
  · constructor
    simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.finsetSum_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_fiber_value]
    exact ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr (by have := gNat_pos (Nat.pos_of_ne_zero h0); omega))
      (ENNReal.natCast_ne_top _)

def empProb (n : ℕ) : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨empMeasure n, empMeasure_isProb n⟩

lemma empProb_Iic_eq_cdf {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((empProb n (Set.Iic x) : NNReal) : ℝ) =
      cdf (fiber value n) leaves (bSeq n + aSeq n * x) := by
  classical
  have hmeas_val : (empMeasure n) (Set.Iic x) =
      ENNReal.ofReal (cdf (fiber value n) leaves (bSeq n + aSeq n * x)) := by
    unfold empMeasure
    rw [if_neg (by omega)]
    simp only [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.finsetSum_apply,
      MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic]
    have hind : (∑ t ∈ fiber value n, (Set.Iic x).indicator (1 : ℝ → ENNReal) (stdLeaf n t)) =
        (((fiber value n).filter fun t => (leaves t : ℝ) ≤ bSeq n + aSeq n * x).card : ENNReal) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro t _
      have hiff : stdLeaf n t ∈ Set.Iic x ↔ (leaves t : ℝ) ≤ bSeq n + aSeq n * x := by
        unfold stdLeaf
        rw [Set.mem_Iic, div_le_iff₀ (aSeq_pos n)]
        constructor <;> intro h <;> linarith
      by_cases h : (leaves t : ℝ) ≤ bSeq n + aSeq n * x
      · rw [if_pos h, Set.indicator_of_mem (hiff.mpr h)]; simp
      · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (hiff.mp hm))]; simp
    rw [hind]
    unfold OMA.S_mo_281138.cdf
    rw [card_fiber_value]
    have hcard_nn : 0 ≤ ((((fiber value n).filter fun t =>
        (leaves t : ℝ) ≤ bSeq n + aSeq n * x).card : ℝ)) := Nat.cast_nonneg _
    have hg_pos : (0 : ℝ) < (gNat n : ℝ) := Nat.cast_pos.mpr (by have := gNat_pos hn; omega)
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hg_pos.le),
      ENNReal.ofReal_inv_of_pos hg_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hreal : ((empProb n (Set.Iic x) : NNReal) : ℝ) = ((empMeasure n) (Set.Iic x)).toReal := rfl
  rw [hreal, hmeas_val, ENNReal.toReal_ofReal]
  unfold OMA.S_mo_281138.cdf; positivity

lemma charFun_empMeasure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MeasureTheory.charFun (empMeasure n) t =
      Complex.exp (-Complex.I * ((t / aSeq n : ℝ) : ℂ) * (bSeq n : ℂ)) *
        (gSeq (Complex.exp (Complex.I * ((t / aSeq n : ℝ) : ℂ))) n / (gNat n : ℂ)) := by
  unfold empMeasure
  rw [if_neg (by omega), MeasureTheory.charFun_apply, MeasureTheory.integral_smul_measure]
  rw [MeasureTheory.integral_finsetSum_measure (fun f _ => MeasureTheory.integrable_dirac (by simp))]
  simp only [MeasureTheory.integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  unfold gSeq
  rw [mul_div_assoc', mul_comm (Complex.exp _), ← div_eq_inv_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl; intro f _
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  unfold stdLeaf
  simp only [RCLike.inner_apply, conj_trivial]
  have ha0 : (aSeq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (aSeq_pos n).ne'
  push_cast
  field_simp [ha0]
  ring

lemma tendsto_charFun_empProb (t : ℝ) :
    Tendsto (fun n : ℕ => MeasureTheory.charFun (empProb n : MeasureTheory.Measure ℝ) t)
      atTop (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t)) := by
  let θSeq : ℕ → ℝ := fun n => t / aSeq n
  have hθ_zero : Tendsto θSeq atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => σVal * Real.sqrt (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop σVal_pos
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun n : ℕ => t * (σVal * Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 (t * 0)) :=
      (tendsto_inv_atTop_zero.comp hsqrt).const_mul t
    rw [mul_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [θSeq]; rw [aSeq_eq_of_pos hn, div_eq_mul_inv]
  have hev_δ : ∀ᶠ n in atTop, |θSeq n| ≤ δ₂ := by
    have hball : Metric.ball (0 : ℝ) δ₂ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 δ₂_pos
    filter_upwards [hθ_zero hball] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hn
    exact hn.le
  have hnum := tendsto_mul_rescale_cSeriesC_uniform hθ_zero
  have hden := tendsto_mul_rescale_cSeriesC_uniform (θSeq := fun _ => (0 : ℝ)) tendsto_const_nhds
  have hrat : Tendsto (fun n : ℕ =>
      (PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) /
        ((cCoeff n : ℂ) * invρRoot (θSeq n) ^ n)) /
      (PowerSeries.coeff n (PowerSeries.rescale (invρRoot 0) cSeriesC * SSeries 0) /
        ((cCoeff n : ℂ) * invρRoot 0 ^ n))) atTop (𝓝 1) := by
    have h := hnum.div hden S0Eval_ne_zero
    rwa [div_self S0Eval_ne_zero] at h
  obtain ⟨K₃, hK3_nn, htaylor⟩ := wRoot_taylor_on_δ₂
  have hexp_arg : Tendsto (fun n : ℕ =>
      (n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ)))
      atTop (𝓝 (-(t : ℂ) ^ 2 / 2)) := by
    have hrem : Tendsto (fun n : ℕ => (n : ℂ) * (wRoot (θSeq n) - wApprox (θSeq n))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsqrt_inv : Tendsto (fun n : ℕ => (K₃ * |t| ^ 3 / σVal ^ 3) * (Real.sqrt (n : ℝ))⁻¹)
          atTop (𝓝 ((K₃ * |t| ^ 3 / σVal ^ 3) * 0)) :=
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
      rw [mul_zero] at hsqrt_inv
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsqrt_inv
      filter_upwards [eventually_ge_atTop 1, hev_δ] with n hn hδ
      rw [norm_mul, Complex.norm_natCast]
      have h1 := htaylor (θSeq n) hδ
      have hθn : |θSeq n| = |t| / (σVal * Real.sqrt (n : ℝ)) := by
        dsimp [θSeq]
        rw [aSeq_eq_of_pos hn, abs_div, abs_of_pos (mul_pos σVal_pos
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))]
      have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      calc
        (n : ℝ) * ‖wRoot (θSeq n) - wApprox (θSeq n)‖
          ≤ (n : ℝ) * (K₃ * |θSeq n| ^ 3) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = (Real.sqrt (n : ℝ)) ^ 2 * (K₃ * (|t| / (σVal * Real.sqrt (n : ℝ))) ^ 3) := by
            rw [hsq, hθn]
        _ = (K₃ * |t| ^ 3 / σVal ^ 3) * (Real.sqrt (n : ℝ))⁻¹ := by
            have hs0 : Real.sqrt (n : ℝ) ≠ 0 := hsq_pos.ne'
            have hσ0 : σVal ≠ 0 := σVal_pos.ne'
            field_simp [hs0, hσ0]
    have hshift := hrem.sub (tendsto_const_nhds (x := ((t : ℂ) ^ 2 / 2)))
    have hneg : -((t : ℂ) ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 := by ring
    rw [zero_sub, hneg] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hdiff : wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ) =
        (wRoot (θSeq n) - wApprox (θSeq n)) - ((σSqVal / 2 : ℝ) : ℂ) * (θSeq n : ℂ) ^ 2 := by
      unfold wApprox; ring
    rw [hdiff, mul_sub]
    have hθ_eq : (θSeq n : ℂ) = (t : ℂ) / ((σVal : ℂ) * (Real.sqrt (n : ℝ) : ℂ)) := by
      dsimp [θSeq]; rw [aSeq_eq_of_pos hn]; push_cast; rfl
    have hσ2 : (σVal : ℂ) ^ 2 = (σSqVal : ℂ) := by
      have : σVal ^ 2 = σSqVal := Real.sq_sqrt σSqVal_pos.le
      exact_mod_cast this
    have hn_sq : (Real.sqrt (n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      have : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
      exact_mod_cast this
    have hσ0 : (σVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr σVal_pos.ne'
    have hsq0 : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    rw [hθ_eq, div_pow, mul_pow, hσ2, hn_sq]
    have hσsq0 : (σSqVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr σSqVal_pos.ne'
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hσsq0, hn0]
  have hexp_lim : Tendsto (fun n : ℕ =>
      Complex.exp ((n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ))))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hexp_arg
  have hprod := hrat.mul hexp_lim
  rw [one_mul] at hprod
  have hgauss : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t =
      Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [ProbabilityTheory.charFun_gaussianReal]
    simp [neg_div]
  rw [hgauss]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hev_δ] with n hn hδ
  have hδ0 : |θSeq n| ≤ δ₀ := hδ.trans δ₂_le_δ₀
  have h0 : |(0 : ℝ)| ≤ δ₀ := by simpa using δ₀_pos.le
  have hGθ := GSeries_factor hδ0
  have hG0 := GSeries_factor h0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hG0
  have hn0 : n ≠ 0 := by omega
  have hcθ : PowerSeries.coeff n (PowerSeries.rescale (invρRoot (θSeq n)) cSeriesC * SSeries (θSeq n)) =
      -(2 : ℂ) * gSeq (Complex.exp (Complex.I * (θSeq n : ℂ))) n := by
    rw [← hGθ, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp [GSeries, hn0]
  have hc0 : PowerSeries.coeff n (PowerSeries.rescale (invρRoot 0) cSeriesC * SSeries 0) =
      -(2 : ℂ) * (gNat n : ℂ) := by
    rw [← hG0, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
    simp [GSeries, gSeq_one_arg, hn0]
  rw [hcθ, hc0]
  change _ = MeasureTheory.charFun (empMeasure n) t
  rw [charFun_empMeasure hn t]
  have hcn0 : (cCoeff n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (cCoeff_neg hn).ne
  have hg0 : (gNat n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := gNat_pos hn; omega)
  have hinvθ0 : invρRoot (θSeq n) ^ n ≠ 0 := pow_ne_zero _ (by unfold invρRoot; exact Complex.exp_ne_zero _)
  have hinv00 : invρRoot 0 ^ n ≠ 0 := pow_ne_zero _ (by unfold invρRoot; exact Complex.exp_ne_zero _)
  have hexp_ratio :
      Complex.exp ((n : ℂ) * (wRoot (θSeq n) - (w₀ : ℂ) - Complex.I * (μVal : ℂ) * (θSeq n : ℂ))) =
      Complex.exp (-Complex.I * (θSeq n : ℂ) * (bSeq n : ℂ)) *
        (invρRoot (θSeq n) ^ n / invρRoot 0 ^ n) := by
    unfold invρRoot bSeq
    rw [wRoot_zero, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_ratio]
  field_simp [hcn0, hg0, hinvθ0, hinv00]
  dsimp [θSeq]; ring_nf

def stdNormProb : MeasureTheory.ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩

lemma tendsto_empProb : Tendsto empProb atTop (𝓝 stdNormProb) :=
  MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun tendsto_charFun_empProb

lemma gaussianReal_singleton_zero (x : ℝ) :
    ProbabilityTheory.gaussianReal 0 1 ({x} : Set ℝ) = 0 :=
  ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton

lemma continuous_gaussian_cdf :
    Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) := by
  let f : StieltjesFunction ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
  rw [continuous_iff_continuousAt]
  intro a
  have hsing : f.measure ({a} : Set ℝ) = 0 := by
    dsimp [f]
    rw [ProbabilityTheory.measure_cdf]
    exact gaussianReal_singleton_zero a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hleft_le : Function.leftLim f a ≤ f a := f.mono.leftLim_le le_rfl
  have hleft_eq : Function.leftLim f a = f a := le_antisymm hleft_le (by linarith)
  have hright : ContinuousWithinAt f (Set.Ici a) a := f.right_continuous a
  have hleft : ContinuousWithinAt f (Set.Iic a) a := by
    have hIic : Set.Iic a = Set.Iio a ∪ {a} := by
      ext y; simp [le_iff_lt_or_eq]
    rw [hIic]
    have hlt : ContinuousWithinAt f (Set.Iio a) a := by
      have h := f.mono.tendsto_leftLim a
      rwa [hleft_eq] at h
    exact hlt.union continuousWithinAt_singleton
  have hunion : ContinuousWithinAt f (Set.Iic a ∪ Set.Ici a) a := hleft.union hright
  have huniv : Set.Iic a ∪ Set.Ici a = Set.univ := by
    ext y; simp
  rw [huniv, continuousWithinAt_univ] at hunion
  exact hunion

lemma tendsto_cdf_gaussian (x : ℝ) :
    Tendsto (fun n : ℕ => cdf (fiber value n) leaves (bSeq n + aSeq n * x))
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  have hfront : stdNormProb (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    apply NNReal.coe_eq_zero.mp
    change ((ProbabilityTheory.gaussianReal 0 1 ({x} : Set ℝ)).toReal) = 0
    rw [gaussianReal_singleton_zero, ENNReal.toReal_zero]
  have hport := MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    tendsto_empProb hfront
  have hreal : Tendsto (fun n : ℕ => ((empProb n (Set.Iic x) : NNReal) : ℝ))
      atTop (𝓝 ((stdNormProb (Set.Iic x) : NNReal) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hport
  have hlim_eq : ((stdNormProb (Set.Iic x) : NNReal) : ℝ) =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
    rw [ProbabilityTheory.cdf_eq_real]
    rfl
  rw [hlim_eq] at hreal
  refine hreal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact empProb_Iic_eq_cdf hn x

theorem proof_H4 : OMA.R_mo_281138_R1.H4 := by
  refine ⟨⟨μVal, μVal_pos, mean_leaves_tendsto⟩, ?_⟩
  refine ⟨aSeq, bSeq, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1),
    aSeq_pos,
    ProbabilityTheory.monotone_cdf _,
    continuous_gaussian_cdf,
    ProbabilityTheory.tendsto_cdf_atBot _,
    ProbabilityTheory.tendsto_cdf_atTop _,
    tendsto_cdf_gaussian⟩

end
end MO281138H4

theorem OMA.solution : OMA.R_mo_281138_R1.H4 := MO281138H4.proof_H4
