import OMAStatements.S_mo_182136
import Mathlib

open scoped MeasureTheory NNReal ENNReal unitInterval
open MeasureTheory Metric Set Topology

namespace OMA_Proof_mo_182136

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

def cube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

def subCube (d k : ℕ) (q : Fin d → Fin k) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => Set.Icc ((q j : ℝ) / k) (((q j : ℝ) + 1) / k)

lemma cube_subset_iUnion_subCube (d k : ℕ) (hk : 0 < k) :
    cube d ⊆ ⋃ q : Fin d → Fin k, subCube d k q := by
  intro p hp
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let f : Fin d → Fin k := fun j =>
    let idx := Nat.floor ((k : ℝ) * p j)
    ⟨min idx (k - 1), by omega⟩
  refine mem_iUnion.mpr ⟨f, fun j _ => ?_⟩
  have hj := hp j (mem_univ j)
  have hnn : 0 ≤ (k : ℝ) * p j := mul_nonneg hk_pos.le hj.1
  have hle : (k : ℝ) * p j ≤ k := by
    calc (k : ℝ) * p j ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hj.2 hk_pos.le
    _ = k := mul_one _
  have hfloor_le : Nat.floor ((k : ℝ) * p j) ≤ k := Nat.floor_le_of_le hle
  constructor
  · rw [div_le_iff₀ hk_pos]
    have hf : (f j : ℕ) ≤ Nat.floor ((k : ℝ) * p j) := Nat.min_le_left _ _
    have h1 : ((f j : ℕ) : ℝ) ≤ (Nat.floor ((k : ℝ) * p j) : ℝ) := by exact_mod_cast hf
    have h2 : (Nat.floor ((k : ℝ) * p j) : ℝ) ≤ (k : ℝ) * p j := Nat.floor_le hnn
    linarith
  · rw [le_div_iff₀ hk_pos]
    by_cases hlt : Nat.floor ((k : ℝ) * p j) < k
    · have hf : (f j : ℕ) = Nat.floor ((k : ℝ) * p j) := Nat.min_eq_left (by omega)
      have h2 := (Nat.lt_floor_add_one ((k : ℝ) * p j)).le
      have h3 : (((f j : ℕ) : ℝ) + 1) = (Nat.floor ((k : ℝ) * p j) : ℝ) + 1 := by
        exact_mod_cast congrArg (· + 1) hf
      linarith
    · have hf : (f j : ℕ) = k - 1 := Nat.min_eq_right (by omega)
      have h3 : ((f j : ℕ) : ℝ) + 1 = (k : ℝ) := by
        have : (f j : ℕ) + 1 = k := by omega
        exact_mod_cast this
      linarith

lemma dist_subCube_base (d k : ℕ) (hk : 0 < k) (q : Fin d → Fin k)
    {p : Fin d → ℝ} (hp : p ∈ subCube d k q) :
    dist p (fun j => (q j : ℝ) / k) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hj := hp j (mem_univ j)
  rw [Real.dist_eq, abs_le]
  constructor
  · have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith [hj.1]
  · have : ((q j : ℝ) + 1) / k - (q j : ℝ) / k = 1 / (k : ℝ) := by ring
    linarith [hj.2]

lemma subCube_base_mem_cube (d k : ℕ) (hk : 0 < k) (q : Fin d → Fin k) :
    (fun j => (q j : ℝ) / k) ∈ cube d := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  intro j _
  constructor
  · positivity
  · rw [div_le_one hk_pos]
    exact_mod_cast (q j).isLt.le

lemma volume_image_prod_cube_eq_zero {n d : ℕ} (hn : 3 ≤ n) (hd : d ≤ 2)
    {A : Set (Euc n)} (hA : μH[(n : ℝ) - 2] A = 0)
    {K : ℝ≥0} {g : Euc n × (Fin d → ℝ) → Euc n}
    (hg : LipschitzOnWith K g (A ×ˢ cube d)) :
    volume (g '' (A ×ˢ cube d)) = 0 := by
  let ω : ℝ≥0∞ := volume (ball (0 : Euc n) 1)
  have hω_lt : ω < ⊤ := measure_ball_lt_top
  let C : ℝ≥0∞ := ENNReal.ofReal (4 * (K : ℝ) ^ n) * ω
  have hC_lt : C < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_lt
  have h_piece : ∀ s : Set (Euc n), s ⊆ A → Metric.ediam s ≤ 1 →
      volume (g '' (s ×ˢ cube d)) ≤
        C * ⨆ (_ : s.Nonempty), Metric.ediam s ^ ((n : ℝ) - 2) := by
    intro s hsA hsd
    by_cases hs : s.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hs
      rw [ciSup_pos ⟨a₀, ha₀⟩]
      have hd_ne_top : Metric.ediam s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hsd
      set ρ : ℝ := (Metric.ediam s).toReal
      have hρ_nonneg : 0 ≤ ρ := ENNReal.toReal_nonneg
      have hρ_le_one : ρ ≤ 1 := by
        simpa [ρ] using ENNReal.toReal_mono ENNReal.one_ne_top hsd
      have hρ_eq : ENNReal.ofReal ρ = Metric.ediam s := ENNReal.ofReal_toReal hd_ne_top
      have hdist_a : ∀ a ∈ s, dist a a₀ ≤ ρ := by
        intro a ha
        have := Metric.edist_le_ediam_of_mem ha ha₀
        rw [← ENNReal.ofReal_le_ofReal_iff hρ_nonneg, hρ_eq]
        simpa [edist_dist] using this
      by_cases hρ0 : ρ = 0
      · have hzero : volume (g '' (s ×ˢ cube d)) = 0 := by
          refine le_antisymm ?_ zero_le
          refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
          rw [zero_add]
          have hbound : ∀ k : ℕ, 0 < k →
              volume (g '' (s ×ˢ cube d)) ≤
                ENNReal.ofReal ((K : ℝ) ^ n / (k : ℝ)) * ω := by
            intro k hk
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            have hsub : g '' (s ×ˢ cube d) ⊆
                ⋃ q : Fin d → Fin k,
                  closedBall (g (a₀, fun j => (q j : ℝ) / k)) ((K : ℝ) / k) := by
              rintro _ ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩
              obtain ⟨q, hq⟩ := mem_iUnion.mp (cube_subset_iUnion_subCube d k hk hp)
              refine mem_iUnion.mpr ⟨q, ?_⟩
              rw [mem_closedBall]
              have hd_pair : dist (a, p) (a₀, fun j => (q j : ℝ) / k) ≤ 1 / (k : ℝ) := by
                rw [Prod.dist_eq, max_le_iff]
                exact ⟨(hdist_a a ha).trans (by rw [hρ0]; positivity),
                  dist_subCube_base d k hk q hq⟩
              calc dist (g (a, p)) (g (a₀, fun j => (q j : ℝ) / k))
                  ≤ (K : ℝ) * dist (a, p) (a₀, fun j => (q j : ℝ) / k) :=
                    hg.dist_le_mul _ ⟨hsA ha, hp⟩ _ ⟨hsA ha₀, subCube_base_mem_cube d k hk q⟩
                _ ≤ (K : ℝ) * (1 / (k : ℝ)) := by gcongr
                _ = (K : ℝ) / k := by ring
            calc volume (g '' (s ×ˢ cube d))
                ≤ ∑ q : Fin d → Fin k,
                    volume (closedBall (g (a₀, fun j => (q j : ℝ) / k)) ((K : ℝ) / k)) :=
                  (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
              _ = ∑ _q : Fin d → Fin k,
                    ENNReal.ofReal (((K : ℝ) / k) ^ n) * ω := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [volume.addHaar_closedBall _ (by positivity)]
                  simp [finrank_euclideanSpace, Fintype.card_fin, ω]
              _ = ((k ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((K : ℝ) / k) ^ n) * ω := by
                  simp [Finset.sum_const, Fintype.card_pi, Finset.card_univ, mul_assoc]
              _ ≤ ENNReal.ofReal ((K : ℝ) ^ n / (k : ℝ)) * ω := by
                  gcongr
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                  apply ENNReal.ofReal_le_ofReal
                  push_cast
                  rw [div_pow]
                  have hk_pow : (k : ℝ) ^ d * (k : ℝ) ≤ (k : ℝ) ^ n := by
                    have h1 : d + 1 ≤ n := by omega
                    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
                    calc (k : ℝ) ^ d * (k : ℝ) = (k : ℝ) ^ (d + 1) := by ring
                      _ ≤ (k : ℝ) ^ n := pow_le_pow_right₀ h2 h1
                  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
                  rw [mul_div_assoc', div_le_div_iff₀ hkn hk_pos]
                  nlinarith [pow_nonneg (NNReal.coe_nonneg K) n]
          by_cases hK0 : (K : ℝ) = 0
          · have := hbound 1 Nat.one_pos
            simp only [hK0, zero_pow (by omega : n ≠ 0), zero_div, ENNReal.ofReal_zero,
              zero_mul, nonpos_iff_eq_zero] at this
            simp [this]
          · by_cases hω0 : ω = 0
            · have := hbound 1 Nat.one_pos
              simp only [hω0, mul_zero, nonpos_iff_eq_zero] at this
              simp [this]
            · have hω_pos : 0 < ω.toReal := ENNReal.toReal_pos hω0 hω_lt.ne
              set k : ℕ := max 1 (Nat.ceil ((K : ℝ) ^ n * ω.toReal / (ε : ℝ)))
              have hk : 0 < k := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
              refine (hbound k hk).trans ?_
              have hk_ge : (K : ℝ) ^ n * ω.toReal / (ε : ℝ) ≤ (k : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
              have hle : (K : ℝ) ^ n / (k : ℝ) * ω.toReal ≤ (ε : ℝ) := by
                have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
                rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
                rw [div_le_iff₀ hε_pos] at hk_ge
                linarith
              calc ENNReal.ofReal ((K : ℝ) ^ n / (k : ℝ)) * ω
                  = ENNReal.ofReal ((K : ℝ) ^ n / (k : ℝ) * ω.toReal) := by
                    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hω_lt.ne]
                _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hle
                _ = ε := ENNReal.ofReal_coe_nnreal
        rw [hzero]; exact zero_le
      · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ_nonneg (Ne.symm hρ0)
        set k : ℕ := Nat.ceil (1 / ρ)
        have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have h1_div_k : 1 / (k : ℝ) ≤ ρ := by
          rw [div_le_iff₀ hk_pos]
          have := Nat.le_ceil (1 / ρ)
          rw [div_le_iff₀ hρ_pos] at this
          linarith
        have hk_le : (k : ℝ) ≤ 2 / ρ := by
          have hceil := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / ρ)).le
          have h1 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ_pos]; linarith
          calc (k : ℝ) ≤ 1 / ρ + 1 := hceil
            _ ≤ 1 / ρ + 1 / ρ := by linarith
            _ = 2 / ρ := by ring
        have hsub : g '' (s ×ˢ cube d) ⊆
            ⋃ q : Fin d → Fin k,
              closedBall (g (a₀, fun j => (q j : ℝ) / k)) ((K : ℝ) * ρ) := by
          rintro _ ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩
          obtain ⟨q, hq⟩ := mem_iUnion.mp (cube_subset_iUnion_subCube d k hk hp)
          refine mem_iUnion.mpr ⟨q, ?_⟩
          rw [mem_closedBall]
          have hd_pair : dist (a, p) (a₀, fun j => (q j : ℝ) / k) ≤ ρ := by
            rw [Prod.dist_eq, max_le_iff]
            exact ⟨hdist_a a ha, (dist_subCube_base d k hk q hq).trans h1_div_k⟩
          calc dist (g (a, p)) (g (a₀, fun j => (q j : ℝ) / k))
              ≤ (K : ℝ) * dist (a, p) (a₀, fun j => (q j : ℝ) / k) :=
                hg.dist_le_mul _ ⟨hsA ha, hp⟩ _ ⟨hsA ha₀, subCube_base_mem_cube d k hk q⟩
            _ ≤ (K : ℝ) * ρ := by gcongr
        have hkd_le : (k : ℝ) ^ d ≤ 4 / ρ ^ 2 := by
          have h2r : (k : ℝ) ^ d ≤ (2 / ρ) ^ d := pow_le_pow_left₀ hk_pos.le hk_le d
          have h1r : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ_pos]; linarith
          have hpow : (2 / ρ) ^ d ≤ (2 / ρ) ^ 2 :=
            pow_le_pow_right₀ (by rw [show (2 : ℝ) / ρ = 2 * (1 / ρ) by ring]; linarith) hd
          calc (k : ℝ) ^ d ≤ (2 / ρ) ^ 2 := h2r.trans hpow
            _ = 4 / ρ ^ 2 := by ring
        calc volume (g '' (s ×ˢ cube d))
            ≤ ∑ q : Fin d → Fin k,
                volume (closedBall (g (a₀, fun j => (q j : ℝ) / k)) ((K : ℝ) * ρ)) :=
              (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
          _ = ((k ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal (((K : ℝ) * ρ) ^ n) * ω := by
              have : ∀ q : Fin d → Fin k,
                  volume (closedBall (g (a₀, fun j => (q j : ℝ) / k)) ((K : ℝ) * ρ)) =
                    ENNReal.ofReal (((K : ℝ) * ρ) ^ n) * ω := by
                intro q
                rw [volume.addHaar_closedBall _ (by positivity)]
                simp [finrank_euclideanSpace, Fintype.card_fin, ω]
              simp [this, Finset.sum_const, Fintype.card_pi, Finset.card_univ, mul_assoc]
          _ ≤ ENNReal.ofReal (4 * (K : ℝ) ^ n * ρ ^ (n - 2)) * ω := by
              gcongr
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              push_cast
              have hρ_split : ρ ^ n = ρ ^ 2 * ρ ^ (n - 2) := by
                rw [← pow_add]; congr 1; omega
              calc (k : ℝ) ^ d * ((K : ℝ) * ρ) ^ n
                  ≤ (4 / ρ ^ 2) * ((K : ℝ) * ρ) ^ n := by gcongr
                _ = (4 / ρ ^ 2) * ((K : ℝ) ^ n * (ρ ^ 2 * ρ ^ (n - 2))) := by
                    rw [mul_pow, hρ_split]
                _ = 4 * (K : ℝ) ^ n * ρ ^ (n - 2) := by field_simp
          _ = C * Metric.ediam s ^ ((n : ℝ) - 2) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_right_comm, ← hρ_eq]
              congr 1
              have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
                have : (2 : ℕ) ≤ n := by omega
                exact Nat.cast_sub this
              rw [← hcast, ENNReal.rpow_natCast, ENNReal.ofReal_pow hρ_nonneg]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  have hC1_pos : (0 : ℝ≥0∞) < C + 1 := by positivity
  have hC1_ne : C + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hC_lt.ne, ENNReal.one_ne_top⟩
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / (C + 1)
  have hδ_pos : 0 < δ := ENNReal.div_pos (by positivity) hC1_ne
  have hinf : (⨅ (t : ℕ → Set (Euc n)) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ 1),
      ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((n : ℝ) - 2)) < δ := by
    refine lt_of_le_of_lt ?_ hδ_pos
    have hle := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
      ⨅ (t : ℕ → Set (Euc n)) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
        ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((n : ℝ) - 2)) 1 zero_lt_one
    have hμ : μH[(n : ℝ) - 2] A =
        ⨆ (r : ℝ≥0∞) (_ : 0 < r),
          ⨅ (t : ℕ → Set (Euc n)) (_ : A ⊆ ⋃ i, t i) (_ : ∀ i, Metric.ediam (t i) ≤ r),
            ∑' i, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((n : ℝ) - 2) :=
      Measure.hausdorffMeasure_apply ((n : ℝ) - 2) A
    rw [← hμ, hA] at hle
    exact hle
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hinf
  obtain ⟨htA, ht⟩ := iInf_lt_iff.mp ht
  obtain ⟨htd, htsum⟩ := iInf_lt_iff.mp ht
  have hcov : g '' (A ×ˢ cube d) ⊆ ⋃ i : ℕ, g '' ((A ∩ t i) ×ˢ cube d) := by
    rintro _ ⟨⟨a, p⟩, ⟨ha, hp⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (htA ha)
    exact mem_iUnion.mpr ⟨i, ⟨a, p⟩, ⟨⟨ha, hi⟩, hp⟩, rfl⟩
  calc volume (g '' (A ×ˢ cube d))
      ≤ ∑' i : ℕ, volume (g '' ((A ∩ t i) ×ˢ cube d)) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' i : ℕ, C * ⨆ (_ : (A ∩ t i).Nonempty), Metric.ediam (A ∩ t i) ^ ((n : ℝ) - 2) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        exact h_piece (A ∩ t i) inter_subset_left
          ((Metric.ediam_mono inter_subset_right).trans (htd i))
    _ ≤ ∑' i : ℕ, C * ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((n : ℝ) - 2) := by
        refine ENNReal.tsum_le_tsum fun i => mul_le_mul_right ?_ C
        refine iSup_le fun hne => ?_
        have hne' : (t i).Nonempty := hne.mono inter_subset_right
        rw [ciSup_pos hne']
        exact ENNReal.rpow_le_rpow (Metric.ediam_mono inter_subset_right)
          (by have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
              linarith)
    _ = C * ∑' i : ℕ, ⨆ (_ : (t i).Nonempty), Metric.ediam (t i) ^ ((n : ℝ) - 2) :=
        ENNReal.tsum_mul_left
    _ ≤ C * δ := mul_le_mul_right htsum.le C
    _ ≤ (C + 1) * δ := mul_le_mul_left le_self_add δ
    _ = ε := ENNReal.mul_div_cancel hC1_pos.ne' hC1_ne

lemma volume_eq_zero_of_hausdorff {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Euc n)} (hA : μH[(n : ℝ) - 2] A = 0) :
    volume A = 0 := by
  have hg : LipschitzOnWith 1 (fun p : Euc n × (Fin 0 → ℝ) => p.1) (A ×ˢ cube 0) :=
    (LipschitzWith.prod_fst).lipschitzOnWith
  have h0 := volume_image_prod_cube_eq_zero hn (by omega : 0 ≤ 2) hA hg
  have heq : (fun p : Euc n × (Fin 0 → ℝ) => p.1) '' (A ×ˢ cube 0) = A := by
    ext x; constructor
    · rintro ⟨⟨a, _⟩, ⟨ha, _⟩, rfl⟩; exact ha
    · intro hx; exact ⟨(x, Fin.elim0), ⟨hx, fun j => j.elim0⟩, rfl⟩
  rwa [heq] at h0

lemma volume_raySet_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Euc n)} (hA : μH[(n : ℝ) - 2] A = 0) (z : Euc n) (R : ℕ) :
    volume ((fun p : Euc n × (Fin 1 → ℝ) => z + ((R : ℝ) * p.2 0) • (p.1 - z)) ''
      ((A ∩ closedBall z R) ×ˢ cube 1)) = 0 := by
  have hAR : μH[(n : ℝ) - 2] (A ∩ closedBall z R) = 0 :=
    measure_mono_null inter_subset_left hA
  let K : ℝ≥0 := ⟨(R : ℝ) + (R : ℝ) * (R : ℝ), by positivity⟩
  have hg : LipschitzOnWith K
      (fun p : Euc n × (Fin 1 → ℝ) => z + ((R : ℝ) * p.2 0) • (p.1 - z))
      ((A ∩ closedBall z R) ×ˢ cube 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ => ?_
    have h1 : ‖p₁.1 - p₂.1‖ ≤ dist p₁ p₂ := by
      rw [← dist_eq_norm]; exact le_max_left _ _
    have h2 : |p₁.2 0 - p₂.2 0| ≤ dist p₁ p₂ := by
      have : dist (p₁.2 0) (p₂.2 0) ≤ dist p₁.2 p₂.2 := dist_le_pi_dist p₁.2 p₂.2 0
      rw [Real.dist_eq] at this
      exact this.trans (le_max_right _ _)
    have hp1_bd : |p₁.2 0| ≤ 1 := by
      have := hp₁.2 0 (mem_univ 0)
      rw [abs_of_nonneg this.1]; exact this.2
    have ha2_bd : ‖p₂.1 - z‖ ≤ R := by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hp₂.1.2
    rw [dist_eq_norm]
    have hdiff : (z + ((R : ℝ) * p₁.2 0) • (p₁.1 - z)) - (z + ((R : ℝ) * p₂.2 0) • (p₂.1 - z)) =
        ((R : ℝ) * p₁.2 0) • (p₁.1 - p₂.1) + ((R : ℝ) * (p₁.2 0 - p₂.2 0)) • (p₂.1 - z) := by
      module
    rw [hdiff]
    have hRnn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc ‖((R : ℝ) * p₁.2 0) • (p₁.1 - p₂.1) + ((R : ℝ) * (p₁.2 0 - p₂.2 0)) • (p₂.1 - z)‖
        ≤ ‖((R : ℝ) * p₁.2 0) • (p₁.1 - p₂.1)‖ +
          ‖((R : ℝ) * (p₁.2 0 - p₂.2 0)) • (p₂.1 - z)‖ := norm_add_le _ _
      _ = (R : ℝ) * |p₁.2 0| * ‖p₁.1 - p₂.1‖ +
          (R : ℝ) * |p₁.2 0 - p₂.2 0| * ‖p₂.1 - z‖ := by
          simp [norm_smul]
      _ ≤ (R : ℝ) * 1 * dist p₁ p₂ + (R : ℝ) * dist p₁ p₂ * (R : ℝ) := by gcongr
      _ = (K : ℝ) * dist p₁ p₂ := by
          change _ = ((R : ℝ) + (R : ℝ) * (R : ℝ)) * dist p₁ p₂; ring
  exact volume_image_prod_cube_eq_zero hn (by omega : 1 ≤ 2) hAR hg

lemma ball_sdiff_isPathConnected {n : ℕ} (hn : 3 ≤ n)
    {A : Set (Euc n)} (hA : μH[(n : ℝ) - 2] A = 0)
    (c : Euc n) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball c r \ A) := by
  have hvolA : volume A = 0 := volume_eq_zero_of_hausdorff hn hA
  have hne : (ball c r \ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (measure_ball_pos volume c hr).ne' (measure_mono_null hemp hvolA)
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  let raySet (z : Euc n) (R : ℕ) : Set (Euc n) :=
    (fun p : Euc n × (Fin 1 → ℝ) => z + ((R : ℝ) * p.2 0) • (p.1 - z)) ''
      ((A ∩ closedBall z R) ×ˢ cube 1)
  have hvol_bad : volume (⋃ R : ℕ, raySet x₀ R ∪ raySet y R) = 0 := by
    refine measure_iUnion_null fun R => measure_union_null ?_ ?_
    · exact volume_raySet_eq_zero hn hA x₀ R
    · exact volume_raySet_eq_zero hn hA y R
  have hm_ex : (ball c r \ ⋃ R : ℕ, raySet x₀ R ∪ raySet y R).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (measure_ball_pos volume c hr).ne' (measure_mono_null hemp hvol_bad)
  obtain ⟨m, hm_ball, hm_good⟩ := hm_ex
  have hseg : ∀ z ∈ ball c r \ A, (∀ R : ℕ, m ∉ raySet z R) →
      JoinedIn (ball c r \ A) z m := by
    intro z hz hmz
    refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) • z + (t : ℝ) • m
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => ⟨?_, ?_⟩⟩
    · exact (convex_ball c r) hz.1 hm_ball (by linarith [t.2.2]) t.2.1 (by ring)
    · intro ha
      by_cases ht0 : (t : ℝ) = 0
      · simp [ht0] at ha; exact hz.2 ha
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        set a := (1 - (t : ℝ)) • z + (t : ℝ) • m
        set R : ℕ := max 1 (max (Nat.ceil (1 / (t : ℝ))) (Nat.ceil (dist a z)))
        have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
        have hR_t : 1 / (t : ℝ) ≤ (R : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right _ _))
        have hR_d : dist a z ≤ (R : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
        apply hmz R
        refine ⟨(a, fun _ => 1 / ((t : ℝ) * R)), ⟨⟨ha, mem_closedBall.mpr hR_d⟩, ?_⟩, ?_⟩
        · intro _ _
          constructor
          · positivity
          · rw [div_le_one (mul_pos ht_pos hR_pos)]
            rw [div_le_iff₀ ht_pos] at hR_t
            linarith
        · dsimp only
          have hcoef : (R : ℝ) * (1 / ((t : ℝ) * R)) = 1 / (t : ℝ) := by field_simp
          rw [hcoef]
          have hsub : a - z = (t : ℝ) • (m - z) := by simp [a]; module
          rw [hsub, smul_smul]
          have h1 : 1 / (t : ℝ) * (t : ℝ) = 1 := by field_simp
          rw [h1, one_smul]; abel
  have h1 : JoinedIn (ball c r \ A) x₀ m :=
    hseg x₀ hx₀ fun R h => hm_good (mem_iUnion.mpr ⟨R, Or.inl h⟩)
  have h2 : JoinedIn (ball c r \ A) y m :=
    hseg y hy fun R h => hm_good (mem_iUnion.mpr ⟨R, Or.inr h⟩)
  exact h1.trans h2.symm

lemma isPathConnected_sdiff {n : ℕ} (hn : 3 ≤ n)
    {M A : Set (Euc n)} (hM_open : IsOpen M) (hM_conn : IsPathConnected M)
    (hA : μH[(n : ℝ) - 2] A = 0) :
    IsPathConnected (M \ A) := by
  have hvolA : volume A = 0 := volume_eq_zero_of_hausdorff hn hA
  obtain ⟨m₀, hm₀⟩ := hM_conn.nonempty
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hM_open m₀ hm₀
  obtain ⟨x₀, hx₀_b, hx₀_nA⟩ : (ball m₀ r₀ \ A).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (measure_ball_pos volume m₀ hr₀_pos).ne' (measure_mono_null hemp hvolA)
  have hx₀ : x₀ ∈ M \ A := ⟨hr₀_sub hx₀_b, hx₀_nA⟩
  let U : Set M := {z | ∃ r > 0, ball (z : Euc n) r ⊆ M ∧
    ∃ y ∈ ball (z : Euc n) r \ A, JoinedIn (M \ A) x₀ y}
  have hU_open : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun z ⟨r, hr, hsub, y, hy, hjoin⟩ => ?_
    refine ⟨r, hr, fun z' hz' => ?_⟩
    have hz'_b : (z' : Euc n) ∈ ball (z : Euc n) r := hz'
    obtain ⟨r', hr', hsub'⟩ := Metric.isOpen_iff.mp isOpen_ball (z' : Euc n) hz'_b
    obtain ⟨w, hw_b, hw_nA⟩ : (ball (z' : Euc n) r' \ A).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      exact (measure_ball_pos volume (z' : Euc n) hr').ne' (measure_mono_null hemp hvolA)
    have hpc := ball_sdiff_isPathConnected hn hA (z : Euc n) hr
    have hwy : JoinedIn (ball (z : Euc n) r \ A) y w := hpc.joinedIn y hy w ⟨hsub' hw_b, hw_nA⟩
    exact ⟨r', hr', hsub'.trans hsub, w, ⟨hw_b, hw_nA⟩,
      hjoin.trans (hwy.mono (sdiff_subset_sdiff_left hsub))⟩
  have hUc_open : IsOpen Uᶜ := by
    refine Metric.isOpen_iff.mpr fun z hz => ?_
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hM_open (z : Euc n) z.2
    refine ⟨r, hr, fun z' hz' hz'U => hz ?_⟩
    obtain ⟨r', hr', hsub', y, hy, hjoin⟩ := hz'U
    have hz'_int : (z' : Euc n) ∈ ball (z : Euc n) r ∩ ball (z' : Euc n) r' :=
      ⟨hz', mem_ball_self hr'⟩
    obtain ⟨s, hs, hssub⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_ball) _ hz'_int
    obtain ⟨w, hw_b, hw_nA⟩ : (ball (z' : Euc n) s \ A).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      exact (measure_ball_pos volume (z' : Euc n) hs).ne' (measure_mono_null hemp hvolA)
    have hpc' := ball_sdiff_isPathConnected hn hA (z' : Euc n) hr'
    have hwy := hpc'.joinedIn y hy w ⟨(hssub hw_b).2, hw_nA⟩
    exact ⟨r, hr, hsub, w, ⟨(hssub hw_b).1, hw_nA⟩,
      hjoin.trans (hwy.mono (sdiff_subset_sdiff_left hsub'))⟩
  have hU_ne : U.Nonempty := ⟨⟨x₀, hx₀.1⟩, by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hM_open x₀ hx₀.1
    exact ⟨r, hr, hsub, x₀, ⟨mem_ball_self hr, hx₀.2⟩, JoinedIn.refl hx₀⟩⟩
  have : ConnectedSpace M := isConnected_iff_connectedSpace.mp hM_conn.isConnected
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hUc_open, hU_open⟩ hU_ne
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have hyU : (⟨y, hy.1⟩ : M) ∈ U := by rw [hU_univ]; trivial
  obtain ⟨r, hr, hsub, w, hw, hjoin⟩ := hyU
  have hpc := ball_sdiff_isPathConnected hn hA y hr
  have hwy := hpc.joinedIn w hw y ⟨mem_ball_self hr, hy.2⟩
  exact hjoin.trans (hwy.mono (sdiff_subset_sdiff_left hsub))

def hat (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : ℝ :=
  max 0 (1 - |(N : ℝ) * x - (i : ℝ)|)

lemma hat_nonneg (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : 0 ≤ hat N i x := le_max_left _ _

lemma hat_le_one (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : hat N i x ≤ 1 := by
  refine max_le (by norm_num) ?_
  linarith [abs_nonneg ((N : ℝ) * x - (i : ℝ))]

lemma hat_lipschitz (N : ℕ) (i : Fin (N + 1)) : LipschitzWith N (hat N i) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : |hat N i x - hat N i y| ≤
      |(1 - |(N : ℝ) * x - (i : ℝ)|) - (1 - |(N : ℝ) * y - (i : ℝ)|)| := by
    unfold hat
    exact abs_max_sub_max_le_max 0 _ 0 _ |>.trans (by simp)
  have h2 : |(1 - |(N : ℝ) * x - (i : ℝ)|) - (1 - |(N : ℝ) * y - (i : ℝ)|)| =
      abs (|(N : ℝ) * x - (i : ℝ)| - |(N : ℝ) * y - (i : ℝ)|) := by
    rw [show (1 - |(N : ℝ) * x - (i : ℝ)|) - (1 - |(N : ℝ) * y - (i : ℝ)|) =
      -(|(N : ℝ) * x - (i : ℝ)| - |(N : ℝ) * y - (i : ℝ)|) by ring, abs_neg]
  calc |hat N i x - hat N i y|
      ≤ abs (|(N : ℝ) * x - (i : ℝ)| - |(N : ℝ) * y - (i : ℝ)|) := h1.trans_eq h2
    _ ≤ |((N : ℝ) * x - (i : ℝ)) - ((N : ℝ) * y - (i : ℝ))| := abs_abs_sub_abs_le_abs_sub _ _
    _ = (N : ℝ) * |x - y| := by
        rw [show ((N : ℝ) * x - (i : ℝ)) - ((N : ℝ) * y - (i : ℝ)) = (N : ℝ) * (x - y) by ring,
          abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]

lemma hat_pos_imp_close {N : ℕ} (hN : 0 < N) (i : Fin (N + 1)) {x : ℝ} (h : 0 < hat N i x) :
    |x - (i : ℝ) / N| < 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : 0 < 1 - |(N : ℝ) * x - (i : ℝ)| := by
    unfold hat at h
    rcases lt_max_iff.mp h with h0 | h1
    · exact (lt_irrefl 0 h0).elim
    · exact h1
  have h2 : |(N : ℝ) * x - (i : ℝ)| < 1 := by linarith
  have h3 : (N : ℝ) * |x - (i : ℝ) / N| = |(N : ℝ) * x - (i : ℝ)| := by
    calc (N : ℝ) * |x - (i : ℝ) / N|
        = |(N : ℝ)| * |x - (i : ℝ) / N| := by rw [abs_of_pos hN_pos]
      _ = |(N : ℝ) * (x - (i : ℝ) / N)| := (abs_mul _ _).symm
      _ = |(N : ℝ) * x - (i : ℝ)| := by congr 1; field_simp
  rw [lt_div_iff₀ hN_pos]
  linarith

lemma hat_zero_eval (N : ℕ) (i : Fin (N + 1)) :
    hat N i 0 = if i = 0 then 1 else 0 := by
  unfold hat
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi]
    have h1 : (1 : ℕ) ≤ (i : ℕ) :=
      Nat.one_le_iff_ne_zero.mpr (fun h => hi (Fin.ext h))
    exact_mod_cast h1

lemma hat_one_eval (N : ℕ) (i : Fin (N + 1)) :
    hat N i 1 = if i = Fin.last N then 1 else 0 := by
  unfold hat
  by_cases hi : i = Fin.last N
  · subst hi; simp
  · simp [hi]
    have hlt : (i : ℕ) < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun h => hi (Fin.ext h))
    have : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]; linarith

lemma sum_hat_eq_one {N : ℕ} (hN : 0 < N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ i : Fin (N + 1), hat N i x = 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set u : ℝ := (N : ℝ) * x
  have hu0 : 0 ≤ u := mul_nonneg hN_pos.le hx0
  have hu1 : u ≤ N := by
    calc (N : ℝ) * x ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1 hN_pos.le
    _ = N := mul_one _
  set k : ℕ := Nat.floor u
  have hk_le : k ≤ N := Nat.floor_le_of_le hu1
  by_cases hkN : k = N
  · have huN : u = N := le_antisymm hu1 (by rw [← hkN]; exact Nat.floor_le hu0)
    have hx_one : x = 1 := by
      have : (N : ℝ) * x = (N : ℝ) * 1 := by simpa [u] using huN
      exact mul_left_cancel₀ hN_pos.ne' this
    rw [hx_one]
    simp [hat_one_eval]
  · have hk_lt : k < N := lt_of_le_of_ne hk_le hkN
    let i0 : Fin (N + 1) := ⟨k, by omega⟩
    let i1 : Fin (N + 1) := ⟨k + 1, by omega⟩
    have hne : i0 ≠ i1 := by
      intro h
      have hv : i0.val = i1.val := congrArg Fin.val h
      dsimp [i0, i1] at hv
      omega
    have hfloor_le : (k : ℝ) ≤ u := Nat.floor_le hu0
    have hfloor_gt : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hzero : ∀ i : Fin (N + 1), i ≠ i0 → i ≠ i1 → hat N i x = 0 := by
      intro i hi0 hi1
      unfold hat
      refine max_eq_left ?_
      have hcases : (i : ℕ) + 1 ≤ k ∨ k + 2 ≤ (i : ℕ) := by
        have h1 : (i : ℕ) ≠ k := fun h => hi0 (Fin.ext h)
        have h2 : (i : ℕ) ≠ k + 1 := fun h => hi1 (Fin.ext h)
        omega
      rcases hcases with hle | hge
      · have : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
        have : 1 ≤ u - (i : ℝ) := by linarith
        linarith [le_abs_self (u - (i : ℝ))]
      · have : (k : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hge
        have : 1 ≤ (i : ℝ) - u := by linarith
        linarith [neg_le_abs (u - (i : ℝ))]
    have hsum : ∑ i : Fin (N + 1), hat N i x = hat N i0 x + hat N i1 x := by
      have : ∑ i : Fin (N + 1), hat N i x =
          ∑ i ∈ ({i0, i1} : Finset (Fin (N + 1))), hat N i x := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hzero i hi.1 hi.2
      rw [this, Finset.sum_pair hne]
    rw [hsum]
    have h0 : hat N i0 x = 1 - (u - k) := by
      unfold hat
      have : u - (i0 : ℝ) = u - k := by simp [i0]
      rw [show (N : ℝ) * x = u from rfl, this, abs_of_nonneg (by linarith)]
      exact max_eq_right (by linarith)
    have h1 : hat N i1 x = u - k := by
      unfold hat
      have : u - (i1 : ℝ) = u - ((k : ℝ) + 1) := by simp [i1]
      rw [show (N : ℝ) * x = u from rfl, this, abs_of_nonpos (by linarith)]
      have : 1 - -(u - ((k : ℝ) + 1)) = u - k := by ring
      rw [this]
      exact max_eq_right (by linarith)
    linarith

noncomputable def gridPt (N : ℕ) (i : Fin (N + 1)) : I :=
  ⟨(i : ℝ) / N, by
    by_cases hN : N = 0
    · subst hN; simp
    · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      exact ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast Nat.lt_succ_iff.mp i.isLt⟩⟩

lemma exists_lipschitz_approx_square {n : ℕ}
    (F : C(I × I, Euc n)) (x₀ : Euc n)
    (h1 : ∀ s : I, F (1, s) = x₀)
    (h0s : ∀ t : I, F (t, 0) = x₀)
    (h1s : ∀ t : I, F (t, 1) = x₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ≥0) (h : (Fin 2 → ℝ) → Euc n),
      LipschitzWith L h ∧
      (∀ t s : I, dist (h ![t, s]) (F (t, s)) < ε) ∧
      (∀ s : I, h ![1, s] = x₀) ∧
      (∀ t : I, h ![t, 0] = x₀) ∧
      (∀ t : I, h ![t, 1] = x₀) := by
  have huc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  set N : ℕ := max 1 (Nat.ceil (1 / δ))
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_le : 1 / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_rpos]
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil (1 / δ)
    have hmax : (Nat.ceil (1 / δ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil (1 / δ))
    have := hceil.trans hmax
    rw [div_le_iff₀ hδ_pos] at this
    linarith
  let h : (Fin 2 → ℝ) → Euc n := fun p =>
    ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (hat N i (p 0) * hat N j (p 1)) • F (gridPt N i, gridPt N j)
  let M : ℝ := ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ‖F (gridPt N i, gridPt N j)‖
  let L : ℝ≥0 := ⟨2 * (N : ℝ) * M, by
    have : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity⟩
  have hLip : LipschitzWith L h := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h0d : |p 0 - q 0| ≤ dist p q := by
      simpa [Real.dist_eq] using dist_le_pi_dist p q 0
    have h1d : |p 1 - q 1| ≤ dist p q := by
      simpa [Real.dist_eq] using dist_le_pi_dist p q 1
    rw [dist_eq_norm]
    have hdiff : h p - h q = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (hat N i (p 0) * hat N j (p 1) - hat N i (q 0) * hat N j (q 1)) •
          F (gridPt N i, gridPt N j) := by
      simp [h, ← Finset.sum_sub_distrib, sub_smul]
    rw [hdiff]
    calc ‖∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (hat N i (p 0) * hat N j (p 1) - hat N i (q 0) * hat N j (q 1)) •
              F (gridPt N i, gridPt N j)‖
        ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            ‖(hat N i (p 0) * hat N j (p 1) - hat N i (q 0) * hat N j (q 1)) •
              F (gridPt N i, gridPt N j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (2 * (N : ℝ) * dist p q) * ‖F (gridPt N i, gridPt N j)‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          have ha1 : |hat N i (p 0) - hat N i (q 0)| ≤ (N : ℝ) * |p 0 - q 0| := by
            simpa [Real.dist_eq] using (hat_lipschitz N i).dist_le_mul (p 0) (q 0)
          have hb1 : |hat N j (p 1) - hat N j (q 1)| ≤ (N : ℝ) * |p 1 - q 1| := by
            simpa [Real.dist_eq] using (hat_lipschitz N j).dist_le_mul (p 1) (q 1)
          have hbd1 : |hat N j (p 1)| ≤ 1 := by
            rw [abs_of_nonneg (hat_nonneg _ _ _)]; exact hat_le_one _ _ _
          have hbd2 : |hat N i (q 0)| ≤ 1 := by
            rw [abs_of_nonneg (hat_nonneg _ _ _)]; exact hat_le_one _ _ _
          calc |hat N i (p 0) * hat N j (p 1) - hat N i (q 0) * hat N j (q 1)|
              = |(hat N i (p 0) - hat N i (q 0)) * hat N j (p 1) +
                  hat N i (q 0) * (hat N j (p 1) - hat N j (q 1))| := by ring_nf
            _ ≤ |hat N i (p 0) - hat N i (q 0)| * |hat N j (p 1)| +
                |hat N i (q 0)| * |hat N j (p 1) - hat N j (q 1)| := by
                simpa [abs_mul] using abs_add_le
                  ((hat N i (p 0) - hat N i (q 0)) * hat N j (p 1))
                  (hat N i (q 0) * (hat N j (p 1) - hat N j (q 1)))
            _ ≤ ((N : ℝ) * dist p q) * 1 + 1 * ((N : ℝ) * dist p q) := by
                gcongr
                · exact ha1.trans (by gcongr)
                · exact hb1.trans (by gcongr)
            _ = 2 * (N : ℝ) * dist p q := by ring
      _ = (L : ℝ) * dist p q := by
          change _ = (2 * (N : ℝ) * M) * dist p q
          simp only [M, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum_w : ∀ t s : I, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      hat N i t * hat N j s = 1 := by
    intro t s
    have : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), hat N i t * hat N j s =
        (∑ i : Fin (N + 1), hat N i t) * (∑ j : Fin (N + 1), hat N j s) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [this, sum_hat_eq_one hN_pos t.2.1 t.2.2, sum_hat_eq_one hN_pos s.2.1 s.2.2, mul_one]
  refine ⟨L, h, hLip, ?_, ?_, ?_, ?_⟩
  · intro t s
    have hdiff : h ![t, s] - F (t, s) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (hat N i t * hat N j s) • (F (gridPt N i, gridPt N j) - F (t, s)) := by
      have : F (t, s) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          (hat N i t * hat N j s) • F (t, s) := by
        simp [← Finset.sum_smul, hsum_w t s]
      conv_lhs => rw [this]
      simp [h, ← Finset.sum_sub_distrib, smul_sub]
    rw [dist_eq_norm, hdiff]
    have hterm : ∀ i j : Fin (N + 1),
        ‖(hat N i t * hat N j s) • (F (gridPt N i, gridPt N j) - F (t, s))‖ ≤
          (hat N i t * hat N j s) * ε := by
      intro i j
      have hw : 0 ≤ hat N i t * hat N j s := mul_nonneg (hat_nonneg _ _ _) (hat_nonneg _ _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      by_cases hw0 : hat N i t * hat N j s = 0
      · simp [hw0]
      · have hi_pos : 0 < hat N i t := by
          by_contra hc; push Not at hc
          have : hat N i t = 0 := le_antisymm hc (hat_nonneg _ _ _)
          simp [this] at hw0
        have hj_pos : 0 < hat N j s := by
          by_contra hc; push Not at hc
          have : hat N j s = 0 := le_antisymm hc (hat_nonneg _ _ _)
          simp [this] at hw0
        have hd1 : dist (gridPt N i) t < δ := by
          have := hat_pos_imp_close hN_pos i hi_pos
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
          exact this.trans_le hinv_le
        have hd2 : dist (gridPt N j) s < δ := by
          have := hat_pos_imp_close hN_pos j hj_pos
          rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
          exact this.trans_le hinv_le
        have hF : dist (F (gridPt N i, gridPt N j)) (F (t, s)) < ε :=
          hδ (by rw [Prod.dist_eq]; exact max_lt hd1 hd2)
        rw [dist_eq_norm] at hF
        exact mul_le_mul_of_nonneg_left hF.le hw
    have hlt_one : ∃ i j : Fin (N + 1), 0 < hat N i t * hat N j s := by
      by_contra hc; push Not at hc
      have : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), hat N i t * hat N j s = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          le_antisymm (hc i j) (mul_nonneg (hat_nonneg _ _ _) (hat_nonneg _ _ _))
      linarith [hsum_w t s]
    obtain ⟨i₀, j₀, hij₀⟩ := hlt_one
    have hstrict :
        ‖(hat N i₀ t * hat N j₀ s) • (F (gridPt N i₀, gridPt N j₀) - F (t, s))‖ <
          (hat N i₀ t * hat N j₀ s) * ε := by
      have hw : 0 ≤ hat N i₀ t * hat N j₀ s := hij₀.le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      have hi_pos : 0 < hat N i₀ t := by
        by_contra hc; push Not at hc
        have : hat N i₀ t = 0 := le_antisymm hc (hat_nonneg _ _ _)
        simp [this] at hij₀
      have hj_pos : 0 < hat N j₀ s := by
        by_contra hc; push Not at hc
        have : hat N j₀ s = 0 := le_antisymm hc (hat_nonneg _ _ _)
        simp [this] at hij₀
      have hd1 : dist (gridPt N i₀) t < δ := by
        have := hat_pos_imp_close hN_pos i₀ hi_pos
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        exact this.trans_le hinv_le
      have hd2 : dist (gridPt N j₀) s < δ := by
        have := hat_pos_imp_close hN_pos j₀ hj_pos
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        exact this.trans_le hinv_le
      have hF : ‖F (gridPt N i₀, gridPt N j₀) - F (t, s)‖ < ε := by
        rw [← dist_eq_norm]; exact hδ (by rw [Prod.dist_eq]; exact max_lt hd1 hd2)
      exact mul_lt_mul_of_pos_left hF hij₀
    calc ‖∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            (hat N i t * hat N j s) • (F (gridPt N i, gridPt N j) - F (t, s))‖
        ≤ ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
            ‖(hat N i t * hat N j s) • (F (gridPt N i, gridPt N j) - F (t, s))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (hat N i t * hat N j s) * ε := by
          refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hterm i j)
            ⟨i₀, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hterm i₀ j)
              ⟨j₀, Finset.mem_univ _, hstrict⟩⟩
      _ = (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), hat N i t * hat N j s) * ε := by
          simp [Finset.sum_mul]
      _ = ε := by rw [hsum_w t s, one_mul]
  · intro s
    have hgrid : gridPt N (Fin.last N) = 1 := by
      ext; simp [gridPt, hN_rpos.ne']
    simp [h, hat_one_eval, hgrid, h1, ← Finset.sum_smul, sum_hat_eq_one hN_pos s.2.1 s.2.2]
  · intro t
    have hgrid : gridPt N 0 = 0 := by ext; simp [gridPt]
    simp [h, hat_zero_eval, hgrid, h0s, ← Finset.sum_smul, sum_hat_eq_one hN_pos t.2.1 t.2.2]
  · intro t
    have hgrid : gridPt N (Fin.last N) = 1 := by
      ext; simp [gridPt, hN_rpos.ne']
    simp [h, hat_one_eval, hgrid, h1s, ← Finset.sum_smul, sum_hat_eq_one hN_pos t.2.1 t.2.2]

end OMA_Proof_mo_182136

open scoped MeasureTheory unitInterval
open MeasureTheory Metric Set Topology OMA_Proof_mo_182136

theorem OMA.solution : type_of% @OMA.S_mo_182136.main := by
  intro n hn M A hM_open hM_sc hA_closed hA_meas
  by_cases hn2 : n = 2
  · subst hn2
    have hA_empty : A = ∅ := by
      by_contra hne
      have hnon : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have h1 : (1 : ENNReal) ≤ μH[(0 : ℝ)] A :=
        Measure.one_le_hausdorffMeasure_zero_of_nonempty hnon
      have h0 : μH[(0 : ℝ)] A = 0 := by simpa using hA_meas
      rw [h0] at h1
      exact not_le_of_gt zero_lt_one h1
    rw [hA_empty, sdiff_empty]
    exact hM_sc
  have hn3 : 3 ≤ n := by omega
  have hM_pc : IsPathConnected M :=
    isPathConnected_iff_pathConnectedSpace.mpr (by
      have : SimplyConnectedSpace M := hM_sc; infer_instance)
  have hMA_pc : IsPathConnected (M \ A) := isPathConnected_sdiff hn3 hM_open hM_pc hA_meas
  have hMA_pcs : PathConnectedSpace (M \ A : Set (Euc n)) :=
    isPathConnected_iff_pathConnectedSpace.mp hMA_pc
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hMA_pcs, fun x₀ γ => ?_⟩
  let γM : Path (⟨x₀.1, x₀.2.1⟩ : M) ⟨x₀.1, x₀.2.1⟩ :=
    { toFun := fun s => ⟨(γ s).1, (γ s).2.1⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
      source' := by ext; simp
      target' := by ext; simp }
  have hnull : γM.Homotopic (Path.refl (⟨x₀.1, x₀.2.1⟩ : M)) :=
    @SimplyConnectedSpace.paths_homotopic M _ hM_sc _ _ γM (Path.refl _)
  obtain ⟨H⟩ := hnull
  let F : C(I × I, Euc n) :=
    ⟨fun p => (H p).1, continuous_subtype_val.comp H.continuous⟩
  have hF1 : ∀ s : I, F (1, s) = x₀.1 := fun s => by simp [F]
  have hF0s : ∀ t : I, F (t, 0) = x₀.1 := fun t => by
    exact congrArg Subtype.val ((H.prop' t 0 (by simp)).trans γM.source)
  have hF1s : ∀ t : I, F (t, 1) = x₀.1 := fun t => by
    exact congrArg Subtype.val ((H.prop' t 1 (by simp)).trans γM.target)
  have hF0 : ∀ s : I, F (0, s) = (γ s).1 := fun s => by simp [F, γM]
  have hK1_sub : Set.range F ⊆ M := by rintro _ ⟨p, rfl⟩; exact (H p).2
  have hK2_sub : Set.range (fun s : I => (γ s).1) ⊆ Aᶜ := by
    rintro _ ⟨s, rfl⟩; exact (γ s).2.2
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ :=
    (isCompact_range F.continuous).exists_thickening_subset_open hM_open hK1_sub
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ :=
    (isCompact_range (continuous_subtype_val.comp γ.continuous)).exists_thickening_subset_open
      hA_closed.isOpen_compl hK2_sub
  set ε : ℝ := min ε₁ ε₂ / 2
  have hε_pos : 0 < ε := by positivity
  have hball_M : ∀ p : I × I, ball (F p) (2 * ε) ⊆ M := by
    intro p x hx
    apply hε₁
    refine Metric.mem_thickening_iff.mpr ⟨F p, ⟨p, rfl⟩, ?_⟩
    exact hx.trans_le (by simp [ε]; linarith [min_le_left ε₁ ε₂])
  have hball_Ac : ∀ s : I, ball (γ s).1 (2 * ε) ⊆ Aᶜ := by
    intro s x hx
    apply hε₂
    refine Metric.mem_thickening_iff.mpr ⟨(γ s).1, ⟨s, rfl⟩, ?_⟩
    exact hx.trans_le (by simp [ε]; linarith [min_le_right ε₁ ε₂])
  obtain ⟨L, h, hLip, happrox, hh1, hh0s, hh1s⟩ :=
    exists_lipschitz_approx_square F x₀.1 hF1 hF0s hF1s hε_pos
  let g : Euc n × (Fin 2 → ℝ) → Euc n := fun p => p.1 - h p.2
  have hgLip : LipschitzOnWith (1 + L) g (A ×ˢ cube 2) := by
    refine (LipschitzWith.of_dist_le_mul fun p q => ?_).lipschitzOnWith
    have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    calc dist (p.1 - h p.2) (q.1 - h q.2)
        = ‖(p.1 - q.1) - (h p.2 - h q.2)‖ := by rw [dist_eq_norm]; congr 1; abel
      _ ≤ ‖p.1 - q.1‖ + ‖h p.2 - h q.2‖ := norm_sub_le _ _
      _ = dist p.1 q.1 + dist (h p.2) (h q.2) := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ dist p q + (L : ℝ) * dist p.2 q.2 := by gcongr; exact hLip.dist_le_mul _ _
      _ ≤ dist p q + (L : ℝ) * dist p q := by gcongr
      _ = ((1 + L : NNReal) : ℝ) * dist p q := by push_cast; ring
  have hS_vol : volume (g '' (A ×ˢ cube 2)) = 0 :=
    volume_image_prod_cube_eq_zero hn3 le_rfl hA_meas hgLip
  have hv_ex : (ball (0 : Euc n) ε \ g '' (A ×ˢ cube 2)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact (measure_ball_pos volume (0 : Euc n) hε_pos).ne' (measure_mono_null hemp hS_vol)
  obtain ⟨v, hv_ball, hv_notS⟩ := hv_ex
  have hv_norm : ‖v‖ < ε := by simpa [mem_ball, dist_zero_right] using hv_ball
  have hmem_hv : ∀ t s : I, h ![t, s] + v ∈ M \ A := by
    intro t s
    constructor
    · apply hball_M (t, s)
      rw [mem_ball]
      calc dist (h ![t, s] + v) (F (t, s))
          ≤ dist (h ![t, s] + v) (h ![t, s]) + dist (h ![t, s]) (F (t, s)) := dist_triangle _ _ _
        _ = ‖v‖ + dist (h ![t, s]) (F (t, s)) := by simp [dist_eq_norm]
        _ < ε + ε := add_lt_add hv_norm (happrox t s)
        _ = 2 * ε := by ring
    · intro ha
      apply hv_notS
      refine ⟨(h ![t, s] + v, ![t, s]), ⟨ha, ?_⟩, ?_⟩
      · intro j _; fin_cases j <;> simp [t.2, s.2]
      · simp [g]
  have hmem_seg : ∀ t u : I, x₀.1 + ((t : ℝ) * (u : ℝ)) • v ∈ M \ A := by
    intro t u
    have hd : dist (x₀.1 + ((t : ℝ) * (u : ℝ)) • v) (γ 0).1 < 2 * ε := by
      rw [show (γ 0).1 = x₀.1 by simp, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg t.2.1 u.2.1)]
      calc (t : ℝ) * (u : ℝ) * ‖v‖ ≤ 1 * 1 * ‖v‖ := by
            have htu : (t : ℝ) * (u : ℝ) ≤ 1 * 1 := mul_le_mul t.2.2 u.2.2 u.2.1 zero_le_one
            exact mul_le_mul_of_nonneg_right htu (norm_nonneg v)
        _ = ‖v‖ := by ring
        _ < 2 * ε := by linarith
    exact ⟨by simpa [hF0 0] using hball_M (0, 0) (by simpa [hF0 0] using hd), hball_Ac 0 hd⟩
  have hmem_mid : ∀ t s : I, (1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • (h ![0, s] + v) ∈ M \ A := by
    intro t s
    have hd : dist ((1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • (h ![0, s] + v)) (γ s).1 < 2 * ε := by
      rw [dist_eq_norm]
      have heq : (1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • (h ![0, s] + v) - (γ s).1 =
          (t : ℝ) • ((h ![0, s] - F (0, s)) + v) := by
        rw [hF0 s]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      calc (t : ℝ) * ‖(h ![0, s] - F (0, s)) + v‖
          ≤ 1 * (‖h ![0, s] - F (0, s)‖ + ‖v‖) := by
            gcongr
            · exact t.2.2
            · exact norm_add_le _ _
        _ = dist (h ![0, s]) (F (0, s)) + ‖v‖ := by rw [one_mul, dist_eq_norm]
        _ < ε + ε := add_lt_add (happrox 0 s) hv_norm
        _ = 2 * ε := by ring
    exact ⟨hball_M (0, s) (by simpa [hF0 s] using hd), hball_Ac s hd⟩
  have h00 : h ![0, 0] = x₀.1 := by simpa using hh0s 0
  have h01_pt : h ![0, 1] = x₀.1 := by simpa using hh1s 0
  have hγ0 : (γ 0).1 = x₀.1 := congrArg Subtype.val γ.source
  have hγ1 : (γ 1).1 = x₀.1 := congrArg Subtype.val γ.target
  let pt1 : (M \ A : Set (Euc n)) := ⟨x₀.1 + v, by simpa using hmem_seg 1 1⟩
  let seg : Path x₀ pt1 :=
    { toFun := fun u => ⟨x₀.1 + (u : ℝ) • v, by simpa using hmem_seg 1 u⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [pt1]) }
  let q : Path pt1 pt1 :=
    { toFun := fun s => ⟨h ![0, s] + v, hmem_hv 0 s⟩
      continuous_toFun := by
        refine (Continuous.add ?_ continuous_const).subtype_mk _
        refine hLip.continuous.comp (continuous_pi fun j => ?_)
        fin_cases j <;> fun_prop
      source' := Subtype.ext (by show h ![0, 0] + v = x₀.1 + v; rw [h00])
      target' := Subtype.ext (by show h ![0, 1] + v = x₀.1 + v; rw [h01_pt]) }
  have hq_null : q.Homotopic (Path.refl pt1) :=
    ⟨{
      toFun := fun p => ⟨h ![p.1, p.2] + v, hmem_hv p.1 p.2⟩
      continuous_toFun := by
        refine (Continuous.add ?_ continuous_const).subtype_mk _
        refine hLip.continuous.comp (continuous_pi fun j => ?_)
        fin_cases j <;> fun_prop
      map_zero_left := fun s => Subtype.ext (by show h ![0, s] + v = h ![0, s] + v; rfl)
      map_one_left := fun s => Subtype.ext (by
        show h ![1, s] + v = x₀.1 + v; rw [show h ![1, s] = x₀.1 from hh1 s])
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · exact Subtype.ext (by
            show h ![t, 0] + v = h ![0, 0] + v; rw [show h ![t, 0] = x₀.1 from hh0s t, h00])
        · exact Subtype.ext (by
            show h ![t, 1] + v = h ![0, 1] + v; rw [show h ![t, 1] = x₀.1 from hh1s t, h01_pt])
    }⟩
  let pt (t : I) : (M \ A : Set (Euc n)) := ⟨x₀.1 + (t : ℝ) • v, by simpa using hmem_seg t 1⟩
  let segAt (t : I) : Path x₀ (pt t) :=
    { toFun := fun u => ⟨x₀.1 + ((t : ℝ) * (u : ℝ)) • v, hmem_seg t u⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [pt]) }
  let midAt (t : I) : Path (pt t) (pt t) :=
    { toFun := fun s => ⟨(1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • (h ![0, s] + v), hmem_mid t s⟩
      continuous_toFun := by
        refine (Continuous.add ?_ ?_).subtype_mk _
        · exact (continuous_subtype_val.comp γ.continuous).const_smul (1 - (t : ℝ))
        · refine (Continuous.add ?_ continuous_const).const_smul (t : ℝ)
          refine hLip.continuous.comp (continuous_pi fun j => ?_)
          fin_cases j <;> fun_prop
      source' := Subtype.ext (by
        show (1 - (t : ℝ)) • (γ 0).1 + (t : ℝ) • (h ![0, 0] + v) = x₀.1 + (t : ℝ) • v
        rw [hγ0, h00]; module)
      target' := Subtype.ext (by
        show (1 - (t : ℝ)) • (γ 1).1 + (t : ℝ) • (h ![0, 1] + v) = x₀.1 + (t : ℝ) • v
        rw [hγ1, h01_pt]; module) }
  let loopAt (t : I) : Path x₀ x₀ := ((segAt t).trans (midAt t)).trans (segAt t).symm
  have hloop_cont : Continuous (fun p : I × I => loopAt p.1 p.2) := by
    let dbl (x : ℝ) : I := Set.projIcc 0 1 zero_le_one (2 * x)
    let dblSub (x : ℝ) : I := Set.projIcc 0 1 zero_le_one (2 * x - 1)
    let segFn (t u : I) : Euc n := x₀.1 + ((t : ℝ) * (u : ℝ)) • v
    let midFn (t s : I) : Euc n := (1 - (t : ℝ)) • (γ s).1 + (t : ℝ) • (h ![0, s] + v)
    have hdbl_c : Continuous dbl := continuous_projIcc.comp (by fun_prop)
    have hdblSub_c : Continuous dblSub := continuous_projIcc.comp (by fun_prop)
    have hseg_c : Continuous (fun p : I × I => segFn p.1 p.2) := by
      change Continuous (fun p : I × I => x₀.1 + ((p.1 : ℝ) * (p.2 : ℝ)) • v)
      fun_prop
    have hmid_c : Continuous (fun p : I × I => midFn p.1 p.2) := by
      change Continuous (fun p : I × I =>
        (1 - (p.1 : ℝ)) • (γ p.2).1 + (p.1 : ℝ) • (h ![0, p.2] + v))
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
      · refine (continuous_subtype_val.comp continuous_fst).smul
          (Continuous.add ?_ continuous_const)
        refine hLip.continuous.comp (continuous_pi fun j => ?_)
        fin_cases j <;> fun_prop
    let smFn (t s : I) : Euc n :=
      if (s : ℝ) ≤ 1 / 2 then segFn t (dbl s) else midFn t (dblSub s)
    have hsm_c : Continuous (fun p : I × I => smFn p.1 p.2) := by
      refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (hseg_c.comp (continuous_fst.prodMk (hdbl_c.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn
        (hmid_c.comp (continuous_fst.prodMk (hdblSub_c.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn ?_
      intro p hp
      have hs : (p.2 : ℝ) = 1 / 2 := hp
      have h1 : dbl p.2 = 1 := Subtype.ext (by
        change (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) : ℝ) = 1
        rw [hs, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Set.projIcc_of_mem zero_le_one (by norm_num : (1 : ℝ) ∈ Icc 0 1)])
      have h2 : dblSub p.2 = 0 := Subtype.ext (by
        change (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) : ℝ) = 0
        rw [hs, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
          Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1)])
      dsimp only [segFn, midFn]
      rw [h1, h2]
      show x₀.1 + ((p.1 : ℝ) * 1) • v = (1 - (p.1 : ℝ)) • (γ 0).1 + (p.1 : ℝ) • (h ![0, 0] + v)
      rw [hγ0, h00]; module
    have hsm_eq : ∀ t s : I, ((segAt t).trans (midAt t) s).1 = smFn t s := by
      intro t s
      rw [Path.trans_apply]
      dsimp only [smFn]
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [dif_pos hs, if_pos hs]
        have h1 : dbl s = ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1, s.2.2]⟩ :=
          Subtype.ext (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [s.2.1, s.2.2])))
        rw [h1]; rfl
      · rw [dif_neg hs, if_neg hs]
        have h2 : dblSub s = ⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩ :=
          Subtype.ext (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [s.2.1, s.2.2])))
        rw [h2]; rfl
    have hloop_eq : (fun p : I × I => (loopAt p.1 p.2).1) = fun p =>
        if (p.2 : ℝ) ≤ 1 / 2 then smFn p.1 (dbl p.2) else segFn p.1 (unitInterval.symm (dblSub p.2)) := by
      funext p
      dsimp only [loopAt]
      rw [Path.trans_apply]
      by_cases hs : (p.2 : ℝ) ≤ 1 / 2
      · rw [dif_pos hs, if_pos hs]
        have h1 : dbl p.2 = ⟨2 * (p.2 : ℝ), by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩ :=
          Subtype.ext (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [p.2.2.1, p.2.2.2])))
        rw [h1]; exact hsm_eq p.1 _
      · rw [dif_neg hs, if_neg hs]
        have h2 : dblSub p.2 = ⟨2 * (p.2 : ℝ) - 1, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩ :=
          Subtype.ext (congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [p.2.2.1, p.2.2.2])))
        rw [Path.symm_apply, h2]; rfl
    have hloop_val_c : Continuous (fun p : I × I => (loopAt p.1 p.2).1) := by
      rw [hloop_eq]
      refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (hsm_c.comp (continuous_fst.prodMk (hdbl_c.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn
        (hseg_c.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp
          (hdblSub_c.comp (continuous_subtype_val.comp continuous_snd))))).continuousOn ?_
      intro p hp
      have hs : (p.2 : ℝ) = 1 / 2 := hp
      have h1 : dbl p.2 = 1 := Subtype.ext (by
        change (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) : ℝ) = 1
        rw [hs, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          Set.projIcc_of_mem zero_le_one (by norm_num : (1 : ℝ) ∈ Icc 0 1)])
      have h2 : dblSub p.2 = 0 := Subtype.ext (by
        change (Set.projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) : ℝ) = 0
        rw [hs, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
          Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Icc 0 1)])
      rw [h1, h2]
      dsimp only [smFn, midFn, segFn]
      rw [if_neg (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2)]
      have hds1 : dblSub ((1 : I) : ℝ) = 1 := Subtype.ext (by
        change (Set.projIcc 0 1 zero_le_one (2 * (1 : ℝ) - 1) : ℝ) = 1
        rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num,
          Set.projIcc_of_mem zero_le_one (by norm_num : (1 : ℝ) ∈ Icc 0 1)])
      rw [hds1]
      have hsym0 : ((unitInterval.symm 0 : I) : ℝ) = 1 := by simp
      rw [hsym0]
      show (1 - (p.1 : ℝ)) • (γ 1).1 + (p.1 : ℝ) • (h ![0, 1] + v) = x₀.1 + ((p.1 : ℝ) * 1) • v
      rw [hγ1, h01_pt]; module
    exact hloop_val_c.subtype_mk _
  have h01 : (loopAt 0).Homotopic (loopAt 1) :=
    ⟨{
      toFun := fun p => loopAt p.1 p.2
      continuous_toFun := hloop_cont
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := fun t s hs => by
        rcases hs with rfl | rfl <;> simp [loopAt]
    }⟩
  have h0_eq : (loopAt 0).Homotopic γ := by
    have heq : loopAt 0 = ((Path.refl x₀).trans γ).trans (Path.refl x₀) := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      change (loopAt 0 s).1 = (((Path.refl x₀).trans γ).trans (Path.refl x₀) s).1
      dsimp only [loopAt]
      rw [Path.trans_apply, Path.trans_apply]
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [dif_pos hs, dif_pos hs, Path.trans_apply, Path.trans_apply]
        by_cases hs2 : 2 * (s : ℝ) ≤ 1 / 2
        · rw [dif_pos hs2, dif_pos hs2]; simp [segAt]
        · rw [dif_neg hs2, dif_neg hs2]; simp [midAt]
      · rw [dif_neg hs, dif_neg hs, Path.symm_apply]; simp [segAt]
    rw [heq]
    exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans γ)
  have h1_eq : (loopAt 1).Homotopic (Path.refl x₀) := by
    have heq : loopAt 1 = (seg.trans q).trans seg.symm := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      change (loopAt 1 s).1 = ((seg.trans q).trans seg.symm s).1
      dsimp only [loopAt]
      rw [Path.trans_apply, Path.trans_apply]
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [dif_pos hs, dif_pos hs, Path.trans_apply, Path.trans_apply]
        by_cases hs2 : 2 * (s : ℝ) ≤ 1 / 2
        · rw [dif_pos hs2, dif_pos hs2]; simp [segAt, seg]
        · rw [dif_neg hs2, dif_neg hs2]; simp [midAt, q]
      · rw [dif_neg hs, dif_neg hs, Path.symm_apply, Path.symm_apply]; simp [segAt, seg]
    rw [heq]
    have hstep1 : (seg.trans q).Homotopic (seg.trans (Path.refl pt1)) :=
      Path.Homotopic.hcomp (Path.Homotopic.refl seg) hq_null
    have hstep2 : ((seg.trans q).trans seg.symm).Homotopic
        ((seg.trans (Path.refl pt1)).trans seg.symm) :=
      Path.Homotopic.hcomp hstep1 (Path.Homotopic.refl seg.symm)
    exact hstep2.trans ((Path.Homotopic.hcomp (Path.Homotopic.trans_refl seg)
      (Path.Homotopic.refl seg.symm)).trans (Path.Homotopic.trans_symm seg))
  exact h0_eq.symm.trans (h01.trans h1_eq)
