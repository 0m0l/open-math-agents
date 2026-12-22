import OMAReductions.R_mo_512617_R1

/-!
# Proof of `mo-512617.R1.H2`

We bound the expected number of near disjoint `j`-subset pairs `(p₁, p₂)` having
an intermediate `j`-subset sum `u` strictly between them by `(15 / 2048) * C(k - j, j)
≤ C(k - j, j) / 128`.
-/

open scoped BigOperators ENNReal
open MeasureTheory OMA.S_mo_512617

namespace OMA.Proof_mo_512617_R1_H2

/-- Elementary inductive bound `(3 * k + 1) * ((2 * k).choose k)^2 ≤ (4 ^ k)^2`. -/
lemma centralBinom_sq_le (k : ℕ) : (3 * k + 1) * ((2 * k).choose k) ^ 2 ≤ (4 ^ k) ^ 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      rwa [show 2 * k + 1 - k = k + 1 by omega] at h
    have hstep1 : (k + 1) * (2 * k + 1).choose k = (2 * k + 1) * (2 * k).choose k := by
      have h := Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsymm] at h
      linarith
    have hstep2 : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]
      ring
    have hrel : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      rw [hstep2]
      linarith
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (k + 1) ^ 2)
    have hLHS :
        (k + 1) ^ 2 * ((3 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) =
          (3 * k + 4) * (2 * (2 * k + 1)) ^ 2 * ((2 * k).choose k) ^ 2 := by
      have hc : (2 * (k + 1)).choose (k + 1) = (2 * k + 2).choose (k + 1) := by ring_nf
      rw [hc]
      calc
        (k + 1) ^ 2 * ((3 * (k + 1) + 1) * ((2 * k + 2).choose (k + 1)) ^ 2)
            = (3 * k + 4) * ((k + 1) * (2 * k + 2).choose (k + 1)) ^ 2 := by ring
        _ = (3 * k + 4) * (2 * (2 * k + 1) * (2 * k).choose k) ^ 2 := by rw [hrel]
        _ = (3 * k + 4) * (2 * (2 * k + 1)) ^ 2 * ((2 * k).choose k) ^ 2 := by ring
    have hpoly : (3 * k + 4) * (2 * (2 * k + 1)) ^ 2 ≤ 16 * (k + 1) ^ 2 * (3 * k + 1) := by
      nlinarith
    have hmul :
        (3 * k + 4) * (2 * (2 * k + 1)) ^ 2 * ((2 * k).choose k) ^ 2 ≤
          16 * (k + 1) ^ 2 * ((3 * k + 1) * ((2 * k).choose k) ^ 2) := by
      calc
        (3 * k + 4) * (2 * (2 * k + 1)) ^ 2 * ((2 * k).choose k) ^ 2
            ≤ (16 * (k + 1) ^ 2 * (3 * k + 1)) * ((2 * k).choose k) ^ 2 :=
              Nat.mul_le_mul_right _ hpoly
        _ = 16 * (k + 1) ^ 2 * ((3 * k + 1) * ((2 * k).choose k) ^ 2) := by ring
    have hRHS :
        16 * (k + 1) ^ 2 * (4 ^ k) ^ 2 = (k + 1) ^ 2 * (4 ^ (k + 1)) ^ 2 := by
      rw [pow_succ]
      ring
    rw [hLHS, ← hRHS]
    exact hmul.trans (Nat.mul_le_mul_left _ ih)

/-- Binomial maximum probability bound `2 * C(m - 1, r) / 2 ^ (m - 1) ≤ √3 / √m` for `m ≥ 2`. -/
lemma choose_div_pow_le_sqrt3 (m r : ℕ) (hm : 2 ≤ m) :
    2 * ((m - 1).choose r : ℝ) / (2 : ℝ) ^ (m - 1) ≤ Real.sqrt 3 / Real.sqrt m := by
  have hmid : (m - 1).choose r ≤ (m - 1).choose ((m - 1) / 2) := Nat.choose_le_middle r (m - 1)
  have hmono :
      2 * ((m - 1).choose r : ℝ) / (2 : ℝ) ^ (m - 1) ≤
        2 * ((m - 1).choose ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ (m - 1) := by
    gcongr
  refine hmono.trans ?_
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ((m - 1).choose ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ (m - 1)),
    ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 3)]
  apply Real.sqrt_le_sqrt
  rcases Nat.even_or_odd (m - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by omega
    have hm1 : m - 1 = 2 * k := by omega
    have hm_eq : m = 2 * k + 1 := by omega
    have hhalf : (m - 1) / 2 = k := by omega
    have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [pow_mul]
      norm_num
    rw [hhalf, hm1, hm_eq, hpow]
    have hnat : (3 * (k : ℝ) + 1) * (((2 * k).choose k : ℝ) ^ 2) ≤ ((4 : ℝ) ^ k) ^ 2 := by
      exact_mod_cast centralBinom_sq_le k
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2sq]
    have hline : (4 : ℝ) * (2 * k + 1) ≤ 3 * (3 * k + 1) := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    calc
      4 * ((2 * k).choose k : ℝ) ^ 2 * ((2 * k + 1 : ℕ) : ℝ)
          = ((2 * k).choose k : ℝ) ^ 2 * (4 * (2 * k + 1)) := by push_cast; ring
      _ ≤ ((2 * k).choose k : ℝ) ^ 2 * (3 * (3 * k + 1)) := by gcongr
      _ = 3 * ((3 * k + 1) * ((2 * k).choose k : ℝ) ^ 2) := by ring
      _ ≤ 3 * ((4 : ℝ) ^ k) ^ 2 := by gcongr
  · have hm_eq : m = 2 * k + 2 := by omega
    have hhalf : (m - 1) / 2 = k := by omega
    have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have h := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      rwa [show 2 * k + 1 - k = k + 1 by omega] at h
    have hstep : (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ, hsymm]
      ring
    have hnat : (3 * ((k : ℝ) + 1) + 1) * (((2 * k + 2).choose (k + 1) : ℝ) ^ 2) ≤
        ((4 : ℝ) ^ (k + 1)) ^ 2 := by
      exact_mod_cast centralBinom_sq_le (k + 1)
    rw [hhalf, hk, hm_eq]
    have hpow : (2 : ℝ) ^ (2 * k + 1) = (4 : ℝ) ^ (k + 1) / 2 := by
      rw [show (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) by rw [pow_mul]; norm_num,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    have hstepR : ((2 * k + 1).choose k : ℝ) = ((2 * k + 2).choose (k + 1) : ℝ) / 2 := by
      have : ((2 * k + 2).choose (k + 1) : ℝ) = 2 * ((2 * k + 1).choose k : ℝ) := by exact_mod_cast hstep
      linarith
    rw [hstepR]
    have hsimp : 2 * (((2 * k + 2).choose (k + 1) : ℝ) / 2) / ((4 : ℝ) ^ (k + 1) / 2) =
        2 * ((2 * k + 2).choose (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) := by ring
    rw [hsimp, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2sq]
    have hline : (4 : ℝ) * (2 * k + 2) ≤ 3 * (3 * (k + 1) + 1) := by
      have hk0 : (0 : ℝ) ≤ k := by positivity
      linarith
    calc
      4 * ((2 * k + 2).choose (k + 1) : ℝ) ^ 2 * ((2 * k + 2 : ℕ) : ℝ)
          = ((2 * k + 2).choose (k + 1) : ℝ) ^ 2 * (4 * (2 * k + 2)) := by push_cast; ring
      _ ≤ ((2 * k + 2).choose (k + 1) : ℝ) ^ 2 * (3 * (3 * (k + 1) + 1)) := by gcongr
      _ = 3 * ((3 * (k + 1) + 1) * ((2 * k + 2).choose (k + 1) : ℝ) ^ 2) := by ring
      _ ≤ 3 * ((4 : ℝ) ^ (k + 1)) ^ 2 := by gcongr

/-- Exact formula for `volume (Set.Ico 0 1 ∩ Set.Icc a b)` on `ℝ`. -/
lemma volume_Ico_inter_Icc (a b : ℝ) :
    volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc a b) = ENNReal.ofReal (min 1 b - max 0 a) := by
  have hae : ∀ᵐ t : ℝ, t ∈ Set.Ico (0 : ℝ) 1 ∩ Set.Icc a b ↔ t ∈ Set.Icc (0 : ℝ) 1 ∩ Set.Icc a b := by
    rw [MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := (1 : ℝ)))
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc] at ht
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    apply ht
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨h1, h2.le⟩, h3⟩
    · exact ⟨⟨h1, lt_of_le_of_ne h2 hne⟩, h3⟩
  have hae' : (Set.Ico (0 : ℝ) 1 ∩ Set.Icc a b : Set ℝ) =ᵐ[volume]
      (Set.Icc (0 : ℝ) 1 ∩ Set.Icc a b : Set ℝ) :=
    hae.mono fun _ ht => propext ht
  rw [measure_congr hae', Set.Icc_inter_Icc, Real.volume_Icc]

/-- Sum of `volume (Ico 0 1 ∩ Icc (a - r/2) (a - r/2 + δ))` over `r < n + 1` is at most `2 * δ`. -/
lemma sum_Ico_inter_Icc_le (n : ℕ) (a δ : ℝ) :
    (∑ r ∈ Finset.range (n + 1),
      volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) ≤
      2 * ENNReal.ofReal δ := by
  have heven_odd :
      (∑ r ∈ Finset.range (n + 1),
        volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) =
      (∑ r ∈ (Finset.range (n + 1)).filter (fun r => r % 2 = 0),
        volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) +
      (∑ r ∈ (Finset.range (n + 1)).filter (fun r => ¬ r % 2 = 0),
        volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun r => r % 2 = 0) _).symm
  rw [heven_odd, two_mul]
  have shift_bound : ∀ (s : Finset ℕ) (c : ℝ),
      (∀ r ∈ s, (r : ℝ) / 2 = ((r / 2 : ℕ) : ℝ) + c) →
      (∀ r ∈ s, ∀ r' ∈ s, r / 2 = r' / 2 → r = r') →
      (∑ r ∈ s, volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) ≤
        ENNReal.ofReal δ := by
    intro s c hc hinj
    have hshift (r : ℕ) (hr : r ∈ s) :
        volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ)) =
          volume (Set.Ico ((r / 2 : ℕ) : ℝ) (((r / 2 : ℕ) : ℝ) + 1) ∩ Set.Icc (a - c) (a - c + δ)) := by
      have hcr := hc r hr
      have hpre :
          Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ) =
            (fun t : ℝ => t + ((r / 2 : ℕ) : ℝ)) ⁻¹'
              (Set.Ico ((r / 2 : ℕ) : ℝ) (((r / 2 : ℕ) : ℝ) + 1) ∩ Set.Icc (a - c) (a - c + δ)) := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_Icc]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [hpre]
      exact (measurePreserving_add_right (volume : Measure ℝ) ((r / 2 : ℕ) : ℝ)).measure_preimage
        ((measurableSet_Ico.inter measurableSet_Icc).nullMeasurableSet)
    have hrewrite :
        (∑ r ∈ s, volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) =
          ∑ q ∈ s.image (fun r : ℕ => r / 2),
            volume (Set.Ico (q : ℝ) ((q : ℝ) + 1) ∩ Set.Icc (a - c) (a - c + δ)) := by
      rw [Finset.sum_image (f := fun q : ℕ =>
        volume (Set.Ico (q : ℝ) ((q : ℝ) + 1) ∩ Set.Icc (a - c) (a - c + δ))) hinj]
      exact Finset.sum_congr rfl fun r hr => hshift r hr
    rw [hrewrite]
    have hdisj :
        ((s.image (fun r : ℕ => r / 2)) : Set ℕ).PairwiseDisjoint
          (fun q : ℕ => Set.Ico (q : ℝ) ((q : ℝ) + 1) ∩ Set.Icc (a - c) (a - c + δ)) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro t ⟨⟨h1a, h1b⟩, _⟩ ⟨⟨h2a, h2b⟩, _⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (q₁ : ℝ) + 1 ≤ q₂ := by exact_mod_cast (by omega : q₁ + 1 ≤ q₂)
        linarith
      · have : (q₂ : ℝ) + 1 ≤ q₁ := by exact_mod_cast (by omega : q₂ + 1 ≤ q₁)
        linarith
    rw [← measure_biUnion_finset hdisj (fun q _ => measurableSet_Ico.inter measurableSet_Icc)]
    refine (measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)).trans ?_
    rw [Real.volume_Icc]
    ring_nf
    exact le_rfl
  refine add_le_add (shift_bound _ 0 ?_ ?_) (shift_bound _ (1 / 2) ?_ ?_)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hdiv : 2 * (r / 2) = r := by omega
    have hdivR : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast hdiv
    linarith
  · intro r hr r' hr' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr hr'
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have hdiv : 2 * (r / 2) + 1 = r := by omega
    have hdivR : (2 : ℝ) * ((r / 2 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast hdiv
    linarith
  · intro r hr r' hr' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr hr'
    omega

/-- Small-interval probability bound for a sum of `m ≥ 1` independent `Uniform([0, 1])` coordinates. -/
lemma fin_sum_Icc_measure_le (m : ℕ) (hm : 1 ≤ m) (L δ : ℝ) (hδ : 0 ≤ δ) :
    volume {x : Fin m → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      L ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ L + δ} ≤
      ENNReal.ofReal (Real.sqrt 3 * δ / Real.sqrt m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hp := volume_preserving_funUnique (Fin 1) ℝ
    let S : Set (Fin 1 → ℝ) :=
      {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ L ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ L + δ}
    have hpre :
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' S ⊆ Set.Icc L (L + δ) := by
      intro t ht
      change (∀ i : Fin 1, t ∈ Set.Icc (0 : ℝ) 1) ∧
        L ≤ (∑ _ : Fin 1, t) ∧ (∑ _ : Fin 1, t) ≤ L + δ at ht
      rcases ht with ⟨_, h1, h2⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul] at h1 h2
      exact ⟨h1, h2⟩
    have hmS : volume S = volume ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' S) :=
      (hp.symm.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) S).symm
    change volume S ≤ _
    rw [hmS]
    refine (measure_mono hpre).trans ?_
    rw [Real.volume_Icc, show L + δ - L = δ by ring]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [Nat.cast_one, Real.sqrt_one, div_one]
    nlinarith
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S : Set (Fin (n + 1) → ℝ) :=
      {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ L ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ L + δ}
    have hmS : volume S = volume (e.symm ⁻¹' S) :=
      (hp.symm.measure_preimage_emb e.symm.measurableEmbedding S).symm
    change volume S ≤ _
    rw [hmS]
    let boolBox (b : Fin n → Bool) : Set (Fin n → ℝ) :=
      Set.univ.pi (fun j => if b j then Set.Icc (1 / 2 : ℝ) 1 else Set.Icc (0 : ℝ) (1 / 2))
    let cell (b : Fin n → Bool) : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ boolBox b ∧
        L ≤ p.1 + ∑ j, p.2 j ∧ p.1 + ∑ j, p.2 j ≤ L + δ}
    let badEdge : Set (ℝ × (Fin n → ℝ)) := {1} ×ˢ Set.univ
    have hcov : e.symm ⁻¹' S ⊆ badEdge ∪ ⋃ b : Fin n → Bool, cell b := by
      rintro ⟨t, y⟩ hpt
      change (∀ i : Fin (n + 1), e.symm (t, y) i ∈ Set.Icc (0 : ℝ) 1) ∧
        L ≤ (∑ i, e.symm (t, y) i) ∧ (∑ i, e.symm (t, y) i) ≤ L + δ at hpt
      rcases hpt with ⟨h01, hl1, hl2⟩
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [e, MeasurableEquiv.piFinSuccAbove] using h01 0
      have hy01 : ∀ j : Fin n, y j ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        simpa [e, MeasurableEquiv.piFinSuccAbove] using h01 j.succ
      have hsum : (∑ i : Fin (n + 1), e.symm (t, y) i) = t + ∑ j : Fin n, y j := by
        rw [Fin.sum_univ_succ]
        simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [hsum] at hl1 hl2
      by_cases ht1 : t = 1
      · left
        exact ⟨ht1, Set.mem_univ _⟩
      · right
        rw [Set.mem_iUnion]
        refine ⟨fun j => decide (1 / 2 ≤ y j), ?_⟩
        refine ⟨⟨ht01.1, lt_of_le_of_ne ht01.2 ht1⟩, ?_, hl1, hl2⟩
        intro j _
        by_cases hj : 1 / 2 ≤ y j
        · simp only [hj, decide_true]
          exact ⟨hj, (hy01 j).2⟩
        · simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
          exact ⟨(hy01 j).1, le_of_not_ge hj⟩
    have hbad : volume badEdge = 0 := by
      change (volume.prod volume) ({1} ×ˢ Set.univ) = 0
      rw [Measure.prod_prod]
      simp
    have hsub :
        volume (e.symm ⁻¹' S) ≤ ∑ b : Fin n → Bool, volume (cell b) := by
      refine (measure_mono hcov).trans ?_
      refine (measure_union_le _ _).trans ?_
      rw [hbad, zero_add]
      refine (measure_iUnion_le cell).trans ?_
      rw [tsum_fintype]
    refine hsub.trans ?_
    let Cbox : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (1 / 2))
    let wt (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun j => b j = true).card
    have hCbox : MeasurableSet Cbox := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    let sliceFn (b : Fin n → Bool) (y : Fin n → ℝ) : ℝ≥0∞ :=
      Cbox.indicator
        (fun y => ENNReal.ofReal
          (min 1 (L - (∑ j, y j) - (wt b : ℝ) / 2 + δ) -
            max 0 (L - (∑ j, y j) - (wt b : ℝ) / 2)))
        y
    have hcell_eq (b : Fin n → Bool) :
        volume (cell b) = ∫⁻ y, sliceFn b y ∂volume := by
      let sh : Fin n → ℝ := fun j => if b j then (1 / 2 : ℝ) else 0
      let eqv := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.addLeft sh)
      have hpres : MeasurePreserving eqv volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_left volume sh)
      have hpre :
          eqv ⁻¹' cell b =
            {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Cbox ∧
              L - (∑ j, p.2 j) - (wt b : ℝ) / 2 ≤ p.1 ∧
              p.1 ≤ L - (∑ j, p.2 j) - (wt b : ℝ) / 2 + δ} := by
        ext ⟨t, y⟩
        have hsum_sh : (∑ j : Fin n, (sh j + y j)) = (wt b : ℝ) / 2 + ∑ j, y j := by
          simp only [Finset.sum_add_distrib, sh]
          have : (∑ j : Fin n, if b j = true then (1 / 2 : ℝ) else 0) = (wt b : ℝ) / 2 := by
            rw [← Finset.sum_filter]
            simp only [wt, Finset.sum_const, nsmul_eq_mul]
            ring
          linarith
        have hbox : (sh + y) ∈ boolBox b ↔ y ∈ Cbox := by
          simp only [boolBox, Cbox, Set.mem_univ_pi, Pi.add_apply, sh]
          refine forall_congr' fun j => ?_
          by_cases hb : b j = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
            constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
        change (t ∈ Set.Ico (0 : ℝ) 1 ∧ (sh + y) ∈ boolBox b ∧
          L ≤ t + ∑ j, (sh j + y j) ∧ t + ∑ j, (sh j + y j) ≤ L + δ) ↔ _
        rw [hbox, hsum_sh]
        constructor <;> rintro ⟨ht, hy, h1, h2⟩ <;> exact ⟨ht, hy, by linarith, by linarith⟩
      rw [← hpres.measure_preimage_emb eqv.measurableEmbedding (cell b), hpre]
      have hmset :
          MeasurableSet
            {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Cbox ∧
              L - (∑ j, p.2 j) - (wt b : ℝ) / 2 ≤ p.1 ∧
              p.1 ≤ L - (∑ j, p.2 j) - (wt b : ℝ) / 2 + δ} := by
        refine (measurableSet_Ico.preimage measurable_fst).inter ?_
        refine (hCbox.preimage measurable_snd).inter ?_
        have hsum_m : Measurable (fun p : ℝ × (Fin n → ℝ) => ∑ j, p.2 j) :=
          Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).comp measurable_snd
        exact (measurableSet_le (by fun_prop) measurable_fst).inter
          (measurableSet_le measurable_fst (by fun_prop))
      change (volume.prod volume) _ = _
      rw [Measure.prod_apply_symm hmset]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Cbox
      · simp only [sliceFn, Set.indicator_of_mem hy]
        have hset :
            (fun t : ℝ => (t, y)) ⁻¹'
              {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Cbox ∧
                L - (∑ j, p.2 j) - (wt b : ℝ) / 2 ≤ p.1 ∧
                p.1 ≤ L - (∑ j, p.2 j) - (wt b : ℝ) / 2 + δ} =
              Set.Ico (0 : ℝ) 1 ∩
                Set.Icc (L - (∑ j, y j) - (wt b : ℝ) / 2)
                  (L - (∑ j, y j) - (wt b : ℝ) / 2 + δ) := by
          ext t
          simp [hy]
        rw [hset, volume_Ico_inter_Icc]
      · simp only [sliceFn, Set.indicator_of_notMem hy]
        have hset :
            (fun t : ℝ => (t, y)) ⁻¹'
              {p : ℝ × (Fin n → ℝ) | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Cbox ∧
                L - (∑ j, p.2 j) - (wt b : ℝ) / 2 ≤ p.1 ∧
                p.1 ≤ L - (∑ j, p.2 j) - (wt b : ℝ) / 2 + δ} = ∅ := by
          ext t
          simp [hy]
        rw [hset, measure_empty]
    simp_rw [hcell_eq]
    have hmslice (b : Fin n → Bool) : Measurable (sliceFn b) := by
      refine Measurable.indicator ?_ hCbox
      have hsum_y : Measurable (fun y : Fin n → ℝ => ∑ j, y j) :=
        Finset.measurable_sum _ fun j _ => measurable_pi_apply j
      fun_prop
    rw [← lintegral_finsetSum _ fun b _ => hmslice b]
    have hpoint (y : Fin n → ℝ) :
        (∑ b : Fin n → Bool, sliceFn b y) ≤
          Cbox.indicator (fun _ => ((n.choose (n / 2) : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal δ)) y := by
      by_cases hy : y ∈ Cbox
      · simp only [sliceFn, Set.indicator_of_mem hy]
        let a := L - ∑ j, y j
        let fiber (r : ℕ) : Finset (Fin n → Bool) := Finset.univ.filter fun b => wt b = r
        have hpart :
            (Finset.univ : Finset (Fin n → Bool)) = (Finset.range (n + 1)).biUnion fiber := by
          ext b
          simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter,
            true_and, true_iff]
          exact ⟨wt b, Nat.lt_succ_of_le (Finset.card_filter_le _ _ |>.trans (by simp)), rfl⟩
        have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint fiber := by
          intro r₁ _ r₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro b hb1 hb2
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
          exact hne (hb1.symm.trans hb2)
        have hfib_card (r : ℕ) : (fiber r).card = n.choose r := by
          let toSet : (Fin n → Bool) ≃ Finset (Fin n) :=
            { toFun := fun b => Finset.univ.filter fun j => b j = true
              invFun := fun s j => decide (j ∈ s)
              left_inv := fun b => by ext j; simp
              right_inv := fun s => by ext j; simp }
          have hcard :
              (fiber r).card = ((Finset.univ : Finset (Fin n)).powersetCard r).card := by
            refine Finset.card_bij (fun b _ => toSet b) ?_ ?_ ?_
            · intro b hb
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, wt] at hb
              simp [toSet, Finset.mem_powersetCard, hb]
            · intro b₁ _ b₂ _ heq
              exact toSet.injective heq
            · intro s hs
              refine ⟨toSet.symm s, ?_, toSet.apply_symm_apply s⟩
              simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, wt]
              simp only [Finset.mem_powersetCard] at hs
              have : (Finset.univ.filter fun j : Fin n => toSet.symm s j = true) = s := by
                ext j; simp [toSet]
              rw [this, hs.2]
          rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hpart, Finset.sum_biUnion hdisj]
        have hsum_r :
            (∑ r ∈ Finset.range (n + 1), ∑ b ∈ fiber r,
              ENNReal.ofReal (min 1 (a - (wt b : ℝ) / 2 + δ) - max 0 (a - (wt b : ℝ) / 2))) =
            ∑ r ∈ Finset.range (n + 1),
              (n.choose r : ℝ≥0∞) *
                volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hcon : ∀ b ∈ fiber r,
              ENNReal.ofReal (min 1 (a - (wt b : ℝ) / 2 + δ) - max 0 (a - (wt b : ℝ) / 2)) =
                volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ)) := by
            intro b hb
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            rw [hb, volume_Ico_inter_Icc]
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, hfib_card, nsmul_eq_mul]
        rw [hsum_r]
        have hmid :
            (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ≥0∞) *
              volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ))) ≤
            (n.choose (n / 2) : ℝ≥0∞) *
              ∑ r ∈ Finset.range (n + 1),
                volume (Set.Ico (0 : ℝ) 1 ∩ Set.Icc (a - (r : ℝ) / 2) (a - (r : ℝ) / 2 + δ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          gcongr
          exact_mod_cast Nat.choose_le_middle r n
        exact hmid.trans (by gcongr; exact sum_Ico_inter_Icc_le n a δ)
      · dsimp only [sliceFn]
        simp [hy]
    refine (lintegral_mono hpoint).trans ?_
    rw [lintegral_indicator hCbox, setLIntegral_const]
    have hvolC : volume Cbox = (1 / 2 : ℝ≥0∞) ^ n := by
      simp only [Cbox, MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Icc, sub_zero]
      simp
    rw [hvolC]
    have hcast :
        ((n.choose (n / 2) : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal δ) * (1 / 2 : ℝ≥0∞) ^ n =
          ENNReal.ofReal ((2 * ((n.choose (n / 2) : ℕ) : ℝ) / (2 : ℝ) ^ n) * δ) := by
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_one, h2, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h12, h2, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hnat : ((n.choose (n / 2) : ℕ) : ℝ≥0∞) = ENNReal.ofReal (n.choose (n / 2) : ℝ) := by
        simp [ENNReal.ofReal_natCast]
      rw [hnat, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, one_pow]
      ring
    rw [hcast]
    apply ENNReal.ofReal_le_ofReal
    have hcb := choose_div_pow_le_sqrt3 (n + 1) (n / 2) (by omega)
    simp only [Nat.add_sub_cancel] at hcb
    calc
      2 * ((n.choose (n / 2) : ℕ) : ℝ) / (2 : ℝ) ^ n * δ
          ≤ (Real.sqrt 3 / Real.sqrt ↑(n + 1)) * δ :=
            mul_le_mul_of_nonneg_right (by simpa using hcb) hδ
      _ = Real.sqrt 3 * δ / Real.sqrt ↑(n + 1) := by ring

/-- Subset version of `fin_sum_Icc_measure_le` on `↥A → ℝ`. -/
lemma finset_sum_Icc_measure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (hA : 0 < A.card) (L δ : ℝ) (hδ : 0 ≤ δ) :
    volume {x : ↥A → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      L ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ L + δ} ≤
      ENNReal.ofReal (Real.sqrt 3 * δ / Real.sqrt A.card) := by
  let e : Fin (Fintype.card ↥A) ≃ ↥A := (Fintype.equivFin ↥A).symm
  have hp := measurePreserving_piCongrLeft (fun _ : ↥A => (volume : Measure ℝ)) e
  let S : Set (↥A → ℝ) :=
    {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ L ≤ (∑ i, x i) ∧ (∑ i, x i) ≤ L + δ}
  have hm : volume S = volume ((MeasurableEquiv.piCongrLeft (fun _ : ↥A => ℝ) e) ⁻¹' S) :=
    (hp.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) S).symm
  change volume S ≤ _
  rw [hm]
  have hpre :
      (MeasurableEquiv.piCongrLeft (fun _ : ↥A => ℝ) e) ⁻¹' S =
        {y : Fin (Fintype.card ↥A) → ℝ | (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) ∧
          L ≤ (∑ j, y j) ∧ (∑ j, y j) ≤ L + δ} := by
    ext y
    have h01 : (∀ i : ↥A, (MeasurableEquiv.piCongrLeft (fun _ : ↥A => ℝ) e) y i ∈ Set.Icc (0 : ℝ) 1) ↔
        (∀ j : Fin (Fintype.card ↥A), y j ∈ Set.Icc (0 : ℝ) 1) := by
      constructor
      · intro h j
        have hj := h (e j)
        change (Equiv.piCongrLeft (fun _ : ↥A => ℝ) e y) (e j) ∈ Set.Icc (0 : ℝ) 1 at hj
        rwa [Equiv.piCongrLeft_apply_apply] at hj
      · intro h i
        have hi := h (e.symm i)
        have heq : (MeasurableEquiv.piCongrLeft (fun _ : ↥A => ℝ) e) y i = y (e.symm i) := by
          change (Equiv.piCongrLeft (fun _ : ↥A => ℝ) e y) i = y (e.symm i)
          simpa using Equiv.piCongrLeft_apply_apply (fun _ : ↥A => ℝ) e y (e.symm i)
        rwa [heq]
    have hsum :
        (∑ i : ↥A, (MeasurableEquiv.piCongrLeft (fun _ : ↥A => ℝ) e) y i) =
          ∑ j : Fin (Fintype.card ↥A), y j := by
      refine Fintype.sum_equiv e.symm _ _ fun i => ?_
      change (Equiv.piCongrLeft (fun _ : ↥A => ℝ) e y) i = y (e.symm i)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : ↥A => ℝ) e y (e.symm i)
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, h01, hsum]
  rw [hpre, ← Fintype.card_coe A]
  exact fin_sum_Icc_measure_le (Fintype.card ↥A) (by rw [Fintype.card_coe]; exact hA) L δ hδ

/-- Conditional independence factorization on two disjoint subsets `A, B ⊆ Fin k`. -/
lemma two_subset_interval_measure_le {k : ℕ} (A B : Finset (Fin k))
    (hAB : Disjoint A B) (hA : 0 < A.card) (hB : 0 < B.card)
    (L₁ L₂ : (Fin k → ℝ) → ℝ)
    (hL₁ : ∀ x y, (∀ i ∉ A ∪ B, x i = y i) → L₁ x = L₁ y)
    (hL₂ : ∀ x y, (∀ i ∉ A ∪ B, x i = y i) → L₂ x = L₂ y)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂)
    (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    volume {x : Fin k → ℝ | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (L₁ x ≤ ∑ i ∈ A, x i ∧ ∑ i ∈ A, x i ≤ L₁ x + δ₁) ∧
      (L₂ x ≤ ∑ i ∈ B, x i ∧ ∑ i ∈ B, x i ≤ L₂ x + δ₂)} ≤
      ENNReal.ofReal ((Real.sqrt 3 * δ₁ / Real.sqrt A.card) *
        (Real.sqrt 3 * δ₂ / Real.sqrt B.card)) := by
  let pU : Fin k → Prop := fun i => i ∈ A ∪ B
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k => ℝ) pU
  have hp₁ := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin k => ℝ) pU
  let S : Set (Fin k → ℝ) :=
    {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (L₁ x ≤ ∑ i ∈ A, x i ∧ ∑ i ∈ A, x i ≤ L₁ x + δ₁) ∧
      (L₂ x ≤ ∑ i ∈ B, x i ∧ ∑ i ∈ B, x i ≤ L₂ x + δ₂)}
  have hmS : volume S = volume (e₁.symm ⁻¹' S) := by
    convert (hp₁.symm.measure_preimage_emb e₁.symm.measurableEmbedding S).symm
  change volume S ≤ _
  rw [hmS]
  have hmset : MeasurableSet (e₁.symm ⁻¹' S) := by
    refine MeasurableSet.preimage ?_ e₁.symm.measurable
    have hm01 : MeasurableSet {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
      have : {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} =
          Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by ext x; simp [Set.Icc, forall_and]
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hmsA : Measurable (fun x : Fin k → ℝ => ∑ i ∈ A, x i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hmsB : Measurable (fun x : Fin k → ℝ => ∑ i ∈ B, x i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact hm01.inter (((measurableSet_le hmL₁ hmsA).inter
      (measurableSet_le hmsA (hmL₁.add measurable_const))).inter
      ((measurableSet_le hmL₂ hmsB).inter
      (measurableSet_le hmsB (hmL₂.add measurable_const))))
  change (volume.prod volume) (e₁.symm ⁻¹' S) ≤ _
  rw [Measure.prod_apply_symm hmset]
  let CR : Set ({i : Fin k // ¬ pU i} → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
  have hCR : MeasurableSet CR := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  let M : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt 3 * δ₁ / Real.sqrt A.card) *
      ENNReal.ofReal (Real.sqrt 3 * δ₂ / Real.sqrt B.card)
  have hbound :
      ∀ xR : {i : Fin k // ¬ pU i} → ℝ,
        volume ((fun z => (z, xR)) ⁻¹' (e₁.symm ⁻¹' S)) ≤ CR.indicator (fun _ => M) xR := by
    intro xR
    by_cases hxR : xR ∈ CR
    · simp only [Set.indicator_of_mem hxR]
      let x₀ : Fin k → ℝ := e₁.symm (0, xR)
      let pA : {i : Fin k // pU i} → Prop := fun i => i.1 ∈ A
      let e₂ := MeasurableEquiv.piEquivPiSubtypeProd
        (fun _ : {i : Fin k // pU i} => ℝ) pA
      have hp₂ := volume_preserving_piEquivPiSubtypeProd
        (fun _ : {i : Fin k // pU i} => ℝ) pA
      let eA : ↥A ≃ {i : {i : Fin k // pU i} // pA i} :=
        { toFun := fun i => ⟨⟨i.1, Finset.mem_union_left B i.2⟩, i.2⟩
          invFun := fun i => ⟨i.1.1, i.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      let eB : ↥B ≃ {i : {i : Fin k // pU i} // ¬ pA i} :=
        { toFun := fun i => ⟨⟨i.1, Finset.mem_union_right A i.2⟩,
            Finset.disjoint_right.mp hAB i.2⟩
          invFun := fun i => ⟨i.1.1, (Finset.mem_union.mp i.1.2).resolve_left i.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      let eProd : (↥A → ℝ) × (↥B → ℝ) ≃ᵐ ({i : Fin k // pU i} → ℝ) :=
        (MeasurableEquiv.prodCongr
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eA)
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eB)).trans e₂.symm
      have hpProd : MeasurePreserving eProd volume volume :=
        hp₂.symm.comp
          ((measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eA).prod
           (measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eB))
      let sliceZ := (fun z => (z, xR)) ⁻¹' (e₁.symm ⁻¹' S)
      have hmsZ : volume sliceZ = volume (eProd ⁻¹' sliceZ) :=
        (hpProd.measure_preimage_emb eProd.measurableEmbedding sliceZ).symm
      change volume sliceZ ≤ M
      rw [hmsZ]
      let SA : Set (↥A → ℝ) :=
        {yA | (∀ i, yA i ∈ Set.Icc (0 : ℝ) 1) ∧ L₁ x₀ ≤ (∑ i, yA i) ∧ (∑ i, yA i) ≤ L₁ x₀ + δ₁}
      let SB : Set (↥B → ℝ) :=
        {yB | (∀ i, yB i ∈ Set.Icc (0 : ℝ) 1) ∧ L₂ x₀ ≤ (∑ i, yB i) ∧ (∑ i, yB i) ≤ L₂ x₀ + δ₂}
      have hsub : eProd ⁻¹' sliceZ ⊆ SA ×ˢ SB := by
        rintro ⟨yA, yB⟩ hy
        let x := e₁.symm (eProd (yA, yB), xR)
        have hx_A (i : ↥A) : x i.1 = yA i := by
          have hiU : pU i.1 := Finset.mem_union_left B i.2
          have h1 : x i.1 = eProd (yA, yB) ⟨i.1, hiU⟩ := by
            change (Equiv.piEquivPiSubtypeProd pU (fun _ : Fin k => ℝ)).symm
              (eProd (yA, yB), xR) i.1 = _
            simp [Equiv.piEquivPiSubtypeProd_symm_apply, hiU]
          have h2 : eProd (yA, yB) ⟨i.1, hiU⟩ = yA i := by
            change (Equiv.piEquivPiSubtypeProd pA (fun _ : {i : Fin k // pU i} => ℝ)).symm
              (Equiv.piCongrLeft (fun _ => ℝ) eA yA,
                Equiv.piCongrLeft (fun _ => ℝ) eB yB) ⟨i.1, hiU⟩ = yA i
            simp only [Equiv.piEquivPiSubtypeProd_symm_apply, pA, dif_pos i.2]
            change (Equiv.piCongrLeft (fun _ : {i : {i : Fin k // pU i} // pA i} => ℝ) eA yA) (eA i) = yA i
            exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eA yA i
          exact h1.trans h2
        have hx_B (i : ↥B) : x i.1 = yB i := by
          have hiU : pU i.1 := Finset.mem_union_right A i.2
          have hiA : ¬ pA ⟨i.1, hiU⟩ := Finset.disjoint_right.mp hAB i.2
          have h1 : x i.1 = eProd (yA, yB) ⟨i.1, hiU⟩ := by
            change (Equiv.piEquivPiSubtypeProd pU (fun _ : Fin k => ℝ)).symm
              (eProd (yA, yB), xR) i.1 = _
            simp [Equiv.piEquivPiSubtypeProd_symm_apply, hiU]
          have h2 : eProd (yA, yB) ⟨i.1, hiU⟩ = yB i := by
            change (Equiv.piEquivPiSubtypeProd pA (fun _ : {i : Fin k // pU i} => ℝ)).symm
              (Equiv.piCongrLeft (fun _ => ℝ) eA yA,
                Equiv.piCongrLeft (fun _ => ℝ) eB yB) ⟨i.1, hiU⟩ = yB i
            simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg hiA]
            change (Equiv.piCongrLeft (fun _ : {i : {i : Fin k // pU i} // ¬ pA i} => ℝ) eB yB) (eB i) = yB i
            exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) eB yB i
          exact h1.trans h2
        have hagree : ∀ i ∉ A ∪ B, x i = x₀ i := by
          intro i hi
          have hiU : ¬ pU i := hi
          change (Equiv.piEquivPiSubtypeProd pU (fun _ : Fin k => ℝ)).symm
            (eProd (yA, yB), xR) i =
            (Equiv.piEquivPiSubtypeProd pU (fun _ : Fin k => ℝ)).symm (0, xR) i
          simp [Equiv.piEquivPiSubtypeProd_symm_apply, hiU]
        have hL1eq : L₁ x = L₁ x₀ := hL₁ x x₀ hagree
        have hL2eq : L₂ x = L₂ x₀ := hL₂ x x₀ hagree
        have hsumA : (∑ i ∈ A, x i) = ∑ i : ↥A, yA i := by
          rw [← Finset.sum_coe_sort A]
          exact Finset.sum_congr rfl fun i _ => hx_A i
        have hsumB : (∑ i ∈ B, x i) = ∑ i : ↥B, yB i := by
          rw [← Finset.sum_coe_sort B]
          exact Finset.sum_congr rfl fun i _ => hx_B i
        change x ∈ S at hy
        rcases hy with ⟨h01, hA_int, hB_int⟩
        rw [hL1eq, hsumA] at hA_int
        rw [hL2eq, hsumB] at hB_int
        refine ⟨⟨fun i => ?_, hA_int⟩, ⟨fun i => ?_, hB_int⟩⟩
        · dsimp; rw [← hx_A i]; exact h01 i.1
        · dsimp; rw [← hx_B i]; exact h01 i.1
      refine (measure_mono hsub).trans ?_
      change (volume.prod volume) (SA ×ˢ SB) ≤ M
      rw [Measure.prod_prod]
      exact mul_le_mul' (finset_sum_Icc_measure_le A hA (L₁ x₀) δ₁ hδ₁)
        (finset_sum_Icc_measure_le B hB (L₂ x₀) δ₂ hδ₂)
    · simp only [Set.indicator_of_notMem hxR]
      have hempty : (fun z => (z, xR)) ⁻¹' (e₁.symm ⁻¹' S) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx
        apply hxR
        intro i _
        have := hx.1 i.1
        simpa [e₁, i.2] using this
      rw [hempty, measure_empty]
  refine (lintegral_mono hbound).trans ?_
  rw [lintegral_indicator hCR, setLIntegral_const]
  have hvolCR : volume CR = 1 := by
    dsimp [CR]
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Real.volume_Icc]
    norm_num
  rw [hvolCR, mul_one]
  simp only [M, ← ENNReal.ofReal_mul (by positivity :
    0 ≤ Real.sqrt 3 * δ₁ / Real.sqrt A.card)]
  exact le_rfl

/-- Binomial sum bound via AM-GM and two applications of Vandermonde's identity. -/
lemma sum_choose_inv_sqrt_le (k j : ℕ) (hj : 1 ≤ j) (hjk : 2 * j ≤ k) :
    ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
      (if a + b ≤ j then
        ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
          Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))
      else 0) ≤
      (4 : ℝ) / (j : ℝ) * (k.choose j : ℝ) := by
  have hterm :
      ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
        (if a + b ≤ j then
          ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
            Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))
        else 0) ≤
      ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
        (if a + b ≤ j then
          ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) *
            ((1 / ((j - a : ℕ) : ℝ) + 1 / ((j - b : ℕ) : ℝ)) / 2)
        else 0) := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    split_ifs with hab
    · have ha' : a < j := Finset.mem_range.mp ha
      have hb' : b < j := Finset.mem_range.mp hb
      have hja : (0 : ℝ) < (j - a : ℕ) := by exact_mod_cast (by omega : 0 < j - a)
      have hjb : (0 : ℝ) < (j - b : ℕ) := by exact_mod_cast (by omega : 0 < j - b)
      have ham : 1 / Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ)) ≤
          (1 / ((j - a : ℕ) : ℝ) + 1 / ((j - b : ℕ) : ℝ)) / 2 := by
        rw [Real.sqrt_mul hja.le, ← one_div_mul_one_div]
        have hsa : Real.sqrt ((j - a : ℕ) : ℝ) ^ 2 = ((j - a : ℕ) : ℝ) := Real.sq_sqrt hja.le
        have hsb : Real.sqrt ((j - b : ℕ) : ℝ) ^ 2 = ((j - b : ℕ) : ℝ) := Real.sq_sqrt hjb.le
        have hsq : 0 ≤ (1 / Real.sqrt ((j - a : ℕ) : ℝ) - 1 / Real.sqrt ((j - b : ℕ) : ℝ)) ^ 2 :=
          sq_nonneg _
        have hs1 : (1 / Real.sqrt ((j - a : ℕ) : ℝ)) ^ 2 = 1 / ((j - a : ℕ) : ℝ) := by
          rw [div_pow, one_pow, hsa]
        have hs2 : (1 / Real.sqrt ((j - b : ℕ) : ℝ)) ^ 2 = 1 / ((j - b : ℕ) : ℝ) := by
          rw [div_pow, one_pow, hsb]
        nlinarith
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ham (by positivity)
    · exact le_rfl
  refine hterm.trans ?_
  have hsplit :
      (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
        (if a + b ≤ j then
          ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) *
            ((1 / ((j - a : ℕ) : ℝ) + 1 / ((j - b : ℕ) : ℝ)) / 2)
        else 0)) =
      ∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
        (if a + b ≤ j then
          ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) / ((j - a : ℕ) : ℝ)
        else 0) := by
    have hsplit1 :
        (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) *
              ((1 / ((j - a : ℕ) : ℝ) + 1 / ((j - b : ℕ) : ℝ)) / 2)
          else 0)) =
        (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
              (2 * ((j - a : ℕ) : ℝ))
          else 0)) +
        (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
              (2 * ((j - b : ℕ) : ℝ))
          else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    have hswap :
        (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
              (2 * ((j - b : ℕ) : ℝ))
          else 0)) =
        (∑ a ∈ Finset.range j, ∑ b ∈ Finset.range j,
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
              (2 * ((j - a : ℕ) : ℝ))
          else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hadd : b + a ≤ j ↔ a + b ≤ j := by rw [add_comm]
      have hsub : j - b - a = j - a - b := by omega
      simp only [hadd, hsub]
      split_ifs <;> ring
    rw [hsplit1, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  have hvand (a : ℕ) (ha : a ∈ Finset.range j) :
      (∑ b ∈ Finset.range j,
        if a + b ≤ j then
          ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) / ((j - a : ℕ) : ℝ)
        else 0) ≤
      2 * (j.choose a : ℝ) * ((k - j + 1).choose (j - a + 1) : ℝ) / ((k - j + 1 : ℕ) : ℝ) := by
    have ha' : a < j := Finset.mem_range.mp ha
    have hsum_b :
        (∑ b ∈ Finset.range j,
          if a + b ≤ j then j.choose b * (k - 2 * j).choose (j - a - b) else 0) ≤
        (k - j).choose (j - a) := by
      calc
        (∑ b ∈ Finset.range j,
            if a + b ≤ j then j.choose b * (k - 2 * j).choose (j - a - b) else 0)
            = ∑ b ∈ (Finset.range j).filter (fun b => a + b ≤ j),
                j.choose b * (k - 2 * j).choose (j - a - b) := by
              rw [Finset.sum_filter]
        _ ≤ ∑ b ∈ Finset.range (j - a + 1),
              j.choose b * (k - 2 * j).choose ((j - a) - b) := by
            refine Finset.sum_le_sum_of_subset ?_
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
            omega
        _ = (j + (k - 2 * j)).choose (j - a) := by
            rw [Nat.add_choose_eq,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => j.choose x * (k - 2 * j).choose y)]
        _ = (k - j).choose (j - a) := by congr 1; omega
    have hsum_bR :
        (∑ b ∈ Finset.range j,
          if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) / ((j - a : ℕ) : ℝ)
          else 0) ≤
        (j.choose a : ℝ) * ((k - j).choose (j - a) : ℝ) / ((j - a : ℕ) : ℝ) := by
      have hmul_nat :
          (∑ b ∈ Finset.range j,
            if a + b ≤ j then j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) else 0) =
          j.choose a *
            ∑ b ∈ Finset.range j,
              if a + b ≤ j then j.choose b * (k - 2 * j).choose (j - a - b) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
      have hmove (b : ℕ) :
          (if a + b ≤ j then
            ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) / ((j - a : ℕ) : ℝ)
          else 0) =
          ((if a + b ≤ j then j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) else 0 : ℕ) : ℝ) /
            ((j - a : ℕ) : ℝ) := by
        split_ifs <;> simp
      have heq :
          (∑ b ∈ Finset.range j,
            if a + b ≤ j then
              ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) / ((j - a : ℕ) : ℝ)
            else 0) =
          (j.choose a : ℝ) *
            ((∑ b ∈ Finset.range j,
              if a + b ≤ j then j.choose b * (k - 2 * j).choose (j - a - b) else 0 : ℕ) : ℝ) /
              ((j - a : ℕ) : ℝ) := by
        simp_rw [hmove]
        rw [← Finset.sum_div, ← Nat.cast_sum, hmul_nat, Nat.cast_mul]
      rw [heq]
      gcongr
    refine hsum_bR.trans ?_
    have hm1 : 1 ≤ j - a := by omega
    have hrel :
        ((k - j + 1 : ℕ) : ℝ) * ((k - j).choose (j - a) : ℝ) =
          ((k - j + 1).choose (j - a + 1) : ℝ) * (((j - a : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (k - j) (j - a)
    have hkm : (0 : ℝ) < (k - j + 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - j + 1)
    have hjm : (0 : ℝ) < (j - a : ℕ) := by exact_mod_cast hm1
    have h2m : ((j - a : ℕ) : ℝ) + 1 ≤ 2 * ((j - a : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (j - a : ℕ) := by exact_mod_cast hm1
      linarith
    rw [div_le_div_iff₀ hjm hkm]
    calc
      (j.choose a : ℝ) * ((k - j).choose (j - a) : ℝ) * (k - j + 1 : ℕ)
          = (j.choose a : ℝ) * (((k - j + 1 : ℕ) : ℝ) * ((k - j).choose (j - a) : ℝ)) := by ring
      _ = (j.choose a : ℝ) * (((k - j + 1).choose (j - a + 1) : ℝ) * (((j - a : ℕ) : ℝ) + 1)) := by
          rw [hrel]
      _ ≤ (j.choose a : ℝ) * (((k - j + 1).choose (j - a + 1) : ℝ) * (2 * ((j - a : ℕ) : ℝ))) := by
          gcongr
      _ = 2 * (j.choose a : ℝ) * ((k - j + 1).choose (j - a + 1) : ℝ) * ((j - a : ℕ) : ℝ) := by ring
  refine (Finset.sum_le_sum hvand).trans ?_
  have hvand2 :
      (∑ a ∈ Finset.range j,
        2 * (j.choose a : ℝ) * ((k - j + 1).choose (j - a + 1) : ℝ) / ((k - j + 1 : ℕ) : ℝ)) ≤
      2 * ((k + 1).choose (j + 1) : ℝ) / ((k - j + 1 : ℕ) : ℝ) := by
    have hpull :
        (∑ a ∈ Finset.range j,
          2 * (j.choose a : ℝ) * ((k - j + 1).choose (j - a + 1) : ℝ) / ((k - j + 1 : ℕ) : ℝ)) =
        2 * (((∑ a ∈ Finset.range j, j.choose a * (k - j + 1).choose (j - a + 1) : ℕ) : ℝ)) /
          ((k - j + 1 : ℕ) : ℝ) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hpull]
    have hsum_a :
        (∑ a ∈ Finset.range j, j.choose a * (k - j + 1).choose (j - a + 1)) ≤
          (k + 1).choose (j + 1) := by
      calc
        (∑ a ∈ Finset.range j, j.choose a * (k - j + 1).choose (j - a + 1))
            ≤ ∑ a ∈ Finset.range (j + 2), j.choose a * (k - j + 1).choose ((j + 1) - a) := by
              have heq :
                  (∑ a ∈ Finset.range j, j.choose a * (k - j + 1).choose (j - a + 1)) =
                    ∑ a ∈ Finset.range j, j.choose a * (k - j + 1).choose ((j + 1) - a) := by
                refine Finset.sum_congr rfl fun a ha => ?_
                have ha' : a < j := Finset.mem_range.mp ha
                rw [show j - a + 1 = j + 1 - a by omega]
              rw [heq]
              exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = (j + (k - j + 1)).choose (j + 1) := by
            rw [Nat.add_choose_eq,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => j.choose x * (k - j + 1).choose y)]
        _ = (k + 1).choose (j + 1) := by congr 1; omega
    gcongr
  refine hvand2.trans ?_
  have hrel2 :
      ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) =
        ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq k j
  have hkm : (0 : ℝ) < (k - j + 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - j + 1)
  have hjpos : (0 : ℝ) < j := by positivity
  have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [div_le_iff₀ hkm]
  have hmult :
      2 * ((k + 1).choose (j + 1) : ℝ) * j * ((j + 1 : ℕ) : ℝ) ≤
        4 * (k.choose j : ℝ) * ((k - j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≤ 2 * ((k - j + 1 : ℕ) : ℝ) := by
      have : k + 1 ≤ 2 * (k - j + 1) := by omega
      exact_mod_cast this
    have hjle : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : j ≤ j + 1)
    calc
      2 * ((k + 1).choose (j + 1) : ℝ) * j * ((j + 1 : ℕ) : ℝ)
          = 2 * (((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * j := by ring
      _ = 2 * (((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ)) * j := by rw [← hrel2]
      _ = 2 * (k.choose j : ℝ) * (((k : ℝ) + 1) * j) := by push_cast; ring
      _ ≤ 2 * (k.choose j : ℝ) * ((2 * ((k - j + 1 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ)) := by
          gcongr
      _ = 4 * (k.choose j : ℝ) * ((k - j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by ring
  have hmult' :
      2 * ((k + 1).choose (j + 1) : ℝ) * j ≤
        4 * (k.choose j : ℝ) * ((k - j + 1 : ℕ) : ℝ) :=
    le_of_mul_le_mul_right hmult hj1
  rw [div_eq_mul_inv]
  field_simp [hjpos.ne']
  linarith

end OMA.Proof_mo_512617_R1_H2

theorem OMA.solution : OMA.R_mo_512617_R1.H2 := by
  classical
  intro k j hj hjk
  dsimp only
  let sets := (Finset.univ : Finset (Fin k)).powersetCard j
  let δ : ℝ := Real.sqrt j / (32 * (k.choose j : ℝ))
  let near : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop := fun p x =>
    Disjoint p.1 p.2 ∧ subsetSum x p.1 < subsetSum x p.2 ∧ subsetSum x p.2 - subsetSum x p.1 ≤ δ
  let between : (Finset (Fin k) × Finset (Fin k)) → Sample k → Prop := fun p x =>
    ∃ u ∈ sets, subsetSum x p.1 < subsetSum x u ∧ subsetSum x u < subsetSum x p.2
  let count : ((Finset (Fin k) × Finset (Fin k)) → Sample k → Prop) → Sample k → ℝ :=
    fun e x => ∑ p ∈ sets.product sets, if e p x then (1 : ℝ) else 0
  let triple : (Finset (Fin k) × Finset (Fin k)) × Finset (Fin k) → Sample k → Prop :=
    fun pu x => Disjoint pu.1.1 pu.1.2 ∧ pu.2 ≠ pu.1.1 ∧ pu.2 ≠ pu.1.2 ∧
      subsetSum x pu.1.1 < subsetSum x pu.2 ∧ subsetSum x pu.2 < subsetSum x pu.1.2 ∧
      subsetSum x pu.1.2 - subsetSum x pu.1.1 ≤ δ
  let disjPairs := (sets ×ˢ sets).filter fun p => Disjoint p.1 p.2
  let goodTriples :=
    disjPairs.biUnion fun p => (sets.filter fun u => u ≠ p.1 ∧ u ≠ p.2).image (Prod.mk p)
  have hδ0 : 0 ≤ δ := by positivity
  have hm_bad (p : Finset (Fin k) × Finset (Fin k)) :
      MeasurableSet {x : Sample k | near p x ∧ between p x} := by
    have hmb : MeasurableSet {x : Sample k | between p x} := by
      simp only [between, Set.ofPred_exists]
      refine MeasurableSet.iUnion fun u => ?_
      by_cases hu : u ∈ sets
      · simp only [hu, true_and]
        exact (measurableSet_lt (OMA.R_mo_512617_R1.sum_meas p.1)
          (OMA.R_mo_512617_R1.sum_meas u)).inter
          (measurableSet_lt (OMA.R_mo_512617_R1.sum_meas u)
          (OMA.R_mo_512617_R1.sum_meas p.2))
      · simp [hu]
    have hmn : MeasurableSet {x : Sample k | near p x} := by
      by_cases h : Disjoint p.1 p.2
      · simp only [near, h, true_and]
        exact (measurableSet_lt (OMA.R_mo_512617_R1.sum_meas p.1)
          (OMA.R_mo_512617_R1.sum_meas p.2)).inter
          (measurableSet_le ((OMA.R_mo_512617_R1.sum_meas p.2).sub
            (OMA.R_mo_512617_R1.sum_meas p.1)) measurable_const)
      · simp [near, h]
    exact hmn.inter hmb
  have hm_tri (pu : (Finset (Fin k) × Finset (Fin k)) × Finset (Fin k)) :
      MeasurableSet {x : Sample k | triple pu x} := by
    by_cases h : Disjoint pu.1.1 pu.1.2 ∧ pu.2 ≠ pu.1.1 ∧ pu.2 ≠ pu.1.2
    · have hset :
          {x : Sample k | triple pu x} =
            {x : Sample k | subsetSum x pu.1.1 < subsetSum x pu.2} ∩
              ({x : Sample k | subsetSum x pu.2 < subsetSum x pu.1.2} ∩
                {x : Sample k | subsetSum x pu.1.2 - subsetSum x pu.1.1 ≤ δ}) := by
        ext x
        exact ⟨fun hx => ⟨hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2⟩,
          fun ⟨a, b, c⟩ => ⟨h.1, h.2.1, h.2.2, a, b, c⟩⟩
      rw [hset]
      exact (measurableSet_lt (OMA.R_mo_512617_R1.sum_meas pu.1.1)
        (OMA.R_mo_512617_R1.sum_meas pu.2)).inter
        ((measurableSet_lt (OMA.R_mo_512617_R1.sum_meas pu.2)
          (OMA.R_mo_512617_R1.sum_meas pu.1.2)).inter
          (measurableSet_le ((OMA.R_mo_512617_R1.sum_meas pu.1.2).sub
            (OMA.R_mo_512617_R1.sum_meas pu.1.1)) measurable_const))
    · have hset : {x : Sample k | triple pu x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact h ⟨hx.1, hx.2.1, hx.2.2.1⟩
      rw [hset]
      exact MeasurableSet.empty
  have hint_bad :
      IntegrableOn (count fun p y => near p y ∧ between p y) (Set.Icc (0 : Sample k) 1) :=
    @OMA.R_mo_512617_R1.event_integrable k _ (sets.product sets) _
      (fun _ _ => Classical.propDecidable _) hm_bad
  have hint_tri (pu : (Finset (Fin k) × Finset (Fin k)) × Finset (Fin k)) :
      IntegrableOn (fun x => if triple pu x then (1 : ℝ) else 0) (Set.Icc (0 : Sample k) 1) := by
    have hc : IntegrableOn (fun _ : Sample k => (1 : ℝ)) (Set.Icc 0 1) :=
      integrableOn_const isCompact_Icc.measure_ne_top
    apply (hc.indicator (hm_tri pu)).congr
    filter_upwards with x
    by_cases h : triple pu x <;> simp [Set.indicator, h]
  have hpoint (x : Sample k) :
      count (fun p y => near p y ∧ between p y) x ≤
        ∑ pu ∈ goodTriples, if triple pu x then (1 : ℝ) else 0 := by
    have hdisj_tri :
        (disjPairs : Set (Finset (Fin k) × Finset (Fin k))).PairwiseDisjoint
          (fun p => (sets.filter fun u => u ≠ p.1 ∧ u ≠ p.2).image (Prod.mk p)) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro pu h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    rw [show goodTriples = disjPairs.biUnion _ from rfl, Finset.sum_biUnion hdisj_tri]
    have hle1 :
        count (fun p y => near p y ∧ between p y) x =
          ∑ p ∈ disjPairs, if near p x ∧ between p x then (1 : ℝ) else 0 := by
      unfold count disjPairs
      rw [show sets.product sets = sets ×ˢ sets from rfl, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hd : Disjoint p.1 p.2
      · simp [hd]
      · simp [near, hd]
    rw [hle1]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    by_cases hnb : near p x ∧ between p x
    · rw [if_pos hnb]
      rcases hnb with ⟨⟨hd, hlt12, hle12⟩, ⟨u, hu, h1u, hu2⟩⟩
      have hne1 : u ≠ p.1 := fun h => by subst h; exact lt_irrefl _ h1u
      have hne2 : u ≠ p.2 := fun h => by subst h; exact lt_irrefl _ hu2
      have hmem : u ∈ sets.filter (fun u => u ≠ p.1 ∧ u ≠ p.2) :=
        Finset.mem_filter.mpr ⟨hu, hne1, hne2⟩
      have htri : triple (p, u) x := ⟨hd, hne1, hne2, h1u, hu2, hle12⟩
      calc
        (1 : ℝ) = if triple (p, u) x then (1 : ℝ) else 0 := (if_pos htri).symm
        _ ≤ ∑ v ∈ sets.filter (fun u => u ≠ p.1 ∧ u ≠ p.2),
              if triple (p, v) x then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun v => if triple (p, v) x then (1 : ℝ) else 0)
              (fun v _ => by split_ifs <;> norm_num) hmem
    · rw [if_neg hnb]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hint_sum :
      IntegrableOn (fun x => ∑ pu ∈ goodTriples, if triple pu x then (1 : ℝ) else 0)
        (Set.Icc (0 : Sample k) 1) :=
    integrable_finsetSum _ fun pu _ => hint_tri pu
  have hint_le :
      (∫ x in Set.Icc (0 : Sample k) 1, count (fun p y => near p y ∧ between p y) x) ≤
        ∑ pu ∈ goodTriples,
          ∫ x in Set.Icc (0 : Sample k) 1, if triple pu x then (1 : ℝ) else 0 := by
    refine (integral_mono hint_bad hint_sum hpoint).trans ?_
    rw [integral_finsetSum _ fun pu _ => hint_tri pu]
  have htriple_bound (pu : (Finset (Fin k) × Finset (Fin k)) × Finset (Fin k))
      (hpu : pu ∈ goodTriples) :
      (∫ x in Set.Icc (0 : Sample k) 1, if triple pu x then (1 : ℝ) else 0) ≤
        (15 / 8 : ℝ) * δ ^ 2 /
          Real.sqrt (((j - (pu.2 ∩ pu.1.1).card : ℕ) : ℝ) *
            ((j - (pu.2 ∩ pu.1.2).card : ℕ) : ℝ)) := by
    simp only [goodTriples, Finset.mem_biUnion, disjPairs, Finset.mem_filter,
      Finset.mem_product, sets, Finset.mem_powersetCard, Finset.mem_image] at hpu
    rcases hpu with ⟨p, ⟨⟨⟨_, hp1c⟩, ⟨_, hp2c⟩⟩, hdisj⟩, u, ⟨⟨_, huc⟩, hne1, hne2⟩, rfl⟩
    let A := p.1 \ u
    let B := p.2 \ u
    have ha_lt : (u ∩ p.1).card < j := by
      have hsub : u ∩ p.1 ⊂ p.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => hne1 ?_⟩
        exact (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_left) (by omega)).symm
      have := Finset.card_lt_card hsub
      omega
    have hb_lt : (u ∩ p.2).card < j := by
      have hsub : u ∩ p.2 ⊂ p.2 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq => hne2 ?_⟩
        exact (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_left) (by omega)).symm
      have := Finset.card_lt_card hsub
      omega
    have hAc : A.card = j - (u ∩ p.1).card := by
      have := Finset.card_sdiff_add_card_inter p.1 u
      rw [Finset.inter_comm, hp1c] at this
      change A.card + (u ∩ p.1).card = j at this
      omega
    have hBc : B.card = j - (u ∩ p.2).card := by
      have := Finset.card_sdiff_add_card_inter p.2 u
      rw [Finset.inter_comm, hp2c] at this
      change B.card + (u ∩ p.2).card = j at this
      omega
    have hApos : 0 < A.card := by omega
    have hBpos : 0 < B.card := by omega
    have hAB : Disjoint A B := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hint_eq :
        (∫ x in Set.Icc (0 : Sample k) 1, if triple (p, u) x then (1 : ℝ) else 0) =
          (volume {x : Sample k | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ triple (p, u) x}).toReal := by
      have hind :
          (fun x : Sample k => if triple (p, u) x then (1 : ℝ) else 0) =
            {x : Sample k | triple (p, u) x}.indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases h : triple (p, u) x <;> simp [h]
      rw [hind, setIntegral_indicator (hm_tri (p, u)), setIntegral_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Pi.le_def, Pi.zero_apply,
        Pi.one_apply]
      exact ⟨fun ⟨⟨h0, h1⟩, ht⟩ => ⟨fun i => ⟨h0 i, h1 i⟩, ht⟩,
        fun ⟨h01, ht⟩ => ⟨⟨fun i => (h01 i).1, fun i => (h01 i).2⟩, ht⟩⟩
    rw [hint_eq]
    let L₁ (r : Fin 4) (x : Sample k) : ℝ :=
      subsetSum x u - subsetSum x (p.1 ∩ u) - ((r.val : ℝ) + 1) * δ / 4
    let L₂ (x : Sample k) : ℝ := subsetSum x u - subsetSum x (p.2 ∩ u)
    let sliceSet (r : Fin 4) : Set (Sample k) :=
      {x | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
        (L₁ r x ≤ ∑ i ∈ A, x i ∧ ∑ i ∈ A, x i ≤ L₁ r x + δ / 4) ∧
        (L₂ x ≤ ∑ i ∈ B, x i ∧ ∑ i ∈ B, x i ≤ L₂ x + ((4 - r.val : ℕ) : ℝ) * δ / 4)}
    have hcov : {x : Sample k | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ triple (p, u) x} ⊆
        ⋃ r : Fin 4, sliceSet r := by
      intro x ⟨hx01, _, _, _, h1u, hu2, hle⟩
      have hU : subsetSum x u - subsetSum x p.1 =
          (subsetSum x u - subsetSum x (p.1 ∩ u)) - ∑ i ∈ A, x i := by
        have hpart : p.1 = A ∪ (p.1 ∩ u) := (Finset.sdiff_union_inter p.1 u).symm
        have hp1 : subsetSum x p.1 = (∑ i ∈ A, x i) + subsetSum x (p.1 ∩ u) := by
          unfold subsetSum
          conv_lhs => rw [hpart]
          dsimp only [A]
          exact Finset.sum_union (Finset.disjoint_sdiff_inter p.1 u)
        linarith
      have hV : subsetSum x p.2 - subsetSum x u =
          (∑ i ∈ B, x i) + subsetSum x (p.2 ∩ u) - subsetSum x u := by
        have hpart : p.2 = B ∪ (p.2 ∩ u) := (Finset.sdiff_union_inter p.2 u).symm
        have hp2 : subsetSum x p.2 = (∑ i ∈ B, x i) + subsetSum x (p.2 ∩ u) := by
          unfold subsetSum
          conv_lhs => rw [hpart]
          dsimp only [B]
          exact Finset.sum_union (Finset.disjoint_sdiff_inter p.2 u)
        linarith
      let Uval := subsetSum x u - subsetSum x p.1
      let Vval := subsetSum x p.2 - subsetSum x u
      have hUpos : 0 < Uval := sub_pos.mpr h1u
      have hVpos : 0 < Vval := sub_pos.mpr hu2
      have hUV : Uval + Vval ≤ δ := by dsimp [Uval, Vval]; linarith
      have hUle : Uval ≤ δ := by linarith
      have hδpos : 0 < δ := lt_of_lt_of_le hUpos hUle
      have hpick : ∃ r : Fin 4, (r.val : ℝ) * δ / 4 ≤ Uval ∧ Uval ≤ ((r.val : ℝ) + 1) * δ / 4 := by
        by_cases h1 : Uval ≤ δ / 4
        · exact ⟨0, by simp; linarith, by simp; linarith⟩
        · by_cases h2 : Uval ≤ 2 * δ / 4
          · exact ⟨1, by simp; linarith, by simp; linarith⟩
          · by_cases h3 : Uval ≤ 3 * δ / 4
            · exact ⟨2, by simp; linarith, by simp; linarith⟩
            · exact ⟨3, by simp; linarith, by simp; linarith⟩
      rcases hpick with ⟨r, hr1, hr2⟩
      rw [Set.mem_iUnion]
      refine ⟨r, hx01, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · dsimp [L₁]; linarith
      · dsimp [L₁]; linarith
      · dsimp [L₂]; linarith
      · dsimp [L₂]
        have h4 : ((4 - r.val : ℕ) : ℝ) = 4 - (r.val : ℝ) := by
          rw [Nat.cast_sub r.isLt.le, Nat.cast_ofNat]
        rw [h4]
        linarith
    have hslice (r : Fin 4) :
        volume (sliceSet r) ≤
          ENNReal.ofReal ((Real.sqrt 3 * (δ / 4) / Real.sqrt A.card) *
            (Real.sqrt 3 * (((4 - r.val : ℕ) : ℝ) * δ / 4) / Real.sqrt B.card)) := by
      refine OMA.Proof_mo_512617_R1_H2.two_subset_interval_measure_le A B hAB hApos hBpos
        (L₁ r) L₂ ?_ ?_ ?_ ?_ (δ / 4) (((4 - r.val : ℕ) : ℝ) * δ / 4) (by positivity) (by positivity)
      · intro x y hxy
        dsimp [L₁, subsetSum]
        have hu_eq : (∑ i ∈ u, x i) = ∑ i ∈ u, y i := by
          refine Finset.sum_congr rfl fun i hi => hxy i ?_
          intro hU
          rcases Finset.mem_union.mp hU with hA | hB
          · exact (Finset.mem_sdiff.mp hA).2 hi
          · exact (Finset.mem_sdiff.mp hB).2 hi
        have hpu_eq : (∑ i ∈ p.1 ∩ u, x i) = ∑ i ∈ p.1 ∩ u, y i := by
          refine Finset.sum_congr rfl fun i hi => hxy i ?_
          intro hU
          rcases Finset.mem_union.mp hU with hA | hB
          · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hi).2
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hi).2
        rw [hu_eq, hpu_eq]
      · intro x y hxy
        dsimp [L₂, subsetSum]
        have hu_eq : (∑ i ∈ u, x i) = ∑ i ∈ u, y i := by
          refine Finset.sum_congr rfl fun i hi => hxy i ?_
          intro hU
          rcases Finset.mem_union.mp hU with hA | hB
          · exact (Finset.mem_sdiff.mp hA).2 hi
          · exact (Finset.mem_sdiff.mp hB).2 hi
        have hpu_eq : (∑ i ∈ p.2 ∩ u, x i) = ∑ i ∈ p.2 ∩ u, y i := by
          refine Finset.sum_congr rfl fun i hi => hxy i ?_
          intro hU
          rcases Finset.mem_union.mp hU with hA | hB
          · exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_inter.mp hi).2
          · exact (Finset.mem_sdiff.mp hB).2 (Finset.mem_inter.mp hi).2
        rw [hu_eq, hpu_eq]
      · have := (OMA.R_mo_512617_R1.sum_meas u).sub (OMA.R_mo_512617_R1.sum_meas (p.1 ∩ u))
        exact this.sub measurable_const
      · exact (OMA.R_mo_512617_R1.sum_meas u).sub (OMA.R_mo_512617_R1.sum_meas (p.2 ∩ u))
    have hvol_le :
        volume {x : Sample k | (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ triple (p, u) x} ≤
          ENNReal.ofReal ((15 / 8 : ℝ) * δ ^ 2 /
            Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ))) := by
      refine (measure_mono hcov).trans ((measure_iUnion_le sliceSet).trans ?_)
      rw [tsum_fintype]
      refine (Finset.sum_le_sum fun r _ => hslice r).trans ?_
      have hnonneg (r : Fin 4) :
          0 ≤ (Real.sqrt 3 * (δ / 4) / Real.sqrt A.card) *
            (Real.sqrt 3 * (((4 - r.val : ℕ) : ℝ) * δ / 4) / Real.sqrt B.card) := by positivity
      rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => hnonneg r]
      apply ENNReal.ofReal_le_ofReal
      have hsqrt : Real.sqrt (A.card : ℝ) * Real.sqrt (B.card : ℝ) =
          Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), hAc, hBc]
      have hsum4 : (∑ r : Fin 4, ((4 - r.val : ℕ) : ℝ)) = 10 := by
        rw [Fin.sum_univ_four]
        norm_num
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      exact (calc
        ∑ r : Fin 4, (Real.sqrt 3 * (δ / 4) / Real.sqrt A.card) *
            (Real.sqrt 3 * (((4 - r.val : ℕ) : ℝ) * δ / 4) / Real.sqrt B.card)
            = (Real.sqrt 3 * Real.sqrt 3) * (δ ^ 2 / 16) *
                (∑ r : Fin 4, ((4 - r.val : ℕ) : ℝ)) /
                (Real.sqrt A.card * Real.sqrt B.card) := by
              rw [Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = 3 * (δ ^ 2 / 16) * 10 /
              Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ)) := by
            rw [hsq3, hsum4, hsqrt]
        _ = (15 / 8 : ℝ) * δ ^ 2 /
              Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ)) := by
            ring).le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_le
  have hpu_sum :
      (∑ pu ∈ goodTriples,
        ∫ x in Set.Icc (0 : Sample k) 1, if triple pu x then (1 : ℝ) else 0) ≤
        ((k - j).choose j : ℝ) / 128 := by
    have hdisj_tri :
        (disjPairs : Set (Finset (Fin k) × Finset (Fin k))).PairwiseDisjoint
          (fun p => (sets.filter fun u => u ≠ p.1 ∧ u ≠ p.2).image (Prod.mk p)) := by
      intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro pu h1 h2
      simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    refine (Finset.sum_le_sum htriple_bound).trans ?_
    rw [show goodTriples = disjPairs.biUnion _ from rfl, Finset.sum_biUnion hdisj_tri]
    have hp_bound (p : Finset (Fin k) × Finset (Fin k)) (hp : p ∈ disjPairs) :
        (∑ pu ∈ (sets.filter fun u => u ≠ p.1 ∧ u ≠ p.2).image (Prod.mk p),
          (15 / 8 : ℝ) * δ ^ 2 /
            Real.sqrt (((j - (pu.2 ∩ pu.1.1).card : ℕ) : ℝ) *
              ((j - (pu.2 ∩ pu.1.2).card : ℕ) : ℝ))) ≤
          (15 / 8 : ℝ) * δ ^ 2 * ((4 : ℝ) / (j : ℝ) * (k.choose j : ℝ)) := by
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp only [disjPairs, Finset.mem_filter, Finset.mem_product, sets, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨_, hp1c⟩, ⟨_, hp2c⟩⟩, hdisj⟩
      let S_u := sets.filter fun u => u ≠ p.1 ∧ u ≠ p.2
      let fib (ab : ℕ × ℕ) : Finset (Finset (Fin k)) :=
        S_u.filter fun u => (u ∩ p.1).card = ab.1 ∧ (u ∩ p.2).card = ab.2
      have hpart : S_u = (Finset.range j ×ˢ Finset.range j).biUnion fib := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, fib, Finset.mem_filter,
          S_u, sets, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, huc⟩, hne1, hne2⟩
          have ha : (u ∩ p.1).card < j := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_right, fun heq => hne1 ?_⟩) |>.trans_eq hp1c
            exact (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_left) (by omega)).symm
          have hb : (u ∩ p.2).card < j := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_right, fun heq => hne2 ?_⟩) |>.trans_eq hp2c
            exact (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_left) (by omega)).symm
          exact ⟨((u ∩ p.1).card, (u ∩ p.2).card), ⟨ha, hb⟩, ⟨⟨Finset.subset_univ _, huc⟩, hne1, hne2⟩,
            rfl, rfl⟩
        · rintro ⟨⟨a, b⟩, _, hu, _, _⟩
          exact hu
      have hdisj_ab : (↑(Finset.range j ×ˢ Finset.range j) : Set (ℕ × ℕ)).PairwiseDisjoint fib := by
        intro ab₁ _ ab₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u h1 h2
        simp only [fib, Finset.mem_filter] at h1 h2
        exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
      rw [show sets.filter (fun u => u ≠ p.1 ∧ u ≠ p.2) = S_u from rfl, hpart,
        Finset.sum_biUnion hdisj_ab, Finset.sum_product]
      have hfib_bound (a b : ℕ) (ha : a ∈ Finset.range j) (hb : b ∈ Finset.range j) :
          (∑ u ∈ fib (a, b),
            (15 / 8 : ℝ) * δ ^ 2 /
              Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ))) ≤
            (15 / 8 : ℝ) * δ ^ 2 *
              (if a + b ≤ j then
                ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
                  Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))
              else 0) := by
        by_cases hab : a + b ≤ j
        · rw [if_pos hab]
          have hcon :
              (∑ u ∈ fib (a, b),
                (15 / 8 : ℝ) * δ ^ 2 /
                  Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ))) =
                (fib (a, b)).card *
                  ((15 / 8 : ℝ) * δ ^ 2 / Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))) := by
            have h1 : ∀ u ∈ fib (a, b),
                (15 / 8 : ℝ) * δ ^ 2 /
                  Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ)) =
                  (15 / 8 : ℝ) * δ ^ 2 / Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ)) := by
              intro u hu
              simp only [fib, Finset.mem_filter] at hu
              rw [hu.2.1, hu.2.2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
          rw [hcon]
          let target :=
            (p.1.powersetCard a) ×ˢ (p.2.powersetCard b) ×ˢ
              ((Finset.univ \ (p.1 ∪ p.2)).powersetCard (j - a - b))
          have hcard_le : (fib (a, b)).card ≤ target.card := by
            refine Finset.card_le_card_of_injOn (fun u => (u ∩ p.1, u ∩ p.2, u \ (p.1 ∪ p.2)))
              ?_ ?_
            · intro u hu
              simp only [Finset.mem_coe, fib, Finset.mem_filter, S_u, sets,
                Finset.mem_powersetCard] at hu
              rcases hu with ⟨⟨⟨_, huc⟩, _, _⟩, ha_eq, hb_eq⟩
              simp only [Finset.mem_coe, target, Finset.mem_product, Finset.mem_powersetCard]
              refine ⟨⟨Finset.inter_subset_right, ha_eq⟩, ⟨Finset.inter_subset_right, hb_eq⟩,
                Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
              have hd12 : Disjoint (u ∩ p.1) (u ∩ p.2) :=
                hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
              have hunion : (u ∩ p.1) ∪ (u ∩ p.2) = u ∩ (p.1 ∪ p.2) :=
                (Finset.inter_union_distrib_left u p.1 p.2).symm
              have hcd : (u \ (p.1 ∪ p.2)).card + (u ∩ (p.1 ∪ p.2)).card = u.card :=
                Finset.card_sdiff_add_card_inter u (p.1 ∪ p.2)
              rw [← hunion, Finset.card_union_of_disjoint hd12, ha_eq, hb_eq, huc] at hcd
              omega
            · intro u₁ _ u₂ _ heq
              have h1 : u₁ ∩ p.1 = u₂ ∩ p.1 := (Prod.ext_iff.mp heq).1
              have h2 : u₁ ∩ p.2 = u₂ ∩ p.2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
              have h3 : u₁ \ (p.1 ∪ p.2) = u₂ \ (p.1 ∪ p.2) :=
                (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2
              have hdecomp (u : Finset (Fin k)) :
                  u = (u ∩ p.1) ∪ (u ∩ p.2) ∪ (u \ (p.1 ∪ p.2)) := by
                ext x
                simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                tauto
              rw [hdecomp u₁, hdecomp u₂, h1, h2, h3]
          have htarget_card : target.card = j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) := by
            simp only [target, Finset.card_product, Finset.card_powersetCard, hp1c, hp2c]
            have hrem : (Finset.univ \ (p.1 ∪ p.2)).card = k - 2 * j := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                Finset.card_union_of_disjoint hdisj, hp1c, hp2c]
              omega
            rw [hrem, mul_assoc]
          have hcardR : ((fib (a, b)).card : ℝ) ≤
              ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) := by
            exact_mod_cast hcard_le.trans_eq htarget_card
          calc
            ((fib (a, b)).card : ℝ) *
                ((15 / 8 : ℝ) * δ ^ 2 / Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ)))
                ≤ ((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) *
                    ((15 / 8 : ℝ) * δ ^ 2 / Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))) := by
                  gcongr
            _ = (15 / 8 : ℝ) * δ ^ 2 *
                  (((j.choose a * j.choose b * (k - 2 * j).choose (j - a - b) : ℕ) : ℝ) /
                    Real.sqrt (((j - a : ℕ) : ℝ) * ((j - b : ℕ) : ℝ))) := by ring
        · rw [if_neg hab, mul_zero]
          have hempty : fib (a, b) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro u hu
            simp only [fib, Finset.mem_filter, S_u, sets, Finset.mem_powersetCard] at hu
            rcases hu with ⟨⟨⟨_, huc⟩, _, _⟩, ha_eq, hb_eq⟩
            have hd12 : Disjoint (u ∩ p.1) (u ∩ p.2) :=
              hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
            have hle_u : (u ∩ p.1).card + (u ∩ p.2).card ≤ u.card := by
              rw [← Finset.card_union_of_disjoint hd12]
              exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
            omega
          simp [hempty]
      calc
        ∑ x ∈ Finset.range j, ∑ y ∈ Finset.range j,
            ∑ u ∈ fib (x, y),
              (15 / 8 : ℝ) * δ ^ 2 /
                Real.sqrt (((j - (u ∩ p.1).card : ℕ) : ℝ) * ((j - (u ∩ p.2).card : ℕ) : ℝ))
            ≤ ∑ x ∈ Finset.range j, ∑ y ∈ Finset.range j,
                (15 / 8 : ℝ) * δ ^ 2 *
                  (if x + y ≤ j then
                    ((j.choose x * j.choose y * (k - 2 * j).choose (j - x - y) : ℕ) : ℝ) /
                      Real.sqrt (((j - x : ℕ) : ℝ) * ((j - y : ℕ) : ℝ))
                  else 0) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hfib_bound a b ha hb
        _ = (15 / 8 : ℝ) * δ ^ 2 *
              ∑ x ∈ Finset.range j, ∑ y ∈ Finset.range j,
                (if x + y ≤ j then
                  ((j.choose x * j.choose y * (k - 2 * j).choose (j - x - y) : ℕ) : ℝ) /
                    Real.sqrt (((j - x : ℕ) : ℝ) * ((j - y : ℕ) : ℝ))
                else 0) := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (15 / 8 : ℝ) * δ ^ 2 * ((4 : ℝ) / (j : ℝ) * (k.choose j : ℝ)) := by
            gcongr
            exact OMA.Proof_mo_512617_R1_H2.sum_choose_inv_sqrt_le k j hj hjk
    refine (Finset.sum_le_sum hp_bound).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hdisj_card : disjPairs.card = k.choose j * (k - j).choose j := by
      have hbi :
          disjPairs =
            sets.biUnion fun p₁ =>
              ((Finset.univ \ p₁).powersetCard j).map
                ⟨fun p₂ => (p₁, p₂), fun _ _ h => congrArg Prod.snd h⟩ := by
        ext ⟨p₁, p₂⟩
        simp only [disjPairs, Finset.mem_filter, Finset.mem_product, sets, Finset.mem_powersetCard,
          Finset.mem_biUnion, Finset.mem_map]
        constructor
        · rintro ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, hd⟩
          refine ⟨p₁, ⟨Finset.subset_univ _, h1⟩, p₂, ⟨?_, h2⟩, rfl⟩
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hd hx⟩
        · rintro ⟨q, ⟨_, hq⟩, r, ⟨hr, hrc⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
          refine ⟨⟨⟨Finset.subset_univ _, hq⟩, ⟨Finset.subset_univ _, hrc⟩⟩, ?_⟩
          exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hr hx2)).2 hx1
      rw [hbi, Finset.card_biUnion]
      · have hcon : ∀ p₁ ∈ sets,
            (((Finset.univ \ p₁).powersetCard j).map
              ⟨fun p₂ => (p₁, p₂), fun _ _ h => (Prod.mk.inj h).2⟩).card =
              (k - j).choose j := by
          intro p₁ hp₁
          simp only [sets, Finset.mem_powersetCard] at hp₁
          rw [Finset.card_map, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
            Finset.card_univ, Fintype.card_fin, hp₁.2]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
        simp only [sets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro p₁ _ p₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩
        rcases h2 with ⟨_, _, heq⟩
        exact hne (Prod.ext_iff.mp heq).1.symm
    rw [hdisj_card]
    have hkj : 0 < k.choose j := Nat.choose_pos (by omega)
    have hkjR : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast hkj.ne'
    have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hsqj : Real.sqrt j ^ 2 = (j : ℝ) := Real.sq_sqrt (by positivity)
    have hcalc :
        ((k.choose j * (k - j).choose j : ℕ) : ℝ) *
            ((15 / 8 : ℝ) * δ ^ 2 * ((4 : ℝ) / (j : ℝ) * (k.choose j : ℝ))) =
          (15 / 2048 : ℝ) * ((k - j).choose j : ℝ) := by
      push_cast
      dsimp [δ]
      rw [div_pow, hsqj, mul_pow]
      field_simp [hkjR, hjR]
      ring
    rw [hcalc]
    have h15 : (15 / 2048 : ℝ) ≤ 1 / 128 := by norm_num
    calc
      (15 / 2048 : ℝ) * ((k - j).choose j : ℝ)
          ≤ (1 / 128 : ℝ) * ((k - j).choose j : ℝ) := mul_le_mul_of_nonneg_right h15 (by positivity)
      _ = ((k - j).choose j : ℝ) / 128 := by ring
  exact hint_le.trans hpu_sum
