import OMAReductions.R_opg_covering_designs_R1

open OMA.S_opg_covering_designs
open Filter Finset
open scoped Topology BigOperators

namespace CoveringProof

/-! ### Layer 1: Basic covering bounds, boundary case `t = k`, supersets & codegree -/

lemma exists_superset_fin (v k : ℕ) (hk : k ≤ v) (T : Finset (Fin v)) (hT : T.card ≤ k) :
    ∃ B : Finset (Fin v), T ⊆ B ∧ B.card = k := by
  have hk' : k ≤ Fintype.card (Fin v) := by simpa using hk
  exact Finset.exists_superset_card_eq hT hk'

lemma isCovering_powersetCard (v k t : ℕ) (htk : t ≤ k) (hkv : k ≤ v) :
    IsCovering v k t ((Finset.univ : Finset (Fin v)).powersetCard k) := by
  refine ⟨?_, ?_⟩
  · intro B hB
    exact (mem_powersetCard.mp hB).2
  · intro T hT
    rcases exists_superset_fin v k hkv T (hT.le.trans htk) with ⟨B, hTB, hBk⟩
    exact ⟨B, mem_powersetCard.mpr ⟨subset_univ B, hBk⟩, hTB⟩

lemma coveringNumber_mem (v k t : ℕ) (htk : t ≤ k) (hkv : k ≤ v) :
    ∃ blocks : Finset (Finset (Fin v)),
      blocks.card = coveringNumber v k t ∧ IsCovering v k t blocks := by
  have hne : ({size : ℕ | ∃ blocks : Finset (Finset (Fin v)),
      blocks.card = size ∧ IsCovering v k t blocks}).Nonempty :=
    ⟨_, _, rfl, isCovering_powersetCard v k t htk hkv⟩
  exact Nat.sInf_mem hne

lemma coveringNumber_le_of_isCovering (v k t : ℕ) (blocks : Finset (Finset (Fin v)))
    (hcov : IsCovering v k t blocks) :
    coveringNumber v k t ≤ blocks.card := by
  exact Nat.sInf_le ⟨blocks, rfl, hcov⟩

lemma choose_le_mul_coveringNumber (v k t : ℕ) (htk : t ≤ k) (hkv : k ≤ v) :
    v.choose t ≤ coveringNumber v k t * k.choose t := by
  rcases coveringNumber_mem v k t htk hkv with ⟨blocks, hcard, hBcard, hcov⟩
  have hsub : (Finset.univ : Finset (Fin v)).powersetCard t ⊆
      blocks.biUnion (fun B => B.powersetCard t) := by
    intro T hT
    have hTt : T.card = t := (mem_powersetCard.mp hT).2
    rcases hcov T hTt with ⟨B, hB, hTB⟩
    exact mem_biUnion.mpr ⟨B, hB, mem_powersetCard.mpr ⟨hTB, hTt⟩⟩
  calc
    v.choose t = ((Finset.univ : Finset (Fin v)).powersetCard t).card := by
      simp [card_powersetCard]
    _ ≤ (blocks.biUnion (fun B => B.powersetCard t)).card := card_le_card hsub
    _ ≤ ∑ B ∈ blocks, (B.powersetCard t).card := card_biUnion_le
    _ = ∑ _B ∈ blocks, k.choose t := by
      refine sum_congr rfl ?_
      intro B hB
      rw [card_powersetCard, hBcard B hB]
    _ = coveringNumber v k t * k.choose t := by
      rw [sum_const, smul_eq_mul, hcard]

lemma one_le_coveringDensity (v k t : ℕ) (htk : t ≤ k) (hkv : k ≤ v) :
    (1 : ℝ) ≤ coveringDensity v k t := by
  unfold coveringDensity
  have hvt_pos : (0 : ℝ) < (v.choose t : ℝ) := by
    exact_mod_cast Nat.choose_pos (htk.trans hkv)
  rw [one_le_div hvt_pos]
  exact_mod_cast choose_le_mul_coveringNumber v k t htk hkv

lemma coveringDensity_self_eq_one (v k : ℕ) (hkv : k ≤ v) :
    coveringDensity v k k = 1 := by
  apply le_antisymm
  · unfold coveringDensity
    have hvk_pos : (0 : ℝ) < (v.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos hkv
    rw [div_le_one hvk_pos]
    have hle := coveringNumber_le_of_isCovering v k k _ (isCovering_powersetCard v k k le_rfl hkv)
    simp only [card_powersetCard, card_univ, Fintype.card_fin] at hle
    simp only [Nat.choose_self, Nat.cast_one, mul_one]
    exact_mod_cast hle
  · exact one_le_coveringDensity v k k le_rfl hkv

lemma tendsto_coveringDensity_self (k : ℕ) :
    Tendsto (fun v : ℕ => coveringDensity v k k) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ eventually_ge_atTop k ] with v hkv
  exact (coveringDensity_self_eq_one v k hkv).symm

/-- Greedy completion of a partial family of k-blocks leaving uncovered t-sets inside `V`. -/
lemma coveringNumber_le_add_uncovered (v k t : ℕ) (htk : t ≤ k) (hkv : k ≤ v)
    (C : Finset (Finset (Fin v)))
    (hC : ∀ B ∈ C, B.card = k)
    (V : Finset (Finset (Fin v)))
    (hVcov : ∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B) :
    coveringNumber v k t ≤ C.card + V.card := by
  classical
  let defB : Finset (Fin v) :=
    Classical.choose (exists_superset_fin v k hkv ∅ (Nat.zero_le k))
  have hdefB : defB.card = k :=
    (Classical.choose_spec (exists_superset_fin v k hkv ∅ (Nat.zero_le k))).2
  let pick : Finset (Fin v) → Finset (Fin v) := fun T =>
    if h : T.card ≤ k then Classical.choose (exists_superset_fin v k hkv T h) else defB
  have hpick_card : ∀ T, (pick T).card = k := by
    intro T
    dsimp [pick]
    split_ifs with h
    · exact (Classical.choose_spec (exists_superset_fin v k hkv T h)).2
    · exact hdefB
  have hpick_sub : ∀ T, T.card ≤ k → T ⊆ pick T := by
    intro T h
    dsimp [pick]
    rw [dif_pos h]
    exact (Classical.choose_spec (exists_superset_fin v k hkv T h)).1
  let blocks := C ∪ V.image pick
  have hcov : IsCovering v k t blocks := by
    refine ⟨?_, ?_⟩
    · intro B hB
      rcases mem_union.mp hB with hBC | hBV
      · exact hC B hBC
      · rcases mem_image.mp hBV with ⟨T, _, rfl⟩
        exact hpick_card T
    · intro T hTt
      by_cases hTV : T ∈ V
      · refine ⟨pick T, mem_union_right _ (mem_image_of_mem pick hTV), ?_⟩
        exact hpick_sub T (hTt.le.trans htk)
      · rcases hVcov T hTt hTV with ⟨B, hBC, hTB⟩
        exact ⟨B, mem_union_left _ hBC, hTB⟩
  calc
    coveringNumber v k t ≤ blocks.card := coveringNumber_le_of_isCovering v k t blocks hcov
    _ ≤ C.card + (V.image pick).card := card_union_le C (V.image pick)
    _ ≤ C.card + V.card := Nat.add_le_add_left card_image_le C.card

/-- Number of k-subsets of `Fin v` containing `U` (when `U.card ≤ k`). -/
lemma card_supersets_eq (v k : ℕ) (U : Finset (Fin v)) (hUk : U.card ≤ k) :
    (((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => U ⊆ B)).card =
      (v - U.card).choose (k - U.card) := by
  classical
  have hbij : (((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => U ⊆ B)).card =
      (((Finset.univ : Finset (Fin v)) \ U).powersetCard (k - U.card)).card := by
    refine Finset.card_bij (fun B _ => B \ U) ?_ ?_ ?_
    · intro B hB
      rcases mem_filter.mp hB with ⟨hBk, hUB⟩
      have hcard : B.card = k := (mem_powersetCard.mp hBk).2
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ B) Subset.rfl, ?_⟩
      rw [card_sdiff, inter_eq_left.mpr hUB, hcard]
    · intro B₁ hB₁ B₂ hB₂ heq
      have hU₁ : U ⊆ B₁ := (mem_filter.mp hB₁).2
      have hU₂ : U ⊆ B₂ := (mem_filter.mp hB₂).2
      rw [← union_sdiff_of_subset hU₁, ← union_sdiff_of_subset hU₂, heq]
    · intro S hS
      rcases mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
      have hdisj : Disjoint U S := disjoint_sdiff_self_right.mono_right hSsub
      refine ⟨U ∪ S, ?_, ?_⟩
      · rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_univ _, ?_⟩, subset_union_left⟩
        rw [card_union_of_disjoint hdisj, hScard, Nat.add_sub_of_le hUk]
      · exact union_sdiff_cancel_left hdisj
  rw [hbij, card_powersetCard, card_sdiff, inter_eq_left.mpr (subset_univ U),
    card_univ, Fintype.card_fin]

lemma choose_sub_antitone (n m d : ℕ) (hmn : m ≤ n) :
    (n - d).choose (m - d) ≤ n.choose m := by
  induction d generalizing n m with
  | zero => simp
  | succ d ih =>
    cases m with
    | zero => simp
    | succ m =>
      cases n with
      | zero => omega
      | succ n =>
        have hmn' : m ≤ n := by omega
        have hstep : n.choose m ≤ (n + 1).choose (m + 1) := by
          rw [Nat.choose_succ_succ]
          exact Nat.le_add_right _ _
        simpa [Nat.succ_sub_succ_eq_sub] using (ih n m hmn').trans hstep

lemma card_common_supersets_le (v k t : ℕ) (_htk : t < k) (_hkv : k ≤ v)
    (T₁ T₂ : Finset (Fin v)) (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (hne : T₁ ≠ T₂) :
    (((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => T₁ ⊆ B ∧ T₂ ⊆ B)).card ≤
      (v - t - 1).choose (k - t - 1) := by
  classical
  have hfilt : ((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => T₁ ⊆ B ∧ T₂ ⊆ B) =
      ((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => T₁ ∪ T₂ ⊆ B) := by
    ext B
    simp [union_subset_iff]
  rw [hfilt]
  by_cases hUk : (T₁ ∪ T₂).card ≤ k
  · rw [card_supersets_eq v k (T₁ ∪ T₂) hUk]
    have hgt : t + 1 ≤ (T₁ ∪ T₂).card := by
      have hssub : T₁ ⊂ T₁ ∪ T₂ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
        intro heq
        have hsub : T₂ ⊆ T₁ := subset_union_right.trans heq.symm.subset
        exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
      have := card_lt_card hssub
      omega
    let d := (T₁ ∪ T₂).card - (t + 1)
    have h1 : v - (T₁ ∪ T₂).card = (v - t - 1) - d := by omega
    have h2 : k - (T₁ ∪ T₂).card = (k - t - 1) - d := by omega
    rw [h1, h2]
    exact choose_sub_antitone (v - t - 1) (k - t - 1) d (by omega)
  · convert Nat.zero_le _
    rw [card_eq_zero, filter_eq_empty_iff]
    intro B hBk hUB
    have hBc : B.card = k := (mem_powersetCard.mp hBk).2
    exact hUk ((card_le_card hUB).trans_eq hBc)

lemma codegree_mul_identity (v k t : ℕ) (htk : t < k) (hkv : k ≤ v) :
    (v - t) * (v - t - 1).choose (k - t - 1) = (v - t).choose (k - t) * (k - t) := by
  have ha : v - t = (v - t - 1) + 1 := by omega
  have hb : k - t = (k - t - 1) + 1 := by omega
  conv_lhs => rw [ha]
  conv_rhs => rw [ha, hb]
  exact Nat.add_one_mul_choose_eq (v - t - 1) (k - t - 1)

/-! ### Layer 2: Elementary `Real.exp` and `(1 - x)^m` bounds -/

lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma exp_le_one_add_two_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := one_sub_le_exp_neg x
  have hpos : 0 < 1 - x := by linarith
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg] at h1
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 hexp_pos.le
      _ = 1 := inv_mul_cancel₀ hexp_pos.ne'
  have h3 : (1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) := by ring
  have h4 : 1 ≤ (1 - x) * (1 + 2 * x) := by
    rw [h3]
    nlinarith
  exact le_of_mul_le_mul_left (h2.trans h4) hpos

lemma pow_one_sub_le_exp {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := by
  calc
    (1 - x) ^ m ≤ (Real.exp (-x)) ^ m :=
      pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg x) m
    _ = Real.exp (-(m : ℝ) * x) := by
      rw [← Real.exp_nat_mul]
      ring_nf

lemma exp_le_pow_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (m : ℕ) :
    Real.exp (-(m : ℝ) * x - 2 * (m : ℝ) * x ^ 2) ≤ (1 - x) ^ m := by
  have hstep : Real.exp (-x - 2 * x ^ 2) ≤ 1 - x := by
    have h1 : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
    have h2 : 1 ≤ (1 - x) * (1 + (x + 2 * x ^ 2)) := by
      have hid : (1 - x) * (1 + (x + 2 * x ^ 2)) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      rw [hid]
      nlinarith
    have _hpos : 0 < Real.exp (x + 2 * x ^ 2) := Real.exp_pos _
    have h3 : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
    have h4 : Real.exp (-x - 2 * x ^ 2) * Real.exp (x + 2 * x ^ 2) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    nlinarith
  calc
    Real.exp (-(m : ℝ) * x - 2 * (m : ℝ) * x ^ 2) = (Real.exp (-x - 2 * x ^ 2)) ^ m := by
      rw [← Real.exp_nat_mul]
      ring_nf
    _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hstep m

lemma pow_sub_pow_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    x ^ m - y ^ m ≤ (m : ℝ) * (x - y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    have hpow_le : y ^ m ≤ 1 := pow_le_one₀ hy0 (hyx.trans hx1)
    have hid : x ^ (m + 1) - y ^ (m + 1) = x * (x ^ m - y ^ m) + y ^ m * (x - y) := by ring
    rw [hid]
    have h1 : x * (x ^ m - y ^ m) ≤ 1 * ((m : ℝ) * (x - y)) := by
      have hdiff : 0 ≤ x ^ m - y ^ m := sub_nonneg.mpr (pow_le_pow_left₀ hy0 hyx m)
      calc
        x * (x ^ m - y ^ m) ≤ 1 * (x ^ m - y ^ m) := mul_le_mul_of_nonneg_right hx1 hdiff
        _ ≤ 1 * ((m : ℝ) * (x - y)) := mul_le_mul_of_nonneg_left ih zero_le_one
    have h2 : y ^ m * (x - y) ≤ 1 * (x - y) :=
      mul_le_mul_of_nonneg_right hpow_le (by linarith)
    linarith

lemma div_one_sub_exp_neg_le {ε : ℝ} (hε : 0 < ε) :
    ε / (1 - Real.exp (-ε)) ≤ 1 + ε := by
  have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have h2 : Real.exp (-ε) ≤ 1 / (1 + ε) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) h1
  have h3 : ε / (1 + ε) ≤ 1 - Real.exp (-ε) := by
    have : 1 - 1 / (1 + ε) = ε / (1 + ε) := by
      field_simp
      ring
    linarith
  have hpos : 0 < 1 - Real.exp (-ε) := by
    have : 0 < ε / (1 + ε) := div_pos hε (by linarith)
    linarith
  rw [div_le_iff₀ hpos]
  have h4 : (1 + ε) * (ε / (1 + ε)) = ε := by field_simp
  nlinarith

/-! ### Layer 3: Finite `m`-tuple sampling expectation & variance engine -/

noncomputable def tupleAvg (α : Type*) [Fintype α] (m : ℕ) (f : (Fin m → α) → ℝ) : ℝ :=
  (∑ ω : Fin m → α, f ω) / ((Fintype.card α : ℝ) ^ m)

def missInd {α : Type*} [DecidableEq α] (m : ℕ) (S : Finset α) (ω : Fin m → α) : ℝ :=
  if ∀ i : Fin m, ω i ∉ S then 1 else 0

lemma missInd_eq_prod {α : Type*} [DecidableEq α] (m : ℕ) (S : Finset α) (ω : Fin m → α) :
    missInd m S ω = ∏ i : Fin m, (if ω i ∉ S then (1 : ℝ) else 0) := by
  unfold missInd
  by_cases h : ∀ i : Fin m, ω i ∉ S
  · rw [if_pos h, prod_eq_one]
    intro i _
    exact if_pos (h i)
  · rw [if_neg h]
    rcases Classical.not_forall.mp h with ⟨i₀, hi₀⟩
    symm
    refine prod_eq_zero (mem_univ i₀) ?_
    exact if_neg hi₀

lemma missInd_mul {α : Type*} [DecidableEq α] (m : ℕ) (S₁ S₂ : Finset α) (ω : Fin m → α) :
    missInd m S₁ ω * missInd m S₂ ω = missInd m (S₁ ∪ S₂) ω := by
  unfold missInd
  have hiff : ((∀ i, ω i ∉ S₁) ∧ (∀ i, ω i ∉ S₂)) ↔ (∀ i, ω i ∉ S₁ ∪ S₂) := by
    simp [forall_and]
  by_cases h₁ : ∀ i, ω i ∉ S₁ <;> by_cases h₂ : ∀ i, ω i ∉ S₂
  · have hu : ∀ i, ω i ∉ S₁ ∪ S₂ := hiff.mp ⟨h₁, h₂⟩
    rw [if_pos h₁, if_pos h₂, if_pos hu, mul_one]
  · have hu : ¬ ∀ i, ω i ∉ S₁ ∪ S₂ := fun hu => h₂ (hiff.mpr hu).2
    rw [if_pos h₁, if_neg h₂, if_neg hu, mul_zero]
  · have hu : ¬ ∀ i, ω i ∉ S₁ ∪ S₂ := fun hu => h₁ (hiff.mpr hu).1
    rw [if_neg h₁, if_pos h₂, if_neg hu, zero_mul]
  · have hu : ¬ ∀ i, ω i ∉ S₁ ∪ S₂ := fun hu => h₁ (hiff.mpr hu).1
    rw [if_neg h₁, if_neg h₂, if_neg hu, zero_mul]

lemma sum_prod_const {α : Type*} [Fintype α] (m : ℕ) (g : α → ℝ) :
    (∑ ω : Fin m → α, ∏ i : Fin m, g (ω i)) = (∑ a : α, g a) ^ m := by
  have h := (Fintype.prod_sum (fun (_ : Fin m) (a : α) => g a)).symm
  simpa [Fintype.card_fin] using h

lemma tupleAvg_missInd {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (m : ℕ) (S : Finset α) :
    tupleAvg α m (missInd m S) = (1 - (S.card : ℝ) / (Fintype.card α : ℝ)) ^ m := by
  unfold tupleAvg
  have hMpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ ω : Fin m → α, missInd m S ω) = ((Fintype.card α : ℝ) - (S.card : ℝ)) ^ m := by
    simp_rw [missInd_eq_prod]
    rw [sum_prod_const (m := m) (g := fun a : α => if a ∉ S then (1 : ℝ) else 0)]
    congr 1
    have h1 : (∑ a : α, (if a ∉ S then (1 : ℝ) else 0)) = ((Finset.univ \ S).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun a : α => a ∉ S) = Finset.univ \ S := by
        ext a; simp
      rw [hf, sum_const, nsmul_eq_mul, mul_one]
    rw [h1, card_sdiff, inter_eq_left.mpr (subset_univ S), card_univ,
      Nat.cast_sub (card_le_univ S)]
  rw [hsum, ← div_pow, sub_div, div_self hMpos.ne']

lemma tupleAvg_const (α : Type*) [Fintype α] [Nonempty α] (m : ℕ) (c : ℝ) :
    tupleAvg α m (fun _ => c) = c := by
  unfold tupleAvg
  have hMpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : ((Finset.univ : Finset (Fin m → α)).card : ℝ) = (Fintype.card α : ℝ) ^ m := by
    simp [Fintype.card_fin]
  rw [sum_const, nsmul_eq_mul, hcard, mul_comm, mul_div_cancel_right₀ c (pow_ne_zero m hMpos.ne')]

lemma tupleAvg_add (α : Type*) [Fintype α] (m : ℕ) (f g : (Fin m → α) → ℝ) :
    tupleAvg α m (fun ω => f ω + g ω) = tupleAvg α m f + tupleAvg α m g := by
  unfold tupleAvg
  rw [sum_add_distrib, add_div]

lemma tupleAvg_sub (α : Type*) [Fintype α] (m : ℕ) (f g : (Fin m → α) → ℝ) :
    tupleAvg α m (fun ω => f ω - g ω) = tupleAvg α m f - tupleAvg α m g := by
  unfold tupleAvg
  rw [sum_sub_distrib, sub_div]

lemma tupleAvg_sum (α : Type*) [Fintype α] {ι : Type*} (m : ℕ)
    (I : Finset ι) (f : ι → (Fin m → α) → ℝ) :
    tupleAvg α m (fun ω => ∑ b ∈ I, f b ω) = ∑ b ∈ I, tupleAvg α m (f b) := by
  unfold tupleAvg
  rw [Finset.sum_comm, Finset.sum_div]

lemma exists_two_bounds_of_tupleAvg (α : Type*) [Fintype α] [Nonempty α] (m : ℕ)
    (A B : (Fin m → α) → ℝ) (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : tupleAvg α m A ≤ a / 3) (hB : tupleAvg α m B ≤ b / 3) :
    ∃ ω : Fin m → α, A ω ≤ a ∧ B ω ≤ b := by
  classical
  by_contra hnone
  have hbad : ∀ ω : Fin m → α, A ω ≤ a → b < B ω := by
    intro ω hAw
    by_contra hBw
    exact hnone ⟨ω, hAw, le_of_not_gt hBw⟩
  have hge1 : ∀ ω : Fin m → α, 1 ≤ A ω / a + B ω / b := by
    intro ω
    by_cases h1 : A ω ≤ a
    · have h2 : b < B ω := hbad ω h1
      have : 1 ≤ B ω / b := (one_le_div hb).mpr h2.le
      have : 0 ≤ A ω / a := div_nonneg (hA0 ω) ha.le
      linarith
    · have h1' : a < A ω := lt_of_not_ge h1
      have : 1 ≤ A ω / a := (one_le_div ha).mpr h1'.le
      have : 0 ≤ B ω / b := div_nonneg (hB0 ω) hb.le
      linarith
  have hMpos : (0 : ℝ) < (Fintype.card α : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m
  have hlow : 1 ≤ tupleAvg α m (fun ω => A ω / a + B ω / b) := by
    unfold tupleAvg
    rw [one_le_div hMpos]
    calc
      ((Fintype.card α : ℝ) ^ m) = ∑ _ω : Fin m → α, (1 : ℝ) := by
        simp [Fintype.card_fin]
      _ ≤ ∑ ω : Fin m → α, (A ω / a + B ω / b) := sum_le_sum (fun ω _ => hge1 ω)
  have hup : tupleAvg α m (fun ω => A ω / a + B ω / b) ≤ 2 / 3 := by
    have hdivA : tupleAvg α m (fun ω => A ω / a) = tupleAvg α m A / a := by
      unfold tupleAvg; rw [← sum_div, div_right_comm]
    have hdivB : tupleAvg α m (fun ω => B ω / b) = tupleAvg α m B / b := by
      unfold tupleAvg; rw [← sum_div, div_right_comm]
    rw [tupleAvg_add, hdivA, hdivB]
    have h1 : tupleAvg α m A / a ≤ 1 / 3 := by
      rw [div_le_iff₀ ha]; linarith
    have h2 : tupleAvg α m B / b ≤ 1 / 3 := by
      rw [div_le_iff₀ hb]; linarith
    linarith
  linarith

lemma cov_missInd_le_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (m : ℕ) (S₁ S₂ : Finset α) :
    (1 - ((S₁ ∪ S₂).card : ℝ) / (Fintype.card α : ℝ)) ^ m -
      (1 - (S₁.card : ℝ) / (Fintype.card α : ℝ)) ^ m *
      (1 - (S₂.card : ℝ) / (Fintype.card α : ℝ)) ^ m ≤ 1 := by
  have hMpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu0 : 0 ≤ 1 - ((S₁ ∪ S₂).card : ℝ) / (Fintype.card α : ℝ) := by
    rw [sub_nonneg, div_le_one hMpos]
    exact Nat.cast_le.mpr (card_le_univ (S₁ ∪ S₂))
  have hu1 : 1 - ((S₁ ∪ S₂).card : ℝ) / (Fintype.card α : ℝ) ≤ 1 := by
    linarith [div_nonneg (Nat.cast_nonneg (S₁ ∪ S₂).card) hMpos.le]
  have hp1 : 0 ≤ (1 - (S₁.card : ℝ) / (Fintype.card α : ℝ)) ^ m := by
    refine pow_nonneg ?_ m
    rw [sub_nonneg, div_le_one hMpos]
    exact Nat.cast_le.mpr (card_le_univ S₁)
  have hp2 : 0 ≤ (1 - (S₂.card : ℝ) / (Fintype.card α : ℝ)) ^ m := by
    refine pow_nonneg ?_ m
    rw [sub_nonneg, div_le_one hMpos]
    exact Nat.cast_le.mpr (card_le_univ S₂)
  have hup : (1 - ((S₁ ∪ S₂).card : ℝ) / (Fintype.card α : ℝ)) ^ m ≤ 1 := pow_le_one₀ hu0 hu1
  linarith [mul_nonneg hp1 hp2]

lemma cov_missInd_le_inter {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (m : ℕ) (S₁ S₂ : Finset α) :
    (1 - ((S₁ ∪ S₂).card : ℝ) / (Fintype.card α : ℝ)) ^ m -
      (1 - (S₁.card : ℝ) / (Fintype.card α : ℝ)) ^ m *
      (1 - (S₂.card : ℝ) / (Fintype.card α : ℝ)) ^ m ≤
      (m : ℝ) * ((S₁ ∩ S₂).card : ℝ) / (Fintype.card α : ℝ) := by
  let M : ℝ := (Fintype.card α : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let a₁ : ℝ := (S₁.card : ℝ) / M
  let a₂ : ℝ := (S₂.card : ℝ) / M
  let u : ℝ := ((S₁ ∪ S₂).card : ℝ) / M
  let c : ℝ := ((S₁ ∩ S₂).card : ℝ) / M
  have ha₁1 : a₁ ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr (card_le_univ S₁))
  have ha₂1 : a₂ ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr (card_le_univ S₂))
  have hu1 : u ≤ 1 := (div_le_one hMpos).mpr (Nat.cast_le.mpr (card_le_univ (S₁ ∪ S₂)))
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hMpos.le
  have ha₁0 : 0 ≤ a₁ := div_nonneg (Nat.cast_nonneg _) hMpos.le
  have ha₂0 : 0 ≤ a₂ := div_nonneg (Nat.cast_nonneg _) hMpos.le
  have hu_add : u + c = a₁ + a₂ := by
    dsimp [u, c, a₁, a₂]
    rw [← add_div, ← add_div]
    congr 1
    exact_mod_cast card_union_add_card_inter S₁ S₂
  rw [← mul_pow]
  change (1 - u) ^ m - ((1 - a₁) * (1 - a₂)) ^ m ≤ (m : ℝ) * ((S₁ ∩ S₂).card : ℝ) / M
  by_cases hcmp : 1 - u ≤ (1 - a₁) * (1 - a₂)
  · have hle : (1 - u) ^ m ≤ ((1 - a₁) * (1 - a₂)) ^ m :=
      pow_le_pow_left₀ (by linarith) hcmp m
    have hnonneg : 0 ≤ (m : ℝ) * ((S₁ ∩ S₂).card : ℝ) / M :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg _)) hMpos.le
    linarith
  · have hcmp' : (1 - a₁) * (1 - a₂) < 1 - u := lt_of_not_ge hcmp
    have hy0 : 0 ≤ (1 - a₁) * (1 - a₂) := mul_nonneg (by linarith) (by linarith)
    have hx1 : 1 - u ≤ 1 := by linarith
    have hpow := pow_sub_pow_le hy0 hcmp'.le hx1 m
    have hdiff : (1 - u) - (1 - a₁) * (1 - a₂) ≤ c := by nlinarith
    calc
      (1 - u) ^ m - ((1 - a₁) * (1 - a₂)) ^ m ≤ (m : ℝ) * ((1 - u) - (1 - a₁) * (1 - a₂)) := hpow
      _ ≤ (m : ℝ) * c := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg m)
      _ = (m : ℝ) * ((S₁ ∩ S₂).card : ℝ) / M := by dsimp [c]; ring

/-- Universal variance bound for a sum of miss indicators over `m`-tuple sampling. -/
lemma var_sum_missInd_le (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    {ι : Type*} [DecidableEq ι] (m : ℕ)
    (I : Finset ι) (S : ι → Finset α)
    (Bad : Finset (ι × ι)) (C : ℝ) (hC0 : 0 ≤ C)
    (hGood : ∀ b₁ ∈ I, ∀ b₂ ∈ I, (b₁, b₂) ∉ Bad → ((S b₁ ∩ S b₂).card : ℝ) ≤ C) :
    tupleAvg α m (fun ω =>
      ((∑ b ∈ I, missInd m (S b) ω) -
        ∑ b ∈ I, (1 - ((S b).card : ℝ) / (Fintype.card α : ℝ)) ^ m) ^ 2) ≤
      (Bad.card : ℝ) + (I.card : ℝ) ^ 2 * ((m : ℝ) * C / (Fintype.card α : ℝ)) := by
  let M : ℝ := (Fintype.card α : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let p : ι → ℝ := fun b => (1 - ((S b).card : ℝ) / M) ^ m
  have hexpand : ∀ ω : Fin m → α,
      ((∑ b ∈ I, missInd m (S b) ω) - ∑ b ∈ I, p b) ^ 2 =
        ∑ x ∈ I ×ˢ I,
          (missInd m (S x.1 ∪ S x.2) ω - p x.2 * missInd m (S x.1) ω -
            p x.1 * missInd m (S x.2) ω + p x.1 * p x.2) := by
    intro ω
    rw [← sum_sub_distrib, sq, sum_mul_sum, ← sum_product']
    refine sum_congr rfl ?_
    intro ⟨b₁, b₂⟩ _
    have hmul := missInd_mul m (S b₁) (S b₂) ω
    linarith
  have havg_pair : ∀ b₁ b₂ : ι,
      tupleAvg α m (fun ω =>
        missInd m (S b₁ ∪ S b₂) ω - p b₂ * missInd m (S b₁) ω -
          p b₁ * missInd m (S b₂) ω + p b₁ * p b₂) =
        (1 - ((S b₁ ∪ S b₂).card : ℝ) / M) ^ m - p b₁ * p b₂ := by
    intro b₁ b₂
    have hscale : ∀ (c : ℝ) (g : (Fin m → α) → ℝ),
        tupleAvg α m (fun ω => c * g ω) = c * tupleAvg α m g := by
      intro c g
      unfold tupleAvg
      rw [← mul_sum, mul_div_assoc]
    rw [tupleAvg_add, tupleAvg_sub, tupleAvg_sub,
      hscale, hscale, tupleAvg_const α m,
      tupleAvg_missInd, tupleAvg_missInd, tupleAvg_missInd]
    dsimp [p, M]
    ring
  have h1 : tupleAvg α m (fun ω => ((∑ b ∈ I, missInd m (S b) ω) - ∑ b ∈ I, p b) ^ 2) =
      ∑ x ∈ I ×ˢ I, ((1 - ((S x.1 ∪ S x.2).card : ℝ) / M) ^ m - p x.1 * p x.2) := by
    have hcongr : (fun ω => ((∑ b ∈ I, missInd m (S b) ω) - ∑ b ∈ I, p b) ^ 2) =
        (fun ω => ∑ x ∈ I ×ˢ I,
          (missInd m (S x.1 ∪ S x.2) ω - p x.2 * missInd m (S x.1) ω -
            p x.1 * missInd m (S x.2) ω + p x.1 * p x.2)) := funext hexpand
    rw [hcongr, tupleAvg_sum]
    refine sum_congr rfl ?_
    intro x _
    exact havg_pair x.1 x.2
  change tupleAvg α m (fun ω => ((∑ b ∈ I, missInd m (S b) ω) - ∑ b ∈ I, p b) ^ 2) ≤
    (Bad.card : ℝ) + (I.card : ℝ) ^ 2 * ((m : ℝ) * C / M)
  rw [h1]
  calc
    ∑ x ∈ I ×ˢ I, ((1 - ((S x.1 ∪ S x.2).card : ℝ) / M) ^ m - p x.1 * p x.2) ≤
        ∑ x ∈ I ×ˢ I,
          ((if x ∈ Bad then (1 : ℝ) else 0) + (m : ℝ) * C / M) := by
      refine sum_le_sum ?_
      intro ⟨b₁, b₂⟩ hx
      rcases mem_product.mp hx with ⟨hb₁, hb₂⟩
      by_cases hbad : (b₁, b₂) ∈ Bad
      · simp only [hbad, ↓reduceIte]
        have hle1 : (1 - ((S b₁ ∪ S b₂).card : ℝ) / M) ^ m - p b₁ * p b₂ ≤ 1 :=
          cov_missInd_le_one m (S b₁) (S b₂)
        have hpos : 0 ≤ (m : ℝ) * C / M :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg m) hC0) hMpos.le
        linarith
      · simp only [hbad, ↓reduceIte, zero_add]
        have hinter := hGood b₁ hb₁ b₂ hb₂ hbad
        calc
          (1 - ((S b₁ ∪ S b₂).card : ℝ) / M) ^ m - p b₁ * p b₂ ≤
              (m : ℝ) * ((S b₁ ∩ S b₂).card : ℝ) / M :=
            cov_missInd_le_inter m (S b₁) (S b₂)
          _ ≤ (m : ℝ) * C / M := by
            refine div_le_div_of_nonneg_right ?_ hMpos.le
            exact mul_le_mul_of_nonneg_left hinter (Nat.cast_nonneg m)
    _ = (∑ x ∈ I ×ˢ I, (if x ∈ Bad then (1 : ℝ) else 0)) +
          ∑ _x ∈ I ×ˢ I, ((m : ℝ) * C / M) := sum_add_distrib
    _ ≤ (Bad.card : ℝ) + (I.card : ℝ) ^ 2 * ((m : ℝ) * C / M) := by
      have hbad_le : (∑ x ∈ I ×ˢ I, (if x ∈ Bad then (1 : ℝ) else 0)) ≤ (Bad.card : ℝ) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (card_le_card (fun _ hx => (mem_filter.mp hx).2))
      have hconst : (∑ _x ∈ I ×ˢ I, ((m : ℝ) * C / M)) =
          (I.card : ℝ) ^ 2 * ((m : ℝ) * C / M) := by
        rw [sum_const, card_product, nsmul_eq_mul]
        push_cast
        ring
      linarith

/-- Subtype projection helper so we can sample uniformly from a `Finset β`. -/
def subFinset {β : Type*} [DecidableEq β] (A S : Finset β) : Finset ↥A :=
  A.attach.filter (fun x => x.1 ∈ S)

lemma card_subFinset_of_subset {β : Type*} [DecidableEq β] {A S : Finset β} (hSA : S ⊆ A) :
    (subFinset A S).card = S.card := by
  unfold subFinset
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, hSA hb⟩, mem_filter.mpr ⟨mem_attach A _, hb⟩, rfl⟩

lemma card_subFinset_inter_le {β : Type*} [DecidableEq β] (A S₁ S₂ : Finset β) :
    (subFinset A S₁ ∩ subFinset A S₂).card ≤ (S₁ ∩ S₂).card := by
  have hsub : (subFinset A S₁ ∩ subFinset A S₂).image Subtype.val ⊆ S₁ ∩ S₂ := by
    intro b hb
    rcases mem_image.mp hb with ⟨x, hx, rfl⟩
    rcases mem_inter.mp hx with ⟨hx₁, hx₂⟩
    exact mem_inter.mpr ⟨(mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2⟩
  have hinj : Set.InjOn (Subtype.val : ↥A → β) ↑(subFinset A S₁ ∩ subFinset A S₂) :=
    fun _ _ _ _ h => Subtype.ext h
  rw [← card_image_of_injOn hinj]
  exact card_le_card hsub

lemma missInd_subFinset_iff {β : Type*} [DecidableEq β] (A S : Finset β)
    (m : ℕ) (ω : Fin m → ↥A) :
    (∀ i : Fin m, ω i ∉ subFinset A S) ↔ (∀ i : Fin m, (ω i).1 ∉ S) := by
  unfold subFinset
  simp [mem_filter, mem_attach]

/-! ### Layer 4: Bonferroni (inclusion-exclusion) lower bound on `biUnion` -/

lemma card_biUnion_ge_sum_sub_pairs {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (J : Finset ι) (F : ι → Finset α) :
    (∑ i ∈ J, ((F i).card : ℝ)) -
      (∑ i ∈ J, ∑ j ∈ J.erase i, ((F i ∩ F j).card : ℝ)) ≤
      ((J.biUnion F).card : ℝ) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hcard_union : ((F a ∪ J.biUnion F).card : ℝ) =
        ((F a).card : ℝ) + ((J.biUnion F).card : ℝ) -
          ((F a ∩ J.biUnion F).card : ℝ) := by
      have := card_union_add_card_inter (F a) (J.biUnion F)
      have hcast : (((F a ∪ J.biUnion F).card : ℝ) + ((F a ∩ J.biUnion F).card : ℝ)) =
          ((F a).card : ℝ) + ((J.biUnion F).card : ℝ) := by exact_mod_cast this
      linarith
    have hinter_le : ((F a ∩ J.biUnion F).card : ℝ) ≤
        ∑ j ∈ J, ((F a ∩ F j).card : ℝ) := by
      rw [inter_biUnion]
      exact_mod_cast card_biUnion_le
    have hsum_pairs : (∑ i ∈ insert a J, ∑ j ∈ (insert a J).erase i, ((F i ∩ F j).card : ℝ)) =
        (∑ j ∈ J, ((F a ∩ F j).card : ℝ)) +
          ∑ i ∈ J, (((F i ∩ F a).card : ℝ) + ∑ j ∈ J.erase i, ((F i ∩ F j).card : ℝ)) := by
      rw [sum_insert ha, erase_insert ha]
      congr 1
      refine sum_congr rfl ?_
      intro i hi
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have herase : (insert a J).erase i = insert a (J.erase i) := by
        ext x
        simp only [mem_erase, mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp [hai]
        · simp [hxa]
      rw [herase, sum_insert (fun h => ha (mem_of_mem_erase h))]
    have hnonneg : 0 ≤ ∑ i ∈ J, ((F i ∩ F a).card : ℝ) :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    rw [hcard_union, hsum_pairs]
    simp only [sum_add_distrib]
    linarith

/-! ### Layer 5A: Residual hypergraph incidence, clean/dirty split, and `touch` bounds -/

def avail (v k t : ℕ) (V : Finset (Finset (Fin v))) : Finset (Finset (Fin v)) :=
  ((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => B.powersetCard t ⊆ V)

def incBlocks {v : ℕ} (A : Finset (Finset (Fin v))) (T : Finset (Fin v)) :
    Finset (Finset (Fin v)) :=
  A.filter (fun B => T ⊆ B)

def cleanBlocks {v : ℕ} (t : ℕ) (A U : Finset (Finset (Fin v))) : Finset (Finset (Fin v)) :=
  A.filter (fun B => B.powersetCard t ⊆ U)

def dirtyBlocks {v : ℕ} (t : ℕ) (A U : Finset (Finset (Fin v))) : Finset (Finset (Fin v)) :=
  A \ cleanBlocks t A U

def touch {v : ℕ} (t : ℕ) (A : Finset (Finset (Fin v))) (T B : Finset (Fin v)) :
    Finset (Finset (Fin v)) :=
  ((B.powersetCard t).erase T).biUnion (fun T' => incBlocks A T')

noncomputable def tainted {v : ℕ} (t : ℕ) (A U : Finset (Finset (Fin v))) (τ : ℝ) :
    Finset (Finset (Fin v)) := by
  classical
  exact U.filter (fun T => τ < ((incBlocks (dirtyBlocks t A U) T).card : ℝ))

lemma avail_subset_powersetCard (v k t : ℕ) (V : Finset (Finset (Fin v))) :
    avail v k t V ⊆ (Finset.univ : Finset (Fin v)).powersetCard k :=
  filter_subset _ _

lemma card_of_mem_avail {v k t : ℕ} {V : Finset (Finset (Fin v))} {B : Finset (Fin v)}
    (hB : B ∈ avail v k t V) : B.card = k :=
  (mem_powersetCard.mp (mem_filter.mp hB).1).2

lemma avail_all_eq (v k t : ℕ) :
    avail v k t ((Finset.univ : Finset (Fin v)).powersetCard t) =
      (Finset.univ : Finset (Fin v)).powersetCard k := by
  unfold avail
  rw [filter_eq_self]
  intro B _ T hT
  exact mem_powersetCard.mpr ⟨subset_univ T, (mem_powersetCard.mp hT).2⟩

lemma incBlocks_subset {v : ℕ} (A : Finset (Finset (Fin v))) (T : Finset (Fin v)) :
    incBlocks A T ⊆ A :=
  filter_subset _ _

lemma incBlocks_mono {v : ℕ} {A₁ A₂ : Finset (Finset (Fin v))} (h : A₁ ⊆ A₂) (T : Finset (Fin v)) :
    incBlocks A₁ T ⊆ incBlocks A₂ T := by
  intro B hB
  rcases mem_filter.mp hB with ⟨hBA, hTB⟩
  exact mem_filter.mpr ⟨h hBA, hTB⟩

lemma card_incBlocks_le_D0 {v k t : ℕ} (htk : t ≤ k) {A : Finset (Finset (Fin v))}
    (hA : A ⊆ (Finset.univ : Finset (Fin v)).powersetCard k)
    {T : Finset (Fin v)} (hT : T.card = t) :
    (incBlocks A T).card ≤ (v - t).choose (k - t) := by
  calc
    (incBlocks A T).card ≤
        (incBlocks ((Finset.univ : Finset (Fin v)).powersetCard k) T).card :=
      card_le_card (incBlocks_mono hA T)
    _ = (v - t).choose (k - t) := by
      unfold incBlocks
      rw [card_supersets_eq v k T (hT.le.trans htk), hT]

lemma card_incBlocks_inter_le_C0 {v k t : ℕ} (htk : t < k) (hkv : k ≤ v)
    {A : Finset (Finset (Fin v))}
    (hA : A ⊆ (Finset.univ : Finset (Fin v)).powersetCard k)
    {T₁ T₂ : Finset (Fin v)} (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (hne : T₁ ≠ T₂) :
    (incBlocks A T₁ ∩ incBlocks A T₂).card ≤ (v - t - 1).choose (k - t - 1) := by
  have hsub : incBlocks A T₁ ∩ incBlocks A T₂ ⊆
      ((Finset.univ : Finset (Fin v)).powersetCard k).filter (fun B => T₁ ⊆ B ∧ T₂ ⊆ B) := by
    intro B hB
    rcases mem_inter.mp hB with ⟨h₁, h₂⟩
    exact mem_filter.mpr ⟨hA (mem_filter.mp h₁).1, (mem_filter.mp h₁).2, (mem_filter.mp h₂).2⟩
  exact (card_le_card hsub).trans (card_common_supersets_le v k t htk hkv T₁ T₂ hT₁ hT₂ hne)

lemma sum_card_incBlocks_avail (v k t : ℕ) {V : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t) :
    ∑ T ∈ V, (incBlocks (avail v k t V) T).card = k.choose t * (avail v k t V).card := by
  classical
  let A := avail v k t V
  have hlhs : ∑ T ∈ V, (incBlocks A T).card =
      ((V ×ˢ A).filter (fun p => p.1 ⊆ p.2)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl ?_
    intro T _
    rw [← card_filter]
    rfl
  have hrhs : ((V ×ˢ A).filter (fun p => p.1 ⊆ p.2)).card =
      ∑ B ∈ A, (V.filter (fun T => T ⊆ B)).card := by
    rw [card_filter, sum_product_right]
    refine sum_congr rfl ?_
    intro B _
    rw [← card_filter]
  rw [hlhs, hrhs]
  have hB : ∀ B ∈ A, (V.filter (fun T => T ⊆ B)).card = k.choose t := by
    intro B hB
    have hBeq : V.filter (fun T => T ⊆ B) = B.powersetCard t := by
      ext T
      simp only [mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨hTV, hTB⟩
        exact ⟨hTB, (mem_powersetCard.mp (hV hTV)).2⟩
      · rintro ⟨hTB, hTt⟩
        exact ⟨(mem_filter.mp hB).2 (mem_powersetCard.mpr ⟨hTB, hTt⟩), hTB⟩
    rw [hBeq, card_powersetCard, card_of_mem_avail hB]
  rw [sum_congr rfl hB, sum_const, smul_eq_mul, mul_comm]

lemma card_dirtyBlocks_le (v k t : ℕ) (htk : t ≤ k) {V U : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t) :
    (dirtyBlocks t (avail v k t V) U).card ≤ (V \ U).card * (v - t).choose (k - t) := by
  classical
  let A := avail v k t V
  have hsub : dirtyBlocks t A U ⊆ (V \ U).biUnion (fun Z => incBlocks A Z) := by
    intro B hB
    unfold dirtyBlocks cleanBlocks at hB
    rcases mem_sdiff.mp hB with ⟨hBA, hnot⟩
    rw [mem_filter] at hnot
    have hnotU : ¬ B.powersetCard t ⊆ U := fun h => hnot ⟨hBA, h⟩
    rcases not_subset.mp hnotU with ⟨Z, hZB, hZU⟩
    have hZV : Z ∈ V := (mem_filter.mp hBA).2 hZB
    exact mem_biUnion.mpr ⟨Z, mem_sdiff.mpr ⟨hZV, hZU⟩,
      mem_filter.mpr ⟨hBA, (mem_powersetCard.mp hZB).1⟩⟩
  calc
    (dirtyBlocks t A U).card ≤ ((V \ U).biUnion (fun Z => incBlocks A Z)).card :=
      card_le_card hsub
    _ ≤ ∑ Z ∈ V \ U, (incBlocks A Z).card := card_biUnion_le
    _ ≤ ∑ _Z ∈ V \ U, (v - t).choose (k - t) := by
      refine sum_le_sum ?_
      intro Z hZ
      have hZt : Z.card = t := (mem_powersetCard.mp (hV (mem_sdiff.mp hZ).1)).2
      exact card_incBlocks_le_D0 htk (avail_subset_powersetCard v k t V) hZt
    _ = (V \ U).card * (v - t).choose (k - t) := by rw [sum_const, smul_eq_mul]

lemma sum_card_incBlocks_dirty_le (v k t : ℕ) (htk : t ≤ k) {V U : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t)
    (hUV : U ⊆ V) :
    ∑ T ∈ U, (incBlocks (dirtyBlocks t (avail v k t V) U) T).card ≤
      k.choose t * ((V \ U).card * (v - t).choose (k - t)) := by
  classical
  let D := dirtyBlocks t (avail v k t V) U
  have hlhs : ∑ T ∈ U, (incBlocks D T).card =
      ∑ B ∈ D, (U.filter (fun T => T ⊆ B)).card := by
    have h1 : ∑ T ∈ U, (incBlocks D T).card =
        ((U ×ˢ D).filter (fun p => p.1 ⊆ p.2)).card := by
      rw [card_filter, sum_product]
      refine sum_congr rfl ?_
      intro T _; rw [← card_filter]; rfl
    have h2 : ((U ×ˢ D).filter (fun p => p.1 ⊆ p.2)).card =
        ∑ B ∈ D, (U.filter (fun T => T ⊆ B)).card := by
      rw [card_filter, sum_product_right]
      refine sum_congr rfl ?_
      intro B _; rw [← card_filter]
    exact h1.trans h2
  rw [hlhs]
  have hB : ∀ B ∈ D, (U.filter (fun T => T ⊆ B)).card ≤ k.choose t := by
    intro B hB
    have hBA : B ∈ avail v k t V := (mem_sdiff.mp hB).1
    have hsub : U.filter (fun T => T ⊆ B) ⊆ B.powersetCard t := by
      intro T hT
      rcases mem_filter.mp hT with ⟨hTU, hTB⟩
      exact mem_powersetCard.mpr ⟨hTB, (mem_powersetCard.mp (hV (hUV hTU))).2⟩
    calc
      (U.filter (fun T => T ⊆ B)).card ≤ (B.powersetCard t).card := card_le_card hsub
      _ = k.choose t := by rw [card_powersetCard, card_of_mem_avail hBA]
  calc
    ∑ B ∈ D, (U.filter (fun T => T ⊆ B)).card ≤ ∑ _B ∈ D, k.choose t := sum_le_sum hB
    _ = k.choose t * D.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ k.choose t * ((V \ U).card * (v - t).choose (k - t)) :=
      Nat.mul_le_mul_left _ (card_dirtyBlocks_le v k t htk hV)

lemma card_tainted_mul_le (v k t : ℕ) (htk : t ≤ k) {V U : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t) (hUV : U ⊆ V)
    {τ : ℝ} :
    ((tainted t (avail v k t V) U τ).card : ℝ) * τ ≤
      (k.choose t : ℝ) * (((V \ U).card : ℝ) * ((v - t).choose (k - t) : ℝ)) := by
  classical
  let A := avail v k t V
  let W := tainted t A U τ
  have hWsub : W ⊆ U := by
    unfold W tainted
    exact filter_subset _ _
  calc
    (W.card : ℝ) * τ = ∑ _T ∈ W, τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ T ∈ W, ((incBlocks (dirtyBlocks t A U) T).card : ℝ) := by
      refine sum_le_sum ?_
      intro T hT
      have hT' : T ∈ U ∧ τ < ((incBlocks (dirtyBlocks t A U) T).card : ℝ) := by
        simpa [W, tainted] using hT
      exact hT'.2.le
    _ ≤ ∑ T ∈ U, ((incBlocks (dirtyBlocks t A U) T).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hWsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (k.choose t : ℝ) * (((V \ U).card : ℝ) * ((v - t).choose (k - t) : ℝ)) := by
      exact_mod_cast sum_card_incBlocks_dirty_le v k t htk hV hUV

lemma card_incBlocks_clean_bounds {v : ℕ} (t : ℕ) (A U : Finset (Finset (Fin v)))
    {τ : ℝ} {T : Finset (Fin v)} (hT : T ∈ U \ tainted t A U τ) :
    ((incBlocks A T).card : ℝ) - τ ≤ ((incBlocks (cleanBlocks t A U) T).card : ℝ) ∧
      ((incBlocks (cleanBlocks t A U) T).card : ℝ) ≤ ((incBlocks A T).card : ℝ) := by
  classical
  rcases mem_sdiff.mp hT with ⟨hTU, hnot⟩
  have hle_τ : ((incBlocks (dirtyBlocks t A U) T).card : ℝ) ≤ τ := by
    by_contra hgt
    unfold tainted at hnot
    exact hnot (mem_filter.mpr ⟨hTU, lt_of_not_ge hgt⟩)
  have hpart : incBlocks (cleanBlocks t A U) T ∪ incBlocks (dirtyBlocks t A U) T =
      incBlocks A T := by
    ext B
    simp only [mem_union, incBlocks, dirtyBlocks, cleanBlocks, mem_filter]
    by_cases hBU : B.powersetCard t ⊆ U <;> by_cases hBA : B ∈ A <;> simp [hBU, hBA]
  have hdisj : Disjoint (incBlocks (cleanBlocks t A U) T) (incBlocks (dirtyBlocks t A U) T) := by
    rw [disjoint_left]
    intro B h₁ h₂
    exact (mem_sdiff.mp (mem_filter.mp h₂).1).2 (mem_filter.mp h₁).1
  have hadd : (incBlocks A T).card =
      (incBlocks (cleanBlocks t A U) T).card + (incBlocks (dirtyBlocks t A U) T).card := by
    rw [← hpart, card_union_of_disjoint hdisj]
  have hadd_real : ((incBlocks A T).card : ℝ) =
      ((incBlocks (cleanBlocks t A U) T).card : ℝ) +
        ((incBlocks (dirtyBlocks t A U) T).card : ℝ) := by exact_mod_cast hadd
  have hnn : (0 : ℝ) ≤ ((incBlocks (dirtyBlocks t A U) T).card : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

lemma touch_subset {v : ℕ} (t : ℕ) (A : Finset (Finset (Fin v))) (T B : Finset (Fin v)) :
    touch t A T B ⊆ A := by
  intro E hE
  rcases mem_biUnion.mp hE with ⟨T', _, hT'E⟩
  exact (mem_filter.mp hT'E).1

lemma card_touch_bounds {v k t : ℕ} (htk : t < k) (hkv : k ≤ v)
    {V U : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t) (hUV : U ⊆ V)
    {d_lo d_hi : ℝ}
    (hdeg : ∀ T' ∈ U,
      d_lo ≤ ((incBlocks (avail v k t V) T').card : ℝ) ∧
        ((incBlocks (avail v k t V) T').card : ℝ) ≤ d_hi)
    {T B : Finset (Fin v)} (hTU : T ∈ U)
    (hB : B ∈ incBlocks (cleanBlocks t (avail v k t V) U) T) :
    ((k.choose t - 1 : ℕ) : ℝ) * d_lo -
        ((k.choose t : ℝ) ^ 2) * ((v - t - 1).choose (k - t - 1) : ℝ) ≤
      ((touch t (avail v k t V) T B).card : ℝ) ∧
      ((touch t (avail v k t V) T B).card : ℝ) ≤ ((k.choose t - 1 : ℕ) : ℝ) * d_hi := by
  let A := avail v k t V
  rcases mem_filter.mp hB with ⟨hBclean, hTB⟩
  rcases mem_filter.mp hBclean with ⟨hBA, hBU⟩
  have hBk : B.card = k := card_of_mem_avail hBA
  have hTt : T.card = t := (mem_powersetCard.mp (hV (hUV hTU))).2
  let J := (B.powersetCard t).erase T
  have hTJ : T ∈ B.powersetCard t := mem_powersetCard.mpr ⟨hTB, hTt⟩
  have hJcard : J.card = k.choose t - 1 := by
    rw [card_erase_of_mem hTJ, card_powersetCard, hBk]
  have hJU : J ⊆ U := (erase_subset T _).trans hBU
  constructor
  · have hbonf := card_biUnion_ge_sum_sub_pairs J (fun T' => incBlocks A T')
    have hsum_lo : ((k.choose t - 1 : ℕ) : ℝ) * d_lo ≤
        ∑ T' ∈ J, ((incBlocks A T').card : ℝ) := by
      calc
        ((k.choose t - 1 : ℕ) : ℝ) * d_lo = ∑ _T' ∈ J, d_lo := by
          rw [sum_const, nsmul_eq_mul, hJcard]
        _ ≤ ∑ T' ∈ J, ((incBlocks A T').card : ℝ) :=
          sum_le_sum (fun T' hT' => (hdeg T' (hJU hT')).1)
    have hpairs_hi : (∑ T₁ ∈ J, ∑ T₂ ∈ J.erase T₁, ((incBlocks A T₁ ∩ incBlocks A T₂).card : ℝ)) ≤
        ((k.choose t : ℝ) ^ 2) * ((v - t - 1).choose (k - t - 1) : ℝ) := by
      set C0 : ℝ := ((v - t - 1).choose (k - t - 1) : ℝ)
      have hC0 : 0 ≤ C0 := Nat.cast_nonneg _
      have hpair : ∀ T₁ ∈ J, ∀ T₂ ∈ J.erase T₁,
          ((incBlocks A T₁ ∩ incBlocks A T₂).card : ℝ) ≤ C0 := by
        intro T₁ hT₁ T₂ hT₂
        have hne : T₂ ≠ T₁ := (mem_erase.mp hT₂).1
        have hT₁t : T₁.card = t := (mem_powersetCard.mp (hV (hUV (hJU hT₁)))).2
        have hT₂t : T₂.card = t :=
          (mem_powersetCard.mp (hV (hUV (hJU (mem_of_mem_erase hT₂))))).2
        exact Nat.cast_le.mpr (card_incBlocks_inter_le_C0 htk hkv
          (avail_subset_powersetCard v k t V) hT₁t hT₂t hne.symm)
      calc
        (∑ T₁ ∈ J, ∑ T₂ ∈ J.erase T₁, ((incBlocks A T₁ ∩ incBlocks A T₂).card : ℝ)) ≤
            ∑ T₁ ∈ J, ∑ _T₂ ∈ J.erase T₁, C0 :=
          sum_le_sum (fun T₁ hT₁ => sum_le_sum (fun T₂ hT₂ => hpair T₁ hT₁ T₂ hT₂))
        _ ≤ ∑ _T₁ ∈ J, (J.card : ℝ) * C0 := by
          refine sum_le_sum ?_
          intro T₁ _
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hC0
          exact Nat.cast_le.mpr (card_erase_le)
        _ = ((J.card : ℝ) ^ 2) * C0 := by
          rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ((k.choose t : ℝ) ^ 2) * C0 := by
          refine mul_le_mul_of_nonneg_right ?_ hC0
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
          rw [hJcard]
          exact Nat.cast_le.mpr (Nat.sub_le _ _)
    unfold touch
    linarith
  · unfold touch
    calc
      ((J.biUnion (fun T' => incBlocks A T')).card : ℝ) ≤
          ∑ T' ∈ J, ((incBlocks A T').card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _T' ∈ J, d_hi := sum_le_sum (fun T' hT' => (hdeg T' (hJU hT')).2)
      _ = ((k.choose t - 1 : ℕ) : ℝ) * d_hi := by
        rw [sum_const, nsmul_eq_mul, hJcard]

lemma card_touch_inter_le {v k t : ℕ} (htk : t < k) (hkv : k ≤ v)
    {A : Finset (Finset (Fin v))}
    (hA : A ⊆ (Finset.univ : Finset (Fin v)).powersetCard k)
    {T B₁ B₂ : Finset (Fin v)} (hTt : T.card = t) (hB₁ : B₁ ∈ A) (hB₂ : B₂ ∈ A)
    (hinter_eq : B₁ ∩ B₂ = T) :
    ((touch t A T B₁ ∩ touch t A T B₂).card : ℝ) ≤
      ((k.choose t : ℝ) ^ 2) * ((v - t - 1).choose (k - t - 1) : ℝ) := by
  classical
  let J₁ := (B₁.powersetCard t).erase T
  let J₂ := (B₂.powersetCard t).erase T
  have hsub : touch t A T B₁ ∩ touch t A T B₂ ⊆
      (J₁ ×ˢ J₂).biUnion (fun p => incBlocks A p.1 ∩ incBlocks A p.2) := by
    intro E hE
    rcases mem_inter.mp hE with ⟨h₁, h₂⟩
    rcases mem_biUnion.mp h₁ with ⟨T₁, hT₁, hET₁⟩
    rcases mem_biUnion.mp h₂ with ⟨T₂, hT₂, hET₂⟩
    exact mem_biUnion.mpr ⟨(T₁, T₂), mem_product.mpr ⟨hT₁, hT₂⟩, mem_inter.mpr ⟨hET₁, hET₂⟩⟩
  have hJ₁card : J₁.card ≤ k.choose t := by
    refine card_erase_le.trans ?_
    rw [card_powersetCard, (mem_powersetCard.mp (hA hB₁)).2]
  have hJ₂card : J₂.card ≤ k.choose t := by
    refine card_erase_le.trans ?_
    rw [card_powersetCard, (mem_powersetCard.mp (hA hB₂)).2]
  have hpair : ∀ p ∈ J₁ ×ˢ J₂,
      (incBlocks A p.1 ∩ incBlocks A p.2).card ≤ (v - t - 1).choose (k - t - 1) := by
    rintro ⟨T₁, T₂⟩ hp
    rcases mem_product.mp hp with ⟨hT₁, hT₂⟩
    rcases mem_erase.mp hT₁ with ⟨hne₁, hT₁B₁⟩
    rcases mem_erase.mp hT₂ with ⟨_, hT₂B₂⟩
    rcases mem_powersetCard.mp hT₁B₁ with ⟨hsub₁, hcard₁⟩
    rcases mem_powersetCard.mp hT₂B₂ with ⟨hsub₂, hcard₂⟩
    have hne : T₁ ≠ T₂ := by
      intro heq
      have hsubT : T₁ ⊆ T := by
        rw [← hinter_eq]
        exact subset_inter hsub₁ (heq ▸ hsub₂)
      exact hne₁ (eq_of_subset_of_card_le hsubT (by omega))
    exact card_incBlocks_inter_le_C0 htk hkv hA hcard₁ hcard₂ hne
  have hnat : (touch t A T B₁ ∩ touch t A T B₂).card ≤
      k.choose t * k.choose t * (v - t - 1).choose (k - t - 1) := by
    calc
      (touch t A T B₁ ∩ touch t A T B₂).card ≤
          ((J₁ ×ˢ J₂).biUnion (fun p => incBlocks A p.1 ∩ incBlocks A p.2)).card :=
        card_le_card hsub
      _ ≤ ∑ p ∈ J₁ ×ˢ J₂, (incBlocks A p.1 ∩ incBlocks A p.2).card := card_biUnion_le
      _ ≤ ∑ _p ∈ J₁ ×ˢ J₂, (v - t - 1).choose (k - t - 1) := sum_le_sum hpair
      _ = (J₁.card * J₂.card) * (v - t - 1).choose (k - t - 1) := by
        rw [sum_const, card_product, smul_eq_mul]
      _ ≤ (k.choose t * k.choose t) * (v - t - 1).choose (k - t - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hJ₁card hJ₂card)
  calc
    ((touch t A T B₁ ∩ touch t A T B₂).card : ℝ) ≤
        ((k.choose t * k.choose t * (v - t - 1).choose (k - t - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    _ = ((k.choose t : ℝ) ^ 2) * ((v - t - 1).choose (k - t - 1) : ℝ) := by
      push_cast; ring

lemma card_badPairs_clean_le {v k t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (hkv : k ≤ v)
    {I : Finset (Finset (Fin v))}
    (hI : I ⊆ (Finset.univ : Finset (Fin v)).powersetCard k)
    {T : Finset (Fin v)} (hTt : T.card = t) (hTI : ∀ B ∈ I, T ⊆ B) :
    ((I ×ˢ I).filter (fun p => p.1 ∩ p.2 ≠ T)).card ≤
      I.card * (k - t) * (v - t - 1).choose (k - t - 1) := by
  classical
  have hTne : T.Nonempty := card_pos.mp (by omega)
  rcases hTne with ⟨y₀, hy₀⟩
  let B0 := (Finset.univ : Finset (Fin v)).powersetCard k
  let fib : Finset (Fin v) → Fin v → Finset (Finset (Fin v) × Finset (Fin v)) :=
    fun B₁ x => {B₁} ×ˢ (B0.filter (fun B₂ => T ⊆ B₂ ∧ insert x (T.erase y₀) ⊆ B₂))
  have hsub : (I ×ˢ I).filter (fun p => p.1 ∩ p.2 ≠ T) ⊆
      I.biUnion (fun B₁ => (B₁ \ T).biUnion (fun x => fib B₁ x)) := by
    rintro ⟨B₁, B₂⟩ hp
    rcases mem_filter.mp hp with ⟨hprod, hne⟩
    rcases mem_product.mp hprod with ⟨hB₁I, hB₂I⟩
    have hTB₁ : T ⊆ B₁ := hTI B₁ hB₁I
    have hTB₂ : T ⊆ B₂ := hTI B₂ hB₂I
    have hex : ∃ x ∈ B₁ \ T, x ∈ B₂ := by
      by_contra hno
      apply hne
      apply Subset.antisymm
      · intro z hz
        rcases mem_inter.mp hz with ⟨hz₁, hz₂⟩
        by_contra hzT
        exact hno ⟨z, mem_sdiff.mpr ⟨hz₁, hzT⟩, hz₂⟩
      · exact subset_inter hTB₁ hTB₂
    rcases hex with ⟨x, hx₁, hx₂⟩
    refine mem_biUnion.mpr ⟨B₁, hB₁I, mem_biUnion.mpr ⟨x, hx₁, ?_⟩⟩
    refine mem_product.mpr ⟨mem_singleton_self B₁, mem_filter.mpr ⟨hI hB₂I, hTB₂, ?_⟩⟩
    exact insert_subset_iff.mpr ⟨hx₂, (erase_subset y₀ T).trans hTB₂⟩
  have hfib_card : ∀ B₁ ∈ I, ∀ x ∈ B₁ \ T,
      (fib B₁ x).card ≤ (v - t - 1).choose (k - t - 1) := by
    intro B₁ _ x hx
    have hxT : x ∉ T := (mem_sdiff.mp hx).2
    have hxTe : x ∉ T.erase y₀ := fun h => hxT (mem_of_mem_erase h)
    let T' := insert x (T.erase y₀)
    have hT'card : T'.card = t := by
      rw [card_insert_of_notMem hxTe, card_erase_of_mem hy₀]
      omega
    have hTneT' : T ≠ T' := by
      intro heq
      exact hxT (heq.symm ▸ mem_insert_self x _)
    dsimp [fib]
    rw [card_product, card_singleton, one_mul]
    exact card_common_supersets_le v k t htk hkv T T' hTt hT'card hTneT'
  calc
    ((I ×ˢ I).filter (fun p => p.1 ∩ p.2 ≠ T)).card ≤
        (I.biUnion (fun B₁ => (B₁ \ T).biUnion (fun x => fib B₁ x))).card :=
      card_le_card hsub
    _ ≤ ∑ B₁ ∈ I, ((B₁ \ T).biUnion (fun x => fib B₁ x)).card := card_biUnion_le
    _ ≤ ∑ B₁ ∈ I, ∑ x ∈ B₁ \ T, (fib B₁ x).card :=
      sum_le_sum (fun _ _ => card_biUnion_le)
    _ ≤ ∑ B₁ ∈ I, ∑ _x ∈ B₁ \ T, (v - t - 1).choose (k - t - 1) :=
      sum_le_sum (fun B₁ hB₁ => sum_le_sum (fun x hx => hfib_card B₁ hB₁ x hx))
    _ = ∑ B₁ ∈ I, (k - t) * (v - t - 1).choose (k - t - 1) := by
      refine sum_congr rfl ?_
      intro B₁ hB₁
      have hBk : B₁.card = k := (mem_powersetCard.mp (hI hB₁)).2
      rw [sum_const, smul_eq_mul, card_sdiff, inter_eq_left.mpr (hTI B₁ hB₁), hBk, hTt]
    _ = I.card * (k - t) * (v - t - 1).choose (k - t - 1) := by
      rw [sum_const, smul_eq_mul, mul_assoc]

def sampledBlocks {v : ℕ} {A : Finset (Finset (Fin v))} (m : ℕ) (ω : Fin m → ↥A) :
    Finset (Finset (Fin v)) :=
  (Finset.univ : Finset (Fin m)).image (fun i => (ω i).1)

def surviveV {v : ℕ} (V : Finset (Finset (Fin v))) {A : Finset (Finset (Fin v))}
    (m : ℕ) (ω : Fin m → ↥A) : Finset (Finset (Fin v)) :=
  V.filter (fun T => ∀ i : Fin m, ¬ (T ⊆ (ω i).1))

lemma card_sampledBlocks_le {v : ℕ} {A : Finset (Finset (Fin v))} (m : ℕ) (ω : Fin m → ↥A) :
    (sampledBlocks m ω).card ≤ m := by
  calc
    (sampledBlocks m ω).card ≤ (Finset.univ : Finset (Fin m)).card := card_image_le
    _ = m := by simp

lemma sampledBlocks_subset {v : ℕ} {A : Finset (Finset (Fin v))} (m : ℕ) (ω : Fin m → ↥A) :
    sampledBlocks m ω ⊆ A := by
  intro B hB
  rcases mem_image.mp hB with ⟨i, _, rfl⟩
  exact (ω i).2

lemma surviveV_cov {v t : ℕ} {C V : Finset (Finset (Fin v))} {A : Finset (Finset (Fin v))}
    (hcov : ∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B)
    (m : ℕ) (ω : Fin m → ↥A) :
    ∀ T : Finset (Fin v), T.card = t → T ∉ surviveV V m ω →
      ∃ B ∈ C ∪ sampledBlocks m ω, T ⊆ B := by
  intro T hTt hnot
  by_cases hTV : T ∈ V
  · have hnotall : ¬ ∀ i : Fin m, ¬ (T ⊆ (ω i).1) :=
      fun hall => hnot (mem_filter.mpr ⟨hTV, hall⟩)
    rcases Classical.not_forall.mp hnotall with ⟨i, hi⟩
    exact ⟨(ω i).1, mem_union_right _ (mem_image_of_mem _ (mem_univ i)), not_not.mp hi⟩
  · rcases hcov T hTt hTV with ⟨B, hBC, hTB⟩
    exact ⟨B, mem_union_left _ hBC, hTB⟩

lemma card_inter_surviveV_eq_sum {v : ℕ} {V U A : Finset (Finset (Fin v))}
    (hUV : U ⊆ V) (m : ℕ) (ω : Fin m → ↥A) :
    ((U ∩ surviveV V m ω).card : ℝ) =
      ∑ T ∈ U, missInd m (subFinset A (incBlocks A T)) ω := by
  have heq : U ∩ surviveV V m ω = U.filter (fun T => ∀ i : Fin m, ω i ∉ subFinset A (incBlocks A T)) := by
    ext T
    simp only [mem_inter, surviveV, mem_filter, missInd_subFinset_iff, incBlocks]
    constructor
    · rintro ⟨hTU, _, hall⟩
      refine ⟨hTU, ?_⟩
      intro i hmem
      exact hall i hmem.2
    · rintro ⟨hTU, hall⟩
      refine ⟨hTU, hUV hTU, ?_⟩
      intro i hTB
      exact hall i ⟨(ω i).2, hTB⟩
  rw [heq, card_filter]
  push_cast
  refine sum_congr rfl ?_
  intro T _
  unfold missInd
  split_ifs <;> simp

lemma survive_incBlocks_bounds {v k t : ℕ} {V U : Finset (Finset (Fin v))}
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t) (hUV : U ⊆ V)
    {τ : ℝ} (m : ℕ) (ω : Fin m → ↥(avail v k t V))
    {T : Finset (Fin v)}
    (hTpure : T ∈ U \ tainted t (avail v k t V) U τ)
    (hTsurv : T ∈ surviveV V m ω) :
    (∑ B ∈ incBlocks (cleanBlocks t (avail v k t V) U) T,
        missInd m (subFinset (avail v k t V) (touch t (avail v k t V) T B)) ω) ≤
      ((incBlocks (avail v k t (surviveV V m ω)) T).card : ℝ) ∧
      ((incBlocks (avail v k t (surviveV V m ω)) T).card : ℝ) ≤
        (∑ B ∈ incBlocks (cleanBlocks t (avail v k t V) U) T,
          missInd m (subFinset (avail v k t V) (touch t (avail v k t V) T B)) ω) + τ := by
  classical
  let A := avail v k t V
  let V' := surviveV V m ω
  let A' := avail v k t V'
  have hA'sub : A' ⊆ A := by
    intro B hB
    rcases mem_filter.mp hB with ⟨hBk, hBV'⟩
    exact mem_filter.mpr ⟨hBk, hBV'.trans (filter_subset _ V)⟩
  have hTmiss : ∀ i : Fin m, ¬ (T ⊆ (ω i).1) := (mem_filter.mp hTsurv).2
  have hTU : T ∈ U := (mem_sdiff.mp hTpure).1
  have _hTt : T.card = t := (mem_powersetCard.mp (hV (hUV hTU))).2
  -- Characterize which clean blocks in `incBlocks (cleanBlocks t A U) T` survive in `A'`
  let I_clean := incBlocks (cleanBlocks t A U) T
  have hclean_iff : ∀ B ∈ I_clean,
      B ∈ incBlocks A' T ↔ ∀ i : Fin m, ω i ∉ subFinset A (touch t A T B) := by
    intro B hB
    rcases mem_filter.mp hB with ⟨hBclean, hTB⟩
    have hBA : B ∈ A := (mem_filter.mp hBclean).1
    have hBk : B ∈ (Finset.univ : Finset (Fin v)).powersetCard k := (mem_filter.mp hBA).1
    have hBV : B.powersetCard t ⊆ V := (mem_filter.mp hBA).2
    rw [missInd_subFinset_iff]
    change B ∈ incBlocks (avail v k t V') T ↔ ∀ i : Fin m, (ω i).1 ∉ touch t A T B
    simp only [incBlocks, avail, mem_filter]
    constructor
    · rintro ⟨⟨_, hBV'⟩, _⟩ i htouch
      unfold touch at htouch
      rcases mem_biUnion.mp htouch with ⟨T', hT'J, hT'ω⟩
      have hT'V' : T' ∈ V' := hBV' (mem_of_mem_erase hT'J)
      exact (mem_filter.mp hT'V').2 i (mem_filter.mp hT'ω).2
    · intro hno
      refine ⟨⟨hBk, ?_⟩, hTB⟩
      intro T' hT'B
      refine mem_filter.mpr ⟨hBV hT'B, ?_⟩
      intro i hT'ω
      by_cases heq : T' = T
      · exact hTmiss i (heq ▸ hT'ω)
      · apply hno i
        unfold touch
        exact mem_biUnion.mpr ⟨T', mem_erase.mpr ⟨heq, hT'B⟩,
          mem_filter.mpr ⟨(ω i).2, hT'ω⟩⟩
  have hsum_clean : (∑ B ∈ I_clean, missInd m (subFinset A (touch t A T B)) ω) =
      ((I_clean.filter (fun B => B ∈ incBlocks A' T)).card : ℝ) := by
    rw [card_filter]
    push_cast
    refine sum_congr rfl ?_
    intro B hB
    unfold missInd
    by_cases hmem : B ∈ incBlocks A' T
    · rw [if_pos ((hclean_iff B hB).mp hmem), if_pos hmem]
    · rw [if_neg (fun h => hmem ((hclean_iff B hB).mpr h)), if_neg hmem]
  rw [hsum_clean]
  have hsub_clean : I_clean.filter (fun B => B ∈ incBlocks A' T) ⊆ incBlocks A' T :=
    fun _ h => (mem_filter.mp h).2
  constructor
  · exact Nat.cast_le.mpr (card_le_card hsub_clean)
  · have hdirty_le : ((incBlocks (dirtyBlocks t A U) T).card : ℝ) ≤ τ := by
      rcases mem_sdiff.mp hTpure with ⟨_, hnot⟩
      by_contra hgt
      unfold tainted at hnot
      exact hnot (mem_filter.mpr ⟨hTU, lt_of_not_ge hgt⟩)
    have hsplit : incBlocks A' T ⊆
        I_clean.filter (fun B => B ∈ incBlocks A' T) ∪ incBlocks (dirtyBlocks t A U) T := by
      intro B hB
      have hTB : T ⊆ B := (mem_filter.mp hB).2
      have hBA : B ∈ A := hA'sub (mem_filter.mp hB).1
      by_cases hBU : B.powersetCard t ⊆ U
      · refine mem_union_left _ (mem_filter.mpr ⟨?_, hB⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hBA, hBU⟩, hTB⟩
      · refine mem_union_right _ (mem_filter.mpr ⟨?_, hTB⟩)
        exact mem_sdiff.mpr ⟨hBA, fun hc => hBU (mem_filter.mp hc).2⟩
    have hcard_le : (incBlocks A' T).card ≤
        (I_clean.filter (fun B => B ∈ incBlocks A' T)).card +
          (incBlocks (dirtyBlocks t A U) T).card :=
      (card_le_card hsplit).trans (card_union_le _ _)
    have hcast : ((incBlocks A' T).card : ℝ) ≤
        ((I_clean.filter (fun B => B ∈ incBlocks A' T)).card : ℝ) +
          ((incBlocks (dirtyBlocks t A U) T).card : ℝ) := by exact_mod_cast hcard_le
    linarith

/-! ### Layer 5B: Single Nibble Step (`nibble_step`) -/

lemma two_le_choose_of_lt {k t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) :
    2 ≤ k.choose t := by
  cases k with
  | zero => omega
  | succ k' =>
    cases t with
    | zero => omega
    | succ t' =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      have h1 : 1 ≤ k'.choose t' := Nat.choose_pos (by omega)
      have h2 : 1 ≤ k'.choose (t' + 1) := Nat.choose_pos (by omega)
      omega

lemma self_le_choose {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    n ≤ n.choose m := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    by_cases hm_eq1 : m = 1
    · subst hm_eq1; simp
    · by_cases hm_eqn : m = n
      · subst hm_eqn; simp [Nat.choose_succ_self_right]
      · cases m with
        | zero => omega
        | succ m' =>
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
          have hpos : 1 ≤ n.choose m' := Nat.choose_pos (by omega)
          have hrec : n ≤ n.choose (m' + 1) := ih (by omega) (by omega)
          omega

lemma bounds_of_sq_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    -y ≤ x ∧ x ≤ y := by
  constructor <;> nlinarith

lemma surv_prob_upper {ε δ D M : ℝ} {m d : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hD : 0 < D) (hM : 0 < M)
    (hm_lo : ε / D ≤ (m : ℝ) / M)
    (hd_lo : (1 - δ) * D ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ M) :
    (1 - (d : ℝ) / M) ^ m ≤ (1 + 2 * ε * δ) * Real.exp (-ε) := by
  have hx0 : 0 ≤ (d : ℝ) / M := div_nonneg (Nat.cast_nonneg d) hM.le
  have hx1 : (d : ℝ) / M ≤ 1 := (div_le_one hM).mpr hd_hi
  have hmx : ε * (1 - δ) ≤ (m : ℝ) * ((d : ℝ) / M) := by
    have h1 : (m : ℝ) * ((d : ℝ) / M) = ((m : ℝ) / M) * (d : ℝ) := by ring
    rw [h1]
    have hDcancel : ε / D * D = ε := div_mul_cancel₀ ε hD.ne'
    have h2 : ε * (1 - δ) = (ε / D) * ((1 - δ) * D) := by
      linear_combination - (1 - δ) * hDcancel
    rw [h2]
    exact mul_le_mul hm_lo hd_lo (mul_nonneg (by linarith) hD.le) ((div_pos hε0 hD).le.trans hm_lo)
  calc
    (1 - (d : ℝ) / M) ^ m ≤ Real.exp (-(m : ℝ) * ((d : ℝ) / M)) :=
      pow_one_sub_le_exp hx0 hx1 m
    _ ≤ Real.exp (-ε + ε * δ) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ = Real.exp (-ε) * Real.exp (ε * δ) := Real.exp_add (-ε) (ε * δ)
    _ ≤ Real.exp (-ε) * (1 + 2 * (ε * δ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hεδ : ε * δ ≤ (1 / 16) * (1 / 4) := mul_le_mul hε1 hδ1 hδ0 (by norm_num)
      exact exp_le_one_add_two_mul (mul_nonneg hε0.le hδ0) (by linarith)
    _ = (1 + 2 * ε * δ) * Real.exp (-ε) := by ring

lemma touch_prob_bounds {r m s_card : ℕ} {ε δ σ D M C0 : ℝ}
    (hr : 2 ≤ r)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (16 * (r : ℝ)))
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 16)
    (hD : 0 < D) (hM : 0 < M) (hC0 : 0 ≤ C0)
    (hm_lo : ε / D ≤ (m : ℝ) / M)
    (hm_hi : (m : ℝ) / M ≤ ε / D + 1 / M)
    (hDM : D / M ≤ σ / (1024 * (r : ℝ) ^ 2))
    (h1M : 1 / M ≤ ε / D)
    (hCD : C0 / D ≤ σ / (512 * (r : ℝ) ^ 2))
    (hs_lo : ((r - 1 : ℕ) : ℝ) * ((1 - δ) * D) - (r : ℝ) ^ 2 * C0 ≤ (s_card : ℝ))
    (hs_hi : (s_card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * ((1 + δ) * D)) :
    (Real.exp (-ε)) ^ (r - 1) * (1 - δ / 8 - σ / 16) ≤ (1 - (s_card : ℝ) / M) ^ m ∧
      (1 - (s_card : ℝ) / M) ^ m ≤ (Real.exp (-ε)) ^ (r - 1) * (1 + δ / 8 + σ / 16) := by
  have hr_pos : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr1_nonneg : 0 ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by linarith
  have hεr : ε * (r : ℝ) ≤ 1 / 16 := by
    have hpos : (0 : ℝ) < 16 * (r : ℝ) := by linarith
    have := (le_div_iff₀ hpos).mp hε1
    linarith
  have hεr1 : ε * ((r - 1 : ℕ) : ℝ) ≤ 1 / 16 := by
    have := mul_le_mul_of_nonneg_left hr1_le hε0.le
    linarith
  have hε_le32 : ε ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left hr_pos hε0.le
    linarith
  have hDM_r2 : (r : ℝ) ^ 2 * (D / M) ≤ σ / 1024 := by
    have hpos : (0 : ℝ) < 1024 * (r : ℝ) ^ 2 := by positivity
    have := (le_div_iff₀ hpos).mp hDM
    linarith
  have hCD_r2 : (r : ℝ) ^ 2 * (C0 / D) ≤ σ / 512 := by
    have hpos : (0 : ℝ) < 512 * (r : ℝ) ^ 2 := by positivity
    have := (le_div_iff₀ hpos).mp hCD
    linarith
  have hDM_r : (r : ℝ) * (D / M) ≤ σ / 1024 := by
    have hr_le_r2 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : 1 * (r : ℝ) ≤ (r : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith [show (r : ℝ) * (r : ℝ) = (r : ℝ) ^ 2 by ring]
    have := mul_le_mul_of_nonneg_right hr_le_r2 (div_nonneg hD.le hM.le)
    linarith
  let x : ℝ := (s_card : ℝ) / M
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hM.le
  have hs2 : (s_card : ℝ) ≤ 2 * (r : ℝ) * D := by
    have h1 : (1 + δ) * D ≤ 2 * D := mul_le_mul_of_nonneg_right (by linarith) hD.le
    have h2 : ((r - 1 : ℕ) : ℝ) * ((1 + δ) * D) ≤ (r : ℝ) * (2 * D) :=
      mul_le_mul hr1_le h1 (by positivity) (by linarith)
    linarith
  have hx_bound : x ≤ 2 * (r : ℝ) * (D / M) := by
    dsimp [x]
    calc
      (s_card : ℝ) / M ≤ (2 * (r : ℝ) * D) / M := div_le_div_of_nonneg_right hs2 hM.le
      _ = 2 * (r : ℝ) * (D / M) := by ring
  have hx_half : x ≤ 1 / 2 := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hqpow : (Real.exp (-ε)) ^ (r - 1) = Real.exp (-ε * ((r - 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hD_ne : D ≠ 0 := hD.ne'
  have hM_ne : M ≠ 0 := hM.ne'
  constructor
  · -- Lower bound on `(1 - x)^m`
    have hmM_le : (m : ℝ) / M ≤ 2 / D := by
      have h1 : ε / D ≤ 1 / D := div_le_div_of_nonneg_right (by linarith) hD.le
      have h2 : 1 / D + 1 / D = 2 / D := by ring
      linarith
    have hmx_hi : (m : ℝ) * x ≤
        ε * ((r - 1 : ℕ) : ℝ) + ε * ((r - 1 : ℕ) : ℝ) * δ +
          ((r - 1 : ℕ) : ℝ) * (1 + δ) * (D / M) := by
      have hid : (m : ℝ) * x = ((m : ℝ) / M) * (s_card : ℝ) := by dsimp [x]; ring
      rw [hid]
      have h1 : ((m : ℝ) / M) * (s_card : ℝ) ≤
          (ε / D + 1 / M) * (((r - 1 : ℕ) : ℝ) * ((1 + δ) * D)) :=
        mul_le_mul hm_hi hs_hi (Nat.cast_nonneg _) (by positivity)
      have hcD : ε / D * D = ε := div_mul_cancel₀ ε hD_ne
      have h2 : (ε / D + 1 / M) * (((r - 1 : ℕ) : ℝ) * ((1 + δ) * D)) =
          ε * ((r - 1 : ℕ) : ℝ) + ε * ((r - 1 : ℕ) : ℝ) * δ +
            ((r - 1 : ℕ) : ℝ) * (1 + δ) * (D / M) := by
        linear_combination ((r - 1 : ℕ) : ℝ) * (1 + δ) * hcD
      linarith
    have hmx2_hi : 2 * (m : ℝ) * x ^ 2 ≤ 16 * (r : ℝ) ^ 2 * (D / M) := by
      have hcM : (m : ℝ) / M * M = (m : ℝ) := div_mul_cancel₀ (m : ℝ) hM_ne
      have hid : 2 * (m : ℝ) * x ^ 2 = (2 * ((m : ℝ) / M) * M) * x ^ 2 := by
        linear_combination - 2 * x ^ 2 * hcM
      have hx2 : x ^ 2 ≤ (2 * (r : ℝ) * (D / M)) ^ 2 :=
        pow_le_pow_left₀ hx0 hx_bound 2
      have hB : 2 * ((m : ℝ) / M) * M ≤ 2 * (2 / D) * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM.le
      have h1 : (2 * ((m : ℝ) / M) * M) * x ^ 2 ≤
          (2 * (2 / D) * M) * (2 * (r : ℝ) * (D / M)) ^ 2 :=
        mul_le_mul hB hx2 (sq_nonneg x) (by positivity)
      have h3 : 1 / D * D = 1 := one_div_mul_cancel hD_ne
      have h4 : M * (D / M) = D := mul_div_cancel₀ D hM_ne
      have h2 : (2 * (2 / D) * M) * (2 * (r : ℝ) * (D / M)) ^ 2 =
          16 * (r : ℝ) ^ 2 * (D / M) := by
        calc
          (2 * (2 / D) * M) * (2 * (r : ℝ) * (D / M)) ^ 2 =
              16 * (r : ℝ) ^ 2 * (1 / D * (M * (D / M))) * (D / M) := by ring
          _ = 16 * (r : ℝ) ^ 2 * (1 / D * D) * (D / M) := by rw [h4]
          _ = 16 * (r : ℝ) ^ 2 * 1 * (D / M) := by rw [h3]
          _ = 16 * (r : ℝ) ^ 2 * (D / M) := by ring
      linarith
    let Δ₂ : ℝ := δ / 8 + σ / 16
    have hsum_le : (m : ℝ) * x + 2 * (m : ℝ) * x ^ 2 ≤ ε * ((r - 1 : ℕ) : ℝ) + Δ₂ := by
      have ht1 : ε * ((r - 1 : ℕ) : ℝ) * δ ≤ (1 / 16) * δ :=
        mul_le_mul_of_nonneg_right hεr1 hδ0
      have h1d : (1 + δ) * (D / M) ≤ 2 * (D / M) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hD.le hM.le)
      have ht2 : ((r - 1 : ℕ) : ℝ) * ((1 + δ) * (D / M)) ≤ (r : ℝ) * (2 * (D / M)) :=
        mul_le_mul hr1_le h1d (by positivity) (by linarith)
      dsimp [Δ₂]
      linarith
    calc
      (Real.exp (-ε)) ^ (r - 1) * (1 - δ / 8 - σ / 16) =
          Real.exp (-ε * ((r - 1 : ℕ) : ℝ)) * (1 - Δ₂) := by
        rw [hqpow]; dsimp [Δ₂]; ring
      _ ≤ Real.exp (-ε * ((r - 1 : ℕ) : ℝ)) * Real.exp (-Δ₂) :=
        mul_le_mul_of_nonneg_left (one_sub_le_exp_neg Δ₂) (Real.exp_pos _).le
      _ = Real.exp (-ε * ((r - 1 : ℕ) : ℝ) - Δ₂) := by
        rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(m : ℝ) * x - 2 * (m : ℝ) * x ^ 2) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ (1 - x) ^ m := exp_le_pow_one_sub hx0 hx_half m
  · -- Upper bound on `(1 - x)^m`
    have hr2C_D : (r : ℝ) ^ 2 * C0 ≤ (σ / 512) * D := by
      have h1 := mul_le_mul_of_nonneg_right hCD_r2 hD.le
      have hcC : C0 / D * D = C0 := div_mul_cancel₀ C0 hD_ne
      have h2 : (r : ℝ) ^ 2 * (C0 / D) * D = (r : ℝ) ^ 2 * C0 := by
        linear_combination (r : ℝ) ^ 2 * hcC
      rw [h2] at h1
      exact h1
    have hlhs_pos : 0 ≤ ((r - 1 : ℕ) : ℝ) * ((1 - δ) * D) - (r : ℝ) ^ 2 * C0 := by
      have hd15 : (15 / 16) * D ≤ (1 - δ) * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD.le
      have h1 : 1 * ((15 / 16) * D) ≤ ((r - 1 : ℕ) : ℝ) * ((1 - δ) * D) :=
        mul_le_mul (by linarith) hd15 (by positivity) hr1_nonneg
      have hσD : (σ / 512) * D ≤ (1 / 512) * D :=
        mul_le_mul_of_nonneg_right (by linarith) hD.le
      linarith
    have hmx_lo : ε * ((r - 1 : ℕ) : ℝ) - (ε * ((r - 1 : ℕ) : ℝ) * δ + ε * (r : ℝ) ^ 2 * (C0 / D)) ≤
        (m : ℝ) * x := by
      have hid : (m : ℝ) * x = ((m : ℝ) / M) * (s_card : ℝ) := by dsimp [x]; ring
      rw [hid]
      have h1 : (ε / D) * (((r - 1 : ℕ) : ℝ) * ((1 - δ) * D) - (r : ℝ) ^ 2 * C0) ≤
          ((m : ℝ) / M) * (s_card : ℝ) :=
        mul_le_mul hm_lo hs_lo hlhs_pos ((div_pos hε0 hD).le.trans hm_lo)
      have hcD : ε / D * D = ε := div_mul_cancel₀ ε hD_ne
      have h2 : (ε / D) * (((r - 1 : ℕ) : ℝ) * ((1 - δ) * D) - (r : ℝ) ^ 2 * C0) =
          ε * ((r - 1 : ℕ) : ℝ) - (ε * ((r - 1 : ℕ) : ℝ) * δ + ε * (r : ℝ) ^ 2 * (C0 / D)) := by
        linear_combination ((r - 1 : ℕ) : ℝ) * (1 - δ) * hcD
      linarith
    let Δ₁ : ℝ := ε * ((r - 1 : ℕ) : ℝ) * δ + ε * (r : ℝ) ^ 2 * (C0 / D)
    have hΔ₁0 : 0 ≤ Δ₁ := by positivity
    have h2Δ₁ : 2 * Δ₁ ≤ δ / 8 + σ / 16 := by
      have hp1 : ε * ((r - 1 : ℕ) : ℝ) * δ ≤ (1 / 16) * δ :=
        mul_le_mul_of_nonneg_right hεr1 hδ0
      have hp2 : ε * ((r : ℝ) ^ 2 * (C0 / D)) ≤ (1 / 32) * (σ / 512) :=
        mul_le_mul hε_le32 hCD_r2 (by positivity) (by norm_num)
      dsimp [Δ₁]
      linarith
    have hΔ₁_half : Δ₁ ≤ 1 / 2 := by linarith
    calc
      (1 - x) ^ m ≤ Real.exp (-(m : ℝ) * x) := pow_one_sub_le_exp hx0 hx1 m
      _ ≤ Real.exp (-ε * ((r - 1 : ℕ) : ℝ) + Δ₁) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ = Real.exp (-ε * ((r - 1 : ℕ) : ℝ)) * Real.exp Δ₁ := Real.exp_add _ _
      _ ≤ Real.exp (-ε * ((r - 1 : ℕ) : ℝ)) * (1 + 2 * Δ₁) :=
        mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul hΔ₁0 hΔ₁_half) (Real.exp_pos _).le
      _ ≤ (Real.exp (-ε)) ^ (r - 1) * (1 + δ / 8 + σ / 16) := by
        rw [hqpow]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

lemma nibble_step {v k t : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (hkv : k ≤ v)
    {ε Q_min q_pow Q_D σ ζ D δ β γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (16 * (k.choose t : ℝ)))
    (hQmin : 0 < Q_min) (hQq : Q_min ≤ q_pow) (_hqpow1 : q_pow ≤ 1)
    (hQD : 0 < Q_D) (_hQD1 : Q_D ≤ 1)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ ε / 4)
    (hζ0 : 0 < ζ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ ε / 4)
    (hβ0 : 0 ≤ β) (_hγ1 : 1 ≤ γ) (_hγ2 : γ ≤ 2)
    (hD_lo : Q_D * ((v - t).choose (k - t) : ℝ) ≤ D)
    (_hD_hi : D ≤ ((v - t).choose (k - t) : ℝ))
    (C V U : Finset (Finset (Fin v)))
    (hC : ∀ B ∈ C, B.card = k)
    (hV : V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t)
    (hUV : U ⊆ V)
    (hcov : ∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B)
    (hU_hi : (U.card : ℝ) ≤ γ * q_pow * (v.choose t : ℝ))
    (hZ_hi : ((V \ U).card : ℝ) ≤ β * (v.choose t : ℝ))
    (hdeg : ∀ T ∈ U,
      (1 - δ) * D ≤ ((incBlocks (avail v k t V) T).card : ℝ) ∧
        ((incBlocks (avail v k t V) T).card : ℝ) ≤ (1 + δ) * D)
    (hU_lo : Q_min * (v.choose t : ℝ) ≤ (U.card : ℝ))
    (hLarge1 : 2 * (k.choose t : ℝ) / (Q_min * (v.choose t : ℝ)) ≤
      min (σ / (1024 * (k.choose t : ℝ) ^ 2)) ε)
    (hLarge2 : (v.choose t : ℝ) +
        (v.choose t : ℝ) ^ 2 * (2 * ((v - t - 1).choose (k - t - 1) : ℝ) / D) ≤
      ((σ / 2) * Real.exp (-ε) * q_pow * (v.choose t : ℝ)) ^ 2 / 3)
    (hLarge3 : ((v - t - 1).choose (k - t - 1) : ℝ) / D ≤ σ / (512 * (k.choose t : ℝ) ^ 2) ∧
      (2 * ((k - t : ℕ) : ℝ) + 8 * (k.choose t : ℝ) ^ 2) * D *
          ((v - t - 1).choose (k - t - 1) : ℝ) ≤
        ζ * ((σ * (Real.exp (-ε)) ^ (k.choose t - 1) / 16) *
          ((Real.exp (-ε)) ^ (k.choose t - 1) * D)) ^ 2 / 3) :
    ∃ C' V' U' : Finset (Finset (Fin v)),
      (∀ B ∈ C', B.card = k) ∧
      V' ⊆ (Finset.univ : Finset (Fin v)).powersetCard t ∧
      U' ⊆ V' ∧
      (∀ T : Finset (Fin v), T.card = t → T ∉ V' → ∃ B ∈ C', T ⊆ B) ∧
      (C'.card : ℝ) ≤ (C.card : ℝ) +
        (ε / (k.choose t : ℝ)) *
          ((1 + δ) * γ * q_pow * (v.choose t : ℝ) + β * (v.choose t : ℝ) / Q_D) + 1 ∧
      (U'.card : ℝ) ≤ ((1 + 2 * ε * δ) * γ + σ) * (Real.exp (-ε) * q_pow) * (v.choose t : ℝ) ∧
      ((V' \ U').card : ℝ) ≤
        ((1 + (k.choose t : ℝ) / ((σ * (Real.exp (-ε)) ^ (k.choose t - 1) / 16) * Q_D)) * β + ζ) *
          (v.choose t : ℝ) ∧
      (∀ T ∈ U',
        (1 - (3 * δ + σ)) * ((Real.exp (-ε)) ^ (k.choose t - 1) * D) ≤
          ((incBlocks (avail v k t V') T).card : ℝ) ∧
        ((incBlocks (avail v k t V') T).card : ℝ) ≤
          (1 + (3 * δ + σ)) * ((Real.exp (-ε)) ^ (k.choose t - 1) * D)) := by
  classical
  let r : ℕ := k.choose t
  have hr2 : 2 ≤ r := two_le_choose_of_lt ht1 htk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  let N0 : ℝ := (v.choose t : ℝ)
  let D0 : ℝ := ((v - t).choose (k - t) : ℝ)
  let C0 : ℝ := ((v - t - 1).choose (k - t - 1) : ℝ)
  have hN0_pos : 0 < N0 := Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hkv))
  have hD0_pos : 0 < D0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC0_nonneg : 0 ≤ C0 := Nat.cast_nonneg _
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hQD hD0_pos) hD_lo
  have hε_small : ε ≤ 1 / 32 := by
    have hpos : (0 : ℝ) < 16 * (r : ℝ) := by linarith
    have h1 := (le_div_iff₀ hpos).mp hε1
    have h2 := mul_le_mul_of_nonneg_left hr2_real hε0.le
    linarith
  have hδ_small : δ ≤ 1 / 128 := by linarith
  have hσ_small : σ ≤ 1 / 128 := by linarith
  let q : ℝ := Real.exp (-ε)
  have hq_pos : 0 < q := Real.exp_pos _
  let D' : ℝ := q ^ (r - 1) * D
  have hD'_pos : 0 < D' := mul_pos (pow_pos hq_pos _) hD_pos
  let θ : ℝ := σ * q ^ (r - 1) / 16
  have hθ_pos : 0 < θ := by positivity
  -- Bounds on `A := avail v k t V` and `M := (A.card : ℝ)`
  let A := avail v k t V
  let M : ℝ := (A.card : ℝ)
  have hrM_eq : (r : ℝ) * M = ∑ T ∈ V, ((incBlocks A T).card : ℝ) := by
    dsimp [r, M, A]
    exact_mod_cast (sum_card_incBlocks_avail v k t hV).symm
  have hrM_lo : (1 / 2) * Q_min * N0 * D ≤ (r : ℝ) * M := by
    rw [hrM_eq]
    have hsub_sum : ∑ T ∈ U, ((incBlocks A T).card : ℝ) ≤
        ∑ T ∈ V, ((incBlocks A T).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hUV (fun _ _ _ => Nat.cast_nonneg _)
    have hU_sum : (U.card : ℝ) * ((1 - δ) * D) ≤ ∑ T ∈ U, ((incBlocks A T).card : ℝ) := by
      calc
        (U.card : ℝ) * ((1 - δ) * D) = ∑ _T ∈ U, ((1 - δ) * D) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ U, ((incBlocks A T).card : ℝ) :=
          sum_le_sum (fun T hTU => (hdeg T hTU).1)
    have h1 : (1 / 2) * D ≤ (1 - δ) * D :=
      mul_le_mul_of_nonneg_right (by linarith) hD_pos.le
    have h2 : (Q_min * N0) * ((1 / 2) * D) ≤ (U.card : ℝ) * ((1 - δ) * D) :=
      mul_le_mul hU_lo h1 (by positivity) (Nat.cast_nonneg _)
    linarith
  have hM_pos : 0 < M := by
    have hpos : 0 < (1 / 2) * Q_min * N0 * D := by positivity
    have hrM_pos : 0 < (r : ℝ) * M := lt_of_lt_of_le hpos hrM_lo
    exact pos_of_mul_pos_right hrM_pos hr_pos.le
  have hA_pos : 0 < A.card := Nat.cast_pos.mp hM_pos
  have : Nonempty ↥A := (Finset.card_pos.mp hA_pos).to_subtype
  have hcard_coe : (Fintype.card ↥A : ℝ) = M := by
    rw [Fintype.card_coe]
  have hDM_le : D / M ≤ 2 * (r : ℝ) / (Q_min * N0) := by
    rw [div_le_div_iff₀ hM_pos (mul_pos hQmin hN0_pos)]
    linarith
  have hDM_σ : D / M ≤ σ / (1024 * (r : ℝ) ^ 2) :=
    hDM_le.trans ((le_min_iff.mp hLarge1).1)
  have hDM_ε : D / M ≤ ε :=
    hDM_le.trans ((le_min_iff.mp hLarge1).2)
  have h1M : 1 / M ≤ ε / D := by
    rw [div_le_div_iff₀ hM_pos hD_pos, one_mul]
    exact (div_le_iff₀ hM_pos).mp hDM_ε
  have hrM_hi : (r : ℝ) * M ≤ (1 + δ) * γ * q_pow * N0 * D + β * N0 * D0 := by
    rw [hrM_eq]
    have hpart : U ∪ (V \ U) = V := union_sdiff_of_subset hUV
    have hdisj : Disjoint U (V \ U) := disjoint_sdiff_self_right
    rw [← hpart, sum_union hdisj]
    have hsumU : ∑ T ∈ U, ((incBlocks A T).card : ℝ) ≤ (U.card : ℝ) * ((1 + δ) * D) := by
      calc
        ∑ T ∈ U, ((incBlocks A T).card : ℝ) ≤ ∑ _T ∈ U, ((1 + δ) * D) :=
          sum_le_sum (fun T hTU => (hdeg T hTU).2)
        _ = (U.card : ℝ) * ((1 + δ) * D) := by rw [sum_const, nsmul_eq_mul]
    have hsumZ : ∑ Z ∈ V \ U, ((incBlocks A Z).card : ℝ) ≤ ((V \ U).card : ℝ) * D0 := by
      calc
        ∑ Z ∈ V \ U, ((incBlocks A Z).card : ℝ) ≤ ∑ _Z ∈ V \ U, D0 := by
          refine sum_le_sum ?_
          intro Z hZ
          have hZt : Z.card = t := (mem_powersetCard.mp (hV (mem_sdiff.mp hZ).1)).2
          exact Nat.cast_le.mpr (card_incBlocks_le_D0 htk.le (avail_subset_powersetCard v k t V) hZt)
        _ = ((V \ U).card : ℝ) * D0 := by rw [sum_const, nsmul_eq_mul]
    have hU_mul : (U.card : ℝ) * ((1 + δ) * D) ≤ (γ * q_pow * N0) * ((1 + δ) * D) :=
      mul_le_mul_of_nonneg_right hU_hi (by positivity)
    have hZ_mul : ((V \ U).card : ℝ) * D0 ≤ (β * N0) * D0 :=
      mul_le_mul_of_nonneg_right hZ_hi hD0_pos.le
    linarith
  have hMD_hi : M / D ≤ (1 / (r : ℝ)) * ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D) := by
    have hD0_D : D0 / D ≤ 1 / Q_D := by
      rw [div_le_div_iff₀ hD_pos hQD, one_mul, mul_comm]
      exact hD_lo
    have h1 : (r : ℝ) * (M / D) ≤ (1 + δ) * γ * q_pow * N0 + β * N0 / Q_D := by
      have hdiv := div_le_div_of_nonneg_right hrM_hi hD_pos.le
      have hl : ((r : ℝ) * M) / D = (r : ℝ) * (M / D) := by ring
      have hr_eq : ((1 + δ) * γ * q_pow * N0 * D + β * N0 * D0) / D =
          (1 + δ) * γ * q_pow * N0 * (D / D) + (β * N0) * (D0 / D) := by ring
      rw [hl, hr_eq, div_self hD_pos.ne', mul_one] at hdiv
      have hZ_term : (β * N0) * (D0 / D) ≤ (β * N0) * (1 / Q_D) :=
        mul_le_mul_of_nonneg_left hD0_D (mul_nonneg hβ0 hN0_pos.le)
      have hZ_eq : (β * N0) * (1 / Q_D) = β * N0 / Q_D := by ring
      linarith
    have h2 := div_le_div_of_nonneg_right h1 hr_pos.le
    have hl2 : ((r : ℝ) * (M / D)) / (r : ℝ) = M / D := mul_div_cancel_left₀ _ hr_pos.ne'
    rw [hl2] at h2
    linarith [show ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D) / (r : ℝ) =
      (1 / (r : ℝ)) * ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D) by ring]
  -- Choose `m := ⌊ε * M / D⌋₊ + 1`
  let m : ℕ := Nat.floor (ε * M / D) + 1
  have hm_real_lo : ε * M / D ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hm_real_hi : (m : ℝ) ≤ ε * M / D + 1 := by
    dsimp [m]
    push_cast
    linarith [Nat.floor_le (show 0 ≤ ε * M / D by positivity)]
  have hm_lo : ε / D ≤ (m : ℝ) / M := by
    have := div_le_div_of_nonneg_right hm_real_lo hM_pos.le
    have hl : (ε * M / D) / M = (ε / D) * (M / M) := by ring
    rw [hl, div_self hM_pos.ne', mul_one] at this
    exact this
  have hm_hi : (m : ℝ) / M ≤ ε / D + 1 / M := by
    have := div_le_div_of_nonneg_right hm_real_hi hM_pos.le
    have hl : (ε * M / D + 1) / M = (ε / D) * (M / M) + 1 / M := by ring
    rw [hl, div_self hM_pos.ne', mul_one] at this
    exact this
  have hmM_le2 : (m : ℝ) / M ≤ 2 / D := by
    have : ε / D + ε / D ≤ 2 / D := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hD_pos.le
    linarith
  -- Variance functional 1: `A_fn` for surviving vertices in `U`
  let S_surv : Finset (Fin v) → Finset ↥A := fun T => subFinset A (incBlocks A T)
  let μ_surv : ℝ := ∑ T ∈ U, (1 - ((S_surv T).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m
  let A_fn : (Fin m → ↥A) → ℝ := fun ω =>
    (((U ∩ surviveV V m ω).card : ℝ) - μ_surv) ^ 2
  have hμ_surv_hi : μ_surv ≤ (1 + 2 * ε * δ) * q * (U.card : ℝ) := by
    dsimp [μ_surv]
    calc
      ∑ T ∈ U, (1 - ((S_surv T).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m ≤
          ∑ _T ∈ U, (1 + 2 * ε * δ) * q := by
        refine sum_le_sum ?_
        intro T hTU
        have hScard : (S_surv T).card = (incBlocks A T).card :=
          card_subFinset_of_subset (incBlocks_subset A T)
        rw [hScard, hcard_coe]
        exact surv_prob_upper hε0 (by linarith) hδ0 (by linarith) hD_pos hM_pos hm_lo
          (hdeg T hTU).1 (Nat.cast_le.mpr (card_le_card (incBlocks_subset A T)))
      _ = (1 + 2 * ε * δ) * q * (U.card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring
  let a_bound : ℝ := ((σ / 2) * q * q_pow * N0) ^ 2
  have ha_pos : 0 < a_bound := by
    dsimp [a_bound]
    have hqpow_pos : 0 < q_pow := lt_of_lt_of_le hQmin hQq
    positivity
  have hU_le_N0 : (U.card : ℝ) ≤ N0 := by
    have hsub : U ⊆ (Finset.univ : Finset (Fin v)).powersetCard t := hUV.trans hV
    have hle := card_le_card hsub
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hle
    exact Nat.cast_le.mpr hle
  have hA_avg : tupleAvg (↥A) m A_fn ≤ a_bound / 3 := by
    have hA_eq : A_fn = fun ω =>
        ((∑ T ∈ U, missInd m (S_surv T) ω) -
          ∑ T ∈ U, (1 - ((S_surv T).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m) ^ 2 := by
      ext ω
      dsimp [A_fn, μ_surv, S_surv]
      rw [card_inter_surviveV_eq_sum hUV m ω]
    rw [hA_eq]
    let Bad_U := U.image (fun T => (T, T))
    have hvar := var_sum_missInd_le (↥A) m U S_surv Bad_U C0 hC0_nonneg ?_
    · refine hvar.trans ?_
      rw [hcard_coe]
      have hBad_card : (Bad_U.card : ℝ) ≤ N0 :=
        (Nat.cast_le.mpr card_image_le).trans hU_le_N0
      have hterm2 : (U.card : ℝ) ^ 2 * ((m : ℝ) * C0 / M) ≤ N0 ^ 2 * (2 * C0 / D) := by
        have h1 : (m : ℝ) * C0 / M = ((m : ℝ) / M) * C0 := by ring
        have h2 : ((m : ℝ) / M) * C0 ≤ (2 / D) * C0 :=
          mul_le_mul_of_nonneg_right hmM_le2 hC0_nonneg
        have h3 : (2 / D) * C0 = 2 * C0 / D := by ring
        have hU2 : (U.card : ℝ) ^ 2 ≤ N0 ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_N0 2
        exact mul_le_mul hU2 (by linarith) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0_nonneg) hM_pos.le)
          (sq_nonneg N0)
      dsimp [a_bound]
      linarith
    · intro T₁ hT₁ T₂ hT₂ hnot
      have hne : T₁ ≠ T₂ := by
        intro heq
        exact hnot (heq ▸ mem_image_of_mem _ hT₁)
      have hT₁t : T₁.card = t := (mem_powersetCard.mp (hV (hUV hT₁))).2
      have hT₂t : T₂.card = t := (mem_powersetCard.mp (hV (hUV hT₂))).2
      have hle1 : (S_surv T₁ ∩ S_surv T₂).card ≤ (incBlocks A T₁ ∩ incBlocks A T₂).card :=
        card_subFinset_inter_le A _ _
      have hle2 := card_incBlocks_inter_le_C0 htk hkv
        (avail_subset_powersetCard v k t V) hT₁t hT₂t hne
      exact Nat.cast_le.mpr (hle1.trans hle2)
  -- Variance functional 2: `B_fn` for clean degree of `T ∈ U_pure`
  let τ : ℝ := θ * D
  let U_pure := U \ tainted t A U τ
  let I_clean : Finset (Fin v) → Finset (Finset (Fin v)) :=
    fun T => incBlocks (cleanBlocks t A U) T
  let S_touch : Finset (Fin v) → Finset (Fin v) → Finset ↥A :=
    fun T B => subFinset A (touch t A T B)
  let Y_clean : Finset (Fin v) → (Fin m → ↥A) → ℝ :=
    fun T ω => ∑ B ∈ I_clean T, missInd m (S_touch T B) ω
  let μ_clean : Finset (Fin v) → ℝ :=
    fun T => ∑ B ∈ I_clean T, (1 - ((S_touch T B).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m
  let B_fn : (Fin m → ↥A) → ℝ :=
    fun ω => ∑ T ∈ U_pure, (Y_clean T ω - μ_clean T) ^ 2
  let b_bound : ℝ := ζ * (θ * D') ^ 2 * N0
  have hb_pos : 0 < b_bound := by dsimp [b_bound]; positivity
  have hB_avg : tupleAvg (↥A) m B_fn ≤ b_bound / 3 := by
    dsimp [B_fn]
    rw [tupleAvg_sum]
    have hT_var : ∀ T ∈ U_pure,
        tupleAvg (↥A) m (fun ω => (Y_clean T ω - μ_clean T) ^ 2) ≤
          ζ * (θ * D') ^ 2 / 3 := by
      intro T hTpure
      have hTU : T ∈ U := (mem_sdiff.mp hTpure).1
      have hTt : T.card = t := (mem_powersetCard.mp (hV (hUV hTU))).2
      let Bad_T := (I_clean T ×ˢ I_clean T).filter (fun p => p.1 ∩ p.2 ≠ T)
      have hvar := var_sum_missInd_le (↥A) m (I_clean T) (S_touch T) Bad_T
        ((r : ℝ) ^ 2 * C0) (by positivity) ?_
      · refine hvar.trans ?_
        rw [hcard_coe]
        have hI_le : ((I_clean T).card : ℝ) ≤ 2 * D := by
          have h1 := (card_incBlocks_clean_bounds t A U hTpure).2
          have h2 := (hdeg T hTU).2
          have h3 : (1 + δ) * D ≤ 2 * D := mul_le_mul_of_nonneg_right (by linarith) hD_pos.le
          linarith
        have hI_sub_B0 : I_clean T ⊆ (Finset.univ : Finset (Fin v)).powersetCard k := by
          intro B hB
          exact avail_subset_powersetCard v k t V (mem_filter.mp (mem_filter.mp hB).1).1
        have hBad_le : (Bad_T.card : ℝ) ≤ 2 * ((k - t : ℕ) : ℝ) * D * C0 := by
          have hnat := card_badPairs_clean_le ht1 htk hkv hI_sub_B0 hTt
            (fun B hB => (mem_filter.mp hB).2)
          have hcast : (Bad_T.card : ℝ) ≤ ((I_clean T).card : ℝ) * ((k - t : ℕ) : ℝ) * C0 := by
            dsimp [C0]
            exact_mod_cast hnat
          have hmul : ((I_clean T).card : ℝ) * (((k - t : ℕ) : ℝ) * C0) ≤
              (2 * D) * (((k - t : ℕ) : ℝ) * C0) :=
            mul_le_mul_of_nonneg_right hI_le (by positivity)
          linarith
        have hterm2 : ((I_clean T).card : ℝ) ^ 2 * ((m : ℝ) * ((r : ℝ) ^ 2 * C0) / M) ≤
            8 * (r : ℝ) ^ 2 * D * C0 := by
          have hI2 : ((I_clean T).card : ℝ) ^ 2 ≤ (2 * D) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hI_le 2
          have hm_part : (m : ℝ) * ((r : ℝ) ^ 2 * C0) / M ≤ (2 / D) * ((r : ℝ) ^ 2 * C0) := by
            have hid : (m : ℝ) * ((r : ℝ) ^ 2 * C0) / M = ((m : ℝ) / M) * ((r : ℝ) ^ 2 * C0) := by ring
            rw [hid]
            exact mul_le_mul_of_nonneg_right hmM_le2 (by positivity)
          have hprod := mul_le_mul hI2 hm_part (by positivity) (by positivity)
          have hrhs : (2 * D) ^ 2 * ((2 / D) * ((r : ℝ) ^ 2 * C0)) =
              8 * (r : ℝ) ^ 2 * (D * (1 / D * D)) * C0 := by ring
          rw [one_div_mul_cancel hD_pos.ne'] at hrhs
          linarith
        dsimp [θ, D', q, r, C0]
        linarith [hLarge3.2]
      · intro B₁ hB₁ B₂ hB₂ hnot
        have hinter_eq : B₁ ∩ B₂ = T := by
          by_contra hne
          exact hnot (mem_filter.mpr ⟨mem_product.mpr ⟨hB₁, hB₂⟩, hne⟩)
        have hB₁A : B₁ ∈ A := (mem_filter.mp (mem_filter.mp hB₁).1).1
        have hB₂A : B₂ ∈ A := (mem_filter.mp (mem_filter.mp hB₂).1).1
        have hle1 : ((S_touch T B₁ ∩ S_touch T B₂).card : ℝ) ≤
            ((touch t A T B₁ ∩ touch t A T B₂).card : ℝ) :=
          Nat.cast_le.mpr (card_subFinset_inter_le A _ _)
        exact hle1.trans (card_touch_inter_le htk hkv
          (avail_subset_powersetCard v k t V) hTt hB₁A hB₂A hinter_eq)
    have hUpure_le : (U_pure.card : ℝ) ≤ N0 :=
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hU_le_N0
    calc
      ∑ T ∈ U_pure, tupleAvg (↥A) m (fun ω => (Y_clean T ω - μ_clean T) ^ 2) ≤
          ∑ _T ∈ U_pure, (ζ * (θ * D') ^ 2 / 3) := sum_le_sum hT_var
      _ = (U_pure.card : ℝ) * (ζ * (θ * D') ^ 2 / 3) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N0 * (ζ * (θ * D') ^ 2 / 3) :=
        mul_le_mul_of_nonneg_right hUpure_le (by positivity)
      _ = b_bound / 3 := by dsimp [b_bound]; ring
  -- Pick deterministic `ω : Fin m → ↥A` satisfying both bounds simultaneously!
  rcases exists_two_bounds_of_tupleAvg (↥A) m A_fn B_fn
    (fun _ => sq_nonneg _) (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
    ha_pos hb_pos hA_avg hB_avg with ⟨ω, hωA, hωB⟩
  let C' := C ∪ sampledBlocks m ω
  let V' := surviveV V m ω
  let W_var := U_pure.filter (fun T => (θ * D') ^ 2 < (Y_clean T ω - μ_clean T) ^ 2)
  let U' := (U_pure \ W_var) ∩ V'
  refine ⟨C', V', U', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Every block in `C'` has card `k`
    intro B hB
    rcases mem_union.mp hB with hBC | hBs
    · exact hC B hBC
    · exact card_of_mem_avail (sampledBlocks_subset m ω hBs)
  · -- 2. `V' ⊆ powersetCard t univ`
    exact (filter_subset _ V).trans hV
  · -- 3. `U' ⊆ V'`
    exact inter_subset_right
  · -- 4. Coverage complement invariant
    exact surviveV_cov hcov m ω
  · -- 5. Block count bound on `C'.card`
    have hcard_le : (C'.card : ℝ) ≤ (C.card : ℝ) + (m : ℝ) := by
      have h1 : C'.card ≤ C.card + (sampledBlocks m ω).card := card_union_le _ _
      have h2 : (sampledBlocks m ω).card ≤ m := card_sampledBlocks_le m ω
      exact_mod_cast h1.trans (Nat.add_le_add_left h2 C.card)
    have hm_bound : ε * M / D ≤
        (ε / (r : ℝ)) * ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D) := by
      have hid : ε * M / D = ε * (M / D) := by ring
      rw [hid]
      have hmul := mul_le_mul_of_nonneg_left hMD_hi hε0.le
      have hrew : ε * ((1 / (r : ℝ)) * ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D)) =
          (ε / (r : ℝ)) * ((1 + δ) * γ * q_pow * N0 + β * N0 / Q_D) := by ring
      linarith only [hmul, hrew]
    linarith only [hcard_le, hm_real_hi, hm_bound]
  · -- 6. Surviving good vertex count `(U'.card : ℝ)`
    have hU'_sub : U' ⊆ U ∩ V' := by
      intro T hT
      rcases Finset.mem_inter.mp hT with ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1, h2⟩
    have hU'_le_surv : (U'.card : ℝ) ≤ ((U ∩ V').card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hU'_sub)
    have hrad_pos : 0 ≤ (σ / 2) * q * q_pow * N0 := by
      have hqpow_pos : 0 < q_pow := lt_of_lt_of_le hQmin hQq
      positivity
    have hdev : ((U ∩ V').card : ℝ) - μ_surv ≤ (σ / 2) * q * q_pow * N0 :=
      (bounds_of_sq_le_sq hrad_pos hωA).2
    have hμ_bound : (1 + 2 * ε * δ) * q * (U.card : ℝ) ≤
        (1 + 2 * ε * δ) * γ * (q * q_pow) * N0 := by
      have hmul := mul_le_mul_of_nonneg_left hU_hi (by positivity : 0 ≤ (1 + 2 * ε * δ) * q)
      have hrew : (1 + 2 * ε * δ) * q * (γ * q_pow * N0) =
          (1 + 2 * ε * δ) * γ * (q * q_pow) * N0 := by ring
      linarith only [hmul, hrew]
    have hslack : (σ / 2) * q * q_pow * N0 ≤ σ * (q * q_pow) * N0 := by
      have hqpow_pos : 0 < q_pow := lt_of_lt_of_le hQmin hQq
      have h1 : σ / 2 ≤ σ := by linarith only [hσ0]
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (q * q_pow) * N0 by positivity)
      have hrew : (σ / 2) * ((q * q_pow) * N0) = (σ / 2) * q * q_pow * N0 := by ring
      linarith only [h2, hrew]
    have hcomb : (1 + 2 * ε * δ) * γ * (q * q_pow) * N0 + σ * (q * q_pow) * N0 =
        ((1 + 2 * ε * δ) * γ + σ) * (q * q_pow) * N0 := by ring
    linarith only [hU'_le_surv, hdev, hμ_surv_hi, hμ_bound, hslack, hcomb]
  · -- 7. Bad vertex count `((V' \ U').card : ℝ)`
    have hZ'_sub : V' \ U' ⊆ (V \ U) ∪ tainted t A U τ ∪ W_var := by
      intro T hT
      rcases Finset.mem_sdiff.mp hT with ⟨hTV', hTU'⟩
      have hTV : T ∈ V := (Finset.mem_filter.mp hTV').1
      by_cases hTU : T ∈ U
      · by_cases hTtaint : T ∈ tainted t A U τ
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hTtaint)
        · have hTpure : T ∈ U_pure := Finset.mem_sdiff.mpr ⟨hTU, hTtaint⟩
          have hTW : T ∈ W_var := by
            by_contra hnotW
            exact hTU' (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTpure, hnotW⟩, hTV'⟩)
          exact Finset.mem_union_right _ hTW
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hTV, hTU⟩))
    have hZ'_card : ((V' \ U').card : ℝ) ≤
        ((V \ U).card : ℝ) + ((tainted t A U τ).card : ℝ) + (W_var.card : ℝ) := by
      have h1 := (card_le_card hZ'_sub).trans (card_union_le _ _)
      have h2 := Nat.add_le_add_right (card_union_le (V \ U) (tainted t A U τ)) W_var.card
      exact_mod_cast h1.trans h2
    have htaint_hi : ((tainted t A U τ).card : ℝ) ≤
        ((r : ℝ) / (θ * Q_D)) * β * N0 := by
      have hτ_pos : 0 < τ := mul_pos hθ_pos hD_pos
      have hm1 := card_tainted_mul_le v k t htk.le hV hUV (τ := τ)
      have hm2 : (r : ℝ) * (((V \ U).card : ℝ) * D0) ≤ (r : ℝ) * ((β * N0) * (D / Q_D)) := by
        have hD0_le : D0 ≤ D / Q_D := (le_div_iff₀ hQD).mpr (by linarith only [hD_lo])
        have hp := mul_le_mul hZ_hi hD0_le hD0_pos.le (mul_nonneg hβ0 hN0_pos.le)
        exact mul_le_mul_of_nonneg_left hp hr_pos.le
      have hm3 : ((tainted t A U τ).card : ℝ) * (θ * D) ≤
          (((r : ℝ) / (θ * Q_D)) * β * N0) * (θ * D) := by
        have hcθ : (r : ℝ) / (θ * Q_D) * (θ * Q_D) = (r : ℝ) :=
          div_mul_cancel₀ (r : ℝ) (mul_pos hθ_pos hQD).ne'
        have hcQD : D / Q_D * Q_D = D := div_mul_cancel₀ D hQD.ne'
        have hrhs : (r : ℝ) * ((β * N0) * (D / Q_D)) =
            (((r : ℝ) / (θ * Q_D)) * β * N0) * (θ * D) := by
          calc
            (r : ℝ) * ((β * N0) * (D / Q_D)) =
                ((r : ℝ) / (θ * Q_D) * (θ * Q_D)) * ((β * N0) * (D / Q_D)) := by rw [hcθ]
            _ = (((r : ℝ) / (θ * Q_D)) * β * N0) * (θ * (D / Q_D * Q_D)) := by ring
            _ = (((r : ℝ) / (θ * Q_D)) * β * N0) * (θ * D) := by rw [hcQD]
        have hτ_def : τ = θ * D := rfl
        rw [hτ_def] at hm1
        linarith only [hm1, hm2, hrhs]
      exact le_of_mul_le_mul_right hm3 hτ_pos
    have hW_hi : (W_var.card : ℝ) ≤ ζ * N0 := by
      have hW_mul : (W_var.card : ℝ) * (θ * D') ^ 2 ≤ B_fn ω := by
        dsimp [B_fn]
        calc
          (W_var.card : ℝ) * (θ * D') ^ 2 = ∑ _T ∈ W_var, (θ * D') ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ T ∈ W_var, (Y_clean T ω - μ_clean T) ^ 2 :=
            sum_le_sum (fun T hT => (Finset.mem_filter.mp hT).2.le)
          _ ≤ ∑ T ∈ U_pure, (Y_clean T ω - μ_clean T) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hpos_sq : 0 < (θ * D') ^ 2 := sq_pos_of_pos (mul_pos hθ_pos hD'_pos)
      have hb_eq : b_bound = (ζ * N0) * (θ * D') ^ 2 := by dsimp [b_bound]; ring
      exact le_of_mul_le_mul_right (hW_mul.trans (hωB.trans_eq hb_eq)) hpos_sq
    have hrewZ : β * N0 + ((r : ℝ) / (θ * Q_D)) * β * N0 + ζ * N0 =
        ((1 + (r : ℝ) / (θ * Q_D)) * β + ζ) * N0 := by ring
    linarith only [hZ'_card, hZ_hi, htaint_hi, hW_hi, hrewZ]
  · -- 8. Degree bounds in `avail v k t V'` for every `T ∈ U'`
    intro T hTU'
    rcases Finset.mem_inter.mp hTU' with ⟨hTdiff, hTsurv⟩
    rcases Finset.mem_sdiff.mp hTdiff with ⟨hTpure, hnotW⟩
    have hTU : T ∈ U := (Finset.mem_sdiff.mp hTpure).1
    have hdev_sq : (Y_clean T ω - μ_clean T) ^ 2 ≤ (θ * D') ^ 2 := by
      by_contra hgt
      exact hnotW (Finset.mem_filter.mpr ⟨hTpure, lt_of_not_ge hgt⟩)
    have hθD'_pos : 0 ≤ θ * D' := (mul_pos hθ_pos hD'_pos).le
    have hdev_bounds := bounds_of_sq_le_sq hθD'_pos hdev_sq
    have hdev_lo : -(θ * D') ≤ Y_clean T ω - μ_clean T := hdev_bounds.1
    have hdev_hi : Y_clean T ω - μ_clean T ≤ θ * D' := hdev_bounds.2
    have hsurv_deg := survive_incBlocks_bounds hV hUV (τ := τ) m ω hTpure hTsurv
    -- Bound `μ_clean T` using `card_incBlocks_clean_bounds` and `touch_prob_bounds`
    have hI_bounds := card_incBlocks_clean_bounds t A U (τ := τ) hTpure
    have hB_prob : ∀ B ∈ I_clean T,
        q ^ (r - 1) * (1 - δ / 8 - σ / 16) ≤
          (1 - ((S_touch T B).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m ∧
        (1 - ((S_touch T B).card : ℝ) / (Fintype.card ↥A : ℝ)) ^ m ≤
          q ^ (r - 1) * (1 + δ / 8 + σ / 16) := by
      intro B hB
      have hScard : (S_touch T B).card = (touch t A T B).card :=
        card_subFinset_of_subset (touch_subset t A T B)
      rw [hScard, hcard_coe]
      have htb := card_touch_bounds htk hkv hV hUV hdeg hTU hB
      exact touch_prob_bounds hr2 hε0 hε1 hδ0 (by linarith only [hδ_small]) hσ0
        (by linarith only [hσ_small]) hD_pos hM_pos hC0_nonneg hm_lo hm_hi hDM_σ h1M
        hLarge3.1 htb.1 htb.2
    have hμ_lo : ((1 - δ) * D - τ) * (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) ≤ μ_clean T := by
      have hpos_factor : 0 ≤ q ^ (r - 1) * (1 - δ / 8 - σ / 16) :=
        mul_nonneg (pow_nonneg hq_pos.le _) (by linarith only [hδ_small, hσ_small])
      have hdeg_T_lo := (hdeg T hTU).1
      have hI_lo := hI_bounds.1
      have h1 : (1 - δ) * D - τ ≤ ((I_clean T).card : ℝ) := by
        linarith only [hdeg_T_lo, hI_lo]
      calc
        ((1 - δ) * D - τ) * (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) ≤
            ((I_clean T).card : ℝ) * (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) :=
          mul_le_mul_of_nonneg_right h1 hpos_factor
        _ = ∑ _B ∈ I_clean T, (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ μ_clean T := sum_le_sum (fun B hB => (hB_prob B hB).1)
    have hμ_hi : μ_clean T ≤ ((1 + δ) * D) * (q ^ (r - 1) * (1 + δ / 8 + σ / 16)) := by
      have hpos_factor : 0 ≤ q ^ (r - 1) * (1 + δ / 8 + σ / 16) :=
        mul_nonneg (pow_nonneg hq_pos.le _) (by linarith only [hδ0, hσ0])
      have h1 : ((I_clean T).card : ℝ) ≤ (1 + δ) * D := hI_bounds.2.trans (hdeg T hTU).2
      calc
        μ_clean T ≤ ∑ _B ∈ I_clean T, (q ^ (r - 1) * (1 + δ / 8 + σ / 16)) :=
          sum_le_sum (fun B hB => (hB_prob B hB).2)
        _ = ((I_clean T).card : ℝ) * (q ^ (r - 1) * (1 + δ / 8 + σ / 16)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ ((1 + δ) * D) * (q ^ (r - 1) * (1 + δ / 8 + σ / 16)) :=
          mul_le_mul_of_nonneg_right h1 hpos_factor
    have hq_le1 : q ^ (r - 1) ≤ 1 := by
      refine pow_le_one₀ hq_pos.le ?_
      exact Real.exp_le_one_iff.mpr (by linarith only [hε0])
    have hθ_le : θ ≤ σ / 16 := by
      dsimp [θ]
      have hm := mul_le_mul_of_nonneg_left hq_le1 hσ0.le
      linarith only [hm]
    have hτ_eq : τ = (σ / 16) * D' := by
      dsimp [τ, θ, D']
      ring
    have hθD'_le : θ * D' ≤ (σ / 16) * D' :=
      mul_le_mul_of_nonneg_right hθ_le hD'_pos.le
    have hμ_lo' : (1 - 2 * δ - σ / 4) * D' ≤ μ_clean T := by
      have hid : ((1 - δ) * D - τ) * (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) =
          ((1 - δ) * (1 - δ / 8 - σ / 16)) * D' -
            (σ / 16 * (q ^ (r - 1) * (1 - δ / 8 - σ / 16))) * D' := by
        rw [hτ_eq]
        dsimp [D']
        ring
      have hc1 : 1 - 2 * δ - σ / 8 ≤ (1 - δ) * (1 - δ / 8 - σ / 16) := by
        have hp1 : 0 ≤ δ * (δ / 8 + σ / 16) := by positivity
        linarith only [hp1, hδ0, hσ0]
      have hc2 : σ / 16 * (q ^ (r - 1) * (1 - δ / 8 - σ / 16)) ≤ σ / 8 := by
        have hpos1 : 0 ≤ 1 - δ / 8 - σ / 16 := by linarith only [hδ_small, hσ_small]
        have hle1 : q ^ (r - 1) * (1 - δ / 8 - σ / 16) ≤ 1 * 1 :=
          mul_le_mul hq_le1 (by linarith only [hδ0, hσ0]) hpos1 zero_le_one
        have hm := mul_le_mul_of_nonneg_left hle1 (show 0 ≤ σ / 16 by positivity)
        linarith only [hm, hσ0]
      have hc3 : (1 - 2 * δ - σ / 4) * D' ≤
          ((1 - δ) * (1 - δ / 8 - σ / 16) -
            σ / 16 * (q ^ (r - 1) * (1 - δ / 8 - σ / 16))) * D' :=
        mul_le_mul_of_nonneg_right (by linarith only [hc1, hc2]) hD'_pos.le
      have hrew_sub : ((1 - δ) * (1 - δ / 8 - σ / 16) -
          σ / 16 * (q ^ (r - 1) * (1 - δ / 8 - σ / 16))) * D' =
          ((1 - δ) * (1 - δ / 8 - σ / 16)) * D' -
            (σ / 16 * (q ^ (r - 1) * (1 - δ / 8 - σ / 16))) * D' := by ring
      linarith only [hc3, hrew_sub, hid, hμ_lo]
    have hμ_hi' : μ_clean T ≤ (1 + 2 * δ + σ / 8) * D' := by
      have hid : ((1 + δ) * D) * (q ^ (r - 1) * (1 + δ / 8 + σ / 16)) =
          ((1 + δ) * (1 + δ / 8 + σ / 16)) * D' := by
        dsimp [D']
        ring
      have hc1 : (1 + δ) * (1 + δ / 8 + σ / 16) ≤ 1 + 2 * δ + σ / 8 := by
        have hp1 : δ * (δ / 8 + σ / 16) ≤ δ * (1 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hδ_small, hσ_small]) hδ0
        linarith only [hp1, hδ0, hσ0]
      have hc2 := mul_le_mul_of_nonneg_right hc1 hD'_pos.le
      linarith only [hμ_hi, hid, hc2]
    have hsurv1 := hsurv_deg.1
    have hsurv2 := hsurv_deg.2
    have hD'_lo : (1 - (3 * δ + σ)) * D' ≤ (1 - 2 * δ - σ / 4) * D' - (σ / 16) * D' := by
      calc
        (1 - (3 * δ + σ)) * D' ≤ (1 - 2 * δ - σ / 4 - σ / 16) * D' :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ0, hσ0]) hD'_pos.le
        _ = (1 - 2 * δ - σ / 4) * D' - (σ / 16) * D' := by ring
    have hD'_hi : (1 + 2 * δ + σ / 8) * D' + (σ / 16) * D' + (σ / 16) * D' ≤
        (1 + (3 * δ + σ)) * D' := by
      calc
        (1 + 2 * δ + σ / 8) * D' + (σ / 16) * D' + (σ / 16) * D' =
            (1 + 2 * δ + σ / 8 + σ / 16 + σ / 16) * D' := by ring
        _ ≤ (1 + (3 * δ + σ)) * D' :=
          mul_le_mul_of_nonneg_right (by linarith only [hδ0, hσ0]) hD'_pos.le
    constructor
    · linarith only [hsurv1, hdev_lo, hθD'_le, hμ_lo', hD'_lo]
    · linarith only [hsurv2, hdev_hi, hθD'_le, hμ_hi', hτ_eq, hD'_hi]


/-! ### Layer 6: Multi-stage nibble iteration and proof of `OMA.solution` -/

lemma exp_pow_le_inv_mul {ε : ℝ} {S : ℕ} (hε : 0 < ε) (hS : 1 ≤ S) :
    (Real.exp (-ε)) ^ S ≤ 1 / ((S : ℝ) * ε) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < (S : ℝ) * ε := mul_pos hSpos hε
  have h1 : (S : ℝ) * ε ≤ Real.exp ((S : ℝ) * ε) := by
    linarith [Real.add_one_le_exp ((S : ℝ) * ε)]
  have hpow : (Real.exp (-ε)) ^ S = (Real.exp ((S : ℝ) * ε))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [hpow, one_div]
  exact inv_anti₀ hprod_pos h1

lemma sum_pow_le_one_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (S : ℕ) :
    ∑ j ∈ Finset.range S, q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hid : ∀ n : ℕ, (∑ j ∈ Finset.range n, q ^ j) * (1 - q) = 1 - q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid S]
  linarith [pow_nonneg hq0 S]

noncomputable def δSeq (σ : ℝ) : ℕ → ℝ
  | 0 => 0
  | s + 1 => 3 * δSeq σ s + σ

lemma δSeq_bounds {σ : ℝ} (hσ : 0 ≤ σ) (s : ℕ) :
    0 ≤ δSeq σ s ∧ δSeq σ s ≤ ((3 : ℝ) ^ s - 1) * σ := by
  induction s with
  | zero => simp [δSeq]
  | succ s ih =>
    dsimp [δSeq]
    rw [pow_succ']
    constructor
    · linarith [ih.1]
    · linarith [ih.2]

noncomputable def γSeq (ε : ℝ) (S s : ℕ) : ℝ :=
  1 + (s : ℝ) * (ε / ((S : ℝ) + 1))

lemma γSeq_bounds {ε : ℝ} {S s : ℕ} (hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1) (hs : s ≤ S) :
    1 ≤ γSeq ε S s ∧ γSeq ε S s ≤ 1 + ε := by
  unfold γSeq
  have hSpos : (0 : ℝ) < (S : ℝ) + 1 := by positivity
  have hs_le : (s : ℝ) ≤ (S : ℝ) + 1 := by
    have : (s : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hs
    linarith
  constructor
  · have : 0 ≤ (s : ℝ) * (ε / ((S : ℝ) + 1)) := by positivity
    linarith
  · have h1 : (s : ℝ) * (ε / ((S : ℝ) + 1)) ≤ ((S : ℝ) + 1) * (ε / ((S : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hs_le (div_nonneg hε0 hSpos.le)
    rw [mul_div_cancel₀ _ hSpos.ne'] at h1
    linarith

lemma γSeq_step {ε δ σ : ℝ} {S s : ℕ} (hs : s ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 32)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / (4 * ((S : ℝ) + 1)))
    (hσ : σ ≤ ε / (4 * ((S : ℝ) + 1))) :
    (1 + 2 * ε * δ) * γSeq ε S s + σ ≤ γSeq ε S (s + 1) := by
  have hγ := γSeq_bounds hε0.le (by linarith) hs
  have hγ2 : γSeq ε S s ≤ 2 := by linarith
  have h2εδ : 2 * ε * δ ≤ δ := by
    have := mul_le_mul_of_nonneg_right hε1 hδ0
    linarith
  have hprod : (2 * ε * δ) * γSeq ε S s ≤ (ε / (4 * ((S : ℝ) + 1))) * 2 :=
    mul_le_mul (h2εδ.trans hδ) hγ2 (by linarith [hγ.1]) (by positivity)
  have hdiff : γSeq ε S (s + 1) - γSeq ε S s = ε / ((S : ℝ) + 1) := by
    unfold γSeq
    push_cast
    ring
  have hstep : (ε / (4 * ((S : ℝ) + 1))) * 2 + (ε / (4 * ((S : ℝ) + 1))) ≤
      ε / ((S : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (S : ℝ) + 1 := by positivity
    have hd : ε / (4 * ((S : ℝ) + 1)) = (ε / ((S : ℝ) + 1)) / 4 := by
      rw [mul_comm 4, ← div_div]
    rw [hd]
    have : 0 < ε / ((S : ℝ) + 1) := div_pos hε0 hpos
    linarith
  linarith

noncomputable def βSeq (K ζ : ℝ) : ℕ → ℝ
  | 0 => 0
  | s + 1 => K * βSeq K ζ s + ζ

lemma βSeq_bounds {K ζ : ℝ} (hK : 2 ≤ K) (hζ : 0 ≤ ζ) (s : ℕ) :
    0 ≤ βSeq K ζ s ∧ βSeq K ζ s ≤ (K ^ s - 1) * ζ := by
  induction s with
  | zero => simp [βSeq]
  | succ s ih =>
    dsimp [βSeq]
    rw [pow_succ']
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) hζ
    · have hmul : K * βSeq K ζ s ≤ K * ((K ^ s - 1) * ζ) :=
        mul_le_mul_of_nonneg_left ih.2 (by linarith)
      have hid : K * ((K ^ s - 1) * ζ) + ζ = (K * K ^ s - 1) * ζ - (K - 2) * ζ := by ring
      have hkz : 0 ≤ (K - 2) * ζ := mul_nonneg (by linarith) hζ
      linarith

lemma βSeq_mono_step {K ζ : ℝ} {s : ℕ} (hK : 1 ≤ K) (hζ : 0 ≤ ζ) (hβ : 0 ≤ βSeq K ζ s) :
    βSeq K ζ s ≤ βSeq K ζ (s + 1) := by
  dsimp [βSeq]
  have : 1 * βSeq K ζ s ≤ K * βSeq K ζ s := mul_le_mul_of_nonneg_right hK hβ
  linarith

noncomputable def stepCost (ε r_R q Q_D : ℝ) (S : ℕ) (σ K ζ N0 : ℝ) (s : ℕ) : ℝ :=
  (ε / r_R) * ((1 + δSeq σ s) * γSeq ε S s * q ^ s * N0 + βSeq K ζ s * N0 / Q_D) + 1

lemma stepCost_nonneg {ε r_R q Q_D : ℝ} {S : ℕ} {σ K ζ N0 : ℝ} {s : ℕ}
    (hs : s ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 < r_R) (hq : 0 ≤ q) (_hQD : 0 < Q_D)
    (hσ : 0 ≤ σ) (_hK : 2 ≤ K) (_hζ : 0 ≤ ζ) (hN0 : 0 ≤ N0) :
    0 ≤ stepCost ε r_R q Q_D S σ K ζ N0 s := by
  unfold stepCost
  have hδ := (δSeq_bounds hσ s).1
  have hγ := (γSeq_bounds hε0 hε1 hs).1
  have hβ := (βSeq_bounds _hK _hζ s).1
  have hdiv : 0 ≤ βSeq K ζ s * N0 / Q_D := div_nonneg (mul_nonneg hβ hN0) _hQD.le
  positivity

lemma sum_stepCost_le {ε r_R Q_D : ℝ} {S : ℕ} {σ K ζ N0 : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 32)
    (hr : 0 < r_R) (_hQD : 0 < Q_D) (hN0 : 0 ≤ N0)
    (hσ : 0 ≤ σ) (_hK : 2 ≤ K) (_hζ : 0 ≤ ζ)
    (hδ_le : ∀ s < S, δSeq σ s ≤ ε)
    (hβ_le : ∀ s < S, βSeq K ζ s / Q_D ≤ ε * (Real.exp (-ε)) ^ S) :
    ∑ s ∈ Finset.range S,
      stepCost ε r_R (Real.exp (-ε)) Q_D S σ K ζ N0 s ≤
      (1 + ε) * (1 + 4 * ε) * (N0 / r_R) + (S : ℝ) := by
  let q := Real.exp (-ε)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ s ∈ Finset.range S,
      stepCost ε r_R q Q_D S σ K ζ N0 s ≤
        (ε * (1 + 4 * ε) * (N0 / r_R)) * q ^ s + 1 := by
    intro s hs
    have hslt : s < S := Finset.mem_range.mp hs
    have hsle : s ≤ S := hslt.le
    unfold stepCost
    have hδ0 := (δSeq_bounds hσ s).1
    have hδs := hδ_le s hslt
    have hγ := γSeq_bounds hε0.le (by linarith) hsle
    have hprod1 : (1 + δSeq σ s) * γSeq ε S s ≤ (1 + ε) * (1 + ε) :=
      mul_le_mul (by linarith) hγ.2 (by linarith) (by linarith)
    have hprod2 : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by
      have : ε * ε ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      linarith
    have hqs : q ^ S ≤ q ^ s := pow_le_pow_of_le_one hq0 hq1.le hsle
    have hβs : βSeq K ζ s * N0 / Q_D ≤ ε * q ^ s * N0 := by
      have hid : βSeq K ζ s * N0 / Q_D = (βSeq K ζ s / Q_D) * N0 := by ring
      rw [hid]
      have h1 : βSeq K ζ s / Q_D ≤ ε * q ^ s :=
        (hβ_le s hslt).trans (mul_le_mul_of_nonneg_left hqs hε0.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hN0
      linarith [show (ε * q ^ s) * N0 = ε * q ^ s * N0 by ring]
    have hmain : (1 + δSeq σ s) * γSeq ε S s * q ^ s * N0 + βSeq K ζ s * N0 / Q_D ≤
        (1 + 4 * ε) * q ^ s * N0 := by
      have hm1 := mul_le_mul_of_nonneg_right (hprod1.trans hprod2) (mul_nonneg (pow_nonneg hq0 s) hN0)
      linarith [show ((1 + δSeq σ s) * γSeq ε S s) * (q ^ s * N0) =
        (1 + δSeq σ s) * γSeq ε S s * q ^ s * N0 by ring,
        show (1 + 3 * ε) * (q ^ s * N0) + ε * q ^ s * N0 = (1 + 4 * ε) * q ^ s * N0 by ring]
    have hm2 := mul_le_mul_of_nonneg_left hmain (div_nonneg hε0.le hr.le)
    linarith [show (ε / r_R) * ((1 + 4 * ε) * q ^ s * N0) =
      (ε * (1 + 4 * ε) * (N0 / r_R)) * q ^ s by ring]
  calc
    ∑ s ∈ Finset.range S, stepCost ε r_R q Q_D S σ K ζ N0 s ≤
        ∑ s ∈ Finset.range S, ((ε * (1 + 4 * ε) * (N0 / r_R)) * q ^ s + 1) :=
      Finset.sum_le_sum hterm
    _ = (ε * (1 + 4 * ε) * (N0 / r_R)) * (∑ s ∈ Finset.range S, q ^ s) + (S : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    _ ≤ (ε * (1 + 4 * ε) * (N0 / r_R)) * (1 / (1 - q)) + (S : ℝ) := by
      have := mul_le_mul_of_nonneg_left (sum_pow_le_one_div_one_sub hq0 hq1 S)
        (show 0 ≤ ε * (1 + 4 * ε) * (N0 / r_R) by positivity)
      linarith
    _ ≤ (1 + ε) * (1 + 4 * ε) * (N0 / r_R) + (S : ℝ) := by
      have hid : (ε * (1 + 4 * ε) * (N0 / r_R)) * (1 / (1 - q)) =
          (ε / (1 - q)) * ((1 + 4 * ε) * (N0 / r_R)) := by ring
      rw [hid]
      have hdiv := div_one_sub_exp_neg_le hε0
      have hm := mul_le_mul_of_nonneg_right hdiv (show 0 ≤ (1 + 4 * ε) * (N0 / r_R) by positivity)
      linarith [show (1 + ε) * ((1 + 4 * ε) * (N0 / r_R)) =
        (1 + ε) * (1 + 4 * ε) * (N0 / r_R) by ring]

lemma iterated_nibble {v k t S : ℕ} (ht1 : 1 ≤ t) (htk : t < k) (hkv : k ≤ v)
    {ε σ ζ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (16 * (k.choose t : ℝ)))
    (hσ0 : 0 < σ)
    (hσ_small : (3 : ℝ) ^ S * σ ≤ ε / (4 * ((S : ℝ) + 1)))
    (hζ0 : 0 < ζ)
    (hN0_1 : 2 * (k.choose t : ℝ) / ((Real.exp (-ε)) ^ S * (v.choose t : ℝ)) ≤
      min (σ / (1024 * (k.choose t : ℝ) ^ 2)) ε)
    (hN0_2 : 1 / (v.choose t : ℝ) ≤
      ((σ / 2) * Real.exp (-ε) * (Real.exp (-ε)) ^ S) ^ 2 / 6)
    (hC0_1 : 2 * ((v - t - 1).choose (k - t - 1) : ℝ) /
        ((Real.exp (-ε)) ^ ((k.choose t - 1) * S) * ((v - t).choose (k - t) : ℝ)) ≤
      ((σ / 2) * Real.exp (-ε) * (Real.exp (-ε)) ^ S) ^ 2 / 6)
    (hC0_2 : ((v - t - 1).choose (k - t - 1) : ℝ) /
        ((Real.exp (-ε)) ^ ((k.choose t - 1) * S) * ((v - t).choose (k - t) : ℝ)) ≤
      σ / (512 * (k.choose t : ℝ) ^ 2))
    (hC0_3 : (2 * ((k - t : ℕ) : ℝ) + 8 * (k.choose t : ℝ) ^ 2) *
        (((v - t - 1).choose (k - t - 1) : ℝ) /
          ((Real.exp (-ε)) ^ ((k.choose t - 1) * S) * ((v - t).choose (k - t) : ℝ))) ≤
      ζ * ((σ * (Real.exp (-ε)) ^ (k.choose t - 1) / 16) *
        (Real.exp (-ε)) ^ (k.choose t - 1)) ^ 2 / 3) :
    let r := k.choose t
    let q := Real.exp (-ε)
    let Q_D := q ^ ((r - 1) * S)
    let θ := σ * q ^ (r - 1) / 16
    let K := 1 + (r : ℝ) / (θ * Q_D)
    let N0 := (v.choose t : ℝ)
    ∃ C V : Finset (Finset (Fin v)),
      (∀ B ∈ C, B.card = k) ∧
      (∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B) ∧
      (C.card : ℝ) ≤ ∑ j ∈ Finset.range S,
        stepCost ε (r : ℝ) q Q_D S σ K ζ N0 j ∧
      (V.card : ℝ) ≤ (2 * q ^ S + βSeq K ζ S) * N0 := by
  classical
  let r := k.choose t
  have hr2 : 2 ≤ r := two_le_choose_of_lt ht1 htk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  let q := Real.exp (-ε)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let Q_min := q ^ S
  have hQmin_pos : 0 < Q_min := pow_pos hq_pos S
  let Q_D := q ^ ((r - 1) * S)
  have hQD_pos : 0 < Q_D := pow_pos hq_pos _
  have hQD_le1 : Q_D ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
  let θ := σ * q ^ (r - 1) / 16
  have hθ_pos : 0 < θ := by positivity
  let K := 1 + (r : ℝ) / (θ * Q_D)
  have hε_le32 : ε ≤ 1 / 32 := by
    have hpos : (0 : ℝ) < 16 * (r : ℝ) := by linarith
    have h1 := (le_div_iff₀ hpos).mp hε1
    have h2 := mul_le_mul_of_nonneg_left hr2_real hε0.le
    linarith
  have h1S_ge1 : (1 : ℝ) ≤ (S : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S]
  have h3S_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ S := one_le_pow₀ (by norm_num)
  have hσ_le_ε4S : σ ≤ ε / (4 * ((S : ℝ) + 1)) := by
    have := mul_le_mul_of_nonneg_right h3S_ge1 hσ0.le
    linarith
  have hσ_le_ε4 : σ ≤ ε / 4 := by
    have hdiv : ε / (4 * ((S : ℝ) + 1)) ≤ ε / 4 :=
      div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
    exact hσ_le_ε4S.trans hdiv
  have hθQD_le1 : θ * Q_D ≤ 1 := by
    have hqr1 : q ^ (r - 1) ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
    have hθ_le : θ ≤ σ / 16 := by
      dsimp [θ]
      have := mul_le_mul_of_nonneg_left hqr1 hσ0.le
      linarith
    have h1 : θ * Q_D ≤ (1 / 16) * 1 :=
      mul_le_mul (hθ_le.trans (by linarith)) hQD_le1 hQD_pos.le (by norm_num)
    linarith
  have hK_ge2 : 2 ≤ K := by
    dsimp [K]
    have : 1 ≤ (r : ℝ) / (θ * Q_D) := (one_le_div (mul_pos hθ_pos hQD_pos)).mpr (by linarith)
    linarith
  let N0 := (v.choose t : ℝ)
  let D0 := ((v - t).choose (k - t) : ℝ)
  let C0 := ((v - t - 1).choose (k - t - 1) : ℝ)
  have hN0_pos : 0 < N0 := Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hkv))
  have hD0_pos : 0 < D0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC0_nonneg : 0 ≤ C0 := Nat.cast_nonneg _
  -- Inductive statement over `s ≤ S`
  have hind : ∀ s : ℕ, s ≤ S →
      (∃ C V : Finset (Finset (Fin v)),
        (∀ B ∈ C, B.card = k) ∧
        (∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B) ∧
        (C.card : ℝ) ≤ ∑ j ∈ Finset.range s, stepCost ε (r : ℝ) q Q_D S σ K ζ N0 j ∧
        (V.card : ℝ) ≤ (Q_min + βSeq K ζ s) * N0) ∨
      (∃ C V U : Finset (Finset (Fin v)),
        (∀ B ∈ C, B.card = k) ∧
        V ⊆ (Finset.univ : Finset (Fin v)).powersetCard t ∧
        U ⊆ V ∧
        (∀ T : Finset (Fin v), T.card = t → T ∉ V → ∃ B ∈ C, T ⊆ B) ∧
        (C.card : ℝ) ≤ ∑ j ∈ Finset.range s, stepCost ε (r : ℝ) q Q_D S σ K ζ N0 j ∧
        (U.card : ℝ) ≤ γSeq ε S s * q ^ s * N0 ∧
        ((V \ U).card : ℝ) ≤ βSeq K ζ s * N0 ∧
        (∀ T ∈ U,
          (1 - δSeq σ s) * (q ^ ((r - 1) * s) * D0) ≤
            ((incBlocks (avail v k t V) T).card : ℝ) ∧
          ((incBlocks (avail v k t V) T).card : ℝ) ≤
            (1 + δSeq σ s) * (q ^ ((r - 1) * s) * D0))) := by
    intro s hs
    induction s with
    | zero =>
      right
      let T0 := (Finset.univ : Finset (Fin v)).powersetCard t
      refine ⟨∅, T0, T0, ?_, Subset.rfl, Subset.rfl, ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro T hTt hnot
        exfalso
        exact hnot (mem_powersetCard.mpr ⟨subset_univ T, hTt⟩)
      · simp
      · have hT0card : (T0.card : ℝ) = N0 := by
          dsimp [T0, N0]
          rw [card_powersetCard, card_univ, Fintype.card_fin]
        rw [hT0card]
        simp [γSeq]
      · simp [βSeq]
      · intro T hT
        have hTt : T.card = t := (mem_powersetCard.mp hT).2
        rw [avail_all_eq]
        have hcard : (incBlocks ((Finset.univ : Finset (Fin v)).powersetCard k) T).card =
            (v - t).choose (k - t) := by
          unfold incBlocks
          rw [card_supersets_eq v k T (hTt.le.trans htk.le), hTt]
        have hcard_r : ((incBlocks ((Finset.univ : Finset (Fin v)).powersetCard k) T).card : ℝ) = D0 :=
          Nat.cast_inj.mpr hcard
        rw [hcard_r]
        simp [δSeq]
    | succ s ih =>
      have hs_lt : s < S := Nat.lt_of_succ_le hs
      have hs_le : s ≤ S := hs_lt.le
      have hsc_nn := stepCost_nonneg hs_le hε0.le (by linarith) hr_pos hq_pos.le
        hQD_pos hσ0.le hK_ge2 hζ0.le hN0_pos.le
      have hβ_bounds := βSeq_bounds hK_ge2 hζ0.le s
      have hβ_mono := βSeq_mono_step (by linarith : 1 ≤ K) hζ0.le hβ_bounds.1
      rcases ih hs_le with ⟨C, V, hC, hcov, hCcard, hVcard⟩ |
          ⟨C, V, U, hC, hV, hUV, hcov, hCcard, hU_hi, hZ_hi, hdeg⟩
      · left
        refine ⟨C, V, hC, hcov, ?_, ?_⟩
        · rw [Finset.sum_range_succ]; linarith
        · have := mul_le_mul_of_nonneg_right hβ_mono hN0_pos.le
          linarith
      · by_cases hU_lo : Q_min * N0 ≤ (U.card : ℝ)
        · -- Active step via `nibble_step`
          right
          let Ds := q ^ ((r - 1) * s) * D0
          have hq_pow_lo : Q_min ≤ q ^ s := pow_le_pow_of_le_one hq_pos.le hq_lt1.le hs_le
          have hq_pow_hi : q ^ s ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
          have hDs_lo : Q_D * D0 ≤ Ds := by
            dsimp [Q_D, Ds]
            refine mul_le_mul_of_nonneg_right ?_ hD0_pos.le
            exact pow_le_pow_of_le_one hq_pos.le hq_lt1.le (Nat.mul_le_mul_left (r - 1) hs_le)
          have hDs_hi : Ds ≤ D0 := by
            dsimp [Ds]
            have : q ^ ((r - 1) * s) ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
            have := mul_le_mul_of_nonneg_right this hD0_pos.le
            linarith
          have hDs_pos : 0 < Ds := lt_of_lt_of_le (mul_pos hQD_pos hD0_pos) hDs_lo
          have hδ_b := δSeq_bounds hσ0.le s
          have hδ_le_ε4S : δSeq σ s ≤ ε / (4 * ((S : ℝ) + 1)) := by
            have hpow3 : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ S :=
              pow_le_pow_right₀ (by norm_num) hs_le
            have h1 : ((3 : ℝ) ^ s - 1) * σ ≤ (3 : ℝ) ^ S * σ :=
              mul_le_mul_of_nonneg_right (by linarith) hσ0.le
            exact hδ_b.2.trans (h1.trans hσ_small)
          have hδ_le_ε4 : δSeq σ s ≤ ε / 4 := by
            have hdiv : ε / (4 * ((S : ℝ) + 1)) ≤ ε / 4 :=
              div_le_div_of_nonneg_left hε0.le (by norm_num) (by linarith)
            exact hδ_le_ε4S.trans hdiv
          have hγ_b := γSeq_bounds hε0.le (by linarith) hs_le
          -- Verify `hLarge2` and `hLarge3` at `Ds` and `q ^ s`
          have hCD_le : C0 / Ds ≤ C0 / (Q_D * D0) :=
            div_le_div_of_nonneg_left hC0_nonneg (mul_pos hQD_pos hD0_pos) hDs_lo
          have hsq_mono : ((σ / 2) * q * Q_min * N0) ^ 2 ≤ ((σ / 2) * q * q ^ s * N0) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have hm1 := mul_le_mul_of_nonneg_left hq_pow_lo (show 0 ≤ (σ / 2) * q by positivity)
            exact mul_le_mul_of_nonneg_right hm1 hN0_pos.le
          have hL2 : N0 + N0 ^ 2 * (2 * C0 / Ds) ≤ ((σ / 2) * q * q ^ s * N0) ^ 2 / 3 := by
            have hp1 : N0 ≤ ((σ / 2) * q * Q_min * N0) ^ 2 / 6 := by
              have hm := mul_le_mul_of_nonneg_right hN0_2 (sq_nonneg N0)
              have hl : (1 / N0) * N0 ^ 2 = N0 := by
                have hc : 1 / N0 * N0 = 1 := one_div_mul_cancel hN0_pos.ne'
                linear_combination N0 * hc
              have hr_eq : (((σ / 2) * q * Q_min) ^ 2 / 6) * N0 ^ 2 =
                  ((σ / 2) * q * Q_min * N0) ^ 2 / 6 := by ring
              linarith
            have hp2 : N0 ^ 2 * (2 * C0 / Ds) ≤ ((σ / 2) * q * Q_min * N0) ^ 2 / 6 := by
              have h2CD : 2 * C0 / Ds ≤ 2 * C0 / (Q_D * D0) := by
                have := mul_le_mul_of_nonneg_left hCD_le (by norm_num : (0 : ℝ) ≤ 2)
                linarith [show 2 * (C0 / Ds) = 2 * C0 / Ds by ring,
                  show 2 * (C0 / (Q_D * D0)) = 2 * C0 / (Q_D * D0) by ring]
              have hm := mul_le_mul_of_nonneg_left (h2CD.trans hC0_1) (sq_nonneg N0)
              have hr_eq : N0 ^ 2 * (((σ / 2) * q * Q_min) ^ 2 / 6) =
                  ((σ / 2) * q * Q_min * N0) ^ 2 / 6 := by ring
              linarith
            linarith
          have hL3 : C0 / Ds ≤ σ / (512 * (r : ℝ) ^ 2) ∧
              (2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2) * Ds * C0 ≤
                ζ * (θ * (q ^ (r - 1) * Ds)) ^ 2 / 3 := by
            refine ⟨hCD_le.trans hC0_2, ?_⟩
            have hm1 := mul_le_mul_of_nonneg_left hCD_le
              (show 0 ≤ 2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2 by positivity)
            have hm2 := mul_le_mul_of_nonneg_right (hm1.trans hC0_3) (sq_nonneg Ds)
            have hcDs : C0 / Ds * Ds = C0 := div_mul_cancel₀ C0 hDs_pos.ne'
            have hl : ((2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2) * (C0 / Ds)) * Ds ^ 2 =
                (2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2) * Ds * C0 := by
              linear_combination (2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2) * Ds * hcDs
            have hr_eq : (ζ * (θ * q ^ (r - 1)) ^ 2 / 3) * Ds ^ 2 =
                ζ * (θ * (q ^ (r - 1) * Ds)) ^ 2 / 3 := by ring
            dsimp [θ, q, r] at hr_eq ⊢
            linarith only [hm2, hl, hr_eq]
          rcases nibble_step ht1 htk hkv hε0 hε1 hQmin_pos hq_pow_lo hq_pow_hi
            hQD_pos hQD_le1 hσ0 hσ_le_ε4 hζ0 hδ_b.1 hδ_le_ε4 hβ_bounds.1 hγ_b.1
            (by linarith [hγ_b.2]) hDs_lo hDs_hi C V U hC hV hUV hcov hU_hi hZ_hi
            hdeg hU_lo hN0_1 hL2 hL3 with
            ⟨C', V', U', hC', hV', hU'V', hcov', hC'card, hU'_hi, hZ'_hi, hdeg'⟩
          refine ⟨C', V', U', hC', hV', hU'V', hcov', ?_, ?_, ?_, ?_⟩
          · rw [Finset.sum_range_succ]
            have hstep_eq : (ε / (k.choose t : ℝ)) *
                ((1 + δSeq σ s) * γSeq ε S s * q ^ s * (v.choose t : ℝ) +
                  βSeq K ζ s * (v.choose t : ℝ) / Q_D) + 1 =
                stepCost ε (r : ℝ) q Q_D S σ K ζ N0 s := rfl
            linarith only [hCcard, hC'card, hstep_eq]
          · have hstep := γSeq_step hs_le hε0 hε_le32 hδ_b.1 hδ_le_ε4S hσ_le_ε4S
            have hm := mul_le_mul_of_nonneg_right hstep (mul_nonneg (pow_nonneg hq_pos.le (s + 1)) hN0_pos.le)
            have hq_succ : Real.exp (-ε) * q ^ s = q ^ (s + 1) := (pow_succ' q s).symm
            rw [hq_succ] at hU'_hi
            dsimp [N0] at hU'_hi hm ⊢
            have hrew1 : γSeq ε S (s + 1) * (q ^ (s + 1) * (v.choose t : ℝ)) =
                γSeq ε S (s + 1) * q ^ (s + 1) * (v.choose t : ℝ) := by ring
            have hrew2 : ((1 + 2 * ε * δSeq σ s) * γSeq ε S s + σ) * (q ^ (s + 1) * (v.choose t : ℝ)) =
                ((1 + 2 * ε * δSeq σ s) * γSeq ε S s + σ) * q ^ (s + 1) * (v.choose t : ℝ) := by ring
            linarith only [hU'_hi, hm, hrew1, hrew2]
          · dsimp [βSeq]
            exact hZ'_hi
          · intro T hTU'
            have hd := hdeg' T hTU'
            have hpow_eq : Real.exp (-ε) ^ (k.choose t - 1) * Ds = q ^ ((r - 1) * (s + 1)) * D0 := by
              dsimp [Ds, q, r]
              rw [Nat.mul_succ, pow_add]
              ring
            dsimp [δSeq]
            rw [← hpow_eq]
            exact hd
        · -- Early stop: `(U.card : ℝ) < Q_min * N0`
          left
          refine ⟨C, V, hC, hcov, ?_, ?_⟩
          · rw [Finset.sum_range_succ]; linarith only [hCcard, hsc_nn]
          · have hpart : U ∪ (V \ U) = V := union_sdiff_of_subset hUV
            have hV_nat : V.card ≤ U.card + (V \ U).card := by
              conv_lhs => rw [← hpart]
              exact card_union_le U (V \ U)
            have hV_le : (V.card : ℝ) ≤ (U.card : ℝ) + ((V \ U).card : ℝ) := by
              exact_mod_cast hV_nat
            have hU_lt : (U.card : ℝ) ≤ Q_min * N0 := le_of_not_ge hU_lo
            have hm := mul_le_mul_of_nonneg_right hβ_mono hN0_pos.le
            have haddN : Q_min * N0 + βSeq K ζ (s + 1) * N0 = (Q_min + βSeq K ζ (s + 1)) * N0 := by ring
            linarith only [hV_le, hU_lt, hZ_hi, hm, haddN]
  -- Extract `(C, V)` at `s = S`
  rcases hind S le_rfl with ⟨C, V, hC, hcov, hCcard, hVcard⟩ |
      ⟨C, V, U, hC, _, hUV, hcov, hCcard, hU_hi, hZ_hi, _⟩
  · refine ⟨C, V, hC, hcov, hCcard, ?_⟩
    have hposQ : 0 ≤ Q_min * N0 := by positivity
    dsimp [Q_min, q, r, N0] at hVcard hposQ ⊢
    linarith only [hVcard, hposQ]
  · refine ⟨C, V, hC, hcov, hCcard, ?_⟩
    have hpart : U ∪ (V \ U) = V := union_sdiff_of_subset hUV
    have hV_nat : V.card ≤ U.card + (V \ U).card := by
      conv_lhs => rw [← hpart]
      exact card_union_le U (V \ U)
    have hV_le : (V.card : ℝ) ≤ (U.card : ℝ) + ((V \ U).card : ℝ) := by
      exact_mod_cast hV_nat
    have hγS := (γSeq_bounds hε0.le (by linarith) (le_rfl : S ≤ S)).2
    have hγS_2 : γSeq ε S S ≤ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right hγS_2 (mul_nonneg hQmin_pos.le hN0_pos.le)
    dsimp [Q_min] at hm
    have hrew : 2 * (q ^ S * N0) + βSeq K ζ S * N0 = (2 * q ^ S + βSeq K ζ S) * N0 := by ring
    have hrew2 : γSeq ε S S * (q ^ S * N0) = γSeq ε S S * q ^ S * N0 := by ring
    linarith only [hV_le, hU_hi, hZ_hi, hm, hrew, hrew2]

lemma tendsto_coveringDensity_lt (k t : ℕ) (ht1 : 1 ≤ t) (htk : t < k) :
    Tendsto (fun v : ℕ => coveringDensity v k t) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  let η0 : ℝ := min (η / 2) 1
  have hη0_pos : 0 < η0 := lt_min (half_pos hη) zero_lt_one
  have hη0_le1 : η0 ≤ 1 := min_le_right _ _
  have hη0_lt_η : η0 < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let r := k.choose t
  have hr2 : 2 ≤ r := two_le_choose_of_lt ht1 htk
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr2_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  let ε : ℝ := min (1 / (16 * (r : ℝ))) (η0 / 32)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ 1 / (16 * (r : ℝ)) := min_le_left _ _
  have hε_η : ε ≤ η0 / 32 := min_le_right _ _
  have hε_le32 : ε ≤ 1 / 32 := by
    have := div_le_div_of_nonneg_right hη0_le1 (by norm_num : (0 : ℝ) ≤ 32)
    linarith
  let q : ℝ := Real.exp (-ε)
  have hq_pos : 0 < q := Real.exp_pos _
  let S : ℕ := Nat.ceil (8 * (r : ℝ) / (ε * η0)) + 1
  have hS1 : 1 ≤ S := Nat.le_add_left 1 _
  have hqS_le : q ^ S ≤ η0 / (8 * (r : ℝ)) := by
    have hceil : 8 * (r : ℝ) / (ε * η0) ≤ (S : ℝ) := by
      dsimp [S]
      push_cast
      linarith [Nat.le_ceil (8 * (r : ℝ) / (ε * η0))]
    have hm1 : (8 * (r : ℝ) / (ε * η0)) * ε ≤ (S : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hceil hε0.le
    have hc : (8 * (r : ℝ) / (ε * η0)) * ε = 8 * (r : ℝ) / η0 := by
      have hε_ne : ε ≠ 0 := hε0.ne'
      calc
        (8 * (r : ℝ) / (ε * η0)) * ε = (8 * (r : ℝ) / η0) * (ε / ε) := by ring
        _ = 8 * (r : ℝ) / η0 := by rw [div_self hε_ne, mul_one]
    rw [hc] at hm1
    have hpos1 : 0 < 8 * (r : ℝ) / η0 := by positivity
    have hinv : 1 / ((S : ℝ) * ε) ≤ 1 / (8 * (r : ℝ) / η0) :=
      one_div_le_one_div_of_le hpos1 hm1
    have hid : 1 / (8 * (r : ℝ) / η0) = η0 / (8 * (r : ℝ)) := one_div_div _ _
    exact (exp_pow_le_inv_mul hε0 hS1).trans (hinv.trans_eq hid)
  let Q_min := q ^ S
  have hQmin_pos : 0 < Q_min := pow_pos hq_pos S
  let Q_D := q ^ ((r - 1) * S)
  have hQD_pos : 0 < Q_D := pow_pos hq_pos _
  let σ : ℝ := ε / (4 * ((S : ℝ) + 1) * (3 : ℝ) ^ S)
  have hσ0 : 0 < σ := by positivity
  have hσ_eq : (3 : ℝ) ^ S * σ = ε / (4 * ((S : ℝ) + 1)) := by
    dsimp [σ]
    have h3ne : ((3 : ℝ) ^ S) ≠ 0 := by positivity
    rw [← div_div, mul_comm, div_mul_cancel₀ _ h3ne]
  let θ := σ * q ^ (r - 1) / 16
  have hθ_pos : 0 < θ := by positivity
  let K := 1 + (r : ℝ) / (θ * Q_D)
  have hK_pos : 0 < K := by positivity
  have hK_ge2 : 2 ≤ K := by
    have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hqr1 : q ^ (r - 1) ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
    have hQD1 : Q_D ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
    have h1S : (1 : ℝ) ≤ 4 * ((S : ℝ) + 1) * (3 : ℝ) ^ S := by
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ S := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ 4 * ((S : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) S]
      have hm := mul_le_mul h4 h3 zero_le_one (by linarith)
      linarith
    have hσ_le : σ ≤ ε := div_le_self hε0.le h1S
    have hθ_le : θ ≤ 1 / 16 := by
      dsimp [θ]
      have := mul_le_mul_of_nonneg_left hqr1 hσ0.le
      linarith
    have hθQD : θ * Q_D ≤ 1 := by
      have := mul_le_mul hθ_le hQD1 hQD_pos.le (by norm_num)
      linarith
    dsimp [K]
    have : 1 ≤ (r : ℝ) / (θ * Q_D) := (one_le_div (mul_pos hθ_pos hQD_pos)).mpr (by linarith)
    linarith
  let ζ_cap := min (η0 / (8 * (r : ℝ))) (ε * Q_D * Q_min)
  have hζcap_pos : 0 < ζ_cap := lt_min (by positivity) (by positivity)
  let ζ : ℝ := ζ_cap / (K ^ S)
  have hζ0 : 0 < ζ := div_pos hζcap_pos (pow_pos hK_pos S)
  have hβ_cap : ∀ s ≤ S, βSeq K ζ s ≤ ζ_cap := by
    intro s hs
    have hb := (βSeq_bounds hK_ge2 hζ0.le s).2
    have hKs : K ^ s ≤ K ^ S := pow_le_pow_right₀ (by linarith) hs
    have h1 : (K ^ s - 1) * ζ ≤ K ^ S * ζ :=
      mul_le_mul_of_nonneg_right (by linarith) hζ0.le
    have h2 : K ^ S * ζ = ζ_cap := mul_div_cancel₀ ζ_cap (pow_pos hK_pos S).ne'
    exact hb.trans (h1.trans_eq h2)
  -- Explicit threshold `V0 : ℕ`
  let m1 : ℝ := min (σ / (1024 * (r : ℝ) ^ 2)) ε
  have hm1_pos : 0 < m1 := lt_min (by positivity) hε0
  let m2 : ℝ := ((σ / 2) * q * Q_min) ^ 2 / 6
  have hm2_pos : 0 < m2 := by positivity
  let B_N0 : ℝ := max (2 * (r : ℝ) / (Q_min * m1))
    (max (1 / m2) (4 * (S : ℝ) * (r : ℝ) / η0))
  let c_lim : ℝ := min (Q_D * m2 / 2)
    (min (Q_D * (σ / (512 * (r : ℝ) ^ 2)))
      (Q_D * (ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * (2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2)))))
  have hclim_pos : 0 < c_lim := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let B_vt : ℝ := (t : ℝ) + ((k - t : ℕ) : ℝ) / c_lim
  let V0 : ℕ := max (k + 1) (Nat.ceil (max B_N0 B_vt) + 1)
  refine ⟨V0, ?_⟩
  intro v hv
  have hkv1 : k + 1 ≤ v := (le_max_left _ _).trans hv
  have hkv : k ≤ v := by omega
  have hv_gt_ceil : Nat.ceil (max B_N0 B_vt) + 1 ≤ v := (le_max_right _ _).trans hv
  have hv_ge_max : max B_N0 B_vt ≤ (v : ℝ) := by
    have h1 : max B_N0 B_vt ≤ (Nat.ceil (max B_N0 B_vt) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max B_N0 B_vt) : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : Nat.ceil (max B_N0 B_vt) ≤ v)
    exact h1.trans h2
  have hv_ge_BN0 : B_N0 ≤ (v : ℝ) := (le_max_left _ _).trans hv_ge_max
  have hv_ge_Bvt : B_vt ≤ (v : ℝ) := (le_max_right _ _).trans hv_ge_max
  let N0 : ℝ := (v.choose t : ℝ)
  let D0 : ℝ := ((v - t).choose (k - t) : ℝ)
  let C0 : ℝ := ((v - t - 1).choose (k - t - 1) : ℝ)
  have hN0_pos : 0 < N0 := Nat.cast_pos.mpr (Nat.choose_pos (htk.le.trans hkv))
  have hD0_pos : 0 < D0 := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hv_le_N0 : (v : ℝ) ≤ N0 :=
    Nat.cast_le.mpr (self_le_choose ht1 (by omega))
  have hBN0_N0 : B_N0 ≤ N0 := hv_ge_BN0.trans hv_le_N0
  -- Verify `hN0_1`, `hN0_2`, and `Sr / N0 ≤ η0 / 4`
  have hN0_1 : 2 * (r : ℝ) / (Q_min * N0) ≤ m1 := by
    have h1 : 2 * (r : ℝ) / (Q_min * m1) ≤ N0 := (le_max_left _ _).trans hBN0_N0
    rw [div_le_iff₀ (mul_pos hQmin_pos hN0_pos)]
    have h2 := (div_le_iff₀ (mul_pos hQmin_pos hm1_pos)).mp h1
    linarith
  have hN0_2 : 1 / N0 ≤ m2 := by
    have h1 : 1 / m2 ≤ N0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hBN0_N0
    have h2 : 1 ≤ N0 * m2 := (div_le_iff₀ hm2_pos).mp h1
    exact (div_le_iff₀ hN0_pos).mpr (by linarith only [h2])
  have hSr_N0 : (S : ℝ) * (r : ℝ) / N0 ≤ η0 / 4 := by
    have h1 : 4 * (S : ℝ) * (r : ℝ) / η0 ≤ N0 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hBN0_N0
    rw [div_le_iff₀ hN0_pos]
    have h2 := (div_le_iff₀ hη0_pos).mp h1
    linarith
  -- Verify `C0 / D0 ≤ c_lim`, hence `hC0_1`, `hC0_2`, `hC0_3`
  have hCD0_le : C0 / D0 ≤ c_lim := by
    have hid_nat := codegree_mul_identity v k t htk hkv
    have hid_real : ((v - t : ℕ) : ℝ) * C0 = D0 * ((k - t : ℕ) : ℝ) := by
      dsimp [C0, D0]
      exact_mod_cast hid_nat
    have hvt_eq : ((v - t : ℕ) : ℝ) = (v : ℝ) - (t : ℝ) := Nat.cast_sub (htk.le.trans hkv)
    have hvt_ge : ((k - t : ℕ) : ℝ) / c_lim ≤ ((v - t : ℕ) : ℝ) := by
      dsimp [B_vt] at hv_ge_Bvt
      linarith
    have hvt_pos : 0 < ((v - t : ℕ) : ℝ) := by
      have : 1 ≤ v - t := by omega
      exact_mod_cast this
    have hm1 := (div_le_iff₀ hclim_pos).mp hvt_ge
    rw [div_le_iff₀ hD0_pos]
    have hm2 : C0 * ((v - t : ℕ) : ℝ) ≤ (c_lim * D0) * ((v - t : ℕ) : ℝ) := by
      have hl : C0 * ((v - t : ℕ) : ℝ) = D0 * ((k - t : ℕ) : ℝ) := by linarith
      rw [hl]
      have hr_mul := mul_le_mul_of_nonneg_left hm1 hD0_pos.le
      linarith [show D0 * (((v - t : ℕ) : ℝ) * c_lim) = (c_lim * D0) * ((v - t : ℕ) : ℝ) by ring]
    exact le_of_mul_le_mul_right hm2 hvt_pos
  have hC0_QD : C0 / (Q_D * D0) ≤ c_lim / Q_D := by
    have hid : C0 / (Q_D * D0) = (C0 / D0) / Q_D := by ring
    rw [hid]
    exact div_le_div_of_nonneg_right hCD0_le hQD_pos.le
  have hC0_1 : 2 * C0 / (Q_D * D0) ≤ m2 := by
    have hc1 : c_lim ≤ Q_D * m2 / 2 := min_le_left _ _
    have hc2 : c_lim / Q_D ≤ m2 / 2 := by
      rw [div_le_iff₀ hQD_pos]
      linarith [show m2 / 2 * Q_D = Q_D * m2 / 2 by ring]
    have hm := mul_le_mul_of_nonneg_left (hC0_QD.trans hc2) (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show 2 * (C0 / (Q_D * D0)) = 2 * C0 / (Q_D * D0) by ring]
  have hC0_2 : C0 / (Q_D * D0) ≤ σ / (512 * (r : ℝ) ^ 2) := by
    have hc1 : c_lim ≤ Q_D * (σ / (512 * (r : ℝ) ^ 2)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hc2 : c_lim / Q_D ≤ σ / (512 * (r : ℝ) ^ 2) := by
      rw [div_le_iff₀ hQD_pos]
      linarith [show σ / (512 * (r : ℝ) ^ 2) * Q_D = Q_D * (σ / (512 * (r : ℝ) ^ 2)) by ring]
    exact hC0_QD.trans hc2
  have hC0_3 : (2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2) * (C0 / (Q_D * D0)) ≤
      ζ * (θ * q ^ (r - 1)) ^ 2 / 3 := by
    let Wk : ℝ := 2 * ((k - t : ℕ) : ℝ) + 8 * (r : ℝ) ^ 2
    have hWk_pos : 0 < Wk := by dsimp [Wk]; positivity
    have hc1 : c_lim ≤ Q_D * (ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * Wk)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hc2 : c_lim / Q_D ≤ ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * Wk) := by
      rw [div_le_iff₀ hQD_pos]
      linarith [show ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * Wk) * Q_D =
        Q_D * (ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * Wk)) by ring]
    have hm := mul_le_mul_of_nonneg_left (hC0_QD.trans hc2) hWk_pos.le
    have hrhs : Wk * (ζ * (θ * q ^ (r - 1)) ^ 2 / (3 * Wk)) =
        ζ * (θ * q ^ (r - 1)) ^ 2 / 3 := by
      have hne : Wk ≠ 0 := hWk_pos.ne'
      field_simp [hne]
    exact hm.trans_eq hrhs
  -- Run `iterated_nibble`!
  rcases iterated_nibble ht1 htk hkv hε0 hε1 hσ0 hσ_eq.le hζ0
    hN0_1 hN0_2 hC0_1 hC0_2 hC0_3 with
    ⟨C, V, hC, hcov, hCcard, hVcard⟩
  -- Bound `coveringNumber v k t` and `coveringDensity v k t`
  have hcov_num : (coveringNumber v k t : ℝ) ≤ (C.card : ℝ) + (V.card : ℝ) :=
    by exact_mod_cast coveringNumber_le_add_uncovered v k t htk.le hkv C hC V hcov
  have hsum_steps : ∑ j ∈ Finset.range S, stepCost ε (r : ℝ) q Q_D S σ K ζ N0 j ≤
      (1 + ε) * (1 + 4 * ε) * (N0 / (r : ℝ)) + (S : ℝ) := by
    refine sum_stepCost_le hε0 hε_le32 hr_pos hQD_pos hN0_pos.le hσ0.le hK_ge2 hζ0.le ?_ ?_
    · intro s hslt
      have hδb := (δSeq_bounds hσ0.le s).2
      have hpow : (3 : ℝ) ^ s ≤ (3 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) hslt.le
      have h1 : ((3 : ℝ) ^ s - 1) * σ ≤ (3 : ℝ) ^ S * σ :=
        mul_le_mul_of_nonneg_right (by linarith) hσ0.le
      have h2 : ε / (4 * ((S : ℝ) + 1)) ≤ ε := by
        have : (1 : ℝ) ≤ 4 * ((S : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) S]
        exact div_le_self hε0.le this
      exact hδb.trans ((h1.trans_eq hσ_eq).trans h2)
    · intro s hslt
      have hβs : βSeq K ζ s ≤ ε * Q_D * Q_min :=
        (hβ_cap s hslt.le).trans (min_le_right _ _)
      rw [div_le_iff₀ hQD_pos]
      linarith
  have hd_lo : 1 ≤ coveringDensity v k t := one_le_coveringDensity v k t htk.le hkv
  have hd_hi : coveringDensity v k t ≤ 1 + η0 := by
    unfold coveringDensity
    change (coveringNumber v k t : ℝ) * (r : ℝ) / N0 ≤ 1 + η0
    rw [div_le_iff₀ hN0_pos]
    have htot_le : (coveringNumber v k t : ℝ) ≤
        ((1 + ε) * (1 + 4 * ε) * (N0 / (r : ℝ)) + (S : ℝ)) +
          (2 * Q_min + βSeq K ζ S) * N0 := by
      dsimp [r, q, Q_D, θ, K, N0, Q_min] at hCcard hVcard hsum_steps ⊢
      linarith only [hcov_num, hCcard, hVcard, hsum_steps]
    have hmul_cov : (coveringNumber v k t : ℝ) * (r : ℝ) ≤
        ((1 + ε) * (1 + 4 * ε) * (N0 / (r : ℝ)) + (S : ℝ) +
          (2 * Q_min + βSeq K ζ S) * N0) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right htot_le hr_pos.le
    have hcancel : (N0 / (r : ℝ)) * (r : ℝ) = N0 := div_mul_cancel₀ N0 hr_pos.ne'
    have hexp_rhs : ((1 + ε) * (1 + 4 * ε) * (N0 / (r : ℝ)) + (S : ℝ) +
        (2 * Q_min + βSeq K ζ S) * N0) * (r : ℝ) =
        (1 + ε) * (1 + 4 * ε) * N0 + (S : ℝ) * (r : ℝ) +
          (2 * (r : ℝ) * Q_min + (r : ℝ) * βSeq K ζ S) * N0 := by
      linear_combination (1 + ε) * (1 + 4 * ε) * hcancel
    rw [hexp_rhs] at hmul_cov
    -- Bound the 4 pieces by `1 + η0/4`, `η0/4`, `η0/4`, `η0/4`!
    have hp1 : (1 + ε) * (1 + 4 * ε) ≤ 1 + η0 / 4 := by
      have hε2 : 4 * (ε * ε) ≤ ε := by
        have := mul_le_mul_of_nonneg_right hε_le32 hε0.le
        linarith
      linarith
    have hp1N : (1 + ε) * (1 + 4 * ε) * N0 ≤ (1 + η0 / 4) * N0 :=
      mul_le_mul_of_nonneg_right hp1 hN0_pos.le
    have hp2N : (S : ℝ) * (r : ℝ) ≤ (η0 / 4) * N0 := (div_le_iff₀ hN0_pos).mp hSr_N0
    have hp3 : 2 * (r : ℝ) * Q_min ≤ η0 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hqS_le (show 0 ≤ 2 * (r : ℝ) by positivity)
      have hc : 2 * (r : ℝ) * (η0 / (8 * (r : ℝ))) = η0 / 4 := by
        calc
          2 * (r : ℝ) * (η0 / (8 * (r : ℝ))) = (η0 / 4) * ((r : ℝ) / (r : ℝ)) := by ring
          _ = η0 / 4 := by rw [div_self hr_pos.ne', mul_one]
      exact hm.trans_eq hc
    have hp4 : (r : ℝ) * βSeq K ζ S ≤ η0 / 8 := by
      have hβS : βSeq K ζ S ≤ η0 / (8 * (r : ℝ)) :=
        (hβ_cap S le_rfl).trans (min_le_left _ _)
      have hm := mul_le_mul_of_nonneg_left hβS hr_pos.le
      have hc : (r : ℝ) * (η0 / (8 * (r : ℝ))) = η0 / 8 := by
        calc
          (r : ℝ) * (η0 / (8 * (r : ℝ))) = (η0 / 8) * ((r : ℝ) / (r : ℝ)) := by ring
          _ = η0 / 8 := by rw [div_self hr_pos.ne', mul_one]
      exact hm.trans_eq hc
    have hp34N : (2 * (r : ℝ) * Q_min + (r : ℝ) * βSeq K ζ S) * N0 ≤ (η0 / 2) * N0 :=
      mul_le_mul_of_nonneg_right (by linarith) hN0_pos.le
    linarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

end CoveringProof

theorem OMA.solution : OMA.R_opg_covering_designs_R1.H1 := by
  intro k t ht1 htk
  rcases eq_or_lt_of_le htk with rfl | hlt
  · exact CoveringProof.tendsto_coveringDensity_self t
  · exact CoveringProof.tendsto_coveringDensity_lt k t ht1 hlt
