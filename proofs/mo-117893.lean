import OMAStatements.S_mo_117893

namespace OMA.P117893

open OMA.S_mo_117893

private lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

private lemma hilbert_summable_sq (f : HilbertSpace) : Summable (fun i : ℕ => (f i) ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simpa [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

private lemma hilbert_norm_sq (f : HilbertSpace) : ‖f‖ ^ 2 = ∑' i : ℕ, (f i) ^ 2 := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal) f
  simp only [two_toReal, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  rw [h, ← Real.rpow_two]
  have hnn : 0 ≤ ∑' i : ℕ, (f i) ^ 2 := tsum_nonneg fun i => sq_nonneg (f i)
  rw [← Real.rpow_mul hnn]
  norm_num

private noncomputable def ratSeq (q : ℕ →₀ ℚ) : HilbertSpace :=
  ∑ i ∈ q.support, lp.single 2 i (q i : ℝ)

private lemma ratSeq_apply (q : ℕ →₀ ℚ) (j : ℕ) : (ratSeq q : ℕ → ℝ) j = (q j : ℝ) := by
  classical
  unfold ratSeq
  have hcoe : ((∑ i ∈ q.support, lp.single 2 i (q i : ℝ) : HilbertSpace) : ℕ → ℝ) j =
      ∑ i ∈ q.support, (lp.single 2 i (q i : ℝ) : ℕ → ℝ) j := by
    induction q.support using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
  rw [hcoe]
  by_cases hj : j ∈ q.support
  · rw [Finset.sum_eq_single j]
    · simp [lp.single_apply]
    · intro i _ hij; simp [lp.single_apply, hij.symm]
    · intro h; exact absurd hj h
  · have hq0 : q j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [hq0, Rat.cast_zero]
    apply Finset.sum_eq_zero
    intro i hi
    have hij : j ≠ i := fun h => hj (h ▸ hi)
    simp [lp.single_apply, hij]

private lemma denseRange_ratSeq : DenseRange ratSeq := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hsum : Summable (fun i : ℕ => (f i) ^ 2) := hilbert_summable_sq f
  have htend := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat (ε ^ 2 / 2) (by positivity)
  obtain ⟨N, hN⟩ := htend
  have htail : (∑' i : ℕ, (f i) ^ 2) - ∑ i ∈ Finset.range N, (f i) ^ 2 < ε ^ 2 / 2 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hex : ∀ i : ℕ, ∃ r : ℚ, |(r : ℝ) - f i| < δ := fun i => by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show f i - δ < f i + δ by linarith)
    exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hex
  let q : ℕ →₀ ℚ := Finsupp.onFinset (Finset.range N)
    (fun i => if i < N then r i else 0)
    (fun i hi => by
      by_cases hlt : i < N
      · exact Finset.mem_range.mpr hlt
      · simp [hlt] at hi)
  refine ⟨q, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖f - ratSeq q‖ ^ 2 < ε ^ 2 := by
    rw [hilbert_norm_sq]
    let g : ℕ → ℝ := fun i => ((f - ratSeq q : HilbertSpace) i) ^ 2
    have hg_eq : ∀ i, g i = (f i - (q i : ℝ)) ^ 2 := fun i => by
      simp [g, ratSeq_apply]
    have hg_sum : Summable g := hilbert_summable_sq (f - ratSeq q)
    have hdiff_supp : ∀ i ∉ Finset.range N, g i - (f i) ^ 2 = 0 := by
      intro i hi
      have hge : ¬ i < N := by simpa [Finset.mem_range] using hi
      have hq0 : q i = 0 := by simp [q, hge]
      rw [hg_eq, hq0, Rat.cast_zero, sub_zero, sub_self]
    have htsum_diff : (∑' i, g i) - (∑' i, (f i) ^ 2) =
        ∑ i ∈ Finset.range N, (g i - (f i) ^ 2) := by
      rw [← hg_sum.tsum_sub hsum, tsum_eq_sum hdiff_supp]
    have htsum_eq : ∑' i, g i =
        (∑ i ∈ Finset.range N, g i) + ((∑' i, (f i) ^ 2) - ∑ i ∈ Finset.range N, (f i) ^ 2) := by
      rw [Finset.sum_sub_distrib] at htsum_diff
      linarith
    have hhead : ∑ i ∈ Finset.range N, g i ≤ (N : ℝ) * δ ^ 2 := by
      calc ∑ i ∈ Finset.range N, g i
          ≤ ∑ _i ∈ Finset.range N, δ ^ 2 := by
            apply Finset.sum_le_sum
            intro i hi
            have hlt : i < N := Finset.mem_range.mp hi
            rw [hg_eq]
            have hqi : q i = r i := by simp [q, hlt]
            rw [hqi]
            have h1 : |f i - (r i : ℝ)| < δ := by rw [abs_sub_comm]; exact hr i
            have h2 : (f i - (r i : ℝ)) ^ 2 ≤ δ ^ 2 := by
              rw [← sq_abs (f i - (r i : ℝ))]
              exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
            exact h2
        _ = (N : ℝ) * δ ^ 2 := by simp
    have hhead_lt : (N : ℝ) * δ ^ 2 ≤ ε ^ 2 / 2 := by
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hNle : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
      dsimp [δ]
      rw [div_pow, mul_pow]
      have hden : (0 : ℝ) < 2 ^ 2 * ((N : ℝ) + 1) ^ 2 := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith [sq_nonneg ε]
    change ∑' i, g i < ε ^ 2
    linarith
  have hnn : 0 ≤ ‖f - ratSeq q‖ := norm_nonneg _
  nlinarith

private lemma separable_hilbert : TopologicalSpace.SeparableSpace HilbertSpace :=
  ⟨⟨Set.range ratSeq, Set.countable_range ratSeq, denseRange_ratSeq⟩⟩

private lemma card_H1_le : Cardinal.mk (H 1 HilbertSpace) ≤ 2 ^ Cardinal.aleph0 := by
  change Cardinal.mk (HausdorffHyperspace HilbertSpace) ≤ 2 ^ Cardinal.aleph0
  let ψ : HausdorffHyperspace HilbertSpace → Set ((ℕ →₀ ℚ) × ℕ) :=
    fun s => {p | Metric.ball (ratSeq p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ s.1ᶜ}
  have hsub : ∀ s t : HausdorffHyperspace HilbertSpace, ψ s ⊆ ψ t → s.1ᶜ ⊆ t.1ᶜ := by
    intro s t hst x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp s.2.2.1.isOpen_compl x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hn1 : 1 / ((n : ℝ) + 1) < r / 2 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
      have : 2 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn
      linarith
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_ratSeq x (1 / ((n : ℝ) + 1))
      (by positivity)
    have hmem_s : (q, n) ∈ ψ s := by
      intro y hy
      apply hball
      rw [Metric.mem_ball] at hy ⊢
      calc dist y x ≤ dist y (ratSeq q) + dist (ratSeq q) x := dist_triangle _ _ _
        _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hy (by rwa [dist_comm])
        _ < r := by linarith
    exact hst hmem_s (Metric.mem_ball.mpr hq)
  have hψ_inj : Function.Injective ψ := fun s t hst =>
    Subtype.ext (compl_injective (Set.Subset.antisymm (hsub s t hst.le) (hsub t s hst.ge)))
  calc Cardinal.mk (HausdorffHyperspace HilbertSpace)
      ≤ Cardinal.mk (Set ((ℕ →₀ ℚ) × ℕ)) := Cardinal.mk_le_of_injective hψ_inj
    _ = 2 ^ Cardinal.mk ((ℕ →₀ ℚ) × ℕ) := Cardinal.mk_set
    _ ≤ 2 ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (by norm_num) (Cardinal.mk_le_aleph0)

-- Lifting an r-equidistant family from X to HausdorffHyperspace X
private noncomputable def liftEquidist {X ι : Type} [MetricSpace X] {r : ℝ} (hr : 0 < r)
    (f : ι → X) (hf : ∀ i j, i ≠ j → dist (f i) (f j) = r)
    (A : {s : Set ι // s.Nonempty}) : HausdorffHyperspace X :=
  ⟨f '' A.1, A.2.image f,
    by
      rw [← closure_subset_iff_isClosed]
      intro x hx
      rw [Metric.mem_closure_iff] at hx
      obtain ⟨y, hy, hxy⟩ := hx (r / 2) (by linarith)
      rcases hy with ⟨a, ha, rfl⟩
      by_cases hxeq : x = f a
      · exact hxeq ▸ ⟨a, ha, rfl⟩
      · have hpos : 0 < min (r / 2) (dist x (f a)) :=
          lt_min (by linarith) (dist_pos.mpr hxeq)
        obtain ⟨z, hz, hxz⟩ := hx _ hpos
        rcases hz with ⟨b, hb, rfl⟩
        have hab : a ≠ b := by
          intro h; subst h
          exact lt_irrefl _ (lt_of_lt_of_le hxz (min_le_right _ _))
        have hdist : dist (f a) (f b) = r := hf a b hab
        have hlt : dist x (f b) < r / 2 := lt_of_lt_of_le hxz (min_le_left _ _)
        have htri : dist (f a) (f b) ≤ dist (f a) x + dist x (f b) := dist_triangle _ _ _
        rw [dist_comm (f a) x] at htri
        linarith,
    by
      obtain ⟨a₀, ha₀⟩ := A.2
      rw [Metric.isBounded_iff_subset_closedBall (f a₀)]
      refine ⟨r, ?_⟩
      rintro _ ⟨a, _, rfl⟩
      rw [Metric.mem_closedBall]
      by_cases h : a = a₀
      · subst h; rw [dist_self]; exact hr.le
      · rw [hf a a₀ h]⟩

private lemma liftEquidist_dist {X ι : Type} [MetricSpace X] {r : ℝ} (hr : 0 < r)
    (f : ι → X) (hf : ∀ i j, i ≠ j → dist (f i) (f j) = r)
    (A B : {s : Set ι // s.Nonempty}) (hAB : A ≠ B) :
    dist (liftEquidist hr f hf A) (liftEquidist hr f hf B) = r := by
  change Metric.hausdorffDist (f '' A.1) (f '' B.1) = r
  have hle : Metric.hausdorffDist (f '' A.1) (f '' B.1) ≤ r := by
    apply Metric.hausdorffDist_le_of_mem_dist hr.le
    · rintro _ ⟨a, _, rfl⟩
      obtain ⟨b, hb⟩ := B.2
      refine ⟨f b, ⟨b, hb, rfl⟩, ?_⟩
      by_cases h : a = b
      · subst h; rw [dist_self]; exact hr.le
      · rw [hf a b h]
    · rintro _ ⟨b, _, rfl⟩
      obtain ⟨a, ha⟩ := A.2
      refine ⟨f a, ⟨a, ha, rfl⟩, ?_⟩
      by_cases h : b = a
      · subst h; rw [dist_self]; exact hr.le
      · rw [hf b a h]
  have hge : r ≤ Metric.hausdorffDist (f '' A.1) (f '' B.1) := by
    have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hdiff : (∃ a ∈ A.1, a ∉ B.1) ∨ (∃ b ∈ B.1, b ∉ A.1) := by
      by_contra h
      push Not at h
      exact hne (Set.Subset.antisymm h.1 h.2)
    have hne_top := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (liftEquidist hr f hf A).2.1 (liftEquidist hr f hf B).2.1
      (liftEquidist hr f hf A).2.2.2 (liftEquidist hr f hf B).2.2.2
    rcases hdiff with ⟨a, haA, haB⟩ | ⟨b, hbB, hbA⟩
    · calc r ≤ Metric.infDist (f a) (f '' B.1) := by
            rw [Metric.le_infDist (B.2.image f)]
            rintro _ ⟨b, hb, rfl⟩
            rw [hf a b (fun h => haB (h ▸ hb))]
        _ ≤ Metric.hausdorffDist (f '' A.1) (f '' B.1) :=
            Metric.infDist_le_hausdorffDist_of_mem ⟨a, haA, rfl⟩ hne_top
    · rw [Metric.hausdorffDist_comm]
      have hne_top' : Metric.hausdorffEDist (f '' B.1) (f '' A.1) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      calc r ≤ Metric.infDist (f b) (f '' A.1) := by
            rw [Metric.le_infDist (A.2.image f)]
            rintro _ ⟨a, ha, rfl⟩
            rw [hf b a (fun h => hbA (h ▸ ha))]
        _ ≤ Metric.hausdorffDist (f '' B.1) (f '' A.1) :=
            Metric.infDist_le_hausdorffDist_of_mem ⟨b, hbB, rfl⟩ hne_top'
  exact le_antisymm hle hge

private lemma basis_dist (i j : ℕ) (hij : i ≠ j) :
    dist (lp.single 2 i (1 : ℝ) : HilbertSpace) (lp.single 2 j (1 : ℝ)) = Real.sqrt 2 := by
  rw [dist_eq_norm]
  let v : HilbertSpace := lp.single 2 i (1 : ℝ) - lp.single 2 j (1 : ℝ)
  have hsq : ‖v‖ ^ 2 = 2 := by
    rw [hilbert_norm_sq]
    have hsupp : ∀ k ∉ ({i, j} : Finset ℕ), (v k) ^ 2 = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [v, lp.single_apply, hk.1, hk.2]
    rw [tsum_eq_sum hsupp, Finset.sum_pair hij]
    simp [v, lp.single_apply, hij, hij.symm]
    norm_num
  have hnn : 0 ≤ ‖v‖ := norm_nonneg _
  change ‖v‖ = Real.sqrt 2
  rw [← Real.sqrt_sq hnn, hsq]

private def Idx : ℕ → Type
  | 0 => ℕ
  | k + 1 => {s : Set (Idx k) // s.Nonempty}

private lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private noncomputable def embEquidist :
    (k : ℕ) → {f : Idx k → H k HilbertSpace // ∀ i j, i ≠ j → dist (f i) (f j) = Real.sqrt 2}
  | 0 => ⟨fun n => lp.single 2 n (1 : ℝ), basis_dist⟩
  | k + 1 =>
    let prev := embEquidist k
    ⟨liftEquidist sqrt2_pos prev.1 prev.2, liftEquidist_dist sqrt2_pos prev.1 prev.2⟩

private noncomputable def beth : ℕ → Cardinal.{0}
  | 0 => Cardinal.aleph0
  | n + 1 => 2 ^ beth n

private lemma aleph0_le_beth : ∀ n, Cardinal.aleph0 ≤ beth n
  | 0 => le_rfl
  | n + 1 => le_trans (aleph0_le_beth n) (Cardinal.cantor (beth n)).le

private lemma card_nonempty_set {α : Type} (hinf : Cardinal.aleph0 ≤ Cardinal.mk α) :
    Cardinal.mk {s : Set α // s.Nonempty} = 2 ^ Cardinal.mk α := by
  classical
  let e : Set α ≃ Option {s : Set α // s.Nonempty} :=
    { toFun := fun s => if h : s.Nonempty then some ⟨s, h⟩ else none
      invFun := fun o => match o with | none => ∅ | some s => s.1
      left_inv := fun s => by
        by_cases h : s.Nonempty
        · simp [h]
        · simp [Set.not_nonempty_iff_eq_empty.mp h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some s => simp [s.2] }
  have hsum : Cardinal.mk {s : Set α // s.Nonempty} + 1 = 2 ^ Cardinal.mk α := by
    calc Cardinal.mk {s : Set α // s.Nonempty} + 1
        = Cardinal.mk (Option {s : Set α // s.Nonempty}) := Cardinal.mk_option.symm
      _ = Cardinal.mk (Set α) := (Cardinal.mk_congr e).symm
      _ = 2 ^ Cardinal.mk α := Cardinal.mk_set
  have hge : Cardinal.aleph0 ≤ Cardinal.mk {s : Set α // s.Nonempty} := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt1 : Cardinal.mk {s : Set α // s.Nonempty} + 1 < Cardinal.aleph0 :=
      Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0
    rw [hsum] at hlt1
    have h2 : Cardinal.aleph0 ≤ 2 ^ Cardinal.mk α := le_trans hinf (Cardinal.cantor _).le
    exact not_lt_of_ge h2 hlt1
  rw [Cardinal.add_one_eq hge] at hsum
  exact hsum

private lemma beth_le_card_Idx : ∀ k, beth k ≤ Cardinal.mk (Idx k)
  | 0 => by simp [beth, Idx]
  | k + 1 => by
    have ih := beth_le_card_Idx k
    have hinf : Cardinal.aleph0 ≤ Cardinal.mk (Idx k) := le_trans (aleph0_le_beth k) ih
    change 2 ^ beth k ≤ Cardinal.mk {s : Set (Idx k) // s.Nonempty}
    rw [card_nonempty_set hinf]
    exact Cardinal.power_le_power_left (by norm_num) ih

private lemma beth_le_card_H (k : ℕ) : beth k ≤ Cardinal.mk (H k HilbertSpace) := by
  have hinj : Function.Injective (embEquidist k).1 := by
    intro i j hij
    by_contra hne
    have hdist := (embEquidist k).2 i j hne
    rw [hij, dist_self] at hdist
    linarith [sqrt2_pos]
  exact le_trans (beth_le_card_Idx k) (Cardinal.mk_le_of_injective hinj)

private lemma card_H_le_beth : ∀ k, Cardinal.mk (H (k + 1) HilbertSpace) ≤ beth (k + 1)
  | 0 => card_H1_le
  | k + 1 => by
    have ih := card_H_le_beth k
    have hsub : Cardinal.mk (H (k + 2) HilbertSpace) ≤
        Cardinal.mk (Set (H (k + 1) HilbertSpace)) :=
      Cardinal.mk_le_of_injective Subtype.val_injective
    calc Cardinal.mk (H (k + 2) HilbertSpace)
        ≤ 2 ^ Cardinal.mk (H (k + 1) HilbertSpace) := by rwa [Cardinal.mk_set] at hsub
      _ ≤ 2 ^ beth (k + 1) := Cardinal.power_le_power_left (by norm_num) ih

private lemma not_separable_H1 : ¬ TopologicalSpace.SeparableSpace (H 1 HilbertSpace) := by
  intro hsep
  obtain ⟨S, hS_count, hS_dense⟩ := @TopologicalSpace.exists_countable_dense (H 1 HilbertSpace) _ hsep
  have hex : ∀ A : Idx 1, ∃ s : S, dist ((embEquidist 1).1 A) s.1 < Real.sqrt 2 / 2 := by
    intro A
    obtain ⟨y, hyB, hyS⟩ := Metric.dense_iff.mp hS_dense ((embEquidist 1).1 A) (Real.sqrt 2 / 2)
      (by linarith [sqrt2_pos])
    exact ⟨⟨y, hyS⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hyB⟩
  choose g hg using hex
  have hg_inj : Function.Injective g := by
    intro A B hAB
    by_contra hne
    have hd := (embEquidist 1).2 A B hne
    have htri := dist_triangle ((embEquidist 1).1 A) (g A).1 ((embEquidist 1).1 B)
    have h1 := hg A
    have h2 : dist (g A).1 ((embEquidist 1).1 B) < Real.sqrt 2 / 2 := by
      rw [hAB, dist_comm]; exact hg B
    linarith
  have : Countable S := hS_count.to_subtype
  have hle : Cardinal.mk (Idx 1) ≤ Cardinal.aleph0 :=
    le_trans (Cardinal.mk_le_of_injective hg_inj) Cardinal.mk_le_aleph0
  have hgt : Cardinal.aleph0 < Cardinal.mk (Idx 1) :=
    lt_of_lt_of_le (Cardinal.cantor Cardinal.aleph0) (beth_le_card_Idx 1)
  exact not_lt_of_ge hle hgt

end OMA.P117893

open OMA.P117893 OMA.S_mo_117893 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117893.main) := by
  rintro ⟨k, ⟨e⟩⟩
  cases k with
  | zero =>
    have : TopologicalSpace.SeparableSpace (H 0 HilbertSpace) := separable_hilbert
    have hsep1 : TopologicalSpace.SeparableSpace (H 1 HilbertSpace) :=
      e.surjective.denseRange.separableSpace e.continuous
    exact not_separable_H1 hsep1
  | succ k =>
    have hcard_eq : Cardinal.mk (H (k + 1) HilbertSpace) =
        Cardinal.mk (H (k + 2) HilbertSpace) := Cardinal.mk_congr e.toEquiv
    have hle : beth (k + 2) ≤ beth (k + 1) := by
      calc beth (k + 2)
          ≤ Cardinal.mk (H (k + 2) HilbertSpace) := beth_le_card_H (k + 2)
        _ = Cardinal.mk (H (k + 1) HilbertSpace) := hcard_eq.symm
        _ ≤ beth (k + 1) := card_H_le_beth k
    exact not_lt_of_ge hle (Cardinal.cantor (beth (k + 1)))
