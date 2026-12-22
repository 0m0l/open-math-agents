import OMAStatements.S_mo_259673

open OMA.S_mo_259673 Set Filter Topology
open scoped BoundedContinuousFunction

namespace MO259673

lemma reparam {E : Type*} [MetricSpace E] (γ : ℝ → E) (hc : ContinuousOn γ (Icc 0 1))
    (hv : eVariationOn γ (Icc 0 1) ≠ ⊤) :
    ∃ δ : ℝ → E, LipschitzOnWith (eVariationOn γ (Icc 0 1)).toNNReal δ (Icc 0 1) ∧
      δ '' Icc 0 1 = γ '' Icc 0 1 := by
  set S : Set ℝ := Icc 0 1 with hS
  have h01 : (0:ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  have hLBV : LocallyBoundedVariationOn γ S := by
    intro a b ha hb
    exact ne_top_of_le_ne_top hv (eVariationOn.mono γ inter_subset_left)
  set V : ℝ → ℝ := variationOnFromTo γ S 0 with hV
  set K : NNReal := (eVariationOn γ S).toNNReal with hK
  have hV1 : V 1 = (K : ℝ) := by
    simp only [hV, variationOnFromTo, K]
    have : S ∩ Icc 0 1 = S := by simp [hS]
    rw [if_pos zero_le_one, this]
    rfl
  have hVmono : MonotoneOn V S := variationOnFromTo.monotoneOn hLBV h01
  have hV0 : V 0 = 0 := variationOnFromTo.self _ _ _
  have hVcont : ContinuousOn V S := by
    intro b hb
    have hl : Tendsto V (𝓝[S ∩ Iio b] b) (𝓝 (V b)) := by
      have := variationOnFromTo.tendsto_left (s := S) (f := γ) (a := 0) (l := γ b) h01 hb hLBV
        ((hc b hb).mono inter_subset_left)
      simpa using this
    have hr : Tendsto V (𝓝[S ∩ Ioi b] b) (𝓝 (V b)) := by
      have := variationOnFromTo.tendsto_right (s := S) (f := γ) (a := 0) (l := γ b) h01 hb hLBV
        ((hc b hb).mono inter_subset_left)
      simpa using this
    have hsub : S ⊆ (S ∩ Iio b) ∪ ({b} ∪ (S ∩ Ioi b)) := by
      intro x hx
      rcases lt_trichotomy x b with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    refine ContinuousWithinAt.mono ?_ hsub
    refine ContinuousWithinAt.union hl ?_
    exact (continuousWithinAt_singleton).union hr
  have hVimg : V '' S = Icc 0 (K : ℝ) := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [hV0] using hVmono h01 ht ht.1
      · simpa [hV1] using hVmono ht h11 ht.2
    · intro r hr
      have := intermediate_value_Icc (zero_le_one' ℝ) hVcont
      rw [hV0, hV1] at this
      exact this hr
  set p := naturalParameterization γ S 0 with hp
  have hunit := has_unit_speed_naturalParameterization γ hLBV h01
  rw [← hV, hVimg] at hunit
  have hpLip : LipschitzOnWith 1 p (Icc 0 (K : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]
      simpa using this y hy x hx (le_of_not_ge hxy)
    have h1 := hunit hx hy
    have h2 : edist (p x) (p y) ≤ eVariationOn p (Icc 0 (K:ℝ) ∩ Icc x y) :=
      eVariationOn.edist_le p ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    rw [h1] at h2
    rw [dist_edist, Real.dist_eq, abs_of_nonpos (by linarith)]
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by simp; linarith)] at h3
    simpa using h3
  refine ⟨fun s => p (K * s), ?_, ?_⟩
  · have hlin : LipschitzOnWith K (fun s : ℝ => (K : ℝ) * s) S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
    have hmaps : MapsTo (fun s : ℝ => (K : ℝ) * s) S (Icc 0 (K : ℝ)) := by
      intro s hs
      exact ⟨by nlinarith [hs.1, K.2], by nlinarith [hs.2, K.2]⟩
    have := hpLip.comp hlin hmaps
    rw [one_mul] at this
    exact this
  · have h1 : (fun s : ℝ => (K : ℝ) * s) '' S = Icc 0 (K : ℝ) := by
      apply Subset.antisymm
      · rintro _ ⟨s, hs, rfl⟩
        exact ⟨by nlinarith [hs.1, K.2], by nlinarith [hs.2, K.2]⟩
      · intro r hr
        by_cases hK0 : (K : ℝ) = 0
        · refine ⟨0, h01, ?_⟩
          have : r = 0 := le_antisymm (by simpa [hK0] using hr.2) hr.1
          simp [hK0, this]
        · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK0)
          refine ⟨r / K, ⟨div_nonneg hr.1 K.2, (div_le_one hKp).2 hr.2⟩, ?_⟩
          field_simp
    have h2 : (fun s : ℝ => p (K * s)) '' S = p '' Icc 0 (K : ℝ) := by
      rw [← h1, image_image]
    rw [h2, ← hVimg, image_image]
    apply image_congr
    intro t ht
    have := edist_naturalParameterization_eq_zero hLBV h01 ht
    exact edist_eq_zero.1 this


lemma lsc_var {E : Type*} [MetricSpace E] (f : ℕ → ℝ → E) (g : ℝ → E) (s : Set ℝ)
    (c : ℕ → ENNReal) (C : ENNReal) (hc : Tendsto c atTop (𝓝 C))
    (hf : ∀ k, eVariationOn (f k) s ≤ c k)
    (hlim : ∀ t ∈ s, Tendsto (fun k => f k t) atTop (𝓝 (g t))) :
    eVariationOn g s ≤ C := by
  apply iSup_le
  rintro ⟨n, u, hu, us⟩
  have h1 : Tendsto (fun k => ∑ i ∈ Finset.range n, edist (f k (u (i + 1))) (f k (u i)))
      atTop (𝓝 (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)))) := by
    apply tendsto_finsetSum
    intro i _
    exact (hlim _ (us _)).edist (hlim _ (us _))
  exact le_of_tendsto_of_tendsto' h1 hc fun k => (eVariationOn.sum_le hu us).trans (hf k)

lemma var_le_of_lip {E : Type*} [MetricSpace E] (δ : ℝ → E) (c : ENNReal) (hc : c ≠ ⊤)
    (h : LipschitzOnWith c.toNNReal δ (Icc 0 1)) : eVariationOn δ (Icc 0 1) ≤ c := by
  have h1 := h.comp_eVariationOn_le (g := fun x : ℝ => x) (s := Icc 0 1) (fun x hx => hx)
  have h2 : eVariationOn (fun x : ℝ => x) (Icc 0 1) ≤ 1 := by
    have := MonotoneOn.eVariationOn_eq (f := fun x : ℝ => x) (s := Icc (0:ℝ) 1)
      (fun x _ y _ hxy => hxy) (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa using this.le
  calc eVariationOn δ (Icc 0 1) ≤ c.toNNReal * eVariationOn (fun x : ℝ => x) (Icc 0 1) := h1
    _ ≤ c.toNNReal * 1 := by gcongr
    _ = c := by simp [ENNReal.coe_toNNReal hc]


abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma concat (γ η : ℝ → E3) (hγ : ContinuousOn γ (Icc 0 1)) (hη : ContinuousOn η (Icc 0 1))
    (h : γ 1 = η 0) (vγ : eVariationOn γ (Icc 0 1) ≠ ⊤) (vη : eVariationOn η (Icc 0 1) ≠ ⊤) :
    ∃ c : ℝ → E3, ContinuousOn c (Icc 0 1) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (∃ s ∈ Icc (0:ℝ) 1, c t = γ s) ∨ (∃ s ∈ Icc (0:ℝ) 1, c t = η s)) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, c t = γ s) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, c t = η s) ∧
      eVariationOn c (Icc 0 1) ≠ ⊤ := by
  set c : ℝ → E3 := fun t => if t ≤ 1/2 then γ (2*t) else η (2*t-1) with hc
  have hcl : ∀ t : ℝ, t ≤ 1/2 → c t = γ (2*t) := fun t h1 => by
    show (if t ≤ 1/2 then γ (2*t) else η (2*t-1)) = _
    rw [if_pos h1]
  have hcr : ∀ t : ℝ, ¬ t ≤ 1/2 → c t = η (2*t-1) := fun t h1 => by
    show (if t ≤ 1/2 then γ (2*t) else η (2*t-1)) = _
    rw [if_neg h1]
  have eqA : EqOn c (fun t => γ (2*t)) (Icc 0 (1/2)) := fun t ht => hcl t ht.2
  have eqB : EqOn c (fun t => η (2*t-1)) (Icc (1/2) 1) := fun t ht => by
    by_cases h1 : t ≤ 1/2
    · have : t = 1/2 := le_antisymm h1 ht.1
      subst this
      rw [hcl _ le_rfl]
      show γ (2 * (1/2)) = η (2 * (1/2) - 1)
      have e1 : (2:ℝ) * (1/2) = 1 := by norm_num
      rw [e1, h]
      norm_num
    · exact hcr t h1
  have hA : ContinuousOn (fun t : ℝ => γ (2*t)) (Icc 0 (1/2)) := by
    refine hγ.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hB : ContinuousOn (fun t : ℝ => η (2*t-1)) (Icc (1/2) 1) := by
    refine hη.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn ?_
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont : ContinuousOn c (Icc 0 1) := by
    have := (hA.congr eqA).union_of_isClosed (hB.congr eqB) isClosed_Icc isClosed_Icc
    refine this.mono ?_
    intro t ht
    rcases le_total t (1/2) with h1 | h1
    · exact Or.inl ⟨ht.1, h1⟩
    · exact Or.inr ⟨h1, ht.2⟩
  have imA : (fun t : ℝ => 2*t) '' Icc 0 (1/2) = Icc 0 1 := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hy; exact ⟨y/2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  have imB : (fun t : ℝ => 2*t-1) '' Icc (1/2) 1 = Icc 0 1 := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · intro hy; exact ⟨(y+1)/2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
  have vA : eVariationOn c (Icc 0 (1/2)) = eVariationOn γ (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn eqA]
    have := eVariationOn.comp_eq_of_monotoneOn γ (fun t : ℝ => 2*t) (t := Icc 0 (1/2))
      (fun a _ b _ hab => by simp only; linarith)
    rw [imA] at this
    exact this
  have vB : eVariationOn c (Icc (1/2) 1) = eVariationOn η (Icc 0 1) := by
    rw [eVariationOn.eq_of_eqOn eqB]
    have := eVariationOn.comp_eq_of_monotoneOn η (fun t : ℝ => 2*t-1) (t := Icc (1/2) 1)
      (fun a _ b _ hab => by simp only; linarith)
    rw [imB] at this
    exact this
  refine ⟨c, hcont, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t ≤ 1/2
    · left
      exact ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, hcl t h1⟩
    · right
      exact ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, hcr t h1⟩
  · intro s hs
    exact ⟨s/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by
      have : s/2 ≤ 1/2 := by linarith [hs.2]
      rw [hcl _ this]
      congr 1; ring⟩
  · intro s hs
    by_cases h1 : (s+1)/2 ≤ 1/2
    · have hs0 : s = 0 := le_antisymm (by linarith) hs.1
      subst hs0
      refine ⟨(0+1)/2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hcl _ h1, ← h]; congr 1; norm_num
    · refine ⟨(s+1)/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      rw [hcr _ h1]
      congr 1; ring
  · have h1 := eVariationOn.Icc_add_Icc c (s := Set.univ) (a := 0) (b := 1/2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at h1
    rw [vA, vB] at h1
    rw [← h1]
    exact ENNReal.add_ne_top.2 ⟨vγ, vη⟩

lemma chain (M : Set E3) (hne : M.Nonempty)
    (hconn : ∀ x ∈ M, ∀ y ∈ M, ∃ γ : ℝ → E3,
      ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ M) ∧ γ 0 = x ∧ γ 1 = y ∧
        eVariationOn γ (Icc 0 1) ≠ ⊤) (F : Finset E3) (hF : ∀ p ∈ F, p ∈ M) :
    ∃ γ : ℝ → E3, ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ M) ∧
      eVariationOn γ (Icc 0 1) ≠ ⊤ ∧ ∀ p ∈ F, ∃ t ∈ Icc (0:ℝ) 1, γ t = p := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    refine ⟨fun _ => x, continuousOn_const, fun _ _ => hx, ?_, by simp⟩
    have hsub : ((fun _ : ℝ => x) '' Icc (0:ℝ) 1).Subsingleton := by
      intro a ha b hb
      obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, rfl⟩ := hb
      rfl
    rw [eVariationOn.constant_on hsub]
    exact ENNReal.zero_ne_top
  | insert a F ha ih =>
    obtain ⟨γ, h1, h2, h3, h4⟩ := ih (fun p hp => hF p (Finset.mem_insert_of_mem hp))
    obtain ⟨η, k1, k2, k3, k4, k5⟩ := hconn (γ 1) (h2 1 ⟨zero_le_one, le_rfl⟩) a
      (hF a (Finset.mem_insert_self _ _))
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := concat γ η h1 k1 k3.symm h3 k5
    refine ⟨c, c1, ?_, c5, ?_⟩
    · intro t ht
      rcases c2 t ht with ⟨s, hs, hts⟩ | ⟨s, hs, hts⟩
      · rw [hts]; exact h2 s hs
      · rw [hts]; exact k2 s hs
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · obtain ⟨t, ht, hts⟩ := c4 1 ⟨zero_le_one, le_rfl⟩
        exact ⟨t, ht, hts.trans k4⟩
      · obtain ⟨s, hs, hsp⟩ := h4 p hp
        obtain ⟨t, ht, hts⟩ := c3 s hs
        exact ⟨t, ht, hts.trans hsp⟩

lemma exists_adm (M : Set E3) (hM : IsCompact M) (hne : M.Nonempty)
    (hconn : ∀ x ∈ M, ∀ y ∈ M, ∃ γ : ℝ → E3,
      ContinuousOn γ (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, γ t ∈ M) ∧ γ 0 = x ∧ γ 1 = y ∧
        eVariationOn γ (Icc 0 1) ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ, Admissible M ε γ := by
  obtain ⟨T, hTM, hTfin, hcov⟩ := hM.finite_cover_balls hε
  obtain ⟨γ, h1, h2, h3, h4⟩ := chain M hne hconn hTfin.toFinset
    (fun p hp => hTM (hTfin.mem_toFinset.1 hp))
  refine ⟨γ, h1, h2, h3, ?_⟩
  intro x hx
  have := hcov hx
  simp only [mem_iUnion] at this
  obtain ⟨p, hp, hxp⟩ := this
  obtain ⟨t, ht, htp⟩ := h4 p (hTfin.mem_toFinset.2 hp)
  refine ⟨t, ht, ?_⟩
  rw [htp, dist_comm]
  exact (Metric.mem_ball.1 hxp).le

lemma exists_min (M : Set E3) (hM : IsCompact M) (ε : ℝ)
    (hfeas : ∃ γ, Admissible M ε γ) :
    ∃ γ : ℝ → E3, Admissible M ε γ ∧
      ∀ γ' : ℝ → E3, Admissible M ε γ' →
        eVariationOn γ (Icc 0 1) ≤ eVariationOn γ' (Icc 0 1) := by
  obtain ⟨γ0, hγ0⟩ := hfeas
  set S : Set ENNReal := (fun γ => eVariationOn γ (Icc 0 1)) '' {γ | Admissible M ε γ} with hS
  have hSne : S.Nonempty := ⟨_, γ0, hγ0, rfl⟩
  obtain ⟨u, hanti, hlim, hmem⟩ := exists_seq_tendsto_sInf hSne (OrderBot.bddBelow S)
  choose γn hγnA hγnu using hmem
  have hγn : ∀ n, Admissible M ε (γn n) := fun n => hγnA n
  have hu_ne : ∀ n, u n ≠ ⊤ := fun n => by
    rw [← hγnu n]
    obtain ⟨_, _, h3, _⟩ := hγn n
    exact h3
  have hδ : ∀ n, ∃ δ : ℝ → E3, LipschitzOnWith (u n).toNNReal δ (Icc 0 1) ∧
      δ '' Icc 0 1 = γn n '' Icc 0 1 := fun n => by
    obtain ⟨h1, _, h3, _⟩ := hγn n
    have := reparam (γn n) h1 h3
    have hh : eVariationOn (γn n) (Icc 0 1) = u n := hγnu n
    rw [hh] at this
    exact this
  choose δ hδL hδR using hδ
  have hδM : ∀ n t, t ∈ Icc (0:ℝ) 1 → δ n t ∈ M := by
    intro n t ht
    have : δ n t ∈ γn n '' Icc 0 1 := by rw [← hδR n]; exact ⟨t, ht, rfl⟩
    obtain ⟨s, hs, hsd⟩ := this
    obtain ⟨_, h2, _, _⟩ := hγn n
    rw [← hsd]; exact h2 s hs
  have hLip0 : ∀ n, LipschitzOnWith (u 0).toNNReal (δ n) (Icc 0 1) := fun n =>
    (hδL n).weaken (ENNReal.toNNReal_mono (hu_ne 0) (hanti (Nat.zero_le n)))
  let F : ℕ → C(Icc (0:ℝ) 1, E3) := fun n => ⟨(Icc (0:ℝ) 1).domRestrict (δ n),
    (hδL n).to_restrict.continuous⟩
  let f : ℕ → (Icc (0:ℝ) 1 →ᵇ E3) := fun n => BoundedContinuousFunction.mkOfCompact (F n)
  have hfapp : ∀ n (x : Icc (0:ℝ) 1), f n x = δ n x := fun n x => rfl
  have hfLip : ∀ n, LipschitzWith (u 0).toNNReal (f n) := fun n => (hLip0 n).to_restrict
  have hec : Equicontinuous ((↑) : Set.range f → Icc (0:ℝ) 1 → E3) := by
    have := LipschitzWith.uniformEquicontinuous
      (fun a : Set.range f => ((a : Icc (0:ℝ) 1 →ᵇ E3) : Icc (0:ℝ) 1 → E3)) (u 0).toNNReal
      (by rintro ⟨_, n, rfl⟩; exact hfLip n)
    exact this.equicontinuous
  have hcpt : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli M hM (Set.range f)
      (by rintro g x ⟨n, rfl⟩; rw [hfapp]; exact hδM n x x.2) hec
  obtain ⟨g, -, φ, hφ, hlimφ⟩ := hcpt.tendsto_subseq
    (fun n => subset_closure ⟨n, rfl⟩ : ∀ n, f n ∈ closure (Set.range f))
  have hev : ∀ x, Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := fun x =>
    ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto g).comp hlimφ
  set γ : ℝ → E3 := fun t => g (Set.projIcc 0 1 zero_le_one t) with hγ
  have hγc : Continuous γ := g.continuous.comp continuous_projIcc
  have hγt : ∀ t (ht : t ∈ Icc (0:ℝ) 1), γ t = g ⟨t, ht⟩ := fun t ht => by
    simp [hγ, Set.projIcc_of_mem _ ht]
  have hlimt : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun k => δ (φ k) t) atTop (𝓝 (γ t)) := by
    intro t ht
    rw [hγt t ht]
    exact hev ⟨t, ht⟩
  have hLle : ∀ γ', Admissible M ε γ' → sInf S ≤ eVariationOn γ' (Icc 0 1) := fun γ' h' =>
    sInf_le ⟨γ', h', rfl⟩
  have hLu0 : sInf S ≤ u 0 := sInf_le ⟨γn 0, hγnA 0, hγnu 0⟩
  have hvar : eVariationOn γ (Icc 0 1) ≤ sInf S :=
    lsc_var (fun k => δ (φ k)) γ (Icc 0 1) (fun k => u (φ k)) (sInf S)
      (hlim.comp hφ.tendsto_atTop)
      (fun k => var_le_of_lip _ _ (hu_ne _) (hδL _)) hlimt
  have hadm : Admissible M ε γ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hγc.continuousOn
    · intro t ht
      rw [hγt t ht]
      exact hM.isClosed.mem_of_tendsto (hev ⟨t, ht⟩)
        (Eventually.of_forall fun k => by rw [hfapp]; exact hδM _ _ ht)
    · exact ne_top_of_le_ne_top (hu_ne 0) (hvar.trans hLu0)
    · intro x hx
      obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (⟨0, le_rfl, zero_le_one⟩ :
        (Icc (0:ℝ) 1).Nonempty)
        (hγc.dist continuous_const).continuousOn
      refine ⟨t0, ht0, ?_⟩
      apply le_of_forall_pos_le_add
      intro η hη
      obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.1 hlimφ) η hη).exists
      obtain ⟨_, _, _, h4⟩ := hγn (φ k)
      obtain ⟨t, ht, hdt⟩ := h4 x hx
      have : γn (φ k) t ∈ δ (φ k) '' Icc 0 1 := by rw [hδR]; exact ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hsd⟩ := this
      have h1 : dist (γ s) (δ (φ k) s) < η := by
        rw [hγt s hs, dist_comm, ← hfapp (φ k) ⟨s, hs⟩]
        exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) hk
      have h2 : dist (δ (φ k) s) x ≤ ε := by rw [hsd]; exact hdt
      have h3 : dist (γ t0) x ≤ dist (γ s) x := isMinOn_iff.1 hmin s hs
      calc dist (γ t0) x ≤ dist (γ s) x := h3
        _ ≤ dist (γ s) (δ (φ k) s) + dist (δ (φ k) s) x := dist_triangle _ _ _
        _ ≤ ε + η := by linarith
  exact ⟨γ, hadm, fun γ' h' => hvar.trans (hLle γ' h')⟩

end MO259673

theorem OMA.solution : type_of% @OMA.S_mo_259673.main := by
  intro M hM hne hconn ε hε
  exact MO259673.exists_min M hM ε (MO259673.exists_adm M hM hne hconn ε hε)
