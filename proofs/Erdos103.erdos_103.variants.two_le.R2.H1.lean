import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R2

-- Credit: @bigdegenenergy

open Filter EuclideanGeometry Erdos103

private theorem replacePoint {n : ℕ} {A : Finset ℝ²} {p y : ℝ²}
    (hA : IsMinimiser n A) (hp : p ∈ A)
    (hy : ∀ a ∈ A.erase p, 1 < dist y a ∧ dist y a < Metric.diam (A : Set ℝ²)) :
    IsMinimiser n (insert y (A.erase p)) := by
  classical
  let B := insert y (A.erase p)
  obtain ⟨⟨hcard, hsep⟩, hmin⟩ := hA
  have hyn : y ∉ A.erase p := by
    intro hm
    have hlt := (hy y hm).1
    rw [dist_self] at hlt
    exact (by norm_num : ¬ (1 : ℝ) < 0) hlt
  have hBcard : B.card = n := by
    rw [show B = insert y (A.erase p) from rfl, Finset.card_insert_of_notMem hyn,
      ← Finset.card_insert_of_notMem (Finset.notMem_erase p A), Finset.insert_erase hp, hcard]
  have hedist (a b : ℝ²) : (1 : ENNReal) ≤ edist a b ↔ 1 ≤ dist a b := by
    rw [edist_dist, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  have hpairs : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      1 ≤ dist a b ∧ dist a b ≤ Metric.diam (A : Set ℝ²) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with e | haOld
    · subst a
      rcases Finset.mem_insert.mp hb with e | hbOld
      · exact (hab e.symm).elim
      · exact ⟨(hy b hbOld).1.le, (hy b hbOld).2.le⟩
    · rcases Finset.mem_insert.mp hb with e | hbOld
      · subst b
        rw [dist_comm]
        exact ⟨(hy a haOld).1.le, (hy a haOld).2.le⟩
      · have haA := Finset.mem_of_mem_erase haOld
        have hbA := Finset.mem_of_mem_erase hbOld
        exact ⟨(hedist a b).mp (hsep haA hbA hab),
          Metric.dist_le_diam_of_mem A.finite_toSet.isBounded haA hbA⟩
  have hBsep : B ∈ separatedSets n := by
    refine ⟨hBcard, ?_⟩
    intro a ha b hb hab
    exact (hedist a b).mpr (hpairs a ha b hb hab).1
  have hBdiam : Metric.diam (B : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro a ha b hb
    by_cases hab : a = b
    · simpa [hab] using (Metric.diam_nonneg (s := (A : Set ℝ²)))
    · exact (hpairs a ha b hb hab).2
  exact ⟨hBsep, isMinOn_iff.mpr fun C hC => hBdiam.trans (isMinOn_iff.mp hmin C hC)⟩

theorem OMA.solution : OMA.R_Erdos103_erdos_103_variants_two_le_R2.H1 := by
  classical
  intro n hn A hA p hp hslack
  have hcard : A.card = n := hA.1.1
  have hnt : A.Nontrivial := Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q, hq⟩ := hnt.erase_nonempty (a := p)
  have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
  let x : ℝ → ℝ² := fun t => t • (p - q) + q
  have hx1 : x 1 = p := by simp [x]
  have hxc : Continuous x := (continuous_id.smul continuous_const).add continuous_const
  have hnear : ∀ᶠ t in nhds (1 : ℝ), ∀ a ∈ A.erase p,
      1 < dist (x t) a ∧ dist (x t) a < Metric.diam (A : Set ℝ²) := by
    apply (eventually_all_finset (A.erase p)).2
    intro a ha
    have hmem : dist (x 1) a ∈ Set.Ioo 1 (Metric.diam (A : Set ℝ²)) := by
      rw [hx1]
      exact hslack a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1
    exact (isOpen_Ioo.preimage (hxc.dist continuous_const)).mem_nhds hmem
  obtain ⟨l, u, hlu, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  -- On the ray past p, the distance from q is proportional to the parameter.
  let bad : Finset ℝ := A.biUnion fun a => A.image fun b => dist a b / dist p q
  obtain ⟨t, ht, htbad⟩ := (Set.Ioo_infinite hlu.2).exists_notMem_finset bad
  have htpos : 0 < t := zero_lt_one.trans ht.1
  have hnew := hu (show t ∈ Set.Ioo l u from ⟨hlu.1.trans ht.1, ht.2⟩)
  let B := insert (x t) (A.erase p)
  refine ⟨B, replacePoint hA hp hnew, ?_⟩
  have hscale : dist (x t) q = t * dist p q := by
    change dist (t • (p - q) + q) q = _
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      ← dist_eq_norm]
  rintro ⟨f, hf⟩
  have hxB : x t ∈ (B : Set ℝ²) := Finset.mem_insert_self _ _
  have hqB : q ∈ (B : Set ℝ²) := Finset.mem_insert_of_mem hq
  rw [← hf] at hxB hqB
  obtain ⟨a, ha, hae⟩ := hxB
  obtain ⟨b, hb, hbe⟩ := hqB
  have hdist : dist a b = t * dist p q := by
    calc
      dist a b = dist (f a) (f b) := (f.dist_eq a b).symm
      _ = dist (x t) q := by rw [hae, hbe]
      _ = t * dist p q := hscale
  have hdpq : dist p q ≠ 0 := ne_of_gt (dist_pos.mpr hqne.symm)
  exact htbad (Finset.mem_biUnion.mpr ⟨a, ha,
    Finset.mem_image.mpr ⟨b, hb, (div_eq_iff hdpq).mpr hdist⟩⟩)
