import OMAStatements.S_mo_336246

open Set Manifold

private lemma pathELength_eq_riemannianEDist_of_subinterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [∀ x : M, ENorm (TangentSpace I x)]
    [∀ x : M, ENormSMulClass ℝ (TangentSpace I x)]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    {p q : M} {γ : ℝ → M} {a b s s' : ℝ}
    (hp : γ a = p) (hq : γ b = q)
    (hγ : CMDiff[Icc a b] ⊤ γ)
    (hlen : pathELength I γ a b = riemannianEDist I p q)
    (hfin : riemannianEDist I p q ≠ ⊤)
    (has : a ≤ s) (hss' : s ≤ s') (hs'b : s' ≤ b) :
    pathELength I γ s s' = riemannianEDist I (γ s) (γ s') := by
  have hd1 : riemannianEDist I (γ a) (γ s) ≤ pathELength I γ a s :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc le_rfl (hss'.trans hs'b))).of_le le_top) rfl rfl has
  have hd2 : riemannianEDist I (γ s) (γ s') ≤ pathELength I γ s s' :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc has hs'b)).of_le le_top) rfl rfl hss'
  have hd3 : riemannianEDist I (γ s') (γ b) ≤ pathELength I γ s' b :=
    riemannianEDist_le_pathELength
      ((hγ.mono (Icc_subset_Icc (has.trans hss') le_rfl)).of_le le_top) rfl rfl hs'b
  have hl : pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b =
      riemannianEDist I p q := by
    rw [pathELength_add has hss', pathELength_add (has.trans hss') hs'b, hlen]
  have htri : riemannianEDist I p q ≤
      riemannianEDist I (γ a) (γ s) + riemannianEDist I (γ s) (γ s') +
        riemannianEDist I (γ s') (γ b) := by
    rw [← hp, ← hq]
    exact riemannianEDist_triangle.trans (add_le_add_left riemannianEDist_triangle _)
  have hfin13 : pathELength I γ a s + pathELength I γ s' b ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [← hl]
    calc pathELength I γ a s + pathELength I γ s' b
        = pathELength I γ a s + 0 + pathELength I γ s' b := by simp
      _ ≤ pathELength I γ a s + pathELength I γ s s' + pathELength I γ s' b :=
          add_le_add (add_le_add le_rfl bot_le) le_rfl
  have hle : (pathELength I γ a s + pathELength I γ s' b) + pathELength I γ s s' ≤
      (pathELength I γ a s + pathELength I γ s' b) + riemannianEDist I (γ s) (γ s') := by
    rw [add_right_comm (pathELength I γ a s) (pathELength I γ s' b), hl,
      add_right_comm (pathELength I γ a s) (pathELength I γ s' b)]
    exact htri.trans (add_le_add (add_le_add hd1 le_rfl) hd3)
  exact le_antisymm ((ENNReal.add_le_add_iff_left hfin13).mp hle) hd2

theorem OMA.solution : type_of% @OMA.S_mo_336246.main := by
  intro E _ _ H _ I M _ _ _ _ _ _ _ p q γ a b hab hp hq hγ hlen hfin r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  let t : Fin (r + 1) → ℝ := fun k => a + ((k : ℕ) : ℝ) / (r : ℝ) * (b - a)
  have ht0 : t 0 = a := by simp [t]
  have htr : t ⟨r, Nat.lt_succ_self r⟩ = b := by
    simp only [t]
    rw [div_self hr_ne, one_mul]
    ring
  have ht_mono : Monotone t := fun i j hij => by
    have hdiv : ((i : ℕ) : ℝ) / (r : ℝ) ≤ ((j : ℕ) : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (le_of_lt hr_pos)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hab))
  have ht_ge_a : ∀ k : Fin (r + 1), a ≤ t k := fun k => ht0 ▸ ht_mono (Fin.zero_le k)
  have ht_le_b : ∀ k : Fin (r + 1), t k ≤ b := fun k =>
    htr ▸ ht_mono (Nat.le_of_lt_succ k.isLt)
  refine ⟨t, ht0, htr, fun i => ht_mono (Nat.le_succ i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hγ.mono (Icc_subset_Icc (ht_ge_a i.castSucc) (ht_le_b i.succ)),
      fun s hs s' hs' hss' => ?_⟩
    exact pathELength_eq_riemannianEDist_of_subinterval I hp hq hγ hlen hfin
      ((ht_ge_a i.castSucc).trans hs.1) hss' (hs'.2.trans (ht_le_b i.succ))
  · intro i _
    refine ⟨⟨t i.succ, ⟨ht_mono (Nat.le_succ i), le_rfl⟩, rfl⟩,
      ⟨t i.succ, ⟨le_rfl, ht_mono (Nat.le_succ (i + 1))⟩, rfl⟩⟩
  · intro _
    exact ⟨t 0, ⟨le_rfl, ht_mono (Nat.zero_le 1)⟩, by rw [ht0, hp]⟩
  · intro _
    exact ⟨t ⟨r, Nat.lt_succ_self r⟩, ⟨ht_mono (Nat.sub_le r 1), le_rfl⟩, by rw [htr, hq]⟩
  · rw [← Set.image_iUnion]
    congr 1
    apply Set.Subset.antisymm
    · exact iUnion_subset fun i => Icc_subset_Icc (ht_ge_a i.castSucc) (ht_le_b i.succ)
    · intro x hx
      by_cases hxb : x = b
      · subst hxb
        refine mem_iUnion.mpr ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, ?_, ?_⟩
        · exact ht_le_b _
        · have heq : (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r).succ =
              ⟨r, Nat.lt_succ_self r⟩ := by
            ext
            simp [Nat.sub_add_cancel hr]
          rw [heq, htr]
      · have hlt : x < b := lt_of_le_of_ne hx.2 hxb
        have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_lt hx.1 hlt)
        let u : ℝ := (x - a) / (b - a) * (r : ℝ)
        have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (le_of_lt hba))
          (le_of_lt hr_pos)
        have hu_lt : u < (r : ℝ) := by
          have h1 : (x - a) / (b - a) < 1 := (div_lt_one hba).mpr (sub_lt_sub_right hlt a)
          exact (mul_lt_mul_of_pos_right h1 hr_pos).trans_eq (one_mul _)
        have hm_lt : Nat.floor u < r := (Nat.floor_lt hu_nn).mpr hu_lt
        refine mem_iUnion.mpr ⟨⟨Nat.floor u, hm_lt⟩, ?_, ?_⟩
        · have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nn
          have h2 : (Nat.floor u : ℝ) / (r : ℝ) * (b - a) ≤ x - a := by
            have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hr_pos)
            have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hba)
            have hsimp : u / (r : ℝ) * (b - a) = x - a := by
              dsimp only [u]
              field_simp [hr_ne, ne_of_gt hba]
            linarith
          show a + ((Nat.floor u : ℕ) : ℝ) / (r : ℝ) * (b - a) ≤ x
          linarith
        · have h1 : u < ((Nat.floor u + 1 : ℕ) : ℝ) := by
            push_cast
            exact Nat.lt_floor_add_one u
          have h2 : x - a ≤ ((Nat.floor u + 1 : ℕ) : ℝ) / (r : ℝ) * (b - a) := by
            have hdiv := div_le_div_of_nonneg_right (le_of_lt h1) (le_of_lt hr_pos)
            have hmul := mul_le_mul_of_nonneg_right hdiv (le_of_lt hba)
            have hsimp : u / (r : ℝ) * (b - a) = x - a := by
              dsimp only [u]
              field_simp [hr_ne, ne_of_gt hba]
            linarith
          show x ≤ a + ((Nat.floor u + 1 : ℕ) : ℝ) / (r : ℝ) * (b - a)
          linarith
