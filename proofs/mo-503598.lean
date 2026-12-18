import OMAStatements.S_mo_503598

open OMA.S_mo_503598
open Set MeasureTheory Function

namespace OMA.P_mo_503598

def rel : Setoid interval where
  r x y := ∃ q : ℚ, (x : ℝ) - (y : ℝ) = (q : ℝ)
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp⟩
    · rintro x y ⟨q, hq⟩
      exact ⟨-q, by push_cast; linarith⟩
    · rintro x y z ⟨q, hq⟩ ⟨r, hr⟩
      exact ⟨q + r, by push_cast; linarith⟩

noncomputable def V : Set ℝ :=
  range fun c : Quotient rel => (c.out : ℝ)

lemma Vsub : V ⊆ interval := by
  rintro x ⟨c, rfl⟩
  exact c.out.property

lemma Vuniq {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (h : ∃ q : ℚ, a - b = (q : ℝ)) : a = b := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have he : Quotient.mk rel c.out = Quotient.mk rel d.out := Quotient.sound h
  rw [Quotient.out_eq, Quotient.out_eq] at he
  rw [he]

lemma Vcover (x : ℝ) (hx : x ∈ interval) :
    ∃ q : ℚ, x - (q : ℝ) ∈ V := by
  let a : interval := ⟨x, hx⟩
  let c := Quotient.mk rel a
  have he : Quotient.mk rel a = Quotient.mk rel c.out :=
    (Quotient.out_eq c).symm
  have hr : rel.r a c.out := Quotient.exact he
  obtain ⟨q, hq⟩ := hr
  refine ⟨q, c, ?_⟩
  change x - (c.out : ℝ) = (q : ℝ) at hq
  linarith

lemma rectBorel (a b c d : ℝ) :
    @MeasurableSet _ (borel (ℝ × ℝ)) (Ico a b ×ˢ Ico c d) :=
  prod_le_borel_prod _ (measurableSet_Ico.prod measurableSet_Ico)

end OMA.P_mo_503598

open OMA.P_mo_503598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503598.main) := by
  classical
  rintro ⟨m, n, μ, ν, ⟨hm, hmvol⟩, ⟨hn, hnvol⟩, htrans, hcav⟩
  let L : Set ℝ := Ico 0 (1/2)
  let U : Set ℝ := Ico (1/2) 1
  have hL : @MeasurableSet _ (borel ℝ) L := measurableSet_Ico
  have hU : @MeasurableSet _ (borel ℝ) U := measurableSet_Ico
  have hLU : μ L = μ U := by
    rw [hmvol L hL, hmvol U hU]
    change volume (Ico (0 : ℝ) (1/2)) = volume (Ico (1/2 : ℝ) 1)
    rw [Real.volume_Ico, Real.volume_Ico]
    congr 1
    ring
  have hLs : L ⊆ interval := by
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hUs : U ⊆ interval := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  let E := interval ×ˢ L
  let F := V ×ˢ L ∪ (interval \ V) ×ˢ U
  have hEB : @MeasurableSet _ (borel (ℝ × ℝ)) E := rectBorel 0 1 0 (1/2)
  have hE : @MeasurableSet _ n E := hn _ hEB
  have hEs : E ⊆ interval ×ˢ interval := prod_mono subset_rfl hLs
  have hFs : F ⊆ interval ×ˢ interval :=
    union_subset (prod_mono Vsub hLs) (prod_mono diff_subset hUs)
  have hsec : ∀ x, @MeasurableSet _ m (sectionAt E x) ∧
      @MeasurableSet _ m (sectionAt F x) ∧
      μ (sectionAt E x) = μ (sectionAt F x) := by
    intro x
    by_cases hx : x ∈ V
    · have hi := Vsub hx
      have e : sectionAt E x = L := by ext y; simp [sectionAt, E, hi]
      have f : sectionAt F x = L := by ext y; simp [sectionAt, F, hi, hx]
      rw [e, f]
      exact ⟨hm _ hL, hm _ hL, rfl⟩
    · by_cases hi : x ∈ interval
      · have e : sectionAt E x = L := by ext y; simp [sectionAt, E, hi]
        have f : sectionAt F x = U := by ext y; simp [sectionAt, F, hi, hx]
        rw [e, f]
        exact ⟨hm _ hL, hm _ hU, hLU⟩
      · have e : sectionAt E x = ∅ := by ext y; simp [sectionAt, E, hi]
        have f : sectionAt F x = ∅ := by ext y; simp [sectionAt, F, hi, hx]
        rw [e, f]
        exact ⟨@MeasurableSet.empty _ m, @MeasurableSet.empty _ m, rfl⟩
  have hF := (hcav E F hEs hFs hE hsec).1
  have hI : E ∩ F = V ×ˢ L := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [E, F, mem_inter_iff, mem_prod, mem_union, mem_diff]
    constructor
    · rintro ⟨⟨hi, hl⟩, hv | hu⟩
      · exact hv
      · exfalso
        have h1 : y < (1/2 : ℝ) := hl.2
        have h2 : (1/2 : ℝ) ≤ y := hu.2.1
        linarith
    · intro h
      exact ⟨⟨Vsub h.1, h.2⟩, Or.inl h⟩
  have hVL : @MeasurableSet _ n (V ×ˢ L) := hI ▸ hE.inter hF
  let T : ℚ → Set (ℝ × ℝ) := fun q => translate (q : ℝ) (V ×ˢ L)
  have hT (q : ℚ) : @MeasurableSet _ n (T q) ∧ ν (T q) = ν (V ×ˢ L) :=
    htrans (q : ℝ) (V ×ˢ L) hVL
  have hd : Pairwise (Disjoint on T) := by
    intro q r hqr
    change Disjoint (T q) (T r)
    rw [Set.disjoint_left]
    intro p hp hpr
    change p.1 - (q : ℝ) ∈ V ∧ p.2 ∈ L at hp
    change p.1 - (r : ℝ) ∈ V ∧ p.2 ∈ L at hpr
    have he := Vuniq hp.1 hpr.1 ⟨r-q, by push_cast; ring⟩
    exact hqr (Rat.cast_injective (by linarith : (q : ℝ) = (r : ℝ)))
  let J := Icc (-1 : ℚ) 1
  letI : Infinite J := Set.Icc.infinite (by norm_num : (-1 : ℚ) < 1)
  have hbound : (⋃ q : J, T q) ⊆ Ico (-1 : ℝ) 2 ×ˢ L := by
    intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.mp hp
    change p.1 - (q.1 : ℝ) ∈ V ∧ p.2 ∈ L at hq
    have hi := Vsub hq.1
    have hqlo : (-1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.property.1
    have hqhi : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.property.2
    exact ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩, hq.2⟩
  have hfin : ν (Ico (-1 : ℝ) 2 ×ˢ L) < ⊤ := by
    rw [hnvol _ (rectBorel (-1) 2 0 (1/2))]
    simp [areaMeasure, Measure.prod_prod, L, Real.volume_Ico]
    <;> norm_num
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hpos : ν E ≠ 0 := by
    rw [hnvol _ hEB]
    simp [E, interval, areaMeasure, Measure.prod_prod, L, Real.volume_Ico]
    <;> norm_num
  letI : MeasurableSpace (ℝ × ℝ) := n
  have hzero : ν (V ×ˢ L) = 0 := by
    by_contra hne
    have he := measure_iUnion (μ := ν)
      (f := fun q : J => T q)
      (fun i j hij => hd (fun h => hij (Subtype.ext h)))
      (fun q => (hT q).1)
    simp_rw [show ∀ q : J, ν (T q) = ν (V ×ˢ L) from fun q => (hT q).2] at he
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at he
    have hb := measure_mono (μ := ν) hbound
    rw [he] at hb
    exact (not_le_of_gt hfin) hb
  have hcov : E ⊆ ⋃ q : ℚ, T q := by
    intro p hp
    obtain ⟨q, hq⟩ := Vcover p.1 hp.1
    exact mem_iUnion.mpr ⟨q, hq, hp.2⟩
  exact hpos (measure_mono_null hcov (measure_iUnion_null fun q =>
    (hT q).2.trans hzero))
