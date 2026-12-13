import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1

-- Adapted from the Apache-2.0 open batch PR #188847 by irreg.

namespace ArcAux

open Set

variable {X : Type} [MetricSpace X] (f : ℝ → X)

def Good (A : Set ℝ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a < b → (∀ t, a < t → t < b → t ∉ A) → f a = f b

def Adm : Set (Set ℝ) :=
  {A | IsClosed A ∧ A ⊆ Icc 0 1 ∧ (0:ℝ) ∈ A ∧ (1:ℝ) ∈ A ∧ Good f A}

lemma sSup_mem_closed {s : Set ℝ} (hs : IsClosed s) {a c : ℝ} (ha : a ∈ s) (hac : a ≤ c) :
    sSup (s ∩ Icc a c) ∈ s ∩ Icc a c :=
  (hs.inter isClosed_Icc).csSup_mem ⟨a, ha, le_refl a, hac⟩ (bddAbove_Icc.mono inter_subset_right)

lemma sInf_mem_closed {s : Set ℝ} (hs : IsClosed s) {b c : ℝ} (hb : b ∈ s) (hcb : c ≤ b) :
    sInf (s ∩ Icc c b) ∈ s ∩ Icc c b :=
  (hs.inter isClosed_Icc).csInf_mem ⟨b, hb, hcb, le_refl b⟩ (bddBelow_Icc.mono inter_subset_right)

lemma chain_lb (hf : Continuous f) (c : Set (Set ℝ)) (hcS : c ⊆ Adm f)
    (hc : IsChain (· ⊆ ·) c) : ∃ lb ∈ Adm f, ∀ s ∈ c, lb ⊆ s := by
  refine ⟨Icc 0 1 ∩ ⋂₀ c, ⟨isClosed_Icc.inter (isClosed_sInter fun s hs => (hcS hs).1),
    inter_subset_left, ⟨⟨le_refl _, zero_le_one⟩, fun s hs => (hcS hs).2.2.1⟩,
    ⟨⟨zero_le_one, le_refl _⟩, fun s hs => (hcS hs).2.2.2.1⟩, ?_⟩,
    fun s hs => inter_subset_right.trans (sInter_subset_of_mem hs)⟩
  intro a ha b hb hab hgap
  rcases c.eq_empty_or_nonempty with hce | hcne
  · exfalso
    apply hgap ((a+b)/2) (by linarith) (by linarith)
    refine ⟨⟨by linarith [ha.1.1, hb.1.1], by linarith [ha.1.2, hb.1.2]⟩, ?_⟩
    rw [hce]; exact fun s hs => absurd hs (notMem_empty s)
  by_contra hne
  set ε := dist (f a) (f b) / 3 with hε
  have hεpos : 0 < ε := by have := dist_pos.mpr hne; positivity
  obtain ⟨δa, hδa, hda⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := a)) ε hεpos
  obtain ⟨δb, hδb, hdb⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := b)) ε hεpos
  set η := min (min δa δb) ((b - a)/2) / 2 with hη
  have hη0 : 0 < η := by
    have : 0 < min (min δa δb) ((b - a)/2) := lt_min (lt_min hδa hδb) (by linarith)
    positivity
  have hηa : η < δa := by
    have := min_le_left (min δa δb) ((b - a)/2); have := min_le_left δa δb; linarith
  have hηb : η < δb := by
    have := min_le_left (min δa δb) ((b - a)/2); have := min_le_right δa δb; linarith
  have hηab : a + η < b - η := by
    have := min_le_right (min δa δb) ((b - a)/2); linarith
  have hK : IsCompact (Icc (a + η) (b - η)) := isCompact_Icc
  have : Nonempty c := hcne.to_subtype
  obtain ⟨⟨s, hs⟩, hsK⟩ := hK.elim_directed_cover (fun i : c => (i.1 : Set ℝ)ᶜ)
    (fun i => (hcS i.2).1.isOpen_compl) (by
      intro k hk
      have hk' : k ∉ Icc 0 1 ∩ ⋂₀ c := fun h' =>
        hgap k (by linarith [hk.1]) (by linarith [hk.2]) h'
      have hk01 : k ∈ Icc (0:ℝ) 1 :=
        ⟨by linarith [hk.1, ha.1.1], by linarith [hk.2, hb.1.2]⟩
      have : k ∉ ⋂₀ c := fun h' => hk' ⟨hk01, h'⟩
      rw [mem_sInter] at this
      push Not at this
      obtain ⟨t, ht, hkt⟩ := this
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hkt⟩) (by
      intro i j
      rcases hc.total i.2 j.2 with h | h
      · exact ⟨i, le_refl _, compl_subset_compl.mpr h⟩
      · exact ⟨j, compl_subset_compl.mpr h, le_refl _⟩)
  have hsA := hcS hs
  have has : a ∈ s := ha.2 s hs
  have hbs : b ∈ s := hb.2 s hs
  obtain ⟨ha's, ha'1, ha'2⟩ := sSup_mem_closed hsA.1 has (show a ≤ a + η by linarith)
  obtain ⟨hb's, hb'1, hb'2⟩ := sInf_mem_closed hsA.1 hbs (show b - η ≤ b by linarith)
  have heq := hsA.2.2.2.2 _ ha's _ hb's (by linarith) (by
    intro t ht1 ht2 hts
    by_cases h1 : t ≤ a + η
    · have : t ≤ sSup (s ∩ Icc a (a + η)) :=
        le_csSup (bddAbove_Icc.mono inter_subset_right) ⟨hts, by linarith, h1⟩
      linarith
    · by_cases h2 : b - η ≤ t
      · have : sInf (s ∩ Icc (b - η) b) ≤ t :=
          csInf_le (bddBelow_Icc.mono inter_subset_right) ⟨hts, h2, by linarith⟩
        linarith
      · exact hsK ⟨by linarith, by linarith⟩ hts)
  have d1 := hda (show dist (sSup (s ∩ Icc a (a + η))) a < δa by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have d2 := hdb (show dist (sInf (s ∩ Icc (b - η) b)) b < δb by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [heq] at d1
  have := dist_triangle (f a) (f (sInf (s ∩ Icc (b - η) b))) (f b)
  rw [dist_comm] at d1
  linarith

section Min

variable {f} {A : Set ℝ} (hA : A ∈ Adm f) (hmin : ∀ B ∈ Adm f, B ⊆ A → A ⊆ B)
include hA hmin

lemma keyK {s t : ℝ} (hs : s ∈ A) (ht : t ∈ A) (hst : s < t) (hf : f s = f t) :
    ∀ z, s < z → z < t → z ∉ A := by
  intro z hz1 hz2 hzA
  have hB : A \ Ioo s t ∈ Adm f := by
    refine ⟨hA.1.inter isOpen_Ioo.isClosed_compl, sdiff_subset.trans hA.2.1,
      ⟨hA.2.2.1, fun h => by linarith [h.1, (hA.2.1 hs).1]⟩,
      ⟨hA.2.2.2.1, fun h => by linarith [h.2, (hA.2.1 ht).2]⟩, ?_⟩
    intro a ha b hb hab hgap
    by_cases hgA : ∀ w, a < w → w < b → w ∉ A
    · exact hA.2.2.2.2 a ha.1 b hb.1 hab hgA
    push Not at hgA
    obtain ⟨w, hw1, hw2, hwA⟩ := hgA
    have hwst : w ∈ Ioo s t := by
      by_contra h; exact hgap w hw1 hw2 ⟨hwA, h⟩
    have has : a ≤ s := by
      by_contra h; exact ha.2 ⟨by linarith, by linarith [hwst.2]⟩
    have hbt : t ≤ b := by
      by_contra h; exact hb.2 ⟨by linarith [hwst.1], by linarith⟩
    have has' : a = s := by
      by_contra h
      exact hgap s (lt_of_le_of_ne has h) (by linarith [hwst.1]) ⟨hs, fun h' => lt_irrefl s h'.1⟩
    have hbt' : b = t := by
      by_contra h
      exact hgap t (by linarith [hwst.2]) (lt_of_le_of_ne hbt (Ne.symm h))
        ⟨ht, fun h' => lt_irrefl t h'.2⟩
    rw [has', hbt']; exact hf
  have := hmin _ hB sdiff_subset hzA
  exact this.2 ⟨hz1, hz2⟩

lemma noiso {z : ℝ} (hz : z ∈ A) (hz0 : 0 < z) (hz1 : z < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ A, w ≠ z ∧ |w - z| < ε := by
  by_contra hcon
  push Not at hcon
  set δ := min (ε/2) z with hδ
  set δ' := min (ε/2) (1 - z) with hδ'
  have hδ0 : 0 < δ := lt_min (by linarith) hz0
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδe : δ ≤ ε/2 := min_le_left _ _
  have hδ'e : δ' ≤ ε/2 := min_le_left _ _
  have hδz : δ ≤ z := min_le_right _ _
  have hδ'z : δ' ≤ 1 - z := min_le_right _ _
  obtain ⟨huA, hu1, hu2⟩ := sSup_mem_closed hA.1 hA.2.2.1 (show (0:ℝ) ≤ z - δ by linarith)
  obtain ⟨hvA, hv1, hv2⟩ := sInf_mem_closed hA.1 hA.2.2.2.1 (show z + δ' ≤ 1 by linarith)
  have g1 := hA.2.2.2.2 _ huA z hz (by linarith) (by
    intro t ht1 ht2 htA
    by_cases h : t ≤ z - δ
    · have : t ≤ sSup (A ∩ Icc 0 (z - δ)) :=
        le_csSup (bddAbove_Icc.mono inter_subset_right) ⟨htA, (hA.2.1 htA).1, h⟩
      linarith
    · have := hcon t htA (ne_of_lt ht2); rw [abs_of_neg (by linarith)] at this; linarith)
  have g2 := hA.2.2.2.2 z hz _ hvA (by linarith) (by
    intro t ht1 ht2 htA
    by_cases h : z + δ' ≤ t
    · have : sInf (A ∩ Icc (z + δ') 1) ≤ t :=
        csInf_le (bddBelow_Icc.mono inter_subset_right) ⟨htA, h, (hA.2.1 htA).2⟩
      linarith
    · have := hcon t htA (ne_of_gt ht1); rw [abs_of_pos (by linarith)] at this; linarith)
  exact keyK hA hmin huA hvA (by linarith) (g1.trans g2) z (by linarith) (by linarith) hz

/-- right endpoints of gaps -/
def Rset (A : Set ℝ) : Set ℝ := {b | b ∈ A ∧ ∃ a ∈ A, a < b ∧ ∀ t, a < t → t < b → t ∉ A}

lemma leftacc {d : ℝ} (hd : d ∈ A) (hd0 : 0 < d) (hdR : d ∉ Rset A) {e : ℝ} (he : e < d) :
    ∃ w ∈ A, e < w ∧ w < d := by
  by_contra hcon
  push Not at hcon
  set e' := max e 0
  obtain ⟨huA, hu1, hu2⟩ := sSup_mem_closed hA.1 hA.2.2.1 (show (0:ℝ) ≤ e' from le_max_right _ _)
  apply hdR
  refine ⟨hd, _, huA, by linarith [max_lt he hd0], ?_⟩
  intro t ht1 ht2 htA
  by_cases h : t ≤ e'
  · have : t ≤ sSup (A ∩ Icc 0 e') :=
      le_csSup (bddAbove_Icc.mono inter_subset_right) ⟨htA, (hA.2.1 htA).1, h⟩
    linarith
  · have := hcon t htA (by linarith [le_max_left e 0]); linarith

lemma notR_between {z z' : ℝ} (hz : z ∈ A) (hz' : z' ∈ A) (hzz : z < z') (hz0 : 0 < z)
    (hz1 : z' < 1) : ∃ w ∈ A, w ∉ Rset A ∧ z ≤ w ∧ w ≤ z' := by
  by_cases hR : z' ∈ Rset A
  · obtain ⟨-, u, huA, huz, hgap⟩ := hR
    have hzu : z ≤ u := by
      by_contra h; exact hgap z (by linarith) hzz hz
    refine ⟨u, huA, ?_, hzu, huz.le⟩
    rintro ⟨-, u0, hu0A, hu0u, hgap0⟩
    obtain ⟨w, hwA, hwne, hw⟩ := noiso hA hmin huA (by linarith) (by linarith)
      (show 0 < min (u - u0) (z' - u) from lt_min (by linarith) (by linarith))
    rw [abs_lt] at hw
    rcases lt_or_gt_of_ne hwne with h | h
    · exact hgap0 w (by linarith [min_le_left (u - u0) (z' - u)]) h hwA
    · exact hgap w h (by linarith [min_le_right (u - u0) (z' - u)]) hwA
  · exact ⟨z', hz', hR, hzz.le, le_refl _⟩

end Min

def Eset (A : Set ℝ) : Set ℝ := {w | w ∈ A ∧ w ∉ Rset A ∧ 0 < w ∧ w < 1}

section Dense

variable {f} {A : Set ℝ} (hA : A ∈ Adm f) (hmin : ∀ B ∈ Adm f, B ⊆ A → A ⊆ B)
  {D0 : Set ℝ} (hD0E : D0 ⊆ Eset A) (hED0 : Eset A ⊆ closure D0)
include hA hmin hD0E hED0

lemma E_between {z a b : ℝ} (hz : z ∈ A) (haz : a < z) (hzb : z < b) (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ d ∈ D0, a < d ∧ d < b := by
  set ε := min (min (z - a) (b - z)) (min z (1 - z)) with hε
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (lt_min hz0 (by linarith))
  have e1 : ε ≤ z - a := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ b - z := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ z := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ 1 - z := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨w', hw'A, hw'ne, hw'⟩ := noiso hA hmin hz hz0 hz1 hε0
  rw [abs_lt] at hw'
  have hE : ∃ w ∈ Eset A, a < w ∧ w < b := by
    rcases lt_or_gt_of_ne hw'ne with h | h
    · obtain ⟨w, hwA, hwR, hw1, hw2⟩ := notR_between hA hmin hw'A hz h (by linarith) hz1
      exact ⟨w, ⟨hwA, hwR, by linarith, by linarith⟩, by linarith, by linarith⟩
    · obtain ⟨w, hwA, hwR, hw1, hw2⟩ := notR_between hA hmin hz hw'A h hz0 (by linarith)
      exact ⟨w, ⟨hwA, hwR, by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨w, hwE, hw1, hw2⟩ := hE
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.mp (hED0 hwE) (min (w - a) (b - w))
    (lt_min (by linarith) (by linarith))
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨d, hdD, by linarith [min_le_left (w - a) (b - w), hd.2],
    by linarith [min_le_right (w - a) (b - w), hd.1]⟩

lemma three {z t1 t2 : ℝ} (hz : z ∈ A) (h1 : t1 < z) (h2 : z < t2) (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ d0 d1, d0 ∈ D0 ∧ d1 ∈ D0 ∧ (∃ d' ∈ D0, d0 < d') ∧ (∃ d' ∈ D0, d1 < d') ∧
      t1 < d0 ∧ d0 < d1 ∧ d1 < t2 := by
  obtain ⟨d2, hd2, hd21, hd22⟩ := E_between hA hmin hD0E hED0 hz h1 h2 hz0 hz1
  obtain ⟨hd2A, hd2R, hd20, hd21'⟩ := hD0E hd2
  obtain ⟨w, hwA, hw1, hw2⟩ := leftacc hA hmin hd2A hd20 hd2R (show max t1 0 < d2 from max_lt hd21 hd20)
  obtain ⟨d1, hd1, hd11, hd12⟩ := E_between hA hmin hD0E hED0 hwA hw1 hw2
    (by linarith [le_max_right t1 0]) (by linarith)
  obtain ⟨hd1A, hd1R, hd10, hd11'⟩ := hD0E hd1
  obtain ⟨w2, hw2A, hw21, hw22⟩ := leftacc hA hmin hd1A hd10 hd1R (show max t1 0 < d1 by
    linarith [le_max_left t1 0, le_max_right t1 0])
  obtain ⟨d0, hd0, hd01, hd02⟩ := E_between hA hmin hD0E hED0 hw2A hw21 hw22
    (by linarith [le_max_right t1 0]) (by linarith)
  exact ⟨d0, d1, hd0, hd1, ⟨d1, hd1, hd02⟩, ⟨d2, hd2, hd12⟩,
    by linarith [le_max_left t1 0], hd02, by linarith⟩

end Dense

section Phi

variable {f} {A : Set ℝ} (hA : A ∈ Adm f) (hmin : ∀ B ∈ Adm f, B ⊆ A → A ⊆ B)
  {D0 : Set ℝ} (hD0E : D0 ⊆ Eset A) (hED0 : Eset A ⊆ closure D0)
include hA hmin hD0E hED0

lemma phi_exists (hxy : f 0 ≠ f 1) (hD0c : D0.Countable) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ t1 ∈ A, ∀ t2 ∈ A, t1 < t2 → (∃ z ∈ A, t1 < z ∧ z < t2) → φ t1 < φ t2) ∧
      (∀ a ∈ A, ∀ b ∈ A, a < b → (∀ t, a < t → t < b → t ∉ A) → φ a = φ b) ∧
      (∀ u ∈ Icc (0:ℝ) 1, ∃ s ∈ A, φ s = u) := by
  let D : Set ℝ := {d | d ∈ D0 ∧ ∃ d' ∈ D0, d < d'}
  have hDE : ∀ d ∈ D, d ∈ Eset A := fun d hd => hD0E hd.1
  have three' : ∀ z ∈ A, ∀ t1 t2 : ℝ, t1 < z → z < t2 → 0 < z → z < 1 →
      ∃ d0 ∈ D, ∃ d1 ∈ D, t1 < d0 ∧ d0 < d1 ∧ d1 < t2 := by
    intro z hz t1 t2 h1 h2 hz0 hz1
    obtain ⟨d0, d1, h0, h1', e0, e1, a1, a2, a3⟩ := three hA hmin hD0E hED0 hz h1 h2 hz0 hz1
    exact ⟨d0, ⟨h0, e0⟩, d1, ⟨h1', e1⟩, a1, a2, a3⟩
  have : Countable D := (hD0c.mono (fun d hd => hd.1)).to_subtype
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨hbA, hbR, hb0, hb1⟩ := hDE b b.2
    have hab' : (a:ℝ) < b := hab
    obtain ⟨w, hwA, hw1, hw2⟩ := leftacc hA hmin hbA hb0 hbR hab'
    have ha0 := (hDE a a.2).2.2.1
    obtain ⟨d0, hd0, d1, -, h1, h2, h3⟩ := three' w hwA a b hw1 hw2 (by linarith) (by linarith)
    exact ⟨⟨d0, hd0⟩, h1, show d0 < (b:ℝ) by linarith⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨haA, haR, ha0, ha1⟩ := hDE a a.2
    obtain ⟨w, hwA, hw1, hw2⟩ := leftacc hA hmin haA ha0 haR ha0
    obtain ⟨d0, hd0, d1, -, h1, h2, h3⟩ := three' w hwA 0 a hw1 hw2 hw1 (by linarith)
    exact ⟨⟨d0, hd0⟩, show d0 < (a:ℝ) by linarith⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨d', hd', had'⟩ := a.2.2
    obtain ⟨hdA, hdR, hd0, hd1⟩ := hD0E hd'
    have ha0 := (hDE a a.2).2.2.1
    obtain ⟨w, hwA, hw1, hw2⟩ := leftacc hA hmin hdA hd0 hdR had'
    obtain ⟨d0, hd0, d1, -, h1, h2, h3⟩ := three' w hwA a d' hw1 hw2 (by linarith) (by linarith)
    exact ⟨⟨d0, hd0⟩, show (a:ℝ) < d0 by linarith⟩⟩
  have : Nonempty D := by
    have : ∃ z ∈ A, 0 < z ∧ z < 1 := by
      by_contra h
      push Not at h
      exact hxy (hA.2.2.2.2 0 hA.2.2.1 1 hA.2.2.2.1 zero_lt_one
        (fun t ht1 ht2 htA => absurd (h t htA ht1) (not_le.mpr ht2)))
    obtain ⟨z, hzA, hz0, hz1⟩ := this
    obtain ⟨d0, hd0, -⟩ := three' z hzA 0 1 hz0 hz1 hz0 hz1
    exact ⟨⟨d0, hd0⟩⟩
  have : Nonempty (Ioo (0:ℚ) 1) := ⟨⟨1/2, by norm_num, by norm_num⟩⟩
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := D) (β := Ioo (0:ℚ) 1)
  let σ : D → ℝ := fun d => (((e d : Ioo (0:ℚ) 1) : ℚ) : ℝ)
  have hσ0 : ∀ d, 0 < σ d := fun d => by
    show (0:ℝ) < (((e d : Ioo (0:ℚ) 1) : ℚ) : ℝ)
    exact_mod_cast (e d).2.1
  have hσ1 : ∀ d, σ d < 1 := fun d => by
    show (((e d : Ioo (0:ℚ) 1) : ℚ) : ℝ) < 1
    exact_mod_cast (e d).2.2
  have hσlt : ∀ d d' : D, (d:ℝ) < d' → σ d < σ d' := fun d d' h => by
    have h' : d < d' := h
    have := e.lt_iff_lt.mpr h'
    have : ((e d : Ioo (0:ℚ) 1) : ℚ) < ((e d' : Ioo (0:ℚ) 1) : ℚ) := this
    show (((e d : Ioo (0:ℚ) 1) : ℚ) : ℝ) < (((e d' : Ioo (0:ℚ) 1) : ℚ) : ℝ)
    exact_mod_cast this
  have hσle : ∀ d d' : D, (d:ℝ) ≤ d' → σ d ≤ σ d' := fun d d' h => by
    rcases h.lt_or_eq with h | h
    · exact (hσlt d d' h).le
    · rw [show d = d' from Subtype.ext h]
  let S : ℝ → Set ℝ := fun t => insert (0:ℝ) (σ '' {d : D | (d:ℝ) ≤ t})
  have hSb : ∀ t, BddAbove (S t) := fun t => ⟨1, by
    rintro y (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact (hσ1 d).le⟩
  have hSn : ∀ t, (S t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let φ : ℝ → ℝ := fun t => sSup (S t)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => le_csSup (hSb t) (mem_insert _ _)
  have hφmono : Monotone φ := fun t t' h => csSup_le_csSup (hSb t') (hSn t) (by
    rintro y (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd h, rfl⟩)
  have hφle : ∀ (t : ℝ) (d : D), t < d → φ t ≤ σ d := fun t d h => csSup_le (hSn t) (by
    rintro y (rfl | ⟨d', hd', rfl⟩)
    · exact (hσ0 d).le
    · exact (hσlt d' d (lt_of_le_of_lt hd' h)).le)
  have hleφ : ∀ (t : ℝ) (d : D), (d:ℝ) ≤ t → σ d ≤ φ t := fun t d h =>
    le_csSup (hSb t) (mem_insert_of_mem _ ⟨d, h, rfl⟩)
  have hφd : ∀ d : D, φ d = σ d := fun d => le_antisymm (csSup_le (hSn _) (by
    rintro y (rfl | ⟨d', hd', rfl⟩)
    · exact (hσ0 d).le
    · exact hσle d' d hd')) (hleφ d d (le_refl _))
  have hφneg : ∀ t ≤ 0, φ t = 0 := fun t ht => le_antisymm (csSup_le (hSn t) (by
    rintro y (rfl | ⟨d', hd', rfl⟩)
    · exact le_refl _
    · exfalso; have := (hDE d' d'.2).2.2.1; have h2 : (d':ℝ) ≤ t := hd'; linarith)) (hφ0 t)
  have hφone : ∀ t, 1 ≤ t → φ t = 1 := fun t ht => le_antisymm (csSup_le (hSn t) (by
    rintro y (rfl | ⟨d', hd', rfl⟩)
    · exact zero_le_one
    · exact (hσ1 d').le)) (by
    apply le_of_forall_lt
    intro c hc
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max c 0 < 1 from max_lt hc zero_lt_one)
    have hr0 : (0:ℚ) < r := by exact_mod_cast (le_max_right c 0).trans_lt hr1
    have hr1' : r < (1:ℚ) := by exact_mod_cast hr2
    let d := e.symm ⟨r, hr0, hr1'⟩
    have hd : σ d = r := by simp [σ, d]
    have : σ d ≤ φ t := hleφ t d (by linarith [(hDE d d.2).2.2.2])
    linarith [le_max_left c 0])
  let ψ : ℝ → ℝ := fun t => φ t + min t 0 + max (t - 1) 0
  have hψmono : Monotone ψ := fun t t' h => by
    have := hφmono h
    have := min_le_min_right 0 h
    have := max_le_max_right 0 (show t - 1 ≤ t' - 1 by linarith)
    simp only [ψ]; linarith
  have hψdense : DenseRange ψ := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    by_cases hy0 : y ≤ 0
    · refine ⟨y, ?_⟩
      simp only [ψ, hφneg y hy0, min_eq_left hy0, max_eq_right (show y - 1 ≤ 0 by linarith)]
      simp [hε]
    by_cases hy1 : 1 ≤ y
    · refine ⟨y, ?_⟩
      simp only [ψ, hφone y hy1, min_eq_right (show 0 ≤ y by linarith),
        max_eq_left (show 0 ≤ y - 1 by linarith)]
      simp [hε]
    push Not at hy0 hy1
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show max (y - ε) 0 < min (y + ε) 1 from
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) zero_lt_one))
    have hr0 : (0:ℚ) < r := by exact_mod_cast (le_max_right _ 0).trans_lt hr1
    have hr1' : r < (1:ℚ) := by exact_mod_cast hr2.trans_le (min_le_right _ _)
    let d := e.symm ⟨r, hr0, hr1'⟩
    have hd : σ d = r := by simp [σ, d]
    obtain ⟨-, -, hd0, hd1⟩ := hDE d d.2
    refine ⟨d, ?_⟩
    simp only [ψ, hφd, hd, min_eq_right hd0.le, max_eq_right (show (d:ℝ) - 1 ≤ 0 by linarith)]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (y - ε) 0, min_le_left (y + ε) 1]
  have hψc : Continuous ψ := hψmono.continuous_of_denseRange hψdense
  have hψφ : ∀ t ∈ Icc (0:ℝ) 1, ψ t = φ t := fun t ht => by
    simp only [ψ, min_eq_right ht.1, max_eq_right (show t - 1 ≤ 0 by linarith [ht.2])]; ring
  refine ⟨ψ, hψc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hψφ 0 ⟨le_refl _, zero_le_one⟩]; exact hφneg 0 (le_refl _)
  · rw [hψφ 1 ⟨zero_le_one, le_refl _⟩]; exact hφone 1 (le_refl _)
  · intro t1 ht1 t2 ht2 h12 ⟨z, hz, hz1, hz2⟩
    rw [hψφ t1 (hA.2.1 ht1), hψφ t2 (hA.2.1 ht2)]
    have hz0 : 0 < z := by linarith [(hA.2.1 ht1).1]
    have hz1' : z < 1 := by linarith [(hA.2.1 ht2).2]
    obtain ⟨d0, hd0, d1, hd1, a1, a2, a3⟩ := three' z hz t1 t2 hz1 hz2 hz0 hz1'
    calc φ t1 ≤ σ ⟨d0, hd0⟩ := hφle t1 ⟨d0, hd0⟩ a1
      _ < σ ⟨d1, hd1⟩ := hσlt _ _ a2
      _ ≤ φ t2 := hleφ t2 ⟨d1, hd1⟩ a3.le
  · intro a ha b hb hab hgap
    rw [hψφ a (hA.2.1 ha), hψφ b (hA.2.1 hb)]
    apply le_antisymm (hφmono hab.le)
    apply csSup_le (hSn b)
    rintro y (rfl | ⟨d, hd, rfl⟩)
    · exact hφ0 a
    · apply hleφ a d
      obtain ⟨hdA, hdR, -, -⟩ := hDE d d.2
      by_contra h
      push Not at h
      rcases (show (d:ℝ) < b ∨ (d:ℝ) = b from hd.lt_or_eq) with h' | h'
      · exact hgap d h h' hdA
      · exact hdR ⟨hdA, a, ha, by rw [h']; exact hab, by rw [h']; exact hgap⟩
  · intro u hu
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le_one hψc.continuousOn
      (show u ∈ Icc (ψ 0) (ψ 1) by
        rw [hψφ 0 ⟨le_refl _, zero_le_one⟩, hψφ 1 ⟨zero_le_one, le_refl _⟩,
          hφneg 0 (le_refl _), hφone 1 (le_refl _)]; exact hu)
    obtain ⟨hsA, hs0, hst⟩ := sSup_mem_closed hA.1 hA.2.2.1 ht.1
    refine ⟨_, hsA, ?_⟩
    rw [← htu, hψφ _ (hA.2.1 hsA), hψφ t ht]
    apply le_antisymm (hφmono hst)
    apply csSup_le (hSn t)
    rintro y (rfl | ⟨d, hd, rfl⟩)
    · exact hφ0 _
    · exact hleφ _ d (le_csSup (bddAbove_Icc.mono inter_subset_right)
        ⟨(hDE d d.2).1, (hDE d d.2).2.2.1.le, hd⟩)

end Phi

theorem arc_of_fun (f : ℝ → X) (hf : Continuous f) (hxy : f 0 ≠ f 1) :
    ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧ γ 0 = f 0 ∧ γ 1 = f 1 ∧
      ∀ u, ∃ t ∈ Icc (0:ℝ) 1, γ u = f t := by
  obtain ⟨A, hAmin⟩ := zorn_superset (Adm f) (fun c hcS hc => chain_lb f hf c hcS hc)
  have hA : A ∈ Adm f := hAmin.prop
  have hmin : ∀ B ∈ Adm f, B ⊆ A → A ⊆ B := fun B hB h => hAmin.2 hB h
  obtain ⟨D0, hD0E, hD0c, hED0⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Eset A)).exists_countable_dense_subset
  obtain ⟨φ, hφc, hφ0, hφ1, hQ3, hQ4, hQ5⟩ := phi_exists hA hmin hD0E hED0 hxy hD0c
  have W1 : ∀ t1 ∈ A, ∀ t2 ∈ A, t1 < t2 → φ t1 = φ t2 → f t1 = f t2 := by
    intro t1 h1 t2 h2 h12 he
    by_cases h : ∃ z ∈ A, t1 < z ∧ z < t2
    · exact absurd he (hQ3 t1 h1 t2 h2 h12 h).ne
    · push Not at h
      exact hA.2.2.2.2 t1 h1 t2 h2 h12 (fun t ht1 ht2 htA => absurd (h t htA ht1) (not_le.mpr ht2))
  have W : ∀ t1 ∈ A, ∀ t2 ∈ A, φ t1 = φ t2 → f t1 = f t2 := by
    intro t1 h1 t2 h2 he
    rcases lt_trichotomy t1 t2 with h | h | h
    · exact W1 t1 h1 t2 h2 h he
    · rw [h]
    · exact (W1 t2 h2 t1 h1 h he.symm).symm
  have I1 : ∀ t1 ∈ A, ∀ t2 ∈ A, t1 < t2 → f t1 = f t2 → φ t1 = φ t2 := fun t1 h1 t2 h2 h12 he =>
    hQ4 t1 h1 t2 h2 h12 (keyK hA hmin h1 h2 h12 he)
  have I : ∀ t1 ∈ A, ∀ t2 ∈ A, f t1 = f t2 → φ t1 = φ t2 := by
    intro t1 h1 t2 h2 he
    rcases lt_trichotomy t1 t2 with h | h | h
    · exact I1 t1 h1 t2 h2 h he
    · rw [h]
    · exact (I1 t2 h2 t1 h1 h he.symm).symm
  choose θ hθA hθφ using fun u : unitInterval => hQ5 u.1 u.2
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset hA.1 hA.2.1
  refine ⟨fun u => f (θ u), ?_, ?_, ?_, ?_, ?_⟩
  · apply continuous_iff_isClosed.mpr
    intro F hF
    have : (fun u => f (θ u)) ⁻¹' F = Subtype.val ⁻¹' (φ '' (A ∩ f ⁻¹' F)) := by
      ext u
      constructor
      · intro h
        exact ⟨θ u, ⟨hθA u, h⟩, hθφ u⟩
      · rintro ⟨t, ⟨htA, htF⟩, htu⟩
        show f (θ u) ∈ F
        rw [W (θ u) (hθA u) t htA ((hθφ u).trans htu.symm)]
        exact htF
    rw [this]
    exact ((hAc.inter_right (hF.preimage hf)).image hφc).isClosed.preimage continuous_subtype_val
  · intro u v huv
    apply Subtype.ext
    rw [← hθφ u, ← hθφ v]
    exact I _ (hθA u) _ (hθA v) huv
  · exact W _ (hθA 0) 0 hA.2.2.1 ((hθφ 0).trans hφ0.symm)
  · exact W _ (hθA 1) 1 hA.2.2.2.1 ((hθφ 1).trans hφ1.symm)
  · intro u
    exact ⟨θ u, hA.2.1 (hθA u), rfl⟩

end ArcAux

theorem ArcAux.arcH3 : ∀ x y : ℝ × ℝ, x ≠ y → ∀ p : Path x y,
    ∃ γ : Path x y, Function.Injective γ ∧ Set.range γ ⊆ Set.range p := by
  intro x y hxy p
  obtain ⟨γ, hc, hinj, h0, h1, hr⟩ := ArcAux.arc_of_fun p.extend p.continuous_extend
    (by rw [Path.extend_zero, Path.extend_one]; exact hxy)
  let γp : Path x y :=
    { toFun := γ
      continuous_toFun := hc
      source' := (by rw [h0, Path.extend_zero])
      target' := (by rw [h1, Path.extend_one]) }
  refine ⟨γp, hinj, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, ht, htu⟩ := hr u
  refine ⟨⟨t, ht⟩, ?_⟩
  show p ⟨t, ht⟩ = γ u
  rw [htu, ← Path.extend_extends' p ⟨t, ht⟩]

theorem OMA.solution : OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H3 :=
  ArcAux.arcH3
