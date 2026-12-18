import OMAReductions.R_Erdos75_erdos_75_R1_H2_R1

/-! A Specker graph with first uncountable chromatic cardinal. -/

namespace Erdos75Specker

open Cardinal Set

abbrev Ground : Type := Cardinal.aleph 1 |>.ord.ToType

abbrev Vertex : Type := Ground × Ground × Ground

def edge (a b : Vertex) : Prop :=
  a.1 < a.2.1 ∧ a.2.1 < b.1 ∧ b.1 < a.2.2 ∧
    a.2.2 < b.2.1 ∧ b.2.1 < b.2.2

def graph : SimpleGraph Vertex where
  Adj a b := edge a b ∨ edge b a
  symm := ⟨by intro a b h; exact Or.symm h⟩
  loopless := ⟨by
    intro a h
    rcases h with h | h <;> exact (lt_asymm h.1 h.2.1)⟩

theorem ground_card : Cardinal.mk Ground = Cardinal.aleph 1 := by
  simp [Ground]

instance ground_uncountable : Uncountable Ground := by
  rw [← Cardinal.aleph0_lt_mk_iff, ground_card]
  exact Cardinal.aleph0_lt_aleph_one

theorem initial_countable (a : Ground) : (Set.Iic a).Countable := by
  have hcard : Cardinal.mk (Set.Iio a) < Cardinal.aleph 1 := by
    simpa only [ground_card] using (Cardinal.mk_Iio_lt a (by simp [Ground]))
  have h : (Set.Iio a).Countable :=
    Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp hcard)
  rw [← Set.Iio_union_right]
  exact h.union (Set.countable_singleton a)

theorem exists_gt_of_uncountable {s : Set Ground} (hs : ¬s.Countable)
    (a : Ground) : ∃ b ∈ s, a < b := by
  by_contra! h
  exact hs ((initial_countable a).mono (by
    intro b hb
    exact h b hb))

theorem uncountable_fiber {C : Type} [Countable C] (f : Ground → C) :
    ∃ c : C, ¬ (f ⁻¹' {c}).Countable := by
  by_contra! h
  exact not_countable (Set.Countable.of_preimage_singleton h)

theorem monochromatic_edge {C : Type} [Countable C] (f : Vertex → C) :
    ∃ a b : Vertex, edge a b ∧ f a = f b := by
  classical
  have h₀ : ∀ a b : Ground, ∃ c : C,
      ¬ {d : Ground | f (a, b, d) = c}.Countable := by
    intro a b
    exact uncountable_fiber (fun d => f (a, b, d))
  choose d hd using h₀
  have h₁ : ∀ a : Ground, ∃ c : C, ¬ {b : Ground | d a b = c}.Countable := by
    intro a
    exact uncountable_fiber (d a)
  choose e he using h₁
  obtain ⟨c, hc⟩ := uncountable_fiber e
  have hne : (e ⁻¹' {c}).Nonempty := by
    by_contra h
    exact hc (by simp [Set.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨a₁, ha₁, h₀₁⟩ := exists_gt_of_uncountable (he a₀) a₀
  obtain ⟨b₀, hb₀, h₁₂⟩ := exists_gt_of_uncountable hc a₁
  obtain ⟨a₂, ha₂, h₂₃⟩ := exists_gt_of_uncountable (hd a₀ a₁) b₀
  obtain ⟨b₁, hb₁, h₃₄⟩ := exists_gt_of_uncountable (he b₀) a₂
  obtain ⟨b₂, hb₂, h₄₅⟩ := exists_gt_of_uncountable (hd b₀ b₁) b₁
  refine ⟨(a₀, a₁, a₂), (b₀, b₁, b₂), ⟨h₀₁, h₁₂, h₂₃, h₃₄, h₄₅⟩, ?_⟩
  change e a₀ = c at ha₀
  change e b₀ = c at hb₀
  change d a₀ a₁ = e a₀ at ha₁
  change d b₀ b₁ = e b₀ at hb₁
  exact ha₂.trans (ha₁.trans (ha₀.trans (hb₀.symm.trans (hb₁.symm.trans hb₂.symm))))

theorem not_countable_coloring {C : Type} [Countable C] :
    ¬ Nonempty (graph.Coloring C) := by
  rintro ⟨f⟩
  obtain ⟨a, b, hab, hf⟩ := monochromatic_edge f
  exact (f.valid (Or.inl hab)) hf

theorem vertex_card : Cardinal.mk Vertex = Cardinal.aleph 1 := by
  simp only [Vertex, Cardinal.mk_prod, Cardinal.lift_id, ground_card]
  rw [Cardinal.mul_eq_self (Cardinal.aleph0_lt_aleph_one.le),
    Cardinal.mul_eq_self (Cardinal.aleph0_lt_aleph_one.le)]

theorem chromatic_card : graph.chromaticCardinal = Cardinal.aleph 1 := by
  have hself : Cardinal.mk Vertex ∈
      {κ : Cardinal | ∃ (C : Type) (_ : Cardinal.mk C = κ),
        Nonempty (graph.Coloring C)} := by
    exact ⟨Vertex, rfl, ⟨graph.selfColoring⟩⟩
  apply le_antisymm
  · rw [SimpleGraph.chromaticCardinal, ← vertex_card]
    exact csInf_le' hself
  · apply le_csInf
    · exact ⟨Cardinal.mk Vertex, hself⟩
    · intro κ hκ
      obtain ⟨C, hC, ⟨f⟩⟩ := hκ
      by_contra h
      have hc : Cardinal.mk C ≤ Cardinal.aleph0 := by
        rw [hC]
        exact Cardinal.lt_aleph_one_iff.mp (lt_of_not_ge h)
      let : Countable C := Cardinal.mk_le_aleph0_iff.mp hc
      exact not_countable_coloring ⟨f⟩

theorem power_bound {n m a k : ℕ} (hk : 1 ≤ k)
    (h : n ≤ a * m) (hm : m ^ k < n) : n ^ (k - 1) < a ^ k := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hm
  have ha : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at h
    exact Nat.not_le_of_lt hn h
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    n * n ^ (k - 1) = n ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ (a * m) ^ k := Nat.pow_le_pow_left h k
    _ = a ^ k * m ^ k := mul_pow a m k
    _ = m ^ k * a ^ k := Nat.mul_comm _ _
    _ < n * a ^ k := Nat.mul_lt_mul_of_pos_right hm (pow_pos ha k)

end Erdos75Specker

/- A logarithmic finite coloring for the Specker relation. -/

namespace Erdos75SpeckerFinite

def gap (a b c : ℕ) : ℕ := max (b - a) (c - b)

def color (a b c : ℕ) : Bool × ℕ × ℕ :=
  (decide (b - a ≤ c - b), Nat.log 2 (gap a b c),
    (if b - a ≤ c - b then c else a) / 2 ^ Nat.log 2 (gap a b c) % 5)

lemma div_mod_ne_of_gap (u v t : ℕ) (ht : 0 < t)
    (hl : u + t ≤ v) (hu : v < u + 4 * t) :
    u / t % 5 ≠ v / t % 5 := by
  intro h
  have hdivlo : u / t + 1 ≤ v / t := by
    simpa only [Nat.add_div_right _ ht] using
      (show (u + t) / t ≤ v / t from Nat.div_le_div_right hl)
  have hdivhi : v / t ≤ u / t + 4 := by
    simpa only [Nat.add_mul_div_right _ _ ht] using
      (show v / t ≤ (u + 4 * t) / t from Nat.div_le_div_right hu.le)
  omega

lemma color_ne_of_interlace (a b c x y z : ℕ)
    (hab : a < b) (hbx : b < x) (hxc : x < c)
    (hcy : c < y) (hyz : y < z) : color a b c ≠ color x y z := by
  intro hc
  have hf := congrArg Prod.fst hc
  have hk := congrArg (fun p : Bool × ℕ × ℕ => p.2.1) hc
  have hm := congrArg (fun p : Bool × ℕ × ℕ => p.2.2) hc
  change decide (b - a ≤ c - b) = decide (y - x ≤ z - y) at hf
  change Nat.log 2 (gap a b c) = Nat.log 2 (gap x y z) at hk
  let t := 2 ^ Nat.log 2 (gap a b c)
  have ht : 0 < t := by dsimp [t]; positivity
  have hga : 0 < gap a b c := by dsimp [gap]; omega
  have hgb : 0 < gap x y z := by dsimp [gap]; omega
  have hla : t ≤ gap a b c := Nat.pow_log_le_self 2 (by omega)
  have hlb : t ≤ gap x y z := by
    dsimp [t]
    rw [hk]
    exact Nat.pow_log_le_self 2 (by omega)
  have hua : gap a b c < 2 * t := by
    simpa [t, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (gap a b c)
  have hub : gap x y z < 2 * t := by
    simpa [t, hk, pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2) (gap x y z)
  by_cases ha : b - a ≤ c - b
  · have hb : y - x ≤ z - y := by simpa only [ha, decide_true, true_eq_decide_iff] using hf
    have hgba : gap a b c = c - b := max_eq_right ha
    have hgbb : gap x y z = z - y := max_eq_right hb
    have hlow : c + t ≤ z := by omega
    have hupp : z < c + 4 * t := by omega
    have hne := div_mod_ne_of_gap c z t ht hlow hupp
    exact hne (by simpa [color, ha, hb, t, ← hk] using hm)
  · have hb : ¬ y - x ≤ z - y := by simpa only [ha, decide_false, false_eq_decide_iff] using hf
    have hgba : gap a b c = b - a := max_eq_left (by omega)
    have hgbb : gap x y z = y - x := max_eq_left (by omega)
    have hlow : a + t ≤ x := by omega
    have hupp : x < a + 4 * t := by omega
    have hne := div_mod_ne_of_gap a x t ht hlow hupp
    exact hne (by simpa [color, ha, hb, t, ← hk] using hm)

end Erdos75SpeckerFinite

/- Independent subsets of finite subsets of a Specker graph. -/

namespace Erdos75SpeckerFinite

variable {X : Type*} [LinearOrder X]

def interlace (a b : X × X × X) : Prop :=
  a.1 < a.2.1 ∧ a.2.1 < b.1 ∧ b.1 < a.2.2 ∧
    a.2.2 < b.2.1 ∧ b.2.1 < b.2.2

def endpointSet (S : Finset (X × X × X)) : Finset X :=
  S.biUnion (fun v => {v.1, v.2.1, v.2.2})

lemma endpointSet_card (S : Finset (X × X × X)) :
    (endpointSet S).card ≤ 3 * S.card := by
  calc
    (endpointSet S).card ≤ ∑ v ∈ S, ({v.1, v.2.1, v.2.2} : Finset X).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, 3 := by
      apply Finset.sum_le_sum
      intro v hv
      have h₁ := Finset.card_insert_le v.1 ({v.2.1, v.2.2} : Finset X)
      have h₂ := Finset.card_insert_le v.2.1 ({v.2.2} : Finset X)
      simp only [Finset.card_singleton] at h₂
      omega
    _ = 3 * S.card := by simp [Nat.mul_comm]

def rank (T : Finset X) (a : X) : ℕ := (T.filter (fun b => b < a)).card

lemma rank_le_card (T : Finset X) (a : X) : rank T a ≤ T.card :=
  Finset.card_filter_le _ _

lemma rank_lt_rank (T : Finset X) {a b : X} (ha : a ∈ T) (hab : a < b) :
    rank T a < rank T b := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨hzT, hza⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzT, hza.trans hab⟩
  · intro he
    have hmem : a ∈ T.filter (fun z => z < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hmem
    exact lt_irrefl a (Finset.mem_filter.mp hmem).2

lemma endpoint_mem (S : Finset (X × X × X)) (v : X × X × X) (hv : v ∈ S) :
    v.1 ∈ endpointSet S ∧ v.2.1 ∈ endpointSet S ∧ v.2.2 ∈ endpointSet S := by
  have h : ({v.1, v.2.1, v.2.2} : Finset X) ⊆ endpointSet S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨v, hv, ha⟩
  exact ⟨h (by simp), h (by simp), h (by simp)⟩

def finiteColor (S : Finset (X × X × X)) (v : X × X × X) : Bool × ℕ × ℕ :=
  color (rank (endpointSet S) v.1) (rank (endpointSet S) v.2.1)
    (rank (endpointSet S) v.2.2)

lemma finiteColor_ne (S : Finset (X × X × X)) {v w : X × X × X}
    (hv : v ∈ S) (hw : w ∈ S) (hadj : interlace v w) :
    finiteColor S v ≠ finiteColor S w := by
  have hvT := endpoint_mem S v hv
  have hwT := endpoint_mem S w hw
  apply color_ne_of_interlace
  · exact rank_lt_rank _ hvT.1 hadj.1
  · exact rank_lt_rank _ hvT.2.1 hadj.2.1
  · exact rank_lt_rank _ hwT.1 hadj.2.2.1
  · exact rank_lt_rank _ hvT.2.2 hadj.2.2.2.1
  · exact rank_lt_rank _ hwT.2.1 hadj.2.2.2.2

def colorSet (n : ℕ) : Finset (Bool × ℕ × ℕ) :=
  Finset.univ.product ((Finset.range (Nat.log 2 (3 * n) + 1)).product (Finset.range 5))

lemma colorSet_nonempty (n : ℕ) : (colorSet n).Nonempty := by
  refine ⟨(false, 0, 0), ?_⟩
  simp [colorSet]

lemma colorSet_card (n : ℕ) :
    (colorSet n).card = 10 * (Nat.log 2 (3 * n) + 1) := by
  simp [colorSet]
  omega

lemma finiteColor_mem (S : Finset (X × X × X)) (v : X × X × X) :
    finiteColor S v ∈ colorSet S.card := by
  have hr (a : X) : rank (endpointSet S) a ≤ 3 * S.card :=
    (rank_le_card _ _).trans (endpointSet_card S)
  have hg : gap (rank (endpointSet S) v.1) (rank (endpointSet S) v.2.1)
      (rank (endpointSet S) v.2.2) ≤ 3 * S.card := by
    exact max_le ((Nat.sub_le _ _).trans (hr _)) ((Nat.sub_le _ _).trans (hr _))
  have hlog := Nat.log_mono_right (b := 2) hg
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  apply Finset.mem_product.mpr
  constructor
  · apply Finset.mem_range.mpr
    change Nat.log 2 (gap (rank (endpointSet S) v.1) (rank (endpointSet S) v.2.1)
      (rank (endpointSet S) v.2.2)) < Nat.log 2 (3 * S.card) + 1
    omega
  · exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))

lemma independent_subset (G : SimpleGraph (X × X × X))
    (hG : ∀ {v w}, G.Adj v w → interlace v w ∨ interlace w v)
    (S : Finset (X × X × X)) :
    ∃ I : Finset (X × X × X), I ⊆ S ∧ G.IsIndepSet (I : Set (X × X × X)) ∧
      S.card ≤ I.card * (10 * (Nat.log 2 (3 * S.card) + 1)) := by
  classical
  let f := finiteColor S
  let t := colorSet S.card
  obtain ⟨c, hc, hmax⟩ := t.exists_max_image (fun c => (S.filter (fun v => f v = c)).card)
    (colorSet_nonempty S.card)
  let I := S.filter (fun v => f v = c)
  have hIS : I ⊆ S := Finset.filter_subset _ _
  refine ⟨I, hIS, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro v hv w hw hne hadj
    have hvc : f v = c := (Finset.mem_filter.mp hv).2
    have hwc : f w = c := (Finset.mem_filter.mp hw).2
    rcases hG hadj with h | h
    · exact finiteColor_ne S (hIS hv) (hIS hw) h (hvc.trans hwc.symm)
    · exact finiteColor_ne S (hIS hw) (hIS hv) h (hwc.trans hvc.symm)
  · have hcard := Finset.card_le_mul_card_image_of_maps_to
      (fun v (_hv : v ∈ S) => finiteColor_mem S v) I.card hmax
    simpa only [t, colorSet_card] using hcard

end Erdos75SpeckerFinite

/- A logarithmic coloring budget is eventually smaller than every positive power. -/

open Filter

namespace E75Threshold

lemma budget_pow_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (10 * (Nat.log 2 (3 * n) + 1)) ^ k < n := by
  have hsmall := Real.isLittleO_pow_logb_id_atTop (b := 2) (n := k)
  have hc : 0 < (1 : ℝ) / (6 * 20 ^ k) := by positivity
  have htend : Tendsto (fun n : ℕ => 3 * (n : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
      tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (hsmall.def hc), eventually_ge_atTop (1 : ℕ)] with n hb hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnat : 1 ≤ Nat.log 2 (3 * n) :=
    Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hcmp := Real.natLog_le_logb (3 * n) 2
  norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hcmp
  have hL : (1 : ℝ) ≤ Real.logb 2 (3 * (n : ℝ)) :=
    (by exact_mod_cast hnat : (1 : ℝ) ≤ Nat.log 2 (3 * n)).trans hcmp
  have hL0 : 0 ≤ Real.logb 2 (3 * (n : ℝ)) := by linarith
  have hb' : Real.logb 2 (3 * (n : ℝ)) ^ k ≤
      (1 : ℝ) / (6 * 20 ^ k) * (3 * n) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hL0 k), id_eq,
      abs_of_nonneg (by positivity : 0 ≤ 3 * (n : ℝ))] using hb
  have hM : ((10 * (Nat.log 2 (3 * n) + 1) : ℕ) : ℝ) ≤
      20 * Real.logb 2 (3 * (n : ℝ)) := by
    push_cast
    linarith
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (10 * (Nat.log 2 (3 * n) + 1))) hM k
  rw [mul_pow] at hp
  have hnlt : (((10 * (Nat.log 2 (3 * n) + 1)) ^ k : ℕ) : ℝ) < n := by
    calc
      _ = (((10 * (Nat.log 2 (3 * n) + 1) : ℕ) : ℝ)) ^ k := by push_cast; rfl
      _ ≤ 20 ^ k * Real.logb 2 (3 * (n : ℝ)) ^ k := hp
      _ ≤ 20 ^ k * ((1 : ℝ) / (6 * 20 ^ k) * (3 * n)) :=
        mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = (n : ℝ) / 2 := by field_simp; ring
      _ < (n : ℝ) := by linarith
  exact_mod_cast hnlt

lemma budget_pow_threshold (k : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (10 * (Nat.log 2 (3 * n) + 1)) ^ k < n :=
  Filter.eventually_atTop.mp (budget_pow_eventually k)

end E75Threshold

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1_H2_R1.H2 := by
  refine ⟨Erdos75Specker.Vertex, Erdos75Specker.graph,
    Erdos75Specker.chromatic_card, Erdos75Specker.vertex_card, ?_⟩
  intro k hk
  obtain ⟨N, hN⟩ := E75Threshold.budget_pow_threshold k
  refine ⟨N, ?_⟩
  intro n hn S hS
  obtain ⟨I, hIS, hI, hcard⟩ := Erdos75SpeckerFinite.independent_subset
    Erdos75Specker.graph (fun h => h) S
  refine ⟨I, hIS, hI, ?_⟩
  apply Erdos75Specker.power_bound (by omega)
  · simpa only [hS] using hcard
  · exact hN n hn
