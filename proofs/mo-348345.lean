import OMAStatements.S_mo_348345

namespace OMA.S_mo_348345

open Filter Topology
open scoped Pointwise

abbrev CubeGroup := HilbertCube ≃ₜ HilbertCube

noncomputable def atId : Filter CubeGroup := @nhds CubeGroup compactOpenHomeo 1

def Covering (W : Set CubeGroup) : Prop :=
  1 ∈ W ∧ (∀ g ∈ W, g⁻¹ ∈ W) ∧
    ∃ D : Set CubeGroup, D.Countable ∧ ∀ g, ∃ d ∈ D, d⁻¹ * g ∈ W

def PowerForty : Prop :=
  ∀ W : Set CubeGroup, Covering W → W ^ 40 ∈ atId

def Avoidable (A : Set HilbertCube) : Prop :=
  IsClosed A ∧ ∀ U ∈ 𝓝 (ContinuousMap.id HilbertCube),
    ∃ f ∈ U, ∀ x : HilbertCube, f x ∉ A

def CanPosition : Prop :=
  ∀ (R : Set ℕ), R.Infinite → ∀ (A : Set HilbertCube), Avoidable A →
    ∀ U ∈ atId, ∃ g ∈ U,
      (∀ x ∈ A, ∀ i : ℕ, 0 < (g x i : ℝ) ∧ (g x i : ℝ) < 1) ∧
      Set.InjOn (fun x (i : R) => g x i.val) A

def CanExtend : Prop :=
  ∀ U ∈ atId, ∃ V : Set (HilbertCube × HilbertCube), IsOpen V ∧
    (∀ x, (x, x) ∈ V) ∧
    ∀ (A B : Set HilbertCube), Avoidable A → Avoidable B →
      ∀ e : A ≃ₜ B, (∀ x : A, (x.val, (e x).val) ∈ V) →
        ∃ g ∈ U, ∀ x : A, g x.val = (e x).val

def FixedOff (g : CubeGroup) (A : Set HilbertCube) : Prop :=
  ∀ x, x ∉ A → g x = x

def side (s : ℕ) (right : Bool) : Set HilbertCube :=
  {x | if right then (1 : ℝ) / 3 ≤ x s else (x s : ℝ) ≤ 2 / 3}

def band (t : ℕ) (c d : ℝ) : Set HilbertCube :=
  {x | c ≤ (x t : ℝ) ∧ (x t : ℝ) ≤ d}

def strip (t : ℕ) (a b : ℝ) : Set HilbertCube :=
  {x | a < (x t : ℝ) ∧ (x t : ℝ) < b}

def InteriorPair (c d : ℝ) : Prop := 0 < c ∧ c < d ∧ d < 1

def CanSplit : Prop :=
  ∀ (s : ℕ) (R : Set HilbertCube),
    (R = Set.univ ∨ ∃ t c d, s ≠ t ∧ InteriorPair c d ∧ R = band t c d) →
    ∀ U ∈ atId, ∃ V ∈ atId, ∀ h ∈ V, FixedOff h R →
      ∃ f ∈ U, ∃ g ∈ U, FixedOff f (R ∩ side s false) ∧
        FixedOff g (R ∩ side s true) ∧ h = f * g

def bracket (f g : CubeGroup) : CubeGroup := f * g * f⁻¹ * g⁻¹

def CanSelect : Prop :=
  ∀ W : Set CubeGroup, Covering W →
    ∃ (t : ℕ) (a b : ℝ), InteriorPair a b ∧
      (∀ c d, InteriorPair c d → ∀ k : Bool,
        ∃ w ∈ W ^ 2, Set.MapsTo w (side t k) (band t c d)) ∧
      ∃ U ∈ atId, ∀ f ∈ U, ∀ g ∈ U,
        FixedOff f (strip t a b) → FixedOff g (strip t a b) →
          bracket f g ∈ W ^ 8

def CanShift : Prop :=
  ∀ (t : ℕ) (a b : ℝ), InteriorPair a b → ∀ U ∈ atId,
    ∃ (s : ℕ) (c d : ℝ), s ≠ t ∧ InteriorPair c d ∧ a < c ∧ d < b ∧
      ∃ V ∈ atId, ∀ k : Bool, ∀ h ∈ V, FixedOff h (band t c d ∩ side s k) →
        ∃ f ∈ U, ∃ g ∈ U, FixedOff f (strip t a b) ∧
          FixedOff g (strip t a b) ∧ h = bracket f g

private theorem translate_left (g : CubeGroup) :
    @Continuous _ _ compactOpenHomeo compactOpenHomeo (fun h : CubeGroup => g * h) := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  have hc : Continuous (fun h : CubeGroup => (h : C(HilbertCube, HilbertCube))) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact (ContinuousMap.continuous_postcomp (X := HilbertCube)
    (g : C(HilbertCube, HilbertCube))).comp hc

private theorem translate_right (g : CubeGroup) :
    @Continuous _ _ compactOpenHomeo compactOpenHomeo (fun h : CubeGroup => h * g) := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  have hc : Continuous (fun h : CubeGroup => (h : C(HilbertCube, HilbertCube))) :=
    continuous_induced_dom
  apply continuous_induced_rng.mpr
  exact (ContinuousMap.continuous_precomp (Z := HilbertCube)
    (g : C(HilbertCube, HilbertCube))).comp hc

private theorem conj_near (w : CubeGroup) :
    Tendsto (fun h : CubeGroup => w * h * w⁻¹) atId atId := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  have ht := ((translate_right w⁻¹).comp (translate_left w)).tendsto 1
  simpa [atId, Function.comp_def] using ht

private theorem small_power {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (f : CubeGroup →* H) (n : ℕ) :
    ∀ V ∈ 𝓝 (1 : H), ∃ U ∈ 𝓝 (1 : H), ∀ W : Set CubeGroup, W ⊆ f ⁻¹' U →
      W ^ n ⊆ f ⁻¹' V := by
  induction n with
  | zero =>
    intro V hv
    refine ⟨Set.univ, univ_mem, ?_⟩
    intro W _ g hg
    rw [pow_zero, Set.mem_one] at hg
    subst g
    change f 1 ∈ V
    rw [map_one]
    exact mem_of_mem_nhds hv
  | succ n ih =>
    intro V hv
    have hm : ContinuousAt (fun x : H × H => x.1 * x.2) (1, 1) :=
      (continuous_fst.mul continuous_snd).continuousAt
    have hp : (fun x : H × H => x.1 * x.2) ⁻¹' V ∈ 𝓝 ((1 : H), 1) :=
      hm.preimage_mem_nhds (by simpa using hv)
    rw [nhds_prod_eq] at hp
    obtain ⟨A, ha, B, hb, sub⟩ := mem_prod_iff.mp hp
    obtain ⟨U, hu, good⟩ := ih A ha
    refine ⟨U ∩ B, inter_mem hu hb, ?_⟩
    intro W hw g hg
    rw [pow_succ] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    change f (x * y) ∈ V
    rw [map_mul]
    exact sub (show (f x, f y) ∈ A ×ˢ B from
      ⟨good W (fun _ h => (hw h).1) hx, (hw hy).2⟩)

private theorem covering_preimage {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H]
    (f : CubeGroup →* H) (U : Set H) (hu : U ∈ 𝓝 (1 : H)) :
    ∃ W : Set CubeGroup, Covering W ∧ W ⊆ f ⁻¹' U := by
  let B := {y : H | y ∈ U ∧ y⁻¹ ∈ U}
  have hb : B ∈ 𝓝 (1 : H) := by
    have hi : ContinuousAt (fun y : H => y⁻¹) (1 : H) := continuous_inv.continuousAt
    exact inter_mem hu (hi.preimage_mem_nhds (by simpa using hu))
  refine ⟨f ⁻¹' B, ⟨?_, ?_, ?_⟩, fun _ h => h.1⟩
  · change f 1 ∈ B
    rw [map_one]
    exact mem_of_mem_nhds hb
  · intro g hg
    change f g ∈ U ∧ (f g)⁻¹ ∈ U at hg
    change f g⁻¹ ∈ U ∧ (f g⁻¹)⁻¹ ∈ U
    rw [map_inv, inv_inv]
    exact ⟨hg.2, hg.1⟩
  · obtain ⟨D, hd, dense⟩ := TopologicalSpace.exists_countable_dense (Set.range f)
    choose r hr using fun y : Set.range f => y.property
    refine ⟨r '' D, hd.image r, ?_⟩
    intro g
    let x : Set.range f := ⟨f g, ⟨g, rfl⟩⟩
    have hcont : Continuous (fun y : Set.range f => y.val⁻¹ * f g) :=
      continuous_subtype_val.inv.mul continuous_const
    have hnear : (fun y : Set.range f => y.val⁻¹ * f g) ⁻¹' B ∈ 𝓝 x :=
      hcont.continuousAt.preimage_mem_nhds (by simpa [x] using hb)
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp (dense x) _ hnear
    refine ⟨r y, ⟨y, hyD, rfl⟩, ?_⟩
    change f ((r y)⁻¹ * g) ∈ B
    rw [map_mul, map_inv, hr]
    exact hy

theorem continuous_of_forty (power : PowerForty) :
    ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [SecondCountableTopology H] (f : CubeGroup →* H),
      @Continuous _ _ compactOpenHomeo _ f := by
  intro H _ _ _ _ f
  have hf : Tendsto f atId (𝓝 (1 : H)) := by
    apply tendsto_def.mpr
    intro V hv
    obtain ⟨U, hu, small⟩ := small_power f 40 V hv
    obtain ⟨W, hw, hs⟩ := covering_preimage f U hu
    exact mem_of_superset (power W hw) (small W hs)
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  apply continuous_iff_continuousAt.mpr
  intro g
  have ht : Tendsto (fun h : CubeGroup => g⁻¹ * h) (𝓝 g) atId := by
    have hh := (translate_left g⁻¹).tendsto g
    simpa [atId] using hh
  have hc : Tendsto (fun _ : CubeGroup => f g) (𝓝 g) (𝓝 (f g)) := tendsto_const_nhds
  change Tendsto f (𝓝 g) (𝓝 (f g))
  simpa only [Function.comp_def, map_mul, map_inv, mul_inv_cancel_left, mul_one] using
    hc.mul (hf.comp ht)

noncomputable section
open scoped unitInterval
open Set

-- Clip the target first to keep the endpoints fixed, then to limit displacement.
-- Mixing in a positive multiple of the input makes each fiber strictly increasing.
private def posClamp (a d t : ℝ) (y x : I) : ℝ :=
  let l := max 0 (((x : ℝ) - (1-a)) / a)
  let u := min 1 ((x : ℝ) / a)
  let z := max l (min u (y : ℝ))
  (1-t) * max ((x : ℝ)-d) (min ((x : ℝ)+d) z) + t * (x : ℝ)

private theorem posClamp_mono {a d t : ℝ} (ha : 0 < a) (ht : 0 < t) (ht' : t < 1)
    (y : I) : StrictMono (posClamp a d t y) := by
  intro x x' h
  have hx : (x : ℝ) < (x' : ℝ) := h
  unfold posClamp
  dsimp only
  apply add_lt_add_of_le_of_lt _ (mul_lt_mul_of_pos_left hx ht)
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1 - t)
  gcongr

private theorem posClamp_zero {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (y : I) : posClamp a d t y 0 = 0 := by
  have h : (0 - (1-a)) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  simp only [posClamp, show ((0 : I) : ℝ) = 0 from rfl, max_eq_left h, zero_div,
    min_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
    min_eq_left y.property.1, max_self, zero_add, min_eq_right hd.le,
    max_eq_right (show (0 : ℝ) - d ≤ 0 by linarith), mul_zero]

private theorem posClamp_one {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (y : I) :
    posClamp a d t y 1 = 1 := by
  have hz : min (min 1 (1 / a)) (y : ℝ) ≤ 1 := (min_le_right _ _).trans y.property.2
  simp only [posClamp, show ((1 : I) : ℝ) = 1 from rfl, sub_sub_cancel, div_self ha.ne',
    max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), max_eq_left hz,
    min_eq_right (show (1 : ℝ) ≤ 1 + d by linarith),
    max_eq_right (show (1 : ℝ) - d ≤ 1 by linarith)]
  ring

private def posSlide {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) (y x : I) : I :=
  ⟨posClamp a d t y x, by
    have hm := (posClamp_mono (d := d) ha ht ht' y).monotone
    exact ⟨(posClamp_zero ha ha' hd y).symm.le.trans (hm (show (0 : I) ≤ x from x.property.1)),
      (hm (show x ≤ (1 : I) from x.property.2)).trans (posClamp_one ha hd y).le⟩⟩

private theorem posSlide_cont {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) :
    Continuous (fun p : I × I => posSlide ha ha' hd ht ht' p.1 p.2) := by
  unfold posSlide posClamp
  fun_prop

private theorem posSlide_bij {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) (y : I) :
    Function.Bijective (posSlide ha ha' hd ht ht' y) := by
  have hm : StrictMono (posSlide ha ha' hd ht ht' y) := posClamp_mono ha ht ht' y
  have hc : Continuous (posSlide ha ha' hd ht ht' y) :=
    (posSlide_cont ha ha' hd ht ht').comp (continuous_const.prodMk continuous_id)
  refine ⟨hm.injective, fun z => ?_⟩
  have h0 : posSlide ha ha' hd ht ht' y 0 = 0 := Subtype.ext (posClamp_zero ha ha' hd y)
  have h1 : posSlide ha ha' hd ht ht' y 1 = 1 := Subtype.ext (posClamp_one ha hd y)
  have hz : z ∈ Set.Icc (posSlide ha ha' hd ht ht' y 0) (posSlide ha ha' hd ht ht' y 1) := by
    rw [h0,h1]
    exact z.property
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    hc.continuousOn hz
  exact ⟨x, hx⟩

private theorem posSlide_move {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) (y x : I) :
    |(posSlide ha ha' hd ht ht' y x : ℝ) - x| ≤ d := by
  let z := max (max 0 (((x : ℝ) - (1-a)) / a)) (min (min 1 ((x : ℝ)/a)) (y : ℝ))
  let w := max ((x : ℝ)-d) (min ((x : ℝ)+d) z)
  have h₁ : (x : ℝ) - d ≤ w := le_max_left _ _
  have h₂ : w ≤ (x : ℝ) + d := max_le (by linarith) (min_le_left _ _)
  change |(1-t)*w + t*(x : ℝ) - x| ≤ d
  rw [abs_le]
  constructor <;> nlinarith

private theorem posSlide_hit {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) (y x : I)
    (hax : a ≤ (x : ℝ) ∨ (y : ℝ) = 0) (hxa : (x : ℝ) ≤ 1 - a)
    (hxy : |(x : ℝ) - y| ≤ d) :
    |(posSlide ha ha' hd ht ht' y x : ℝ) - y| ≤ t := by
  have hl : ((x : ℝ) - (1-a)) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  have hu : (y : ℝ) ≤ min 1 ((x : ℝ) / a) := by
    refine le_min y.property.2 ?_
    rcases hax with h | h
    · exact y.property.2.trans ((one_le_div ha).mpr h)
    · rw [h]
      exact div_nonneg x.property.1 ha.le
  obtain ⟨hx, hy⟩ := abs_le.mp hxy
  change |posClamp a d t y x - y| ≤ t
  simp only [posClamp, max_eq_left hl, min_eq_right hu, max_eq_right y.property.1,
    min_eq_right (show (y : ℝ) ≤ x + d by linarith),
    max_eq_right (show (x : ℝ) - d ≤ y by linarith)]
  rw [abs_le]
  constructor <;> nlinarith [x.property.1, x.property.2, y.property.1, y.property.2]

-- On the square, keep the smaller coordinate m fixed and change the difference z.
private def posStep (t m z : ℝ) := z + t * (1 - m - |z|)

private theorem posStep_lt {t : ℝ} (ht : 0 < t) (ht' : t < 1) (m : ℝ) :
    StrictMono (posStep t m) := by
  intro z w h
  have hh : |w| - |z| ≤ w - z := by
    simpa only [abs_of_pos (sub_pos.mpr h)] using abs_sub_abs_le_abs_sub w z
  unfold posStep
  nlinarith

private def posPair (m z : ℝ) : ℝ × ℝ :=
  (m + max z 0, m + max (-z) 0)

private theorem posPair_min (m z : ℝ) :
    min (posPair m z).1 (posPair m z).2 = m := by
  simp only [posPair]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, add_zero, min_eq_left (le_add_of_nonneg_right (le_max_right _ _))]
  · rw [max_eq_right (neg_nonpos.mpr hz), add_zero,
      min_eq_right (le_add_of_nonneg_right (le_max_right _ _))]

private theorem posPair_sub (m z : ℝ) :
    (posPair m z).1 - (posPair m z).2 = z := by
  simp only [posPair]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]
    ring
  · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
    ring

private theorem posPair_eq (x y : ℝ) :
    posPair (min x y) (x-y) = (x,y) := by
  rcases le_total x y with h | h
  · simp only [posPair, min_eq_left h, max_eq_right (sub_nonpos.mpr h),
      max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
    congr 1 <;> ring
  · simp only [posPair, min_eq_right h, max_eq_left (sub_nonneg.mpr h),
      max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h))]
    congr 1 <;> ring

private theorem posPair_bounds {m z : ℝ} (hm : 0 ≤ m) (hz : |z| ≤ 1-m) :
    (posPair m z).1 ∈ I ∧ (posPair m z).2 ∈ I := by
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have h : 0 ≤ 1-m := by linarith
  exact ⟨⟨add_nonneg hm (le_max_right _ _), by
    change m + max z 0 ≤ 1
    linarith [max_le hu h]⟩, ⟨add_nonneg hm (le_max_right _ _), by
    change m + max (-z) 0 ≤ 1
    linarith [max_le (show -z ≤ 1-m by linarith) h]⟩⟩

private theorem posGap (x y : I) : |(x : ℝ) - y| ≤ 1 - min (x : ℝ) y := by
  rw [abs_le]
  constructor <;> linarith [min_le_left (x : ℝ) y, min_le_right (x : ℝ) y,
    x.property.2, y.property.2]

private def posSquare {t : ℝ} (ht : 0 < t) (ht' : t < 1) (p : I × I) : I × I :=
  let m := min (p.1 : ℝ) (p.2 : ℝ)
  let z := (p.1 : ℝ) - p.2
  have hm : 0 ≤ m := le_min p.1.property.1 p.2.property.1
  have hg : |z| ≤ 1-m := posGap p.1 p.2
  have h : |posStep t m z| ≤ 1-m := by
    unfold posStep
    rw [abs_le]
    constructor <;> nlinarith [le_abs_self z, neg_le_abs z]
  let w := posPair m (posStep t m z)
  ⟨⟨w.1, (posPair_bounds hm h).1⟩, ⟨w.2, (posPair_bounds hm h).2⟩⟩

private theorem posSquare_cont {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Continuous (posSquare ht ht') := by
  let m := fun p : I × I => min (p.1 : ℝ) (p.2 : ℝ)
  let z := fun p : I × I => (p.1 : ℝ) - p.2
  let w := fun p : I × I => posPair (m p) (posStep t (m p) (z p))
  have hw : Continuous w := by
    unfold w posPair posStep m z
    fun_prop
  have hx : Continuous (fun p => (⟨(w p).1, (posSquare ht ht' p).1.property⟩ : I)) := by
    apply Continuous.subtype_mk
    exact hw.fst
  have hy : Continuous (fun p => (⟨(w p).2, (posSquare ht ht' p).2.property⟩ : I)) := by
    apply Continuous.subtype_mk
    exact hw.snd
  exact hx.prodMk hy

private theorem posSquare_bij {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Function.Bijective (posSquare ht ht') := by
  let m := fun p : I × I => min (p.1 : ℝ) (p.2 : ℝ)
  let z := fun p : I × I => (p.1 : ℝ) - p.2
  have hm : ∀ p, m (posSquare ht ht' p) = m p := fun _ => posPair_min _ _
  have hz : ∀ p, z (posSquare ht ht' p) = posStep t (m p) (z p) := fun _ => posPair_sub _ _
  have extp : ∀ p q, m p = m q → z p = z q → p = q := by
    intro p q h h'
    have he : ((p.1 : ℝ), (p.2 : ℝ)) = ((q.1 : ℝ), (q.2 : ℝ)) := by
      calc
        _ = posPair (m p) (z p) := (posPair_eq _ _).symm
        _ = posPair (m q) (z q) := by rw [h,h']
        _ = _ := posPair_eq _ _
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  constructor
  · intro p q h
    have he := (hm p).symm.trans ((congrArg m h).trans (hm q))
    have he' := (hz p).symm.trans ((congrArg z h).trans (hz q))
    rw [he] at he'
    exact extp p q he ((posStep_lt ht ht' _).injective he')
  · intro q
    have hq : |z q| ≤ 1 - m q := posGap _ _
    have hn : 0 ≤ 1 - m q := (abs_nonneg _).trans hq
    have hc : Continuous (posStep t (m q)) := by unfold posStep; fun_prop
    have hl : posStep t (m q) (-(1 - m q)) = -(1 - m q) := by
      rw [posStep, abs_neg, abs_of_nonneg hn, sub_self, mul_zero, add_zero]
    have hu : posStep t (m q) (1 - m q) = 1 - m q := by
      simp [posStep, abs_of_nonneg hn]
    have hi : z q ∈ Set.Icc (posStep t (m q) (-(1 - m q))) (posStep t (m q) (1 - m q)) := by
      rw [hl, hu]
      exact abs_le.mp hq
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc (neg_le_self hn) hc.continuousOn hi
    have hb := posPair_bounds (show 0 ≤ m q from le_min q.1.property.1 q.2.property.1)
      (show |r| ≤ 1 - m q from abs_le.mpr hr)
    let p : I × I := (⟨_, hb.1⟩, ⟨_, hb.2⟩)
    have hpm : m p = m q := posPair_min _ _
    have hpz : z p = r := posPair_sub _ _
    refine ⟨p, extp _ _ ((hm p).trans hpm) ?_⟩
    rw [hz, hpm, hpz, hr']

private theorem posSquare_move {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x y : I) :
    |((posSquare ht ht' (x,y)).1 : ℝ) - x| ≤ t ∧
    |((posSquare ht ht' (x,y)).2 : ℝ) - y| ≤ t := by
  let m := min (x : ℝ) (y : ℝ)
  let z := (x : ℝ) - y
  let r := posStep t m z
  have hm : 0 ≤ m := le_min x.property.1 y.property.1
  have hg : |z| ≤ 1 - m := posGap x y
  have h : z ≤ r := le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hg))
  have h' : r ≤ z + t := by
    dsimp [r, posStep]
    nlinarith [abs_nonneg z]
  have hx : (x : ℝ) = m + max z 0 := congrArg Prod.fst (posPair_eq _ _).symm
  have hy : (y : ℝ) = m + max (-z) 0 := congrArg Prod.snd (posPair_eq _ _).symm
  change |m + max r 0 - (x : ℝ)| ≤ t ∧ |m + max (-r) 0 - (y : ℝ)| ≤ t
  rw [hx, hy, abs_le, abs_le]
  have h1 : max r 0 ≤ max z 0 + t :=
    max_le (by linarith [le_max_left z 0]) (by linarith [le_max_right z 0])
  have h2 : max (-z) 0 ≤ max (-r) 0 + t :=
    max_le (by linarith [le_max_left (-r) 0]) (by linarith [le_max_right (-r) 0])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [max_le_max h (le_refl (0:ℝ)),
    max_le_max (neg_le_neg h) (le_refl (0:ℝ))]

private theorem posSquare_edge {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x : I) :
    ((posSquare ht ht' (x,0)).1 : ℝ) = x + t * (1-(x : ℝ)) ∧
    (posSquare ht ht' (x,0)).2 = 0 := by
  have h : 0 ≤ (x : ℝ) + t * (1-(x : ℝ)) :=
    add_nonneg x.property.1 (mul_nonneg ht.le (sub_nonneg.mpr x.property.2))
  constructor
  · simp [posSquare, posPair, posStep, min_eq_right x.property.1, abs_of_nonneg x.property.1,
      max_eq_left h]
  · apply Subtype.ext
    simp [posSquare, posPair, posStep, min_eq_right x.property.1, abs_of_nonneg x.property.1]
    linarith

private theorem posSquare_turn {t : ℝ} (ht : 0 < t) (ht' : t < 1) {y : I}
    (hy : (y : ℝ) ≤ t/2) : (posSquare ht ht' (0,y)).2 = 0 := by
  have h : 0 ≤ -(y : ℝ) + t * (1-(y : ℝ)) := by nlinarith [y.property.1]
  apply Subtype.ext
  simp [posSquare, posPair, posStep, min_eq_left y.property.1, abs_of_nonneg y.property.1]
  linarith

-- Lift the interval and square moves to homeomorphisms of the cube.
private theorem posHomeo {f : HilbertCube → HilbertCube} (hc : Continuous f)
    (hb : Function.Bijective f) : ∃ g : CubeGroup, ∀ x, g x = f x := by
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hc, fun _ => rfl⟩

private theorem posTwo {i j : ℕ} (hij : i ≠ j) (p : I × I → I × I)
    (hc : Continuous p) (hb : Function.Bijective p) :
    ∃ g : CubeGroup, (∀ x, (g x i, g x j) = p (x i, x j)) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ x, g x k = x k := by
  let f := fun (x : HilbertCube) (k : ℕ) =>
    if k = i then (p (x i, x j)).1 else if k = j then (p (x i, x j)).2 else x k
  have h : ∀ x, (f x i, f x j) = p (x i, x j) := by simp [f, hij.symm]
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    by_cases hki : k = i
    · simp only [f, hki, if_true]
      exact (hc.comp ((continuous_apply i).prodMk (continuous_apply j))).fst
    by_cases hkj : k = j
    · subst k
      simp only [f, hij.symm, if_false, if_true]
      exact (hc.comp ((continuous_apply i).prodMk (continuous_apply j))).snd
    simp only [f, hki, hkj, if_false]
    exact continuous_apply _
  have hb' : Function.Bijective f := by
    constructor
    · intro x y hxy
      have he := hb.1 (show p (x i, x j) = p (y i, y j) by rw [← h, ← h, hxy])
      funext k
      by_cases hi : k = i
      · subst k
        exact congrArg Prod.fst he
      by_cases hj : k = j
      · subst k
        exact congrArg Prod.snd he
      simpa [f, hi, hj] using congrFun hxy k
    · intro y
      obtain ⟨⟨a,b⟩, he⟩ := hb.2 (y i, y j)
      let x := fun k => if k = i then a else if k = j then b else y k
      have hp : p (x i, x j) = (y i, y j) := by simpa [x, hij.symm] using he
      refine ⟨x, ?_⟩
      funext k
      by_cases hi : k = i
      · subst k
        exact congrArg Prod.fst ((h x).trans hp)
      by_cases hj : k = j
      · subst k
        exact congrArg Prod.snd ((h x).trans hp)
      simp [x, f, hi, hj]
  obtain ⟨g,hg⟩ := posHomeo hf hb'
  exact ⟨g, fun x => by rw [hg, h], fun k hi hj x => by simp [hg, f, hi, hj]⟩

private theorem posFlip (i : ℕ) :
    ∃ g : CubeGroup, (∀ x, (g x i : ℝ) = 1 - x i) ∧
      ∀ k, k ≠ i → ∀ x, g x k = x k := by
  let f := fun (x : HilbertCube) (k : ℕ) => if k = i then unitInterval.symm (x k) else x k
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    by_cases h : k = i <;> simp only [f, h, if_true, if_false] <;> fun_prop
  have hi : Function.Involutive f := by
    intro x
    funext k
    by_cases h : k = i <;> simp [f, h]
  obtain ⟨g, hg⟩ := posHomeo hf hi.bijective
  exact ⟨g, fun x => by rw [hg]; simp [f], fun k h x => by simp [hg, f, h]⟩

private theorem posOne (i : ℕ) (y : HilbertCube → I) (hy : Continuous y)
    (hy' : ∀ x x' : HilbertCube, (∀ k, k ≠ i → x k = x' k) → y x = y x')
    {a d t : ℝ} (ha : 0 < a) (ha' : a < 1) (hd : 0 < d) (ht : 0 < t) (ht' : t < 1) :
    ∃ g : CubeGroup, (∀ x, |(g x i : ℝ) - x i| ≤ d) ∧
      (∀ x, (a ≤ (x i : ℝ) ∨ (y x : ℝ) = 0) → (x i : ℝ) ≤ 1 - a →
        |(x i : ℝ) - y x| ≤ d → |(g x i : ℝ) - y x| ≤ t) ∧
      ∀ k, k ≠ i → ∀ x, g x k = x k := by
  let p := posSlide ha ha' hd ht ht'
  let f := fun (x : HilbertCube) (k : ℕ) => if k = i then p (y x) (x i) else x k
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    by_cases h : k = i
    · simp only [f, h, if_true]
      exact (posSlide_cont ha ha' hd ht ht').comp (hy.prodMk (continuous_apply i))
    · simp only [f, h, if_false]
      exact continuous_apply k
  have hb : Function.Bijective f := by
    constructor
    · intro x z hx
      have he : ∀ k, k ≠ i → x k = z k := fun k hk => by
        simpa [f, hk] using congrFun hx k
      have hyz := hy' x z he
      funext k
      by_cases hk : k = i
      · subst k
        apply (posSlide_bij ha ha' hd ht ht' (y z)).1
        simpa [f, hyz, p] using congrFun hx i
      exact he k hk
    · intro z
      obtain ⟨b,hb⟩ := (posSlide_bij ha ha' hd ht ht' (y z)).2 (z i)
      let x : HilbertCube := fun k => if k = i then b else z k
      have he : y x = y z := hy' x z (fun k hk => by simp [x, hk])
      refine ⟨x, ?_⟩
      funext k
      by_cases hk : k = i
      · subst k
        simp only [f, he, if_true]
        simpa [x, p] using hb
      simp [x, f, hk]
  obtain ⟨g,hg⟩ := posHomeo hf hb
  refine ⟨g, ?_, ?_, fun k hk x => by simp [hg, f, hk]⟩
  · intro x
    rw [hg]
    simp only [f, if_true]
    exact posSlide_move ha ha' hd ht ht' _ _
  · intro x
    rw [hg]
    simp only [f, if_true]
    exact posSlide_hit ha ha' hd ht ht' _ _

private theorem posUnitBound (a b : I) : |(a : ℝ) - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [a.property.1, b.property.1, a.property.2, b.property.2]

private theorem posPush {i j : ℕ} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ g : CubeGroup, (∀ x, |(g x i : ℝ) - x i| ≤ t) ∧
      (∀ x, |(g x j : ℝ) - x j| ≤ t) ∧
      (∀ x, x j = 0 → g x j = 0 ∧ (g x i : ℝ) = x i + t * (1 - (x i : ℝ))) ∧
      (∀ x, x i = 0 → (x j : ℝ) ≤ t / 2 → g x j = 0) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ x, g x k = x k := by
  obtain ⟨g,hg,hfix⟩ := posTwo hij _ (posSquare_cont ht ht') (posSquare_bij ht ht')
  have hi (x) := congrArg Prod.fst (hg x)
  have hj (x) := congrArg Prod.snd (hg x)
  dsimp only at hi hj
  refine ⟨g, fun x => by rw [hi]; exact (posSquare_move ht ht' _ _).1,
    fun x => by rw [hj]; exact (posSquare_move ht ht' _ _).2, ?_, ?_, hfix⟩
  · intro x hx
    rw [hi, hj, hx]
    exact (posSquare_edge ht ht' _).symm
  · intro x hx hy
    rw [hj, hx]
    exact posSquare_turn ht ht' hy

private theorem posTriangle {a b c u v : ℝ} (h₁ : |a-b| ≤ u) (h₂ : |b-c| ≤ v) :
    |a-c| ≤ u+v := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem posTurn {i j : ℕ} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ g : CubeGroup, (∀ x, |(g x i : ℝ) - x i| ≤ t+t) ∧
      (∀ x, x i = 0 → g x j = 0) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ x, g x k = x k := by
  obtain ⟨f,hf,ff⟩ := posFlip j
  obtain ⟨a,_,ha,ea,_,fa⟩ := posPush hij.symm ht ht'
  obtain ⟨b,_,eb,fb⟩ := posOne j (fun _ => 0) continuous_const (by intros; rfl)
    ht ht' (show (0:ℝ) < 1 by norm_num) (show 0 < t/2 by linarith) (by linarith)
  obtain ⟨c,hc,_,_,ec,fc⟩ := posPush hij ht ht'
  refine ⟨c * b * f * a * f, ?_, ?_, ?_⟩
  · intro x
    simp only [Homeomorph.mul_apply]
    apply posTriangle (hc _)
    rw [fb i hij, ff i hij]
    simpa only [ff i hij] using ha (f x)
  · intro x hx
    have h := ea (f x) (by rw [ff i hij, hx])
    have hh : (f (a (f x)) j : ℝ) ≤ 1-t := by
      rw [hf, h.2]
      nlinarith [(f x j).property.1]
    have hh' := eb (f (a (f x))) (Or.inr rfl) hh (posUnitBound _ _)
    simp only [Homeomorph.mul_apply]
    apply ec
    · rw [fb i hij, ff i hij, h.1]
    · simpa [abs_of_nonneg (b (f (a (f x))) j).property.1] using hh'
  · intro k hki hkj x
    simp only [Homeomorph.mul_apply, fc k hki hkj, fb k hkj, ff k hkj, fa k hkj hki]

private theorem posTrim {i j : ℕ} (hij : i ≠ j) {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    ∃ g : CubeGroup, (∀ x, |(g x i : ℝ) - x i| ≤ t+t) ∧
      (∀ x, x j = 0 → g x j = 0 ∧ t/2 ≤ (g x i : ℝ) ∧ (g x i : ℝ) ≤ 1-t/2) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ x, g x k = x k := by
  obtain ⟨f,hf,ff⟩ := posFlip i
  obtain ⟨a,ha,_,ea,_,fa⟩ := posPush hij ht (by linarith)
  refine ⟨f * a * f * a, ?_, ?_, ?_⟩
  · intro x
    simp only [Homeomorph.mul_apply]
    apply posTriangle _ (ha x)
    rw [hf]
    have hh := ha (f (a x))
    rw [hf, abs_le] at hh
    rw [abs_le]
    constructor <;> linarith
  · intro x hx
    have h := ea x hx
    have h' := ea (f (a x)) (by rw [ff j hij.symm, h.1])
    simp only [Homeomorph.mul_apply]
    refine ⟨by rw [ff j hij.symm, h'.1], ?_⟩
    have hu : t ≤ (a x i : ℝ) := by rw [h.2]; nlinarith [(x i).property.1]
    rw [hf, h'.2, hf]
    constructor <;> nlinarith [(a x i).property.2]
  · intro k hki hkj x
    simp only [Homeomorph.mul_apply, ff k hki, fa k hki hkj]

private theorem posPrepare (s : Finset ℕ) {j : ℕ} (hj : j ∉ s)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/2) :
    ∃ g : CubeGroup, (∀ i ∈ s, ∀ x, |(g x i : ℝ) - x i| ≤ t+t) ∧
      (∀ x, x j = 0 → g x j = 0 ∧ ∀ i ∈ s, t/2 ≤ (g x i : ℝ) ∧ (g x i : ℝ) ≤ 1-t/2) ∧
      ∀ k, k ∉ s → k ≠ j → ∀ x, g x k = x k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, not_or] at hj
    obtain ⟨g,hg,eg,fg⟩ := ih hj.2
    have hij : i ≠ j := Ne.symm hj.1
    obtain ⟨a,ha,ea,fa⟩ := posTrim hij ht ht'
    refine ⟨a * g, ?_, ?_, ?_⟩
    · intro k hk x
      rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [fg _ hi hij] using ha (g x)
      · rw [fa k (by rintro rfl; contradiction) (by rintro rfl; exact hj.2 hk)]
        exact hg k hk x
    · intro x hx
      have hh := eg x hx
      have hh' := ea (g x) hh.1
      simp only [Homeomorph.mul_apply]
      refine ⟨hh'.1, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hh'.2
      · rw [fa k (by rintro rfl; contradiction) (by rintro rfl; exact hj.2 hk)]
        exact hh.2 k hk
    · intro k hk hkj x
      simp only [Finset.mem_insert, not_or] at hk
      rw [Homeomorph.mul_apply, fa k hk.1 hkj, fg k hk.2 hkj]

-- Targets depend only on coordinates outside the finite set being changed.
private theorem posWrite (s : Finset ℕ) (y : ℕ → HilbertCube → I)
    (hy : ∀ i ∈ s, Continuous (y i))
    (hy' : ∀ i ∈ s, ∀ x x' : HilbertCube, (∀ k, k ∉ s → x k = x' k) → y i x = y i x')
    {a t : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t) (ht' : t < 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ g : CubeGroup, (∀ i ∈ s, ∀ x, |(g x i : ℝ) - x i| ≤ d i) ∧
      (∀ i ∈ s, ∀ x, a ≤ (x i : ℝ) → (x i : ℝ) ≤ 1-a →
        |(x i : ℝ) - y i x| ≤ d i → |(g x i : ℝ) - y i x| ≤ t) ∧
      ∀ k, k ∉ s → ∀ x, g x k = x k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,eg,fg⟩ := ih (fun k hk => hy k (Finset.mem_insert_of_mem hk))
      (fun k hk x x' he => hy' k (Finset.mem_insert_of_mem hk) x x'
        (fun l hl => he l (fun h => hl (Finset.mem_insert_of_mem h))))
    have yi := hy' i (Finset.mem_insert_self i s)
    obtain ⟨b,hb,eb,fb⟩ := posOne i (y i) (hy i (Finset.mem_insert_self i s))
      (fun x x' he => yi x x' (fun l hl => he l (fun h => hl (Finset.mem_insert.mpr (Or.inl h)))))
      ha ha' (hd i) ht ht'
    refine ⟨b * g, ?_, ?_, ?_⟩
    · intro k hk x
      rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [fg _ hi] using hb (g x)
      rw [fb k (by rintro rfl; contradiction)]
      exact hg k hk x
    · intro k hk x
      rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.mp hk with hki | hk
      · subst k
        have hh := eb (g x)
        have eq := yi (g x) x (fun l hl =>
          fg l (fun h => hl (Finset.mem_insert_of_mem h)) x)
        rw [fg i hi, eq] at hh
        exact fun h => hh (Or.inl h)
      rw [fb k (by rintro rfl; contradiction)]
      exact eg k hk x
    · intro k hk x
      simp only [Finset.mem_insert, not_or] at hk
      rw [Homeomorph.mul_apply, fb k hk.1, fg k hk.2]

-- Transfer the zero face to j. Copy the entries in s to spare coordinates z(k),
-- then use those copies as input to f. Only proximity to the range of f is needed.
private theorem posApprox (s p : Finset ℕ) (hps : p ⊆ s) (i : ℕ) (hi : i ∈ p)
    (f : C(HilbertCube,HilbertCube)) {t r : ℝ} (ht : 0 < t) (ht' : t < 1/2)
    (hr : 0 < r) (hr' : r < 1) (hf : ∀ k ∈ p, ∀ x, |(f x k : ℝ) - x k| ≤ t) :
    ∃ g : CubeGroup, (∀ k ∈ p, ∀ x, |(g x k : ℝ) - x k| ≤ 6*t) ∧
      ∀ x, x i = 0 → ∃ w, ∀ k ∈ s, |(g x k : ℝ) - f w k| ≤ r := by
  let j := s.sup id + 1
  let z := fun n : ℕ => j + 1 + n
  have hj : ∀ k ∈ s, k < j := by
    intro k hk
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hz : ∀ k, z k ∉ s := by
    intro k hk
    have h := hj _ hk
    unfold z at h
    omega
  have hinj : Function.Injective z := fun _ _ h => Nat.add_left_cancel h
  let b := s.image z
  have hbs : ∀ k ∈ s, k ∉ b := by
    intro k hk hb
    obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hb
    exact hz _ hk
  have hjb : j ∉ s ∪ b := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl _) (hj j h)
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
    unfold z at he
    omega
  have htu : t < 1 := by linarith
  have hta : 0 < t / 2 := by linarith
  have hta' : t / 2 < 1 := by linarith
  obtain ⟨u,hu,eu,fu⟩ := posTurn (hj i (hps hi)).ne ht htu
  obtain ⟨v,hv,ev,_⟩ := posPrepare (s ∪ b) hjb ht ht'
  let a := fun k => Function.invFun z k
  have haz (k) : a (z k) = k := Function.leftInverse_invFun hinj k
  let T := fun k (x : HilbertCube) => x (a k)
  have hT : ∀ k ∈ b, ∀ x x' : HilbertCube, (∀ l, l ∉ b → x l = x' l) → T k x = T k x' := by
    intro k hk x x' he
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    unfold T
    rw [haz]
    exact he _ (hbs _ hl)
  obtain ⟨c,_,ec,fc⟩ := posWrite b T (fun k _ => continuous_apply _) hT hta hta'
    ht htu (fun _ => 1) (fun _ => zero_lt_one)
  let E := fun (x : HilbertCube) (k : ℕ) => x (z k)
  have he : Continuous E := continuous_pi fun _ => continuous_apply _
  let Y := fun k (x : HilbertCube) => f (E x) k
  have hY : ∀ k ∈ s, Continuous (Y k) :=
    fun k _ => (continuous_apply k).comp (f.continuous.comp he)
  have hY' : ∀ k ∈ s, ∀ x x' : HilbertCube, (∀ l, l ∉ s → x l = x' l) → Y k x = Y k x' := by
    intro k _ x x' h
    have eq : E x = E x' := funext fun l => h _ (hz l)
    unfold Y
    rw [eq]
  let d := fun k => if k ∈ p then 2*t else 1
  have hd : ∀ k, 0 < d k := by intro k; unfold d; split <;> linarith
  obtain ⟨w,hw,ew,_⟩ := posWrite s Y hY hY' hta hta' hr hr' d hd
  refine ⟨w * c * v * u, ?_, ?_⟩
  · intro k hk x
    have hs := hps hk
    have hx : |(u x k : ℝ) - x k| ≤ t+t := by
      by_cases heq : k = i
      · subst k
        exact hu _
      rw [fu k heq (hj k hs).ne, sub_self, abs_zero]
      positivity
    have hh := posTriangle (hv k (Finset.mem_union_left _ hs) (u x)) hx
    have hh' := hw k hs (c (v (u x)))
    simp only [d, hk, if_true, fc k (hbs k hs)] at hh'
    simp only [Homeomorph.mul_apply]
    exact (posTriangle hh' hh).trans (by linarith)
  · intro x hx
    let q := v (u x)
    have hq := (ev _ (eu x hx)).2
    refine ⟨E (c q), ?_⟩
    intro k hk
    have hk' := hq k (Finset.mem_union_left b hk)
    have hb : z k ∈ b := Finset.mem_image_of_mem _ hk
    have hz' := hq (z k) (Finset.mem_union_right s hb)
    have hcopy := ec (z k) hb q hz'.1 hz'.2 (posUnitBound _ _)
    have hy : |(c q k : ℝ) - Y k (c q)| ≤ d k := by
      unfold d
      split
      next hkp =>
        have hc : |(c q k : ℝ) - E (c q) k| ≤ t := by
          rw [fc k (hbs k hk), abs_sub_comm]
          simpa only [T, haz, E] using hcopy
        have hfk := hf k hkp (E (c q))
        rw [abs_sub_comm] at hfk
        exact (posTriangle hc hfk).trans (by linarith)
      next => exact posUnitBound _ _
    exact ew k hk (c q) (by rw [fc k (hbs k hk)]; exact hk'.1)
      (by rw [fc k (hbs k hk)]; exact hk'.2) hy

private abbrev PosC := C(HilbertCube,HilbertCube)

private theorem posSeparate {K : Set (HilbertCube × HilbertCube)} (hK : IsCompact K)
    (hne : ∀ p ∈ K, p.1 ≠ p.2) :
    ∃ s : Finset ℕ, ∃ t : ℝ, 0 < t ∧ ∀ p ∈ K, ∃ k ∈ s, t < |(p.1 k : ℝ) - p.2 k| := by
  let V := fun n : ℕ => {p : HilbertCube × HilbertCube |
    ∃ k ∈ Finset.range (n+1), 1/((n:ℝ)+1) < |(p.1 k : ℝ) - p.2 k|}
  have ho : ∀ n, IsOpen (V n) := by
    intro n
    simp only [V, Set.ofPred_exists, Set.ofPred_and]
    apply isOpen_iUnion
    intro k
    apply IsOpen.inter
    · by_cases h : k ∈ Finset.range (n+1) <;> simp [h]
    · exact isOpen_lt continuous_const (by fun_prop)
  have hd : Monotone V := by
    intro n m h p hp
    obtain ⟨k,hk,hp⟩ := hp
    refine ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk)
      (Nat.succ_le_succ h)), lt_of_le_of_lt ?_ hp⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)
  have hs : K ⊆ ⋃ n, V n := by
    intro p hp
    obtain ⟨k,hk⟩ : ∃ k, p.1 k ≠ p.2 k := not_forall.mp (mt funext (hne p hp))
    have h : 0 < |(p.1 k : ℝ) - p.2 k| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun e => hk (Subtype.ext e)))
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt h
    refine mem_iUnion.mpr ⟨max n k, k, Finset.mem_range.mpr (by omega), ?_⟩
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (show (n:ℝ)+1 ≤ (max n k:ℕ) + (1:ℝ) by gcongr; exact le_max_left _ _)) hn
  obtain ⟨n,hn⟩ := hK.elim_directed_cover V ho hs hd.directed_le
  exact ⟨Finset.range (n+1), 1/((n:ℝ)+1), by positivity, fun p hp => hn hp⟩

private theorem posSmall {U : Set PosC} (hu : U ∈ 𝓝 (ContinuousMap.id HilbertCube)) :
    ∃ s : Finset ℕ, ∃ d : ℝ, 0 < d ∧ ∀ f : PosC,
      (∀ k ∈ s, ∀ x, |(f x k : ℝ) - x k| ≤ d) → f ∈ U := by
  let _ := TopologicalSpace.metrizableSpaceMetric HilbertCube
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  let K := {p : HilbertCube × HilbertCube | ε/2 ≤ dist p.1 p.2}
  have hk : IsCompact K :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  obtain ⟨s,t,ht,h⟩ := posSeparate hk (by
    intro p hp heq
    change ε/2 ≤ dist p.1 p.2 at hp
    rw [heq, dist_self] at hp
    linarith)
  refine ⟨s,t,ht,fun f hf => he ?_⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ ε/2)).mpr ?_) (by linarith)
  intro x
  by_contra! hx
  obtain ⟨k,hk,hk'⟩ := h (f x,x) hx.le
  exact (hf k hk x).not_gt hk'

private theorem posOpen (s : Finset ℕ) {t : ℝ} (ht : 0 < t) :
    {f : PosC | ∀ k ∈ s, ∀ x, |(f x k : ℝ) - x k| < t} ∈ 𝓝 (ContinuousMap.id HilbertCube) := by
  let W := {p : PosC × HilbertCube | ∀ k ∈ s, |(p.1 p.2 k : ℝ) - p.2 k| < t}
  have ho : IsOpen W := by
    simp only [W, ofPred_forall]
    apply isOpen_biInter_finset
    intro i _
    exact isOpen_lt (by fun_prop) continuous_const
  have hs : ({ContinuousMap.id HilbertCube} : Set PosC) ×ˢ Set.univ ⊆ W := by
    rintro ⟨f,x⟩ ⟨hf,_⟩
    change f = ContinuousMap.id HilbertCube at hf
    subst f
    intro k _
    simpa using ht
  obtain ⟨A,B,ha,_,hA,hB,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ ho hs
  refine mem_of_superset (ha.mem_nhds (hA (mem_singleton _))) ?_
  exact fun f hf k hk x => h (show (f,x) ∈ A ×ˢ B from ⟨hf,hB (mem_univ _)⟩) k hk

-- Work with forward and inverse maps together to obtain a closed Baire space.
private def posPairs : Set (PosC × PosC) :=
  {p | (∀ x, p.1 (p.2 x) = x) ∧ (∀ x, p.2 (p.1 x) = x)}

private theorem posClosed : IsClosed posPairs := by
  simp only [posPairs, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)

private theorem posBaire : BaireSpace posPairs := by
  let _ : IsClosed posPairs := posClosed
  let _ : CompleteSpace posPairs := IsClosed.completeSpace_coe
  infer_instance

private def posRep (g : CubeGroup) : posPairs :=
  ⟨((g : PosC), (g.symm : PosC)), g.apply_symm_apply, g.symm_apply_apply⟩

private def posGet (p : posPairs) : CubeGroup where
  toFun := p.val.1
  invFun := p.val.2
  left_inv := p.property.2
  right_inv := p.property.1
  continuous_toFun := p.val.1.continuous
  continuous_invFun := p.val.2.continuous

private theorem posGet_rep (g : CubeGroup) : posGet (posRep g) = g := Homeomorph.ext fun _ => rfl

private theorem posRep_get (p : posPairs) : posRep (posGet p) = p := by
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl))

private theorem posPerturb (g : CubeGroup) {U : Set posPairs} (hu : U ∈ 𝓝 (posRep g)) :
    ∃ s : Finset ℕ, ∃ d : ℝ, 0 < d ∧ ∀ h : CubeGroup,
      (∀ k ∈ s, ∀ x, |(h x k : ℝ) - x k| ≤ d) → posRep (h*g) ∈ U := by
  let L := fun p : PosC × PosC =>
    (p.1.comp (g : PosC), (g.symm : PosC).comp p.2)
  have hc : Continuous L :=
    ((ContinuousMap.continuous_precomp (Z := HilbertCube) (g : PosC)).comp continuous_fst).prodMk
      ((ContinuousMap.continuous_postcomp (X := HilbertCube) (g.symm : PosC)).comp continuous_snd)
  rw [nhds_subtype_eq_comap] at hu
  obtain ⟨V,hv,hsub⟩ := mem_comap.mp hu
  let e := ContinuousMap.id HilbertCube
  have hn : L ⁻¹' V ∈ 𝓝 (e,e) := hc.continuousAt.preimage_mem_nhds hv
  rw [nhds_prod_eq] at hn
  obtain ⟨A,ha,B,hb,hab⟩ := mem_prod_iff.mp hn
  obtain ⟨s,d,hd,h⟩ := posSmall (inter_mem ha hb)
  refine ⟨s,d,hd,fun w hw => hsub ?_⟩
  have hwi : ∀ k ∈ s, ∀ x, |(w.symm x k : ℝ) - x k| ≤ d := by
    intro k hk x
    simpa only [w.apply_symm_apply, abs_sub_comm (x k : ℝ)] using hw k hk (w.symm x)
  exact hab (show ((w : PosC), (w.symm : PosC)) ∈ A ×ˢ B from
    ⟨(h _ hw).1, (h _ hwi).2⟩)

private theorem posAvoidImage {A : Set HilbertCube} (ha : Avoidable A) (g : CubeGroup) :
    Avoidable (g '' A) := by
  refine ⟨(ha.1.isCompact.image g.continuous).isClosed, ?_⟩
  intro U hu
  let c := fun f : PosC => (g : PosC).comp (f.comp (g.symm : PosC))
  have hc : Continuous c :=
    (ContinuousMap.continuous_postcomp (X := HilbertCube) (g : PosC)).comp
      (ContinuousMap.continuous_precomp (Z := HilbertCube) (g.symm : PosC))
  have he : c (ContinuousMap.id HilbertCube) = ContinuousMap.id HilbertCube := by
    exact ContinuousMap.ext (fun x => g.apply_symm_apply x)
  obtain ⟨f,hf,hm⟩ := ha.2 (c ⁻¹' U) (hc.continuousAt.preimage_mem_nhds (by rw [he]; exact hu))
  refine ⟨c f,hf,?_⟩
  rintro x ⟨y,hy,eq⟩
  exact hm (g.symm x) ((g.injective (show g y = g (f (g.symm x)) from eq)) ▸ hy)

-- Move the zero face off g(A) using a map that misses g(A), then invert the move.
private theorem posAvoidZero {A : Set HilbertCube} (ha : Avoidable A) (i : ℕ)
    (g : CubeGroup) {U : Set posPairs} (hu : U ∈ 𝓝 (posRep g)) :
    ∃ w : CubeGroup, posRep w ∈ U ∧ ∀ x ∈ A, 0 < (w x i : ℝ) := by
  obtain ⟨p,d,hd,hp⟩ := posPerturb g hu
  let P := insert i p
  let t := min (d/6) (1/4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hA := posAvoidImage ha g
  obtain ⟨f,hf,hm⟩ := hA.2 _ (posOpen P ht)
  let K : Set (HilbertCube × HilbertCube) := (g '' A) ×ˢ Set.range f
  have hK : IsCompact K := hA.1.isCompact.prod (isCompact_range f.continuous)
  have hne : ∀ q ∈ K, q.1 ≠ q.2 := by
    rintro ⟨x,y⟩ ⟨hx,⟨z,rfl⟩⟩ he
    exact hm z ((show x = f z from he) ▸ hx)
  obtain ⟨s,r,hr,hs⟩ := posSeparate hK hne
  obtain ⟨h,hh,eh⟩ := posApprox (s ∪ P) P Finset.subset_union_right i
    (Finset.mem_insert_self _ _) f ht ht' (show 0 < min r (1/2) from lt_min hr (by norm_num))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (fun k hk x => (hf k hk x).le)
  refine ⟨h.symm * g, hp _ ?_, ?_⟩
  · intro k hk x
    have hx := hh k (Finset.mem_insert_of_mem hk) (h.symm x)
    rw [h.apply_symm_apply, abs_sub_comm] at hx
    exact hx.trans (by linarith [show t ≤ d/6 from min_le_left _ _])
  · intro x hx
    change 0 < (h.symm (g x) i : ℝ)
    by_contra! he
    have hz : h.symm (g x) i = 0 :=
      Subtype.ext (le_antisymm he (h.symm (g x) i).property.1)
    obtain ⟨w,hw⟩ := eh _ hz
    rw [h.apply_symm_apply] at hw
    obtain ⟨k,hk,hk'⟩ := hs (g x, f w) ⟨⟨x,hx,rfl⟩,⟨w,rfl⟩⟩
    exact ((hw k (Finset.mem_union_left _ hk)).trans (min_le_left _ _)).not_gt hk'

private def posLeft (w : CubeGroup) (p : posPairs) := posRep (w * posGet p)

private theorem posLeft_cont (w : CubeGroup) : Continuous (posLeft w) := by
  have hf : Continuous (fun p : posPairs => p.val.1) := continuous_subtype_val.fst
  have hg : Continuous (fun p : posPairs => p.val.2) := continuous_subtype_val.snd
  apply Continuous.subtype_mk
  exact ((ContinuousMap.continuous_postcomp (X := HilbertCube) (w : PosC)).comp hf).prodMk
    ((ContinuousMap.continuous_precomp (Z := HilbertCube) (w.symm : PosC)).comp hg)

private theorem posAvoidOne {A : Set HilbertCube} (ha : Avoidable A) (i : ℕ)
    (g : CubeGroup) {U : Set posPairs} (hu : U ∈ 𝓝 (posRep g)) :
    ∃ w : CubeGroup, posRep w ∈ U ∧ ∀ x ∈ A, (w x i : ℝ) < 1 := by
  obtain ⟨b,hb,_⟩ := posFlip i
  have hn : posLeft b⁻¹ ⁻¹' U ∈ 𝓝 (posRep (b * g)) := by
    apply (posLeft_cont _).continuousAt.preimage_mem_nhds
    simpa only [posLeft, posGet_rep, inv_mul_cancel_left] using hu
  obtain ⟨w,hw,hh⟩ := posAvoidZero ha i (b * g) hn
  refine ⟨b⁻¹ * w, ?_, ?_⟩
  · simpa only [mem_preimage, posLeft, posGet_rep] using hw
  intro x hx
  change (b.symm (w x) i : ℝ) < 1
  have h := hb (b.symm (w x))
  rw [b.apply_symm_apply] at h
  linarith [hh x hx]

private theorem posTestOpen {A V : Set HilbertCube} (ha : IsClosed A) (hv : IsOpen V) :
    IsOpen {p : posPairs | ∀ x ∈ A, posGet p x ∈ V} := by
  have hf : Continuous (fun p : posPairs => p.val.1) := continuous_subtype_val.fst
  exact (ContinuousMap.isOpen_setOfPred_mapsTo ha.isCompact hv).preimage hf

private def posInside (A : Set HilbertCube) (i : ℕ) : Set posPairs :=
  {p | ∀ x ∈ A, 0 < (posGet p x i : ℝ) ∧ (posGet p x i : ℝ) < 1}

private theorem posInside_open {A : Set HilbertCube} (ha : Avoidable A) (i : ℕ) :
    IsOpen (posInside A i) := by
  exact posTestOpen (V := (fun x : HilbertCube => (x i : ℝ)) ⁻¹' Set.Ioo 0 1) ha.1
    (isOpen_Ioo.preimage (show Continuous (fun x : HilbertCube => (x i : ℝ)) by fun_prop))

private theorem posInside_dense {A : Set HilbertCube} (ha : Avoidable A) (i : ℕ) :
    Dense (posInside A i) := by
  intro p
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp hu
  obtain ⟨w,hw,h⟩ := posAvoidZero ha i (posGet p) (U := O)
    (by rw [posRep_get]; exact ho.mem_nhds hp)
  let V : Set posPairs := {q | ∀ x ∈ A, 0 < (posGet q x i : ℝ)}
  have hv : IsOpen V := posTestOpen (V := {x | 0 < (x i : ℝ)}) ha.1
    (isOpen_lt continuous_const (by fun_prop))
  have hwv : posRep w ∈ V := by simpa only [V, mem_ofPred, posGet_rep] using h
  obtain ⟨u,hu',hu''⟩ := posAvoidOne ha i w ((ho.inter hv).mem_nhds ⟨hw,hwv⟩)
  refine ⟨posRep u,hO hu'.1,?_⟩
  intro x hx
  exact ⟨hu'.2 x hx,hu'' x hx⟩

-- A coordinate from R should approximate coordinate mn.1 to accuracy 1/(mn.2+1).
private def posCopies (R : Set ℕ) (A : Set HilbertCube) (mn : ℕ × ℕ) : Set posPairs :=
  ⋃ j : R, {p | ∀ x ∈ A, |(posGet p x j.val : ℝ) - posGet p x mn.1| < 1/((mn.2 : ℝ)+1)}

private theorem posCopies_open (R : Set ℕ) {A : Set HilbertCube} (ha : Avoidable A)
    (mn : ℕ × ℕ) : IsOpen (posCopies R A mn) := by
  apply isOpen_iUnion
  intro j
  exact posTestOpen (V := {x | |(x j.val : ℝ) - x mn.1| < 1/((mn.2 : ℝ)+1)}) ha.1
    (isOpen_lt (by fun_prop) continuous_const)

private theorem posClearance {A : Set HilbertCube} (ha : IsClosed A) (g : CubeGroup)
    (j : ℕ) (hg : ∀ x ∈ A, 0 < (g x j : ℝ) ∧ (g x j : ℝ) < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ A, a ≤ (g x j : ℝ) ∧ (g x j : ℝ) ≤ 1 - a := by
  by_cases h : A.Nonempty
  · let f := fun x => min (g x j : ℝ) (1-(g x j : ℝ))
    have hc : Continuous f := by unfold f; fun_prop
    obtain ⟨x,hx,hx'⟩ := ha.isCompact.exists_isMinOn h hc.continuousOn
    refine ⟨f x, lt_min (hg x hx).1 (sub_pos.mpr (hg x hx).2),
      lt_of_le_of_lt (min_le_left _ _) (hg x hx).2, ?_⟩
    intro z hz
    have hh := le_min_iff.mp (show f x ≤ min (g z j : ℝ) (1-(g z j : ℝ)) from hx' hz)
    exact ⟨hh.1, by linarith [hh.2]⟩
  · exact ⟨1/2, by norm_num, by norm_num, fun x hx => (h ⟨x,hx⟩).elim⟩

private theorem posInside_all {A : Set HilbertCube} (ha : Avoidable A) :
    Dense (⋂ i, posInside A i) := by
  let _ : BaireSpace posPairs := posBaire
  exact dense_iInter_of_isOpen (posInside_open ha) (posInside_dense ha)

private theorem posCopies_dense {R : Set ℕ} (hr : R.Infinite) {A : Set HilbertCube}
    (ha : Avoidable A) (mn : ℕ × ℕ) : Dense (posCopies R A mn) := by
  intro p
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp hu
  obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp (posInside_all ha p) O (ho.mem_nhds hp)
  let g := posGet q
  have he : posRep g = q := posRep_get q
  obtain ⟨s,d,hd,hs⟩ := posPerturb g (U := O) (by rw [he]; exact ho.mem_nhds hq)
  obtain ⟨j,hj,hj'⟩ := hr.exists_notMem_finset (insert mn.1 s)
  have hjm : j ≠ mn.1 ∧ j ∉ s := by simpa using hj'
  obtain ⟨a,ha0,ha1,hga⟩ := posClearance ha.1 g j (mem_iInter.mp hq' j)
  let r := 1/((mn.2 : ℝ)+1)
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  obtain ⟨w,_,ew,fw⟩ := posOne j (fun x => x mn.1) (continuous_apply _)
    (fun _ _ h => h _ hjm.1.symm) ha0 ha1 zero_lt_one (show 0 < r/2 by linarith) (by linarith)
  have hw : posRep (w*g) ∈ O := hs w (by
    intro k hk x
    rw [fw k (by rintro rfl; exact hjm.2 hk), sub_self, abs_zero]
    exact hd.le)
  refine ⟨posRep (w*g), hO hw, mem_iUnion.mpr ⟨⟨j,hj⟩, ?_⟩⟩
  intro x hx
  change |(w (g x) j : ℝ) - w (g x) mn.1| < r
  rw [fw mn.1 hjm.1.symm]
  exact lt_of_le_of_lt (ew (g x) (Or.inl (hga _ hx).1) (hga _ hx).2 (posUnitBound _ _))
    (by linarith)

private theorem posFinish : CanPosition := by
  intro R hr A ha U hu
  let _ : BaireSpace posPairs := posBaire
  let V := (⋂ i, posInside A i) ∩ (⋂ mn, posCopies R A mn)
  have hd : Dense V := by
    rw [show V = ⋂ mn : ℕ × ℕ, posInside A mn.1 ∩ posCopies R A mn from by
      ext q
      simp only [V, mem_inter_iff, mem_iInter]
      exact ⟨fun h mn => ⟨h.1 _,h.2 _⟩, fun h => ⟨fun i => (h (i,0)).1, fun mn => (h mn).2⟩⟩]
    apply dense_iInter_of_isOpen
    · intro mn
      exact (posInside_open ha mn.1).inter (posCopies_open R ha mn)
    · intro mn p
      rw [mem_closure_iff_nhds]
      intro W hw
      obtain ⟨O,ho,hopen,hp⟩ := mem_nhds_iff.mp hw
      obtain ⟨q,hq,h⟩ := mem_closure_iff_nhds.mp (posInside_dense ha mn.1 p) O (hopen.mem_nhds hp)
      obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (posCopies_dense hr ha mn q) _
        ((hopen.inter (posInside_open ha mn.1)).mem_nhds ⟨hq,h⟩)
      exact ⟨z,ho hz.1,hz.2,hz'⟩
  have hn : posGet ⁻¹' U ∈ 𝓝 (posRep 1) := by
    let _ : TopologicalSpace CubeGroup := compactOpenHomeo
    have hc : Continuous posGet := continuous_induced_rng.mpr
      (show Continuous (fun p : posPairs => p.val.1) from continuous_subtype_val.fst)
    apply hc.continuousAt.preimage_mem_nhds
    rw [posGet_rep]
    exact hu
  obtain ⟨q,hq,h⟩ := mem_closure_iff_nhds.mp (hd (posRep 1)) _ hn
  refine ⟨posGet q,hq,fun x hx i => mem_iInter.mp h.1 i x hx,?_⟩
  intro x hx y hy hxy
  apply (posGet q).injective
  funext k
  apply Subtype.ext
  by_contra hne
  have ht := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos ht)
  obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp h.2 (k,n))
  have h1 := hj x hx
  have h2 := hj y hy
  have he : posGet q x j.val = posGet q y j.val := congrFun hxy j
  rw [he, abs_sub_comm] at h1
  have hh := posTriangle h1.le h2.le
  dsimp only at hh
  linarith

end

theorem position_avoidable : CanPosition := by
  exact posFinish

-- Scale one piece of an interval map. Its displacement is greatest at the knot.
private theorem cx_scale {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hta : t ≤ a) :
    0 ≤ t / a * b ∧ t / a * b ≤ b ∧ |t / a * b - t| ≤ |b - a| := by
  have h0 : 0 ≤ t / a := div_nonneg ht ha.le
  have h1 : t / a ≤ 1 := (div_le_one ha).mpr hta
  refine ⟨mul_nonneg h0 hb.le, mul_le_of_le_one_left hb.le h1, ?_⟩
  rw [show t / a * b - t = t / a * (b - a) by
    rw [mul_sub, div_mul_cancel₀ _ ha.ne'], abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

private noncomputable def cxSlide (a b t : ℝ) : ℝ :=
  if t ≤ a then t / a * b else 1 - (1 - t) / (1 - a) * (1 - b)

private theorem cx_slide_bounds {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (t : unitInterval) :
    cxSlide a b t ∈ unitInterval ∧ |cxSlide a b t - t| ≤ |b - a| := by
  unfold cxSlide
  split
  next h =>
    obtain ⟨hl, hu, hd⟩ := cx_scale ha.1 hb.1 t.property.1 h
    exact ⟨⟨hl, hu.trans hb.2.le⟩, hd⟩
  next h =>
    have hta : 1 - (t : ℝ) ≤ 1 - a := sub_le_sub_left (le_of_not_ge h) 1
    obtain ⟨hl, hu, hd⟩ := cx_scale (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)
      (sub_nonneg.mpr t.property.2) hta
    refine ⟨⟨by linarith [hb.1], by linarith⟩, ?_⟩
    rw [show 1 - (1 - (t : ℝ)) / (1 - a) * (1 - b) - t =
      (1 - t) - (1 - t) / (1 - a) * (1 - b) by ring, abs_sub_comm]
    rw [show (1 - b) - (1 - a) = a - b by ring, abs_sub_comm a b] at hd
    exact hd

private theorem cx_slide_rev {a b : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) (t : ℝ) :
    cxSlide b a (cxSlide a b t) = t := by
  by_cases h : t ≤ a
  · have hu : t / a * b ≤ b :=
      mul_le_of_le_one_left hb.1.le ((div_le_one ha.1).mpr h)
    unfold cxSlide
    rw [if_pos h, if_pos hu,
      mul_div_cancel_right₀ _ hb.1.ne', div_mul_cancel₀ _ ha.1.ne']
  · have h1 : (1 - t) / (1 - a) < 1 :=
      (div_lt_one (sub_pos.mpr ha.2)).mpr (sub_lt_sub_left (lt_of_not_ge h) 1)
    have hl : ¬1 - (1 - t) / (1 - a) * (1 - b) ≤ b := by
      linarith [mul_lt_of_lt_one_left (sub_pos.mpr hb.2) h1]
    unfold cxSlide
    rw [if_neg h, if_neg hl, sub_sub_cancel,
      mul_div_cancel_right₀ _ (sub_pos.mpr hb.2).ne',
      div_mul_cancel₀ _ (sub_pos.mpr ha.2).ne', sub_sub_cancel]

private noncomputable def cxPerm (a b : ℝ) (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) : Equiv.Perm unitInterval where
  toFun t := ⟨cxSlide a b t, (cx_slide_bounds ha hb t).1⟩
  invFun t := ⟨cxSlide b a t, (cx_slide_bounds hb ha t).1⟩
  left_inv t := Subtype.ext (cx_slide_rev ha hb t)
  right_inv t := Subtype.ext (cx_slide_rev hb ha t)

private theorem cx_slide_knot {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    cxSlide a b a = b := by
  rw [cxSlide, if_pos le_rfl, div_self ha.1.ne', one_mul]

private theorem cx_cont_slide {X : Type} [TopologicalSpace X]
    {a b t : X → ℝ} (ca : Continuous a) (cb : Continuous b) (ct : Continuous t)
    (ha : ∀ x, a x ∈ Set.Ioo 0 1) :
    Continuous (fun x => cxSlide (a x) (b x) (t x)) := by
  have cl : Continuous (fun x => t x / a x * b x) := (ct.div ca (fun x => (ha x).1.ne')).mul cb
  have cr : Continuous (fun x => 1 - (1 - t x) / (1 - a x) * (1 - b x)) :=
    continuous_const.sub (((continuous_const.sub ct).div (continuous_const.sub ca)
      (fun x => (sub_pos.mpr (ha x).2).ne')).mul (continuous_const.sub cb))
  unfold cxSlide
  apply Continuous.if_le cl cr ct ca
  intro x hx
  simp only [hx, div_self (ha x).1.ne', div_self (sub_pos.mpr (ha x).2).ne',
    one_mul, sub_sub_cancel]

-- Clip the extended target to the allowed displacement from the extended source.
private noncomputable def cxClip (d a b : ℝ) : ℝ := max (a - d) (min b (a + d))

private theorem cx_clip_mem {d a b : ℝ} (hd : 0 < d) (ha : a ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioo 0 1) : cxClip d a b ∈ Set.Ioo 0 1 := by
  exact ⟨lt_of_lt_of_le (lt_min hb.1 (add_pos ha.1 hd)) (le_max_right _ _),
    max_lt ((sub_lt_self _ hd).trans ha.2) ((min_le_left _ _).trans_lt hb.2)⟩

private theorem cx_clip_bound {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    |cxClip d a b - a| ≤ d := by
  rw [abs_le]
  unfold cxClip
  constructor
  · linarith [le_max_left (a - d) (min b (a + d))]
  · exact sub_le_iff_le_add'.mpr (max_le (by linarith) (min_le_right _ _))

private theorem cx_clip_eq {d a b : ℝ} (h : |b - a| ≤ d) : cxClip d a b = b := by
  rw [abs_le] at h
  unfold cxClip
  rw [min_eq_left (by linarith : b ≤ a + d), max_eq_right (by linarith : a - d ≤ b)]

-- Extend interior values along a compact injective projection.
private theorem cx_extend {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {p : X → Y} (cp : Continuous p) (ip : Function.Injective p)
    {a : X → ℝ} (ca : Continuous a) (ha : ∀ x, a x ∈ Set.Ioo 0 1) :
    ∃ u : Y → ℝ, Continuous u ∧ (∀ y, u y ∈ Set.Ioo 0 1) ∧ ∀ x, u (p x) = a x := by
  let f : C(X, ℝ) := ⟨a, ca⟩
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨g, hg, eq⟩ := f.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Set.Ioo 0 1) ha hne (cp.isClosedEmbedding ip)
  exact ⟨g, g.continuous, hg, fun x => congrFun eq x⟩

-- Extend two real knot functions independently, then restore the required bound.
private theorem cx_tune {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {p : X → Y} (cp : Continuous p) (ip : Function.Injective p)
    {a b : X → unitInterval} (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ x, (a x : ℝ) ∈ Set.Ioo 0 1) (hb : ∀ x, (b x : ℝ) ∈ Set.Ioo 0 1)
    {d : ℝ} (hd : 0 < d) (hab : ∀ x, |(b x : ℝ) - a x| ≤ d) :
    ∃ m : Y → Equiv.Perm unitInterval,
      Continuous (fun q : Y × unitInterval => m q.1 q.2) ∧
      (∀ y t, |(m y t : ℝ) - t| ≤ d) ∧ ∀ x, m (p x) (a x) = b x := by
  obtain ⟨u, cu, hu, eu⟩ := cx_extend cp ip (continuous_subtype_val.comp ca) ha
  obtain ⟨v, cv, hv, ev⟩ := cx_extend cp ip (continuous_subtype_val.comp cb) hb
  let w : Y → ℝ := fun y => cxClip d (u y) (v y)
  have cw : Continuous w :=
    (cu.sub continuous_const).max (cv.min (cu.add continuous_const))
  have hw : ∀ y, w y ∈ Set.Ioo 0 1 := fun y => cx_clip_mem hd (hu y) (hv y)
  refine ⟨fun y => cxPerm (u y) (w y) (hu y) (hw y), ?_, ?_, ?_⟩
  · have hs : Continuous (fun q : Y × unitInterval => cxSlide (u q.1) (w q.1) q.2) :=
      cx_cont_slide (cu.comp continuous_fst) (cw.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd) (fun z => hu z.1)
    exact hs.subtype_mk (fun q => (cx_slide_bounds (hu q.1) (hw q.1) q.2).1)
  · intro y t
    exact (cx_slide_bounds (hu y) (hw y) t).2.trans (cx_clip_bound hd _ _)
  · intro x
    apply Subtype.ext
    change cxSlide (u (p x)) (w (p x)) (a x) = (b x : ℝ)
    have ew : w (p x) = (b x : ℝ) := by
      dsimp only [w]
      rw [eu, ev]
      exact cx_clip_eq (hab x)
    rw [ew, eu]
    exact cx_slide_knot (ha x)

private def cxRead (R : Set ℕ) (x : HilbertCube) : R → unitInterval :=
  fun i => x i.val

private theorem cx_read_cont (R : Set ℕ) : Continuous (cxRead R) :=
  continuous_pi (fun i => continuous_apply i.val)

-- Disjoint input and output coordinates give a bijection on every fiber.
private theorem cx_build (R : Set ℕ)
    (M : ℕ → (R → unitInterval) → Equiv.Perm unitInterval)
    (hc : ∀ i, Continuous (fun p : (R → unitInterval) × unitInterval => M i p.1 p.2))
    (hf : ∀ i ∈ R, ∀ y t, M i y t = t) :
    ∃ g : CubeGroup, ∀ x i, g x i = M i (cxRead R x) (x i) := by
  let f : HilbertCube → HilbertCube := fun x i => M i (cxRead R x) (x i)
  have cf : Continuous f := continuous_pi fun i =>
    (hc i).comp ((cx_read_cont R).prodMk (continuous_apply i))
  have hr : ∀ x, cxRead R (f x) = cxRead R x := by
    intro x
    funext i
    exact hf i.val i.property _ _
  have inj : Function.Injective f := by
    intro x y h
    have he : cxRead R x = cxRead R y := by rw [← hr x, h, hr]
    funext i
    have hi : M i (cxRead R x) (x i) = M i (cxRead R y) (y i) := congrFun h i
    rw [he] at hi
    exact (M i _).injective hi
  have sur : Function.Surjective f := by
    intro y
    let x : HilbertCube := fun i => (M i (cxRead R y)).symm (y i)
    have he : cxRead R x = cxRead R y := by
      funext i
      apply (M i.val (cxRead R y)).injective
      rw [hf i.val i.property (cxRead R y) (cxRead R y i)]
      exact Equiv.apply_symm_apply _ _
    refine ⟨x, ?_⟩
    funext i
    change M i (cxRead R x) (x i) = y i
    rw [he]
    exact Equiv.apply_symm_apply _ _
  let e := Equiv.ofBijective f ⟨inj, sur⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) cf, fun _ _ => rfl⟩

-- On a compact family F, the coordinates in R determine the parameter.
-- Keep those coordinates, and prescribe the coordinates of G elsewhere.
private theorem cx_block {X : Type} [TopologicalSpace X] [CompactSpace X]
    (R : Set ℕ) (F G : X → HilbertCube)
    (cf : Continuous F) (cg : Continuous G)
    (inj : Function.Injective (fun x => cxRead R (F x)))
    (hf : ∀ x i, (F x i : ℝ) ∈ Set.Ioo 0 1)
    (hg : ∀ x i, (G x i : ℝ) ∈ Set.Ioo 0 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hfg : ∀ x i, |(G x i : ℝ) - F x i| ≤ d i) :
    ∃ g : CubeGroup, (∀ z i, |(g z i : ℝ) - z i| ≤ d i) ∧
      (∀ x, ∀ i ∈ R, g (F x) i = F x i) ∧
      (∀ x, ∀ i ∉ R, g (F x) i = G x i) := by
  have hex : ∀ i : ℕ, ∃ m : (R → unitInterval) → Equiv.Perm unitInterval,
      Continuous (fun q : (R → unitInterval) × unitInterval => m q.1 q.2) ∧
      (∀ y t, |(m y t : ℝ) - t| ≤ d i) ∧
      (i ∈ R → ∀ y t, m y t = t) ∧
      (i ∉ R → ∀ x, m (cxRead R (F x)) (F x i) = G x i) := by
    intro i
    by_cases hi : i ∈ R
    · refine ⟨fun _ => Equiv.refl _, continuous_snd, ?_, fun _ _ _ => rfl,
        fun hn => (hn hi).elim⟩
      intro y t
      change |(t : ℝ) - t| ≤ d i
      simpa only [sub_self, abs_zero] using (hd i).le
    · obtain ⟨m, cm, hm, em⟩ := cx_tune ((cx_read_cont R).comp cf) inj
        ((continuous_apply i).comp cf) ((continuous_apply i).comp cg)
        (fun x => hf x i) (fun x => hg x i) (hd i) (fun x => hfg x i)
      exact ⟨m, cm, hm, fun h => (hi h).elim, fun _ => em⟩
  choose M hc hm he hr using hex
  obtain ⟨g, eg⟩ := cx_build R M hc he
  refine ⟨g, ?_, ?_, ?_⟩
  · intro z i
    rw [eg]
    exact hm i _ _
  · intro x i hi
    rw [eg]
    exact he i hi _ _
  · intro x i hi
    rw [eg]
    exact hr i hi x

-- Use complementary projections. Both block changes lead to the same point,
-- with the R coordinates from F and all remaining coordinates from G.
private theorem cx_match {X : Type} [TopologicalSpace X] [CompactSpace X]
    (R : Set ℕ) (F G : X → HilbertCube)
    (cf : Continuous F) (cg : Continuous G)
    (injF : Function.Injective (fun x => cxRead R (F x)))
    (injG : Function.Injective (fun x => cxRead Rᶜ (G x)))
    (hf : ∀ x i, (F x i : ℝ) ∈ Set.Ioo 0 1)
    (hg : ∀ x i, (G x i : ℝ) ∈ Set.Ioo 0 1)
    (d : ℕ → ℝ) (hd : ∀ i, 0 < d i)
    (hfg : ∀ x i, |(G x i : ℝ) - F x i| ≤ d i) :
    ∃ g : CubeGroup, (∀ z i, |(g z i : ℝ) - z i| ≤ 2 * d i) ∧
      ∀ x, g (F x) = G x := by
  obtain ⟨h, bh, lh, rh⟩ := cx_block R F G cf cg injF hf hg d hd hfg
  obtain ⟨k, bk, lk, rk⟩ := cx_block Rᶜ G F cg cf injG hg hf d hd (by
    intro x i
    rw [abs_sub_comm]
    exact hfg x i)
  have meet : ∀ x, h (F x) = k (G x) := by
    intro x
    funext i
    by_cases hi : i ∈ R
    · exact (lh x i hi).trans (rk x i (fun hni => hni hi)).symm
    · exact (rh x i hi).trans (lk x i hi).symm
  refine ⟨k⁻¹ * h, ?_, ?_⟩
  · intro z i
    change |(k.symm (h z) i : ℝ) - z i| ≤ 2 * d i
    have b := bk (k.symm (h z)) i
    rw [k.apply_symm_apply, abs_sub_comm] at b
    rw [two_mul]
    exact (abs_sub_le _ (h z i : ℝ) _).trans (add_le_add b (bh z i))
  · intro x
    change k.symm (h (F x)) = G x
    rw [meet, k.symm_apply_apply]

private theorem cx_partition : ∃ R : Set ℕ, R.Infinite ∧ Rᶜ.Infinite := by
  let R : Set ℕ := {i | i % 2 = 0}
  refine ⟨R, ?_, ?_⟩
  · have hi : Function.Injective (fun n : ℕ => 2 * n) := by
      intro x y h
      dsimp at h
      omega
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    change 2 * n % 2 = 0
    omega
  · have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
      intro x y h
      dsimp at h
      omega
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    change ¬(2 * n + 1) % 2 = 0
    omega

-- Detect the induced compact-open topology by finitely many coordinates.
private theorem cx_finite (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ g : CubeGroup, (∀ x, ∀ i < n, |(g x i : ℝ) - x i| < r) → g ∈ U := by
  by_contra hn
  push Not at hn
  choose g hg bad using fun n => hn n (1 / ((n : ℝ) + 1)) (by positivity)
  let f : ℕ → C(HilbertCube, HilbertCube) := fun n => (g n : C(HilbertCube, HilbertCube))
  have ht : Tendsto (fun p : ℕ × HilbertCube => (p.2, g p.1 p.2))
      (atTop ×ˢ (⊤ : Filter HilbertCube)) (uniformity HilbertCube) := by
    rw [Pi.uniformity (fun _ : ℕ => unitInterval)]
    apply tendsto_iInf.mpr
    intro i
    apply tendsto_comap_iff.mpr
    apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
    intro ε hε
    have hd : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)
    filter_upwards [tendsto_fst.eventually (eventually_gt_atTop i),
      tendsto_fst.eventually hd] with p hi hδ
    change dist (p.2 i) (g p.1 p.2 i) < ε
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    exact (hg p.1 p.2 i hi).trans hδ
  have unif : TendstoUniformly (fun n => ⇑(f n)) (ContinuousMap.id HilbertCube) atTop := by
    intro s hs
    obtain ⟨a, ha, b, hb, sub⟩ := mem_prod_iff.mp (ht hs)
    refine mem_of_superset ha ?_
    intro n h x
    exact sub (show (n, x) ∈ a ×ˢ b from ⟨h, (show pure x ≤ (⊤ : Filter HilbertCube) from le_top) hb⟩)
  have tc : Tendsto f atTop (𝓝 (ContinuousMap.id HilbertCube)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr unif
  have tg : Tendsto g atTop atId := by
    unfold atId compactOpenHomeo
    rw [nhds_induced]
    exact tendsto_comap_iff.mpr tc
  obtain ⟨n, h⟩ := (show ∀ᶠ n in atTop, g n ∈ U from tg hu).exists
  exact bad n h

private theorem cx_near (V : Set (HilbertCube × HilbertCube)) (vo : IsOpen V)
    (vd : ∀ x, (x,x) ∈ V) :
    {g : CubeGroup | ∀ x, (x, g x) ∈ V} ∈ atId := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  have hc : Continuous (fun g : CubeGroup => (g : C(HilbertCube, HilbertCube))) :=
    continuous_induced_dom
  have ce : Continuous (fun p : CubeGroup × HilbertCube => (p.2, p.1 p.2)) :=
    continuous_snd.prodMk ((hc.comp continuous_fst).eval continuous_snd)
  let O := (fun p : CubeGroup × HilbertCube => (p.2, p.1 p.2)) ⁻¹' V
  have sub : ({1} : Set CubeGroup) ×ˢ (Set.univ : Set HilbertCube) ⊆ O := by
    rintro ⟨g,x⟩ ⟨hg, _⟩
    change g = 1 at hg
    subst g
    exact vd x
  obtain ⟨S, T, so, to', hs, ht, inc⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (vo.preimage ce) sub
  refine mem_of_superset (so.mem_nhds (hs (Set.mem_singleton _))) ?_
  intro g hg x
  exact inc (show (g, x) ∈ S ×ˢ T from ⟨hg, ht (Set.mem_univ x)⟩)

private theorem cx_control (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ d : ℕ → ℝ, (∀ i, 0 < d i) ∧
      ∃ V : Set (HilbertCube × HilbertCube), IsOpen V ∧ (∀ x, (x, x) ∈ V) ∧
        (∀ p ∈ V, ∀ i, |(p.2 i : ℝ) - p.1 i| ≤ d i) ∧
        ∃ W ∈ atId, (∀ g ∈ W, ∀ x i, |(g x i : ℝ) - x i| ≤ d i) ∧
          ∀ g : CubeGroup, (∀ x i, |(g x i : ℝ) - x i| ≤ 8 * d i) → g ∈ U := by
  obtain ⟨n, r, hr, good⟩ := cx_finite U hu
  let d := fun i : ℕ => if i < n then r / 9 else 1
  let V : Set (HilbertCube × HilbertCube) :=
    ⋂ i ∈ Finset.range n, {p | |(p.2 i : ℝ) - p.1 i| < r / 9}
  have vo : IsOpen V := by
    apply isOpen_biInter_finset
    intro i _
    have c : Continuous (fun x : HilbertCube => (x i : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply i)
    exact isOpen_lt (((c.comp continuous_snd).sub (c.comp continuous_fst)).abs)
      continuous_const
  have vd : ∀ x, (x, x) ∈ V := by
    intro x
    simp only [V, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro i _
    positivity
  have vb : ∀ p ∈ V, ∀ i, |(p.2 i : ℝ) - p.1 i| ≤ d i := by
    intro p hp i
    dsimp only [d]
    split
    next hi =>
      exact le_of_lt (Set.mem_iInter₂.mp hp i (Finset.mem_range.mpr hi))
    next =>
      have h := (p.1 i).property
      have k := (p.2 i).property
      rw [abs_le]
      constructor <;> linarith [h.1, h.2, k.1, k.2]
  refine ⟨d, ?_, V, vo, vd, vb, _, cx_near V vo vd, ?_, ?_⟩
  · intro i
    dsimp only [d]
    split <;> positivity
  · intro g hg x
    exact vb _ (hg x)
  · intro g bg
    apply good g
    intro x i hi
    have b := bg x i
    rw [show d i = r / 9 from if_pos hi] at b
    linarith

theorem extend_avoidable (hp : CanPosition) : CanExtend := by
  intro U hu
  obtain ⟨d, hd, V, vo, vd, vb, W, hw, wb, small⟩ := cx_control U hu
  refine ⟨V, vo, vd, ?_⟩
  intro A B hA hB e he
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  obtain ⟨R, hR, hT⟩ := cx_partition
  obtain ⟨g, hg, ag, ig⟩ := hp R hR A hA W hw
  obtain ⟨k, hk, ak, ik⟩ := hp Rᶜ hT B hB W hw
  let F : A → HilbertCube := fun x => g x.val
  let G : A → HilbertCube := fun x => k (e x).val
  have cf : Continuous F := g.continuous.comp continuous_subtype_val
  have cg : Continuous G :=
    k.continuous.comp (continuous_subtype_val.comp e.continuous)
  have injF : Function.Injective (fun x => cxRead R (F x)) := by
    intro x y h
    exact Subtype.ext (ig x.property y.property h)
  have injG : Function.Injective (fun x => cxRead Rᶜ (G x)) := by
    intro x y h
    exact e.injective (Subtype.ext (ik (e x).property (e y).property h))
  have close : ∀ x i, |(G x i : ℝ) - F x i| ≤ 3 * d i := by
    intro x i
    have b₁ := abs_le.mp (wb k hk (e x).val i)
    have b₂ := abs_le.mp (vb _ (he x) i)
    have b₃ := abs_le.mp (wb g hg x.val i)
    change |(k (e x).val i : ℝ) - g x.val i| ≤ 3 * d i
    change -d i ≤ ((e x).val i : ℝ) - x.val i ∧ ((e x).val i : ℝ) - x.val i ≤ d i at b₂
    rw [abs_le]
    constructor <;> linarith only [b₁, b₂, b₃]
  obtain ⟨m, bm, em⟩ := cx_match R F G cf cg injF injG
    (fun x i => ag x.val x.property i)
    (fun x i => ak (e x).val (e x).property i)
    (fun i => 3 * d i) (fun i => mul_pos (by norm_num) (hd i)) close
  refine ⟨k⁻¹ * (m * g), small _ ?_, ?_⟩
  · intro z i
    change |(k.symm (m (g z)) i : ℝ) - z i| ≤ 8 * d i
    have bk := wb k hk (k.symm (m (g z))) i
    rw [k.apply_symm_apply] at bk
    have b₁ := abs_le.mp bk
    have b₂ := abs_le.mp (bm (g z) i)
    have b₃ := abs_le.mp (wb g hg z i)
    rw [abs_le]
    constructor <;> linarith only [b₁, b₂, b₃]
  · intro x
    change k.symm (m (F x)) = (e x).val
    rw [em]
    exact k.symm_apply_apply _

/- A chart identifies the cube with a closed piece K. Its inverse q is
extended continuously over the whole cube. The second closed piece E is
where a map extended from K must be the identity. -/
private structure SpChart where
  p : HilbertCube → HilbertCube
  q : HilbertCube → HilbertCube
  cp : Continuous p
  cq : Continuous q
  left : ∀ x, q (p x) = x
  K : Set HilbertCube
  E : Set HilbertCube
  ck : IsClosed K
  ce : IsClosed E
  cover : ∀ x, x ∈ K ∨ x ∈ E
  into : ∀ x, p x ∈ K
  right : ∀ x ∈ K, p (q x) = x

private def SpLift (r : SpChart) (f F : CubeGroup) : Prop :=
  (∀ x, F (r.p x) = r.p (f x)) ∧ ∀ x ∈ r.E, F x = x

private theorem sp_glue {A B : Set HilbertCube} (ha : IsClosed A) (hb : IsClosed B)
    {f g m : HilbertCube → HilbertCube} (hf : Continuous f) (hg : Continuous g)
    (hfa : ∀ x ∈ A, m x = f x) (hgb : ∀ x ∈ B, m x = g x) :
    ContinuousOn m (A ∪ B) := by
  apply ContinuousOn.union_of_isClosed _ _ ha hb
  · exact hf.continuousOn.congr hfa
  · exact hg.continuousOn.congr hgb

private theorem sp_push (r : SpChart) (f : CubeGroup)
    (fix : ∀ x, r.p x ∈ r.E → f x = x) :
    ∃ F : CubeGroup, SpLift r f F := by
  classical
  let m (x : HilbertCube) := if x ∈ r.E then x else r.p (f (r.q x))
  have hm : ∀ x ∈ r.E, m x = x := fun x hx => if_pos hx
  have hmK : ∀ x ∈ r.K, m x = r.p (f (r.q x)) := by
    intro x hx
    by_cases he : x ∈ r.E
    · rw [hm x he, fix _ (by rwa [r.right x hx]), r.right x hx]
    · exact if_neg he
  have hp (x) : m (r.p x) = r.p (f x) := by rw [hmK _ (r.into x), r.left]
  have hmc : Continuous m := by
    have h := sp_glue r.ck r.ce (r.cp.comp (f.continuous.comp r.cq)) continuous_id hmK hm
    rwa [show r.K ∪ r.E = Set.univ from Set.eq_univ_of_forall r.cover,
      continuousOn_univ] at h
  let n (x : HilbertCube) := if x ∈ r.E then x else r.p (f.symm (r.q x))
  have hn : ∀ x ∈ r.E, n x = x := fun x hx => if_pos hx
  have hq (x) : n (r.p x) = r.p (f.symm x) := by
    by_cases he : r.p x ∈ r.E
    · rw [hn _ he, f.symm_apply_eq.mpr (fix x he).symm]
    · simp only [n, if_neg he, r.left]
  have casesK (x) : (∃ y, r.p y = x) ∨ x ∈ r.E := by
    exact (r.cover x).imp (fun hx => ⟨r.q x, r.right x hx⟩) id
  have mn : Function.LeftInverse n m := by
    intro x
    rcases casesK x with ⟨y, rfl⟩ | he
    · rw [hp, hq, f.symm_apply_apply]
    · rw [hm x he, hn x he]
  have nm : Function.RightInverse n m := by
    intro x
    rcases casesK x with ⟨y, rfl⟩ | he
    · rw [hq, hp, f.apply_symm_apply]
    · rw [hn x he, hm x he]
  let e : HilbertCube ≃ HilbertCube := ⟨m, n, mn, nm⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hmc, hp, hm⟩

private theorem sp_pull (r : SpChart) (F : CubeGroup)
    (fix : ∀ x ∈ r.E, F x = x) :
    ∃ f : CubeGroup, SpLift r f F ∧ ∀ x, r.p x ∈ r.E → f x = x := by
  let m (x : HilbertCube) := r.q (F (r.p x))
  let n (x : HilbertCube) := r.q (F.symm (r.p x))
  have eqK (G : CubeGroup) (fg : ∀ x ∈ r.E, G x = x) (x : HilbertCube) :
      r.p (r.q (G (r.p x))) = G (r.p x) := by
    rcases r.cover (G (r.p x)) with hk | he
    · exact r.right _ hk
    · have hx := G.injective (fg _ he)
      rw [hx, r.left]
  have fsi : ∀ x ∈ r.E, F.symm x = x := by
    intro x hx
    exact F.symm_apply_eq.mpr (fix x hx).symm
  have mn : Function.LeftInverse n m := by
    intro x
    simp only [m, n, eqK F fix, F.symm_apply_apply, r.left]
  have nm : Function.RightInverse n m := by
    intro x
    simp only [m, n, eqK F.symm fsi, F.apply_symm_apply, r.left]
  let e : HilbertCube ≃ HilbertCube := ⟨m, n, mn, nm⟩
  have hmc : Continuous m := r.cq.comp (F.continuous.comp r.cp)
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hmc, ⟨fun x => (eqK F fix x).symm, fix⟩, ?_⟩
  intro x hx
  change r.q (F (r.p x)) = x
  rw [fix _ hx, r.left]

private def SpAlong (r : SpChart) (i : ℕ) : Prop :=
  ∀ (x : HilbertCube) (j : ℕ), j ≠ i → r.p x j = x j

private def SpValid (p : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ p x ∧ p x ≤ 1

private def sp_axis (i : ℕ) (p : ℝ → ℝ) (hp : SpValid p)
    (x : HilbertCube) : HilbertCube :=
  fun j => if j = i then ⟨p (x i), hp _ (x i).property.1 (x i).property.2⟩ else x j

private theorem sp_axis_eq (i : ℕ) (p : ℝ → ℝ) (hp : SpValid p)
    (x : HilbertCube) : (sp_axis i p hp x i : ℝ) = p (x i) := by
  simp [sp_axis]

private theorem sp_axis_other (i : ℕ) (p : ℝ → ℝ) (hp : SpValid p)
    (x : HilbertCube) (j : ℕ) (hj : j ≠ i) : sp_axis i p hp x j = x j :=
  if_neg hj

private theorem sp_cont (i : ℕ) : Continuous (fun x : HilbertCube => (x i : ℝ)) :=
  continuous_subtype_val.comp (continuous_apply i)

private theorem sp_axis_cont (i : ℕ) (p : ℝ → ℝ) (hp : SpValid p)
    (cp : Continuous p) : Continuous (sp_axis i p hp) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simp only [sp_axis, if_true]
    exact (cp.comp (sp_cont i)).subtype_mk _
  · simp only [sp_axis, if_neg hj]
    exact continuous_apply j

private theorem sp_chart (i : ℕ) (p q : ℝ → ℝ)
    (cp : Continuous p) (cq : Continuous q) (hp : SpValid p) (hq : SpValid q)
    (K E : Set HilbertCube) (ck : IsClosed K) (ce : IsClosed E)
    (cover : ∀ x, x ∈ K ∨ x ∈ E) (into : ∀ x, sp_axis i p hp x ∈ K)
    (left : ∀ a, 0 ≤ a → a ≤ 1 → q (p a) = a)
    (right : ∀ x ∈ K, p (q (x i)) = (x i : ℝ)) :
    ∃ r : SpChart, r.K = K ∧ r.E = E ∧ SpAlong r i ∧
      (∀ x, (r.p x i : ℝ) = p (x i)) ∧ ∀ x, (r.q x i : ℝ) = q (x i) := by
  refine ⟨⟨_, _, sp_axis_cont i p hp cp, sp_axis_cont i q hq cq,
    ?_, K, E, ck, ce, cover, into, ?_⟩, rfl, rfl, sp_axis_other i p hp,
    sp_axis_eq i p hp, sp_axis_eq i q hq⟩
  · intro x
    funext j
    by_cases hj : j = i
    · subst j
      apply Subtype.ext
      rw [sp_axis_eq, sp_axis_eq, left _ (x i).property.1 (x i).property.2]
    · rw [sp_axis_other _ _ _ _ _ hj, sp_axis_other _ _ _ _ _ hj]
  · intro x hx
    funext j
    by_cases hj : j = i
    · subst j
      apply Subtype.ext
      rw [sp_axis_eq, sp_axis_eq, right x hx]
    · rw [sp_axis_other _ _ _ _ _ hj, sp_axis_other _ _ _ _ _ hj]

private def sp_lo (i : ℕ) (a : ℝ) : Set HilbertCube := {x | (x i : ℝ) ≤ a}
private def sp_hi (i : ℕ) (a : ℝ) : Set HilbertCube := {x | a ≤ (x i : ℝ)}
private def sp_face (i : ℕ) (a : ℝ) : Set HilbertCube := {x | (x i : ℝ) = a}

private theorem sp_clo (i : ℕ) (a : ℝ) : IsClosed (sp_lo i a) :=
  isClosed_le (sp_cont i) continuous_const

private theorem sp_chi (i : ℕ) (a : ℝ) : IsClosed (sp_hi i a) :=
  isClosed_le continuous_const (sp_cont i)

private theorem sp_cf (i : ℕ) (a : ℝ) : IsClosed (sp_face i a) :=
  isClosed_eq (sp_cont i) continuous_const

private theorem sp_upper (s : ℕ) :
    ∃ r : SpChart, r.K = sp_hi s (1/2) ∧ r.E = sp_lo s (1/2) ∧ SpAlong r s ∧
      (∀ x, (r.p x s : ℝ) = ((x s : ℝ) + 1)/2) ∧
      ∀ x, (r.q x s : ℝ) = max 0 (2*(x s : ℝ) - 1) := by
  have hp : SpValid (fun a => (a+1)/2) := by
    intro a ha hb
    constructor <;> linarith
  have hq : SpValid (fun a => max 0 (2*a-1)) := by
    intro a ha hb
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
  refine sp_chart s _ _ (by fun_prop) (by fun_prop) hp hq _ _ (sp_chi _ _)
    (sp_clo _ _) (fun x => le_total ((1 : ℝ)/2) (x s : ℝ)) ?_ ?_ ?_
  · intro x
    change (1 : ℝ)/2 ≤ (sp_axis _ _ _ x s : ℝ)
    rw [sp_axis_eq]
    linarith [(x s).property.1]
  · intro a ha hb
    rw [max_eq_right (by linarith : 0 ≤ 2*((a+1)/2)-1)]
    ring
  · intro x hx
    change (1 : ℝ)/2 ≤ (x s : ℝ) at hx
    rw [max_eq_right (by linarith : 0 ≤ 2*(x s : ℝ)-1)]
    ring

private theorem sp_compress (s : ℕ) :
    ∃ r : SpChart, r.K = sp_lo s (2/3) ∧ r.E = sp_hi s (2/3) ∧ SpAlong r s ∧
      (∀ x, (r.p x s : ℝ) = min (x s : ℝ) (((x s : ℝ)+1)/3)) ∧
      ∀ x, (r.q x s : ℝ) = min 1 (max (x s : ℝ) (3*(x s : ℝ)-1)) := by
  have hp : SpValid (fun a => min a ((a+1)/3)) := by
    intro a ha hb
    exact ⟨le_min ha (by linarith), (min_le_left _ _).trans hb⟩
  have hq : SpValid (fun a => min 1 (max a (3*a-1))) := by
    intro a ha hb
    exact ⟨le_min zero_le_one (ha.trans (le_max_left _ _)), min_le_left _ _⟩
  refine sp_chart s _ _ (by fun_prop) (by fun_prop) hp hq _ _ (sp_clo _ _)
    (sp_chi _ _) (fun x => le_total (x s : ℝ) (2/3)) ?_ ?_ ?_
  · intro x
    change (sp_axis _ _ _ x s : ℝ) ≤ 2/3
    rw [sp_axis_eq]
    exact (min_le_right _ _).trans (by linarith [(x s).property.2])
  · intro a ha hb
    rcases le_total a (1/2) with h | h
    · rw [min_eq_left (by linarith : a ≤ (a+1)/3),
        max_eq_left (by linarith : 3*a-1 ≤ a), min_eq_right hb]
    · rw [min_eq_right (by linarith : (a+1)/3 ≤ a),
        max_eq_right (by linarith : (a+1)/3 ≤ 3*((a+1)/3)-1),
        show 3*((a+1)/3)-1 = a by ring, min_eq_right hb]
  · intro x hx
    change (x s : ℝ) ≤ 2/3 at hx
    generalize (x s : ℝ) = a at *
    rcases le_total a (1/2) with h | h
    · rw [max_eq_left (by linarith : 3*a-1 ≤ a), min_eq_right (by linarith : a ≤ 1),
        min_eq_left (by linarith : a ≤ (a+1)/3)]
    · rw [max_eq_right (by linarith : a ≤ 3*a-1),
        min_eq_right (by linarith : 3*a-1 ≤ 1),
        min_eq_right (by linarith : (3*a-1+1)/3 ≤ 3*a-1)]
      ring

private theorem sp_band (t : ℕ) (c d : ℝ) (hcd : InteriorPair c d) :
    ∃ r : SpChart, r.K = band t c d ∧ r.E = sp_lo t c ∪ sp_hi t d ∧ SpAlong r t ∧
      ∀ x, (r.p x t : ℝ) = c + (d-c)*(x t : ℝ) := by
  rcases hcd with ⟨hc, h, hd⟩
  have pos : 0 < d-c := sub_pos.mpr h
  have bounds (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
      c ≤ c + (d-c)*a ∧ c + (d-c)*a ≤ d := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg pos.le ha)
    · linarith [mul_le_mul_of_nonneg_left hb pos.le]
  have hp : SpValid (fun a => c + (d-c)*a) := by
    intro a ha hb
    exact ⟨hc.le.trans (bounds _ ha hb).1, (bounds _ ha hb).2.trans hd.le⟩
  have hq : SpValid (fun a => min 1 (max 0 ((a-c)/(d-c)))) := by
    intro a ha hb
    exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have ck : IsClosed (band t c d) := (sp_chi t c).inter (sp_clo t d)
  have cv : ∀ x, x ∈ band t c d ∨ x ∈ sp_lo t c ∪ sp_hi t d := by
    intro x
    change (c ≤ (x t : ℝ) ∧ (x t : ℝ) ≤ d) ∨ (x t : ℝ) ≤ c ∨ d ≤ (x t : ℝ)
    rcases le_total (x t : ℝ) c with h1 | h1
    · exact Or.inr (Or.inl h1)
    rcases le_total d (x t : ℝ) with h2 | h2
    · exact Or.inr (Or.inr h2)
    exact Or.inl ⟨h1, h2⟩
  have into : ∀ x, sp_axis t _ hp x ∈ band t c d := by
    intro x
    simp only [band, Set.mem_ofPred_eq, sp_axis_eq]
    exact bounds _ (x t).property.1 (x t).property.2
  have left (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
      min 1 (max 0 ((c + (d-c)*a-c)/(d-c))) = a := by
    have e : (c + (d-c)*a-c)/(d-c) = a := (div_eq_iff pos.ne').mpr (by ring)
    rw [e, max_eq_right ha, min_eq_right hb]
  have right (x) (hx : x ∈ band t c d) :
      c + (d-c)*min 1 (max 0 (((x t : ℝ)-c)/(d-c))) = (x t : ℝ) := by
    rw [max_eq_right (div_nonneg (sub_nonneg.mpr hx.1) pos.le),
      min_eq_right ((div_le_one pos).mpr (by linarith [hx.2]))]
    rw [mul_comm (d-c), div_mul_cancel₀ _ pos.ne']
    ring
  obtain ⟨r, hk, he, ha, hp', _⟩ := sp_chart t _ _ (by fun_prop) (by fun_prop)
    hp hq _ _ ck ((sp_clo t c).union (sp_chi t d)) cv into left right
  exact ⟨r, hk, he, ha, hp'⟩

/- Uniform control on the compact domain, with the topology in the
statement on the homeomorphism group throughout. -/
open scoped Uniformity in
private theorem sp_at (L : Filter CubeGroup) :
    L ≤ atId ↔ ∀ V ∈ 𝓤 HilbertCube, ∀ᶠ h in L, ∀ x, (x, h x) ∈ V := by
  unfold atId compactOpenHomeo
  rw [nhds_induced, ← map_le_iff_le_comap]
  change Tendsto (fun h : CubeGroup => (h : C(HilbertCube, HilbertCube))) L
    (𝓝 (ContinuousMap.id HilbertCube)) ↔ _
  exact ContinuousMap.tendsto_iff_tendstoUniformly

private def sp_test (V : Set (HilbertCube × HilbertCube)) : Set CubeGroup :=
  {g | ∀ x, (x, g x) ∈ V}

open scoped Uniformity in
private theorem sp_test_mem {V : Set (HilbertCube × HilbertCube)} (hv : V ∈ 𝓤 HilbertCube) :
    sp_test V ∈ atId := (sp_at atId).mp le_rfl V hv

open scoped Uniformity in
private theorem sp_basis (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V ∈ 𝓤 HilbertCube, sp_test V ⊆ U := by
  let L : Filter CubeGroup := {
    sets := {A | ∃ V ∈ 𝓤 HilbertCube, sp_test V ⊆ A}
    univ_sets := ⟨Set.univ, univ_mem, Set.subset_univ _⟩
    sets_of_superset := by
      rintro A B ⟨V, hv, h⟩ h'
      exact ⟨V, hv, h.trans h'⟩
    inter_sets := by
      rintro A B ⟨V, hv, h⟩ ⟨W, hw, h'⟩
      exact ⟨V ∩ W, inter_mem hv hw, fun g hg =>
        ⟨h (fun x => (hg x).1), h' (fun x => (hg x).2)⟩⟩ }
  have le : L ≤ atId := (sp_at L).mpr (fun V hv => ⟨V, hv, Set.Subset.rfl⟩)
  exact le hu

open scoped Uniformity in
private theorem sp_graph (V : Set (HilbertCube × HilbertCube)) (hv : IsOpen V)
    (hd : ∀ x, (x,x) ∈ V) : sp_test V ∈ atId := by
  apply sp_test_mem
  rw [← nhdsSet_diagonal_eq_uniformity, mem_nhdsSet_iff_forall]
  rintro ⟨x,y⟩ h
  change x = y at h
  subst y
  exact hv.mem_nhds (hd x)

private theorem sp_s_near (s : ℕ) :
    {g : CubeGroup | ∀ x, (g x s : ℝ) < (x s : ℝ) + 1/6} ∈ atId :=
  sp_graph {z | (z.2 s : ℝ) < (z.1 s : ℝ) + 1/6}
    (isOpen_lt ((sp_cont s).comp continuous_snd)
      (((sp_cont s).comp continuous_fst).add continuous_const))
    (fun x => by simp only [Set.mem_ofPred_eq]; linarith)

open scoped Uniformity in
private theorem sp_mul_near (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ T ∈ atId, (∀ f ∈ T, ∀ g ∈ T, f * g ∈ U) ∧
      ∀ f ∈ T, ∀ g ∈ T, f⁻¹ * g ∈ U := by
  obtain ⟨V, hv, small⟩ := sp_basis U hu
  obtain ⟨W, hw, comp⟩ := comp_mem_uniformity_sets hv
  have hs : Prod.swap ⁻¹' W ∈ 𝓤 HilbertCube := tendsto_swap_uniformity hw
  refine ⟨_, sp_test_mem (inter_mem hw hs), ?_, ?_⟩
  · intro f hf g hg
    apply small
    intro x
    exact comp ⟨g x, (hg x).1, (hf (g x)).1⟩
  · intro f hf g hg
    apply small
    intro x
    refine comp ⟨g x, (hg x).1, ?_⟩
    have e := (hf (f.symm (g x))).2
    change (f (f.symm (g x)), f.symm (g x)) ∈ W at e
    rwa [f.apply_symm_apply] at e

open scoped Uniformity in
private theorem sp_push_near (r : SpChart) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ T ∈ atId, ∀ f ∈ T, ∀ F, SpLift r f F → F ∈ U := by
  obtain ⟨V, hv, small⟩ := sp_basis U hu
  have h : UniformContinuous r.p := CompactSpace.uniformContinuous_of_continuous r.cp
  refine ⟨_, sp_test_mem (h hv), ?_⟩
  intro f hf F lift
  apply small
  intro x
  rcases r.cover x with hx | hx
  · have e := hf (r.q x)
    change (r.p (r.q x), r.p (f (r.q x))) ∈ V at e
    rwa [← lift.1, r.right x hx] at e
  · rw [lift.2 x hx]
    exact refl_mem_uniformity hv

private theorem sp_pull_near (r : SpChart) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ T ∈ atId, ∀ F ∈ T, ∀ f, SpLift r f F → f ∈ U := by
  obtain ⟨V, hv, small⟩ := sp_basis U hu
  have h : UniformContinuous r.q := CompactSpace.uniformContinuous_of_continuous r.cq
  refine ⟨_, sp_test_mem (h hv), ?_⟩
  intro F hf f lift
  apply small
  intro x
  have e := hf (r.p x)
  change (r.q (r.p x), r.q (F (r.p x))) ∈ V at e
  rwa [lift.1, r.left, r.left] at e

private theorem sp_av_sub {A B : Set HilbertCube} (h : Avoidable A)
    (hb : IsClosed B) (sub : B ⊆ A) : Avoidable B := by
  refine ⟨hb, ?_⟩
  intro U hu
  obtain ⟨f, hf, miss⟩ := h.2 U hu
  exact ⟨f, hf, fun x hx => miss x (sub hx)⟩

private theorem sp_av_union {A B : Set HilbertCube} (ha : Avoidable A) (hb : Avoidable B) :
    Avoidable (A ∪ B) := by
  refine ⟨ha.1.union hb.1, ?_⟩
  intro U hu
  obtain ⟨V, hVU, hV, hi⟩ := mem_nhds_iff.mp hu
  obtain ⟨f, hf, miss⟩ := ha.2 V (hV.mem_nhds hi)
  let T : Set C(HilbertCube, HilbertCube) := {g | Set.MapsTo g (Set.range f) Aᶜ}
  have ht : IsOpen T := ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_range f.continuous) ha.1.isOpen_compl
  have ht1 : ContinuousMap.id HilbertCube ∈ T := by
    rintro _ ⟨x, rfl⟩
    exact miss x
  have hv : (fun g : C(HilbertCube, HilbertCube) => g.comp f) ⁻¹' V ∈
      𝓝 (ContinuousMap.id HilbertCube) :=
    (hV.preimage (ContinuousMap.continuous_precomp (Z := HilbertCube) f)).mem_nhds
      (by simpa using hf)
  obtain ⟨g, hg, missB⟩ := hb.2 _ (inter_mem (ht.mem_nhds ht1) hv)
  refine ⟨g.comp f, hVU hg.2, ?_⟩
  intro x hx
  rcases hx with h | h
  · exact hg.1 (show f x ∈ Set.range f from ⟨x, rfl⟩) h
  · exact missB _ h

private theorem sp_av_chart {D B : Set HilbertCube} (hd : Avoidable D)
    (hb : IsClosed B) (p q : HilbertCube → HilbertCube) (hp : Continuous p)
    (hq : Continuous q) (hl : ∀ x, q (p x) = x)
    (sub : ∀ z, q z ∈ B → z ∈ D) : Avoidable B := by
  refine ⟨hb, ?_⟩
  intro U hu
  let a : C(HilbertCube, HilbertCube) := ⟨p, hp⟩
  let b : C(HilbertCube, HilbertCube) := ⟨q, hq⟩
  let m (f : C(HilbertCube, HilbertCube)) := b.comp (f.comp a)
  have hm : Continuous m :=
    (ContinuousMap.continuous_postcomp (X := HilbertCube) b).comp
      (ContinuousMap.continuous_precomp (Z := HilbertCube) a)
  have hi : m (ContinuousMap.id HilbertCube) = ContinuousMap.id HilbertCube :=
    ContinuousMap.ext hl
  obtain ⟨f, hf, miss⟩ := hd.2 (m ⁻¹' U)
    (hm.continuousAt.preimage_mem_nhds (by rwa [hi]))
  exact ⟨m f, hf, fun x hx => miss (p x) (sub _ hx)⟩

private def sp_ends (i : ℕ) := sp_face i 0 ∪ sp_face i 1

private theorem sp_av_ends (i : ℕ) : Avoidable (sp_ends i) := by
  refine ⟨(sp_cf i 0).union (sp_cf i 1), ?_⟩
  intro U hu
  let b (u : unitInterval) (a : ℝ) := (1-(u : ℝ))*a+(u : ℝ)/2
  have valid (u : unitInterval) : SpValid (b u) := by
    intro a ha hb
    have h := sub_nonneg.mpr u.property.2
    dsimp [b]
    constructor
    · exact add_nonneg (mul_nonneg h ha) (div_nonneg u.property.1 (by norm_num))
    · linarith [mul_le_mul_of_nonneg_left hb h, u.property.1]
  let m (u : unitInterval) : C(HilbertCube, HilbertCube) :=
    ⟨sp_axis i _ (valid u), sp_axis_cont _ _ _ (by unfold b; fun_prop)⟩
  have hm : Continuous m := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.uncurry, m, ContinuousMap.coe_mk, sp_axis, if_true]
      apply Continuous.subtype_mk
      unfold b
      fun_prop
    · simp only [Function.uncurry, m, ContinuousMap.coe_mk, sp_axis, if_neg hj]
      exact (continuous_apply j).comp continuous_snd
  have hi : m 0 = ContinuousMap.id HilbertCube := by
    apply ContinuousMap.ext
    intro x
    funext j
    by_cases hj : j = i
    · subst j
      apply Subtype.ext
      change (sp_axis i (b 0) (valid 0) x i : ℝ) = (x i : ℝ)
      simp [sp_axis_eq, b]
    · exact sp_axis_other i (b 0) (valid 0) x j hj
  have hn : m ⁻¹' U ∈ 𝓝 0 := hm.continuousAt.preimage_mem_nhds (by rwa [hi])
  have hr : (0 : unitInterval) ∈ closure (Set.Ioo (0 : unitInterval) 1) := by
    have h01 : (0 : unitInterval) < 1 := by norm_num
    rw [closure_Ioo h01.ne]
    exact ⟨le_rfl, h01.le⟩
  obtain ⟨u, hu', hu0⟩ := mem_closure_iff_nhds.mp hr _ hn
  have hu1 : (0 : ℝ) < u := hu0.1
  refine ⟨m u, hu', ?_⟩
  intro x hx
  have he : (m u x i : ℝ) = (1-(u : ℝ))*(x i : ℝ)+(u : ℝ)/2 :=
    sp_axis_eq i (b u) (valid u) x
  have h := sub_nonneg.mpr u.property.2
  rcases hx with h0 | h1
  · change (m u x i : ℝ) = 0 at h0
    linarith only [h0, he, hu1, mul_nonneg h (x i).property.1]
  · change (m u x i : ℝ) = 1 at h1
    linarith only [h1, he, hu1, mul_le_mul_of_nonneg_left (x i).property.2 h]

/- Extend a prescription which is the identity on A and m on B. The
image of B need only be contained in an avoidable closed set D. -/
private theorem sp_extend_piece (he : CanExtend) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V : Set (HilbertCube × HilbertCube), IsOpen V ∧ (∀ x, (x,x) ∈ V) ∧
      ∀ A B D : Set HilbertCube, Avoidable A → Avoidable B → Avoidable D →
      ∀ m : HilbertCube → HilbertCube, Continuous m → Set.MapsTo m B D →
        Set.InjOn m B → (∀ x ∈ B, x ∈ A → m x = x) →
        (∀ x ∈ B, m x ∈ A → m x = x) → (∀ x ∈ B, (x, m x) ∈ V) →
        ∃ k ∈ U, (∀ x ∈ A, k x = x) ∧ ∀ x ∈ B, k x = m x := by
  classical
  obtain ⟨V, hv, diag, ext⟩ := he U hu
  refine ⟨V, hv, diag, ?_⟩
  intro A B D ha hb hd m cm maps inj agree back near
  let w (x : HilbertCube) := if x ∈ B then m x else x
  have wb : ∀ x ∈ B, w x = m x := fun _ hx => if_pos hx
  have wa : ∀ x ∈ A, w x = x := by
    intro x hx
    by_cases h : x ∈ B
    · exact (wb x h).trans (agree x h hx)
    · exact if_neg h
  have wc : ContinuousOn w (A ∪ B) := sp_glue ha.1 hb.1 continuous_id cm wa wb
  have wi : Set.InjOn w (A ∪ B) := by
    intro x hx y hy eq
    rcases hx with h | h <;> rcases hy with j | j
    · rwa [wa x h, wa y j] at eq
    · rw [wa x h, wb y j] at eq
      exact eq.trans (back y j (by rwa [← eq]))
    · rw [wb x h, wa y j] at eq
      exact (back x h (by rwa [eq])).symm.trans eq
    · rw [wb x h, wb y j] at eq
      exact inj h j eq
  have hab := sp_av_union ha hb
  have hD : Avoidable (w '' (A ∪ B)) := by
    apply sp_av_sub (sp_av_union ha hd) (hab.1.isCompact.image_of_continuousOn wc).isClosed
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with h | h
    · rw [wa x h]
      exact Or.inl h
    · rw [wb x h]
      exact Or.inr (maps h)
  let e := Set.BijOn.equiv w wi.bijOn_image
  have ew (x : ↥(A ∪ B)) : (e x).val = w x.val := rfl
  have ec : Continuous e := wc.domRestrict.subtype_mk _
  let : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.mp hab.1.isCompact
  let l : ↥(A ∪ B) ≃ₜ ↥(w '' (A ∪ B)) := Continuous.homeoOfEquivCompactToT2 (f := e) ec
  have el (x : ↥(A ∪ B)) : (l x).val = w x.val := ew x
  have close (x : ↥(A ∪ B)) : (x.val, (l x).val) ∈ V := by
    rw [el]
    rcases x.property with h | h
    · rw [wa _ h]
      exact diag _
    · rw [wb _ h]
      exact near _ h
  obtain ⟨k, hk, kl⟩ := ext _ _ hab hD l close
  refine ⟨k, hk, ?_, ?_⟩
  · intro x hx
    exact (kl ⟨x, Or.inl hx⟩).trans (wa x hx)
  · intro x hx
    exact (kl ⟨x, Or.inr hx⟩).trans (wb x hx)

private def SpStable (S : Set HilbertCube) (s : ℕ) : Prop :=
  ∀ x y : HilbertCube, (∀ i, i ≠ s → x i = y i) → (x ∈ S ↔ y ∈ S)

private theorem sp_lift_fix (r : SpChart) (s : ℕ) (hr : SpAlong r s)
    (S : Set HilbertCube) (hs : SpStable S s)
    (k j : CubeGroup) (lift : SpLift r k j) (fix : ∀ x ∈ S, k x = x) :
    ∀ x ∈ S, j x = x := by
  intro x hx
  rcases r.cover x with hk | he
  · have hy := (hs _ _ (hr (r.q x))).mp (by rwa [r.right x hk])
    have e := lift.1 (r.q x)
    rwa [fix _ hy, r.right x hk] at e
  · exact lift.2 x he

/- Correct h by a small j above the middle face, so that h * j fixes
the upper face. All maps on the upper piece use its own cube coordinates. -/
private theorem sp_correct (he : CanExtend) (s : ℕ) (S : Set HilbertCube)
    (hs : Avoidable S) (stable : SpStable S s)
    (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V ∈ atId, ∀ h ∈ V, (∀ x ∈ S, h x = x) →
      ∃ j ∈ U, (∀ x ∈ S, j x = x) ∧ (∀ x ∈ sp_lo s (1/2), j x = x) ∧
        ∀ x ∈ sp_face s 1, (h * j) x = x := by
  obtain ⟨r, hk, hext, ha, p, q⟩ := sp_upper s
  have ps (x) : r.p x ∈ S ↔ x ∈ S := stable _ _ (ha x)
  have pt (x) : r.p x ∈ sp_face s 1 ↔ x ∈ sp_face s 1 := by
    change (r.p x s : ℝ) = 1 ↔ (x s : ℝ) = 1
    rw [p]
    constructor <;> intro h <;> linarith
  obtain ⟨T, ht, push⟩ := sp_push_near r U hu
  obtain ⟨W, hw, diag, extend⟩ := sp_extend_piece he T ht
  let Z := (fun z : HilbertCube × HilbertCube => (r.q z.2, r.q z.1)) ⁻¹' W
  have hz : IsOpen Z :=
    hw.preimage ((r.cq.comp continuous_snd).prodMk (r.cq.comp continuous_fst))
  refine ⟨_, inter_mem (sp_graph Z hz (fun x => diag _)) (sp_s_near s), ?_⟩
  intro h hh fix
  have high (x) (hx : x ∈ sp_face s 1) : h.symm x ∈ r.K := by
    rw [hk]
    change (1 : ℝ)/2 ≤ (h.symm x s : ℝ)
    have e := hh.2 (h.symm x)
    rw [h.apply_symm_apply] at e
    change (x s : ℝ) = 1 at hx
    linarith
  let A := sp_face s 0 ∪ S
  let B := sp_face s 1
  let D := (fun x => h (r.p x)) ⁻¹' B
  let m (x) := r.q (h.symm (r.p x))
  have avA : Avoidable A := sp_av_union
    (sp_av_sub (sp_av_ends s) (sp_cf s 0) Set.subset_union_left) hs
  have avB : Avoidable B :=
    sp_av_sub (sp_av_ends s) (sp_cf s 1) Set.subset_union_right
  have avD : Avoidable D := by
    apply sp_av_chart avB (avB.1.preimage (h.continuous.comp r.cp))
      (fun x => h (r.p x)) (fun z => r.q (h.symm z)) (h.continuous.comp r.cp)
      (r.cq.comp h.symm.continuous)
    · intro x
      rw [h.symm_apply_apply, r.left]
    · intro z hz'
      change h (r.p (r.q (h.symm z))) ∈ B at hz'
      by_cases hy : h.symm z ∈ r.K
      · rwa [r.right _ hy, h.apply_symm_apply] at hz'
      · rw [hk] at hy
        change ¬ (1 : ℝ)/2 ≤ (h.symm z s : ℝ) at hy
        have eq : (r.q (h.symm z) s : ℝ) = 0 := by
          rw [q, max_eq_left (by linarith)]
        have lt := hh.2 (r.p (r.q (h.symm z)))
        change (h (r.p (r.q (h.symm z))) s : ℝ) = 1 at hz'
        rw [p, eq] at lt
        linarith
  have cm : Continuous m := r.cq.comp (h.symm.continuous.comp r.cp)
  have pm (x) (hx : x ∈ B) : r.p (m x) = h.symm (r.p x) :=
    r.right _ (high _ ((pt x).mpr hx))
  have maps : Set.MapsTo m B D := by
    intro x hx
    change h (r.p (m x)) ∈ B
    rw [pm _ hx, h.apply_symm_apply]
    exact (pt x).mpr hx
  have inj : Set.InjOn m B := by
    intro x hx y hy e
    have e' := congrArg r.p e
    rw [pm _ hx, pm _ hy] at e'
    exact (show Function.LeftInverse r.q r.p from r.left).injective
      (h.symm.injective e')
  have agree (x) (hx : x ∈ B) (hy : x ∈ A) : m x = x := by
    rcases hy with h0 | hS
    · change (x s : ℝ) = 0 at h0
      change (x s : ℝ) = 1 at hx
      linarith
    · unfold m
      rw [h.symm_apply_eq.mpr (fix _ ((ps x).mpr hS)).symm, r.left]
  have back (x) (hx : x ∈ B) (hy : m x ∈ A) : m x = x := by
    have hm : h (r.p (m x)) = r.p x := by rw [pm _ hx, h.apply_symm_apply]
    rcases hy with h0 | hS
    · change (m x s : ℝ) = 0 at h0
      have lt := hh.2 (r.p (m x))
      rw [hm, p, p, h0] at lt
      change (x s : ℝ) = 1 at hx
      linarith
    · rw [fix _ ((ps _).mpr hS)] at hm
      exact (show Function.LeftInverse r.q r.p from r.left).injective hm
  have near (x) (_ : x ∈ B) : (x, m x) ∈ W := by
    have e := hh.1 (h.symm (r.p x))
    change (r.q (h (h.symm (r.p x))), m x) ∈ W at e
    rwa [h.apply_symm_apply, r.left] at e
  obtain ⟨k, hkt, ka, kb⟩ := extend A B D avA avB avD m cm maps inj agree back near
  have kfix (x) (hx : r.p x ∈ r.E) : k x = x := by
    apply ka x
    left
    rw [hext] at hx
    change (r.p x s : ℝ) ≤ 1/2 at hx
    rw [p] at hx
    change (x s : ℝ) = 0
    linarith [(x s).property.1]
  obtain ⟨j, lift⟩ := sp_push r k kfix
  refine ⟨j, push k hkt j lift, sp_lift_fix r s ha S stable k j lift
    (fun x hx => ka x (Or.inr hx)), ?_, ?_⟩
  · intro x hx
    exact lift.2 x (by rwa [hext])
  · intro x hx
    have hxK : x ∈ r.K := by
      rw [hk]
      change (1 : ℝ)/2 ≤ (x s : ℝ)
      change (x s : ℝ) = 1 at hx
      linarith
    have hxB : r.q x ∈ B := (pt _).mp (by rwa [r.right x hxK])
    have e := lift.1 (r.q x)
    rw [kb _ hxB, pm _ hxB, r.right x hxK] at e
    change h (j x) = x
    rw [e, h.apply_symm_apply]

private theorem sp_whole (he : CanExtend) (s : ℕ) (S : Set HilbertCube)
    (hs : Avoidable S) (stable : SpStable S s)
    (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V ∈ atId, ∀ h ∈ V, (∀ x ∈ S, h x = x) →
      ∃ f ∈ U, ∃ g ∈ U, (∀ x ∈ S, f x = x) ∧ (∀ x ∈ S, g x = x) ∧
        FixedOff f (side s false) ∧ FixedOff g (side s true) ∧ h = f * g := by
  obtain ⟨r, hk, hext, ha, p, _⟩ := sp_compress s
  have low (x : HilbertCube) (hx : (x s : ℝ) ≤ 1/2) : r.p x = x := by
    funext i
    by_cases hi : i = s
    · subst i
      apply Subtype.ext
      rw [p, min_eq_left (by linarith)]
    · exact ha _ _ hi
  obtain ⟨T, ht, _, div⟩ := sp_mul_near U hu
  obtain ⟨N, hn, push⟩ := sp_push_near r (U ∩ T) (inter_mem hu ht)
  obtain ⟨M, hm, mul, _⟩ := sp_mul_near N hn
  obtain ⟨L, hl, corr⟩ := sp_correct he s S hs stable M hm
  refine ⟨_, inter_mem (inter_mem hl hm) (inter_mem ht (sp_s_near s)), ?_⟩
  intro h hh fix
  obtain ⟨j, hj, js, jl, jt⟩ := corr h hh.1.1 fix
  have edge (x) (hx : r.p x ∈ r.E) : (h * j) x = x := by
    apply jt
    rw [hext] at hx
    change (2 : ℝ)/3 ≤ (r.p x s : ℝ) at hx
    rw [p, le_min_iff] at hx
    change (x s : ℝ) = 1
    linarith [hx.2, (x s).property.2]
  obtain ⟨f, lift⟩ := sp_push r (h * j) edge
  have hf := push _ (mul h hh.1.2 j hj) f lift
  have fs := sp_lift_fix r s ha S stable _ f lift (by
    intro x hx
    change h (j x) = x
    rw [js _ hx, fix _ hx])
  have agree (x : HilbertCube) (hx : (x s : ℝ) ≤ 1/3) : f x = h x := by
    have small := hh.2.2 x
    have xlow : (x s : ℝ) ≤ 1/2 := by linarith
    have hlow : (h x s : ℝ) ≤ 1/2 := by linarith
    have e := lift.1 x
    change f (r.p x) = r.p (h (j x)) at e
    rwa [low x xlow, jl x xlow, low (h x) hlow] at e
  refine ⟨f, hf.1, f⁻¹ * h, div f hf.2 h hh.2.1, fs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change f.symm (h x) = x
    exact f.symm_apply_eq.mpr ((fix _ hx).trans (fs _ hx).symm)
  · intro x hx
    apply lift.2
    rw [hext]
    change ¬ (x s : ℝ) ≤ 2/3 at hx
    exact (lt_of_not_ge hx).le
  · intro x hx
    change ¬ (1 : ℝ)/3 ≤ (x s : ℝ) at hx
    change f.symm (h x) = x
    exact f.symm_apply_eq.mpr (agree x (lt_of_not_ge hx).le).symm
  · simp

/- A homeomorphism supported on the band also fixes the two boundary
faces, by approaching each face from outside the band in coordinate t. -/
private theorem sp_wall (t : ℕ) (c d : ℝ) (hcd : InteriorPair c d)
    (h : CubeGroup) (fix : FixedOff h (band t c d)) :
    ∀ x ∈ sp_lo t c ∪ sp_hi t d, h x = x := by
  intro x hx
  by_cases hb : x ∈ band t c d
  case neg => exact fix x hb
  let a := x t
  let m (u : unitInterval) : HilbertCube := fun i => if i = t then u else x i
  have cm : Continuous m := by
    apply continuous_pi
    intro i
    by_cases hi : i = t
    · simp only [m, if_pos hi]
      exact continuous_id
    · simp only [m, if_neg hi]
      exact continuous_const
  have ma : m a = x := by
    funext i
    by_cases hi : i = t
    · subst i
      exact if_pos rfl
    · exact if_neg hi
  have mc (u) : m u t = u := if_pos rfl
  let F := {u : unitInterval | h (m u) = m u}
  have cf : IsClosed F := isClosed_eq (h.continuous.comp cm) cm
  suffices a ∈ F by
    change h (m a) = m a at this
    rwa [ma] at this
  have ha : (0 : unitInterval) < a := show (0 : ℝ) < x t from hcd.1.trans_le hb.1
  have ha' : a < (1 : unitInterval) := show (x t : ℝ) < 1 from hb.2.trans_lt hcd.2.2
  rcases hx with h1 | h1
  · have sub : Set.Ioo 0 a ⊆ F := by
      intro u hu
      apply fix
      intro hk
      have hu' : (u : ℝ) < x t := hu.2
      have h2 := hk.1
      rw [mc] at h2
      exact (hu'.trans_le h1).not_ge h2
    exact closure_minimal sub cf (show a ∈ closure (Set.Ioo 0 a) by
      rw [closure_Ioo ha.ne]
      exact ⟨ha.le, le_rfl⟩)
  · have sub : Set.Ioo a 1 ⊆ F := by
      intro u hu
      apply fix
      intro hk
      have hu' : (x t : ℝ) < u := hu.1
      have h2 := hk.2
      rw [mc] at h2
      exact (lt_of_le_of_lt h1 hu').not_ge h2
    exact closure_minimal sub cf (show a ∈ closure (Set.Ioo a 1) by
      rw [closure_Ioo ha'.ne]
      exact ⟨le_rfl, ha'.le⟩)

private theorem sp_band_split (he : CanExtend) (s t : ℕ) (c d : ℝ) (hst : s ≠ t)
    (hcd : InteriorPair c d) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V ∈ atId, ∀ h ∈ V, FixedOff h (band t c d) →
      ∃ f ∈ U, ∃ g ∈ U, FixedOff f (band t c d ∩ side s false) ∧
        FixedOff g (band t c d ∩ side s true) ∧ h = f * g := by
  obtain ⟨r, hk, hext, ha, p⟩ := sp_band t c d hcd
  have stable : SpStable (sp_ends t) s := by
    intro x y e
    simp only [sp_ends, Set.mem_union, sp_face, Set.mem_ofPred_eq, e t hst.symm]
  have edge (x) : r.p x ∈ r.E ↔ x ∈ sp_ends t := by
    rw [hext]
    change (r.p x t : ℝ) ≤ c ∨ d ≤ (r.p x t : ℝ) ↔
      (x t : ℝ) = 0 ∨ (x t : ℝ) = 1
    rw [p]
    have pos := sub_pos.mpr hcd.2.1
    constructor
    · rintro (h|h)
      · left
        by_contra hn
        have lt := lt_of_le_of_ne (x t).property.1 (Ne.symm hn)
        linarith [mul_pos pos lt]
      · right
        by_contra hn
        have lt := lt_of_le_of_ne (x t).property.2 hn
        linarith [mul_lt_mul_of_pos_left lt pos]
    · rintro (h|h)
      · left
        rw [h]
        simp
      · right
        rw [h]
        linarith
  obtain ⟨T, ht, push⟩ := sp_push_near r U hu
  obtain ⟨M, hm, cut⟩ := sp_whole he s (sp_ends t) (sp_av_ends t) stable T ht
  obtain ⟨V, hv, pull⟩ := sp_pull_near r M hm
  refine ⟨V, hv, ?_⟩
  intro h hh fix
  obtain ⟨m, lift, mf⟩ := sp_pull r h (by rw [hext]; exact sp_wall t c d hcd h fix)
  obtain ⟨f, hf, g, hg, fs, gs, fl, gr, eq⟩ :=
    cut m (pull h hh m lift) (fun x hx => mf x ((edge x).mpr hx))
  obtain ⟨F, hF⟩ := sp_push r f (fun x hx => fs x ((edge x).mp hx))
  obtain ⟨G, hG⟩ := sp_push r g (fun x hx => gs x ((edge x).mp hx))
  have support (b : Bool) (a A : CubeGroup) (l : SpLift r a A) (fa : FixedOff a (side s b)) :
      FixedOff A (band t c d ∩ side s b) := by
    intro x hx
    rcases r.cover x with hK | hE
    · have hy : r.q x ∉ side s b := by
        intro hy
        apply hx
        refine ⟨by rwa [← hk], ?_⟩
        have e := ha (r.q x) s hst
        rw [r.right x hK] at e
        simpa only [side, Set.mem_ofPred_eq, e] using hy
      have e := l.1 (r.q x)
      rwa [fa _ hy, r.right x hK] at e
    · exact l.2 _ hE
  refine ⟨F, push _ hf _ hF, G, push _ hg _ hG,
    support false _ _ hF fl, support true _ _ hG gr, ?_⟩
  ext x : 1
  change h x = F (G x)
  rcases r.cover x with hK | hE
  · have e : h (r.p (r.q x)) = F (G (r.p (r.q x))) := by
      rw [lift.1, hG.1, hF.1, eq]
      rfl
    rwa [r.right x hK] at e
  · rw [lift.2 x hE, hG.2 x hE, hF.2 x hE]

theorem split_small (he : CanExtend) : CanSplit := by
  intro s R hR U hu
  rcases hR with rfl | ⟨t, c, d, hst, hcd, rfl⟩
  · have h0 : Avoidable ∅ :=
      sp_av_sub (sp_av_ends s) isClosed_empty (Set.empty_subset _)
    obtain ⟨V, hv, cut⟩ := sp_whole he s ∅ h0 (by intro x y _; rfl) U hu
    refine ⟨V, hv, ?_⟩
    intro h hh _
    obtain ⟨f, hf, g, hg, _, _, fl, gr, eq⟩ := cut h hh (by simp)
    rw [Set.univ_inter, Set.univ_inter]
    exact ⟨f, hf, g, hg, fl, gr, eq⟩
  · exact sp_band_split he s t c d hst hcd U hu

private theorem sel_collision (W : Set CubeGroup) (hw : Covering W)
    (H : Set ℕ → CubeGroup) :
    ∃ J K : Set ℕ, ∃ j : ℕ, j ∉ J ∧ j ∈ K ∧ (H J)⁻¹ * H K ∈ W ^ 2 := by
  classical
  obtain ⟨D, hD, cov⟩ := hw.2.2
  have cover : ∀ J : Set ℕ, ∃ d : D, d.val⁻¹ * H J ∈ W := by
    intro J
    obtain ⟨d, hd, hg⟩ := cov (H J)
    exact ⟨⟨d, hd⟩, hg⟩
  choose r hr using cover
  have common : ∀ J K, r J = r K → (H J)⁻¹ * H K ∈ W ^ 2 := by
    intro J K he
    have h₁ := hr J
    rw [he] at h₁
    have h₂ := Set.mul_mem_mul (hw.2.1 _ h₁) (hr K)
    rw [sq]
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h₂
  have : Countable D := hD.to_subtype
  have hn : ¬ Function.Injective r := by
    intro hi
    have hc : Countable (Set ℕ) := Function.Injective.countable hi
    obtain ⟨⟨e, he⟩⟩ := hc
    let S : Set ℕ := {n | ∃ B : Set ℕ, e B = n ∧ n ∉ B}
    have h : e S ∉ S := by
      rintro ⟨B, hb, hn⟩
      exact hn (by rw [he hb]; exact ⟨B, hb, hn⟩)
    exact h ⟨S, rfl, h⟩
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨J, K, he, hne⟩ := hn
  by_cases h : K ⊆ J
  · obtain ⟨j, hj, hk⟩ := Set.not_subset.mp (fun sub => hne (Set.Subset.antisymm sub h))
    exact ⟨K, J, j, hk, hj, common K J he.symm⟩
  · obtain ⟨j, hk, hj⟩ := Set.not_subset.mp h
    exact ⟨J, K, j, hj, hk, common J K he⟩

private theorem sel_maps {f : CubeGroup} {A : Set HilbertCube} (h : FixedOff f A) :
    Set.MapsTo f A A := by
  intro x hx
  by_contra hn
  have he : f x = x := f.injective (h (f x) hn)
  exact hn (he.symm ▸ hx)

private theorem sel_inv_fixed {f : CubeGroup} {A : Set HilbertCube} (h : FixedOff f A) :
    FixedOff f⁻¹ A := by
  intro x hx
  change f.symm x = x
  exact f.symm_apply_eq.mpr (h x hx).symm

private theorem sel_fixed_mono {A B : Set HilbertCube} {f : CubeGroup}
    (h : FixedOff f A) (sub : A ⊆ B) : FixedOff f B :=
  fun x hx => h x (fun ha => hx (sub ha))

-- On each L-shaped level min(x,y) = s, use t = x - y as parameter.
-- Its endpoints are -L and L for L = 1 - s.
private noncomputable def selF (L t : ℝ) : ℝ :=
  min (5 * t + 4 * L) ((2 * L + t) / 3)

private noncomputable def selG (L u : ℝ) : ℝ :=
  max ((u - 4 * L) / 5) (3 * u - 2 * L)

private theorem selF_bounds (L t : ℝ) (ht : -L ≤ t ∧ t ≤ L) :
    -L ≤ selF L t ∧ selF L t ≤ L := by
  unfold selF
  exact ⟨le_min (by linarith) (by linarith), min_le_of_right_le (by linarith)⟩

private theorem selG_bounds (L t : ℝ) (ht : -L ≤ t ∧ t ≤ L) :
    -L ≤ selG L t ∧ selG L t ≤ L := by
  unfold selG
  exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩

private theorem selGF (L t : ℝ) : selG L (selF L t) = t := by
  unfold selG selF
  rw [min_def]
  split <;> rw [max_def] <;> split <;> linarith

private theorem selFG (L t : ℝ) : selF L (selG L t) = t := by
  unfold selF selG
  rw [max_def]
  split <;> rw [min_def] <;> split <;> linarith

private abbrev SelSquare := unitInterval × unitInterval

private noncomputable def selS (p : SelSquare) : ℝ := min (p.1 : ℝ) (p.2 : ℝ)
private noncomputable def selT (p : SelSquare) : ℝ := (p.1 : ℝ) - (p.2 : ℝ)

private theorem selST_bounds (p : SelSquare) :
    0 ≤ selS p ∧ -(1 - selS p) ≤ selT p ∧ selT p ≤ 1 - selS p := by
  have h₁ := p.1.property
  have h₂ := p.2.property
  change 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 at h₁
  change 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 at h₂
  unfold selS selT
  rw [min_def]
  split <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private noncomputable def selBend (F : ℝ → ℝ → ℝ)
    (hb : ∀ L t, -L ≤ t ∧ t ≤ L → -L ≤ F L t ∧ F L t ≤ L)
    (p : SelSquare) : SelSquare :=
  let s := selS p
  let u := F (1 - s) (selT p)
  have hs : 0 ≤ s := (selST_bounds p).1
  have hu : -(1 - s) ≤ u ∧ u ≤ 1 - s := hb _ _ (selST_bounds p).2
  (⟨s + max u 0, by
    change 0 ≤ s + max u 0 ∧ s + max u 0 ≤ 1
    rw [max_def]
    split <;> constructor <;> linarith⟩,
   ⟨s + max (-u) 0, by
    change 0 ≤ s + max (-u) 0 ∧ s + max (-u) 0 ≤ 1
    rw [max_def]
    split <;> constructor <;> linarith⟩)

private theorem selBend_st (F : ℝ → ℝ → ℝ)
    (hb : ∀ L t, -L ≤ t ∧ t ≤ L → -L ≤ F L t ∧ F L t ≤ L)
    (p : SelSquare) :
    selS (selBend F hb p) = selS p ∧
    selT (selBend F hb p) = F (1 - selS p) (selT p) := by
  let s := selS p
  let u := F (1 - s) (selT p)
  change min (s + max u 0) (s + max (-u) 0) = s ∧
    (s + max u 0) - (s + max (-u) 0) = u
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), min_eq_left (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), min_eq_right (by linarith)]
    constructor <;> linarith

private theorem selST_ext {p q : SelSquare}
    (hs : selS p = selS q) (ht : selT p = selT q) : p = q := by
  unfold selS at hs
  unfold selT at ht
  apply Prod.ext <;> apply Subtype.ext <;> rw [min_def, min_def] at hs <;>
    split_ifs at hs <;> linarith

private noncomputable def selTurn : SelSquare ≃ₜ SelSquare where
  toFun := selBend selF selF_bounds
  invFun := selBend selG selG_bounds
  left_inv p := by
    obtain ⟨h₁, h₂⟩ := selBend_st selF selF_bounds p
    obtain ⟨h₃, h₄⟩ := selBend_st selG selG_bounds (selBend selF selF_bounds p)
    apply selST_ext (h₃.trans h₁)
    rw [h₄, h₁, h₂, selGF]
  right_inv p := by
    obtain ⟨h₁, h₂⟩ := selBend_st selG selG_bounds p
    obtain ⟨h₃, h₄⟩ := selBend_st selF selF_bounds (selBend selG selG_bounds p)
    apply selST_ext (h₃.trans h₁)
    rw [h₄, h₁, h₂, selFG]
  continuous_toFun := by
    change Continuous (fun p : SelSquare => selBend selF selF_bounds p)
    dsimp only [selBend, selF, selS, selT]
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : SelSquare => selBend selG selG_bounds p)
    dsimp only [selBend, selG, selS, selT]
    fun_prop

private theorem selTurn_bounds (p : SelSquare) (hp : (p.2 : ℝ) ≤ 2 / 3) :
    1 / 3 ≤ ((selTurn p).1 : ℝ) ∧ ((selTurn p).2 : ℝ) ≤ 2 / 3 ∧
      ((p.1 : ℝ) ≤ 2 / 3 → ((selTurn p).1 : ℝ) ≤ 8 / 9) := by
  let x := (p.1 : ℝ)
  let y := (p.2 : ℝ)
  let s := selS p
  have hs : 0 ≤ s := (selST_bounds p).1
  have hx : s ≤ x := min_le_left _ _
  have hy : s ≤ y := min_le_right _ _
  change y ≤ 2 / 3 at hp
  have hu : selF (1 - s) (selT p) = (2 * (1 - s) + (x - y)) / 3 := by
    change min (5 * (x - y) + 4 * (1 - s)) _ = _
    apply min_eq_right
    change (2 * (1 - s) + (x - y)) / 3 ≤ _
    linarith
  let u := selF (1 - s) (selT p)
  change 1 / 3 ≤ s + max u 0 ∧ s + max (-u) 0 ≤ 2 / 3 ∧
    (x ≤ 2 / 3 → s + max u 0 ≤ 8 / 9)
  have h : 0 ≤ u := by unfold u; rw [hu]; linarith
  rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  unfold u
  rw [hu]
  refine ⟨by linarith, by linarith, fun _ => by linarith⟩

-- An increasing reparametrization with a prescribed middle range.
private noncomputable def selLine (c d x : ℝ) : ℝ :=
  max (1 - 10 * (1 - x)) (min (10 * x) (c + (d - c) * x))

private theorem selLine_strict {c d : ℝ} (h : InteriorPair c d) : StrictMono (selLine c d) := by
  have ha : StrictMono (fun x : ℝ => 1 - 10 * (1 - x)) := by
    intro x y hxy
    dsimp
    linarith
  have hb : StrictMono (fun x : ℝ => 10 * x) := by
    intro x y hxy
    dsimp
    linarith
  have hc : StrictMono (fun x : ℝ => c + (d - c) * x) := by
    intro x y hxy
    dsimp
    linarith [mul_lt_mul_of_pos_left hxy (sub_pos.mpr h.2.1)]
  intro x y hxy
  unfold selLine
  exact max_lt (lt_max_of_lt_left (ha hxy)) (lt_max_of_lt_right
    (lt_min (min_lt_of_left_lt (hb hxy)) (min_lt_of_right_lt (hc hxy))))

private theorem selLine_range {c d : ℝ} (h : InteriorPair c d) :
    selLine c d 0 = 0 ∧ selLine c d 1 = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  unfold selLine
  constructor <;> rw [max_def, min_def] <;> split_ifs <;> linarith

private noncomputable def selRow (c d : ℝ) (h : InteriorPair c d) :
    unitInterval ≃ₜ unitInterval := by
  have h₀ := (selLine_range h).1
  have h₁ := (selLine_range h).2
  have hs := selLine_strict h
  let f : unitInterval → unitInterval := fun x => ⟨selLine c d x, by
    exact ⟨h₀.ge.trans (hs.monotone x.property.1), (hs.monotone x.property.2).trans h₁.le⟩⟩
  have mono : StrictMono f := fun _ _ hxy => hs hxy
  have surj : Function.Surjective f := by
    have hc : Continuous (selLine c d) := by unfold selLine; fun_prop
    intro y
    have hy : (y : ℝ) ∈ Set.Icc (selLine c d 0) (selLine c d 1) := by
      rw [h₀, h₁]
      exact y.property
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      hc.continuousOn hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  exact (mono.orderIsoOfSurjective f surj).toHomeomorph

private theorem selRow_bounds {c d : ℝ} (h : InteriorPair c d) (x : unitInterval)
    (hx : (1 : ℝ) / 3 ≤ x) (hx' : (x : ℝ) ≤ 8 / 9) :
    c ≤ (selRow c d h x : ℝ) ∧ (selRow c d h x : ℝ) ≤ d := by
  change c ≤ selLine c d x ∧ selLine c d x ≤ d
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hp := mul_nonneg (sub_nonneg.mpr h₂.le) x.property.1
  have hq := mul_le_of_le_one_right (sub_nonneg.mpr h₂.le) x.property.2
  unfold selLine
  exact ⟨le_max_of_le_right (le_min (by linarith) (by linarith)),
    max_le (by linarith) (min_le_of_right_le (by linarith))⟩

private theorem selSquare_move (c d : ℝ) (h : InteriorPair c d) (k : Bool) :
    ∃ e : SelSquare ≃ₜ SelSquare, ∀ p : SelSquare,
      (if k then (1 : ℝ) / 3 ≤ p.1 else (p.1 : ℝ) ≤ 2 / 3) →
        c ≤ ((e p).1 : ℝ) ∧ ((e p).1 : ℝ) ≤ d := by
  let r := unitInterval.symmHomeomorph
  let z : unitInterval ≃ₜ unitInterval := if k then r else Homeomorph.refl _
  let a := (Homeomorph.prodComm unitInterval unitInterval).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) z)
  let b := selTurn.trans (Homeomorph.prodCongr r (Homeomorph.refl _))
  let e := selTurn.trans (Homeomorph.prodCongr (selRow c d h) (Homeomorph.refl _))
  refine ⟨(a.trans b).trans e, ?_⟩
  intro p hp
  have ha : ((a p).2 : ℝ) ≤ 2 / 3 := by
    change (z p.1 : ℝ) ≤ 2 / 3
    cases k
    · exact hp
    · change (1 : ℝ) / 3 ≤ p.1 at hp
      change 1 - (p.1 : ℝ) ≤ 2 / 3
      linarith
  obtain ⟨h₁, h₂, -⟩ := selTurn_bounds (a p) ha
  have hb : ((b (a p)).1 : ℝ) ≤ 2 / 3 := by
    change 1 - ((selTurn (a p)).1 : ℝ) ≤ 2 / 3
    linarith
  have ht : ((b (a p)).2 : ℝ) ≤ 2 / 3 := h₂
  obtain ⟨h₃, -, h₄⟩ := selTurn_bounds (b (a p)) ht
  exact selRow_bounds h _ h₃ (h₄ hb)

-- Independent square actions on the coordinate pairs (2*i, 2*i+1).
private noncomputable def selPairs : HilbertCube ≃ₜ (ℕ → SelSquare) where
  toFun x i := (x (2*i), x (2*i+1))
  invFun y n := if n % 2 = 0 then (y (n/2)).1 else (y (n/2)).2
  left_inv x := by
    funext n
    dsimp
    split
    · exact congrArg x (show 2 * (n / 2) = n by omega)
    · exact congrArg x (show 2 * (n / 2) + 1 = n by omega)
  right_inv y := by
    funext i
    change (if (2*i) % 2 = 0 then (y (2*i/2)).1 else (y (2*i/2)).2,
      if (2*i+1) % 2 = 0 then (y ((2*i+1)/2)).1 else (y ((2*i+1)/2)).2) = y i
    rw [if_pos (by omega), if_neg (by omega), show 2*i/2 = i by omega,
      show (2*i+1)/2 = i by omega]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro n
    by_cases h : n % 2 = 0
    · simp only [if_pos h]
      fun_prop
    · simp only [if_neg h]
      fun_prop

private noncomputable def selAction (e : ℕ → SelSquare ≃ₜ SelSquare) : CubeGroup :=
  (selPairs.trans (Homeomorph.piCongrRight e)).trans selPairs.symm

private theorem selAction_apply (e : ℕ → SelSquare ≃ₜ SelSquare)
    (x : HilbertCube) (i : ℕ) : selPairs (selAction e x) i = e i (selPairs x i) := by
  change selPairs (selPairs.symm ((Homeomorph.piCongrRight e) (selPairs x))) i = _
  exact congrArg (fun z : ℕ → SelSquare => z i) (selPairs.apply_symm_apply ((Homeomorph.piCongrRight e) (selPairs x)))

private theorem selTransport (W : Set CubeGroup) (hw : Covering W) :
    ∃ t : ℕ, ∀ c d, InteriorPair c d → ∀ k : Bool,
      ∃ w ∈ W ^ 2, Set.MapsTo w (side t k) (band t c d) := by
  classical
  by_contra hn
  push Not at hn
  choose c d cd k bad using fun i : ℕ => hn (2*i)
  choose e he using fun i => selSquare_move (c i) (d i) (cd i) (k i)
  let E (J : Set ℕ) (i : ℕ) := if i ∈ J then e i else Homeomorph.refl _
  let H (J : Set ℕ) := selAction (E J)
  obtain ⟨J, K, j, hj, hk, hW⟩ := sel_collision W hw H
  apply bad j _ hW
  intro x hx
  let y := (H J).symm (H K x)
  have hp : selPairs y j = e j (selPairs x j) := by
    have hy : H J y = H K x := (H J).apply_symm_apply _
    have ht := congrArg (fun z => selPairs z j) hy
    change selPairs (selAction (E J) y) j = selPairs (selAction (E K) x) j at ht
    rw [selAction_apply, selAction_apply] at ht
    simpa only [E, if_neg hj, if_pos hk, Homeomorph.refl_apply, id] using ht
  change c j ≤ ((selPairs y j).1 : ℝ) ∧ ((selPairs y j).1 : ℝ) ≤ d j
  rw [hp]
  exact he j (selPairs x j) hx

-- Each point is acted on by at most one member of the family.
private noncomputable def selPatch (E : ℕ → Set HilbertCube) (g : ℕ → CubeGroup)
    (x : HilbertCube) : HilbertCube := by
  classical
  exact if h : ∃ i, x ∈ E i then g h.choose x else x

private theorem selPatch_on {E : ℕ → Set HilbertCube}
    (hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j)
    (g : ℕ → CubeGroup) (i : ℕ) (x : HilbertCube) (hx : x ∈ E i) :
    selPatch E g x = g i x := by
  have h : ∃ j, x ∈ E j := ⟨i, hx⟩
  unfold selPatch
  rw [dif_pos h, hd _ _ x h.choose_spec hx]

private theorem selPatch_off {E : ℕ → Set HilbertCube} (g : ℕ → CubeGroup)
    (x : HilbertCube) (hx : ¬ ∃ i, x ∈ E i) : selPatch E g x = x := by
  unfold selPatch
  rw [dif_neg hx]

private theorem selPatch_cancel {E : ℕ → Set HilbertCube}
    (hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j)
    {g f : ℕ → CubeGroup} (hg : ∀ i, FixedOff (g i) (E i))
    (hfg : ∀ i x, f i (g i x) = x) :
    Function.LeftInverse (selPatch E f) (selPatch E g) := by
  intro x
  by_cases h : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := h
    rw [selPatch_on hd g i x hi, selPatch_on hd f i _ (sel_maps (hg i) hi)]
    exact hfg i x
  · rw [selPatch_off g x h, selPatch_off f x h]

private theorem selPatch_cont {E : ℕ → Set HilbertCube} (ho : ∀ i, IsOpen (E i))
    (hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j)
    {g : ℕ → CubeGroup} (hg : ∀ i, FixedOff (g i) (E i))
    (ht : Tendsto (fun i => (g i : C(HilbertCube, HilbertCube))) atTop
      (𝓝 (ContinuousMap.id HilbertCube))) : Continuous (selPatch E g) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : ∃ i, x ∈ E i
  · obtain ⟨i, hi⟩ := h
    apply (g i).continuous.continuousAt.congr
    filter_upwards [(ho i).mem_nhds hi] with y hy
    exact (selPatch_on hd g i y hy).symm
  · change Tendsto (selPatch E g) (𝓝 x) (𝓝 (selPatch E g x))
    rw [selPatch_off g x h]
    apply tendsto_def.mpr
    intro V hv
    have he : ContinuousAt (fun z : C(HilbertCube, HilbertCube) × HilbertCube => z.1 z.2)
        (ContinuousMap.id HilbertCube, x) := continuous_eval.continuousAt
    have hm := he.preimage_mem_nhds hv
    rw [nhds_prod_eq] at hm
    obtain ⟨A, ha, B, hb, hsub⟩ := mem_prod_iff.mp hm
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually ha)
    have hall : ∀ᶠ y in 𝓝 x, ∀ i ∈ Set.Iio N, g i y ∈ V := by
      apply (eventually_all_finite (Set.finite_Iio N)).mpr
      intro i _
      apply (g i).continuous.continuousAt.preimage_mem_nhds
      rw [hg i x (fun hi => h ⟨i, hi⟩)]
      exact hv
    filter_upwards [hv, hb, hall] with y hy hyB hyall
    change selPatch E g y ∈ V
    by_cases hh : ∃ i, y ∈ E i
    · obtain ⟨i, hi⟩ := hh
      rw [selPatch_on hd g i y hi]
      rcases lt_or_ge i N with hlt | hge
      · exact hyall i hlt
      · exact hsub (show ((g i : C(HilbertCube, HilbertCube)), y) ∈ A ×ˢ B from
          ⟨hN i hge, hyB⟩)
    · rwa [selPatch_off g y hh]

private theorem selPatch_homeo {E : ℕ → Set HilbertCube} (ho : ∀ i, IsOpen (E i))
    (hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j)
    {g : ℕ → CubeGroup} (hg : ∀ i, FixedOff (g i) (E i))
    (ht : Tendsto (fun i => (g i : C(HilbertCube, HilbertCube))) atTop
      (𝓝 (ContinuousMap.id HilbertCube))) :
    ∃ H : CubeGroup, (∀ i x, x ∈ E i → H x = g i x) ∧
      (∀ x, (¬ ∃ i, x ∈ E i) → H x = x) := by
  let e : HilbertCube ≃ HilbertCube := {
    toFun := selPatch E g
    invFun := selPatch E (fun i => (g i)⁻¹)
    left_inv := selPatch_cancel hd hg (fun i => (g i).symm_apply_apply)
    right_inv := selPatch_cancel hd (fun i => sel_inv_fixed (hg i))
      (fun i => (g i).apply_symm_apply)
  }
  have hc : Continuous e := selPatch_cont ho hd hg ht
  exact ⟨hc.homeoOfEquivCompactToT2, selPatch_on hd g, selPatch_off g⟩

private theorem selSeq :
    ∃ U : ℕ → Set CubeGroup, (∀ n, U n ∈ atId) ∧
      ∀ g : ℕ → CubeGroup, (∀ n, g n ∈ U n) →
        Tendsto (fun i => (g i : C(HilbertCube, HilbertCube))) atTop
          (𝓝 (ContinuousMap.id HilbertCube)) := by
  let r := fun f : CubeGroup => (f : C(HilbertCube, HilbertCube))
  let m := ContinuousMap.id HilbertCube
  let _ : MetricSpace C(HilbertCube, HilbertCube) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto (0 : ℝ)
  refine ⟨fun i => r ⁻¹' Metric.ball m (-u i), ?_, ?_⟩
  · intro i
    have ht : atId = comap r (𝓝 m) := nhds_induced r 1
    rw [ht]
    exact preimage_mem_comap (Metric.ball_mem_nhds _ (neg_pos.mpr (hu i)))
  · intro g hg
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually (Ioi_mem_nhds (neg_neg_of_pos hε))] with i hi
    have h : dist (r (g i)) m < -u i := hg i
    change -ε < u i at hi
    exact h.trans (by linarith)

private theorem selRep (W : Set CubeGroup) (hw : Covering W)
    (R : Set HilbertCube) (E : ℕ → Set HilbertCube) (ho : ∀ i, IsOpen (E i))
    (hr : ∀ i, E i ⊆ R) (hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j) :
    ∃ i, ∃ U ∈ atId, ∀ f ∈ U, FixedOff f (E i) →
      ∃ A ∈ W ^ 2, FixedOff A R ∧ ∀ x ∈ E i, A x = f x := by
  classical
  obtain ⟨U, hu, hlim⟩ := selSeq
  by_contra hn
  push Not at hn
  choose g hg fixg bad using fun i => hn i (U i) (hu i)
  let F (J : Set ℕ) (i : ℕ) : CubeGroup := if i ∈ J then g i else 1
  have ok (J : Set ℕ) : ∃ H : CubeGroup, (∀ i x, x ∈ E i → H x = F J i x) ∧
      (∀ x, (¬ ∃ i, x ∈ E i) → H x = x) := by
    apply selPatch_homeo ho hd
    · intro i
      unfold F
      split
      · exact fixg i
      · exact fun _ _ => rfl
    · apply hlim
      intro i
      unfold F
      split
      · exact hg i
      · exact @mem_of_mem_nhds _ compactOpenHomeo _ _ (hu i)
  choose H hon hoff using ok
  have hfix (J : Set ℕ) : FixedOff (H J) R :=
    fun x hx => hoff J x (fun ⟨i, hi⟩ => hx (hr i hi))
  obtain ⟨J, K, j, hj, hk, hW⟩ := sel_collision W hw H
  have hR : FixedOff ((H J)⁻¹ * H K) R := by
    intro x hx
    change (H J).symm (H K x) = x
    rw [(hfix K) x hx]
    exact sel_inv_fixed (hfix J) x hx
  obtain ⟨x, hx, hne⟩ := bad j _ hW hR
  apply hne
  change (H J).symm (H K x) = g j x
  apply (H J).symm_apply_eq.mpr
  rw [hon K j x hx, hon J j _ (sel_maps (fixg j) hx)]
  simp only [F, if_neg hj, if_pos hk, Homeomorph.one_apply, id]

private theorem selStrips {c d : ℝ} (h : InteriorPair c d) :
    ∃ a : ℕ → ℝ, StrictMono a ∧ ∀ i, c < a i ∧ a i < d := by
  let a : ℕ → ℝ := Nat.rec ((c+d)/2) (fun _ u => (u+d)/2)
  have hb : ∀ i, c < a i ∧ a i < d := by
    intro i
    induction i with
    | zero =>
      change c < (c+d)/2 ∧ (c+d)/2 < d
      constructor <;> linarith [h.2.1]
    | succ i ih =>
      change c < (a i+d)/2 ∧ (a i+d)/2 < d
      constructor <;> linarith
  refine ⟨a, strictMono_nat_of_lt_succ ?_, hb⟩
  intro i
  change a i < (a i+d)/2
  linarith [(hb i).2]

private theorem selInside (W : Set CubeGroup) (hw : Covering W)
    (t : ℕ) {c d : ℝ} (h : InteriorPair c d) :
    ∃ a b : ℝ, InteriorPair a b ∧ strip t a b ⊆ strip t c d ∧
      ∃ U ∈ atId, ∀ f ∈ U, FixedOff f (strip t a b) →
        ∃ A ∈ W ^ 2, FixedOff A (strip t c d) ∧ ∀ x ∈ strip t a b, A x = f x := by
  obtain ⟨a, ha, hb⟩ := selStrips h
  let E := fun i : ℕ => strip t (a i) (a (i+1))
  have ho : ∀ i, IsOpen (E i) := by
    intro i
    have hc : Continuous (fun x : HilbertCube => (x t : ℝ)) :=
      continuous_subtype_val.comp (continuous_apply t)
    exact (show IsOpen (Set.Ioo (a i) (a (i+1))) from isOpen_Ioo).preimage hc
  have hr : ∀ i, E i ⊆ strip t c d :=
    fun i _ hx => ⟨(hb i).1.trans hx.1, hx.2.trans (hb (i+1)).2⟩
  have hd : ∀ i j x, x ∈ E i → x ∈ E j → i = j := by
    intro i j x hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim ((ha.monotone (Nat.succ_le_of_lt hij)).not_gt (hj.1.trans hi.2))
    · exact hij
    · exact False.elim ((ha.monotone (Nat.succ_le_of_lt hij)).not_gt (hi.1.trans hj.2))
  obtain ⟨i, hi⟩ := selRep W hw _ E ho hr hd
  exact ⟨a i, a (i+1), ⟨h.1.trans (hb i).1, ha (Nat.lt_succ_self i),
    (hb (i+1)).2.trans h.2.2⟩, hr i, hi⟩

-- Replacing the conjugator only requires agreement where the conjugated map acts.
private theorem selConj {A f g : CubeGroup} {S : Set HilbertCube}
    (hg : FixedOff g S) (ha : ∀ x ∈ S, A x = f x) :
    A * g * A⁻¹ = f * g * f⁻¹ := by
  suffices (A * g * A⁻¹) * A = (f * g * f⁻¹) * A from mul_right_cancel this
  rw [inv_mul_cancel_right]
  ext x : 1
  change A (g x) = f (g (f.symm (A x)))
  by_cases hx : x ∈ S
  · rw [ha x hx, f.symm_apply_apply, ha _ (sel_maps hg hx)]
  · have hn : f.symm (A x) ∉ S := by
      intro hs
      have he : A (f.symm (A x)) = A x := (ha _ hs).trans (f.apply_symm_apply _)
      exact hx ((A.injective he) ▸ hs)
    rw [hg x hx, hg _ hn, f.apply_symm_apply]

private theorem selCommutator (W : Set CubeGroup) (hw : Covering W)
    (A B : CubeGroup) (hA : A ∈ W ^ 2) (hB : B ∈ W ^ 2) :
    bracket A B ∈ W ^ 8 := by
  have hinv : ∀ w ∈ W ^ 2, w⁻¹ ∈ W ^ 2 := by
    intro w h
    rw [sq] at h ⊢
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    rw [mul_inv_rev]
    exact Set.mul_mem_mul (hw.2.1 y hy) (hw.2.1 x hx)
  change A * B * A⁻¹ * B⁻¹ ∈ W ^ (2+2+2+2)
  rw [pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul hA hB) (hinv A hA)) (hinv B hB)


theorem select_strip : CanSelect := by
  intro W hw
  obtain ⟨t, transport⟩ := selTransport W hw
  have h : InteriorPair (1/4) (3/4) := by unfold InteriorPair; norm_num
  obtain ⟨l, r, hlr, -, U, hu, outer⟩ := selInside W hw t h
  obtain ⟨a, b, hab, sub, V, hv, inner⟩ := selInside W hw t hlr
  refine ⟨t, a, b, hab, transport, U ∩ V, inter_mem hu hv, ?_⟩
  intro f hf g hg hfs hgs
  have hfl := sel_fixed_mono hfs sub
  obtain ⟨A, hA, -, ha⟩ := outer f hf.1 hfl
  obtain ⟨B, hB, hbl, hb⟩ := inner g hg.2 hgs
  have he : bracket A B = bracket f g := by
    unfold bracket
    rw [selConj hbl ha]
    calc
      _ = f * (B * f⁻¹ * B⁻¹) := by simp only [mul_assoc]
      _ = f * (g * f⁻¹ * g⁻¹) := by rw [selConj (sel_inv_fixed hfs) hb]
      _ = _ := by simp only [mul_assoc]
  rw [← he]
  exact selCommutator W hw A B hA hB

private noncomputable def shStep (r : unitInterval) (l b z : ℝ) : ℝ :=
  z - (r : ℝ) * max 0 (min (z-l) (b-z)) / 2

private theorem shStep_cont :
    Continuous (fun x : unitInterval × ℝ × ℝ × ℝ => shStep x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold shStep
  fun_prop

private theorem shStep_mono (r : unitInterval) (l b : ℝ) : StrictMono (shStep r l b) := by
  intro x y hxy
  have h : max 0 (min (y-l) (b-y)) ≤ max 0 (min (x-l) (b-x)) + (y-x) := by
    have ho := le_max_left (0 : ℝ) (min (x-l) (b-x))
    have hp := le_max_right (0 : ℝ) (min (x-l) (b-x))
    refine max_le (by linarith) ?_
    rcases le_total (x-l) (b-x) with h|h
    · rw [min_eq_left h] at hp ⊢
      linarith [min_le_left (y-l) (b-y)]
    · rw [min_eq_right h] at hp ⊢
      linarith [min_le_right (y-l) (b-y)]
  unfold shStep
  linarith [mul_le_mul_of_nonneg_left h r.property.1,
    mul_le_mul_of_nonneg_right r.property.2 (sub_nonneg.mpr hxy.le)]

private theorem shStep_out (r : unitInterval) {l b z : ℝ} (h : z ≤ l ∨ b ≤ z) :
    shStep r l b z = z := by
  have h0 : min (z-l) (b-z) ≤ 0 := min_le_iff.mpr
    (h.imp sub_nonpos.mpr sub_nonpos.mpr)
  simp [shStep, max_eq_left h0]

private theorem shStep_le (r : unitInterval) (l b z : ℝ) : shStep r l b z ≤ z :=
  sub_le_self _ (div_nonneg (mul_nonneg r.property.1 (le_max_left _ _)) (by norm_num))

private theorem shStep_lt {r : unitInterval} (hr : 0 < (r : ℝ)) {l b z : ℝ}
    (hl : l < z) (hb : z < b) : shStep r l b z < z :=
  sub_lt_self _ (half_pos (mul_pos hr
    (lt_of_lt_of_le (lt_min (sub_pos.mpr hl) (sub_pos.mpr hb)) (le_max_right _ _))))

private theorem shStep_bounds (r : unitInterval) {l b z : ℝ} (h : z ∈ Set.Icc l b) :
    shStep r l b z ∈ Set.Icc l b := by
  have hh := (shStep_mono r l b).monotone h.1
  rw [shStep_out r (Or.inl le_rfl)] at hh
  exact ⟨hh, (shStep_le r l b z).trans h.2⟩

private theorem shStep_pre (r : unitInterval) {l b u v z : ℝ} (h : z ∈ Set.Icc u v)
    (hl : u ≤ l) (hb : b ≤ v) :
    ∃ w ∈ Set.Icc u v, shStep r l b w = z := by
  have hc : Continuous (shStep r l b) := by unfold shStep; fun_prop
  apply intermediate_value_Icc (h.1.trans h.2) hc.continuousOn
  rw [shStep_out r (Or.inl hl), shStep_out r (Or.inr hb)]
  exact h

private noncomputable def shLine (l b : ℝ) (hl : 0 ≤ l) (_hb : b ≤ 1)
    (r x : unitInterval) : unitInterval :=
  ⟨shStep r l b x, by
    have h := (shStep_mono r l b).monotone x.property.1
    rw [shStep_out r (Or.inl hl)] at h
    exact ⟨h, (shStep_le r l b x).trans x.property.2⟩⟩

private theorem shLine_bij (l b : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1) (r : unitInterval) :
    Function.Bijective (shLine l b hl hb r) := by
  constructor
  · intro x y h
    exact Subtype.ext ((shStep_mono r l b).injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx, h⟩ := shStep_pre r y.property hl hb
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩

private theorem shLine_cont (l b : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1) {X : Type}
    [TopologicalSpace X] {r x : X → unitInterval} (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun y => shLine l b hl hb (r y) (x y)) := by
  unfold shLine shStep
  fun_prop

private theorem shLine_zero (l b : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1) (x : unitInterval) :
    shLine l b hl hb 0 x = x := by
  ext
  simp [shLine, shStep]

private noncomputable def shM (p : unitInterval × unitInterval) : ℝ :=
  min (p.1 : ℝ) (1 - (p.2 : ℝ))

private noncomputable def shZ (p : unitInterval × unitInterval) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) - 1

private theorem shM_mem (p : unitInterval × unitInterval) : shM p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min p.1.property.1 (sub_nonneg.mpr p.2.property.2),
    (min_le_left _ _).trans p.1.property.2⟩

private theorem shZ_mem (p : unitInterval × unitInterval) :
    shZ p ∈ Set.Icc (shM p - 1) (1 - shM p) := by
  unfold shM shZ
  constructor
  · linarith [min_le_left (p.1 : ℝ) (1 - (p.2 : ℝ)), p.2.property.1]
  · linarith [min_le_right (p.1 : ℝ) (1 - (p.2 : ℝ)), p.1.property.2]

private noncomputable def shDecode (m z : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (m - 1) (1 - m)) : unitInterval × unitInterval :=
  (⟨m + max z 0, add_nonneg hm.1 (le_max_right _ _),
    by linarith [max_le hz.2 (sub_nonneg.mpr hm.2)]⟩,
   ⟨1 - m + min z 0, by linarith [le_min hz.1 (sub_nonpos.mpr hm.2)],
    by linarith [hm.1, min_le_right z (0 : ℝ)]⟩)

private theorem shDecode_mz (m z : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (m - 1) (1 - m)) :
    shM (shDecode m z hm hz) = m ∧ shZ (shDecode m z hm hz) = z := by
  change min (m + max z 0) (1 - (1 - m + min z 0)) = m ∧
    m + max z 0 + (1 - m + min z 0) - 1 = z
  rcases le_total z 0 with h|h
  · rw [max_eq_right h, min_eq_left h, min_eq_left (by linarith)]
    constructor <;> linarith
  · rw [max_eq_left h, min_eq_right h, min_eq_right (by linarith)]
    constructor <;> linarith

private theorem shDecode_self (p : unitInterval × unitInterval) :
    shDecode (shM p) (shZ p) (shM_mem p) (shZ_mem p) = p := by
  apply Prod.ext <;> apply Subtype.ext
  · change shM p + max (shZ p) 0 = (p.1 : ℝ)
    unfold shM shZ
    rcases le_total (p.1 : ℝ) (1 - (p.2 : ℝ)) with h|h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  · change 1 - shM p + min (shZ p) 0 = (p.2 : ℝ)
    unfold shM shZ
    rcases le_total (p.1 : ℝ) (1 - (p.2 : ℝ)) with h|h
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring

private theorem shPair_ext {p q : unitInterval × unitInterval}
    (hm : shM p = shM q) (hz : shZ p = shZ q) : p = q := by
  calc
    p = shDecode (shM p) (shZ p) (shM_mem p) (shZ_mem p) := (shDecode_self p).symm
    _ = shDecode (shM q) (shZ q) (shM_mem q) (shZ_mem q) := by congr 1
    _ = q := shDecode_self q

private noncomputable def shPair (r : unitInterval) (p : unitInterval × unitInterval) :
    unitInterval × unitInterval :=
  shDecode (shM p) (shStep r (shM p - 1) (1 - shM p) (shZ p)) (shM_mem p)
    (shStep_bounds r (shZ_mem p))

private theorem shPair_mz (r : unitInterval) (p : unitInterval × unitInterval) :
    shM (shPair r p) = shM p ∧
    shZ (shPair r p) = shStep r (shM p - 1) (1 - shM p) (shZ p) :=
  shDecode_mz _ _ _ _

private theorem shPair_zero (p : unitInterval × unitInterval) : shPair 0 p = p := by
  apply shPair_ext (shPair_mz 0 p).1
  rw [(shPair_mz 0 p).2]
  simp [shStep]

private theorem shPair_bij (r : unitInterval) : Function.Bijective (shPair r) := by
  constructor
  · intro p q h
    have hm := congrArg shM h
    rw [(shPair_mz r p).1, (shPair_mz r q).1] at hm
    have hz := congrArg shZ h
    rw [(shPair_mz r p).2, (shPair_mz r q).2, hm] at hz
    exact shPair_ext hm ((shStep_mono r _ _).injective hz)
  · intro p
    obtain ⟨w, hw, hwz⟩ := shStep_pre r (shZ_mem p) le_rfl le_rfl
    let q := shDecode (shM p) w (shM_mem p) hw
    obtain ⟨hm, hz⟩ : shM q = shM p ∧ shZ q = w := shDecode_mz _ _ _ _
    refine ⟨q, shPair_ext ((shPair_mz r q).1.trans hm) ?_⟩
    rw [(shPair_mz r q).2, hm, hz, hwz]

private theorem shPair_cont {X : Type} [TopologicalSpace X] {r : X → unitInterval}
    {p : X → unitInterval × unitInterval} (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun x => shPair (r x) (p x)) := by
  have hm : Continuous (fun x => shM (p x)) := by unfold shM; fun_prop
  have hz : Continuous (fun x => shZ (p x)) := by unfold shZ; fun_prop
  have hs : Continuous (fun x => shStep (r x) (shM (p x) - 1) (1 - shM (p x)) (shZ (p x))) :=
    shStep_cont.comp (hr.prodMk ((hm.sub continuous_const).prodMk
      ((continuous_const.sub hm).prodMk hz)))
  unfold shPair shDecode
  exact (Continuous.subtype_mk (hm.add (hs.max continuous_const)) _).prodMk
    (Continuous.subtype_mk ((continuous_const.sub hm).add (hs.min continuous_const)) _)

private theorem shPair_le (r : unitInterval) (p : unitInterval × unitInterval) :
    ((shPair r p).1 : ℝ) ≤ p.1 ∧ ((shPair r p).2 : ℝ) ≤ p.2 := by
  have he := shDecode_self p
  have hf := congrArg (fun q : unitInterval × unitInterval => (q.1 : ℝ)) he
  have hg := congrArg (fun q : unitInterval × unitInterval => (q.2 : ℝ)) he
  refine ⟨le_trans ?_ (le_of_eq hf), le_trans ?_ (le_of_eq hg)⟩
  · exact add_le_add le_rfl (max_le_max (shStep_le _ _ _ _) le_rfl)
  · exact add_le_add le_rfl (min_le_min (shStep_le _ _ _ _) le_rfl)

private theorem shPair_lt {r : unitInterval} (hr : 0 < (r : ℝ)) {x y : unitInterval}
    (hx : (x : ℝ) = 0) (hy : 0 < (y : ℝ)) : ((shPair r (x,y)).2 : ℝ) < y := by
  let p := (x,y)
  have hm : shM p = 0 := by
    change min (x : ℝ) (1 - (y : ℝ)) = 0
    rw [hx, min_eq_left (sub_nonneg.mpr y.property.2)]
  have hz : shZ p = (y : ℝ) - 1 := by
    change (x : ℝ) + (y : ℝ) - 1 = _
    rw [hx, zero_add]
  change 1 - shM p + min (shStep r (shM p - 1) (1 - shM p) (shZ p)) 0 < (y : ℝ)
  rw [hm, hz]
  have h := shStep_lt hr (l := 0 - 1) (b := 1 - 0) (z := (y : ℝ) - 1)
    (by linarith) (by linarith [y.property.2])
  linarith [min_le_left (shStep r (0-1) (1-0) ((y : ℝ)-1)) 0]

private noncomputable def shPairs (x : HilbertCube) (i : ℕ) := (x (2*i), x (2*i+1))

private noncomputable def shWeave (y : ℕ → unitInterval × unitInterval) : HilbertCube :=
  fun j => if j % 2 = 0 then (y (j/2)).1 else (y (j/2)).2

private theorem shPairs_weave (y : ℕ → unitInterval × unitInterval) :
    shPairs (shWeave y) = y := by
  funext i
  unfold shPairs shWeave
  rw [if_pos (by omega), if_neg (by omega), show 2*i/2 = i by omega,
    show (2*i+1)/2 = i by omega]

private theorem shPairs_inj : Function.Injective shPairs := by
  intro x y h
  funext j
  have e := congrFun h (j/2)
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with h|h
  · exact (congrArg x h).trans ((congrArg Prod.fst e).trans (congrArg y h.symm))
  · exact (congrArg x h).trans ((congrArg Prod.snd e).trans (congrArg y h.symm))

private noncomputable def shLayer (r : unitInterval) (x : HilbertCube) : HilbertCube :=
  shWeave (fun i => shPair r (shPairs x i))

private theorem shLayer_eq (r : unitInterval) (x : HilbertCube) (i : ℕ) :
    (shLayer r x (2*i), shLayer r x (2*i+1)) = shPair r (x (2*i), x (2*i+1)) :=
  congrFun (shPairs_weave (fun j => shPair r (shPairs x j))) i

private theorem shLayer_zero (x : HilbertCube) : shLayer 0 x = x := by
  apply shPairs_inj
  funext i
  exact (shLayer_eq 0 x i).trans (shPair_zero _)

private theorem shLayer_bij (r : unitInterval) : Function.Bijective (shLayer r) := by
  constructor
  · intro x y h
    apply shPairs_inj
    funext i
    apply (shPair_bij r).1
    exact (shLayer_eq r x i).symm.trans (by rw [h, shLayer_eq]; rfl)
  · intro y
    choose p hp using fun i => (shPair_bij r).2 (shPairs y i)
    refine ⟨shWeave p, shPairs_inj ?_⟩
    funext i
    refine (shLayer_eq r (shWeave p) i).trans ?_
    change shPair r (shPairs (shWeave p) i) = _
    rw [shPairs_weave, hp]

private theorem shLayer_cont {X : Type} [TopologicalSpace X] {r : X → unitInterval}
    {p : X → HilbertCube} (hr : Continuous r) (hp : Continuous p) :
    Continuous (fun y => shLayer (r y) (p y)) := by
  apply continuous_pi
  intro j
  have hh : Continuous (fun y => shPair (r y) (shPairs (p y) (j/2))) :=
    shPair_cont hr (((continuous_apply _).comp hp).prodMk ((continuous_apply _).comp hp))
  unfold shLayer shWeave
  by_cases h : j % 2 = 0
  · simp only [if_pos h]; exact hh.fst
  · simp only [if_neg h]; exact hh.snd

private theorem shLayer_le (r : unitInterval) (x : HilbertCube) (j : ℕ) :
    (shLayer r x j : ℝ) ≤ x j := by
  have h := shPair_le r (x (2*(j/2)), x (2*(j/2)+1))
  rw [← shLayer_eq] at h
  rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with he|he
  · rw [he]; exact h.1
  · rw [he]; exact h.2

private theorem shLayer_lt {r : unitInterval} (hr : 0 < (r : ℝ)) (x : HilbertCube) (i : ℕ)
    (hx : (x (2*i) : ℝ) = 0) (hy : 0 < (x (2*i+1) : ℝ)) :
    (shLayer r x (2*i+1) : ℝ) < x (2*i+1) := by
  have h := shPair_lt hr hx hy
  rw [← shLayer_eq] at h
  exact h

private def shTail (x : HilbertCube) : HilbertCube := fun i => x (i+1)

private def shJoin (z : unitInterval) (x : HilbertCube) : HilbertCube
  | 0 => z
  | i+1 => x i

private theorem shJoin_self (x : HilbertCube) : shJoin (x 0) (shTail x) = x := by
  funext j
  cases j <;> rfl

private theorem shJoin_cont {X : Type} [TopologicalSpace X] {z : X → unitInterval}
    {x : X → HilbertCube} (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun y => shJoin (z y) (x y)) := by
  apply continuous_pi
  rintro (_|i)
  · exact hz
  · exact (continuous_apply i).comp hx

private theorem shTail_cont {X : Type} [TopologicalSpace X] {x : X → HilbertCube}
    (hx : Continuous x) : Continuous (fun y => shTail (x y)) :=
  continuous_pi fun i => (continuous_apply (i+1)).comp hx

private theorem shFiber_bij (u : unitInterval → unitInterval)
    (v : unitInterval → HilbertCube → HilbertCube) (hu : Function.Bijective u)
    (hv : ∀ z, Function.Bijective (v z)) :
    Function.Bijective (fun x : HilbertCube => shJoin (u (x 0)) (v (x 0) (shTail x))) := by
  constructor
  · intro x y h
    have h0 : x 0 = y 0 := hu.1 (congrFun h 0)
    have ht : v (x 0) (shTail x) = v (y 0) (shTail y) := congrArg shTail h
    rw [h0] at ht
    have he := (hv _).1 ht
    exact (shJoin_self x).symm.trans (by rw [h0, he, shJoin_self])
  · intro y
    obtain ⟨a, ha⟩ := hu.2 (y 0)
    obtain ⟨b, hb⟩ := (hv a).2 (shTail y)
    refine ⟨shJoin a b, ?_⟩
    change shJoin (u a) (v a b) = y
    rw [ha, hb, shJoin_self]

private noncomputable def shSecond (r : unitInterval) (x : HilbertCube) : HilbertCube :=
  shJoin (shLine 0 1 le_rfl le_rfl r (x 0)) (shLayer r (shTail x))

private noncomputable def shShrink (r : unitInterval) (x : HilbertCube) : HilbertCube :=
  shSecond r (shLayer r x)

private theorem shShrink_zero (x : HilbertCube) : shShrink 0 x = x := by
  unfold shShrink shSecond
  rw [shLayer_zero, shLine_zero, shLayer_zero, shJoin_self]

private theorem shShrink_bij (r : unitInterval) : Function.Bijective (shShrink r) :=
  (shFiber_bij _ (fun _ => shLayer r) (shLine_bij 0 1 le_rfl le_rfl r)
    (fun _ => shLayer_bij r)).comp (shLayer_bij r)

private theorem shShrink_cont {X : Type} [TopologicalSpace X] {r : X → unitInterval}
    {x : X → HilbertCube} (hr : Continuous r) (hx : Continuous x) :
    Continuous (fun y => shShrink (r y) (x y)) := by
  have h := shLayer_cont hr hx
  exact shJoin_cont (shLine_cont _ _ _ _ hr ((continuous_apply 0).comp h))
    (shLayer_cont hr (shTail_cont h))

private theorem shSecond_le (r : unitInterval) (x : HilbertCube) (j : ℕ) :
    (shSecond r x j : ℝ) ≤ x j := by
  cases j with
  | zero => exact shStep_le r 0 1 (x 0)
  | succ i => exact shLayer_le r (shTail x) i

private theorem shShrink_le (r : unitInterval) (x : HilbertCube) (j : ℕ) :
    (shShrink r x j : ℝ) ≤ x j :=
  (shSecond_le r (shLayer r x) j).trans (shLayer_le r x j)

private theorem shShrink_head {r : unitInterval} (hr : 0 < (r : ℝ)) (x : HilbertCube)
    (hx : 0 < (x 0 : ℝ)) (hx' : (x 0 : ℝ) < 1) : (shShrink r x 0 : ℝ) < x 0 := by
  exact lt_of_le_of_lt ((shStep_mono r 0 1).monotone (shLayer_le r x 0)) (shStep_lt hr hx hx')

private theorem shShrink_next {r : unitInterval} (hr : 0 < (r : ℝ)) (x : HilbertCube)
    (j : ℕ) (hx : (x j : ℝ) = 0) (hy : 0 < (x (j+1) : ℝ)) :
    (shShrink r x (j+1) : ℝ) < x (j+1) := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, j = 2*i ∨ j = 2*i+1 := ⟨j/2, by omega⟩
  rcases hi with rfl|rfl
  · exact lt_of_le_of_lt (shSecond_le r (shLayer r x) _) (shLayer_lt hr x i hx hy)
  · let y := shLayer r x
    rcases (shLayer_le r x (2*i+1+1)).lt_or_eq with h|h
    · exact lt_of_le_of_lt (shSecond_le r y _) h
    · have h0 : (y (2*i+1) : ℝ) = 0 :=
        le_antisymm ((shLayer_le r x _).trans hx.le) (y _).property.1
      exact lt_of_lt_of_eq (shLayer_lt hr (shTail y) i h0 (hy.trans_eq h.symm)) h

private noncomputable def shCut (a b l d : ℝ) (x : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (min (((x : ℝ)-a)/(l-a)) ((b-(x : ℝ))/(b-d)))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem shCut_cont (a b l d : ℝ) : Continuous (shCut a b l d) := by
  unfold shCut
  fun_prop

private theorem shCut_in {a b l d : ℝ} (hal : a < l) (hdb : d < b) {x : unitInterval}
    (hx : l ≤ (x : ℝ) ∧ (x : ℝ) ≤ d) : shCut a b l d x = 1 := by
  have hh : (1 : ℝ) ≤ min (((x : ℝ)-a)/(l-a)) ((b-(x : ℝ))/(b-d)) :=
    le_min ((le_div_iff₀ (sub_pos.mpr hal)).mpr (by linarith [hx.1]))
      ((le_div_iff₀ (sub_pos.mpr hdb)).mpr (by linarith [hx.2]))
  apply Subtype.ext
  change max 0 (min 1 (min (((x : ℝ)-a)/(l-a)) ((b-(x : ℝ))/(b-d)))) = (1 : ℝ)
  rw [min_eq_left hh, max_eq_right zero_le_one]

private theorem shCut_out {a b l d : ℝ} (hal : a < l) (hdb : d < b) {x : unitInterval}
    (hx : (x : ℝ) ≤ a ∨ b ≤ (x : ℝ)) : shCut a b l d x = 0 := by
  have hh : min (((x : ℝ)-a)/(l-a)) ((b-(x : ℝ))/(b-d)) ≤ 0 := by
    apply min_le_iff.mpr
    exact hx.imp (fun h => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr hal.le)) (fun h => div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h) (sub_nonneg.mpr hdb.le))
  apply Subtype.ext
  change max 0 (min 1 (min (((x : ℝ)-a)/(l-a)) ((b-(x : ℝ))/(b-d)))) = (0 : ℝ)
  rw [max_eq_left ((min_le_right (1 : ℝ) _).trans hh)]

private noncomputable def shWalkFn (a b l d : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1)
    (r : unitInterval) (x : HilbertCube) : HilbertCube :=
  shJoin (shLine l b hl hb r (x 0)) (shShrink (r * shCut a b l d (x 0)) (shTail x))

private theorem shWalk_cont (a b l d : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1) :
    Continuous (fun p : unitInterval × HilbertCube => shWalkFn a b l d hl hb p.1 p.2) := by
  have h : Continuous (fun p : unitInterval × HilbertCube => p.2 0) :=
    (continuous_apply 0).comp continuous_snd
  exact shJoin_cont (shLine_cont l b hl hb continuous_fst h)
    (shShrink_cont (continuous_fst.mul ((shCut_cont a b l d).comp h)) (shTail_cont continuous_snd))

private noncomputable def shWalk (a b l d : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1)
    (r : unitInterval) : CubeGroup :=
  let e := Equiv.ofBijective (shWalkFn a b l d hl hb r)
    (shFiber_bij _ (fun z => shShrink (r * shCut a b l d z))
      (shLine_bij l b hl hb r) (fun _ => shShrink_bij _))
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((shWalk_cont a b l d hl hb).comp ((show Continuous (fun _ : HilbertCube => r) from continuous_const).prodMk continuous_id))

private theorem shWalk_zero (a b l d : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1) :
    shWalk a b l d hl hb 0 = 1 := by
  apply Homeomorph.ext
  intro x
  change shWalkFn a b l d hl hb 0 x = x
  unfold shWalkFn
  rw [shLine_zero, zero_mul, shShrink_zero, shJoin_self]

private theorem shWalk_small (a b l d : ℝ) (hl : 0 ≤ l) (hb : b ≤ 1)
    (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ r : unitInterval, 0 < (r : ℝ) ∧ shWalk a b l d hl hb r ∈ U := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  have hc : Continuous (shWalk a b l d hl hb) := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact shWalk_cont a b l d hl hb
  have hn := (hc.tendsto 0)
  rw [shWalk_zero] at hn
  have hu' : ∀ᶠ r in 𝓝 (0 : unitInterval), shWalk a b l d hl hb r ∈ U := hn hu
  let s : ℝ → unitInterval := fun x =>
    ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hsc : Continuous s := by unfold s; fun_prop
  have hs : s 0 = 0 := by apply Subtype.ext; simp [s]
  have hm : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← hs]
    exact hsc.continuousAt.continuousWithinAt
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, h⟩ := (hp.and (hm.eventually hu')).exists
  exact ⟨s x, lt_of_lt_of_le (lt_min zero_lt_one hx) (le_max_right _ _), h⟩

private theorem shWalk_fixed {a b l d : ℝ} (hl : 0 ≤ l) (hb : b ≤ 1)
    (hal : a < l) (hdb : d < b) (r : unitInterval) :
    FixedOff (shWalk a b l d hl hb r) (strip 0 a b) := by
  intro x hx
  have ho : (x 0 : ℝ) ≤ a ∨ b ≤ (x 0 : ℝ) := by
    change ¬ (a < (x 0 : ℝ) ∧ (x 0 : ℝ) < b) at hx
    exact or_iff_not_imp_left.mpr (fun h => le_of_not_gt (fun h' => hx ⟨not_le.mp h,h'⟩))
  have he : shLine l b hl hb r (x 0) = x 0 :=
    Subtype.ext (shStep_out r (ho.imp_left (fun h => h.trans hal.le)))
  change shWalkFn a b l d hl hb r x = x
  unfold shWalkFn
  rw [he, shCut_out hal hdb ho, mul_zero, shShrink_zero, shJoin_self]

private theorem shWalk_tail {a b l d : ℝ} {hl : 0 ≤ l} {hb : b ≤ 1}
    (hal : a < l) (hdb : d < b) (r : unitInterval) {x : HilbertCube} (hx : x ∈ band 0 l d) :
    shTail (shWalk a b l d hl hb r x) = shShrink r (shTail x) := by
  change shShrink (r * shCut a b l d (x 0)) (shTail x) = _
  rw [shCut_in hal hdb hx, mul_one]

private def shPieces (T : CubeGroup) (E : Set HilbertCube) (n : ℕ) : Set HilbertCube :=
  (T ^ n) '' E

private def shDisjoint (T : CubeGroup) (E : Set HilbertCube) : Prop :=
  ∀ ⦃i j : ℕ⦄ ⦃x : HilbertCube⦄, x ∈ shPieces T E i → x ∈ shPieces T E j → i = j

private def shVanish (T : CubeGroup) (E : Set HilbertCube) : Prop :=
  ∃ p : HilbertCube, ∀ O ∈ 𝓝 p, ∀ᶠ n in atTop, shPieces T E n ⊆ O

private def shConj (T h : CubeGroup) (i : ℕ) : CubeGroup :=
  T ^ i * h * (T ^ i)⁻¹

private theorem shFixed_maps {A : Set HilbertCube} {h : CubeGroup} (hh : FixedOff h A) :
    Set.MapsTo h A A := by
  intro x hx
  by_contra hn
  have he : h x = x := h.injective (hh _ hn)
  exact hn (he.symm ▸ hx)

private theorem shFixed_inv {A : Set HilbertCube} {h : CubeGroup} (hh : FixedOff h A) :
    FixedOff h⁻¹ A := by
  intro x hx
  change h.symm x = x
  exact h.symm_apply_eq.mpr (hh x hx).symm

private theorem shConj_fixed (T : CubeGroup) {E : Set HilbertCube}
    {h : CubeGroup} (hh : FixedOff h E) (i : ℕ) :
    FixedOff (shConj T h i) (shPieces T E i) := by
  intro x hx
  have hn : (T ^ i).symm x ∉ E := fun hy =>
    hx ⟨_, hy, (T ^ i).apply_symm_apply x⟩
  change (T ^ i) (h ((T ^ i).symm x)) = x
  rw [hh _ hn, Homeomorph.apply_symm_apply]

private noncomputable def shGlue (T : CubeGroup) (E : Set HilbertCube) (h : CubeGroup)
    (x : HilbertCube) : HilbertCube := by
  classical
  exact if hx : ∃ i, x ∈ shPieces T E i then shConj T h hx.choose x else x

private theorem shGlue_on {T : CubeGroup} {E : Set HilbertCube} (hd : shDisjoint T E)
    (h : CubeGroup) {x : HilbertCube} {i : ℕ} (hi : x ∈ shPieces T E i) :
    shGlue T E h x = shConj T h i x := by
  classical
  have hx : ∃ i, x ∈ shPieces T E i := ⟨i, hi⟩
  unfold shGlue
  rw [dif_pos hx, hd hx.choose_spec hi]

private theorem shGlue_off {T : CubeGroup} {E : Set HilbertCube}
    (h : CubeGroup) {x : HilbertCube} (hx : ¬ ∃ i, x ∈ shPieces T E i) :
    shGlue T E h x = x := by
  classical
  unfold shGlue
  rw [dif_neg hx]

private theorem shGlue_left {T : CubeGroup} {E : Set HilbertCube} (hd : shDisjoint T E)
    {h : CubeGroup} (hh : FixedOff h E) :
    Function.LeftInverse (shGlue T E h⁻¹) (shGlue T E h) := by
  intro x
  by_cases hx : ∃ i, x ∈ shPieces T E i
  · obtain ⟨i, hi⟩ := hx
    rw [shGlue_on hd _ hi, shGlue_on hd _ (shFixed_maps (shConj_fixed T hh i) hi)]
    have he : shConj T h⁻¹ i = (shConj T h i)⁻¹ := by simp [shConj, mul_assoc]
    rw [he]
    exact (shConj T h i).symm_apply_apply x
  · rw [shGlue_off _ hx, shGlue_off _ hx]

private theorem shGlue_bij {T : CubeGroup} {E : Set HilbertCube} (hd : shDisjoint T E)
    {h : CubeGroup} (hh : FixedOff h E) : Function.Bijective (shGlue T E h) := by
  have hr := shGlue_left hd (shFixed_inv hh)
  rw [inv_inv] at hr
  exact ⟨(shGlue_left hd hh).injective, hr.surjective⟩

private theorem shGlue_move {T : CubeGroup} {E : Set HilbertCube} (hd : shDisjoint T E)
    {h : CubeGroup} (hh : FixedOff h E) (x : HilbertCube) (i : ℕ)
    (hne : shConj T h i x ≠ x) : shGlue T E h x = shConj T h i x :=
  shGlue_on hd _ (Classical.byContradiction (fun hn => hne (shConj_fixed T hh i x hn)))

private theorem shGlue_cont {T : CubeGroup} {E : Set HilbertCube} (hd : shDisjoint T E)
    (hv : shVanish T E) {X : Type} [TopologicalSpace X]
    {x : X → HilbertCube} (hx : Continuous x) {h : X → CubeGroup} (hh : ∀ y, FixedOff (h y) E)
    (hc : ∀ i, Continuous (fun y => shConj T (h y) i (x y))) :
    Continuous (fun y => shGlue T E (h y) (x y)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases he : ∃ i, shConj T (h z) i (x z) ≠ x z
  · obtain ⟨i, hi⟩ := he
    have ho : IsOpen {y | shConj T (h y) i (x y) ≠ x y} := (isClosed_eq (hc i) hx).isOpen_compl
    apply (hc i).continuousAt.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hi] with y hy
    exact shGlue_move hd (hh y) (x y) i hy
  · push Not at he
    have hs : shGlue T E (h z) (x z) = x z := by
      by_cases hz : ∃ i, x z ∈ shPieces T E i
      · obtain ⟨i, hi⟩ := hz
        exact (shGlue_on hd _ hi).trans (he i)
      · exact shGlue_off _ hz
    change Tendsto _ (𝓝 z) (𝓝 (shGlue T E (h z) (x z)))
    rw [hs]
    apply tendsto_def.mpr
    intro O ho
    obtain ⟨p, hp⟩ := hv
    have htail : ∃ N : ℕ, ∀ᶠ y in 𝓝 z, ∀ i ≥ N, x y ∈ shPieces T E i →
        shConj T (h y) i (x y) ∈ O := by
      by_cases hpz : p = x z
      · rw [hpz] at hp
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hp O ho)
        exact ⟨N, Eventually.of_forall (fun y i hi hmem =>
          hN i hi (shFixed_maps (shConj_fixed T (hh y) i) hmem))⟩
      · obtain ⟨P, Q, op, oq, pm, qm, dis⟩ := t2_separation hpz
        obtain ⟨N, hN⟩ := eventually_atTop.1 (hp P (op.mem_nhds pm))
        refine ⟨N, ?_⟩
        filter_upwards [(hx.tendsto z) (oq.mem_nhds qm)] with y hy
        intro i hi hmem
        exact (Set.disjoint_left.mp dis (hN i hi hmem) hy).elim
    obtain ⟨N, hN⟩ := htail
    have hf : ∀ᶠ y in 𝓝 z, ∀ i ∈ Finset.range N, shConj T (h y) i (x y) ∈ O := by
      apply (eventually_all_finset _).2
      intro i _
      have hi : O ∈ 𝓝 (shConj T (h z) i (x z)) := by rw [he i]; exact ho
      exact ((hc i).tendsto z) hi
    filter_upwards [hN, hf, (hx.tendsto z) ho] with y ht hf' hy
    change shGlue T E (h y) (x y) ∈ O
    by_cases hm : ∃ i, x y ∈ shPieces T E i
    · obtain ⟨i, hi⟩ := hm
      rw [shGlue_on hd _ hi]
      rcases lt_or_ge i N with h|h
      · exact hf' i (Finset.mem_range.mpr h)
      · exact ht i h hi
    · rw [shGlue_off _ hm]
      exact hy

private noncomputable def shF {T : CubeGroup} {E : Set HilbertCube}
    (hd : shDisjoint T E) (hv : shVanish T E) (h : CubeGroup) (hh : FixedOff h E) :
    CubeGroup :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (shGlue_bij hd hh))
    (shGlue_cont hd hv (x := id) continuous_id (h := fun _ => h) (fun _ => hh)
      (fun i => (shConj T h i).continuous))

private theorem shF_one {T : CubeGroup} {E : Set HilbertCube}
    (hd : shDisjoint T E) (hv : shVanish T E) (hh : FixedOff 1 E) :
    shF hd hv 1 hh = 1 := by
  apply Homeomorph.ext
  intro x
  change shGlue T E 1 x = x
  by_cases hx : ∃ i, x ∈ shPieces T E i
  · obtain ⟨i, hi⟩ := hx
    rw [shGlue_on hd _ hi]
    simp [shConj]
  · exact shGlue_off _ hx

private theorem shF_small {T : CubeGroup} {E : Set HilbertCube}
    (hd : shDisjoint T E) (hv : shVanish T E) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ V ∈ atId, ∀ h ∈ V, ∀ hh : FixedOff h E, shF hd hv h hh ∈ U := by
  let _ : TopologicalSpace CubeGroup := compactOpenHomeo
  let A := {h : CubeGroup | FixedOff h E}
  let z : A := ⟨1, fun _ _ => rfl⟩
  let f : A → CubeGroup := fun h => shF hd hv h.val h.property
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply shGlue_cont hd hv (x := Prod.snd) continuous_snd
      (h := fun y : A × HilbertCube => y.1.val) (fun y => y.1.property)
    intro i
    have he : Continuous (fun h : CubeGroup => (h : C(HilbertCube, HilbertCube))) :=
      continuous_induced_dom
    have hh : Continuous (fun y : A × HilbertCube => (y.1.val : C(HilbertCube, HilbertCube))) :=
      he.comp (continuous_subtype_val.comp continuous_fst)
    exact (T ^ i).continuous.comp
      (hh.eval ((T ^ i).symm.continuous.comp continuous_snd))
  have hn : f ⁻¹' U ∈ 𝓝 z := (hc.tendsto z) (by
    have h1 : f z = 1 := shF_one hd hv z.property
    rw [h1]
    exact hu)
  change f ⁻¹' U ∈ @nhds A
    (TopologicalSpace.induced (fun h : A => h.val) compactOpenHomeo) z at hn
  rw [nhds_induced] at hn
  obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hn
  exact ⟨V, hV, fun h hh hfix =>
    hsub (show (⟨h,hfix⟩ : A) ∈ (fun y : A => y.val) ⁻¹' V from hh)⟩

private theorem shF_fixed {T : CubeGroup} {E S : Set HilbertCube}
    (hd : shDisjoint T E) (hv : shVanish T E) (h : CubeGroup) (hh : FixedOff h E)
    (hs : ∀ i, shPieces T E i ⊆ S) : FixedOff (shF hd hv h hh) S := by
  intro x hx
  exact shGlue_off h (fun ⟨i, hi⟩ => hx (hs i hi))

private theorem shPieces_zero (T : CubeGroup) (E : Set HilbertCube) :
    shPieces T E 0 = E := by
  unfold shPieces
  rw [pow_zero]
  change id '' E = E
  simp

private theorem shPieces_succ (T : CubeGroup) (E : Set HilbertCube) (n : ℕ) :
    shPieces T E (n+1) = T '' shPieces T E n := by
  unfold shPieces
  rw [pow_succ', Set.image_image]
  rfl

private theorem shF_bracket {T : CubeGroup} {E : Set HilbertCube}
    (hd : shDisjoint T E) (hv : shVanish T E) (h : CubeGroup) (hh : FixedOff h E) :
    h = bracket (shF hd hv h hh) T := by
  let f := shF hd hv h hh
  have he : f * T = h * (T * f) := by
    apply Homeomorph.ext
    intro x
    change shGlue T E h (T x) = h (T (shGlue T E h x))
    by_cases hx : ∃ i, x ∈ shPieces T E i
    · obtain ⟨i, hi⟩ := hx
      have ht : T x ∈ shPieces T E (i+1) := by
        rw [shPieces_succ]
        exact ⟨x, hi, rfl⟩
      rw [shGlue_on hd _ ht, shGlue_on hd _ hi]
      have hn : T (shConj T h i x) ∉ E := by
        intro hy
        have hy' : T (shConj T h i x) ∈ shPieces T E 0 := by rw [shPieces_zero]; exact hy
        have hy'' : T (shConj T h i x) ∈ shPieces T E (i+1) := by
          rw [shPieces_succ]
          exact ⟨_, shFixed_maps (shConj_fixed T hh i) hi, rfl⟩
        exact Nat.succ_ne_zero i (hd hy'' hy')
      rw [hh _ hn]
      change (shConj T h (i+1) * T) x = (T * shConj T h i) x
      rw [show shConj T h (i+1) * T = T * shConj T h i by
        simp [shConj, pow_succ', mul_assoc]]
    · rw [shGlue_off _ hx]
      by_cases hy : T x ∈ E
      · have h0 : T x ∈ shPieces T E 0 := by rw [shPieces_zero]; exact hy
        rw [shGlue_on hd _ h0]
        simp [shConj]
      · have hn : ¬ ∃ i, T x ∈ shPieces T E i := by
          rintro ⟨_|i, hi⟩
          · rw [shPieces_zero] at hi
            exact hy hi
          · rw [shPieces_succ] at hi
            obtain ⟨y, hy, hxy⟩ := hi
            exact hx ⟨i, T.injective hxy ▸ hy⟩
        rw [shGlue_off _ hn, hh _ hy]
  change h = f * T * f⁻¹ * T⁻¹
  rw [he]
  simp [mul_assoc]

private theorem shPieces_mono {T : CubeGroup} {D : Set HilbertCube} (h : Set.MapsTo T D D) :
    Antitone (shPieces T D) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold shPieces
  rw [pow_succ]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨T x, h hx, rfl⟩

private def shCore (T : CubeGroup) (D : Set HilbertCube) : Set HilbertCube :=
  ⋂ n, shPieces T D n

private theorem shCore_sub (T : CubeGroup) (D : Set HilbertCube) : shCore T D ⊆ D := by
  intro x hx
  have h := Set.mem_iInter.mp hx 0
  rw [shPieces_zero] at h
  exact h

private theorem shCore_inv {T : CubeGroup} {D : Set HilbertCube} {x : HilbertCube}
    (hx : x ∈ shCore T D) : T.symm x ∈ shCore T D := by
  apply Set.mem_iInter.mpr
  intro n
  have h := Set.mem_iInter.mp hx (n+1)
  rw [shPieces_succ] at h
  obtain ⟨y, hy, rfl⟩ := h
  rwa [T.symm_apply_apply]

private theorem shCore_max {T : CubeGroup} {D : Set HilbertCube} (hc : IsCompact D)
    (i : ℕ) (l : ℝ) (hl : ∀ x ∈ D, l ≤ (x i : ℝ))
    (hs : ∀ x ∈ shCore T D, l < (T x i : ℝ) → (T x i : ℝ) < x i) :
    ∀ x ∈ shCore T D, (x i : ℝ) = l := by
  intro x hx
  have hm : IsCompact (shCore T D) :=
    (isClosed_iInter (fun n : ℕ => (hc.image (T ^ n).continuous).isClosed)).isCompact
  have hi : Continuous (fun y : HilbertCube => (y i : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply i)
  obtain ⟨y, hy, hmax⟩ := hm.exists_isMaxOn ⟨x,hx⟩ hi.continuousOn
  refine le_antisymm ?_ (hl x (shCore_sub T D hx))
  by_contra! h
  have hyx : (x i : ℝ) ≤ y i := hmax hx
  have hle : (T.symm y i : ℝ) ≤ y i := hmax (shCore_inv hy)
  have hlt := hs (T.symm y) (shCore_inv hy)
  rw [T.apply_symm_apply] at hlt
  exact hle.not_gt (hlt (h.trans_le hyx))

private theorem shCore_vanish {T : CubeGroup} {D E : Set HilbertCube} (hc : IsCompact D)
    (hm : Set.MapsTo T D D) (he : E ⊆ D) (p : HilbertCube)
    (hp : ∀ x ∈ shCore T D, x = p) : shVanish T E := by
  refine ⟨p, ?_⟩
  intro O ho
  obtain ⟨P, hpo, hop, hpp⟩ := mem_nhds_iff.mp ho
  let A : ℕ → Set HilbertCube := fun n => (shPieces T D n)ᶜ ∪ P
  have hn := shPieces_mono hm
  have ha : Monotone A := by
    intro i j hij
    exact Set.union_subset_union (Set.compl_subset_compl.mpr (hn hij)) (Set.Subset.refl P)
  have hcover : D ⊆ ⋃ n, A n := by
    intro x _
    by_contra h
    have hh : ∀ n, x ∉ A n := fun n hx => h (Set.mem_iUnion.mpr ⟨n,hx⟩)
    have hx : x ∈ shCore T D :=
      Set.mem_iInter.mpr fun n => Classical.byContradiction fun h' => hh n (Or.inl h')
    exact hh 0 (Or.inr (by rw [hp x hx]; exact hpp))
  have hopen : ∀ n, IsOpen (A n) := fun n =>
    (hc.image (T ^ n).continuous).isClosed.isOpen_compl.union hop
  obtain ⟨N, hN⟩ := hc.elim_directed_cover A hopen hcover
    (fun i j => ⟨max i j, ha (le_max_left _ _), ha (le_max_right _ _)⟩)
  filter_upwards [eventually_ge_atTop N] with n hNn
  intro x hx
  have hd : x ∈ shPieces T D n := Set.image_mono he hx
  have h0 := hn (Nat.zero_le n) hd
  rw [shPieces_zero] at h0
  rcases hN h0 with h|h
  · exact (h (hn hNn hd)).elim
  · exact hpo h

private theorem shDisjoint_of {T : CubeGroup} {E D : Set HilbertCube} (hE : E ⊆ D)
    (hm : Set.MapsTo T D D) (hi : ∀ x ∈ D, T x ∉ E) : shDisjoint T E := by
  have sep : ∀ i j : ℕ, i < j → ∀ x ∈ shPieces T E i, x ∉ shPieces T E j := by
    intro i j hij x hx hy
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
    have hsub : x ∈ shPieces T D (i+1) :=
      shPieces_mono hm (Nat.le_add_right _ n) (Set.image_mono hE hy)
    obtain ⟨y, hyE, rfl⟩ := hx
    obtain ⟨z, hz, heq⟩ := hsub
    rw [pow_succ] at heq
    have he : T z = y := (T ^ i).injective heq
    exact hi z hz (by rw [he]; exact hyE)
  intro i j x hi hj
  exact le_antisymm (le_of_not_gt fun h => sep j i h x hj hi)
    (le_of_not_gt fun h => sep i j h x hi hj)

private def shBox (l d : ℝ) : Set HilbertCube := band 0 l d ∩ side 1 false

private theorem shBox_compact (l d : ℝ) : IsCompact (shBox l d) := by
  have h : ∀ i : ℕ, Continuous (fun y : HilbertCube => (y i : ℝ)) :=
    fun i => continuous_subtype_val.comp (continuous_apply i)
  have h1 : IsClosed {x : HilbertCube | l ≤ (x 0 : ℝ)} := isClosed_le continuous_const (h 0)
  have h2 : IsClosed {x : HilbertCube | (x 0 : ℝ) ≤ d} := isClosed_le (h 0) continuous_const
  have h3 : IsClosed {x : HilbertCube | (x 1 : ℝ) ≤ 2/3} := isClosed_le (h 1) continuous_const
  exact ((h1.inter h2).inter h3).isCompact

private theorem shWalk_box {a b l d : ℝ} {hl : 0 ≤ l} {hb : b ≤ 1}
    (hal : a < l) (hdb : d < b) (r : unitInterval) :
    Set.MapsTo (shWalk a b l d hl hb r) (shBox l d) (shBox l d) := by
  intro x hx
  have hx0 : l ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) ≤ d := hx.1
  have hx1 : (x 1 : ℝ) ≤ 2/3 := hx.2
  constructor
  · have h := (shStep_mono r l b).monotone hx0.1
    rw [shStep_out r (Or.inl le_rfl)] at h
    exact ⟨h, (shStep_le r l b _).trans hx0.2⟩
  · change (shTail (shWalk a b l d hl hb r x) 0 : ℝ) ≤ 2/3
    rw [shWalk_tail hal hdb r hx.1]
    exact (shShrink_le r (shTail x) 0).trans hx1

private theorem shWalk_core {a b l d : ℝ} {hl : 0 ≤ l} {hb : b ≤ 1}
    (hal : a < l) (hld : l < d) (hdb : d < b) {r : unitInterval} (hr : 0 < (r : ℝ)) :
    ∃ p : HilbertCube, ∀ x ∈ shCore (shWalk a b l d hl hb r) (shBox l d), x = p := by
  let T := shWalk a b l d hl hb r
  let D := shBox l d
  have h0 : ∀ x ∈ shCore T D, (x 0 : ℝ) = l := by
    apply shCore_max (shBox_compact l d) 0 l (fun _ h => h.1.1)
    intro x hx hx'
    have hd : (x 0 : ℝ) ≤ d := (shCore_sub T D hx).1.2
    exact shStep_lt hr (hx'.trans_le (shStep_le r l b _)) (hd.trans_lt hdb)
  have ht : ∀ x ∈ shCore T D, shTail (T x) = shShrink r (shTail x) :=
    fun _ hx => shWalk_tail hal hdb r (shCore_sub T D hx).1
  have hnext : ∀ i : ℕ, ∀ x ∈ shCore T D, (x (i+1) : ℝ) = 0 := by
    intro i
    induction i with
    | zero =>
      apply shCore_max (shBox_compact l d) _ _ (fun x _ => (x _).property.1)
      intro x hx h
      have h1 : (x 1 : ℝ) ≤ 2/3 := (shCore_sub T D hx).2
      change 0 < (shTail (T x) 0 : ℝ) at h
      change (shTail (T x) 0 : ℝ) < (shTail x 0 : ℝ)
      rw [ht x hx] at h ⊢
      exact shShrink_head hr _ (h.trans_le (shShrink_le r _ 0))
        (h1.trans_lt (by norm_num))
    | succ i ih =>
      apply shCore_max (shBox_compact l d) _ _ (fun x _ => (x _).property.1)
      intro x hx h
      change 0 < (shTail (T x) (i+1) : ℝ) at h
      change (shTail (T x) (i+1) : ℝ) < (shTail x (i+1) : ℝ)
      rw [ht x hx] at h ⊢
      exact shShrink_next hr _ i (ih x hx) (h.trans_le (shShrink_le r _ _))
  refine ⟨fun i => if i = 0 then ⟨l, hl, (lt_trans hld hdb).le.trans hb⟩ else 0, ?_⟩
  intro x hx
  funext i
  cases i with
  | zero => exact Subtype.ext (h0 x hx)
  | succ i => exact Subtype.ext (hnext i x hx)

private theorem shLeft (a b : ℝ) (hab : InteriorPair a b) (U : Set CubeGroup) (hu : U ∈ atId) :
    ∃ (c d : ℝ), InteriorPair c d ∧ a < c ∧ d < b ∧
      ∃ V ∈ atId, ∀ h ∈ V, FixedOff h (shBox c d) →
        ∃ f ∈ U, ∃ g ∈ U, FixedOff f (strip 0 a b) ∧
          FixedOff g (strip 0 a b) ∧ h = bracket f g := by
  obtain ⟨l, hal, hlb⟩ := exists_between hab.2.1
  obtain ⟨d, hld, hdb⟩ := exists_between hlb
  have hl := (hab.1.trans hal).le
  have hb := hab.2.2.le
  obtain ⟨r, hr, hru⟩ := shWalk_small a b l d hl hb U hu
  let T := shWalk a b l d hl hb r
  obtain ⟨c, hc, hcd⟩ := exists_between (shStep_lt hr hld hdb)
  have hlc : l < c := by
    have h := shStep_mono r l b hld
    rw [shStep_out r (Or.inl le_rfl)] at h
    exact h.trans hc
  have hac := hal.trans hlc
  have he : shBox c d ⊆ shBox l d :=
    fun _ h => ⟨⟨hlc.le.trans h.1.1, h.1.2⟩, h.2⟩
  have hm : Set.MapsTo T (shBox l d) (shBox l d) := shWalk_box hal hdb r
  have hi : shDisjoint T (shBox c d) := by
    apply shDisjoint_of he hm
    intro x hx ht
    have h : (T x 0 : ℝ) ≤ shStep r l b d := (shStep_mono r l b).monotone hx.1.2
    exact hc.not_ge (ht.1.1.trans h)
  have hv : shVanish T (shBox c d) := by
    obtain ⟨p, hp⟩ := shWalk_core (hl := hl) (hb := hb) hal hld hdb hr
    exact shCore_vanish (shBox_compact l d) hm he p hp
  have hfix : FixedOff T (strip 0 a b) := shWalk_fixed hl hb hal hdb r
  have hs : ∀ i, shPieces T (shBox c d) i ⊆ strip 0 a b := by
    intro i x hx
    have h : x ∈ shPieces T (shBox l d) 0 :=
      shPieces_mono hm (Nat.zero_le i) (Set.image_mono he hx)
    rw [shPieces_zero] at h
    exact ⟨hal.trans_le h.1.1, h.1.2.trans_lt hdb⟩
  obtain ⟨V, hV, hf⟩ := shF_small hi hv U hu
  refine ⟨c, d, ⟨hab.1.trans hac, hcd, hdb.trans hab.2.2⟩, hac, hdb, V, hV, ?_⟩
  intro h hh hfix'
  exact ⟨shF hi hv h hfix', hf h hh hfix', T, hru, shF_fixed hi hv h hfix' hs,
    hfix, shF_bracket hi hv h hfix'⟩

private noncomputable def shFlip (k : Bool) (z : unitInterval) : unitInterval :=
  if k then ⟨1 - (z : ℝ), sub_nonneg.mpr z.property.2, sub_le_self _ z.property.1⟩ else z

private theorem shFlip_flip (k : Bool) (z : unitInterval) : shFlip k (shFlip k z) = z := by
  cases k
  · rfl
  · apply Subtype.ext
    change 1 - (1 - (z : ℝ)) = (z : ℝ)
    ring

private theorem shFlip_cont (k : Bool) : Continuous (shFlip k) := by
  cases k
  · exact continuous_id
  · exact (continuous_const.sub continuous_subtype_val).subtype_mk _

private noncomputable def shOrient (t : ℕ) (k : Bool) : CubeGroup where
  toFun x i := shFlip (if i = 1 then k else false) (x (Equiv.swap t 0 i))
  invFun x i := shFlip (if (Equiv.swap t 0).symm i = 1 then k else false)
    (x ((Equiv.swap t 0).symm i))
  left_inv x := by
    funext i
    simp only [Equiv.apply_symm_apply, shFlip_flip]
  right_inv x := by
    funext i
    simp only [Equiv.symm_apply_apply, shFlip_flip]
  continuous_toFun := continuous_pi fun _ => (shFlip_cont _).comp (continuous_apply _)
  continuous_invFun := continuous_pi fun _ => (shFlip_cont _).comp (continuous_apply _)

private theorem shOrient_head (t : ℕ) (k : Bool) (x : HilbertCube) :
    shOrient t k x 0 = x t := by
  change x (Equiv.swap t 0 0) = x t
  rw [Equiv.swap_apply_right]

private theorem shOrient_box (t : ℕ) (k : Bool) (c d : ℝ) :
    Set.MapsTo (shOrient t k) (band t c d ∩ side (Equiv.swap t 0 1) k) (shBox c d) := by
  intro x hx
  constructor
  · change c ≤ (shOrient t k x 0 : ℝ) ∧ (shOrient t k x 0 : ℝ) ≤ d
    rw [shOrient_head]
    exact hx.1
  · cases k
    · exact hx.2
    · have h : 1/3 ≤ (x (Equiv.swap t 0 1) : ℝ) := hx.2
      change 1 - (x (Equiv.swap t 0 1) : ℝ) ≤ 2/3
      linarith

private theorem shTransport {w h : CubeGroup} {A B : Set HilbertCube}
    (hw : Set.MapsTo w A B) (hh : FixedOff h A) : FixedOff (w * h * w⁻¹) B := by
  intro x hx
  have hn : w.symm x ∉ A := by
    intro hy
    apply hx
    simpa only [Homeomorph.apply_symm_apply] using hw hy
  change w (h (w.symm x)) = x
  rw [hh _ hn, w.apply_symm_apply]

private theorem shOrient_strip (t : ℕ) (k : Bool) (a b : ℝ) :
    Set.MapsTo (shOrient t k).symm (strip 0 a b) (strip t a b) := by
  intro x hx
  have he := shOrient_head t k ((shOrient t k).symm x)
  rw [Homeomorph.apply_symm_apply] at he
  change a < ((shOrient t k).symm x t : ℝ) ∧ ((shOrient t k).symm x t : ℝ) < b
  rw [← he]
  exact hx

private theorem shBoth (w : Bool → CubeGroup) {U : Set CubeGroup} (hu : U ∈ atId) :
    ∃ V ∈ atId, ∀ k : Bool, ∀ h ∈ V, w k * h * (w k)⁻¹ ∈ U := by
  let B := fun k => (fun h => w k * h * (w k)⁻¹) ⁻¹' U
  have hb : ∀ k, B k ∈ atId := fun k => conj_near (w k) hu
  refine ⟨B false ∩ B true, inter_mem (hb false) (hb true), ?_⟩
  intro k h hh
  cases k
  · exact hh.1
  · exact hh.2

theorem shift_halves : CanShift := by
  intro t a b hab U hu
  obtain ⟨W, hw, hwu⟩ := shBoth (fun k => (shOrient t k)⁻¹) hu
  obtain ⟨c, d, hcd, hac, hdb, L, hl, hcomm⟩ := shLeft a b hab W hw
  obtain ⟨V, hv, hvl⟩ := shBoth (shOrient t) hl
  have hst : Equiv.swap t 0 1 ≠ t := by
    intro he
    have h := (Equiv.swap t 0).injective (he.trans (Equiv.swap_apply_right t 0).symm)
    exact one_ne_zero h
  refine ⟨Equiv.swap t 0 1, c, d, hst, hcd, hac, hdb, V, hv, ?_⟩
  intro k h hh hs
  let w := shOrient t k
  obtain ⟨f, hf, g, hg, hfs, hgs, he⟩ := hcomm _ (hvl k h hh)
    (shTransport (shOrient_box t k c d) hs)
  refine ⟨_, hwu k f hf, _, hwu k g hg,
    shTransport (shOrient_strip t k a b) hfs, shTransport (shOrient_strip t k a b) hgs, ?_⟩
  change w * h * w⁻¹ = bracket f g at he
  change h = bracket (w⁻¹ * f * (w⁻¹)⁻¹) (w⁻¹ * g * (w⁻¹)⁻¹)
  calc
    h = w⁻¹ * (w * h * w⁻¹) * w := by group
    _ = w⁻¹ * bracket f g * w := by rw [he]
    _ = _ := by unfold bracket; group

private theorem mul_mem_power {W : Set CubeGroup} {f g : CubeGroup} {m n : ℕ}
    (hf : f ∈ W ^ m) (hg : g ∈ W ^ n) : f * g ∈ W ^ (m + n) := by
  rw [pow_add]
  exact Set.mul_mem_mul hf hg

private theorem inv_mem_sq {W : Set CubeGroup} (hw : Covering W)
    {w : CubeGroup} (h : w ∈ W ^ 2) : w⁻¹ ∈ W ^ 2 := by
  rw [sq] at h ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rw [mul_inv_rev]
  exact Set.mul_mem_mul (hw.2.1 y hy) (hw.2.1 x hx)

private theorem move_support {A B : Set HilbertCube} {w h : CubeGroup}
    (hw : Set.MapsTo w A B) (hh : FixedOff h A) : FixedOff (w * h * w⁻¹) B := by
  intro x hx
  have hn : w.symm x ∉ A := by
    intro hy
    apply hx
    simpa only [Homeomorph.apply_symm_apply] using hw hy
  change w (h (w.symm x)) = x
  rw [hh _ hn, w.apply_symm_apply]

theorem forty_of_parts (split : CanSplit) (sel : CanSelect) (shift : CanShift) :
    PowerForty := by
  intro W hw
  obtain ⟨t, a, b, hab, push, U, hu, comm⟩ := sel W hw
  obtain ⟨s, c, d, hst, hcd, _, _, V, hv, move⟩ := shift t a b hab U hu
  have half : ∀ k : Bool, ∀ h ∈ V, FixedOff h (band t c d ∩ side s k) → h ∈ W ^ 8 := by
    intro k h hh hs
    obtain ⟨f, hf, g, hg, hfs, hgs, rfl⟩ := move k h hh hs
    exact comm f hf g hg hfs hgs
  obtain ⟨L, hl, dec⟩ := split s (band t c d)
    (Or.inr ⟨t, c, d, hst, hcd, rfl⟩) V hv
  have localBand : ∀ h ∈ L, FixedOff h (band t c d) → h ∈ W ^ 16 := by
    intro h hh hs
    obtain ⟨f, hf, g, hg, hfs, hgs, rfl⟩ := dec h hh hs
    exact mul_mem_power (half false f hf hfs) (half true g hg hgs)
  have large : ∀ k : Bool, ∃ N ∈ atId, ∀ h ∈ N, FixedOff h (side t k) → h ∈ W ^ 20 := by
    intro k
    obtain ⟨w, hw2, hmap⟩ := push c d hcd k
    refine ⟨(fun h => w * h * w⁻¹) ⁻¹' L, (conj_near w) hl, ?_⟩
    intro h hh hs
    have h16 := localBand (w * h * w⁻¹) hh (move_support hmap hs)
    have h20 := mul_mem_power (mul_mem_power (inv_mem_sq hw hw2) h16) hw2
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using h20
  obtain ⟨M, hm, left⟩ := large false
  obtain ⟨N, hn, right⟩ := large true
  obtain ⟨O, ho, last⟩ := split t Set.univ (Or.inl rfl) (M ∩ N) (inter_mem hm hn)
  refine mem_of_superset ho ?_
  intro h hh
  obtain ⟨f, hf, g, hg, hfs, hgs, rfl⟩ := last h hh (by
    intro x hx
    exact (hx (Set.mem_univ x)).elim)
  rw [Set.univ_inter] at hfs hgs
  exact mul_mem_power (left f hf.1 hfs) (right g hg.2 hgs)

theorem main_proof : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] (f : (HilbertCube ≃ₜ HilbertCube) →* H),
    @Continuous _ _ compactOpenHomeo _ f := by
  exact continuous_of_forty
    (forty_of_parts (split_small (extend_avoidable position_avoidable)) select_strip shift_halves)

end OMA.S_mo_348345
theorem OMA.solution : type_of% @OMA.S_mo_348345.main := OMA.S_mo_348345.main_proof
