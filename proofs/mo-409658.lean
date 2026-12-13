import OMAStatements.S_mo_409658

open Filter MeasureTheory Set
open scoped Topology Uniformity

namespace OMA.CompactIPCounterexample

open OMA.S_mo_409658

private abbrev Bit := ZMod 2
private abbrev Color := Bit × Bit
private abbrev Tape := ℕ → Bit
private def Loop := Color × Tape

local instance : UniformSpace Bit := ⊥
local instance : UniformSpace Loop := inferInstanceAs (UniformSpace (Color × Tape))
local instance : CompactSpace Loop := inferInstanceAs (CompactSpace (Color × Tape))
local instance : T2Space Loop := inferInstanceAs (T2Space (Color × Tape))
local instance : TotallyDisconnectedSpace Loop :=
  inferInstanceAs (TotallyDisconnectedSpace (Color × Tape))
local instance : MeasurableSpace Loop := borel Loop
local instance : BorelSpace Loop := ⟨rfl⟩

private def cons (b : Bit) (x : Tape) : Tape := fun n => Nat.casesOn n b x
private def tail (x : Tape) : Tape := fun n => x (n + 1)

@[simp] private lemma cons_zero (b : Bit) (x : Tape) : cons b x 0 = b := rfl
@[simp] private lemma cons_succ (b : Bit) (x : Tape) (n : ℕ) : cons b x (n + 1) = x n := rfl
@[simp] private lemma tail_cons (b : Bit) (x : Tape) : tail (cons b x) = x := rfl
@[simp] private lemma tail_zero (x : Tape) : tail x 0 = x 1 := rfl
@[simp] private lemma cons_head_tail (x : Tape) : cons (x 0) (tail x) = x := by
  funext n
  cases n <;> rfl

private lemma cons_two {x : Tape} {a b : Bit} (ha : x 0 = a) (hb : x 1 = b) :
    cons a (cons b (tail (tail x))) = x := by
  funext n
  cases n with
  | zero => exact ha.symm
  | succ n =>
    cases n with
    | zero => exact hb.symm
    | succ n => rfl

private lemma bit_eq_one {b : Bit} (h : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact (h rfl).elim
  · rfl

-- The three prefix substitutions are 0s ↦ 00s, 10s ↦ 01s, and 11s ↦ 1s.
private def compress (x : Tape) : Tape :=
  if x 0 = 0 then cons 0 x
  else if x 1 = 0 then cons 0 (cons 1 (tail (tail x)))
  else cons 1 (tail (tail x))

private def expand (x : Tape) : Tape :=
  if x 0 = 0 then
    if x 1 = 0 then tail x else cons 1 (cons 0 (tail (tail x)))
  else cons 1 x

private lemma expand_compress (x : Tape) : expand (compress x) = x := by
  by_cases h₀ : x 0 = 0
  · simp [compress, expand, h₀]
  · have h₀' := bit_eq_one h₀
    by_cases h₁ : x 1 = 0
    · simpa [compress, expand, h₀, h₁] using cons_two h₀' h₁
    · have h₁' := bit_eq_one h₁
      simpa [compress, expand, h₀, h₁] using cons_two h₀' h₁'

private lemma compress_expand (x : Tape) : compress (expand x) = x := by
  by_cases h₀ : x 0 = 0
  · by_cases h₁ : x 1 = 0
    · simpa [compress, expand, h₀, h₁] using cons_head_tail x
    · have h₁' := bit_eq_one h₁
      simpa [compress, expand, h₀, h₁] using cons_two h₀ h₁'
  · have h₀' := bit_eq_one h₀
    simpa [compress, expand, h₀, h₀'] using cons_head_tail x

private def compressEquiv : Tape ≃ Tape :=
  ⟨compress, expand, expand_compress, compress_expand⟩

private lemma continuous_cons (b : Bit) : Continuous (cons b) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

private lemma continuous_tail : Continuous tail :=
  continuous_pi fun n => continuous_apply (n + 1)

private lemma clopen_eq_bit {X : Type*} [TopologicalSpace X] {f : X → Bit}
    (hf : Continuous f) (b : Bit) : IsClopen {x | f x = b} :=
  (isClopen_discrete {b}).preimage hf

private lemma continuous_if_bit (n : ℕ) {f g : Tape → Tape} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x : Tape => if x n = 0 then f x else g x) := by
  apply hf.if _ hg
  have hopen := clopen_eq_bit (show Continuous (fun x : Tape => x n) from continuous_apply n) 0
  rw [hopen.frontier_eq]
  simp

private lemma continuous_compress : Continuous compress := by
  unfold compress
  apply continuous_if_bit 0 (continuous_cons 0)
  exact continuous_if_bit 1
    ((continuous_cons 0).comp ((continuous_cons 1).comp (continuous_tail.comp continuous_tail)))
    ((continuous_cons 1).comp (continuous_tail.comp continuous_tail))

private lemma continuous_expand : Continuous expand := by
  unfold expand
  apply continuous_if_bit 0 _ (continuous_cons 1)
  exact continuous_if_bit 1 continuous_tail
    ((continuous_cons 1).comp ((continuous_cons 0).comp (continuous_tail.comp continuous_tail)))

private def red : Color := (1, 0)
private def green : Color := (0, 1)
private def blue : Color := (1, 1)

private def twisted (a b : Color) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b

private instance (a b : Color) : Decidable (twisted a b) :=
  inferInstanceAs (Decidable (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b))

private def coord (a : Color) : Tape ≃ Tape :=
  if a = blue then compressEquiv else Equiv.refl Tape

private def product (x y : Loop) : Loop :=
  (x.1 + y.1, if twisted x.1 y.1 then
    (coord (x.1 + y.1)).symm (coord x.1 x.2 + coord y.1 y.2)
    else x.2 + y.2)

private lemma bit_double (x : Bit) : x + x = 0 := by
  rw [← two_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma color_cancel (a b : Color) : a + (a + b) = b := by
  apply Prod.ext <;> change _ + (_ + _) = _ <;> rw [← add_assoc, bit_double, zero_add]

private lemma tape_cancel (a b : Tape) : a + (a + b) = b := by
  funext n
  change a n + (a n + b n) = b n
  rw [← add_assoc, bit_double, zero_add]

private lemma twisted_comm (a b : Color) : twisted a b ↔ twisted b a := by
  unfold twisted
  tauto

private lemma twisted_cycle (a b : Color) : twisted a (a + b) ↔ twisted a b := by
  have h₀ : a + b = 0 ↔ a = b := by
    constructor
    · intro h
      simpa only [h, add_zero] using color_cancel a b
    · rintro rfl
      simpa only [add_zero] using color_cancel a 0
  have h₁ : a = a + b ↔ b = 0 := by
    constructor
    · intro h
      exact (add_left_cancel ((add_zero a).trans h)).symm
    · intro h
      simp [h]
  simp only [twisted, ne_eq, h₀, h₁]
  tauto

private lemma product_comm (x y : Loop) : product x y = product y x := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  apply Prod.ext
  · exact add_comm _ _
  · by_cases h : twisted a b
    · have hh := (twisted_comm a b).mp h
      simp only [product, if_pos h, if_pos hh]
      rw [add_comm b a, add_comm (coord b y) (coord a x)]
    · have hh : ¬twisted b a := fun t => h ((twisted_comm a b).mpr t)
      simp only [product, if_neg h, if_neg hh, add_comm x y]

private lemma product_cancel (x y : Loop) : product x (product x y) = y := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  apply Prod.ext
  · exact color_cancel _ _
  · by_cases h : twisted a b
    · have hh := (twisted_cycle a b).mpr h
      simp only [product, if_pos h, if_pos hh, color_cancel,
        Equiv.apply_symm_apply, tape_cancel, Equiv.symm_apply_apply]
    · have hh : ¬twisted a (a + b) := fun t => h ((twisted_cycle a b).mp t)
      simp only [product, if_neg h, if_neg hh, tape_cancel]

local instance : IPLoop Loop where
  one := (0, 0)
  mul := product
  inv := id
  one_mul x := by
    rcases x with ⟨a, x⟩
    change ((0 : Color) + a, if twisted 0 a then _ else (0 : Tape) + x) = _
    simp [twisted]
  mul_one x := by
    rcases x with ⟨a, x⟩
    change (a + (0 : Color), if twisted a 0 then _ else x + (0 : Tape)) = _
    simp [twisted]
  mul_inv_cancel_left := product_cancel
  mul_inv_cancel_right x y := by
    change product (product x y) y = x
    rw [product_comm (product x y) y, product_comm x y, product_cancel]

local instance : ContinuousInv Loop := ⟨continuous_id⟩

private lemma continuous_coord (a : Color) : Continuous (coord a) := by
  unfold coord
  split_ifs
  · exact continuous_compress
  · exact continuous_id

private lemma continuous_coord_inv (a : Color) : Continuous (coord a).symm := by
  unfold coord
  split_ifs
  · exact continuous_expand
  · exact continuous_id

private lemma continuous_product : Continuous (fun p : Loop × Loop => product p.1 p.2) := by
  change Continuous (fun p : (Color × Tape) × (Color × Tape) => product p.1 p.2)
  have colors : Continuous (fun p : (Color × Tape) × (Color × Tape) => (p.1.1, p.2.1)) :=
    continuous_fst.fst.prodMk continuous_snd.fst
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hconst : (fun p : (Color × Tape) × (Color × Tape) => (p.1.1, p.2.1)) =ᶠ[𝓝 z]
      fun _ => (z.1.1, z.2.1) := by
    have hsing : {(z.1.1, z.2.1)} ∈ 𝓝 (z.1.1, z.2.1) :=
      isOpen_discrete _ |>.mem_nhds (by simp)
    have hnear := colors.continuousAt.preimage_mem_nhds hsing
    exact hnear
  have hfixed : Continuous (fun p : (Color × Tape) × (Color × Tape) =>
      (z.1.1 + z.2.1, if twisted z.1.1 z.2.1 then
        (coord (z.1.1 + z.2.1)).symm (coord z.1.1 p.1.2 + coord z.2.1 p.2.2)
        else p.1.2 + p.2.2)) := by
    split_ifs with h
    · exact continuous_const.prodMk ((continuous_coord_inv _).comp
        (((continuous_coord _).comp continuous_fst.snd).add
          ((continuous_coord _).comp continuous_snd.snd)))
    · exact continuous_const.prodMk (continuous_fst.snd.add continuous_snd.snd)
  refine hfixed.continuousAt.congr ?_
  filter_upwards [hconst] with p hp
  have h₁ : p.1.1 = z.1.1 := congrArg (fun c : Color × Color => c.1) hp
  have h₂ : p.2.1 = z.2.1 := congrArg (fun c : Color × Color => c.2) hp
  simp [product, h₁, h₂]

local instance : ContinuousMul Loop := ⟨continuous_product⟩

private def point (a : Color) (x : Tape) : Loop := (a, x)

private def forward (x : Loop) : Loop := point red 0 * (point green 0 * (point blue 0 * x))

private def backward (x : Loop) : Loop := point blue 0 * (point green 0 * (point red 0 * x))

private lemma forward_color (x : Loop) : (forward x).1 = x.1 := by
  change red + (green + (blue + x.1)) = x.1
  have h : green + blue = red := by decide
  rw [← add_assoc green, h, color_cancel]

private lemma forward_neutral (x : Tape) : forward (point 0 x) = point 0 (compress x) := by
  have hgb : green + blue = red := by decide
  have hrr : red + red = 0 := by decide
  have htw : twisted green blue := by decide
  have hgreen : green ≠ blue := by decide
  have hred : red ≠ blue := by decide
  have step₁ : point blue 0 * point 0 x = point blue x := by
    change product (point blue 0) (point 0 x) = _
    simp [product, point, twisted]
    rfl
  have step₂ : point green 0 * point blue x = point red (compress x) := by
    change product (point green 0) (point blue x) = _
    simp [product, point, hgb, htw, coord, hgreen, hred, compressEquiv]
    rfl
  have step₃ : point red 0 * point red (compress x) = point 0 (compress x) := by
    change product (point red 0) (point red (compress x)) = _
    simp [product, point, hrr, twisted]
    rfl
  rw [forward, step₁, step₂, step₃]

private lemma backward_forward (x : Loop) : backward (forward x) = x := by
  change product (point blue 0) (product (point green 0) (product (point red 0)
    (product (point red 0) (product (point green 0) (product (point blue 0) x))))) = x
  simp only [product_cancel]

private lemma continuous_left (a : Loop) : Continuous (fun x : Loop => a * x) :=
  continuous_const.mul continuous_id

private lemma continuous_forward : Continuous forward :=
  (continuous_left _).comp ((continuous_left _).comp (continuous_left _))

private lemma forward_invariant {μ : Measure Loop}
    (hμ : ∀ a : Loop, Measure.map (fun x : Loop => a * x) μ = μ) :
    Measure.map forward μ = μ := by
  change μ.map ((fun x => point red 0 * x) ∘ (fun x => point green 0 * x) ∘
    (fun x => point blue 0 * x)) = μ
  rw [← Measure.map_map (continuous_left _).measurable
    ((continuous_left _).comp (continuous_left _)).measurable,
    ← Measure.map_map (continuous_left _).measurable (continuous_left _).measurable,
    hμ, hμ, hμ]

private def firstCylinder : Set Loop := {x | x.1 = 0 ∧ x.2 0 = 0}

private def secondCylinder : Set Loop := {x | x.1 = 0 ∧ x.2 0 = 0 ∧ x.2 1 = 0}

private lemma color_clopen : IsClopen {x : Loop | x.1 = (0 : Color)} :=
  (isClopen_discrete {(0 : Color)}).preimage continuous_fst

private lemma bit_clopen (n : ℕ) : IsClopen {x : Loop | x.2 n = 0} :=
  clopen_eq_bit ((continuous_apply n).comp continuous_snd) 0

private lemma first_clopen : IsClopen firstCylinder := color_clopen.inter (bit_clopen 0)

private lemma second_clopen : IsClopen secondCylinder :=
  color_clopen.inter ((bit_clopen 0).inter (bit_clopen 1))

private lemma second_subset : secondCylinder ⊆ firstCylinder := fun _ hx => ⟨hx.1, hx.2.1⟩

private lemma compress_prefix (x : Tape) :
    (compress x 0 = 0 ∧ compress x 1 = 0) ↔ x 0 = 0 := by
  by_cases h₀ : x 0 = 0
  · simp [compress, h₀]
  · by_cases h₁ : x 1 = 0 <;> simp [compress, h₀, h₁]

private lemma forward_preimage : forward ⁻¹' secondCylinder = firstCylinder := by
  ext x
  constructor
  · intro hx
    have ha : x.1 = 0 := (forward_color x).symm.trans hx.1
    rcases x with ⟨a, u⟩
    change a = 0 at ha
    subst a
    change forward (point 0 u) ∈ secondCylinder at hx
    rw [forward_neutral] at hx
    exact ⟨rfl, (compress_prefix u).mp hx.2⟩
  · intro hx
    rcases x with ⟨a, u⟩
    have ha : a = 0 := hx.1
    subst a
    change forward (point 0 u) ∈ secondCylinder
    rw [forward_neutral]
    exact ⟨rfl, (compress_prefix u).mpr hx.2⟩

private lemma first_diff_second_nonempty : (firstCylinder \ secondCylinder).Nonempty := by
  refine ⟨point 0 (cons 0 (cons 1 0)), ⟨rfl, rfl⟩, ?_⟩
  intro h
  exact one_ne_zero h.2.2

private lemma invariant_open_pos (μ : Measure Loop) [IsProbabilityMeasure μ]
    (hleft : ∀ a : Loop, μ.map (fun x : Loop => a * x) = μ) : μ.IsOpenPosMeasure := by
  constructor
  intro U hU hne hzero
  obtain ⟨u, hu⟩ := hne
  let V (a : Loop) : Set Loop := (fun x : Loop => a * x) ⁻¹' U
  have hVo (a : Loop) : IsOpen (V a) := hU.preimage (continuous_left a)
  have hcover : univ ⊆ ⋃ a : Loop, V a := by
    intro x _
    refine mem_iUnion.mpr ⟨product u x, ?_⟩
    change product (product u x) x ∈ U
    rwa [product_comm (product u x), product_comm u x, product_cancel]
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hVo hcover
  have hVz (a : Loop) : μ (V a) = 0 := by
    change μ ((fun x : Loop => a * x) ⁻¹' U) = 0
    rwa [← Measure.map_apply (continuous_left a).measurable hU.measurableSet, hleft]
  have hsz : μ (⋃ a : {a // a ∈ s}, V a.1) = 0 :=
    measure_iUnion_null fun a => hVz a.1
  have hsub : univ ⊆ ⋃ a : {a // a ∈ s}, V a.1 := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨has, hxV⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a, has⟩, hxV⟩
  have h := measure_mono (μ := μ) hsub
  simp [hsz] at h

private theorem no_left_invariant_probability :
    ¬ ∃ μ : Measure Loop, IsProbabilityMeasure μ ∧
      ∀ a : Loop, μ.map (fun x : Loop => a * x) = μ := by
  rintro ⟨μ, hprob, hleft⟩
  let : IsProbabilityMeasure μ := hprob
  let : μ.IsOpenPosMeasure := invariant_open_pos μ hleft
  have heq : μ firstCylinder = μ secondCylinder := by
    rw [← forward_preimage, ← Measure.map_apply continuous_forward.measurable
      second_clopen.isOpen.measurableSet, forward_invariant hleft]
  have hz : μ (firstCylinder \ secondCylinder) = 0 := by
    rw [measure_sdiff second_subset second_clopen.isOpen.measurableSet.nullMeasurableSet
      (measure_ne_top _ _),
      heq, tsub_self]
  exact ((first_clopen.isOpen.sdiff second_clopen.isClosed).measure_ne_zero μ
    first_diff_second_nonempty) hz

private def marker (n : ℕ) : Tape := fun i => if i = n + 1 then 1 else 0

private lemma compress_zero : compress (0 : Tape) = 0 := by
  funext n
  cases n <;> rfl

private lemma compress_marker (n : ℕ) : compress (marker n) = marker (n + 1) := by
  have h₀ : marker n 0 = 0 := by simp [marker]
  simp only [compress, h₀, if_pos]
  funext i
  cases i with
  | zero => simp [marker]
  | succ i => simp [marker]

private lemma marker_tendsto : Tendsto marker atTop (𝓝 (0 : Tape)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop i] with n hn
  have hne : i ≠ n + 1 := by omega
  simp [marker, hne]

private lemma backward_zero : backward (point 0 0) = point 0 0 := by
  have h := backward_forward (point 0 0)
  rwa [forward_neutral, compress_zero] at h

private lemma backward_marker (n : ℕ) :
    backward (point 0 (marker (n + 1))) = point 0 (marker n) := by
  have h := backward_forward (point 0 (marker n))
  rwa [forward_neutral, compress_marker] at h

private lemma marker_reduce {E : SetRel Loop Loop}
    (hleft : ∀ a x y : Loop, (x, y) ∈ E → (a * x, a * y) ∈ E) (n : ℕ)
    (hn : (point 0 0, point 0 (marker n)) ∈ E) : (point 0 0, point 0 (marker 0)) ∈ E := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    apply ih
    have h := hleft (point blue 0) _ _ (hleft (point green 0) _ _ (hleft (point red 0) _ _ hn))
    change (backward (point 0 0), backward (point 0 (marker (n + 1)))) ∈ E at h
    simpa only [backward_zero, backward_marker] using h

private theorem no_left_invariant_uniformity : ¬ HasLeftInvariantUniformity Loop := by
  intro h
  let U : SetRel Loop Loop := {p | p.1.2 1 = p.2.2 1}
  have hc : UniformContinuous (fun x : Loop => x.2 1) :=
    (uniformContinuous_pi.1 (uniformContinuous_snd : UniformContinuous (Prod.snd : Loop → Tape))) 1
  have hdiag : {p : Bit × Bit | p.1 = p.2} ∈ 𝓤 Bit := by
    change _ ∈ Filter.principal (SetRel.id : SetRel Bit Bit)
    exact Filter.mem_principal.mpr Subset.rfl
  have hU : U ∈ 𝓤 Loop := uniformContinuous_def.mp hc _ hdiag
  obtain ⟨E, hE, hsub, hleft⟩ := h U hU
  have ht : Tendsto (fun n => point 0 (marker n)) atTop (𝓝 (point 0 0)) :=
    tendsto_const_nhds.prodMk_nhds marker_tendsto
  obtain ⟨n, hn⟩ := (ht.eventually (mem_nhds_left (point 0 0) hE)).exists
  have bad := hsub (marker_reduce hleft n hn)
  change (0 : Bit) = 1 at bad
  exact zero_ne_one bad

-- In particular, discrete finite loop quotients cannot separate the following two points.
private theorem discrete_images_agree {D : Type*} [Mul D] [TopologicalSpace D]
    [DiscreteTopology D] (f : Loop → D) (hf : Continuous f)
    (hmul : ∀ x y : Loop, f (x * y) = f x * f y) :
    f (point 0 0) = f (point 0 (marker 0)) := by
  let E : SetRel Loop Loop := {p | f p.1 = f p.2}
  have hleft (a x y : Loop) (hxy : (x, y) ∈ E) : (a * x, a * y) ∈ E := by
    change f x = f y at hxy
    change f (a * x) = f (a * y)
    rw [hmul, hmul, hxy]
  have ht : Tendsto (fun n => f (point 0 (marker n))) atTop (𝓝 (f (point 0 0))) :=
    (hf.continuousAt (x := point 0 0)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds marker_tendsto)
  have hsing : {f (point 0 0)} ∈ 𝓝 (f (point 0 0)) :=
    (isOpen_discrete _).mem_nhds (mem_singleton _)
  obtain ⟨n, hn⟩ := (ht.eventually hsing).exists
  exact marker_reduce hleft n (mem_singleton_iff.mp hn).symm

theorem main_disproof : ¬ (type_of% @OMA.S_mo_409658.main) := by
  intro h
  obtain ⟨μ, hμ, _, _, hleft, _⟩ := (h (L := Loop)).2
  exact no_left_invariant_probability ⟨μ, hμ, hleft⟩

end OMA.CompactIPCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409658.main) :=
  OMA.CompactIPCounterexample.main_disproof
