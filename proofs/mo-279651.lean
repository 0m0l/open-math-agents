import OMAStatements.S_mo_279651

open Set Filter
open scoped Topology

universe u v

namespace OMA.S_mo_279651

variable {X : Type u} [TopologicalSpace X] {ι : Type v}
variable {f : X → ι → ℝ}

private theorem boxNbhd (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    (x : X) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    {y | ∀ i, |f y i - f x i| < w i} ∈ 𝓝 x := by
  let W : Set (ι → ℝ) := {a | ∀ i, |a i - f x i| < w i}
  have hW : @IsOpen (ι → ℝ) (boxTopology ι) W :=
    TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨fun i => {r | |r - f x i| < w i},
        fun i => isOpen_lt (continuous_id.sub continuous_const).abs continuous_const, rfl⟩
  let : TopologicalSpace (ι → ℝ) := boxTopology ι
  have hpre : IsOpen (f ⁻¹' W) := hf.isOpen_preimage W hW
  exact hpre.mem_nhds (by simp [W, hw])

private theorem finiteDiffRefl (a : ι → ℝ) : FiniteDifference a a := by
  simp [FiniteDifference]

private theorem finiteDiffSymm {a b : ι → ℝ} (h : FiniteDifference a b) :
    FiniteDifference b a := by
  simpa only [FiniteDifference, ne_comm] using h

private theorem finiteDiffTrans {a b c : ι → ℝ} (hab : FiniteDifference a b)
    (hbc : FiniteDifference b c) : FiniteDifference a c :=
  (hab.union hbc).subset (by
    intro i hi
    change a i ≠ c i at hi
    change a i ≠ b i ∨ b i ≠ c i
    by_cases h : a i = b i
    · exact Or.inr (fun h' => hi (h.trans h'))
    · exact Or.inl h)

private def diffSetoid (ι : Type v) : Setoid (ι → ℝ) where
  r := FiniteDifference
  iseqv := ⟨finiteDiffRefl, finiteDiffSymm, finiteDiffTrans⟩

/-- Choose one distinct coordinate from each member of a sequence of infinite sets. -/
private theorem freshCoordinates (s : ℕ → Set ι) (hs : ∀ n, (s n).Infinite) :
    ∃ g : ℕ → ι, Function.Injective g ∧ ∀ n, g n ∈ s n := by
  classical
  let pick (n : ℕ) (used : Finset ι) := ((hs n).exists_notMem_finset used).choose
  have hp (n : ℕ) (used : Finset ι) : pick n used ∈ s n ∧ pick n used ∉ used :=
    ((hs n).exists_notMem_finset used).choose_spec
  let used : ℕ → Finset ι := Nat.rec ∅ (fun n acc => insert (pick n acc) acc)
  let g (n : ℕ) := pick n (used n)
  have hstep (n : ℕ) : used n ⊆ used (n + 1) := Finset.subset_insert _ _
  have hmono : Monotone used := monotone_nat_of_le_succ hstep
  have hd {m n : ℕ} (hmn : m < n) : g m ≠ g n := by
    have hmem : g m ∈ used (m + 1) := Finset.mem_insert_self _ _
    intro heq
    have hn : g m ∈ used n := hmono hmn hmem
    rw [heq] at hn
    exact (hp n (used n)).2 hn
  refine ⟨g, ?_, fun n => (hp n (used n)).1⟩
  intro m n heq
  rcases lt_trichotomy m n with h | h | h
  · exact (hd h heq).elim
  · exact h
  · exact (hd h heq.symm).elim

private theorem extendRadii {g : ℕ → ι} (hg : Function.Injective g)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ n, w (g n) = a n := by
  classical
  let w (i : ι) := if h : ∃ n, g n = i then a h.choose else 1
  refine ⟨w, fun i => ?_, fun n => ?_⟩
  · unfold w
    split
    · exact ha _
    · exact zero_lt_one
  · have hex : ∃ k, g k = g n := ⟨n, rfl⟩
    simp only [w, dif_pos hex, hg hex.choose_spec]

/-- The difference is bounded by a multiple of the radii outside finitely many coordinates. -/
private def Weighted (w a b : ι → ℝ) : Prop :=
  ∃ M : ℝ, {i | M * w i < |a i - b i|}.Finite

private theorem weighted_of_finite {w a b : ι → ℝ} (h : FiniteDifference a b) :
    Weighted w a b := by
  refine ⟨0, h.subset ?_⟩
  intro i hi
  change 0 * w i < |a i - b i| at hi
  change a i ≠ b i
  intro he
  simp [he] at hi

private theorem weightedSymm {w a b : ι → ℝ} (h : Weighted w a b) : Weighted w b a := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, ?_⟩
  convert hM using 1
  ext i
  change M * w i < |b i - a i| ↔ M * w i < |a i - b i|
  rw [abs_sub_comm (b i) (a i)]

private theorem weightedTrans {w a b c : ι → ℝ} (hab : Weighted w a b)
    (hbc : Weighted w b c) : Weighted w a c := by
  obtain ⟨M, hM⟩ := hab
  obtain ⟨N, hN⟩ := hbc
  refine ⟨M + N, (hM.union hN).subset ?_⟩
  intro i hi
  change (M + N) * w i < |a i - c i| at hi
  change M * w i < |a i - b i| ∨ N * w i < |b i - c i|
  by_contra! h
  have ht := abs_sub_le (a i) (b i) (c i)
  rw [add_mul] at hi
  linarith [h.1, h.2]

private theorem weightedClopen (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (x : X) :
    IsClopen {y | Weighted w (f y) (f x)} := by
  have step (y : X) : {z | Weighted w (f z) (f y)} ∈ 𝓝 y := by
    refine Filter.mem_of_superset (boxNbhd hf y w hw) ?_
    intro z hz
    exact ⟨1, finite_empty.subset (by
      intro i hi
      change 1 * w i < |f z i - f y i| at hi
      simp only [one_mul] at hi
      exact (lt_asymm (hz i) hi).elim)⟩
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.mem_of_superset (step y) fun z hz hzx =>
      hy (weightedTrans (weightedSymm hz) hzx)
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact Filter.mem_of_superset (step y) fun z hz => weightedTrans hz hy

private theorem clopenSeparator (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    {x : X} {a : ι → ℝ} (hn : ¬ FiniteDifference a (f x)) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ y, FiniteDifference (f y) a → y ∉ U := by
  let s : Set ι := {i | a i ≠ f x i}
  let e := (show s.Infinite from hn).natEmbedding s
  let g (n : ℕ) : ι := e n
  have hg : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  let d (n : ℕ) := |a (g n) - f x (g n)|
  have hd (n : ℕ) : 0 < d n := abs_pos.mpr (sub_ne_zero.mpr (e n).property)
  obtain ⟨w, hw, he⟩ := extendRadii hg (fun n => d n / (n + 1))
    (fun n => div_pos (hd n) (by positivity))
  have hsep : ¬ Weighted w a (f x) := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hinj : Function.Injective (fun n : ℕ => g (n + N)) :=
      fun _ _ h => Nat.add_right_cancel (hg h)
    refine (infinite_of_injective_forall_mem hinj fun n => ?_) hM
    change M * w (g (n + N)) < d (n + N)
    rw [he]
    have hn : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
    have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) + 1 := by positivity
    calc
      M * (d (n + N) / (((n + N : ℕ) : ℝ) + 1)) <
          (((n + N : ℕ) : ℝ) + 1) *
            (d (n + N) / (((n + N : ℕ) : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos (hd _) hpos)
      _ = d (n + N) := by field_simp
  refine ⟨{y | Weighted w (f y) (f x)}, weightedClopen hf hw x,
    weighted_of_finite (w := w) (finiteDiffRefl _), ?_⟩
  intro y hy h
  exact hsep (weightedTrans (weighted_of_finite (finiteDiffSymm hy)) h)

private theorem closedFiber (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    (a : ι → ℝ) : IsClosed {y | FiniteDifference (f y) a} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hdis⟩ := clopenSeparator hf (fun h => hx (finiteDiffSymm h))
  exact Filter.mem_of_superset (hU.2.mem_nhds hxU) fun y hy h => hdis y h hy

private theorem finiteClasses (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    {K : Set X} (hK : IsCountablyCompact K) :
    ((fun x => Quotient.mk (diffSetoid ι) (f x)) '' K).Finite := by
  classical
  let q (x : X) : Quotient (diffSetoid ι) := Quotient.mk _ (f x)
  change (q '' K).Finite
  by_contra h
  let e := (show (q '' K).Infinite from h).natEmbedding (q '' K)
  have he (n : ℕ) : ∃ x ∈ K, q x = (e n).val := (e n).property
  choose z hz hq using he
  have hdistinct : Function.Injective (q ∘ z) := by
    intro m n hmn
    apply e.injective
    exact Subtype.ext ((hq m).symm.trans (hmn.trans (hq n)))
  obtain ⟨x, _, hx⟩ := isCountablyCompact_iff_seq_clusterPt.mp hK z
    (Filter.Eventually.of_forall hz)
  have htail : ∃ N : ℕ, ∀ n, N ≤ n → ¬ FiniteDifference (f (z n)) (f x) := by
    by_cases hh : ∃ n, q (z n) = q x
    · obtain ⟨k, hk⟩ := hh
      refine ⟨k + 1, fun n hn hrel => ?_⟩
      have heq : n = k := hdistinct ((Quotient.sound hrel).trans hk.symm)
      omega
    · exact ⟨0, fun n _ hrel => hh ⟨n, Quotient.sound hrel⟩⟩
  obtain ⟨N, hN⟩ := htail
  obtain ⟨g, hg, hd⟩ := freshCoordinates
    (fun n => {i | f (z (n + N)) i ≠ f x i}) (fun n => hN _ (Nat.le_add_left N n))
  obtain ⟨w, hw, hew⟩ := extendRadii hg
    (fun n => |f (z (n + N)) (g n) - f x (g n)|)
    (fun n => abs_pos.mpr (sub_ne_zero.mpr (hd n)))
  let U : Set X := {y | ∀ i, |f y i - f x i| < w i}
  have hfreq : ∃ᶠ n in atTop, z n ∈ U :=
    hx.clusterPt.frequently (boxNbhd hf x w hw)
  obtain ⟨n, hn, hnU⟩ := frequently_atTop.mp hfreq N
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hb := hnU (g j)
  rw [hew] at hb
  exact (lt_irrefl _ (by simpa only [Nat.add_comm N j] using hb))

private theorem openOnCountablyCompact
    (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    {K : Set X} (hK : IsCountablyCompact K) (x : X) :
    IsOpen (Subtype.val ⁻¹' {y | FiniteDifference (f y) (f x)} : Set K) := by
  let q (y : X) : Quotient (diffSetoid ι) := Quotient.mk _ (f y)
  let D := q '' K \ {q x}
  have hD : D.Finite := (finiteClasses hf hK).subset sdiff_subset
  have hclosed (c : Quotient (diffSetoid ι)) : IsClosed (q ⁻¹' {c}) := by
    induction c using Quotient.inductionOn with
    | _ a =>
      convert closedFiber hf a using 1
      ext y
      exact Quotient.eq
  have hC : IsClosed (⋃ c ∈ D, q ⁻¹' {c}) := hD.isClosed_biUnion (fun c _ => hclosed c)
  convert hC.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : K → X))
    using 1
  ext y
  change FiniteDifference (f y.val) (f x) ↔ y.val ∉ ⋃ c ∈ D, q ⁻¹' {c}
  have hy : q y.val ∈ q '' K := ⟨y.val, y.property, rfl⟩
  simp only [mem_iUnion, mem_preimage, mem_singleton_iff, not_exists, D, Set.mem_sdiff]
  constructor
  · intro h c hc hcy
    exact hc.2 (hcy.symm.trans (Quotient.sound h))
  · intro h
    exact Quotient.exact (by_contra fun hne => h (q y.val) ⟨hy, hne⟩ rfl)

private theorem openOnPreconnected
    (hf : @Continuous X (ι → ℝ) _ (boxTopology ι) f)
    {K : Set X} (hK : IsPreconnected K) (x : X) :
    IsOpen (Subtype.val ⁻¹' {y | FiniteDifference (f y) (f x)} : Set K) := by
  classical
  by_cases h : ∃ y ∈ K, FiniteDifference (f y) (f x)
  · obtain ⟨y, hyK, hy⟩ := h
    have hall : ∀ z ∈ K, FiniteDifference (f z) (f x) := by
      intro z hz
      by_contra hn
      obtain ⟨U, hU, hzU, hdis⟩ :=
        clopenSeparator hf (x := z) (a := f x) (fun hr => hn (finiteDiffSymm hr))
      exact hdis y hy (hK.subset_isClopen hU ⟨z, hz, hzU⟩ hyK)
    convert (isOpen_univ : IsOpen (univ : Set K)) using 1
    ext z
    exact ⟨fun _ => mem_univ _, fun _ => hall z z.property⟩
  · convert (isOpen_empty : IsOpen (∅ : Set K)) using 1
    ext z
    exact ⟨fun hz => (h ⟨z, z.property, hz⟩).elim, fun hz => hz.elim⟩

private theorem generatedFirst [FirstCountableTopology X] : Generated X := by
  intro U hU
  by_contra hn
  have hc : ¬ IsClosed Uᶜ := fun h => hn (isClosed_compl_iff.mp h)
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ closure Uᶜ, x ∉ Uᶜ := by
    by_contra! h
    exact hc (isClosed_of_closure_subset h)
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hx
  let K := insert x (range z)
  have hK := hlim.isCompact_insert_range.isCountablyCompact
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp (hU K (Or.inl hK))
  have hxK : x ∈ K := mem_insert _ _
  have hxin : x ∈ V := by
    have h : (⟨x, hxK⟩ : K) ∈ (Subtype.val ⁻¹' U : Set K) := not_not.mp hx'
    rwa [← hEq] at h
  have he := hlim.eventually (hV.mem_nhds hxin)
  obtain ⟨n, hn⟩ := he.exists
  have hzK : z n ∈ K := mem_insert_of_mem _ (mem_range_self n)
  have hm : (⟨z n, hzK⟩ : K) ∈ (Subtype.val ⁻¹' V : Set K) := hn
  rw [hEq] at hm
  exact hz n hm

private theorem generatedLocal
    (h : ∀ x : X, ∃ K : Set X, K ∈ 𝓝 x ∧ (IsCountablyCompact K ∨ IsPreconnected K)) :
    Generated X := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K, hKx, hK⟩ := h x
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp (hU K hK)
  have hxK : x ∈ K := mem_of_mem_nhds hKx
  have hxV : x ∈ V := by
    have h : (⟨x, hxK⟩ : K) ∈ (Subtype.val ⁻¹' U : Set K) := hx
    rwa [← hEq] at h
  refine Filter.mem_of_superset (inter_mem hKx (hV.mem_nhds hxV)) ?_
  intro y hy
  have hh : (⟨y, hy.1⟩ : K) ∈ (Subtype.val ⁻¹' V : Set K) := hy.2
  rwa [hEq] at hh

end OMA.S_mo_279651

open OMA.S_mo_279651

theorem OMA.solution : type_of% @OMA.S_mo_279651.main := by
  intro X _
  constructor
  · rintro (h | h)
    · exact @generatedFirst X _ h
    · exact generatedLocal h
  · intro hG ι f hf x
    refine (hG _ ?_).mem_nhds (finiteDiffRefl _)
    intro K hK
    exact hK.elim (fun h => openOnCountablyCompact hf h x)
      (fun h => openOnPreconnected hf h x)
