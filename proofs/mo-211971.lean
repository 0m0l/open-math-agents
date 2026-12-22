import OMAStatements.S_mo_211971

-- Problem: Which combinations of normality, separability, and paracompactness do complex manifolds possess?
-- Upstream: formal-conjectures statements/mo-211971.lean:0 (declaration OMA.S_mo_211971.main)
-- Credit: @magician-blue

namespace OMA.Mo211971

open Set Function Topology Filter
open scoped Manifold

private abbrev E := EuclideanSpace ℂ (Fin 2)

private theorem solution_of_chain {ι : Type} [LinearOrder ι] [Nonempty ι]
    (step : ∀ i j : ι, i ≤ j → ContinuousMap E E)
    [DirectedSystem (fun _ : ι => E) (fun i j hij => ⇑(step i j hij))]
    (hopen : ∀ i j hij, IsOpenEmbedding (step i j hij))
    (hsmooth : ∀ i j hij, ContDiff ℂ ⊤ (step i j hij))
    (hinverse : ∀ i j hij, ∃ g : E → E,
      ContDiffOn ℂ ⊤ g (range (step i j hij)) ∧ LeftInverse g (step i j hij))
    (hbound : ∀ s : Set ι, s.Countable → BddAbove s)
    (hgap : ∀ i, ∃ (j : ι) (hij : i ≤ j), ¬ Dense (range (step i j hij))) :
    type_of% @OMA.S_mo_211971.main := by
  classical
  let M := DirectLimit (fun _ : ι => E) step
  let incl (i : ι) (x : E) : M := ⟦⟨i, x⟩⟧
  have hcomm {i j : ι} (hij : i ≤ j) (x : E) : incl j (step i j hij x) = incl i x :=
    DirectLimit.mk_apply (f := step) i j x hij
  have hinj (i : ι) : Injective (incl i) :=
    DirectLimit.mk_injective step (fun i j hij => (hopen i j hij).injective) i
  have hrepr (x : M) : ∃ i z, x = incl i z := DirectLimit.exists_eq_mk step x
  have hmono : Monotone (fun i => range (incl i)) := by
    rintro i j hij _ ⟨z, rfl⟩
    exact ⟨step i j hij z, hcomm hij z⟩
  let _ : TopologicalSpace M := ⨆ i, TopologicalSpace.coinduced (incl i) inferInstance
  have hemb (i : ι) : IsOpenEmbedding (incl i) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_iSup_rng (i := i) continuous_coinduced_rng
    · exact hinj i
    · intro U hU
      apply isOpen_iSup_iff.mpr
      intro j
      apply isOpen_coinduced.mpr
      rcases le_total i j with hij | hji
      · have heq : incl j ⁻¹' (incl i '' U) = step i j hij '' U := by
          ext z
          constructor
          · rintro ⟨w, hw, hzw⟩
            exact ⟨w, hw, hinj j ((hcomm hij w).trans hzw)⟩
          · rintro ⟨w, hw, rfl⟩
            exact ⟨w, hw, (hcomm hij w).symm⟩
        rw [heq]
        exact (hopen i j hij).isOpenMap _ hU
      · have heq : incl j ⁻¹' (incl i '' U) = step j i hji ⁻¹' U := by
          ext z
          constructor
          · rintro ⟨w, hw, hzw⟩
            change step j i hji z ∈ U
            rwa [← hinj i (hzw.trans (hcomm hji z).symm)]
          · intro hz
            exact ⟨_, hz, hcomm hji z⟩
        rw [heq]
        exact hU.preimage (hopen j i hji).continuous
  have ht2 : T2Space M := by
    constructor
    intro x y hxy
    obtain ⟨i, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ step x y
    obtain ⟨U, V, hU, hV, ha, hb, hdis⟩ := t2_separation (mt (congrArg (incl i)) hxy)
    exact ⟨_, _, (hemb i).isOpenMap _ hU, (hemb i).isOpenMap _ hV,
      mem_image_of_mem _ ha, mem_image_of_mem _ hb,
      hdis.image (hinj i).injOn (subset_univ _) (subset_univ _)⟩
  have hconn : ConnectedSpace M := by
    rw [connectedSpace_iff_univ, ← show (⋃ i, range (incl i)) = univ by
      exact eq_univ_of_forall fun x => by obtain ⟨i, z, rfl⟩ := hrepr x; exact mem_iUnion_of_mem i (mem_range_self z)]
    refine IsConnected.iUnion_of_reflTransGen (fun i => isConnected_range (hemb i).continuous) ?_
    intro i j
    apply Relation.ReflTransGen.single
    exact ⟨incl (min i j) 0, hmono (min_le_left _ _) (mem_range_self _),
      hmono (min_le_right _ _) (mem_range_self _)⟩
  have hnsep : ¬ TopologicalSpace.SeparableSpace M := by
    intro hsep
    obtain ⟨s, hs, hd⟩ := hsep.exists_countable_dense
    let idx (x : s) : ι := (hrepr x.1).choose
    have : Countable s := hs.to_subtype
    obtain ⟨i, hi⟩ := hbound (range idx) (countable_range idx)
    have hsub : s ⊆ range (incl i) := by
      intro x hx
      obtain ⟨z, hz⟩ := (hrepr x).choose_spec
      exact hmono (hi (mem_range_self (⟨x, hx⟩ : s))) ⟨z, hz.symm⟩
    obtain ⟨j, hij, hnd⟩ := hgap i
    let U : Set E := (closure (range (step i j hij)))ᶜ
    have hU : IsOpen U := isClosed_closure.isOpen_compl
    have hne : U.Nonempty := by
      by_contra he
      apply hnd
      intro z
      by_contra hz
      exact he ⟨z, hz⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hzs⟩ := (dense_iff_inter_open.mp hd) (incl j '' U)
      ((hemb j).isOpenMap _ hU) (hne.image _)
    obtain ⟨w, hw⟩ := hsub hzs
    exact hz (subset_closure ⟨w, hinj j ((hcomm hij w).trans hw)⟩)
  let chart (i : ι) := ((hemb i).toOpenPartialHomeomorph (incl i)).symm
  have hcover (x : M) : ∃ i, x ∈ (chart i).source := by
    obtain ⟨i, z, rfl⟩ := hrepr x
    exact ⟨i, by simp [chart]⟩
  let _ : ChartedSpace E M :=
    { atlas := range chart
      chartAt := fun x => chart (hcover x).choose
      mem_chart_source := fun x => (hcover x).choose_spec
      chart_mem_atlas := fun x => mem_range_self (hcover x).choose }
  have hchart (i : ι) (z : E) : chart i (incl i z) = z :=
    (hemb i).toOpenPartialHomeomorph_left_inv (incl i)
  have htrans {i j : ι} (hij : i ≤ j) :
      (chart i).symm.trans (chart j) ∈ contDiffGroupoid ⊤ 𝓘(ℂ, E) := by
    let tr := (hopen i j hij).toOpenPartialHomeomorph (step i j hij)
    have htr : tr ∈ contDiffGroupoid ⊤ 𝓘(ℂ, E) := by
      obtain ⟨g, hg, hleft⟩ := hinverse i j hij
      have hsame : EqOn g tr.symm (range (step i j hij)) := by
        rintro _ ⟨z, rfl⟩
        exact (hleft z).trans ((hopen i j hij).toOpenPartialHomeomorph_left_inv _).symm
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
      simpa [tr] using ⟨(hsmooth i j hij).contDiffOn (s := (univ : Set E)), hg.congr hsame.symm⟩
    apply StructureGroupoid.mem_of_eqOnSource _ htr
    have hvalue (z : E) : chart j (incl i z) = step i j hij z := by
      rw [← hcomm hij z, hchart]
    constructor
    · rw [OpenPartialHomeomorph.trans_source]
      simp [chart, tr, preimage_eq_univ_iff, range_subset_iff, fun z => hmono hij (mem_range_self (f := incl i) z)]
    · intro z _
      simpa [chart, tr] using hvalue z
  have hmani : IsManifold 𝓘(ℂ, E) ⊤ M := by
    refine { compatible := ?_ }
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rcases le_total i j with hij | hji
    · exact htrans hij
    · simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using
        (contDiffGroupoid ⊤ 𝓘(ℂ, E)).symm (htrans hji)
  exact ⟨2, M, inferInstance, inferInstance, hmani, ht2, hconn, hnsep⟩

private abbrev Map := ContinuousMap E E

private def HasCocones (good : Map → Prop) (κ : Type) [Preorder κ] : Prop :=
  ∀ maps : ∀ i j : κ, i ≤ j → Map,
    DirectedSystem (fun _ : κ => E) (fun i j hij => ⇑(maps i j hij)) →
    (∀ i j hij, good (maps i j hij)) →
    ∃ cone : κ → Map, (∀ i, good (cone i)) ∧
      ∀ i j hij z, cone j (maps i j hij z) = cone i z

private theorem hasCocones_countable {good : Map → Prop} (hnat : HasCocones good ℕ)
    (hcomp : ∀ a b, good a → good b → good (a.comp b))
    (κ : Type) [LinearOrder κ] [Countable κ] : HasCocones good κ := by
  classical
  intro maps hsys hgood
  cases isEmpty_or_nonempty κ with
  | inl hempty => exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  | inr hnonempty =>
    obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat κ
    let seq : ℕ → κ := Nat.rec (enumerate 0) fun k prev => max prev (enumerate (k + 1))
    have hmono : Monotone seq := monotone_nat_of_le_succ fun k => le_max_left (seq k) _
    have hle (k : ℕ) : enumerate k ≤ seq k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right (seq k) _
    have hcofinal (i : κ) : ∃ k, i ≤ seq k := by
      obtain ⟨k, rfl⟩ := henumerate i
      exact ⟨k, hle k⟩
    let chosen (i : κ) := (hcofinal i).choose
    have hchosen (i : κ) : i ≤ seq (chosen i) := (hcofinal i).choose_spec
    let seqMaps (i j : ℕ) (hij : i ≤ j) := maps (seq i) (seq j) (hmono hij)
    have hseqSys : DirectedSystem (fun _ : ℕ => E) (fun i j hij => ⇑(seqMaps i j hij)) := by
      constructor
      · intro i z
        exact hsys.map_self (i := seq i) z
      · intro k j i hij hjk z
        exact hsys.map_map (hmono hij) (hmono hjk) z
    obtain ⟨cone, hcone, hcomm⟩ := hnat seqMaps hseqSys (fun i j hij => hgood _ _ _)
    let back (i : κ) := (cone (chosen i)).comp (maps i (seq (chosen i)) (hchosen i))
    have hback (i : κ) (k : ℕ) (hik : chosen i ≤ k) (z : E) :
        back i z = cone k (maps i (seq k) ((hchosen i).trans (hmono hik)) z) := by
      rw [← hsys.map_map (hchosen i) (hmono hik)]
      exact (hcomm (chosen i) k hik _).symm
    refine ⟨back, fun i => hcomp _ _ (hcone _) (hgood _ _ _), ?_⟩
    intro i j hij z
    let k := max (chosen i) (chosen j)
    rw [hback j k (le_max_right _ _), hback i k (le_max_left _ _), hsys.map_map]

section Recursion

variable {ι : Type} [LinearOrder ι]

private abbrev Row (j : ι) := ∀ i : ι, i < j → Map

private noncomputable def rowMap (rows : ∀ j : ι, Row j) (i j : ι) (_ : i ≤ j) : Map :=
  if h : i < j then rows j i h else ContinuousMap.id E

private lemma rowMap_system (rows : ∀ j : ι, Row j)
    (hcomp : ∀ i k j (hik : i < k) (hkj : k < j) z,
      rows j k hkj (rows k i hik z) = rows j i (hik.trans hkj) z) :
    DirectedSystem (fun _ : ι => E) (fun i j hij => ⇑(rowMap rows i j hij)) := by
  constructor
  · intro i z
    simp [rowMap]
  · intro j k i hik hkj z
    rcases hik.eq_or_lt with rfl | hik'
    · simp [rowMap]
    rcases hkj.eq_or_lt with rfl | hkj'
    · simp [rowMap]
    simpa [rowMap, hik', hkj', hik'.trans hkj'] using hcomp i k j hik' hkj' z

private structure RowOK (good : Map → Prop) (j : ι)
    (past : ∀ k : ι, k < j → Row k) (value : Row j) : Prop where
  good_at : ∀ i hij, good (value i hij)
  comm : ∀ i k (hik : i < k) (hkj : k < j) z,
    value k hkj (past k hkj i hik z) = value i (hik.trans hkj) z
  gap : ∀ i hij, ¬ Dense (range (value i hij))

private noncomputable def buildRows [WellFoundedLT ι] (good : Map → Prop) : ∀ j : ι, Row j :=
  wellFounded_lt.fix fun j past => by
    classical
    exact if h : ∃ value, RowOK good j past value then h.choose else fun _ _ => ContinuousMap.id E

private theorem buildRows_ok [WellFoundedLT ι] (good : Map → Prop)
    (hcount : ∀ j : ι, Countable (Iio j)) (hnat : HasCocones good ℕ)
    (hid : good (ContinuousMap.id E)) (hcomp : ∀ a b, good a → good b → good (a.comp b))
    (F : Map) (hF : good F) (hFgap : ¬ Dense (range F)) (j : ι) :
    RowOK good j (fun k _ => buildRows good k) (buildRows good j) := by
  classical
  refine (wellFounded_lt (α := ι)).induction
    (C := fun j => RowOK good j (fun k _ => buildRows good k) (buildRows good j)) j ?_
  · intro j ih
    let past (k : Iio j) (i : Iio j) (hik : i < k) := buildRows good k.1 i.1 hik
    have hsys : DirectedSystem (fun _ : Iio j => E) (fun i k hik => ⇑(rowMap past i k hik)) :=
      rowMap_system past (fun i k l hik hkl z => (ih l.1 l.2).comm i.1 k.1 hik hkl z)
    have hpast (i k : Iio j) (hik : i ≤ k) : good (rowMap past i k hik) := by
      by_cases h : i < k
      · simpa [rowMap, h, past] using (ih k k.2).good_at i h
      · simpa [rowMap, h] using hid
    have : Countable (Iio j) := hcount j
    obtain ⟨cone, hcone, hconeComm⟩ := hasCocones_countable hnat hcomp (Iio j)
      (rowMap past) hsys hpast
    have hex : ∃ value : Row j, RowOK good j (fun k _ => buildRows good k) value := by
      refine ⟨fun i hij => F.comp (cone ⟨i, hij⟩), ?_, ?_, ?_⟩
      · exact fun i hij => hcomp _ _ hF (hcone ⟨i, hij⟩)
      · intro i k hik hkj z
        have hpre : (⟨i, hik.trans hkj⟩ : Iio j) < ⟨k, hkj⟩ := hik
        have hc := hconeComm ⟨i, hik.trans hkj⟩ ⟨k, hkj⟩ hpre.le z
        have heq : cone ⟨k, hkj⟩ (buildRows good k i hik z) = cone ⟨i, hik.trans hkj⟩ z := by
          simpa [rowMap, hpre, past] using hc
        exact congrArg F heq
      · intro i hij hd
        exact hFgap (hd.mono (range_comp_subset_range _ _))
    have hvalue : buildRows good j = hex.choose := by
      conv_lhs => unfold buildRows; rw [WellFounded.fix_eq]
      change (if h : ∃ value : Row j, RowOK good j (fun k _ => buildRows good k) value
        then h.choose else fun _ _ => ContinuousMap.id E) = hex.choose
      exact dif_pos hex
    rw [hvalue]
    exact hex.choose_spec

end Recursion

private abbrev OmegaOne := (Cardinal.aleph (1 : Ordinal.{0})).ord.ToType

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos601.erdos_601.variants.universal.R1.H2.lean#L123
private lemma omegaOne_countable_Iio (i : OmegaOne) : Countable (Iio i) := by
  have hlt : Ordinal.type (α := Iio i) LT.lt < (Cardinal.aleph 1).ord := by
    rw [Ordinal.type_Iio_lt]
    exact (Ordinal.typein_lt_type LT.lt i).trans_eq (Ordinal.type_toType _)
  rwa [Cardinal.lt_ord, Ordinal.card_type, Cardinal.lt_aleph_one_iff, Cardinal.mk_le_aleph0_iff] at hlt

private theorem solution_of_cocones (good : Map → Prop)
    (hid : good (ContinuousMap.id E)) (hcomp : ∀ a b, good a → good b → good (a.comp b))
    (hopen : ∀ f, good f → IsOpenEmbedding f)
    (hsmooth : ∀ f, good f → ContDiff ℂ ⊤ f)
    (hinverse : ∀ f, good f → ∃ g : E → E, ContDiffOn ℂ ⊤ g (range f) ∧ LeftInverse g f)
    (F : Map) (hF : good F) (hFgap : ¬ Dense (range F)) (hnat : HasCocones good ℕ) :
    type_of% @OMA.S_mo_211971.main := by
  classical
  have : Nonempty OmegaOne := Ordinal.nonempty_toType_iff.mpr (by
    exact fun hz => (Cardinal.aleph_pos 1).ne' (Cardinal.ord_eq_zero.mp hz))
  have : NoMaxOrder OmegaOne := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  have hrows (j : OmegaOne) :=
    buildRows_ok good omegaOne_countable_Iio hnat hid hcomp F hF hFgap j
  let step := rowMap (buildRows good : ∀ j : OmegaOne, Row j)
  have : DirectedSystem (fun _ : OmegaOne => E) (fun i j hij => ⇑(step i j hij)) :=
    rowMap_system _ fun i k j hik hkj z => (hrows j).comm i k hik hkj z
  have hstep (i j : OmegaOne) (hij : i ≤ j) : good (step i j hij) := by
    by_cases h : i < j
    · simpa [step, rowMap, h] using (hrows j).good_at i h
    · simpa [step, rowMap, h] using hid
  refine solution_of_chain step (fun i j hij => hopen _ (hstep i j hij))
    (fun i j hij => hsmooth _ (hstep i j hij)) (fun i j hij => hinverse _ (hstep i j hij)) ?_ ?_
  · intro s hs
    by_contra hb
    have hc := Order.cof_le (IsCofinal.of_not_bddAbove hb)
    rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at hc
    exact Cardinal.aleph0_lt_aleph_one.not_ge (hc.trans hs.le_aleph0)
  · intro i
    obtain ⟨j, hij⟩ := exists_gt i
    exact ⟨j, hij.le, by simpa [step, rowMap, hij] using (hrows j).gap i hij⟩

end OMA.Mo211971
namespace OMA.Mo211971

open Metric Set Function Filter Topology
open scoped ContDiff NNReal ENNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-332892.lean#L5599
namespace HolomorphicRegularity

open Metric Topology Filter Set MeasureTheory Complex
open scoped ContDiff Real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)}

private def ev (n : ℕ) (i : Fin n) : Fin n → ℂ := Pi.single i 1

private theorem norm_smul_ev (t : ℂ) (i : Fin n) : ‖t • ev n i‖ = ‖t‖ := by
  rw [norm_smul, ev, Pi.norm_single, norm_one, mul_one]

private theorem add_smul_ev_mem_ball {z₀ z : Fin n → ℂ} {R r : ℝ} (hrR : 2 * r ≤ R)
    (hz : z ∈ ball z₀ r) {t : ℂ} (ht : ‖t‖ ≤ r) (i : Fin n) : z + t • ev n i ∈ ball z₀ R := by
  rw [mem_ball] at hz ⊢
  calc dist (z + t • ev n i) z₀ ≤ dist (z + t • ev n i) z + dist z z₀ := dist_triangle _ _ _
    _ = ‖t • ev n i‖ + dist z z₀ := by rw [dist_eq_norm, add_sub_cancel_left]
    _ = ‖t‖ + dist z z₀ := by rw [norm_smul_ev]
    _ < R := by linarith

private theorem differentiableOn_slice (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : Fin n → ℂ} (i : Fin n) {s : Set ℂ} (hs : ∀ t ∈ s, z + t • ev n i ∈ U) :
    DifferentiableOn ℂ (fun t : ℂ => f (z + t • ev n i)) s := by
  intro t ht
  have h1 : DifferentiableAt ℂ f (z + t • ev n i) := hf.differentiableAt (hU.mem_nhds (hs t ht))
  have h2 : DifferentiableAt ℂ (fun t : ℂ => z + t • ev n i) t :=
    (differentiableAt_const z).add (differentiableAt_id.smul_const (ev n i))
  exact (h1.comp t h2).differentiableWithinAt

private theorem deriv_slice (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {z : Fin n → ℂ}
    (hz : z ∈ U) (i : Fin n) :
    deriv (fun t : ℂ => f (z + t • ev n i)) 0 = fderiv ℂ f z (ev n i) := by
  have h1 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • ev n i) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℂ => z + t • ev n i) (ev n i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (ev n i)).const_add z
  exact (h1.comp_hasDerivAt (0 : ℂ) h2).deriv

variable [CompleteSpace E] in
private theorem fderiv_apply_ev_eq_circleIntegral (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z₀ z : Fin n → ℂ} {R r : ℝ} (hr0 : 0 < r) (hRU : ball z₀ R ⊆ U) (hrR : 2 * r ≤ R)
    (hz : z ∈ ball z₀ r) (i : Fin n) :
    fderiv ℂ f z (ev n i) =
      (2 * Real.pi * I)⁻¹ • ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i) := by
  have hmaps : ∀ t ∈ closedBall (0 : ℂ) r, z + t • ev n i ∈ U := fun t ht =>
    hRU (add_smul_ev_mem_ball hrR hz (by simpa [mem_closedBall, dist_zero_right] using ht) i)
  have hzU : z ∈ U := by
    have := hmaps 0 (mem_closedBall_self hr0.le)
    rwa [zero_smul, add_zero] at this
  have key := (differentiableOn_slice hU hf i hmaps).deriv_eq_smul_circleIntegral hr0
  rw [deriv_slice hU hf hzU i] at key
  rw [key, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

variable [CompleteSpace E] in
private theorem continuousOn_fderiv_apply_ev (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (i : Fin n) : ContinuousOn (fun z => fderiv ℂ f z (ev n i)) U := by
  intro z₀ hz₀
  apply ContinuousAt.continuousWithinAt
  obtain ⟨R, hR0, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := R / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrR : 2 * r ≤ R := by rw [hr]; linarith
  have hF : Continuous (fun p : ↥(ball z₀ r) × ℝ => deriv (circleMap 0 r) p.2 •
      ((1 / (circleMap 0 r p.2 - 0) ^ 2) •
        f ((p.1 : Fin n → ℂ) + circleMap 0 r p.2 • ev n i))) := by
    have h1 : Continuous (fun p : ↥(ball z₀ r) × ℝ => deriv (circleMap 0 r) p.2) := by
      simp_rw [deriv_circleMap]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    have h2 : Continuous (fun p : ↥(ball z₀ r) × ℝ => (1 / (circleMap 0 r p.2 - 0) ^ 2)) := by
      refine continuous_const.div
        ((((continuous_circleMap 0 r).comp continuous_snd).sub continuous_const).pow 2)
        (fun p => ?_)
      exact pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr0.ne'))
    have h3 : Continuous (fun p : ↥(ball z₀ r) × ℝ =>
        f ((p.1 : Fin n → ℂ) + circleMap 0 r p.2 • ev n i)) := by
      refine hf.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).add
          (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)) (fun p => ?_)
      refine hRU (add_smul_ev_mem_ball hrR p.1.2 ?_ i)
      rw [norm_circleMap_zero]
      exact le_of_eq (abs_of_pos hr0)
    exact h1.smul (h2.smul h3)
  have hI : Continuous (fun x : ↥(ball z₀ r) => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f ((x : Fin n → ℂ) + ζ • ev n i)) := by
    have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (x : ↥(ball z₀ r)) (θ : ℝ) => deriv (circleMap 0 r) θ •
        ((1 / (circleMap 0 r θ - 0) ^ 2) • f ((x : Fin n → ℂ) + circleMap 0 r θ • ev n i)))
      hF 0 (2 * Real.pi)
    exact this.const_smul _
  have hcont : ContinuousOn (fun z : Fin n → ℂ => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i)) (ball z₀ r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hI
  have heq : EqOn (fun z => fderiv ℂ f z (ev n i)) (fun z : Fin n → ℂ => (2 * Real.pi * I)⁻¹ •
      ∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • f (z + ζ • ev n i)) (ball z₀ r) :=
    fun z hz => fderiv_apply_ev_eq_circleIntegral hU hf hr0 hRU hrR hz i
  exact (hcont.congr heq).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0))

private theorem fderiv_eq_sum (z : Fin n → ℂ) :
    fderiv ℂ f z = ∑ i, ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
      (ContinuousLinearMap.proj i) (fderiv ℂ f z (ev n i)) := by
  ext v
  rw [sum_apply]
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ContinuousLinearMap.smulRight_apply, map_smul, ev]

variable [CompleteSpace E] in

theorem contDiffOn_one_of_differentiableOn_pi (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ 1 f U := by
  have hcont : ContinuousOn (fderiv ℂ f) U := by
    have h : ContinuousOn (fun z => ∑ i, ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
        (ContinuousLinearMap.proj i) (fderiv ℂ f z (ev n i))) U :=
      continuousOn_finsetSum _ fun i _ =>
        (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) E
          (ContinuousLinearMap.proj i)).continuous.comp_continuousOn
          (continuousOn_fderiv_apply_ev hU hf i)
    exact h.congr fun z _ => fderiv_eq_sum z
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨hf, fun h => absurd h (by simp), contDiffOn_zero.mpr hcont⟩

variable [CompleteSpace E] in
private theorem differentiableOn_fderiv_apply (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (v : Fin n → ℂ) : DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  intro z₀ hz₀
  have hC1 : ContDiffOn ℂ 1 f U := contDiffOn_one_of_differentiableOn_pi hU hf
  have hDc : ContinuousOn (fun z => fderiv ℂ f z) U :=
    hC1.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ > 0, closedBall z₀ ρ ⊆ U :=
    nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
  set r : ℝ := ρ / 3 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set R : ℝ := r / (‖v‖ + 1) with hR
  have hv0 : 0 < ‖v‖ + 1 := by positivity
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRv : R * ‖v‖ ≤ r := by
    rw [hR, div_mul_eq_mul_div, div_le_iff₀ hv0]; nlinarith [norm_nonneg v]
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn (hDc.mono hρU)
  have hmem : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R → z + w • v ∈ closedBall z₀ ρ := by
    intro z hz w hw
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z + w • v - z₀‖ = ‖(z - z₀) + w • v‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖w • v‖ := norm_add_le _ _
      _ ≤ r + 2 * R * ‖v‖ := by rw [norm_smul]; gcongr
      _ ≤ r + 2 * r := by nlinarith
      _ = ρ := by rw [hr]; ring
  have hmemU : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R → z + w • v ∈ U :=
    fun z hz w hw => hρU (hmem z hz w hw)
  have hdiffAt : ∀ z ∈ ball z₀ r, ∀ w : ℂ, ‖w‖ ≤ 2 * R →
      HasFDerivAt f (fderiv ℂ f (z + w • v)) (z + w • v) :=
    fun z hz w hw => (hf.differentiableAt (hU.mem_nhds (hmemU z hz w hw))).hasFDerivAt
  have hslice : ∀ z ∈ ball z₀ r, fderiv ℂ f z v = (2 * π * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, R), (1 / (w - 0)) ^ 1 • (w - 0)⁻¹ • f (z + w • v) := by
    intro z hz
    set φ : ℂ → E := fun w => f (z + w • v) with hφ
    have hline : ∀ w : ℂ, HasDerivAt (fun w : ℂ => z + w • v) v w := fun w => by
      simpa using ((hasDerivAt_id w).smul_const v).const_add z
    have hφd : DifferentiableOn ℂ φ (closedBall (0 : ℂ) R) := by
      intro w hw
      have hw' : ‖w‖ ≤ 2 * R := by rw [mem_closedBall, dist_zero_right] at hw; linarith
      exact ((hdiffAt z hz w hw').comp_hasDerivAt w
        (hline w)).differentiableAt.differentiableWithinAt
    have hps := hφd.hasFPowerSeriesOnBall (R := ⟨R, hR0.le⟩) (by exact_mod_cast hR0)
    have h1 : deriv φ 0 = cauchyPowerSeries φ 0 R 1 (fun _ => 1) := hps.hasFPowerSeriesAt.deriv
    have h2 : deriv φ 0 = fderiv ℂ f z v := by
      have h0 : HasFDerivAt f (fderiv ℂ f (z + (0 : ℂ) • v)) (z + (0 : ℂ) • v) :=
        hdiffAt z hz 0 (by rw [norm_zero]; positivity)
      have := (h0.comp_hasDerivAt (0 : ℂ) (hline 0)).deriv
      simp only [zero_smul, add_zero] at this
      exact this
    rw [← h2, h1, cauchyPowerSeries_apply]
  set K : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ *
    ((1 / (circleMap 0 R θ - 0)) ^ 1 * (circleMap 0 R θ - 0)⁻¹) with hK
  set F : (Fin n → ℂ) → ℝ → E := fun z θ => K θ • f (z + circleMap 0 R θ • v) with hF
  set F' : (Fin n → ℂ) → ℝ → ((Fin n → ℂ) →L[ℂ] E) :=
    fun z θ => K θ • fderiv ℂ f (z + circleMap 0 R θ • v) with hF'
  have hne : ∀ θ : ℝ, circleMap 0 R θ - 0 ≠ 0 := fun θ => by
    rw [sub_zero]; exact circleMap_ne_center hR0.ne'
  have hKc : Continuous K := by
    rw [hK]
    have hd : Continuous fun θ : ℝ => deriv (circleMap 0 R) θ := by
      have : (fun θ : ℝ => deriv (circleMap 0 R) θ) = fun θ => circleMap 0 R θ * Complex.I :=
        funext (deriv_circleMap 0 R)
      rw [this]; exact (continuous_circleMap 0 R).mul continuous_const
    exact hd.mul
      (((continuous_const.div ((continuous_circleMap 0 R).sub continuous_const) hne).pow 1).mul
        (((continuous_circleMap 0 R).sub continuous_const).inv₀ hne))
  have hKn : ∀ θ, ‖K θ‖ = R⁻¹ := by
    intro θ
    rw [hK]
    simp only [norm_mul, deriv_circleMap, Complex.norm_I, mul_one, sub_zero, norm_pow, norm_div,
      norm_one, norm_inv, norm_circleMap_zero, abs_of_pos hR0]
    field_simp
  have hcR : ∀ θ : ℝ, ‖circleMap 0 R θ‖ ≤ 2 * R := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hR0]; linarith
  have hcirc : ∀ z, (∮ w in C(0, R), (1 / (w - 0)) ^ 1 • (w - 0)⁻¹ • f (z + w • v)) =
      ∫ θ in Ioc 0 (2 * π), F z θ := by
    intro z
    rw [circleIntegral, intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    simp only [hF, hK, smul_smul]
  have hFc : ∀ z ∈ ball z₀ r, Continuous (F z) := by
    intro z hz
    rw [hF]
    refine hKc.smul ?_
    exact hf.continuousOn.comp_continuous
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      fun θ => hmemU z hz _ (hcR θ)
  have hF'c : Continuous (F' z₀) := by
    rw [hF']
    refine hKc.smul ?_
    exact hDc.comp_continuous
      (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      fun θ => hmemU z₀ (mem_ball_self hr0) _ (hcR θ)
  have hG : HasFDerivAt (fun z => ∫ θ in Ioc 0 (2 * π), F z θ)
      (∫ θ in Ioc 0 (2 * π), F' z₀ θ) z₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict (Ioc 0 (2 * π))) (s := ball z₀ r)
      (bound := fun _ => R⁻¹ * M) (ball_mem_nhds z₀ hr0) ?_ ?_ ?_ ?_ ?_ ?_
    · exact eventually_of_mem (ball_mem_nhds z₀ hr0) fun z hz =>
        (hFc z hz).aestronglyMeasurable
    · exact (hFc z₀ (mem_ball_self hr0)).integrableOn_Ioc
    · exact hF'c.aestronglyMeasurable
    · refine ae_of_all _ fun θ z hz => ?_
      rw [hF', norm_smul, hKn θ]
      exact mul_le_mul_of_nonneg_left (hM _ (hmem z hz _ (hcR θ))) (by positivity)
    · exact continuous_const.integrableOn_Ioc
    · refine ae_of_all _ fun θ z hz => ?_
      have h1 := hdiffAt z hz (circleMap 0 R θ) (hcR θ)
      have h2 : HasFDerivAt (fun z : Fin n → ℂ => f (z + circleMap 0 R θ • v))
          (fderiv ℂ f (z + circleMap 0 R θ • v)) z := by
        have := h1.comp z ((hasFDerivAt_id z).add_const (circleMap 0 R θ • v))
        rwa [ContinuousLinearMap.comp_id] at this
      have h3 := h2.const_smul (K θ)
      simp only [hF, hF']
      exact h3
  have hev : ∀ᶠ z in 𝓝 z₀,
      fderiv ℂ f z v = (2 * π * Complex.I : ℂ)⁻¹ • ∫ θ in Ioc 0 (2 * π), F z θ :=
    eventually_of_mem (ball_mem_nhds z₀ hr0) fun z hz => by rw [hslice z hz, hcirc]
  exact ((hG.differentiableAt.const_smul ((2 * π * Complex.I : ℂ)⁻¹)).congr_of_eventuallyEq
    hev).differentiableWithinAt

variable [CompleteSpace E] in
private theorem differentiableOn_fderiv (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z) U := by
  classical
  set Φ := ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := E) (Fin n) with hΦ
  have hcomp : (fun z => fderiv ℂ f z) =
      fun z => Φ.symm (fun i => fderiv ℂ f z (Pi.single i 1)) := by
    funext z
    apply Φ.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    rfl
  rw [hcomp]
  exact Φ.symm.differentiable.comp_differentiableOn
    (differentiableOn_pi.2 fun i => differentiableOn_fderiv_apply hU hf _)

variable [CompleteSpace E] in

theorem contDiffOn_infty_of_differentiableOn_pi (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := by
  suffices h : ∀ (m : ℕ) (E' : Type _) [NormedAddCommGroup E'] [NormedSpace ℂ E']
      [CompleteSpace E'] (g : (Fin n → ℂ) → E'), DifferentiableOn ℂ g U → ContDiffOn ℂ m g U by
    exact contDiffOn_infty.2 fun m => h m E f hf
  intro m
  induction m with
  | zero =>
    intro E' _ _ _ g hg
    exact contDiffOn_zero.2 hg.continuousOn
  | succ m ih =>
    intro E' _ _ _ g hg
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨hg, by simp, ih _ (fun y => fderiv ℂ g y) (differentiableOn_fderiv hU hg)⟩

end HolomorphicRegularity

private lemma holomorphic_contDiffOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hU : IsOpen (e.symm ⁻¹' s) := hs.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' s) :=
    hf.comp e.symm.differentiableOn fun _ hz => hz
  have h := (HolomorphicRegularity.contDiffOn_infty_of_differentiableOn_pi hU hg).comp_continuousLinearMap
    (e : E →L[ℂ] _)
  have hfun : (f ∘ e.symm) ∘ (e : E →L[ℂ] _) = f := by
    funext z; simp
  have hset : (e : E →L[ℂ] _) ⁻¹' (e.symm ⁻¹' s) = s := by
    ext z; simp
  rwa [hfun, hset] at h

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/SeveralVariables/Analytic.lean#L90

section AnalyticRegularity

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
private theorem norm_fderiv_le_of_forall_mem_closedBall_norm_le {g : E → F} {x : E} {r M : ℝ}
    (hr : 0 < r) (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℂ g y)
    (hM : ∀ y ∈ closedBall x r, ‖g y‖ ≤ M) :
    ‖fderiv ℂ g x‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R := r / ‖v‖ with hR
  have hR0 : 0 < R := div_pos hr hv'
  have hmem : ∀ t ∈ closedBall (0 : ℂ) R, x + t • v ∈ closedBall x r := by
    intro t ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
      _ = r := by rw [hR]; field_simp
  have hhd : ∀ t ∈ closedBall (0 : ℂ) R,
      HasDerivAt (fun t : ℂ => g (x + t • v)) (fderiv ℂ g (x + t • v) v) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hd _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hl
  have hdc : DiffContOnCl ℂ (fun t : ℂ => g (x + t • v)) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR0.ne']
    exact fun t ht => (hhd t ht).differentiableAt.differentiableWithinAt
  have hb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc
    (fun t ht => hM _ (hmem t (sphere_subset_closedBall ht)))
  rw [(hhd 0 (mem_closedBall_self hR0.le)).deriv, zero_smul, add_zero] at hb
  calc ‖fderiv ℂ g x v‖ ≤ M / R := hb
    _ = M / r * ‖v‖ := by rw [hR]; field_simp
variable [FiniteDimensional ℂ E] [CompleteSpace F] {f : E → F} {s : Set E}
private theorem iteratedFDeriv_comp_add_continuousLinearMap {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E} (hx : x ∈ s)
    (A : G →L[ℂ] E) (k : ℕ) :
    iteratedFDeriv ℂ k (fun z => f (x + A z)) 0 =
      (iteratedFDeriv ℂ k f x).compContinuousLinearMap fun _ => A := by
  set s' : Set E := (fun z => x + z) ⁻¹' s with hs'def
  have hs' : IsOpen s' := hs.preimage (continuous_const.add continuous_id)
  have h0 : (0 : E) ∈ s' := by simpa [hs'def] using hx
  have hh : ContDiffOn ℂ ∞ (fun z => f (x + z)) s' :=
    (holomorphic_contDiffOn hs hf).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hz => hz
  have hA : IsOpen (A ⁻¹' s') := hs'.preimage A.continuous
  have hA0 : A 0 ∈ s' := by simpa using h0
  have key := A.iteratedFDerivWithin_comp_right hh hs'.uniqueDiffOn hA.uniqueDiffOn hA0
    (i := k) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hA (by simpa using h0),
    iteratedFDerivWithin_of_isOpen k hs' hA0, map_zero, iteratedFDeriv_comp_add_left,
    add_zero] at key
  exact key
private theorem iteratedDeriv_comp_line (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E}
    (hx : x ∈ s) (y : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • y)) 0 = iteratedFDeriv ℂ k f x fun _ => y := by
  have h := iteratedFDeriv_comp_add_continuousLinearMap hs hf hx
    ((ContinuousLinearMap.id ℂ ℂ).smulRight y) k
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h
  rw [iteratedDeriv_eq_iteratedFDeriv, h]
  simp

private theorem norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : E} {R M : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s)
    (hM : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ ≤ M * (k / R) ^ k := by
  have hcd := holomorphic_contDiffOn hs hf
  have hdiff : ∀ m : ℕ, ∀ y ∈ s, DifferentiableAt ℂ (iteratedFDeriv ℂ m f) y := fun m y hy =>
    (hcd.contDiffAt (hs.mem_nhds hy)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top m)
  induction k generalizing x R M with
  | zero => simpa using hM x (mem_closedBall_self hR.le)
  | succ k ih =>
    rw [← norm_fderiv_iteratedFDeriv]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := norm_fderiv_le_of_forall_mem_closedBall_norm_le hR
        (fun y hy => hdiff 0 y (hsub hy)) (fun y hy => by simpa using hM y hy)
      simpa [div_eq_mul_inv] using h
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hkne : (k : ℝ) ≠ 0 := hk'.ne'
    have hRne : R ≠ 0 := hR.ne'
    set r := R / (k + 1) with hr
    have hr0 : 0 < r := by positivity
    have hrR : r < R := div_lt_self hR (by linarith)
    have hbound : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℂ k f y‖ ≤ M * ((k + 1) / R) ^ k := by
      intro y hy
      rw [mem_closedBall] at hy
      have hsub' : closedBall y (R - r) ⊆ closedBall x R :=
        closedBall_subset_closedBall' (by linarith)
      have h := ih (sub_pos.2 hrR) (hsub'.trans hsub) (fun z hz => hM z (hsub' hz))
      have he : (k : ℝ) / (R - r) = (k + 1) / R := by
        rw [div_eq_div_iff (sub_pos.2 hrR).ne' hR.ne', hr]
        field_simp
        ring
      rwa [he] at h
    have h := norm_fderiv_le_of_forall_mem_closedBall_norm_le hr0
      (fun y hy => hdiff k y (hsub (closedBall_subset_closedBall hrR.le hy))) hbound
    calc ‖fderiv ℂ (iteratedFDeriv ℂ k f) x‖ ≤ M * ((k + 1) / R) ^ k / r := h
      _ = M * (((k : ℝ) + 1) / R) ^ (k + 1) := by rw [hr, pow_succ]; field_simp
      _ = M * (((k + 1 : ℕ) : ℝ) / R) ^ (k + 1) := by push_cast; rfl

private theorem norm_iteratedFDeriv_div_factorial_le (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x : E} {R M : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s)
    (hM : ∀ y ∈ closedBall x R, ‖f y‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k f x‖ / k ! ≤ M * (Real.exp 1 / R) ^ k := by
  have h1 := norm_iteratedFDeriv_le_of_forall_mem_closedBall_norm_le hs hf hR hsub hM k
  have h2 : (k : ℝ) ^ k / k ! ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hR.le))
  calc ‖iteratedFDeriv ℂ k f x‖ / k ! ≤ M * (k / R) ^ k / k ! := by gcongr
    _ = M * ((k : ℝ) ^ k / k !) / R ^ k := by rw [div_pow]; ring
    _ ≤ M * Real.exp 1 ^ k / R ^ k := by gcongr
    _ = M * (Real.exp 1 / R) ^ k := by rw [div_pow]; ring

private theorem hasFPowerSeriesOnBall_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {x : E} {R : ℝ} (hR : 0 < R) (hsub : closedBall x R ⊆ s) :
    HasFPowerSeriesOnBall f (fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x) x
      (ENNReal.ofReal (R / Real.exp 1)) := by
  set p : FormalMultilinearSeries ℂ E F := fun k => (k ! : ℂ)⁻¹ • iteratedFDeriv ℂ k f x
    with hp
  have hdiffAt : ∀ y ∈ closedBall x R, DifferentiableAt ℂ f y :=
    fun y hy => (hf y (hsub hy)).differentiableAt (hs.mem_nhds (hsub hy))
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨M, hM⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
    fun y hy => (hdiffAt y hy).continuousAt.continuousWithinAt
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
  have hρ0 : 0 < R / Real.exp 1 := div_pos hR he0
  have hρ : ((R / Real.exp 1).toNNReal : ℝ) = R / Real.exp 1 := Real.coe_toNNReal _ hρ0.le
  have hrad : ENNReal.ofReal (R / Real.exp 1) ≤ p.radius := by
    refine p.le_radius_of_bound M fun k => ?_
    rw [hρ, hp, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    calc ‖iteratedFDeriv ℂ k f x‖ / k ! * (R / Real.exp 1) ^ k
        ≤ M * (Real.exp 1 / R) ^ k * (R / Real.exp 1) ^ k := by
          gcongr; exact norm_iteratedFDeriv_div_factorial_le hs hf hR hsub hM k
      _ = M := by
          rw [mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm (Real.exp 1) R,
            div_self (mul_pos hR he0).ne', one_pow, mul_one]
  refine ⟨hrad, ENNReal.ofReal_pos.2 hρ0, fun {y} hy => ?_⟩
  rw [mem_eball, edist_zero_right, ← ofReal_norm,
    ENNReal.ofReal_lt_ofReal_iff hρ0] at hy
  have hy2 : 2 * ‖y‖ ≤ R := by
    have : R / Real.exp 1 ≤ R / 2 := div_le_div_of_nonneg_left hR.le two_pos he2.le
    linarith
  have hgd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • y)) (closedBall 0 ((2 : ℝ≥0) : ℝ)) := by
    intro t ht
    rw [mem_closedBall, dist_zero_right, NNReal.coe_ofNat] at ht
    have hmem : x + t • y ∈ closedBall x R := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      nlinarith [norm_nonneg y]
    exact ((hdiffAt _ hmem).comp t (by fun_prop)).differentiableWithinAt
  have hsum := (hgd.hasFPowerSeriesOnBall two_pos).hasSum_iteratedFDeriv
    (y := (1 : ℂ)) (by simp [mem_eball, edist_zero_right])
  have hx : x ∈ s := hsub (mem_closedBall_self hR.le)
  simp only [zero_add, one_smul] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_comp_line hs hf hx y k]
  simp [hp]
private theorem analyticAt_of_differentiableOn_of_mem_nhds (hf : DifferentiableOn ℂ f s) {x : E}
    (hs : s ∈ 𝓝 x) : AnalyticAt ℂ f x := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨_, _, hasFPowerSeriesOnBall_of_differentiableOn isOpen_ball (hf.mono hball)
    (half_pos hR) (closedBall_subset_ball (half_lt_self hR))⟩
private theorem analyticAt_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {x : E}
    (hx : x ∈ s) : AnalyticAt ℂ f x :=
  analyticAt_of_differentiableOn_of_mem_nhds hf (hs.mem_nhds hx)
private theorem analyticOnNhd_of_differentiableOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    AnalyticOnNhd ℂ f s :=
  fun _ hx => analyticAt_of_differentiableOn hs hf hx
private theorem contDiffOn_of_differentiableOn_of_isOpen (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {n : WithTop ℕ∞} : ContDiffOn ℂ n f s :=
  (analyticOnNhd_of_differentiableOn hs hf).contDiffOn hs.uniqueDiffOn

end AnalyticRegularity

-- Source: https://github.com/facebookresearch/atlas-lean/blob/HEAD/MathlibExt/Analysis/Complex/SeveralVariables/LocallyUniformLimit.lean#L65

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {ι : Type*} {φ : Filter ι} {G : ι → E → F} {f : E → F} {U : Set E}
omit [FiniteDimensional ℂ E] [CompleteSpace F] in
private theorem norm_fderiv_le_of_mem_closedBall {g : E → F} {x w : E} {r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g U) (hU : IsOpen U) (hxU : closedBall x (2 * r) ⊆ U)
    (hw : w ∈ closedBall x r) (hM : ∀ y ∈ closedBall x (2 * r), ‖g y‖ ≤ M) :
    ‖fderiv ℂ g w‖ ≤ M / r := by
  have hsub : closedBall w r ⊆ closedBall x (2 * r) := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall] at hw
    linarith
  exact norm_fderiv_le_of_forall_mem_closedBall_norm_le hr
    (fun y hy => (hg _ (hxU (hsub hy))).differentiableAt (hU.mem_nhds (hxU (hsub hy))))
    (fun y hy => hM y (hsub hy))

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
private theorem uniformCauchySeqOn_fderiv (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U)
    {x : E} {r : ℝ} (hr : 0 < r) (hxU : closedBall x (2 * r) ⊆ U)
    (hconv : TendstoUniformlyOn G f φ (closedBall x (2 * r))) :
    UniformCauchySeqOn (fun i => fderiv ℂ (G i)) φ (closedBall x r) := by
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := mem_uniformity_dist.1 hu
  have hc := hconv.uniformCauchySeqOn
  have hε' : 0 < ε * r / 2 := by positivity
  filter_upwards [hc _ (dist_mem_uniformity hε'), hG.prod_inl φ, hG.prod_inr φ] with p hp hp1 hp2
    w hw
  apply hεu
  rw [dist_eq_norm, ← fderiv_sub ((hp1 w (hxU (closedBall_subset_closedBall
      (by linarith) hw))).differentiableAt (hU.mem_nhds (hxU (closedBall_subset_closedBall
      (by linarith) hw))))
    ((hp2 w (hxU (closedBall_subset_closedBall (by linarith) hw))).differentiableAt
      (hU.mem_nhds (hxU (closedBall_subset_closedBall (by linarith) hw))))]
  have hb := norm_fderiv_le_of_mem_closedBall (g := G p.1 - G p.2) hr
    (hp1.sub hp2) hU hxU hw (M := ε * r / 2) fun y hy => by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (hp y hy).le
  calc ‖fderiv ℂ (G p.1 - G p.2) w‖ ≤ ε * r / 2 / r := hb
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε
private noncomputable def limFDeriv (φ : Filter ι) (G : ι → E → F) (w : E) : E →L[ℂ] F :=
  limUnder φ fun i => fderiv ℂ (G i) w
private theorem exists_ball_tendstoUniformlyOn_fderiv [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧
      TendstoUniformlyOn (fun i => fderiv ℂ (G i)) (limFDeriv φ G) φ (ball x r) ∧
      ∀ w ∈ ball x r, HasFDerivAt f (limFDeriv φ G w) w := by
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x hx
  set r := R / 3
  have hr : 0 < r := by positivity
  have hr2 : 2 * r < R := by simp only [r]; linarith
  have hxU : closedBall x (2 * r) ⊆ U := (closedBall_subset_ball hr2).trans hRU
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have hunif : TendstoUniformlyOn G f φ (closedBall x (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hconv _ hxU (isCompact_closedBall _ _)
  have hcauchy := uniformCauchySeqOn_fderiv hG hU hr hxU hunif
  have hlim : ∀ w ∈ closedBall x r,
      Tendsto (fun i => fderiv ℂ (G i) w) φ (𝓝 (limFDeriv φ G w)) := fun w hw =>
    tendsto_nhds_limUnder (CompleteSpace.complete (hcauchy.cauchy_map hw))
  have hder : TendstoUniformlyOn (fun i => fderiv ℂ (G i)) (limFDeriv φ G) φ (closedBall x r) :=
    hcauchy.tendstoUniformlyOn_of_tendsto hlim
  have hballU : ball x r ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hxU)
  refine ⟨r, hr, hballU, hder.mono ball_subset_closedBall, fun w hw => ?_⟩
  have hwball : ball x r ∈ 𝓝 w := isOpen_ball.mem_nhds hw
  have hder' := tendstoUniformlyOn_iff_tendstoUniformlyOnFilter.1
    (hder.mono ball_subset_closedBall)
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := G)
    (hder'.mono_right (le_principal_iff.2 hwball)) ?_ ?_
  · filter_upwards [hG.prod_mk hwball] with q hq
    exact ((hq.1 q.2 (hballU hq.2)).differentiableAt (hU.mem_nhds (hballU hq.2))).hasFDerivAt
  · filter_upwards [hwball] with y hy
    exact hunif.tendsto_at (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))

private theorem differentiableOn_of_tendstoLocallyUniformlyOn [NeBot φ]
    (hconv : TendstoLocallyUniformlyOn G f φ U) (hG : ∀ᶠ i in φ, DifferentiableOn ℂ (G i) U)
    (hU : IsOpen U) : DifferentiableOn ℂ f U := fun x hx => by
  obtain ⟨r, hr, -, -, hd⟩ := exists_ball_tendstoUniformlyOn_fderiv hconv hG hU hx
  exact (hd x (mem_ball_self hr)).differentiableAt.differentiableWithinAt

end Limits

private structure Auto where
  equiv : E ≃ E
  diff : Differentiable ℂ equiv
  diff_symm : Differentiable ℂ equiv.symm

private def Auto.identity : Auto := ⟨Equiv.refl E, differentiable_id, differentiable_id⟩

private def Auto.symm (a : Auto) : Auto := ⟨a.equiv.symm, a.diff_symm, a.diff⟩

private def Auto.comp (a b : Auto) : Auto :=
  ⟨b.equiv.trans a.equiv, a.diff.comp b.diff, b.diff_symm.comp a.diff_symm⟩

private def Auto.homeo (a : Auto) : E ≃ₜ E :=
  ⟨a.equiv, a.diff.continuous, a.diff_symm.continuous⟩

private def Approx (f : E → E) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ a : Auto,
    ∀ x ∈ K, dist (a.equiv x) (f x) < ε

private lemma Auto.approx (a : Auto) : Approx a.equiv := by
  intro K hK ε hε
  exact ⟨a, fun x hx => by simpa using hε⟩

private theorem Approx.comp {f g : E → E} (hf : Approx f) (hg : Approx g)
    (hfc : Continuous f) (hgc : Continuous g) : Approx (f ∘ g) := by
  intro K hK ε hε
  let T := cthickening 1 (g '' K)
  have hT : IsCompact T := (hK.image hgc).cthickening
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hT.uniformContinuousOn_of_continuous hfc.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨b, hb⟩ := hg K hK (min δ 1) (lt_min hδ one_pos)
  obtain ⟨a, ha⟩ := hf T hT (ε / 2) (half_pos hε)
  refine ⟨a.comp b, fun x hx => ?_⟩
  have hxT : g x ∈ T := self_subset_cthickening _ (mem_image_of_mem _ hx)
  have hbT : b.equiv x ∈ T :=
    mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hx) ((hb x hx).le.trans (min_le_right _ _))
  change dist (a.equiv (b.equiv x)) (f (g x)) < ε
  exact (dist_triangle _ (f (b.equiv x)) _).trans_lt (by
    linarith [ha _ hbT, huc (b.equiv x) hbT (g x) hxT ((hb x hx).trans_le (min_le_left _ _))])

private theorem Approx.of_uniformLimit {f : E → E} {seq : ℕ → E → E}
    (hs : ∀ n, Approx (seq n))
    (hlim : ∀ K : Set E, IsCompact K → TendstoUniformlyOn seq f atTop K) : Approx f := by
  intro K hK ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hlim K hK) (ε / 2) (half_pos hε))
  obtain ⟨a, ha⟩ := hs n K hK (ε / 2) (half_pos hε)
  refine ⟨a, fun x hx => (dist_triangle _ (seq n x) _).trans_lt ?_⟩
  have hw := hn n le_rfl x hx
  rw [dist_comm] at hw
  linarith [ha x hx]

private def Regular (f : E → E) : Prop :=
  ∀ x, ∃ l : E ≃L[ℂ] E, HasFDerivAt f (l : E →L[ℂ] E) x

private lemma Regular.diff {f : E → E} (hf : Regular f) : Differentiable ℂ f :=
  fun x => (hf x).choose_spec.differentiableAt

private lemma Regular.comp {f g : E → E} (hf : Regular f) (hg : Regular g) : Regular (f ∘ g) := by
  intro x
  obtain ⟨a, ha⟩ := hf (g x)
  obtain ⟨b, hb⟩ := hg x
  exact ⟨b.trans a, ha.comp x hb⟩

private theorem Regular.strict {f : E → E} (hf : Regular f) (x : E) :
    ∃ l : E ≃L[ℂ] E, HasStrictFDerivAt f (l : E →L[ℂ] E) x := by
  obtain ⟨l, hl⟩ := hf x
  have hc : ContDiffOn ℂ 1 f univ :=
    contDiffOn_of_differentiableOn_of_isOpen isOpen_univ hf.diff.differentiableOn
  exact ⟨l, hl.fderiv ▸ (contDiffOn_univ.mp hc).contDiffAt.hasStrictFDerivAt one_ne_zero⟩

private theorem Regular.openEmbedding {f : E → E} (hf : Regular f) (hi : Injective f) :
    IsOpenEmbedding f :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap hf.diff.continuous hi
    (isOpenMap_of_hasStrictFDerivAt_equiv fun x => (hf.strict x).choose_spec)

private theorem Regular.inverse {f : E → E} (hf : Regular f) (hi : Injective f) :
    ∃ g : E → E, ContDiffOn ℂ ⊤ g (range f) ∧ LeftInverse g f := by
  let g := invFun f
  have hl : LeftInverse g f := leftInverse_invFun hi
  refine ⟨g, contDiffOn_of_differentiableOn_of_isOpen (hf.openEmbedding hi).isOpen_range ?_, hl⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨l, h⟩ := hf.strict x
  exact (h.to_local_left_inverse (Eventually.of_forall hl)).differentiableAt.differentiableWithinAt

private def Good (f : Map) : Prop := Injective f ∧ Regular f ∧ Approx f

private theorem good_id : Good (ContinuousMap.id E) :=
  ⟨injective_id, fun x => ⟨ContinuousLinearEquiv.refl ℂ E, hasFDerivAt_id x⟩, Auto.identity.approx⟩

private theorem good_comp (f g : Map) (hf : Good f) (hg : Good g) : Good (f.comp g) :=
  ⟨hf.1.comp hg.1, hf.2.1.comp hg.2.1, hf.2.2.comp hg.2.2 f.continuous g.continuous⟩

private theorem near_id {f : E → E} (hf : Differentiable ℂ f) {R : ℝ}
    (hclose : ∀ x ∈ closedBall 0 (R + 1), dist (f x) x ≤ 1 / 4) :
    InjOn f (closedBall 0 R) ∧
      ∀ x ∈ closedBall 0 R, ∃ l : E ≃L[ℂ] E, HasFDerivAt f (l : E →L[ℂ] E) x := by
  let g : E → E := fun x => f x - x
  have hg : Differentiable ℂ g := hf.sub differentiable_id
  have hnorm (x : E) (hx : x ∈ closedBall 0 R) : ‖fderiv ℂ g x‖ ≤ 1 / 4 := by
    have hsub : closedBall x 1 ⊆ closedBall 0 (R + 1) :=
      closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hx])
    simpa only [div_one] using norm_fderiv_le_of_forall_mem_closedBall_norm_le one_pos
      (fun z _ => hg z) (fun z hz => by simpa [g, dist_eq_norm] using hclose z (hsub hz))
  constructor
  · intro x hx y hy he
    have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg z) hnorm hx hy
    have heq : g y - g x = -(y - x) := by dsimp [g]; rw [he]; abel
    rw [heq, norm_neg] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x)]) : y - x = 0) |>.symm
  · intro x hx
    have hdiff : fderiv ℂ g x = fderiv ℂ f x - ContinuousLinearMap.id ℂ E :=
      ((hf x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
    have hlin : Injective (fderiv ℂ f x).toLinearMap := by
      apply (injective_iff_map_eq_zero _).2
      intro v hv
      change fderiv ℂ f x v = 0 at hv
      have h := (fderiv ℂ g x).le_opNorm v
      have hap : fderiv ℂ g x v = -v := by simp [hdiff, hv]
      rw [hap, norm_neg] at h
      exact norm_eq_zero.mp (by
        linarith [mul_le_mul_of_nonneg_right (hnorm x hx) (norm_nonneg v), norm_nonneg v])
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hlin).toContinuousLinearEquiv, (hf x).hasFDerivAt⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-332892.lean#L2383
private theorem exists_perturbation_bound_for_compact_subset_image_ball {f : E → E}
    {c : E} {r : ℝ} {K : Set E}
    (hf : ContinuousOn f (closedBall c r)) (hinj : InjOn f (closedBall c r))
    (hK : IsCompact K) (hsub : K ⊆ f '' ball c r) :
    ∃ ε > (0 : ℝ), ∀ g : E → E, Continuous g → IsOpenMap g →
      (∀ z ∈ closedBall c r, dist (g z) (f z) < ε) → K ⊆ g '' ball c r := by
  let T := K ×ˢ (f '' sphere c r)
  have hT : IsCompact T := hK.prod ((isCompact_sphere _ _).image_of_continuousOn (hf.mono sphere_subset_closedBall))
  have hsep (p : E × E) (hp : p ∈ T) : p.1 ≠ p.2 := by
    obtain ⟨x, hx, ex⟩ := hsub hp.1
    obtain ⟨y, hy, ey⟩ := hp.2
    intro heq
    have hxy := hinj (ball_subset_closedBall hx) (sphere_subset_closedBall hy) (ex.trans (heq.trans ey.symm))
    exact (mem_ball.mp hx).ne ((congrArg (dist · c) hxy).trans (mem_sphere.mp hy))
  have hdist : ∃ d > (0 : ℝ), ∀ p ∈ T, d ≤ dist p.1 p.2 := by
    by_cases hne : T.Nonempty
    · obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn hne (continuous_fst.dist continuous_snd).continuousOn
      exact ⟨dist p.1 p.2, dist_pos.mpr (hsep p hp), hmin⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨d, hd, hdist⟩ := hdist
  let ε := d / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, fun g hg hgo hclose y hy => ?_⟩
  let U := g '' ball c r
  have hU : IsOpen U := hgo _ isOpen_ball
  have hcl : closure U ⊆ g '' closedBall c r :=
    closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall _ _).image hg).isClosed
  have hcover : ball y ε ⊆ U ∪ (closure U)ᶜ := by
    intro w hw
    by_cases hwu : w ∈ U
    · exact Or.inl hwu
    · right
      intro hwcl
      obtain ⟨z, hz, rfl⟩ := hcl hwcl
      have hzr : z ∈ sphere c r := mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hz)
          (le_of_not_gt fun hzt => hwu (mem_image_of_mem _ (mem_ball.mpr hzt))))
      have h := hdist (y, f z) ⟨hy, mem_image_of_mem _ hzr⟩
      have ht := dist_triangle y (g z) (f z)
      have hw' := mem_ball.mp hw
      rw [dist_comm (g z) y] at hw'
      dsimp [ε] at *
      linarith [hclose z hz]
  obtain ⟨x, hx, rfl⟩ := hsub hy
  have hsmall : ball (f x) ε ⊆ U :=
    (convex_ball _ _).isPreconnected.subset_left_of_subset_union hU
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcover
      ⟨g x, hclose x (ball_subset_closedBall hx), mem_image_of_mem _ hx⟩
  exact hsmall (mem_ball_self hε)

private theorem inverse_stability {f : E → E} {c : E} {r : ℝ} {K : Set E}
    (hf : ContinuousOn f (closedBall c r)) (hi : InjOn f (closedBall c r))
    (hK : IsCompact K) (hKr : K ⊆ ball c r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : Auto, (∀ z ∈ closedBall c r, dist (a.equiv z) (f z) < δ) →
      ∀ x ∈ K, dist (a.equiv.symm (f x)) x < ε := by
  let B := closedBall c r
  have hKB : K ⊆ B := hKr.trans ball_subset_closedBall
  obtain ⟨η, hη, hηspec⟩ := exists_perturbation_bound_for_compact_subset_image_ball hf hi
    (hK.image_of_continuousOn (hf.mono hKB)) (image_mono hKr)
  let D := (B ×ˢ K) ∩ {p : E × E | ε ≤ dist p.1 p.2}
  have hD : IsCompact D := ((isCompact_closedBall _ _).prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hs : ∃ t > (0 : ℝ), ∀ p ∈ D, t ≤ dist (f p.1) (f p.2) := by
    by_cases hne : D.Nonempty
    · have hcont : ContinuousOn (fun p : E × E => dist (f p.1) (f p.2)) D := by
        simpa [dist_eq_norm, Function.comp_def] using
          ((hf.comp (s := D) continuous_fst.continuousOn (fun p hp => hp.1.1)).sub
            (hf.comp (s := D) continuous_snd.continuousOn (fun p hp => hKB hp.1.2))).norm
      obtain ⟨p, hp, hmin⟩ := hD.exists_isMinOn hne hcont
      refine ⟨_, dist_pos.mpr ?_, hmin⟩
      intro he
      have h := hp.2
      change ε ≤ dist p.1 p.2 at h
      rw [hi hp.1.1 (hKB hp.1.2) he, dist_self] at h
      exact hε.not_ge h
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨t, ht, hts⟩ := hs
  refine ⟨min η t, lt_min hη ht, fun a ha x hx => ?_⟩
  have hcover := hηspec a.equiv a.diff.continuous a.homeo.isOpenMap
    (fun z hz => (ha z hz).trans_le (min_le_left _ _)) (mem_image_of_mem f hx)
  obtain ⟨y, hy, he⟩ := hcover
  have hey : a.equiv.symm (f x) = y := by rw [← he, a.equiv.symm_apply_apply]
  rw [hey]
  by_contra! hbad
  have hyB := ball_subset_closedBall hy
  have h := hts (y, x) ⟨⟨hyB, hx⟩, hbad⟩
  have hsmall := (ha y hyB).trans_le (min_le_right _ _)
  rw [he, dist_comm] at hsmall
  exact hsmall.not_ge h

private theorem Approx.cancel {f : E → E} (hf : Approx f) (hcont : Continuous f)
    (hi : Injective f) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Auto, ∀ x ∈ closedBall 0 R, dist (b.equiv (f x)) x < ε := by
  obtain ⟨δ, hδ, h⟩ := inverse_stability (c := (0 : E)) (r := R + 1)
    hcont.continuousOn hi.injOn (isCompact_closedBall 0 R) (closedBall_subset_ball (by linarith)) hε
  obtain ⟨a, ha⟩ := hf _ (isCompact_closedBall 0 (R + 1)) δ hδ
  exact ⟨a.symm, h a ha⟩

private lemma Auto.regular (a : Auto) : Regular a.equiv := by
  intro x
  have hl := (a.diff_symm (a.equiv x)).hasFDerivAt.comp x (a.diff x).hasFDerivAt
  have heq : (⇑a.equiv.symm ∘ ⇑a.equiv) = (id : E → E) := funext a.equiv.symm_apply_apply
  rw [heq] at hl
  have hi : Injective (fderiv ℂ (⇑a.equiv) x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    have h := congrArg (fun L : E →L[ℂ] E => L v) (hl.unique (hasFDerivAt_id x))
    change (fderiv ℂ (⇑a.equiv.symm) (a.equiv x)) ((fderiv ℂ (⇑a.equiv) x) v) = v at h
    change (fderiv ℂ (⇑a.equiv) x) v = 0 at hv
    rw [hv, map_zero] at h
    exact h.symm
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, (a.diff x).hasFDerivAt⟩

private abbrev NatMaps := ∀ i j : ℕ, i ≤ j → Map

private noncomputable def err (n : ℕ) : ℝ := ((1 : ℝ) / 4) / 2 / 2 ^ n

private theorem normalize (maps : NatMaps) (hgood : ∀ i j hij, Good (maps i j hij)) :
    ∃ (A : ℕ → Auto) (R : ℕ → ℝ),
      (∀ n, R n + 1 ≤ R (n + 1)) ∧
      (∀ (i n : ℕ) (hin : i ≤ n) x, ‖x‖ ≤ (n : ℝ) → ‖(A n).equiv (maps i n hin x)‖ ≤ R n - 2) ∧
      ∀ n y, ‖y‖ ≤ R n →
        dist ((A (n + 1)).equiv (maps n (n + 1) (Nat.le_succ n) ((A n).equiv.symm y))) y < err n := by
  classical
  let U (n : ℕ) (a : Auto) : Set E := ⋃ i : Fin (n + 1),
    (a.equiv ∘ ⇑(maps i n (Nat.le_of_lt_succ i.isLt))) '' closedBall 0 (n : ℝ)
  have hU (n : ℕ) (a : Auto) : IsCompact (U n a) :=
    isCompact_iUnion fun i => (isCompact_closedBall _ _).image (a.diff.continuous.comp (maps _ _ _).continuous)
  let B (n : ℕ) (a : Auto) : ℝ := ((hU n a).isBounded.subset_closedBall (0 : E)).choose
  have hB (n : ℕ) (a : Auto) : U n a ⊆ closedBall 0 (B n a) :=
    ((hU n a).isBounded.subset_closedBall (0 : E)).choose_spec
  have hcancel (n : ℕ) (a : Auto) (r : ℝ) : ∃ b : Auto, ∀ y, ‖y‖ ≤ r →
      dist (b.equiv (maps n (n + 1) (Nat.le_succ n) (a.equiv.symm y))) y < err n := by
    let f := maps n (n + 1) (Nat.le_succ n)
    have hf := hgood n (n + 1) (Nat.le_succ n)
    obtain ⟨b, hb⟩ := Approx.cancel (hf.2.2.comp a.symm.approx f.continuous a.diff_symm.continuous)
      (f.continuous.comp a.diff_symm.continuous) (hf.1.comp a.equiv.symm.injective) r
      (show 0 < err n by unfold err; positivity)
    exact ⟨b, fun y hy => hb y (mem_closedBall_zero_iff.mpr hy)⟩
  let nxt (n : ℕ) (p : Auto × ℝ) := (hcancel n p.1 p.2).choose
  let stages : ℕ → Auto × ℝ := Nat.rec (Auto.identity, B 0 Auto.identity + 2)
    fun n p => (nxt n p, max (B (n + 1) (nxt n p) + 2) (p.2 + 1))
  refine ⟨fun n => (stages n).1, fun n => (stages n).2, ?_, ?_, ?_⟩
  · intro n
    exact le_max_right _ _
  · intro i n hin x hx
    have hm : (stages n).1.equiv (maps i n hin x) ∈ U n (stages n).1 :=
      mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hin⟩, mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hx)⟩
    have hb := mem_closedBall_zero_iff.mp (hB n (stages n).1 hm)
    have hBr : B n (stages n).1 + 2 ≤ (stages n).2 := by
      cases n with
      | zero => exact le_rfl
      | succ n => exact le_max_left _ _
    linarith
  · intro n y hy
    exact (hcancel n (stages n).1 (stages n).2).choose_spec y hy

private theorem geometric_tail {u : ℕ → E} {k : ℕ}
    (hu : ∀ n, k ≤ n → dist (u n) (u (n + 1)) ≤ err n) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ dist (u k) x ≤ ((1 : ℝ) / 4) / 2 ^ k := by
  let seq := fun n => u (max n k)
  have hseq (n : ℕ) : dist (seq n) (seq (n + 1)) ≤ (1 : ℝ) / 4 / 2 / 2 ^ n := by
    by_cases hn : k ≤ n
    · simpa only [seq, err, Nat.succ_eq_add_one, max_eq_left hn,
        max_eq_left (hn.trans (Nat.le_succ n))] using hu n hn
    · have hnk : n + 1 ≤ k := by omega
      simp only [seq, max_eq_right (by omega : n ≤ k), max_eq_right hnk, dist_self]
      positivity
  have hc : CauchySeq seq := cauchySeq_of_le_geometric_two (C := (1 : ℝ) / 4) (f := seq) hseq
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, hx.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop k] with n hn
    simp [seq, max_eq_left hn]
  · simpa only [seq, max_self] using
      dist_le_of_le_geometric_two_of_tendsto (C := (1 : ℝ) / 4) (f := seq) hseq hx k

set_option maxHeartbeats 1000000 in
private theorem good_cocones : HasCocones Good ℕ := by
  classical
  intro maps hsys hgood
  obtain ⟨A, R, hR, hcover, hstep⟩ := normalize maps hgood
  let T (i n : ℕ) : E → E := if hin : i ≤ n then ⇑(A n).equiv ∘ ⇑(maps i n hin) else id
  have hT (i n : ℕ) (hin : i ≤ n) (x : E) :
      T i n x = (A n).equiv (maps i n hin x) := by simp [T, hin]
  have hreg (i n : ℕ) : Regular (T i n) := by
    by_cases h : i ≤ n
    · simpa [T, h] using (A n).regular.comp (hgood i n h).2.1
    · simpa [T, h] using good_id.2.1
  have happ (i n : ℕ) : Approx (T i n) := by
    by_cases h : i ≤ n
    · simpa [T, h] using (A n).approx.comp (hgood i n h).2.2 (A n).diff.continuous (maps i n h).continuous
    · simpa [T, h] using good_id.2.2
  have hcomm (i j n : ℕ) (hij : i ≤ j) (hjn : j ≤ n) (x : E) :
      T j n (maps i j hij x) = T i n x := by
    rw [hT j n hjn, hT i n (hij.trans hjn), hsys.map_map]
  have hdiag (n : ℕ) (x : E) : T n n x = (A n).equiv x := by
    rw [hT n n le_rfl, hsys.map_self]
  have hclose (i n : ℕ) (hin : i ≤ n) (x : E) (hx : ‖T i n x‖ ≤ R n) :
      dist (T i (n + 1) x) (T i n x) < err n := by
    have h := hstep n (T i n x) hx
    rw [hT i n hin, Equiv.symm_apply_apply, hsys.map_map] at h
    rw [hT i (n + 1) (hin.trans (Nat.le_succ n)), hT i n hin]
    exact h
  have herr (n : ℕ) : err n ≤ 1 := by
    have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have horbit (i n : ℕ) (hin : i ≤ n) (x : E) (hx : ‖T i n x‖ ≤ R n - 1) :
      ∀ m, n ≤ m → ‖T i m x‖ ≤ R m - 1 := by
    intro m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact hx
    | succ m hm ih =>
      have hd := hclose i m (hin.trans hm) x (by linarith)
      have h := dist_triangle (T i (m + 1) x) (T i m x) 0
      simp only [dist_zero_right] at h
      linarith [hR m, herr m]
  have htail (i n : ℕ) (hin : i ≤ n) (x : E) (hx : ‖T i n x‖ ≤ R n - 1) :
      ∃ y, Tendsto (fun m => T i m x) atTop (𝓝 y) ∧
        dist (T i n x) y ≤ ((1 : ℝ) / 4) / 2 ^ n :=
    geometric_tail fun m hm => (dist_comm _ _).trans_le
      (hclose i m (hin.trans hm) x (by linarith [horbit i n hin x hx m hm])).le
  have hball (i n : ℕ) (hin : i ≤ n) (x : E) (hx : ‖x‖ ≤ n) : ‖T i n x‖ ≤ R n - 2 := by
    rw [hT i n hin]
    exact hcover i n hin x hx
  have hex (i : ℕ) (x : E) : ∃ y, Tendsto (fun m => T i m x) atTop (𝓝 y) := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    let m := max n i
    have hm : ‖x‖ ≤ (m : ℝ) := hn.trans (by exact_mod_cast le_max_left n i)
    obtain ⟨y, hy, _⟩ := htail i m (le_max_right n i) x
      ((hball i m (le_max_right n i) x hm).trans (by linarith))
    exact ⟨y, hy⟩
  let H (i : ℕ) (x : E) := (hex i x).choose
  have hlim (i : ℕ) (x : E) : Tendsto (fun n => T i n x) atTop (𝓝 (H i x)) := (hex i x).choose_spec
  have hdist (i n : ℕ) (hin : i ≤ n) (x : E) (hx : ‖T i n x‖ ≤ R n - 1) :
      dist (T i n x) (H i x) ≤ ((1 : ℝ) / 4) / 2 ^ n := by
    obtain ⟨y, hy, hb⟩ := htail i n hin x hx
    rwa [tendsto_nhds_unique hy (hlim i x)] at hb
  have hconv (i : ℕ) (K : Set E) (hK : IsCompact K) :
      TendstoUniformlyOn (T i) (H i) atTop K := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge r
    have hsmall : Tendsto (fun n : ℕ => ((1 : ℝ) / 4) / 2 ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (max i n₀), Metric.tendsto_nhds.mp hsmall ε hε] with n hn he x hx
    have hin : i ≤ n := (le_max_left i n₀).trans hn
    have hnr : r ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast (le_max_right i n₀).trans hn)
    have hz := hball i n hin x ((mem_closedBall_zero_iff.mp (hr hx)).trans hnr)
    rw [dist_comm]
    exact (hdist i n hin x (hz.trans (by linarith))).trans_lt (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he
      exact he)
  have hd (i : ℕ) : Differentiable ℂ (H i) := by
    rw [← differentiableOn_univ]
    refine differentiableOn_of_tendstoLocallyUniformlyOn
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 (fun K _ hK => hconv i K hK))
      (Eventually.of_forall fun n => (hreg i n).diff.differentiableOn) isOpen_univ
  have hcone (i j : ℕ) (hij : i ≤ j) (x : E) : H j (maps i j hij x) = H i x := by
    apply tendsto_nhds_unique _ (hlim i x)
    refine (hlim j (maps i j hij x)).congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hjn
    exact hcomm i j n hij hjn x
  let J (n : ℕ) := H n ∘ ⇑(A n).equiv.symm
  have hJ (n : ℕ) (y : E) (hy : y ∈ closedBall 0 (R n - 2 + 1)) :
      dist (J n y) y ≤ 1 / 4 := by
    have hy' : ‖T n n ((A n).equiv.symm y)‖ ≤ R n - 1 := by
      rw [hdiag, Equiv.apply_symm_apply]
      linarith [mem_closedBall_zero_iff.mp hy]
    have h := hdist n n le_rfl ((A n).equiv.symm y) hy'
    rw [hdiag, Equiv.apply_symm_apply, dist_comm] at h
    exact h.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  have hnear (n : ℕ) := near_id ((hd n).comp (A n).diff_symm) (hJ n)
  have hfac (i n : ℕ) (hin : i ≤ n) : H i = J n ∘ T i n := by
    funext x
    rw [comp_apply, hT i n hin]
    change H i x = H n ((A n).equiv.symm ((A n).equiv (maps i n hin x)))
    rw [Equiv.symm_apply_apply, hcone i n hin]
  let cono (i : ℕ) : Map := ⟨H i, (hd i).continuous⟩
  refine ⟨cono, fun i => ⟨?_, ?_, Approx.of_uniformLimit (happ i) (hconv i)⟩, hcone⟩
  · intro x y he
    change H i x = H i y at he
    obtain ⟨k, hk⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
    let n := max i k
    have hin : i ≤ n := le_max_left _ _
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast le_max_right i k
    have hx := hball i n hin x ((le_max_left _ _).trans (hk.trans hk'))
    have hy := hball i n hin y ((le_max_right _ _).trans (hk.trans hk'))
    rw [hfac i n hin] at he
    have ht := (hnear n).1 (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy) he
    rw [hT i n hin, hT i n hin] at ht
    exact (hgood i n hin).1 ((A n).equiv.injective ht)
  · intro x
    change ∃ l : E ≃L[ℂ] E, HasFDerivAt (H i) (l : E →L[ℂ] E) x
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    let n := max i k
    have hin : i ≤ n := le_max_left _ _
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast le_max_right i k
    obtain ⟨l, hl⟩ := (hnear n).2 _ (mem_closedBall_zero_iff.mpr (hball i n hin x (hk.trans hk')))
    obtain ⟨k', hk'⟩ := hreg i n x
    rw [hfac i n hin]
    exact ⟨k'.trans l, hl.comp x hk'⟩

private theorem good_of_left_approx {f : E → E} (hf : Differentiable ℂ f)
    (hleft : ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ a : Auto,
      ∀ x ∈ K, dist (a.equiv (f x)) x < ε) : Good ⟨f, hf.continuous⟩ := by
  have hcharts (R : ℝ) : ∃ a : Auto, InjOn (⇑a.equiv ∘ f) (closedBall 0 R) ∧
      ∀ x ∈ closedBall 0 R, ∃ l : E ≃L[ℂ] E,
        HasFDerivAt (⇑a.equiv ∘ f) (l : E →L[ℂ] E) x := by
    obtain ⟨a, ha⟩ := hleft _ (isCompact_closedBall (0 : E) (R + 1)) (1 / 4) (by norm_num)
    exact ⟨a, near_id (a.diff.comp hf) (fun x hx => (ha x hx).le)⟩
  have hinj : Injective f := by
    intro x y he
    obtain ⟨a, ha, _⟩ := hcharts (max ‖x‖ ‖y‖)
    exact ha (mem_closedBall_zero_iff.mpr (le_max_left _ _))
      (mem_closedBall_zero_iff.mpr (le_max_right _ _)) (congrArg a.equiv he)
  have hreg : Regular f := by
    intro x
    obtain ⟨a, _, ha⟩ := hcharts ‖x‖
    obtain ⟨l, hl⟩ := ha x (mem_closedBall_zero_iff.mpr le_rfl)
    obtain ⟨k, hk⟩ := a.symm.regular (a.equiv (f x))
    refine ⟨l.trans k, ?_⟩
    have h := hk.comp x hl
    have he : (⇑a.symm.equiv ∘ (⇑a.equiv ∘ f)) = f := funext fun y => a.equiv.symm_apply_apply (f y)
    rwa [he] at h
  refine ⟨hinj, hreg, fun K hK ε hε => ?_⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R := r + 1
  have hKR : K ⊆ ball 0 R := hr.trans (closedBall_subset_ball (by dsimp [R]; linarith))
  obtain ⟨δ, hδ, hδspec⟩ := exists_perturbation_bound_for_compact_subset_image_ball
    (f := id) (c := (0 : E)) (r := R) continuous_id.continuousOn injective_id.injOn hK
    (by simpa only [image_id] using hKR)
  obtain ⟨η, hη, hηspec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hf.continuous.continuousOn) ε hε
  obtain ⟨a, ha⟩ := hleft _ (isCompact_closedBall (0 : E) R) (min δ η) (lt_min hδ hη)
  have him := hδspec (⇑a.equiv ∘ f) (a.diff.continuous.comp hf.continuous)
    (a.homeo.isOpenMap.comp (hreg.openEmbedding hinj).isOpenMap)
    (fun z hz => (ha z hz).trans_le (min_le_left _ _))
  refine ⟨a.symm, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := him hx
  have hey : a.symm.equiv x = f y := by simp [← he, Auto.symm]
  rw [hey]
  apply hηspec y (ball_subset_closedBall hy) x (ball_subset_closedBall (hKR hx))
  rw [dist_comm, ← he]
  exact (ha y (ball_subset_closedBall hy)).trans_le (min_le_right _ _)

end OMA.Mo211971

namespace OMA.Mo211971

open Metric Set Function Filter Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-332892.lean#L2775
private lemma scalar_attracting_local_conjugacy {g : E → E}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0)
    (hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E) 0) :
    ∃ r > (0 : ℝ), ∃ H : E → E,
      MapsTo g (ball 0 r) (ball 0 r) ∧ ContDiffOn ℂ 1 H (ball 0 r) ∧ H 0 = 0 ∧
      HasFDerivAt H (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ z ∈ ball 0 r, H (g z) = (1 / 2 : ℂ) • H z) ∧
      TendstoUniformlyOn (fun k : ℕ => fun z => (2 : ℂ) ^ k • g^[k] z) H atTop (ball 0 r) := by
  let errF : E → E := fun z => g z - (1 / 2 : ℂ) • z
  have hE0 : errF 0 = 0 := by simp [errF, hg0]
  have hEd : Differentiable ℂ errF := hg.sub (differentiable_id.fun_const_smul (1 / 2 : ℂ))
  have hEderiv : HasFDerivAt errF (0 : E →L[ℂ] E) 0 := by
    have h := hgD.sub ((hasFDerivAt_id (0 : E)).const_smul (1 / 2 : ℂ))
    rw [sub_self] at h
    exact h
  have hlittle : (fun z => errF z - errF 0) =o[𝓝 0] (fun z => ‖z - (0 : E)‖ ^ (1 : ℕ)) := by
    simpa using hEderiv.isLittleO.norm_right
  have hsmall : ∀ᶠ z in 𝓝 (0 : E), ‖errF z‖ ≤ (1 / 8 : ℝ) * ‖z‖ := by
    simpa [hE0] using (Asymptotics.isLittleO_iff.mp hlittle (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have hcontract (z : E) (hz : z ∈ ball 0 r) : ‖g z‖ ≤ (5 / 8 : ℝ) * ‖z‖ := by
    have hv := norm_add_le (errF z) ((1 / 2 : ℂ) • z)
    have hs : errF z + (1 / 2 : ℂ) • z = g z := sub_add_cancel _ _
    rw [hs, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hv
    linarith [hsmall z hz]
  have hmaps : MapsTo g (ball 0 r) (ball 0 r) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    linarith [hcontract z (mem_ball_zero_iff.mpr hz), norm_nonneg z]
  have hquad (z : E) (hz : z ∈ ball 0 r) : ‖errF z‖ ≤ (1 / (8 * r)) * ‖z‖ ^ 2 := by
    have hmapsE : MapsTo errF (ball 0 r) (closedBall (errF 0) (r / 8)) := by
      intro y hy
      rw [hE0, mem_closedBall_zero_iff]
      linarith [hsmall y hy, mem_ball_zero_iff.mp hy]
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hEd.differentiableOn
      hmapsE hlittle hz
    rw [hE0, dist_zero_right, dist_zero_right] at h
    convert h using 1
    norm_num
    field_simp
  have hG (k : ℕ) (z : E) (hz : z ∈ ball 0 r) :
      g^[k] z ∈ ball 0 r ∧ ‖g^[k] z‖ ≤ (5 / 8 : ℝ) ^ k * ‖z‖ := by
    induction k with
    | zero => simpa using hz
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hmaps ih.1, (hcontract _ ih.1).trans ?_⟩
      rw [pow_succ, mul_comm ((5 / 8 : ℝ) ^ k) (5 / 8), mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 (by norm_num)
  let A (k : ℕ) (z : E) := (2 : ℂ) ^ k • g^[k] z
  let b : ℝ := 2 * (5 / 8 : ℝ) ^ 2
  have hb₀ : 0 ≤ b := by norm_num [b]
  have hb : b < 1 := by norm_num [b]
  let C (z : E) : ℝ := (1 / (4 * r)) * ‖z‖ ^ 2
  have hstep (z : E) (hz : z ∈ ball 0 r) (k : ℕ) :
      dist (A k z) (A (k + 1) z) ≤ C z * b ^ k := by
    rw [dist_comm, dist_eq_norm]
    have heq : A (k + 1) z - A k z = (2 : ℂ) ^ (k + 1) • errF (g^[k] z) := by
      change (2 : ℂ) ^ (k + 1) • g^[k + 1] z - (2 : ℂ) ^ k • g^[k] z =
        (2 : ℂ) ^ (k + 1) • (g (g^[k] z) - (1 / 2 : ℂ) • g^[k] z)
      rw [Function.iterate_succ_apply', smul_sub, smul_smul]
      congr 2
      rw [pow_succ]
      ring
    rw [heq, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ (2 : ℝ) ^ (k + 1) * ((1 / (8 * r)) * ‖g^[k] z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad _ (hG k z hz).1) (by positivity)
      _ ≤ (2 : ℝ) ^ (k + 1) * ((1 / (8 * r)) * (((5 / 8 : ℝ) ^ k * ‖z‖) ^ 2)) := by
        gcongr
        exact (hG k z hz).2
      _ = C z * b ^ k := by
        dsimp [C, b]
        rw [pow_succ, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
        ring
  let H (z : E) := limUnder atTop (fun k => A k z)
  have hlim (z : E) (hz : z ∈ ball 0 r) : Tendsto (fun k => A k z) atTop (𝓝 (H z)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric b (C z) hb (hstep z hz)))
  have htail (z : E) (hz : z ∈ ball 0 r) (k : ℕ) :
      dist (A k z) (H z) ≤ C z * b ^ k / (1 - b) :=
    dist_le_of_le_geometric_of_tendsto b (C z) hb (hstep z hz) (hlim z hz) k
  have hH0 : H 0 = 0 := by
    apply tendsto_nhds_unique (hlim 0 (mem_ball_self hr))
    simp [A, Function.iterate_fixed hg0]
  have hHderiv : HasFDerivAt H (ContinuousLinearMap.id ℂ E) 0 := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let d := ε * (4 * r) * (1 - b)
    have hd : 0 < d := by dsimp [d]; positivity
    filter_upwards [ball_mem_nhds (0 : E) hr, ball_mem_nhds (0 : E) hd] with z hz hdz
    have ht := htail z hz 0
    have ha0 : A 0 z = z := by simp [A]
    rw [ha0, pow_zero, mul_one, dist_comm, dist_eq_norm] at ht
    simp only [hH0, sub_zero, ContinuousLinearMap.id_apply]
    apply ht.trans
    dsimp [C]
    apply (div_le_iff₀ (sub_pos.mpr hb)).mpr
    have hnorm : ‖z‖ ≤ d := (mem_ball_zero_iff.mp hdz).le
    calc
      (1 / (4 * r)) * ‖z‖ ^ 2 = (‖z‖ / (4 * r)) * ‖z‖ := by ring
      _ ≤ (d / (4 * r)) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm (by positivity)) (norm_nonneg _)
      _ = (ε * ‖z‖) * (1 - b) := by
        dsimp [d]
        field_simp
  have huniform : TendstoUniformlyOn A H atTop (ball 0 r) := by
    have hdecay : Tendsto (fun k : ℕ => (r / 4) * b ^ k / (1 - b)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb).const_mul (r / 4)).div_const (1 - b)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hdecay ε hε] with k hk z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
    rw [dist_comm]
    apply (htail z hz k).trans_lt
    apply lt_of_le_of_lt _ hk
    have hC : C z ≤ r / 4 := by
      dsimp [C]
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : 0 < 4 * r)]
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    gcongr
  have hintertwine (z : E) (hz : z ∈ ball 0 r) : H (g z) = (1 / 2 : ℂ) • H z := by
    apply tendsto_nhds_unique (hlim _ (hmaps hz))
    have h := ((tendsto_add_atTop_iff_nat 1).mpr (hlim z hz)).const_smul (1 / 2 : ℂ)
    apply h.congr
    intro k
    dsimp [A]
    rw [smul_smul, pow_succ]
    congr 1
    ring
  refine ⟨r, hr, H, hmaps, ?_, hH0, hHderiv, hintertwine, huniform⟩
  apply contDiffOn_of_differentiableOn_of_isOpen isOpen_ball
  exact differentiableOn_of_tendstoLocallyUniformlyOn huniform.tendstoLocallyUniformlyOn
    (Eventually.of_forall fun k => ((hg.iterate k).fun_const_smul ((2 : ℂ) ^ k)).differentiableOn)
    isOpen_ball

private noncomputable def Auto.scale (c : ℂ) (hc : c ≠ 0) : Auto where
  equiv :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      left_inv := fun x => by simp only [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun x => by simp only [smul_smul, mul_inv_cancel₀ hc, one_smul] }
  diff := differentiable_id.fun_const_smul c
  diff_symm := differentiable_id.fun_const_smul c⁻¹

private def Auto.iterate (a : Auto) : ℕ → Auto
  | 0 => Auto.identity
  | k + 1 => a.comp (a.iterate k)

private lemma Auto.iterate_equiv (a : Auto) (k : ℕ) (x : E) :
    (a.iterate k).equiv x = a.equiv^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a.equiv ((a.iterate k).equiv x) = _
    rw [ih, Function.iterate_succ_apply']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-332892.lean#L2905
set_option maxHeartbeats 2000000 in
private theorem exists_chart_of_scalar_attracting_automorphism {g h : E → E} {U : Set E}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hleft : LeftInverse h g) (hright : RightInverse h g)
    (hg0 : g 0 = 0)
    (hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E) 0)
    (hU : IsOpen U) (hU0 : (0 : E) ∈ U) (hUinv : MapsTo h U U) :
    ∃ f : Map, Good f ∧ range f ⊆ U := by
  obtain ⟨r, hr, H, _, hH, hH0, hHD, hconj, hconv⟩ :=
    scalar_attracting_local_conjugacy hg hg0 hgD
  have hHstrict : HasStrictFDerivAt H (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) 0 :=
    (hH.contDiffAt (ball_mem_nhds _ hr)).hasStrictFDerivAt' hHD one_ne_zero
  let e := hHstrict.toOpenPartialHomeomorph H
  have he0 : (0 : E) ∈ e.source := hHstrict.mem_toOpenPartialHomeomorph_source
  have heH : (e : E → E) = H := hHstrict.toOpenPartialHomeomorph_coe
  have he0' : (0 : E) ∈ e.target := by
    simpa [heH, hH0] using e.map_source he0
  have heI0 : e.symm 0 = 0 := by
    simpa [heH, hH0] using e.left_inv he0
  let J : Set E := {z | (fderiv ℂ H z).det ≠ 0}
  have hJo : IsOpen (ball (0 : E) r ∩ J) :=
    (hH.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).isOpen_inter_preimage isOpen_ball
      (isOpen_ne.preimage ContinuousLinearMap.continuous_det)
  have hJ0 : (0 : E) ∈ J := by
    change (fderiv ℂ H 0).det ≠ 0
    rw [hHD.fderiv]
    simp [ContinuousLinearMap.det]
  let V := (ball (0 : E) r ∩ J) ∩ (U ∩ (e.source ∩ g ⁻¹' e.source))
  have hVo : IsOpen V :=
    hJo.inter (hU.inter (e.open_source.inter (e.open_source.preimage hg.continuous)))
  have hV0 : (0 : E) ∈ V := ⟨⟨mem_ball_self hr, hJ0⟩, hU0, he0, by simpa [hg0] using he0⟩
  let W := e.target ∩ e.symm ⁻¹' V
  have hWo : IsOpen W := e.symm.continuousOn.isOpen_inter_preimage e.open_target hVo
  have hW0 : (0 : E) ∈ W := ⟨he0', by simpa only [mem_preimage, heI0] using hV0⟩
  obtain ⟨s, hs, hsW⟩ := Metric.isOpen_iff.mp hWo 0 hW0
  let I : E → E := e.symm
  have hI (y : E) (hy : y ∈ ball 0 s) :
      I y ∈ V ∧ H (I y) = y := ⟨(hsW hy).2, by simpa only [← heH] using e.right_inv (hsW hy).1⟩
  have hId : DifferentiableOn ℂ I (ball 0 s) := by
    intro y hy
    have hiy := hI y hy
    let L : E →L[ℂ] E := fderiv ℂ H (I y)
    have hdet : L.det ≠ 0 := hiy.1.1.2
    have hlin : Injective L := L.toLinearMap.ker_eq_bot.mp (by
      by_contra hker
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker))
    let l := (LinearEquiv.ofInjectiveEndo L.toLinearMap hlin).toContinuousLinearEquiv
    have hCd : ContDiffAt ℂ 1 H (I y) := hH.contDiffAt (isOpen_ball.mem_nhds hiy.1.1.1)
    have hstrict : HasStrictFDerivAt H (l : E →L[ℂ] E) (I y) :=
      hCd.hasStrictFDerivAt one_ne_zero
    have hinv := (e.eventually_left_inverse hiy.1.2.2.1)
    simp only [heH] at hinv
    have hdiff := (hstrict.to_local_left_inverse hinv).differentiableAt
    rw [hiy.2] at hdiff
    exact hdiff.differentiableWithinAt
  have hscale {y : E} (hy : y ∈ ball 0 s) : (1 / 2 : ℂ) • y ∈ ball 0 s := by
    rw [mem_ball_zero_iff, norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [mem_ball_zero_iff.mp hy, norm_nonneg y]
  have hIg (y : E) (hy : y ∈ ball 0 s) : I ((1 / 2 : ℂ) • y) = g (I y) := by
    have hiy := hI y hy
    have heq : H (g (I y)) = (1 / 2 : ℂ) • y := by rw [hconj _ hiy.1.1.1, hiy.2]
    have h := e.left_inv hiy.1.2.2.2
    simpa only [heH, heq] using h
  let S (k : ℕ) (y : E) := ((1 / 2 : ℂ) ^ k) • y
  let A (k : ℕ) (y : E) := (2 : ℂ) ^ k • y
  let D (k : ℕ) : Set E := S k ⁻¹' ball 0 s
  have hSd (k : ℕ) : Differentiable ℂ (S k) :=
    (differentiable_id (𝕜 := ℂ) (E := E)).fun_const_smul ((1 / 2 : ℂ) ^ k)
  have hSo (k : ℕ) : IsOpen (D k) := isOpen_ball.preimage (hSd k).continuous
  have hSs (k : ℕ) (y : E) : S (k + 1) y = (1 / 2 : ℂ) • S k y := by
    change (1 / 2 : ℂ) ^ (k + 1) • y = (1 / 2 : ℂ) • ((1 / 2 : ℂ) ^ k • y)
    rw [smul_smul, pow_succ, mul_comm ((1 / 2 : ℂ) ^ k)]
  have hDmono : Monotone D := by
    refine monotone_nat_of_le_succ (f := D) ?_
    intro k
    show D k ⊆ D (k + 1)
    intro y hy
    have hsy : S k y ∈ ball (0 : E) s := hy
    show S (k + 1) y ∈ ball (0 : E) s
    rw [hSs k y]
    exact hscale hsy
  have hDnorm (k : ℕ) (y : E) : ‖S k y‖ = (1 / 2 : ℝ) ^ k * ‖y‖ := by
    change ‖((1 / 2 : ℂ) ^ k) • y‖ = _
    rw [norm_smul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  have hDcover (K : Set E) (hK : IsCompact K) : ∃ k, K ⊆ D k := by
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : E)
    have hdecay : Tendsto (fun k : ℕ => M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)).const_mul M
    obtain ⟨k, hk⟩ := (eventually_atTop.mp (Metric.tendsto_nhds.mp hdecay s hs))
    refine ⟨k, fun y hy => mem_ball_zero_iff.mpr ?_⟩
    rw [hDnorm]
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero] at hk'
    calc
      _ ≤ (1 / 2 : ℝ) ^ k * M :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hM hy)) (by positivity)
      _ < s := by rw [mul_comm]; exact (le_abs_self _).trans_lt hk'
  let F (k : ℕ) (y : E) := h^[k] (I (S k y))
  have hF (k : ℕ) : DifferentiableOn ℂ (F k) (D k) := by
    intro y hy
    have hsy : S k y ∈ ball 0 s := hy
    have hIat := (hId (S k y) hsy).differentiableAt (isOpen_ball.mem_nhds hsy)
    exact (((hh.iterate k) (I (S k y))).comp y (hIat.comp y (hSd k y))).differentiableWithinAt
  have hFstep (k : ℕ) (y : E) (hy : y ∈ D k) : F (k + 1) y = F k y := by
    change h^[k + 1] (I (S (k + 1) y)) = h^[k] (I (S k y))
    rw [hSs, hIg _ hy, Function.iterate_succ_apply, hleft]
  have hFstable {k m : ℕ} (hkm : k ≤ m) {y : E} (hy : y ∈ D k) : F m y = F k y := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hFstep m y (hDmono hm hy)).trans ih
  have hDex (y : E) : ∃ k, y ∈ D k := by
    obtain ⟨k, hk⟩ := hDcover {y} isCompact_singleton
    exact ⟨k, hk (mem_singleton y)⟩
  let f (y : E) := F ((hDex y).choose) y
  have hfF {k : ℕ} {y : E} (hy : y ∈ D k) : f y = F k y := by
    have h₁ := hFstable (le_max_left (hDex y).choose k) (hDex y).choose_spec
    have h₂ := hFstable (le_max_right (hDex y).choose k) hy
    exact h₁.symm.trans h₂
  have hf : Differentiable ℂ f := by
    intro y
    obtain ⟨k, hk⟩ := hDex y
    have hnh := (hSo k).mem_nhds hk
    exact ((hF k y hk).differentiableAt hnh).congr_of_eventuallyEq
      (eventually_of_mem hnh fun _ hz => hfF hz)
  have hfU : range f ⊆ U := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := hDex y
    rw [hfF hk]
    exact hUinv.iterate k (hI _ hk).1.2.1
  have hAS (k : ℕ) (y : E) : A k (S k y) = y := by
    dsimp [A, S]
    rw [smul_smul, ← mul_pow, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_pow, one_smul]
  have happrox : ∀ K : Set E, IsCompact K → ∀ ε > (0 : ℝ), ∃ a : Auto,
      ∀ y ∈ K, dist (a.equiv (f y)) y < ε := by
    intro K hK ε hε
    obtain ⟨k, hk⟩ := hDcover K hK
    let C : ℝ := (2 : ℝ) ^ k
    have hC : 0 < C := by dsimp [C]; positivity
    obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hconv
      (ε / (2 * C)) (by positivity))
    let V (z : E) := A (m + k) (g^[m + k] z)
    have hV : Differentiable ℂ V := (hg.iterate (m + k)).fun_const_smul ((2 : ℂ) ^ (m + k))
    have herror (y : E) (hy : y ∈ K) : ‖V (f y) - y‖ < ε / 2 := by
      have hyD := hk hy
      have hyI : I (S k y) ∈ ball 0 r := (hI _ hyD).1.1.1
      have hGM : g^[m + k] (f y) = g^[m] (I (S k y)) := by
        rw [hfF hyD, Function.iterate_add_apply]
        change g^[m] (g^[k] (h^[k] (I (S k y)))) = _
        rw [hright.iterate k]
      have hbound := hm m le_rfl _ hyI
      rw [(hI _ hyD).2, dist_comm, dist_eq_norm] at hbound
      show ‖A (m + k) (g^[m + k] (f y)) - y‖ < ε / 2
      rw [hGM]
      nth_rw 2 [← hAS k y]
      have hVadd : A (m + k) (g^[m] (I (S k y))) = A k (A m (g^[m] (I (S k y)))) := by
        simp only [A, smul_smul, pow_add, mul_comm ((2 : ℂ) ^ m)]
      rw [hVadd]
      change ‖(2 : ℂ) ^ k • A m (g^[m] (I (S k y))) - (2 : ℂ) ^ k • S k y‖ < _
      rw [← smul_sub, norm_smul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hbound hC)
      dsimp [C]
      field_simp
      exact le_rfl
    let a : Auto := ⟨⟨g, h, hleft, hright⟩, hg, hh⟩
    let b := (Auto.scale ((2 : ℂ) ^ (m + k)) (by norm_num)).comp (a.iterate (m + k))
    refine ⟨b, fun y hy => ?_⟩
    have he : b.equiv (f y) = V (f y) := by
      change (2 : ℂ) ^ (m + k) • (a.iterate (m + k)).equiv (f y) = V (f y)
      rw [a.iterate_equiv]
      rfl
    rw [he, dist_eq_norm]
    exact (herror y hy).trans (half_lt_self hε)
  exact ⟨⟨f, hf.continuous⟩, good_of_left_approx hf happrox, hfU⟩

private abbrev Pair := ℂ × ℂ

private noncomputable def pairCoordinates : E ≃L[ℂ] Pair :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

private def shearX : Pair → Pair := fun p => (p.1 + p.2 ^ 2, p.2)

private def shearY : Pair → Pair := fun p => (p.1, p.2 + p.1 ^ 2)

private def unshearX : Pair → Pair := fun p => (p.1 - p.2 ^ 2, p.2)

private def unshearY : Pair → Pair := fun p => (p.1, p.2 - p.1 ^ 2)

private lemma shearX_left : LeftInverse unshearX shearX := by
  intro p
  simp [unshearX, shearX]

private lemma shearX_right : RightInverse unshearX shearX := by
  intro p
  simp [unshearX, shearX]

private lemma shearY_left : LeftInverse unshearY shearY := by
  intro p
  simp [unshearY, shearY]

private lemma shearY_right : RightInverse unshearY shearY := by
  intro p
  simp [unshearY, shearY]

private lemma shearX_deriv : HasFDerivAt shearX (ContinuousLinearMap.id ℂ Pair) 0 := by
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : Pair))
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : Pair))
  have hsq : HasFDerivAt (fun p : Pair => p.2 ^ 2) (0 : Pair →L[ℂ] ℂ) (0 : Pair) := by
    refine (hsnd.pow 2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change ((2 : ℕ) • ((0 : Pair).2) ^ (2 - 1 : ℕ)) * p.2 = 0
    norm_num
  have h := (hfst.add hsq).prodMk hsnd
  have he : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) =
      ContinuousLinearMap.id ℂ Pair := ContinuousLinearMap.ext fun _ => rfl
  rw [add_zero, he] at h
  exact h

private lemma shearY_deriv : HasFDerivAt shearY (ContinuousLinearMap.id ℂ Pair) 0 := by
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : Pair))
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : Pair))
  have hsq : HasFDerivAt (fun p : Pair => p.1 ^ 2) (0 : Pair →L[ℂ] ℂ) (0 : Pair) := by
    refine (hfst.pow 2).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change ((2 : ℕ) • ((0 : Pair).1) ^ (2 - 1 : ℕ)) * p.1 = 0
    norm_num
  have h := hfst.prodMk (hsnd.add hsq)
  have he : (ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ) =
      ContinuousLinearMap.id ℂ Pair := ContinuousLinearMap.ext fun _ => rfl
  rw [add_zero, he] at h
  exact h

private noncomputable def pairG (p : Pair) : Pair := (1 / 2 : ℂ) • shearY (shearX p)

private noncomputable def pairH (p : Pair) : Pair := unshearX (unshearY ((2 : ℂ) • p))

private lemma pairG_deriv :
    HasFDerivAt pairG ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ Pair) 0 := by
  have hzero : shearX 0 = 0 := by simp [shearX]
  have hy : HasFDerivAt shearY (ContinuousLinearMap.id ℂ Pair) (shearX 0) := by
    rw [hzero]
    exact shearY_deriv
  have hd := (hy.comp 0 shearX_deriv).fun_const_smul (1 / 2 : ℂ)
  rw [ContinuousLinearMap.comp_id] at hd
  exact hd

private lemma pairG_left : LeftInverse pairH pairG := by
  intro p
  unfold pairH pairG
  rw [smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, shearY_left, shearX_left]

private lemma pairG_right : RightInverse pairH pairG := by
  intro p
  unfold pairH pairG
  rw [shearX_right, shearY_right, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private def escape : Set Pair := {p | 4 ≤ ‖p.2‖ ∧ ‖p.1‖ ≤ ‖p.2‖}

private lemma pairG_escape : MapsTo pairG escape escape := by
  intro p hp
  let u := p.1 + p.2 ^ 2
  let v := p.2 + u ^ 2
  have huv : ‖p.2‖ ^ 2 ≤ ‖u‖ + ‖p.1‖ := by
    rw [← norm_pow]
    simpa [u] using norm_sub_le u p.1
  have hp4 : (4 : ℝ) ≤ ‖p.2‖ := hp.1
  have hpx : ‖p.1‖ ≤ ‖p.2‖ := hp.2
  have hu : 3 * ‖p.2‖ ≤ ‖u‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp4) (norm_nonneg p.2)]
  have hv : ‖u‖ ^ 2 ≤ ‖v‖ + ‖p.2‖ := by
    rw [← norm_pow]
    simpa [v] using norm_sub_le v p.2
  have hu3 : 3 ≤ ‖u‖ := by linarith
  have hv' : 2 * ‖u‖ ≤ ‖v‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu3) (norm_nonneg u)]
  change 4 ≤ ‖(1 / 2 : ℂ) • v‖ ∧ ‖(1 / 2 : ℂ) • u‖ ≤ ‖(1 / 2 : ℂ) • v‖
  simp only [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  constructor <;> linarith

private theorem nondense_good : ∃ f : Map, Good f ∧ ¬ Dense (range f) := by
  let e := pairCoordinates
  let g : E → E := ⇑e.symm ∘ pairG ∘ ⇑e
  let h : E → E := ⇑e.symm ∘ pairH ∘ ⇑e
  let U := e ⁻¹' escapeᶜ
  have hg : Differentiable ℂ g := by
    dsimp only [g, pairG, shearX, shearY, Function.comp_def]
    fun_prop
  have hh : Differentiable ℂ h := by
    dsimp only [h, pairH, unshearX, unshearY, Function.comp_def]
    fun_prop
  have hleft : LeftInverse h g := by
    intro x
    change e.symm (pairH (e (e.symm (pairG (e x))))) = x
    rw [e.apply_symm_apply, pairG_left (e x), e.symm_apply_apply]
  have hright : RightInverse h g := by
    intro x
    change e.symm (pairG (e (e.symm (pairH (e x))))) = x
    rw [e.apply_symm_apply, pairG_right (e x), e.symm_apply_apply]
  have hp0 : pairG 0 = 0 := by simp [pairG, shearX, shearY]
  have hg0 : g 0 = 0 := by simp [g, hp0]
  have hgD : HasFDerivAt g ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E) 0 := by
    have h₁ : HasFDerivAt pairG ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ Pair) (e 0) :=
      by simpa only [map_zero] using pairG_deriv
    have hd := e.symm.hasFDerivAt.comp (0 : E) (h₁.comp 0 e.hasFDerivAt)
    have he : (e.symm : Pair →L[ℂ] E).comp
        (((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ Pair).comp (e : E →L[ℂ] Pair)) =
        (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E := by
      apply ContinuousLinearMap.ext
      intro x
      change e.symm ((1 / 2 : ℂ) • e x) = (1 / 2 : ℂ) • x
      rw [map_smul, e.symm_apply_apply]
    rwa [he] at hd
  have hclosed : IsClosed escape :=
    (isClosed_le continuous_const continuous_snd.norm).inter (isClosed_le continuous_fst.norm continuous_snd.norm)
  have hopen : IsOpen U := hclosed.isOpen_compl.preimage e.continuous
  have hzero : (0 : E) ∈ U := by simp [U, escape]
  have hU : MapsTo h U U := by
    intro x hx hhx
    apply hx
    have hz := pairG_escape hhx
    simpa only [h, comp_apply, ContinuousLinearEquiv.apply_symm_apply, pairG_right (e x)] using hz
  obtain ⟨f, hf, hfU⟩ := exists_chart_of_scalar_attracting_automorphism
    hg hh hleft hright hg0 hgD hopen hzero hU
  let W : Set E := {x | 4 < ‖(e x).2‖ ∧ ‖(e x).1‖ < ‖(e x).2‖}
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (continuous_snd.comp e.continuous).norm).inter
      (isOpen_lt (continuous_fst.comp e.continuous).norm (continuous_snd.comp e.continuous).norm)
  have hw : e.symm (0, 5) ∈ W := by simp [W]; norm_num
  refine ⟨f, hf, fun hd => ?_⟩
  obtain ⟨x, hxW, hx⟩ := hd.inter_open_nonempty W hW ⟨_, hw⟩
  exact hfU hx ⟨hxW.1.le, hxW.2.le⟩

theorem full_solution : type_of% @OMA.S_mo_211971.main := by
  obtain ⟨f, hf, hgap⟩ := nondense_good
  exact solution_of_cocones Good good_id good_comp
    (fun a ha => ha.2.1.openEmbedding ha.1)
    (fun a ha => contDiffOn_univ.mp
      (contDiffOn_of_differentiableOn_of_isOpen isOpen_univ ha.2.1.diff.differentiableOn))
    (fun a ha => ha.2.1.inverse ha.1) f hf hgap good_cocones

end OMA.Mo211971

theorem OMA.solution : type_of% @OMA.S_mo_211971.main := OMA.Mo211971.full_solution

