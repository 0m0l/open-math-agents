import OMAStatements.S_mse_380216
import Mathlib

namespace OMA.W3013b

open unitInterval ContinuousMap

/-- Scaled time. -/
def sc (t c : I) : I := ⟨t.1 * c.1, unitInterval.mul_mem t.2 c.2⟩

lemma sc_zero (c : I) : sc 0 c = 0 := Subtype.ext (by simp [sc])

lemma sc_one_one : sc 1 1 = 1 := Subtype.ext (by simp [sc])

section
variable {G B P E : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace B] [TopologicalSpace P]
  [TopologicalSpace E] [MulAction G E]

open Classical in
noncomputable def stage (π : P → B) (T : Bundle.Trivialization G π) (c : B → I) {e0 : E}
    (H : Homotopy (ContinuousMap.id E) (ContinuousMap.const E e0)) (t : I) (p : P) (x : E) :
    E :=
  if p ∈ T.source then (T p).2 • H (sc t (c (π p)), (T p).2⁻¹ • x) else x

variable (π : P → B) (T : Bundle.Trivialization G π) (c : B → I) {e0 : E}
    (H : Homotopy (ContinuousMap.id E) (ContinuousMap.const E e0))

lemma stage_zero (p : P) (x : E) : stage π T c H 0 p x = x := by
  unfold stage
  split_ifs
  · rw [sc_zero, H.apply_zero]
    simp
  · rfl

lemma stage_equiv [MulAction G P] (hinv : ∀ (g : G) (p : P), π (g • p) = π p)
    (hT : ∀ (g : G) (p : P), p ∈ T.source → (T (g • p)).2 = g * (T p).2)
    (t : I) (g : G) (p : P) (x : E) :
    stage π T c H t (g • p) (g • x) = g • stage π T c H t p x := by
  unfold stage
  have hs : g • p ∈ T.source ↔ p ∈ T.source := by
    rw [T.mem_source, T.mem_source, hinv]
  by_cases hp : p ∈ T.source
  · rw [if_pos (hs.2 hp), if_pos hp, hT g p hp, hinv, mul_inv_rev, mul_smul, mul_smul,
      inv_smul_smul]
  · rw [if_neg (fun h => hp (hs.1 h)), if_neg hp]

lemma stage_const (hc0 : ∀ b, b ∉ T.baseSet → c b = 0) (p : P) (hp : c (π p) = 1)
    (x y : E) : stage π T c H 1 p x = stage π T c H 1 p y := by
  have hmem : p ∈ T.source := by
    rw [T.mem_source]
    by_contra h
    have := hc0 _ h
    rw [hp] at this
    exact one_ne_zero this
  unfold stage
  rw [if_pos hmem, if_pos hmem, hp, sc_one_one, H.apply_one, H.apply_one]
  rfl

lemma stage_cont [IsTopologicalGroup G] [ContinuousSMul G E] (hπ : Continuous π) (hc : Continuous c) (Z : Set B) (hZ : IsClosed Z)
    (hZU : Z ⊆ T.baseSet) (hcZ : ∀ b, b ∉ Z → c b = 0) :
    Continuous (fun q : I × P × E => stage π T c H q.1 q.2.1 q.2.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, p, x⟩
  by_cases hp : p ∈ T.source
  · have hopen : IsOpen {q : I × P × E | q.2.1 ∈ T.source} :=
      T.open_source.preimage (continuous_fst.comp continuous_snd)
    have hnhds : {q : I × P × E | q.2.1 ∈ T.source} ∈ nhds (t, p, x) :=
      hopen.mem_nhds hp
    have hF : ContinuousOn (fun q : I × P × E =>
        (T q.2.1).2 • H (sc q.1 (c (π q.2.1)), (T q.2.1).2⁻¹ • q.2.2))
        {q : I × P × E | q.2.1 ∈ T.source} := by
      have h1 : ContinuousOn (fun q : I × P × E => (T q.2.1).2)
          {q : I × P × E | q.2.1 ∈ T.source} := by
        refine continuous_snd.comp_continuousOn ?_
        exact T.continuousOn_toFun.comp (continuous_fst.comp continuous_snd).continuousOn
          (fun q hq => hq)
      have h2 : Continuous (fun q : I × P × E => sc q.1 (c (π q.2.1))) := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (hc.comp (hπ.comp (continuous_fst.comp continuous_snd))))
      have h3 : ContinuousOn (fun q : I × P × E => (T q.2.1).2⁻¹ • q.2.2)
          {q : I × P × E | q.2.1 ∈ T.source} :=
        (continuous_inv.comp_continuousOn h1).smul
          (continuous_snd.comp continuous_snd).continuousOn
      have h4 : ContinuousOn (fun q : I × P × E =>
          H (sc q.1 (c (π q.2.1)), (T q.2.1).2⁻¹ • q.2.2))
          {q : I × P × E | q.2.1 ∈ T.source} :=
        H.continuous.comp_continuousOn (h2.continuousOn.prodMk h3)
      exact h1.smul h4
    refine (hF.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with q hq
    simp only [stage, if_pos (show q.2.1 ∈ T.source from hq)]
  · have hZp : π p ∉ Z := fun h => hp (T.mem_source.2 (hZU h))
    have hopen : IsOpen {q : I × P × E | π q.2.1 ∈ Zᶜ} :=
      hZ.isOpen_compl.preimage (hπ.comp (continuous_fst.comp continuous_snd))
    have hnhds : {q : I × P × E | π q.2.1 ∈ Zᶜ} ∈ nhds (t, p, x) :=
      hopen.mem_nhds hZp
    refine ((continuous_snd.comp continuous_snd).continuousAt).congr ?_
    filter_upwards [hnhds] with q hq
    simp only [Function.comp, stage]
    split_ifs
    · rw [hcZ _ hq]
      have : sc q.1 0 = 0 := Subtype.ext (by simp [sc])
      rw [this, H.apply_zero]
      simp
    · rfl

end

/-- Composition of a list of stages. -/
def comp {ι P E : Type} {I' : Type} (K : ι → I' → P → E → E) : List ι → I' → P → E → E
  | [], _, _, x => x
  | i :: l, t, p, x => K i t p (comp K l t p x)

section
variable {ι P E I' G : Type} [Group G] [MulAction G P] [MulAction G E]

lemma comp_cont [TopologicalSpace I'] [TopologicalSpace P] [TopologicalSpace E] (K : ι → I' → P → E → E)
    (hK : ∀ i, Continuous (fun q : I' × P × E => K i q.1 q.2.1 q.2.2)) (l : List ι) :
    Continuous (fun q : I' × P × E => comp K l q.1 q.2.1 q.2.2) := by
  induction l with
  | nil => exact continuous_snd.comp continuous_snd
  | cons i l ih =>
    exact (hK i).comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk ih))

lemma comp_zero (K : ι → I' → P → E → E) (t0 : I') (hK : ∀ i p x, K i t0 p x = x)
    (l : List ι) (p : P) (x : E) : comp K l t0 p x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [comp, ih, hK]

lemma comp_equiv (K : ι → I' → P → E → E)
    (hK : ∀ i t (g : G) p x, K i t (g • p) (g • x) = g • K i t p x)
    (l : List ι) (t : I') (g : G) (p : P) (x : E) :
    comp K l t (g • p) (g • x) = g • comp K l t p x := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [comp, ih, hK]

lemma comp_const (K : ι → I' → P → E → E) (t : I') (p : P) (l : List ι) (i : ι) (hi : i ∈ l)
    (hK : ∀ x y, K i t p x = K i t p y) (x y : E) : comp K l t p x = comp K l t p y := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [comp]
    rcases List.mem_cons.1 hi with rfl | h
    · exact hK _ _
    · rw [ih h]

end

theorem aux {G B P E : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [TopologicalSpace P] [LocallyCompactSpace P] [MulAction G P]
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [ContractibleSpace E]
    (π : P → B) (hP : OMA.S_mse_380216.IsPrincipal (G := G) π) :
    ContractibleSpace (OMA.S_mse_380216.EquivariantMaps G P E) := by
  obtain ⟨e0, ⟨H⟩⟩ := id_nullhomotopic E
  choose T hTb hTeq using hP.charts
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun b => (T b).baseSet)
    (fun b => (T b).open_baseSet) (fun x _ => Set.mem_iUnion.2 ⟨x, hTb x⟩)
  let U : t → Set B := fun i => (T i.1).baseSet
  obtain ⟨f, hf⟩ := BumpCovering.exists_isSubordinate (s := Set.univ) isClosed_univ U
    (fun i => (T i.1).open_baseSet) (by
      intro x _
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)
  let c : t → B → I := fun i b => ⟨f i b, f.nonneg i b, f.le_one i b⟩
  have hc : ∀ i, Continuous (c i) := fun i => (f i).continuous.subtype_mk _
  have hcZ : ∀ i b, b ∉ tsupport (f i) → c i b = 0 := fun i b hb =>
    Subtype.ext (show f i b = 0 from image_eq_zero_of_notMem_tsupport hb)
  let K : t → I → P → E → E := fun i => stage π (T i.1) (c i) H
  let l : List t := (Finset.univ : Finset t).toList
  have hKc : ∀ i, Continuous (fun q : I × P × E => K i q.1 q.2.1 q.2.2) := fun i =>
    stage_cont π (T i.1) (c i) H hP.continuous_proj (hc i) _ (isClosed_tsupport _) (hf i)
      (hcZ i)
  have hK0 : ∀ i p x, K i 0 p x = x := fun i p x => stage_zero π (T i.1) (c i) H p x
  have hKe : ∀ i (s : I) (g : G) p x, K i s (g • p) (g • x) = g • K i s p x :=
    fun i s g p x => stage_equiv π (T i.1) (c i) H hP.invariant (hTeq i.1) s g p x
  have hconst : ∀ p x y, comp K l 1 p x = comp K l 1 p y := by
    intro p x y
    let i := f.ind (π p) (Set.mem_univ _)
    refine comp_const K 1 p l i (by simp [l]) ?_ x y
    intro x y
    refine stage_const π (T i.1) (c i) H ?_ p ?_ x y
    · intro b hb
      exact hcZ i b (fun h => hb (hf i h))
    · exact Subtype.ext (f.ind_apply (π p) (Set.mem_univ _))
  let s0 : OMA.S_mse_380216.EquivariantMaps G P E :=
    ⟨⟨fun p => comp K l 1 p e0, (comp_cont K hKc l).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))⟩, by
      intro g p
      show comp K l 1 (g • p) e0 = g • comp K l 1 p e0
      rw [hconst (g • p) e0 (g • e0), comp_equiv K hKe]⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨s0, ⟨?_⟩⟩
  let Φ : I × OMA.S_mse_380216.EquivariantMaps G P E → C(P, E) := fun q =>
    ⟨fun p => comp K l q.1 p (q.2.1 p), (comp_cont K hKc l).comp
      (continuous_const.prodMk (continuous_id.prodMk (q.2.1.continuous)))⟩
  have hΦ : Continuous Φ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hev : Continuous (fun z : (I × OMA.S_mse_380216.EquivariantMaps G P E) × P =>
        z.1.2.1 z.2) :=
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)
    exact (comp_cont K hKc l).comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk hev))
  have hΦe : ∀ q : I × OMA.S_mse_380216.EquivariantMaps G P E, ∀ (g : G) (p : P),
      Φ q (g • p) = g • Φ q p := by
    intro q g p
    show comp K l q.1 (g • p) (q.2.1 (g • p)) = g • comp K l q.1 p (q.2.1 p)
    rw [q.2.2 g p, comp_equiv K hKe]
  exact
    { toFun := fun q => ⟨Φ q, hΦe q⟩
      continuous_toFun := hΦ.subtype_mk _
      map_zero_left := fun F => Subtype.ext (ContinuousMap.ext fun p =>
        comp_zero K 0 hK0 l p _)
      map_one_left := fun F => Subtype.ext (ContinuousMap.ext fun p => hconst p _ _) }

end OMA.W3013b

theorem OMA.solution : type_of% @OMA.S_mse_380216.main :=
  fun π hP => OMA.W3013b.aux π hP
