import OMAStatements.S_mo_396694
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Comap

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace OMA.Mo396694

private abbrev Baire := ℕ → ℕ

private def cyl {n : ℕ} (p : Fin n → ℕ) : Set Baire :=
  {b | ∀ i : Fin n, b i = p i}

private theorem cyl_snoc {n : ℕ} (p : Fin n → ℕ) (b : Baire) :
    b ∈ cyl p ↔ ∃ k : ℕ, b ∈ cyl (Fin.snoc p k) := by
  constructor
  · intro hb
    refine ⟨b n, ?_⟩
    change ∀ i : Fin (n + 1), b i = Fin.snoc (α := fun _ => ℕ) p (b n) i
    exact Fin.lastCases (by simp) (fun i => by simpa using hb i)
  · rintro ⟨k, hk⟩ i
    simpa using hk i.castSucc

-- Measurable hulls preserve the countable branching outside a single null set.
private theorem analytic_null {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X}
    (hs : AnalyticSet s) (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  classical
  rw [AnalyticSet_def] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  let A (q : Σ n : ℕ, Fin n → ℕ) : Set X := f '' cyl q.2
  let H (q : Σ n : ℕ, Fin n → ℕ) := toMeasurable μ (A q) ∩ closure (A q)
  let child (q : Σ n : ℕ, Fin n → ℕ) (k : ℕ) : Σ n : ℕ, Fin n → ℕ :=
    ⟨q.1 + 1, Fin.snoc q.2 k⟩
  let U (q : Σ n : ℕ, Fin n → ℕ) := ⋃ k, H (child q k)
  have hH q : MeasurableSet (H q) :=
    (measurableSet_toMeasurable _ _).inter isClosed_closure.measurableSet
  have hAH q : A q ⊆ H q := subset_inter (subset_toMeasurable _ _) subset_closure
  have hAU q : A q ⊆ U q := by
    rintro x ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := (cyl_snoc q.2 b).mp hb
    exact mem_iUnion.2 ⟨k, hAH _ ⟨b, hk, rfl⟩⟩
  have hzero q : μ (H q \ U q) = 0 := by
    have hm : μ (H q ∩ U q) = μ (H q) := by
      apply le_antisymm (measure_mono inter_subset_left)
      exact (measure_mono (inter_subset_left : H q ⊆ toMeasurable μ (A q))).trans
        ((measure_toMeasurable _).le.trans (measure_mono (subset_inter (hAH q) (hAU q))))
    rw [show H q \ U q = H q \ (H q ∩ U q) by ext; simp]
    rw [measure_sdiff inter_subset_left
      ((hH q).inter (MeasurableSet.iUnion fun _ => hH _)).nullMeasurableSet
      (measure_ne_top μ _), hm, tsub_self]
  let q₀ : Σ n : ℕ, Fin n → ℕ := ⟨0, Fin.elim0⟩
  apply (hH q₀).nullMeasurableSet.congr
  have hg : ∀ᵐ x ∂μ, x ∉ ⋃ q, H q \ U q := by
    have hz : μ (⋃ q, H q \ U q) = 0 := measure_iUnion_null hzero
    exact ae_iff.2 (by simpa only [not_not, ofPred_mem_eq] using hz)
  filter_upwards [hg] with x hx
  apply propext
  change x ∈ H q₀ ↔ x ∈ range f
  refine ⟨?_, ?_⟩
  · intro hx₀
    have hnext (q : Σ n : ℕ, Fin n → ℕ) (hq : x ∈ H q) :
        ∃ k, x ∈ H (child q k) := by
      apply mem_iUnion.1
      by_contra hn
      exact hx (mem_iUnion.2 ⟨q, hq, hn⟩)
    let step (n : ℕ) (p : {p : Fin n → ℕ // x ∈ H ⟨n, p⟩}) :
        {p : Fin (n + 1) → ℕ // x ∈ H ⟨n + 1, p⟩} :=
      ⟨Fin.snoc p.1 (hnext _ p.2).choose, (hnext _ p.2).choose_spec⟩
    let p : (n : ℕ) → {p : Fin n → ℕ // x ∈ H ⟨n, p⟩} :=
      Nat.rec ⟨Fin.elim0, hx₀⟩ step
    let b : Baire := fun n => (p (n + 1)).1 (Fin.last n)
    have hprefix (n : ℕ) (i : Fin n) : b i = (p n).1 i := by
      induction n with
      | zero => exact Fin.elim0 i
      | succ n ih =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · refine (ih j).trans ?_
          change (p n).1 j = Fin.snoc (α := fun _ => ℕ) (p n).1
            (hnext _ (p n).2).choose j.castSucc
          rw [Fin.snoc_castSucc]
    refine ⟨b, ?_⟩
    by_contra hne
    obtain ⟨V, W, hV, hW, hbV, hxW, hd⟩ := t2_separation hne
    have hn : f ⁻¹' V ∈ 𝓝 b := (hV.preimage hf).mem_nhds hbV
    obtain ⟨_, ⟨c, n, rfl⟩, hbc, hsub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hn
    have hAV : A ⟨n, (p n).1⟩ ⊆ V := by
      rintro y ⟨d, hd', rfl⟩
      apply hsub
      rw [PiNat.mem_cylinder_iff] at hbc ⊢
      intro i hi
      exact (hd' ⟨i, hi⟩).trans ((hprefix n ⟨i, hi⟩).symm.trans (hbc i hi))
    have hxcl : x ∈ closure (A ⟨n, (p n).1⟩) := (p n).2.2
    obtain ⟨y, hyW, hyA⟩ := mem_closure_iff.1 hxcl W hW hxW
    exact Set.disjoint_left.mp hd (hAV hyA) hyW
  · rintro ⟨b, rfl⟩
    exact hAH q₀ ⟨b, fun i => Fin.elim0 i, rfl⟩

private abbrev Node := List ℕ
private abbrev Leaf := ℕ → Bool
private abbrev Code := Node → ℕ × Leaf
private abbrev Val := Node → Bool

private instance : BorelSpace (Code × Baire) := Prod.borelSpace
private instance : BorelSpace (Code × Val) := Prod.borelSpace

private theorem basis_exists :
    ∃ V : ℕ → Set (Code × Baire),
      (∀ n, IsOpen (V n)) ∧
      ∀ U : Set (Code × Baire), IsOpen U →
        ∀ x ∈ U, ∃ n, x ∈ V n ∧ V n ⊆ U := by
  obtain ⟨B, hc, _, hB⟩ := exists_countable_basis (Code × Baire)
  obtain ⟨V, hV⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨V, ?_, ?_⟩
  · intro n
    have hn : V n ∈ insert ∅ B := hV.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp hn with he | hb
    · rw [he]
      exact isOpen_empty
    · exact hB.isOpen hb
  · intro U hU x hx
    obtain ⟨S, hS, hxs, hsu⟩ := hB.isOpen_iff.1 hU x hx
    have hin : S ∈ range V := hV ▸ mem_insert_of_mem _ hS
    obtain ⟨n, rfl⟩ := hin
    exact ⟨n, hxs, hsu⟩

private noncomputable def basicOpen := basis_exists.choose

private def leaf (l : Leaf) (x : Code) : Prop :=
  ∃ b : Baire, ∀ n, l n = true → (x, b) ∉ basicOpen n

private theorem leaf_codes {s : Set Code} (hs : AnalyticSet s) :
    ∃ l : Leaf, ∀ x, leaf l x ↔ x ∈ s := by
  classical
  have hc : ∃ F : Set (Code × Baire), IsClosed F ∧ Prod.fst '' F = s := by
    rw [AnalyticSet_def] at hs
    rcases hs with rfl | ⟨f, hf, rfl⟩
    · exact ⟨∅, isClosed_empty, image_empty _⟩
    · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
      ext x
      constructor
      · rintro ⟨⟨y, b⟩, h, rfl⟩
        exact ⟨b, h.symm⟩
      · rintro ⟨b, rfl⟩
        exact ⟨(f b, b), rfl, rfl⟩
  obtain ⟨F, hF, hsF⟩ := hc
  refine ⟨fun n => decide (basicOpen n ⊆ Fᶜ), fun x => ?_⟩
  rw [← hsF]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨(x, b), ?_, rfl⟩
    by_contra hn
    obtain ⟨n, hmem, hsub⟩ :=
      basis_exists.choose_spec.2 Fᶜ hF.isOpen_compl (x, b) hn
    exact hb n (decide_eq_true hsub) hmem
  · rintro ⟨⟨y, b⟩, hyb, rfl⟩
    exact ⟨b, fun n hn hmem => of_decide_eq_true hn hmem hyb⟩

-- A node tests an analytic set, complements its first child, or takes a countable union.
private def rule (k : ℕ) (l : Prop) (v : Bool) (w : ℕ → Bool) : Prop :=
  (k = 0 → (v = true ↔ l)) ∧
  (k = 1 → (v = true ↔ w 0 = false)) ∧
  (k ≠ 0 → k ≠ 1 → (v = true ↔ ∃ n, w n = true))

private def valid (c x : Code) (v : Val) : Prop :=
  ∀ t : Node, rule (c t).1 (leaf (c t).2 x) (v t) (fun n => v (t ++ [n]))

private def represents (c : Code) (s : Set Code) : Prop :=
  ∀ x, (∃ v, valid c x v) ∧ (∀ v, valid c x v → (v [] = true ↔ x ∈ s))

private def graft {α : Type*} (a : α) (f : ℕ → Node → α) : Node → α
  | [] => a
  | k :: t => f k t

private theorem valid_graft {k : ℕ} {l : Leaf} {cs : ℕ → Code} {x : Code}
    {b : Bool} {vs : ℕ → Val} :
    valid (graft (k, l) cs) x (graft b vs) ↔
      rule k (leaf l x) b (fun n => vs n []) ∧ ∀ n, valid (cs n) x (vs n) := by
  constructor
  · intro h
    exact ⟨h [], fun n t => h (n :: t)⟩
  · rintro ⟨h, hs⟩ (⟨⟩ | ⟨n, t⟩)
    · exact h
    · exact hs n t

private theorem represents_graft {k : ℕ} {l : Leaf} {cs : ℕ → Code}
    {ss : ℕ → Set Code} {s : Set Code} (hs : ∀ i, represents (cs i) (ss i))
    (hr : ∀ x b w, (∀ i, w i = true ↔ x ∈ ss i) →
      (rule k (leaf l x) b w ↔ (b = true ↔ x ∈ s))) :
    represents (graft (k, l) cs) s := by
  classical
  intro x
  constructor
  · choose vs hv using fun n => (hs n x).1
    have hu n := (hs n x).2 (vs n) (hv n)
    refine ⟨graft (decide (x ∈ s)) vs, valid_graft.mpr ⟨?_, hv⟩⟩
    exact (hr x _ _ hu).mpr (by simp)
  · intro v hv
    let vs : ℕ → Val := fun n t => v (n :: t)
    have he : graft (v []) vs = v := by
      funext t
      cases t <;> rfl
    rw [← he] at hv
    obtain ⟨h, hv'⟩ := valid_graft.mp hv
    exact (hr x _ _ (fun n => (hs n x).2 _ (hv' n))).mp h

private theorem represents_leaf {s : Set Code} (hs : AnalyticSet s) :
    ∃ c, represents c s := by
  classical
  obtain ⟨l, hl⟩ := leaf_codes hs
  refine ⟨fun _ => (0, l), fun x => ⟨?_, ?_⟩⟩
  · exact ⟨fun _ => decide (leaf l x), fun _ => by simp [rule]⟩
  · intro v hv
    exact ((hv []).1 rfl).trans (hl x)

private theorem all_codes {s : Set Code}
    (hs : @MeasurableSet Code (MeasurableSpace.generateFrom {A | AnalyticSet A}) s) :
    ∃ c, represents c s := by
  classical
  refine MeasurableSpace.generateFrom_induction _ (fun s _ => ∃ c, represents c s)
    (fun s hs _ => represents_leaf hs) (represents_leaf analyticSet_empty) ?_ ?_ s hs
  · rintro t _ ⟨c, hc⟩
    refine ⟨graft (1, fun _ => false) (fun _ => c),
      represents_graft (ss := fun _ => t) (fun _ => hc) ?_⟩
    intro x b w hw
    have hfalse : w 0 = false ↔ x ∉ t := by
      rw [← hw 0]
      cases w 0 <;> simp
    simp [rule, hfalse]
  · intro t _ ht
    choose cs hcs using ht
    refine ⟨graft (2, fun _ => false) cs, represents_graft hcs ?_⟩
    intro x b w hw
    simp [rule, hw]

private theorem leaf_diag_null (t : Node) (μ : Measure Code) [IsFiniteMeasure μ] :
    NullMeasurableSet {c : Code | leaf (c t).2 c} μ := by
  let F : Set (Code × Baire) := {p | ∀ n, (p.1 t).2 n = true → p ∉ basicOpen n}
  have hF : MeasurableSet F := by
    change MeasurableSet {p : Code × Baire | ∀ n, (p.1 t).2 n = true → p ∉ basicOpen n}
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.imp ?_ ?_
    · exact measurableSet_eq_fun
        ((measurable_pi_apply n).comp
          (measurable_snd.comp ((measurable_pi_apply t).comp measurable_fst)))
        measurable_const
    · exact (basis_exists.choose_spec.1 n).measurableSet.compl
  have he : Prod.fst '' F = {c : Code | leaf (c t).2 c} := by
    ext c
    constructor
    · rintro ⟨⟨x, b⟩, hb, rfl⟩
      exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩
      exact ⟨(c, b), hb, rfl⟩
  rw [← he]
  exact analytic_null (hF.analyticSet.image_of_continuous continuous_fst) μ

private theorem measurable_rule {X : Type*} [MeasurableSpace X] {k : X → ℕ}
    {l : X → Prop} {v : X → Bool} {w : ℕ → X → Bool}
    (hk : Measurable k) (hl : MeasurableSet {x | l x})
    (hv : Measurable v) (hw : ∀ i, Measurable (w i)) :
    MeasurableSet {x | rule (k x) (l x) (v x) (fun i => w i x)} := by
  have h₀ : MeasurableSet {x | k x = 0} := measurableSet_eq_fun hk measurable_const
  have h₁ : MeasurableSet {x | k x = 1} := measurableSet_eq_fun hk measurable_const
  have hb : MeasurableSet {x | v x = true} := measurableSet_eq_fun hv measurable_const
  have hfalse : MeasurableSet {x | w 0 x = false} :=
    measurableSet_eq_fun (hw 0) measurable_const
  have hex : MeasurableSet {x | ∃ i, w i x = true} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_eq_fun (hw i) measurable_const
  exact (h₀.imp (hb.iff hl)).inter
    ((h₁.imp (hb.iff hfalse)).inter (h₀.compl.imp (h₁.compl.imp (hb.iff hex))))

private def diagonal : Set Code := {c | ¬ ∃ v, valid c c v ∧ v [] = true}

-- For a fixed measure, replace all diagonal leaf tests by Borel representatives.
private theorem diagonal_null (μ : Measure Code) [IsFiniteMeasure μ] :
    NullMeasurableSet diagonal μ := by
  let E (t : Node) := toMeasurable μ {c : Code | leaf (c t).2 c}
  let F : Set (Code × Val) :=
    {p | p.2 [] = true ∧ ∀ t : Node,
      rule (p.1 t).1 (p.1 ∈ E t) (p.2 t) (fun n => p.2 (t ++ [n]))}
  have hF : MeasurableSet F := by
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun ((measurable_pi_apply []).comp measurable_snd)
        measurable_const
    · change MeasurableSet {p : Code × Val | ∀ t : Node,
        rule (p.1 t).1 (p.1 ∈ E t) (p.2 t) (fun n => p.2 (t ++ [n]))}
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun t => measurable_rule
        (measurable_fst.comp ((measurable_pi_apply t).comp measurable_fst))
        ((measurableSet_toMeasurable _ _).preimage measurable_fst)
        ((measurable_pi_apply t).comp measurable_snd)
        (fun i => (measurable_pi_apply (t ++ [i])).comp measurable_snd)
  apply (analytic_null (hF.analyticSet.image_of_continuous continuous_fst) μ).compl.congr
  have hae : ∀ᵐ c ∂μ, ∀ t, c ∈ E t ↔ leaf (c t).2 c :=
    ae_all_iff.mpr fun t => (leaf_diag_null t μ).toMeasurable_ae_eq.mono
      fun _ h => iff_of_eq h
  filter_upwards [hae] with c hc
  apply propext
  change (c ∉ Prod.fst '' F) ↔ ¬ ∃ v, valid c c v ∧ v [] = true
  apply not_congr
  constructor
  · rintro ⟨⟨x, v⟩, ⟨hv, hr⟩, rfl⟩
    refine ⟨v, ?_, hv⟩
    intro t
    simpa only [hc t] using hr t
  · rintro ⟨v, hr, hv⟩
    refine ⟨(c, v), ⟨hv, fun t => ?_⟩, rfl⟩
    simpa only [hc t] using hr t

private theorem diagonal_not_generated :
    ¬ @MeasurableSet Code (MeasurableSpace.generateFrom {A | AnalyticSet A}) diagonal := by
  intro hm
  obtain ⟨c, hc⟩ := all_codes hm
  obtain ⟨⟨v, hv⟩, hu⟩ := hc c
  by_cases hd : c ∈ diagonal
  · exact hd ⟨v, hv, (hu v hv).mpr hd⟩
  · apply hd
    rintro ⟨w, hw, htrue⟩
    exact hd ((hu w hw).mp htrue)

private theorem analytic_preimage_real {f : Code → ℝ} (hf : Measurable f)
    {s : Set ℝ} (hs : AnalyticSet s) : AnalyticSet (f ⁻¹' s) := by
  rw [AnalyticSet_def] at hs
  rcases hs with rfl | ⟨g, hg, rfl⟩
  · simpa using (analyticSet_empty : AnalyticSet (∅ : Set Code))
  · let F : Set (Code × Baire) := {p | f p.1 = g p.2}
    have hF : MeasurableSet F :=
      measurableSet_eq_fun (hf.comp measurable_fst) (hg.measurable.comp measurable_snd)
    have he : Prod.fst '' F = f ⁻¹' range g := by
      ext x
      constructor
      · rintro ⟨⟨y, b⟩, hb, rfl⟩
        exact ⟨b, hb.symm⟩
      · rintro ⟨b, hb⟩
        exact ⟨(x, b), hb.symm, rfl⟩
    rw [← he]
    exact hF.analyticSet.image_of_continuous continuous_fst

end OMA.Mo396694

open OMA.Mo396694 in
theorem OMA.solution : type_of% @OMA.S_mo_396694.main := by
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real Code
  refine ⟨f '' diagonal, ?_, ?_⟩
  · intro μ hμ
    exact Measure.NullMeasurableSet.image f μ hf.injective
      (fun _ hs => (hf.measurableSet_image' hs).nullMeasurableSet)
      (diagonal_null (μ.comap f))
  · intro hs
    have hm : @Measurable Code ℝ
        (MeasurableSpace.generateFrom {A | AnalyticSet A})
        (MeasurableSpace.generateFrom {A | AnalyticSet A}) f :=
      @measurable_generateFrom Code ℝ (MeasurableSpace.generateFrom {A | AnalyticSet A})
        {A | AnalyticSet A} f fun _ h =>
          MeasurableSpace.measurableSet_generateFrom (analytic_preimage_real hf.measurable h)
    have ht := hm hs
    rw [preimage_image_eq _ hf.injective] at ht
    exact diagonal_not_generated ht
