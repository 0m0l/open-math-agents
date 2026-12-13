import OMAReductions.R_VaughtConjecture_vaught_conjecture_R1
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Continuum

-- Credit: @longvvy

/-!
# Morley's Theorem for Countable First-Order Theories (`VaughtConjecture.vaught_conjecture.R1.H1`)

Proves Morley's 1970 theorem: for every countable first-order language
`L : FirstOrder.Language.{0, 0}` and every theory `T : L.Theory`,
`numberOfCountableModels.{0, 0, 0} T ≤ ℵ₁ ∨ numberOfCountableModels.{0, 0, 0} T = 𝔠`.
-/

namespace OMA.P_VaughtConjecture_vaught_conjecture_R1_H1

open FirstOrder FirstOrder.Language VaughtConjecture Cardinal Ordinal Set Filter Topology
open scoped ENNReal Cardinal

/-! ### Part 1: Suslin Perfect-Image Theorem via CantorScheme -/

section PerfectImage

private lemma open_splitting_of_uncountable_image
    {α β : Type*} [MetricSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [T2Space β]
    {f : α → β} (hf : Continuous f)
    {U : Set α} (hU_open : IsOpen U) (hU_unc : ¬ (f '' U).Countable)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U₀ U₁ : Set α,
      (IsOpen U₀ ∧ ¬ (f '' U₀).Countable ∧ closure U₀ ⊆ U ∧ Metric.ediam U₀ ≤ ε) ∧
      (IsOpen U₁ ∧ ¬ (f '' U₁).Countable ∧ closure U₁ ⊆ U ∧ Metric.ediam U₁ ≤ ε) ∧
      Disjoint (f '' closure U₀) (f '' closure U₁) := by
  classical
  let K : Set α := {x ∈ U | ∀ V, IsOpen V → x ∈ V → ¬ (f '' (U ∩ V)).Countable}
  have hK_unc : ¬ (f '' K).Countable := by
    intro hKc
    obtain ⟨ℬ, hℬ_count, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis α
    let ℬ_small : Set (Set α) := {B ∈ ℬ | (f '' (U ∩ B)).Countable}
    have hsub : U \ K ⊆ ⋃ B ∈ ℬ_small, (U ∩ B) := by
      intro x ⟨hxU, hxnotK⟩
      have hex : ∃ V, IsOpen V ∧ x ∈ V ∧ (f '' (U ∩ V)).Countable := by
        by_contra h
        push Not at h
        exact hxnotK ⟨hxU, h⟩
      obtain ⟨V, hVopen, hxV, hVcount⟩ := hex
      obtain ⟨B, hBℬ, hxB, hBV⟩ := hℬ_basis.exists_subset_of_mem_open hxV hVopen
      refine Set.mem_biUnion (show B ∈ ℬ_small from ⟨hBℬ, ?_⟩) ⟨hxU, hxB⟩
      exact hVcount.mono (Set.image_mono (Set.inter_subset_inter_right U hBV))
    have hdiff_c : (f '' (U \ K)).Countable := by
      have hsmall_c : ℬ_small.Countable := hℬ_count.mono (fun B (hB : B ∈ ℬ_small) => hB.1)
      refine (hsmall_c.biUnion fun B (hB : B ∈ ℬ_small) => hB.2).mono ?_
      rw [← Set.image_iUnion₂]
      exact Set.image_mono hsub
    have hU_eq : f '' U = (f '' K) ∪ (f '' (U \ K)) := by
      rw [← Set.image_union, Set.union_sdiff_cancel (fun x hx => hx.1)]
    exact hU_unc (hU_eq ▸ hKc.union hdiff_c)
  have htwo : ∃ x₀ ∈ K, ∃ x₁ ∈ K, f x₀ ≠ f x₁ := by
    by_contra h
    push Not at h
    apply hK_unc
    have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he => hK_unc (by simp [he])
    obtain ⟨x₀, hx₀⟩ := hK_ne
    refine (Set.countable_singleton (f x₀)).mono ?_
    rintro _ ⟨x₁, hx₁, rfl⟩
    exact Set.mem_singleton_iff.mpr (h x₁ hx₁ x₀ hx₀)
  obtain ⟨x₀, hx₀K, x₁, hx₁K, hne⟩ := htwo
  obtain ⟨W₀, W₁, hW₀_open, hW₁_open, hx₀W₀, hx₁W₁, hWdisj⟩ := t2_separation hne
  have mk_ball : ∀ x ∈ K, ∀ W : Set β, IsOpen W → f x ∈ W →
      ∃ V : Set α, IsOpen V ∧ ¬ (f '' V).Countable ∧ closure V ⊆ U ∧
        closure V ⊆ f ⁻¹' W ∧ Metric.ediam V ≤ ε := by
    intro x hxK W hWopen hfxW
    have hUW_open : IsOpen (U ∩ f ⁻¹' W) := hU_open.inter (hWopen.preimage hf)
    have hxUW : x ∈ U ∩ f ⁻¹' W := ⟨hxK.1, hfxW⟩
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hUW_open x hxUW
    obtain ⟨δ_real, hδ_pos, hδ_lt_r, hδ_lt_eps⟩ :
        ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ENNReal.ofReal (2 * δ) ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hεtop
      · exact ⟨r / 2, half_pos hrpos, half_lt_self hrpos, le_top⟩
      · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        let δ := min (r / 2) (ε.toReal / 4)
        have hδpos : 0 < δ := lt_min (half_pos hrpos) (by positivity)
        refine ⟨δ, hδpos, (min_le_left _ _).trans_lt (half_lt_self hrpos), ?_⟩
        calc ENNReal.ofReal (2 * δ) ≤ ENNReal.ofReal (ε.toReal) := by
              apply ENNReal.ofReal_le_ofReal
              have hle : δ ≤ ε.toReal / 4 := min_le_right _ _
              linarith
          _ = ε := ENNReal.ofReal_toReal hεtop
    refine ⟨Metric.ball x δ_real, Metric.isOpen_ball, ?_, ?_, ?_, ?_⟩
    · have hcb : Metric.ball x δ_real ⊆ U :=
        (Metric.ball_subset_ball hδ_lt_r.le).trans (hrsub.trans Set.inter_subset_left)
      have heq : U ∩ Metric.ball x δ_real = Metric.ball x δ_real := Set.inter_eq_right.mpr hcb
      rw [← heq]
      exact hxK.2 (Metric.ball x δ_real) Metric.isOpen_ball (Metric.mem_ball_self hδ_pos)
    · exact (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball hδ_lt_r)).trans (hrsub.trans Set.inter_subset_left)
    · exact (Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball hδ_lt_r)).trans (hrsub.trans Set.inter_subset_right)
    · calc Metric.ediam (Metric.ball x δ_real)
          ≤ 2 * ENNReal.ofReal δ_real := by
            rw [← Metric.eball_ofReal]
            exact Metric.ediam_eball_le
        _ = ENNReal.ofReal (2 * δ_real) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ε := hδ_lt_eps
  obtain ⟨U₀, hU₀_open, hU₀_unc, hU₀_sub, hU₀_W, hU₀_diam⟩ := mk_ball x₀ hx₀K W₀ hW₀_open hx₀W₀
  obtain ⟨U₁, hU₁_open, hU₁_unc, hU₁_sub, hU₁_W, hU₁_diam⟩ := mk_ball x₁ hx₁K W₁ hW₁_open hx₁W₁
  refine ⟨U₀, U₁, ⟨hU₀_open, hU₀_unc, hU₀_sub, hU₀_diam⟩,
    ⟨hU₁_open, hU₁_unc, hU₁_sub, hU₁_diam⟩, ?_⟩
  refine Disjoint.mono ?_ ?_ hWdisj
  · rintro _ ⟨a, ha, rfl⟩; exact hU₀_W ha
  · rintro _ ⟨a, ha, rfl⟩; exact hU₁_W ha

private theorem continuous_exists_nat_bool_injection_of_uncountable_range
    {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [TopologicalSpace β] [T2Space β]
    {f : α → β} (hf : Continuous f) (hunc : ¬ (Set.range f).Countable) :
    ∃ g : (ℕ → Bool) → α, Function.Injective (f ∘ g) := by
  classical
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable α
  obtain ⟨u, -, upos', hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have upos := fun n => (upos' n).1
  let BigOpen := {U : Set α // IsOpen U ∧ ¬ (f '' U).Countable}
  choose U0 U1 h0 h1 hdisj using
    fun (U : BigOpen) (n : ℕ) =>
      open_splitting_of_uncountable_image hf U.2.1 U.2.2 (upos n)
  have huniv_unc : ¬ (f '' (Set.univ : Set α)).Countable := by
    simpa [Set.image_univ] using hunc
  let DP : List Bool → BigOpen := fun l => by
    induction l with
    | nil => exact ⟨Set.univ, isOpen_univ, huniv_unc⟩
    | cons a l ih =>
      cases a
      · exact ⟨U0 ih (l.length + 1), (h0 ih _).1, (h0 ih _).2.1⟩
      · exact ⟨U1 ih (l.length + 1), (h1 ih _).1, (h1 ih _).2.1⟩
  let D : List Bool → Set α := fun l => (DP l).1
  have hanti : CantorScheme.ClosureAntitone D := by
    intro l a
    cases a
    · exact (h0 (DP l) (l.length + 1)).2.2.1
    · exact (h1 (DP l) (l.length + 1)).2.2.1
  have hdiam : CantorScheme.VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · simp
    rw [Filter.eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) => ?_⟩
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
    dsimp [D, DP, PiNat.res]
    cases x n
    · exact le_of_le_of_eq (h0 (DP (PiNat.res x n)) ((PiNat.res x n).length + 1)).2.2.2
        (by rw [PiNat.res_length])
    · exact le_of_le_of_eq (h1 (DP (PiNat.res x n)) ((PiNat.res x n).length + 1)).2.2.2
        (by rw [PiNat.res_length])
  have hnonempty : ∀ l, (D l).Nonempty := by
    intro l
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact (DP l).2.2 (by simp [D, hne])
  have hdom : ∀ x : ℕ → Bool, x ∈ (CantorScheme.inducedMap D).1 := fun x => by
    rw [hanti.map_of_vanishingDiam hdiam hnonempty]
    exact Set.mem_univ _
  refine ⟨fun x => (CantorScheme.inducedMap D).2 ⟨x, hdom x⟩, ?_⟩
  intro x y hxy
  by_contra hne
  have hex : ∃ n, x n ≠ y n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let n := Nat.find hex
  have hn_ne : x n ≠ y n := Nat.find_spec hex
  have hres_eq : PiNat.res x n = PiNat.res y n := by
    have hpref : ∀ m ≤ n, PiNat.res x m = PiNat.res y m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ j ihj =>
        simp only [PiNat.res]
        have hj : x j = y j := by
          by_contra hc
          exact Nat.find_min hex (by omega) hc
        rw [hj, ihj (by omega)]
    exact hpref n le_rfl
  let l := PiNat.res x n
  have hgx : (CantorScheme.inducedMap D).2 ⟨x, hdom x⟩ ∈ closure (D (x n :: l)) := by
    have hm := CantorScheme.map_mem (A := D) ⟨x, hdom x⟩ (n + 1)
    exact subset_closure hm
  have hgy : (CantorScheme.inducedMap D).2 ⟨y, hdom y⟩ ∈ closure (D (y n :: l)) := by
    have hm := CantorScheme.map_mem (A := D) ⟨y, hdom y⟩ (n + 1)
    rw [PiNat.res, ← hres_eq] at hm
    exact subset_closure hm
  have hfx_mem : f ((CantorScheme.inducedMap D).2 ⟨x, hdom x⟩) ∈ f '' closure (D (x n :: l)) :=
    ⟨_, hgx, rfl⟩
  have hfy_mem : f ((CantorScheme.inducedMap D).2 ⟨y, hdom y⟩) ∈ f '' closure (D (y n :: l)) :=
    ⟨_, hgy, rfl⟩
  have hdisj_xy : Disjoint (f '' closure (D (x n :: l))) (f '' closure (D (y n :: l))) := by
    cases hx : x n <;> cases hy : y n
    · exact (hn_ne (hx.trans hy.symm)).elim
    · exact hdisj (DP l) (l.length + 1)
    · exact (hdisj (DP l) (l.length + 1)).symm
    · exact (hn_ne (hx.trans hy.symm)).elim
  have hxy' : f ((CantorScheme.inducedMap D).2 ⟨x, hdom x⟩) =
      f ((CantorScheme.inducedMap D).2 ⟨y, hdom y⟩) := hxy
  rw [hxy'] at hfx_mem
  exact Set.disjoint_left.mp hdisj_xy hfx_mem hfy_mem

end PerfectImage

/-! ### Part 2: Structure Space `Str L C` and Borel Measurability -/

section StructureSpace

variable (L : FirstOrder.Language.{0, 0}) (C : Type 0)

abbrev FunIdx : Type 0 := Σ n : ℕ, L.Functions n × (Fin n → C)
abbrev RelIdx : Type 0 := Σ n : ℕ, L.Relations n × (Fin n → C)
abbrev Str : Type 0 := (FunIdx L C → C) × (RelIdx L C → Bool)

variable {L C}

def Str.toStructure (S : Str L C) : L.Structure C where
  funMap f x := S.1 ⟨_, f, x⟩
  RelMap r x := S.2 ⟨_, r, x⟩ = true

noncomputable def ofStructure (M : L.Structure C) : Str L C :=
  (fun p => @Structure.funMap L C M p.1 p.2.1 p.2.2,
   fun p => @decide (@Structure.RelMap L C M p.1 p.2.1 p.2.2) (Classical.dec _))

lemma ofStructure_toStructure_equiv (M : L.Structure C) :
    Nonempty (@FirstOrder.Language.Equiv L C C (ofStructure M).toStructure M) := by
  refine ⟨@FirstOrder.Language.Equiv.mk L C C (ofStructure M).toStructure M (_root_.Equiv.refl C)
    (fun _ _ => rfl) ?_⟩
  intro n r x
  change (@Structure.RelMap L C M n r x) ↔
    (@decide (@Structure.RelMap L C M n r x) (Classical.dec _) = true)
  simp

section CountableIdx

variable [Countable L.Symbols] [Countable C]

private lemma countable_functions_sigma : Countable (Σ n, L.Functions n) :=
  Function.Injective.countable (f := (Sum.inl : (Σ n, L.Functions n) → L.Symbols)) Sum.inl_injective

private lemma countable_relations_sigma : Countable (Σ n, L.Relations n) :=
  Function.Injective.countable (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective

private lemma countable_functions (n : ℕ) : Countable (L.Functions n) := by
  haveI := countable_functions_sigma (L := L)
  exact Function.Injective.countable (f := fun f : L.Functions n => (⟨n, f⟩ : Σ m, L.Functions m))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)

private lemma countable_relations (n : ℕ) : Countable (L.Relations n) := by
  haveI := countable_relations_sigma (L := L)
  exact Function.Injective.countable (f := fun r : L.Relations n => (⟨n, r⟩ : Σ m, L.Relations m))
    (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)

private lemma countable_funIdx : Countable (FunIdx L C) := by
  haveI := countable_functions (L := L)
  infer_instance

private lemma countable_relIdx : Countable (RelIdx L C) := by
  haveI := countable_relations (L := L)
  infer_instance

end CountableIdx

private lemma polishSpace_of_countable_discrete (α : Type*)
    [TopologicalSpace α] [Countable α] [DiscreteTopology α] : PolishSpace α := by
  haveI : SecondCountableTopology α := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace α :=
    TopologicalSpace.IsCompletelyMetrizableSpace.discrete
  exact ⟨⟩

section PolishStr

variable [Countable L.Symbols] [Countable C] [TopologicalSpace C] [DiscreteTopology C] [PolishSpace C]

lemma polishSpace_str : PolishSpace (Str L C) := by
  haveI : Countable (FunIdx L C) := countable_funIdx
  haveI : Countable (RelIdx L C) := countable_relIdx
  haveI : PolishSpace Bool := polishSpace_of_countable_discrete Bool
  haveI : SecondCountableTopology (Str L C) := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Str L C) := inferInstance
  exact ⟨⟩

private lemma continuous_eval_discrete {I X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace I] [DiscreteTopology I] :
    Continuous (fun p : (I → X) × I => p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g, idx⟩
  have h1 : IsOpen ((fun p : (I → X) × I => p.1 idx) ⁻¹' ({g idx} : Set X)) :=
    (isOpen_discrete ({g idx} : Set X)).preimage ((continuous_apply idx).comp continuous_fst)
  have h2 : IsOpen ((Prod.snd : (I → X) × I → I) ⁻¹' ({idx} : Set I)) :=
    (isOpen_discrete ({idx} : Set I)).preimage continuous_snd
  rw [ContinuousAt, tendsto_nhds]
  intro s hs hmem
  refine Filter.mem_of_superset ((h1.inter h2).mem_nhds ⟨rfl, rfl⟩) ?_
  rintro ⟨g', idx'⟩ ⟨hg', hidx'⟩
  have hg'' : g' idx = g idx := hg'
  have hidx'' : idx' = idx := hidx'
  simpa [hidx'', hg''] using hmem

private lemma continuous_realize_term_gen {α : Type*} (v : α → C) (t : L.Term α) :
    Continuous (fun S : Str L C => @Term.realize L C S.toStructure α v t) := by
  letI : TopologicalSpace (FunIdx L C) := ⊥
  haveI : DiscreteTopology (FunIdx L C) := ⟨rfl⟩
  induction t with
  | var i => simpa [Term.realize] using continuous_const
  | func f ts ih =>
    have hts : Continuous (fun S : Str L C => fun i => @Term.realize L C S.toStructure α v (ts i)) :=
      continuous_pi ih
    have hpack : Continuous (fun x : Fin _ → C => (⟨_, f, x⟩ : FunIdx L C)) :=
      continuous_of_discreteTopology
    have hidx : Continuous (fun S : Str L C =>
        (⟨_, f, fun i => @Term.realize L C S.toStructure α v (ts i)⟩ : FunIdx L C)) :=
      hpack.comp hts
    exact continuous_eval_discrete.comp (continuous_fst.prodMk hidx)

lemma measurableSet_realize_boundedFormula {k l : ℕ} (φ : L.BoundedFormula (Fin k) l) :
    letI : MeasurableSpace (Str L C) := borel (Str L C)
    ∀ (a : Fin k → C) (xs : Fin l → C),
      MeasurableSet {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ φ a xs} := by
  letI : TopologicalSpace (RelIdx L C) := ⊥
  haveI : DiscreteTopology (RelIdx L C) := ⟨rfl⟩
  letI : MeasurableSpace (Str L C) := borel (Str L C)
  haveI : BorelSpace (Str L C) := ⟨rfl⟩
  induction φ with
  | falsum =>
    intro a xs
    simp [BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro a xs
    have hcl : IsClosed {S : Str L C |
        @Term.realize L C S.toStructure _ (Sum.elim a xs) t₁ =
        @Term.realize L C S.toStructure _ (Sum.elim a xs) t₂} :=
      isClosed_eq (continuous_realize_term_gen (Sum.elim a xs) t₁)
        (continuous_realize_term_gen (Sum.elim a xs) t₂)
    simpa [BoundedFormula.Realize] using hcl.measurableSet
  | rel r ts =>
    intro a xs
    have hts : Continuous (fun S : Str L C =>
        fun i => @Term.realize L C S.toStructure _ (Sum.elim a xs) (ts i)) :=
      continuous_pi fun i => continuous_realize_term_gen (Sum.elim a xs) (ts i)
    have hpack : Continuous (fun x : Fin _ → C => (⟨_, r, x⟩ : RelIdx L C)) :=
      continuous_of_discreteTopology
    have hidx : Continuous (fun S : Str L C =>
        (⟨_, r, fun i => @Term.realize L C S.toStructure _ (Sum.elim a xs) (ts i)⟩ : RelIdx L C)) :=
      hpack.comp hts
    have hcomp : Continuous (fun S : Str L C =>
        S.2 ⟨_, r, fun i => @Term.realize L C S.toStructure _ (Sum.elim a xs) (ts i)⟩) :=
      continuous_eval_discrete.comp (continuous_snd.prodMk hidx)
    have hcl : IsClosed {S : Str L C |
        S.2 ⟨_, r, fun i => @Term.realize L C S.toStructure _ (Sum.elim a xs) (ts i)⟩ = true} :=
      isClosed_eq hcomp continuous_const
    exact hcl.measurableSet
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro a xs
    have heq : {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ (φ₁.imp φ₂) a xs} =
        {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ φ₁ a xs}ᶜ ∪
        {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ φ₂ a xs} := by
      ext S
      simp [BoundedFormula.Realize, imp_iff_not_or]
    rw [heq]
    exact (ih₁ a xs).compl.union (ih₂ a xs)
  | all φ ih =>
    intro a xs
    have heq : {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ φ.all a xs} =
        ⋂ c : C, {S : Str L C | @BoundedFormula.Realize L C S.toStructure _ _ φ a (Fin.snoc xs c)} := by
      ext S
      simp [BoundedFormula.Realize]
    rw [heq]
    exact MeasurableSet.iInter fun c => ih a (Fin.snoc xs c)

lemma measurableSet_realize_formula {k : ℕ} (φ : L.Formula (Fin k)) (a : Fin k → C) :
    letI : MeasurableSpace (Str L C) := borel (Str L C)
    MeasurableSet {S : Str L C | @Formula.Realize L C S.toStructure _ φ a} :=
  measurableSet_realize_boundedFormula φ a Fin.elim0

lemma measurableSet_realize_sentence (σ : L.Sentence) :
    letI : MeasurableSpace (Str L C) := borel (Str L C)
    MeasurableSet {S : Str L C | @Sentence.Realize L C S.toStructure σ} := by
  letI : MeasurableSpace (Str L C) := borel (Str L C)
  let σ' : L.Formula (Fin 0) := σ.relabel (fun x : Empty => x.elim)
  have heq : {S : Str L C | @Sentence.Realize L C S.toStructure σ} =
      {S : Str L C | @Formula.Realize L C S.toStructure _ σ' Fin.elim0} := by
    ext S
    simp only [Set.mem_setOf_eq, Sentence.Realize, σ', Formula.realize_relabel]
    have h1 : (Fin.elim0 ∘ (fun x : Empty => x.elim) : Empty → C) = default :=
      funext fun e => e.elim
    rw [h1]
  rw [heq]
  exact measurableSet_realize_formula σ' Fin.elim0

def ModSet (L : FirstOrder.Language.{0, 0}) (C : Type 0) (T : L.Theory) : Set (Str L C) :=
  {S : Str L C | @Theory.Model L C S.toStructure T}

lemma measurableSet_modSet (T : L.Theory) :
    letI : MeasurableSpace (Str L C) := borel (Str L C)
    MeasurableSet (ModSet L C T) := by
  letI : MeasurableSpace (Str L C) := borel (Str L C)
  haveI : Countable L.Sentence := inferInstance
  have hTcount : T.Countable := Set.to_countable T
  have heq : ModSet L C T = ⋂ σ ∈ T, {S : Str L C | @Sentence.Realize L C S.toStructure σ} := by
    ext S
    simp [ModSet, Theory.model_iff]
  rw [heq]
  exact MeasurableSet.biInter hTcount fun σ _ => measurableSet_realize_sentence σ

end PolishStr

end StructureSpace

/-! ### Part 3: Transfinite Back-and-Forth Equivalence & Scott's Isomorphism Theorem -/

section BackForth

variable {L : FirstOrder.Language.{0, 0}} {C : Type 0} {T : L.Theory}

def BackForth (L : FirstOrder.Language.{0, 0}) (C : Type 0) (T : L.Theory)
    (α : Ordinal.{0}) : ∀ {k : ℕ}, (ModSet L C T × (Fin k → C)) → (ModSet L C T × (Fin k → C)) → Prop :=
  fun {k} x y =>
    (∀ (φ : L.Formula (Fin k)),
      (@Formula.Realize L C x.1.1.toStructure _ φ x.2 ↔
       @Formula.Realize L C y.1.1.toStructure _ φ y.2)) ∧
    ∀ (β : Ordinal.{0}), β < α →
      (∀ c : C, ∃ d : C, BackForth L C T β (x.1, Fin.snoc x.2 c) (y.1, Fin.snoc y.2 d)) ∧
      (∀ d : C, ∃ c : C, BackForth L C T β (x.1, Fin.snoc x.2 c) (y.1, Fin.snoc y.2 d))
termination_by α

lemma backForth_iff (α : Ordinal.{0}) {k : ℕ}
    (x y : ModSet L C T × (Fin k → C)) :
    BackForth L C T α x y ↔
      (∀ (φ : L.Formula (Fin k)),
        (@Formula.Realize L C x.1.1.toStructure _ φ x.2 ↔
         @Formula.Realize L C y.1.1.toStructure _ φ y.2)) ∧
      ∀ (β : Ordinal.{0}), β < α →
        (∀ c : C, ∃ d : C, BackForth L C T β (x.1, Fin.snoc x.2 c) (y.1, Fin.snoc y.2 d)) ∧
        (∀ d : C, ∃ c : C, BackForth L C T β (x.1, Fin.snoc x.2 c) (y.1, Fin.snoc y.2 d)) := by
  rw [BackForth]

lemma BackForth.refl (α : Ordinal.{0}) : ∀ {k : ℕ} (x : ModSet L C T × (Fin k → C)),
    BackForth L C T α x x := by
  induction α using Ordinal.induction with
  | h α ih =>
    intro k x
    rw [backForth_iff]
    exact ⟨fun _ => Iff.rfl, fun β hβ => ⟨fun c => ⟨c, ih β hβ _⟩, fun d => ⟨d, ih β hβ _⟩⟩⟩

lemma BackForth.symm {α : Ordinal.{0}} : ∀ {k : ℕ} {x y : ModSet L C T × (Fin k → C)},
    BackForth L C T α x y → BackForth L C T α y x := by
  induction α using Ordinal.induction with
  | h α ih =>
    intro k x y h
    rw [backForth_iff] at h ⊢
    refine ⟨fun φ => (h.1 φ).symm, fun β hβ => ?_⟩
    obtain ⟨hf, hb⟩ := h.2 β hβ
    exact ⟨fun c => let ⟨d, hd⟩ := hb c; ⟨d, ih β hβ hd⟩,
           fun d => let ⟨c, hc⟩ := hf d; ⟨c, ih β hβ hc⟩⟩

lemma BackForth.trans {α : Ordinal.{0}} : ∀ {k : ℕ} {x y z : ModSet L C T × (Fin k → C)},
    BackForth L C T α x y → BackForth L C T α y z → BackForth L C T α x z := by
  induction α using Ordinal.induction with
  | h α ih =>
    intro k x y z hxy hyz
    rw [backForth_iff] at hxy hyz ⊢
    refine ⟨fun φ => (hxy.1 φ).trans (hyz.1 φ), fun β hβ => ?_⟩
    obtain ⟨hf1, hb1⟩ := hxy.2 β hβ
    obtain ⟨hf2, hb2⟩ := hyz.2 β hβ
    refine ⟨fun c => ?_, fun e => ?_⟩
    · obtain ⟨d, hd⟩ := hf1 c
      obtain ⟨e, he⟩ := hf2 d
      exact ⟨e, ih β hβ hd he⟩
    · obtain ⟨d, hd⟩ := hb2 e
      obtain ⟨c, hc⟩ := hb1 d
      exact ⟨c, ih β hβ hc hd⟩

lemma BackForth.mono {α β : Ordinal.{0}} (hβα : β ≤ α) {k : ℕ}
    {x y : ModSet L C T × (Fin k → C)} (h : BackForth L C T α x y) :
    BackForth L C T β x y := by
  rw [backForth_iff] at h ⊢
  exact ⟨h.1, fun γ hγ => h.2 γ (lt_of_lt_of_le hγ hβα)⟩

def backForthSetoid (L : FirstOrder.Language.{0, 0}) (C : Type 0) (T : L.Theory)
    (α : Ordinal.{0}) (k : ℕ) : Setoid (ModSet L C T × (Fin k → C)) where
  r := BackForth L C T α
  iseqv := ⟨BackForth.refl α, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

private def langEquivToEquiv {L : FirstOrder.Language} {M N : Type*}
    {sM : L.Structure M} {sN : L.Structure N}
    (e : @FirstOrder.Language.Equiv L M N sM sN) : M ≃ N :=
  letI : L.Structure M := sM
  letI : L.Structure N := sN
  e.toEquiv

private def langEquivComp {L : FirstOrder.Language} {M N P : Type*}
    {sM : L.Structure M} {sN : L.Structure N} {sP : L.Structure P}
    (e₂ : @FirstOrder.Language.Equiv L N P sN sP)
    (e₁ : @FirstOrder.Language.Equiv L M N sM sN) :
    @FirstOrder.Language.Equiv L M P sM sP :=
  letI : L.Structure M := sM
  letI : L.Structure N := sN
  letI : L.Structure P := sP
  e₂.comp e₁

private lemma equiv_realize_formula {L : FirstOrder.Language} {M N : Type*}
    {sM : L.Structure M} {sN : L.Structure N}
    (e : @FirstOrder.Language.Equiv L M N sM sN) {α : Type*} (φ : L.Formula α) (v : α → M) :
    @Formula.Realize L N sN α φ (langEquivToEquiv e ∘ v) ↔ @Formula.Realize L M sM α φ v := by
  letI : L.Structure M := sM
  letI : L.Structure N := sN
  exact StrongHomClass.realize_formula e φ

private lemma equiv_theory_model {L : FirstOrder.Language} {M N : Type*}
    {sM : L.Structure M} {sN : L.Structure N}
    (e : @FirstOrder.Language.Equiv L M N sM sN) {T : L.Theory}
    (hM : @Theory.Model L M sM T) :
    @Theory.Model L N sN T := by
  letI : L.Structure M := sM
  letI : L.Structure N := sN
  haveI : M ⊨ T := hM
  exact StrongHomClass.theory_model e

private lemma ord_lt_add_one (γ : Ordinal.{0}) : γ < γ + 1 := by
  simpa using (add_lt_add_iff_left γ).mpr (zero_lt_one' Ordinal.{0})

private lemma ord_left_le_add (α β : Ordinal.{0}) : α ≤ α + β := by
  simpa using (add_le_add_iff_left α).mpr (Ordinal.zero_le β)

lemma BackForth.of_equiv {M N : ModSet L C T}
    (e : @FirstOrder.Language.Equiv L C C M.1.toStructure N.1.toStructure)
    (α : Ordinal.{0}) : ∀ {k : ℕ} (a : Fin k → C),
    BackForth L C T α (M, a) (N, langEquivToEquiv e ∘ a) := by
  induction α using Ordinal.induction with
  | h α ih =>
    intro k a
    rw [backForth_iff]
    refine ⟨fun φ => ?_, fun β hβ => ⟨fun c => ?_, fun d => ?_⟩⟩
    · exact (equiv_realize_formula e φ a).symm
    · refine ⟨langEquivToEquiv e c, ?_⟩
      have hsnoc : (langEquivToEquiv e : C → C) ∘ Fin.snoc a c =
          Fin.snoc ((langEquivToEquiv e : C → C) ∘ a) (langEquivToEquiv e c) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      rw [← hsnoc]
      exact ih β hβ (Fin.snoc a c)
    · refine ⟨(langEquivToEquiv e).symm d, ?_⟩
      have hsnoc : (langEquivToEquiv e : C → C) ∘ Fin.snoc a ((langEquivToEquiv e).symm d) =
          Fin.snoc ((langEquivToEquiv e : C → C) ∘ a) d := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      rw [← hsnoc]
      exact ih β hβ (Fin.snoc a ((langEquivToEquiv e).symm d))

private lemma walk_back {M N : ModSet L C T} :
    ∀ (k : ℕ) (γ : Ordinal.{0}),
      BackForth L C T (γ + (k : Ordinal.{0})) (M, Fin.elim0) (N, Fin.elim0) →
      ∀ b : Fin k → C, ∃ a : Fin k → C, BackForth L C T γ (M, a) (N, b) := by
  intro k
  induction k with
  | zero =>
    intro γ h b
    refine ⟨Fin.elim0, ?_⟩
    rw [Subsingleton.elim b Fin.elim0]
    simpa using h
  | succ k ih =>
    intro γ h b
    have heq_ord : (γ + 1) + (k : Ordinal.{0}) = γ + ((k + 1 : ℕ) : Ordinal.{0}) := by
      rw [add_assoc]
      congr 1
      norm_cast
      omega
    rw [← heq_ord] at h
    obtain ⟨a₀, ha₀⟩ := ih (γ + 1) h (Fin.init b)
    obtain ⟨c, hc⟩ := ((backForth_iff _ _ _).mp ha₀).2 γ (ord_lt_add_one γ) |>.2 (b (Fin.last k))
    refine ⟨Fin.snoc a₀ c, ?_⟩
    simpa only [Fin.snoc_init_self] using hc

/-- If `M` has Scott rank `α` and `BackForth (α + ω) (M, ![]) (N, ![])`, then `M ≃[L] N`. -/
private lemma equiv_of_scott_rank [Countable C] [Nonempty C]
    {M N : ModSet L C T} {α : Ordinal.{0}}
    (hscott : ∀ (k : ℕ) (a a' : Fin k → C),
      BackForth L C T α (M, a) (M, a') → BackForth L C T (α + 1) (M, a) (M, a'))
    (heqv : BackForth L C T (α + Ordinal.omega0) (M, Fin.elim0) (N, Fin.elim0)) :
    Nonempty (@FirstOrder.Language.Equiv L C C M.1.toStructure N.1.toStructure) := by
  classical
  have hup : ∀ (k : ℕ) (a b : Fin k → C),
      BackForth L C T α (M, a) (N, b) → BackForth L C T (α + 1) (M, a) (N, b) := by
    intro k a b hab
    have hlt : α + 1 + (k : Ordinal.{0}) < α + Ordinal.omega0 := by
      rw [add_assoc]
      have h1k : (1 : Ordinal.{0}) + (k : Ordinal.{0}) = ((1 + k : ℕ) : Ordinal.{0}) := by norm_cast
      rw [h1k]
      exact (add_lt_add_iff_left α).mpr (Ordinal.nat_lt_omega0 (1 + k))
    obtain ⟨a', ha'⟩ := walk_back k (α + 1) (heqv.mono hlt.le) b
    have hMM : BackForth L C T α (M, a) (M, a') :=
      hab.trans (ha'.mono (ord_lt_add_one α).le).symm
    exact (hscott k a a' hMM).trans ha'
  obtain ⟨enum, henum⟩ := exists_surjective_nat C
  -- Build a chain of tuples `(a n, b n : Fin (2 * n) → C)` with `BackForth α (M, a n) (N, b n)`
  let Stage (n : ℕ) := {p : (Fin (2 * n) → C) × (Fin (2 * n) → C) // BackForth L C T α (M, p.1) (N, p.2)}
  let step : ∀ n, Stage n → Stage (n + 1) := fun n st => by
    have h1 := hup (2 * n) st.1.1 st.1.2 st.2
    have hforth := ((backForth_iff _ _ _).mp h1).2 α (ord_lt_add_one α) |>.1 (enum n)
    let d : C := Classical.choose hforth
    have hd : BackForth L C T α (M, Fin.snoc st.1.1 (enum n)) (N, Fin.snoc st.1.2 d) :=
      Classical.choose_spec hforth
    have h2 := hup (2 * n + 1) _ _ hd
    have hback := ((backForth_iff _ _ _).mp h2).2 α (ord_lt_add_one α) |>.2 (enum n)
    let c : C := Classical.choose hback
    have hc : BackForth L C T α
        (M, Fin.snoc (Fin.snoc st.1.1 (enum n)) c)
        (N, Fin.snoc (Fin.snoc st.1.2 d) (enum n)) :=
      Classical.choose_spec hback
    exact ⟨(Fin.snoc (Fin.snoc st.1.1 (enum n)) c, Fin.snoc (Fin.snoc st.1.2 d) (enum n)), hc⟩
  let chain : ∀ n, Stage n := fun n =>
    Nat.rec ⟨(Fin.elim0, Fin.elim0), heqv.mono (ord_left_le_add α Ordinal.omega0)⟩ step n
  let a : ∀ n, Fin (2 * n) → C := fun n => (chain n).1.1
  let b : ∀ n, Fin (2 * n) → C := fun n => (chain n).1.2
  have hchain : ∀ n, BackForth L C T α (M, a n) (N, b n) := fun n => (chain n).2
  have ha_step : ∀ n (i : Fin (2 * n)), a (n + 1) ⟨i.1, by omega⟩ = a n i := by
    intro n i
    have hi : i.1 < 2 * n := i.isLt
    dsimp only [a, chain, step]
    simp [Fin.snoc, show i.1 < 2 * n + 1 by omega, hi]
  have hb_step : ∀ n (i : Fin (2 * n)), b (n + 1) ⟨i.1, by omega⟩ = b n i := by
    intro n i
    have hi : i.1 < 2 * n := i.isLt
    dsimp only [b, chain, step]
    simp [Fin.snoc, show i.1 < 2 * n + 1 by omega, hi]
  have ha_mono : ∀ {m n} (hmn : m ≤ n) (i : Fin (2 * m)),
      a n ⟨i.1, by omega⟩ = a m i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hmk' : m ≤ k := hmk
      have hi : i.1 < 2 * k := Nat.lt_of_lt_of_le i.isLt (Nat.mul_le_mul_left 2 hmk')
      rw [ha_step k ⟨i.1, hi⟩, ih i]
  have hb_mono : ∀ {m n} (hmn : m ≤ n) (i : Fin (2 * m)),
      b n ⟨i.1, by omega⟩ = b m i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hmk' : m ≤ k := hmk
      have hi : i.1 < 2 * k := Nat.lt_of_lt_of_le i.isLt (Nat.mul_le_mul_left 2 hmk')
      rw [hb_step k ⟨i.1, hi⟩, ih i]
  have ha_hit : ∀ x : C, ∃ n, ∃ i : Fin (2 * n), a n i = x := by
    intro x
    obtain ⟨n, rfl⟩ := henum x
    refine ⟨n + 1, ⟨2 * n, by omega⟩, ?_⟩
    dsimp only [a, chain, step]
    simp [Fin.snoc]
  have hb_hit : ∀ y : C, ∃ n, ∃ i : Fin (2 * n), b n i = y := by
    intro y
    obtain ⟨n, rfl⟩ := henum y
    refine ⟨n + 1, ⟨2 * n + 1, by omega⟩, ?_⟩
    dsimp only [b, chain, step]
    simp [Fin.snoc]
  -- Atomic equality preservation across stages
  have heq_iff : ∀ {m n} (i : Fin (2 * m)) (j : Fin (2 * n)),
      a m i = a n j ↔ b m i = b n j := by
    intro m n i j
    let K := max m n
    let iK : Fin (2 * K) := ⟨i.1, by omega⟩
    let jK : Fin (2 * K) := ⟨j.1, by omega⟩
    have hiA : a K iK = a m i := ha_mono (le_max_left m n) i
    have hjA : a K jK = a n j := ha_mono (le_max_right m n) j
    have hiB : b K iK = b m i := hb_mono (le_max_left m n) i
    have hjB : b K jK = b n j := hb_mono (le_max_right m n) j
    rw [← hiA, ← hjA, ← hiB, ← hjB]
    have h0 := ((backForth_iff _ _ _).mp (hchain K)).1
      ((Term.var iK : L.Term (Fin (2 * K))).equal (Term.var jK))
    simpa [Formula.Realize, BoundedFormula.Realize, Term.equal, Term.realize] using h0
  let f : C → C := fun x =>
    let n := Classical.choose (ha_hit x)
    let i := Classical.choose (Classical.choose_spec (ha_hit x))
    b n i
  have hf_eq : ∀ {n} (i : Fin (2 * n)), f (a n i) = b n i := by
    intro n i
    dsimp [f]
    set m := Classical.choose (ha_hit (a n i))
    set j := Classical.choose (Classical.choose_spec (ha_hit (a n i)))
    have hj : a m j = a n i := Classical.choose_spec (Classical.choose_spec (ha_hit (a n i)))
    exact (heq_iff j i).mp hj
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨m, i, rfl⟩ := ha_hit x
      obtain ⟨n, j, rfl⟩ := ha_hit y
      rw [hf_eq i, hf_eq j] at hxy
      exact (heq_iff i j).mpr hxy
    · intro y
      obtain ⟨n, i, rfl⟩ := hb_hit y
      exact ⟨a n i, hf_eq i⟩
  let e : C ≃ C := _root_.Equiv.ofBijective f hf_bij
  have he_eq : ∀ {n} (i : Fin (2 * n)), e (a n i) = b n i := fun i => hf_eq i
  refine ⟨@FirstOrder.Language.Equiv.mk L C C M.1.toStructure N.1.toStructure e ?_ ?_⟩
  · intro k fn xs
    -- Find common stage covering all `xs j` and `M.funMap fn xs`
    let y : C := @Structure.funMap L C M.1.toStructure k fn xs
    choose ns is his using fun j : Fin k => ha_hit (xs j)
    obtain ⟨ny, iy, hiy⟩ := ha_hit y
    let K : ℕ := max ny (Finset.univ.sup ns)
    have hK_le : ∀ j : Fin k, ns j ≤ K := fun j =>
      (Finset.le_sup (f := ns) (Finset.mem_univ j)).trans (le_max_right _ _)
    let idx : Fin k → Fin (2 * K) := fun j => ⟨(is j).1, by have := hK_le j; omega⟩
    let idy : Fin (2 * K) := ⟨iy.1, by have : ny ≤ K := le_max_left _ _; omega⟩
    have hidxA : ∀ j, a K (idx j) = xs j := fun j => (ha_mono (hK_le j) (is j)).trans (his j)
    have hidyA : a K idy = y := (ha_mono (le_max_left _ _) iy).trans hiy
    let φ : L.Formula (Fin (2 * K)) :=
      (Term.func fn (fun j => Term.var (idx j))).equal (Term.var idy)
    have hM : @Formula.Realize L C M.1.toStructure _ φ (a K) := by
      simp [φ, Formula.Realize, BoundedFormula.Realize, Term.equal, Term.realize, hidxA, hidyA, y]
    have hN : @Formula.Realize L C N.1.toStructure _ φ (b K) :=
      (((backForth_iff _ _ _).mp (hchain K)).1 φ).mp hM
    simp only [φ, Formula.Realize, BoundedFormula.Realize, Term.equal, Term.realize,
      Sum.elim_inl] at hN
    have hleft : e y = b K idy := by rw [← hidyA, he_eq]
    have harg : (fun j => e (xs j)) = (fun j => b K (idx j)) := by
      funext j; rw [← hidxA j, he_eq]
    change e y = @Structure.funMap L C N.1.toStructure k fn (fun j => e (xs j))
    rw [hleft, harg]
    simpa [Term.realize] using hN.symm
  · intro k r xs
    choose ns is his using fun j : Fin k => ha_hit (xs j)
    let K : ℕ := Finset.univ.sup ns
    have hK_le : ∀ j : Fin k, ns j ≤ K := fun j => Finset.le_sup (f := ns) (Finset.mem_univ j)
    let idx : Fin k → Fin (2 * K) := fun j => ⟨(is j).1, by have := hK_le j; omega⟩
    have hidxA : ∀ j, a K (idx j) = xs j := fun j => (ha_mono (hK_le j) (is j)).trans (his j)
    let φ : L.Formula (Fin (2 * K)) :=
      BoundedFormula.rel r (fun j => Term.var (Sum.inl (idx j)))
    have hiff := ((backForth_iff _ _ _).mp (hchain K)).1 φ
    have harg : (fun j => e (xs j)) = (fun j => b K (idx j)) := by
      funext j; rw [← hidxA j, he_eq]
    simpa [φ, Formula.Realize, BoundedFormula.Realize, Term.realize, hidxA, harg,
      Function.comp_def] using hiff.symm

/-- Every model on a countable carrier `C` has a countable Scott rank `< ω₁`. -/
private lemma exists_scott_rank [Countable C] (M : ModSet L C T) :
    ∃ α : Ordinal.{0}, α < (Cardinal.aleph 1).ord ∧
      ∀ (k : ℕ) (a a' : Fin k → C),
        BackForth L C T α (M, a) (M, a') → BackForth L C T (α + 1) (M, a) (M, a') := by
  classical
  let omega1 : Ordinal.{0} := (Cardinal.aleph 1).ord
  let Idx := Σ k : ℕ, (Fin k → C) × (Fin k → C)
  haveI : Countable Idx := inferInstance
  let f : Idx → Ordinal.{0} := fun p =>
    if h : ∃ β < omega1, ¬ BackForth L C T β (M, p.2.1) (M, p.2.2) then
      Classical.choose h
    else 0
  have hf_lt : ∀ p : Idx, f p < omega1 := by
    intro p
    dsimp [f]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  have hcard : #Idx < Cardinal.aleph 1 :=
    lt_of_le_of_lt (Cardinal.mk_le_aleph0) (by
      rw [← Cardinal.aleph_zero]
      exact Cardinal.aleph_lt_aleph.mpr (by simp))
  have hsup_lt : (⨆ p : Idx, f p) < omega1 :=
    Cardinal.iSup_lt_ord_of_isRegular Cardinal.isRegular_aleph_one hcard hf_lt
  refine ⟨⨆ p : Idx, f p, hsup_lt, ?_⟩
  intro k a a' hα
  have hsucc_lt : (⨆ p : Idx, f p) + 1 < omega1 := by
    have hlt_card : ((⨆ p : Idx, f p) + 1).card < Cardinal.aleph 1 := by
      have h1 : (⨆ p : Idx, f p).card < Cardinal.aleph 1 :=
        Cardinal.lt_ord.mp hsup_lt
      rw [Ordinal.card_add, Ordinal.card_one]
      exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) h1
        (lt_of_lt_of_le (Cardinal.one_lt_aleph0) (Cardinal.aleph0_le_aleph 1))
    exact Cardinal.lt_ord.mpr hlt_card
  by_contra hnot
  let p : Idx := ⟨k, a, a'⟩
  have hex : ∃ β < omega1, ¬ BackForth L C T β (M, p.2.1) (M, p.2.2) :=
    ⟨(⨆ p : Idx, f p) + 1, hsucc_lt, hnot⟩
  have hfp_not : ¬ BackForth L C T (f p) (M, a) (M, a') := by
    dsimp [f]
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).2
  have hle : f p ≤ ⨆ q : Idx, f q := Ordinal.le_iSup f p
  exact hfp_not (hα.mono hle)

end BackForth

/-! ### Part 4: Morley Dichotomy for a Fixed Countable Carrier `C` -/

section FixedCarrier

variable {L : FirstOrder.Language.{0, 0}} [Countable L.Symbols]
variable {C : Type 0} [Countable C] [Nonempty C]
variable {T : L.Theory}

private def isoSetoid (L : FirstOrder.Language.{0, 0}) (C : Type 0) (T : L.Theory) :
    Setoid (ModSet L C T) where
  r M N := Nonempty (@FirstOrder.Language.Equiv L C C M.1.toStructure N.1.toStructure)
  iseqv :=
    ⟨fun M => ⟨@FirstOrder.Language.Equiv.refl L C M.1.toStructure⟩,
     fun {M N} ⟨e⟩ => ⟨@FirstOrder.Language.Equiv.symm L C C M.1.toStructure N.1.toStructure e⟩,
     fun {M N P} ⟨e₁⟩ ⟨e₂⟩ => ⟨langEquivComp e₂ e₁⟩⟩

private lemma countable_Iio_of_lt_omega1 {α : Ordinal.{0}} (hα : α < (Cardinal.aleph 1).ord) :
    Countable {β : Ordinal.{0} // β < α} := by
  have hcard : #{β : Ordinal.{0} // β < α} ≤ (ℵ₀ : Cardinal.{1}) := by
    have h1 : #{β : Ordinal.{0} // β < α} = Cardinal.lift.{1, 0} α.card :=
      Ordinal.mk_Iio_ordinal α
    rw [h1, ← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.mpr (Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_ord.mp hα))
  exact Cardinal.mk_le_aleph0_iff.mp hcard

private lemma add_omega0_lt_omega1 {α : Ordinal.{0}} (hα : α < (Cardinal.aleph 1).ord) :
    α + Ordinal.omega0 < (Cardinal.aleph 1).ord := by
  apply Cardinal.lt_ord.mpr
  rw [Ordinal.card_add, Ordinal.card_omega0]
  have h1 : α.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp hα
  have h2 : (ℵ₀ : Cardinal.{0}) < Cardinal.aleph 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by simp)
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) h1 h2

private lemma backForth_of_heq_uLift {L : FirstOrder.Language.{0, 0}} {C : Type 0} {T : L.Theory}
    {α₁ α₂ : Ordinal.{0}} (hα : α₁ = α₂) {x y : ModSet L C T × (Fin 0 → C)}
    (hq : HEq
      (ULift.up.{1, 0} (Quotient.mk (backForthSetoid L C T (α₁ + Ordinal.omega0) 0) x))
      (ULift.up.{1, 0} (Quotient.mk (backForthSetoid L C T (α₂ + Ordinal.omega0) 0) y))) :
    BackForth L C T (α₁ + Ordinal.omega0) x y := by
  subst hα
  exact Quotient.exact (ULift.up.inj (eq_of_heq hq))

private lemma measurable_exists_polish_continuous
    {α β : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [T2Space β] [MeasurableSpace β] [BorelSpace β]
    {f : α → β} (hf : Measurable f) :
    ∃ t' : TopologicalSpace α, @Continuous α β t' _ f ∧ @PolishSpace α t' := by
  letI := upgradeStandardBorel α
  obtain ⟨t', -, hcont, hpolish⟩ := Measurable.exists_continuous hf
  exact ⟨t', hcont, hpolish⟩

/-- Fixed-carrier Morley dichotomy: for any fixed countable nonempty carrier `C`,
the number of isomorphism classes of models of `T` on `C` is either `≤ ℵ₁` or `≥ 𝔠`. -/
private theorem morley_fixed_carrier (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (C : Type 0) [Countable C] [Nonempty C] [TopologicalSpace C] [DiscreteTopology C] [PolishSpace C]
    (T : L.Theory) :
    #(Quotient (isoSetoid L C T)) ≤ Cardinal.aleph 1 ∨
      Cardinal.continuum ≤ #(Quotient (isoSetoid L C T)) := by
  classical
  let omega1 : Ordinal.{0} := (Cardinal.aleph 1).ord
  by_cases hall : ∀ α : Ordinal.{0}, α < omega1 → ∀ k : ℕ,
      Countable (Quotient (backForthSetoid L C T α k))
  · -- Case 1: All α-type spaces for α < omega1 are countable ⇒ at most ℵ₁ isomorphism classes
    left
    let Target : Type 1 := Σ (a : {α : Ordinal.{0} // α < omega1}),
      ULift.{1, 0} (Quotient (backForthSetoid L C T (a.1 + Ordinal.omega0) 0))
    have hTarget_le : #Target ≤ Cardinal.aleph.{1} 1 := by
      rw [Cardinal.mk_sigma]
      have hsum : (Cardinal.sum fun a : {α : Ordinal.{0} // α < omega1} =>
          #(ULift.{1, 0} (Quotient (backForthSetoid L C T (a.1 + Ordinal.omega0) 0)))) ≤
          Cardinal.sum (fun _ : {α : Ordinal.{0} // α < omega1} => (ℵ₀ : Cardinal.{1})) := by
        apply Cardinal.sum_le_sum
        intro a
        haveI := hall (a.1 + Ordinal.omega0) (add_omega0_lt_omega1 a.2) 0
        rw [Cardinal.mk_uLift, ← Cardinal.lift_aleph0.{1, 0}]
        exact Cardinal.lift_le.mpr Cardinal.mk_le_aleph0
      refine hsum.trans ?_
      rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      have hcard_Iio : #{α : Ordinal.{0} // α < omega1} = Cardinal.aleph.{1} 1 := by
        have h1 : #{α : Ordinal.{0} // α < omega1} = Cardinal.lift.{1, 0} omega1.card :=
          Ordinal.mk_Iio_ordinal omega1
        rw [h1, Cardinal.card_ord]
        simp
      rw [hcard_Iio, Cardinal.mul_eq_max (Cardinal.aleph0_le_aleph 1) le_rfl]
      exact max_le le_rfl (Cardinal.aleph0_le_aleph 1)
    let inv : Quotient (isoSetoid L C T) → Target := fun q =>
      let M := Quotient.out q
      let α := Classical.choose (exists_scott_rank M)
      let hα := (Classical.choose_spec (exists_scott_rank M)).1
      ⟨⟨α, hα⟩, ULift.up (Quotient.mk (backForthSetoid L C T (α + Ordinal.omega0) 0) (M, Fin.elim0))⟩
    have hinv_inj : Function.Injective inv := by
      intro q₁ q₂ heq
      set M₁ := Quotient.out q₁
      set M₂ := Quotient.out q₂
      set α₁ := Classical.choose (exists_scott_rank M₁)
      set α₂ := Classical.choose (exists_scott_rank M₂)
      have hspec₁ := Classical.choose_spec (exists_scott_rank M₁)
      have hαeq : α₁ = α₂ := by
        have := congrArg Sigma.fst heq
        exact congrArg Subtype.val this
      have hq : HEq
          (ULift.up.{1, 0} (Quotient.mk (backForthSetoid L C T (α₁ + Ordinal.omega0) 0) (M₁, Fin.elim0)))
          (ULift.up.{1, 0} (Quotient.mk (backForthSetoid L C T (α₂ + Ordinal.omega0) 0) (M₂, Fin.elim0))) :=
        (Sigma.mk.inj_iff.mp heq).2
      have hbf : BackForth L C T (α₁ + Ordinal.omega0) (M₁, Fin.elim0) (M₂, Fin.elim0) :=
        backForth_of_heq_uLift hαeq hq
      have hiso := equiv_of_scott_rank hspec₁.2 hbf
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hiso
    have hlift : Cardinal.lift.{1, 0} #(Quotient (isoSetoid L C T)) ≤
        Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) := by
      have h1 : Cardinal.lift.{1, 0} #(Quotient (isoSetoid L C T)) ≤ #Target := by
        simpa using Cardinal.lift_mk_le_lift_mk_of_injective hinv_inj
      refine h1.trans (hTarget_le.trans ?_)
      simp
    exact Cardinal.lift_le.mp hlift
  · -- Case 2: Some α < omega1 has an uncountable type space ⇒ continuum many isomorphism classes
    right
    push Not at hall
    let S_ord : Set Ordinal.{0} :=
      {α : Ordinal.{0} | α < omega1 ∧ ∃ k : ℕ, ¬ Countable (Quotient (backForthSetoid L C T α k))}
    have hS_ne : S_ord.Nonempty := by
      obtain ⟨α₀, hα₀, k₀, hunc⟩ := hall
      exact ⟨α₀, hα₀, k₀, not_countable_iff.mpr hunc⟩
    let α : Ordinal.{0} := WellFounded.min Ordinal.lt_wf S_ord hS_ne
    have hα_spec : α ∈ S_ord := WellFounded.min_mem Ordinal.lt_wf S_ord hS_ne
    have hα_lt : α < omega1 := hα_spec.1
    have hbelow : ∀ β : Ordinal.{0}, β < α → ∀ k : ℕ,
        Countable (Quotient (backForthSetoid L C T β k)) := by
      intro β hβα k
      by_contra hnc
      exact WellFounded.not_lt_min Ordinal.lt_wf S_ord (x := β) ⟨hβα.trans hα_lt, k, hnc⟩ hβα
    -- Equip Str L C with its Polish/Borel structure, and ModSet L C T with subspace Borel structure
    haveI : PolishSpace (Str L C) := polishSpace_str
    letI : MeasurableSpace (Str L C) := borel (Str L C)
    haveI : BorelSpace (Str L C) := ⟨rfl⟩
    have hModMeas : MeasurableSet (ModSet L C T) := measurableSet_modSet T
    haveI : StandardBorelSpace (ModSet L C T) := hModMeas.standardBorel
    -- Helper: formula realization on ModSet L C T is measurable
    have hform_meas : ∀ {k : ℕ} (φ : L.Formula (Fin k)) (a : Fin k → C),
        MeasurableSet {M : ModSet L C T | @Formula.Realize L C M.1.toStructure _ φ a} := by
      intro k φ a
      exact measurable_subtype_coe (measurableSet_realize_formula φ a)
    -- Step 2a: For all β < α, every BackForth β equivalence class fiber is MeasurableSet
    have hbf_meas : ∀ β : Ordinal.{0}, β < α → ∀ {k : ℕ} (a : Fin k → C)
        (q : Quotient (backForthSetoid L C T β k)),
        MeasurableSet {M : ModSet L C T |
          Quotient.mk (backForthSetoid L C T β k) (M, a) = q} := by
      intro β
      induction β using Ordinal.induction with
      | h β ih =>
        intro hβα k a q
        obtain ⟨⟨N, b⟩, rfl⟩ := Quotient.exists_rep q
        have h0_meas : MeasurableSet {M : ModSet L C T |
            ∀ φ : L.Formula (Fin k),
              @Formula.Realize L C M.1.toStructure _ φ a ↔
              @Formula.Realize L C N.1.toStructure _ φ b} := by
          haveI : Countable (L.Formula (Fin k)) := inferInstance
          have heq : {M : ModSet L C T | ∀ φ : L.Formula (Fin k),
                @Formula.Realize L C M.1.toStructure _ φ a ↔
                @Formula.Realize L C N.1.toStructure _ φ b} =
              ⋂ φ : L.Formula (Fin k),
                if @Formula.Realize L C N.1.toStructure _ φ b then
                  {M : ModSet L C T | @Formula.Realize L C M.1.toStructure _ φ a}
                else
                  {M : ModSet L C T | @Formula.Realize L C M.1.toStructure _ φ a}ᶜ := by
            ext M
            simp only [Set.mem_setOf_eq, Set.mem_iInter]
            refine forall_congr' fun φ => ?_
            split_ifs with hN <;> simp [hN]
          rw [heq]
          refine MeasurableSet.iInter fun φ => ?_
          split_ifs
          · exact hform_meas φ a
          · exact (hform_meas φ a).compl
        have hβ_lt_ω₁ : β < omega1 := hβα.trans hα_lt
        haveI : Countable {γ : Ordinal.{0} // γ < β} := countable_Iio_of_lt_omega1 hβ_lt_ω₁
        have heq_main : {M : ModSet L C T |
              Quotient.mk (backForthSetoid L C T β k) (M, a) =
              Quotient.mk (backForthSetoid L C T β k) (N, b)} =
            {M : ModSet L C T | ∀ φ : L.Formula (Fin k),
              @Formula.Realize L C M.1.toStructure _ φ a ↔
              @Formula.Realize L C N.1.toStructure _ φ b} ∩
            ⋂ (γ : {γ : Ordinal.{0} // γ < β}),
              ⋂ (q' : Quotient (backForthSetoid L C T γ.1 (k + 1))),
                if (∃ d : C, Quotient.mk (backForthSetoid L C T γ.1 (k + 1)) (N, Fin.snoc b d) = q') then
                  ⋃ c : C, {M : ModSet L C T |
                    Quotient.mk (backForthSetoid L C T γ.1 (k + 1)) (M, Fin.snoc a c) = q'}
                else
                  (⋃ c : C, {M : ModSet L C T |
                    Quotient.mk (backForthSetoid L C T γ.1 (k + 1)) (M, Fin.snoc a c) = q'})ᶜ := by
          ext M
          simp only [Set.mem_setOf_eq, Quotient.eq, Set.mem_inter_iff, Set.mem_iInter]
          change BackForth L C T β (M, a) (N, b) ↔ _
          rw [backForth_iff]
          refine and_congr Iff.rfl ?_
          constructor
          · intro h γ q'
            obtain ⟨hf, hb⟩ := h γ.1 γ.2
            split_ifs with hex
            · obtain ⟨d, rfl⟩ := hex
              obtain ⟨c, hc⟩ := hb d
              exact Set.mem_iUnion.mpr ⟨c, Quotient.sound hc⟩
            · intro hmem
              obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hmem
              obtain ⟨d, hd⟩ := hf c
              exact hex ⟨d, (Quotient.sound hd.symm).trans hc⟩
          · intro h γ hγ
            refine ⟨fun c => ?_, fun d => ?_⟩
            · let q' := Quotient.mk (backForthSetoid L C T γ (k + 1)) (M, Fin.snoc a c)
              have hq' := h ⟨γ, hγ⟩ q'
              by_cases hex : ∃ d : C, Quotient.mk (backForthSetoid L C T γ (k + 1)) (N, Fin.snoc b d) = q'
              · obtain ⟨d, hd⟩ := hex
                exact ⟨d, (Quotient.exact hd).symm⟩
              · rw [if_neg hex] at hq'
                exact (hq' (Set.mem_iUnion.mpr ⟨c, rfl⟩)).elim
            · let q' := Quotient.mk (backForthSetoid L C T γ (k + 1)) (N, Fin.snoc b d)
              have hq' := h ⟨γ, hγ⟩ q'
              rw [if_pos ⟨d, rfl⟩] at hq'
              obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hq'
              exact ⟨c, Quotient.exact hc⟩
        rw [heq_main]
        refine h0_meas.inter (MeasurableSet.iInter fun γ => ?_)
        haveI : Countable (Quotient (backForthSetoid L C T γ.1 (k + 1))) :=
          hbelow γ.1 (γ.2.trans hβα) (k + 1)
        refine MeasurableSet.iInter fun q' => ?_
        have hunion : MeasurableSet (⋃ c : C, {M : ModSet L C T |
            Quotient.mk (backForthSetoid L C T γ.1 (k + 1)) (M, Fin.snoc a c) = q'}) :=
          MeasurableSet.iUnion fun c => ih γ.1 γ.2 (γ.2.trans hβα) (Fin.snoc a c) q'
        split_ifs
        · exact hunion
        · exact hunion.compl
    -- Step 2b: Pick k and fixed tuple a : Fin k → C whose α-classes are uncountable
    obtain ⟨k, hk_unc⟩ := hα_spec.2
    have hex_a : ∃ a : Fin k → C,
        ¬ (Set.range (fun M : ModSet L C T =>
          Quotient.mk (backForthSetoid L C T α k) (M, a))).Countable := by
      by_contra hall_c
      push Not at hall_c
      apply hk_unc
      have hcov : (Set.univ : Set (Quotient (backForthSetoid L C T α k))) =
          ⋃ a : Fin k → C, Set.range (fun M : ModSet L C T =>
            Quotient.mk (backForthSetoid L C T α k) (M, a)) := by
        ext q
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
        obtain ⟨⟨M, a⟩, rfl⟩ := Quotient.exists_rep q
        exact ⟨a, M, rfl⟩
      have huniv_c : (Set.univ : Set (Quotient (backForthSetoid L C T α k))).Countable := by
        rw [hcov]
        exact Set.countable_iUnion hall_c
      exact Set.countable_univ_iff.mp huniv_c
    obtain ⟨a, ha_unc⟩ := hex_a
    -- Step 2c: Build Borel signature map Φ : ModSet L C T → W (second-countable T2 space)
    haveI : Countable {γ : Ordinal.{0} // γ < α} := countable_Iio_of_lt_omega1 hα_lt
    haveI : Countable (L.Formula (Fin k)) := inferInstance
    let WIdx : Type 1 :=
      L.Formula (Fin k) ⊕
        Σ (γ : {γ : Ordinal.{0} // γ < α}), Quotient (backForthSetoid L C T γ.1 (k + 1))
    haveI : Countable WIdx := by
      haveI : ∀ γ : {γ : Ordinal.{0} // γ < α},
          Countable (Quotient (backForthSetoid L C T γ.1 (k + 1))) :=
        fun γ => hbelow γ.1 γ.2 (k + 1)
      infer_instance
    let W := WIdx → Bool
    let Φ : ModSet L C T → W := fun M idx =>
      match idx with
      | Sum.inl φ => @decide (@Formula.Realize L C M.1.toStructure _ φ a) (Classical.dec _)
      | Sum.inr ⟨γ, q'⟩ =>
        @decide (∃ c : C, Quotient.mk (backForthSetoid L C T γ.1 (k + 1)) (M, Fin.snoc a c) = q')
          (Classical.dec _)
    have hΦ_eq_iff : ∀ M N : ModSet L C T,
        Φ M = Φ N ↔ BackForth L C T α (M, a) (N, a) := by
      intro M N
      rw [funext_iff, backForth_iff]
      constructor
      · intro h
        refine ⟨fun φ => ?_, fun γ hγ => ?_⟩
        · have hφ := h (Sum.inl φ)
          simpa [Φ] using hφ
        · refine ⟨fun c => ?_, fun d => ?_⟩
          · let q' := Quotient.mk (backForthSetoid L C T γ (k + 1)) (M, Fin.snoc a c)
            have hq' := h (Sum.inr ⟨⟨γ, hγ⟩, q'⟩)
            have hlhs : Φ M (Sum.inr ⟨⟨γ, hγ⟩, q'⟩) = true := by
              simp [Φ, q']
            rw [hlhs] at hq'
            have hrhs : ∃ d : C, Quotient.mk (backForthSetoid L C T γ (k + 1)) (N, Fin.snoc a d) = q' := by
              simpa [Φ] using hq'.symm
            obtain ⟨d, hd⟩ := hrhs
            exact ⟨d, (Quotient.exact hd).symm⟩
          · let q' := Quotient.mk (backForthSetoid L C T γ (k + 1)) (N, Fin.snoc a d)
            have hq' := h (Sum.inr ⟨⟨γ, hγ⟩, q'⟩)
            have hrhs : Φ N (Sum.inr ⟨⟨γ, hγ⟩, q'⟩) = true := by
              simp [Φ, q']
            rw [hrhs] at hq'
            have hlhs : ∃ c : C, Quotient.mk (backForthSetoid L C T γ (k + 1)) (M, Fin.snoc a c) = q' := by
              simpa [Φ] using hq'
            obtain ⟨c, hc⟩ := hlhs
            exact ⟨c, Quotient.exact hc⟩
      · intro ⟨h0, hstep⟩ idx
        cases idx with
        | inl φ =>
          simp only [Φ, decide_eq_decide]
          exact h0 φ
        | inr p =>
          rcases p with ⟨⟨γ, hγ⟩, q'⟩
          obtain ⟨hf, hb⟩ := hstep γ hγ
          simp only [Φ, decide_eq_decide]
          constructor
          · rintro ⟨c, rfl⟩
            obtain ⟨d, hd⟩ := hf c
            exact ⟨d, Quotient.sound hd.symm⟩
          · rintro ⟨d, rfl⟩
            obtain ⟨c, hc⟩ := hb d
            exact ⟨c, Quotient.sound hc⟩
    have hΦ_meas : Measurable Φ := by
      rw [measurable_pi_iff]
      intro idx
      apply measurable_to_countable'
      intro b
      cases b
      · -- preimage of false is complement of preimage of true
        have htrue : MeasurableSet (Φ ⁻¹' {w : W | w idx = true}) := by
          cases idx with
          | inl φ =>
            have : (Φ ⁻¹' {w : W | w (Sum.inl φ) = true}) =
                {M : ModSet L C T | @Formula.Realize L C M.1.toStructure _ φ a} := by
              ext M; simp [Φ]
            rw [this]; exact hform_meas φ a
          | inr p =>
            rcases p with ⟨⟨γ, hγ⟩, q'⟩
            have : (Φ ⁻¹' {w : W | w (Sum.inr ⟨⟨γ, hγ⟩, q'⟩) = true}) =
                ⋃ c : C, {M : ModSet L C T |
                  Quotient.mk (backForthSetoid L C T γ (k + 1)) (M, Fin.snoc a c) = q'} := by
              ext M; simp [Φ]
            rw [this]
            exact MeasurableSet.iUnion fun c => hbf_meas γ hγ (Fin.snoc a c) q'
        have hcomp : (fun M => Φ M idx) ⁻¹' {false} = (Φ ⁻¹' {w : W | w idx = true})ᶜ := by
          ext M; simp
        rw [hcomp]
        exact htrue.compl
      · cases idx with
        | inl φ =>
          have : (fun M => Φ M (Sum.inl φ)) ⁻¹' {true} =
              {M : ModSet L C T | @Formula.Realize L C M.1.toStructure _ φ a} := by
            ext M; simp [Φ]
          rw [this]; exact hform_meas φ a
        | inr p =>
          rcases p with ⟨⟨γ, hγ⟩, q'⟩
          have : (fun M => Φ M (Sum.inr ⟨⟨γ, hγ⟩, q'⟩)) ⁻¹' {true} =
              ⋃ c : C, {M : ModSet L C T |
                Quotient.mk (backForthSetoid L C T γ (k + 1)) (M, Fin.snoc a c) = q'} := by
            ext M; simp [Φ]
          rw [this]
          exact MeasurableSet.iUnion fun c => hbf_meas γ hγ (Fin.snoc a c) q'
    have hΦ_unc : ¬ (Set.range Φ).Countable := by
      intro hc
      apply ha_unc
      let ψ : Set.range Φ → Quotient (backForthSetoid L C T α k) := fun y =>
        Quotient.mk (backForthSetoid L C T α k) (Classical.choose y.2, a)
      have hsub : Set.range (fun M : ModSet L C T =>
            Quotient.mk (backForthSetoid L C T α k) (M, a)) ⊆ Set.range ψ := by
        rintro _ ⟨M, rfl⟩
        refine ⟨⟨Φ M, M, rfl⟩, ?_⟩
        dsimp [ψ]
        have heq := Classical.choose_spec (show ∃ N : ModSet L C T, Φ N = Φ M from ⟨M, rfl⟩)
        exact Quotient.sound ((hΦ_eq_iff _ _).mp heq)
      haveI : Countable (Set.range Φ) := hc.to_subtype
      exact (Set.countable_range ψ).mono hsub
    -- Step 2d: Upgrade StandardBorelSpace (ModSet L C T) to PolishSpace, make Φ continuous
    haveI : SecondCountableTopology W := inferInstance
    haveI : T2Space W := inferInstance
    haveI : BorelSpace W := inferInstance
    obtain ⟨t', hΦ_cont, ht'_polish⟩ := measurable_exists_polish_continuous hΦ_meas
    obtain ⟨g, hg_inj⟩ :=
      @continuous_exists_nat_bool_injection_of_uncountable_range (ModSet L C T) W t' ht'_polish _ _ Φ hΦ_cont hΦ_unc
    -- Step 2e: Countable isomorphism fibers give continuum ≤ #Q
    let proj : (ℕ → Bool) → Quotient (isoSetoid L C T) := fun η =>
      Quotient.mk (isoSetoid L C T) (g η)
    have hfiber_le : ∀ q : Quotient (isoSetoid L C T),
        #({η : ℕ → Bool // proj η = q}) ≤ ℵ₀ := by
      intro q
      obtain ⟨M₀, rfl⟩ := Quotient.exists_rep q
      have hex_e : ∀ η : {η : ℕ → Bool // proj η = Quotient.mk (isoSetoid L C T) M₀},
          Nonempty (@FirstOrder.Language.Equiv L C C (g η.1).1.toStructure M₀.1.toStructure) :=
        fun η => Quotient.exact η.2
      let tag : {η : ℕ → Bool // proj η = Quotient.mk (isoSetoid L C T) M₀} → (Fin k → C) :=
        fun η => langEquivToEquiv (Classical.choice (hex_e η)) ∘ a
      have htag_inj : Function.Injective tag := by
        intro η₁ η₂ htag
        apply Subtype.ext
        apply hg_inj
        rw [Function.comp_apply, Function.comp_apply, hΦ_eq_iff]
        have h1 := BackForth.of_equiv (Classical.choice (hex_e η₁)) α a
        have h2 := BackForth.of_equiv (Classical.choice (hex_e η₂)) α a
        have htag' : langEquivToEquiv (Classical.choice (hex_e η₁)) ∘ a =
            langEquivToEquiv (Classical.choice (hex_e η₂)) ∘ a := htag
        rw [htag'] at h1
        exact h1.trans h2.symm
      exact (Cardinal.mk_le_of_injective htag_inj).trans Cardinal.mk_le_aleph0
    have hcont_le_mul : Cardinal.continuum ≤ #(Quotient (isoSetoid L C T)) * ℵ₀ := by
      have h1 : Cardinal.continuum = #(ℕ → Bool) := by
        rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.mk_nat]
        rfl
      rw [h1]
      have h2 : #(ℕ → Bool) = Cardinal.sum (fun q : Quotient (isoSetoid L C T) =>
          #({η : ℕ → Bool // proj η = q})) := by
        rw [← Cardinal.mk_sigma]
        exact Cardinal.mk_congr (_root_.Equiv.sigmaFiberEquiv proj).symm
      rw [h2]
      calc Cardinal.sum (fun q => #({η : ℕ → Bool // proj η = q}))
          ≤ Cardinal.sum (fun _ : Quotient (isoSetoid L C T) => (ℵ₀ : Cardinal.{0})) :=
            Cardinal.sum_le_sum _ _ hfiber_le
        _ = #(Quotient (isoSetoid L C T)) * ℵ₀ := by
            rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    by_contra hlt
    push Not at hlt
    have hmul_lt : #(Quotient (isoSetoid L C T)) * ℵ₀ < Cardinal.continuum := by
      rcases le_or_gt ℵ₀ #(Quotient (isoSetoid L C T)) with hinf | hfin
      · rw [Cardinal.mul_eq_max hinf le_rfl, max_eq_left hinf]
        exact hlt
      · exact lt_of_le_of_lt
          (mul_le_mul' hfin.le le_rfl)
          (by rw [Cardinal.aleph0_mul_aleph0]; exact Cardinal.aleph0_lt_continuum)
    exact (not_le_of_gt hmul_lt) hcont_le_mul

end FixedCarrier

/-! ### Part 5: Assembly Across All Countable Nonempty Carriers -/

section Assembly

private def CanonCarrier : Option ℕ → Type 0
  | none => ℕ
  | some n => Fin (n + 1)

private instance instCountableCanonCarrier (k : Option ℕ) : Countable (CanonCarrier k) := by
  cases k <;> dsimp [CanonCarrier] <;> infer_instance

private instance instNonemptyCanonCarrier (k : Option ℕ) : Nonempty (CanonCarrier k) := by
  cases k <;> dsimp [CanonCarrier] <;> infer_instance

private instance instTopologicalSpaceCanonCarrier (k : Option ℕ) : TopologicalSpace (CanonCarrier k) := by
  cases k <;> dsimp [CanonCarrier] <;> infer_instance

private instance instDiscreteTopologyCanonCarrier (k : Option ℕ) : DiscreteTopology (CanonCarrier k) := by
  cases k <;> dsimp [CanonCarrier] <;> infer_instance

private instance instPolishSpaceCanonCarrier (k : Option ℕ) : PolishSpace (CanonCarrier k) :=
  polishSpace_of_countable_discrete (CanonCarrier k)

private lemma exists_canon_equiv (A : Type 0) [Countable A] [Nonempty A] :
    ∃ k : Option ℕ, Nonempty (A ≃ CanonCarrier k) := by
  by_cases hfin : Finite A
  · haveI : Fintype A := Fintype.ofFinite A
    have hpos : 0 < Fintype.card A := Fintype.card_pos
    refine ⟨some (Fintype.card A - 1), ?_⟩
    dsimp [CanonCarrier]
    have hcard : Fintype.card A = Fintype.card A - 1 + 1 := by omega
    exact ⟨(Fintype.equivFin A).trans (finCongr hcard)⟩
  · haveI : Infinite A := not_finite_iff_infinite.mp hfin
    have hcard : #A = #ℕ := by
      rw [Cardinal.mk_eq_aleph0 A, Cardinal.mk_nat]
    exact ⟨none, Cardinal.eq.mp hcard⟩

private lemma mk_str_le_continuum (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols]
    (C : Type 0) [Countable C] :
    #(Str L C) ≤ Cardinal.continuum := by
  haveI : Countable (FunIdx L C) := countable_funIdx
  haveI : Countable (RelIdx L C) := countable_relIdx
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  have h1 : #(FunIdx L C → C) ≤ Cardinal.continuum := by
    have hmk : #(FunIdx L C → C) = #C ^ #(FunIdx L C) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    rw [hmk]
    rcases eq_or_ne #C 0 with h0 | hne
    · rw [h0]
      exact (Cardinal.zero_power_le _).trans
        (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)
    · calc #C ^ #(FunIdx L C)
          ≤ #C ^ ℵ₀ := Cardinal.power_le_power_left hne Cardinal.mk_le_aleph0
        _ ≤ ℵ₀ ^ ℵ₀ := Cardinal.power_le_power_right Cardinal.mk_le_aleph0
        _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0
  have h2 : #(RelIdx L C → Bool) ≤ Cardinal.continuum := by
    have hmk : #(RelIdx L C → Bool) = #Bool ^ #(RelIdx L C) := by
      rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    rw [hmk]
    calc #Bool ^ #(RelIdx L C)
        = 2 ^ #(RelIdx L C) := by simp
      _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) Cardinal.mk_le_aleph0
      _ = Cardinal.continuum := rfl
  exact (mul_le_mul' h1 h2).trans (by rw [Cardinal.continuum_mul_self])

theorem morley_bound : OMA.R_VaughtConjecture_vaught_conjecture_R1.H1 := by
  intro L hL T
  classical
  letI : Countable L.Symbols := hL
  let modelSetoid : Setoid {mt : Theory.ModelType.{0, 0, 0} T // Countable mt.Carrier} :=
    Setoid.comap
      (fun model : {mt : Theory.ModelType.{0, 0, 0} T // Countable mt.Carrier} ↦
        CategoryTheory.Bundled.mk model.val.Carrier model.val.struc)
      equivSetoid
  -- Embed each fixed-carrier quotient into Quotient modelSetoid
  let emb (k : Option ℕ) : Quotient (isoSetoid L (CanonCarrier k) T) → Quotient modelSetoid :=
    Quotient.lift
      (fun M : ModSet L (CanonCarrier k) T =>
        letI : L.Structure (CanonCarrier k) := M.1.toStructure
        letI : Theory.Model (CanonCarrier k) T := M.2
        Quotient.mk modelSetoid ⟨Theory.ModelType.of T (CanonCarrier k),
          show Countable (CanonCarrier k) from inferInstance⟩)
      (fun M N h => by
        obtain ⟨e⟩ : Nonempty (@FirstOrder.Language.Equiv L (CanonCarrier k) (CanonCarrier k)
            M.1.toStructure N.1.toStructure) := h
        exact Quotient.sound ⟨e⟩)
  have hemb_inj : ∀ k, Function.Injective (emb k) := by
    intro k q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | _ M₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ M₂ =>
        have h' : modelSetoid.r _ _ := Quotient.exact h
        exact Quotient.sound h'
  -- Surject from Σ k, Quotient (isoSetoid L (CanonCarrier k) T) onto Quotient modelSetoid
  let surj : (Σ k : Option ℕ, Quotient (isoSetoid L (CanonCarrier k) T)) → Quotient modelSetoid :=
    fun p => emb p.1 p.2
  have hsurj : Function.Surjective surj := by
    intro q
    obtain ⟨⟨mt, hcount⟩, rfl⟩ := Quotient.exists_rep q
    letI : Countable mt.Carrier := hcount
    letI : Nonempty mt.Carrier := mt.nonempty'
    obtain ⟨k, ⟨e⟩⟩ := exists_canon_equiv mt.Carrier
    let strK : L.Structure (CanonCarrier k) := @Equiv.inducedStructure L mt.Carrier (CanonCarrier k) mt.struc e
    let eL : @FirstOrder.Language.Equiv L mt.Carrier (CanonCarrier k) mt.struc strK :=
      @Equiv.inducedStructureEquiv L mt.Carrier (CanonCarrier k) mt.struc e
    let S : Str L (CanonCarrier k) := ofStructure strK
    obtain ⟨eS⟩ := ofStructure_toStructure_equiv strK
    let eS_symm : @FirstOrder.Language.Equiv L (CanonCarrier k) (CanonCarrier k) strK S.toStructure :=
      @FirstOrder.Language.Equiv.symm L (CanonCarrier k) (CanonCarrier k) S.toStructure strK eS
    let eTot : @FirstOrder.Language.Equiv L mt.Carrier (CanonCarrier k) mt.struc S.toStructure :=
      langEquivComp eS_symm eL
    have hmodS : @Theory.Model L (CanonCarrier k) S.toStructure T :=
      equiv_theory_model eTot mt.is_model
    refine ⟨⟨k, Quotient.mk (isoSetoid L (CanonCarrier k) T) ⟨S, hmodS⟩⟩, ?_⟩
    exact Quotient.sound ⟨@FirstOrder.Language.Equiv.symm L mt.Carrier (CanonCarrier k) mt.struc S.toStructure eTot⟩
  -- Upper bound: numberOfCountableModels T ≤ 𝔠
  have hle_cont : numberOfCountableModels.{0, 0, 0} T ≤ Cardinal.continuum.{1} := by
    change #(Quotient modelSetoid) ≤ Cardinal.continuum.{1}
    have h1 : #(Quotient modelSetoid) ≤
        Cardinal.lift.{1, 0} #(Σ k : Option ℕ, Quotient (isoSetoid L (CanonCarrier k) T)) := by
      simpa using Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
    refine h1.trans ?_
    rw [← Cardinal.lift_continuum.{1, 0}]
    apply Cardinal.lift_le.mpr
    rw [Cardinal.mk_sigma]
    have hsum : (Cardinal.sum fun k : Option ℕ => #(Quotient (isoSetoid L (CanonCarrier k) T))) ≤
        Cardinal.sum (fun _ : Option ℕ => (Cardinal.continuum.{0})) := by
      apply Cardinal.sum_le_sum
      intro k
      calc #(Quotient (isoSetoid L (CanonCarrier k) T))
          ≤ #(ModSet L (CanonCarrier k) T) := Cardinal.mk_quotient_le
        _ ≤ #(Str L (CanonCarrier k)) := Cardinal.mk_subtype_le _
        _ ≤ Cardinal.continuum.{0} := mk_str_le_continuum L (CanonCarrier k)
    refine hsum.trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    have hopt : #(Option ℕ) = ℵ₀ := by simp
    rw [hopt, Cardinal.aleph0_mul_continuum]
  -- Apply fixed-carrier dichotomy to each k : Option ℕ
  by_cases hbig : ∃ k : Option ℕ,
      Cardinal.continuum.{0} ≤ #(Quotient (isoSetoid L (CanonCarrier k) T))
  · right
    obtain ⟨k, hk⟩ := hbig
    apply le_antisymm hle_cont
    have h1 : Cardinal.lift.{1, 0} #(Quotient (isoSetoid L (CanonCarrier k) T)) ≤
        #(Quotient modelSetoid) := by
      simpa using Cardinal.lift_mk_le_lift_mk_of_injective (hemb_inj k)
    calc Cardinal.continuum.{1}
        = Cardinal.lift.{1, 0} Cardinal.continuum.{0} := Cardinal.lift_continuum.symm
      _ ≤ Cardinal.lift.{1, 0} #(Quotient (isoSetoid L (CanonCarrier k) T)) :=
          Cardinal.lift_le.mpr hk
      _ ≤ numberOfCountableModels.{0, 0, 0} T := h1
  · left
    push Not at hbig
    have hle1 : ∀ k : Option ℕ,
        #(Quotient (isoSetoid L (CanonCarrier k) T)) ≤ Cardinal.aleph.{0} 1 := by
      intro k
      rcases morley_fixed_carrier L (CanonCarrier k) T with h | h
      · exact h
      · exact (not_le_of_gt (hbig k) h).elim
    change #(Quotient modelSetoid) ≤ Cardinal.aleph.{1} 1
    have h1 : #(Quotient modelSetoid) ≤
        Cardinal.lift.{1, 0} #(Σ k : Option ℕ, Quotient (isoSetoid L (CanonCarrier k) T)) := by
      simpa using Cardinal.lift_mk_le_lift_mk_of_surjective hsurj
    refine h1.trans ?_
    have hlift_aleph : Cardinal.lift.{1, 0} (Cardinal.aleph.{0} 1) = Cardinal.aleph.{1} 1 := by
      simp
    rw [← hlift_aleph]
    apply Cardinal.lift_le.mpr
    rw [Cardinal.mk_sigma]
    have hsum : (Cardinal.sum fun k : Option ℕ => #(Quotient (isoSetoid L (CanonCarrier k) T))) ≤
        Cardinal.sum (fun _ : Option ℕ => Cardinal.aleph.{0} 1) :=
      Cardinal.sum_le_sum _ _ hle1
    refine hsum.trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    have hopt : #(Option ℕ) = ℵ₀ := by simp
    rw [hopt, Cardinal.mul_eq_max le_rfl (Cardinal.aleph0_le_aleph 1)]
    exact max_le (Cardinal.aleph0_le_aleph 1) le_rfl

end Assembly

end OMA.P_VaughtConjecture_vaught_conjecture_R1_H1

theorem OMA.solution : OMA.R_VaughtConjecture_vaught_conjecture_R1.H1 :=
  OMA.P_VaughtConjecture_vaught_conjecture_R1_H1.morley_bound
