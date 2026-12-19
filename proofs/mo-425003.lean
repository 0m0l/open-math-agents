import OMAStatements.S_mo_425003

namespace OMA.S_mo_425003

open Set Function Topology TopologicalSpace MeasureTheory

-- A universal analytic relation from closed sets of branches.

private lemma continuous_res (n : ℕ) :
    Continuous (fun x : Baire => PiNat.res x n) := by
  rw [continuous_discrete_rng]
  intro l
  by_cases h : ∃ a : Baire, PiNat.res a n = l
  · obtain ⟨a, rfl⟩ := h
    rw [show (fun x : Baire => PiNat.res x n) ⁻¹' {PiNat.res a n} = PiNat.cylinder a n by
      rw [PiNat.cylinder_eq_res]
      rfl]
    exact PiNat.isOpen_cylinder (fun _ => ℕ) a n
  · rw [show (fun x : Baire => PiNat.res x n) ⁻¹' {l} = ∅ by
      ext a
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact fun ha => h ⟨a, ha⟩]
    exact isOpen_empty

private lemma continuous_leafCode (u : List ℕ) : Continuous (fun c => leafCode c u) :=
  continuous_pi fun _ => continuous_apply _

private lemma continuous_tag (u : List ℕ) : Continuous (fun c => tag c u) :=
  continuous_apply _

private lemma continuous_dynamic_apply : Continuous (fun z : Baire × ℕ => z.1 z.2) :=
  continuous_prod_of_discrete_right.mpr fun i => continuous_apply i

private lemma closed_branch_test :
    IsClosed {z : Baire × (Baire × Baire) |
      ∀ n : ℕ, z.1 (Encodable.encode (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) = 0} := by
  rw [ofPred_forall]
  apply isClosed_iInter
  intro n
  have hprefix :
      Continuous (fun z : Baire × (Baire × Baire) =>
        (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) :=
    ((continuous_res n).comp continuous_fst.snd').prodMk
      ((continuous_res n).comp continuous_snd.snd')
  have hindex : Continuous (fun z : Baire × (Baire × Baire) =>
      Encodable.encode (PiNat.res z.2.1 n, PiNat.res z.2.2 n)) :=
    continuous_of_discreteTopology.comp hprefix
  exact isClosed_eq (continuous_dynamic_apply.comp (continuous_fst.prodMk hindex))
    continuous_const

private lemma analytic_leaf_relation :
    AnalyticSet {z : Baire × Baire | analyticLeaf z.1 z.2} := by
  have h := closed_branch_test.analyticSet.image_of_continuous
    (continuous_fst.prodMk continuous_fst.snd' :
      Continuous (fun z : Baire × (Baire × Baire) => (z.1, z.2.1)))
  convert h using 1
  ext ⟨p, x⟩
  simp [analyticLeaf]

private lemma closed_code {s : Set (Baire × Baire)} (hs : IsClosed s) :
    ∃ p : Baire, ∀ x y : Baire, (x, y) ∈ s ↔
      ∀ n : ℕ, p (Encodable.encode (PiNat.res x n, PiNat.res y n)) = 0 := by
  classical
  let p : Baire := fun k =>
    if ∃ (a b : Baire) (m : ℕ), (a, b) ∈ s ∧
        Encodable.encode (PiNat.res a m, PiNat.res b m) = k then 0 else 1
  refine ⟨p, fun x y => ⟨fun h n => if_pos ⟨x, y, n, h, rfl⟩, ?_⟩⟩
  intro h
  rw [← hs.closure_eq, mem_closure_iff_nhds]
  intro t ht
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨_, ⟨a, m, rfl⟩, hxm, hmu⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hu
  obtain ⟨_, ⟨b, k, rfl⟩, hyk, hkv⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hv
  have hmark := h (max m k)
  dsimp only [p] at hmark
  split at hmark
  · rename_i hex
    obtain ⟨a', b', m', hab, heq⟩ := hex
    have hxy := Encodable.encode_injective heq
    have hm' : m' = max m k := by
      have := congrArg (fun w : List ℕ × List ℕ => w.1.length) hxy
      simpa using this
    subst m'
    have hax : a' ∈ PiNat.cylinder x (max m k) := by
      simpa only [PiNat.cylinder_eq_res, mem_ofPred_eq] using congrArg Prod.fst hxy
    have hby : b' ∈ PiNat.cylinder y (max m k) := by
      simpa only [PiNat.cylinder_eq_res, mem_ofPred_eq] using congrArg Prod.snd hxy
    refine ⟨(a', b'), huv ⟨hmu ?_, hkv ?_⟩, hab⟩
    · rw [← PiNat.mem_cylinder_iff_eq.mp hxm]
      exact PiNat.cylinder_anti x (le_max_left _ _) hax
    · rw [← PiNat.mem_cylinder_iff_eq.mp hyk]
      exact PiNat.cylinder_anti y (le_max_right _ _) hby
  · contradiction

private lemma analytic_leaf_universal {s : Set Baire} (hs : AnalyticSet s) :
    ∃ p : Baire, s = {x | analyticLeaf p x} := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · refine ⟨fun _ => 1, ?_⟩
    ext x
    exact ⟨False.elim, fun ⟨_, h⟩ => Nat.one_ne_zero (h 0)⟩
  · obtain ⟨p, hp⟩ := closed_code (isClosed_eq continuous_fst hf.snd')
    refine ⟨p, ?_⟩
    ext x
    simp only [mem_range, mem_ofPred_eq, analyticLeaf, ← hp]
    exact exists_congr fun y => eq_comm

-- Truth assignments and closure of the coded sections.

private lemma child_neg {c : Baire} {u v : List ℕ} (h : tag c u = 1) :
    Child c v u ↔ v = u ++ [0] := by
  simp [Child, h]

private lemma child_union {c : Baire} {u v : List ℕ} (h : 2 ≤ tag c u) :
    Child c v u ↔ ∃ i : ℕ, v = u ++ [i] := by
  simp [Child, h]

private lemma eval_exists (c x : Baire) (hw : WellFounded (Child c)) :
    ∃ a, Evaluates c x a := by
  classical
  let F (u : List ℕ) (prev : ∀ v, Child c v u → ℕ) : ℕ :=
    if (tag c u = 0 ∧ analyticLeaf (leafCode c u) x) ∨
      (tag c u = 1 ∧ ∃ v, ∃ hv : Child c v u, prev v hv = 0) ∨
      (2 ≤ tag c u ∧ ∃ v, ∃ hv : Child c v u, prev v hv ≠ 0) then 1 else 0
  let a : List ℕ → ℕ := hw.fix F
  refine ⟨a, fun u => ?_⟩
  have ha : a u ≠ 0 ↔ (tag c u = 0 ∧ analyticLeaf (leafCode c u) x) ∨
      (tag c u = 1 ∧ ∃ v, Child c v u ∧ a v = 0) ∨
      (2 ≤ tag c u ∧ ∃ v, Child c v u ∧ a v ≠ 0) := by
    conv_lhs => rw [show a u = hw.fix F u from rfl, WellFounded.fix_eq]
    simp only [F, ne_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_not]
    simp only [exists_prop]
    rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [h] using ha
  · simpa [h, child_neg h] using ha
  · have h0 : tag c u ≠ 0 := by omega
    have h1 : tag c u ≠ 1 := by omega
    rw [ha]
    simp only [h0, h1, false_and, h, true_and, false_or]
    simp only [child_union h]
    constructor
    · rintro ⟨v, ⟨i, rfl⟩, hv⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩

private lemma eval_unique {c x : Baire} (hw : WellFounded (Child c))
    {a b : List ℕ → ℕ} (ha : Evaluates c x a) (hb : Evaluates c x b) (u : List ℕ) :
    a u ≠ 0 ↔ b u ≠ 0 := by
  classical
  induction u using hw.induction with
  | h u ih =>
    by_cases h0 : tag c u = 0
    · rw [(ha u).1 h0, (hb u).1 h0]
    by_cases h1 : tag c u = 1
    · rw [(ha u).2.1 h1, (hb u).2.1 h1]
      simpa only [ne_eq, not_not] using
        not_congr (ih _ ((child_neg h1).2 rfl))
    · have h2 : 2 ≤ tag c u := by omega
      rw [(ha u).2.2 h2, (hb u).2.2 h2]
      exact exists_congr fun i => ih _ ((child_union h2).2 ⟨i, rfl⟩)

private def sectionSet (c : Baire) : Set Baire :=
  {x | ∃ a, Evaluates c x a ∧ a [] ≠ 0}

private lemma section_iff {c x : Baire} (hw : WellFounded (Child c))
    {a : List ℕ → ℕ} (ha : Evaluates c x a) :
    x ∈ sectionSet c ↔ a [] ≠ 0 := by
  constructor
  · rintro ⟨b, hb, hb0⟩
    exact (eval_unique hw hb ha []).1 hb0
  · exact fun h => ⟨a, ha, h⟩

private def graft (r : ℕ) (p : Baire) (f : ℕ → Baire) : Baire :=
  fun k =>
    match Encodable.decode (α := List ℕ × ℕ) k with
    | none => 0
    | some ([], 0) => r
    | some ([], n + 1) => p n
    | some (i :: u, n) => f i (Encodable.encode (u, n))

@[simp] private lemma tag_graft_root (r : ℕ) (p : Baire) (f : ℕ → Baire) :
    tag (graft r p f) [] = r := by
  simp [graft, tag]

@[simp] private lemma leaf_graft_root (r : ℕ) (p : Baire) (f : ℕ → Baire) :
    leafCode (graft r p f) [] = p := by
  funext n
  simp [graft, leafCode]

@[simp] private lemma tag_graft_branch (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (i : ℕ) (u : List ℕ) : tag (graft r p f) (i :: u) = tag (f i) u := by
  simp [graft, tag]

@[simp] private lemma leaf_graft_branch (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (i : ℕ) (u : List ℕ) : leafCode (graft r p f) (i :: u) = leafCode (f i) u := by
  funext n
  simp [graft, leafCode]

private lemma wf_graft (r : ℕ) (p : Baire) (f : ℕ → Baire)
    (hf : ∀ i, WellFounded (Child (f i))) : WellFounded (Child (graft r p f)) := by
  have lift (i : ℕ) (u : List ℕ) (hu : Acc (Child (f i)) u) :
      Acc (Child (graft r p f)) (i :: u) := by
    induction hu with
    | intro u _ ih =>
      constructor
      rintro v ⟨j, rfl, hj⟩
      exact ih (u ++ [j]) ⟨j, rfl, by simpa using hj⟩
  constructor
  intro u
  cases u with
  | nil =>
    constructor
    rintro v ⟨i, rfl, _⟩
    exact lift i [] ((hf i).apply [])
  | cons i u =>
    exact lift i u ((hf i).apply u)

private lemma eval_graft_branch {r : ℕ} {p : Baire} {f : ℕ → Baire} {x : Baire}
    {a : List ℕ → ℕ} (ha : Evaluates (graft r p f) x a) (i : ℕ) :
    Evaluates (f i) x (fun u => a (i :: u)) := by
  intro u
  simpa only [tag_graft_branch, leaf_graft_branch, List.cons_append] using ha (i :: u)

private lemma wf_zero : WellFounded (Child (fun _ => 0)) := by
  constructor
  intro u
  constructor
  simp [Child, tag]

private lemma section_leaf {s : Set Baire} (hs : AnalyticSet s) :
    ∃ c, WellFounded (Child c) ∧ sectionSet c = s := by
  obtain ⟨p, rfl⟩ := analytic_leaf_universal hs
  let c := graft 0 p (fun _ _ => 0)
  have hw : WellFounded (Child c) := wf_graft _ _ _ fun _ => wf_zero
  refine ⟨c, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := eval_exists c x hw
  rw [section_iff hw ha]
  simpa [c] using (ha []).1 (tag_graft_root 0 p (fun _ _ => 0))

private lemma section_compl {c : Baire} (hc : WellFounded (Child c)) :
    ∃ d, WellFounded (Child d) ∧ sectionSet d = (sectionSet c)ᶜ := by
  classical
  let d := graft 1 (fun _ => 0) (fun _ => c)
  have hw : WellFounded (Child d) := wf_graft _ _ _ fun _ => hc
  refine ⟨d, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := eval_exists d x hw
  have hb := section_iff hc (eval_graft_branch ha 0)
  rw [section_iff hw ha, mem_compl_iff, hb]
  simpa [d] using (ha []).2.1 (tag_graft_root 1 (fun _ => 0) (fun _ => c))

private lemma section_union {f : ℕ → Baire} (hf : ∀ i, WellFounded (Child (f i))) :
    ∃ d, WellFounded (Child d) ∧ sectionSet d = ⋃ i, sectionSet (f i) := by
  let d := graft 2 (fun _ => 0) f
  have hw : WellFounded (Child d) := wf_graft _ _ _ hf
  refine ⟨d, hw, ?_⟩
  ext x
  obtain ⟨a, ha⟩ := eval_exists d x hw
  have hb (i : ℕ) := section_iff (hf i) (eval_graft_branch ha i)
  rw [section_iff hw ha, mem_iUnion]
  simp only [hb]
  exact (ha []).2.2 (by simp [d])

private lemma sections_cover {s : Set Baire}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {s | AnalyticSet s}] s) :
    ∃ c, WellFounded (Child c) ∧ sectionSet c = s := by
  classical
  change MeasurableSpace.GenerateMeasurable {s | AnalyticSet s} s at hs
  induction hs with
  | basic s hs => exact section_leaf hs
  | empty => exact section_leaf analyticSet_empty
  | compl s _ ih =>
    obtain ⟨c, hw, rfl⟩ := ih
    exact section_compl hw
  | iUnion s _ ih =>
    choose c hc hs using ih
    simpa only [hs] using section_union hc

private lemma diagonal_not_measurable :
    ¬ MeasurableSet[MeasurableSpace.generateFrom {s | AnalyticSet s}] diagonal := by
  intro h
  obtain ⟨c, hw, hc⟩ := sections_cover h
  obtain ⟨a, ha⟩ := eval_exists c c hw
  have hd : c ∈ diagonal ↔ a [] = 0 := by
    constructor
    · rintro ⟨_, b, hb, hb0⟩
      by_contra hn
      exact (eval_unique hw ha hb []).1 hn hb0
    · exact fun h0 => ⟨hw, a, ha, h0⟩
  have hc' : c ∈ diagonal ↔ a [] ≠ 0 := hc ▸ section_iff hw ha
  by_cases h0 : a [] = 0
  · exact (hc'.1 (hd.2 h0)) h0
  · exact h0 (hd.1 (hc'.2 h0))

-- Pointclass closure and the complexity of ill-founded codes.

private lemma analytic_disj {X : Type*} [TopologicalSpace X] {p q : X → Prop}
    (hp : AnalyticSet {x | p x}) (hq : AnalyticSet {x | q x}) :
    AnalyticSet {x | p x ∨ q x} := by
  have h := AnalyticSet.iUnion (s := fun b : Bool => if b then {x | p x} else {x | q x})
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Bool.exists_bool, or_comm]

private lemma analytic_conj {X : Type*} [TopologicalSpace X] [T2Space X] {p q : X → Prop}
    (hp : AnalyticSet {x | p x}) (hq : AnalyticSet {x | q x}) :
    AnalyticSet {x | p x ∧ q x} := by
  have h := AnalyticSet.iInter (s := fun b : Bool => if b then {x | p x} else {x | q x})
    (by intro b; cases b <;> assumption)
  convert h using 1
  ext x
  simp [Bool.forall_bool, and_comm]

private lemma analytic_closed_projection {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : AnalyticSet s) :
    ∃ t : Set (X × Baire), IsClosed t ∧ ∀ x, x ∈ s ↔ ∃ b : Baire, (x, b) ∈ t := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  · refine ⟨{z | z.1 = f z.2}, isClosed_eq continuous_fst hf.snd', ?_⟩
    intro x
    exact exists_congr fun y => eq_comm

/-- A real existential quantifier over an analytic condition together with a
coanalytic one gives a SigmaTwo set. -/
private lemma sigmaTwo_project {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y]
    {p q : Baire × Y → Prop}
    (hp : AnalyticSet {z | p z}) (hq : AnalyticSet {z | ¬ q z}) :
    SigmaTwo {x | ∃ y, p (x, y) ∧ q (x, y)} := by
  obtain ⟨t, ht, hp'⟩ := analytic_closed_projection hp
  obtain ⟨e, he, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective (Y × Baire)
  let f : Baire × Baire → Baire × Y := fun z => (z.1, (e z.2).1)
  let g : Baire × Baire → (Baire × Y) × Baire := fun z => (f z, (e z.2).2)
  have hf : Continuous f := continuous_fst.prodMk (he.snd'.fst)
  have hg : Continuous g := hf.prodMk (he.snd'.snd)
  refine ⟨{z | g z ∈ t ∧ q (f z)}, ?_, ?_⟩
  · change AnalyticSet {z | ¬ (g z ∈ t ∧ q (f z))}
    simp only [not_and_or]
    have h₁ : AnalyticSet {z | g z ∉ t} := (ht.preimage hg).isOpen_compl.measurableSet.analyticSet
    exact analytic_disj h₁ (hq.preimage hf)
  · ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hb, hq'⟩, rfl⟩
      exact ⟨(e b).1, (hp' _).2 ⟨(e b).2, hb⟩, hq'⟩
    · rintro ⟨y, hy, hq'⟩
      obtain ⟨b, hb⟩ := (hp' _).1 hy
      obtain ⟨w, hw⟩ := hsurj (y, b)
      refine ⟨(x, w), ?_, rfl⟩
      simpa [f, g, hw] using And.intro hb hq'

private lemma sigmaTwo_analytic {s : Set Baire} (hs : AnalyticSet s) : SigmaTwo s := by
  obtain ⟨t, ht, hst⟩ := analytic_closed_projection hs
  refine ⟨t, ht.isOpen_compl.measurableSet.analyticSet, ?_⟩
  ext x
  simpa using (hst x).symm

private lemma sigmaTwo_union {s t : Set Baire} (hs : SigmaTwo s) (ht : SigmaTwo t) :
    SigmaTwo (s ∪ t) := by
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨v, hv, rfl⟩ := ht
  let p : Baire × (Baire × Baire) → Prop := fun _ => True
  let q : Baire × (Baire × Baire) → Prop := fun z => (z.1, z.2.1) ∈ u ∨ (z.1, z.2.2) ∈ v
  have hp : AnalyticSet {z | p z} := by simpa [p] using (isClosed_univ (X := Baire × (Baire × Baire))).analyticSet
  have hq : AnalyticSet {z | ¬ q z} := by
    simp only [q, not_or]
    exact analytic_conj
      (hu.preimage (continuous_fst.prodMk continuous_fst.snd'))
      (hv.preimage (continuous_fst.prodMk continuous_snd.snd'))
  convert sigmaTwo_project hp hq using 1
  ext x
  simp only [p, q, mem_union, mem_image, mem_ofPred_eq, true_and]
  constructor
  · rintro (⟨⟨_, a⟩, ha, rfl⟩ | ⟨⟨_, b⟩, hb, rfl⟩)
    · exact ⟨(a, fun _ => 0), Or.inl ha⟩
    · exact ⟨(fun _ => 0, b), Or.inr hb⟩
  · rintro ⟨⟨a, b⟩, ha | hb⟩
    · exact Or.inl ⟨(x, a), ha, rfl⟩
    · exact Or.inr ⟨(x, b), hb, rfl⟩

private def decodedNode (n : ℕ) : List ℕ :=
  (Encodable.decode n).getD []

private lemma analytic_ill_founded : AnalyticSet {c : Baire | ¬ WellFounded (Child c)} := by
  let s : Set (Baire × Baire) :=
    {z | ∀ n : ℕ, Child z.1 (decodedNode (z.2 (n + 1))) (decodedNode (z.2 n))}
  have hs : MeasurableSet s := by
    rw [measurableSet_setOfPred]
    apply Measurable.forall
    intro n
    let u : Baire × Baire → List ℕ := fun z => decodedNode (z.2 n)
    let v : Baire × Baire → List ℕ := fun z => decodedNode (z.2 (n + 1))
    have hu : Continuous u := continuous_of_discreteTopology (f := decodedNode) |>.comp (continuous_apply n).snd'
    have hv : Continuous v := continuous_of_discreteTopology (f := decodedNode) |>.comp (continuous_apply (n + 1)).snd'
    have ht : Continuous (fun z => tag z.1 (u z)) := continuous_dynamic_apply.comp
      (continuous_fst.prodMk ((continuous_of_discreteTopology (f := fun w : List ℕ =>
        Encodable.encode (w, (0 : ℕ)))).comp hu))
    change Measurable (fun z => Child z.1 (v z) (u z))
    unfold Child
    apply Measurable.exists
    intro i
    have happ : Continuous (fun z => u z ++ [i]) := (continuous_of_discreteTopology (f := (· ++ [i]))).comp hu
    exact (measurableSet_setOfPred.mp (isClosed_eq hv happ).measurableSet).and
      ((((measurableSet_setOfPred.mp (isClosed_eq ht continuous_const).measurableSet)).and
        measurable_const).or
        (measurableSet_setOfPred.mp (measurableSet_le measurable_const ht.measurable)))
  have H := hs.analyticSet.image_of_continuous
    (continuous_fst : Continuous (Prod.fst : Baire × Baire → Baire))
  convert H using 1
  ext c
  rw [mem_ofPred_eq, wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff]
  constructor
  · rintro ⟨⟨f, hf⟩⟩
    refine ⟨(c, fun n => Encodable.encode (f n)), ?_, rfl⟩
    simpa [s, decodedNode] using hf
  · rintro ⟨⟨_, a⟩, ha, rfl⟩
    exact ⟨⟨fun n => decodedNode (a n), ha⟩⟩

-- Analytic and coanalytic checks on a candidate truth assignment.

private abbrev EvaluationData := Baire × (List ℕ → ℕ)

private lemma measurable_predicate {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℕ} (hf : Continuous f) (p : ℕ → Prop) :
    Measurable (fun x => p (f x)) := by
  rw [← measurableSet_setOfPred]
  exact hf.measurable (MeasurableSet.of_discrete : MeasurableSet {n | p n})

private lemma measurable_tag_test (u : List ℕ) (p : ℕ → Prop) :
    Measurable (fun z : EvaluationData => p (tag z.1 u)) :=
  measurable_predicate (continuous_tag u).fst' p

private lemma measurable_value_test (u : List ℕ) (p : ℕ → Prop) :
    Measurable (fun z : EvaluationData => p (z.2 u)) :=
  measurable_predicate (continuous_apply u).snd' p

private lemma analytic_of_measurable_pred {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {p : X → Prop} (hp : Measurable p) :
    AnalyticSet {x | p x} :=
  (measurableSet_setOfPred.mpr hp).analyticSet

private def positiveChecks (z : EvaluationData) : Prop :=
  ∀ u : List ℕ,
    (tag z.1 u = 0 ∧ z.2 u ≠ 0 → analyticLeaf (leafCode z.1 u) z.1) ∧
    (tag z.1 u = 1 → (z.2 u ≠ 0 ↔ z.2 (u ++ [0]) = 0)) ∧
    (2 ≤ tag z.1 u → (z.2 u ≠ 0 ↔ ∃ i : ℕ, z.2 (u ++ [i]) ≠ 0))

private def falseNegative (z : EvaluationData) : Prop :=
  ∃ u : List ℕ, (tag z.1 u = 0 ∧ z.2 u = 0) ∧ analyticLeaf (leafCode z.1 u) z.1

private lemma analytic_leaf_test (u : List ℕ) :
    AnalyticSet {z : EvaluationData | analyticLeaf (leafCode z.1 u) z.1} :=
  analytic_leaf_relation.preimage ((continuous_leafCode u).fst'.prodMk continuous_fst)

private lemma analytic_positiveChecks : AnalyticSet {z : EvaluationData | positiveChecks z} := by
  classical
  simp only [positiveChecks, ofPred_forall]
  apply AnalyticSet.iInter
  intro u
  apply analytic_conj
  · simp only [imp_iff_not_or]
    exact analytic_disj
      (analytic_of_measurable_pred ((measurable_tag_test u (· = 0)).and
        (measurable_value_test u (· ≠ 0))).not)
      (analytic_leaf_test u)
  · apply analytic_of_measurable_pred
    exact ((measurable_tag_test u (· = 1)).imp
      ((measurable_value_test u (· ≠ 0)).iff (measurable_value_test (u ++ [0]) (· = 0)))).and
      ((measurable_tag_test u (2 ≤ ·)).imp
        ((measurable_value_test u (· ≠ 0)).iff
          (Measurable.exists fun i => measurable_value_test (u ++ [i]) (· ≠ 0))))

private lemma analytic_falseNegative : AnalyticSet {z : EvaluationData | falseNegative z} := by
  simp only [falseNegative, ofPred_exists]
  apply AnalyticSet.iUnion
  intro u
  exact analytic_conj (analytic_of_measurable_pred
    ((measurable_tag_test u (· = 0)).and (measurable_value_test u (· = 0))))
    (analytic_leaf_test u)

private lemma evaluates_iff_checks (z : EvaluationData) :
    Evaluates z.1 z.1 z.2 ↔ positiveChecks z ∧ ¬ falseNegative z := by
  constructor
  · intro h
    refine ⟨fun u => ⟨?_, (h u).2⟩, ?_⟩
    · exact fun ⟨ht, hv⟩ => ((h u).1 ht).1 hv
    · rintro ⟨u, ⟨ht, hv⟩, hl⟩
      exact ((h u).1 ht).2 hl hv
  · rintro ⟨h, hn⟩ u
    refine ⟨fun ht => ⟨fun hv => (h u).1 ⟨ht, hv⟩, ?_⟩, (h u).2⟩
    exact fun hl hv => hn ⟨u, ⟨ht, hv⟩, hl⟩

private lemma sigmaTwo_evaluation (r : ℕ → Prop) :
    SigmaTwo {c : Baire | WellFounded (Child c) ∧ ∃ a, Evaluates c c a ∧ r (a [])} := by
  let p : EvaluationData → Prop := fun z => positiveChecks z ∧ r (z.2 [])
  let q : EvaluationData → Prop := fun z => WellFounded (Child z.1) ∧ ¬ falseNegative z
  have hp : AnalyticSet {z | p z} := analytic_conj analytic_positiveChecks
    (analytic_of_measurable_pred (measurable_value_test [] r))
  have hq : AnalyticSet {z | ¬ q z} := by
    classical
    simp only [q, not_and_or, not_not]
    exact analytic_disj (analytic_ill_founded.preimage continuous_fst) analytic_falseNegative
  convert sigmaTwo_project hp hq using 1
  ext c
  simp only [mem_ofPred_eq, p, q]
  constructor
  · rintro ⟨hw, a, ha, hr⟩
    obtain ⟨hc, hf⟩ := (evaluates_iff_checks (c, a)).1 ha
    exact ⟨a, ⟨hc, hr⟩, hw, hf⟩
  · rintro ⟨a, ⟨hc, hr⟩, hw, hf⟩
    exact ⟨hw, a, (evaluates_iff_checks (c, a)).2 ⟨hc, hf⟩, hr⟩

private lemma diagonal_compl_eq :
    diagonalᶜ = {c : Baire | ¬ WellFounded (Child c)} ∪
      {c : Baire | WellFounded (Child c) ∧ ∃ a, Evaluates c c a ∧ a [] ≠ 0} := by
  classical
  ext c
  simp only [mem_compl_iff, diagonal, mem_union, mem_ofPred_eq]
  by_cases hw : WellFounded (Child c)
  · obtain ⟨a, ha⟩ := eval_exists c c hw
    simp only [hw, true_and, not_true_eq_false, false_or]
    constructor
    · intro hn
      exact ⟨a, ha, fun h0 => hn ⟨a, ha, h0⟩⟩
    · rintro ⟨b, hb, hb0⟩ ⟨d, hd, hd0⟩
      exact (eval_unique hw hb hd []).1 hb0 hd0
  · simp [hw]

end OMA.S_mo_425003

open OMA.S_mo_425003 in
theorem OMA.solution : type_of% @OMA.S_mo_425003.main := by
  refine ⟨sigmaTwo_evaluation (· = 0), ?_, diagonal_not_measurable⟩
  rw [diagonal_compl_eq]
  exact sigmaTwo_union (sigmaTwo_analytic analytic_ill_founded) (sigmaTwo_evaluation (· ≠ 0))
