import OMAStatements.S_mo_475517
import Mathlib

-- Problem: mo-475517
-- Upstream: https://mathoverflow.net/questions/475517
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_475517
open OMA.S_mo_475517 MeasureTheory TopologicalSpace Set Filter Topology
abbrev C := ℕ → Bool
abbrev N := ℕ → ℕ

lemma plen {A : Type} (f : ℕ → A) (n : ℕ) : (prefixOf f n).length = n := by
  induction n <;> simp_all [prefixOf]

lemma same {A : Type} {f g : ℕ → A} {n : ℕ} (h : prefixOf f n = prefixOf g n)
    (i : ℕ) (hi : i < n) : f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixOf] at h
    obtain ⟨hl, hr⟩ := List.append_inj' h rfl
    by_cases e : i = n
    · subst i
      simpa using hr
    exact ih hl (by omega)

lemma limitPref {A : Type} [TopologicalSpace A] {f : ℕ → ℕ → A} {g : ℕ → A}
    (h : ∀ n, prefixOf (f n) n = prefixOf g n) : Tendsto f atTop (𝓝 g) :=
  tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq
    ((eventually_gt_atTop i).mono fun n hn => same (h n) i hn)

lemma treeRep {A : Type} [TopologicalSpace A] {s : Set (ℕ → A)} (hs : IsClosed s) :
    ∃ T : List A → Prop, IsTree T ∧ ∀ x, x ∈ s ↔ ∀ n, T (prefixOf x n) := by
  refine ⟨fun l => ∃ y ∈ s, prefixOf y l.length = l, ?_, ?_⟩
  · rintro l a ⟨y, hy, e⟩
    simp only [List.length_append, List.length_singleton, prefixOf] at e
    exact ⟨y, hy, (List.append_inj' e rfl).1⟩
  · intro x
    constructor
    · exact fun hx n => ⟨x, hx, by rw [plen]⟩
    · intro h
      simp only [plen] at h
      choose y hy ey using h
      exact hs.mem_of_tendsto (limitPref ey) (Eventually.of_forall hy)

lemma cpref {A D : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace D] [TopologicalSpace (List A)] [DiscreteTopology (List A)]
    {f : D → ℕ → A} (hf : Continuous f) (n : ℕ) :
    Continuous (fun x => prefixOf (f x) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_of_discreteTopology (f := fun p : List A × A => p.1 ++ [p.2])).comp
      (ih.prodMk ((continuous_apply n).comp hf))

lemma closedBody {A D : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace D] (T : List A → Prop) {f : D → ℕ → A} (hf : Continuous f) :
    IsClosed {x | ∀ n, T (prefixOf (f x) n)} := by
  let : TopologicalSpace (List A) := ⊥
  let : DiscreteTopology (List A) := ⟨rfl⟩
  rw [ofPred_forall]
  exact isClosed_iInter fun n => (isClosed_discrete {l | T l}).preimage (cpref hf n)

lemma analytic1 {s : Set C} (h : AnalyticSet s) : IsAnalytic s := by
  rw [AnalyticSet] at h
  rcases h with rfl | ⟨f, hf, rfl⟩
  · exact ⟨fun _ => False, fun _ _ h' => h', fun x => by change False ↔ _; simp⟩
  obtain ⟨T, ht, he⟩ := treeRep (isClosed_eq
    (f := fun z : ℕ → Bool × ℕ => f (fun i => (z i).2))
    (g := fun z => fun i => (z i).1) (hf.comp (by fun_prop)) (by fun_prop))
  refine ⟨T, ht, fun x => ?_⟩
  change x ∈ range f ↔ _
  simp only [← he, mem_ofPred_eq, mem_range]

lemma analytic2 {R : C → C → Prop} (h : IsBorel2 R) : IsAnalytic2 R := by
  have hm : MeasurableSet {p : C × C | R p.1 p.2} := by
    induction h with
    | cylX n b => exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    | cylY n b => exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
    | compl _ ih => exact ih.compl
    | iUnion _ ih => rw [ofPred_exists]; exact MeasurableSet.iUnion ih
  have : PolishSpace C := ⟨⟩
  have h' := hm.analyticSet
  rw [AnalyticSet] at h'
  rcases h' with e | ⟨f, hf, e⟩
  · refine ⟨fun _ => False, fun _ _ h => h, fun x y => ?_⟩
    change (x,y) ∈ {p : C × C | R p.1 p.2} ↔ _
    simp [e]
  obtain ⟨T, ht, he⟩ := treeRep (isClosed_eq
    (f := fun z : ℕ → Bool × Bool × ℕ => f (fun i => (z i).2.2))
    (g := fun z => ((fun i => (z i).1), (fun i => (z i).2.1)))
    (hf.comp (by fun_prop)) (by fun_prop))
  refine ⟨T, ht, fun x y => ?_⟩
  change (x,y) ∈ {p : C × C | R p.1 p.2} ↔ _
  rw [← e]
  simp only [← he, mem_ofPred_eq, mem_range]

lemma selectBranch {X A : Type} [MeasurableSpace X] [TopologicalSpace A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
    (P : X → (ℕ → A) → Prop) (hc : ∀ x, IsClosed {y | P x y})
    (ht : ∀ x, ∃ y, P x y)
    (hm : ∀ n l, MeasurableSet {x | ∃ y, P x y ∧ prefixOf y n = l}) :
    ∃ z : X → ℕ → A, (∀ x, P x (z x)) ∧ Measurable z := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat A
  let : MeasurableSpace (List A) := ⊤
  have : MeasurableSingletonClass (List A) := ⟨fun _ => trivial⟩
  let V := fun n (s : X → List A) => Measurable s ∧
    ∀ x, ∃ y, P x y ∧ prefixOf y n = s x
  have init : V 0 (fun _ => []) := by
    refine ⟨measurable_const, fun x => ?_⟩
    obtain ⟨y, hy⟩ := ht x
    exact ⟨y, hy, rfl⟩
  have step : ∀ n (s : X → List A), V n s →
      ∃ a : X → A, Measurable a ∧ V (n+1) (fun x => s x ++ [a x]) := by
    intro n s hs
    let p := fun k x => ∃ y, P x y ∧ prefixOf y (n+1) = s x ++ [e k]
    have hp : ∀ k, MeasurableSet {x | p k x} := by
      intro k
      let q := fun t : List A × X => ∃ y, P t.2 y ∧ prefixOf y (n+1) = t.1 ++ [e k]
      have hq : Measurable q := measurable_from_prod_countable_right (f := q)
        (fun l => measurableSet_setOfPred.mp (hm (n+1) (l ++ [e k])))
      exact measurableSet_setOfPred.mpr (hq.comp (hs.1.prodMk measurable_id))
    have hx : ∀ x, ∃ k, p k x := by
      intro x
      obtain ⟨y, hy, ey⟩ := hs.2 x
      obtain ⟨k, hk⟩ := he (y n)
      exact ⟨k, y, hy, by rw [prefixOf, ey, hk]⟩
    have ha := (measurable_of_countable e).comp (measurable_find hx hp)
    refine ⟨_, ha, ?_, fun x => Nat.find_spec (hx x)⟩
    exact (measurable_of_countable (fun t : List A × A => t.1 ++ [t.2])).comp
      (hs.1.prodMk ha)
  choose a ha va using step
  let u : ∀ n, {s // V n s} := Nat.rec ⟨_, init⟩
    (fun n t => ⟨_, va n t.val t.property⟩)
  let z := fun x n => a n (u n).val (u n).property x
  refine ⟨z, ?_, measurable_pi_lambda _ fun n => ha n _ (u n).property⟩
  intro x
  have eq : ∀ n, prefixOf (z x) n = (u n).val x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixOf, ih]
  choose y hy ey using fun n => (u n).property.2 x
  exact (hc x).mem_of_tendsto (limitPref fun n => (ey n).trans (eq n).symm)
    (Eventually.of_forall hy)

abbrev sm : MeasurableSpace C where
  MeasurableSet' s := IsSigma11Measurable s
  measurableSet_empty := .analytic (analytic1 analyticSet_empty)
  measurableSet_compl _ h := .compl h
  measurableSet_iUnion f h := by
    rw [show (⋃ i, f i) = {x | ∃ i, f i x} by ext; simp only [mem_iUnion, mem_ofPred_eq]; rfl]
    exact .iUnion h

abbrev bm : MeasurableSpace C where
  MeasurableSet' s := IsBorel s
  measurableSet_empty := by
    have hu : IsBorel (fun x => ∃ n : ℕ, x 0 = decide (n = 0)) :=
      .iUnion fun _ => .cyl _ _
    refine Eq.mpr (congrArg IsBorel ?_) (IsBorel.compl hu)
    funext x
    apply propext
    change False ↔ ¬ ∃ n : ℕ, x 0 = decide (n = 0)
    cases h : x 0
    · exact iff_of_false id (fun hn => hn ⟨1, rfl⟩)
    · exact iff_of_false id (fun hn => hn ⟨0, rfl⟩)
  measurableSet_compl _ h := .compl h
  measurableSet_iUnion f h := by
    rw [show (⋃ i, f i) = {x | ∃ i, f i x} by ext; simp only [mem_iUnion, mem_ofPred_eq]; rfl]
    exact .iUnion h

lemma toBorel {s : Set C} (h : MeasurableSet s) : IsBorel s := by
  have hi : @Measurable C C bm _ id := by
    let m := bm
    apply measurable_pi_lambda
    intro n
    apply measurable_to_countable
    intro y
    exact IsBorel.cyl n (y n)
  exact hi h

lemma borelSet {B : C → Prop} (h : IsBorel B) : MeasurableSet {x | B x} := by
  induction h with
  | cyl n b => exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
  | compl _ ih => exact ih.compl
  | iUnion _ ih => rw [ofPred_exists]; exact MeasurableSet.iUnion ih

lemma chooseClosed {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [Nonempty A]
    (m : MeasurableSpace C)
    (proj : ∀ s : Set (C × (ℕ → A)), IsClosed s → MeasurableSet[m] (Prod.fst '' s))
    (P : C → (ℕ → A) → Prop) (hc : IsClosed {p : C × (ℕ → A) | P p.1 p.2})
    (ht : ∀ x, ∃ y, P x y) :
    ∃ z : C → ℕ → A, (∀ x, P x (z x)) ∧ @Measurable C (ℕ → A) m _ z := by
  apply selectBranch (X := C) P (fun x => hc.preimage (continuous_const.prodMk continuous_id)) ht
  intro n l
  let : TopologicalSpace (List A) := ⊥
  let : DiscreteTopology (List A) := ⟨rfl⟩
  have hh := proj _ (hc.inter (isClosed_eq (cpref continuous_snd n) (continuous_const (y := l))))
  convert hh using 1
  ext x
  simp

lemma arith (φ : ArithFormula) (env : ℕ → ℕ) :
    IsBorel2 (fun X Y => φ.eval X Y env) := by
  induction φ generalizing env with
  | eq a b =>
    simp only [ArithFormula.eval]
    have hu : IsBorel2 (fun X _ => ∃ n : ℕ, X 0 = decide (n = 0)) :=
      .iUnion fun _ => .cylX _ _
    have ht : IsBorel2 (fun _ _ => True) := by
      refine Eq.mpr (congrArg IsBorel2 ?_) hu
      funext x y
      apply propext
      cases h : x 0
      · exact iff_of_true trivial ⟨1, rfl⟩
      · exact iff_of_true trivial ⟨0, rfl⟩
    by_cases h : a.eval env = b.eval env
    · simpa only [h, eq_self] using ht
    · simp only [h]
      simpa using IsBorel2.compl ht
  | memX t => exact .cylX _ _
  | memY t => exact .cylY _ _
  | not _ ih => exact .compl (ih env)
  | and a b ia ib =>
    let F := fun n : ℕ => if n = 0 then (fun X Y => ¬ a.eval X Y env)
      else (fun X Y => ¬ b.eval X Y env)
    have hf : ∀ n, IsBorel2 (F n) := by
      intro n
      unfold F
      split
      · exact .compl (ia env)
      · exact .compl (ib env)
    refine Eq.mpr (congrArg IsBorel2 ?_) (IsBorel2.compl (.iUnion hf))
    funext x y
    apply propext
    simp only [ArithFormula.eval, not_exists]
    constructor
    · rintro ⟨ha,hb⟩ n
      unfold F
      split <;> simp [ha,hb]
    · intro h
      exact ⟨not_not.mp (h 0), not_not.mp (h 1)⟩
  | existsN _ ih =>
    simp only [ArithFormula.eval]
    exact .iUnion (fun k => ih (updateEnv env k))

lemma uniform (R : C → C → Prop) (hr : IsAnalytic2 R) (ht : ∀ x, ∃ y, R x y) :
    ∃ z : C → C, (∀ x, R x (z x)) ∧
      ∀ B, IsBorel B → IsSigma11Measurable (fun x => B (z x)) := by
  obtain ⟨T, _, he⟩ := hr
  let P := fun (x : C) (y : ℕ → Bool × ℕ) => ∀ n, T (prefixOf (fun i => (x i, y i)) n)
  have hc : IsClosed {p : C × (ℕ → Bool × ℕ) | P p.1 p.2} :=
    closedBody T (f := fun (p : C × (ℕ → Bool × ℕ)) i => (p.1 i, p.2 i)) (by fun_prop)
  have hp : ∀ x, ∃ y, P x y := by
    intro x
    obtain ⟨y, hy⟩ := ht x
    obtain ⟨a, ha⟩ := (he x y).mp hy
    exact ⟨fun i => (y i, a i), ha⟩
  have : PolishSpace C := ⟨⟩
  obtain ⟨w, hw, mw⟩ := chooseClosed sm (fun s hs =>
    IsSigma11Measurable.analytic (analytic1 (hs.analyticSet.image_of_continuous continuous_fst)))
    P hc hp
  refine ⟨fun x i => (w x i).1, fun x => (he _ _).mpr ⟨fun i => (w x i).2, hw x⟩, ?_⟩
  intro B hb
  have mf : Measurable (fun y : ℕ → Bool × ℕ => fun i => (y i).1) := by fun_prop
  exact mw (mf (borelSet hb))

end OMA.Aux_mo_475517

open OMA.Aux_mo_475517 OMA.S_mo_475517 in
theorem OMA.solution : type_of% @OMA.S_mo_475517.main := by
  refine ⟨arith, fun _ => analytic2, uniform, fun φ env =>
    uniform _ (analytic2 (arith φ env)), ?_⟩
  intro T _ ht
  let P := fun x y : C => ∀ n, T (prefixOf (fun i => (x i, y i)) n)
  have hc : IsClosed {p : C × C | P p.1 p.2} :=
    closedBody T (f := fun (p : C × C) i => (p.1 i, p.2 i)) (by fun_prop)
  obtain ⟨w, hw, mw⟩ := chooseClosed bm (fun s hs =>
    toBorel (hs.isCompact.image continuous_fst).isClosed.measurableSet) P hc ht
  exact ⟨w, hw, fun B hb => mw (borelSet hb)⟩
