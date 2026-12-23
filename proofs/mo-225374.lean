import OMAStatements.S_mo_225374

open Topology Set

namespace OMA.S_mo_225374.FiniteWitness

open Set Topology

def Base := Option Bool
def Ends := Bool
def Target := Bool

instance : TopologicalSpace Base := ⊤
instance : TopologicalSpace Ends := ⊤
instance : TopologicalSpace Target := ⊥
instance : IndiscreteTopology Base := ⟨rfl⟩
instance : IndiscreteTopology Ends := ⟨rfl⟩
instance : DiscreteTopology Target := ⟨rfl⟩

abbrev Edges := Target × Ends

def q (x : Edges) : Base := match (show Bool from x.2) with
  | false => none
  | true => some x.1

def bundledQ : C(Edges, Base) := ⟨q, continuous_top⟩
def p : C(Ends, Base) := ⟨fun i ↦ some i, continuous_top⟩
def r : C(Target, Base) := ⟨fun i ↦ some i, continuous_top⟩

theorem q_isQuotientMap : IsQuotientMap q := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, ?_⟩
  · intro U
    refine ⟨fun hU ↦ ?_, bundledQ.continuous.isOpen_preimage U⟩
    have hmem (b : Bool) : some b ∈ U ↔ none ∈ U := by
      let edge : Ends → Edges := fun j ↦ (b, j)
      have hedge : Continuous edge := continuous_const.prodMk continuous_id
      have hpre := hedge.isOpen_preimage (q ⁻¹' U) hU
      rcases (IndiscreteTopology.isOpen_iff _).1 hpre with h | h
      · have hn : (false : Ends) ∉ edge ⁻¹' (q ⁻¹' U) := h ▸ Set.notMem_empty _
        have hs : (true : Ends) ∉ edge ⁻¹' (q ⁻¹' U) := h ▸ Set.notMem_empty _
        change ¬ none ∈ U at hn
        change ¬ some b ∈ U at hs
        simp [hn, hs]
      · have hn : (false : Ends) ∈ edge ⁻¹' (q ⁻¹' U) := h ▸ Set.mem_univ _
        have hs : (true : Ends) ∈ edge ⁻¹' (q ⁻¹' U) := h ▸ Set.mem_univ _
        change none ∈ U at hn
        change some b ∈ U at hs
        simp [hn, hs]
    classical
    apply (IndiscreteTopology.isOpen_iff U).2
    by_cases h : none ∈ U
    · right
      ext x
      cases (show Option Bool from x) with
      | none => exact iff_of_true h (Set.mem_univ _)
      | some b => exact iff_of_true ((hmem b).2 h) (Set.mem_univ _)
    · left
      ext x
      cases (show Option Bool from x) with
      | none => exact iff_of_false h (Set.notMem_empty _)
      | some b => exact iff_of_false (mt (hmem b).1 h) (Set.notMem_empty _)
  · intro x
    cases (show Option Bool from x) with
    | none => exact ⟨(false, false), rfl⟩
    | some b => exact ⟨(b, true), rfl⟩

abbrev Fiber {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (f : C(X, B)) (g : C(Y, B)) :=
  {z : X × Y // f z.1 = g z.2}

instance : IndiscreteTopology (Fiber p (ContinuousMap.id Base)) := by
  have hprod : (inferInstance : TopologicalSpace (Ends × Base)) = ⊤ := by
    change TopologicalSpace.induced Prod.fst (⊤ : TopologicalSpace Ends) ⊓
      TopologicalSpace.induced Prod.snd (⊤ : TopologicalSpace Base) = ⊤
    simp
  constructor
  change TopologicalSpace.induced Subtype.val
    (inferInstance : TopologicalSpace (Ends × Base)) = ⊤
  rw [hprod, induced_top]

def s (z : Fiber p (ContinuousMap.id Base)) : Target := z.1.1

theorem s_not_continuous : ¬ Continuous s := by
  intro hs
  have hopen := hs.isOpen_preimage ({true} : Set Target) (isOpen_discrete _)
  let y : Fiber p (ContinuousMap.id Base) := ⟨(true, some true), rfl⟩
  let n : Fiber p (ContinuousMap.id Base) := ⟨(false, some false), rfl⟩
  have hy : y ∈ s ⁻¹' ({true} : Set Target) := rfl
  have hn : n ∉ s ⁻¹' ({true} : Set Target) := Bool.false_ne_true
  rcases (IndiscreteTopology.isOpen_iff _).1 hopen with h | h
  · simp [h] at hy
  · apply hn
    simp [h]

def sAfter (z : Fiber p ((ContinuousMap.id Base).comp bundledQ)) : Target := z.1.1

theorem sAfter_continuous : Continuous sAfter := by
  have h : Continuous (fun z : Fiber p ((ContinuousMap.id Base).comp bundledQ) ↦ z.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  convert h using 1
  funext z
  rcases z with ⟨⟨i, b, j⟩, he⟩
  change Bool at j
  cases j with
  | false =>
    change some (show Bool from i) = none at he
    cases he
  | true =>
    change some (show Bool from i) = some (show Bool from b) at he
    exact Option.some.inj he

end OMA.S_mo_225374.FiniteWitness

namespace OMA.S_mo_225374.CountableWitness

def X := Option (ℕ × ℕ)
def Z := ℕ × Option ℕ
def Y := Option (ℕ × ℕ)

-- At the distinguished point of X, an open set includes every sufficiently late layer.
instance : TopologicalSpace X where
  IsOpen U := (none : X) ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, (some (n, k) : X) ∈ U
  isOpen_univ := by
    intro _
    exact ⟨0, fun _ _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV h
    obtain ⟨m, hm⟩ := hU h.1
    obtain ⟨n, hn⟩ := hV h.2
    exact ⟨max m n, fun i hi k =>
      ⟨hm i ((le_max_left m n).trans hi) k, hn i ((le_max_right m n).trans hi) k⟩⟩
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨U, hU, h⟩ := mem_sUnion.mp h
    obtain ⟨N, hN⟩ := hS U hU h
    exact ⟨N, fun n hn k => mem_sUnion_of_mem (hN n hn k) hU⟩

-- Each summand of Z is an ordinary convergent sequence.
instance : TopologicalSpace Z where
  IsOpen U := ∀ n : ℕ, ((n, none) : Z) ∈ U →
    ∃ K : ℕ, ∀ k ≥ K, ((n, some k) : Z) ∈ U
  isOpen_univ := by
    intro n _
    exact ⟨0, fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV n h
    obtain ⟨i, hi⟩ := hU n h.1
    obtain ⟨j, hj⟩ := hV n h.2
    exact ⟨max i j, fun k hk =>
      ⟨hi k ((le_max_left i j).trans hk), hj k ((le_max_right i j).trans hk)⟩⟩
  isOpen_sUnion := by
    intro S hS n h
    obtain ⟨U, hU, h⟩ := mem_sUnion.mp h
    obtain ⟨K, hK⟩ := hS U hU n h
    exact ⟨K, fun k hk => mem_sUnion_of_mem (hK k hk) hU⟩

-- Identifying the limits gives the fan. Its neighborhood may choose a tail in each layer.
instance : TopologicalSpace Y where
  IsOpen U := (none : Y) ∈ U → ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, (some (n, k) : Y) ∈ U
  isOpen_univ := by
    intro _ n
    exact ⟨0, fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro U V hU hV h n
    obtain ⟨i, hi⟩ := hU h.1 n
    obtain ⟨j, hj⟩ := hV h.2 n
    exact ⟨max i j, fun k hk =>
      ⟨hi k ((le_max_left i j).trans hk), hj k ((le_max_right i j).trans hk)⟩⟩
  isOpen_sUnion := by
    intro S hS h n
    obtain ⟨U, hU, h⟩ := mem_sUnion.mp h
    obtain ⟨K, hK⟩ := hS U hU h n
    exact ⟨K, fun k hk => mem_sUnion_of_mem (hK k hk) hU⟩

instance : Countable X := by unfold X; infer_instance
instance : Countable Z := by unfold Z; infer_instance
instance : Countable Y := by unfold Y; infer_instance

def q : Z → Y
  | (_, none) => none
  | (n, some k) => some (n, k)

theorem quotient_q : IsQuotientMap q := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, ?_⟩
  · intro U
    change (∀ n : ℕ, (none : Y) ∈ U → ∃ K : ℕ, ∀ k ≥ K, (some (n, k) : Y) ∈ U) ↔
      ((none : Y) ∈ U → ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, (some (n, k) : Y) ∈ U)
    exact ⟨fun h hn n => h n hn, fun h n hn => h hn n⟩
  · intro y
    change Option (ℕ × ℕ) at y
    rcases y with _ | ⟨n, k⟩
    · exact ⟨(0, none), rfl⟩
    · exact ⟨(n, some k), rfl⟩

def W : Set (X × Y) :=
  {p | ∀ n k : ℕ, p.1 ≠ (some (n, k) : X) ∨ p.2 ≠ (some (n, k) : Y)}

def prodQ : X × Z → X × Y := fun p => (p.1, q p.2)

private def awayFromLayer (n : ℕ) : Set X :=
  {x | ∀ k : ℕ, x ≠ (some (n, k) : X)}

private theorem isOpen_awayFromLayer (n : ℕ) : IsOpen (awayFromLayer n) := by
  change (none : X) ∈ awayFromLayer n → ∃ N : ℕ, ∀ i ≥ N, ∀ j : ℕ,
    (some (i, j) : X) ∈ awayFromLayer n
  intro _
  refine ⟨n + 1, ?_⟩
  intro i hi j k h
  have hn : i = n := congrArg Prod.fst (Option.some.inj h)
  omega

private def layer (n : ℕ) : Set Z := {z | z.1 = n}

private theorem isOpen_layer (n : ℕ) : IsOpen (layer n) := by
  change ∀ i : ℕ, i = n → ∃ K : ℕ, ∀ k ≥ K, i = n
  intro i hi
  exact ⟨0, fun _ _ => hi⟩

private theorem isolated_X (n k : ℕ) : IsOpen ({some (n, k)} : Set X) := by
  change (none : X) ∈ ({some (n, k)} : Set X) → ∃ N : ℕ,
    ∀ i ≥ N, ∀ j : ℕ, (some (i, j) : X) ∈ ({some (n, k)} : Set X)
  intro h
  change (none : Option (ℕ × ℕ)) = some (n, k) at h
  cases h

private theorem punctured_Z (n k : ℕ) :
    IsOpen {z : Z | z ≠ ((n, some k) : Z)} := by
  change ∀ i : ℕ, ((i, none) : Z) ≠ (n, some k) →
    ∃ K : ℕ, ∀ j ≥ K, ((i, some j) : Z) ≠ (n, some k)
  intro i _
  refine ⟨k + 1, ?_⟩
  intro j hj h
  have hkj : j = k := Option.some.inj (congrArg Prod.snd h)
  omega

private theorem q_eq_some_iff (z : Z) (n k : ℕ) :
    q z = (some (n, k) : Y) ↔ z = ((n, some k) : Z) := by
  change ℕ × Option ℕ at z
  rcases z with ⟨m, _ | l⟩
  · constructor
    · intro h
      change (none : Option (ℕ × ℕ)) = some (n, k) at h
      cases h
    · intro h
      have hs : (none : Option ℕ) = some k := congrArg Prod.snd h
      cases hs
  · constructor
    · intro h
      have hm : (m, l) = (n, k) := Option.some.inj h
      exact congrArg (fun p : ℕ × ℕ => (p.1, some p.2)) hm
    · intro h
      rw [h]
      rfl

theorem isOpen_preimage_W : IsOpen (prodQ ⁻¹' W) := by
  apply isOpen_prod_iff.mpr
  intro x z hz
  change Option (ℕ × ℕ) at x
  change ℕ × Option ℕ at z
  rcases x with _ | ⟨n, k⟩
  · refine ⟨awayFromLayer z.1, layer z.1, isOpen_awayFromLayer _, isOpen_layer _, ?_, rfl, ?_⟩
    · intro j h
      cases h
    · intro p hp
      obtain ⟨hx, hpz⟩ := mem_prod.mp hp
      change p.2.1 = z.1 at hpz
      change ∀ k : ℕ, p.1 ≠ (some (z.1, k) : X) at hx
      change ∀ i j : ℕ, p.1 ≠ (some (i, j) : X) ∨ q p.2 ≠ (some (i, j) : Y)
      intro i j
      by_cases hi : i = z.1
      · exact Or.inl (hi ▸ hx j)
      · right
        intro h
        have hi' : p.2.1 = i := congrArg Prod.fst ((q_eq_some_iff _ _ _).mp h)
        exact hi (hi'.symm.trans hpz)
  · have hz' : z ≠ ((n, some k) : Z) := by
      intro h
      subst z
      exact (hz n k).elim (fun h' => h' rfl) (fun h' => h' rfl)
    refine ⟨{some (n, k)}, {z' : Z | z' ≠ ((n, some k) : Z)}, isolated_X n k,
      punctured_Z n k, rfl, hz', ?_⟩
    intro p hp
    obtain ⟨hx, hpz⟩ := mem_prod.mp hp
    change p.1 = (some (n, k) : X) at hx
    change ∀ i j : ℕ, p.1 ≠ (some (i, j) : X) ∨ q p.2 ≠ (some (i, j) : Y)
    intro i j
    rw [hx]
    by_cases hij : (n, k) = (i, j)
    · right
      intro heq
      have hq : q p.2 = (some (n, k) : Y) := heq.trans (congrArg some hij.symm)
      exact hpz ((q_eq_some_iff _ _ _).mp hq)
    · exact Or.inl (fun h => hij (Option.some.inj h))

theorem not_isOpen_W : ¬ IsOpen W := by
  intro h
  have hnone : ((none, none) : X × Y) ∈ W := by
    intro _ _
    left
    intro h
    cases h
  obtain ⟨U, V, hU, hV, hu, hv, hsub⟩ := isOpen_prod_iff.mp h none none hnone
  change (none : X) ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, (some (n, k) : X) ∈ U at hU
  change (none : Y) ∈ V → ∀ n : ℕ, ∃ K : ℕ, ∀ k ≥ K, (some (n, k) : Y) ∈ V at hV
  obtain ⟨N, hN⟩ := hU hu
  obtain ⟨K, hK⟩ := hV hv N
  have hw : ((some (N, K), some (N, K)) : X × Y) ∈ W :=
    hsub (mem_prod.mpr ⟨hN N le_rfl K, hK K le_rfl⟩)
  exact (hw N K).elim (fun h' => h' rfl) (fun h' => h' rfl)

theorem exists_countable_quotient_product_witness :
    ∃ (A B C : TopCat.{0}), Countable A ∧ Countable B ∧ Countable C ∧
      ∃ (f : B → C) (U : Set (A × C)), IsQuotientMap f ∧
        IsOpen ((fun p : A × B => (p.1, f p.2)) ⁻¹' U) ∧ ¬ IsOpen U := by
  exact ⟨TopCat.of X, TopCat.of Z, TopCat.of Y, inferInstance, inferInstance,
    inferInstance, q, W, quotient_q, isOpen_preimage_W, not_isOpen_W⟩

end OMA.S_mo_225374.CountableWitness

namespace OMA.S_mo_225374

variable {ι : Type*} (G : ι → Type) [∀ i, TopologicalSpace (G i)]

/-- A generated space is discrete when all test spaces are discrete. -/
private theorem discrete_of_generated (hG : ∀ i, DiscreteTopology (G i))
    (A : TopCat.{0}) (hA : IsGeneratedBy G A) : DiscreteTopology A := by
  letI := hA
  refine ⟨le_antisymm ?_ bot_le⟩
  intro U _
  exact (IsGeneratedBy.isOpen_iff G).2 fun i _ => @isOpen_discrete _ _ (hG i) _

private theorem generated_discrete (A : TopCat.{0}) [DiscreteTopology A] :
    IsGeneratedBy G A := by
  exact IsGeneratedBy.iff_le_generatedBy.mpr (by
    rw [@DiscreteTopology.eq_bot A A.str inferInstance]
    exact bot_le)

private theorem generated_indiscrete (i : ι) (U : Set (G i)) (hU : ¬ IsOpen U)
    (A : TopCat.{0}) [IndiscreteTopology A] : IsGeneratedBy G A := by
  classical
  rw [IsGeneratedBy.iff_le_generatedBy]
  intro S hS
  let equiv := WithGeneratedByTopology.equiv (X := G) (Y := A)
  have hS' : IsOpen (equiv ⁻¹' S) := hS
  have htest := WithGeneratedByTopology.isOpen_iff.mp hS'
  rw [IndiscreteTopology.isOpen_iff]
  by_contra! hn
  obtain ⟨a, ha⟩ := hn.1
  obtain ⟨b, hb⟩ : Sᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using hn.2)
  let f : C(G i, A) := ⟨fun x => if x ∈ U then a else b, continuous_of_indiscreteTopology⟩
  apply hU
  have hb' : b ∉ S := hb
  have heq : f ⁻¹' equiv.symm ⁻¹' equiv ⁻¹' S = U := by
    ext x
    by_cases hx : x ∈ U <;> simp [f, hx, ha, hb']
  have hopen : IsOpen (f ⁻¹' equiv.symm ⁻¹' equiv ⁻¹' S) := htest f
  exact heq ▸ hopen

private theorem locally_closed_of_discrete (hG : ∀ i, DiscreteTopology (G i)) :
    LocallyCartesianClosed G := by
  intro B hB X Y hX hY p q
  let T := Σ b : B, {x : X // p x = b} → {y : Y // q y = b}
  let E : TopCat.{0} := @TopCat.of T ⊥
  letI : TopologicalSpace E := E.str
  letI : DiscreteTopology E := discreteTopology_bot T
  let proj : C(E, B) := ⟨Sigma.fst, continuous_of_discreteTopology⟩
  let ev : Fiber p proj → Y := fun z => (z.1.2.2 ⟨z.1.1, z.2⟩).1
  refine ⟨⟨E, generated_discrete G E, proj, ev, ?_, ?_, ?_⟩⟩
  · intro i f
    exact @continuous_of_discreteTopology _ _ (hG i) _ _ _
  · intro z
    exact (z.1.2.2 ⟨z.1.1, z.2⟩).2.trans z.2.symm
  · intro Z hZ r h _ hover
    letI := discrete_of_generated G hG Z hZ
    let k : C(Z, E) :=
      ⟨fun z => ⟨r z, fun x => ⟨h ⟨(x.1, z), x.2⟩, (hover _).trans x.2⟩⟩,
       continuous_of_discreteTopology⟩
    refine ⟨k, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rintro l ⟨hl, hval⟩
    apply ContinuousMap.ext
    intro z
    have he := hl z
    change (l z).1 = r z at he
    change l z = (⟨r z, fun x => ⟨h ⟨(x.1,z), x.2⟩, (hover _).trans x.2⟩⟩ : T)
    cases hz : l z with
    | mk b f =>
      have hb : b = r z := by simpa [hz] using he
      subst b
      congr
      funext x
      apply Subtype.ext
      have hh := hval ⟨(x.1,z), x.2⟩
      simpa [ev, fiberMap, hz] using hh

private theorem eval_respects_points {P : TopCat.{0} → Prop}
    {B X Y T : TopCat.{0}} {p : C(X, B)} {q : C(Y, B)}
    (hT : P T) (t : T) (E : SliceExponentialFor G P p q) (a b : E.space)
    (hab : E.projection a = E.projection b)
    (he : ∀ (x : X) (hx : p x = E.projection a),
      E.evaluate ⟨(x,a),hx⟩ = E.evaluate ⟨(x,b),hx.trans hab⟩) : a = b := by
  let r : C(T,B) := ⟨fun _ => E.projection a, continuous_const⟩
  let ka : C(T,E.space) := ⟨fun _ => a, continuous_const⟩
  let kb : C(T,E.space) := ⟨fun _ => b, continuous_const⟩
  have ha : ∀ z, E.projection (ka z) = r z := fun _ => rfl
  have hb : ∀ z, E.projection (kb z) = r z := fun _ => hab.symm
  let h : Fiber p r → Y := E.evaluate ∘ fiberMap ha
  have hc : Continuous (fiberMap (p := p) (q := E.projection) (r := r) (k := ka) ha) := by
    exact (continuous_subtype_val.fst.prodMk (continuous_const : Continuous (fun _ : Fiber p r => a))).subtype_mk _
  have hg : ContinuousGeneratedBy G h := fun i f => E.continuous_evaluate
    (⟨_, hc.comp f.continuous⟩ : C(G i, Fiber p E.projection))
  obtain ⟨k, hk, hunique⟩ := E.curry T hT r h hg (fun x => E.over_evaluate _)
  have eqa : ka = k := hunique _ ⟨ha, fun _ => rfl⟩
  have eqb : kb = k := hunique _ ⟨hb, fun x => (he x.1.1 x.2).symm⟩
  exact DFunLike.congr_fun (eqa.trans eqb.symm) t

private theorem continuity_descends {P : TopCat.{0} → Prop} {B X Y Z W T : TopCat.{0}}
    (hT : P T) (t : T)
    (p : C(X,B)) (q : C(Y,B)) (r : C(W,B)) (π : C(Z,W)) (hπ : IsQuotientMap π)
    (hZ : P Z)
    (E : SliceExponentialFor G P p q)
    (s : Fiber p r → Y) (hs : ∀ x : Fiber p r, q (s x) = p x.1.1)
    (hc : Continuous (s ∘ fiberMap (p := p) (q := r) (r := r.comp π) (k := π)
      (fun _ => rfl))) :
    ContinuousGeneratedBy G s := by
  let e : Fiber p (r.comp π) → Fiber p r := fiberMap (k := π) (fun _ => rfl)
  obtain ⟨k, ⟨hk, heval⟩, _⟩ :=
    E.curry Z hZ (r.comp π) (s ∘ e) hc.continuousGeneratedBy (fun x => hs (e x))
  have heq (a b : Z) (hab : π a = π b) : k a = k b := by
    let hp : E.projection (k a) = E.projection (k b) :=
      (hk a).trans ((congrArg r hab).trans (hk b).symm)
    apply eval_respects_points G hT t E (k a) (k b) hp
    intro x hx
    have ha : p x = (r.comp π) a := hx.trans (hk a)
    have hb : p x = (r.comp π) b := ha.trans (congrArg r hab)
    have hsEq : e ⟨(x,a),ha⟩ = e ⟨(x,b),hb⟩ := Subtype.ext (Prod.ext rfl hab)
    exact (heval ⟨(x,a),ha⟩).trans ((congrArg s hsEq).trans (heval ⟨(x,b),hb⟩).symm)
  let representative : W → Z := fun w => Classical.choose (hπ.surjective w)
  have hrep (w : W) : π (representative w) = w := Classical.choose_spec (hπ.surjective w)
  let k' : W → E.space := k ∘ representative
  have hcomp : k' ∘ π = k := by
    funext z
    exact heq _ _ (hrep (π z))
  have hk' : Continuous k' := hπ.continuous_iff.mpr (hcomp ▸ k.continuous)
  have hk'p (w : W) : E.projection (k' w) = r w :=
    (hk (representative w)).trans (congrArg r (hrep w))
  have hm : Continuous (fiberMap (p := p) hk'p) :=
    (continuous_subtype_val.fst.prodMk (hk'.comp continuous_subtype_val.snd)).subtype_mk _
  have he : E.evaluate ∘ fiberMap hk'p = s := by
    funext x
    let z : Fiber p (r.comp π) :=
      ⟨(x.1.1, representative x.1.2), x.2.trans (congrArg r (hrep x.1.2)).symm⟩
    have hze : e z = x := Subtype.ext (Prod.ext rfl (hrep x.1.2))
    exact (heval z).trans (congrArg s hze)
  rw [← he]
  intro i f
  exact E.continuous_evaluate (⟨_, hm.comp f.continuous⟩ : C(G i, Fiber p E.projection))


private theorem discrete_of_locally_closed (h : LocallyCartesianClosed G) :
    ∀ i, DiscreteTopology (G i) := by
  classical
  intro i
  by_contra hi
  have hex : ∃ U : Set (G i), ¬ IsOpen U := by
    by_contra! hu
    exact hi ⟨le_antisymm (fun U _ => hu U) bot_le⟩
  obtain ⟨U, hU⟩ := hex
  let genInd (A : TopCat.{0}) [IndiscreteTopology A] : IsGeneratedBy G A :=
    generated_indiscrete G i U hU A
  let B := TopCat.of FiniteWitness.Base
  let X := TopCat.of FiniteWitness.Ends
  let Y := TopCat.of FiniteWitness.Target
  let Z := TopCat.of FiniteWitness.Edges
  let p : C(X,B) := FiniteWitness.p
  let q : C(Y,B) := FiniteWitness.r
  let π : C(Z,B) := FiniteWitness.bundledQ
  let r : C(B,B) := ContinuousMap.id B
  let s : Fiber p r → Y := FiniteWitness.s
  obtain ⟨E⟩ := h B (genInd B) X Y (genInd X) (generated_discrete G Y) p q
  letI : IsGeneratedBy G X := genInd X
  letI : IsGeneratedBy G FiniteWitness.Target := generated_discrete G Y
  have hZ : IsGeneratedBy G Z := by
    change IsGeneratedBy G (FiniteWitness.Target × FiniteWitness.Ends)
    letI : IsGeneratedBy G FiniteWitness.Ends := genInd X
    -- The source is the sum of two indiscrete branches.
    letI : IsGeneratedBy G (FiniteWitness.Ends ⊕ FiniteWitness.Ends) := inferInstance
    let e : (FiniteWitness.Ends ⊕ FiniteWitness.Ends) ≃
        (FiniteWitness.Target × FiniteWitness.Ends) :=
      { toFun := Sum.elim (fun x => (false,x)) (fun x => (true,x))
        invFun := fun (i,x) => Bool.rec (Sum.inl x) (Sum.inr x) i
        left_inv := by intro x; cases x <;> rfl
        right_inv := by rintro ⟨b,x⟩; change Bool at b; cases b <;> rfl }
    have h1 : Continuous e :=
      continuous_sum_dom.2 ⟨continuous_const.prodMk continuous_id,
        continuous_const.prodMk continuous_id⟩
    have h2 : Continuous e.symm := by
      rw [continuous_def]
      intro S hS
      apply isOpen_prod_iff.2
      rintro b x hx
      change Bool at b
      cases b
      · refine ⟨{false}, Sum.inl ⁻¹' S, isOpen_discrete _, hS.preimage continuous_inl,
          rfl, hx, ?_⟩
        rintro ⟨t,u⟩ ⟨ht,hu⟩
        have ht' : t = (false : FiniteWitness.Target) := ht
        simpa [ht', e] using hu
      · refine ⟨{true}, Sum.inr ⁻¹' S, isOpen_discrete _, hS.preimage continuous_inr,
          rfl, hx, ?_⟩
        rintro ⟨t,u⟩ ⟨ht,hu⟩
        have ht' : t = (true : FiniteWitness.Target) := ht
        simpa [ht', e] using hu
    let homeo : (FiniteWitness.Ends ⊕ FiniteWitness.Ends) ≃ₜ
        (FiniteWitness.Target × FiniteWitness.Ends) := ⟨e,h1,h2⟩
    exact homeo.isQuotientMap.isGeneratedBy
  have hg := continuity_descends G (T := Point) (by infer_instance) PUnit.unit
    p q r π FiniteWitness.q_isQuotientMap hZ E s
    (fun _ => rfl) FiniteWitness.sAfter_continuous
  let A := TopCat.of (Fiber p r)
  letI : IsGeneratedBy G (Fiber p r) := genInd A
  exact FiniteWitness.s_not_continuous ((IsGeneratedBy.continuous_iff G s).mpr hg)

private theorem generated_countable (A : TopCat.{0}) (hA : Countable A) :
    IsGeneratedBy CountableGenerator A :=
  inferInstanceAs (IsGeneratedBy CountableGenerator (CountableGenerator ⟨A,hA⟩))

private theorem countably_generated_not_closed : ¬ SliceClosed CountableGenerator Point := by
  intro h
  obtain ⟨X, Z, Y, hX, hZ, hY, π', U, hπ, hU, hnU⟩ :=
    CountableWitness.exists_countable_quotient_product_witness
  let T : TopCat.{0} := TopCat.of Prop
  have hT : Countable T := (inferInstance : Countable Prop)
  let p : C(X,Point) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let q : C(T,Point) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let r : C(Y,Point) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let π : C(Z,Y) := ⟨π', hπ.continuous⟩
  let s : Fiber p r → T := fun z => z.1 ∈ U
  obtain ⟨E⟩ := h X T (generated_countable X hX) (generated_countable T hT) p q
  have hs : Continuous (s ∘ fiberMap (p := p) (q := r) (r := r.comp π) (k := π)
      (fun _ => rfl)) := continuous_Prop.2 (hU.preimage continuous_subtype_val)
  have hg := continuity_descends CountableGenerator (T := Point) (by infer_instance) PUnit.unit
    p q r π hπ (generated_countable Z hZ)
    E s (fun _ => rfl) hs
  let F := TopCat.of (Fiber p r)
  letI : Countable X := hX
  letI : Countable Y := hY
  letI : IsGeneratedBy CountableGenerator (Fiber p r) := generated_countable F inferInstance
  have hcont := (IsGeneratedBy.continuous_iff CountableGenerator s).mpr hg
  let emb : X × Y → Fiber p r := fun z => ⟨z,rfl⟩
  have hemb : Continuous emb := continuous_id.subtype_mk _
  exact hnU (continuous_Prop.1 (hcont.comp hemb))

private theorem onePointNat_not_discrete : ¬ DiscreteTopology (OnePoint ℕ) := by
  intro h
  letI := h
  exact (Set.infinite_univ : (Set.univ : Set (OnePoint ℕ)).Infinite)
    (isCompact_iff_finite.mp isCompact_univ)

private theorem simplexOne_not_discrete : ¬ DiscreteTopology (SimplexGenerator 1) := by
  intro h
  let hconn := Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hsub : Subsingleton (SimplexGenerator 1) :=
    @PreconnectedSpace.trivial_of_discrete _ _ hconn h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (SimplexGenerator 1)
  exact hxy (hsub.elim x y)

private theorem fullLimit_bijective {K : TopCat.{0} → Prop} {A T : TopCat.{0}}
    (L : FullLimit K A) (hT : K T) (t : T) : Function.Bijective L.comparison := by
  constructor
  · intro a b hab
    let g : C(T, L.space) := ⟨fun _ => a, continuous_const⟩
    let h : C(T, L.space) := ⟨fun _ => b, continuous_const⟩
    have hcomp : L.comparison.comp h = L.comparison.comp g :=
      ContinuousMap.ext fun _ => hab.symm
    obtain ⟨k, _, hk⟩ := L.lift T hT (L.comparison.comp g)
    exact DFunLike.congr_fun ((hk g rfl).trans (hk h hcomp).symm) t
  · intro a
    let g : C(T, A) := ⟨fun _ => a, continuous_const⟩
    obtain ⟨k, hk, _⟩ := L.lift T hT g
    exact ⟨k t, DFunLike.congr_fun hk t⟩

/-- Testing a map on members of the full subcategory is equivalent to
continuity after composition with the categorical limit comparison. -/
private theorem continuous_iff_fullLimit {K : TopCat.{0} → Prop} {A Y : TopCat.{0}}
    (L : FullLimit K A) (f : A → Y) :
    ContinuousGeneratedBy (@MemberGenerator K) f ↔ Continuous (f ∘ L.comparison) := by
  constructor
  · intro h
    exact h (i := ⟨L.space, L.member⟩) L.comparison
  · intro h i g
    obtain ⟨k, hk, _⟩ := L.lift i.1 i.2 g
    have he : (L.comparison : L.space → A) ∘ k = g :=
      funext (fun x => DFunLike.congr_fun hk x)
    rw [← he]
    exact h.comp k.continuous

private noncomputable def fullExponential_tested {K : TopCat.{0} → Prop}
    {B X Y T : TopCat.{0}} {p : C(X, B)} {q : C(Y, B)}
    (E : FullSliceExponential K p q) (hT : K T) (t : T)
    (pullback : ∀ (Z : TopCat.{0}), K Z → ∀ (r : C(Z, B)),
      Nonempty (FullLimit K (TopCat.of (Fiber p r)))) :
    SliceExponentialFor (@MemberGenerator K) K p q := by
  classical
  let e := Equiv.ofBijective E.pullback.comparison (fullLimit_bijective E.pullback hT t)
  let ev : Fiber p E.projection → Y := fun x => E.evaluate (e.symm x)
  have he (a : E.pullback.space) : ev (E.pullback.comparison a) = E.evaluate a :=
    congrArg E.evaluate (e.symm_apply_apply a)
  refine ⟨E.space, E.member, E.projection, ev, ?_, ?_, ?_⟩
  · apply (continuous_iff_fullLimit E.pullback ev).2
    have h : ev ∘ E.pullback.comparison = E.evaluate := funext he
    rw [h]
    exact E.evaluate.continuous
  · intro x
    have hx : E.pullback.comparison (e.symm x) = x := e.apply_symm_apply x
    simpa only [ev, hx] using E.over_evaluate (e.symm x)
  · intro Z hZ r h hcont hover
    let R := Classical.choice (pullback Z hZ r)
    let k' : C(R.space, Y) :=
      ⟨h ∘ R.comparison, (continuous_iff_fullLimit R h).1 hcont⟩
    obtain ⟨k, ⟨hk, hval⟩, hu⟩ := E.curry Z hZ r R k' (fun a => hover (R.comparison a))
    refine ⟨k, ⟨hk, ?_⟩, ?_⟩
    · intro x
      obtain ⟨a, ha⟩ := (fullLimit_bijective R hT t).surjective x
      have hb : E.pullback.comparison (e.symm (fiberMap hk x)) =
          fiberMap hk (R.comparison a) := by
        rw [ha]
        exact e.apply_symm_apply _
      exact (hval a _ hb).trans (congrArg h ha)
    · rintro l ⟨hl, hlval⟩
      refine hu l ⟨hl, ?_⟩
      intro a b hab
      rw [← he b, hab]
      exact hlval (R.comparison a)

private theorem member_of_fullLimit {K : TopCat.{0} → Prop} {A T : TopCat.{0}}
    (L : FullLimit (HomeomorphicClosure K) A) (hT : HomeomorphicClosure K T) (t : T)
    (detects : ∀ f : A → L.space,
      ContinuousGeneratedBy (@MemberGenerator (HomeomorphicClosure K)) f → Continuous f) :
    HomeomorphicClosure K A := by
  classical
  let e := Equiv.ofBijective L.comparison (fullLimit_bijective L hT t)
  have he : (e.symm : A → L.space) ∘ L.comparison = id :=
    funext e.symm_apply_apply
  have hc : Continuous e.symm :=
    detects e.symm ((continuous_iff_fullLimit L e.symm).2 (he.symm ▸ continuous_id))
  obtain ⟨X, hX, ⟨u⟩⟩ := L.member
  exact ⟨X, hX, ⟨u.trans ⟨e, L.comparison.continuous, hc⟩⟩⟩

private theorem mem_iff_indiscrete {A : Type} [TopologicalSpace A] [IndiscreteTopology A]
    {U : Set A} (hU : IsOpen U) (a b : A) : a ∈ U ↔ b ∈ U := by
  rcases (IndiscreteTopology.isOpen_iff U).1 hU with h | h <;> simp [h]

private theorem continuous_on_indiscrete {A Y : Type} [TopologicalSpace A]
    [IndiscreteTopology A] [TopologicalSpace Y] (f : A → Y)
    (h : ∀ g : C(FiniteWitness.Ends, A), Continuous (f ∘ g)) : Continuous f := by
  rw [continuous_def]
  intro U hU
  apply (IndiscreteTopology.isOpen_iff _).2
  by_cases hex : ∃ a, f a ∈ U
  · obtain ⟨a, ha⟩ := hex
    right
    ext b
    refine iff_of_true ?_ (Set.mem_univ b)
    let g : C(FiniteWitness.Ends, A) :=
      ⟨fun j => if (show Bool from j) then b else a, continuous_of_indiscreteTopology⟩
    have hopen := (h g).isOpen_preimage U hU
    exact (mem_iff_indiscrete hopen (false : FiniteWitness.Ends) true).1 ha
  · left
    ext a
    exact iff_of_false (fun ha => hex ⟨a, ha⟩) (Set.notMem_empty a)

private theorem continuous_on_discrete_product {D A Y : Type} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace A] [TopologicalSpace Y] (f : D × A → Y)
    (h : ∀ d : D, Continuous (fun a : A => f (d, a))) : Continuous f := by
  rw [continuous_def]
  intro U hU
  apply isOpen_prod_iff.2
  intro d a ha
  refine ⟨{d}, (fun b : A => f (d, b)) ⁻¹' U, isOpen_discrete _,
    (h d).isOpen_preimage U hU, rfl, ha, ?_⟩
  rintro ⟨d', a'⟩ ⟨hd, ha'⟩
  have he : d' = d := hd
  simpa [he] using ha'

namespace FullWitness

open FiniteWitness (Ends Target)

abbrev Base := Ends × Ends
abbrev Edges := Target × Base

instance : IndiscreteTopology Base := by
  constructor
  change TopologicalSpace.induced Prod.fst (⊤ : TopologicalSpace Ends) ⊓
    TopologicalSpace.induced Prod.snd (⊤ : TopologicalSpace Ends) = ⊤
  simp

def quotient (z : Edges) : Base :=
  (if (show Bool from z.2.2) then (show Bool from z.1) else z.2.1, z.2.2)

def baseMap : C(Edges, Base) := ⟨quotient, continuous_of_indiscreteTopology⟩
def p : C(Ends, Base) := ⟨fun i => (i, true), continuous_of_indiscreteTopology⟩
def q : C(Target, Base) := ⟨fun i => (i, true), continuous_of_indiscreteTopology⟩

theorem quotient_map : IsQuotientMap quotient := by
  have surj : Function.Surjective quotient := by
    rintro ⟨i, j⟩
    refine ⟨(i, i, j), ?_⟩
    change Bool at j
    cases j <;> rfl
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, surj⟩
  intro U
  refine ⟨fun hU => ?_, baseMap.continuous.isOpen_preimage U⟩
  have hm (z : Edges) : quotient z ∈ U ↔ ((false, false) : Base) ∈ U := by
    let g : Base → Edges := fun a => (z.1, a)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    have hopen := hg.isOpen_preimage (quotient ⁻¹' U) hU
    exact mem_iff_indiscrete hopen z.2 (false, false)
  apply (IndiscreteTopology.isOpen_iff U).2
  by_cases h : ((false, false) : Base) ∈ U
  · right
    ext b
    obtain ⟨z, rfl⟩ := surj b
    exact iff_of_true ((hm z).2 h) (Set.mem_univ _)
  · left
    ext b
    obtain ⟨z, rfl⟩ := surj b
    exact iff_of_false (mt (hm z).1 h) (Set.notMem_empty _)

theorem pulled_back_continuous :
    Continuous (fun z : FiniteWitness.Fiber p ((ContinuousMap.id Base).comp baseMap) =>
      (show Target from z.1.1)) := by
  have h : Continuous (fun z : FiniteWitness.Fiber p ((ContinuousMap.id Base).comp baseMap) =>
      z.1.2.1) := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  convert h using 1
  funext z
  rcases z with ⟨⟨i, b, a, j⟩, he⟩
  change Bool at j
  cases j with
  | false =>
    change (i, (true : Ends)) = (a, false) at he
    cases (congrArg Prod.snd he : true = false)
  | true =>
    change (i, (true : Ends)) = ((show Ends from b), true) at he
    exact congrArg Prod.fst he

theorem not_continuous_identity : ¬ Continuous (fun j : Ends => (show Target from j)) := by
  intro h
  have hopen := h.isOpen_preimage ({true} : Set Target) (isOpen_discrete _)
  have ht : (true : Ends) ∈ (fun j : Ends => (show Target from j)) ⁻¹'
      ({true} : Set Target) := rfl
  have hf := (mem_iff_indiscrete hopen (true : Ends) false).1 ht
  exact Bool.false_ne_true hf

end FullWitness

private theorem full_subcategory_not_locally_closed (K : TopCat.{0} → Prop)
    (hD : K DiscreteTwo) (hI : K IndiscreteTwo) : ¬ FullLocallyCartesianClosed K := by
  intro h
  let P := HomeomorphicClosure K
  let X := TopCat.of FiniteWitness.Ends
  let Y := TopCat.of FiniteWitness.Target
  let B := TopCat.of FullWitness.Base
  let Z := TopCat.of FullWitness.Edges
  have hX : P X := ⟨X, hI, ⟨Homeomorph.refl X⟩⟩
  have hY : P Y := ⟨Y, hD, ⟨Homeomorph.refl Y⟩⟩
  obtain ⟨L⟩ := h.1 X X hX hX
  have hB : P B := by
    refine member_of_fullLimit L hX (false : X) fun f hf => ?_
    exact continuous_on_indiscrete f (fun g => hf (i := ⟨X, hX⟩) g)
  obtain ⟨M⟩ := h.1 Y B hY hB
  have hZ : P Z := by
    refine member_of_fullLimit M hX (false : X) fun f hf => ?_
    apply continuous_on_discrete_product f
    intro d
    let g : C(B, Y × B) := ⟨fun a => (d, a), continuous_const.prodMk continuous_id⟩
    exact hf (i := ⟨B, hB⟩) g
  let p : C(X, B) := FullWitness.p
  let q : C(Y, B) := FullWitness.q
  let r : C(B, B) := ContinuousMap.id B
  let π : C(Z, B) := FullWitness.baseMap
  let s : Fiber p r → Y := fun z => z.1.1
  obtain ⟨E₀⟩ := h.2.2 B X Y hB hX hY p q
  let E := fullExponential_tested E₀ hX (false : X) (fun W hW map => h.2.1 B X W hB hX hW p map)
  have hg := continuity_descends (@MemberGenerator P) hX (false : X) p q r π
    FullWitness.quotient_map hZ E s (fun _ => rfl) FullWitness.pulled_back_continuous
  let g : C(X, Fiber p r) :=
    ⟨fun x => ⟨(x, p x), rfl⟩, (continuous_id.prodMk p.continuous).subtype_mk _⟩
  exact FullWitness.not_continuous_identity (hg (i := ⟨X, hX⟩) g)

private theorem solve : type_of% @main := by
  refine ⟨fun G => ⟨discrete_of_locally_closed G, locally_closed_of_discrete G⟩,
    ?_, ?_, ?_, countably_generated_not_closed, full_subcategory_not_locally_closed⟩
  · intro h
    exact onePointNat_not_discrete (discrete_of_locally_closed CompactHausdorffGenerator h
      ⟨TopCat.of (OnePoint ℕ), inferInstance, inferInstance⟩)
  · exact fun h => onePointNat_not_discrete (discrete_of_locally_closed SequenceGenerator h PUnit.unit)
  · exact fun h => simplexOne_not_discrete (discrete_of_locally_closed SimplexGenerator h 1)

end OMA.S_mo_225374

theorem OMA.solution : type_of% @OMA.S_mo_225374.main := OMA.S_mo_225374.solve
