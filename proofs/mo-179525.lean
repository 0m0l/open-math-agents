import OMAStatements.S_mo_179525

open OMA.S_mo_179525.SymbolTest Bundle Filter
open scoped Topology Manifold ContDiff
noncomputable section
namespace HorizontalProof

variable {H F B G V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ H] in
private lemma patches (U : Set H) (P : H → ℝ → Prop)
    (monoP : ∀ x a b, a ≤ b → P x a → P x b)
    (loc : ∀ x ∈ U, ∃ W : Set H, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∃ C, ∀ y ∈ W, P y C)
    (bad : ¬ ∃ C, ∀ y ∈ U, P y C) :
    ∃ W : ℕ → Set H, (∀ n, IsOpen (W n) ∧ W n ⊆ U ∧ ∃ x ∈ W n, ¬ P x (n : ℝ)) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  classical
  have hU : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨W, ho, hw, hs, _⟩ := loc x hx
    exact mem_of_superset (ho.mem_nhds hw) hs
  let R := {V : Set H // IsOpen V ∧ V ⊆ U ∧ ¬ ∃ C, ∀ y ∈ V, P y C}
  have step : ∀ (n : ℕ) (V : R), ∃ (W : Set H) (Z : R),
      IsOpen W ∧ W ⊆ V.val ∧ (∃ x ∈ W, ¬ P x (n : ℝ)) ∧
      Z.val ⊆ V.val ∧ Disjoint W Z.val := by
    intro n V
    have fail : ¬ ∀ x ∈ V.val, P x (n : ℝ) := fun h => V.property.2.2 ⟨_, h⟩
    push Not at fail
    obtain ⟨x, hx, hbad⟩ := fail
    obtain ⟨D, hd, hxd, _, C, hC⟩ := loc x (V.property.2.1 hx)
    obtain ⟨K, hk, hc, hs⟩ := exists_mem_nhds_isClosed_subset (hd.mem_nhds hxd)
    have hz : ¬ ∃ A, ∀ y ∈ V.val \ K, P y A := by
      rintro ⟨A, hA⟩
      refine V.property.2.2 ⟨max A C, fun y hy => ?_⟩
      by_cases hyk : y ∈ K
      · exact monoP y C _ (le_max_right _ _) (hC y (hs hyk))
      · exact monoP y A _ (le_max_left _ _) (hA y ⟨hy, hyk⟩)
    exact ⟨V.val ∩ interior K,
      ⟨V.val \ K, V.property.1.sdiff hc, fun _ hy => V.property.2.1 hy.1, hz⟩,
      V.property.1.inter isOpen_interior, fun _ hy => hy.1,
      ⟨x, ⟨hx, mem_interior_iff_mem_nhds.mpr hk⟩, hbad⟩, fun _ hy => hy.1,
      Set.disjoint_left.mpr fun _ hy hz' => hz'.2 (interior_subset hy.2)⟩
  choose W advance spec using step
  let V : ℕ → R := Nat.rec (motive := fun _ => R) ⟨U, hU, Set.Subset.rfl, bad⟩ advance
  have dec : Antitone (fun i => (V i).val) :=
    antitone_nat_of_succ_le fun i => (spec i (V i)).2.2.2.1
  have sep : ∀ i j : ℕ, i < j → Disjoint (W i (V i)) (W j (V j)) := by
    intro i j hij
    have hd : Disjoint (W i (V i)) (V (i + 1)).val := (spec i (V i)).2.2.2.2
    exact hd.mono_right (Set.Subset.trans (spec j (V j)).2.1 (dec (Nat.succ_le_of_lt hij)))
  refine ⟨fun i => W i (V i), fun i => ?_, ?_⟩
  · obtain ⟨ho, hs, he, _⟩ := spec i (V i)
    exact ⟨ho, hs.trans (V i).property.2.1, he⟩
  · intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact sep i j h
    · exact (sep j i h).symm

private lemma vert_change (f : V → G) (d : F ≃L[ℝ] V) (ws : List F) (v : F) :
    vertical f (ws.map d) (d v) = vertical (fun w => f (d w)) ws v := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, vertical]
    apply congrArg (fun g : ℝ → G => deriv g 0)
    funext t
    simpa only [map_add, map_smul] using ih (v + t • w)

variable {E : B → Type} [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  {c : H → B} {U K : Set H}

private lemma mixed_change (T : Lift E c) (e : Frame E c F)
    (hU : IsOpen U)
    (he : ∀ x ∈ U, ∀ y ∈ U, ∀ v, T x y (e x v) = e y v)
    (a : ∀ b, E b → G) (us : List H) (ws : List F) (v : F) (x : H) (hx : x ∈ U) :
    mixed T a us x (ws.map (e x)) (e x v) =
      baseD (fun y => vertical (fun w => a (c y) (e y w)) ws v) us x := by
  induction us generalizing x with
  | nil => exact vert_change (a (c x)) (e x) ws v
  | cons u us ih =>
    rw [mixed, baseD]
    apply Filter.EventuallyEq.deriv_eq
    have hc : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    have ht : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ U :=
      hc.continuousAt.eventually (hU.eventually_mem (by simpa using hx))
    filter_upwards [ht] with t hy
    have hfun : (T x (x + t • u)) ∘ (e x) = ⇑(e (x + t • u)) :=
      funext (he x hx _ hy)
    simp only [List.map_map, hfun, he x hx _ hy]
    exact ih _ hy

variable {L : Lift E c} {r : Radius E c} {a : ∀ b, E b → G} {m : ℝ}

private lemma transfer (e : Frame E c F) (ho : IsOpen U)
    (hr : ∀ x ∈ U, ∀ w, r x (e x w) = ‖w‖)
    (he : ∀ x ∈ U, ∀ y ∈ U, ∀ v, L x y (e x v) = e y v)
    (us : List H) (k : ℕ) (x : H) (hx : x ∈ U) (C : ℝ) :
    ChartBound e a m us k x C ↔ FibreBound L r a m us k x C := by
  constructor
  · intro h v ws hk hw
    have hv := h ((e x).symm v) (ws.map (e x).symm) (by simpa using hk) (by
      intro w hmem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
      rw [← hr x hx, ContinuousLinearEquiv.apply_symm_apply]
      exact hw z hz)
    rw [← mixed_change L e ho he a us _ _ x hx, ← hr x hx] at hv
    simpa [List.map_map, Function.comp_def] using hv
  · intro h v ws hk hw
    have hv := h (e x v) (ws.map (e x)) (by simpa using hk) (by
      intro w hmem
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
      rw [hr x hx]
      exact hw z hz)
    rw [hr x hx, mixed_change L e ho he a us ws v x hx] at hv
    exact hv

variable [TopologicalSpace B] [ChartedSpace H B]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

private lemma toLocal (h : Intrinsic F c K m a) : LocalEstimates F c K m a := by
  intro U hu ho e hs us k
  let T : Lift E c := fun x y v => e y ((e x).symm v)
  let R : Radius E c := fun x v => ‖(e x).symm v‖
  have hr : ∀ x ∈ U, ∀ w, R x (e x w) = ‖w‖ := by intros; simp [R]
  have he : ∀ x ∈ U, ∀ y ∈ U, ∀ w, T x y (e x w) = e y w := by intros; simp [T]
  have hc : Connection F U T R := by
    intro x hx
    refine ⟨⟨e x, hr x hx⟩, U, ho, hx, Set.Subset.rfl, ?_, ?_, ?_, ?_⟩
    · exact fun y _ => ⟨(e x).symm.trans (e y), fun _ => rfl⟩
    · exact fun v => hs ((e x).symm v)
    · intros; simp [R, T]
    · intros; simp [T]
  obtain ⟨C, hC⟩ := h U hu ho T R hc us k
  exact ⟨C, fun x hx => (transfer e ho hr he us k x hx C).mpr (hC x hx)⟩

variable [VectorBundle ℝ F E]

private lemma adapted (hc : Connection F U L r) (x : H) (hx : x ∈ U) :
    ∃ W : Set H, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
    ∃ e : Frame E c F, SmoothFrame W e ∧
      (∀ y ∈ W, ∀ w, r y (e y w) = ‖w‖) ∧
      (∀ y ∈ W, ∀ z ∈ W, ∀ w, L y z (e y w) = e z w) := by
  classical
  obtain ⟨⟨d, hd⟩, W, ho, hxw, hw, hl, hs, hr, he⟩ := hc x hx
  have ex : ∀ y, ∃ g : F ≃L[ℝ] E (c y), y ∈ W → ∀ w, g w = L x y (d w) := by
    intro y
    by_cases hy : y ∈ W
    · obtain ⟨l, h⟩ := hl y hy
      exact ⟨d.trans l, fun _ w => (h (d w)).symm⟩
    · exact ⟨(VectorBundle.continuousLinearEquivAt ℝ F E (c y)).symm,
        fun h => (hy h).elim⟩
  choose e eq using ex
  refine ⟨W, ho, hxw, hw, e, ?_, ?_, ?_⟩
  · intro v
    apply (hs (d v)).congr
    intro y hy
    simp only [eq y hy]
  · intro y hy w
    rw [eq y hy, hr y hy, hd]
  · intro y hy z hz w
    rw [eq y hy, eq z hz, he y hy z hz]

/- If the full-domain estimate failed, local boundedness would supply
disjoint neighborhoods with failures at levels n. Only on this disjoint
union do we assemble a single chart, to contradict its uniform estimate. -/
private lemma toIntrinsic (h : LocalEstimates F c K m a) : Intrinsic F c K m a := by
  classical
  intro U hu _ L r hc us k
  let P := FibreBound L r a m us k
  have loc : ∀ x ∈ U, ∃ W : Set H, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ C, ∀ y ∈ W, P y C := by
    intro x hx
    obtain ⟨W, ho, hxw, hw, e, hs, hr, he⟩ := adapted hc x hx
    obtain ⟨C, hC⟩ := h W (hw.trans hu) ho e hs us k
    exact ⟨W, ho, hxw, hw, C, fun y hy =>
      (transfer e ho hr he us k y hy C).mp (hC y hy)⟩
  by_contra bad
  obtain ⟨W, hw, sep⟩ := patches U P
    (fun _ _ _ le h' v ws hk hn => (h' v ws hk hn).trans le) loc bad
  have ex : ∀ n : ℕ, ∃ V : Set H, IsOpen V ∧ V ⊆ W n ∧
      (∃ x ∈ V, ¬ P x (n : ℝ)) ∧
      ∃ e : Frame E c F, SmoothFrame V e ∧
        (∀ y ∈ V, ∀ w, r y (e y w) = ‖w‖) ∧
        (∀ y ∈ V, ∀ z ∈ V, ∀ w, L y z (e y w) = e z w) := by
    intro n
    obtain ⟨ho, hs, x, hx, fail⟩ := hw n
    obtain ⟨D, hd, hxd, _, e, sm, hr, he⟩ := adapted hc x (hs hx)
    exact ⟨W n ∩ D, ho.inter hd, Set.inter_subset_left, ⟨x, ⟨hx, hxd⟩, fail⟩,
      e, fun v => (sm v).mono Set.inter_subset_right, fun y hy => hr y hy.2,
      fun y hy z hz => he y hy.2 z hz.2⟩
  choose V vo vw vf ve using ex
  choose f sm rad par using ve
  have glue : ∀ y, ∃ g : F ≃L[ℝ] E (c y), ∀ n, y ∈ V n → g = f n y := by
    intro y
    by_cases hy : ∃ i, y ∈ V i
    · obtain ⟨i, hi⟩ := hy
      refine ⟨f i y, fun n hn => ?_⟩
      have eq : i = n := by
        by_contra ne
        exact Set.disjoint_left.mp (sep ne) (vw i hi) (vw n hn)
      rw [eq]
    · exact ⟨f 0 y, fun n hn => (hy ⟨n, hn⟩).elim⟩
  choose e eq using glue
  have smooth : SmoothFrame (⋃ n, V n) e := by
    intro v
    apply contMDiffOn_of_locally_contMDiffOn
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    refine ⟨V n, vo n, hn, ((sm n v).mono Set.inter_subset_right).congr ?_⟩
    intro z hz
    simp only [eq z n hz.2]
  obtain ⟨C, bound⟩ := h _ (Set.iUnion_subset fun n =>
    (vw n).trans ((hw n).2.1.trans hu)) (isOpen_iUnion vo) e smooth us k
  obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨x, hx, fail⟩ := vf n
  apply fail
  have hr : ∀ y ∈ V n, ∀ w, r y (e y w) = ‖w‖ := by
    intro y hy
    rw [eq y n hy]
    exact rad n y hy
  have he : ∀ y ∈ V n, ∀ z ∈ V n, ∀ w, L y z (e y w) = e z w := by
    intro y hy z hz
    rw [eq y n hy, eq z n hz]
    exact par n y hy z hz
  have b : P x C := (transfer e (vo n) hr he us k x hx C).mp
    (bound x (Set.mem_iUnion.mpr ⟨n, hx⟩))
  exact fun v ws hk hn' => (b v ws hk hn').trans hn.le

end HorizontalProof
open HorizontalProof

theorem OMA.solution : type_of% @OMA.S_mo_179525.main := by
  intro H F B G _ _ _ _ _ _ _ _ _ _ _ E _ _ _ _ _ _ a _ m c _ _
  exact ⟨toIntrinsic, toLocal⟩
