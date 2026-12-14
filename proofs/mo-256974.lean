import OMAStatements.S_mo_256974

open scoped DirectSum
open OMA.S_mo_256974

namespace OMA.S_mo_256974

section Growth

variable {k L M : Type*} [Field k] [AddCommGroup M] [Module k M]
variable (a : L → Module.End k M) (S : Finset L) (T : Finset M)

private theorem growth_mono : Monotone (growth a S T) :=
  monotone_nat_of_le_succ fun n => by
    rw [growth]
    exact le_sup_left

private theorem growth_finite (n : ℕ) : Module.Finite k (growth a S T n) := by
  induction n with
  | zero =>
    rw [growth]
    exact Module.Finite.span_of_finite k T.finite_toSet
  | succ n ih =>
    let _ : Module.Finite k (growth a S T n) := ih
    rw [growth]
    infer_instance

private theorem step_growth {x : L} (hx : x ∈ S) (n : ℕ) :
    (growth a S T n).map (a x) ≤ growth a S T (n + 1) := by
  rw [growth]
  exact (le_iSup (fun y : S => (growth a S T n).map (a y)) ⟨x, hx⟩).trans le_sup_right

private theorem growth_compare_seeds {T' : Finset M} (h : ∀ t ∈ T, t ∈ growth a S T' 0) :
    ∀ n, growth a S T n ≤ growth a S T' n := by
  intro n
  induction n with
  | zero => exact Submodule.span_le.mpr h
  | succ n ih =>
    rw [growth, sup_le_iff]
    exact ⟨ih.trans (growth_mono a S T' (Nat.le_succ n)),
      iSup_le fun x => (Submodule.map_mono ih).trans (step_growth a S T' x.property n)⟩

end Growth

namespace Filtration

variable {k L M : Type*} [Field k] [AddCommGroup M] [Module k M]
variable {a : L → Module.End k M} (F : Filtration a)

private theorem before_le (n : ℕ) : F.before n ≤ F.piece n := by
  cases n with
  | zero => exact bot_le
  | succ n => exact F.mono (Nat.le_succ n)

private theorem finset_in_piece (T : Finset M) : ∃ d, ∀ t ∈ T, t ∈ F.piece d := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert t T ht ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := F.exhaustive t
    refine ⟨max d e, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact F.mono (le_max_right _ _) he
    · exact F.mono (le_max_left _ _) (hd _ hy)

private theorem growth_le_piece (S : Finset L) (T : Finset M) {d : ℕ}
    (h : ∀ t ∈ T, t ∈ F.piece d) (n : ℕ) :
    growth a S T n ≤ F.piece (d + n) := by
  induction n with
  | zero => exact Submodule.span_le.mpr h
  | succ n ih =>
    rw [growth, sup_le_iff]
    refine ⟨ih.trans (F.mono (Nat.le_succ _)), iSup_le fun x => ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact F.step x (d + n) (ih hm)

private noncomputable def component (n : ℕ) : F.Gr →ₗ[k] F.Grade n :=
  DirectSum.component k ℕ F.Grade n

@[simp] private theorem component_include_same (n : ℕ) (v : F.Grade n) :
    F.component n (F.ofGrade n v) = v := by
  simp [component, ofGrade]

@[simp] private theorem component_include_ne {i j : ℕ} (h : i ≠ j) (v : F.Grade j) :
    F.component i (F.ofGrade j v) = 0 := by
  simp [component, ofGrade, DirectSum.component.of, Ne.symm h]

private theorem gradedAction_include (x : L) (n : ℕ) (v : F.Grade n) :
    F.gradedAction x (F.ofGrade n v) = F.ofGrade (n + 1) (F.raise x n v) := by
  simp [gradedAction, ofGrade]

/-- The degree-n symbols contributed by a subspace come from its intersection with the
degree-n filtration piece. -/
private noncomputable def layerMap (W : Submodule k M) (n : ℕ) :
    ↥(W ⊓ F.piece n) →ₗ[k] F.Gr :=
  (F.ofGrade n).comp ((F.symbol n).comp (Submodule.inclusion inf_le_right))

private noncomputable def layer (W : Submodule k M) (n : ℕ) : Submodule k F.Gr :=
  LinearMap.range (F.layerMap W n)

private theorem mem_layer {W : Submodule k M} {n : ℕ} {v : F.Gr} :
    v ∈ F.layer W n ↔
      ∃ m : F.piece n, (m : M) ∈ W ∧ F.ofGrade n (F.symbol n m) = v := by
  constructor
  · rintro ⟨⟨m, hm, hn⟩, rfl⟩
    exact ⟨⟨m, hn⟩, hm, rfl⟩
  · rintro ⟨⟨m, hn⟩, hm, rfl⟩
    exact ⟨⟨m, hm, hn⟩, rfl⟩

private noncomputable def truncation (W : Submodule k M) : ℕ → Submodule k F.Gr
  | 0 => F.layer W 0
  | n + 1 => truncation W n ⊔ F.layer W (n + 1)

private theorem truncation_le {W : Submodule k M} {U : Submodule k F.Gr}
    (n : ℕ) (h : ∀ i ≤ n, F.layer W i ≤ U) : F.truncation W n ≤ U := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [truncation, sup_le_iff]
    exact ⟨ih (fun i hi => h i (hi.trans (Nat.le_succ _))), h (n + 1) le_rfl⟩

private theorem layer_le_truncation (W : Submodule k M) {i n : ℕ} (h : i ≤ n) :
    F.layer W i ≤ F.truncation W n := by
  induction n with
  | zero => simp [Nat.eq_zero_of_le_zero h, truncation]
  | succ n ih =>
    rw [truncation]
    rcases Nat.lt_or_eq_of_le h with hi | rfl
    · exact (ih (Nat.le_of_lt_succ hi)).trans le_sup_left
    · exact le_sup_right

private theorem layer_disjoint (W : Submodule k M) (n : ℕ) :
    F.truncation W n ⊓ F.layer W (n + 1) = ⊥ := by
  have lower : F.truncation W n ≤ LinearMap.ker (F.component (n + 1)) := by
    apply F.truncation_le
    intro i hi v hv
    obtain ⟨m, _, rfl⟩ := (F.mem_layer).mp hv
    exact LinearMap.mem_ker.mpr (F.component_include_ne (by omega) _)
  apply (Submodule.eq_bot_iff _).mpr
  rintro v ⟨hv, hw⟩
  have hz := LinearMap.mem_ker.mp (lower hv)
  obtain ⟨m, _, rfl⟩ := (F.mem_layer).mp hw
  simpa using congrArg (F.ofGrade (n + 1)) (by simpa using hz :
    F.symbol (n + 1) m = 0)

private theorem layer_ker (W : Submodule k M) (n : ℕ) :
    LinearMap.ker (F.layerMap W n) = (W ⊓ F.before n).comap (W ⊓ F.piece n).subtype := by
  ext m
  rw [LinearMap.mem_ker]
  change F.ofGrade n (F.symbol n ⟨m.val, m.property.2⟩) = 0 ↔
    m.val ∈ W ⊓ F.before n
  have hinj : Function.Injective (F.ofGrade n) :=
    Function.LeftInverse.injective (F.component_include_same n)
  rw [← map_zero (F.ofGrade n), hinj.eq_iff]
  change (F.previous n).mkQ _ = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h => ⟨m.property.1, h⟩, fun h => h.2⟩

private theorem rank_truncation (W : Submodule k M) (n : ℕ) :
    Module.rank k (F.truncation W n) = Module.rank k ↥(W ⊓ F.piece n) := by
  have layer_eq : ∀ i, Module.rank k (F.layer W i) +
      Module.rank k ↥(W ⊓ F.before i) = Module.rank k ↥(W ⊓ F.piece i) := by
    intro i
    have h := LinearMap.rank_range_add_rank_ker
      (R := k) (M := ↥(W ⊓ F.piece i)) (M₁ := F.Gr) (F.layerMap W i)
    rw [F.layer_ker] at h
    rw [← (Submodule.comapSubtypeEquivOfLe (inf_le_inf_left W (F.before_le i))).rank_eq]
    exact h
  induction n with
  | zero =>
    have h := layer_eq 0
    have hz : W ⊓ F.before 0 = (⊥ : Submodule k M) := inf_bot_eq W
    rw [hz, rank_bot, add_zero] at h
    exact h
  | succ n ih =>
    have h := Submodule.rank_sup_add_rank_inf_eq (R := k) (M := F.Gr)
      (F.truncation W n) (F.layer W (n + 1))
    rw [F.layer_disjoint, rank_bot, add_zero, ih] at h
    rw [truncation, h, add_comm]
    exact layer_eq (n + 1)

private noncomputable def gradedSubspace (W : Submodule k M) : Submodule k F.Gr :=
  ⨆ n, F.layer W n

private theorem gradedSubspace_mono {W V : Submodule k M} (h : W ≤ V) :
    F.gradedSubspace W ≤ F.gradedSubspace V := by
  refine iSup_le fun n y hy => Submodule.mem_iSup_of_mem n ?_
  obtain ⟨m, hm, rfl⟩ := (F.mem_layer).mp hy
  exact (F.mem_layer).mpr ⟨m, h hm, rfl⟩

private theorem action_gradedSubspace {W V : Submodule k M} {x : L} (h : W.map (a x) ≤ V) :
    (F.gradedSubspace W).map (F.gradedAction x) ≤ F.gradedSubspace V := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun n y hy => ?_
  obtain ⟨m, hm, rfl⟩ := (F.mem_layer).mp hy
  change F.gradedAction x (F.ofGrade n (F.symbol n m)) ∈ F.gradedSubspace V
  rw [F.gradedAction_include]
  apply Submodule.mem_iSup_of_mem (n + 1)
  exact (F.mem_layer).mpr ⟨⟨a x m, F.step x n m.property⟩, h ⟨m, hm, rfl⟩, rfl⟩

private theorem gradedSubspace_eq_truncation {W : Submodule k M} {d : ℕ}
    (hd : W ≤ F.piece d) :
    F.gradedSubspace W = F.truncation W d := by
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases hi : i ≤ d
    · exact F.layer_le_truncation W hi
    · rintro y hy
      obtain ⟨m, hm, rfl⟩ := (F.mem_layer).mp hy
      have hbefore : (m : M) ∈ F.before i := by
        cases i with
        | zero => omega
        | succ i => exact F.mono (by omega : d ≤ i) (hd hm)
      have hz : F.symbol i m = 0 := by
        rw [symbol, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hbefore
      simp [hz]
  · exact F.truncation_le d fun i _ => le_iSup _ i

private theorem rank_gradedSubspace {W : Submodule k M} {d : ℕ} (h : W ≤ F.piece d) :
    Module.rank k (F.gradedSubspace W) = Module.rank k W := by
  rw [F.gradedSubspace_eq_truncation h, F.rank_truncation, inf_eq_left.mpr h]

private theorem sum_components (v : F.Gr) [∀ i (c : F.Grade i), Decidable (c ≠ 0)] :
    (∑ i ∈ v.support, F.ofGrade i (v i)) = v :=
  DirectSum.sum_support_of v

/-- Lift each homogeneous component of each graded starting vector to the module. -/
private theorem lift_seeds (S : Finset L) (T : Finset F.Gr) :
    ∃ T' : Finset M, ∀ t ∈ T, t ∈ F.gradedSubspace (growth a S T' 0) := by
  classical
  let lift (n : ℕ) (v : F.Grade n) :=
    Classical.choose ((F.previous n).mkQ_surjective v)
  have lift_spec (n : ℕ) (v : F.Grade n) : F.symbol n (lift n v) = v :=
    Classical.choose_spec ((F.previous n).mkQ_surjective v)
  let T' := T.biUnion fun t => t.support.image fun i => (lift i (t i) : M)
  refine ⟨T', fun t ht => ?_⟩
  rw [← F.sum_components t]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.mem_iSup_of_mem i
  exact (F.mem_layer).mpr ⟨lift i (t i), Submodule.subset_span (s := (T' : Set M))
    (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hi⟩), by rw [lift_spec]⟩

private theorem growth_le_gradedSubspace (S : Finset L) (T : Finset F.Gr) (T' : Finset M)
    (h : ∀ t ∈ T, t ∈ F.gradedSubspace (growth a S T' 0)) (n : ℕ) :
    growth F.gradedAction S T n ≤ F.gradedSubspace (growth a S T' n) := by
  induction n with
  | zero => exact Submodule.span_le.mpr h
  | succ n ih =>
    rw [growth, sup_le_iff]
    exact ⟨ih.trans (F.gradedSubspace_mono (growth_mono a S T' (Nat.le_succ n))),
      iSup_le fun x => (Submodule.map_mono ih).trans
        (F.action_gradedSubspace (step_growth a S T' x.property n))⟩

private theorem dimension_upper (S : Finset L) (T : Finset F.Gr) :
    ∃ T' : Finset M, ∀ n : ℕ, Module.finrank k (growth F.gradedAction S T n) ≤
      Module.finrank k (growth a S T' n) := by
  obtain ⟨T', hT'⟩ := F.lift_seeds S T
  obtain ⟨d, hd⟩ := F.finset_in_piece T'
  refine ⟨T', fun n => ?_⟩
  have h := Submodule.rank_mono (F.growth_le_gradedSubspace S T T' hT' n)
  rw [F.rank_gradedSubspace (F.growth_le_piece S T' hd n)] at h
  let _ := growth_finite a S T' n
  exact Module.finrank_le_finrank_of_rank_le_rank
    (by simpa only [Cardinal.lift_id] using h) (Module.rank_lt_aleph0 k _)

private noncomputable def projection (i : ℕ) : Module.End k F.Gr :=
  (F.ofGrade i).comp (F.component i)

private theorem projection_action_zero (x : L) (v : F.Gr) :
    F.projection 0 (F.gradedAction x v) = 0 := by
  have h : (F.projection 0).comp (F.gradedAction x) = 0 := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro b
    change F.ofGrade 0 (F.component 0 (F.gradedAction x (F.ofGrade j b))) = 0
    rw [F.gradedAction_include, F.component_include_ne (by omega), map_zero]
  exact DFunLike.congr_fun h v

private theorem projection_action (x : L) (i : ℕ) (v : F.Gr) :
    F.projection (i + 1) (F.gradedAction x v) = F.gradedAction x (F.projection i v) := by
  have h : (F.projection (i + 1)).comp (F.gradedAction x) =
      (F.gradedAction x).comp (F.projection i) := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro b
    change F.ofGrade (i + 1) (F.component (i + 1) (F.gradedAction x (F.ofGrade j b))) =
      F.gradedAction x (F.ofGrade i (F.component i (F.ofGrade j b)))
    by_cases hij : i = j
    · subst j
      rw [F.component_include_same, F.gradedAction_include, F.component_include_same]
    · rw [F.component_include_ne hij, F.gradedAction_include,
        F.component_include_ne (by omega : i + 1 ≠ j + 1), map_zero, map_zero, map_zero]
  exact DFunLike.congr_fun h v

private theorem homogeneous_seeds (S : Finset L) (T : Finset F.Gr)
    (h : (⨆ n, growth F.gradedAction S T n) = ⊤) :
    ∃ T' : Finset F.Gr,
      (⨆ n, growth F.gradedAction S T' n) = ⊤ ∧
        ∀ t ∈ T', ∃ (i : ℕ) (v : F.Grade i), t = F.ofGrade i v := by
  classical
  let T' := T.biUnion fun t => t.support.image fun i => F.ofGrade i (t i)
  refine ⟨T', ?_, ?_⟩
  · apply top_unique
    rw [← h]
    apply iSup_mono
    apply growth_compare_seeds
    intro t ht
    rw [← F.sum_components t]
    exact Submodule.sum_mem _ fun i hi => Submodule.subset_span (s := (T' : Set F.Gr))
      (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hi⟩)
  · intro t ht
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, v i, hi.symm⟩

set_option maxHeartbeats 800000 in
private theorem projection_growth (S : Finset L) (T : Finset F.Gr)
    (homogeneous : ∀ t ∈ T, ∃ (i : ℕ) (v : F.Grade i), t = F.ofGrade i v)
    (n : ℕ) : ∀ i, (growth F.gradedAction S T n).map (F.projection i) ≤
      growth F.gradedAction S T i := by
  induction n with
  | zero =>
    intro i
    rw [Submodule.map_le_iff_le_comap, growth]
    apply Submodule.span_le.mpr
    intro t ht
    obtain ⟨j, v, rfl⟩ := homogeneous t ht
    change F.ofGrade i (F.component i (F.ofGrade j v)) ∈ growth F.gradedAction S T i
    by_cases h : i = j
    · subst j
      rw [F.component_include_same]
      exact growth_mono F.gradedAction S T (Nat.zero_le i) (Submodule.subset_span ht)
    · rw [F.component_include_ne h, map_zero]
      exact Submodule.zero_mem _
  | succ n ih =>
    intro i
    rw [Submodule.map_le_iff_le_comap, growth, sup_le_iff]
    refine ⟨Submodule.map_le_iff_le_comap.mp (ih i), iSup_le fun x => ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    change F.projection i (F.gradedAction x v) ∈ growth F.gradedAction S T i
    cases i with
    | zero =>
      rw [F.projection_action_zero]
      exact Submodule.zero_mem _
    | succ i =>
      rw [F.projection_action]
      have hv' : F.projection i v ∈ growth F.gradedAction S T i :=
        ih i (Submodule.mem_map_of_mem hv)
      have hmap : F.gradedAction x (F.projection i v) ∈
          (growth F.gradedAction S T i).map (F.gradedAction x) :=
        Submodule.mem_map_of_mem (f := F.gradedAction (x : L)) hv'
      have hstep : (growth F.gradedAction S T i).map (F.gradedAction x) ≤
          growth F.gradedAction S T (i + 1) :=
        step_growth (k := k) (M := F.Gr) F.gradedAction S T x.property i
      exact hstep hmap

private theorem good_truncation (h : F.Good) :
    ∃ (S : Finset L) (T : Finset F.Gr), ∀ n,
      F.truncation ⊤ n ≤ growth F.gradedAction S T n := by
  obtain ⟨S, T, h⟩ := h
  obtain ⟨T', hspan, hhom⟩ := F.homogeneous_seeds S T h
  refine ⟨S, T', fun n => F.truncation_le n (fun i hi y hy => ?_)⟩
  obtain ⟨m, _, rfl⟩ := (F.mem_layer).mp hy
  let v := F.ofGrade i (F.symbol i m)
  have hv : v ∈ ⨆ j, growth F.gradedAction S T' j := by simp [hspan]
  rw [Submodule.mem_iSup_of_directed _ (growth_mono F.gradedAction S T').directed_le] at hv
  obtain ⟨j, hj⟩ := hv
  have hp : F.projection i v ∈ growth F.gradedAction S T' i :=
    F.projection_growth S T' hhom j i (Submodule.mem_map_of_mem hj)
  have hpv : F.projection i v = v := by
    change F.ofGrade i (F.component i (F.ofGrade i (F.symbol i m))) = v
    rw [F.component_include_same]
  rw [hpv] at hp
  exact growth_mono F.gradedAction S T' hi hp

private theorem dimension_lower (h : F.Good) (S : Finset L) (T : Finset M) :
    ∃ (S' : Finset L) (T' : Finset F.Gr) (d : ℕ), ∀ n : ℕ,
      Module.finrank k (growth a S T n) ≤
        Module.finrank k (growth F.gradedAction S' T' (d + n)) := by
  obtain ⟨S', T', htrunc⟩ := F.good_truncation h
  obtain ⟨d, hd⟩ := F.finset_in_piece T
  refine ⟨S', T', d, fun n => ?_⟩
  have hg := Submodule.rank_mono (F.growth_le_piece S T hd n)
  have ht := Submodule.rank_mono (htrunc (d + n))
  rw [F.rank_truncation, top_inf_eq] at ht
  let _ := growth_finite F.gradedAction S' T' (d + n)
  exact Module.finrank_le_finrank_of_rank_le_rank
    (by simpa only [Cardinal.lift_id] using hg.trans ht) (Module.rank_lt_aleph0 k _)

private theorem shift_bound (d : ℕ) (e : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (((d + n : ℕ) : ℝ) + 1) ^ e ≤ D * ((n : ℝ) + 1) ^ e := by
  by_cases he : 0 ≤ e
  · refine ⟨((d : ℝ) + 1) ^ e, by positivity, fun n => ?_⟩
    rw [← Real.mul_rpow (by positivity : 0 ≤ (d : ℝ) + 1)
      (by positivity : 0 ≤ (n : ℝ) + 1)]
    apply Real.rpow_le_rpow (by positivity) _ he
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]
  · refine ⟨1, zero_le_one, fun n => ?_⟩
    rw [one_mul]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (le_of_not_ge he)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d]

private theorem gk_upper : gkDimension (k := k) (M := F.Gr) F.gradedAction ≤
    gkDimension (k := k) a := by
  apply sInf_le_sInf
  rintro r ⟨e, rfl, he⟩
  refine ⟨e, rfl, fun S T => ?_⟩
  obtain ⟨T', hT'⟩ := F.dimension_upper S T
  obtain ⟨C, hC, h⟩ := he S T'
  exact ⟨C, hC, fun n => (Nat.cast_le.mpr (hT' n)).trans (h n)⟩

private theorem gk_lower (hgood : F.Good) : gkDimension (k := k) a ≤
    gkDimension (k := k) (M := F.Gr) F.gradedAction := by
  apply sInf_le_sInf
  rintro r ⟨e, rfl, he⟩
  refine ⟨e, rfl, fun S T => ?_⟩
  obtain ⟨S', T', d, hdim⟩ := F.dimension_lower hgood S T
  obtain ⟨C, hC, h⟩ := he S' T'
  obtain ⟨D, hD, hd⟩ := shift_bound d e
  refine ⟨C * D, mul_nonneg hC hD, fun n => ?_⟩
  rw [mul_assoc]
  exact (Nat.cast_le.mpr (hdim n)).trans ((h (d + n)).trans (mul_le_mul_of_nonneg_left (hd n) hC))

end Filtration

section PolynomialExample

private theorem gk_nonpos_of_products_zero {k L M : Type*} [Field k] [AddCommGroup M]
    [Module k M] (a : L → Module.End k M) (h : ∀ x y v, a x (a y v) = 0) :
    gkDimension (k := k) a ≤ 0 := by
  apply sInf_le
  refine ⟨0, by simp, fun S T => ?_⟩
  have stable (x : S) : (growth a S T 1).map (a x) ≤ growth a S T 1 := by
    change (growth a S T 0 ⊔ ⨆ y : S, (growth a S T 0).map (a y)).map (a x) ≤ _
    rw [Submodule.map_sup, Submodule.map_iSup, sup_le_iff]
    refine ⟨step_growth a S T x.property 0, iSup_le fun y => ?_⟩
    rintro _ ⟨_, ⟨v, _, rfl⟩, rfl⟩
    rw [h]
    exact Submodule.zero_mem _
  have le_first (n : ℕ) : growth a S T n ≤ growth a S T 1 := by
    induction n with
    | zero => exact growth_mono a S T (Nat.zero_le 1)
    | succ n ih =>
      rw [growth, sup_le_iff]
      exact ⟨ih, iSup_le fun x => (Submodule.map_mono ih).trans (stable x)⟩
  refine ⟨Module.finrank k (growth a S T 1), by positivity, fun n => ?_⟩
  let _ := growth_finite a S T 1
  simpa only [Real.rpow_zero, mul_one] using
    (Nat.cast_le.mpr (Submodule.finrank_mono (le_first n)) :
      (Module.finrank k (growth a S T n) : ℝ) ≤ Module.finrank k (growth a S T 1))

private theorem coarse_products_zero (x y : ℚ) (v : coarsePolynomialFiltration.Gr) :
    coarsePolynomialFiltration.gradedAction x (coarsePolynomialFiltration.gradedAction y v) = 0 := by
  let F := coarsePolynomialFiltration
  have h : (F.gradedAction x).comp (F.gradedAction y) = 0 := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro b
    obtain ⟨p, rfl⟩ := (F.previous n).mkQ_surjective b
    change F.gradedAction x (F.gradedAction y (F.ofGrade n (F.symbol n p))) = 0
    rw [F.gradedAction_include, F.gradedAction_include]
    let py : F.piece (n + 1) := ⟨polynomialAction y p, F.step y n p.property⟩
    let pxy : F.piece ((n + 1) + 1) := ⟨polynomialAction x py, F.step x (n + 1) py.property⟩
    change F.ofGrade ((n + 1) + 1) (F.symbol ((n + 1) + 1) pxy) = 0
    have hpxy : F.symbol ((n + 1) + 1) pxy = 0 := by
      rw [Filtration.symbol, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change polynomialAction x (polynomialAction y p) ∈ Polynomial.degreeLT ℚ (2 * (n + 2))
      let py' := polynomialActionOnDegree y (2 * (n + 1)) p
      exact Polynomial.degreeLT_mono (by omega :
        2 * (n + 1) + 1 + 1 ≤ 2 * (n + 2))
        (polynomialActionOnDegree x (2 * (n + 1) + 1) py').property
    rw [hpxy, map_zero]
  exact DFunLike.congr_fun h v

private theorem polynomial_growth (n : ℕ) :
    n + 1 ≤ Module.finrank ℚ
      (growth polynomialAction ({1} : Finset ℚ) ({1} : Finset (Polynomial ℚ)) n) := by
  let S : Finset ℚ := {1}
  let T : Finset (Polynomial ℚ) := {1}
  have powers (i : ℕ) : (Polynomial.X : Polynomial ℚ) ^ i ∈ growth polynomialAction S T i := by
    induction i with
    | zero => exact Submodule.subset_span (by simp [T] : (1 : Polynomial ℚ) ∈ (T : Set _))
    | succ i ih =>
      have hmap : polynomialAction 1 ((Polynomial.X : Polynomial ℚ) ^ i) ∈
          (growth polynomialAction S T i).map (polynomialAction 1) :=
        Submodule.mem_map_of_mem (f := polynomialAction 1) ih
      have h := (step_growth polynomialAction S T (x := 1) (by simp [S]) i) hmap
      change (1 : ℚ) • (Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ i) ∈
        growth polynomialAction S T (i + 1) at h
      simpa only [one_smul, pow_succ'] using h
  have hdeg : Polynomial.degreeLT ℚ (n + 1) ≤ growth polynomialAction S T n := by
    rw [Polynomial.degreeLT_eq_span_X_pow]
    apply Submodule.span_le.mpr
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact growth_mono polynomialAction S T
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (powers i)
  let _ := growth_finite polynomialAction S T n
  have h := Submodule.finrank_mono hdeg
  rwa [(Polynomial.degreeLTEquiv (R := ℚ) (n + 1)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h

private theorem polynomial_gk_ge_one : 1 ≤ gkDimension (k := ℚ) polynomialAction := by
  apply le_sInf
  rintro _ ⟨e, rfl, he⟩
  change (1 : EReal) ≤ (e : EReal)
  rw [← EReal.coe_one, EReal.coe_le_coe_iff]
  by_contra! hlt
  obtain ⟨C, hC, hbound⟩ := he {1} {1}
  have hpos : 0 < 1 - e := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ (1 - e)⁻¹)
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hlarge : (C ^ (1 - e)⁻¹) ^ (1 - e) < ((n : ℝ) + 1) ^ (1 - e) :=
    Real.rpow_lt_rpow (by positivity) (by linarith) hpos
  rw [← Real.rpow_mul hC, inv_mul_cancel₀ hpos.ne', Real.rpow_one] at hlarge
  have hbound' : (n : ℝ) + 1 ≤ C * ((n : ℝ) + 1) ^ e := by
    exact (by exact_mod_cast polynomial_growth n :
      (n : ℝ) + 1 ≤ (Module.finrank ℚ
        (growth polynomialAction ({1} : Finset ℚ) ({1} : Finset (Polynomial ℚ)) n) : ℝ)).trans
      (hbound n)
  have hcancel : ((n : ℝ) + 1) ^ (1 - e) ≤ C := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx e)
    rwa [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  exact hlarge.not_ge hcancel

private theorem coarse_strict :
    gkDimension (k := ℚ) (M := coarsePolynomialFiltration.Gr)
        coarsePolynomialFiltration.gradedAction <
      gkDimension (k := ℚ) polynomialAction :=
  (gk_nonpos_of_products_zero _ coarse_products_zero).trans_lt
    ((show (0 : EReal) < 1 by exact zero_lt_one).trans_le polynomial_gk_ge_one)

end PolynomialExample

end OMA.S_mo_256974

theorem OMA.solution : type_of% @OMA.S_mo_256974.main := by
  refine ⟨?_, ?_, coarse_strict⟩
  · intro k L M _ _ _ _ _ _ _ F
    exact ⟨F.gk_upper, fun h => le_antisymm F.gk_upper (F.gk_lower h)⟩
  · intro n
    exact Module.Finite.equiv (Polynomial.degreeLTEquiv (R := ℚ) (2 * (n + 1))).symm
