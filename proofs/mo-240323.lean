import OMAStatements.S_mo_240323

open OMA.S_mo_240323
open Filter Topology
open scoped RealInnerProductSpace ContDiff

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### Part 1: Existence of an orthonormal sequence and splitting of its hyperplane -/

private lemma optReindex_sum_eq {α β : Type*} (φ : α → Option β)
    (hinj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂)
    (v : β → ℝ) (s : Finset α) :
    ∑ a ∈ s, ‖match φ a with | some b => v b | none => (0 : ℝ)‖ ^ (2 : ℝ) =
      ∑ b ∈ s.filterMap φ (fun a₁ a₂ b h1 h2 => by exact (hinj a₁ a₂ b h1 h2)), ‖v b‖ ^ (2 : ℝ) := by
  classical
  have hsf : ∑ a ∈ s, ‖match φ a with | some b => v b | none => (0 : ℝ)‖ ^ (2 : ℝ) =
      ∑ a ∈ s.filter (fun a => (φ a).isSome), ‖match φ a with | some b => v b | none => (0 : ℝ)‖ ^ (2 : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
    cases h : φ a with
    | none => simp
    | some b => exfalso; exact hna (Finset.mem_filter.mpr ⟨ha, by simp [h]⟩)
  rw [hsf]
  refine Finset.sum_bij (fun a ha => (φ a).get (Finset.mem_filter.mp ha).2) ?_ ?_ ?_ ?_
  · intro a ha
    exact (Finset.mem_filterMap (s := s) (f := φ)).mpr
      ⟨a, (Finset.mem_filter.mp ha).1, (Option.some_get (Finset.mem_filter.mp ha).2).symm⟩
  · intro a₁ ha₁ a₂ ha₂ heq'
    exact hinj a₁ a₂ _ (Option.some_get (Finset.mem_filter.mp ha₁).2).symm
      (heq' ▸ (Option.some_get (Finset.mem_filter.mp ha₂).2).symm)
  · intro b hb
    obtain ⟨a, ha, hfa⟩ := (Finset.mem_filterMap (s := s) (f := φ)).mp hb
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, by simp [hfa]⟩, by simp [hfa]⟩
  · intro a ha
    rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ha).2 with ⟨b, hb⟩
    simp [hb]

private lemma memLp_optReindex {α β : Type*} (φ : α → Option β)
    (hinj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂)
    (v : lp (fun _ : β => ℝ) 2) :
    Memℓp (fun a => match φ a with | some b => v b | none => 0) 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hsum : Summable (fun b : β => ‖v b‖ ^ (2 : ℝ)) := (lp.memℓp v).summable hpos
  rw [memℓp_gen_iff hpos]
  simp only [ENNReal.toReal_ofNat]
  refine summable_of_sum_le (fun a => by positivity) (c := ∑' b : β, ‖v b‖ ^ (2 : ℝ)) fun s => ?_
  rw [optReindex_sum_eq φ hinj (fun b => v b) s]
  exact hsum.sum_le_tsum _ (fun _ _ => by positivity)

private def optReindex {α β : Type*} (φ : α → Option β)
    (hinj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂) :
    lp (fun _ : β => ℝ) 2 →ₗ[ℝ] lp (fun _ : α => ℝ) 2 where
  toFun v := ⟨fun a => match φ a with | some b => v b | none => 0, memLp_optReindex φ hinj v⟩
  map_add' x y := by
    ext a
    change (match φ a with | some b => x b + y b | none => (0 : ℝ)) =
      (match φ a with | some b => x b | none => (0 : ℝ)) +
      (match φ a with | some b => y b | none => (0 : ℝ))
    cases φ a <;> simp
  map_smul' r x := by
    ext a
    change (match φ a with | some b => r * x b | none => (0 : ℝ)) =
      r * (match φ a with | some b => x b | none => (0 : ℝ))
    cases φ a <;> simp

private lemma optReindex_apply {α β : Type*} (φ : α → Option β)
    (hinj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂)
    (v : lp (fun _ : β => ℝ) 2) (a : α) :
    optReindex φ hinj v a = match φ a with | some b => v b | none => 0 := rfl

private lemma norm_optReindex_le {α β : Type*} (φ : α → Option β)
    (hinj : ∀ a₁ a₂ b, φ a₁ = some b → φ a₂ = some b → a₁ = a₂)
    (v : lp (fun _ : β => ℝ) 2) :
    ‖optReindex φ hinj v‖ ≤ ‖v‖ := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  refine lp.norm_le_of_forall_sum_le hpos (norm_nonneg v) fun s => ?_
  simp only [ENNReal.toReal_ofNat]
  rw [show (∑ a ∈ s, ‖(optReindex φ hinj v) a‖ ^ (2 : ℝ)) =
      ∑ a ∈ s, ‖match φ a with | some b => v b | none => (0 : ℝ)‖ ^ (2 : ℝ) from rfl]
  rw [optReindex_sum_eq φ hinj (fun b => v b) s]
  simpa only [ENNReal.toReal_ofNat] using lp.sum_rpow_le_norm_rpow hpos v _

private lemma exists_data (hinf : ¬ FiniteDimensional ℝ E) :
    ∃ e : ℕ → E, Orthonormal ℝ e ∧ Nonempty (Split e) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  have hw_inf : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    haveI := Fintype.ofFinite w
    apply hinf
    haveI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hclosed : IsClosed ((Submodule.span ℝ (Set.range b)) : Set E) :=
      Submodule.closed_of_finiteDimensional _
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
      have hcl : (Submodule.span ℝ (Set.range b)).topologicalClosure = ⊤ := b.dense_span
      rw [← hcl]
      exact SetLike.coe_injective hclosed.closure_eq.symm
    have hfg : (⊤ : Submodule ℝ E).FG := by
      rw [← hspan]
      exact Submodule.fg_span (Set.finite_range b)
    exact Module.finite_def.mpr hfg
  let f : ℕ ↪ w := Infinite.natEmbedding w
  let e : ℕ → E := fun n => b (f n)
  have he : Orthonormal ℝ e := b.orthonormal.comp f f.injective
  refine ⟨e, he, ?_⟩
  let κ := {i : w // i ≠ f 0}
  have : Infinite κ := by
    have hinf_set : (Set.univ \ ({f 0} : Set w)).Infinite :=
      Set.infinite_univ.sdiff (Set.finite_singleton _)
    refine Set.infinite_coe_iff.mpr ?_
    exact hinf_set.mono (fun x hx => hx.2)
  let σ : κ ≃ κ ⊕ κ :=
    Classical.choice (Cardinal.eq.mp (by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.add_eq_self (Cardinal.aleph0_le_mk κ)]))
  let φl : w → Option w := fun i => if h : i = f 0 then none else some (σ.symm (Sum.inl ⟨i, h⟩)).1
  let φr : w → Option w := fun i => if h : i = f 0 then none else some (σ.symm (Sum.inr ⟨i, h⟩)).1
  let ψl : w → Option w := fun i => if h : i = f 0 then none else
    match σ ⟨i, h⟩ with | Sum.inl j => some j.1 | Sum.inr _ => none
  let ψr : w → Option w := fun i => if h : i = f 0 then none else
    match σ ⟨i, h⟩ with | Sum.inl _ => none | Sum.inr j => some j.1
  have hφl : ∀ a₁ a₂ c, φl a₁ = some c → φl a₂ = some c → a₁ = a₂ := by
    intro a₁ a₂ c h1 h2
    dsimp [φl] at h1 h2
    split_ifs at h1 h2 with ha₁ ha₂
    have := Sum.inl_injective (σ.symm.injective (Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)))
    exact congrArg Subtype.val this
  have hφr : ∀ a₁ a₂ c, φr a₁ = some c → φr a₂ = some c → a₁ = a₂ := by
    intro a₁ a₂ c h1 h2
    dsimp [φr] at h1 h2
    split_ifs at h1 h2 with ha₁ ha₂
    have := Sum.inr_injective (σ.symm.injective (Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)))
    exact congrArg Subtype.val this
  have hψl : ∀ a₁ a₂ c, ψl a₁ = some c → ψl a₂ = some c → a₁ = a₂ := by
    intro a₁ a₂ c h1 h2
    dsimp [ψl] at h1 h2
    split_ifs at h1 h2 with ha₁ ha₂
    cases hs1 : σ ⟨a₁, ha₁⟩ with
    | inl j1 =>
      cases hs2 : σ ⟨a₂, ha₂⟩ with
      | inl j2 =>
        rw [hs1] at h1; rw [hs2] at h2
        have hj : j1 = j2 := Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        exact congrArg Subtype.val (σ.injective (hs1.trans (hj ▸ hs2.symm)))
      | inr _ => rw [hs2] at h2; cases h2
    | inr _ => rw [hs1] at h1; cases h1
  have hψr : ∀ a₁ a₂ c, ψr a₁ = some c → ψr a₂ = some c → a₁ = a₂ := by
    intro a₁ a₂ c h1 h2
    dsimp [ψr] at h1 h2
    split_ifs at h1 h2 with ha₁ ha₂
    cases hs1 : σ ⟨a₁, ha₁⟩ with
    | inr j1 =>
      cases hs2 : σ ⟨a₂, ha₂⟩ with
      | inr j2 =>
        rw [hs1] at h1; rw [hs2] at h2
        have hj : j1 = j2 := Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        exact congrArg Subtype.val (σ.injective (hs1.trans (hj ▸ hs2.symm)))
      | inl _ => rw [hs2] at h2; cases h2
    | inl _ => rw [hs1] at h1; cases h1
  let gl := optReindex φl hφl
  let gr := optReindex φr hφr
  let il := optReindex ψl hψl
  let ir := optReindex ψr hψr
  have hmem_plane : ∀ v : lp (fun _ : w => ℝ) 2, v (f 0) = 0 → b.repr.symm v ∈ Plane e := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have : ⟪e 0, b.repr.symm v⟫ = b.repr (b.repr.symm v) (f 0) := by
      rw [b.repr_apply_apply]
    rw [this, b.repr.apply_symm_apply, hv]
  have hrepr0 : ∀ x : Plane e, b.repr (x : E) (f 0) = 0 := by
    intro x
    rw [b.repr_apply_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.2
  have hgl0 : ∀ v, gl v (f 0) = 0 := fun v => by
    rw [optReindex_apply]; simp [φl]
  have hgr0 : ∀ v, gr v (f 0) = 0 := fun v => by
    rw [optReindex_apply]; simp [φr]
  have hil0 : ∀ v, il v (f 0) = 0 := fun v => by
    rw [optReindex_apply]; simp [ψl]
  have hir0 : ∀ v, ir v (f 0) = 0 := fun v => by
    rw [optReindex_apply]; simp [ψr]
  let toF : Plane e →ₗ[ℝ] Plane e × Plane e :=
    { toFun := fun x => (⟨b.repr.symm (gl (b.repr (x : E))), hmem_plane _ (hgl0 _)⟩,
                         ⟨b.repr.symm (gr (b.repr (x : E))), hmem_plane _ (hgr0 _)⟩)
      map_add' := fun x y => by ext <;> simp [map_add]
      map_smul' := fun r x => by ext <;> simp [map_smul] }
  let invF : Plane e × Plane e →ₗ[ℝ] Plane e :=
    { toFun := fun p => ⟨b.repr.symm (il (b.repr (p.1 : E)) + ir (b.repr (p.2 : E))),
        hmem_plane _ (by rw [lp.coeFn_add, Pi.add_apply, hil0, hir0, add_zero])⟩
      map_add' := fun p q => by
        ext; change b.repr.symm _ = b.repr.symm _ + b.repr.symm _
        rw [← map_add]; congr 1
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun r p => by
        ext; change b.repr.symm _ = r • b.repr.symm _
        rw [← map_smul]; congr 1
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, smul_add] }
  let toFC : Plane e →L[ℝ] Plane e × Plane e :=
    toF.mkContinuous 1 fun x => by
      rw [one_mul, Prod.norm_def]
      refine max_le ?_ ?_
      · change ‖b.repr.symm (gl (b.repr (x : E)))‖ ≤ ‖x‖
        rw [b.repr.symm.norm_map]
        exact (norm_optReindex_le φl hφl _).trans_eq (b.repr.norm_map _)
      · change ‖b.repr.symm (gr (b.repr (x : E)))‖ ≤ ‖x‖
        rw [b.repr.symm.norm_map]
        exact (norm_optReindex_le φr hφr _).trans_eq (b.repr.norm_map _)
  let invFC : Plane e × Plane e →L[ℝ] Plane e :=
    invF.mkContinuous 2 fun p => by
      change ‖b.repr.symm (il (b.repr (p.1 : E)) + ir (b.repr (p.2 : E)))‖ ≤ 2 * ‖p‖
      rw [b.repr.symm.norm_map]
      have h1 : ‖il (b.repr (p.1 : E))‖ ≤ ‖p‖ :=
        ((norm_optReindex_le ψl hψl _).trans_eq (b.repr.norm_map _)).trans (le_max_left _ _)
      have h2 : ‖ir (b.repr (p.2 : E))‖ ≤ ‖p‖ :=
        ((norm_optReindex_le ψr hψr _).trans_eq (b.repr.norm_map _)).trans (le_max_right _ _)
      exact (norm_add_le _ _).trans (by linarith)
  refine ⟨ContinuousLinearEquiv.equivOfInverse toFC invFC ?_ ?_⟩
  · intro x
    apply Subtype.ext; apply b.repr.injective; ext i
    simp only [toFC, invFC, LinearMap.mkContinuous_apply, toF, invF, LinearMap.coe_mk,
      AddHom.coe_mk, b.repr.apply_symm_apply, lp.coeFn_add, Pi.add_apply,
      gl, gr, il, ir, optReindex_apply]
    by_cases h : i = f 0
    · subst h; simp [ψl, ψr, hrepr0 x]
    · simp only [ψl, ψr, dif_neg h]
      cases hs : σ ⟨i, h⟩ with
      | inl j =>
        simp only [add_zero, φl, dif_neg j.2]
        have hj : (⟨j.1, j.2⟩ : κ) = j := Subtype.ext rfl
        rw [hj, ← hs, σ.symm_apply_apply]
      | inr j =>
        simp only [zero_add, φr, dif_neg j.2]
        have hj : (⟨j.1, j.2⟩ : κ) = j := Subtype.ext rfl
        rw [hj, ← hs, σ.symm_apply_apply]
  · intro p
    apply Prod.ext <;> apply Subtype.ext <;> apply b.repr.injective <;> ext i
    · simp only [toFC, invFC, LinearMap.mkContinuous_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk, b.repr.apply_symm_apply, gl, il, ir, optReindex_apply]
      by_cases h : i = f 0
      · subst h; simp [φl, hrepr0 p.1]
      · simp only [φl, dif_neg h, lp.coeFn_add, Pi.add_apply, optReindex_apply, ψl, ψr]
        set k := σ.symm (Sum.inl ⟨i, h⟩)
        rw [dif_neg k.2, dif_neg k.2]
        have hk : (⟨k.1, k.2⟩ : κ) = k := Subtype.ext rfl
        rw [hk, σ.apply_symm_apply, add_zero]
    · simp only [toFC, invFC, LinearMap.mkContinuous_apply, toF, invF, LinearMap.coe_mk,
        AddHom.coe_mk, b.repr.apply_symm_apply, gr, il, ir, optReindex_apply]
      by_cases h : i = f 0
      · subst h; simp [φr, hrepr0 p.2]
      · simp only [φr, dif_neg h, lp.coeFn_add, Pi.add_apply, optReindex_apply, ψl, ψr]
        set k := σ.symm (Sum.inr ⟨i, h⟩)
        rw [dif_neg k.2, dif_neg k.2]
        have hk : (⟨k.1, k.2⟩ : κ) = k := Subtype.ext rfl
        rw [hk, σ.apply_symm_apply, zero_add]

/-! ### Part 2: Geometry of frozen projections, rotate, move, run, undo -/

variable {e : ℕ → E}

private lemma inner_eq_ite (he : Orthonormal ℝ e) (i j : ℕ) :
    ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  exact orthonormal_iff_ite.mp he i j

private lemma mem_frozen_iff (k : ℕ) (x : E) :
    x ∈ frozen e k ↔ ∀ i ≥ k, ⟪e i, x⟫ = 0 := by
  constructor
  · intro hx i hi
    exact (Submodule.mem_orthogonal _ _).mp hx (e i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro hx
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      exact hx i hi
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
    | smul r y _ hy => rw [inner_smul_left, hy, mul_zero]

private lemma frozen_mono {j k : ℕ} (h : j ≤ k) : frozen e j ≤ frozen e k := by
  intro x hx
  rw [mem_frozen_iff] at hx ⊢
  exact fun i hi => hx i (h.trans hi)

private lemma inner_starProjection_frozen_of_lt (he : Orthonormal ℝ e) {k i : ℕ} (hi : i < k) (x : E) :
    ⟪e i, (frozen e k).starProjection x⟫ = ⟪e i, x⟫ := by
  have hei : e i ∈ frozen e k := by
    rw [mem_frozen_iff]
    intro j hj
    rw [inner_eq_ite he, if_neg (by omega)]
  have hsub := Submodule.inner_right_of_mem_orthogonal hei ((frozen e k).sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right] at hsub
  linarith

private lemma inner_starProjection_frozen_of_ge {k i : ℕ} (hi : k ≤ i) (x : E) :
    ⟪e i, (frozen e k).starProjection x⟫ = 0 :=
  (mem_frozen_iff k _).mp ((frozen e k).starProjection_apply_mem x) i hi

private lemma starProjection_frozen_succ (he : Orthonormal ℝ e) (k : ℕ) (x : E) :
    (frozen e (k + 1)).starProjection x = (frozen e k).starProjection x + ⟪e k, x⟫ • e k := by
  set y := (frozen e k).starProjection x + ⟪e k, x⟫ • e k
  have hy_mem : y ∈ frozen e (k + 1) := by
    rw [mem_frozen_iff]
    intro i hi
    rw [inner_add_right, inner_starProjection_frozen_of_ge (by omega), inner_smul_right,
      inner_eq_ite he, if_neg (by omega)]
    ring
  have hxy_orth : x - y ∈ (frozen e (k + 1))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hz' : z - ⟪e k, z⟫ • e k ∈ frozen e k := by
      rw [mem_frozen_iff]
      intro i hi
      rw [inner_sub_right, inner_smul_right, inner_eq_ite he]
      by_cases h : i = k
      · subst h; simp [he.1 i]
      · rw [if_neg h, mul_zero, sub_zero]
        exact (mem_frozen_iff (k + 1) z).mp hz i (by omega)
    have h1 : ⟪z - ⟪e k, z⟫ • e k, x - (frozen e k).starProjection x⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp ((frozen e k).sub_starProjection_mem_orthogonal x) _ hz'
    have h2 : ⟪e k, z - ⟪e k, z⟫ • e k⟫ = 0 := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he.1 k]; ring
    have h3 : ⟪e k, x - y⟫ = 0 := by
      simp only [y, inner_sub_right, inner_add_right, inner_starProjection_frozen_of_ge le_rfl,
        inner_smul_right, real_inner_self_eq_norm_sq, he.1 k]
      ring
    have hz_eq : z = (z - ⟪e k, z⟫ • e k) + ⟪e k, z⟫ • e k := by abel
    rw [hz_eq, inner_add_left, inner_smul_left, h3, mul_zero, add_zero]
    rw [show x - y = (x - (frozen e k).starProjection x) - ⟪e k, x⟫ • e k by simp [y]; abel]
    rw [inner_sub_right, h1, inner_smul_right, real_inner_comm (e k), h2, mul_zero, sub_zero]
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem
    (fun z hz => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hxy_orth z hz)

private lemma norm_sq_starProjection_frozen_succ (he : Orthonormal ℝ e) (k : ℕ) (x : E) :
    ‖(frozen e (k + 1)).starProjection x‖ ^ 2 =
      ‖(frozen e k).starProjection x‖ ^ 2 + ⟪e k, x⟫ ^ 2 := by
  rw [starProjection_frozen_succ he k x, norm_add_sq_real]
  have horth : ⟪(frozen e k).starProjection x, ⟪e k, x⟫ • e k⟫ = 0 := by
    rw [inner_smul_right, real_inner_comm (e k), inner_starProjection_frozen_of_ge le_rfl, mul_zero]
  rw [horth, norm_smul, Real.norm_eq_abs, he.1 k, mul_one, mul_zero, add_zero, sq_abs]

private lemma norm_sq_starProjection_frozen_mono {j k : ℕ} (h : j ≤ k) (x : E) :
    ‖(frozen e j).starProjection x‖ ^ 2 ≤ ‖(frozen e k).starProjection x‖ ^ 2 := by
  have hproj : (frozen e j).starProjection x = (frozen e j).starProjection ((frozen e k).starProjection x) := by
    symm
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      ((frozen e j).starProjection_apply_mem x)
      (fun z hz => by
        rw [real_inner_comm]
        have hz' : z ∈ frozen e k := frozen_mono h hz
        have h1 : ⟪z, x - (frozen e k).starProjection x⟫ = 0 :=
          (Submodule.mem_orthogonal _ _).mp ((frozen e k).sub_starProjection_mem_orthogonal x) z hz'
        have h2 : ⟪z, x - (frozen e j).starProjection x⟫ = 0 :=
          (Submodule.mem_orthogonal _ _).mp ((frozen e j).sub_starProjection_mem_orthogonal x) z hz
        rw [show (frozen e k).starProjection x - (frozen e j).starProjection x =
            (x - (frozen e j).starProjection x) - (x - (frozen e k).starProjection x) by abel,
          inner_sub_right, h2, h1, sub_zero])
  have hle : ‖(frozen e j).starProjection x‖ ≤ ‖(frozen e k).starProjection x‖ := by
    rw [hproj]
    exact (frozen e j).norm_starProjection_apply_le _
  nlinarith [norm_nonneg ((frozen e j).starProjection x), norm_nonneg ((frozen e k).starProjection x)]

private lemma norm_sq_starProjection_frozen_eq (he : Orthonormal ℝ e) (k : ℕ) (x : E) :
    ‖(frozen e k).starProjection x‖ ^ 2 =
      ‖(frozen e 0).starProjection x‖ ^ 2 + ∑ i ∈ Finset.range k, ⟪e i, x⟫ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [norm_sq_starProjection_frozen_succ he, ih, Finset.sum_range_succ, add_assoc]

private lemma frozen_orth_basis (he : Orthonormal ℝ e) :
    ∃ b : HilbertBasis ℕ ℝ (frozen e 0)ᗮ, ∀ i, (b i : E) = e i := by
  have he_mem : ∀ i, e i ∈ (frozen e 0)ᗮ := fun i => by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    exact (mem_frozen_iff 0 y).mp hy i (Nat.zero_le i)
  let eK : ℕ → (frozen e 0)ᗮ := fun i => ⟨e i, he_mem i⟩
  have heK_on : Orthonormal ℝ eK := he
  have hbot : (Submodule.span ℝ (Set.range eK))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz_f : (z : E) ∈ frozen e 0 := by
      rw [mem_frozen_iff]
      intro i _
      exact (Submodule.mem_orthogonal _ _).mp hz (eK i) (Submodule.subset_span ⟨i, rfl⟩)
    have h0 : ⟪(z : E), (z : E)⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).mp z.2 (z : E) hz_f
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot heK_on hbot, fun i => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma hasSum_inner_sq_of_frozen_zero (he : Orthonormal ℝ e) (x : E) :
    HasSum (fun i => ⟪e i, x⟫ ^ 2) (‖x - (frozen e 0).starProjection x‖ ^ 2) := by
  obtain ⟨b, hb⟩ := frozen_orth_basis he
  let z : (frozen e 0)ᗮ := ⟨x - (frozen e 0).starProjection x, (frozen e 0).sub_starProjection_mem_orthogonal x⟩
  have h := b.hasSum_inner_mul_inner z z
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  have hinner : ⟪(z : E), e i⟫ = ⟪e i, x⟫ := by
    rw [real_inner_comm]
    change ⟪e i, x - (frozen e 0).starProjection x⟫ = ⟪e i, x⟫
    rw [inner_sub_right, inner_starProjection_frozen_of_ge (Nat.zero_le i), sub_zero]
  have hz1 : ⟪z, b i⟫ = ⟪e i, x⟫ := by
    change ⟪(z : E), (b i : E)⟫ = ⟪e i, x⟫
    rw [hb i, hinner]
  have hz2 : ⟪b i, z⟫ = ⟪e i, x⟫ := by rw [real_inner_comm, hz1]
  rw [hz1, hz2, sq]

private lemma norm_sq_frozen_zero_add_tsum (he : Orthonormal ℝ e) (x : E) :
    ‖(frozen e 0).starProjection x‖ ^ 2 + ∑' i, ⟪e i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  rw [(hasSum_inner_sq_of_frozen_zero he x).tsum_eq]
  have horth : ⟪(frozen e 0).starProjection x, x - (frozen e 0).starProjection x⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((frozen e 0).sub_starProjection_mem_orthogonal x) _
      ((frozen e 0).starProjection_apply_mem x)
  have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [add_sub_cancel] at hadd
  linarith

private lemma tendsto_norm_sq_starProjection_frozen (he : Orthonormal ℝ e) (x : E) :
    Tendsto (fun k => ‖(frozen e k).starProjection x‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
  have hsum := hasSum_inner_sq_of_frozen_zero he x
  have ht := hsum.tendsto_sum_nat
  have ht' : Tendsto (fun k => ‖(frozen e 0).starProjection x‖ ^ 2 + ∑ i ∈ Finset.range k, ⟪e i, x⟫ ^ 2)
      atTop (𝓝 (‖(frozen e 0).starProjection x‖ ^ 2 + ‖x - (frozen e 0).starProjection x‖ ^ 2)) :=
    tendsto_const_nhds.add ht
  rw [← hsum.tsum_eq, norm_sq_frozen_zero_add_tsum he x] at ht'
  exact ht'.congr fun k => (norm_sq_starProjection_frozen_eq he k x).symm

/-! ### Rotate and Move -/

private lemma rotate_neg_comp {u v : E} (hu : ‖u‖ ^ 2 = 2) (hv : ‖v‖ ^ 2 = 2) (huv : ⟪u, v⟫ = 0)
    (t : ℝ) (x : E) :
    rotate u v (-t) (rotate u v t x) = x := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have huu : ⟪u, u⟫ = 2 := by rw [real_inner_self_eq_norm_sq, hu]
  have hvv : ⟪v, v⟫ = 2 := by rw [real_inner_self_eq_norm_sq, hv]
  set p := ⟪u, x⟫
  set q := ⟪v, x⟫
  have hp' : ⟪u, rotate u v t x⟫ = Real.cos t * p - Real.sin t * q := by
    simp only [rotate, inner_add_right, inner_smul_right, huu, huv, p, q]; ring
  have hq' : ⟪v, rotate u v t x⟫ = Real.sin t * p + Real.cos t * q := by
    simp only [rotate, inner_add_right, inner_smul_right, hvu, hvv, p, q]; ring
  simp only [rotate, hp', hq', Real.cos_neg, Real.sin_neg]
  set cu1 := ((Real.cos t - 1) * p - Real.sin t * q) / 2
  set cv1 := (Real.sin t * p + (Real.cos t - 1) * q) / 2
  set cu2 := ((Real.cos t - 1) * (Real.cos t * p - Real.sin t * q) - -Real.sin t * (Real.sin t * p + Real.cos t * q)) / 2
  set cv2 := (-Real.sin t * (Real.cos t * p - Real.sin t * q) + (Real.cos t - 1) * (Real.sin t * p + Real.cos t * q)) / 2
  have hcu : cu1 + cu2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq t
    dsimp only [cu1, cu2]
    linear_combination (p / 2) * hsc
  have hcv : cv1 + cv2 = 0 := by
    have hsc := Real.sin_sq_add_cos_sq t
    dsimp only [cv1, cv2]
    linear_combination (q / 2) * hsc
  have hgroup : ∀ a1 a2 b1 b2 : ℝ, x + a1 • u + b1 • v + a2 • u + b2 • v =
      x + (a1 + a2) • u + (b1 + b2) • v := fun a1 a2 b1 b2 => by
    rw [add_smul, add_smul]; abel
  rw [hgroup]
  have hp'' : ⟪u, x + cu1 • u + cv1 • v⟫ = Real.cos t * p - Real.sin t * q := hp'
  have hq'' : ⟪v, x + cu1 • u + cv1 • v⟫ = Real.sin t * p + Real.cos t * q := hq'
  rw [hp'', hq'', show ((Real.cos t - 1) * (Real.cos t * p - Real.sin t * q) - -Real.sin t * (Real.sin t * p + Real.cos t * q)) / 2 = cu2 from rfl,
    show (-Real.sin t * (Real.cos t * p - Real.sin t * q) + (Real.cos t - 1) * (Real.sin t * p + Real.cos t * q)) / 2 = cv2 from rfl,
    hcu, hcv, zero_smul, zero_smul, add_zero, add_zero]

private lemma norm_rotate {u v : E} (hu : ‖u‖ ^ 2 = 2) (hv : ‖v‖ ^ 2 = 2) (huv : ⟪u, v⟫ = 0)
    (t : ℝ) (x : E) :
    ‖rotate u v t x‖ = ‖x‖ := by
  have hsq : ‖rotate u v t x‖ ^ 2 = ‖x‖ ^ 2 := by
    set p := ⟪u, x⟫
    set q := ⟪v, x⟫
    set a := ((Real.cos t - 1) * p - Real.sin t * q) / 2
    set b := (Real.sin t * p + (Real.cos t - 1) * q) / 2
    have h1 : rotate u v t x = x + (a • u + b • v) := by simp [rotate, a, b, p, q, add_assoc]
    rw [h1, norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_left, inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu, hv, huv]
    rw [real_inner_comm u x, real_inner_comm v x]
    have hsc := Real.sin_sq_add_cos_sq t
    simp only [mul_zero, add_zero]
    linear_combination ((p ^ 2 + q ^ 2) / 2) * hsc
  nlinarith [norm_nonneg (rotate u v t x), norm_nonneg x]

private lemma rotate_zero (u v : E) (x : E) : rotate u v 0 x = x := by
  simp [rotate]

private lemma inner_rotate_of_orth {u v w : E} (hwu : ⟪w, u⟫ = 0) (hwv : ⟪w, v⟫ = 0)
    (t : ℝ) (x : E) :
    ⟪w, rotate u v t x⟫ = ⟪w, x⟫ := by
  simp [rotate, inner_add_right, inner_smul_right, hwu, hwv]

private lemma uv_props (he : Orthonormal ℝ e) (n : ℕ) :
    ‖e (2 * n) - e (2 * n + 2)‖ ^ 2 = 2 ∧
    ‖Real.sqrt 2 • e (2 * n + 1)‖ ^ 2 = 2 ∧
    ⟪e (2 * n) - e (2 * n + 2), Real.sqrt 2 • e (2 * n + 1)⟫ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sub_sq_real, he.1, he.1, inner_eq_ite he, if_neg (by omega)]; ring
  · rw [norm_smul, Real.norm_eq_abs, he.1, mul_one, sq_abs, Real.sq_sqrt (by norm_num)]
  · rw [inner_smul_right, inner_sub_left, inner_eq_ite he, inner_eq_ite he,
      if_neg (by omega), if_neg (by omega)]; ring

private lemma starProjection_move (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (x : E) :
    (frozen e (2 * n)).starProjection (move e n s x) = (frozen e (2 * n)).starProjection x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((frozen e (2 * n)).starProjection_apply_mem x) fun z hz => ?_
  have h1 : ⟪z, e (2 * n) - e (2 * n + 2)⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm (e (2 * n)) z, real_inner_comm (e (2 * n + 2)) z,
      (mem_frozen_iff _ z).mp hz _ (by omega), (mem_frozen_iff _ z).mp hz _ (by omega), sub_zero]
  have h2 : ⟪z, Real.sqrt 2 • e (2 * n + 1)⟫ = 0 := by
    rw [inner_smul_right, real_inner_comm (e (2 * n + 1)) z, (mem_frozen_iff _ z).mp hz _ (by omega), mul_zero]
  have hrot : ⟪z, move e n s x⟫ = ⟪z, x⟫ := inner_rotate_of_orth h1 h2 _ x
  rw [inner_sub_left, real_inner_comm z (move e n s x), hrot, real_inner_comm x z, ← inner_sub_left]
  have := (Submodule.mem_orthogonal _ _).mp ((frozen e (2 * n)).sub_starProjection_mem_orthogonal x) z hz
  rwa [real_inner_comm] at this

private lemma angle_move (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (x : E) :
    angle e n (move e n s x) = angle e n x := by
  unfold angle
  rw [starProjection_move he]
  have h1 : ⟪e (2 * n) + e (2 * n + 2), e (2 * n) - e (2 * n + 2)⟫ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right,
      inner_eq_ite he, inner_eq_ite he, inner_eq_ite he, inner_eq_ite he,
      if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]; ring
  have h2 : ⟪e (2 * n) + e (2 * n + 2), Real.sqrt 2 • e (2 * n + 1)⟫ = 0 := by
    rw [inner_smul_right, inner_add_left, inner_eq_ite he, inner_eq_ite he,
      if_neg (by omega), if_neg (by omega)]; ring
  rw [move, inner_rotate_of_orth h1 h2]

private lemma move_neg_comp (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (x : E) :
    move e n (-s) (move e n s x) = x := by
  obtain ⟨hu, hv, huv⟩ := uv_props he n
  unfold move
  rw [show angle e n (rotate (e (2 * n) - e (2 * n + 2)) (Real.sqrt 2 • e (2 * n + 1)) (s * angle e n x) x) = angle e n x from angle_move he n s x]
  rw [neg_mul]
  exact rotate_neg_comp hu hv huv (s * angle e n x) x

private lemma norm_move (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (x : E) :
    ‖move e n s x‖ = ‖x‖ := by
  obtain ⟨hu, hv, huv⟩ := uv_props he n
  exact norm_rotate hu hv huv _ x

private lemma move_eq_self_of_angle_eq_zero {n : ℕ} {s : ℝ} {x : E} (h : angle e n x = 0) :
    move e n s x = x := by
  simp [move, h, rotate_zero]

private lemma angle_eq_zero_of_proj_large {n : ℕ} {x : E}
    (h : 1 ≤ (n + 1 : ℝ) * ‖(frozen e (2 * n)).starProjection x‖ ^ 2) :
    angle e n x = 0 := by
  unfold angle
  rw [Real.smoothTransition.zero_of_nonpos (x := 1 - (n + 1 : ℝ) * ‖(frozen e (2 * n)).starProjection x‖ ^ 2) (by linarith)]
  ring

private lemma angle_e_even (he : Orthonormal ℝ e) (n : ℕ) :
    angle e n (e (2 * n)) = Real.pi := by
  unfold angle
  have h1 : ⟪e (2 * n) + e (2 * n + 2), e (2 * n)⟫ = 1 := by
    rw [inner_add_left, inner_eq_ite he, inner_eq_ite he, if_pos rfl, if_neg (by omega)]; ring
  have h2 : (frozen e (2 * n)).starProjection (e (2 * n)) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem (frozen e (2 * n))) fun z hz => ?_
    rw [sub_zero]
    exact (mem_frozen_iff _ z).mp hz (2 * n) le_rfl
  rw [h1, h2, norm_zero]
  norm_num

private lemma angle_e_even_succ (he : Orthonormal ℝ e) (n : ℕ) :
    angle e n (e (2 * n + 2)) = Real.pi := by
  unfold angle
  have h1 : ⟪e (2 * n) + e (2 * n + 2), e (2 * n + 2)⟫ = 1 := by
    rw [inner_add_left, inner_eq_ite he, inner_eq_ite he, if_neg (by omega), if_pos rfl]; ring
  have h2 : (frozen e (2 * n)).starProjection (e (2 * n + 2)) = 0 := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem (frozen e (2 * n))) fun z hz => ?_
    rw [sub_zero]
    exact (mem_frozen_iff _ z).mp hz (2 * n + 2) (by omega)
  rw [h1, h2, norm_zero]
  norm_num

private lemma move_e_even (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    move e n s (e (2 * n)) = e (2 * n + 2) := by
  unfold move
  rw [angle_e_even he n]
  have hcos : Real.cos (s * Real.pi) = -1 := by rcases hs with rfl | rfl <;> simp
  have hsin : Real.sin (s * Real.pi) = 0 := by rcases hs with rfl | rfl <;> simp
  have hp : ⟪e (2 * n) - e (2 * n + 2), e (2 * n)⟫ = 1 := by
    rw [inner_sub_left, inner_eq_ite he, inner_eq_ite he, if_pos rfl, if_neg (by omega)]; ring
  have hq : ⟪Real.sqrt 2 • e (2 * n + 1), e (2 * n)⟫ = 0 := by
    rw [inner_smul_left, inner_eq_ite he, if_neg (by omega)]; ring
  simp only [rotate, hp, hq, hcos, hsin]
  norm_num

private lemma move_e_even_succ (he : Orthonormal ℝ e) (n : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    move e n s (e (2 * n + 2)) = e (2 * n) := by
  unfold move
  rw [angle_e_even_succ he n]
  have hcos : Real.cos (s * Real.pi) = -1 := by rcases hs with rfl | rfl <;> simp
  have hsin : Real.sin (s * Real.pi) = 0 := by rcases hs with rfl | rfl <;> simp
  have hp : ⟪e (2 * n) - e (2 * n + 2), e (2 * n + 2)⟫ = -1 := by
    rw [inner_sub_left, inner_eq_ite he, inner_eq_ite he, if_neg (by omega), if_pos rfl]; ring
  have hq : ⟪Real.sqrt 2 • e (2 * n + 1), e (2 * n + 2)⟫ = 0 := by
    rw [inner_smul_left, inner_eq_ite he, if_neg (by omega)]; ring
  simp only [rotate, hp, hq, hcos, hsin]
  norm_num

private lemma move_e_lt (he : Orthonormal ℝ e) {n i : ℕ} (hi : i < 2 * n) (s : ℝ) :
    move e n s (e i) = e i := by
  apply move_eq_self_of_angle_eq_zero
  unfold angle
  have h : ⟪e (2 * n) + e (2 * n + 2), e i⟫ = 0 := by
    rw [inner_add_left, inner_eq_ite he, inner_eq_ite he, if_neg (by omega), if_neg (by omega)]; ring
  rw [h, Real.smoothTransition.zero_of_nonpos (by norm_num)]
  ring

private lemma inner_move_of_ge (he : Orthonormal ℝ e) {n i : ℕ} (hi : 2 * n + 3 ≤ i) (s : ℝ) (x : E) :
    ⟪e i, move e n s x⟫ = ⟪e i, x⟫ := by
  unfold move
  refine inner_rotate_of_orth ?_ ?_ _ x
  · rw [inner_sub_right, inner_eq_ite he, inner_eq_ite he, if_neg (by omega), if_neg (by omega)]; ring
  · rw [inner_smul_right, inner_eq_ite he, if_neg (by omega)]; ring

private lemma undo_run (he : Orthonormal ℝ e) (n : ℕ) (x : E) :
    undo e n (run e n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [undo, run, Function.comp_apply, move_neg_comp he n 1, ih]

private lemma run_undo (he : Orthonormal ℝ e) (n : ℕ) (x : E) :
    run e n (undo e n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [undo, run, Function.comp_apply, ih]
    simpa using move_neg_comp he n (-1) x

private lemma norm_run (he : Orthonormal ℝ e) (n : ℕ) (x : E) : ‖run e n x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [run, norm_move he, ih]

private lemma norm_undo (he : Orthonormal ℝ e) (n : ℕ) (x : E) : ‖undo e n x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [undo, ih, norm_move he]

private lemma run_e_zero (he : Orthonormal ℝ e) (n : ℕ) : run e n (e 0) = e (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.comp_apply, ih, move_e_even he n 1 (Or.inl rfl)]
    ring_nf

private lemma undo_e_even (he : Orthonormal ℝ e) (n : ℕ) : undo e n (e (2 * n)) = e 0 := by
  rw [← run_e_zero he n, undo_run he n]

/-! ### Smoothness of move, run, undo -/

private lemma contDiff_angle (n : ℕ) : ContDiff ℝ ∞ (angle e n) := by
  unfold angle
  have h1 : ContDiff ℝ ∞ fun x : E => 4 * ⟪e (2 * n) + e (2 * n + 2), x⟫ - 2 :=
    (contDiff_const.mul ((innerSL ℝ (e (2 * n) + e (2 * n + 2))).contDiff)).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun x : E => 1 - (n + 1 : ℝ) * ‖(frozen e (2 * n)).starProjection x‖ ^ 2 :=
    contDiff_const.sub (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (frozen e (2 * n)).starProjection.contDiff))
  exact (contDiff_const.mul (Real.smoothTransition.contDiff.comp h1)).mul
    (Real.smoothTransition.contDiff.comp h2)

private lemma contDiff_move (n : ℕ) (s : ℝ) : ContDiff ℝ ∞ (move e n s) := by
  set u := e (2 * n) - e (2 * n + 2)
  set v := Real.sqrt 2 • e (2 * n + 1)
  have ht : ContDiff ℝ ∞ fun x : E => s * angle e n x := contDiff_const.mul (contDiff_angle n)
  have hp : ContDiff ℝ ∞ fun x : E => ⟪u, x⟫ := (innerSL ℝ u).contDiff
  have hq : ContDiff ℝ ∞ fun x : E => ⟪v, x⟫ := (innerSL ℝ v).contDiff
  have hcos : ContDiff ℝ ∞ fun x : E => Real.cos (s * angle e n x) := Real.contDiff_cos.comp ht
  have hsin : ContDiff ℝ ∞ fun x : E => Real.sin (s * angle e n x) := Real.contDiff_sin.comp ht
  change ContDiff ℝ ∞ fun x : E =>
    x + (((Real.cos (s * angle e n x) - 1) * ⟪u, x⟫ - Real.sin (s * angle e n x) * ⟪v, x⟫) / 2) • u +
      ((Real.sin (s * angle e n x) * ⟪u, x⟫ + (Real.cos (s * angle e n x) - 1) * ⟪v, x⟫) / 2) • v
  exact (contDiff_id.add
    ((((((hcos.sub contDiff_const).mul hp).sub (hsin.mul hq)).div_const 2)).smul contDiff_const)).add
    (((((hsin.mul hp).add ((hcos.sub contDiff_const).mul hq)).div_const 2)).smul contDiff_const)

private lemma contDiff_run (n : ℕ) : ContDiff ℝ ∞ (run e n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (contDiff_move n 1).comp ih

private lemma contDiff_undo (n : ℕ) : ContDiff ℝ ∞ (undo e n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp (contDiff_move n (-1))

/-! ### Part 3: Local stabilization of delete and fill -/

private lemma delete_local_const (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    ∃ (N : ℕ) (U : Set E), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ n ≥ N, undo e n y = undo e N y := by
  have ht := tendsto_norm_sq_starProjection_frozen he x
  rw [hx, one_pow] at ht
  have hev : ∀ᶠ k in atTop, (1 : ℝ) / 2 < ‖(frozen e k).starProjection x‖ ^ 2 :=
    ht.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  let N := max M 1
  have hN : (1 : ℝ) / 2 < ‖(frozen e (2 * N)).starProjection x‖ ^ 2 := hM (2 * N) (by omega)
  let U : Set E := {y : E | (1 : ℝ) / 2 < ‖(frozen e (2 * N)).starProjection y‖ ^ 2}
  have hopen : IsOpen U := isOpen_lt continuous_const
    ((frozen e (2 * N)).starProjection.continuous.norm.pow 2)
  refine ⟨N, U, hopen, hN, fun y hy n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hproj : (1 : ℝ) / 2 < ‖(frozen e (2 * n)).starProjection y‖ ^ 2 :=
      hy.trans_le (norm_sq_starProjection_frozen_mono (by omega) y)
    have hge1 : (1 : ℝ) ≤ (n + 1 : ℝ) * ‖(frozen e (2 * n)).starProjection y‖ ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right M 1) hn)
      nlinarith
    have hfix : move e n (-1) y = y :=
      move_eq_self_of_angle_eq_zero (angle_eq_zero_of_proj_large hge1)
    simp only [undo, Function.comp_apply, hfix, ih]

private lemma delete_stabilizes (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    ∃ N, ∀ n ≥ N, undo e n x = delete e x := by
  obtain ⟨N, U, _, hxU, hU⟩ := delete_local_const he hx
  have heq : delete e x = undo e N x :=
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hU x hxU n hn).symm⟩)).limUnder_eq
  exact ⟨N, fun n hn => by rw [heq, hU x hxU n hn]⟩

private lemma delete_eventuallyEq (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    ∃ N, delete e =ᶠ[𝓝 x] undo e N := by
  obtain ⟨N, U, hopen, hxU, hU⟩ := delete_local_const he hx
  refine ⟨N, Filter.mem_of_superset (hopen.mem_nhds hxU) fun y hy => ?_⟩
  exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hU y hy n hn).symm⟩)).limUnder_eq

private lemma contDiffAt_delete (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (delete e) x := by
  obtain ⟨N, hEq⟩ := delete_eventuallyEq he hx
  exact (contDiff_undo N).contDiffAt.congr_of_eventuallyEq hEq

private lemma norm_delete (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) : ‖delete e x‖ = 1 := by
  obtain ⟨N, hN⟩ := delete_stabilizes he hx
  rw [← hN N le_rfl, norm_undo he N x, hx]

private lemma delete_ne_e_zero (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) : delete e x ≠ e 0 := by
  intro h0
  obtain ⟨N, hN⟩ := delete_stabilizes he hx
  have h1 : undo e N x = e 0 := by rw [hN N le_rfl, h0]
  have h2 : undo e (N + 1) x = e 0 := by rw [hN (N + 1) (by omega), h0]
  have hxN : x = e (2 * N) := by
    rw [← run_undo he N x, h1, run_e_zero he N]
  have hxN1 : x = e (2 * (N + 1)) := by
    rw [← run_undo he (N + 1) x, h2, run_e_zero he (N + 1)]
  have hcontra : ⟪e (2 * N), e (2 * (N + 1))⟫ = 1 := by
    rw [← hxN, ← hxN1, real_inner_self_eq_norm_sq, hx, one_pow]
  rw [inner_eq_ite he, if_neg (by omega)] at hcontra
  norm_num at hcontra

private lemma fill_local_const_of_witness (he : Orthonormal ℝ e) {x : E} {N : ℕ}
    (hN : 1 < (N + 1 : ℝ) * ‖(frozen e (2 * N)).starProjection (run e N x)‖ ^ 2) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ n ≥ N, run e n y = run e N y := by
  let U : Set E := {y : E | 1 < (N + 1 : ℝ) * ‖(frozen e (2 * N)).starProjection (run e N y)‖ ^ 2}
  have hopen : IsOpen U := isOpen_lt continuous_const
    (continuous_const.mul (((frozen e (2 * N)).starProjection.continuous.comp (contDiff_run N).continuous).norm.pow 2))
  refine ⟨U, hopen, hN, fun y hy n hn => ?_⟩
  have hstep : ∀ k ≥ N, 1 < (k + 1 : ℝ) * ‖(frozen e (2 * k)).starProjection (run e k y)‖ ^ 2 ∧
      run e k y = run e N y := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨hy, rfl⟩
    | succ k hk ih =>
      have hfix : move e k 1 (run e k y) = run e k y :=
        move_eq_self_of_angle_eq_zero (angle_eq_zero_of_proj_large ih.1.le)
      have hrun : run e (k + 1) y = run e k y := by simp [run, hfix]
      refine ⟨?_, hrun.trans ih.2⟩
      rw [hrun]
      have hmono := norm_sq_starProjection_frozen_mono (e := e) (j := 2 * k) (k := 2 * (k + 1)) (by omega) (run e k y)
      have hpos : 0 ≤ ‖(frozen e (2 * k)).starProjection (run e k y)‖ ^ 2 := by positivity
      have hk1 : (k : ℝ) + 1 ≤ (↑(k + 1) : ℝ) + 1 := by push_cast; linarith
      nlinarith
  exact (hstep n hn).2

private lemma inner_move_even_eq (he : Orthonormal ℝ e) (n : ℕ) (x : E) :
    ⟪e (2 * n), move e n 1 x⟫ =
      ((⟪e (2 * n), x⟫ + ⟪e (2 * n + 2), x⟫) +
        (⟪e (2 * n), x⟫ - ⟪e (2 * n + 2), x⟫) * Real.cos (angle e n x) -
        Real.sqrt 2 * ⟪e (2 * n + 1), x⟫ * Real.sin (angle e n x)) / 2 := by
  unfold move rotate
  simp only [one_mul, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    inner_sub_left, inner_sub_right, inner_eq_ite he, if_true, if_pos rfl,
    if_neg (by omega : ¬(2 * n = 2 * n + 2)),
    if_neg (by omega : ¬(2 * n + 2 = 2 * n)), if_neg (by omega : ¬(2 * n = 2 * n + 1)),
    if_neg (by omega : ¬(2 * n + 1 = 2 * n))]
  ring

private lemma inner_move_odd_eq (he : Orthonormal ℝ e) (n : ℕ) (x : E) :
    ⟪e (2 * n + 1), move e n 1 x⟫ =
      (Real.sqrt 2 * Real.sin (angle e n x) * (⟪e (2 * n), x⟫ - ⟪e (2 * n + 2), x⟫) +
        2 * ⟪e (2 * n + 1), x⟫ * Real.cos (angle e n x)) / 2 := by
  unfold move rotate
  simp only [one_mul, inner_add_right, inner_smul_right, inner_smul_left, RCLike.conj_to_real,
    inner_sub_left, inner_sub_right, inner_eq_ite he, if_true, if_pos rfl,
    if_neg (by omega : ¬(2 * n + 1 = 2 * n)),
    if_neg (by omega : ¬(2 * n + 1 = 2 * n + 2))]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination ((Real.cos (angle e n x) - 1) * ⟪e (2 * n + 1), x⟫ / 2) * hs2

private lemma step_vanish_of_proj_zero (he : Orthonormal ℝ e) {n : ℕ} {x : E}
    (hproj : (frozen e (2 * n)).starProjection (run e n x) = 0)
    (hproj1 : (frozen e (2 * (n + 1))).starProjection (run e (n + 1) x) = 0)
    (ha_gt : 64 / 81 < ⟪e (2 * n), run e n x⟫ ^ 2)
    (hb_eq : ⟪e (2 * n + 1), run e n x⟫ = ⟪e (2 * n + 1), x⟫)
    (hc_eq : ⟪e (2 * n + 2), run e n x⟫ = ⟪e (2 * n + 2), x⟫)
    (hc_lt : ⟪e (2 * n + 2), x⟫ ^ 2 < 1 / 256) :
    ⟪e (2 * n + 1), x⟫ = 0 ∧ ⟪e (2 * n + 2), x⟫ = 0 ∧ 0 < ⟪e (2 * n), run e n x⟫ := by
  set a := ⟪e (2 * n), run e n x⟫
  set b := ⟪e (2 * n + 1), x⟫
  set c := ⟪e (2 * n + 2), x⟫
  set t := angle e n (run e n x)
  have hc_abs : |c| < 1 / 16 := by nlinarith [sq_abs c]
  have ha'_zero : ⟪e (2 * n), move e n 1 (run e n x)⟫ = 0 := by
    have := inner_starProjection_frozen_of_lt he (k := 2 * (n + 1)) (i := 2 * n) (by omega) (run e (n + 1) x)
    rw [hproj1, inner_zero_right] at this
    exact this.symm
  have hb'_zero : ⟪e (2 * n + 1), move e n 1 (run e n x)⟫ = 0 := by
    have := inner_starProjection_frozen_of_lt he (k := 2 * (n + 1)) (i := 2 * n + 1) (by omega) (run e (n + 1) x)
    rw [hproj1, inner_zero_right] at this
    exact this.symm
  have ha'_eq : ⟪e (2 * n), move e n 1 (run e n x)⟫ =
      ((a + c) + (a - c) * Real.cos t - Real.sqrt 2 * b * Real.sin t) / 2 := by
    rw [inner_move_even_eq he n, hb_eq, hc_eq]
  have hb'_eq : ⟪e (2 * n + 1), move e n 1 (run e n x)⟫ =
      (Real.sqrt 2 * Real.sin t * (a - c) + 2 * b * Real.cos t) / 2 := by
    rw [inner_move_odd_eq he n, hb_eq, hc_eq]
  have hsum_eq : ⟪e (2 * n) + e (2 * n + 2), run e n x⟫ = a + c := by
    rw [inner_add_left, hc_eq]
  have ha_pos : 8 / 9 < a := by
    by_contra hle
    push_neg at hle
    have ha_neg : a < -8 / 9 := by nlinarith [ha_gt]
    have hsum_neg : 4 * (a + c) - 2 ≤ 0 := by linarith [(abs_lt.mp hc_abs).2]
    have ht0 : t = 0 := by
      simp only [t, angle, hsum_eq, Real.smoothTransition.zero_of_nonpos hsum_neg, mul_zero, zero_mul]
    rw [ha'_eq, ht0, Real.cos_zero, Real.sin_zero] at ha'_zero
    linarith
  have ht_pi : t = Real.pi := by
    have hsum_ge : 1 ≤ 4 * (a + c) - 2 := by linarith [(abs_lt.mp hc_abs).1]
    simp only [t, angle, hsum_eq, Real.smoothTransition.one_of_one_le hsum_ge, hproj, norm_zero]
    norm_num
  rw [ha'_eq, ht_pi, Real.cos_pi, Real.sin_pi] at ha'_zero
  rw [hb'_eq, ht_pi, Real.cos_pi, Real.sin_pi] at hb'_zero
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma fill_witness_of_ne_e_zero (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) (hne : x ≠ e 0) :
    ∃ N : ℕ, 1 < (N + 1 : ℝ) * ‖(frozen e (2 * N)).starProjection (run e N x)‖ ^ 2 := by
  by_contra hnot
  push_neg at hnot
  have hmono : ∀ n : ℕ, ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2 ≤
      ‖(frozen e (2 * (n + 1))).starProjection (run e (n + 1) x)‖ ^ 2 := by
    intro n
    have h1 := norm_sq_starProjection_frozen_mono (e := e) (j := 2 * n) (k := 2 * (n + 1)) (by omega) (run e (n + 1) x)
    rwa [show run e (n + 1) x = move e n 1 (run e n x) from rfl, starProjection_move he] at h1
  have hproj_zero : ∀ n : ℕ, (frozen e (2 * n)).starProjection (run e n x) = 0 := by
    intro n
    have hle : ∀ m ≥ n, ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2 ≤ 1 / (m + 1 : ℝ) := by
      intro m hm
      have h1 : ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2 ≤
          ‖(frozen e (2 * m)).starProjection (run e m x)‖ ^ 2 := by
        induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih => exact ih.trans (hmono m)
      have h2 := hnot m
      have hmpos : (0 : ℝ) < m + 1 := by positivity
      rw [le_div_iff₀ hmpos]
      nlinarith
    have hnorm0 : ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2 ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2)
      let M := max m n
      have hM := hle M (le_max_right m n)
      have hM1 : 1 / ‖(frozen e (2 * n)).starProjection (run e n x)‖ ^ 2 < (M + 1 : ℝ) := by
        have : (m : ℝ) ≤ M := by exact_mod_cast le_max_left m n
        linarith
      have hmpos : (0 : ℝ) < M + 1 := by positivity
      rw [div_lt_iff₀ hpos] at hM1
      rw [le_div_iff₀ hmpos] at hM
      linarith
    have hz : ‖(frozen e (2 * n)).starProjection (run e n x)‖ = 0 := by
      nlinarith [norm_nonneg ((frozen e (2 * n)).starProjection (run e n x))]
    exact norm_eq_zero.mp hz
  have hhasSum : HasSum (fun i => ⟪e i, x⟫ ^ 2) 1 := by
    have h := hasSum_inner_sq_of_frozen_zero he x
    have h0 : (frozen e 0).starProjection x = 0 := hproj_zero 0
    rw [h0, sub_zero, hx, one_pow] at h
    exact h
  have hinner_ge : ∀ n i : ℕ, 2 * n + 1 ≤ i → ⟪e i, run e n x⟫ = ⟪e i, x⟫ := by
    intro n
    induction n with
    | zero => intro i _; rfl
    | succ n ih =>
      intro i hi
      change ⟪e i, move e n 1 (run e n x)⟫ = ⟪e i, x⟫
      rw [inner_move_of_ge he (by omega), ih i (by omega)]
  have ha_sq : ∀ n : ℕ, ⟪e (2 * n), run e n x⟫ ^ 2 + ∑' i, ⟪e (2 * n + 1 + i), x⟫ ^ 2 = 1 := by
    intro n
    have hp := norm_sq_frozen_zero_add_tsum he (run e n x)
    have h0 : (frozen e 0).starProjection (run e n x) = 0 := by
      have hle := norm_sq_starProjection_frozen_mono (e := e) (Nat.zero_le (2 * n)) (run e n x)
      rw [hproj_zero n, norm_zero, zero_pow two_ne_zero] at hle
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((frozen e 0).starProjection (run e n x))])
    rw [h0, norm_zero, norm_run he n x, hx] at hp
    have hsum_n : Summable (fun i => ⟪e i, run e n x⟫ ^ 2) :=
      (hasSum_inner_sq_of_frozen_zero he (run e n x)).summable
    have hsplit : ∑' i, ⟪e i, run e n x⟫ ^ 2 =
        (∑ i ∈ Finset.range (2 * n + 1), ⟪e i, run e n x⟫ ^ 2) +
        ∑' i, ⟪e (2 * n + 1 + i), run e n x⟫ ^ 2 := by
      have := hsum_n.sum_add_tsum_nat_add (2 * n + 1)
      simpa [add_comm] using this.symm
    have hrange : ∑ i ∈ Finset.range (2 * n + 1), ⟪e i, run e n x⟫ ^ 2 = ⟪e (2 * n), run e n x⟫ ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp
      · intro i hi
        have hlt : i < 2 * n := Finset.mem_range.mp hi
        rw [← inner_starProjection_frozen_of_lt he hlt, hproj_zero n, inner_zero_right, zero_pow two_ne_zero]
    have htail : ∑' i, ⟪e (2 * n + 1 + i), run e n x⟫ ^ 2 = ∑' i, ⟪e (2 * n + 1 + i), x⟫ ^ 2 :=
      tsum_congr fun i => by rw [hinner_ge n (2 * n + 1 + i) (by omega)]
    rw [hsplit, hrange, htail] at hp
    linarith
  have ht_tail : Tendsto (fun n => ∑' i, ⟪e (2 * n + 1 + i), x⟫ ^ 2) atTop (𝓝 0) := by
    have hsum_x : Summable (fun i => ⟪e i, x⟫ ^ 2) := hhasSum.summable
    have hrem : ∀ k, ∑' i, ⟪e (k + i), x⟫ ^ 2 = (∑' i, ⟪e i, x⟫ ^ 2) - ∑ i ∈ Finset.range k, ⟪e i, x⟫ ^ 2 := by
      intro k
      have := hsum_x.sum_add_tsum_nat_add k
      have hcomm : (∑' i, ⟪e (i + k), x⟫ ^ 2) = ∑' i, ⟪e (k + i), x⟫ ^ 2 :=
        tsum_congr fun i => by rw [add_comm]
      linarith
    have htend : Tendsto (fun k => ∑' i, ⟪e (k + i), x⟫ ^ 2) atTop (𝓝 0) := by
      have ht := (tendsto_const_nhds (x := ∑' i, ⟪e i, x⟫ ^ 2)).sub hsum_x.hasSum.tendsto_sum_nat
      rw [sub_self] at ht
      exact ht.congr fun k => (hrem k).symm
    exact htend.comp (tendsto_atTop_mono (fun n => show id n ≤ 2 * n + 1 by dsimp; omega) tendsto_id)
  have ht_c : Tendsto (fun n => ⟪e (2 * n + 2), x⟫ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) ht_tail
    have hsum_x := hhasSum.summable.comp_injective
      (fun a b h => by dsimp at h; omega : Function.Injective (fun i => 2 * n + 1 + i))
    have := hsum_x.le_tsum 1 (fun _ _ => sq_nonneg _)
    simpa [show 2 * n + 1 + 1 = 2 * n + 2 by omega] using this
  have hev_all : ∀ᶠ n in atTop,
      (∑' i, ⟪e (2 * n + 1 + i), x⟫ ^ 2) < 17 / 81 ∧ ⟪e (2 * n + 2), x⟫ ^ 2 < 1 / 256 :=
    (ht_tail.eventually (Iio_mem_nhds (by norm_num))).and (ht_c.eventually (Iio_mem_nhds (by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  have hvanish : ∀ n ≥ N, ⟪e (2 * n + 1), x⟫ = 0 ∧ ⟪e (2 * n + 2), x⟫ = 0 ∧ 0 < ⟪e (2 * n), run e n x⟫ := by
    intro n hn
    obtain ⟨htail_lt, hc_lt⟩ := hN n hn
    exact step_vanish_of_proj_zero he (hproj_zero n) (hproj_zero (n + 1))
      (by linarith [ha_sq n]) (hinner_ge n (2 * n + 1) (by omega))
      (hinner_ge n (2 * n + 2) (by omega)) hc_lt
  have hxN_eq : run e N x = e (2 * N) := by
    have hsum_tail : ∑' i, ⟪e (2 * N + 1 + i), x⟫ ^ 2 = 0 := by
      refine (tsum_congr fun i => ?_).trans tsum_zero
      have hvan := hvanish ((2 * N + i) / 2) (by omega)
      have hcases : 2 * N + 1 + i = 2 * ((2 * N + i) / 2) + 1 ∨
          2 * N + 1 + i = 2 * ((2 * N + i) / 2) + 2 := by omega
      rcases hcases with h1 | h2
      · rw [h1, hvan.1, zero_pow two_ne_zero]
      · rw [h2, hvan.2.1, zero_pow two_ne_zero]
    have ha1 : ⟪e (2 * N), run e N x⟫ = 1 := by
      have ha_sq1 : ⟪e (2 * N), run e N x⟫ ^ 2 = 1 := by linarith [ha_sq N]
      have ha_pos : 0 < ⟪e (2 * N), run e N x⟫ := (hvanish N le_rfl).2.2
      nlinarith
    have hdiff : ‖run e N x - e (2 * N)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_run he N x, hx, he.1 (2 * N), real_inner_comm, ha1]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (run e N x - e (2 * N))]))
  apply hne
  rw [← undo_run he N x, hxN_eq, undo_e_even he N]

private lemma fill_stabilizes (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) (hne : x ≠ e 0) :
    ∃ N, ∀ n ≥ N, run e n x = fill e x := by
  obtain ⟨N, hN⟩ := fill_witness_of_ne_e_zero he hx hne
  obtain ⟨U, _, hxU, hU⟩ := fill_local_const_of_witness he hN
  have heq : fill e x = run e N x :=
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hU x hxU n hn).symm⟩)).limUnder_eq
  exact ⟨N, fun n hn => by rw [heq, hU x hxU n hn]⟩

private lemma contDiffAt_fill (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) (hne : x ≠ e 0) :
    ContDiffAt ℝ ∞ (fill e) x := by
  obtain ⟨N, hN⟩ := fill_witness_of_ne_e_zero he hx hne
  obtain ⟨U, hopen, hxU, hU⟩ := fill_local_const_of_witness he hN
  have hEq : fill e =ᶠ[𝓝 x] run e N :=
    Filter.mem_of_superset (hopen.mem_nhds hxU) fun y hy =>
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => (hU y hy n hn).symm⟩)).limUnder_eq
  exact (contDiff_run N).contDiffAt.congr_of_eventuallyEq hEq

private lemma norm_fill (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) (hne : x ≠ e 0) :
    ‖fill e x‖ = 1 := by
  obtain ⟨N, hN⟩ := fill_stabilizes he hx hne
  rw [← hN N le_rfl, norm_run he N x, hx]

private lemma fill_delete (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    fill e (delete e x) = x := by
  obtain ⟨N, hN⟩ := delete_stabilizes he hx
  have hd_norm : ‖delete e x‖ = 1 := norm_delete he hx
  have hd_ne : delete e x ≠ e 0 := delete_ne_e_zero he hx
  obtain ⟨M, hM⟩ := fill_stabilizes he hd_norm hd_ne
  let K := max N M
  rw [← hM K (le_max_right N M), ← hN K (le_max_left N M), run_undo he K x]

private lemma delete_fill (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) (hne : x ≠ e 0) :
    delete e (fill e x) = x := by
  obtain ⟨N, hN⟩ := fill_stabilizes he hx hne
  have hf_norm : ‖fill e x‖ = 1 := norm_fill he hx hne
  obtain ⟨M, hM⟩ := delete_stabilizes he hf_norm
  let K := max N M
  rw [← hM K (le_max_right N M), ← hN K (le_max_left N M), undo_run he K x]

/-! ### Part 4: Flatten, lift, separate, combine -/

private lemma norm_lift (he : Orthonormal ℝ e) (w : Plane e) : ‖lift e w‖ = 1 := by
  have hmem : stereoInvFunAux (e 0) (w : E) ∈ Metric.sphere (0 : E) 1 :=
    stereoInvFunAux_mem (he.1 0) w.2
  have hnorm : ‖stereoInvFunAux (e 0) (w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hmem
  have hne : stereoInvFunAux (e 0) (w : E) ≠ e 0 := by
    have := stereoInvFun_ne_north_pole (he.1 0) w
    intro heq
    exact this (Subtype.ext heq)
  exact norm_fill he hnorm hne

private lemma flatten_lift (he : Orthonormal ℝ e) (w : Plane e) : flatten e (lift e w) = w := by
  have hmem : stereoInvFunAux (e 0) (w : E) ∈ Metric.sphere (0 : E) 1 :=
    stereoInvFunAux_mem (he.1 0) w.2
  have hnorm : ‖stereoInvFunAux (e 0) (w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hmem
  have hne : stereoInvFunAux (e 0) (w : E) ≠ e 0 := by
    have := stereoInvFun_ne_north_pole (he.1 0) w
    intro heq
    exact this (Subtype.ext heq)
  unfold flatten lift
  rw [delete_fill he hnorm hne]
  exact stereo_right_inv (he.1 0) w

private lemma lift_flatten (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    lift e (flatten e x) = x := by
  have hmem : delete e x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]; exact norm_delete he hx
  have hne : delete e x ≠ e 0 := delete_ne_e_zero he hx
  have hstereo : stereoInvFunAux (e 0) (stereoToFun (e 0) (delete e x) : E) = delete e x := by
    have := stereo_left_inv (he.1 0) (x := ⟨delete e x, hmem⟩) hne
    exact congrArg Subtype.val this
  unfold lift flatten
  rw [hstereo, fill_delete he hx]

private lemma contDiffAt_flatten (he : Orthonormal ℝ e) {x : E} (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (flatten e) x := by
  have hne : delete e x ≠ e 0 := delete_ne_e_zero he hx
  have hlt : innerSL ℝ (e 0) (delete e x) ≠ 1 := by
    have := (inner_lt_one_iff_real_of_norm_eq_one (he.1 0) (norm_delete he hx)).mpr hne.symm
    exact ne_of_lt this
  have hopen : IsOpen {z : E | innerSL ℝ (e 0) z ≠ (1 : ℝ)} :=
    isOpen_ne.preimage (innerSL ℝ (e 0)).continuous
  have hs : ContDiffAt ℝ ∞ (stereoToFun (e 0)) (delete e x) :=
    contDiffOn_stereoToFun.contDiffAt (hopen.mem_nhds hlt)
  exact hs.comp x (contDiffAt_delete he hx)

private lemma contDiffAt_lift (he : Orthonormal ℝ e) (w : Plane e) :
    ContDiffAt ℝ ∞ (lift e) w := by
  have hmem : stereoInvFunAux (e 0) (w : E) ∈ Metric.sphere (0 : E) 1 :=
    stereoInvFunAux_mem (he.1 0) w.2
  have hnorm : ‖stereoInvFunAux (e 0) (w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hmem
  have hne : stereoInvFunAux (e 0) (w : E) ≠ e 0 := by
    have := stereoInvFun_ne_north_pole (he.1 0) w
    intro heq
    exact this (Subtype.ext heq)
  have hinv : ContDiffAt ℝ ∞ (fun u : Plane e => stereoInvFunAux (e 0) (u : E)) w :=
    (contDiff_stereoInvFunAux.comp (Plane e).subtypeL.contDiff).contDiffAt
  exact (contDiffAt_fill he hnorm hne).comp w hinv

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_240323.main := by
  intro E _ _ _ hinf
  refine ⟨exists_data hinf, fun e he A => ⟨?_, ?_⟩⟩
  · intro x hx
    refine ⟨delete_stabilizes he hx, fill_stabilizes he hx, ?_, ?_, ?_, ?_⟩
    · exact norm_lift he _
    · exact norm_lift he _
    · unfold combine separate
      rw [flatten_lift he, flatten_lift he, Prod.mk.eta, A.symm_apply_apply, lift_flatten he hx]
    · have hA : ContDiffAt ℝ ∞ (fun u => A (flatten e u)) x :=
        A.contDiff.contDiffAt.comp x (contDiffAt_flatten he hx)
      exact ((contDiffAt_lift he _).comp x (contDiffAt_fst.comp x hA)).prodMk
        ((contDiffAt_lift he _).comp x (contDiffAt_snd.comp x hA))
  · intro y hy1 hy2
    refine ⟨norm_lift he _, ?_, ?_⟩
    · unfold separate combine
      rw [flatten_lift he, A.apply_symm_apply, lift_flatten he hy1, lift_flatten he hy2]
    · have hf1 : ContDiffAt ℝ ∞ (fun z : E × E => flatten e z.1) y :=
        (contDiffAt_flatten he hy1).comp y contDiffAt_fst
      have hf2 : ContDiffAt ℝ ∞ (fun z : E × E => flatten e z.2) y :=
        (contDiffAt_flatten he hy2).comp y contDiffAt_snd
      have hAs : ContDiffAt ℝ ∞ (fun z : E × E => A.symm (flatten e z.1, flatten e z.2)) y :=
        A.symm.contDiff.contDiffAt.comp y (hf1.prodMk hf2)
      exact (contDiffAt_lift he _).comp y hAs
