import OMAStatements.S_mo_412785

open OMA.S_mo_412785

private noncomputable def lineMap {n : ℕ} (v : Ambient n) :
    Ambient n →ₗ[ℂ] Ambient n where
  toFun := fun x => (inner ℂ v x / inner ℂ v v) • v
  map_add' x y := by
    simp [add_div, add_smul]
  map_smul' c x := by
    simp [smul_smul, div_eq_mul_inv, mul_assoc]

private lemma lineMap_comp {n : ℕ} {v : Ambient n} (hv : v ≠ 0) :
    (lineMap v).comp (lineMap v) = lineMap v := by
  have hD : inner ℂ v v ≠ 0 := by
    intro h
    apply hv
    exact inner_self_eq_zero.mp h
  apply LinearMap.ext
  intro x
  simp only [lineMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_smul_right]
  rw [div_mul_cancel₀ _ hD]

private lemma lineMap_selfAdjoint {n : ℕ} (v : Ambient n) (x y : Ambient n) :
    inner ℂ (lineMap v x) y = inner ℂ x (lineMap v y) := by
  have hs (a b : Ambient n) :
      inner ℂ a b = (starRingEnd ℂ) (inner ℂ b a) := by
    rw [inner_conj_symm]
  simp only [lineMap, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left,
    inner_smul_right]
  rw [hs x v, map_div₀, ← hs v v]
  ring

private lemma range_lineMap {n : ℕ} {v : Ambient n} (hv : v ≠ 0) :
    (lineMap v).range = ℂ ∙ v := by
  have hD : inner ℂ v v ≠ 0 := by
    intro h
    apply hv
    exact inner_self_eq_zero.mp h
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    change ((inner ℂ v x / inner ℂ v v) • v) ∈ ℂ ∙ v
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    refine ⟨v, ?_⟩
    change (inner ℂ v v / inner ℂ v v) • v = v
    rw [div_self hD, one_smul]

private lemma finrank_range_lineMap {n : ℕ} {v : Ambient n} (hv : v ≠ 0) :
    Module.finrank ℂ (lineMap v).range = 1 := by
  rw [range_lineMap hv]
  exact finrank_span_singleton hv

private noncomputable def lineProjection {n : ℕ} (v : Ambient n) (hv : v ≠ 0) :
    Projections n :=
  ⟨lineMap v, lineMap_comp hv, lineMap_selfAdjoint v, finrank_range_lineMap hv⟩

private lemma exists_span_range {n : ℕ} (P : Projections n) :
    ∃ v : Ambient n, v ≠ 0 ∧ P.val.range = ℂ ∙ v := by
  have hbot : P.val.range ≠ ⊥ := by
    intro h
    have hr := P.property.2.2
    rw [h] at hr
    simp at hr
  have hmem : ∃ v : Ambient n, v ∈ P.val.range ∧ v ≠ 0 := by
    by_contra h
    apply hbot
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact h ⟨x, hx, hx0⟩
  obtain ⟨v, hv, hv0⟩ := hmem
  have hle : (ℂ ∙ v) ≤ P.val.range := by
    rw [Submodule.span_le]
    simpa using hv
  have hfin : Module.finrank ℂ (ℂ ∙ v) = Module.finrank ℂ P.val.range := by
    rw [finrank_span_singleton hv0, P.property.2.2]
  have heq : (ℂ ∙ v) = P.val.range :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  exact ⟨v, hv0, heq.symm⟩

private lemma projection_eq_lineMap {n : ℕ} (P : Projections n) {v : Ambient n}
    (hv : v ≠ 0) (hvrange : P.val.range = ℂ ∙ v) :
    P.val = lineMap v := by
  have hD : inner ℂ v v ≠ 0 := by
    intro h
    apply hv
    exact inner_self_eq_zero.mp h
  have hPcomp : ∀ y, P.val (P.val y) = P.val y := by
    intro y
    have h := congrArg (fun Q : Ambient n →ₗ[ℂ] Ambient n => Q y) P.property.1
    simpa using h
  have hvPrange : v ∈ P.val.range := by
    rw [hvrange]
    exact Submodule.mem_span_singleton_self v
  obtain ⟨w, hw⟩ := hvPrange
  have hvv : P.val v = v := by
    simpa [hw] using hPcomp w
  apply LinearMap.ext
  intro x
  have hxmem : P.val x ∈ ℂ ∙ v := by
    rw [← hvrange]
    exact ⟨x, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxmem
  have hinner : inner ℂ v x = inner ℂ v (P.val x) := by
    simpa [hvv] using P.property.2.1 v x
  have hinner' : inner ℂ v x = c * inner ℂ v v := by
    rw [hinner, ← hc, inner_smul_right]
  have hcval : c = inner ℂ v x / inner ℂ v v :=
    (eq_div_iff hD).2 hinner'.symm
  change P.val x = (inner ℂ v x / inner ℂ v v) • v
  rw [← hc, hcval]

private lemma projection_eq_of_range_eq {n : ℕ} {P Q : Projections n}
    (h : P.val.range = Q.val.range) : P = Q := by
  obtain ⟨v, hv, hPv⟩ := exists_span_range P
  have hQv : Q.val.range = ℂ ∙ v := by
    rw [← h]
    exact hPv
  apply Subtype.ext
  calc
    P.val = lineMap v := projection_eq_lineMap P hv hPv
    _ = Q.val := (projection_eq_lineMap Q hv hQv).symm

private lemma exists_point {n : ℕ} (P : Projections n) :
    ∃ L : Projectivization ℂ (Ambient n), L.submodule = P.val.range := by
  obtain ⟨v, hv, hvrange⟩ := exists_span_range P
  refine ⟨Projectivization.mk ℂ v hv, ?_⟩
  change ℂ ∙ v = P.val.range
  exact hvrange.symm

private lemma exists_projection {n : ℕ} (L : Projectivization ℂ (Ambient n)) :
    ∃ P : Projections n, P.val.range = L.submodule := by
  refine Quotient.inductionOn L ?_
  rintro ⟨v, hv⟩
  refine ⟨lineProjection v hv, ?_⟩
  change (lineMap v).range = ℂ ∙ v
  exact range_lineMap hv

private noncomputable def toPoint {n : ℕ} (P : Projections n) :
    Projectivization ℂ (Ambient n) :=
  Classical.choose (exists_point P)

private lemma toPoint_submodule {n : ℕ} (P : Projections n) :
    (toPoint P).submodule = P.val.range :=
  Classical.choose_spec (exists_point P)

private noncomputable def ofPoint {n : ℕ} (L : Projectivization ℂ (Ambient n)) :
    Projections n :=
  Classical.choose (exists_projection L)

private lemma ofPoint_range {n : ℕ} (L : Projectivization ℂ (Ambient n)) :
    (ofPoint L).val.range = L.submodule :=
  Classical.choose_spec (exists_projection L)

private noncomputable def projectionEquiv (n : ℕ) :
    Projections n ≃ Projectivization ℂ (Ambient n) where
  toFun := toPoint
  invFun := ofPoint
  left_inv P := projection_eq_of_range_eq (by
    calc
      (ofPoint (toPoint P)).val.range = (toPoint P).submodule := ofPoint_range _
      _ = P.val.range := toPoint_submodule P)
  right_inv L := by
    apply Projectivization.submodule_injective
    calc
      (toPoint (ofPoint L)).submodule = (ofPoint L).val.range := toPoint_submodule _
      _ = L.submodule := ofPoint_range L

theorem OMA.solution : type_of% @OMA.S_mo_412785.main := by
  intro n
  refine ⟨projectionEquiv n, ?_⟩
  intro P
  change (toPoint P).submodule = P.val.range
  exact toPoint_submodule P
