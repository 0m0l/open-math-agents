import OMAStatements.S_mo_459186

open Matrix Matrix.SpecialLinearGroup OMA.S_mo_459186
open scoped TensorProduct commutatorElement

namespace OMA.P_mo_459186

variable {L : Type*} [Field L]

private lemma exists_scale [Infinite L] : ∃ a : L, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset L)
  refine ⟨a, ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or, sq_ne_one_iff] using ha

private noncomputable def pairIndex {ι : Type*} (i j : ι) (hij : i ≠ j) :
    Fin 2 ⊕ {x : ι // x ≠ i ∧ x ≠ j} ≃ ι := by
  classical
  refine Equiv.ofBijective (Sum.elim (fun a => if a = 0 then i else j) Subtype.val) ⟨?_, ?_⟩
  · rintro (x | x) (y | y) h
    · fin_cases x <;> fin_cases y <;> simp_all
    · fin_cases x
      · exact (y.property.1 (by simpa using h.symm)).elim
      · exact (y.property.2 (by simpa using h.symm)).elim
    · fin_cases y
      · exact (x.property.1 (by simpa using h)).elim
      · exact (x.property.2 (by simpa using h)).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases hi : x = i
    · exact ⟨Sum.inl 0, by simp [hi]⟩
    by_cases hj : x = j
    · exact ⟨Sum.inl 1, by simp [hj]⟩
    exact ⟨Sum.inr ⟨x, hi, hj⟩, rfl⟩

private lemma pairIndex_zero {ι : Type*} {i j : ι} (hij : i ≠ j) :
    pairIndex i j hij (Sum.inl 0) = i := by
  change (if (0 : Fin 2) = 0 then i else j) = i
  simp

private lemma pairIndex_one {ι : Type*} {i j : ι} (hij : i ≠ j) :
    pairIndex i j hij (Sum.inl 1) = j := by
  change (if (1 : Fin 2) = 0 then i else j) = j
  simp

private noncomputable def extendSL {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2 ⊕ κ ≃ ι) :
    SpecialLinearGroup (Fin 2) L →* SpecialLinearGroup ι L where
  toFun M := ⟨reindex e e (fromBlocks M.val 0 0 1), by
    rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact M.property⟩
  map_one' := Subtype.ext (by
    change reindex e e (fromBlocks (1 : Matrix (Fin 2) (Fin 2) L) 0 0 1) = 1
    rw [fromBlocks_one]
    exact map_one (reindexAlgEquiv L L e))
  map_mul' M N := Subtype.ext (by
    change reindexAlgEquiv L L e (fromBlocks (M.val * N.val) 0 0 1) =
      reindexAlgEquiv L L e (fromBlocks M.val 0 0 1) *
        reindexAlgEquiv L L e (fromBlocks N.val 0 0 1)
    rw [← map_mul, fromBlocks_multiply]
    simp)

private lemma extend_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {a : L} (ha : a ≠ 0) :
    extendSL (pairIndex i j hij) (diag2 a ha) = diag2n hij a ha := by
  classical
  let e := pairIndex i j hij
  have hi : e (Sum.inl 0) = i := pairIndex_zero hij
  have hj : e (Sum.inl 1) = j := pairIndex_one hij
  apply Subtype.ext
  ext x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  change reindex e e (fromBlocks (diag2 a ha).val 0 0 (1 : Matrix _ _ L)) (e x) (e y) =
    (diag2n hij a ha).val (e x) (e y)
  simp only [reindex_apply, submatrix_apply, e.symm_apply_apply]
  simp only [diag2n_coe, diagonal_apply, e.injective.eq_iff, ← hi, ← hj]
  rcases x with x | x <;> rcases y with y | y <;> simp [fromBlocks, diagonal_apply, Matrix.one_apply]

private lemma extend_transvection {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) (a : L) :
    extendSL (pairIndex i j hij) (SpecialLinearGroup.transvection (Fin.zero_ne_one) a) =
      SpecialLinearGroup.transvection hij a := by
  classical
  let e := pairIndex i j hij
  have hi : e (Sum.inl 0) = i := pairIndex_zero hij
  have hj : e (Sum.inl 1) = j := pairIndex_one hij
  apply Subtype.ext
  ext x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  change reindex e e (fromBlocks (SpecialLinearGroup.transvection Fin.zero_ne_one a).val
    0 0 (1 : Matrix _ _ L)) (e x) (e y) =
      (SpecialLinearGroup.transvection hij a).val (e x) (e y)
  simp only [reindex_apply, submatrix_apply, e.symm_apply_apply]
  simp only [SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.one_apply,
    single_apply, ← hi, ← hj, e.injective.eq_iff]
  rcases x with x | x <;> rcases y with y | y <;>
    simp [fromBlocks, Matrix.add_apply, Matrix.one_apply, single_apply]

private lemma sl_perfect {ι : Type*} [Fintype ι] [DecidableEq ι] [Infinite L] :
    commutator (SpecialLinearGroup ι L) = ⊤ := by
  classical
  rcases subsingleton_or_nontrivial ι with h | h
  · exact Subsingleton.elim _ _
  let _ : Nontrivial ι := h
  obtain ⟨a, ha, ha'⟩ := exists_scale (L := L)
  have hpair (e : SpecialLinearGroup (Fin 2) L →* SpecialLinearGroup ι L)
      (g : SpecialLinearGroup (Fin 2) L) : e g ∈ commutator (SpecialLinearGroup ι L) := by
    have hg : g ∈ commutator (SpecialLinearGroup (Fin 2) L) := by
      rw [Matrix.SL2.commutator_eq_top ha ha']
      trivial
    have hm : e g ∈ ⁅e.range, e.range⁆ := by
      rw [← map_commutator_eq]
      exact Subgroup.mem_map_of_mem e hg
    exact Subgroup.commutator_mono le_top le_top hm
  apply le_antisymm le_top
  intro g _
  apply diagonal_transvection_induction' (fun x => x ∈ commutator (SpecialLinearGroup ι L)) g
  · intro i j hij b hb
    rw [← extend_diag hij hb]
    exact hpair _ _
  · intro i j hij b
    rw [← extend_transvection hij b]
    exact hpair _ _
  · intro x y
    exact (commutator (SpecialLinearGroup ι L)).mul_mem

private def torusPoint {r d : ℕ} (t : Fin (r + 1) → L) (ht : (∏ i, t i) = 1) :
    SpecialLinearGroup (Fin d × Fin (r + 1)) L :=
  ⟨diagonal (fun p => t p.2), by
    rw [det_diagonal, ← Finset.univ_product_univ, Finset.prod_product]
    simp [ht]⟩

private lemma mem_centralizer_iff_blocks [Infinite L] {r d : ℕ}
    (g : SpecialLinearGroup (Fin d × Fin (r + 1)) L) :
    g ∈ Subgroup.centralizer (scalarTorus L r d) ↔
      ∀ x y : Fin d × Fin (r + 1), x.2 ≠ y.2 → g.val x y = 0 := by
  classical
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h x y hxy
    obtain ⟨a, ha, ha'⟩ := exists_scale (L := L)
    let t : Fin (r + 1) → L := fun k => if k = x.2 then a else if k = y.2 then a⁻¹ else 1
    have ht : (∏ k, t k) = 1 := by
      simpa only [diag2n_coe, det_diagonal] using (diag2n hxy a ha).property
    have hz := congrArg (fun z : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L => z.val x y)
      (h (torusPoint t ht) ⟨t, ht, rfl⟩)
    change (diagonal (fun p : Fin d × Fin (r + 1) => t p.2) * g.val) x y =
      (g.val * diagonal (fun p : Fin d × Fin (r + 1) => t p.2)) x y at hz
    rw [diagonal_mul, mul_diagonal] at hz
    by_contra hn
    have heq : a = a⁻¹ := by
      rw [mul_comm] at hz
      exact mul_left_cancel₀ hn (by simpa [t, hxy.symm] using hz)
    apply ha'
    calc
      a ^ 2 = a⁻¹ * a := by rw [pow_two, ← heq]
      _ = 1 := inv_mul_cancel₀ ha
  · rintro h s ⟨t, _, ht⟩
    apply Subtype.ext
    ext x y
    change (s.val * g.val) x y = (g.val * s.val) x y
    rw [ht, diagonal_mul, mul_diagonal]
    by_cases hxy : x.2 = y.2
    · rw [hxy, mul_comm]
    · simp [h x y hxy]

private def entries {r d : ℕ} (M : Matrix (Fin d × Fin (r + 1)) (Fin d × Fin (r + 1)) L)
    (i : Fin (r + 1)) : Matrix (Fin d) (Fin d) L :=
  fun x y => M (x, i) (y, i)

private lemma blockDiagonal_entries [Infinite L] {r d : ℕ}
    (g : Subgroup.centralizer (scalarTorus L r d)) :
    blockDiagonal (entries g.val.val) = g.val.val := by
  ext ⟨x, i⟩ ⟨y, j⟩
  by_cases hij : i = j
  · subst j
    rw [blockDiagonal_apply_eq]
    rfl
  · rw [blockDiagonal_apply_ne _ _ _ hij]
    exact ((mem_centralizer_iff_blocks g.val).mp g.property _ _ hij).symm

private def blockProjection [Infinite L] {r d : ℕ} (i : Fin (r + 1)) :
    Subgroup.centralizer (scalarTorus L r d) →* Matrix (Fin d) (Fin d) L where
  toFun g := entries g.val.val i
  map_one' := by ext x y; simp [entries, Matrix.one_apply]
  map_mul' g h := by
    ext x y
    change (g.val.val * h.val.val) (x, i) (y, i) = _
    conv_lhs =>
      rw [← blockDiagonal_entries g, ← blockDiagonal_entries h, ← blockDiagonal_mul]
    exact blockDiagonal_apply_eq _ _ _ _

private lemma blockSpecial_injective {r d : ℕ} :
    Function.Injective (blockSpecial L r d) := by
  intro g h hgh
  funext i
  apply Subtype.ext
  ext x y
  have he := congrArg (fun z : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L =>
    z.val (x, i) (y, i)) hgh
  change blockDiagonal (fun i => (g i).val) (x, i) (y, i) =
    blockDiagonal (fun i => (h i).val) (x, i) (y, i) at he
  simpa only [blockDiagonal_apply_eq] using he

private lemma derived_centralizer [Infinite L] (r d : ℕ) :
    let C := Subgroup.centralizer (scalarTorus L r d)
    ⁅C, C⁆ = (blockSpecial L r d).range := by
  dsimp only
  let C := Subgroup.centralizer (scalarTorus L r d)
  change ⁅C, C⁆ = (blockSpecial L r d).range
  apply le_antisymm
  · rw [← C.map_subtype_commutator]
    rintro g ⟨x, hx, rfl⟩
    have hdet (i : Fin (r + 1)) : (entries x.val.val i).det = 1 := by
      let f : C →* L := detMonoidHom.comp (blockProjection i)
      have hk : commutator C ≤ f.toHomUnits.ker := by
        rw [commutator_def, Subgroup.commutator_le]
        intro y _ z _
        change f.toHomUnits ⁅y, z⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      exact congrArg Units.val (hk hx : f.toHomUnits x = 1)
    refine ⟨fun i => ⟨entries x.val.val i, hdet i⟩, Subtype.ext ?_⟩
    exact blockDiagonal_entries x
  · have hle : (blockSpecial L r d).range ≤ C := by
      rintro g ⟨b, rfl⟩
      apply (mem_centralizer_iff_blocks _).2
      rintro ⟨x, i⟩ ⟨y, j⟩ hij
      change blockDiagonal (fun i => (b i).val) (x, i) (y, j) = 0
      exact blockDiagonal_apply_ne _ _ _ hij
    have hperf : commutator (Fin (r + 1) → SpecialLinearGroup (Fin d) L) = ⊤ := by
      let H := Subgroup.pi (Set.univ : Set (Fin (r + 1)))
        (fun _ => (⊤ : Subgroup (Matrix.SpecialLinearGroup (Fin d) L)))
      have hH : H = ⊤ := Subgroup.pi_top _
      rw [commutator_def, ← hH, show H = Subgroup.pi Set.univ (fun _ => ⊤) by rfl,
        Subgroup.commutator_pi_pi_of_finite]
      simp only [← commutator_def, sl_perfect, Subgroup.pi_top]
    have hrange := map_commutator_eq _ (blockSpecial L r d)
    rw [hperf, ← MonoidHom.range_eq_map] at hrange
    rw [hrange]
    exact Subgroup.commutator_mono hle hle

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

private lemma normOneToBlock_injective {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    Function.Injective (normOneToBlock splitting) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  apply splitting.injective
  exact congrArg Subtype.val h

private lemma normOneToBlock_surjective {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    Function.Surjective (normOneToBlock splitting) := by
  intro g
  let u := Units.map splitting.symm.toRingEquiv.toMonoidHom (toGL g)
  have hu : splitting (u : AlgebraicClosure k ⊗[k] D) = g.val :=
    splitting.apply_symm_apply g.val
  have hmem : u ∈ (normOnUnits splitting).ker := by
    apply Units.ext
    change (splitting (u : AlgebraicClosure k ⊗[k] D)).det = 1
    rw [hu]
    exact g.property
  exact ⟨⟨u, hmem⟩, Subtype.ext hu⟩

end OMA.P_mo_459186

open OMA.P_mo_459186 in
theorem OMA.solution : type_of% @OMA.S_mo_459186.main := by
  intro k D _ _ _ _ _ r d _ _ splitting
  let L := AlgebraicClosure k
  change ⁅Subgroup.centralizer (scalarTorus L r d), Subgroup.centralizer (scalarTorus L r d)⁆ =
    (normOneBlocks (r := r) splitting).range ∧
      Function.Injective (normOneBlocks (r := r) splitting)
  constructor
  · rw [derived_centralizer]
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      choose y hy using fun i : Fin (r + 1) => normOneToBlock_surjective splitting (x i)
      refine ⟨y, congrArg (blockSpecial L r d) ?_⟩
      exact funext hy
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => normOneToBlock splitting (x i), rfl⟩
  · intro x y h
    have heq := blockSpecial_injective h
    exact funext fun i => normOneToBlock_injective splitting (congrFun heq i)
