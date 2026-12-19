import OMAStatements.S_mo_219010

namespace OMA.P_mo_219010

open Matrix Matrix.SpecialLinearGroup OMA.S_mo_219010
open scoped MatrixGroups commutatorElement LinearAlgebra.Projectivization

noncomputable section

/-! ### Part 1: Quasisimplicity of `SL(ι, F)` for `Nontrivial ι` and `∃ a ≠ 0, a² ≠ 1` -/

section SLQuasisimple

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

private lemma mul_transvection_apply (A : Matrix ι ι F) {i j : ι} (hij : i ≠ j) (b : F)
    (r c : ι) : (A * (transvection hij b).1) r c = A r c + if c = j then A r i * b else 0 := by
  rw [transvection_coe, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hc : c = j
  · subst hc
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [if_neg hc]
    exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hc]

private lemma diag2n_decompose {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha =
      transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a *
      transvection hij (-1) * transvection hij.symm 1 * transvection hij (-1) := by
  ext r c
  simp only [coe_mul, mul_transvection_apply]
  simp only [transvection_coe, diag2n_coe, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.single_apply]
  by_cases hr : r = i <;> by_cases hr' : r = j <;> by_cases hc : c = i <;> by_cases hc' : c = j <;>
    simp_all [Ne.symm]

private lemma SL_transvection_induction [Nontrivial ι] (P : SpecialLinearGroup ι F → Prop)
    (ht : ∀ (i j : ι) (hij : i ≠ j) (a : F), P (transvection hij a))
    (hmul : ∀ A B, P A → P B → P (A * B)) (M : SpecialLinearGroup ι F) : P M := by
  refine diagonal_transvection_induction' P M (fun i j hij c hc => ?_) ht hmul
  rw [diag2n_decompose hij c hc]
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (ht _ _ _ _) (ht _ _ _ _))
    (ht _ _ _ _)) (ht _ _ _ _)) (ht _ _ _ _)) (ht _ _ _ _)

private lemma diag2n_inv {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    (diag2n hij a ha)⁻¹ = diag2n hij a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  ext r c
  simp only [coe_mul, diag2n_coe, Matrix.diagonal_mul_diagonal, coe_one, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hrc hri hrj
  · subst hrc; simp [mul_inv_cancel₀ ha]
  · subst hrc; simp [inv_mul_cancel₀ ha]
  · subst hrc; simp
  · rfl

private lemma commutator_diag2n_transvection {i j : ι} (hij : i ≠ j)
    (a : F) (ha : a ≠ 0) (b : F) :
    ⁅diag2n hij a ha, transvection hij b⁆ = transvection hij (b * (a ^ 2 - 1)) := by
  rw [commutatorElement_def, diag2n_inv hij a ha, transvection_inv hij b]
  ext r c
  simp only [coe_mul, mul_transvection_apply]
  simp only [diag2n_coe, transvection_coe, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hr : r = i <;> by_cases hr' : r = j <;> by_cases hc : c = i <;> by_cases hc' : c = j <;>
    simp_all [Ne.symm]
  field_simp [ha]; ring

private lemma SL_commutator_eq_top [Nontrivial ι] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  refine le_antisymm le_top fun M _ =>
    SL_transvection_induction (· ∈ commutator _) (fun i j hij c => ?_) (fun _ _ => mul_mem) M
  have hcomm := commutator_diag2n_transvection hij a ha (c / (a ^ 2 - 1))
  rw [div_mul_cancel₀ c (sub_ne_zero.mpr hasq)] at hcomm
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma PSL_isSimpleGroup [Nontrivial ι] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup ι F) := by
  have hperf : Group.IsPerfect (SpecialLinearGroup ι F) := ⟨SL_commutator_eq_top ha hasq⟩
  have hperfP : Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup ι F) := inferInstance
  have hiSup : (⨆ p : ℙ F (ι → F), lineStab p.submodule) =
      (⊤ : Subgroup (SpecialLinearGroup ι F)) := by
    refine le_antisymm le_top fun M _ => SL_transvection_induction
      (· ∈ ⨆ p : ℙ F (ι → F), lineStab p.submodule) (fun i j hij c => ?_) (fun _ _ => mul_mem) M
    have hmem : transvection hij c ∈ lineStab (Submodule.span F {(Pi.single i (1 : F) : ι → F)}) :=
      SL2Gen.transvection_mem_lineStab hij c
    have hne : (Pi.single i (1 : F) : ι → F) ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
    rw [← Projectivization.submodule_mk (K := F) _ hne] at hmem
    exact Subgroup.mem_iSup_of_mem _ hmem
  let Iwa : MulAction.IwasawaStructure (Matrix.ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) :=
    { T := PSL.iwasawaT
      is_comm := fun p => by
        have hSL : IsMulCommutative (lineStab (F := F) (ι := ι) p.submodule) := by
          rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
          exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
        exact Subgroup.map_isMulCommutative _ _
      is_conj := fun g p => by
        obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
        rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
        change Subgroup.map _ _ = _
        rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul, PSL.iwasawaT_map_conj]
      is_generator := by
        have step1 : iSup (PSL.iwasawaT (F := F) (ι := ι)) =
            Subgroup.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι F)))
              (⨆ p : ℙ F (ι → F), lineStab (F := F) (ι := ι) p.submodule) :=
          (Subgroup.map_iSup _ _).symm
        rw [step1, hiSup]
        exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _) }
  exact MulAction.IwasawaStructure.isSimpleGroup hperfP.commutator_eq_top Iwa inferInstance

private lemma SL_isQuasisimple [Nontrivial ι] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    IsQuasisimple (SpecialLinearGroup ι F) :=
  ⟨SL_commutator_eq_top ha hasq, PSL_isSimpleGroup ha hasq⟩

end SLQuasisimple

private lemma isQuasisimple_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : IsQuasisimple A) : IsQuasisimple B := by
  rcases hA with ⟨hcomm, hsimp⟩
  refine ⟨?_, ?_⟩
  · have htop : (⊤ : Subgroup A).map e.toMonoidHom = ⊤ :=
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
    have hmap : (commutator A).map e.toMonoidHom = commutator B := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator, htop]
    rw [← hmap, hcomm, htop]
  · have hcen : (Subgroup.center A).map e.toMonoidHom = Subgroup.center B := by
      ext b; simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩ y; obtain ⟨x, rfl⟩ := e.surjective y
        change e x * e a = e a * e x; rw [← map_mul, ← map_mul, ha x]
      · intro hb; refine ⟨e.symm b, fun x => e.injective (by simp [hb (e x)]), e.apply_symm_apply b⟩
    exact (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hcen).symm.isSimpleGroup

/-! ### Part 2: Counterexample `G0 = SL(4, ZMod 7) × Multiplicative (ZMod 2)` -/

private instance instPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev F7 := ZMod 7
private abbrev G0 := SL(4, F7) × Multiplicative (ZMod 2)

private lemma a2_F7 : (2 : F7) ≠ 0 ∧ (2 : F7) ^ 2 ≠ 1 := by decide

private def blockSLHom {m k : ℕ} (σ : Fin m ⊕ Fin k ≃ Fin 4) : SL(m, F7) →* G0 where
  toFun A :=
    (⟨Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks A.1 0 0 1), by
      change (Matrix.reindex σ σ (Matrix.fromBlocks A.1 0 0 1)).det = 1
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, A.2, Matrix.det_one, mul_one]⟩, 1)
  map_one' := Prod.ext (Subtype.ext <| by
    change Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]) rfl
  map_mul' A B := Prod.ext (Subtype.ext <| by
    change Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks (A.1 * B.1) 0 0 1) =
      Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks A.1 0 0 1) *
      Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks B.1 0 0 1)
    rw [← map_mul, Matrix.fromBlocks_multiply]; simp) (by simp)

private lemma blockSLHom_injective {m k : ℕ} (σ : Fin m ⊕ Fin k ≃ Fin 4) :
    Function.Injective (blockSLHom σ) := by
  intro A B h
  have h1 : Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin k) (Fin k) F7)) =
      Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks B.1 0 0 1) := congrArg (fun g : G0 => g.1.1) h
  have h2 := (Matrix.reindexAlgEquiv F7 F7 σ).injective h1
  ext i j
  simpa [Matrix.fromBlocks] using congrFun (congrFun h2 (Sum.inl i)) (Sum.inl j)

private def blockSub {m k : ℕ} (σ : Fin m ⊕ Fin k ≃ Fin 4) : Subgroup G0 :=
  (blockSLHom σ).range

private def blockEquiv {m k : ℕ} (σ : Fin m ⊕ Fin k ≃ Fin 4) :
    blockSub σ ≃* SL(m, F7) :=
  (MulEquiv.ofBijective (blockSLHom σ).rangeRestrict
    ⟨fun _ _ h => blockSLHom_injective σ (congrArg Subtype.val h),
     (blockSLHom σ).rangeRestrict_surjective⟩).symm

private lemma mem_blockSub_iff {m k : ℕ} (σ : Fin m ⊕ Fin k ≃ Fin 4) (g : G0) :
    g ∈ blockSub σ ↔
      g.2 = 1 ∧
      (∀ i : Fin m, ∀ j : Fin k,
        g.1.1 (σ (Sum.inl i)) (σ (Sum.inr j)) = 0 ∧
        g.1.1 (σ (Sum.inr j)) (σ (Sum.inl i)) = 0) ∧
      (∀ j₁ j₂ : Fin k,
        g.1.1 (σ (Sum.inr j₁)) (σ (Sum.inr j₂)) = if j₁ = j₂ then 1 else 0) := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨rfl, fun i j => ?_, fun j₁ j₂ => ?_⟩ <;>
      simp [blockSLHom, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks, Matrix.one_apply]
  · rintro ⟨hg2, hoff, hbr⟩
    let M' : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) F7 :=
      Matrix.reindexAlgEquiv F7 F7 σ.symm g.1.1
    have hM' : M' = Matrix.fromBlocks M'.toBlocks₁₁ 0 0 1 := by
      ext r c; rcases r with i | j <;> rcases c with i' | j'
      · rfl
      · simpa [M', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks] using (hoff i j').1
      · simpa [M', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks] using (hoff i' j).2
      · simpa [M', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks, Matrix.one_apply] using hbr j j'
    have hdet : M'.toBlocks₁₁.det = 1 := by
      have h1 : M'.det = 1 := by
        change (Matrix.reindex σ.symm σ.symm g.1.1).det = 1
        rw [Matrix.det_reindex_self]; exact g.1.2
      rw [hM', Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h1
      exact h1
    refine ⟨⟨M'.toBlocks₁₁, hdet⟩, Prod.ext (Subtype.ext ?_) hg2.symm⟩
    change Matrix.reindexAlgEquiv F7 F7 σ (Matrix.fromBlocks M'.toBlocks₁₁ 0 0 1) = g.1.1
    rw [← hM']
    exact (Matrix.reindexAlgEquiv F7 F7 σ).apply_symm_apply g.1.1

private lemma blockSub_component_of_diag {m k : ℕ} [Nontrivial (Fin m)]
    (σ : Fin m ⊕ Fin k ≃ Fin 4) {u : G0} {d : Fin 4 → F7}
    (hu : u.1.1 = Matrix.diagonal d) (hu2 : u.2 = 1)
    (hconst : ∀ i₁ i₂ : Fin m, d (σ (Sum.inl i₁)) = d (σ (Sum.inl i₂)))
    (hsep : ∀ (i : Fin m) (j : Fin k), d (σ (Sum.inl i)) ≠ d (σ (Sum.inr j))) :
    blockSub σ ≤ Subgroup.centralizer ({u} : Set G0) ∧
    IsComponent ((blockSub σ).subgroupOf (Subgroup.centralizer ({u} : Set G0))) := by
  have hle : blockSub σ ≤ Subgroup.centralizer ({u} : Set G0) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff]; intro v hv; rw [Set.mem_singleton_iff.mp hv]
    rw [mem_blockSub_iff] at hg; rcases hg with ⟨hg2, hoff, hbr⟩
    refine Prod.ext (Subtype.ext ?_) (by simp [hu2, hg2])
    change u.1.1 * g.1.1 = g.1.1 * u.1.1
    ext r c; simp only [hu, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases σ.surjective r with ⟨r', rfl⟩; rcases σ.surjective c with ⟨c', rfl⟩
    rcases r' with i | j <;> rcases c' with i' | j'
    · rw [hconst i i', mul_comm]
    · rw [(hoff i j').1, mul_zero, zero_mul]
    · rw [(hoff i' j).2, mul_zero, zero_mul]
    · rw [hbr j j']; split_ifs with hjj
      · subst hjj; rw [mul_one, one_mul]
      · rw [mul_zero, zero_mul]
  have hblock_of_comm : ∀ h : G0, h ∈ Subgroup.centralizer ({u} : Set G0) →
      let H' := Matrix.reindexAlgEquiv F7 F7 σ.symm h.1.1
      H' = Matrix.fromBlocks H'.toBlocks₁₁ 0 0 H'.toBlocks₂₂ := by
    intro h hhC H'
    have hcomm : h.1.1 * u.1.1 = u.1.1 * h.1.1 :=
      (congrArg (fun z : G0 => z.1.1) (Subgroup.mem_centralizer_iff.mp hhC u rfl)).symm
    ext r c; rcases r with i | j <;> rcases c with i' | j'
    · rfl
    · have he := congrFun (congrFun hcomm (σ (Sum.inl i))) (σ (Sum.inr j'))
      simp only [hu, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have h0 : (d (σ (Sum.inr j')) - d (σ (Sum.inl i))) *
          h.1.1 (σ (Sum.inl i)) (σ (Sum.inr j')) = 0 := by linear_combination he
      simpa [H', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks] using (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hsep i j').symm)
    · have he := congrFun (congrFun hcomm (σ (Sum.inr j))) (σ (Sum.inl i'))
      simp only [hu, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have h0 : (d (σ (Sum.inl i')) - d (σ (Sum.inr j))) *
          h.1.1 (σ (Sum.inr j)) (σ (Sum.inl i')) = 0 := by linear_combination he
      simpa [H', Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks] using (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hsep i' j))
    · rfl
  have hnorm : ((blockSub σ).subgroupOf (Subgroup.centralizer ({u} : Set G0))).Normal := by
    constructor
    rintro ⟨g, hgC⟩ hg ⟨h, hhC⟩
    change h * g * h⁻¹ ∈ blockSub σ
    let φ := Matrix.reindexAlgEquiv F7 F7 σ.symm
    have hH' : φ h.1.1 = Matrix.fromBlocks (φ h.1.1).toBlocks₁₁ 0 0 (φ h.1.1).toBlocks₂₂ :=
      hblock_of_comm h hhC
    have hHinv' : φ h⁻¹.1.1 =
        Matrix.fromBlocks (φ h⁻¹.1.1).toBlocks₁₁ 0 0 (φ h⁻¹.1.1).toBlocks₂₂ :=
      hblock_of_comm h⁻¹ (Subgroup.inv_mem _ hhC)
    have hHHinv : φ h.1.1 * φ h⁻¹.1.1 = 1 := by
      rw [← map_mul]
      have h1 : h.1.1 * h⁻¹.1.1 = 1 := by
        rw [← coe_mul, ← Prod.fst_mul, mul_inv_cancel]; rfl
      rw [h1, map_one]
    have h22 : (φ h.1.1).toBlocks₂₂ * (φ h⁻¹.1.1).toBlocks₂₂ = 1 := by
      rw [hH', hHinv', Matrix.fromBlocks_multiply] at hHHinv
      ext j₁ j₂
      have he := congrFun (congrFun hHHinv (Sum.inr j₁)) (Sum.inr j₂)
      simp only [Matrix.fromBlocks, Matrix.mul_zero, Matrix.zero_mul, zero_add,
        Matrix.one_apply, Sum.inr.injEq] at he
      exact he
    change g ∈ blockSub σ at hg
    rcases hg with ⟨A, hA⟩
    have hg1 : φ g.1.1 = Matrix.fromBlocks A.1 0 0 1 := by
      rw [← hA]; exact (Matrix.reindexAlgEquiv F7 F7 σ).symm_apply_apply _
    have hconj_mat : φ (h * g * h⁻¹).1.1 =
        Matrix.fromBlocks ((φ h.1.1).toBlocks₁₁ * A.1 * (φ h⁻¹.1.1).toBlocks₁₁) 0 0 1 := by
      change φ (h.1.1 * g.1.1 * h⁻¹.1.1) = _
      conv_lhs => rw [map_mul, map_mul, hg1, hH', hHinv']
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, h22]
    rw [mem_blockSub_iff]
    refine ⟨by rw [← hA]; simp [blockSLHom], fun i j => ?_, fun j₁ j₂ => ?_⟩
    · constructor
      · simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks] using congrFun (congrFun hconj_mat (Sum.inl i)) (Sum.inr j)
      · simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.fromBlocks] using congrFun (congrFun hconj_mat (Sum.inr j)) (Sum.inl i)
    · simpa [φ, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks, Matrix.one_apply] using
        congrFun (congrFun hconj_mat (Sum.inr j₁)) (Sum.inr j₂)
  have hsubn : ((blockSub σ).subgroupOf (Subgroup.centralizer ({u} : Set G0))).IsSubnormal :=
    Subgroup.IsSubnormal.step _ ⊤ le_top .top ⟨fun x hx y => hnorm.conj_mem x.1 hx y.1⟩
  have hqs : IsQuasisimple ((blockSub σ).subgroupOf (Subgroup.centralizer ({u} : Set G0))) :=
    isQuasisimple_of_mulEquiv ((Subgroup.subgroupOfEquivOfLe hle).trans (blockEquiv σ)).symm
      (SL_isQuasisimple a2_F7.1 a2_F7.2)
  exact ⟨hle, hsubn, hqs⟩

/-! ### Part 3: Concrete indices, `x, y, K, J, I`, Sylow-7 check, and disproof -/

private def σ4 : Fin 4 ⊕ Fin 0 ≃ Fin 4 where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv x := by rcases x with i | j; rfl; exact j.elim0
  right_inv _ := rfl

private def σK : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun := Sum.elim ![0, 1, 2] ![3]
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inr 0
  left_inv x := by rcases x with i | j; (fin_cases i <;> rfl); (fin_cases j; rfl)
  right_inv i := by fin_cases i <;> rfl

private def σJ : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun := Sum.elim ![1, 2, 3] ![0]
  invFun | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inl 2
  left_inv x := by rcases x with i | j; (fin_cases i <;> rfl); (fin_cases j; rfl)
  right_inv i := by fin_cases i <;> rfl

private def σI : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![1, 2] ![0, 3]
  invFun | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv x := by rcases x with i | j; (fin_cases i <;> rfl); (fin_cases j <;> rfl)
  right_inv i := by fin_cases i <;> rfl

private def x0 : G0 := (⟨Matrix.diagonal ![2, 2, 2, 1], by decide⟩, 1)
private def y0 : G0 := (⟨Matrix.diagonal ![1, 2, 2, 2], by decide⟩, 1)

private lemma sylow7_cyclic_of_block3 (σ : Fin 3 ⊕ Fin 1 ≃ Fin 4) :
    ∀ P : Sylow 7 ↥(Subgroup.centralizer (blockSub σ : Set G0)), IsCyclic P := by
  have hE_eq : ∀ (i j : Fin 3) (hij : i ≠ j),
      (blockSLHom σ (transvection hij 1)).1.1 =
      (1 : Matrix (Fin 4) (Fin 4) F7) + Matrix.single (σ (Sum.inl i)) (σ (Sum.inl j)) (1 : F7) := by
    intro i j hij; ext r s
    rcases σ.surjective r with ⟨r', rfl⟩; rcases σ.surjective s with ⟨s', rfl⟩
    rcases r' with ri | rj <;> rcases s' with si | sj
    all_goals
      simp [blockSLHom, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks, transvection_coe, Matrix.one_apply, Matrix.single_apply,
        σ.apply_eq_iff_eq]
  have hent : ∀ (g : ↥(Subgroup.centralizer (blockSub σ : Set G0)))
      (i j : Fin 3) (hij : i ≠ j) (r c : Fin 4),
      (if c = σ (Sum.inl j) then g.1.1.1 r (σ (Sum.inl i)) else 0) =
      (if r = σ (Sum.inl i) then g.1.1.1 (σ (Sum.inl j)) c else 0) := by
    intro g i j hij r c
    have hcomm : g.1.1.1 * (blockSLHom σ (transvection hij 1)).1.1 =
        (blockSLHom σ (transvection hij 1)).1.1 * g.1.1.1 :=
      (congrArg (fun z : G0 => z.1.1)
        (Subgroup.mem_centralizer_iff.mp g.2 (blockSLHom σ (transvection hij 1)) ⟨_, rfl⟩)).symm
    rw [hE_eq i j hij, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul] at hcomm
    have he : (g.1.1.1 * Matrix.single (σ (Sum.inl i)) (σ (Sum.inl j)) (1 : F7)) r c =
        (Matrix.single (σ (Sum.inl i)) (σ (Sum.inl j)) (1 : F7) * g.1.1.1) r c :=
      add_left_cancel (congrFun (congrFun hcomm r) c)
    have hl : (g.1.1.1 * Matrix.single (σ (Sum.inl i)) (σ (Sum.inl j)) (1 : F7)) r c =
        if c = σ (Sum.inl j) then g.1.1.1 r (σ (Sum.inl i)) else 0 := by
      rw [Matrix.mul_apply]; split_ifs with hc
      · subst hc; rw [Finset.sum_eq_single (σ (Sum.inl i))]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hc]
    have hr : (Matrix.single (σ (Sum.inl i)) (σ (Sum.inl j)) (1 : F7) * g.1.1.1) r c =
        if r = σ (Sum.inl i) then g.1.1.1 (σ (Sum.inl j)) c else 0 := by
      rw [Matrix.mul_apply]; split_ifs with hr'
      · subst hr'; rw [Finset.sum_eq_single (σ (Sum.inl j))]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hr']
    rwa [hl, hr] at he
  have hrow0 : ∀ (g : ↥(Subgroup.centralizer (blockSub σ : Set G0))) (c : Fin 4),
      c ≠ σ (Sum.inl 0) → g.1.1.1 (σ (Sum.inl 0)) c = 0 := fun g c hc => by
    simpa [hc] using (hent g 1 0 (by decide) (σ (Sum.inl 1)) c).symm
  let φ : ↥(Subgroup.centralizer (blockSub σ : Set G0)) →* F7ˣ × Multiplicative (ZMod 2) :=
    { toFun := fun g =>
        (Units.mk0 (g.1.1.1 (σ (Sum.inl 0)) (σ (Sum.inl 0))) fun h0 =>
          Matrix.SpecialLinearGroup.row_ne_zero g.1.1 (σ (Sum.inl 0)) (funext fun c => by
            by_cases hc : c = σ (Sum.inl 0); · exact hc ▸ h0
            · exact hrow0 g c hc),
         g.1.2)
      map_one' := by ext <;> simp
      map_mul' := fun g₁ g₂ => by
        ext
        · change (g₁.1.1.1 * g₂.1.1.1) (σ (Sum.inl 0)) (σ (Sum.inl 0)) =
            g₁.1.1.1 (σ (Sum.inl 0)) (σ (Sum.inl 0)) * g₂.1.1.1 (σ (Sum.inl 0)) (σ (Sum.inl 0))
          rw [Matrix.mul_apply, Finset.sum_eq_single (σ (Sum.inl 0))
            (fun k _ hk => by rw [hrow0 g₁ k hk, zero_mul])
            (fun h => absurd (Finset.mem_univ _) h)]
        · rfl }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg0 : g.1.1.1 (σ (Sum.inl 0)) (σ (Sum.inl 0)) = 1 := by
      simpa [φ] using congrArg (fun p : F7ˣ × Multiplicative (ZMod 2) => (p.1 : F7)) hg
    have hg2 : g.1.2 = 1 := by simpa [φ] using congrArg Prod.snd hg
    have hdiag_inl : ∀ i : Fin 3, g.1.1.1 (σ (Sum.inl i)) (σ (Sum.inl i)) = 1 := fun i => by
      by_cases hi : i = 0; · exact hi ▸ hg0
      · simpa [hg0] using hent g i 0 hi (σ (Sum.inl i)) (σ (Sum.inl 0))
    have hoff_all : ∀ r c : Fin 4, r ≠ c → g.1.1.1 r c = 0 := by
      intro r c hrc
      rcases σ.surjective r with ⟨ri | rj, rfl⟩ <;> rcases σ.surjective c with ⟨ci | cj, rfl⟩
      · have hne : ri ≠ ci := fun h => hrc (by rw [h])
        simpa [σ.apply_eq_iff_eq, hne] using hent g ci ri hne.symm (σ (Sum.inl ri)) (σ (Sum.inl ri))
      · obtain ⟨k, hkr⟩ : ∃ k : Fin 3, k ≠ ri := by
          fin_cases ri <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
        simpa [σ.apply_eq_iff_eq] using (hent g k ri hkr (σ (Sum.inl k)) (σ (Sum.inr cj))).symm
      · obtain ⟨k, hkc⟩ : ∃ k : Fin 3, k ≠ ci := by
          fin_cases ci <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
        simpa [σ.apply_eq_iff_eq] using hent g ci k hkc.symm (σ (Sum.inr rj)) (σ (Sum.inl k))
      · fin_cases rj; fin_cases cj; exact absurd rfl hrc
    have hM_diag : g.1.1.1 = Matrix.diagonal (fun r => g.1.1.1 r r) := by
      ext r c; simp only [Matrix.diagonal_apply]; split_ifs with hrc
      · exact hrc ▸ rfl
      · exact hoff_all r c hrc
    have hdiag_inr : g.1.1.1 (σ (Sum.inr 0)) (σ (Sum.inr 0)) = 1 := by
      have hdet1 : ∏ r : Fin 4, g.1.1.1 r r = 1 := by
        have := g.1.1.2; rwa [hM_diag, Matrix.det_diagonal] at this
      have hprod : ∏ r : Fin 4, g.1.1.1 r r = g.1.1.1 (σ (Sum.inr 0)) (σ (Sum.inr 0)) := by
        rw [← Equiv.prod_comp σ, Fintype.prod_sum_type, Fin.prod_univ_three, Fin.prod_univ_one,
          hdiag_inl 0, hdiag_inl 1, hdiag_inl 2, one_mul, one_mul, one_mul]
      exact hprod.symm.trans hdet1
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) hg2)
    change g.1.1.1 = (1 : Matrix (Fin 4) (Fin 4) F7)
    ext r c; rw [hM_diag]
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hrc
    · subst hrc; rcases σ.surjective r with ⟨i | j, rfl⟩
      · exact hdiag_inl i
      · fin_cases j; exact hdiag_inr
    · rfl
  intro P
  have hdvd_C : Nat.card ↥(Subgroup.centralizer (blockSub σ : Set G0)) ∣ 12 := by
    have h1 := Subgroup.card_subgroup_dvd_card φ.range
    have h2 : Nat.card ↥(Subgroup.centralizer (blockSub σ : Set G0)) = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)
    have h12 : Nat.card (F7ˣ × Multiplicative (ZMod 2)) = 12 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
    rw [h2, ← h12]; exact h1
  have hP_dvd : Nat.card P ∣ 12 := (Subgroup.card_subgroup_dvd_card P.toSubgroup).trans hdvd_C
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hk0 : k = 0 := by
    by_contra hk0
    have h712 : 7 ∣ 12 := (hk ▸ dvd_pow_self 7 hk0).trans hP_dvd
    omega
  rw [hk0, pow_zero] at hk
  have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hk).1
  exact isCyclic_of_subsingleton

end

end OMA.P_mo_219010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219010.main) := by
  intro H
  open OMA.S_mo_219010 OMA.P_mo_219010 in
  let K := blockSub σK
  let J := blockSub σJ
  let I0 := blockSub σI
  have hKx := blockSub_component_of_diag σK (u := x0) (d := ![2, 2, 2, 1]) rfl rfl
    (fun i₁ i₂ => by fin_cases i₁ <;> fin_cases i₂ <;> rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
  have hJy := blockSub_component_of_diag σJ (u := y0) (d := ![1, 2, 2, 2]) rfl rfl
    (fun i₁ i₂ => by fin_cases i₁ <;> fin_cases i₂ <;> rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
  have hKJ : K ⊓ J = I0 := by
    ext g; simp only [K, J, I0, Subgroup.mem_inf, mem_blockSub_iff]
    constructor
    · rintro ⟨⟨hg2, hKoff, hKbr⟩, ⟨_, hJoff, hJbr⟩⟩
      refine ⟨hg2, fun i j => ?_, fun j₁ j₂ => ?_⟩
      · fin_cases i <;> fin_cases j <;> first | exact hJoff 0 0 | exact hKoff 1 0 | exact hJoff 1 0 | exact hKoff 2 0
      · fin_cases j₁ <;> fin_cases j₂ <;> first | exact hJbr 0 0 | exact (hKoff 0 0).1 | exact (hKoff 0 0).2 | exact hKbr 0 0
    · rintro ⟨hg2, hIoff, hIbr⟩
      refine ⟨⟨hg2, fun i j => ?_, fun j₁ j₂ => ?_⟩, ⟨hg2, fun i j => ?_, fun j₁ j₂ => ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> first | exact ⟨hIbr 0 1, hIbr 1 0⟩ | exact hIoff 0 1 | exact hIoff 1 1
      · fin_cases j₁; fin_cases j₂; exact hIbr 1 1
      · fin_cases i <;> fin_cases j <;> first | exact hIoff 0 0 | exact hIoff 1 0 | exact ⟨hIbr 1 0, hIbr 0 1⟩
      · fin_cases j₁; fin_cases j₂; exact hIbr 0 0
  have hKJ_qs : IsQuasisimple ↥(K ⊓ J) :=
    isQuasisimple_of_mulEquiv ((MulEquiv.subgroupCongr hKJ).trans (blockEquiv σI)).symm
      (SL_isQuasisimple a2_F7.1 a2_F7.2)
  have hlayer_top : layer ↥(K ⊓ J) = ⊤ :=
    le_antisymm le_top (le_iSup₂_of_le (⊤ : Subgroup ↥(K ⊓ J))
      ⟨Subgroup.IsSubnormal.top, isQuasisimple_of_mulEquiv Subgroup.topEquiv.symm hKJ_qs⟩ le_rfl)
  have hIiso : Nonempty (↥(layer ↥(K ⊓ J)) ≃* Matrix.SpecialLinearGroup (Fin (4 - 2)) F7) :=
    ⟨(MulEquiv.subgroupCongr hlayer_top).trans
      (Subgroup.topEquiv.trans ((MulEquiv.subgroupCongr hKJ).trans (blockEquiv σI)))⟩
  have hI_map : (layer ↥(K ⊓ J)).map (K ⊓ J).subtype = I0 := by
    rw [hlayer_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hKJ]
  let T : Subgroup G0 :=
    { carrier := {g | g.2 = 1 ∧ (∀ i j : Fin 4, i ≠ j → g.1.1 i j = 0) ∧ g.1.1 1 1 = g.1.1 2 2}
      one_mem' := ⟨rfl, fun i j h => by simp [h], rfl⟩
      mul_mem' := by
        rintro a b ⟨ha2, had, ha12⟩ ⟨hb2, hbd, hb12⟩
        refine ⟨by simp [ha2, hb2], fun i j hij => ?_, ?_⟩
        · simp only [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ => by
            by_cases hki : i = k
            · subst hki; rw [hbd i j hij, mul_zero]
            · rw [had i k hki, zero_mul]
        · simp only [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
          rw [Finset.sum_eq_single 1 (fun k _ hk => by rw [had 1 k hk.symm, zero_mul])
            (fun h => absurd (Finset.mem_univ 1) h),
            Finset.sum_eq_single 2 (fun k _ hk => by rw [had 2 k hk.symm, zero_mul])
            (fun h => absurd (Finset.mem_univ 2) h), ha12, hb12]
      inv_mem' := by
        rintro a ⟨ha2, had, ha12⟩
        have hdiag : a.1.1 = Matrix.diagonal (fun i => a.1.1 i i) := by
          ext i j; simp only [Matrix.diagonal_apply]; split_ifs with h
          · exact h ▸ rfl
          · exact had i j h
        have hne : ∀ i : Fin 4, a.1.1 i i ≠ 0 := fun i hi =>
          Matrix.SpecialLinearGroup.row_ne_zero a.1 i (funext fun j => by
            rw [hdiag, Matrix.diagonal_apply]; split_ifs with h; exact h ▸ hi; rfl)
        have hinv : a⁻¹.1.1 = Matrix.diagonal (fun i => (a.1.1 i i)⁻¹) := by
          have hmul : a.1.1 * Matrix.diagonal (fun i => (a.1.1 i i)⁻¹) = 1 := by
            rw [hdiag, Matrix.diagonal_mul_diagonal]
            ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h
            · subst h; exact mul_inv_cancel₀ (hne i)
            · rfl
          have h1 : a⁻¹.1.1 * a.1.1 = 1 := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, ← Prod.fst_mul, inv_mul_cancel]; rfl
          calc a⁻¹.1.1 = a⁻¹.1.1 * (a.1.1 * Matrix.diagonal (fun i => (a.1.1 i i)⁻¹)) := by
                rw [hmul, Matrix.mul_one]
            _ = (a⁻¹.1.1 * a.1.1) * Matrix.diagonal (fun i => (a.1.1 i i)⁻¹) :=
                (Matrix.mul_assoc _ _ _).symm
            _ = Matrix.diagonal (fun i => (a.1.1 i i)⁻¹) := by rw [h1, Matrix.one_mul]
        refine ⟨by simp [ha2], fun i j hij => ?_, ?_⟩
        · rw [hinv, Matrix.diagonal_apply_ne _ hij]
        · rw [hinv, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ha12] }
  have hT_le : Subgroup.closure ({x0, y0} : Set G0) ≤ T := by
    rw [Subgroup.closure_le]
    rintro u (rfl | rfl)
    · exact ⟨rfl, fun i j hij => Matrix.diagonal_apply_ne _ hij, rfl⟩
    · exact ⟨rfl, fun i j hij => Matrix.diagonal_apply_ne _ hij, rfl⟩
  have h4 : ∀ u ∈ Subgroup.closure ({x0, y0} : Set G0),
      ∃ L : Subgroup ↥(Subgroup.centralizer ({u} : Set G0)),
        IsComponent L ∧
        (layer ↥(K ⊓ J)).map (K ⊓ J).subtype ≤
          L.map (Subgroup.centralizer ({u} : Set G0)).subtype := by
    intro u hu
    rcases hT_le hu with ⟨hu2, hud, hu12⟩
    let d : Fin 4 → F7 := fun i => u.1.1 i i
    have hudiag : u.1.1 = Matrix.diagonal d := by
      ext i j; simp only [Matrix.diagonal_apply, d]; split_ifs with h
      · exact h ▸ rfl
      · exact hud i j h
    have hd12 : d 2 = d 1 := hu12.symm
    rw [hI_map]
    by_cases h0 : d 0 = d 1 <;> by_cases h3 : d 3 = d 1
    · have hc := blockSub_component_of_diag σ4 hudiag hu2
        (fun i₁ i₂ => by
          have : ∀ i : Fin 4, d i = d 1 := fun i => by fin_cases i <;> simp [h0, hd12, h3]
          simp [σ4, this])
        (fun _ j => j.elim0)
      refine ⟨(blockSub σ4).subgroupOf _, hc.2, ?_⟩
      rw [Subgroup.map_subgroupOf_eq_of_le hc.1]
      intro g hg; rw [mem_blockSub_iff] at hg ⊢
      exact ⟨hg.1, fun _ j => j.elim0, fun j => j.elim0⟩
    · have hc := blockSub_component_of_diag σK hudiag hu2
        (fun i₁ i₂ => by fin_cases i₁ <;> fin_cases i₂ <;> simp [σK, h0, hd12])
        (fun i j => by fin_cases i <;> fin_cases j <;> simp [σK, h0, hd12, Ne.symm h3])
      refine ⟨K.subgroupOf _, hc.2, ?_⟩
      rw [Subgroup.map_subgroupOf_eq_of_le hc.1, ← hKJ]; exact inf_le_left
    · have hc := blockSub_component_of_diag σJ hudiag hu2
        (fun i₁ i₂ => by fin_cases i₁ <;> fin_cases i₂ <;> simp [σJ, h3, hd12])
        (fun i j => by fin_cases i <;> fin_cases j <;> simp [σJ, h3, hd12, Ne.symm h0])
      refine ⟨J.subgroupOf _, hc.2, ?_⟩
      rw [Subgroup.map_subgroupOf_eq_of_le hc.1, ← hKJ]; exact inf_le_right
    · have hc := blockSub_component_of_diag σI hudiag hu2
        (fun i₁ i₂ => by fin_cases i₁ <;> fin_cases i₂ <;> simp [σI, hd12])
        (fun i j => by fin_cases i <;> fin_cases j <;> simp [σI, hd12, Ne.symm h0, Ne.symm h3])
      refine ⟨I0.subgroupOf _, hc.2, ?_⟩
      rw [Subgroup.map_subgroupOf_eq_of_le hc.1]
  have hx1 : x0 ≠ 1 := fun h => absurd (by
    simpa [x0] using congrFun (congrFun (congrArg (fun z : G0 => z.1.1) h) 0) 0) (by decide)
  have hy1 : y0 ≠ 1 := fun h => absurd (by
    simpa [y0] using congrFun (congrFun (congrArg (fun z : G0 => z.1.1) h) 3) 3) (by decide)
  have hxy : x0 ≠ y0 := fun h => absurd (by
    simpa [x0, y0] using congrFun (congrFun (congrArg (fun z : G0 => z.1.1) h) 0) 0) (by decide)
  have hcontra := H G0 F7 7 4 (by norm_num) x0 y0 hx1 hy1 hxy K J
    hKx.1 hJy.1 hKx.2 hJy.2
    ⟨blockEquiv σK⟩ ⟨blockEquiv σJ⟩ hIiso
    (sylow7_cyclic_of_block3 σK) (sylow7_cyclic_of_block3 σJ) h4
  rcases hcontra with ⟨e⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp only [G0, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card] at hcard
  have hpos : 0 < Fintype.card (Matrix.SpecialLinearGroup (Fin 4) F7) := Fintype.card_pos
  omega
