import OMAStatements.S_mo_459186

namespace OMA.W48d

open Matrix OMA.S_mo_459186
open scoped commutatorElement

variable {L : Type*} [Field L]

noncomputable def dg {d : ℕ} (a b : Fin d) (s : L) : Fin d → L :=
  fun l => if l = a then s else if l = b then s⁻¹ else 1

lemma diag_transv {d : ℕ} {a b : Fin d} (hab : a ≠ b) {s : L} (hs : s ≠ 0) (μ c : L)
    (hc : μ * (s ^ 2 - 1) = c) :
    diagonal (dg a b s) * transvection a b μ = transvection a b (c + μ) * diagonal (dg a b s) := by
  ext p q
  simp only [diagonal_mul, mul_diagonal, transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, dg]
  by_cases hpq : p = q
  · subst hpq
    have : ¬ (a = p ∧ b = p) := fun h => hab (h.1.trans h.2.symm)
    simp [this]
  · by_cases hpa : p = a
    · by_cases hqb : q = b
      · subst hpa hqb
        simp only [hpq, if_false, and_self, if_true, zero_add, Ne.symm hab]
        rw [← hc]; field_simp; ring
      · subst hpa
        simp [hpq, Ne.symm hqb]
    · simp [hpq, hpa, Ne.symm hpa]

lemma diag_four {d : ℕ} {a b : Fin d} (hab : a ≠ b) {y : L} (hy : y ≠ 0) :
    transvection a b (y - 1) * (transvection b a 1 * (transvection a b (y⁻¹ - 1) *
      transvection b a (-y))) = diagonal (dg a b y) := by
  set Z := transvection b a (-y) with hZ
  set Y := transvection a b (y⁻¹ - 1) * Z with hY
  set X := transvection b a (1:L) * Y with hX
  have hZ1 : ∀ p q, Z p q = (if p = q then 1 else 0) + (if b = p ∧ a = q then -y else 0) := by
    intro p q; simp [hZ, transvection, Matrix.one_apply, Matrix.single_apply]
  have hYa : ∀ q, Y a q = Z a q + (y⁻¹ - 1) * Z b q := fun q => transvection_mul_apply_same _ _ _ _ _
  have hYo : ∀ p q, p ≠ a → Y p q = Z p q := fun p q hp => transvection_mul_apply_of_ne _ _ _ _ hp _ _
  have hXb : ∀ q, X b q = Y b q + 1 * Y a q := fun q => transvection_mul_apply_same _ _ _ _ _
  have hXo : ∀ p q, p ≠ b → X p q = Y p q := fun p q hp => transvection_mul_apply_of_ne _ _ _ _ hp _ _
  ext p q
  by_cases hpa : p = a
  · subst hpa
    rw [transvection_mul_apply_same, hXo _ _ hab, hXb, hYa, hYo _ _ (Ne.symm hab), hZ1, hZ1]
    simp only [diagonal_apply, dg, if_true, Ne.symm hab, false_and, if_false, true_and]
    by_cases hq : p = q
    · subst hq; simp [hab, Ne.symm hab]; field_simp; ring
    · by_cases hqb : q = b
      · subst hqb; simp [hab, Ne.symm hab]; field_simp; ring
      · simp [hq, hqb, Ne.symm hq, Ne.symm hqb]
  · by_cases hpb : p = b
    · subst hpb
      rw [transvection_mul_apply_of_ne _ _ _ _ hpa, hXb, hYa, hYo _ _ hpa, hZ1, hZ1]
      simp only [diagonal_apply, dg, if_true, hpa, false_and, if_false, true_and]
      by_cases hq : p = q
      · subst hq; simp [hab, hpa]
      · by_cases hqa : q = a
        · subst hqa; simp [hpa, Ne.symm hpa]; field_simp; ring
        · simp [hq, hqa, Ne.symm hq, Ne.symm hqa, hpa]
    · rw [transvection_mul_apply_of_ne _ _ _ _ hpa, hXo _ _ hpb, hYo _ _ hpa, hZ1]
      simp [diagonal_apply, dg, hpa, hpb, Ne.symm hpb]


noncomputable def tSL {d : ℕ} (a b : Fin d) (hab : a ≠ b) (c : L) : Matrix.SpecialLinearGroup (Fin d) L :=
  ⟨transvection a b c, det_transvection_of_ne a b hab c⟩

lemma dg_prod {d : ℕ} {a b : Fin d} (hab : a ≠ b) {s : L} (hs : s ≠ 0) :
    ∏ l, dg a b s l = 1 := by
  rw [Finset.prod_eq_mul a b hab]
  · simp [dg, Ne.symm hab, hs]
  · intro c _ hc; simp [dg, hc.1, hc.2]
  · intro h; exact absurd (Finset.mem_univ a) h
  · intro h; exact absurd (Finset.mem_univ b) h

noncomputable def dSL {d : ℕ} (a b : Fin d) (hab : a ≠ b) (s : L) (hs : s ≠ 0) :
    Matrix.SpecialLinearGroup (Fin d) L :=
  ⟨diagonal (dg a b s), by rw [det_diagonal, dg_prod hab hs]⟩

lemma comm_tr {d : ℕ} {a b : Fin d} (hab : a ≠ b) {s : L} (hs : s ≠ 0) (μ c : L)
    (hc : μ * (s ^ 2 - 1) = c) :
    ⁅dSL a b hab s hs, tSL a b hab μ⁆ = tSL a b hab c := by
  have h1 : dSL a b hab s hs * tSL a b hab μ =
      tSL a b hab c * tSL a b hab μ * dSL a b hab s hs := by
    apply Subtype.ext
    show diagonal (dg a b s) * transvection a b μ =
      transvection a b c * transvection a b μ * diagonal (dg a b s)
    rw [transvection_mul_transvection_same a b hab]
    exact diag_transv hab hs μ c hc
  rw [commutatorElement_def, h1]
  group

lemma exists_s [Infinite L] : ∃ s : L, s ≠ 0 ∧ s ^ 2 ≠ 1 := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset L)
  refine ⟨s, fun h => hs (by simp [h]), fun h => hs ?_⟩
  have : (s - 1) * (s + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · simp [sub_eq_zero.mp h]
  · simp [eq_neg_of_add_eq_zero_left h]

lemma bs_mem_C {r d : ℕ} (M : Fin (r + 1) → Matrix.SpecialLinearGroup (Fin d) L) :
    blockSpecial L r d M ∈ Subgroup.centralizer (scalarTorus L r d) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro g ⟨t, -, ht⟩
  apply Subtype.ext
  show g.val * blockDiagonal (fun i => (M i).val) = blockDiagonal (fun i => (M i).val) * g.val
  rw [ht]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [diagonal_mul, mul_diagonal, blockDiagonal_apply]
  split_ifs with h
  · subst h; ring
  · simp

lemma C_bd [Infinite L] {r d : ℕ} {g : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L}
    (hg : g ∈ Subgroup.centralizer (scalarTorus L r d)) (a b : Fin d) {i j : Fin (r + 1)}
    (hij : i ≠ j) : (g : Matrix _ _ L) (a, i) (b, j) = 0 := by
  obtain ⟨s, hs0, hs2⟩ := exists_s (L := L)
  set t : Fin (r + 1) → L := dg i j s with ht
  have htp : ∏ l, t l = 1 := dg_prod hij hs0
  have hdet : det (diagonal (fun p : Fin d × Fin (r + 1) => t p.2)) = 1 := by
    rw [det_diagonal, Fintype.prod_prod_type]
    simp [htp]
  set x : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L := ⟨_, hdet⟩
  have hx : x ∈ scalarTorus L r d := ⟨t, htp, rfl⟩
  have hc := (Subgroup.mem_centralizer_iff.mp hg) x hx
  have := congrArg (fun m : Matrix.SpecialLinearGroup _ L => (m : Matrix _ _ L) (a, i) (b, j)) hc
  have h3 : (diagonal (fun p : Fin d × Fin (r + 1) => t p.2) * g.val) (a, i) (b, j) =
      (g.val * diagonal (fun p : Fin d × Fin (r + 1) => t p.2)) (a, i) (b, j) := this
  rw [diagonal_mul, mul_diagonal] at h3
  simp only [ht, dg, if_true, Ne.symm hij, if_false] at h3
  have hne : s - s⁻¹ ≠ 0 := by
    intro h
    apply hs2
    have : s = s⁻¹ := sub_eq_zero.mp h
    field_simp at this
    linear_combination this
  have h2 : (s - s⁻¹) * (g : Matrix _ _ L) (a, i) (b, j) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hne
  · exact h


noncomputable def phiH (r d : ℕ) (i : Fin (r + 1)) :
    Matrix.SpecialLinearGroup (Fin d) L →* Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L :=
  (blockSpecial L r d).comp
    (MonoidHom.mulSingle (fun _ : Fin (r + 1) => Matrix.SpecialLinearGroup (Fin d) L) i)

noncomputable def HH (r d : ℕ) (i : Fin (r + 1)) : Subgroup (Matrix.SpecialLinearGroup (Fin d) L) :=
  (⁅Subgroup.centralizer (scalarTorus L r d), Subgroup.centralizer (scalarTorus L r d)⁆).comap
    (phiH r d i)

lemma transv_in [Infinite L] (r : ℕ) {d : ℕ} (i : Fin (r + 1)) {a b : Fin d} (hab : a ≠ b)
    (c : L) : tSL a b hab c ∈ HH r d i := by
  obtain ⟨s, hs0, hs2⟩ := exists_s (L := L)
  have hs21 : s ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hs2
  rw [← comm_tr hab hs0 (c / (s ^ 2 - 1)) c (by field_simp), HH, Subgroup.mem_comap,
    map_commutatorElement]
  exact Subgroup.commutator_mem_commutator (bs_mem_C _) (bs_mem_C _)

lemma diag2_in [Infinite L] (r : ℕ) {d : ℕ} (i : Fin (r + 1)) {a b : Fin d} (hab : a ≠ b)
    {y : L} (hy : y ≠ 0) : dSL a b hab y hy ∈ HH r d i := by
  have : dSL a b hab y hy = tSL a b hab (y - 1) * (tSL b a (Ne.symm hab) 1 *
      (tSL a b hab (y⁻¹ - 1) * tSL b a (Ne.symm hab) (-y))) := by
    apply Subtype.ext
    exact (diag_four hab hy).symm
  rw [this]
  exact mul_mem (transv_in r i _ _) (mul_mem (transv_in r i _ _)
    (mul_mem (transv_in r i _ _) (transv_in r i _ _)))

lemma diag_in [Infinite L] (r : ℕ) {d : ℕ} (hd : 0 < d) (i : Fin (r + 1)) (D : Fin d → L)
    (hD : ∏ l, D l = 1) :
    (⟨diagonal D, by rw [det_diagonal, hD]⟩ : Matrix.SpecialLinearGroup (Fin d) L) ∈ HH r d i := by
  classical
  set a0 : Fin d := ⟨0, hd⟩
  have hD0 : ∀ l, D l ≠ 0 := fun l h => by
    have := Finset.prod_eq_zero (Finset.mem_univ l) h
    rw [hD] at this; exact one_ne_zero this
  have claim : ∀ s : Finset (Fin d), ∀ E : Fin d → L, (∀ l, E l ≠ 0) → (∀ l, l ∉ s → E l = 1) →
      ∃ h ∈ HH r d i, ∃ c : L, h.val = diagonal (Function.update E a0 c) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro E _ hE
      refine ⟨1, Subgroup.one_mem _, 1, ?_⟩
      have : Function.update E a0 1 = 1 := by
        funext l
        by_cases hl : l = a0
        · subst hl; simp
        · simp [hl, hE l (Finset.notMem_empty l)]
      rw [this]; exact (diagonal_one).symm
    | insert a s ha ih =>
      intro E hE0 hE
      have hE' : ∀ l, l ∉ s → Function.update E a 1 l = 1 := by
        intro l hl
        by_cases hla : l = a
        · subst hla; simp
        · rw [Function.update_of_ne hla]; exact hE l (by simp [hla, hl])
      have hE0' : ∀ l, Function.update E a 1 l ≠ 0 := by
        intro l
        by_cases hla : l = a
        · subst hla; simp
        · rw [Function.update_of_ne hla]; exact hE0 l
      obtain ⟨h', hh', c', hc'⟩ := ih _ hE0' hE'
      by_cases haa : a = a0
      · refine ⟨h', hh', c', ?_⟩
        rw [hc']; congr 1; subst haa; simp [Function.update_idem]
      · refine ⟨h' * dSL a a0 haa (E a) (hE0 a), Subgroup.mul_mem _ hh' (diag2_in r i haa _),
          c' * (E a)⁻¹, ?_⟩
        show h'.val * diagonal (dg a a0 (E a)) = _
        rw [hc', diagonal_mul_diagonal]
        congr 1
        funext l
        by_cases hl0 : l = a0
        · subst hl0; simp [dg, haa, Ne.symm haa]
        · by_cases hla : l = a
          · subst hla; simp [dg, hl0]
          · simp [dg, hl0, hla]
  obtain ⟨h, hh, c, hc⟩ := claim Finset.univ D hD0 (fun l hl => absurd (Finset.mem_univ l) hl)
  have hdet : ∏ l, Function.update D a0 c l = 1 := by
    have := h.2; rw [hc, det_diagonal] at this; exact this
  rw [Finset.prod_update_of_mem (Finset.mem_univ a0), Finset.sdiff_singleton_eq_erase] at hdet
  have hD' := hD
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a0)] at hD'
  have hP : ∏ l ∈ Finset.univ.erase a0, D l ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun l _ => hD0 l)
  have hc0 : c = D a0 := mul_right_cancel₀ hP (hdet.trans hD'.symm)
  have : (⟨diagonal D, by rw [det_diagonal, hD]⟩ : Matrix.SpecialLinearGroup (Fin d) L) = h := by
    apply Subtype.ext
    rw [hc, hc0, Function.update_eq_self]
  rw [this]; exact hh

lemma all_in [Infinite L] (r : ℕ) {d : ℕ} (hd : 0 < d) (i : Fin (r + 1))
    (M : Matrix.SpecialLinearGroup (Fin d) L) : M ∈ HH r d i := by
  classical
  obtain ⟨Ls, Ls', D, hM⟩ :=
    Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec (M : Matrix (Fin d) (Fin d) L)
  have hT : ∀ t : TransvectionStruct (Fin d) L,
      (⟨t.toMatrix, t.det⟩ : Matrix.SpecialLinearGroup (Fin d) L) ∈ HH r d i :=
    fun t => transv_in r i t.hij t.c
  have hlist : ∀ l : List (TransvectionStruct (Fin d) L), ∃ g ∈ HH r d i,
      g.val = (l.map TransvectionStruct.toMatrix).prod := by
    intro l
    induction l with
    | nil => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | cons t l ih =>
      obtain ⟨g, hg, hgv⟩ := ih
      refine ⟨⟨t.toMatrix, t.det⟩ * g, Subgroup.mul_mem _ (hT t) hg, ?_⟩
      show t.toMatrix * g.val = _
      rw [hgv]; simp
  obtain ⟨g1, hg1, hv1⟩ := hlist Ls
  obtain ⟨g2, hg2, hv2⟩ := hlist Ls'
  have hdetD : ∏ l, D l = 1 := by
    have := M.2
    rw [hM, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, det_diagonal] at this
    simpa using this
  have hdi := diag_in r hd i D hdetD
  have hMeq : M = g1 * ⟨diagonal D, by rw [det_diagonal, hdetD]⟩ * g2 := by
    apply Subtype.ext
    show M.val = g1.val * diagonal D * g2.val
    rw [hv1, hv2]; exact hM
  rw [hMeq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hg1 hdi) hg2

lemma all_bs [Infinite L] {r d : ℕ} (hd : 0 < d) (N : Fin (r + 1) → Matrix.SpecialLinearGroup (Fin d) L) :
    blockSpecial L r d N ∈
      ⁅Subgroup.centralizer (scalarTorus L r d), Subgroup.centralizer (scalarTorus L r d)⁆ := by
  have : N ∈ (⁅Subgroup.centralizer (scalarTorus L r d),
      Subgroup.centralizer (scalarTorus L r d)⁆).comap (blockSpecial L r d) := by
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    exact all_in r hd i (N i)
  exact this

lemma bd_eq [Infinite L] {r d : ℕ} {g : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L}
    (hg : g ∈ Subgroup.centralizer (scalarTorus L r d)) :
    g.val = blockDiagonal (blockDiag g.val) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [blockDiagonal_apply]
  split_ifs with h
  · simp only at h; subst h; rfl
  · exact C_bd hg a b h

lemma comm_sub [Infinite L] {r d : ℕ} {g h : Matrix.SpecialLinearGroup (Fin d × Fin (r + 1)) L}
    (hg : g ∈ Subgroup.centralizer (scalarTorus L r d))
    (hh : h ∈ Subgroup.centralizer (scalarTorus L r d)) :
    ⁅g, h⁆ ∈ (blockSpecial L r d).range := by
  have hg' : g⁻¹ ∈ Subgroup.centralizer (scalarTorus L r d) := inv_mem hg
  have hh' : h⁻¹ ∈ Subgroup.centralizer (scalarTorus L r d) := inv_mem hh
  have eg := bd_eq hg
  have eh := bd_eq hh
  have eg' := bd_eq hg'
  have eh' := bd_eq hh'
  set G := blockDiag g.val
  set H := blockDiag h.val
  set G' := blockDiag (g⁻¹).val
  set H' := blockDiag (h⁻¹).val
  have hGG : ∀ i, G i * G' i = 1 := by
    have h1 : g.val * (g⁻¹).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel g)
    rw [eg, eg', ← blockDiagonal_mul, ← blockDiagonal_one] at h1
    intro i; exact congrFun (blockDiagonal_injective h1) i
  have hHH : ∀ i, H i * H' i = 1 := by
    have h1 : h.val * (h⁻¹).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel h)
    rw [eh, eh', ← blockDiagonal_mul, ← blockDiagonal_one] at h1
    intro i; exact congrFun (blockDiagonal_injective h1) i
  have hdet : ∀ i, det (G i * H i * G' i * H' i) = 1 := by
    intro i
    have e1 := congrArg det (hGG i)
    have e2 := congrArg det (hHH i)
    rw [det_mul, det_one] at e1 e2
    rw [det_mul, det_mul, det_mul]
    linear_combination (det (H i) * det (H' i)) * e1 + e2
  refine ⟨fun i => ⟨G i * H i * G' i * H' i, hdet i⟩, ?_⟩
  apply Subtype.ext
  show blockDiagonal (fun i => G i * H i * G' i * H' i) = g.val * h.val * (g⁻¹).val * (h⁻¹).val
  rw [eg, eh, eg', eh', ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_mul]


open scoped TensorProduct

noncomputable def liftU {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k))
    (M : Matrix.SpecialLinearGroup (Fin d) (AlgebraicClosure k)) : (normOnUnits splitting).ker :=
  ⟨⟨splitting.symm M.val, splitting.symm (M⁻¹).val, by
      have h1 : M.val * (M⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel M)
      rw [← map_mul, h1, map_one], by
      have h1 : (M⁻¹).val * M.val = 1 := congrArg Subtype.val (inv_mul_cancel M)
      rw [← map_mul, h1, map_one]⟩, by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    show (splitting (splitting.symm M.val)).det = 1
    rw [AlgEquiv.apply_symm_apply]
    exact M.2⟩

lemma normOne_liftU {k D : Type*} [Field k] [DivisionRing D] [Algebra k D] {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k))
    (M : Matrix.SpecialLinearGroup (Fin d) (AlgebraicClosure k)) :
    normOneToBlock splitting (liftU splitting M) = M := by
  apply Subtype.ext
  show splitting (splitting.symm M.val) = M.val
  exact splitting.apply_symm_apply _

end OMA.W48d

theorem OMA.solution : type_of% @OMA.S_mo_459186.main := by
  intro k D _ _ _ _ _ r d hd _ splitting C
  have hrange : (OMA.S_mo_459186.normOneBlocks (r := r) splitting).range =
      (OMA.S_mo_459186.blockSpecial (AlgebraicClosure k) r d).range := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨B, rfl⟩
      refine ⟨fun i => OMA.W48d.liftU splitting (B i), ?_⟩
      show OMA.S_mo_459186.blockSpecial _ r d
        (fun i => OMA.S_mo_459186.normOneToBlock splitting (OMA.W48d.liftU splitting (B i))) = _
      simp only [OMA.W48d.normOne_liftU]
  refine ⟨?_, ?_⟩
  · rw [hrange]
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      intro g hg h hh
      exact OMA.W48d.comm_sub hg hh
    · rintro _ ⟨N, rfl⟩
      exact OMA.W48d.all_bs hd N
  · intro x y hxy
    have h1 : Matrix.blockDiagonal
        (fun i => (OMA.S_mo_459186.normOneToBlock splitting (x i)).val) =
        Matrix.blockDiagonal (fun i => (OMA.S_mo_459186.normOneToBlock splitting (y i)).val) :=
      congrArg Subtype.val hxy
    have h2 := Matrix.blockDiagonal_injective h1
    funext i
    have h3 := congrFun h2 i
    apply Subtype.ext
    apply Units.ext
    exact splitting.injective h3
