import OMAStatements.S_mo_322251

open OMA.S_mo_322251
open Module

namespace OMA.Aux322251

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

lemma bsymm {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (x y : V) : B x y = B y x := by
  simpa using hs.eq x y

def TI (B : LinearMap.BilinForm F V) (U : Submodule F V) : Prop := ∀ u ∈ U, ∀ v ∈ U, B u v = 0

lemma ti_finrank_le [Module.Finite F V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) (U : Submodule F V)
    (hU : TI B U) : 2 * finrank F U ≤ finrank F V := by
  have hle : U ≤ B.orthogonal U := by
    intro u hu v hv
    exact hU v hv u hu
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB U
  have h3 := Submodule.finrank_le U
  omega

noncomputable def disc [Module.Finite F V] (B : LinearMap.BilinForm F V) : F :=
  (LinearMap.BilinForm.toMatrix (Module.finBasis F V) B).det

lemma disc_class [Module.Finite F V] (B : LinearMap.BilinForm F V) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι F V) :
    ∃ t : F, t ≠ 0 ∧ (LinearMap.BilinForm.toMatrix b B).det = t ^ 2 * disc B := by
  have hcard : Fintype.card ι = finrank F V := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank F V) := Fintype.equivFinOfCardEq hcard
  let b' := b.reindex e
  let b0 := Module.finBasis F V
  have h1 : LinearMap.BilinForm.toMatrix b' B
      = (LinearMap.BilinForm.toMatrix b B).submatrix e.symm e.symm := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, b', Basis.reindex_apply]
  have h2 := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := b0) b' B
  have hu : IsUnit (b0.det b') := b0.isUnit_det b'
  rw [Basis.det_apply] at hu
  refine ⟨(b0.toMatrix b').det, hu.ne_zero, ?_⟩
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1,
    Matrix.det_submatrix_equiv_self] at h3
  rw [← h3]
  unfold disc
  ring

lemma exists_hyp [Module.Finite F V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) (hs : B.IsSymm)
    (h2 : (2 : F) ≠ 0) {v : V} (hv : v ≠ 0) (hvv : B v v = 0) :
    ∃ w : V, B v w = 1 ∧ B w w = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, B v z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv (hB.1 v hcon)
  refine ⟨(B v z)⁻¹ • z - ((B v z)⁻¹ ^ 2 * B z z / 2) • v, ?_, ?_⟩
  · simp [hvv, hz]
  · have hzv : B z v = B v z := bsymm hs z v
    simp [map_sub, map_smul, hvv, hzv]
    field_simp
    ring


lemma restrict_apply' (B : LinearMap.BilinForm F V) (X : Submodule F V) (x y : X) :
    B.restrict X x y = B x y := rfl

abbrev Hsp (v w : V) : Submodule F V := Submodule.span F (Set.range ![v, w])

lemma mem_Hsp {v w x : V} : x ∈ Hsp (F := F) v w ↔ ∃ a b : F, x = a • v + b • w := by
  unfold Hsp
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Fin.sum_univ_two]
    simp
  · rintro ⟨a, b, rfl⟩
    refine ⟨![a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp

lemma hyp_li {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v w : V} (hvv : B v v = 0)
    (hww : B w w = 0) (hvw : B v w = 1) : LinearIndependent F ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hwv : B w v = 1 := by rw [bsymm hs]; exact hvw
  have h1 := congrArg (B v) hab
  have h2 := congrArg (B w) hab
  simp [map_add, map_smul, hvv, hvw, hww, hwv] at h1 h2
  exact ⟨h2, h1⟩

lemma hyp_gram {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v w : V} (hvv : B v v = 0)
    (hww : B w w = 0) (hvw : B v w = 1) :
    LinearMap.BilinForm.toMatrix (Basis.span (hyp_li hs hvv hww hvw))
      (B.restrict (Hsp (F := F) v w)) = !![0, 1; 1, 0] := by
  have hwv : B w v = 1 := by rw [bsymm hs]; exact hvw
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Basis.span_apply, hvv, hww, hvw, hwv]

lemma hyp_nondeg {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v w : V} (hvv : B v v = 0)
    (hww : B w w = 0) (hvw : B v w = 1) :
    (B.restrict (Hsp (F := F) v w)).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_of_det_ne_zero (B.restrict _) (Basis.span (hyp_li hs hvv hww hvw)) ?_
  rw [hyp_gram hs hvv hww hvw]
  simp [Matrix.det_fin_two]

lemma hyp_split [Module.Finite F V] {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate)
    (hs : B.IsSymm) {v w : V} (hvv : B v v = 0) (hww : B w w = 0) (hvw : B v w = 1) :
    ∃ W : Submodule F V, (∀ x, x ∈ W ↔ (B v x = 0 ∧ B w x = 0)) ∧
      (B.restrict W).Nondegenerate ∧ finrank F W + 2 = finrank F V ∧
      ∃ s : F, s ≠ 0 ∧ disc B = -(s ^ 2) * disc (B.restrict W) := by
  have hli := hyp_li hs hvv hww hvw
  have hc : IsCompl (Hsp (F := F) v w) (B.orthogonal (Hsp (F := F) v w)) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hs.isRefl
      (hyp_nondeg hs hvv hww hvw)
  set H := Hsp (F := F) v w with hH
  set W := B.orthogonal H with hW
  have hmem : ∀ x, x ∈ W ↔ (B v x = 0 ∧ B w x = 0) := by
    intro x
    rw [hW, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h
      exact ⟨h v (mem_Hsp.2 ⟨1, 0, by simp⟩), h w (mem_Hsp.2 ⟨0, 1, by simp⟩)⟩
    · rintro ⟨h1, h2⟩ n hn
      obtain ⟨a, b, rfl⟩ := mem_Hsp.1 hn
      simp [map_add, map_smul, h1, h2]
  have hWW : B.orthogonal W = H := LinearMap.BilinForm.orthogonal_orthogonal hB hs.isRefl H
  have hWnd : (B.restrict W).Nondegenerate := by
    apply LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hs.isRefl
    rw [hWW]
    exact hc.symm.disjoint
  have hdimH : finrank F H = 2 := by
    rw [hH, Hsp, finrank_span_eq_card hli]
    simp
  refine ⟨W, hmem, hWnd, ?_, ?_⟩
  · have := Submodule.finrank_add_eq_of_isCompl hc
    omega
  · have hbH := Basis.span hli
    let bH := Basis.span hli
    let bW := Module.finBasis F W
    let c : Basis (Fin 2 ⊕ Fin (finrank F W)) F V :=
      (bH.prod bW).map (Submodule.prodEquivOfIsCompl H W hc)
    have hc_inl : ∀ i, c (Sum.inl i) = (bH i : V) := by
      intro i
      have h := Basis.map_apply (bH.prod bW) (Submodule.prodEquivOfIsCompl H W hc) (Sum.inl i)
      rw [show c (Sum.inl i) = _ from h]
      simp only [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      change ((bH i : H) : V) + ((0 : W) : V) = (bH i : V)
      simp
    have hc_inr : ∀ j, c (Sum.inr j) = (bW j : V) := by
      intro j
      have h := Basis.map_apply (bH.prod bW) (Submodule.prodEquivOfIsCompl H W hc) (Sum.inr j)
      rw [show c (Sum.inr j) = _ from h]
      simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      change ((0 : H) : V) + ((bW j : W) : V) = (bW j : V)
      simp
    have horth : ∀ i j, B (bH i : V) (bW j : V) = 0 := by
      intro i j
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 (bW j).2) (bH i) (bH i).2
    have hmat : LinearMap.BilinForm.toMatrix c B = Matrix.fromBlocks
        (LinearMap.BilinForm.toMatrix bH (B.restrict H)) 0 0
        (LinearMap.BilinForm.toMatrix bW (B.restrict W)) := by
      ext (i | i) (j | j)
      · simp only [Matrix.fromBlocks_apply₁₁]
        simp only [LinearMap.BilinForm.toMatrix_apply, hc_inl, restrict_apply']
      · simp only [Matrix.fromBlocks_apply₁₂, LinearMap.BilinForm.toMatrix_apply, hc_inl, hc_inr,
          horth]
        rfl
      · simp only [Matrix.fromBlocks_apply₂₁, LinearMap.BilinForm.toMatrix_apply, hc_inl, hc_inr]
        rw [bsymm hs, horth]
        rfl
      · simp only [Matrix.fromBlocks_apply₂₂]
        simp only [LinearMap.BilinForm.toMatrix_apply, hc_inr, restrict_apply']
    obtain ⟨t, ht, hdet⟩ := disc_class B c
    have hdet0 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) F).det = -1 := by
      simp [Matrix.det_fin_two]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, hyp_gram hs hvv hww hvw, hdet0] at hdet
    refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
    have hdet' : (-1 : F) * disc (B.restrict W) = t ^ 2 * disc B := hdet
    field_simp
    linear_combination (-1 : F) * hdet'


lemma ortho_basis_fin [Module.Finite F V] {B : LinearMap.BilinForm F V} (hs : B.IsSymm)
    (h2 : (2 : F) ≠ 0) (n : ℕ) (hn : finrank F V = n) :
    ∃ b : Basis (Fin n) F V, B.IsOrthoᵢ b := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  subst hn
  exact LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.1 hs)

lemma diag_ne_zero {B : LinearMap.BilinForm F V} (hB : B.Nondegenerate) {ι : Type}
    (b : Basis ι F V) (hb : B.IsOrthoᵢ b) (i : ι) : B (b i) (b i) ≠ 0 := by
  have := hb.not_isOrtho_basis_self_of_separatingLeft hB.1 i
  exact fun h => this h

lemma exists_iso3 [Fintype F] [Module.Finite F V] {B : LinearMap.BilinForm F V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) (hchar : ringChar F ≠ 2)
    (h3 : 3 ≤ finrank F V) : ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  obtain ⟨b, hb⟩ := ortho_basis_fin hs h2 (finrank F V) rfl
  have hb' := LinearMap.isOrthoᵢ_def.1 hb
  let i0 : Fin (finrank F V) := ⟨0, by omega⟩
  let i1 : Fin (finrank F V) := ⟨1, by omega⟩
  let i2 : Fin (finrank F V) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hd0 := diag_ne_zero hB b hb i0
  have hd1 := diag_ne_zero hB b hb i1
  have hd2 := diag_ne_zero hB b hb i2
  open Polynomial in
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := C (B (b i0) (b i0)) * X ^ 2 + C 0 * X + C 0)
    (g := C (B (b i1) (b i1)) * X ^ 2 + C 0 * X + C (B (b i2) (b i2)))
    (Polynomial.degree_quadratic hd0) (Polynomial.degree_quadratic hd1) hodd
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at hxy
  refine ⟨x • b i0 + y • b i1 + b i2, ?_, ?_⟩
  · intro hv
    have h := congrArg (B (b i2)) hv
    simp [map_add, map_smul, hb' i2 i0 h02.symm, hb' i2 i1 h12.symm] at h
    exact hd2 h
  · simp [map_add, map_smul, hb' i0 i1 h01, hb' i0 i2 h02, hb' i1 i0 h01.symm, hb' i1 i2 h12,
      hb' i2 i0 h02.symm, hb' i2 i1 h12.symm]
    linear_combination hxy

lemma exists_iso2 [Module.Finite F V] {B : LinearMap.BilinForm F V}
    (hB : B.Nondegenerate) (hs : B.IsSymm) (h2 : (2 : F) ≠ 0) (hdim : finrank F V = 2)
    (hsq : IsSquare (-disc B)) : ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
  obtain ⟨b, hb⟩ := ortho_basis_fin hs h2 2 hdim
  have hb' := LinearMap.isOrthoᵢ_def.1 hb
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hd0 := diag_ne_zero hB b hb 0
  have hd1 := diag_ne_zero hB b hb 1
  obtain ⟨t, ht, hdet⟩ := disc_class B b
  have hm : LinearMap.BilinForm.toMatrix b B = Matrix.diagonal ![B (b 0) (b 0), B (b 1) (b 1)] := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [hb' 0 1 h01, hb' 1 0 h01.symm]
  rw [hm, Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  obtain ⟨r, hr⟩ := hsq
  refine ⟨(t * r) • b 0 + B (b 0) (b 0) • b 1, ?_, ?_⟩
  · intro hv
    have h := congrArg (B (b 1)) hv
    simp [map_add, map_smul, hb' 1 0 h01.symm] at h
    rcases h with h | h
    · exact hd0 h
    · exact hd1 h
  · simp [map_add, map_smul, hb' 0 1 h01, hb' 1 0 h01.symm]
    have : (t * r) ^ 2 = -(B (b 0) (b 0) * B (b 1) (b 1)) := by
      rw [mul_pow, hdet]
      have : r ^ 2 = -disc B := by rw [sq]; exact hr.symm
      rw [this]; ring
    linear_combination (B (b 0) (b 0)) * this


lemma finrank_sup_single [Module.Finite F V] (X : Submodule F V) {v : V} (hv : v ∉ X) :
    finrank F ↥(X ⊔ Submodule.span F {v}) = finrank F X + 1 := by
  have hv0 : v ≠ 0 := fun h => hv (h ▸ X.zero_mem)
  have hdis : X ⊓ Submodule.span F {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx2
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [hc] using X.smul_mem c⁻¹ hx1) hv
  have h := Submodule.finrank_sup_add_finrank_inf_eq X (Submodule.span F {v})
  rw [hdis, finrank_bot, finrank_span_singleton hv0] at h
  omega

lemma sq_transfer {s D : F} (hs : s ≠ 0) (k : ℕ) {E : F} (hE : E = -(s ^ 2) * D) :
    IsSquare ((-1 : F) ^ (k + 1) * E) ↔ IsSquare ((-1 : F) ^ k * D) := by
  have : (-1 : F) ^ (k + 1) * E = s ^ 2 * ((-1 : F) ^ k * D) := by
    rw [hE]; ring
  rw [this]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / s, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, hr⟩
    exact ⟨s * r, by rw [hr]; ring⟩

lemma extend_ti [Module.Finite F V] {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v : V}
    (hvv : B v v = 0) (W : Submodule F V) (hv : ∀ x ∈ W, B v x = 0) (hvW : v ∉ W)
    (U'' : Submodule F W) (hU : TI (B.restrict W) U'') :
    ∃ U : Submodule F V, TI B U ∧ finrank F U = finrank F U'' + 1 := by
  refine ⟨U''.map W.subtype ⊔ Submodule.span F {v}, ?_, ?_⟩
  · have key : ∀ x ∈ U''.map W.subtype, B v x = 0 ∧ B x v = 0 := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := hx
      exact ⟨hv _ y.2, by rw [bsymm hs]; exact hv _ y.2⟩
    intro u hu u' hu'
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a', ha', c', hc', rfl⟩ := Submodule.mem_sup.1 hu'
    obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨p', rfl⟩ := Submodule.mem_span_singleton.1 hc'
    obtain ⟨y, hy, rfl⟩ := ha
    obtain ⟨y', hy', rfl⟩ := ha'
    have h1 : B (W.subtype y) (W.subtype y') = 0 := hU y hy y' hy'
    have h2 := (key (W.subtype y) ⟨y, hy, rfl⟩)
    have h3 := (key (W.subtype y') ⟨y', hy', rfl⟩)
    have e : B (W.subtype y + p • v) (W.subtype y' + p' • v) = B (W.subtype y) (W.subtype y')
        + p' * B (W.subtype y) v + p * B v (W.subtype y') + p * p' * B v v := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e, h1, h2.2, h3.1, hvv]
    simp
  · have hX : v ∉ U''.map W.subtype := fun h => hvW (by
      obtain ⟨y, _, rfl⟩ := h
      exact y.2)
    rw [finrank_sup_single _ hX, Submodule.finrank_map_subtype_eq]

lemma restrict_ti [Module.Finite F V] {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v w : V}
    (hvv : B v v = 0) (hvw : B v w = 1) (W : Submodule F V)
    (hW : ∀ x, x ∈ W ↔ (B v x = 0 ∧ B w x = 0)) (U : Submodule F V) (hU : TI B U)
    (hvU : v ∈ U) :
    ∃ U'' : Submodule F W, TI (B.restrict W) U'' ∧ finrank F U'' + 1 = finrank F U := by
  refine ⟨U.comap W.subtype, ?_, ?_⟩
  · intro u hu u' hu'
    exact hU _ hu _ hu'
  · have hmap : (U.comap W.subtype).map W.subtype = W ⊓ U := Submodule.map_comap_subtype W U
    have hvW : v ∉ W ⊓ U := by
      intro h
      have := ((hW v).1 h.1).1
      rw [hvv] at this
      have h2 := ((hW v).1 h.1).2
      rw [bsymm hs, hvw] at h2
      exact one_ne_zero h2
    have hsup : (W ⊓ U) ⊔ Submodule.span F {v} = U := by
      apply le_antisymm
      · apply sup_le inf_le_right
        rw [Submodule.span_singleton_le_iff_mem]
        exact hvU
      · intro u hu
        have hwv : B w v = 1 := by rw [bsymm hs]; exact hvw
        have hmem : u - B u w • v ∈ W ⊓ U := by
          refine ⟨(hW _).2 ⟨?_, ?_⟩, U.sub_mem hu (U.smul_mem _ hvU)⟩
          · simp [map_sub, map_smul, hvv, hU v hvU u hu]
          · simp [map_sub, map_smul, bsymm hs w u, hwv]
        have : u = (u - B u w • v) + B u w • v := by abel
        rw [this]
        exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    have := finrank_sup_single (W ⊓ U) hvW
    rw [hsup] at this
    rw [← Submodule.finrank_map_subtype_eq, hmap]
    omega


lemma symm_restrict {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (W : Submodule F V) :
    (B.restrict W).IsSymm := ⟨fun x y => bsymm hs x y⟩

lemma hyp_not_mem {B : LinearMap.BilinForm F V} (hs : B.IsSymm) {v w : V} (hvw : B v w = 1)
    (W : Submodule F V) (hmem : ∀ x, x ∈ W ↔ (B v x = 0 ∧ B w x = 0)) : v ∉ W := by
  intro h
  have h2 := ((hmem v).1 h).2
  rw [bsymm hs, hvw] at h2
  exact one_ne_zero h2

theorem exists_lagrangian [Fintype F] (hchar : ringChar F ≠ 2) (k : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] (B : LinearMap.BilinForm F V),
      B.Nondegenerate → B.IsSymm → finrank F V = 2 * k → IsSquare ((-1 : F) ^ k * disc B) →
      ∃ U : Submodule F V, TI B U ∧ finrank F U = k := by
  induction k with
  | zero =>
    intro V _ _ _ B _ _ _ _
    exact ⟨⊥, fun u hu v hv => by simp at hu; simp [hu], by simp⟩
  | succ k ih =>
    intro V _ _ _ B hB hs hdim hsq
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    obtain ⟨v, hv0, hvv⟩ : ∃ v : V, v ≠ 0 ∧ B v v = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact exists_iso2 hB hs h2 (by omega) (by simpa using hsq)
      · exact exists_iso3 hB hs hchar (by omega)
    obtain ⟨w, hvw, hww⟩ := exists_hyp hB hs h2 hv0 hvv
    obtain ⟨W, hmem, hWnd, hdimW, s, hs0, hdisc⟩ := hyp_split hB hs hvv hww hvw
    have hsqW : IsSquare ((-1 : F) ^ k * disc (B.restrict W)) := (sq_transfer hs0 k hdisc).1 hsq
    obtain ⟨U'', hU'', hdim''⟩ := ih W (B.restrict W) hWnd (symm_restrict hs W) (by omega) hsqW
    obtain ⟨U, hU, hdimU⟩ := extend_ti hs hvv W (fun x hx => ((hmem x).1 hx).1)
      (hyp_not_mem hs hvw W hmem) U'' hU''
    exact ⟨U, hU, by omega⟩

theorem lagrangian_square [Fintype F] (hchar : ringChar F ≠ 2) (k : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] (B : LinearMap.BilinForm F V),
      B.Nondegenerate → B.IsSymm → finrank F V = 2 * k →
      ∀ U : Submodule F V, TI B U → finrank F U = k → IsSquare ((-1 : F) ^ k * disc B) := by
  induction k with
  | zero =>
    intro V _ _ _ B _ _ hdim U _ _
    have : IsEmpty (Fin (finrank F V)) := ⟨fun i => absurd i.2 (by omega)⟩
    unfold disc
    rw [Matrix.det_isEmpty]
    exact ⟨1, by simp⟩
  | succ k ih =>
    intro V _ _ _ B hB hs hdim U hU hdimU
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    have hne : U ≠ ⊥ := by
      intro h
      rw [h] at hdimU
      simp at hdimU
    obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvv : B v v = 0 := hU v hvU v hvU
    obtain ⟨w, hvw, hww⟩ := exists_hyp hB hs h2 hv0 hvv
    obtain ⟨W, hmem, hWnd, hdimW, s, hs0, hdisc⟩ := hyp_split hB hs hvv hww hvw
    obtain ⟨U'', hU'', hdim''⟩ := restrict_ti hs hvv hvw W hmem U hU hvU
    have := ih W (B.restrict W) hWnd (symm_restrict hs W) (by omega) U'' hU'' (by omega)
    exact (sq_transfer hs0 k hdisc).2 this

theorem exists_ti_half [Fintype F] (hchar : ringChar F ≠ 2) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] (B : LinearMap.BilinForm F V),
      B.Nondegenerate → B.IsSymm → finrank F V = n →
      ∃ U : Submodule F V, TI B U ∧ finrank F U = (n - 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ B hB hs hdim
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
    by_cases hn : n ≤ 2
    · exact ⟨⊥, fun u hu v hv => by simp at hu; simp [hu], by simp; omega⟩
    · obtain ⟨v, hv0, hvv⟩ := exists_iso3 hB hs hchar (by omega)
      obtain ⟨w, hvw, hww⟩ := exists_hyp hB hs h2 hv0 hvv
      obtain ⟨W, hmem, hWnd, hdimW, s, hs0, hdisc⟩ := hyp_split hB hs hvv hww hvw
      obtain ⟨U'', hU'', hdim''⟩ := ih (n - 2) (by omega) W (B.restrict W) hWnd
        (symm_restrict hs W) (by omega)
      obtain ⟨U, hU, hdimU⟩ := extend_ti hs hvv W (fun x hx => ((hmem x).1 hx).1)
        (hyp_not_mem hs hvw W hmem) U'' hU''
      exact ⟨U, hU, by omega⟩

lemma sq_scale {t : F} (ht : t ≠ 0) (c d : F) : IsSquare (c * (t ^ 2 * d)) ↔ IsSquare (c * d) := by
  have : c * (t ^ 2 * d) = t ^ 2 * (c * d) := by ring
  rw [this]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / t, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, hr⟩
    exact ⟨t * r, by rw [hr]; ring⟩


end OMA.Aux322251

open OMA.Aux322251 in
theorem OMA.solution : type_of% @OMA.S_mo_322251.main := by
  intro F _ _ hchar n A hsymm hdet
  classical
  have hB : (Matrix.toBilin' A).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet
  have hsB : (Matrix.toBilin' A).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.2 hsymm
  have hdim : finrank F (Fin n → F) = n := by simp
  have hTI : ∀ U : Submodule F (Fin n → F), TI (Matrix.toBilin' A) U ↔
      ∀ u ∈ U, ∀ v ∈ U, dotProduct u (A.mulVec v) = 0 := by
    intro U
    simp [TI, Matrix.toBilin'_apply']
  obtain ⟨t, ht, hdt⟩ := disc_class (Matrix.toBilin' A) (Pi.basisFun F (Fin n))
  have hmat : LinearMap.BilinForm.toMatrix (Pi.basisFun F (Fin n)) (Matrix.toBilin' A) = A := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply, Matrix.toBilin'_apply']
  rw [hmat] at hdt
  have hsqiff : ∀ k : ℕ, IsSquare ((-1 : F) ^ k * A.det) ↔
      IsSquare ((-1 : F) ^ k * disc (Matrix.toBilin' A)) := by
    intro k
    rw [hdt]
    exact sq_scale ht _ _
  have hn2 : ∀ k : ℕ, n = k + k → n / 2 = k := by intro k hk; omega
  constructor
  · have key : ∃ U : Submodule F (Fin n → F), TI (Matrix.toBilin' A) U ∧
        finrank F U = n / 2 - (if Even n ∧ ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det) then 1 else 0) := by
      by_cases hc : Even n ∧ ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det)
      · rw [if_pos hc]
        obtain ⟨U, hU, hd⟩ := exists_ti_half hchar n (Fin n → F) (Matrix.toBilin' A) hB hsB hdim
        obtain ⟨k, hk⟩ := hc.1
        exact ⟨U, hU, by omega⟩
      · rw [if_neg hc]
        by_cases hev : Even n
        · have hsq : IsSquare ((-1 : F) ^ (n / 2) * A.det) := by
            by_contra h
            exact hc ⟨hev, h⟩
          obtain ⟨k, hk⟩ := hev
          rw [hn2 k hk] at hsq
          obtain ⟨U, hU, hd⟩ := exists_lagrangian hchar k (Fin n → F) (Matrix.toBilin' A) hB hsB
            (by omega) ((hsqiff k).1 hsq)
          exact ⟨U, hU, by omega⟩
        · obtain ⟨U, hU, hd⟩ := exists_ti_half hchar n (Fin n → F) (Matrix.toBilin' A) hB hsB hdim
          have hodd : n % 2 = 1 := by simpa [Nat.even_iff] using hev
          exact ⟨U, hU, by omega⟩
    obtain ⟨U, hU, hd⟩ := key
    exact ⟨U, hd, (hTI U).1 hU⟩
  · rintro d ⟨U, hdU, hTIU⟩
    have hU' := (hTI U).2 hTIU
    have h2 := ti_finrank_le hB U hU'
    rw [hdim] at h2
    by_cases hc : Even n ∧ ¬ IsSquare ((-1 : F) ^ (n / 2) * A.det)
    · rw [if_pos hc]
      obtain ⟨k, hk⟩ := hc.1
      by_contra hlt
      have hd : d = k := by omega
      apply hc.2
      rw [hn2 k hk]
      exact (hsqiff k).2 (lagrangian_square hchar k (Fin n → F) (Matrix.toBilin' A) hB hsB
        (by omega) U hU' (by omega))
    · rw [if_neg hc]
      omega
