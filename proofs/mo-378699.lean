import OMAStatements.S_mo_378699

open Matrix Complex Filter Topology

universe u

namespace OMA.S_mo_378699

section Iso
variable {B : Type u} [TopologicalSpace B]

def IsProj (E : MatrixField B) : Prop :=
  Continuous E.matrix ∧ ∀ b, E.matrix b * E.matrix b = E.matrix b

lemma iso_refl (E : MatrixField B) (hE : IsProj E) : E.Isomorphic E :=
  ⟨E.matrix, E.matrix, hE.1, hE.1, fun b => by
    have h := hE.2 b
    refine ⟨?_, ?_, h, h⟩ <;> rw [h, h]⟩

lemma iso_symm {E F : MatrixField B} (h : E.Isomorphic F) : F.Isomorphic E := by
  obtain ⟨f, g, hf, hg, H⟩ := h
  exact ⟨g, f, hg, hf, fun b => ⟨(H b).2.1, (H b).1, (H b).2.2.2, (H b).2.2.1⟩⟩

lemma iso_trans {E F G : MatrixField B} (hE : IsProj E) (hF : IsProj F) (hG : IsProj G)
    (h1 : E.Isomorphic F) (h2 : F.Isomorphic G) : E.Isomorphic G := by
  obtain ⟨f1, g1, hf1, hg1, H1⟩ := h1
  obtain ⟨f2, g2, hf2, hg2, H2⟩ := h2
  refine ⟨fun b => f2 b * f1 b, fun b => g1 b * g2 b, hf2.matrix_mul hf1,
    hg1.matrix_mul hg2, fun b => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := H1 b
  obtain ⟨c1, c2, c3, c4⟩ := H2 b
  have eE := hE.2 b
  have eF := hF.2 b
  have eG := hG.2 b
  have e1 : F.matrix b * f1 b = f1 b := by
    rw [a1]; simp only [← Matrix.mul_assoc, eF]
  have e2 : f1 b * E.matrix b = f1 b := by
    rw [a1]; simp only [Matrix.mul_assoc, eE]
  have e3 : G.matrix b * f2 b = f2 b := by
    rw [c1]; simp only [← Matrix.mul_assoc, eG]
  have e5 : E.matrix b * g1 b = g1 b := by
    rw [a2]; simp only [← Matrix.mul_assoc, eE]
  have e8 : g2 b * G.matrix b = g2 b := by
    rw [c2]; simp only [Matrix.mul_assoc, eG]
  have e7 : F.matrix b * g2 b = g2 b := by
    rw [c2]; simp only [← Matrix.mul_assoc, eF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, e3, Matrix.mul_assoc, e2]
  · rw [← Matrix.mul_assoc, e5, Matrix.mul_assoc, e8]
  · calc g1 b * g2 b * (f2 b * f1 b) = g1 b * (g2 b * f2 b) * f1 b := by
          simp only [Matrix.mul_assoc]
      _ = E.matrix b := by rw [c3, Matrix.mul_assoc, e1, a3]
  · calc f2 b * f1 b * (g1 b * g2 b) = f2 b * (f1 b * g1 b) * g2 b := by
          simp only [Matrix.mul_assoc]
      _ = G.matrix b := by rw [a4, Matrix.mul_assoc, e7, c4]

def blk {a b c d : ℕ} (X : Matrix (Fin a) (Fin c) ℂ) (Y : Matrix (Fin b) (Fin d) ℂ) :
    Matrix (Fin (a + b)) (Fin (c + d)) ℂ :=
  (fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma blk_mul {a b c d e f : ℕ} (X : Matrix (Fin a) (Fin c) ℂ) (Y : Matrix (Fin b) (Fin d) ℂ)
    (X' : Matrix (Fin c) (Fin e) ℂ) (Y' : Matrix (Fin d) (Fin f) ℂ) :
    blk X Y * blk X' Y' = blk (X * X') (Y * Y') := by
  unfold blk
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

lemma continuous_blk {a b c d : ℕ} {X : B → Matrix (Fin a) (Fin c) ℂ} {Y : B → Matrix (Fin b) (Fin d) ℂ}
    (hX : Continuous X) (hY : Continuous Y) : Continuous fun p => blk (X p) (Y p) :=
  (Continuous.matrix_fromBlocks hX continuous_const continuous_const hY).matrix_submatrix _ _

omit [TopologicalSpace B] in
lemma sum_matrix (E F : MatrixField B) (b : B) :
    (E.sum F).matrix b = blk (E.matrix b) (F.matrix b) := rfl

lemma isProj_sum {E F : MatrixField B} (hE : IsProj E) (hF : IsProj F) :
    IsProj (E.sum F) := by
  refine ⟨continuous_blk hE.1 hF.1, fun b => ?_⟩
  change blk (E.matrix b) (F.matrix b) * blk (E.matrix b) (F.matrix b) = blk (E.matrix b) (F.matrix b)
  rw [blk_mul, hE.2 b, hF.2 b]

lemma iso_sum {E E' F F' : MatrixField B} (h1 : E.Isomorphic E') (h2 : F.Isomorphic F') :
    (E.sum F).Isomorphic (E'.sum F') := by
  obtain ⟨f1, g1, hf1, hg1, H1⟩ := h1
  obtain ⟨f2, g2, hf2, hg2, H2⟩ := h2
  refine ⟨fun b => blk (f1 b) (f2 b), fun b => blk (g1 b) (g2 b),
    continuous_blk hf1 hf2, continuous_blk hg1 hg2, fun b => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := H1 b
  obtain ⟨c1, c2, c3, c4⟩ := H2 b
  refine ⟨?_, ?_, ?_, ?_⟩
  · show blk (f1 b) (f2 b) = blk (E'.matrix b) (F'.matrix b) * blk (f1 b) (f2 b) *
      blk (E.matrix b) (F.matrix b)
    rw [blk_mul, blk_mul, ← a1, ← c1]
  · show blk (g1 b) (g2 b) = blk (E.matrix b) (F.matrix b) * blk (g1 b) (g2 b) *
      blk (E'.matrix b) (F'.matrix b)
    rw [blk_mul, blk_mul, ← a2, ← c2]
  · show blk (g1 b) (g2 b) * blk (f1 b) (f2 b) = blk (E.matrix b) (F.matrix b)
    rw [blk_mul, a3, c3]
  · show blk (f1 b) (f2 b) * blk (g1 b) (g2 b) = blk (E'.matrix b) (F'.matrix b)
    rw [blk_mul, a4, c4]


lemma represents_congr (D : BundleDifference B) {E E' F F' : MatrixField B}
    (hE : IsProj E) (hE' : IsProj E') (hF : IsProj F) (hF' : IsProj F')
    (h : D.represents E F) (h1 : E.Isomorphic E') (h2 : F.Isomorphic F') :
    D.represents E' F' := by
  obtain ⟨H, hH⟩ := h
  have hP : IsProj D.positive.val := D.positive.2
  have hN : IsProj D.negative.val := D.negative.2
  have hHp : IsProj H.val := H.2
  refine ⟨H, ?_⟩
  have s1 : ((D.positive.val.sum F').sum H.val).Isomorphic ((D.positive.val.sum F).sum H.val) :=
    iso_sum (iso_sum (iso_refl _ hP) (iso_symm h2)) (iso_refl _ hHp)
  have s2 : ((E.sum D.negative.val).sum H.val).Isomorphic ((E'.sum D.negative.val).sum H.val) :=
    iso_sum (iso_sum h1 (iso_refl _ hN)) (iso_refl _ hHp)
  exact iso_trans (isProj_sum (isProj_sum hP hF') hHp) (isProj_sum (isProj_sum hE hN) hHp)
    (isProj_sum (isProj_sum hE' hN) hHp)
    (iso_trans (isProj_sum (isProj_sum hP hF') hHp) (isProj_sum (isProj_sum hP hF) hHp)
      (isProj_sum (isProj_sum hE hN) hHp) s1 hH) s2

lemma iso_conj {k : ℕ} (P W Wi : B → Matrix (Fin k) (Fin k) ℂ) (hP : IsProj ⟨k, P⟩)
    (hW : Continuous W) (hWi : Continuous Wi) (h1 : ∀ b, W b * Wi b = 1) (h2 : ∀ b, Wi b * W b = 1) :
    MatrixField.Isomorphic ⟨k, P⟩ ⟨k, fun b => W b * P b * Wi b⟩ := by
  refine ⟨fun b => W b * P b, fun b => P b * Wi b, hW.matrix_mul hP.1, hP.1.matrix_mul hWi,
    fun b => ?_⟩
  have e := hP.2 b
  simp only at e ⊢
  have eP : ∀ X : Matrix (Fin k) (Fin k) ℂ, P b * (P b * X) = P b * X := by
    intro X; rw [← Matrix.mul_assoc, e]
  have eW : ∀ X : Matrix (Fin k) (Fin k) ℂ, Wi b * (W b * X) = X := by
    intro X; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [Matrix.mul_assoc, eP, eW, e, h1, h2, Matrix.mul_one]

lemma fiberDim_eq_rank {B' : Type u} (E : MatrixField B') (b : B') :
    E.fiberDimension b = (E.matrix b).rank := rfl

lemma rank_eq_of_iso {a c : ℕ} (P : Matrix (Fin a) (Fin a) ℂ) (Q : Matrix (Fin c) (Fin c) ℂ)
    (f : Matrix (Fin c) (Fin a) ℂ) (g : Matrix (Fin a) (Fin c) ℂ)
    (h1 : f = Q * f * P) (h2 : g = P * g * Q) (h3 : g * f = P) (h4 : f * g = Q) :
    P.rank = Q.rank := by
  apply le_antisymm
  · calc P.rank = (g * f).rank := by rw [h3]
      _ ≤ f.rank := Matrix.rank_mul_le_right _ _
      _ = (Q * (f * P)).rank := by rw [← Matrix.mul_assoc, ← h1]
      _ ≤ Q.rank := Matrix.rank_mul_le_left _ _
  · calc Q.rank = (f * g).rank := by rw [h4]
      _ ≤ g.rank := Matrix.rank_mul_le_right _ _
      _ = (P * (g * Q)).rank := by rw [← Matrix.mul_assoc, ← h2]
      _ ≤ P.rank := Matrix.rank_mul_le_left _ _

lemma fiberDim_eq_of_iso {E F : MatrixField B} (h : E.Isomorphic F) (b : B) :
    E.fiberDimension b = F.fiberDimension b := by
  obtain ⟨f, g, -, -, H⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := H b
  rw [fiberDim_eq_rank, fiberDim_eq_rank]
  exact rank_eq_of_iso _ _ _ _ a1 a2 a3 a4

lemma blk_zero_zero {a c : ℕ} (X : Matrix (Fin a) (Fin c) ℂ) (Y : Matrix (Fin 0) (Fin 0) ℂ) :
    blk X Y = X := by
  ext i j
  have hi : finSumFinEquiv.symm i = Sum.inl i := by
    simpa using finSumFinEquiv_symm_apply_castAdd (n := 0) i
  have hj : finSumFinEquiv.symm j = Sum.inl j := by
    simpa using finSumFinEquiv_symm_apply_castAdd (n := 0) j
  simp [blk, hi, hj]

lemma iso_sum_zero (E : MatrixField B) (hE : IsProj E) (n : ℕ) :
    E.Isomorphic (E.sum ⟨n, fun _ => 0⟩) := by
  refine ⟨fun b => blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ),
    fun b => blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ),
    continuous_blk hE.1 continuous_const, continuous_blk hE.1 continuous_const, fun b => ?_⟩
  have e := hE.2 b
  refine ⟨?_, ?_, ?_, ?_⟩
  · show blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ) =
      blk (E.matrix b) (0 : Matrix (Fin n) (Fin n) ℂ) * blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ) *
        E.matrix b
    calc blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ) =
      blk (E.matrix b) (0 : Matrix (Fin n) (Fin n) ℂ) * blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ) *
        blk (E.matrix b) (0 : Matrix (Fin 0) (Fin 0) ℂ) := by rw [blk_mul, blk_mul, e, e]; simp
      _ = _ := by rw [blk_zero_zero]
  · show blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ) =
      E.matrix b * blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ) *
        blk (E.matrix b) (0 : Matrix (Fin n) (Fin n) ℂ)
    calc blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ) =
      blk (E.matrix b) (0 : Matrix (Fin 0) (Fin 0) ℂ) * blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ) *
        blk (E.matrix b) (0 : Matrix (Fin n) (Fin n) ℂ) := by rw [blk_mul, blk_mul, e, e]; simp
      _ = _ := by rw [blk_zero_zero]
  · show blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ) * blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ)
      = E.matrix b
    rw [blk_mul, e, blk_zero_zero]
  · show blk (E.matrix b) (0 : Matrix (Fin n) (Fin 0) ℂ) * blk (E.matrix b) (0 : Matrix (Fin 0) (Fin n) ℂ)
      = blk (E.matrix b) (0 : Matrix (Fin n) (Fin n) ℂ)
    rw [blk_mul, e]; simp


lemma proj_trivial {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (hP : P * P = P) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin N) ℂ) (Bm : Matrix (Fin N) (Fin n) ℂ),
      A = (1 : Matrix (Fin n) (Fin n) ℂ) * A * P ∧ Bm = P * Bm * (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        Bm * A = P ∧ A * Bm = 1 := by
  set f := Matrix.toLin' P with hf
  have ff : ∀ v, f (f v) = f v := by
    intro v
    rw [hf, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP]
  set R := LinearMap.range f
  let bs := Module.finBasis ℂ R
  let π : (Fin N → ℂ) →ₗ[ℂ] R := f.rangeRestrict
  let ι := R.subtype
  let e := bs.equivFun
  have hπι : ∀ x : R, π (ι x) = x := by
    rintro ⟨x, w, rfl⟩
    apply Subtype.ext
    show f (f w) = f w
    exact ff w
  have hιπ : ∀ v, ι (π v) = f v := fun v => rfl
  have hπf : ∀ v, π (f v) = π v := by
    intro v; apply Subtype.ext; show f (f v) = f v; exact ff v
  refine ⟨_, LinearMap.toMatrix' (e.toLinearMap ∘ₗ π),
    LinearMap.toMatrix' (ι ∘ₗ e.symm.toLinearMap), ?_, ?_, ?_, ?_⟩ <;>
  apply Matrix.toLin'.injective <;>
  simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one, ← hf] <;>
  apply LinearMap.ext <;> intro v <;>
  simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, hπf, hπι, hιπ,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  · rw [← hπι (e.symm v), hιπ, ff]

end Iso

lemma sub_I_ne (t : ℝ) : (t : ℂ) - I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

noncomputable def sig (t : ℝ) : Circle := Circle.ofConjDivSelf ((t : ℂ) - I) (sub_I_ne t)

lemma coe_sig (t : ℝ) : (sig t : ℂ) = ((t : ℂ) + I) / ((t : ℂ) - I) := by
  simp [sig, Circle.ofConjDivSelf]

lemma continuous_sig : Continuous sig := by
  apply continuous_induced_rng.2
  show Continuous fun t : ℝ => ((sig t : Circle) : ℂ)
  simp only [coe_sig]
  exact ((continuous_ofReal.add continuous_const).div (continuous_ofReal.sub continuous_const)
    sub_I_ne)

lemma sig_stereo (z : Circle) (hz : z ≠ 1) : sig ((z : ℂ).im / (1 - (z : ℂ).re)) = z := by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hn
  have hre : (z : ℂ).re ≠ 1 := by
    intro h
    apply hz
    apply Circle.coe_injective
    apply Complex.ext
    · simpa using h
    · simp; nlinarith
  have h1 : 1 - (z : ℂ).re ≠ 0 := sub_ne_zero.2 (Ne.symm hre)
  set t : ℝ := (z : ℂ).im / (1 - (z : ℂ).re) with ht
  have ht1 : t * (1 - (z : ℂ).re) = (z : ℂ).im := by rw [ht]; field_simp
  have ht2 : (z : ℂ).im * t = 1 + (z : ℂ).re := by
    apply mul_right_cancel₀ h1
    have : (z : ℂ).im * (t * (1 - (z : ℂ).re)) = (z : ℂ).im * (z : ℂ).im := by rw [ht1]
    nlinarith
  apply Circle.coe_injective
  rw [coe_sig, div_eq_iff (sub_I_ne _)]
  apply Complex.ext <;> simp <;> nlinarith

lemma tendsto_sig : Tendsto sig (cocompact ℝ) (𝓝 1) := by
  have hind : Topology.IsInducing (fun z : Circle => (z : ℂ)) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff]
  have hn : Tendsto (fun t : ℝ => ‖(t : ℂ) - I‖) (cocompact ℝ) atTop := by
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_norm_cocompact_atTop (E := ℝ))
    have := Complex.abs_re_le_norm ((t : ℂ) - I)
    simpa using this
  have h0 : Tendsto (fun t : ℝ => ((t : ℂ) - I)⁻¹) (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := hn.inv_tendsto_atTop
    refine this.congr (fun t => ?_)
    simp [norm_inv]
  have h1 : Tendsto (fun t : ℝ => 1 + 2 * I * ((t : ℂ) - I)⁻¹) (cocompact ℝ) (𝓝 1) := by
    simpa using (h0.const_mul (2 * I)).const_add 1
  refine h1.congr (fun t => ?_)
  simp only [Function.comp, coe_sig]
  field_simp [sub_I_ne t]
  ring


lemma descend {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {M : Type} [TopologicalSpace M] (f : X × Circle → M) (hf : Continuous f) (c : M)
    (hc : ∀ x, f (x, 1) = c) :
    ∃ g : OnePoint (X × ℝ) → M, Continuous g ∧ g OnePoint.infty = c ∧
      (∀ p, g (circleCollapse p) = f p) ∧ ∀ y : X × ℝ, g (y : OnePoint (X × ℝ)) = f (y.1, sig y.2) := by
  let h : X × ℝ → M := fun y => f (y.1, sig y.2)
  have hh : Continuous h := hf.comp (continuous_fst.prodMk (continuous_sig.comp continuous_snd))
  refine ⟨fun q => q.elim c h, ?_, rfl, ?_, fun y => rfl⟩
  · apply continuous_iff_continuousAt.2
    intro q
    induction q using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty']
      show Tendsto h (coclosedCompact (X × ℝ)) (𝓝 c)
      have hs : Tendsto Prod.snd (coclosedCompact (X × ℝ)) (cocompact ℝ) := by
        rw [Filter.coclosedCompact_eq_cocompact]
        refine Filter.hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
        refine Filter.mem_of_superset ((isCompact_univ (X := X)).prod hK).compl_mem_cocompact ?_
        intro y hy hy2
        exact hy ⟨Set.mem_univ _, hy2⟩
      have ha : Tendsto (fun y : X × ℝ => (y.1, sig y.2)) (coclosedCompact (X × ℝ))
          (𝓝ˢ ((Set.univ : Set X) ×ˢ ({1} : Set Circle))) := by
        rw [IsCompact.nhdsSet_prod_eq isCompact_univ isCompact_singleton, nhdsSet_univ,
          nhdsSet_singleton]
        exact Tendsto.prodMk tendsto_top (tendsto_sig.comp hs)
      have hb : Tendsto f (𝓝ˢ ((Set.univ : Set X) ×ˢ ({1} : Set Circle))) (𝓝 c) := by
        apply hf.tendsto_nhdsSet_nhds
        rintro ⟨x, z⟩ ⟨-, hz⟩
        simp only [Set.mem_singleton_iff] at hz
        subst hz
        exact hc x
      exact hb.comp ha
    | coe y =>
      rw [OnePoint.continuousAt_coe]
      exact hh.continuousAt
  · rintro ⟨x, z⟩
    by_cases hz : z = 1
    · subst hz
      simp [circleCollapse, hc]
    · simp only [circleCollapse, hz, if_false]
      show f (x, sig _) = f (x, z)
      rw [sig_stereo z hz]


lemma bundle_descend {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (G : ComplexBundle (X × Circle)) (n : ℕ)
    (hT : (G.val.pullback (fun x : X => (x, (1 : Circle)))).Isomorphic ⟨n, fun _ => 1⟩) :
    ∃ Q : ComplexBundle (OnePoint (X × ℝ)),
      G.val.Isomorphic (Q.val.pullback circleCollapse) ∧
        IsProj (Q.val.pullback circleCollapse) := by
  have hT' : ∃ (A : X → Matrix (Fin n) (Fin G.val.size) ℂ)
      (Bm : X → Matrix (Fin G.val.size) (Fin n) ℂ), Continuous A ∧ Continuous Bm ∧
      ∀ x, A x * G.val.matrix (x, 1) = A x ∧ G.val.matrix (x, 1) * Bm x = Bm x ∧
        Bm x * A x = G.val.matrix (x, 1) ∧ A x * Bm x = 1 := by
    obtain ⟨A, Bm, hA, hB, H⟩ := hT
    refine ⟨A, Bm, hA, hB, fun x => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := H x
    simp only [MatrixField.pullback, Function.comp] at h1 h2 h3 h4
    erw [Matrix.one_mul] at h1
    erw [Matrix.mul_one] at h2
    exact ⟨h1.symm, h2.symm, h3, h4⟩
  obtain ⟨A, Bm, hA, hB, H⟩ := hT'
  let N := G.val.size
  let P := G.val.matrix
  have hPc : Continuous P := G.2.1
  have hPP : ∀ p, P p * P p = P p := G.2.2
  have hAP : ∀ x, A x * P (x, 1) = A x := fun x => (H x).1
  have hPB : ∀ x, P (x, 1) * Bm x = Bm x := fun x => (H x).2.1
  have hBA : ∀ x, Bm x * A x = P (x, 1) := fun x => (H x).2.2.1
  have hAB : ∀ x, A x * Bm x = 1 := fun x => (H x).2.2.2
  let e := (finSumFinEquiv (m := N) (n := n)).symm
  let W : X → Matrix (Fin (N + n)) (Fin (N + n)) ℂ := fun x =>
    (fromBlocks (1 - P (x, 1)) (-Bm x) (A x) 0).submatrix e e
  let Wi : X → Matrix (Fin (N + n)) (Fin (N + n)) ℂ := fun x =>
    (fromBlocks (1 - P (x, 1)) (Bm x) (-A x) 0).submatrix e e
  have hP1 : Continuous fun x : X => P (x, 1) := hPc.comp (continuous_id.prodMk continuous_const)
  have hW : Continuous W :=
    (Continuous.matrix_fromBlocks (continuous_const.sub hP1) hB.neg hA continuous_const).matrix_submatrix _ _
  have hWi : Continuous Wi :=
    (Continuous.matrix_fromBlocks (continuous_const.sub hP1) hB hA.neg continuous_const).matrix_submatrix _ _
  have hWWi : ∀ x, W x * Wi x = 1 := by
    intro x
    simp only [W, Wi, e, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    rw [← Matrix.submatrix_one_equiv (finSumFinEquiv (m := N) (n := n)).symm, ← Matrix.fromBlocks_one]
    congr 1
    simp [Matrix.sub_mul, Matrix.mul_sub, hPP, hBA, hAP, hPB, hAB]
  have hWiW : ∀ x, Wi x * W x = 1 := by
    intro x
    simp only [W, Wi, e, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    rw [← Matrix.submatrix_one_equiv (finSumFinEquiv (m := N) (n := n)).symm, ← Matrix.fromBlocks_one]
    congr 1
    simp [Matrix.sub_mul, Matrix.mul_sub, hPP, hBA, hAP, hPB, hAB]
  let Z : MatrixField (X × Circle) := ⟨n, fun _ => 0⟩
  have hZ : IsProj Z := ⟨continuous_const, fun _ => by simp [Z]⟩
  have hGZ : IsProj (G.val.sum Z) := isProj_sum G.2 hZ
  let Gt : X × Circle → Matrix (Fin (N + n)) (Fin (N + n)) ℂ := fun p =>
    W p.1 * blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * Wi p.1
  have hGZ' : IsProj (⟨N + n, fun p => blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ)⟩ :
      MatrixField (X × Circle)) := hGZ
  have hiso := iso_conj (k := N + n) (fun p => blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ))
    (fun p => W p.1) (fun p => Wi p.1) hGZ' (hW.comp continuous_fst) (hWi.comp continuous_fst)
    (fun p => hWWi p.1) (fun p => hWiW p.1)
  have hGtc : Continuous Gt := ((hW.comp continuous_fst).matrix_mul hGZ'.1).matrix_mul
    (hWi.comp continuous_fst)
  have hGtP : IsProj (⟨N + n, Gt⟩ : MatrixField (X × Circle)) := by
    refine ⟨hGtc, fun p => ?_⟩
    have e1 : blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ)
      = blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) := hGZ'.2 p
    have e2 := hWiW p.1
    show Gt p * Gt p = Gt p
    simp only [Gt]
    calc W p.1 * blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * Wi p.1 *
          (W p.1 * blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * Wi p.1)
        = W p.1 * blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * (Wi p.1 * W p.1) *
          blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ) * Wi p.1 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e2, Matrix.mul_one, Matrix.mul_assoc (W p.1), e1]
  let K0 : Matrix (Fin (N + n)) (Fin (N + n)) ℂ := blk (0 : Matrix (Fin N) (Fin N) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ)
  have hslice : ∀ x, Gt (x, 1) = K0 := by
    intro x
    simp only [Gt, K0, W, Wi, e, blk, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    congr 1
    simp [Matrix.sub_mul, Matrix.mul_sub, hPP, hBA, hAP, hPB, hAB]
  obtain ⟨g, hg, hginf, hgc, hgs⟩ := descend Gt hGtc K0 hslice
  have hgP : ∀ q, g q * g q = g q := by
    intro q
    induction q using OnePoint.rec with
    | infty => rw [hginf]; simp only [K0, blk_mul]; simp
    | coe y => rw [hgs]; exact hGtP.2 _
  let Q : ComplexBundle (OnePoint (X × ℝ)) := ⟨⟨N + n, g⟩, hg, hgP⟩
  have hQ : Q.val.pullback circleCollapse = ⟨N + n, Gt⟩ := by
    simp only [MatrixField.pullback, Q]
    congr 1
    funext p
    exact hgc p
  refine ⟨Q, ?_, ?_⟩
  · rw [hQ]
    have h0 : G.val.Isomorphic ⟨N + n, fun p => blk (P p) (0 : Matrix (Fin n) (Fin n) ℂ)⟩ :=
      iso_sum_zero _ G.2 n
    exact iso_trans G.2 hGZ' hGtP h0 hiso
  · rw [hQ]; exact hGtP

lemma cont_sum_left {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : Continuous (E.sum F).matrix) : Continuous E.matrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have := h.matrix_elem (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))
  simpa [sum_matrix, blk] using this

lemma cont_sum_right {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : Continuous (E.sum F).matrix) : Continuous F.matrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have := h.matrix_elem (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))
  simpa [sum_matrix, blk] using this

lemma cont_of_iso {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : E.Isomorphic F) : Continuous E.matrix ∧ Continuous F.matrix := by
  obtain ⟨f, g, hf, hg, H⟩ := h
  constructor
  · have : E.matrix = fun b => g b * f b := funext fun b => (H b).2.2.1.symm
    rw [this]; exact hg.matrix_mul hf
  · have : F.matrix = fun b => f b * g b := funext fun b => (H b).2.2.2.symm
    rw [this]; exact hf.matrix_mul hg

lemma trivial_of_const {B : Type u} [TopologicalSpace B] (E : MatrixField B)
    (P : Matrix (Fin E.size) (Fin E.size) ℂ) (hE : ∀ b, E.matrix b = P) (hP : P * P = P) :
    E.IsTrivial := by
  obtain ⟨n, A, Bm, h1, h2, h3, h4⟩ := proj_trivial P hP
  refine ⟨n, fun _ => A, fun _ => Bm, continuous_const, continuous_const, fun b => ?_⟩
  rw [hE b]
  exact ⟨h1, h2, h3, h4⟩

lemma fiberDim_pullback {A' B' : Type u} (E : MatrixField B') (f : A' → B') (a : A') :
    (E.pullback f).fiberDimension a = E.fiberDimension (f a) := rfl

lemma circleCollapse_one {X : Type u} (x : X) :
    circleCollapse (x, (1 : Circle)) = (OnePoint.infty : OnePoint (X × ℝ)) := by
  simp [circleCollapse]

lemma iso_of_isEmpty {B : Type u} [TopologicalSpace B] [IsEmpty B] (E F : MatrixField B) :
    E.Isomorphic F := by
  have hc : ∀ {M : Type} [TopologicalSpace M] (f : B → M), Continuous f := fun f =>
    ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact isOpen_empty⟩
  exact ⟨fun b => isEmptyElim b, fun b => isEmptyElim b, hc _, hc _, fun b => isEmptyElim b⟩

end OMA.S_mo_378699

theorem OMA.solution : type_of% @OMA.S_mo_378699.main := by
  intro X _ _ _ D
  open OMA.S_mo_378699 in
  constructor
  · rintro ⟨V, hred, hrep⟩
    obtain ⟨H, hH⟩ := hrep
    have c1 := (cont_of_iso hH).1
    have c2 := (cont_of_iso hH).2
    have hcE : Continuous (V.positive.val.pullback circleCollapse).matrix :=
      cont_sum_left (cont_sum_left c2)
    have hcF : Continuous (V.negative.val.pullback circleCollapse).matrix :=
      cont_sum_right (cont_sum_left c1)
    refine ⟨⟨V.positive.val.pullback circleCollapse, hcE, fun p => V.positive.2.2 _⟩,
      ⟨V.negative.val.pullback circleCollapse, hcF, fun p => V.negative.2.2 _⟩, ?_, ?_, ?_,
      ⟨H, hH⟩⟩
    · exact trivial_of_const _ (V.positive.val.matrix OnePoint.infty)
        (fun x => by simp [MatrixField.pullback, circleCollapse_one]) (V.positive.2.2 _)
    · exact trivial_of_const _ (V.negative.val.matrix OnePoint.infty)
        (fun x => by simp [MatrixField.pullback, circleCollapse_one]) (V.negative.2.2 _)
    · intro x
      simp only [fiberDim_pullback, circleCollapse_one]
      exact hred
  · rintro ⟨E, F, hE, hF, hdim, hrep⟩
    by_cases hX : Nonempty X
    · obtain ⟨x0⟩ := hX
      obtain ⟨nE, hTE⟩ := hE
      obtain ⟨nF, hTF⟩ := hF
      obtain ⟨QE, isoE, projE⟩ := bundle_descend E nE hTE
      obtain ⟨QF, isoF, projF⟩ := bundle_descend F nF hTF
      refine ⟨⟨QE, QF⟩, ?_, represents_congr D E.2 projE F.2 projF hrep isoE isoF⟩
      show QE.val.fiberDimension OnePoint.infty = QF.val.fiberDimension OnePoint.infty
      rw [← circleCollapse_one x0, ← fiberDim_pullback, ← fiberDim_pullback,
        ← fiberDim_eq_of_iso isoE, ← fiberDim_eq_of_iso isoF]
      exact hdim x0
    · haveI : IsEmpty X := not_nonempty_iff.1 hX
      let Z0 : ComplexBundle (OnePoint (X × ℝ)) :=
        ⟨⟨0, fun _ => 0⟩, continuous_const, fun _ => by simp⟩
      exact ⟨⟨Z0, Z0⟩, rfl, ⟨D.positive, iso_of_isEmpty _ _⟩⟩
