import OMAStatements.S_mo_370314

namespace OMA.Mo370314

open OMA.S_mo_370314

private noncomputable def imageDim {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) : ℤ :=
  Module.finrank ℚ (LinearMap.range f)

private lemma image_zero_dom {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ V]
    (f : V →ₗ[ℚ] W) (h : Module.finrank ℚ V = 0) : imageDim f = 0 := by
  have hf := f.finrank_range_le
  unfold imageDim
  omega

private lemma image_zero_cod {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (f : V →ₗ[ℚ] W) (h : Module.finrank ℚ W = 0) : imageDim f = 0 := by
  have hf := Submodule.finrank_mono (le_top : LinearMap.range f ≤ ⊤)
  rw [finrank_top] at hf
  unfold imageDim
  omega

private lemma exact_dim {V W X : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup X] [Module ℚ X]
    [FiniteDimensional ℚ W] (f : V →ₗ[ℚ] W) (g : W →ₗ[ℚ] X)
    (h : IsExactAt f g) : (Module.finrank ℚ W : ℤ) = imageDim f + imageDim g := by
  have hg := g.finrank_range_add_finrank_ker
  rw [← h] at hg
  unfold imageDim
  omega

private lemma sign_step (i : ℤ) : zSign (i + 1) = -zSign i := by
  unfold zSign
  split_ifs <;> omega

private lemma boundary (a : ℤ) (len : ℕ) (r : ℤ → ℤ) :
    (∑ k ∈ Finset.range len,
      zSign (a + (k : ℤ)) * (r (a + (k : ℤ)) + r (a + (k : ℤ) - 1))) =
      zSign (a + (len : ℤ) - 1) * r (a + (len : ℤ) - 1) -
        zSign (a - 1) * r (a - 1) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, ih]
    have h : a + ((len + 1 : ℕ) : ℤ) - 1 = a + (len : ℤ) := by omega
    have hs : zSign (a + (len : ℤ)) = -zSign (a + (len : ℤ) - 1) := by
      simpa using sign_step (a + (len : ℤ) - 1)
    rw [h, hs]
    ring

private lemma cohom_point (C : CochainComplex) (i : ℤ) :
    (cohomDim C i : ℤ) =
      (dimAt C.toZGradedSpace i : ℤ) - (imageDim (C.d i) + imageDim (C.d (i - 1))) := by
  have aux (j i : ℤ) (h : j + 1 = i) :
      Module.finrank ℚ (LinearMap.range (C.d j)) ≤
        Module.finrank ℚ (LinearMap.ker (C.d i)) := by
    subst i
    exact Submodule.finrank_mono (LinearMap.range_le_ker_iff.mpr (C.d_comp_d j))
  have h := aux (i - 1) i (by omega)
  have he := (C.d i).finrank_range_add_finrank_ker
  unfold cohomDim dimAt imageDim
  omega

private lemma euler (C : CochainComplex) (a : ℤ) (len : ℕ)
    (h : IsSupportedIn C.toZGradedSpace a len) :
    cohomVirtualDim C a len = virtualDim C.toZGradedSpace a len := by
  let r (i : ℤ) := imageDim (C.d i)
  have h₀ : r (a - 1) = 0 := image_zero_dom _ (h _ (Or.inl (by omega)))
  have h₁ : r (a + (len : ℤ) - 1) = 0 :=
    image_zero_cod _ (h _ (Or.inr (by omega)))
  have hb := boundary a len r
  rw [h₀, h₁, mul_zero, mul_zero, sub_zero] at hb
  unfold cohomVirtualDim virtualDim
  calc
    _ = ∑ k ∈ Finset.range len,
        (zSign (a + (k : ℤ)) * (dimAt C.toZGradedSpace (a + (k : ℤ)) : ℤ) -
          zSign (a + (k : ℤ)) * (r (a + (k : ℤ)) + r (a + (k : ℤ) - 1))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cohom_point, mul_sub]
    _ = _ := by rw [Finset.sum_sub_distrib, hb, sub_zero]

private lemma les_dim {F U R : ZGradedSpace} (L : TransitivityLES F U R) (i : ℤ) :
    (dimAt F i : ℤ) = imageDim (L.delta (i - 1)) + imageDim (L.f i) := by
  have aux (j i : ℤ) (h : j + 1 = i) :
      (dimAt F i : ℤ) = imageDim (L.delta j) + imageDim (L.f i) := by
    subst i
    exact exact_dim _ _ (L.exact_at_F j)
  exact aux (i - 1) i (by omega)

private lemma amplitude (n : ℤ) (F U R : ZGradedSpace) (hn : 1 ≤ n)
    (hL : Nonempty (TransitivityLES F U R)) (hU : ∀ i : ℤ, 0 < i → dimAt U i = 0)
    (hR : ∀ i : ℤ, n - 1 < i → dimAt R i = 0) (i : ℤ) (hi : n < i) :
    dimAt F i = 0 := by
  obtain ⟨L⟩ := hL
  have h₁ := image_zero_dom (L.delta (i - 1)) (hR _ (by omega))
  have h₂ := image_zero_cod (L.f i) (hU _ (by omega))
  have h := les_dim L i
  omega

private lemma les_euler (F U R : ZGradedSpace) (a : ℤ) (len : ℕ)
    (hL : Nonempty (TransitivityLES F U R)) (hF : IsSupportedIn F a len)
    (_ : IsSupportedIn U a len) (hR : IsSupportedIn R a len) :
    virtualDim F a len = virtualDim U a len - virtualDim R a len := by
  obtain ⟨L⟩ := hL
  let r (i : ℤ) := imageDim (L.delta i)
  have h₀ : r (a - 1) = 0 := image_zero_dom _ (hR _ (Or.inl (by omega)))
  have h₁ : r (a + (len : ℤ) - 1) = 0 :=
    image_zero_cod _ (hF _ (Or.inr (by omega)))
  have hb := boundary a len r
  rw [h₀, h₁, mul_zero, mul_zero, sub_zero] at hb
  have hp (i : ℤ) : (dimAt F i : ℤ) =
      ((dimAt U i : ℤ) - (dimAt R i : ℤ)) + (r i + r (i - 1)) := by
    have h := les_dim L i
    have hu : (dimAt U i : ℤ) = _ := exact_dim _ _ (L.exact_at_U i)
    have hr : (dimAt R i : ℤ) = _ := exact_dim _ _ (L.exact_at_Rel i)
    dsimp [r]
    omega
  unfold virtualDim
  calc
    _ = ∑ k ∈ Finset.range len,
        ((zSign (a + (k : ℤ)) * (dimAt U (a + (k : ℤ)) : ℤ) -
          zSign (a + (k : ℤ)) * (dimAt R (a + (k : ℤ)) : ℤ)) +
          zSign (a + (k : ℤ)) * (r (a + (k : ℤ)) + r (a + (k : ℤ) - 1))) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hp, mul_add, mul_sub]
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hb, add_zero]

private abbrev graded (m : ℤ → ℕ) : ZGradedSpace where
  space i := Fin (m i) → ℚ
  addCommGroup _ := inferInstance
  moduleRat _ := inferInstance
  finiteDim _ := inferInstance

private lemma graded_dim (m : ℤ → ℕ) (i : ℤ) : dimAt (graded m) i = m i :=
  Module.finrank_fin_fun ℚ

private def single (j : ℤ) (k : ℕ) : ℤ → ℕ :=
  fun i => if i = j then k else 0

private def stalk (j : ℤ) : CochainComplex where
  toZGradedSpace := graded (single j 1)
  d _ := 0
  d_comp_d _ := by simp

private lemma stalk_cohom (j i : ℤ) : cohomDim (stalk j) i = single j 1 i := by
  let V (t : ℤ) := Fin (single j 1 t) → ℚ
  change Module.finrank ℚ (LinearMap.ker (0 : V i →ₗ[ℚ] V (i + 1))) -
    Module.finrank ℚ (LinearMap.range (0 : V (i - 1) →ₗ[ℚ] V (i - 1 + 1))) = _
  rw [LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot, Nat.sub_zero]
  exact Module.finrank_fin_fun ℚ

private lemma stalk_virtual (p : ℕ) :
    cohomVirtualDim (stalk (-(p : ℤ))) (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p := by
  unfold cohomVirtualDim
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.cast_zero, add_zero, stalk_cohom]
    rw [show single (-(p : ℤ)) 1 (-(p : ℤ)) = 1 by simp [single],
      Nat.cast_one, mul_one, neg_one_pow_eq_ite]
    simp only [zSign, Nat.even_iff]
    split_ifs <;> omega
  · intro k _ hk
    have h : -(p : ℤ) + (k : ℤ) ≠ -(p : ℤ) := by omega
    simp [stalk_cohom, single, h]
  · simp

private lemma negative_amplitude (p : ℕ) : ∃ C : CochainComplex,
    IsSupportedIn C.toZGradedSpace (-(p : ℤ)) (p + 2) ∧
    cohomDim C (-(p : ℤ)) = 1 ∧
    (∀ i : ℤ, i ≠ -(p : ℤ) → cohomDim C i = 0) ∧
    cohomVirtualDim C (-(p : ℤ)) (p + 2) = (-1 : ℤ) ^ p := by
  refine ⟨stalk (-(p : ℤ)), ?_, ?_, ?_, stalk_virtual p⟩
  · intro i hi
    have h : i ≠ -(p : ℤ) := by rcases hi with h | h <;> omega
    change dimAt (graded (single (-(p : ℤ)) 1)) i = 0
    simp [graded_dim, single, h]
  · simp [stalk_cohom, single]
  · intro i hi
    simp [stalk_cohom, single, hi]

private def pairDims (d g : ℕ) (i : ℤ) : ℕ :=
  if i = 0 then d else if i = 1 then g else 0

private def copy {m n : ℕ} (h : m = n) : (Fin m → ℚ) →ₗ[ℚ] (Fin n → ℚ) := by
  subst n
  exact LinearMap.id

private lemma copy_range {m n : ℕ} (h : m = n) : LinearMap.range (copy h) = ⊤ := by
  subst n
  simp [copy]

private lemma copy_ker {m n : ℕ} (h : m = n) : LinearMap.ker (copy h) = ⊥ := by
  subst n
  simp [copy]

private lemma zero_exact (F U R : ZGradedSpace) (i j k : ℤ) (h : dimAt U j = 0) :
    IsExactAt (0 : F.space i →ₗ[ℚ] U.space j) (0 : U.space j →ₗ[ℚ] R.space k) := by
  let : Subsingleton (U.space j) := (Module.finrank_eq_zero_iff_of_free ℚ _).mp h
  exact Subsingleton.elim _ _

private def quotientF (d g : ℕ) (i : ℤ) :
    (graded (pairDims d g)).space i →ₗ[ℚ] (graded (single 0 d)).space i :=
  if h : i = 0 then copy (by subst i; rfl) else 0

private def quotientDelta (d g : ℕ) (i : ℤ) :
    (graded (single 0 g)).space i →ₗ[ℚ] (graded (pairDims d g)).space (i + 1) :=
  if h : i = 0 then copy (by subst i; rfl) else 0

private def quotientLES (d g : ℕ) :
    TransitivityLES (graded (pairDims d g)) (graded (single 0 d)) (graded (single 0 g)) where
  f := quotientF d g
  g _ := 0
  delta := quotientDelta d g
  exact_at_U i := by
    by_cases h : i = 0
    · simp [IsExactAt, quotientF, h, copy_range]
    · rw [quotientF, dif_neg h]
      apply zero_exact
      simp [graded_dim, single, h]
  exact_at_Rel i := by
    by_cases h : i = 0
    · simp [IsExactAt, quotientDelta, h, copy_ker]
    · rw [quotientDelta, dif_neg h]
      apply zero_exact
      simp [graded_dim, single, h]
  exact_at_F i := by
    by_cases h : i = 0
    · simp [IsExactAt, quotientDelta, quotientF, h, copy_range]
    · by_cases h' : i + 1 = 0
      · simp [IsExactAt, quotientDelta, quotientF, h, h', copy_ker]
      · rw [quotientDelta, dif_neg h, quotientF, dif_neg h']
        have h'' : i + 1 ≠ 1 := by omega
        apply zero_exact
        simp [graded_dim, pairDims, h', h'']

private lemma quotient_realization (d g : ℕ) : ∃ (HF HU HRel : ZGradedSpace),
    Nonempty (TransitivityLES HF HU HRel) ∧
    IsSupportedIn HF 0 2 ∧ IsSupportedIn HU 0 2 ∧ IsSupportedIn HRel 0 2 ∧
    dimAt HU 0 = d ∧ dimAt HU 1 = 0 ∧
    dimAt HRel 0 = g ∧ dimAt HRel 1 = 0 ∧
    dimAt HF 0 = d ∧ dimAt HF 1 = g ∧
    virtualDim HF 0 2 = (d : ℤ) - (g : ℤ) := by
  have hs (m : ℤ → ℕ) (h : ∀ i, i ≠ 0 → i ≠ 1 → m i = 0) :
      IsSupportedIn (graded m) 0 2 := by
    intro i hi
    rw [graded_dim]
    apply h <;> (rcases hi with hi | hi <;> omega)
  have hF := hs (pairDims d g) (by intro i h₀ h₁; simp [pairDims, h₀, h₁])
  have hS (k : ℕ) := hs (single 0 k) (by intro i h₀ _; simp [single, h₀])
  refine ⟨graded (pairDims d g), graded (single 0 d), graded (single 0 g),
    ⟨quotientLES d g⟩, hF, hS d, hS g, ?_⟩
  norm_num [graded_dim, single, pairDims, virtualDim, Finset.sum_range_succ, zSign, sub_eq_add_neg]

end OMA.Mo370314

theorem OMA.solution : type_of% @OMA.S_mo_370314.main :=
  ⟨Mo370314.euler, Mo370314.amplitude, Mo370314.les_euler,
    Mo370314.negative_amplitude, Mo370314.quotient_realization⟩
