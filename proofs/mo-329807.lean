import OMAStatements.S_mo_329807

open IntermediateField AlgEquiv
open OMA.S_mo_329807

namespace OMA.Mo329807

variable {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]

local instance (E : IntermediateField ℚ A) : Algebra ℚ E := E.algebra'

local instance (E : FiniteGaloisIntermediateField ℚ A) :
    IsGalois ℚ E.toIntermediateField := E.isGalois

private theorem abelianSeries_iff (G : Type) [Group G] (n : ℕ) :
    HasAbelianSeries G n ↔ derivedSeries G n = ⊥ := by
  constructor
  · rintro ⟨S, h0, hn, _, hs⟩
    have h : ∀ i, derivedSeries G i ≤ S i := by
      intro i
      induction i with
      | zero => rw [derivedSeries_zero, h0]
      | succ i ih =>
        rw [derivedSeries_succ]
        exact (Subgroup.commutator_mono ih ih).trans (hs i)
    exact le_bot_iff.mp (hn ▸ h n)
  · intro hn
    exact ⟨derivedSeries G, derivedSeries_zero G, hn, derivedSeries_antitone G,
      fun i => (derivedSeries_succ G i).ge⟩

private theorem fixed_eq_tower (H : Subgroup (A ≃ₐ[ℚ] A)) [H.Normal]
    (P : FiniteGaloisIntermediateField ℚ A → Prop)
    (hP : ∀ E, H.map (restrictNormalHom E.toIntermediateField) = ⊥ ↔ P E) :
    fixedField H = ⨆ E : FiniteGaloisIntermediateField ℚ A, ⨆ _ : P E, E.toIntermediateField := by
  have hE (E : FiniteGaloisIntermediateField ℚ A) :
      E.toIntermediateField ≤ fixedField H ↔ P E := by
    rw [← hP, IntermediateField.le_iff_le, Subgroup.map_eq_bot_iff,
      E.toIntermediateField.restrictNormalHom_ker]
  apply le_antisymm
  · intro x hx
    let E := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set A)
    have hle : E.toIntermediateField ≤ fixedField H := by
      change (FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set A)).toIntermediateField ≤ _
      rw [FiniteGaloisIntermediateField.adjoin_val,
        IntermediateField.normalClosure_le_iff_of_normal, IntermediateField.adjoin_le_iff]
      simpa using hx
    have hmem : x ∈ E.toIntermediateField :=
      FiniteGaloisIntermediateField.subset_adjoin ℚ ({x} : Set A) (by simp)
    exact (le_iSup_of_le E (le_iSup (fun _ : P E => E.toIntermediateField) ((hE E).mp hle))
      : E.toIntermediateField ≤ _) hmem
  · exact iSup_le fun E => iSup_le fun hp => (hE E).mpr hp

private theorem fixing_fixed_closure (H : Subgroup (A ≃ₐ[ℚ] A)) :
    (fixedField H).fixingSubgroup = H.topologicalClosure := by
  have hc : fixedField H.topologicalClosure = fixedField H := by
    refine le_antisymm (fixedField_antitone H.le_topologicalClosure) ?_
    rw [IntermediateField.le_iff_le]
    apply H.topologicalClosure_minimal _ (InfiniteGalois.fixingSubgroup_isClosed _)
    rw [← IntermediateField.le_iff_le]
  rw [← hc]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩

private theorem lower_tower (n : ℕ) :
    fixedField ((⊤ : Subgroup (A ≃ₐ[ℚ] A)).lowerCentralSeries n) = nilpotentTower A n := by
  apply fixed_eq_tower
  intro E
  rw [Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (restrictNormalHom_surjective A),
    Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

private theorem derived_tower (n : ℕ) :
    fixedField (derivedSeries (A ≃ₐ[ℚ] A) n) = solvableTower A n := by
  let := derivedSeries_normal (A ≃ₐ[ℚ] A) n
  apply fixed_eq_tower
  intro E
  rw [map_derivedSeries_eq (restrictNormalHom_surjective A) n, abelianSeries_iff]

end OMA.Mo329807

namespace OMA.Mo329807

noncomputable section

private noncomputable abbrev CAlg := algebraicClosure ℚ ℂ

local instance : Algebra ℚ CAlg := CAlg.algebra'

local instance : IsAlgClosure ℚ CAlg := algebraicClosure.isAlgClosure ℚ ℂ

private noncomputable def conjAlg : CAlg ≃ₐ[ℚ] CAlg where
  toFun z := ⟨star z.val, mem_algebraicClosure_iff'.mpr
    ((mem_algebraicClosure_iff'.mp z.property).map (Complex.conjAe.restrictScalars ℚ))⟩
  invFun z := ⟨star z.val, mem_algebraicClosure_iff'.mpr
    ((mem_algebraicClosure_iff'.mp z.property).map (Complex.conjAe.restrictScalars ℚ))⟩
  left_inv z := Subtype.ext (star_star z.val)
  right_inv z := Subtype.ext (star_star z.val)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) x.val y.val)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) x.val y.val)
  commutes' q := Subtype.ext (by change star (q : ℂ) = (q : ℂ); simp)

private theorem conjAlg_sq : conjAlg * conjAlg = 1 := by
  apply AlgEquiv.ext
  intro z
  exact conjAlg.left_inv z

private theorem fixed_real (z : CAlg) : conjAlg z = z ↔ z.val.im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private theorem maps_real {s : CAlg ≃ₐ[ℚ] CAlg} (hs : Commute s conjAlg)
    {z : CAlg} (hz : z.val.im = 0) : (s z).val.im = 0 := by
  apply (fixed_real _).mp
  have he := DFunLike.congr_fun hs.eq z
  change s (conjAlg z) = conjAlg (s z) at he
  rw [(fixed_real _).mpr hz] at he
  exact he.symm

private theorem real_nonneg {s : CAlg ≃ₐ[ℚ] CAlg} (hs : Commute s conjAlg)
    {z : CAlg} (hz : z.val.im = 0) (hn : 0 ≤ z.val.re) : 0 ≤ (s z).val.re := by
  have he : (((Real.sqrt z.val.re : ℝ) : ℂ) ^ 2) = z.val := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn]
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hz)
  let y : CAlg := ⟨(Real.sqrt z.val.re : ℂ), mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (n := 2) (by decide) (by rw [he]; exact mem_algebraicClosure_iff'.mp z.prop))⟩
  have hy : y ^ 2 = z := Subtype.ext he
  have hsy : (s y).val.im = 0 := maps_real hs (Complex.ofReal_im _)
  rw [← hy, map_pow]
  change 0 ≤ (((s y).val ^ 2).re)
  rw [pow_two, Complex.mul_re, hsy]
  nlinarith [sq_nonneg (s y).val.re]

private theorem fixes_real {s : CAlg ≃ₐ[ℚ] CAlg} (hs : Commute s conjAlg)
    {z : CAlg} (hz : z.val.im = 0) : s z = z := by
  have mono_rat (t : CAlg ≃ₐ[ℚ] CAlg) (ht : Commute t conjAlg)
      (w : CAlg) (hw : w.val.im = 0) (q : ℚ) (hq : (q : ℝ) ≤ w.val.re) :
      (q : ℝ) ≤ (t w).val.re := by
    have hh := real_nonneg ht (z := w - algebraMap ℚ CAlg q)
      (by change (w.val - (q : ℂ)).im = 0; simp [hw])
      (by change 0 ≤ (w.val - (q : ℂ)).re; simpa using sub_nonneg.mpr hq)
    rw [map_sub, AlgEquiv.commutes] at hh
    change 0 ≤ ((t w).val - (q : ℂ)).re at hh
    simpa using hh
  have he : (s z).val.re = z.val.re := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      have hh := mono_rat s.symm hs.inv_left (s z) (maps_real hs hz) q hq'.le
      exact (not_le_of_gt hq) (by simpa using hh)
    · by_contra! h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact (not_le_of_gt hq) (mono_rat s hs z hz q hq'.le)
  exact Subtype.ext (Complex.ext he ((maps_real hs hz).trans hz.symm))


private theorem conj_not_central : conjAlg ∉ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg) := by
  intro hc
  let r : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hirr : Irrational r := by
    dsimp [r]
    norm_num
  have hr : r ^ (3 : ℕ) = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcub : (r : ℂ) ^ (3 : ℕ) = 2 := by exact_mod_cast hr
  let z : CAlg := ⟨(r : ℂ), mem_algebraicClosure_iff'.mpr
    (IsIntegral.of_pow (n := 3) (by decide) (by rw [hcub]; exact isIntegral_natCast 2))⟩
  have hz : z ∈ IntermediateField.fixedField (⊤ : Subgroup (CAlg ≃ₐ[ℚ] CAlg)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro s _
    exact fixes_real (Subgroup.mem_center_iff.mp hc s) (Complex.ofReal_im r)
  rw [InfiniteGalois.fixedField_bot] at hz
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hz
  apply hirr
  refine ⟨q, ?_⟩
  have h := congrArg (fun z : CAlg => z.val.re) hq
  change (q : ℂ).re = (r : ℂ).re at h
  simpa using h

private noncomputable def conjSubgroup : Subgroup (CAlg ≃ₐ[ℚ] CAlg) where
  carrier := { s | s = 1 ∨ s = conjAlg }
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl conjAlg_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right conjAlg_sq)

private theorem center_model (s : CAlg ≃ₐ[ℚ] CAlg)
    (hs : s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg)) : s = 1 := by
  have hc : IsClosed (conjSubgroup : Set (CAlg ≃ₐ[ℚ] CAlg)) := by
    change IsClosed ({1} ∪ {conjAlg} : Set (CAlg ≃ₐ[ℚ] CAlg))
    exact isClosed_singleton.union isClosed_singleton
  have he := InfiniteGalois.fixingSubgroup_fixedField (⟨conjSubgroup, hc⟩ :
    ClosedSubgroup (CAlg ≃ₐ[ℚ] CAlg))
  have hm : s ∈ (IntermediateField.fixedField conjSubgroup).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    refine fixes_real (Subgroup.mem_center_iff.mp hs conjAlg).symm ((fixed_real z).mp ?_)
    exact (IntermediateField.mem_fixedField_iff _ _).mp hz conjAlg (Or.inr rfl)
  have hm' : s ∈ conjSubgroup := by
    rw [show (IntermediateField.fixedField conjSubgroup).fixingSubgroup = conjSubgroup from he] at hm
    exact hm
  rcases hm' with h | h
  · exact h
  · exact False.elim (conj_not_central (h ▸ hs))

private theorem upper_trivial {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]
    (n : ℕ) : Subgroup.upperCentralSeries (A ≃ₐ[ℚ] A) n = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_bot_iff.mp
    intro x hx
    apply Subgroup.mem_bot.mpr
    let e := (IsAlgClosure.equiv ℚ A CAlg).autCongr
    have hc : e x ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      have hh := Subgroup.mem_upperCentralSeries_succ_iff.mp hx z
      rw [ih, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hh
      simpa only [map_mul] using congrArg e hh.symm
    exact e.injective ((center_model _ hc).trans (map_one e).symm)

end

end OMA.Mo329807

theorem OMA.solution : type_of% @OMA.S_mo_329807.main := by
  intro A _ _ _ n
  dsimp only
  have hl := OMA.Mo329807.lower_tower (A := A) n
  have hd := OMA.Mo329807.derived_tower (A := A) n
  have hu := OMA.Mo329807.upper_trivial (A := A) n
  refine ⟨hl, ?_, hd, ?_, hu, ?_⟩
  · rw [← hl]
    exact OMA.Mo329807.fixing_fixed_closure _
  · rw [← hd]
    exact OMA.Mo329807.fixing_fixed_closure _
  · rw [hu, IntermediateField.fixedField_bot]
