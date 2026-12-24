import OMAStatements.S_mo_288838

open OMA.S_mo_288838
open Module Submodule Matrix

namespace OMA

variable {K : Type} [Field K] {n m : ℕ}

private theorem onevec (x : Fin 1 → K) : x = x 0 • (1 : Fin 1 → K) := by
  ext i
  fin_cases i
  simp

private theorem indec_iff (A : KronRep K n 1 m) :
    Indecomposable K A ↔ span K (Set.range fun i => A i 1) = ⊤ := by
  constructor
  · intro h
    obtain ⟨W, hw⟩ := Submodule.exists_isCompl (span K (Set.range fun i => A i 1))
    have hd := h.2 ⊤ ⊥ _ W isCompl_top_bot hw
      (fun i x _ => by
        rw [onevec x, map_smul]
        exact smul_mem _ _ (subset_span ⟨i, rfl⟩))
      (fun i x hx => by
        have hx0 : x = 0 := by simpa using hx
        simp [hx0])
    rcases hd with hd | hd
    · exact (top_ne_bot hd.1).elim
    · simpa [hd.2] using hw.sup_eq_top
  · intro h
    haveI : IsSimpleOrder (Submodule K (Fin 1 → K)) :=
      is_simple_module_of_finrank_eq_one (K := K) (by simp)
    refine ⟨by omega, fun U U' V V' hu hv ha hb => ?_⟩
    rcases eq_bot_or_eq_top U with rfl | rfl
    · have hu' : U' = ⊤ := by simpa using hu.sup_eq_top
      have hv' : V' = ⊤ := by
        apply top_unique
        rw [← h, span_le]
        rintro _ ⟨i, rfl⟩
        exact hb i 1 (by simp [hu'])
      exact Or.inl ⟨rfl, eq_bot_of_isCompl_top (hv' ▸ hv)⟩
    · have hv' : V = ⊤ := by
        apply top_unique
        rw [← h, span_le]
        rintro _ ⟨i, rfl⟩
        exact ha i 1 (by simp)
      exact Or.inr ⟨eq_bot_of_top_isCompl hu, eq_bot_of_top_isCompl (hv' ▸ hv)⟩

private noncomputable def repMatrix : KronRep K n 1 m ≃ Matrix (Fin m) (Fin n) K where
  toFun A := Matrix.of fun j i => A i 1 j
  invFun M i := (LinearMap.proj 0).smulRight (M.col i)
  left_inv A := by
    funext i
    apply LinearMap.ext
    intro x
    conv_rhs => rw [onevec x, map_smul]
    rfl
  right_inv M := by
    ext j i
    simp [Matrix.col]

private theorem mat_iff (A : KronRep K n 1 m) :
    Indecomposable K A ↔ LinearIndependent K (repMatrix A).row := by
  rw [indec_iff, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin, Matrix.rank_eq_finrank_span_cols]
  change span K (Set.range fun i => A i 1) = ⊤ ↔
    m = finrank K (span K (Set.range fun i => A i 1))
  constructor
  · intro h
    rw [h, finrank_top]
    simp
  · intro h
    apply eq_top_of_finrank_eq
    simpa using h.symm

private noncomputable def repLI :
    {A : KronRep K n 1 m // Indecomposable K A} ≃
      {s : Fin m → Fin n → K // LinearIndependent K s} :=
  repMatrix.subtypeEquiv (fun A => mat_iff A)

private theorem iso_one (A B : KronRep K n 1 m) :
    IsoRel K A B ↔ ∃ e : (Fin m → K) ≃ₗ[K] (Fin m → K),
      ∀ i, e.toLinearMap ∘ₗ A i = B i := by
  constructor
  · rintro ⟨e0,e1,h⟩
    obtain ⟨c,hc,_⟩ := e0.toLinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (by simp)
    have hn : c ≠ 0 := by
      intro hz
      have hh := LinearMap.congr_fun hc (1 : Fin 1 → K)
      have hzero : e0 (1 : Fin 1 → K) = e0 0 := by simpa [hz] using hh
      exact one_ne_zero (e0.injective hzero)
    refine ⟨e1.trans (LinearEquiv.smulOfNeZero K (Fin m → K) c⁻¹ (inv_ne_zero hn)), fun i => ?_⟩
    apply LinearMap.ext
    intro x
    have hh := LinearMap.congr_fun (h i) x
    change e1 (A i x) = B i (e0 x) at hh
    have hx := LinearMap.congr_fun hc x
    change e0 x = c • x at hx
    rw [hx, map_smul] at hh
    change c⁻¹ • e1 (A i x) = B i x
    rw [hh, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨e,h⟩
    exact ⟨LinearEquiv.refl K _, e, fun i => by simpa using h i⟩

private theorem post_indec (A : KronRep K n 1 m) (ha : Indecomposable K A)
    (e : (Fin m → K) ≃ₗ[K] (Fin m → K)) :
    Indecomposable K (fun i => e.toLinearMap ∘ₗ A i) := by
  rw [indec_iff] at ha ⊢
  change span K (Set.range fun i => e.toLinearMap (A i 1)) = ⊤
  rw [Set.range_comp' (e.toLinearMap : (Fin m → K) → Fin m → K),
    ← Submodule.map_span, ha, ← LinearMap.range_eq_map, LinearEquiv.range]

private noncomputable def fiberEquiv
    (q : Quotient (Setoid.comap
        (Subtype.val : {A : KronRep K n 1 m // Indecomposable K A} → KronRep K n 1 m)
        (isoSetoid K n 1 m))) :
    ((Fin m → K) ≃ₗ[K] (Fin m → K)) ≃
      {a : {A : KronRep K n 1 m // Indecomposable K A} // Quotient.mk _ a = q} := by
  let a := q.out
  have ha : Quotient.mk _ a = q := Quotient.out_eq q
  refine Equiv.ofBijective (fun e => ⟨⟨fun i => e.toLinearMap ∘ₗ a.val i,
    post_indec a.val a.property e⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [← ha]
    apply Quotient.sound
    apply (iso_one _ _).mpr
    exact ⟨e.symm, fun i => by ext x; simp⟩
  · intro e f h
    have hv : ∀ i, e (a.val i 1) = f (a.val i 1) := fun i =>
      LinearMap.congr_fun (congrFun (congrArg (fun z => z.val.val) h) i) 1
    apply LinearEquiv.toLinearMap_injective
    exact LinearMap.ext_on_range ((indec_iff _).mp a.property) hv
  · intro b
    have hh := Quotient.exact (ha.trans b.property.symm)
    obtain ⟨e,he⟩ := (iso_one _ _).mp hh
    exact ⟨e, Subtype.ext (Subtype.ext (funext he))⟩

private noncomputable def autLI :
    ((Fin m → K) ≃ₗ[K] (Fin m → K)) ≃
      {s : Fin m → Fin m → K // LinearIndependent K s} := by
  let e : ((Fin m → K) →ₗ[K] (Fin m → K)) ≃ Matrix (Fin m) (Fin m) K :=
    LinearMap.toMatrix'.toEquiv
  refine Equiv.ofBijective (fun f => ⟨e f.toLinearMap, ?_⟩) ⟨?_, ?_⟩
  · change LinearIndependent K (e f.toLinearMap).row
    have h : (e f.toLinearMap).mulVecLin = f.toLinearMap := Matrix.toLin'_toMatrix' _
    have hr : (e f.toLinearMap).rank = m := by
      unfold Matrix.rank
      rw [h, LinearEquiv.range, finrank_top]
      simp
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, Fintype.card_fin, hr]
  · intro f g h
    exact LinearEquiv.toLinearMap_injective (e.injective (congrArg Subtype.val h))
  · intro s
    have hr := s.property.rank_matrix
    have hsur : Function.Surjective (e.symm s.val) := by
      apply LinearMap.range_eq_top.mp
      apply eq_top_of_finrank_eq
      let M : Matrix (Fin m) (Fin m) K := Matrix.of s.val
      change finrank K (LinearMap.range M.mulVecLin) = _
      change M.rank = _ at hr
      simpa [Matrix.rank] using hr
    let f := LinearEquiv.ofBijective (e.symm s.val)
      ⟨(LinearMap.injective_iff_surjective).mpr hsur, hsur⟩
    exact ⟨f, Subtype.ext (e.apply_symm_apply s.val)⟩

end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_288838.main := by
  classical
  intro K _ _ n m
  let A := {a : KronRep K n 1 m // Indecomposable K a}
  let Q := Quotient (Setoid.comap (Subtype.val : A → KronRep K n 1 m) (isoSetoid K n 1 m))
  let f : A → Q := Quotient.mk _
  have hc : Nat.card A = Nat.card Q * Nat.card ((Fin m → K) ≃ₗ[K] (Fin m → K)) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun q => (fiberEquiv q).symm))
  by_cases h : m ≤ n
  · rw [Nat.card_congr repLI, card_linearIndependent (by simpa using h),
      Nat.card_congr autLI, card_linearIndependent (by simp)] at hc
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
    let q := Fintype.card K
    have hq : 0 < q := Fintype.card_pos
    have fact (k : ℕ) (hk : m ≤ k) :
        (∏ i : Fin m, (q ^ k - q ^ i.val)) =
          (∏ i : Fin m, q ^ i.val) * ∏ i : Fin m, (q ^ (k-i.val) - 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
      congr 2
      omega
    change _ * ∏ i ∈ Finset.range m, (q ^ (i+1)-1) =
      ∏ i ∈ Finset.range m, (q ^ (n-i)-1)
    rw [fact n h, fact m le_rfl] at hc
    have hp : 0 < ∏ i : Fin m, q ^ i.val := Finset.prod_pos fun i _ => pow_pos hq _
    have hc' : (∏ i : Fin m, (q ^ (n-i.val)-1)) =
        Nat.card Q * ∏ i : Fin m, (q ^ (m-i.val)-1) := by
      apply Nat.eq_of_mul_eq_mul_left hp
      simpa [mul_left_comm] using hc
    rw [← Fin.prod_univ_eq_prod_range]
    have hr : (∏ i : Fin m, (q ^ (m-i.val)-1)) =
        ∏ i : Fin m, (q ^ (i.val+1)-1) := by
      apply Fintype.prod_equiv (Fin.revPerm : Fin m ≃ Fin m)
      intro i
      congr 2
      simp [Fin.val_rev]
      omega
    rw [hr] at hc'
    rw [← Fin.prod_univ_eq_prod_range]
    exact hc'.symm
  · have hz : IsEmpty A := ⟨fun a => h (by
      simpa using (repLI a).property.fintype_card_le_finrank)⟩
    haveI : IsEmpty Q := ⟨fun x => hz.false x.out⟩
    change Nat.card Q * _ = _
    rw [Nat.card_of_isEmpty, zero_mul]
    symm
    apply Finset.prod_eq_zero (i := n)
    · simp; omega
    · simp

