import OMAStatements.S_mo_342482

/-!
# Proof of `mo-342482`: Field of Definition of Compatible Systems of Galois Representations
-/

namespace OMA.P_mo_342482

open OMA.S_mo_342482

/-! ## Section 1: Matrix algebra, Burnside basis, and trace-Gram descent -/

section TraceDescent

variable {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]

private lemma surj_of_inj_of_finrank_eq {K M₁ M₂ : Type} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [FiniteDimensional K M₁] [FiniteDimensional K M₂]
    {f : M₁ →ₗ[K] M₂} (hinj : Function.Injective f)
    (hfin : Module.finrank K M₁ = Module.finrank K M₂) :
    Function.Surjective f := by
  let e : M₂ ≃ₗ[K] M₁ := LinearEquiv.ofFinrankEq M₂ M₁ hfin.symm
  have hcomp_inj : Function.Injective (e.toLinearMap.comp f) := e.injective.comp hinj
  have hcomp_surj : Function.Surjective (e.toLinearMap.comp f) :=
    LinearMap.injective_iff_surjective.mp hcomp_inj
  intro y
  obtain ⟨x, hx⟩ := hcomp_surj (e y)
  exact ⟨x, e.injective hx⟩

private lemma map_two_ne_zero (h2E : (2 : E) ≠ 0) : (2 : L) ≠ 0 := by
  intro h2L
  apply h2E
  exact (algebraMap E L).injective (by rw [map_ofNat, map_zero, h2L])

private lemma gl_mul_inv {R : Type} [Field R] {m : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin m) R) :
    (P : Matrix (Fin m) (Fin m) R) * (P : Matrix (Fin m) (Fin m) R)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)

private lemma gl_inv_mul {R : Type} [Field R] {m : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin m) R) :
    (P : Matrix (Fin m) (Fin m) R)⁻¹ * (P : Matrix (Fin m) (Fin m) R) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)

private lemma exists_fin_basis_of_fd {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] :
    Nonempty (Module.Basis (Fin (Module.finrank F M)) F M) := by
  obtain ⟨I, _, hI_span, hI_lin⟩ := exists_linearIndependent F (Set.univ : Set M)
  have htop : Submodule.span F (Set.range (Subtype.val : I → M)) = ⊤ := by
    rw [Subtype.range_coe, hI_span, Submodule.span_univ]
  let bI : Module.Basis I F M := Module.Basis.mk hI_lin (by rw [htop])
  have hfinI : Finite I := Module.Finite.finite_basis bI
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = Module.finrank F M := (Module.finrank_eq_card_basis bI).symm
  exact ⟨bI.reindex (Fintype.equivFinOfCardEq hcard)⟩

private lemma finrank_range_add_ker_of_idem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (P : V →ₗ[F] V) (hP : ∀ v, P (P v) = P v) :
    Module.finrank F (LinearMap.range P) + Module.finrank F (LinearMap.ker P) =
      Module.finrank F V := by
  obtain ⟨b1⟩ := exists_fin_basis_of_fd (F := F) (M := LinearMap.range P)
  obtain ⟨b2⟩ := exists_fin_basis_of_fd (F := F) (M := LinearMap.ker P)
  let e : V ≃ₗ[F] (LinearMap.range P × LinearMap.ker P) :=
    { toFun := fun v => (⟨P v, ⟨v, rfl⟩⟩, ⟨v - P v, by
        rw [LinearMap.mem_ker, map_sub, hP, sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      map_add' := fun u v => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_add]
        · apply Subtype.ext; simp [map_add, sub_eq_add_neg]; abel
      map_smul' := fun c v => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_smul]
        · apply Subtype.ext; simp [map_smul, smul_sub]
      left_inv := fun v => by simp
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        rcases hx with ⟨v, rfl⟩
        rw [LinearMap.mem_ker] at hy
        apply Prod.ext
        · apply Subtype.ext; simp [map_add, hP, hy]
        · apply Subtype.ext; simp [map_add, hP, hy] }
  have hcard := Module.finrank_eq_card_basis ((b1.prod b2).map e.symm)
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard.symm

private lemma repAlgebra_toSubmodule_eq_span
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) :
    (repAlgebra E ρ).toSubmodule =
      Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
  apply le_antisymm
  · let S : Submodule E (Matrix (Fin n) (Fin n) L) :=
      Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L)))
    let SA : Subalgebra E (Matrix (Fin n) (Fin n) L) :=
      { S with
        one_mem' := Submodule.subset_span ⟨1, by simp⟩
        mul_mem' := fun {x y} hx hy => by
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨g, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨h, rfl⟩
              exact Submodule.subset_span ⟨g * h, by simp⟩
            · simp
            · intro a b _ _ ha hb; rw [mul_add]; exact S.add_mem ha hb
            · intro c a _ ha; rw [mul_smul_comm]; exact S.smul_mem c ha
          · simp
          · intro a b _ _ ha hb; rw [add_mul]; exact S.add_mem ha hb
          · intro c a _ ha; rw [smul_mul_assoc]; exact S.smul_mem c ha
        algebraMap_mem' := fun c => by
          rw [Algebra.algebraMap_eq_smul_one]
          exact S.smul_mem c (Submodule.subset_span ⟨1, by simp⟩) }
    exact Algebra.adjoin_le (S := SA) (fun x hx => Submodule.subset_span hx)
  · rw [Submodule.span_le]
    exact Algebra.subset_adjoin

private lemma trace_pairing_nondegenerate {M : Matrix (Fin n) (Fin n) L}
    (h : ∀ Y : Matrix (Fin n) (Fin n) L, Matrix.trace (Y * M) = 0) : M = 0 := by
  ext i j
  have h1 := h (Matrix.single j i (1 : L))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at h1
  have hsum : ∑ k : Fin n, ∑ l : Fin n, Matrix.single j i (1 : L) k l * M l k = M i j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro l _ hli
        simp [Matrix.single, Ne.symm hli]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro k _ hkj
      apply Finset.sum_eq_zero
      intro l _
      simp [Matrix.single, Ne.symm hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum] at h1
  exact h1

private lemma exists_group_basis (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) :
    ∃ (gs : Fin (n * n) → G) (bL : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L)),
      ∀ i : Fin (n * n), bL i = (ρ (gs i) : Matrix (Fin n) (Fin n) L) := by
  let S : Set (Matrix (Fin n) (Fin n) L) :=
    Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))
  obtain ⟨I, hI_sub, hI_span, hI_lin⟩ := exists_linearIndependent L S
  have htop : Submodule.span L (Set.range (Subtype.val : I → Matrix (Fin n) (Fin n) L)) = ⊤ := by
    rw [Subtype.range_coe, hI_span, hirr]
  let bI : Module.Basis I L (Matrix (Fin n) (Fin n) L) :=
    Module.Basis.mk hI_lin (by rw [htop])
  have hFD : FiniteDimensional L (Matrix (Fin n) (Fin n) L) :=
    Module.Finite.of_basis (Matrix.stdBasis L (Fin n) (Fin n))
  have hfinI : Finite I := Module.Finite.finite_basis bI
  let _ : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = n * n := by
    have h1 : Module.finrank L (Matrix (Fin n) (Fin n) L) = Fintype.card I :=
      Module.finrank_eq_card_basis bI
    have h2 : Module.finrank L (Matrix (Fin n) (Fin n) L) = n * n := by
      rw [Module.finrank_eq_card_basis (Matrix.stdBasis L (Fin n) (Fin n)),
        Fintype.card_prod, Fintype.card_fin]
    omega
  let e : I ≃ Fin (n * n) := Fintype.equivFinOfCardEq hcard
  let bL : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L) := bI.reindex e
  have hmem : ∀ i : Fin (n * n), bL i ∈ S := by
    intro i
    have : bL i = (e.symm i : Matrix (Fin n) (Fin n) L) := by
      simp [bL, bI]
    rw [this]
    exact hI_sub (e.symm i).2
  choose gs hgs using hmem
  exact ⟨gs, bL, fun i => (hgs i).symm⟩

private lemma trace_gram_descent (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (htr : HasTraceIn E ρ)
    (gs : Fin (n * n) → G)
    (bL : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L))
    (hbL : ∀ i : Fin (n * n), bL i = (ρ (gs i) : Matrix (Fin n) (Fin n) L)) :
    ∀ X : Matrix (Fin n) (Fin n) L,
      (∀ i : Fin (n * n), ∃ t : E, Matrix.trace (bL i * X) = algebraMap E L t) →
      ∀ j : Fin (n * n), ∃ c : E, bL.repr X j = algebraMap E L c := by
  choose trE htrE using fun (i j : Fin (n * n)) => htr (gs i * gs j)
  let TE : Matrix (Fin (n * n)) (Fin (n * n)) E := Matrix.of trE
  let TL : Matrix (Fin (n * n)) (Fin (n * n)) L := TE.map (algebraMap E L)
  have hTL_entry : ∀ i j : Fin (n * n), TL i j = Matrix.trace (bL i * bL j) := by
    intro i j
    simp only [TL, TE, Matrix.map_apply, Matrix.of_apply]
    rw [← htrE i j, hbL i, hbL j, map_mul, Units.val_mul]
  have hTL_inj : Function.Injective TL.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let X : Matrix (Fin n) (Fin n) L := ∑ j : Fin (n * n), c j • bL j
    have htr_bL : ∀ i : Fin (n * n), Matrix.trace (bL i * X) = 0 := by
      intro i
      have hi := congrFun hc i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      have hcalc : Matrix.trace (bL i * X) = ∑ j : Fin (n * n), TL i j * c j := by
        simp only [X, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hTL_entry i j, mul_comm]
      rw [hcalc, hi]
    have htr_all : ∀ Y : Matrix (Fin n) (Fin n) L, Matrix.trace (Y * X) = 0 := by
      intro Y
      rw [← bL.sum_repr Y, Finset.sum_mul, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.smul_mul, Matrix.trace_smul, htr_bL i, smul_zero]
    have hX0 : X = 0 := trace_pairing_nondegenerate htr_all
    have hlin := Fintype.linearIndependent_iff.mp bL.linearIndependent c hX0
    exact funext hlin
  have hTE_inj : Function.Injective TE.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hL : TL.mulVecLin (fun j => algebraMap E L (c j)) = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        TL, Matrix.map_apply] at hi ⊢
      have hmap : ∑ j : Fin (n * n), algebraMap E L (TE i j) * algebraMap E L (c j) =
          algebraMap E L (∑ j : Fin (n * n), TE i j * c j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
      rw [hmap, hi, map_zero]
    have h0 := (injective_iff_map_eq_zero _).mp hTL_inj _ hL
    ext j
    exact (algebraMap E L).injective (by simpa using congrFun h0 j)
  have hTE_surj : Function.Surjective TE.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hTE_inj
  intro X hX
  choose rhsE hrhsE using hX
  obtain ⟨cE, hcE⟩ := hTE_surj rhsE
  have hEq : TL.mulVecLin (fun j => algebraMap E L (cE j)) = TL.mulVecLin (bL.repr X) := by
    ext i
    have h1 : TL.mulVecLin (fun j => algebraMap E L (cE j)) i = algebraMap E L (rhsE i) := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, TL, Matrix.map_apply]
      have hmap : ∑ j : Fin (n * n), algebraMap E L (TE i j) * algebraMap E L (cE j) =
          algebraMap E L (∑ j : Fin (n * n), TE i j * cE j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul]
      rw [hmap]
      exact congrArg (algebraMap E L) (congrFun hcE i)
    have h2 : TL.mulVecLin (bL.repr X) i = Matrix.trace (bL i * X) := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      conv_rhs => rw [← bL.sum_repr X]
      simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hTL_entry i j, mul_comm]
    rw [h1, h2, hrhsE i]
  have hvec := hTL_inj hEq
  intro j
  exact ⟨cE j, (congrFun hvec j).symm⟩

private lemma repAlgebra_basis_of_trace (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ) :
    ∃ (bE : Module.Basis (Fin (n * n)) E (repAlgebra E ρ))
      (bL : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L)),
      ∀ i : Fin (n * n), (bE i : Matrix (Fin n) (Fin n) L) = bL i := by
  obtain ⟨gs, bL, hbL⟩ := exists_group_basis ρ hirr
  have hmem_bL : ∀ i : Fin (n * n), bL i ∈ repAlgebra E ρ := by
    intro i
    rw [hbL i]
    exact Algebra.subset_adjoin ⟨gs i, rfl⟩
  let vE : Fin (n * n) → repAlgebra E ρ := fun i => ⟨bL i, hmem_bL i⟩
  have hlinE : LinearIndependent E vE := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hL : ∑ i : Fin (n * n), algebraMap E L (c i) • bL i = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [vE, algebraMap_smul, Subalgebra.coe_zero] using hval
    have h0 := Fintype.linearIndependent_iff.mp bL.linearIndependent _ hL
    intro i
    exact (algebraMap E L).injective (by simpa using h0 i)
  have hspanE : ⊤ ≤ Submodule.span E (Set.range vE) := by
    intro x _
    have hx_mem : (x : Matrix (Fin n) (Fin n) L) ∈
        Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
      rw [← repAlgebra_toSubmodule_eq_span]
      exact x.2
    have htr_x : ∀ i : Fin (n * n),
        ∃ t : E, Matrix.trace (bL i * (x : Matrix (Fin n) (Fin n) L)) = algebraMap E L t := by
      intro i
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_mem
      · rintro _ ⟨g, rfl⟩
        rw [hbL i]
        obtain ⟨t, ht⟩ := htr (gs i * g)
        exact ⟨t, by simpa [map_mul, Units.val_mul] using ht⟩
      · exact ⟨0, by simp⟩
      · rintro a b _ _ ⟨ta, hta⟩ ⟨tb, htb⟩
        exact ⟨ta + tb, by rw [mul_add, Matrix.trace_add, hta, htb, map_add]⟩
      · rintro c a _ ⟨ta, hta⟩
        refine ⟨c * ta, ?_⟩
        rw [← algebraMap_smul L c a, Matrix.mul_smul, Matrix.trace_smul, hta, smul_eq_mul, map_mul]
    have hcoords := trace_gram_descent ρ htr gs bL hbL x.1 htr_x
    choose cE hcE using hcoords
    have hx_eq : x = ∑ j : Fin (n * n), cE j • vE j := by
      apply Subtype.ext
      calc (x : Matrix (Fin n) (Fin n) L)
          = ∑ j : Fin (n * n), bL.repr x.1 j • bL j := (bL.sum_repr x.1).symm
        _ = ∑ j : Fin (n * n), algebraMap E L (cE j) • bL j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hcE j]
        _ = (∑ j : Fin (n * n), cE j • vE j : repAlgebra E ρ).1 := by
            simp [vE, algebraMap_smul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bE : Module.Basis (Fin (n * n)) E (repAlgebra E ρ) := Module.Basis.mk hlinE hspanE
  exact ⟨bE, bL, fun i => by simp [bE, vE]⟩

private lemma repAlgebra_repr_eq
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}
    {bE : Module.Basis (Fin (n * n)) E (repAlgebra E ρ)}
    {bL : Module.Basis (Fin (n * n)) L (Matrix (Fin n) (Fin n) L)}
    (hb : ∀ i : Fin (n * n), (bE i : Matrix (Fin n) (Fin n) L) = bL i)
    (x : repAlgebra E ρ) (i : Fin (n * n)) :
    bL.repr (x : Matrix (Fin n) (Fin n) L) i = algebraMap E L (bE.repr x i) := by
  have hsum : (x : Matrix (Fin n) (Fin n) L) =
      ∑ j : Fin (n * n), algebraMap E L (bE.repr x j) • bL j := by
    calc (x : Matrix (Fin n) (Fin n) L)
        = ((∑ j : Fin (n * n), bE.repr x j • bE j : repAlgebra E ρ) : Matrix (Fin n) (Fin n) L) :=
          congrArg Subtype.val (bE.sum_repr x).symm
      _ = ∑ j : Fin (n * n), bE.repr x j • (bE j : Matrix (Fin n) (Fin n) L) := by
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      _ = ∑ j : Fin (n * n), algebraMap E L (bE.repr x j) • bL j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hb j, algebraMap_smul]
  rw [hsum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bL.repr_self,
      Finsupp.single_apply, if_pos rfl, mul_one]
  · intro j _ hji
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bL.repr_self,
      Finsupp.single_apply, if_neg hji, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma repAlgebra_linearIndependent_to_L
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → repAlgebra E ρ)
    (hf : LinearIndependent E f) :
    LinearIndependent L (fun k => (f k : Matrix (Fin n) (Fin n) L)) := by
  obtain ⟨bE, bL, hb⟩ := repAlgebra_basis_of_trace ρ hirr htr
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let ME : Matrix (Fin (n * n)) ι E := Matrix.of (fun i k => bE.repr (f k) i)
  let ML : Matrix (Fin (n * n)) ι L := ME.map (algebraMap E L)
  have hME_inj : Function.Injective ME.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have hsum : ∑ k : ι, d k • f k = 0 := by
      apply bE.repr.injective
      ext i
      have hi := congrFun hd i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ME, Matrix.of_apply,
        Pi.zero_apply] at hi
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply]
      simpa [mul_comm] using hi
    exact funext (Fintype.linearIndependent_iff.mp hf d hsum)
  have hML_c : ML.mulVecLin c = 0 := by
    ext i
    have hi := congrArg (fun M => bL.repr M i) hc
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] at hi
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ML, ME, Matrix.map_apply,
      Matrix.of_apply, Pi.zero_apply]
    have heq : ∑ k : ι, algebraMap E L (bE.repr (f k) i) * c k =
        ∑ k : ι, c k * bL.repr (f k : Matrix (Fin n) (Fin n) L) i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [repAlgebra_repr_eq hb (f k) i, mul_comm]
    rw [heq, hi]
  obtain ⟨LE_map, hLE⟩ := LinearMap.exists_leftInverse_of_injective ME.mulVecLin
    (LinearMap.ker_eq_bot.mpr hME_inj)
  let LE_mat : Matrix ι (Fin (n * n)) E := Matrix.of (fun k i => LE_map (Pi.single i 1) k)
  have hLE_vec : ∀ v : Fin (n * n) → E, LE_mat.mulVec v = LE_map v := by
    intro v
    have hv : v = ∑ i : Fin (n * n), v i • Pi.single i (1 : E) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    ext k
    simp only [Matrix.mulVec, dotProduct, LE_mat, Matrix.of_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hprodE : LE_mat * ME = 1 := by
    ext k l
    have h1 := congrFun (congrArg (fun g => g (Pi.single l (1 : E))) hLE) k
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] at h1
    have h2 : (LE_mat * ME) k l = (LE_mat.mulVec (ME.mulVec (Pi.single l 1))) k := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [hml]
      · intro hl; exact (hl (Finset.mem_univ l)).elim
    rw [h2, hLE_vec, h1, Matrix.one_apply, Pi.single_apply]
  have hprodL : LE_mat.map (algebraMap E L) * ML = 1 := by
    have hmap := congrArg (Matrix.map · (algebraMap E L)) hprodE
    simpa [ML, Matrix.map_mul, Matrix.map_one] using hmap
  have hc0 : c = 0 := by
    calc c = (1 : Matrix ι ι L).mulVec c := (Matrix.one_mulVec c).symm
      _ = (LE_mat.map (algebraMap E L) * ML).mulVec c := by rw [hprodL]
      _ = (LE_mat.map (algebraMap E L)).mulVec (ML.mulVec c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (LE_mat.map (algebraMap E L)).mulVec 0 := by rw [show ML.mulVec c = 0 from hML_c]
      _ = 0 := Matrix.mulVec_zero _
  intro k
  exact congrFun hc0 k

private lemma center_of_matrix_L {M : Matrix (Fin n) (Fin n) L}
    (hcomm : ∀ Y : Matrix (Fin n) (Fin n) L, M * Y = Y * M) :
    ∃ c : L, M = c • (1 : Matrix (Fin n) (Fin n) L) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    ext i; exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    refine ⟨M i0 i0, ?_⟩
    ext i j
    have h1 := congrFun (congrFun (hcomm (Matrix.single j i0 (1 : L))) i) i0
    simp only [Matrix.mul_apply] at h1
    have hlhs : ∑ k : Fin n, M i k * Matrix.single j i0 (1 : L) k i0 = M i j := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.single]
      · intro k _ hkj; simp [Matrix.single, Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hrhs : ∑ k : Fin n, Matrix.single j i0 (1 : L) i k * M k i0 =
        if i = j then M i0 i0 else 0 := by
      rw [Finset.sum_eq_single i0]
      · by_cases hij : i = j
        · subst hij; simp [Matrix.single]
        · simp [Matrix.single, hij, Ne.symm hij]
      · intro k _ hki0
        simp [Matrix.single, Ne.symm hki0]
      · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
    rw [hlhs, hrhs] at h1
    simp [Matrix.smul_apply, Matrix.one_apply, h1]

/-! ## Section 2: Part 1 — Brauer / Central Simple Algebra descent (arbitrary `n`) -/

private lemma skolem_noether_descent
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (φ : repAlgebra E ρ ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    IsConjugableInto E ρ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, fun _ => ⟨1, ?_⟩⟩
    ext i; exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let e : Fin n → Fin n → Matrix (Fin n) (Fin n) L :=
      fun i j => (φ.symm (Matrix.single i j (1 : E)) : Matrix (Fin n) (Fin n) L)
    have he_mul : ∀ i j k l : Fin n, e i j * e k l = if j = k then e i l else 0 := by
      intro i j k l
      have hE : Matrix.single i j (1 : E) * Matrix.single k l (1 : E) =
          if j = k then Matrix.single i l (1 : E) else 0 := by
        ext r c
        rw [Matrix.mul_apply]
        by_cases hjk : j = k
        · subst hjk
          rw [if_pos rfl, Finset.sum_eq_single j]
          · by_cases hri : i = r <;> by_cases hcl : l = c <;>
              simp [Matrix.single, hri, hcl]
          · intro m _ hmj; simp [Matrix.single, Ne.symm hmj]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · rw [if_neg hjk]
          apply Finset.sum_eq_zero
          intro m _
          by_cases hmj : j = m
          · subst hmj; simp [Matrix.single, Ne.symm hjk]
          · simp [Matrix.single, hmj]
      have hmap := congrArg (fun M => (φ.symm M : Matrix (Fin n) (Fin n) L)) hE
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, map_mul, Subalgebra.coe_mul] at hmap ⊢
        exact hmap
      · simp only [hjk, ↓reduceIte, map_mul, Subalgebra.coe_mul, map_zero,
          Subalgebra.coe_zero] at hmap ⊢
        exact hmap
    have he00_ne : e i0 i0 ≠ 0 := by
      intro h0
      have h1 : φ.symm (Matrix.single i0 i0 (1 : E)) = 0 := Subtype.ext h0
      have h2 : Matrix.single i0 i0 (1 : E) = 0 := by
        have := congrArg φ h1
        simpa using this
      have h3 := congrFun (congrFun h2 i0) i0
      simp [Matrix.single] at h3
    have hv0_ex : ∃ w : Fin n → L, (e i0 i0).mulVec w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply he00_ne
      ext r c
      have hc := congrFun (hall (Pi.single c 1)) r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hc
      rw [Finset.sum_eq_single c] at hc
      · simpa using hc
      · intro k _ hkc; simp [hkc]
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
    obtain ⟨w, hw⟩ := hv0_ex
    let v0 : Fin n → L := (e i0 i0).mulVec w
    let v : Fin n → Fin n → L := fun k => (e k i0).mulVec v0
    have hv_act : ∀ i j k : Fin n, (e i j).mulVec (v k) = if j = k then v i else 0 := by
      intro i j k
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, he_mul i j k i0]
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    have hv_lin : LinearIndependent L v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hact := congrArg (e i0 j).mulVec hc
      rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hact
      have hterm : ∀ k : Fin n, (e i0 j).mulVec (c k • v k) =
          if j = k then c j • v i0 else 0 := by
        intro k
        rw [Matrix.mulVec_smul, hv_act i0 j k]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]
      simp_rw [hterm] at hact
      have hsum : ∑ k : Fin n, (if j = k then c j • v i0 else 0) = c j • v i0 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hsum] at hact
      have hvi0 : v i0 = v0 := by
        dsimp only [v, v0]
        rw [Matrix.mulVec_mulVec, he_mul i0 i0 i0 i0, if_pos rfl]
      rw [hvi0] at hact
      exact (smul_eq_zero.mp hact).resolve_right hw
    let Q : Matrix (Fin n) (Fin n) L := Matrix.of (fun r k => v k r)
    have hQ_col : ∀ k : Fin n, Q.mulVec (Pi.single k 1) = v k := by
      intro k
      ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hmk; simp [hmk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hQ_inj : Function.Injective Q.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hsum : ∑ k : Fin n, c k • v k = 0 := by
        ext r
        have hr := congrFun hc r
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Q, Matrix.of_apply,
          Pi.zero_apply] at hr
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hr
      exact funext (Fintype.linearIndependent_iff.mp hv_lin c hsum)
    have hQ_surj : Function.Surjective Q.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hQ_inj
    let Qequiv : (Fin n → L) ≃ₗ[L] (Fin n → L) :=
      LinearEquiv.ofBijective Q.mulVecLin ⟨hQ_inj, hQ_surj⟩
    let Pmat : Matrix (Fin n) (Fin n) L := Matrix.of (fun r c => Qequiv.symm (Pi.single c 1) r)
    have hPmat_vec : ∀ u : Fin n → L, Pmat.mulVec u = Qequiv.symm u := by
      intro u
      have hu : u = ∑ c : Fin n, u c • Pi.single c (1 : L) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      ext r
      simp only [Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply, Finset.sum_apply,
        map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hPQ : Pmat * Q = 1 := by
      ext r c
      have h1 : (Pmat * Q).mulVec (Pi.single c 1) = Pi.single c 1 := by
        rw [← Matrix.mulVec_mulVec, hPmat_vec]
        exact Qequiv.symm_apply_apply (Pi.single c 1)
      have h2 := congrFun h1 r
      simp only [Matrix.mulVec, dotProduct] at h2
      rw [Finset.sum_eq_single c] at h2
      · simpa [Matrix.one_apply, Pi.single_apply] using h2
      · intro k _ hkc; simp [hkc]
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
    have hQP : Q * Pmat = 1 := by
      ext r c
      have h1 : (Q * Pmat).mulVec (Pi.single c 1) = Pi.single c 1 := by
        rw [← Matrix.mulVec_mulVec, hPmat_vec]
        exact Qequiv.apply_symm_apply (Pi.single c 1)
      have h2 := congrFun h1 r
      simp only [Matrix.mulVec, dotProduct] at h2
      rw [Finset.sum_eq_single c] at h2
      · simpa [Matrix.one_apply, Pi.single_apply] using h2
      · intro k _ hkc; simp [hkc]
      · intro hc'; exact (hc' (Finset.mem_univ c)).elim
    let P : Matrix.GeneralLinearGroup (Fin n) L :=
      { val := Pmat, inv := Q, val_inv := hPQ, inv_val := hQP }
    have hconj_e : ∀ i j : Fin n,
        Pmat * e i j * Q = Matrix.single i j (1 : L) := by
      intro i j
      have hmul : e i j * Q = Q * Matrix.single i j (1 : L) := by
        ext r k
        have h1 : (e i j * Q).mulVec (Pi.single k 1) =
            (Q * Matrix.single i j (1 : L)).mulVec (Pi.single k 1) := by
          rw [← Matrix.mulVec_mulVec, hQ_col k, hv_act i j k, ← Matrix.mulVec_mulVec]
          have hsk : (Matrix.single i j (1 : L)).mulVec (Pi.single k 1) =
              if j = k then Pi.single i 1 else 0 := by
            ext m
            simp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single k]
            · by_cases hjk : j = k
              · subst hjk
                by_cases hmi : i = m
                · subst hmi; simp [Matrix.single]
                · simp [Matrix.single, hmi, Ne.symm hmi]
              · simp [Matrix.single, hjk]
            · intro l _ hlk; simp [hlk]
            · intro hk'; exact (hk' (Finset.mem_univ k)).elim
          rw [hsk]
          by_cases hjk : j = k
          · simp [hjk, hQ_col i]
          · simp [hjk]
        have h2 := congrFun h1 r
        simp only [Matrix.mulVec, dotProduct] at h2
        rw [Finset.sum_eq_single k, Finset.sum_eq_single k] at h2
        · simpa using h2
        · intro l _ hlk; simp [hlk]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
        · intro l _ hlk; simp [hlk]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
      calc Pmat * e i j * Q = Pmat * (e i j * Q) := by rw [Matrix.mul_assoc]
        _ = Pmat * (Q * Matrix.single i j (1 : L)) := by rw [hmul]
        _ = (Pmat * Q) * Matrix.single i j (1 : L) := by rw [Matrix.mul_assoc]
        _ = Matrix.single i j (1 : L) := by rw [hPQ, Matrix.one_mul]
    have hconj_all : ∀ a : repAlgebra E ρ,
        Pmat * (a : Matrix (Fin n) (Fin n) L) * Q = (φ a).map (algebraMap E L) := by
      intro a
      have hM : φ a = ∑ i : Fin n, ∑ j : Fin n, (φ a i j) • Matrix.single i j (1 : E) := by
        ext r c
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single c]
          · simp [Matrix.single]
          · intro j _ hjc; simp [Matrix.single, hjc]
          · intro hc'; exact (hc' (Finset.mem_univ c)).elim
        · intro i _ hir
          apply Finset.sum_eq_zero
          intro j _
          simp [Matrix.single, hir]
        · intro hr'; exact (hr' (Finset.mem_univ r)).elim
      have ha_eq : (a : Matrix (Fin n) (Fin n) L) =
          ∑ i : Fin n, ∑ j : Fin n, algebraMap E L (φ a i j) • e i j := by
        have h1 : a = ∑ i : Fin n, ∑ j : Fin n, φ a i j • φ.symm (Matrix.single i j (1 : E)) := by
          have := congrArg φ.symm hM
          simp only [map_sum, map_smul, AlgEquiv.symm_apply_apply] at this
          exact this
        calc (a : Matrix (Fin n) (Fin n) L)
            = ((∑ i : Fin n, ∑ j : Fin n, φ a i j • φ.symm (Matrix.single i j (1 : E)) :
                repAlgebra E ρ) : Matrix (Fin n) (Fin n) L) := congrArg Subtype.val h1
          _ = ∑ i : Fin n, ∑ j : Fin n, φ a i j • e i j := by
              simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
          _ = ∑ i : Fin n, ∑ j : Fin n, algebraMap E L (φ a i j) • e i j := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [algebraMap_smul]
      rw [ha_eq]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
      simp_rw [hconj_e]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp [Matrix.single]
        · intro j _ hjc; simp [Matrix.single, hjc]
        · intro hc'; exact (hc' (Finset.mem_univ c)).elim
      · intro i _ hir
        apply Finset.sum_eq_zero
        intro j _
        simp [Matrix.single, hir]
      · intro hr'; exact (hr' (Finset.mem_univ r)).elim
    refine ⟨P, fun g => ?_⟩
    let ag : repAlgebra E ρ := ⟨(ρ g : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g, rfl⟩⟩
    let ag_inv : repAlgebra E ρ :=
      ⟨(ρ g⁻¹ : Matrix (Fin n) (Fin n) L), Algebra.subset_adjoin ⟨g⁻¹, rfl⟩⟩
    have hmul1 : ag * ag_inv = 1 := by
      apply Subtype.ext
      change (ρ g : Matrix (Fin n) (Fin n) L) * (ρ g⁻¹ : Matrix (Fin n) (Fin n) L) = 1
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have hmul2 : ag_inv * ag = 1 := by
      apply Subtype.ext
      change (ρ g⁻¹ : Matrix (Fin n) (Fin n) L) * (ρ g : Matrix (Fin n) (Fin n) L) = 1
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    let Mg : Matrix.GeneralLinearGroup (Fin n) E :=
      { val := φ ag
        inv := φ ag_inv
        val_inv := by rw [← map_mul, hmul1, map_one]
        inv_val := by rw [← map_mul, hmul2, map_one] }
    have hPinv : (P : Matrix (Fin n) (Fin n) L)⁻¹ = Q := by
      calc (P : Matrix (Fin n) (Fin n) L)⁻¹
          = (P : Matrix (Fin n) (Fin n) L)⁻¹ * ((P : Matrix (Fin n) (Fin n) L) * Q) := by
            rw [hPQ, Matrix.mul_one]
        _ = ((P : Matrix (Fin n) (Fin n) L)⁻¹ * (P : Matrix (Fin n) (Fin n) L)) * Q := by
            rw [Matrix.mul_assoc]
        _ = Q := by rw [gl_inv_mul P, Matrix.one_mul]
    exact ⟨Mg, by rw [hPinv]; exact hconj_all ag⟩

private theorem part1_brauer_descent :
    ∀ (n : ℕ) (E L G : Type) [Field E] [Field L] [Algebra E L] [Group G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L),
      IsAbsIrred ρ →
        (IsConjugableInto E ρ → HasTraceIn E ρ) ∧
        (HasTraceIn E ρ →
          Module.finrank E (repAlgebra E ρ) = n * n ∧
          (∀ x : repAlgebra E ρ,
            (∀ y : repAlgebra E ρ, x * y = y * x) ↔
              ∃ c : E, x = algebraMap E (repAlgebra E ρ) c) ∧
          (IsConjugableInto E ρ ↔
            Nonempty (repAlgebra E ρ ≃ₐ[E] Matrix (Fin n) (Fin n) E))) := by
  intro n E L G _ _ _ _ ρ hirr
  constructor
  · rintro ⟨P, hP⟩ g
    obtain ⟨M, hM⟩ := hP g
    refine ⟨Matrix.trace (M : Matrix (Fin n) (Fin n) E), ?_⟩
    have h1 : Matrix.trace ((P : Matrix (Fin n) (Fin n) L) *
        (ρ g : Matrix (Fin n) (Fin n) L) * (P⁻¹ : Matrix (Fin n) (Fin n) L)) =
        Matrix.trace (ρ g : Matrix (Fin n) (Fin n) L) := by
      rw [Matrix.trace_mul_cycle, gl_inv_mul P, Matrix.one_mul]
    rw [← h1, hM]
    simp [Matrix.trace, Matrix.diag, map_sum]
  · intro htr
    obtain ⟨bE, bL, hb⟩ := repAlgebra_basis_of_trace ρ hirr htr
    have hfin : Module.finrank E (repAlgebra E ρ) = n * n := by
      rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
    have hcenter : ∀ x : repAlgebra E ρ,
        (∀ y : repAlgebra E ρ, x * y = y * x) ↔
          ∃ c : E, x = algebraMap E (repAlgebra E ρ) c := by
      intro x
      constructor
      · intro hcomm
        have hcommL : ∀ Y : Matrix (Fin n) (Fin n) L,
            (x : Matrix (Fin n) (Fin n) L) * Y = Y * (x : Matrix (Fin n) (Fin n) L) := by
          intro Y
          rw [← bL.sum_repr Y, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          rw [← hb i]
          exact congrArg Subtype.val (hcomm (bE i))
        obtain ⟨cL, hcL⟩ := center_of_matrix_L hcommL
        by_cases hn : n = 0
        · subst hn
          refine ⟨0, Subtype.ext ?_⟩
          ext i; exact Fin.elim0 i
        · have h1ne : (1 : repAlgebra E ρ) ≠ 0 := by
            intro h0
            have h1 := congrFun (congrFun (congrArg Subtype.val h0) ⟨0, Nat.pos_of_ne_zero hn⟩)
              ⟨0, Nat.pos_of_ne_zero hn⟩
            simp at h1
          have hrep_ne : bE.repr 1 ≠ 0 := fun h0 => h1ne (bE.repr.injective (by simpa using h0))
          have hex : ∃ i : Fin (n * n), bE.repr 1 i ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hrep_ne (Finsupp.ext hall)
          obtain ⟨i, hi⟩ := hex
          have hx_i := repAlgebra_repr_eq hb x i
          have h1_i := repAlgebra_repr_eq hb 1 i
          have hcL_eq : cL * algebraMap E L (bE.repr 1 i) = algebraMap E L (bE.repr x i) := by
            have h1 := congrArg (fun M => bL.repr M i) hcL
            rw [Subalgebra.coe_one] at h1_i
            rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hx_i, h1_i] at h1
            exact h1.symm
          let c : E := bE.repr x i * (bE.repr 1 i)⁻¹
          have hcL_c : cL = algebraMap E L c := by
            have hneL : algebraMap E L (bE.repr 1 i) ≠ 0 :=
              (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hi
            calc cL = (cL * algebraMap E L (bE.repr 1 i)) * (algebraMap E L (bE.repr 1 i))⁻¹ := by
                    rw [mul_inv_cancel_right₀ hneL]
              _ = algebraMap E L (bE.repr x i) * (algebraMap E L (bE.repr 1 i))⁻¹ := by
                    rw [hcL_eq]
              _ = algebraMap E L c := by simp [c, map_mul, map_inv₀]
          refine ⟨c, Subtype.ext ?_⟩
          rw [hcL, hcL_c, algebraMap_smul, Subalgebra.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one]
      · rintro ⟨c, rfl⟩ y
        exact Algebra.commutes c y
    have hconj_iff : IsConjugableInto E ρ ↔
        Nonempty (repAlgebra E ρ ≃ₐ[E] Matrix (Fin n) (Fin n) E) := by
      constructor
      · rintro ⟨P, hP⟩
        have hmem_range : ∀ a : repAlgebra E ρ,
            ∃ M : Matrix (Fin n) (Fin n) E,
              (P : Matrix (Fin n) (Fin n) L) * (a : Matrix (Fin n) (Fin n) L) *
                (P⁻¹ : Matrix (Fin n) (Fin n) L) = M.map (algebraMap E L) := by
          intro a
          have ha : (a : Matrix (Fin n) (Fin n) L) ∈
              Submodule.span E (Set.range (fun g : G => (ρ g : Matrix (Fin n) (Fin n) L))) := by
            rw [← repAlgebra_toSubmodule_eq_span]; exact a.2
          refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
          · rintro _ ⟨g, rfl⟩
            obtain ⟨M, hM⟩ := hP g
            exact ⟨(M : Matrix (Fin n) (Fin n) E), hM⟩
          · exact ⟨0, by simp⟩
          · rintro x y _ _ ⟨Mx, hMx⟩ ⟨My, hMy⟩
            refine ⟨Mx + My, ?_⟩
            rw [mul_add, add_mul, hMx, hMy]
            ext r col
            simp [Matrix.map_apply]
          · rintro c x _ ⟨Mx, hMx⟩
            refine ⟨c • Mx, ?_⟩
            rw [Matrix.mul_smul, Matrix.smul_mul, hMx]
            ext r col
            rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply,
              smul_eq_mul, map_mul, Algebra.smul_def]
        choose φFun hφFun using hmem_range
        have hmap_inj : Function.Injective (Matrix.map · (algebraMap E L) :
            Matrix (Fin n) (Fin n) E → Matrix (Fin n) (Fin n) L) := by
          intro M₁ M₂ h
          ext r c
          exact (algebraMap E L).injective (congrFun (congrFun h r) c)
        have hmap_add : ∀ A B : Matrix (Fin n) (Fin n) E,
            (A + B).map (algebraMap E L) = A.map (algebraMap E L) + B.map (algebraMap E L) :=
          fun A B => by ext r col; simp [Matrix.map_apply]
        have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) E,
            (A * B).map (algebraMap E L) = A.map (algebraMap E L) * B.map (algebraMap E L) :=
          fun A B => by ext r col; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
        have hP_inv_mul : (P⁻¹ : Matrix (Fin n) (Fin n) L) * (P : Matrix (Fin n) (Fin n) L) = 1 :=
          gl_inv_mul P
        have hP_mul_inv : (P : Matrix (Fin n) (Fin n) L) * (P⁻¹ : Matrix (Fin n) (Fin n) L) = 1 :=
          gl_mul_inv P
        let φHom : repAlgebra E ρ →ₐ[E] Matrix (Fin n) (Fin n) E :=
          { toFun := φFun
            map_one' := hmap_inj (by
              dsimp only
              rw [← hφFun 1, Subalgebra.coe_one, Matrix.mul_one, hP_mul_inv]
              ext r col; simp [Matrix.map_apply, Matrix.one_apply])
            map_mul' := fun x y => hmap_inj (by
              dsimp only
              rw [← hφFun (x * y), hmap_mul, ← hφFun x, ← hφFun y]
              simp only [Subalgebra.coe_mul]
              calc (P : Matrix (Fin n) (Fin n) L) * (x.1 * y.1) * (P⁻¹ : Matrix (Fin n) (Fin n) L)
                  = (P : Matrix (Fin n) (Fin n) L) * x.1 *
                    ((P⁻¹ : Matrix (Fin n) (Fin n) L) * (P : Matrix (Fin n) (Fin n) L)) *
                    y.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L) := by
                    rw [hP_inv_mul, Matrix.mul_one]
                    simp only [Matrix.mul_assoc]
                _ = ((P : Matrix (Fin n) (Fin n) L) * x.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L)) *
                    ((P : Matrix (Fin n) (Fin n) L) * y.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L)) := by
                    simp only [Matrix.mul_assoc])
            map_zero' := hmap_inj (by
              dsimp only
              rw [← hφFun 0, Subalgebra.coe_zero, Matrix.mul_zero, Matrix.zero_mul]
              ext r col; simp [Matrix.map_apply])
            map_add' := fun x y => hmap_inj (by
              dsimp only
              rw [← hφFun (x + y), hmap_add, ← hφFun x, ← hφFun y, Subalgebra.coe_add,
                mul_add, add_mul])
            commutes' := fun c => hmap_inj (by
              dsimp only
              rw [← hφFun (algebraMap E (repAlgebra E ρ) c), Subalgebra.coe_algebraMap,
                Algebra.algebraMap_eq_smul_one,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP_mul_inv]
              ext r col
              rw [Matrix.smul_apply, Matrix.map_apply,
                Algebra.algebraMap_eq_smul_one (R := E) (A := Matrix (Fin n) (Fin n) E),
                Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply, smul_eq_mul]
              by_cases hrc : r = col
              · subst hrc
                rw [if_pos rfl, if_pos rfl, Algebra.smul_def, mul_one, mul_one]
              · rw [if_neg hrc, if_neg hrc, smul_zero, mul_zero, map_zero]) }
        have hφ_inj : Function.Injective φHom := by
          intro x y hxy
          have h1 : (P : Matrix (Fin n) (Fin n) L) * x.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L) =
              (P : Matrix (Fin n) (Fin n) L) * y.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L) := by
            rw [hφFun x, hφFun y, show φFun x = φFun y from hxy]
          apply Subtype.ext
          calc x.1 = (P⁻¹ : Matrix (Fin n) (Fin n) L) *
                ((P : Matrix (Fin n) (Fin n) L) * x.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L)) *
                (P : Matrix (Fin n) (Fin n) L) := by
                simp only [Matrix.mul_assoc]
                rw [hP_inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul]
            _ = (P⁻¹ : Matrix (Fin n) (Fin n) L) *
                ((P : Matrix (Fin n) (Fin n) L) * y.1 * (P⁻¹ : Matrix (Fin n) (Fin n) L)) *
                (P : Matrix (Fin n) (Fin n) L) := by rw [h1]
            _ = y.1 := by
                simp only [Matrix.mul_assoc]
                rw [hP_inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, hP_inv_mul, Matrix.one_mul]
        have : FiniteDimensional E (repAlgebra E ρ) := Module.Finite.of_basis bE
        have hfin_eq : Module.finrank E (repAlgebra E ρ) =
            Module.finrank E (Matrix (Fin n) (Fin n) E) := by
          rw [hfin, Module.finrank_eq_card_basis (Matrix.stdBasis E (Fin n) (Fin n)),
            Fintype.card_prod, Fintype.card_fin]
        have hφ_surj : Function.Surjective φHom :=
          surj_of_inj_of_finrank_eq (f := φHom.toLinearMap) hφ_inj hfin_eq
        exact ⟨AlgEquiv.ofBijective φHom ⟨hφ_inj, hφ_surj⟩⟩
      · rintro ⟨φ⟩
        exact skolem_noether_descent ρ φ
    exact ⟨hfin, hcenter, hconj_iff⟩

end TraceDescent

/-! ## Section 3: Part 2 — Rank-1 idempotent descent and odd `n = 2` vanishing (`S = ∅`) -/

section RankOneIdempotent

private def rightMulE {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (eA : repAlgebra E ρ) :
    repAlgebra E ρ →ₗ[E] repAlgebra E ρ :=
  { toFun := fun a => a * eA
    map_add' := fun a b => add_mul a b eA
    map_smul' := fun c a => smul_mul_assoc c a eA }

private def rightMulL {n : ℕ} {L : Type} [Field L] (e : Matrix (Fin n) (Fin n) L) :
    Matrix (Fin n) (Fin n) L →ₗ[L] Matrix (Fin n) (Fin n) L :=
  { toFun := fun X => X * e
    map_add' := fun X Y => add_mul X Y e
    map_smul' := fun c X => smul_mul_assoc c X e }

private lemma finrank_range_rightMulL {n : ℕ} {L : Type} [Field L]
    (u w : Fin n → L) (hwu : dotProduct w u = 1) :
    Module.finrank L (LinearMap.range (rightMulL (Matrix.of (fun i j => u i * w j)))) = n := by
  let ψ : (Fin n → L) →ₗ[L] Matrix (Fin n) (Fin n) L :=
    { toFun := fun v => Matrix.of (fun i j => v i * w j)
      map_add' := fun v₁ v₂ => by ext i j; simp [add_mul]
      map_smul' := fun c v => by ext i j; simp [mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hw_ne : ∃ j : Fin n, w j ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : dotProduct w u = 0 := by simp [dotProduct, hall]
      rw [hwu] at h0
      exact one_ne_zero h0
    obtain ⟨j, hj⟩ := hw_ne
    ext i
    have hij := congrFun (congrFun hv i) j
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.zero_apply] at hij
    exact (mul_eq_zero.mp hij).resolve_right hj
  have hrange_eq : LinearMap.range (rightMulL (Matrix.of (fun i j => u i * w j))) =
      LinearMap.range ψ := by
    apply le_antisymm
    · rintro _ ⟨X, rfl⟩
      refine ⟨X.mulVec u, ?_⟩
      ext i j
      simp only [ψ, rightMulL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rintro _ ⟨v, rfl⟩
      refine ⟨Matrix.of (fun i j => v i * w j), ?_⟩
      ext i j
      simp only [rightMulL, ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        Matrix.mul_apply]
      calc ∑ k : Fin n, v i * w k * (u k * w j)
          = v i * (∑ k : Fin n, w k * u k) * w j := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = v i * w j := by
            change v i * (dotProduct w u) * w j = v i * w j
            rw [hwu, mul_one]
  rw [hrange_eq, (LinearEquiv.ofInjective ψ hψ_inj).finrank_eq.symm, Module.finrank_fin_fun]

private lemma finrank_range_rightMulE
    {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (u w : Fin n → L) (hwu : dotProduct w u = 1)
    (he_idem : Matrix.of (fun i j => u i * w j) * Matrix.of (fun i j => u i * w j) =
      Matrix.of (fun i j => u i * w j))
    (eA : repAlgebra E ρ) (heA : eA.1 = Matrix.of (fun i j => u i * w j)) :
    Module.finrank E (LinearMap.range (rightMulE ρ eA)) = n := by
  obtain ⟨bE, bL, _⟩ := repAlgebra_basis_of_trace ρ hirr htr
  have : FiniteDimensional E (repAlgebra E ρ) := Module.Finite.of_basis bE
  have : FiniteDimensional L (Matrix (Fin n) (Fin n) L) := Module.Finite.of_basis bL
  let Re := rightMulE ρ eA
  let ReL := rightMulL eA.1
  have hfin_ReL : Module.finrank L (LinearMap.range ReL) = n := by
    change Module.finrank L (LinearMap.range (rightMulL eA.1)) = n
    rw [heA]
    exact finrank_range_rightMulL u w hwu
  have hfin_Ve_le : Module.finrank E (LinearMap.range Re) ≤ Module.finrank L (LinearMap.range ReL) := by
    let k := Module.finrank E (LinearMap.range Re)
    obtain ⟨bv⟩ := exists_fin_basis_of_fd (F := E) (M := LinearMap.range Re)
    have hlinL : LinearIndependent L (fun i : Fin k => ((bv i).1 : Matrix (Fin n) (Fin n) L)) :=
      repAlgebra_linearIndependent_to_L ρ hirr htr (fun i => (bv i).1)
        (bv.linearIndependent.map' (LinearMap.range Re).subtype (Submodule.ker_subtype _))
    have hmemL : ∀ i : Fin k, ((bv i).1 : Matrix (Fin n) (Fin n) L) ∈ LinearMap.range ReL := by
      intro i
      rcases (bv i).2 with ⟨a, ha⟩
      exact ⟨a.1, congrArg Subtype.val ha⟩
    let fv : Fin k → LinearMap.range ReL :=
      fun i => ⟨((bv i).1 : Matrix (Fin n) (Fin n) L), hmemL i⟩
    have hlinL' : LinearIndependent L fv := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact Fintype.linearIndependent_iff.mp hlinL c
        (by simpa [fv, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hc)
    have hle := hlinL'.fintype_card_le_finrank
    simpa [k] using hle
  have hfin_ker_le : Module.finrank E (LinearMap.ker Re) ≤ Module.finrank L (LinearMap.ker ReL) := by
    let k := Module.finrank E (LinearMap.ker Re)
    obtain ⟨bk⟩ := exists_fin_basis_of_fd (F := E) (M := LinearMap.ker Re)
    have hlinL : LinearIndependent L (fun i : Fin k => ((bk i).1 : Matrix (Fin n) (Fin n) L)) :=
      repAlgebra_linearIndependent_to_L ρ hirr htr (fun i => (bk i).1)
        (bk.linearIndependent.map' (LinearMap.ker Re).subtype (Submodule.ker_subtype _))
    have hmemL : ∀ i : Fin k, ((bk i).1 : Matrix (Fin n) (Fin n) L) ∈ LinearMap.ker ReL := by
      intro i
      exact congrArg Subtype.val (bk i).2
    let fk : Fin k → LinearMap.ker ReL :=
      fun i => ⟨((bk i).1 : Matrix (Fin n) (Fin n) L), hmemL i⟩
    have hlinL' : LinearIndependent L fk := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      exact Fintype.linearIndependent_iff.mp hlinL c
        (by simpa [fk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hc)
    have hle := hlinL'.fintype_card_le_finrank
    simpa [k] using hle
  have heA_idem : eA * eA = eA := Subtype.ext (by change eA.1 * eA.1 = eA.1; rw [heA, he_idem])
  have hrkE := finrank_range_add_ker_of_idem Re (fun a => by
    change (a * eA) * eA = a * eA; rw [mul_assoc, heA_idem])
  have hrkL := finrank_range_add_ker_of_idem ReL (fun X => by
    change (X * eA.1) * eA.1 = X * eA.1; rw [Matrix.mul_assoc, heA, he_idem])
  have hdimE : Module.finrank E (repAlgebra E ρ) = n * n := by
    rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
  have hdimL : Module.finrank L (Matrix (Fin n) (Fin n) L) = n * n := by
    rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
  change Module.finrank E (LinearMap.range Re) = n
  omega

private def leftMulAlgHom
    {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L) (eA : repAlgebra E ρ) :
    repAlgebra E ρ →ₐ[E] Module.End E (LinearMap.range (rightMulE ρ eA)) :=
  { toFun := fun a =>
      { toFun := fun x => ⟨a * x.1, by
          rcases x.2 with ⟨y, hy⟩
          exact ⟨a * y, by simp [rightMulE, ← hy, mul_assoc]⟩⟩
        map_add' := fun x y => Subtype.ext (mul_add a x.1 y.1)
        map_smul' := fun c x => Subtype.ext (mul_smul_comm c a x.1) }
    map_one' := LinearMap.ext fun x => Subtype.ext (one_mul x.1)
    map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (mul_assoc a b x.1)
    map_zero' := LinearMap.ext fun x => Subtype.ext (zero_mul x.1)
    map_add' := fun a b => LinearMap.ext fun x => Subtype.ext (add_mul a b x.1)
    commutes' := fun c => LinearMap.ext fun x => Subtype.ext (by
      change algebraMap E (repAlgebra E ρ) c * x.1 = c • x.1
      rw [Algebra.smul_def]) }

private lemma leftMulAlgHom_injective
    {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (u w : Fin n → L) (hwu : dotProduct w u = 1)
    (eA : repAlgebra E ρ) (heA : eA.1 = Matrix.of (fun i j => u i * w j))
    (bVe : Module.Basis (Fin n) E (LinearMap.range (rightMulE ρ eA))) :
    Function.Injective (leftMulAlgHom ρ eA) := by
  let Ve := LinearMap.range (rightMulE ρ eA)
  let ReL := rightMulL eA.1
  have hfin_ReL : Module.finrank L (LinearMap.range ReL) = n := by
    change Module.finrank L (LinearMap.range (rightMulL eA.1)) = n
    rw [heA]
    exact finrank_range_rightMulL u w hwu
  have hlinE : LinearIndependent E (fun i : Fin n => (bVe i).1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j : Fin n, c j • bVe j = 0 := by
      apply Subtype.ext
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hc
    have hrepr := congrArg (fun v => bVe.repr v i) hsum
    simpa [map_sum, map_smul, bVe.repr_self, Finsupp.single_apply] using hrepr
  have hlinL : LinearIndependent L (fun i : Fin n => ((bVe i).1 : Matrix (Fin n) (Fin n) L)) :=
    repAlgebra_linearIndependent_to_L ρ hirr htr (fun i => (bVe i).1) hlinE
  have hmemL : ∀ i : Fin n, ((bVe i).1 : Matrix (Fin n) (Fin n) L) ∈ LinearMap.range ReL := by
    intro i
    rcases (bVe i).2 with ⟨y, hy⟩
    exact ⟨y.1, congrArg Subtype.val hy⟩
  let fv : Fin n → LinearMap.range ReL :=
    fun i => ⟨((bVe i).1 : Matrix (Fin n) (Fin n) L), hmemL i⟩
  have hlinL' : LinearIndependent L fv := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact Fintype.linearIndependent_iff.mp hlinL c
      (by simpa [fv, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val hc)
  have hspan_ReL : Submodule.span L (Set.range fv) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlinL', Fintype.card_fin, hfin_ReL]
  rw [injective_iff_map_eq_zero]
  intro a ha
  have ha_ReL : ∀ Y ∈ LinearMap.range ReL, a.1 * Y = 0 := by
    intro Y hY
    have hmem : (⟨Y, hY⟩ : LinearMap.range ReL) ∈ Submodule.span L (Set.range fv) := by
      rw [hspan_ReL]; trivial
    refine Submodule.span_induction (p := fun Z _ => a.1 * Z.1 = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩
      have h0 := congrArg (fun f : Module.End E Ve => (f (bVe i)).1.1) ha
      simpa [leftMulAlgHom, fv] using h0
    · simp
    · intro x y _ _ hx hy
      change a.1 * (x.1 + y.1) = 0
      rw [mul_add, hx, hy, add_zero]
    · intro c x _ hx
      change a.1 * (c • x.1) = 0
      rw [Matrix.mul_smul, hx, smul_zero]
  have hw_ne : ∃ j : Fin n, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : dotProduct w u = 0 := by simp [dotProduct, hall]
    rw [hwu] at h0
    exact one_ne_zero h0
  obtain ⟨j0, hj0⟩ := hw_ne
  apply Subtype.ext
  ext r k
  have hY_mem : Matrix.of (fun i j => Pi.single (M := fun _ => L) k (1 : L) i * w j) ∈
      LinearMap.range ReL := by
    refine ⟨Matrix.of (fun i j => Pi.single (M := fun _ => L) k (1 : L) i * w j), ?_⟩
    ext i j
    simp only [ReL, rightMulL, heA, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_apply]
    calc ∑ m : Fin n, Pi.single (M := fun _ => L) k (1 : L) i * w m * (u m * w j)
        = Pi.single (M := fun _ => L) k (1 : L) i * (∑ m : Fin n, w m * u m) * w j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = Pi.single (M := fun _ => L) k (1 : L) i * w j := by
          change Pi.single (M := fun _ => L) k (1 : L) i * (dotProduct w u) * w j = _
          rw [hwu, mul_one]
  have haY := congrFun (congrFun (ha_ReL _ hY_mem) r) j0
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] at haY
  rw [Finset.sum_eq_single k] at haY
  · simp only [Pi.single_eq_same, one_mul] at haY
    exact (mul_eq_zero.mp haY).resolve_right hj0
  · intro m _ hmk; simp [hmk]
  · intro hk'; exact (hk' (Finset.mem_univ k)).elim

private lemma rank_one_idempotent_descent
    {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (e : Matrix (Fin n) (Fin n) L) (he_mem : e ∈ repAlgebra E ρ)
    (he_r1 : IsRankOneIdempotent e) :
    IsConjugableInto E ρ := by
  rcases he_r1 with ⟨he_idem, u, w, hwu, rfl⟩
  let eA : repAlgebra E ρ := ⟨Matrix.of (fun i j => u i * w j), he_mem⟩
  obtain ⟨bE, _, _⟩ := repAlgebra_basis_of_trace ρ hirr htr
  have : FiniteDimensional E (repAlgebra E ρ) := Module.Finite.of_basis bE
  have hfin_Ve : Module.finrank E (LinearMap.range (rightMulE ρ eA)) = n :=
    finrank_range_rightMulE ρ hirr htr u w hwu he_idem eA rfl
  obtain ⟨bVe0⟩ := exists_fin_basis_of_fd (F := E) (M := LinearMap.range (rightMulE ρ eA))
  let bVe : Module.Basis (Fin n) E (LinearMap.range (rightMulE ρ eA)) :=
    bVe0.reindex (finCongr hfin_Ve)
  have hlam_inj : Function.Injective (leftMulAlgHom ρ eA) :=
    leftMulAlgHom_injective ρ hirr htr u w hwu eA rfl bVe
  let endEquiv : Module.End E (LinearMap.range (rightMulE ρ eA)) ≃ₐ[E] Matrix (Fin n) (Fin n) E :=
    LinearMap.toMatrixAlgEquiv bVe
  let φHom : repAlgebra E ρ →ₐ[E] Matrix (Fin n) (Fin n) E :=
    endEquiv.toAlgHom.comp (leftMulAlgHom ρ eA)
  have hφ_inj : Function.Injective φHom := endEquiv.injective.comp hlam_inj
  have hfin_eq : Module.finrank E (repAlgebra E ρ) =
      Module.finrank E (Matrix (Fin n) (Fin n) E) := by
    rw [Module.finrank_eq_card_basis bE, Fintype.card_fin,
      Module.finrank_eq_card_basis (Matrix.stdBasis E (Fin n) (Fin n)),
      Fintype.card_prod, Fintype.card_fin]
  have hφ_surj : Function.Surjective φHom :=
    surj_of_inj_of_finrank_eq (f := φHom.toLinearMap) hφ_inj hfin_eq
  exact skolem_noether_descent ρ (AlgEquiv.ofBijective φHom ⟨hφ_inj, hφ_surj⟩)

private lemma rank_one_of_involution_fin2
    {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L)
    (h2E : (2 : E) ≠ 0) (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (C : Matrix (Fin 2) (Fin 2) L) (hC_mem : C ∈ repAlgebra E ρ)
    (hC_sq : C * C = 1) (hC_tr : Matrix.trace C = 0) :
    IsConjugableInto E ρ := by
  have h2L : (2 : L) ≠ 0 := map_two_ne_zero h2E
  let e : Matrix (Fin 2) (Fin 2) L := (2 : E)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) L) + C)
  have he_mem : e ∈ repAlgebra E ρ :=
    Subalgebra.smul_mem _ (Subalgebra.add_mem _ (Subalgebra.one_mem _) hC_mem) _
  have he_eq : e = (2 : L)⁻¹ • ((1 : Matrix (Fin 2) (Fin 2) L) + C) := by
    rw [show e = (algebraMap E L (2 : E)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) L) + C) from
      (algebraMap_smul L (2 : E)⁻¹ _).symm]
    simp only [map_inv₀, map_ofNat]
  have he_idem : e * e = e := by
    rw [he_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq : ((1 : Matrix (Fin 2) (Fin 2) L) + C) * (1 + C) = (2 : L) • (1 + C) := by
      calc ((1 : Matrix (Fin 2) (Fin 2) L) + C) * (1 + C)
          = 1 + C + C + C * C := by noncomm_ring
        _ = 1 + C + C + 1 := by rw [hC_sq]
        _ = (2 : L) • (1 + C) := by
          ext r c
          simp [Matrix.smul_apply]
          ring
    rw [hsq, smul_smul]
    congr 1
    field_simp [h2L]
  let a : L := C 0 0
  let b : L := C 0 1
  let d : L := C 1 0
  have h11 : C 1 1 = -a := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hC_tr
    exact eq_neg_of_add_eq_zero_right hC_tr
  have hsq00 : a * a + b * d = 1 := by
    have h0 := congrFun (congrFun hC_sq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h0
    exact h0
  have he_entries : e 0 0 = (1 + a) / 2 ∧ e 0 1 = b / 2 ∧ e 1 0 = d / 2 ∧ e 1 1 = (1 - a) / 2 := by
    rw [he_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [a, b, d, h11, div_eq_inv_mul, sub_eq_add_neg]
  have hr1 : IsRankOneIdempotent e := by
    refine ⟨he_idem, ?_⟩
    by_cases ha : 1 + a = 0
    · have ha_val : a = -1 := eq_neg_of_add_eq_zero_right ha
      have hbd : b * d = 0 := by
        rw [ha_val] at hsq00
        calc b * d = ((-1 : L) * (-1) + b * d) - 1 := by ring
          _ = 1 - 1 := by rw [hsq00]
          _ = 0 := sub_self 1
      by_cases hb0 : b = 0
      · refine ⟨![0, 1], ![d / 2, 1], ?_, ?_⟩
        · simp [dotProduct, Fin.sum_univ_two]
        · ext r c
          fin_cases r <;> fin_cases c
          · simp [he_entries.1, ha_val]
          · simp [he_entries.2.1, hb0]
          · simp [he_entries.2.2.1]
          · simp [he_entries.2.2.2, ha_val]; field_simp [h2L]; ring
      · have hd0 : d = 0 := (mul_eq_zero.mp hbd).resolve_left hb0
        refine ⟨![b / 2, 1], ![0, 1], ?_, ?_⟩
        · simp [dotProduct, Fin.sum_univ_two]
        · ext r c
          fin_cases r <;> fin_cases c
          · simp [he_entries.1, ha_val]
          · simp [he_entries.2.1]
          · simp [he_entries.2.2.1, hd0]
          · simp [he_entries.2.2.2, ha_val]; field_simp [h2L]; ring
    · refine ⟨![1 + a, d], ![(2 : L)⁻¹, b / (2 * (1 + a))], ?_, ?_⟩
      · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [h2L, ha]
        calc (1 + a) ^ 2 + b * d = (a * a + b * d) + 1 + 2 * a := by ring
          _ = 1 + 1 + 2 * a := by rw [hsq00]
          _ = 2 * (1 + a) := by ring
      · ext r c
        fin_cases r <;> fin_cases c
        · change e 0 0 = _; rw [he_entries.1]; simp; field_simp [h2L]
        · change e 0 1 = _; rw [he_entries.2.1]; simp; field_simp [h2L, ha]
        · change e 1 0 = _; rw [he_entries.2.2.1]; simp; field_simp [h2L]
        · change e 1 1 = _; rw [he_entries.2.2.2]; simp; field_simp [h2L, ha]
          calc (1 - a) * (1 + a) = 1 - a * a := by ring
            _ = (a * a + b * d) - a * a := by rw [hsq00]
            _ = d * b := by ring
  exact rank_one_idempotent_descent ρ hirr htr e he_mem hr1

private theorem part2_idempotent_and_odd :
    (∀ (n : ℕ) (E L G : Type) [Field E] [Field L] [Algebra E L] [Group G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin n) L),
      IsAbsIrred ρ → HasTraceIn E ρ →
        (∃ e ∈ repAlgebra E ρ, IsRankOneIdempotent e) →
        IsConjugableInto E ρ) ∧
    (∀ (E L G : Type) [Field E] [Field L] [Algebra E L] [Group G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L),
      (2 : E) ≠ 0 → IsAbsIrred ρ → HasTraceIn E ρ →
        (∃ c : G, ρ c * ρ c = 1 ∧ Matrix.trace (ρ c : Matrix (Fin 2) (Fin 2) L) = 0) →
        IsConjugableInto E ρ) ∧
    (∀ (Λ G : Type) [Group G]
      (E L : Λ → Type) [∀ l, Field (E l)] [∀ l, Field (L l)] [∀ l, Algebra (E l) (L l)]
      (ρ : ∀ l, G →* Matrix.GeneralLinearGroup (Fin 2) (L l)),
      (∀ l, (2 : E l) ≠ 0) →
      (∀ l, IsAbsIrred (ρ l)) →
      (∀ l, HasTraceIn (E l) (ρ l)) →
      (∃ c : G, ∀ l, ρ l c * ρ l c = 1 ∧
        Matrix.trace (ρ l c : Matrix (Fin 2) (Fin 2) (L l)) = 0) →
      obstructionSet E L ρ = ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n E L G _ _ _ _ ρ hirr htr ⟨e, he_mem, he_r1⟩
    exact rank_one_idempotent_descent ρ hirr htr e he_mem he_r1
  · rintro E L G _ _ _ _ ρ h2E hirr htr ⟨c, hc_sq, hc_tr⟩
    have hC_sq : (ρ c : Matrix (Fin 2) (Fin 2) L) * (ρ c : Matrix (Fin 2) (Fin 2) L) = 1 := by
      rw [← Units.val_mul, hc_sq, Units.val_one]
    exact rank_one_of_involution_fin2 ρ h2E hirr htr
      (ρ c : Matrix (Fin 2) (Fin 2) L) (Algebra.subset_adjoin ⟨c, rfl⟩) hC_sq hc_tr
  · rintro Λ G _ E L _ _ _ ρ h2E hirr htr ⟨c, hc⟩
    ext l
    simp only [obstructionSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    have hC_sq : (ρ l c : Matrix (Fin 2) (Fin 2) (L l)) *
        (ρ l c : Matrix (Fin 2) (Fin 2) (L l)) = 1 := by
      rw [← Units.val_mul, (hc l).1, Units.val_one]
    exact rank_one_of_involution_fin2 (ρ l) (h2E l) (hirr l) (htr l)
      (ρ l c : Matrix (Fin 2) (Fin 2) (L l)) (Algebra.subset_adjoin ⟨c, rfl⟩) hC_sq (hc l).2

end RankOneIdempotent

/-! ## Section 4: Part 3 — Quaternion algebra conic criterion and finiteness of `S` -/

section QuaternionConic

private lemma quat_conic_criterion
    {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L) (a b : E)
    (h2E : (2 : E) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hirr : IsAbsIrred ρ) (htr : HasTraceIn E ρ)
    (I J : repAlgebra E ρ)
    (hI2 : I * I = algebraMap E (repAlgebra E ρ) a)
    (hJ2 : J * J = algebraMap E (repAlgebra E ρ) b)
    (hIJ : I * J = -(J * I)) :
    IsConjugableInto E ρ ↔ ∃ x y : E, a * x ^ 2 + b * y ^ 2 = 1 := by
  have hJI : J * I = -(I * J) := by rw [hIJ, neg_neg]
  have h2L : (2 : L) ≠ 0 := map_two_ne_zero h2E
  have haL : algebraMap E L a ≠ 0 :=
    (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr ha
  have hbL : algebraMap E L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr hb
  have hIa : I * I = a • (1 : repAlgebra E ρ) := by rw [hI2, Algebra.algebraMap_eq_smul_one]
  have hJb : J * J = b • (1 : repAlgebra E ρ) := by rw [hJ2, Algebra.algebraMap_eq_smul_one]
  have hII_L : I.1 * I.1 = algebraMap E L a • (1 : Matrix (Fin 2) (Fin 2) L) := by
    have := congrArg Subtype.val hIa
    simpa [algebraMap_smul] using this
  have hJJ_L : J.1 * J.1 = algebraMap E L b • (1 : Matrix (Fin 2) (Fin 2) L) := by
    have := congrArg Subtype.val hJb
    simpa [algebraMap_smul] using this
  have htrI : Matrix.trace (I : Matrix (Fin 2) (Fin 2) L) = 0 := by
    have h1 : Matrix.trace (J.1 * I.1 * J.1) = algebraMap E L b * Matrix.trace I.1 := by
      rw [Matrix.trace_mul_cycle, hJJ_L, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul]
    have h2 : Matrix.trace (J.1 * I.1 * J.1) = -(algebraMap E L b * Matrix.trace I.1) := by
      have hJI' : J.1 * I.1 = -(I.1 * J.1) := congrArg Subtype.val hJI
      rw [hJI', Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, hJJ_L, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hsum : (2 : L) * (algebraMap E L b * Matrix.trace I.1) = 0 := by
      have heq : algebraMap E L b * Matrix.trace I.1 = -(algebraMap E L b * Matrix.trace I.1) :=
        h1.symm.trans h2
      calc (2 : L) * (algebraMap E L b * Matrix.trace I.1)
          = algebraMap E L b * Matrix.trace I.1 + algebraMap E L b * Matrix.trace I.1 := by ring
        _ = algebraMap E L b * Matrix.trace I.1 + -(algebraMap E L b * Matrix.trace I.1) := by
            conv_lhs => rhs; rw [heq]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left h2L)).resolve_left hbL
  have htrJ : Matrix.trace (J : Matrix (Fin 2) (Fin 2) L) = 0 := by
    have h1 : Matrix.trace (I.1 * J.1 * I.1) = algebraMap E L a * Matrix.trace J.1 := by
      rw [Matrix.trace_mul_cycle, hII_L, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul]
    have h2 : Matrix.trace (I.1 * J.1 * I.1) = -(algebraMap E L a * Matrix.trace J.1) := by
      have hIJ' : I.1 * J.1 = -(J.1 * I.1) := congrArg Subtype.val hIJ
      rw [hIJ', Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, hII_L, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hsum : (2 : L) * (algebraMap E L a * Matrix.trace J.1) = 0 := by
      have heq : algebraMap E L a * Matrix.trace J.1 = -(algebraMap E L a * Matrix.trace J.1) :=
        h1.symm.trans h2
      calc (2 : L) * (algebraMap E L a * Matrix.trace J.1)
          = algebraMap E L a * Matrix.trace J.1 + algebraMap E L a * Matrix.trace J.1 := by ring
        _ = algebraMap E L a * Matrix.trace J.1 + -(algebraMap E L a * Matrix.trace J.1) := by
            conv_lhs => rhs; rw [heq]
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left h2L)).resolve_left haL
  constructor
  · intro hconj
    have hp1 := (part1_brauer_descent 2 E L G ρ hirr).2 htr
    obtain ⟨φ⟩ := hp1.2.2.mp hconj
    let q : Fin 4 → repAlgebra E ρ := ![1, I, J, I * J]
    have hq_lin : LinearIndependent E q := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcomb : c 0 • (1 : repAlgebra E ρ) + c 1 • I + c 2 • J + c 3 • (I * J) = 0 := by
        simpa [q, Fin.sum_univ_four, add_assoc] using hc
      have hIJI : I * J * I = -(a • J) := by
        calc I * J * I = I * (J * I) := by rw [mul_assoc]
          _ = I * (-(I * J)) := by rw [hJI]
          _ = -((I * I) * J) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg,
                Matrix.mul_neg, Matrix.mul_assoc]
          _ = -(a • J) := by rw [hIa, smul_mul_assoc, one_mul]
      have hIIJI : I * (I * J) * I = -(a • (I * J)) := by
        calc I * (I * J) * I = I * (I * J * I) := by rw [mul_assoc]
          _ = I * (-(a • J)) := by rw [hIJI]
          _ = -(I * (a • J)) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg, Matrix.mul_neg]
          _ = -(a • (I * J)) := by rw [mul_smul_comm]
      have hI_comm : I * (c 0 • (1 : repAlgebra E ρ) + c 1 • I + c 2 • J + c 3 • (I * J)) * I =
          a • (c 0 • (1 : repAlgebra E ρ) + c 1 • I - c 2 • J - c 3 • (I * J)) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          hIa, hIJI, hIIJI, smul_add, smul_sub, smul_neg, smul_smul, mul_comm]
        abel
      have hJIJ : J * I * J = -(b • I) := by
        calc J * I * J = (-(I * J)) * J := by rw [hJI]
          _ = -(I * (J * J)) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg,
                Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(b • I) := by rw [hJb, mul_smul_comm, mul_one]
      have hJIJJ : J * (I * J) * J = -(b • (I * J)) := by
        calc J * (I * J) * J = (J * I * J) * J := by rw [← mul_assoc]
          _ = (-(b • I)) * J := by rw [hJIJ]
          _ = -((b • I) * J) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg, Matrix.neg_mul]
          _ = -(b • (I * J)) := by rw [smul_mul_assoc]
      have hJ_comm : J * (c 0 • (1 : repAlgebra E ρ) + c 1 • I + c 2 • J + c 3 • (I * J)) * J =
          b • (c 0 • (1 : repAlgebra E ρ) - c 1 • I + c 2 • J - c 3 • (I * J)) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          hJb, hJIJ, hJIJJ, smul_add, smul_sub, smul_neg, smul_smul, mul_comm]
        abel
      have h1 : c 0 • (1 : repAlgebra E ρ) + c 1 • I - c 2 • J - c 3 • (I * J) = 0 := by
        rw [hcomb, mul_zero, zero_mul] at hI_comm
        exact (smul_eq_zero.mp hI_comm.symm).resolve_left ha
      have h2 : c 0 • (1 : repAlgebra E ρ) - c 1 • I + c 2 • J - c 3 • (I * J) = 0 := by
        rw [hcomb, mul_zero, zero_mul] at hJ_comm
        exact (smul_eq_zero.mp hJ_comm.symm).resolve_left hb
      have h01 : (2 : E) • (c 0 • (1 : repAlgebra E ρ) + c 1 • I) = 0 := by
        have hsum := congrArg₂ (· + ·) hcomb h1
        rw [add_zero] at hsum
        have hEq : (c 0 • (1 : repAlgebra E ρ) + c 1 • I + c 2 • J + c 3 • (I * J)) +
            (c 0 • (1 : repAlgebra E ρ) + c 1 • I - c 2 • J - c 3 • (I * J)) =
            (2 : E) • (c 0 • (1 : repAlgebra E ρ) + c 1 • I) := by
          rw [two_smul]; abel
        rwa [← hEq]
      have hc01 : c 0 • (1 : repAlgebra E ρ) + c 1 • I = 0 :=
        (smul_eq_zero.mp h01).resolve_left h2E
      have h02 : (2 : E) • (c 0 • (1 : repAlgebra E ρ) + c 2 • J) = 0 := by
        have hsum := congrArg₂ (· + ·) hcomb h2
        rw [add_zero] at hsum
        have hEq : (c 0 • (1 : repAlgebra E ρ) + c 1 • I + c 2 • J + c 3 • (I * J)) +
            (c 0 • (1 : repAlgebra E ρ) - c 1 • I + c 2 • J - c 3 • (I * J)) =
            (2 : E) • (c 0 • (1 : repAlgebra E ρ) + c 2 • J) := by
          rw [two_smul]; abel
        rwa [← hEq]
      have hc02 : c 0 • (1 : repAlgebra E ρ) + c 2 • J = 0 :=
        (smul_eq_zero.mp h02).resolve_left h2E
      have hc0 : c 0 = 0 := by
        have hval := congrArg Subtype.val hc01
        have hvalL : algebraMap E L (c 0) • (1 : Matrix (Fin 2) (Fin 2) L) +
            algebraMap E L (c 1) • I.1 = 0 := by
          simpa [algebraMap_smul] using hval
        have htr0 := congrArg Matrix.trace hvalL
        rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_zero,
          htrI, smul_zero, add_zero, smul_eq_mul] at htr0
        have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) L) = (2 : L) := by
          simp [Matrix.trace, Matrix.diag]
        rw [htr1] at htr0
        have hc0L : algebraMap E L (c 0) = 0 := (mul_eq_zero.mp htr0).resolve_right h2L
        exact (algebraMap E L).injective (by simpa using hc0L)
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hc01
        have hI_ne : I ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hI2
          have h1 := congrArg (fun x : repAlgebra E ρ => x.1 0 0) hI2
          rw [Subalgebra.coe_zero, Matrix.zero_apply, Subalgebra.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
            Algebra.smul_def, mul_one] at h1
          exact haL h1.symm
        exact (smul_eq_zero.mp hc01).resolve_right hI_ne
      have hc2 : c 2 = 0 := by
        rw [hc0, zero_smul, zero_add] at hc02
        have hJ_ne : J ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hJ2
          have h1 := congrArg (fun x : repAlgebra E ρ => x.1 0 0) hJ2
          rw [Subalgebra.coe_zero, Matrix.zero_apply, Subalgebra.coe_algebraMap,
            Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
            Algebra.smul_def, mul_one] at h1
          exact hbL h1.symm
        exact (smul_eq_zero.mp hc02).resolve_right hJ_ne
      have hc3 : c 3 = 0 := by
        rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_smul, zero_add, add_zero, zero_add] at hcomb
        have hIJ_ne : I * J ≠ 0 := by
          intro h0
          have h1 : (I * J) * (I * J) = -(algebraMap E (repAlgebra E ρ) (a * b)) := by
            calc (I * J) * (I * J) = I * (J * I) * J := by simp only [mul_assoc]
              _ = I * (-(I * J)) * J := by rw [hJI]
              _ = -((I * I) * (J * J)) := by
                  apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg,
                    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
              _ = -(algebraMap E (repAlgebra E ρ) (a * b)) := by rw [hI2, hJ2, map_mul]
          rw [h0, mul_zero] at h1
          have h2 := congrArg (fun x : repAlgebra E ρ => x.1 0 0) h1
          simp [Algebra.algebraMap_eq_smul_one] at h2
          rcases h2 with h0a | h0b
          · exact ha h0a
          · exact hb h0b
        exact (smul_eq_zero.mp hcomb).resolve_right hIJ_ne
      intro k
      fin_cases k
      · exact hc0
      · exact hc1
      · exact hc2
      · exact hc3
    obtain ⟨bE, _, _⟩ := repAlgebra_basis_of_trace ρ hirr htr
    have : FiniteDimensional E (repAlgebra E ρ) := Module.Finite.of_basis bE
    have hq_span : Submodule.span E (Set.range q) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hq_lin, Fintype.card_fin, hp1.1]
    let bQ : Module.Basis (Fin 4) E (repAlgebra E ρ) :=
      Module.Basis.mk hq_lin (by rw [hq_span])
    let Z : repAlgebra E ρ := φ.symm (Matrix.single 0 1 (1 : E))
    have hZ_ne : Z ≠ 0 := by
      intro h0
      have h1 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : E) = 0 := by
        have := congrArg φ h0; simpa [Z] using this
      have h2 := congrFun (congrFun h1 0) 1
      simp [Matrix.single] at h2
    have hZ_sq : Z * Z = 0 := by
      have hE01 : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : E) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : E) = 0 := by
        ext r c
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp [Matrix.single]
      have h1 := congrArg φ.symm hE01
      rw [map_mul, map_zero] at h1
      exact h1
    let c0 := bQ.repr Z 0
    let c1 := bQ.repr Z 1
    let c2 := bQ.repr Z 2
    let c3 := bQ.repr Z 3
    have hZ_eq : Z = c0 • (1 : repAlgebra E ρ) + c1 • I + c2 • J + c3 • (I * J) := by
      have h1 := (bQ.sum_repr Z).symm
      simpa [bQ, q, c0, c1, c2, c3, Fin.sum_univ_four, add_assoc] using h1
    have hZ_sq_exp : Z * Z =
        (c0 ^ 2 + a * c1 ^ 2 + b * c2 ^ 2 - a * b * c3 ^ 2) • (1 : repAlgebra E ρ) +
        (2 * c0 * c1) • I + (2 * c0 * c2) • J + (2 * c0 * c3) • (I * J) := by
      have hIJ_sq : (I * J) * (I * J) = (-(a * b)) • (1 : repAlgebra E ρ) := by
        calc (I * J) * (I * J) = I * (J * I) * J := by simp only [mul_assoc]
          _ = I * (-(I * J)) * J := by rw [hJI]
          _ = -((I * I) * (J * J)) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg,
                Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = (-(a * b)) • (1 : repAlgebra E ρ) := by
            rw [hIa, hJb, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, neg_smul]
      have hI_IJ : I * (I * J) = a • J := by
        rw [← mul_assoc, hIa, smul_mul_assoc, one_mul]
      have hIJ_I : (I * J) * I = (-a) • J := by
        calc (I * J) * I = I * (J * I) := by rw [mul_assoc]
          _ = I * (-(I * J)) := by rw [hJI]
          _ = -(I * (I * J)) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg, Matrix.mul_neg]
          _ = (-a) • J := by rw [hI_IJ, neg_smul]
      have hJ_IJ : J * (I * J) = (-b) • I := by
        calc J * (I * J) = (J * I) * J := by rw [mul_assoc]
          _ = (-(I * J)) * J := by rw [hJI]
          _ = -(I * (J * J)) := by
              apply Subtype.ext; simp only [Subalgebra.coe_mul, Subalgebra.coe_neg,
                Matrix.neg_mul, Matrix.mul_assoc]
          _ = (-b) • I := by rw [hJb, mul_smul_comm, mul_one, neg_smul]
      have hIJ_J : (I * J) * J = b • I := by
        rw [mul_assoc, hJb, mul_smul_comm, mul_one]
      rw [hZ_eq]
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        hIa, hJb, hIJ_sq, hI_IJ, hIJ_I, hJ_IJ, hIJ_J, hJI, smul_neg, smul_smul]
      module
    rw [hZ_sq] at hZ_sq_exp
    have hcoeff : ∀ k : Fin 4,
        (![c0 ^ 2 + a * c1 ^ 2 + b * c2 ^ 2 - a * b * c3 ^ 2,
           2 * c0 * c1, 2 * c0 * c2, 2 * c0 * c3] : Fin 4 → E) k = 0 := by
      apply Fintype.linearIndependent_iff.mp hq_lin
      simpa [q, Fin.sum_univ_four, add_assoc] using hZ_sq_exp.symm
    have heq0 : c0 ^ 2 + a * c1 ^ 2 + b * c2 ^ 2 - a * b * c3 ^ 2 = 0 := hcoeff 0
    have heq1 : 2 * c0 * c1 = 0 := hcoeff 1
    have heq2 : 2 * c0 * c2 = 0 := hcoeff 2
    have heq3 : 2 * c0 * c3 = 0 := hcoeff 3
    have hc0_zero : c0 = 0 := by
      by_contra hc0_ne
      have hc1_0 : c1 = 0 := (mul_eq_zero.mp heq1).resolve_left (mul_ne_zero h2E hc0_ne)
      have hc2_0 : c2 = 0 := (mul_eq_zero.mp heq2).resolve_left (mul_ne_zero h2E hc0_ne)
      have hc3_0 : c3 = 0 := (mul_eq_zero.mp heq3).resolve_left (mul_ne_zero h2E hc0_ne)
      rw [hc1_0, hc2_0, hc3_0] at heq0
      have : c0 ^ 2 = 0 := by simpa using heq0
      exact hc0_ne (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp this)
    rw [hc0_zero] at heq0
    have hnorm : a * c1 ^ 2 + b * c2 ^ 2 = a * b * c3 ^ 2 := by
      have h1 : a * c1 ^ 2 + b * c2 ^ 2 - a * b * c3 ^ 2 = 0 := by simpa using heq0
      exact sub_eq_zero.mp h1
    by_cases hc3_0 : c3 = 0
    · rw [hc3_0] at hnorm
      have h12 : a * c1 ^ 2 + b * c2 ^ 2 = 0 := by simpa using hnorm
      have hc2_ne : c2 ≠ 0 := by
        intro hc2_0
        rw [hc2_0] at h12
        have h1 : a * c1 ^ 2 = 0 := by simpa using h12
        have hc1_0 : c1 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
          ((mul_eq_zero.mp h1).resolve_left ha)
        apply hZ_ne
        rw [hZ_eq, hc0_zero, hc1_0, hc2_0, hc3_0]
        simp
      have hc1_ne : c1 ≠ 0 := by
        intro hc1_0
        rw [hc1_0] at h12
        have h2 : b * c2 ^ 2 = 0 := by simpa using h12
        exact hc2_ne (pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp
          ((mul_eq_zero.mp h2).resolve_left hb))
      refine ⟨(1 + a⁻¹) / 2, (a⁻¹ - 1) * c2 / (2 * c1), ?_⟩
      have hb_eq : b * c2 ^ 2 = -(a * c1 ^ 2) := eq_neg_of_add_eq_zero_right h12
      field_simp [h2E, ha, hc1_ne]
      have hstep : a * (a + 1) ^ 2 * c1 ^ 2 + b * ((1 - a) * c2) ^ 2 =
          4 * a ^ 2 * c1 ^ 2 := by
        calc a * (a + 1) ^ 2 * c1 ^ 2 + b * ((1 - a) * c2) ^ 2
            = a * (a + 1) ^ 2 * c1 ^ 2 + (1 - a) ^ 2 * (b * c2 ^ 2) := by ring
          _ = a * (a + 1) ^ 2 * c1 ^ 2 + (1 - a) ^ 2 * (-(a * c1 ^ 2)) := by rw [hb_eq]
          _ = 4 * a ^ 2 * c1 ^ 2 := by ring
      linear_combination hstep
    · refine ⟨c2 / (a * c3), c1 / (b * c3), ?_⟩
      field_simp [ha, hb, hc3_0]
      linear_combination hnorm
  · rintro ⟨x, y, hxy⟩
    let C : repAlgebra E ρ := x • I + y • J
    have hC_sq : C * C = 1 := by
      calc (x • I + y • J) * (x • I + y • J)
          = (x * x) • (I * I) + (x * y) • (I * J + J * I) + (y * y) • (J * J) := by
            simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_add]
            rw [mul_comm y x]
            abel
        _ = (a * x ^ 2 + b * y ^ 2) • (1 : repAlgebra E ρ) := by
            rw [hJI, add_neg_cancel, smul_zero, add_zero, hIa, hJb, smul_smul, smul_smul,
              ← add_smul]
            congr 1; ring
        _ = 1 := by rw [hxy, one_smul]
    have hC_tr : Matrix.trace (C : Matrix (Fin 2) (Fin 2) L) = 0 := by
      have hC_val : (C : Matrix (Fin 2) (Fin 2) L) =
          algebraMap E L x • I.1 + algebraMap E L y • J.1 := by
        simp [C, algebraMap_smul]
      rw [hC_val, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrI, htrJ,
        smul_zero, smul_zero, add_zero]
    exact rank_one_of_involution_fin2 ρ h2E hirr htr C.1 C.2 (congrArg Subtype.val hC_sq) hC_tr

private theorem part3_quaternion_finiteness :
    (∀ (E L G : Type) [Field E] [Field L] [Algebra E L] [Group G]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) L) (a b : E),
      (2 : E) ≠ 0 → a ≠ 0 → b ≠ 0 → IsAbsIrred ρ → HasTraceIn E ρ →
        (∃ I J : repAlgebra E ρ,
          I * I = algebraMap E (repAlgebra E ρ) a ∧
          J * J = algebraMap E (repAlgebra E ρ) b ∧
          I * J = -(J * I)) →
        (IsConjugableInto E ρ ↔ ∃ x y : E, a * x ^ 2 + b * y ^ 2 = 1)) ∧
    (∀ (Λ G : Type) [Group G]
      (E L : Λ → Type) [∀ l, Field (E l)] [∀ l, Field (L l)] [∀ l, Algebra (E l) (L l)]
      (ρ : ∀ l, G →* Matrix.GeneralLinearGroup (Fin 2) (L l)) (a b : ∀ l, E l),
      (∀ l, (2 : E l) ≠ 0) →
      (∀ l, a l ≠ 0) →
      (∀ l, b l ≠ 0) →
      (∀ l, IsAbsIrred (ρ l)) →
      (∀ l, HasTraceIn (E l) (ρ l)) →
      (∀ l, ∃ I J : repAlgebra (E l) (ρ l),
        I * I = algebraMap (E l) (repAlgebra (E l) (ρ l)) (a l) ∧
        J * J = algebraMap (E l) (repAlgebra (E l) (ρ l)) (b l) ∧
        I * J = -(J * I)) →
      obstructionSet E L ρ = {l : Λ | ∀ x y : E l, a l * x ^ 2 + b l * y ^ 2 ≠ 1} ∧
      (Set.Finite {l : Λ | ∀ x y : E l, a l * x ^ 2 + b l * y ^ 2 ≠ 1} →
        Set.Finite (obstructionSet E L ρ))) := by
  constructor
  · rintro E L G _ _ _ _ ρ a b h2E ha hb hirr htr ⟨I, J, hI2, hJ2, hIJ⟩
    exact quat_conic_criterion ρ a b h2E ha hb hirr htr I J hI2 hJ2 hIJ
  · intro Λ G _ E L _ _ _ ρ a b h2E ha hb hirr htr hIJ
    have hset : obstructionSet E L ρ = {l : Λ | ∀ x y : E l, a l * x ^ 2 + b l * y ^ 2 ≠ 1} := by
      ext l
      simp only [obstructionSet, Set.mem_ofPred_eq]
      obtain ⟨I, J, hI2, hJ2, hIJl⟩ := hIJ l
      rw [quat_conic_criterion (ρ l) (a l) (b l) (h2E l) (ha l) (hb l) (hirr l) (htr l)
        I J hI2 hJ2 hIJl]
      push Not
      rfl
    exact ⟨hset, fun hfin => by rwa [hset]⟩

end QuaternionConic

/-! ## Section 5: Part 4 — Sharp non-empty obstruction counterexample (`Q_8`, `n = 2`, `F = ℚ`) -/

section Q8Counterexample

private lemma odd_prime_sum_two_squares_neg_one (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ x y : ZMod p, (-1 : ZMod p) * x ^ 2 + (-1 : ZMod p) * y ^ 2 = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul_zero : ∀ u v : ZMod p, u * v = 0 → u = 0 ∨ v = 0 := by
    intro u v huv
    have hnat : ((u.val * v.val : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, huv]
    have hdvd : p ∣ u.val * v.val := (ZMod.natCast_eq_zero_iff _ _).mp hnat
    rcases hp.dvd_mul.mp hdvd with hu | hv
    · left
      have : ((u.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hu
      rwa [ZMod.natCast_zmod_val] at this
    · right
      have : ((v.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hv
      rwa [ZMod.natCast_zmod_val] at this
  let A : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  let B : Finset (ZMod p) := Finset.univ.image (fun y : ZMod p => (-1 : ZMod p) - y ^ 2)
  have hcardA : p + 1 ≤ 2 * A.card := by
    have hsum : Finset.card (Finset.univ : Finset (ZMod p)) =
        ∑ a ∈ A, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp [A]
      · intro a₁ _ a₂ _ hne
        change Disjoint (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a₁))
          (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a₂))
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
    have h0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p))).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (0 : ZMod p)) ⊆ {0} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        rw [sq] at hx
        rcases hmul_zero x x hx with h | h <;> exact h
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle2 : ∀ a ∈ A, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card ≤ 2 := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = r ^ 2) ⊆ {r, -r} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        have hdiff : (x - r) * (x + r) = 0 := by
          calc (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hx
        rcases hmul_zero (x - r) (x + r) hdiff with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h0mem : (0 : ZMod p) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
    have hbound : ∑ a ∈ A, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card ≤
        1 + 2 * (A.erase 0).card := by
      rw [← Finset.add_sum_erase _ _ h0mem]
      have hrest : ∑ a ∈ A.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = a)).card ≤
          ∑ _a ∈ A.erase 0, 2 :=
        Finset.sum_le_sum fun a ha => hle2 a (Finset.mem_of_mem_erase ha)
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hrest
      omega
    have herase : (A.erase 0).card + 1 = A.card := Finset.card_erase_add_one h0mem
    have hcardU : Finset.card (Finset.univ : Finset (ZMod p)) = p := ZMod.card p
    omega
  have hcardB : B.card = A.card := by
    have hB : B = A.image (fun t : ZMod p => (-1 : ZMod p) - t) := by
      ext z
      simp only [B, A, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y ^ 2, ⟨y, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, rfl⟩
    rw [hB]
    apply Finset.card_image_of_injective
    intro t₁ t₂ h
    have := congrArg (fun u : ZMod p => (-1 : ZMod p) - u) h
    simpa using this
  have hgt : Finset.card (Finset.univ : Finset (ZMod p)) < A.card + B.card := by
    have hcardU : Finset.card (Finset.univ : Finset (ZMod p)) = p := ZMod.card p
    have hp_odd : p % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
      · exact (hp2 rfl).elim
      · exact hodd
    omega
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle : (A ∪ B).card ≤ Finset.card (Finset.univ : Finset (ZMod p)) :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzA, hzB⟩
  rcases Finset.mem_image.mp hzA with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hzB with ⟨y, _, hy⟩
  refine ⟨x, y, ?_⟩
  have hxy : x ^ 2 + y ^ 2 = -1 := by
    calc x ^ 2 + y ^ 2 = (-1 - y ^ 2) + y ^ 2 := by rw [hy]
      _ = -1 := by ring
  calc (-1 : ZMod p) * x ^ 2 + (-1 : ZMod p) * y ^ 2 = -(x ^ 2 + y ^ 2) := by ring
    _ = -(-1) := by rw [hxy]
    _ = 1 := by ring

private theorem part4_q8_counterexample :
    IsAbsIrred q8Rep ∧
    HasTraceIn ℚ q8Rep ∧
    HasTraceIn ℝ q8Rep ∧
    ¬ IsConjugableInto ℝ q8Rep ∧
    ¬ IsConjugableInto ℚ q8Rep ∧
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → ∃ x y : ZMod p, (-1) * x ^ 2 + (-1) * y ^ 2 = 1) ∧
    (∀ x y : ZMod 8, (-1) * x ^ 2 + (-1) * y ^ 2 ≠ 1) := by
  have hv0 : (0 : ZMod 4).val = 0 := rfl
  have hv1 : (1 : ZMod 4).val = 1 := rfl
  have hv2 : (2 : ZMod 4).val = 2 := rfl
  have hv3 : (3 : ZMod 4).val = 3 := rfl
  have hqa0 : (q8Rep (QuaternionGroup.a 0) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![1, 0], ![0, 1]] := by
    ext r c
    change q8Mat (QuaternionGroup.a 0) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv0]
  have hqa1 : (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] := by
    ext r c
    change q8Mat (QuaternionGroup.a 1) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv1]
  have hqa2 : (q8Rep (QuaternionGroup.a 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![-1, 0], ![0, -1]] := by
    ext r c
    change q8Mat (QuaternionGroup.a 2) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv2, Complex.I_sq]
  have hqa3 : (q8Rep (QuaternionGroup.a 3) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![-Complex.I, 0], ![0, Complex.I]] := by
    ext r c
    change q8Mat (QuaternionGroup.a 3) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv3, pow_succ]
  have hqxa0 : (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, -1], ![1, 0]] := by
    ext r c
    change q8Mat (QuaternionGroup.xa 0) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv0]
  have hqxa1 : (q8Rep (QuaternionGroup.xa 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![0, Complex.I], ![Complex.I, 0]] := by
    ext r c
    change q8Mat (QuaternionGroup.xa 1) r c = _
    fin_cases r <;> fin_cases c <;> simp [q8Mat, hv1]
  have hirr : IsAbsIrred q8Rep := by
    rw [IsAbsIrred, eq_top_iff]
    intro M _
    let S := Submodule.span ℂ (Set.range (fun g : QuaternionGroup 2 =>
      (q8Rep g : Matrix (Fin 2) (Fin 2) ℂ)))
    have h1 : (q8Rep (QuaternionGroup.a 0) : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
      Submodule.subset_span ⟨QuaternionGroup.a 0, rfl⟩
    have hi : (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
      Submodule.subset_span ⟨QuaternionGroup.a 1, rfl⟩
    have hj : (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
      Submodule.subset_span ⟨QuaternionGroup.xa 0, rfl⟩
    have hk : (q8Rep (QuaternionGroup.xa 1) : Matrix (Fin 2) (Fin 2) ℂ) ∈ S :=
      Submodule.subset_span ⟨QuaternionGroup.xa 1, rfl⟩
    have hM_eq : M =
        ((M 0 0 + M 1 1) / 2) • (q8Rep (QuaternionGroup.a 0) : Matrix (Fin 2) (Fin 2) ℂ) +
        ((M 0 0 - M 1 1) / (2 * Complex.I)) • (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) +
        ((M 1 0 - M 0 1) / 2) • (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) +
        ((M 0 1 + M 1 0) / (2 * Complex.I)) • (q8Rep (QuaternionGroup.xa 1) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hqa0, hqa1, hqxa0, hqxa1]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.add_apply, Matrix.of_apply, smul_eq_mul] <;>
        field_simp [Complex.I_ne_zero] <;>
        ring
    rw [hM_eq]
    exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ hi))
      (S.smul_mem _ hj)) (S.smul_mem _ hk)
  have htrQ : HasTraceIn ℚ q8Rep := by
    intro g
    cases g with
    | a k =>
      fin_cases k
      · exact ⟨2, by
          change Matrix.trace (q8Rep (QuaternionGroup.a 0) : Matrix (Fin 2) (Fin 2) ℂ) = _
          rw [hqa0]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring⟩
      · exact ⟨0, by
          change Matrix.trace (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) = _
          rw [hqa1]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
      · exact ⟨-2, by
          change Matrix.trace (q8Rep (QuaternionGroup.a 2) : Matrix (Fin 2) (Fin 2) ℂ) = _
          rw [hqa2]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring⟩
      · exact ⟨0, by
          change Matrix.trace (q8Rep (QuaternionGroup.a 3) : Matrix (Fin 2) (Fin 2) ℂ) = _
          rw [hqa3]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
    | xa k =>
      exact ⟨0, by simp [q8Rep, q8Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]⟩
  have htrR : HasTraceIn ℝ q8Rep := by
    intro g
    obtain ⟨t, ht⟩ := htrQ g
    exact ⟨(t : ℝ), by simpa using ht⟩
  have hnotR : ¬ IsConjugableInto ℝ q8Rep := by
    let I_R : repAlgebra ℝ q8Rep :=
      ⟨(q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ),
       Algebra.subset_adjoin ⟨QuaternionGroup.a 1, rfl⟩⟩
    let J_R : repAlgebra ℝ q8Rep :=
      ⟨(q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ),
       Algebra.subset_adjoin ⟨QuaternionGroup.xa 0, rfl⟩⟩
    have hI2 : I_R * I_R = algebraMap ℝ (repAlgebra ℝ q8Rep) (-1) := by
      apply Subtype.ext
      change (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) *
        (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [hqa1]
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [Algebra.algebraMap_eq_smul_one]
    have hJ2 : J_R * J_R = algebraMap ℝ (repAlgebra ℝ q8Rep) (-1) := by
      apply Subtype.ext
      change (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) *
        (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [hqxa0]
      ext r c
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;>
        simp [Algebra.algebraMap_eq_smul_one]
    have hIJ : I_R * J_R = -(J_R * I_R) := by
      apply Subtype.ext
      change (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ) *
        (q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) =
        -((q8Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) *
          (q8Rep (QuaternionGroup.a 1) : Matrix (Fin 2) (Fin 2) ℂ))
      rw [hqa1, hqxa0]
      ext r c
      rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> simp
    rw [quat_conic_criterion q8Rep (-1 : ℝ) (-1 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      hirr htrR I_R J_R hI2 hJ2 hIJ]
    rintro ⟨x, y, hxy⟩
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have hy : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  have hnotQ : ¬ IsConjugableInto ℚ q8Rep := by
    rintro ⟨P, hP⟩
    apply hnotR
    refine ⟨P, fun g => ?_⟩
    obtain ⟨M, hM⟩ := hP g
    let MR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      { val := (M : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)
        inv := (M⁻¹ : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ)
        val_inv := by
          have h := gl_mul_inv M
          ext r c
          have hrc := congrFun (congrFun h r) c
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at hrc
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Fin.sum_univ_two]
          rw [← map_mul, ← map_mul, ← map_add, hrc]
          split_ifs <;> simp
        inv_val := by
          have h := gl_inv_mul M
          ext r c
          have hrc := congrFun (congrFun h r) c
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at hrc
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Fin.sum_univ_two]
          rw [← map_mul, ← map_mul, ← map_add, hrc]
          split_ifs <;> simp }
    refine ⟨MR, ?_⟩
    rw [hM]
    ext r c
    simp [MR, Matrix.map_apply]
  have hmod8 : ∀ x y : ZMod 8, (-1 : ZMod 8) * x ^ 2 + (-1 : ZMod 8) * y ^ 2 ≠ 1 := by
    decide
  exact ⟨hirr, htrQ, htrR, hnotR, hnotQ, odd_prime_sum_two_squares_neg_one, hmod8⟩

end Q8Counterexample

end OMA.P_mo_342482

theorem OMA.solution : type_of% @OMA.S_mo_342482.main :=
  ⟨OMA.P_mo_342482.part1_brauer_descent,
   OMA.P_mo_342482.part2_idempotent_and_odd,
   OMA.P_mo_342482.part3_quaternion_finiteness,
   OMA.P_mo_342482.part4_q8_counterexample⟩
