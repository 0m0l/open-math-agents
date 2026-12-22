import OMAStatements.S_mo_368875

namespace OMA.S_mo_368875

universe u

/-! ### Part 1: Topological descent of closedness for open-cover quotients -/

private lemma coverProj_continuous {S ι : Type*} [TopologicalSpace S] (U : ι → Set S) :
    Continuous (fun p : (Σ i, U i) => p.2.1) := by
  rw [continuous_sigma_iff]
  intro i
  exact continuous_subtype_val

private lemma coverRel_openMap_fst {S ι : Type*} [TopologicalSpace S] (U : ι → Set S)
    (hU : ∀ i, IsOpen (U i)) :
    IsOpenMap (fun p : coverRel U => p.1.1) := by
  intro V hV
  rw [isOpen_induced_iff] at hV
  rcases hV with ⟨W, hW, rfl⟩
  rw [isOpen_sigma_iff]
  intro i
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rcases hx with ⟨⟨⟨a, b⟩, hab⟩, hmem, hfst⟩
  dsimp only at hfst
  subst hfst
  rcases b with ⟨j, y⟩
  have hxy : x.1 = y.1 := hab
  rcases isOpen_prod_iff.mp hW ⟨i, x⟩ ⟨j, y⟩ hmem with ⟨A, B, hA, hB, hxA, hyB, hAB⟩
  let fi : U i → Σ k, U k := fun z => ⟨i, z⟩
  let fj : U j → Σ k, U k := fun z => ⟨j, z⟩
  have hAi : IsOpen (fi ⁻¹' A) := isOpen_sigma_iff.mp hA i
  have hBj : IsOpen (fj ⁻¹' B) := isOpen_sigma_iff.mp hB j
  have hOA : IsOpen (Subtype.val '' (fi ⁻¹' A)) :=
    (hU i).isOpenMap_subtype_val (fi ⁻¹' A) hAi
  have hOB : IsOpen (Subtype.val '' (fj ⁻¹' B)) :=
    (hU j).isOpenMap_subtype_val (fj ⁻¹' B) hBj
  have hO : IsOpen ((Subtype.val : U i → S) ⁻¹'
      ((Subtype.val '' (fi ⁻¹' A)) ∩ (Subtype.val '' (fj ⁻¹' B)))) :=
    (hOA.inter hOB).preimage continuous_subtype_val
  refine Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · refine ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hxy.symm⟩⟩
  · intro z hz
    rcases hz with ⟨⟨z₁, hz₁A, hz₁eq⟩, ⟨z₂, hz₂B, hz₂eq⟩⟩
    have hz1 : z₁ = z := Subtype.ext hz₁eq
    subst hz1
    refine ⟨⟨(⟨i, z₁⟩, ⟨j, z₂⟩), hz₂eq.symm⟩, hAB ⟨hz₁A, hz₂B⟩, rfl⟩

private lemma coverRel_openMap_snd {S ι : Type*} [TopologicalSpace S] (U : ι → Set S)
    (hU : ∀ i, IsOpen (U i)) :
    IsOpenMap (fun p : coverRel U => p.1.2) := by
  intro V hV
  rw [isOpen_induced_iff] at hV
  rcases hV with ⟨W, hW, rfl⟩
  rw [isOpen_sigma_iff]
  intro j
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨⟨⟨a, b⟩, hab⟩, hmem, hsnd⟩
  dsimp only at hsnd
  subst hsnd
  rcases a with ⟨i, x⟩
  have hxy : x.1 = y.1 := hab
  rcases isOpen_prod_iff.mp hW ⟨i, x⟩ ⟨j, y⟩ hmem with ⟨A, B, hA, hB, hxA, hyB, hAB⟩
  let fi : U i → Σ k, U k := fun z => ⟨i, z⟩
  let fj : U j → Σ k, U k := fun z => ⟨j, z⟩
  have hAi : IsOpen (fi ⁻¹' A) := isOpen_sigma_iff.mp hA i
  have hBj : IsOpen (fj ⁻¹' B) := isOpen_sigma_iff.mp hB j
  have hOA : IsOpen (Subtype.val '' (fi ⁻¹' A)) :=
    (hU i).isOpenMap_subtype_val (fi ⁻¹' A) hAi
  have hOB : IsOpen (Subtype.val '' (fj ⁻¹' B)) :=
    (hU j).isOpenMap_subtype_val (fj ⁻¹' B) hBj
  have hO : IsOpen ((Subtype.val : U j → S) ⁻¹'
      ((Subtype.val '' (fi ⁻¹' A)) ∩ (Subtype.val '' (fj ⁻¹' B)))) :=
    (hOA.inter hOB).preimage continuous_subtype_val
  refine Filter.mem_of_superset (hO.mem_nhds ?_) ?_
  · refine ⟨⟨x, hxA, hxy⟩, ⟨y, hyB, rfl⟩⟩
  · intro z hz
    rcases hz with ⟨⟨z₁, hz₁A, hz₁eq⟩, ⟨z₂, hz₂B, hz₂eq⟩⟩
    have hz2 : z₂ = z := Subtype.ext hz₂eq
    subst hz2
    refine ⟨⟨(⟨i, z₁⟩, ⟨j, z₂⟩), hz₁eq⟩, hAB ⟨hz₁A, hz₂B⟩, rfl⟩

private lemma coverRel_quot_bijective {S ι : Type*} (U : ι → Set S)
    (hcov : (⋃ i, U i) = Set.univ) :
    ∃ f : Quot (fun a b => (a, b) ∈ coverRel U) → S, Function.Bijective f := by
  refine ⟨Quot.lift (fun a : Σ i, U i => a.2.1) (fun _ _ h => h), ?_, ?_⟩
  · intro q₁ q₂ h
    refine Quot.induction_on₂ q₁ q₂ (fun a b hab => ?_) h
    exact Quot.sound hab
  · intro s
    have hs : s ∈ ⋃ i, U i := by rw [hcov]; trivial
    rcases Set.mem_iUnion.mp hs with ⟨i, hi⟩
    exact ⟨Quot.mk _ ⟨i, ⟨s, hi⟩⟩, rfl⟩

private lemma coverRel_isClosed_iff {S ι : Type*} [TopologicalSpace S] (U : ι → Set S)
    (hU : ∀ i, IsOpen (U i)) (hcov : (⋃ i, U i) = Set.univ) :
    IsClosed (coverRel U) ↔ IsClosed (Set.diagonal S) := by
  constructor
  · intro hcl
    rw [← isOpen_compl_iff] at hcl ⊢
    rw [isOpen_prod_iff]
    intro x y hxy
    have hx_mem : x ∈ ⋃ i, U i := by rw [hcov]; trivial
    have hy_mem : y ∈ ⋃ i, U i := by rw [hcov]; trivial
    rcases Set.mem_iUnion.mp hx_mem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hy_mem with ⟨j, hj⟩
    have hnot : (⟨i, ⟨x, hi⟩⟩, ⟨j, ⟨y, hj⟩⟩) ∈ (coverRel U)ᶜ := by
      intro heq
      exact hxy heq
    rcases isOpen_prod_iff.mp hcl ⟨i, ⟨x, hi⟩⟩ ⟨j, ⟨y, hj⟩⟩ hnot with
      ⟨A, B, hA, hB, hxA, hyB, hAB⟩
    let fi : U i → Σ k, U k := fun z => ⟨i, z⟩
    let fj : U j → Σ k, U k := fun z => ⟨j, z⟩
    have hOA : IsOpen (Subtype.val '' (fi ⁻¹' A)) :=
      (hU i).isOpenMap_subtype_val (fi ⁻¹' A) (isOpen_sigma_iff.mp hA i)
    have hOB : IsOpen (Subtype.val '' (fj ⁻¹' B)) :=
      (hU j).isOpenMap_subtype_val (fj ⁻¹' B) (isOpen_sigma_iff.mp hB j)
    refine ⟨Subtype.val '' (fi ⁻¹' A), Subtype.val '' (fj ⁻¹' B),
      hOA, hOB, ⟨⟨x, hi⟩, hxA, rfl⟩, ⟨⟨y, hj⟩, hyB, rfl⟩, ?_⟩
    rintro ⟨z₁, z₂⟩ ⟨⟨a, haA, haeq⟩, ⟨b, hbB, hbeq⟩⟩ hdiag
    have hzeq : z₁ = z₂ := hdiag
    have hab_eq : a.1 = b.1 := by rw [haeq, hbeq, hzeq]
    exact hAB (show (fi a, fj b) ∈ A ×ˢ B from ⟨haA, hbB⟩) hab_eq
  · intro hcl
    have hcont : Continuous (Prod.map (fun p : Σ i, U i => p.2.1) (fun p : Σ i, U i => p.2.1)) :=
      (coverProj_continuous U).prodMap (coverProj_continuous U)
    exact hcl.preimage hcont

/-! ### Part 2: Affine line with doubled origin -/

private lemma doubledOriginMap_neg_coeff {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) :
    ∀ k : ℤ, k < 0 → (doubledOriginMap K P).coeff k = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro k hk
    have hC : doubledOriginMap K (MvPolynomial.C a) = AddMonoidAlgebra.single (0 : ℤ) a := by
      simp [doubledOriginMap]
    rw [hC, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (ne_of_gt hk)]
  | add p q ihp ihq =>
    intro k hk
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp k hk, ihq k hk, add_zero]
  | mul_X p i ihp =>
    intro k hk
    rw [map_mul]
    have hX : doubledOriginMap K (MvPolynomial.X i) = AddMonoidAlgebra.single (1 : ℤ) (1 : K) := by
      simp [doubledOriginMap]
    rw [hX, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    rw [AddMonoidAlgebra.coeff_single] at hb
    have hb1 : b = 1 := by
      by_contra hne
      exact (Finsupp.mem_support_iff.mp hb) (by rw [Finsupp.single_apply, if_neg (Ne.symm hne)])
    subst hb1
    split_ifs with hab
    · have ha : a < 0 := by omega
      rw [ihp a ha, zero_mul]
    · rfl

private lemma doubledOriginMap_not_surjective (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ Function.Surjective (doubledOriginMap K) := by
  intro hsurj
  rcases hsurj (AddMonoidAlgebra.single (-1 : ℤ) (1 : K)) with ⟨P, hP⟩
  have h1 : (doubledOriginMap K P).coeff (-1 : ℤ) = 0 := doubledOriginMap_neg_coeff P (-1) (by omega)
  rw [hP, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at h1
  exact one_ne_zero h1

private noncomputable def substX0 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun _ => MvPolynomial.X 0)

private lemma sub_substX0_mem_ideal {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    ∃ Q : MvPolynomial (Fin 2) K, P - substX0 K P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simp [substX0]
  | add p q ihp ihq =>
    rcases ihp with ⟨Qp, hQp⟩
    rcases ihq with ⟨Qq, hQq⟩
    refine ⟨Qp + Qq, ?_⟩
    rw [map_add, mul_add, ← hQp, ← hQq]
    ring
  | mul_X p i ihp =>
    rcases ihp with ⟨Qp, hQp⟩
    rw [map_mul]
    have hXi : substX0 K (MvPolynomial.X i) = MvPolynomial.X 0 := by simp [substX0]
    rw [hXi]
    fin_cases i
    · refine ⟨Qp * MvPolynomial.X 0, ?_⟩
      calc
        p * MvPolynomial.X 0 - substX0 K p * MvPolynomial.X 0
            = (p - substX0 K p) * MvPolynomial.X 0 := by ring
        _ = (MvPolynomial.X 1 - MvPolynomial.X 0) * Qp * MvPolynomial.X 0 := by rw [hQp]
        _ = (MvPolynomial.X 1 - MvPolynomial.X 0) * (Qp * MvPolynomial.X 0) := by ring
    · refine ⟨Qp * MvPolynomial.X 1 + substX0 K p, ?_⟩
      calc
        p * MvPolynomial.X 1 - substX0 K p * MvPolynomial.X 0
            = (p - substX0 K p) * MvPolynomial.X 1 +
              substX0 K p * (MvPolynomial.X 1 - MvPolynomial.X 0) := by ring
        _ = (MvPolynomial.X 1 - MvPolynomial.X 0) * Qp * MvPolynomial.X 1 +
              substX0 K p * (MvPolynomial.X 1 - MvPolynomial.X 0) := by rw [hQp]
        _ = (MvPolynomial.X 1 - MvPolynomial.X 0) * (Qp * MvPolynomial.X 1 + substX0 K p) := by ring

private lemma doubledOriginMap_comp_substX0 (K : Type*) [CommRing K] :
    (doubledOriginMap K).comp (substX0 K) = doubledOriginMap K := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [doubledOriginMap, substX0]
  · intro i; simp [doubledOriginMap, substX0]

private lemma doubledOriginMap_monomial {K : Type*} [CommRing K]
    (d : Fin 2 →₀ ℕ) (a : K) :
    doubledOriginMap K (MvPolynomial.monomial d a) =
      AddMonoidAlgebra.single ((d 0 + d 1 : ℕ) : ℤ) a := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod]
  have hC : doubledOriginMap K (MvPolynomial.C a) = AddMonoidAlgebra.single (0 : ℤ) a := by
    simp [doubledOriginMap]
  rw [hC]
  have hprod : doubledOriginMap K (∏ i ∈ d.support, MvPolynomial.X i ^ d i) =
      AddMonoidAlgebra.single ((d 0 + d 1 : ℕ) : ℤ) (1 : K) := by
    rw [map_prod]
    have hpow : ∀ (i : Fin 2) (m : ℕ),
        doubledOriginMap K (MvPolynomial.X i ^ m) = AddMonoidAlgebra.single (m : ℤ) (1 : K) := by
      intro i m
      induction m with
      | zero =>
        rw [pow_zero, map_one, AddMonoidAlgebra.one_def]
        rfl
      | succ m ih =>
        rw [pow_succ, map_mul, ih]
        have hX : doubledOriginMap K (MvPolynomial.X i) = AddMonoidAlgebra.single (1 : ℤ) (1 : K) := by
          simp [doubledOriginMap]
        rw [hX, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
    have hprod_univ : (∏ i ∈ d.support, doubledOriginMap K (MvPolynomial.X i ^ d i)) =
        ∏ i : Fin 2, doubledOriginMap K (MvPolynomial.X i ^ d i) := by
      refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
      simp [h0]
    rw [hprod_univ, Fin.prod_univ_two, hpow 0 (d 0), hpow 1 (d 1),
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
  rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

private lemma substX0_coeff_ne_zero {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ) (hd1 : d 1 ≠ 0) :
    (substX0 K P).coeff d = 0 := by
  revert d
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro d hd1
    simp only [substX0, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_C]
    rw [if_neg]
    intro h0
    subst h0
    exact hd1 rfl
  | add p q ihp ihq =>
    intro d hd1
    rw [map_add, MvPolynomial.coeff_add, ihp d hd1, ihq d hd1, add_zero]
  | mul_X p i ihp =>
    intro d hd1
    rw [map_mul]
    have hXi : substX0 K (MvPolynomial.X i) = MvPolynomial.X 0 := by simp [substX0]
    rw [hXi, MvPolynomial.coeff_mul_X']
    split_ifs with h
    · apply ihp
      simpa using hd1
    · rfl

private lemma doubledOriginMap_substX0_eq_zero {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 2) K) (h0 : doubledOriginMap K (substX0 K P) = 0) :
    substX0 K P = 0 := by
  ext d
  rw [MvPolynomial.coeff_zero]
  by_cases hd1 : d 1 = 0
  · have hval : (doubledOriginMap K (substX0 K P)).coeff ((d 0 : ℕ) : ℤ) = (substX0 K P).coeff d := by
      conv_lhs => rw [(substX0 K P).as_sum]
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single d]
      · rw [doubledOriginMap_monomial, hd1, add_zero, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, if_pos rfl]
      · intro e he hed
        rw [doubledOriginMap_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have he1 : e 1 = 0 := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp he) (substX0_coeff_ne_zero P e hne)
        rw [he1, add_zero, if_neg]
        intro hcast
        apply hed
        ext i
        fin_cases i <;> dsimp only
        · exact_mod_cast hcast
        · change e 1 = d 1; rw [he1, hd1]
      · intro hd
        rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, map_zero, AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
    rw [← hval, h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · exact substX0_coeff_ne_zero P d hd1

private lemma doubledOriginMap_ker {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K) :
    doubledOriginMap K P = 0 ↔
      ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q := by
  constructor
  · intro hP
    have hsub : doubledOriginMap K (substX0 K P) = 0 := by
      have := congrFun (congrArg DFunLike.coe (doubledOriginMap_comp_substX0 K)) P
      simpa [RingHom.comp_apply, hP] using this
    have h0 := doubledOriginMap_substX0_eq_zero P hsub
    rcases sub_substX0_mem_ideal P with ⟨Q, hQ⟩
    rw [h0, sub_zero] at hQ
    exact ⟨Q, hQ⟩
  · rintro ⟨Q, rfl⟩
    rw [map_mul, map_sub]
    have h0 : doubledOriginMap K (MvPolynomial.X 1) = doubledOriginMap K (MvPolynomial.X 0) := by
      simp [doubledOriginMap]
    rw [h0, sub_self, zero_mul]

/-! ### Part 3: Blow-up gluing and non-etale closure of the diagonal -/

private noncomputable def liftSection (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => MvPolynomial.X 3)

private lemma closureQuotMap_comp_liftSection (K : Type*) [CommRing K] :
    (closureQuotMap K).comp (liftSection K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [closureQuotMap, liftSection]
  · intro i
    fin_cases i <;> simp [closureQuotMap, liftSection]

private lemma closureQuotMap_surjective (K : Type*) [CommRing K] :
    Function.Surjective (closureQuotMap K) := by
  intro y
  refine ⟨liftSection K y, ?_⟩
  have := congrFun (congrArg DFunLike.coe (closureQuotMap_comp_liftSection K)) y
  simpa [RingHom.comp_apply] using this

private lemma sub_lift_closureQuot_mem_ideal {K : Type*} [CommRing K]
    (P : MvPolynomial (Fin 4) K) :
    ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
      P - liftSection K (closureQuotMap K P) =
        (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
        (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, 0, ?_⟩
    simp [closureQuotMap, liftSection]
  | add p q ihp ihq =>
    rcases ihp with ⟨Q₁, Q₂, hp⟩
    rcases ihq with ⟨R₁, R₂, hq⟩
    refine ⟨Q₁ + R₁, Q₂ + R₂, ?_⟩
    rw [map_add, map_add, mul_add, mul_add]
    calc
      p + q - (liftSection K (closureQuotMap K p) + liftSection K (closureQuotMap K q))
          = (p - liftSection K (closureQuotMap K p)) + (q - liftSection K (closureQuotMap K q)) := by ring
      _ = ((MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) +
          ((MvPolynomial.X 2 - MvPolynomial.X 0) * R₁ +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * R₂) := by rw [hp, hq]
      _ = _ := by ring
  | mul_X p i ihp =>
    rcases ihp with ⟨Q₁, Q₂, hp⟩
    rw [map_mul, map_mul]
    set L := liftSection K (closureQuotMap K p)
    fin_cases i <;> dsimp only
    · change ∃ Q₁ Q₂, p * MvPolynomial.X 0 -
          L * liftSection K (closureQuotMap K (MvPolynomial.X 0)) = _
      have h0 : liftSection K (closureQuotMap K (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
        simp [closureQuotMap, liftSection]
      rw [h0]
      refine ⟨Q₁ * MvPolynomial.X 0, Q₂ * MvPolynomial.X 0, ?_⟩
      calc
        p * MvPolynomial.X 0 - L * MvPolynomial.X 0 = (p - L) * MvPolynomial.X 0 := by ring
        _ = ((MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) *
            MvPolynomial.X 0 := by rw [hp]
        _ = _ := by ring
    · change ∃ Q₁ Q₂, p * MvPolynomial.X 1 -
          L * liftSection K (closureQuotMap K (MvPolynomial.X 1)) = _
      have h1 : liftSection K (closureQuotMap K (MvPolynomial.X 1)) =
          MvPolynomial.X 0 * MvPolynomial.X 3 := by
        simp [closureQuotMap, liftSection]
      rw [h1]
      refine ⟨Q₁ * MvPolynomial.X 1, Q₂ * MvPolynomial.X 1 + L, ?_⟩
      calc
        p * MvPolynomial.X 1 - L * (MvPolynomial.X 0 * MvPolynomial.X 3)
            = (p - L) * MvPolynomial.X 1 +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * L := by ring
        _ = ((MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) *
            MvPolynomial.X 1 +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * L := by rw [hp]
        _ = _ := by ring
    · change ∃ Q₁ Q₂, p * MvPolynomial.X 2 -
          L * liftSection K (closureQuotMap K (MvPolynomial.X 2)) = _
      have h2 : liftSection K (closureQuotMap K (MvPolynomial.X 2)) = MvPolynomial.X 0 := by
        simp [closureQuotMap, liftSection]
      rw [h2]
      refine ⟨Q₁ * MvPolynomial.X 2 + L, Q₂ * MvPolynomial.X 2, ?_⟩
      calc
        p * MvPolynomial.X 2 - L * MvPolynomial.X 0
            = (p - L) * MvPolynomial.X 2 + (MvPolynomial.X 2 - MvPolynomial.X 0) * L := by ring
        _ = ((MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) *
            MvPolynomial.X 2 + (MvPolynomial.X 2 - MvPolynomial.X 0) * L := by rw [hp]
        _ = _ := by ring
    · change ∃ Q₁ Q₂, p * MvPolynomial.X 3 -
          L * liftSection K (closureQuotMap K (MvPolynomial.X 3)) = _
      have h3 : liftSection K (closureQuotMap K (MvPolynomial.X 3)) = MvPolynomial.X 3 := by
        simp [closureQuotMap, liftSection]
      rw [h3]
      refine ⟨Q₁ * MvPolynomial.X 3, Q₂ * MvPolynomial.X 3, ?_⟩
      calc
        p * MvPolynomial.X 3 - L * MvPolynomial.X 3 = (p - L) * MvPolynomial.X 3 := by ring
        _ = ((MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) *
            MvPolynomial.X 3 := by rw [hp]
        _ = _ := by ring

private noncomputable def embed2 (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
  MvPolynomial.eval₂Hom AddMonoidAlgebra.singleZeroRingHom
    (fun i => match i with
      | ⟨0, _⟩ => AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K)
      | ⟨1, _⟩ => AddMonoidAlgebra.single ((0 : ℤ), (1 : ℕ)) (1 : K))

private lemma blowupDiagMap_eq_comp (K : Type*) [CommRing K] :
    blowupDiagMap K = (embed2 K).comp (closureQuotMap K) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [blowupDiagMap, embed2, closureQuotMap]
  · intro i
    fin_cases i
    · simp [blowupDiagMap, embed2, closureQuotMap]
    · simp [blowupDiagMap, embed2, closureQuotMap, AddMonoidAlgebra.single_mul_single]
    · simp [blowupDiagMap, embed2, closureQuotMap]
    · simp [blowupDiagMap, embed2, closureQuotMap]

private lemma embed2_monomial {K : Type*} [CommRing K] (d : Fin 2 →₀ ℕ) (a : K) :
    embed2 K (MvPolynomial.monomial d a) =
      AddMonoidAlgebra.single (((d 0 : ℕ) : ℤ), d 1) a := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod]
  have hC : embed2 K (MvPolynomial.C a) = AddMonoidAlgebra.single ((0 : ℤ), (0 : ℕ)) a := by
    simp [embed2]; rfl
  rw [hC]
  have hpow0 : ∀ m : ℕ,
      embed2 K (MvPolynomial.X 0 ^ m) = AddMonoidAlgebra.single ((m : ℤ), (0 : ℕ)) (1 : K) := by
    intro m
    induction m with
    | zero => rw [pow_zero, map_one, AddMonoidAlgebra.one_def]; rfl
    | succ m ih =>
      rw [pow_succ, map_mul, ih]
      have hX : embed2 K (MvPolynomial.X 0) = AddMonoidAlgebra.single ((1 : ℤ), (0 : ℕ)) (1 : K) := by
        simp [embed2]
      rw [hX, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
  have hpow1 : ∀ m : ℕ,
      embed2 K (MvPolynomial.X 1 ^ m) = AddMonoidAlgebra.single ((0 : ℤ), m) (1 : K) := by
    intro m
    induction m with
    | zero => rw [pow_zero, map_one, AddMonoidAlgebra.one_def]; rfl
    | succ m ih =>
      rw [pow_succ, map_mul, ih]
      have hX : embed2 K (MvPolynomial.X 1) = AddMonoidAlgebra.single ((0 : ℤ), (1 : ℕ)) (1 : K) := by
        simp [embed2]
      rw [hX, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
  have hprod : (∏ i ∈ d.support, embed2 K (MvPolynomial.X i ^ d i)) =
      ∏ i : Fin 2, embed2 K (MvPolynomial.X i ^ d i) := by
    refine Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => ?_)
    have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [h0]
  rw [map_prod, hprod, Fin.prod_univ_two, hpow0 (d 0), hpow1 (d 1),
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
  congr 1
  ext <;> simp

private lemma embed2_injective (K : Type*) [CommRing K] :
    Function.Injective (embed2 K) := by
  intro p q hpq
  have hsub : embed2 K (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  suffices h0 : p - q = 0 by exact sub_eq_zero.mp h0
  ext d
  rw [MvPolynomial.coeff_zero]
  have hval : (embed2 K (p - q)).coeff (((d 0 : ℕ) : ℤ), d 1) = (p - q).coeff d := by
    conv_lhs => rw [(p - q).as_sum]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single d]
    · rw [embed2_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
    · intro e _ hed
      rw [embed2_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro heq
      apply hed
      ext i
      fin_cases i <;> dsimp only
      · change e 0 = d 0
        have h0 : ((e 0 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) := congrArg Prod.fst heq
        exact_mod_cast h0
      · exact congrArg Prod.snd heq
    · intro hd
      rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, map_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
  rw [← hval, hsub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma blowupDiagMap_eq_zero_iff (K : Type*) [CommRing K] (P : MvPolynomial (Fin 4) K) :
    blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0 := by
  rw [blowupDiagMap_eq_comp K, RingHom.comp_apply]
  constructor
  · intro h
    apply embed2_injective K
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

private lemma blowupDiagMap_ker (K : Type*) [CommRing K] (P : MvPolynomial (Fin 4) K) :
    blowupDiagMap K P = 0 ↔
      ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
        P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
            (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂ := by
  rw [blowupDiagMap_eq_zero_iff K P]
  constructor
  · intro hP
    rcases sub_lift_closureQuot_mem_ideal P with ⟨Q₁, Q₂, hQ⟩
    rw [hP, map_zero, sub_zero] at hQ
    exact ⟨Q₁, Q₂, hQ⟩
  · rintro ⟨Q₁, Q₂, rfl⟩
    rw [map_add, map_mul, map_mul, map_sub, map_sub, map_mul]
    simp [closureQuotMap]

private lemma closureQuotMap_comp_firstChartIncl (K : Type*) [CommRing K] :
    (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [closureQuotMap, firstChartIncl, blowupProjMap]
  · intro i
    fin_cases i <;> simp [closureQuotMap, firstChartIncl, blowupProjMap]

/-! ### Dual numbers `K[ε]/(ε²)` and disproof of formal unramifiedness -/

private structure DualNum (K : Type u) where
  fst : K
  snd : K

private instance {K : Type u} [CommRing K] : Zero (DualNum K) := ⟨⟨0, 0⟩⟩
private instance {K : Type u} [CommRing K] : One (DualNum K) := ⟨⟨1, 0⟩⟩
private instance {K : Type u} [CommRing K] : Add (DualNum K) :=
  ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
private instance {K : Type u} [CommRing K] : Neg (DualNum K) :=
  ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
private instance {K : Type u} [CommRing K] : Mul (DualNum K) :=
  ⟨fun a b => ⟨a.fst * b.fst, a.fst * b.snd + a.snd * b.fst⟩⟩

private instance {K : Type u} [CommRing K] : CommRing (DualNum K) where
  add := (· + ·)
  add_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    congrArg₂ DualNum.mk (add_assoc a1 b1 c1) (add_assoc a2 b2 c2)
  zero := 0
  zero_add := fun ⟨a1, a2⟩ => congrArg₂ DualNum.mk (zero_add a1) (zero_add a2)
  add_zero := fun ⟨a1, a2⟩ => congrArg₂ DualNum.mk (add_zero a1) (add_zero a2)
  nsmul := nsmulRec
  neg := (- ·)
  zsmul := zsmulRec
  neg_add_cancel := fun ⟨a1, a2⟩ => congrArg₂ DualNum.mk (neg_add_cancel a1) (neg_add_cancel a2)
  add_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => congrArg₂ DualNum.mk (add_comm a1 b1) (add_comm a2 b2)
  mul := (· * ·)
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    congrArg₂ DualNum.mk (show a1 * (b1 + c1) = a1 * b1 + a1 * c1 by ring)
      (show a1 * (b2 + c2) + a2 * (b1 + c1) = (a1 * b2 + a2 * b1) + (a1 * c2 + a2 * c1) by ring)
  right_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    congrArg₂ DualNum.mk (show (a1 + b1) * c1 = a1 * c1 + b1 * c1 by ring)
      (show (a1 + b1) * c2 + (a2 + b2) * c1 = (a1 * c2 + a2 * c1) + (b1 * c2 + b2 * c1) by ring)
  zero_mul := fun ⟨a1, a2⟩ =>
    congrArg₂ DualNum.mk (show 0 * a1 = 0 by ring) (show 0 * a2 + 0 * a1 = 0 by ring)
  mul_zero := fun ⟨a1, a2⟩ =>
    congrArg₂ DualNum.mk (show a1 * 0 = 0 by ring) (show a1 * 0 + a2 * 0 = 0 by ring)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ =>
    congrArg₂ DualNum.mk (show (a1 * b1) * c1 = a1 * (b1 * c1) by ring)
      (show (a1 * b1) * c2 + (a1 * b2 + a2 * b1) * c1 =
        a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1) by ring)
  one := 1
  one_mul := fun ⟨a1, a2⟩ =>
    congrArg₂ DualNum.mk (show 1 * a1 = a1 by ring) (show 1 * a2 + 0 * a1 = a2 by ring)
  mul_one := fun ⟨a1, a2⟩ =>
    congrArg₂ DualNum.mk (show a1 * 1 = a1 by ring) (show a1 * 0 + a2 * 1 = a2 by ring)
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ =>
    congrArg₂ DualNum.mk (show a1 * b1 = b1 * a1 by ring)
      (show a1 * b2 + a2 * b1 = b1 * a2 + b2 * a1 by ring)

private def dualProj (K : Type u) [CommRing K] : DualNum K →+* K where
  toFun a := a.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def dualIncl (K : Type u) [CommRing K] : K →+* DualNum K where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by
    change DualNum.mk (a * b) 0 = ⟨a * b, a * 0 + 0 * b⟩
    simp
  map_zero' := rfl
  map_add' a b := by
    change DualNum.mk (a + b) 0 = ⟨a + b, 0 + 0⟩
    simp

private lemma blowupProjMap_not_formally_unramified (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ (D : Type u) (_ : CommRing D) (q : D →+* K),
      Function.Surjective q ∧
      (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
      ∃ α₀ α₁ : MvPolynomial (Fin 2) K →+* D,
        α₀.comp (blowupProjMap K) = α₁.comp (blowupProjMap K) ∧
        q.comp α₀ = q.comp α₁ ∧
        α₀ ≠ α₁ := by
  refine ⟨DualNum K, inferInstance, dualProj K, ?_, ?_, ?_⟩
  · intro a
    exact ⟨⟨a, 0⟩, rfl⟩
  · intro a b ha hb
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    dsimp only [dualProj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at ha hb
    subst ha; subst hb
    change DualNum.mk (0 * 0) (0 * b2 + a2 * 0) = ⟨0, 0⟩
    simp
  · let α₀ : MvPolynomial (Fin 2) K →+* DualNum K :=
      MvPolynomial.eval₂Hom (dualIncl K) (fun _ => (0 : DualNum K))
    let α₁ : MvPolynomial (Fin 2) K →+* DualNum K :=
      MvPolynomial.eval₂Hom (dualIncl K)
        (fun i => match i with
          | ⟨0, _⟩ => (0 : DualNum K)
          | ⟨1, _⟩ => ⟨0, 1⟩)
    refine ⟨α₀, α₁, ?_, ?_, ?_⟩
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [α₀, α₁, blowupProjMap]
      · intro i
        fin_cases i
        · simp [α₀, α₁, blowupProjMap]
        · simp [α₀, α₁, blowupProjMap]
    · apply MvPolynomial.ringHom_ext
      · intro a; simp [α₀, α₁, dualProj, dualIncl]
      · intro i
        fin_cases i
        · simp [α₀, α₁, dualProj]
        · simp [α₀, α₁, dualProj]; rfl
    · intro h
      have h1 := congrFun (congrArg DFunLike.coe h) (MvPolynomial.X 1)
      have h2 := congrArg DualNum.snd h1
      simp only [α₀, α₁, MvPolynomial.eval₂Hom_X'] at h2
      exact zero_ne_one h2

private lemma blowupProjMap_fiber_origin (K : Type u) [CommRing K] :
    ∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
      Function.Injective ev ∧
      ∀ a : K, ev a (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
               ev a (blowupProjMap K (MvPolynomial.X 1)) = 0 := by
  let ev : K → (MvPolynomial (Fin 2) K →+* K) := fun a =>
    MvPolynomial.eval₂Hom (RingHom.id K)
      (fun i => match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => a)
  refine ⟨ev, ?_, ?_⟩
  · intro a b hab
    have := congrFun (congrArg DFunLike.coe hab) (MvPolynomial.X 1)
    simpa [ev] using this
  · intro a
    simp [ev, blowupProjMap]

private lemma blowupProjMap_fiber_empty (K : Type u) [CommRing K] [Nontrivial K] :
    ¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
      φ (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
      φ (blowupProjMap K (MvPolynomial.X 1)) = 1 := by
  rintro ⟨φ, h0, h1⟩
  have hx : φ (MvPolynomial.X 0) = 0 := by simpa [blowupProjMap] using h0
  have hxy : φ (MvPolynomial.X 0 * MvPolynomial.X 1) = 1 := by simpa [blowupProjMap] using h1
  rw [map_mul, hx, zero_mul] at hxy
  exact zero_ne_one hxy

theorem solution :
    (∀ {S ι : Type*} [TopologicalSpace S] (U : ι → Set S),
      (∀ i, IsOpen (U i)) → (⋃ i, U i) = Set.univ →
      (∀ a, (a, a) ∈ coverRel U) ∧
      (∀ a b, (a, b) ∈ coverRel U → (b, a) ∈ coverRel U) ∧
      (∀ a b c, (a, b) ∈ coverRel U → (b, c) ∈ coverRel U → (a, c) ∈ coverRel U) ∧
      IsOpenMap (fun p : coverRel U => p.1.1) ∧
      IsOpenMap (fun p : coverRel U => p.1.2) ∧
      (∃ f : Quot (fun a b => (a, b) ∈ coverRel U) → S, Function.Bijective f) ∧
      (IsClosed (coverRel U) ↔ IsClosed (Set.diagonal S))) ∧
    (∀ (K : Type*) [CommRing K] [Nontrivial K],
      ¬ Function.Surjective (doubledOriginMap K) ∧
      (∀ P : MvPolynomial (Fin 2) K,
        doubledOriginMap K P = 0 ↔
        ∃ Q : MvPolynomial (Fin 2) K, P = (MvPolynomial.X 1 - MvPolynomial.X 0) * Q)) ∧
    (∀ (K : Type u) [CommRing K] [Nontrivial K],
      (∀ P : MvPolynomial (Fin 4) K,
        blowupDiagMap K P = 0 ↔
        ∃ Q₁ Q₂ : MvPolynomial (Fin 4) K,
          P = (MvPolynomial.X 2 - MvPolynomial.X 0) * Q₁ +
              (MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 3) * Q₂) ∧
      (∀ P : MvPolynomial (Fin 4) K, blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0) ∧
      Function.Surjective (closureQuotMap K) ∧
      (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K ∧
      (∃ (D : Type u) (_ : CommRing D) (q : D →+* K),
        Function.Surjective q ∧
        (∀ a b : D, q a = 0 → q b = 0 → a * b = 0) ∧
        ∃ α₀ α₁ : MvPolynomial (Fin 2) K →+* D,
          α₀.comp (blowupProjMap K) = α₁.comp (blowupProjMap K) ∧
          q.comp α₀ = q.comp α₁ ∧
          α₀ ≠ α₁) ∧
      (∃ ev : K → (MvPolynomial (Fin 2) K →+* K),
        Function.Injective ev ∧
        ∀ a : K, ev a (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
                 ev a (blowupProjMap K (MvPolynomial.X 1)) = 0) ∧
      (¬ ∃ φ : MvPolynomial (Fin 2) K →+* K,
        φ (blowupProjMap K (MvPolynomial.X 0)) = 0 ∧
        φ (blowupProjMap K (MvPolynomial.X 1)) = 1)) :=
  ⟨fun U hU hcov =>
      ⟨fun _ => rfl,
       fun _ _ h => h.symm,
       fun _ _ _ h1 h2 => h1.trans h2,
       coverRel_openMap_fst U hU,
       coverRel_openMap_snd U hU,
       coverRel_quot_bijective U hcov,
       coverRel_isClosed_iff U hU hcov⟩,
   fun K _ _ =>
      ⟨doubledOriginMap_not_surjective K,
       doubledOriginMap_ker⟩,
   fun K _ _ =>
      ⟨blowupDiagMap_ker K,
       blowupDiagMap_eq_zero_iff K,
       closureQuotMap_surjective K,
       closureQuotMap_comp_firstChartIncl K,
       blowupProjMap_not_formally_unramified K,
       blowupProjMap_fiber_origin K,
       blowupProjMap_fiber_empty K⟩⟩

end OMA.S_mo_368875

theorem OMA.solution : type_of% @OMA.S_mo_368875.main :=
  OMA.S_mo_368875.solution
