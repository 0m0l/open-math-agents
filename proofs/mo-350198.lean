import OMAStatements.S_mo_350198

namespace OMA.S_mo_350198

open scoped BigOperators

variable {K : Type} [Field K] {n d : ℕ}

private noncomputable instance finiteExterior : Module.Finite K (A K n) :=
  Module.Finite.of_basis (exteriorBasis K n)

private theorem dimExterior : Module.finrank K (A K n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (exteriorBasis K n)]
  simp

private theorem dimV : Module.finrank K (V K d) = d := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin d))]
  simp

private theorem rank_eq_iff_surjective {U : Type} [AddCommGroup U] [Module K U]
    (P : U →ₗ[K] V K d) : imageRank P = d ↔ Function.Surjective P := by
  rw [← LinearMap.range_eq_top]
  constructor
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans dimV.symm)
  · intro h
    unfold imageRank
    rw [h, finrank_top, dimV]

private theorem passes_iff (P : A K n →ₗ[K] V K d) :
    passes P ↔ Function.Surjective P ∧
      ∀ (i : Fin n) (x : A K n), P x = 0 → P (generatorMul K i x) = 0 := by
  unfold passes
  rw [rank_eq_iff_surjective]
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨hP, fun i x hx => ?_⟩
    let Q := P.prod (P.comp (generatorMul K i))
    have hle : LinearMap.ker Q ≤ LinearMap.ker P := by
      intro y hy
      exact congrArg Prod.fst (LinearMap.mem_ker.mp hy)
    have hRank : Module.finrank K (LinearMap.range Q) =
        Module.finrank K (LinearMap.range P) :=
      (h i).trans ((rank_eq_iff_surjective P).2 hP).symm
    have hQ := Q.finrank_range_add_finrank_ker
    have hPQ := P.finrank_range_add_finrank_ker
    have hker : LinearMap.ker Q = LinearMap.ker P :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    have hxQ : x ∈ LinearMap.ker Q := hker ▸ LinearMap.mem_ker.mpr hx
    exact congrArg Prod.snd (LinearMap.mem_ker.mp hxQ)
  · rintro ⟨hP, h⟩
    refine ⟨hP, fun i => ?_⟩
    let Q := P.prod (P.comp (generatorMul K i))
    have hker : LinearMap.ker Q = LinearMap.ker P := by
      ext x
      constructor
      · intro hx
        exact LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp hx))
      · intro hx
        have hzero := LinearMap.mem_ker.mp hx
        exact LinearMap.mem_ker.mpr (Prod.ext hzero (h i x hzero))
    have hQ := Q.finrank_range_add_finrank_ker
    have hPQ := P.finrank_range_add_finrank_ker
    rw [hker] at hQ
    have hRank : Module.finrank K (LinearMap.range Q) =
        Module.finrank K (LinearMap.range P) := by omega
    exact hRank.trans ((rank_eq_iff_surjective P).2 hP)

private theorem closed_mul (S : Submodule K (A K n))
    (hS : ∀ (i : Fin n) (x : A K n), x ∈ S → generatorMul K i x ∈ S)
    (a x : A K n) (hx : x ∈ S) : a * x ∈ S := by
  induction a using ExteriorAlgebra.induction generalizing x with
  | algebraMap r =>
      simpa only [Algebra.smul_def] using S.smul_mem r hx
  | ι v =>
      let b := Pi.basisFun K (Fin n)
      have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
      rw [hv, map_sum, Finset.sum_mul]
      refine S.sum_mem (fun i _ => ?_)
      rw [map_smul, smul_mul_assoc]
      exact S.smul_mem _ (hS i x hx)
  | mul a b ha hb =>
      rw [mul_assoc]
      exact ha (b * x) (hb x hx)
  | add a b ha hb =>
      rw [add_mul]
      exact S.add_mem (ha x hx) (hb x hx)

private def restricted (I : Submodule (A K n) (A K n)) : Submodule K (A K n) :=
  I.restrictScalars K

private def kernelIdeal (P : A K n →ₗ[K] V K d) (hP : passes P) :
    Submodule (A K n) (A K n) where
  carrier := LinearMap.ker P
  zero_mem' := (LinearMap.ker P).zero_mem
  add_mem' := (LinearMap.ker P).add_mem
  smul_mem' a x hx := closed_mul (LinearMap.ker P)
    (fun i y hy => LinearMap.mem_ker.mpr ((passes_iff P).mp hP |>.2 i y
      (LinearMap.mem_ker.mp hy))) a x hx

private noncomputable def codim (I : Submodule (A K n) (A K n)) :
    Fin (2 ^ n + 1) :=
  ⟨Module.finrank K ((A K n) ⧸ restricted I), by
    have h := (restricted I).finrank_quotient_le
    rw [dimExterior] at h
    omega⟩

private abbrev Fiber (K : Type) [Field K] (n : ℕ) (d : Fin (2 ^ n + 1)) :=
  {I : Submodule (A K n) (A K n) // codim I = d}

private abbrev GoodMap (K : Type) [Field K] (n d : ℕ) :=
  {P : A K n →ₗ[K] V K d // passes P}

private theorem quotient_ker (I : Submodule (A K n) (A K n))
    (e : ((A K n) ⧸ restricted I) ≃ₗ[K] V K d) :
    LinearMap.ker (e.toLinearMap.comp (restricted I).mkQ) = restricted I := by
  ext x
  change e ((restricted I).mkQ x) = 0 ↔ x ∈ restricted I
  rw [← e.map_zero, e.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

private noncomputable def onQuotient (d : Fin (2 ^ n + 1))
    (z : Σ I : Fiber K n d, ((A K n) ⧸ restricted I.1) ≃ₗ[K] V K d) :
    GoodMap K n d := by
  rcases z with ⟨I, e⟩
  let P := e.toLinearMap.comp (restricted I.1).mkQ
  refine ⟨P, (passes_iff P).2 ⟨e.surjective.comp (restricted I.1).mkQ_surjective, ?_⟩⟩
  intro i x hx
  apply LinearMap.mem_ker.mp
  rw [quotient_ker I.1 e]
  have hxI : x ∈ restricted I.1 := quotient_ker I.1 e ▸ LinearMap.mem_ker.mpr hx
  exact I.1.smul_mem _ hxI

private theorem onQuotient_bijective (d : Fin (2 ^ n + 1)) :
    Function.Bijective (onQuotient (K := K) d) := by
  constructor
  · rintro ⟨⟨I, hI⟩, e⟩ ⟨⟨J, hJ⟩, f⟩ h
    have hmap : e.toLinearMap.comp (restricted I).mkQ =
        f.toLinearMap.comp (restricted J).mkQ := congrArg Subtype.val h
    have hIJ : I = J := by
      have hk := congrArg LinearMap.ker hmap
      rw [quotient_ker I e, quotient_ker J f] at hk
      ext x
      change x ∈ restricted I ↔ x ∈ restricted J
      rw [hk]
    subst J
    have hef : e = f := by
      apply LinearEquiv.ext
      intro x
      obtain ⟨a, rfl⟩ := (restricted I).mkQ_surjective x
      exact LinearMap.congr_fun hmap a
    subst f
    rfl
  · rintro ⟨P, hP⟩
    let I := kernelIdeal P hP
    have hk : restricted I = LinearMap.ker P := by ext x; rfl
    let e : ((A K n) ⧸ restricted I) ≃ₗ[K] V K d :=
      hk ▸ P.quotKerEquivOfSurjective ((passes_iff P).mp hP).1
    have hd : codim I = d := by
      apply Fin.ext
      exact e.finrank_eq.trans dimV
    refine ⟨⟨⟨I, hd⟩, e⟩, Subtype.ext ?_⟩
    change e.toLinearMap.comp (restricted I).mkQ = P
    apply LinearMap.ext
    intro x
    change e (Submodule.Quotient.mk x) = P x
    dsimp only [e]
    generalize restricted I = S at hk ⊢
    subst S
    exact P.quotKerEquivOfSurjective_apply_mk _ x

private noncomputable def isoEquiv (d : Fin (2 ^ n + 1)) (I : Fiber K n d) :
    (((A K n) ⧸ restricted I.1) ≃ₗ[K] V K d) ≃ (V K d ≃ₗ[K] V K d) := by
  let e : ((A K n) ⧸ restricted I.1) ≃ₗ[K] V K d :=
    LinearEquiv.ofFinrankEq _ _ ((congrArg Fin.val I.2).trans dimV.symm)
  exact {
    toFun := fun f => e.symm.trans f
    invFun := fun g => e.trans g
    left_inv := fun f => by ext x; simp
    right_inv := fun g => by ext x; simp }

private theorem countGood :
    goodMatrixCount K n d = Nat.card (GoodMap K n d) :=
  Nat.card_congr (((exteriorBasis K n).constr K).toEquiv.subtypeEquiv
    (fun _ => Iff.rfl))

private theorem countUnits :
    invertibleMatrixCount K d = Nat.card (V K d ≃ₗ[K] V K d) := by
  let E : (Fin d → V K d) ≃ (V K d →ₗ[K] V K d) :=
    ((Pi.basisFun K (Fin d)).constr K).toEquiv
  have hcols : invertibleMatrixCount K d =
      Nat.card {P : V K d →ₗ[K] V K d // imageRank P = d} :=
    Nat.card_congr (E.subtypeEquiv (fun _ => Iff.rfl))
  let forget (e : V K d ≃ₗ[K] V K d) : {P : V K d →ₗ[K] V K d // imageRank P = d} :=
    ⟨e.toLinearMap, (rank_eq_iff_surjective _).2 e.surjective⟩
  have hf : Function.Bijective forget := by
    constructor
    · intro e f h
      exact LinearEquiv.ext (LinearMap.congr_fun (congrArg Subtype.val h))
    · intro P
      have hs := (rank_eq_iff_surjective P.1).1 P.2
      have hi := LinearMap.injective_iff_surjective.mpr hs
      exact ⟨LinearEquiv.ofBijective P.1 ⟨hi, hs⟩, Subtype.ext rfl⟩
  exact hcols.trans (Nat.card_congr (Equiv.ofBijective forget hf).symm)

private theorem countFiber [Finite K] (d : Fin (2 ^ n + 1)) :
    Nat.card (Fiber K n d) = goodMatrixCount K n d / invertibleMatrixCount K d := by
  let E := (Equiv.ofBijective _ (onQuotient_bijective (K := K) d)).symm.trans
    ((Equiv.sigmaCongrRight (isoEquiv d)).trans (Equiv.sigmaEquivProd _ _))
  rw [countGood, countUnits, Nat.card_congr E, Nat.card_prod]
  have : Nonempty (V K d ≃ₗ[K] V K d) := ⟨LinearEquiv.refl K _⟩
  have : Finite (V K d ≃ₗ[K] V K d) :=
    Finite.of_injective (fun e : V K d ≃ₗ[K] V K d => (e : V K d → V K d))
      (fun _ _ h => LinearEquiv.ext (congrFun h))
  exact (Nat.mul_div_cancel _ Nat.card_pos).symm

end OMA.S_mo_350198

theorem OMA.solution : type_of% @OMA.S_mo_350198.main := by
  intro K _ _ n
  classical
  open OMA.S_mo_350198 in
  have : Finite (A K n) :=
    Finite.of_injective _ (exteriorBasis K n).equivFun.injective
  open OMA.S_mo_350198 in
  have : Finite (Submodule (A K n) (A K n)) :=
    Finite.of_injective (fun I : Submodule (A K n) (A K n) => (I : Set (A K n)))
      SetLike.coe_injective
  open OMA.S_mo_350198 in
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (codim (K := K) (n := n))), Nat.card_sigma]
  open OMA.S_mo_350198 in
  exact Finset.sum_congr rfl (fun d _ => countFiber d)
