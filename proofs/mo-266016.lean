import OMAStatements.S_mo_266016

/-!
# Disproof of MO 266016 (Are these convex cones polyhedral?)

Disproves `OMA.S_mo_266016.main` at `p = 2` and `n = 18` by proving that the conic hull
`gamma 2 18` is not closed (hence not polyhedral), following Hua Sun,
Linear Rank Cones Are Not Polyhedral (arXiv:2612.07556, Corollary 1 / Section 7.2).
-/


namespace MO266016

open OMA.S_mo_266016

/-- Rank vector of `n` subspaces `U 0, ..., U (n-1)` of a `ZMod 2`-space `V`. -/
noncomputable def rankVec {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin n → Submodule (ZMod 2) V) : Idx n → ℝ :=
  fun α => (Module.finrank (ZMod 2) ↥(⨆ i ∈ α.1, U i) : ℝ)

/-- Dual annihilator of a nonempty finite infimum of subspaces is the supremum of their
dual annihilators. -/
lemma dualAnnihilator_biInf {ι : Type*} [DecidableEq ι] {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (s : Finset ι) (hs : s.Nonempty) (W : ι → Submodule K V) :
    Submodule.dualAnnihilator (⨅ i ∈ s, W i) = ⨆ i ∈ s, Submodule.dualAnnihilator (W i) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · rw [Finset.iInf_insert, Finset.iSup_insert, Subspace.dualAnnihilator_inf_eq, ih ht]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simp

/-- Every `indexVector 2 n d W` equals the `rankVec` of the dual annihilators of `W`. -/
lemma indexVector_two_eq_rankVec_dualAnnihilator {n d : ℕ}
    (W : Fin n → Submodule (ZMod 2) (Fin d → ZMod 2)) :
    indexVector 2 n d W = rankVec (fun i => Submodule.dualAnnihilator (W i)) := by
  funext α
  unfold indexVector rankVec
  rw [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (⨅ i ∈ α.1, W i)
  rw [Module.finrank_fin_fun] at hsum
  have hsub : d - Module.finrank (ZMod 2) ↥(⨅ i ∈ α.1, W i) =
      Module.finrank (ZMod 2) ↥(Submodule.dualAnnihilator (⨅ i ∈ α.1, W i)) := by
    omega
  rw [hsub, dualAnnihilator_biInf α.1 α.2 W]

/-- Standard dot-product linear equivalence from `Fin d → ZMod 2` to its dual. -/
def dotDualEquiv (d : ℕ) : (Fin d → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin d → ZMod 2) where
  toFun v :=
    { toFun := fun u => ∑ k : Fin d, u k * v k
      map_add' := fun u₁ u₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
  invFun f k := f (Pi.single k 1)
  map_add' v₁ v₂ := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]
  left_inv v := by
    funext k
    simp [Pi.single_apply]
  right_inv f := by
    apply LinearMap.ext
    intro u
    have hu : u = ∑ k : Fin d, u k • Pi.single k (1 : ZMod 2) := by
      funext j
      simp [Pi.single_apply]
    conv_rhs => rw [hu]
    simp [map_sum, map_smul, smul_eq_mul]

/-- Orthogonal complement in `Fin d → ZMod 2` via `dotDualEquiv`. -/
def dotOrth {d : ℕ} (U : Submodule (ZMod 2) (Fin d → ZMod 2)) :
    Submodule (ZMod 2) (Fin d → ZMod 2) :=
  U.dualAnnihilator.comap (dotDualEquiv d).toLinearMap

lemma mem_dotOrth {d : ℕ} (U : Submodule (ZMod 2) (Fin d → ZMod 2)) (v : Fin d → ZMod 2) :
    v ∈ dotOrth U ↔ ∀ u ∈ U, ∑ k : Fin d, u k * v k = 0 := by
  simp only [dotOrth, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  rfl

lemma dotOrth_biSup {n d : ℕ} (s : Finset (Fin n))
    (U : Fin n → Submodule (ZMod 2) (Fin d → ZMod 2)) :
    (⨅ i ∈ s, dotOrth (U i)) = dotOrth (⨆ i ∈ s, U i) := by
  ext v
  simp only [Submodule.mem_iInf, mem_dotOrth]
  constructor
  · intro hv u hu
    have hle : (⨆ i ∈ s, U i) ≤
        LinearMap.ker ((dotDualEquiv d v) : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      refine iSup₂_le fun i hi => ?_
      intro x hx
      exact hv i hi x hx
    exact hle hu
  · intro hv i hi u hu
    exact hv u (le_iSup₂ (f := fun i (_ : i ∈ s) => U i) i hi hu)

lemma finrank_dotOrth {d : ℕ} (U : Submodule (ZMod 2) (Fin d → ZMod 2)) :
    Module.finrank (ZMod 2) ↥(dotOrth U) + Module.finrank (ZMod 2) ↥U = d := by
  have hmap : (dotOrth U).map (dotDualEquiv d).toLinearMap = Submodule.dualAnnihilator U := by
    apply Submodule.map_comap_eq_self
    intro f _
    exact ⟨(dotDualEquiv d).symm f, (dotDualEquiv d).apply_symm_apply f⟩
  have heq : Module.finrank (ZMod 2) ↥(dotOrth U) =
      Module.finrank (ZMod 2) ↥(Submodule.dualAnnihilator U) := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective (dotDualEquiv d).toLinearMap
      (dotDualEquiv d).injective (dotOrth U)).finrank_eq
  rw [heq, add_comm]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rwa [Module.finrank_fin_fun] at hsum

/-- Every `rankVec U` on `Fin d → ZMod 2` is realized as `indexVector 2 n d W`
for `W i = dotOrth (U i)`. -/
lemma rankVec_eq_indexVector_two {n d : ℕ}
    (U : Fin n → Submodule (ZMod 2) (Fin d → ZMod 2)) :
    rankVec U = indexVector 2 n d (fun i => dotOrth (U i)) := by
  funext α
  unfold rankVec indexVector
  rw [Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [dotOrth_biSup α.1 U]
  have hsum := finrank_dotOrth (⨆ i ∈ α.1, U i)
  have hsub : Module.finrank (ZMod 2) ↥(⨆ i ∈ α.1, U i) =
      d - Module.finrank (ZMod 2) ↥(dotOrth (⨆ i ∈ α.1, U i)) := by
    omega
  rw [hsub]

/-- Every `rankVec U` on `Fin d → ZMod 2` lies in `gamma 2 n`. -/
lemma rankVec_mem_gamma_two {n d : ℕ}
    (U : Fin n → Submodule (ZMod 2) (Fin d → ZMod 2)) :
    rankVec U ∈ gamma 2 n := by
  apply Submodule.subset_span
  exact ⟨d, fun i => dotOrth (U i), rankVec_eq_indexVector_two U⟩

end MO266016


namespace MO266016

/-- Conjugation by a linear equivalence `M : E ≃ₗ[K] E` as an algebra equivalence on `End_K(E)`. -/
def conjAlgEquiv {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (M : E ≃ₗ[K] E) : Module.End K E ≃ₐ[K] Module.End K E where
  toFun B := M.toLinearMap ∘ₗ B ∘ₗ M.symm.toLinearMap
  invFun B := M.symm.toLinearMap ∘ₗ B ∘ₗ M.toLinearMap
  left_inv B := by
    ext x
    simp
  right_inv B := by
    ext x
    simp
  map_mul' B₁ B₂ := by
    ext x
    simp [Module.End.mul_eq_comp]
  map_add' B₁ B₂ := by
    ext x
    simp
  commutes' c := by
    ext x
    simp

/-- Parity bound at zero violation (Hua Sun, Lemma 3(b)):
in a finite-dimensional vector space `E`, if invertible maps `T, M` and a subspace `P ≤ E`
satisfy `M ∘ T = T² ∘ M`, `T²(P) ≤ P`, and `P ⊓ T⁻¹(P) = ⊥`, then `P = ⊥`. -/
lemma parity_eq_bot_of_zero_violation {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E]
    (T M : E ≃ₗ[K] E) (P : Submodule K E)
    (hconj : M.toLinearMap ∘ₗ T.toLinearMap = (T.toLinearMap ^ 2) ∘ₗ M.toLinearMap)
    (hT2 : ∀ u ∈ P, T (T u) ∈ P)
    (hsep : ∀ u ∈ P, T u ∈ P → u = 0) :
    P = ⊥ := by
  let t : Module.End K E := T.toLinearMap
  let AT : Subalgebra K (Module.End K E) := Algebra.adjoin K ({t} : Set (Module.End K E))
  let AT2 : Subalgebra K (Module.End K E) := Algebra.adjoin K ({t ^ 2} : Set (Module.End K E))
  have hle : AT2 ≤ AT := by
    refine Algebra.adjoin_le ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx, sq]
    exact Subalgebra.mul_mem AT (Algebra.subset_adjoin rfl) (Algebra.subset_adjoin rfl)
  have hconj_t : conjAlgEquiv M t = t ^ 2 := by
    ext x
    have h1 := LinearMap.congr_fun hconj (M.symm x)
    simp only [conjAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1 ⊢
    exact h1
  have hmap : AT.map (conjAlgEquiv M).toAlgHom = AT2 := by
    rw [AlgHom.map_adjoin]
    simp [AT2, hconj_t]
  have hfin_eq : Module.finrank K ↥AT2.toSubmodule = Module.finrank K ↥AT.toSubmodule := by
    have hsub : AT2.toSubmodule = AT.toSubmodule.map (conjAlgEquiv M).toLinearEquiv.toLinearMap := by
      rw [← hmap]
      rfl
    rw [hsub]
    exact (Submodule.equivMapOfInjective (conjAlgEquiv M).toLinearEquiv.toLinearMap
      (conjAlgEquiv M).injective AT.toSubmodule).finrank_eq.symm
  have heq_sub : AT2.toSubmodule = AT.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  have ht_mem : t ∈ AT2 := by
    have hmem : t ∈ AT.toSubmodule := Algebra.subset_adjoin rfl
    rw [← heq_sub] at hmem
    exact hmem
  have hpres : ∀ B ∈ AT2, ∀ u ∈ P, B u ∈ P := by
    intro B hB
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hB
    · intro x hx u hu
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      simpa [t, sq, Module.End.mul_apply] using hT2 u hu
    · intro r u hu
      simpa [Algebra.algebraMap_eq_smul_one] using P.smul_mem r hu
    · intro x y _ _ hx hy u hu
      simpa using P.add_mem (hx u hu) (hy u hu)
    · intro x y _ _ hx hy u hu
      simpa [Module.End.mul_apply] using hx (y u) (hy u hu)
  rw [eq_bot_iff]
  intro u hu
  exact hsep u hu (hpres t ht_mem u hu)

end MO266016


namespace MO266016

open OMA.S_mo_266016
open scoped NNReal

/-! ### Linear functionals on `Idx 18 → ℝ` -/

noncomputable def evalSet (s : Finset (Fin 18)) : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  if h : s.Nonempty then LinearMap.proj ⟨s, h⟩ else 0

lemma finrank_eq_of_sub_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {S T : Submodule (ZMod 2) V} (h : S = T) :
    Module.finrank (ZMod 2) ↥S = Module.finrank (ZMod 2) ↥T := by
  subst h; rfl

lemma evalSet_rankVec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (s : Finset (Fin 18)) :
    evalSet s (rankVec U) = (Module.finrank (ZMod 2) ↥(⨆ i ∈ s, U i) : ℝ) := by
  by_cases hs : s.Nonempty
  · simp [evalSet, hs, rankVec]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst he
    have hbot : (⨆ i ∈ (∅ : Finset (Fin 18)), U i) = ⊥ := by simp
    rw [evalSet, dif_neg hs, LinearMap.zero_apply, finrank_eq_of_sub_eq hbot]
    simp

lemma biSup_union {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    (⨆ i ∈ A ∪ B, U i) = (⨆ i ∈ A, U i) ⊔ (⨆ i ∈ B, U i) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Finset.mem_union.mp hi with hA | hB
    · exact le_sup_of_le_left (le_iSup₂ (f := fun i (_ : i ∈ A) => U i) i hA)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun i (_ : i ∈ B) => U i) i hB)
  · refine sup_le ?_ ?_
    · refine iSup₂_le fun i hi =>
        le_iSup₂ (f := fun i (_ : i ∈ A ∪ B) => U i) i (Finset.mem_union_left B hi)
    · refine iSup₂_le fun i hi =>
        le_iSup₂ (f := fun i (_ : i ∈ A ∪ B) => U i) i (Finset.mem_union_right A hi)

lemma biSup_singleton {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (a : Fin 18) :
    (⨆ i ∈ ({a} : Finset (Fin 18)), U i) = U a := by
  simp

lemma biSup_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (a b : Fin 18) :
    (⨆ i ∈ ({a, b} : Finset (Fin 18)), U i) = U a ⊔ U b := by
  rw [Finset.iSup_insert, biSup_singleton]

lemma biSup_triple {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (a b c : Fin 18) :
    (⨆ i ∈ ({a, b, c} : Finset (Fin 18)), U i) = U a ⊔ U b ⊔ U c := by
  rw [Finset.iSup_insert, biSup_pair, sup_assoc]

noncomputable def interF (A B : Finset (Fin 18)) : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  evalSet A + evalSet B - evalSet (A ∪ B)

lemma interF_rankVec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    interF A B (rankVec U) =
      (Module.finrank (ZMod 2) ↥((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i)) : ℝ) := by
  simp only [interF, LinearMap.sub_apply, LinearMap.add_apply, evalSet_rankVec]
  rw [finrank_eq_of_sub_eq (biSup_union U A B)]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i ∈ A, U i) (⨆ i ∈ B, U i)
  have hR : (Module.finrank (ZMod 2) ↥((⨆ i ∈ A, U i) ⊔ (⨆ i ∈ B, U i)) : ℝ) +
      (Module.finrank (ZMod 2) ↥((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i)) : ℝ) =
      (Module.finrank (ZMod 2) ↥(⨆ i ∈ A, U i) : ℝ) +
      (Module.finrank (ZMod 2) ↥(⨆ i ∈ B, U i) : ℝ) := by
    exact_mod_cast h
  linarith

lemma interF_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    0 ≤ interF A B (rankVec U) := by
  rw [interF_rankVec]
  exact Nat.cast_nonneg _

lemma interF_rankVec_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    interF A B (rankVec U) = 0 ↔ (⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i) = ⊥ := by
  rw [interF_rankVec, Nat.cast_eq_zero, Submodule.finrank_eq_zero]

noncomputable def contF (A B : Finset (Fin 18)) : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  evalSet (A ∪ B) - evalSet B

lemma contF_rankVec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    contF A B (rankVec U) =
      (Module.finrank (ZMod 2) ↥((⨆ i ∈ A, U i) ⊔ (⨆ i ∈ B, U i)) : ℝ) -
      (Module.finrank (ZMod 2) ↥(⨆ i ∈ B, U i) : ℝ) := by
  simp only [contF, LinearMap.sub_apply, evalSet_rankVec]
  rw [finrank_eq_of_sub_eq (biSup_union U A B)]

lemma contF_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    0 ≤ contF A B (rankVec U) := by
  rw [contF_rankVec, sub_nonneg]
  exact_mod_cast Submodule.finrank_mono (le_sup_right : (⨆ i ∈ B, U i) ≤ _)

lemma contF_rankVec_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (A B : Finset (Fin 18)) :
    contF A B (rankVec U) = 0 ↔ (⨆ i ∈ A, U i) ≤ (⨆ i ∈ B, U i) := by
  rw [contF_rankVec, sub_eq_zero, Nat.cast_inj]
  constructor
  · intro h
    have heq := Submodule.eq_of_le_of_finrank_eq
      (le_sup_right : (⨆ i ∈ B, U i) ≤ (⨆ i ∈ A, U i) ⊔ (⨆ i ∈ B, U i)) h.symm
    exact le_sup_left.trans heq.symm.le
  · intro h
    rw [sup_eq_right.mpr h]

noncomputable def gateF (z : Fin 18) (A B : Finset (Fin 18)) : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  (2 : ℝ) • (contF {z} A + contF {z} B) + interF A B - evalSet {z}

lemma gateF_rankVec_ge_dist {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (z : Fin 18) (A B : Finset (Fin 18)) :
    (Module.finrank (ZMod 2) ↥(U z ⊔ ((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i))) : ℝ) -
      (Module.finrank (ZMod 2) ↥(U z ⊓ ((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i))) : ℝ) ≤
      gateF z A B (rankVec U) := by
  set Z := U z
  set X := ⨆ i ∈ A, U i
  set Y := ⨆ i ∈ B, U i
  simp only [gateF, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, contF_rankVec, interF_rankVec, evalSet_rankVec]
  rw [finrank_eq_of_sub_eq (congrArg (· ⊔ X) (biSup_singleton U z)),
      finrank_eq_of_sub_eq (congrArg (· ⊔ Y) (biSup_singleton U z)),
      finrank_eq_of_sub_eq (biSup_singleton U z)]
  have hZX : (Module.finrank (ZMod 2) ↥(Z ⊔ X) : ℝ) + (Module.finrank (ZMod 2) ↥(Z ⊓ X) : ℝ) =
      (Module.finrank (ZMod 2) ↥Z : ℝ) + (Module.finrank (ZMod 2) ↥X : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq Z X
  have hZY : (Module.finrank (ZMod 2) ↥(Z ⊔ Y) : ℝ) + (Module.finrank (ZMod 2) ↥(Z ⊓ Y) : ℝ) =
      (Module.finrank (ZMod 2) ↥Z : ℝ) + (Module.finrank (ZMod 2) ↥Y : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq Z Y
  have hinf_eq : (Z ⊓ X) ⊓ (Z ⊓ Y) = Z ⊓ (X ⊓ Y) := by
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right))
  have hZXZY : (Module.finrank (ZMod 2) ↥((Z ⊓ X) ⊔ (Z ⊓ Y)) : ℝ) +
      (Module.finrank (ZMod 2) ↥(Z ⊓ (X ⊓ Y)) : ℝ) =
      (Module.finrank (ZMod 2) ↥(Z ⊓ X) : ℝ) + (Module.finrank (ZMod 2) ↥(Z ⊓ Y) : ℝ) := by
    rw [← hinf_eq]
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Z ⊓ X) (Z ⊓ Y)
  have hleZ : (Module.finrank (ZMod 2) ↥((Z ⊓ X) ⊔ (Z ⊓ Y)) : ℝ) ≤
      (Module.finrank (ZMod 2) ↥Z : ℝ) := by
    exact_mod_cast Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
  have hZXY : (Module.finrank (ZMod 2) ↥(Z ⊔ (X ⊓ Y)) : ℝ) +
      (Module.finrank (ZMod 2) ↥(Z ⊓ (X ⊓ Y)) : ℝ) =
      (Module.finrank (ZMod 2) ↥Z : ℝ) + (Module.finrank (ZMod 2) ↥(X ⊓ Y) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq Z (X ⊓ Y)
  linarith

lemma gateF_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (z : Fin 18) (A B : Finset (Fin 18)) :
    0 ≤ gateF z A B (rankVec U) := by
  have h1 := gateF_rankVec_ge_dist U z A B
  have h2 : (Module.finrank (ZMod 2) ↥(U z ⊓ ((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i))) : ℝ) ≤
      (Module.finrank (ZMod 2) ↥(U z ⊔ ((⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i))) : ℝ) := by
    exact_mod_cast Submodule.finrank_mono (inf_le_left.trans le_sup_left)
  linarith

lemma gateF_rankVec_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (z : Fin 18) (A B : Finset (Fin 18)) :
    gateF z A B (rankVec U) = 0 ↔ U z = (⨆ i ∈ A, U i) ⊓ (⨆ i ∈ B, U i) := by
  set Z := U z
  set X := ⨆ i ∈ A, U i
  set Y := ⨆ i ∈ B, U i
  constructor
  · intro hz
    have h1 := gateF_rankVec_ge_dist U z A B
    have h2 : (Module.finrank (ZMod 2) ↥(Z ⊓ (X ⊓ Y)) : ℝ) ≤
        (Module.finrank (ZMod 2) ↥(Z ⊔ (X ⊓ Y)) : ℝ) := by
      exact_mod_cast Submodule.finrank_mono (inf_le_left.trans le_sup_left)
    have hfeq : Module.finrank (ZMod 2) ↥(Z ⊓ (X ⊓ Y)) =
        Module.finrank (ZMod 2) ↥(Z ⊔ (X ⊓ Y)) := by
      exact_mod_cast (by linarith : (Module.finrank (ZMod 2) ↥(Z ⊓ (X ⊓ Y)) : ℝ) =
        (Module.finrank (ZMod 2) ↥(Z ⊔ (X ⊓ Y)) : ℝ))
    have heq := Submodule.eq_of_le_of_finrank_eq (inf_le_left.trans le_sup_left) hfeq
    apply le_antisymm
    · exact le_sup_left.trans (heq.symm.le.trans inf_le_right)
    · exact le_sup_right.trans (heq.symm.le.trans inf_le_left)
  · intro heq
    have hZX : Z ⊔ X = X := sup_eq_right.mpr (heq.le.trans inf_le_left)
    have hZY : Z ⊔ Y = Y := sup_eq_right.mpr (heq.le.trans inf_le_right)
    simp only [gateF, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, contF_rankVec, interF_rankVec, evalSet_rankVec]
    rw [finrank_eq_of_sub_eq (congrArg (· ⊔ X) (biSup_singleton U z)),
        finrank_eq_of_sub_eq (congrArg (· ⊔ Y) (biSup_singleton U z)),
        finrank_eq_of_sub_eq (biSup_singleton U z)]
    rw [finrank_eq_of_sub_eq hZX, finrank_eq_of_sub_eq hZY, finrank_eq_of_sub_eq heq]
    ring

noncomputable def dirF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  evalSet {0} + evalSet {1} + evalSet {2} - evalSet {0, 1, 2}

lemma dirF_rankVec {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) :
    dirF (rankVec U) =
      (Module.finrank (ZMod 2) ↥(U 0 ⊓ U 1) : ℝ) +
      (Module.finrank (ZMod 2) ↥((U 0 ⊔ U 1) ⊓ U 2) : ℝ) := by
  simp only [dirF, LinearMap.sub_apply, LinearMap.add_apply, evalSet_rankVec]
  rw [finrank_eq_of_sub_eq (biSup_singleton U 0),
      finrank_eq_of_sub_eq (biSup_singleton U 1),
      finrank_eq_of_sub_eq (biSup_singleton U 2),
      finrank_eq_of_sub_eq (biSup_triple U 0 1 2)]
  have h1 : (Module.finrank (ZMod 2) ↥(U 0 ⊔ U 1) : ℝ) +
      (Module.finrank (ZMod 2) ↥(U 0 ⊓ U 1) : ℝ) =
      (Module.finrank (ZMod 2) ↥(U 0) : ℝ) + (Module.finrank (ZMod 2) ↥(U 1) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (U 0) (U 1)
  have h2 : (Module.finrank (ZMod 2) ↥((U 0 ⊔ U 1) ⊔ U 2) : ℝ) +
      (Module.finrank (ZMod 2) ↥((U 0 ⊔ U 1) ⊓ U 2) : ℝ) =
      (Module.finrank (ZMod 2) ↥(U 0 ⊔ U 1) : ℝ) + (Module.finrank (ZMod 2) ↥(U 2) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (U 0 ⊔ U 1) (U 2)
  linarith

lemma dirF_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin 18 → Submodule (ZMod 2) V) :
    0 ≤ dirF (rankVec U) := by
  rw [dirF_rankVec]
  positivity

lemma dirF_rankVec_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin 18 → Submodule (ZMod 2) V) :
    dirF (rankVec U) = 0 ↔ U 0 ⊓ U 1 = ⊥ ∧ (U 0 ⊔ U 1) ⊓ U 2 = ⊥ := by
  rw [dirF_rankVec]
  have h0 : (0 : ℝ) ≤ (Module.finrank (ZMod 2) ↥(U 0 ⊓ U 1) : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (Module.finrank (ZMod 2) ↥((U 0 ⊔ U 1) ⊓ U 2) : ℝ) := Nat.cast_nonneg _
  constructor
  · intro hz
    have ha : (Module.finrank (ZMod 2) ↥(U 0 ⊓ U 1) : ℝ) = 0 := by linarith
    have hb : (Module.finrank (ZMod 2) ↥((U 0 ⊔ U 1) ⊓ U 2) : ℝ) = 0 := by linarith
    rw [Nat.cast_eq_zero, Submodule.finrank_eq_zero] at ha hb
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    simp

noncomputable def graphInputPen (g i j : Fin 18) : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  contF {g} {i, j} + interF {g} {i} + interF {g} {j} + contF {j} {g, i} + contF {i} {g, j}

lemma graphInputPen_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin 18 → Submodule (ZMod 2) V) (g i j : Fin 18) :
    0 ≤ graphInputPen g i j (rankVec U) := by
  simp only [graphInputPen, LinearMap.add_apply]
  have h1 := contF_rankVec_nonneg U {g} {i, j}
  have h2 := interF_rankVec_nonneg U {g} {i}
  have h3 := interF_rankVec_nonneg U {g} {j}
  have h4 := contF_rankVec_nonneg U {j} {g, i}
  have h5 := contF_rankVec_nonneg U {i} {g, j}
  linarith

lemma graphInputPen_rankVec_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin 18 → Submodule (ZMod 2) V) (g i j : Fin 18) :
    graphInputPen g i j (rankVec U) = 0 ↔
      U g ≤ U i ⊔ U j ∧ U g ⊓ U i = ⊥ ∧ U g ⊓ U j = ⊥ ∧ U j ≤ U g ⊔ U i ∧ U i ≤ U g ⊔ U j := by
  have h1 := contF_rankVec_nonneg U {g} {i, j}
  have h2 := interF_rankVec_nonneg U {g} {i}
  have h3 := interF_rankVec_nonneg U {g} {j}
  have h4 := contF_rankVec_nonneg U {j} {g, i}
  have h5 := contF_rankVec_nonneg U {i} {g, j}
  simp only [graphInputPen, LinearMap.add_apply]
  constructor
  · intro hz
    have e1 : contF {g} {i, j} (rankVec U) = 0 := by linarith
    have e2 : interF {g} {i} (rankVec U) = 0 := by linarith
    have e3 : interF {g} {j} (rankVec U) = 0 := by linarith
    have e4 : contF {j} {g, i} (rankVec U) = 0 := by linarith
    have e5 : contF {i} {g, j} (rankVec U) = 0 := by linarith
    rw [contF_rankVec_eq_zero, biSup_singleton, biSup_pair] at e1 e4 e5
    rw [interF_rankVec_eq_zero, biSup_singleton, biSup_singleton] at e2 e3
    exact ⟨e1, e2, e3, e4, e5⟩
  · rintro ⟨e1, e2, e3, e4, e5⟩
    have c1 : contF {g} {i, j} (rankVec U) = 0 := by
      rwa [contF_rankVec_eq_zero, biSup_singleton, biSup_pair]
    have c2 : interF {g} {i} (rankVec U) = 0 := by
      rwa [interF_rankVec_eq_zero, biSup_singleton, biSup_singleton]
    have c3 : interF {g} {j} (rankVec U) = 0 := by
      rwa [interF_rankVec_eq_zero, biSup_singleton, biSup_singleton]
    have c4 : contF {j} {g, i} (rankVec U) = 0 := by
      rwa [contF_rankVec_eq_zero, biSup_singleton, biSup_pair]
    have c5 : contF {i} {g, j} (rankVec U) = 0 := by
      rwa [contF_rankVec_eq_zero, biSup_singleton, biSup_pair]
    linarith

/-- Total format penalty `Δ` for the 18-subspace encoding (zero seed subspaces). -/
noncomputable def deltaF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ :=
  dirF + contF {7} {0} +
  graphInputPen 3 0 1 + graphInputPen 4 1 2 + graphInputPen 5 0 1 + graphInputPen 6 0 1 +
  gateF 8 {6, 4} {0, 2} + gateF 9 {3, 8} {1, 2} +
  gateF 10 {5, 4} {0, 2} + gateF 11 {3, 10} {1, 2} +
  gateF 12 {5, 9} {0, 2} + gateF 13 {5, 11} {0, 2} +
  gateF 14 {3, 13} {1, 2} + gateF 15 {6, 14} {0, 2} +
  gateF 16 {7, 3} {1} + gateF 17 {16, 4} {2}

noncomputable def vCrossF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ := contF {12} {15}
noncomputable def vPF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ := evalSet {7} - interF {13} {7, 17}
noncomputable def vCapF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ := interF {5} {7, 16}
noncomputable def violF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ := vCrossF + vPF + vCapF
noncomputable def pValF : (Idx 18 → ℝ) →ₗ[ℝ] ℝ := evalSet {7}

lemma deltaF_rankVec_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin 18 → Submodule (ZMod 2) V) :
    0 ≤ deltaF (rankVec U) := by
  simp only [deltaF, LinearMap.add_apply]
  have h0 := dirF_rankVec_nonneg U
  have h1 := contF_rankVec_nonneg U {7} {0}
  have h2 := graphInputPen_rankVec_nonneg U 3 0 1
  have h3 := graphInputPen_rankVec_nonneg U 4 1 2
  have h4 := graphInputPen_rankVec_nonneg U 5 0 1
  have h5 := graphInputPen_rankVec_nonneg U 6 0 1
  have g8 := gateF_rankVec_nonneg U 8 {6, 4} {0, 2}
  have g9 := gateF_rankVec_nonneg U 9 {3, 8} {1, 2}
  have g10 := gateF_rankVec_nonneg U 10 {5, 4} {0, 2}
  have g11 := gateF_rankVec_nonneg U 11 {3, 10} {1, 2}
  have g12 := gateF_rankVec_nonneg U 12 {5, 9} {0, 2}
  have g13 := gateF_rankVec_nonneg U 13 {5, 11} {0, 2}
  have g14 := gateF_rankVec_nonneg U 14 {3, 13} {1, 2}
  have g15 := gateF_rankVec_nonneg U 15 {6, 14} {0, 2}
  have g16 := gateF_rankVec_nonneg U 16 {7, 3} {1}
  have g17 := gateF_rankVec_nonneg U 17 {16, 4} {2}
  linarith

/-! ### Abstract graph algebra on three independent axes `E₀, E₁, E₂` -/

section GraphAlgebra

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Extract a linear equivalence `Eᵢ ≃ₗ Eⱼ` from a subspace `Γ` satisfying the 5 graph
conditions on independent axes `Eᵢ, Eⱼ`. -/
noncomputable def equivOfGraph {Ei Ej G : Submodule (ZMod 2) V}
    (hG_le : G ≤ Ei ⊔ Ej)
    (hGi : G ⊓ Ei = ⊥) (hGj : G ⊓ Ej = ⊥)
    (hj_le : Ej ≤ G ⊔ Ei) (hi_le : Ei ≤ G ⊔ Ej) :
    { φ : Ei ≃ₗ[ZMod 2] Ej // ∀ v : V, v ∈ G ↔ ∃ u : Ei, v = u.1 - (φ u).1 } := by
  have hex : ∀ u : Ei, ∃! w : Ej, u.1 - w.1 ∈ G := by
    intro u
    have hu : u.1 ∈ G ⊔ Ej := hi_le u.2
    rcases Submodule.mem_sup.mp hu with ⟨g, hg, y, hy, hgy⟩
    refine ⟨⟨y, hy⟩, ?_, ?_⟩
    · change u.1 - y ∈ G
      have : u.1 - y = g := by rw [← hgy]; abel
      rw [this]; exact hg
    · intro w hw
      ext
      have hdiff : w.1 - y ∈ G ⊓ Ej := by
        refine ⟨?_, Ej.sub_mem w.2 hy⟩
        have h1 : u.1 - y = g := by rw [← hgy]; abel
        have : w.1 - y = g - (u.1 - w.1) := by rw [← h1]; abel
        rw [this]
        exact G.sub_mem hg hw
      rw [hGj, Submodule.mem_bot] at hdiff
      exact sub_eq_zero.mp hdiff
  let f : Ei → Ej := fun u => Classical.choose (hex u)
  have hf_mem : ∀ u : Ei, u.1 - (f u).1 ∈ G := fun u => (Classical.choose_spec (hex u)).1
  have hf_uniq : ∀ (u : Ei) (w : Ej), u.1 - w.1 ∈ G → w = f u :=
    fun u w hw => (Classical.choose_spec (hex u)).2 w hw
  let fLin : Ei →ₗ[ZMod 2] Ej :=
    { toFun := f
      map_add' := fun u₁ u₂ => by
        symm
        apply hf_uniq
        have : (u₁ + u₂).1 - (f u₁ + f u₂).1 = (u₁.1 - (f u₁).1) + (u₂.1 - (f u₂).1) := by
          simp only [Submodule.coe_add]; abel
        rw [this]
        exact G.add_mem (hf_mem u₁) (hf_mem u₂)
      map_smul' := fun c u => by
        symm
        apply hf_uniq
        simp only [RingHom.id_apply]
        have : (c • u).1 - (c • f u).1 = c • (u.1 - (f u).1) := by
          simp only [SetLike.val_smul, smul_sub]
        rw [this]
        exact G.smul_mem c (hf_mem u) }
  have hinj : Function.Injective fLin := by
    intro u₁ u₂ h
    have hEq : f u₁ = f u₂ := h
    have hdiff : u₁.1 - u₂.1 ∈ G ⊓ Ei := by
      refine ⟨?_, Ei.sub_mem u₁.2 u₂.2⟩
      have : u₁.1 - u₂.1 = (u₁.1 - (f u₁).1) - (u₂.1 - (f u₂).1) := by rw [hEq]; abel
      rw [this]
      exact G.sub_mem (hf_mem u₁) (hf_mem u₂)
    rw [hGi, Submodule.mem_bot] at hdiff
    exact Subtype.ext (sub_eq_zero.mp hdiff)
  have hsurj : Function.Surjective fLin := by
    intro w
    have hw : w.1 ∈ G ⊔ Ei := hj_le w.2
    rcases Submodule.mem_sup.mp hw with ⟨g, hg, x, hx, hgx⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    symm
    apply hf_uniq
    have : x - w.1 = -g := by rw [← hgx]; abel
    rw [this]
    exact G.neg_mem hg
  refine ⟨LinearEquiv.ofBijective fLin ⟨hinj, hsurj⟩, ?_⟩
  intro v
  constructor
  · intro hv
    rcases Submodule.mem_sup.mp (hG_le hv) with ⟨x, hx, y, hy, hxy⟩
    have hw : (⟨-y, Ej.neg_mem hy⟩ : Ej) = f ⟨x, hx⟩ := by
      apply hf_uniq
      have : x - (-y) = v := by rw [← hxy]; abel
      rw [this]; exact hv
    refine ⟨⟨x, hx⟩, ?_⟩
    change v = x - (f ⟨x, hx⟩).1
    rw [← hw]
    simp only [sub_neg_eq_add]
    exact hxy.symm
  · rintro ⟨u, rfl⟩
    exact hf_mem u

/-- Graph of `A : E₀ →ₗ E₀` from axis 0 to axis 1 via `h₀₁ : E₀ ≃ₗ E₁`. -/
def graph01 {E0 E1 : Submodule (ZMod 2) V} (h01 : E0 ≃ₗ[ZMod 2] E1)
    (A : E0 →ₗ[ZMod 2] E0) : Submodule (ZMod 2) V :=
  LinearMap.range (E0.subtype - E1.subtype.comp (h01.toLinearMap.comp A))

/-- Graph of `A : E₀ →ₗ E₀` from axis 1 to axis 2 via `h₀₁, h₀₂`. -/
def graph12 {E0 E1 E2 : Submodule (ZMod 2) V} (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (A : E0 →ₗ[ZMod 2] E0) : Submodule (ZMod 2) V :=
  LinearMap.range (E1.subtype.comp h01.toLinearMap - E2.subtype.comp (h02.toLinearMap.comp A))

/-- Graph of `A : E₀ →ₗ E₀` from axis 0 to axis 2 via `h₀₂`. -/
def graph02 {E0 E2 : Submodule (ZMod 2) V} (h02 : E0 ≃ₗ[ZMod 2] E2)
    (A : E0 →ₗ[ZMod 2] E0) : Submodule (ZMod 2) V :=
  LinearMap.range (E0.subtype - E2.subtype.comp (h02.toLinearMap.comp A))

def place0 {E0 : Submodule (ZMod 2) V} (P : Submodule (ZMod 2) E0) : Submodule (ZMod 2) V :=
  P.map E0.subtype

def place1 {E0 E1 : Submodule (ZMod 2) V} (h01 : E0 ≃ₗ[ZMod 2] E1)
    (P : Submodule (ZMod 2) E0) : Submodule (ZMod 2) V :=
  P.map (E1.subtype.comp h01.toLinearMap)

def place2 {E0 E2 : Submodule (ZMod 2) V} (h02 : E0 ≃ₗ[ZMod 2] E2)
    (P : Submodule (ZMod 2) E0) : Submodule (ZMod 2) V :=
  P.map (E2.subtype.comp h02.toLinearMap)

lemma mem_graph01 {E0 E1 : Submodule (ZMod 2) V} (h01 : E0 ≃ₗ[ZMod 2] E1)
    (A : E0 →ₗ[ZMod 2] E0) {v : V} :
    v ∈ graph01 h01 A ↔ ∃ u : E0, u.1 - (h01 (A u)).1 = v := by
  rfl

lemma mem_graph12 {E0 E1 E2 : Submodule (ZMod 2) V} (h01 : E0 ≃ₗ[ZMod 2] E1)
    (h02 : E0 ≃ₗ[ZMod 2] E2) (A : E0 →ₗ[ZMod 2] E0) {v : V} :
    v ∈ graph12 h01 h02 A ↔ ∃ u : E0, (h01 u).1 - (h02 (A u)).1 = v := by
  rfl

lemma mem_graph02 {E0 E2 : Submodule (ZMod 2) V} (h02 : E0 ≃ₗ[ZMod 2] E2)
    (A : E0 →ₗ[ZMod 2] E0) {v : V} :
    v ∈ graph02 h02 A ↔ ∃ u : E0, u.1 - (h02 (A u)).1 = v := by
  rfl

/-- Uniqueness of components in the direct sum `E₀ ⊕ E₁ ⊕ E₂`. -/
lemma triple_direct_eq_zero {E0 E1 E2 : Submodule (ZMod 2) V}
    (h01 : E0 ⊓ E1 = ⊥) (h012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    {x0 : E0} {x1 : E1} {x2 : E2} (h : x0.1 + x1.1 + x2.1 = 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 := by
  have hx2 : x2.1 ∈ (E0 ⊔ E1) ⊓ E2 := by
    refine ⟨?_, x2.2⟩
    have : x2.1 = -(x0.1 + x1.1) := eq_neg_of_add_eq_zero_right h
    rw [this]
    exact (E0 ⊔ E1).neg_mem (Submodule.add_mem_sup x0.2 x1.2)
  rw [h012, Submodule.mem_bot] at hx2
  have h01' : x0.1 + x1.1 = 0 := by simpa [hx2] using h
  have hx1 : x1.1 ∈ E0 ⊓ E1 := by
    refine ⟨?_, x1.2⟩
    have : x1.1 = -x0.1 := eq_neg_of_add_eq_zero_right h01'
    rw [this]
    exact E0.neg_mem x0.2
  rw [h01, Submodule.mem_bot] at hx1
  have hx0 : x0.1 = 0 := by simpa [hx1] using h01'
  exact ⟨Subtype.ext hx0, Subtype.ext hx1, Subtype.ext hx2⟩

lemma gate_compose_01_12 {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (A B : E0 →ₗ[ZMod 2] E0) :
    (graph01 h01 A ⊔ graph12 h01 h02 B) ⊓ (E0 ⊔ E2) = graph02 h02 (B.comp A) := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_sup, mem_graph01, mem_graph12, mem_graph02]
  constructor
  · rintro ⟨⟨v1, ⟨u1, rfl⟩, v2, ⟨u2, rfl⟩, rfl⟩, ⟨e0, he0, e2, he2, he02⟩⟩
    have hzero : (⟨u1.1 - e0, E0.sub_mem u1.2 he0⟩ : E0).1 +
        (⟨(h01 u2).1 - (h01 (A u1)).1, E1.sub_mem (h01 u2).2 (h01 (A u1)).2⟩ : E1).1 +
        (⟨-(h02 (B u2)).1 - e2, E2.sub_mem (E2.neg_mem (h02 (B u2)).2) he2⟩ : E2).1 = 0 := by
      change (u1.1 - e0) + ((h01 u2).1 - (h01 (A u1)).1) + (-(h02 (B u2)).1 - e2) = 0
      have : (u1.1 - e0) + ((h01 u2).1 - (h01 (A u1)).1) + (-(h02 (B u2)).1 - e2) =
          ((u1.1 - (h01 (A u1)).1) + ((h01 u2).1 - (h02 (B u2)).1)) - (e0 + e2) := by abel
      rw [this, he02, sub_self]
    have ⟨_, h1, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu2 : u2 = A u1 := by
      have h1' : (h01 u2).1 - (h01 (A u1)).1 = 0 := congrArg Subtype.val h1
      exact h01.injective (Subtype.ext (sub_eq_zero.mp h1'))
    refine ⟨u1, ?_⟩
    rw [hu2]
    simp only [LinearMap.comp_apply]
    abel
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u.1 - (h01 (A u)).1, ⟨u, rfl⟩, (h01 (A u)).1 - (h02 (B (A u))).1, ⟨A u, rfl⟩,
      by simp only [LinearMap.comp_apply]; abel⟩,
      ⟨u.1, u.2, -(h02 (B (A u))).1, E2.neg_mem (h02 (B (A u))).2,
        by simp only [LinearMap.comp_apply]; abel⟩⟩

lemma gate_shift_02_12 {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (A : E0 →ₗ[ZMod 2] E0) :
    (graph01 h01 LinearMap.id ⊔ graph02 h02 A) ⊓ (E1 ⊔ E2) = graph12 h01 h02 A := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_sup, mem_graph01, mem_graph02, mem_graph12,
    LinearMap.id_apply]
  constructor
  · rintro ⟨⟨v1, ⟨u1, rfl⟩, v2, ⟨u2, rfl⟩, rfl⟩, ⟨e1, he1, e2, he2, he12⟩⟩
    have hzero : (⟨u1.1 + u2.1, E0.add_mem u1.2 u2.2⟩ : E0).1 +
        (⟨-(h01 u1).1 - e1, E1.sub_mem (E1.neg_mem (h01 u1).2) he1⟩ : E1).1 +
        (⟨-(h02 (A u2)).1 - e2, E2.sub_mem (E2.neg_mem (h02 (A u2)).2) he2⟩ : E2).1 = 0 := by
      change (u1.1 + u2.1) + (-(h01 u1).1 - e1) + (-(h02 (A u2)).1 - e2) = 0
      have : (u1.1 + u2.1) + (-(h01 u1).1 - e1) + (-(h02 (A u2)).1 - e2) =
          ((u1.1 - (h01 u1).1) + (u2.1 - (h02 (A u2)).1)) - (e1 + e2) := by abel
      rw [this, he12, sub_self]
    have ⟨h0, _, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu1 : u1 = -u2 := by
      have h0' : u1.1 + u2.1 = 0 := congrArg Subtype.val h0
      exact Subtype.ext (eq_neg_of_add_eq_zero_left h0')
    refine ⟨u2, ?_⟩
    rw [hu1, map_neg]
    simp only [Submodule.coe_neg]
    abel
  · rintro ⟨u, rfl⟩
    refine ⟨⟨(-u).1 - (h01 (-u)).1, ⟨-u, rfl⟩, u.1 - (h02 (A u)).1, ⟨u, rfl⟩,
      by rw [map_neg]; simp only [Submodule.coe_neg]; abel⟩,
      ⟨(h01 u).1, (h01 u).2, -(h02 (A u)).1, E2.neg_mem (h02 (A u)).2, by abel⟩⟩

lemma gate_copy_01 {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (P : Submodule (ZMod 2) E0) :
    (place0 P ⊔ graph01 h01 LinearMap.id) ⊓ E1 = place1 h01 P := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_sup, place0, place1, Submodule.mem_map,
    mem_graph01, LinearMap.id_apply, Submodule.coe_subtype, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨v1, ⟨p, hp, rfl⟩, v2, ⟨u, rfl⟩, rfl⟩, hv1⟩
    have hzero : (⟨p.1 + u.1, E0.add_mem p.2 u.2⟩ : E0).1 +
        (⟨-(h01 u).1 - (p.1 + (u.1 - (h01 u).1)), E1.sub_mem (E1.neg_mem (h01 u).2) hv1⟩ : E1).1 +
        (0 : E2).1 = 0 := by
      change (p.1 + u.1) + (-(h01 u).1 - (p.1 + (u.1 - (h01 u).1))) + 0 = 0
      abel
    have ⟨h0, _, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu : u = -p := Subtype.ext (eq_neg_of_add_eq_zero_right (congrArg Subtype.val h0))
    refine ⟨p, hp, ?_⟩
    rw [hu, map_neg]
    simp only [Submodule.coe_neg]
    abel
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p.1, ⟨p, hp, rfl⟩, (-p).1 - (h01 (-p)).1, ⟨-p, rfl⟩,
      by rw [map_neg]; simp only [Submodule.coe_neg]; abel⟩, (h01 p).2⟩

lemma gate_copy_12 {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2) (P : Submodule (ZMod 2) E0) :
    (place1 h01 P ⊔ graph12 h01 h02 LinearMap.id) ⊓ E2 = place2 h02 P := by
  ext v
  simp only [Submodule.mem_inf, Submodule.mem_sup, place1, place2, Submodule.mem_map,
    mem_graph12, LinearMap.id_apply, Submodule.coe_subtype, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨⟨v1, ⟨p, hp, rfl⟩, v2, ⟨u, rfl⟩, rfl⟩, hv2⟩
    have hzero : (0 : E0).1 +
        (⟨(h01 p).1 + (h01 u).1, E1.add_mem (h01 p).2 (h01 u).2⟩ : E1).1 +
        (⟨-(h02 u).1 - ((h01 p).1 + ((h01 u).1 - (h02 u).1)),
          E2.sub_mem (E2.neg_mem (h02 u).2) hv2⟩ : E2).1 = 0 := by
      change 0 + ((h01 p).1 + (h01 u).1) + (-(h02 u).1 - ((h01 p).1 + ((h01 u).1 - (h02 u).1))) = 0
      abel
    have ⟨_, h1, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu : u = -p := by
      have h1' : h01 (p + u) = h01 0 := by
        apply Subtype.ext
        simpa [map_add] using congrArg Subtype.val h1
      exact eq_neg_of_add_eq_zero_right (h01.injective h1')
    refine ⟨p, hp, ?_⟩
    rw [hu, map_neg, map_neg]
    simp only [Submodule.coe_neg]
    abel
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨(h01 p).1, ⟨p, hp, rfl⟩, (h01 (-p)).1 - (h02 (-p)).1, ⟨-p, rfl⟩,
      by rw [map_neg, map_neg]; simp only [Submodule.coe_neg]; abel⟩, (h02 p).2⟩

/-- Build the canonical 18-subspace encoding of `(E₀; T, M; P)` inside `V`. -/
def mkEncoding (E0 E1 E2 : Submodule (ZMod 2) V)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0)
    (i : Fin 18) : Submodule (ZMod 2) V :=
  match i.val with
  | 0 => E0
  | 1 => E1
  | 2 => E2
  | 3 => graph01 h01 LinearMap.id
  | 4 => graph12 h01 h02 LinearMap.id
  | 5 => graph01 h01 T.toLinearMap
  | 6 => graph01 h01 M.toLinearMap
  | 7 => place0 P
  | 8 => graph02 h02 M.toLinearMap
  | 9 => graph12 h01 h02 M.toLinearMap
  | 10 => graph02 h02 T.toLinearMap
  | 11 => graph12 h01 h02 T.toLinearMap
  | 12 => graph02 h02 (M.toLinearMap.comp T.toLinearMap)
  | 13 => graph02 h02 (T.toLinearMap.comp T.toLinearMap)
  | 14 => graph12 h01 h02 (T.toLinearMap.comp T.toLinearMap)
  | 15 => graph02 h02 ((T.toLinearMap.comp T.toLinearMap).comp M.toLinearMap)
  | 16 => place1 h01 P
  | _ => place2 h02 P

lemma graph01_conditions {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (A : E0 ≃ₗ[ZMod 2] E0) :
    graph01 h01 A.toLinearMap ≤ E0 ⊔ E1 ∧
    graph01 h01 A.toLinearMap ⊓ E0 = ⊥ ∧
    graph01 h01 A.toLinearMap ⊓ E1 = ⊥ ∧
    E1 ≤ graph01 h01 A.toLinearMap ⊔ E0 ∧
    E0 ≤ graph01 h01 A.toLinearMap ⊔ E1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨u, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left u.2) (Submodule.mem_sup_right (h01 (A u)).2)
  · rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv0⟩
    have hzero : (⟨u.1 - (u.1 - (h01 (A u)).1), E0.sub_mem u.2 hv0⟩ : E0).1 +
        (⟨-(h01 (A u)).1, E1.neg_mem (h01 (A u)).2⟩ : E1).1 + (0 : E2).1 = 0 := by
      change (u.1 - (u.1 - (h01 (A u)).1)) + (-(h01 (A u)).1) + 0 = 0; abel
    have ⟨_, h1, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu : u = 0 := by
      apply A.injective
      apply h01.injective
      apply Subtype.ext
      simpa using neg_eq_zero.mp (congrArg Subtype.val h1)
    simp [hu]
  · rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv1⟩
    have hzero : u.1 + (⟨-(h01 (A u)).1 - (u.1 - (h01 (A u)).1),
        E1.sub_mem (E1.neg_mem (h01 (A u)).2) hv1⟩ : E1).1 + (0 : E2).1 = 0 := by
      change u.1 + (-(h01 (A u)).1 - (u.1 - (h01 (A u)).1)) + 0 = 0; abel
    have ⟨h0, _, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    simp [h0]
  · intro v hv
    let u : E0 := A.symm (h01.symm ⟨v, hv⟩)
    have huv : (h01 (A u)).1 = v := by simp [u]
    rw [Submodule.mem_sup]
    refine ⟨-u.1 + (h01 (A u)).1, ?_, u.1, u.2, by rw [huv]; abel⟩
    have hneg : -u.1 + (h01 (A u)).1 = -(u.1 - (h01 (A u)).1) := by abel
    rw [hneg]
    exact (graph01 h01 A.toLinearMap).neg_mem ⟨u, rfl⟩
  · intro v hv
    rw [Submodule.mem_sup]
    exact ⟨v - (h01 (A ⟨v, hv⟩)).1, ⟨⟨v, hv⟩, rfl⟩, (h01 (A ⟨v, hv⟩)).1, (h01 (A ⟨v, hv⟩)).2, by abel⟩

lemma graph12_id_conditions {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2) :
    graph12 h01 h02 LinearMap.id ≤ E1 ⊔ E2 ∧
    graph12 h01 h02 LinearMap.id ⊓ E1 = ⊥ ∧
    graph12 h01 h02 LinearMap.id ⊓ E2 = ⊥ ∧
    E2 ≤ graph12 h01 h02 LinearMap.id ⊔ E1 ∧
    E1 ≤ graph12 h01 h02 LinearMap.id ⊔ E2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro v ⟨u, rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (h01 u).2) (Submodule.mem_sup_right (h02 u).2)
  · rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv1⟩
    have hzero : (0 : E0).1 +
        (⟨(h01 u).1 - ((h01 u).1 - (h02 u).1), E1.sub_mem (h01 u).2 hv1⟩ : E1).1 +
        (⟨-(h02 u).1, E2.neg_mem (h02 u).2⟩ : E2).1 = 0 := by
      change 0 + ((h01 u).1 - ((h01 u).1 - (h02 u).1)) + (-(h02 u).1) = 0; abel
    have ⟨_, _, h2⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu : u = 0 := by
      apply h02.injective
      apply Subtype.ext
      simpa using neg_eq_zero.mp (congrArg Subtype.val h2)
    simp [hu]
  · rw [eq_bot_iff]
    rintro v ⟨⟨u, rfl⟩, hv2⟩
    have hzero : (0 : E0).1 + (h01 u).1 +
        (⟨-(h02 u).1 - ((h01 u).1 - (h02 u).1), E2.sub_mem (E2.neg_mem (h02 u).2) hv2⟩ : E2).1 = 0 := by
      change 0 + (h01 u).1 + (-(h02 u).1 - ((h01 u).1 - (h02 u).1)) = 0; abel
    have ⟨_, h1, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu : u = 0 := h01.injective (by simpa using h1)
    simp [hu]
  · intro v hv
    let u : E0 := h02.symm ⟨v, hv⟩
    have huv : (h02 u).1 = v := by simp [u]
    rw [Submodule.mem_sup]
    refine ⟨-(h01 u).1 + (h02 u).1, ?_, (h01 u).1, (h01 u).2, by rw [huv]; abel⟩
    have hneg : -(h01 u).1 + (h02 u).1 = -((h01 u).1 - (h02 u).1) := by abel
    rw [hneg]
    exact (graph12 h01 h02 LinearMap.id).neg_mem ⟨u, rfl⟩
  · intro v hv
    let u : E0 := h01.symm ⟨v, hv⟩
    rw [Submodule.mem_sup]
    refine ⟨(h01 u).1 - (h02 u).1, ⟨u, rfl⟩, (h02 u).1, (h02 u).2, ?_⟩
    have hu : (h01 u).1 = v := congrArg Subtype.val (h01.apply_symm_apply ⟨v, hv⟩)
    rw [hu]; abel

lemma deltaF_mkEncoding [FiniteDimensional (ZMod 2) V]
    {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    deltaF (rankVec (mkEncoding E0 E1 E2 h01 h02 T M P)) = 0 := by
  let U := mkEncoding E0 E1 E2 h01 h02 T M P
  have hdir : dirF (rankVec U) = 0 := (dirF_rankVec_eq_zero U).mpr ⟨hd01, hd012⟩
  have hp0 : contF {7} {0} (rankVec U) = 0 := by
    rw [contF_rankVec_eq_zero, biSup_singleton, biSup_singleton]
    rintro v ⟨p, _, rfl⟩
    exact p.2
  have hg3 : graphInputPen 3 0 1 (rankVec U) = 0 :=
    (graphInputPen_rankVec_eq_zero U 3 0 1).mpr
      (graph01_conditions hd01 hd012 h01 (LinearEquiv.refl (ZMod 2) E0))
  have hg4 : graphInputPen 4 1 2 (rankVec U) = 0 :=
    (graphInputPen_rankVec_eq_zero U 4 1 2).mpr (graph12_id_conditions hd01 hd012 h01 h02)
  have hg5 : graphInputPen 5 0 1 (rankVec U) = 0 :=
    (graphInputPen_rankVec_eq_zero U 5 0 1).mpr (graph01_conditions hd01 hd012 h01 T)
  have hg6 : graphInputPen 6 0 1 (rankVec U) = 0 :=
    (graphInputPen_rankVec_eq_zero U 6 0 1).mpr (graph01_conditions hd01 hd012 h01 M)
  have g8 : gateF 8 {6, 4} {0, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_compose_01_12 hd01 hd012 h01 h02 M.toLinearMap LinearMap.id).symm
  have g9 : gateF 9 {3, 8} {1, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_shift_02_12 hd01 hd012 h01 h02 M.toLinearMap).symm
  have g10 : gateF 10 {5, 4} {0, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap LinearMap.id).symm
  have g11 : gateF 11 {3, 10} {1, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_shift_02_12 hd01 hd012 h01 h02 T.toLinearMap).symm
  have g12 : gateF 12 {5, 9} {0, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap M.toLinearMap).symm
  have g13 : gateF 13 {5, 11} {0, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using (gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap T.toLinearMap).symm
  have g14 : gateF 14 {3, 13} {1, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using
      (gate_shift_02_12 hd01 hd012 h01 h02 (T.toLinearMap.comp T.toLinearMap)).symm
  have g15 : gateF 15 {6, 14} {0, 2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair]
    simpa [U, mkEncoding] using
      (gate_compose_01_12 hd01 hd012 h01 h02 M.toLinearMap (T.toLinearMap.comp T.toLinearMap)).symm
  have g16 : gateF 16 {7, 3} {1} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_singleton]
    simpa [U, mkEncoding] using (gate_copy_01 hd01 hd012 h01 P).symm
  have g17 : gateF 17 {16, 4} {2} (rankVec U) = 0 := by
    rw [gateF_rankVec_eq_zero, biSup_pair, biSup_singleton]
    simpa [U, mkEncoding] using (gate_copy_12 hd01 hd012 h01 h02 P).symm
  simp only [deltaF, LinearMap.add_apply]
  change dirF (rankVec U) + contF {7} {0} (rankVec U) +
    graphInputPen 3 0 1 (rankVec U) + graphInputPen 4 1 2 (rankVec U) +
    graphInputPen 5 0 1 (rankVec U) + graphInputPen 6 0 1 (rankVec U) +
    gateF 8 {6, 4} {0, 2} (rankVec U) + gateF 9 {3, 8} {1, 2} (rankVec U) +
    gateF 10 {5, 4} {0, 2} (rankVec U) + gateF 11 {3, 10} {1, 2} (rankVec U) +
    gateF 12 {5, 9} {0, 2} (rankVec U) + gateF 13 {5, 11} {0, 2} (rankVec U) +
    gateF 14 {3, 13} {1, 2} (rankVec U) + gateF 15 {6, 14} {0, 2} (rankVec U) +
    gateF 16 {7, 3} {1} (rankVec U) + gateF 17 {16, 4} {2} (rankVec U) = 0
  linarith

/-- Helper: dimension of `graph02 h02 A ⊓ (place0 P ⊔ place2 h02 P)` equals
`finrank (P ⊓ P.comap A)`. -/
lemma finrank_graph02_inter_place {E0 E1 E2 : Submodule (ZMod 2) V}
    [FiniteDimensional (ZMod 2) V]
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h02 : E0 ≃ₗ[ZMod 2] E2) (A : E0 →ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    Module.finrank (ZMod 2) ↥(graph02 h02 A ⊓ (place0 P ⊔ place2 h02 P)) =
      Module.finrank (ZMod 2) ↥(P ⊓ P.comap A) := by
  let f : E0 →ₗ[ZMod 2] V := E0.subtype - E2.subtype.comp (h02.toLinearMap.comp A)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have h0 : (u₁ - u₂).1 + (0 : E1).1 + (⟨-(h02 (A (u₁ - u₂))).1,
        E2.neg_mem (h02 (A (u₁ - u₂))).2⟩ : E2).1 = 0 := by
      have hsub : f (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
      have hsub' : (u₁ - u₂).1 - (h02 (A (u₁ - u₂))).1 = 0 := by simpa [f] using hsub
      change (u₁ - u₂).1 + 0 + -(h02 (A (u₁ - u₂))).1 = 0
      have hre : (u₁ - u₂).1 + 0 + -(h02 (A (u₁ - u₂))).1 =
          (u₁ - u₂).1 - (h02 (A (u₁ - u₂))).1 := by abel
      rw [hre, hsub']
    have ⟨hx0, _, _⟩ := triple_direct_eq_zero hd01 hd012 h0
    exact sub_eq_zero.mp hx0
  have hmap : (P ⊓ P.comap A).map f = graph02 h02 A ⊓ (place0 P ⊔ place2 h02 P) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, mem_graph02,
      Submodule.mem_sup, place0, place2, Submodule.coe_subtype, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨u, ⟨huP, huAP⟩, rfl⟩
      refine ⟨⟨u, rfl⟩, ⟨u.1, ⟨u, huP, rfl⟩, -(h02 (A u)).1,
        ⟨-(A u), P.neg_mem huAP, by rw [map_neg]; rfl⟩, by simp [f, sub_eq_add_neg]⟩⟩
    · rintro ⟨⟨u, rfl⟩, ⟨v0, ⟨p0, hp0, rfl⟩, v2, ⟨p2, hp2, rfl⟩, hv⟩⟩
      have hzero : (⟨u.1 - p0.1, E0.sub_mem u.2 p0.2⟩ : E0).1 + (0 : E1).1 +
          (⟨-(h02 (A u)).1 - (h02 p2).1, E2.sub_mem (E2.neg_mem (h02 (A u)).2) (h02 p2).2⟩ : E2).1 = 0 := by
        change (u.1 - p0.1) + 0 + (-(h02 (A u)).1 - (h02 p2).1) = 0
        have : (u.1 - p0.1) + 0 + (-(h02 (A u)).1 - (h02 p2).1) =
            (u.1 - (h02 (A u)).1) - (p0.1 + (h02 p2).1) := by abel
        rw [this, hv, sub_self]
      have ⟨h0, _, h2⟩ := triple_direct_eq_zero hd01 hd012 hzero
      have hu0 : u = p0 := Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0))
      have hu2 : A u = -p2 := by
        have h2' : h02 (-(A u) - p2) = h02 0 := by
          apply Subtype.ext
          simpa [map_sub, map_neg] using congrArg Subtype.val h2
        have heq := h02.injective h2'
        exact eq_neg_of_add_eq_zero_right (by simpa [neg_sub_left] using congrArg Neg.neg heq)
      exact ⟨u, ⟨hu0 ▸ hp0, hu2 ▸ P.neg_mem hp2⟩, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective f hf_inj (P ⊓ P.comap A)).finrank_eq.symm

/-- Helper: dimension of `graph01 h01 A ⊓ (place0 P ⊔ place1 h01 P)` equals
`finrank (P ⊓ P.comap A)`. -/
lemma finrank_graph01_inter_place {E0 E1 E2 : Submodule (ZMod 2) V}
    [FiniteDimensional (ZMod 2) V]
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (A : E0 →ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    Module.finrank (ZMod 2) ↥(graph01 h01 A ⊓ (place0 P ⊔ place1 h01 P)) =
      Module.finrank (ZMod 2) ↥(P ⊓ P.comap A) := by
  let f : E0 →ₗ[ZMod 2] V := E0.subtype - E1.subtype.comp (h01.toLinearMap.comp A)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ h
    have h0 : (u₁ - u₂).1 + (⟨-(h01 (A (u₁ - u₂))).1,
        E1.neg_mem (h01 (A (u₁ - u₂))).2⟩ : E1).1 + (0 : E2).1 = 0 := by
      have hsub : f (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
      have hsub' : (u₁ - u₂).1 - (h01 (A (u₁ - u₂))).1 = 0 := by simpa [f] using hsub
      change (u₁ - u₂).1 + -(h01 (A (u₁ - u₂))).1 + 0 = 0
      have hre : (u₁ - u₂).1 + -(h01 (A (u₁ - u₂))).1 + 0 =
          (u₁ - u₂).1 - (h01 (A (u₁ - u₂))).1 := by abel
      rw [hre, hsub']
    have ⟨hx0, _, _⟩ := triple_direct_eq_zero hd01 hd012 h0
    exact sub_eq_zero.mp hx0
  have hmap : (P ⊓ P.comap A).map f = graph01 h01 A ⊓ (place0 P ⊔ place1 h01 P) := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, mem_graph01,
      Submodule.mem_sup, place0, place1, Submodule.coe_subtype, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨u, ⟨huP, huAP⟩, rfl⟩
      refine ⟨⟨u, rfl⟩, ⟨u.1, ⟨u, huP, rfl⟩, -(h01 (A u)).1,
        ⟨-(A u), P.neg_mem huAP, by rw [map_neg]; rfl⟩, by simp [f, sub_eq_add_neg]⟩⟩
    · rintro ⟨⟨u, rfl⟩, ⟨v0, ⟨p0, hp0, rfl⟩, v1, ⟨p1, hp1, rfl⟩, hv⟩⟩
      have hzero : (⟨u.1 - p0.1, E0.sub_mem u.2 p0.2⟩ : E0).1 +
          (⟨-(h01 (A u)).1 - (h01 p1).1, E1.sub_mem (E1.neg_mem (h01 (A u)).2) (h01 p1).2⟩ : E1).1 +
          (0 : E2).1 = 0 := by
        change (u.1 - p0.1) + (-(h01 (A u)).1 - (h01 p1).1) + 0 = 0
        have : (u.1 - p0.1) + (-(h01 (A u)).1 - (h01 p1).1) + 0 =
            (u.1 - (h01 (A u)).1) - (p0.1 + (h01 p1).1) := by abel
        rw [this, hv, sub_self]
      have ⟨h0, h1, _⟩ := triple_direct_eq_zero hd01 hd012 hzero
      have hu0 : u = p0 := Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0))
      have hu1 : A u = -p1 := by
        have h1' : h01 (-(A u) - p1) = h01 0 := by
          apply Subtype.ext
          simpa [map_sub, map_neg] using congrArg Subtype.val h1
        have heq := h01.injective h1'
        exact eq_neg_of_add_eq_zero_right (by simpa [neg_sub_left] using congrArg Neg.neg heq)
      exact ⟨u, ⟨hu0 ▸ hp0, hu1 ▸ P.neg_mem hp1⟩, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective f hf_inj (P ⊓ P.comap A)).finrank_eq.symm

lemma pValF_mkEncoding [FiniteDimensional (ZMod 2) V]
    (E0 E1 E2 : Submodule (ZMod 2) V)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    pValF (rankVec (mkEncoding E0 E1 E2 h01 h02 T M P)) =
      (Module.finrank (ZMod 2) ↥P : ℝ) := by
  let U := mkEncoding E0 E1 E2 h01 h02 T M P
  change evalSet {7} (rankVec U) = (Module.finrank (ZMod 2) ↥P : ℝ)
  rw [evalSet_rankVec, finrank_eq_of_sub_eq (biSup_singleton U 7)]
  change (Module.finrank (ZMod 2) ↥(place0 P) : ℝ) = (Module.finrank (ZMod 2) ↥P : ℝ)
  congr 1
  exact (Submodule.equivMapOfInjective E0.subtype Subtype.val_injective P).finrank_eq.symm

lemma vPF_mkEncoding [FiniteDimensional (ZMod 2) V]
    {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    vPF (rankVec (mkEncoding E0 E1 E2 h01 h02 T M P)) =
      (Module.finrank (ZMod 2) ↥P : ℝ) -
      (Module.finrank (ZMod 2) ↥(P ⊓ P.comap (T.toLinearMap.comp T.toLinearMap)) : ℝ) := by
  let U := mkEncoding E0 E1 E2 h01 h02 T M P
  change evalSet {7} (rankVec U) - interF {13} {7, 17} (rankVec U) = _
  rw [evalSet_rankVec, interF_rankVec, finrank_eq_of_sub_eq (biSup_singleton U 7)]
  have h13 : (⨆ i ∈ ({13} : Finset (Fin 18)), U i) ⊓ (⨆ i ∈ ({7, 17} : Finset (Fin 18)), U i) =
      graph02 h02 (T.toLinearMap.comp T.toLinearMap) ⊓ (place0 P ⊔ place2 h02 P) := by
    rw [biSup_singleton, biSup_pair]; rfl
  rw [finrank_eq_of_sub_eq h13,
      finrank_graph02_inter_place hd01 hd012 h02 (T.toLinearMap.comp T.toLinearMap) P]
  change (Module.finrank (ZMod 2) ↥(place0 P) : ℝ) - _ = _
  congr 2
  exact (Submodule.equivMapOfInjective E0.subtype Subtype.val_injective P).finrank_eq.symm

lemma vCapF_mkEncoding [FiniteDimensional (ZMod 2) V]
    {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    vCapF (rankVec (mkEncoding E0 E1 E2 h01 h02 T M P)) =
      (Module.finrank (ZMod 2) ↥(P ⊓ P.comap T.toLinearMap) : ℝ) := by
  let U := mkEncoding E0 E1 E2 h01 h02 T M P
  change interF {5} {7, 16} (rankVec U) = _
  rw [interF_rankVec]
  have h5 : (⨆ i ∈ ({5} : Finset (Fin 18)), U i) ⊓ (⨆ i ∈ ({7, 16} : Finset (Fin 18)), U i) =
      graph01 h01 T.toLinearMap ⊓ (place0 P ⊔ place1 h01 P) := by
    rw [biSup_singleton, biSup_pair]; rfl
  rw [finrank_eq_of_sub_eq h5, finrank_graph01_inter_place hd01 hd012 h01 T.toLinearMap P]

lemma vCrossF_mkEncoding_eq_zero_iff [FiniteDimensional (ZMod 2) V]
    {E0 E1 E2 : Submodule (ZMod 2) V}
    (hd01 : E0 ⊓ E1 = ⊥) (hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥)
    (h01 : E0 ≃ₗ[ZMod 2] E1) (h02 : E0 ≃ₗ[ZMod 2] E2)
    (T M : E0 ≃ₗ[ZMod 2] E0) (P : Submodule (ZMod 2) E0) :
    vCrossF (rankVec (mkEncoding E0 E1 E2 h01 h02 T M P)) = 0 ↔
      M.toLinearMap.comp T.toLinearMap =
        (T.toLinearMap.comp T.toLinearMap).comp M.toLinearMap := by
  rw [vCrossF, contF_rankVec_eq_zero, biSup_singleton, biSup_singleton]
  change graph02 h02 (M.toLinearMap.comp T.toLinearMap) ≤
      graph02 h02 ((T.toLinearMap.comp T.toLinearMap).comp M.toLinearMap) ↔ _
  constructor
  · intro hle
    ext u
    have hmem : u.1 - (h02 (M (T u))).1 ∈ graph02 h02
        ((T.toLinearMap.comp T.toLinearMap).comp M.toLinearMap) := hle ⟨u, rfl⟩
    rcases hmem with ⟨u', hu'⟩
    have hzero : (⟨u'.1 - u.1, E0.sub_mem u'.2 u.2⟩ : E0).1 + (0 : E1).1 +
        (⟨(h02 (M (T u))).1 - (h02 (T (T (M u')))).1,
          E2.sub_mem (h02 (M (T u))).2 (h02 (T (T (M u')))).2⟩ : E2).1 = 0 := by
      change (u'.1 - u.1) + 0 + ((h02 (M (T u))).1 - (h02 (T (T (M u')))).1) = 0
      have : (u'.1 - u.1) + 0 + ((h02 (M (T u))).1 - (h02 (T (T (M u')))).1) =
          (u'.1 - (h02 (T (T (M u')))).1) - (u.1 - (h02 (M (T u))).1) := by abel
      have hu'' : u'.1 - (h02 (T (T (M u')))).1 = u.1 - (h02 (M (T u))).1 := by simpa using hu'
      rw [this, hu'', sub_self]
    have ⟨h0, _, h2⟩ := triple_direct_eq_zero hd01 hd012 hzero
    have hu_eq : u' = u := Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val h0))
    subst hu_eq
    have h2' : (h02 (M (T u'))).1 = (h02 (T (T (M u')))).1 :=
      sub_eq_zero.mp (congrArg Subtype.val h2)
    exact congrArg Subtype.val (h02.injective (Subtype.ext h2'))
  · intro heq
    rw [heq]

/-- Any 18-subspace arrangement with `deltaF = 0` is an exact `mkEncoding`. -/
lemma eq_mkEncoding_of_deltaF_eq_zero [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (hdelta : deltaF (rankVec U) = 0) :
    ∃ (_ : U 0 ⊓ U 1 = ⊥) (_ : (U 0 ⊔ U 1) ⊓ U 2 = ⊥)
      (h01 : U 0 ≃ₗ[ZMod 2] U 1) (h02 : U 0 ≃ₗ[ZMod 2] U 2)
      (T M : U 0 ≃ₗ[ZMod 2] U 0) (P : Submodule (ZMod 2) (U 0)),
      U = mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P := by
  have h0 := dirF_rankVec_nonneg U
  have h1 := contF_rankVec_nonneg U {7} {0}
  have h2 := graphInputPen_rankVec_nonneg U 3 0 1
  have h3 := graphInputPen_rankVec_nonneg U 4 1 2
  have h4 := graphInputPen_rankVec_nonneg U 5 0 1
  have h5 := graphInputPen_rankVec_nonneg U 6 0 1
  have g8 := gateF_rankVec_nonneg U 8 {6, 4} {0, 2}
  have g9 := gateF_rankVec_nonneg U 9 {3, 8} {1, 2}
  have g10 := gateF_rankVec_nonneg U 10 {5, 4} {0, 2}
  have g11 := gateF_rankVec_nonneg U 11 {3, 10} {1, 2}
  have g12 := gateF_rankVec_nonneg U 12 {5, 9} {0, 2}
  have g13 := gateF_rankVec_nonneg U 13 {5, 11} {0, 2}
  have g14 := gateF_rankVec_nonneg U 14 {3, 13} {1, 2}
  have g15 := gateF_rankVec_nonneg U 15 {6, 14} {0, 2}
  have g16 := gateF_rankVec_nonneg U 16 {7, 3} {1}
  have g17 := gateF_rankVec_nonneg U 17 {16, 4} {2}
  simp only [deltaF, LinearMap.add_apply] at hdelta
  have e0 : dirF (rankVec U) = 0 := by linarith
  have e1 : contF {7} {0} (rankVec U) = 0 := by linarith
  have e2 : graphInputPen 3 0 1 (rankVec U) = 0 := by linarith
  have e3 : graphInputPen 4 1 2 (rankVec U) = 0 := by linarith
  have e4 : graphInputPen 5 0 1 (rankVec U) = 0 := by linarith
  have e5 : graphInputPen 6 0 1 (rankVec U) = 0 := by linarith
  have eg8 : gateF 8 {6, 4} {0, 2} (rankVec U) = 0 := by linarith
  have eg9 : gateF 9 {3, 8} {1, 2} (rankVec U) = 0 := by linarith
  have eg10 : gateF 10 {5, 4} {0, 2} (rankVec U) = 0 := by linarith
  have eg11 : gateF 11 {3, 10} {1, 2} (rankVec U) = 0 := by linarith
  have eg12 : gateF 12 {5, 9} {0, 2} (rankVec U) = 0 := by linarith
  have eg13 : gateF 13 {5, 11} {0, 2} (rankVec U) = 0 := by linarith
  have eg14 : gateF 14 {3, 13} {1, 2} (rankVec U) = 0 := by linarith
  have eg15 : gateF 15 {6, 14} {0, 2} (rankVec U) = 0 := by linarith
  have eg16 : gateF 16 {7, 3} {1} (rankVec U) = 0 := by linarith
  have eg17 : gateF 17 {16, 4} {2} (rankVec U) = 0 := by linarith
  rcases (dirF_rankVec_eq_zero U).mp e0 with ⟨hd01, hd012⟩
  rw [contF_rankVec_eq_zero, biSup_singleton, biSup_singleton] at e1
  rcases (graphInputPen_rankVec_eq_zero U 3 0 1).mp e2 with ⟨a3, b3, c3, d3, f3⟩
  rcases (graphInputPen_rankVec_eq_zero U 4 1 2).mp e3 with ⟨a4, b4, c4, d4, f4⟩
  rcases (graphInputPen_rankVec_eq_zero U 5 0 1).mp e4 with ⟨a5, b5, c5, d5, f5⟩
  rcases (graphInputPen_rankVec_eq_zero U 6 0 1).mp e5 with ⟨a6, b6, c6, d6, f6⟩
  rcases equivOfGraph a3 b3 c3 d3 f3 with ⟨h01, hh01⟩
  rcases equivOfGraph a4 b4 c4 d4 f4 with ⟨h12, hh12⟩
  rcases equivOfGraph a5 b5 c5 d5 f5 with ⟨t01, ht01⟩
  rcases equivOfGraph a6 b6 c6 d6 f6 with ⟨m01, hm01⟩
  let h02 : U 0 ≃ₗ[ZMod 2] U 2 := h01.trans h12
  let T : U 0 ≃ₗ[ZMod 2] U 0 := t01.trans h01.symm
  let M : U 0 ≃ₗ[ZMod 2] U 0 := m01.trans h01.symm
  let P : Submodule (ZMod 2) (U 0) := (U 7).comap (U 0).subtype
  have hU3 : U 3 = graph01 h01 LinearMap.id := by
    ext v; rw [hh01, mem_graph01]; simp [eq_comm]
  have hU4 : U 4 = graph12 h01 h02 LinearMap.id := by
    ext v; rw [hh12, mem_graph12]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨h01.symm y, by simp [h02]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨h01 u, by simp [h02]⟩
  have hU5 : U 5 = graph01 h01 T.toLinearMap := by
    ext v; rw [ht01, mem_graph01]
    simp [T, eq_comm]
  have hU6 : U 6 = graph01 h01 M.toLinearMap := by
    ext v; rw [hm01, mem_graph01]
    simp [M, eq_comm]
  have hU7 : U 7 = place0 P := by
    ext v
    simp only [place0, P, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    exact ⟨fun hv => ⟨⟨v, e1 hv⟩, hv, rfl⟩, fun ⟨u, hu, hEq⟩ => hEq ▸ hu⟩
  rw [gateF_rankVec_eq_zero, biSup_pair, biSup_pair] at eg8 eg9 eg10 eg11 eg12 eg13 eg14 eg15
  rw [gateF_rankVec_eq_zero, biSup_pair, biSup_singleton] at eg16 eg17
  have hU8 : U 8 = graph02 h02 M.toLinearMap := by
    rw [eg8, hU6, hU4]
    simpa using gate_compose_01_12 hd01 hd012 h01 h02 M.toLinearMap LinearMap.id
  have hU9 : U 9 = graph12 h01 h02 M.toLinearMap := by
    rw [eg9, hU3, hU8]
    exact gate_shift_02_12 hd01 hd012 h01 h02 M.toLinearMap
  have hU10 : U 10 = graph02 h02 T.toLinearMap := by
    rw [eg10, hU5, hU4]
    simpa using gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap LinearMap.id
  have hU11 : U 11 = graph12 h01 h02 T.toLinearMap := by
    rw [eg11, hU3, hU10]
    exact gate_shift_02_12 hd01 hd012 h01 h02 T.toLinearMap
  have hU12 : U 12 = graph02 h02 (M.toLinearMap.comp T.toLinearMap) := by
    rw [eg12, hU5, hU9]
    exact gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap M.toLinearMap
  have hU13 : U 13 = graph02 h02 (T.toLinearMap.comp T.toLinearMap) := by
    rw [eg13, hU5, hU11]
    exact gate_compose_01_12 hd01 hd012 h01 h02 T.toLinearMap T.toLinearMap
  have hU14 : U 14 = graph12 h01 h02 (T.toLinearMap.comp T.toLinearMap) := by
    rw [eg14, hU3, hU13]
    exact gate_shift_02_12 hd01 hd012 h01 h02 (T.toLinearMap.comp T.toLinearMap)
  have hU15 : U 15 = graph02 h02 ((T.toLinearMap.comp T.toLinearMap).comp M.toLinearMap) := by
    rw [eg15, hU6, hU14]
    exact gate_compose_01_12 hd01 hd012 h01 h02 M.toLinearMap (T.toLinearMap.comp T.toLinearMap)
  have hU16 : U 16 = place1 h01 P := by
    rw [eg16, hU7, hU3]
    exact gate_copy_01 hd01 hd012 h01 P
  have hU17 : U 17 = place2 h02 P := by
    rw [eg17, hU16, hU4]
    exact gate_copy_12 hd01 hd012 h01 h02 P
  refine ⟨hd01, hd012, h01, h02, T, M, P, ?_⟩
  funext i
  fin_cases i <;>
    first
    | rfl
    | exact hU3 | exact hU4 | exact hU5 | exact hU6 | exact hU7
    | exact hU8 | exact hU9 | exact hU10 | exact hU11 | exact hU12
    | exact hU13 | exact hU14 | exact hU15 | exact hU16 | exact hU17

/-- On any exact encoding (`deltaF = 0`), `violF ≥ 0`, and `violF = 0` forces `pValF = 0`. -/
lemma violF_nonneg_and_parity_zero [FiniteDimensional (ZMod 2) V]
    (U : Fin 18 → Submodule (ZMod 2) V) (hdelta : deltaF (rankVec U) = 0) :
    0 ≤ violF (rankVec U) ∧ (violF (rankVec U) = 0 → pValF (rankVec U) = 0) := by
  rcases eq_mkEncoding_of_deltaF_eq_zero U hdelta with
    ⟨hd01, hd012, h01, h02, T, M, P, hU⟩
  rw [hU]
  have hvc : 0 ≤ vCrossF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) :=
    contF_rankVec_nonneg _ {12} {15}
  have hvp_eq := vPF_mkEncoding hd01 hd012 h01 h02 T M P
  have hvp : 0 ≤ vPF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) := by
    rw [hvp_eq, sub_nonneg]
    exact_mod_cast Submodule.finrank_mono (inf_le_left : P ⊓ _ ≤ P)
  have hvcap_eq := vCapF_mkEncoding hd01 hd012 h01 h02 T M P
  have hvcap : 0 ≤ vCapF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) := by
    rw [hvcap_eq]
    exact Nat.cast_nonneg _
  refine ⟨by simp only [violF, LinearMap.add_apply]; linarith, ?_⟩
  intro hv0
  simp only [violF, LinearMap.add_apply] at hv0
  have e_c : vCrossF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) = 0 := by linarith
  have e_p : vPF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) = 0 := by linarith
  have e_cap : vCapF (rankVec (mkEncoding (U 0) (U 1) (U 2) h01 h02 T M P)) = 0 := by linarith
  have hconj_comp := (vCrossF_mkEncoding_eq_zero_iff hd01 hd012 h01 h02 T M P).mp e_c
  have hconj : M.toLinearMap ∘ₗ T.toLinearMap = (T.toLinearMap ^ 2) ∘ₗ M.toLinearMap := by
    simpa [sq, Module.End.mul_eq_comp] using hconj_comp
  have hT2 : ∀ u ∈ P, T (T u) ∈ P := by
    rw [hvp_eq, sub_eq_zero, Nat.cast_inj] at e_p
    have heq := Submodule.eq_of_le_of_finrank_eq
      (inf_le_left : P ⊓ P.comap (T.toLinearMap.comp T.toLinearMap) ≤ P) e_p.symm
    intro u hu
    rw [← heq] at hu
    exact hu.2
  have hsep : ∀ u ∈ P, T u ∈ P → u = 0 := by
    rw [hvcap_eq, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at e_cap
    intro u hu hTu
    have hmem : u ∈ P ⊓ P.comap T.toLinearMap := ⟨hu, hTu⟩
    rw [e_cap, Submodule.mem_bot] at hmem
    exact hmem
  have hPbot : P = ⊥ := parity_eq_bot_of_zero_violation T M P hconj hT2 hsep
  rw [pValF_mkEncoding, hPbot]
  simp

end GraphAlgebra

/-! ### Conic-hull core lemma (`Lemma 10`) -/

/-- Every point `x ∈ gamma 2 18` with `deltaF x = 0` and `violF x = 0` satisfies `pValF x = 0`. -/
lemma pValF_eq_zero_of_mem_gamma {x : Idx 18 → ℝ}
    (hx : x ∈ gamma 2 18) (hdelta : deltaF x = 0) (hviol : violF x = 0) :
    pValF x = 0 := by
  rw [gamma] at hx
  rcases Submodule.mem_span_set.mp hx with ⟨c, hc_supp, hc_sum⟩
  have hlin : ∀ (L : (Idx 18 → ℝ) →ₗ[ℝ] ℝ),
      L x = ∑ y ∈ c.support, (c y : ℝ) * L y := by
    intro L
    rw [← hc_sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change L ((c y : ℝ) • y) = (c y : ℝ) * L y
    rw [map_smul, smul_eq_mul]
  have hgen : ∀ y ∈ c.support,
      0 ≤ deltaF y ∧ (deltaF y = 0 → 0 ≤ violF y ∧ (violF y = 0 → pValF y = 0)) := by
    intro y hy
    rcases hc_supp hy with ⟨d, W, rfl⟩
    rw [indexVector_two_eq_rankVec_dualAnnihilator]
    exact ⟨deltaF_rankVec_nonneg _, violF_nonneg_and_parity_zero _⟩
  have hdelta_each : ∀ y ∈ c.support, deltaF y = 0 := by
    have hsum : ∑ y ∈ c.support, (c y : ℝ) * deltaF y = 0 := by
      rw [← hlin deltaF, hdelta]
    have hnn : ∀ y ∈ c.support, 0 ≤ (c y : ℝ) * deltaF y := fun y hy =>
      mul_nonneg (c y).coe_nonneg (hgen y hy).1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    intro y hy
    have hcpos : (c y : ℝ) ≠ 0 := by
      have hne : c y ≠ 0 := Finsupp.mem_support_iff.mp hy
      exact_mod_cast hne
    exact (mul_eq_zero.mp (hall y hy)).resolve_left hcpos
  have hviol_each : ∀ y ∈ c.support, violF y = 0 := by
    have hsum : ∑ y ∈ c.support, (c y : ℝ) * violF y = 0 := by
      rw [← hlin violF, hviol]
    have hnn : ∀ y ∈ c.support, 0 ≤ (c y : ℝ) * violF y := fun y hy =>
      mul_nonneg (c y).coe_nonneg ((hgen y hy).2 (hdelta_each y hy)).1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    intro y hy
    have hcpos : (c y : ℝ) ≠ 0 := by
      have hne : c y ≠ 0 := Finsupp.mem_support_iff.mp hy
      exact_mod_cast hne
    exact (mul_eq_zero.mp (hall y hy)).resolve_left hcpos
  rw [hlin pValF]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [((hgen y hy).2 (hdelta_each y hy)).2 (hviol_each y hy), mul_zero]

end MO266016


namespace MO266016

open OMA.S_mo_266016
open scoped NNReal

/-! ### Cycle configurations of odd dimension `D = 2 * k + 1` -/

/-- Support subspace `{f : ι → ZMod 2 | ∀ j ∉ S, f j = 0}` has dimension `S.card`. -/
def supportSub {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {f | ∀ j, j ∉ S → f j = 0}
  add_mem' {f g} hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' j _ := rfl
  smul_mem' c {f} hf j hj := by simp [hf j hj]

lemma finrank_supportSub {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Module.finrank (ZMod 2) ↥(supportSub S) = S.card := by
  let e : ↥(supportSub S) ≃ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun f j => f.1 j.1
      invFun := fun g =>
        ⟨fun j => if h : j ∈ S then g ⟨j, h⟩ else 0, fun j hj => dif_neg hj⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by
        ext j
        by_cases hj : j ∈ S
        · simp [hj]
        · simp [hj, f.2 j hj]
      right_inv := fun g => by
        funext j
        simp [j.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Linear equivalence preserves `rankVec`. -/
lemma rankVec_map_equiv {n : ℕ} {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (e : V ≃ₗ[ZMod 2] W) (U : Fin n → Submodule (ZMod 2) V) :
    rankVec (fun i => (U i).map e.toLinearMap) = rankVec U := by
  funext α
  unfold rankVec
  congr 1
  have hsup : (⨆ i ∈ α.1, (U i).map e.toLinearMap) = (⨆ i ∈ α.1, U i).map e.toLinearMap := by
    simp only [Submodule.map_iSup]
  rw [hsup]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm

/-- Translation `T` on `ZMod (2 * k + 1) → ZMod 2`: `(T f) j = f (j - (k + 1))`. -/
def cycT (k : ℕ) : (ZMod (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] (ZMod (2 * k + 1) → ZMod 2) where
  toFun f j := f (j - ((k + 1 : ℕ) : ZMod (2 * k + 1)))
  invFun f j := f (j + ((k + 1 : ℕ) : ZMod (2 * k + 1)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by funext j; simp
  right_inv f := by funext j; simp

/-- Multiplier `M` on `ZMod (2 * k + 1) → ZMod 2`: `(M f) j = f ((k + 1) * j)`. -/
def cycM (k : ℕ) : (ZMod (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] (ZMod (2 * k + 1) → ZMod 2) where
  toFun f j := f (((k + 1 : ℕ) : ZMod (2 * k + 1)) * j)
  invFun f j := f (2 * j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext j
    dsimp only
    have hmul : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
      have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
      push_cast at h0 ⊢
      linear_combination h0
    have harg : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * j) = j := by
      calc ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * j)
          = (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) * j := by ring
        _ = 1 * j := by rw [hmul]
        _ = j := one_mul j
    rw [harg]
  right_inv f := by
    funext j
    dsimp only
    have hmul : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
      have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
      push_cast at h0 ⊢
      linear_combination h0
    have harg : 2 * (((k + 1 : ℕ) : ZMod (2 * k + 1)) * j) = j := by
      calc 2 * (((k + 1 : ℕ) : ZMod (2 * k + 1)) * j)
          = (2 * ((k + 1 : ℕ) : ZMod (2 * k + 1))) * j := by ring
        _ = 1 * j := by rw [hmul]
        _ = j := one_mul j
    rw [harg]

lemma cycT_sq_apply (k : ℕ) (f : ZMod (2 * k + 1) → ZMod 2) (j : ZMod (2 * k + 1)) :
    cycT k (cycT k f) j = f (j - 1) := by
  simp only [cycT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  have h0 : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
  push_cast at h0 ⊢
  linear_combination -h0

lemma cycM_comp_cycT (k : ℕ) :
    (cycM k).toLinearMap.comp (cycT k).toLinearMap =
      ((cycT k).toLinearMap.comp (cycT k).toLinearMap).comp (cycM k).toLinearMap := by
  apply LinearMap.ext
  intro f
  funext j
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, cycT_sq_apply]
  change f (((k + 1 : ℕ) : ZMod (2 * k + 1)) * j - ((k + 1 : ℕ) : ZMod (2 * k + 1))) =
      f (((k + 1 : ℕ) : ZMod (2 * k + 1)) * (j - 1))
  congr 1
  ring

/-- Parity index set `{j : ZMod (2 * k + 1) | j.val < m}`. -/
def cycIdx (k m : ℕ) : Finset (ZMod (2 * k + 1)) :=
  Finset.univ.filter (fun j : ZMod (2 * k + 1) => j.val < m)

lemma card_cycIdx (k m : ℕ) (hm : m ≤ 2 * k + 1) : (cycIdx k m).card = m := by
  have hbij : (cycIdx k m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      simp only [cycIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro a _ b _ hab
      exact ZMod.val_injective (2 * k + 1) hab
    · intro n hn
      have hnm : n < m := Finset.mem_range.mp hn
      have hnD : n < 2 * k + 1 := lt_of_lt_of_le hnm hm
      refine ⟨(n : ZMod (2 * k + 1)), ?_, ZMod.val_natCast_of_lt hnD⟩
      simp only [cycIdx, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hnD]
      exact hnm
  rw [hbij, Finset.card_range]

def cycP (k : ℕ) : Submodule (ZMod 2) (ZMod (2 * k + 1) → ZMod 2) :=
  supportSub (cycIdx k k)

lemma mem_cycP_iff {k : ℕ} {f : ZMod (2 * k + 1) → ZMod 2} :
    f ∈ cycP k ↔ ∀ j : ZMod (2 * k + 1), k ≤ j.val → f j = 0 := by
  change (∀ j, j ∉ cycIdx k k → f j = 0) ↔ _
  simp only [cycIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

lemma cycP_inf_comap_T2 (k : ℕ) (hk : 1 ≤ k) :
    cycP k ⊓ (cycP k).comap ((cycT k).toLinearMap.comp (cycT k).toLinearMap) =
      supportSub (cycIdx k (k - 1)) := by
  ext f
  simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, mem_cycP_iff]
  change (∀ j, k ≤ j.val → f j = 0) ∧ (∀ j, k ≤ j.val → cycT k (cycT k f) j = 0) ↔
      (∀ j, j ∉ cycIdx k (k - 1) → f j = 0)
  simp only [cycIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  constructor
  · rintro ⟨hf, hf2⟩ j hj
    by_cases hjk : k ≤ j.val
    · exact hf j hjk
    · have hlt_k : j.val < k := not_le.mp hjk
      have hlt : j.val + 1 < 2 * k + 1 := by omega
      let j1 : ZMod (2 * k + 1) := ((j.val + 1 : ℕ) : ZMod (2 * k + 1))
      have hj1_val : j1.val = j.val + 1 := ZMod.val_natCast_of_lt hlt
      have hj1_ge : k ≤ j1.val := by omega
      have hj1_sub : j1 - 1 = j := by
        simp only [j1, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, add_sub_cancel_right]
      have h0 := hf2 j1 hj1_ge
      rwa [cycT_sq_apply, hj1_sub] at h0
  · intro hf
    refine ⟨fun j hj => hf j (by omega), fun j hj => ?_⟩
    rw [cycT_sq_apply]
    apply hf
    by_cases h0 : j.val = 0
    · have hj0 : j = 0 := by
        rw [← ZMod.natCast_zmod_val j, h0, Nat.cast_zero]
      have hm1 : ((-1 : ZMod (2 * k + 1))).val = 2 * k := by
        have hcast : ((2 * k : ℕ) : ZMod (2 * k + 1)) = -1 := by
          have hs : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self (2 * k + 1)
          push_cast at hs ⊢
          linear_combination hs
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      rw [hj0, zero_sub, hm1]
      omega
    · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero h0
      have hcast : ((j.val - 1 : ℕ) : ZMod (2 * k + 1)) = j - 1 := by
        rw [Nat.cast_sub hjpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast_of_lt (by have := j.val_lt; omega)]
      omega

lemma cycP_inf_comap_T (k : ℕ) :
    cycP k ⊓ (cycP k).comap (cycT k).toLinearMap = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨hf, hfT⟩
  funext j
  have hf' : ∀ x : ZMod (2 * k + 1), k ≤ x.val → f x = 0 := mem_cycP_iff.mp hf
  have hfT' : ∀ x : ZMod (2 * k + 1), k ≤ x.val → cycT k f x = 0 := mem_cycP_iff.mp hfT
  by_cases hjk : k ≤ j.val
  · exact hf' j hjk
  · have hlt_k : j.val < k := not_le.mp hjk
    have hlt : j.val + (k + 1) < 2 * k + 1 := by omega
    let j1 : ZMod (2 * k + 1) := ((j.val + (k + 1) : ℕ) : ZMod (2 * k + 1))
    have hj1_val : j1.val = j.val + (k + 1) := ZMod.val_natCast_of_lt hlt
    have hj1_ge : k ≤ j1.val := by omega
    have hj1_sub : j1 - ((k + 1 : ℕ) : ZMod (2 * k + 1)) = j := by
      simp only [j1, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel_right]
    have h0 : f (j1 - ((k + 1 : ℕ) : ZMod (2 * k + 1))) = 0 := hfT' j1 hj1_ge
    rwa [hj1_sub] at h0

/-- Three-copy ambient space `Fin 3 → (ZMod (2 * k + 1) → ZMod 2)` and its axis embedding. -/
def axisEmb (k : ℕ) (a : Fin 3) :
    (ZMod (2 * k + 1) → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod (2 * k + 1) → ZMod 2) where
  toFun x b := if b = a then x else 0
  map_add' x y := by funext b j; by_cases h : b = a <;> simp [h]
  map_smul' c x := by funext b j; by_cases h : b = a <;> simp [h]

def axisSub (k : ℕ) (a : Fin 3) : Submodule (ZMod 2) (Fin 3 → ZMod (2 * k + 1) → ZMod 2) :=
  LinearMap.range (axisEmb k a)

def axisEquiv (k : ℕ) (a : Fin 3) :
    (ZMod (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] ↥(axisSub k a) where
  toFun x := ⟨axisEmb k a x, ⟨x, rfl⟩⟩
  invFun v := v.1 a
  map_add' x y := by
    apply Subtype.ext
    funext b j
    by_cases h : b = a <;> simp [axisEmb, h]
  map_smul' c x := by
    apply Subtype.ext
    funext b j
    by_cases h : b = a <;> simp [axisEmb, h]
  left_inv x := by funext j; simp [axisEmb]
  right_inv v := by
    rcases v with ⟨w, ⟨x, rfl⟩⟩
    apply Subtype.ext
    funext b j
    by_cases h : b = a <;> simp [axisEmb, h]

/-- Linear equivalence identifying `Fin 3 → (ZMod (2 * k + 1) → ZMod 2)` with
`Fin (3 * (2 * k + 1)) → ZMod 2`. -/
def cycFlatEquiv (k : ℕ) :
    (Fin 3 → ZMod (2 * k + 1) → ZMod 2) ≃ₗ[ZMod 2] (Fin (3 * (2 * k + 1)) → ZMod 2) where
  toFun v idx := v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  invFun w a j := w (finProdFinEquiv (a, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext a j; simp
  right_inv w := by
    funext idx
    exact congrArg w (finProdFinEquiv.apply_symm_apply idx)

/-- For every `k ≥ 1`, there exists a point `z_k ∈ gamma 2 18` in `[0, 3]^{Idx 18}`
with `deltaF z_k = 0`, `violF z_k = 1 / (2k + 1)`, and `pValF z_k = k / (2k + 1)`. -/
lemma exists_cycle_point (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : Idx 18 → ℝ,
      z ∈ gamma 2 18 ∧
      (∀ α : Idx 18, z α ∈ Set.Icc (0 : ℝ) 3) ∧
      deltaF z = 0 ∧
      violF z = (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ∧
      pValF z = (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
  let E0 := axisSub k 0
  let E1 := axisSub k 1
  let E2 := axisSub k 2
  have hd01 : E0 ⊓ E1 = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    funext b j
    have h0 : x = 0 := by
      have := congrFun hy 0
      simpa [axisEmb] using this.symm
    simp [axisEmb, h0]
  have hd012 : (E0 ⊔ E1) ⊓ E2 = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv01, ⟨z, rfl⟩⟩
    rcases Submodule.mem_sup.mp hv01 with ⟨v0, ⟨x, rfl⟩, v1, ⟨y, rfl⟩, hxy⟩
    have hz : z = 0 := by
      have := congrFun hxy 2
      simpa [axisEmb] using this.symm
    funext b j
    simp [axisEmb, hz]
  let e0 := axisEquiv k 0
  let h01 : E0 ≃ₗ[ZMod 2] E1 := e0.symm.trans (axisEquiv k 1)
  let h02 : E0 ≃ₗ[ZMod 2] E2 := e0.symm.trans (axisEquiv k 2)
  let T : E0 ≃ₗ[ZMod 2] E0 := e0.symm.trans ((cycT k).trans e0)
  let M : E0 ≃ₗ[ZMod 2] E0 := e0.symm.trans ((cycM k).trans e0)
  let P : Submodule (ZMod 2) E0 := (cycP k).map e0.toLinearMap
  let U := mkEncoding E0 E1 E2 h01 h02 T M P
  let Uflat : Fin 18 → Submodule (ZMod 2) (Fin (3 * (2 * k + 1)) → ZMod 2) :=
    fun i => (U i).map (cycFlatEquiv k).toLinearMap
  have hrv : rankVec Uflat = rankVec U := rankVec_map_equiv (cycFlatEquiv k) U
  have hmemU : rankVec U ∈ gamma 2 18 := by
    rw [← hrv]
    exact rankVec_mem_gamma_two Uflat
  have hDpos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  let c : ℝ≥0 := ⟨(((2 * k + 1 : ℕ) : ℝ))⁻¹, inv_nonneg.mpr hDpos.le⟩
  let z : Idx 18 → ℝ := c • rankVec U
  refine ⟨z, Submodule.smul_mem _ c hmemU, ?_, ?_, ?_, ?_⟩
  · intro α
    change c.1 * rankVec U α ∈ Set.Icc (0 : ℝ) 3
    have hle : Module.finrank (ZMod 2) ↥(⨆ i ∈ α.1, U i) ≤ 3 * (2 * k + 1) := by
      have h1 : Module.finrank (ZMod 2) ↥(⨆ i ∈ α.1, U i) ≤
          Module.finrank (ZMod 2) (Fin 3 → ZMod (2 * k + 1) → ZMod 2) :=
        Submodule.finrank_le _
      have h2 : Module.finrank (ZMod 2) (Fin 3 → ZMod (2 * k + 1) → ZMod 2) = 3 * (2 * k + 1) := by
        rw [(cycFlatEquiv k).finrank_eq, Module.finrank_fin_fun]
      omega
    have hleR : rankVec U α ≤ 3 * ((2 * k + 1 : ℕ) : ℝ) := by
      unfold rankVec
      have : ((Module.finrank (ZMod 2) ↥(⨆ i ∈ α.1, U i) : ℕ) : ℝ) ≤
          ((3 * (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [Nat.cast_mul] using this
    refine ⟨mul_nonneg (inv_nonneg.mpr hDpos.le) (Nat.cast_nonneg _), ?_⟩
    calc (((2 * k + 1 : ℕ) : ℝ))⁻¹ * rankVec U α
        ≤ (((2 * k + 1 : ℕ) : ℝ))⁻¹ * (3 * ((2 * k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hleR (inv_nonneg.mpr hDpos.le)
      _ = 3 := by field_simp [hDpos.ne']
  · change deltaF ((c : ℝ) • rankVec U) = 0
    rw [map_smul, deltaF_mkEncoding hd01 hd012 h01 h02 T M P, smul_zero]
  · change violF ((c : ℝ) • rankVec U) = (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    rw [map_smul, smul_eq_mul]
    have hvc : vCrossF (rankVec U) = 0 := by
      rw [vCrossF_mkEncoding_eq_zero_iff hd01 hd012 h01 h02 T M P]
      apply LinearMap.ext
      intro u
      have hc := LinearMap.congr_fun (cycM_comp_cycT k) (e0.symm u)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hc ⊢
      simp only [T, M, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      exact congrArg e0 hc
    have hfinP : Module.finrank (ZMod 2) ↥P = k := by
      rw [(Submodule.equivMapOfInjective e0.toLinearMap e0.injective (cycP k)).finrank_eq.symm]
      rw [cycP, finrank_supportSub, card_cycIdx k k (by omega)]
    have hmapT2 : (cycP k ⊓ (cycP k).comap ((cycT k).toLinearMap.comp (cycT k).toLinearMap)).map
        e0.toLinearMap = P ⊓ P.comap (T.toLinearMap.comp T.toLinearMap) := by
      ext u
      simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, P,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        refine ⟨⟨x, hx1, rfl⟩, ⟨cycT k (cycT k x), hx2, ?_⟩⟩
        simp [T]
      · rintro ⟨⟨x, hx1, rfl⟩, ⟨y, hy1, hy2⟩⟩
        refine ⟨x, ⟨hx1, ?_⟩, rfl⟩
        have hyx : y = cycT k (cycT k x) := e0.injective (by simpa [T] using hy2)
        exact hyx ▸ hy1
    have hfinP2 : Module.finrank (ZMod 2) ↥(P ⊓ P.comap (T.toLinearMap.comp T.toLinearMap)) =
        k - 1 := by
      rw [← hmapT2,
        (Submodule.equivMapOfInjective e0.toLinearMap e0.injective _).finrank_eq.symm,
        cycP_inf_comap_T2 k hk, finrank_supportSub, card_cycIdx k (k - 1) (by omega)]
    have hmapT1 : (cycP k ⊓ (cycP k).comap (cycT k).toLinearMap).map e0.toLinearMap =
        P ⊓ P.comap T.toLinearMap := by
      ext u
      simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, P,
        LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        refine ⟨⟨x, hx1, rfl⟩, ⟨cycT k x, hx2, ?_⟩⟩
        simp [T]
      · rintro ⟨⟨x, hx1, rfl⟩, ⟨y, hy1, hy2⟩⟩
        refine ⟨x, ⟨hx1, ?_⟩, rfl⟩
        have hyx : y = cycT k x := e0.injective (by simpa [T] using hy2)
        exact hyx ▸ hy1
    have hfinCap : Module.finrank (ZMod 2) ↥(P ⊓ P.comap T.toLinearMap) = 0 := by
      rw [← hmapT1, cycP_inf_comap_T k]
      simp
    have hviolU : violF (rankVec U) = 1 := by
      simp only [violF, LinearMap.add_apply]
      rw [hvc, vPF_mkEncoding hd01 hd012 h01 h02 T M P, vCapF_mkEncoding hd01 hd012 h01 h02 T M P,
        hfinP, hfinP2, hfinCap]
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hk
      rw [hk1]
      ring
    rw [hviolU, mul_one]
    change (((2 * k + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    rw [one_div]
  · change pValF ((c : ℝ) • rankVec U) = (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    rw [map_smul, smul_eq_mul, pValF_mkEncoding]
    have hfinP : Module.finrank (ZMod 2) ↥P = k := by
      rw [(Submodule.equivMapOfInjective e0.toLinearMap e0.injective (cycP k)).finrank_eq.symm]
      rw [cycP, finrank_supportSub, card_cycIdx k k (by omega)]
    rw [hfinP]
    change (((2 * k + 1 : ℕ) : ℝ))⁻¹ * (k : ℝ) = (k : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
    rw [div_eq_inv_mul]

end MO266016


namespace MO266016

open OMA.S_mo_266016

lemma tendsto_inv_two_mul_add_one :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun b => ?_
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil b, fun n hn => ?_⟩
    have hnb : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
    have hle : (n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * n + 1)
    exact hnb.trans hle
  have h2 := tendsto_inv_atTop_zero.comp h1
  simpa only [Function.comp_def, one_div] using h2

lemma gamma_two_eighteen_not_polyhedral :
    ¬ ∃ F : Finset ((Idx 18 → ℝ) →ₗ[ℝ] ℝ), gamma 2 18 = {x | ∀ f ∈ F, 0 ≤ f x} := by
  rintro ⟨F, hF⟩
  have hclosed : IsClosed (gamma 2 18) := by
    rw [hF]
    have heq : {x : Idx 18 → ℝ | ∀ f ∈ F, 0 ≤ f x} = ⋂ f ∈ F, (f : (Idx 18 → ℝ) → ℝ) ⁻¹' Set.Ici 0 := by
      ext x
      simp
    rw [heq]
    refine isClosed_biInter fun f _ => ?_
    exact isClosed_Ici.preimage (LinearMap.continuous_of_finiteDimensional f)
  let seq : ℕ → Idx 18 → ℝ := fun n =>
    Classical.choose (exists_cycle_point (n + 1) (Nat.succ_pos n))
  have hspec : ∀ n : ℕ,
      seq n ∈ gamma 2 18 ∧
      (∀ α : Idx 18, seq n α ∈ Set.Icc (0 : ℝ) 3) ∧
      deltaF (seq n) = 0 ∧
      violF (seq n) = (1 : ℝ) / ((2 * (n + 1) + 1 : ℕ) : ℝ) ∧
      pValF (seq n) = ((n + 1 : ℕ) : ℝ) / ((2 * (n + 1) + 1 : ℕ) : ℝ) :=
    fun n => Classical.choose_spec (exists_cycle_point (n + 1) (Nat.succ_pos n))
  have hcomp : IsCompact (Set.univ.pi fun _ : Idx 18 => Set.Icc (0 : ℝ) 3) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem_box : ∀ n : ℕ, seq n ∈ Set.univ.pi (fun _ : Idx 18 => Set.Icc (0 : ℝ) 3) :=
    fun n α _ => (hspec n).2.1 α
  rcases hcomp.tendsto_subseq hmem_box with ⟨zInf, _, φ, hφ_mono, hlim⟩
  have hzInf_mem : zInf ∈ gamma 2 18 :=
    hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun m => (hspec (φ m)).1)
  have hφ_top : Filter.Tendsto (fun m => φ m + 1) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
  have hdelta_lim : Filter.Tendsto (fun m => deltaF (seq (φ m))) Filter.atTop (nhds (deltaF zInf)) :=
    (LinearMap.continuous_of_finiteDimensional deltaF).continuousAt.tendsto.comp hlim
  have hdelta_zero : deltaF zInf = 0 := by
    have hconst : Filter.Tendsto (fun m => deltaF (seq (φ m))) Filter.atTop (nhds (0 : ℝ)) := by
      simp_rw [fun m => (hspec (φ m)).2.2.1]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hdelta_lim hconst
  have hviol_lim : Filter.Tendsto (fun m => violF (seq (φ m))) Filter.atTop (nhds (violF zInf)) :=
    (LinearMap.continuous_of_finiteDimensional violF).continuousAt.tendsto.comp hlim
  have hviol_zero : violF zInf = 0 := by
    have ht : Filter.Tendsto (fun m => violF (seq (φ m))) Filter.atTop (nhds (0 : ℝ)) := by
      simp_rw [fun m => (hspec (φ m)).2.2.2.1]
      exact tendsto_inv_two_mul_add_one.comp hφ_top
    exact tendsto_nhds_unique hviol_lim ht
  have hpval_lim : Filter.Tendsto (fun m => pValF (seq (φ m))) Filter.atTop (nhds (pValF zInf)) :=
    (LinearMap.continuous_of_finiteDimensional pValF).continuousAt.tendsto.comp hlim
  have hpval_half : pValF zInf = (1 : ℝ) / 2 := by
    have ht0 : Filter.Tendsto (fun m => (1 : ℝ) / ((2 * (φ m + 1) + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_two_mul_add_one.comp hφ_top
    have ht : Filter.Tendsto (fun m => pValF (seq (φ m))) Filter.atTop (nhds ((1 : ℝ) / 2)) := by
      have heq_fn : (fun m => pValF (seq (φ m))) =
          fun m => (1 : ℝ) / 2 - (1 : ℝ) / 2 * ((1 : ℝ) / ((2 * (φ m + 1) + 1 : ℕ) : ℝ)) := by
        funext m
        rw [(hspec (φ m)).2.2.2.2]
        have hpos : ((2 * (φ m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hpos]
        ring
      rw [heq_fn]
      have hsub := tendsto_const_nhds (x := (1 : ℝ) / 2) |>.sub (ht0.const_mul ((1 : ℝ) / 2))
      simpa using hsub
    exact tendsto_nhds_unique hpval_lim ht
  have hpval_zero : pValF zInf = 0 := pValF_eq_zero_of_mem_gamma hzInf_mem hdelta_zero hviol_zero
  linarith

end MO266016

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_266016.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact MO266016.gamma_two_eighteen_not_polyhedral (h 2 18 (by decide))
