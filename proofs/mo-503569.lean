import OMAStatements.S_mo_503569
import Mathlib

namespace OMA.Aux503569

open IntermediateField

section Generic

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

noncomputable def ι (A B : IntermediateField k K) : ℚ :=
  (relfinrank B (A ⊔ B) : ℚ) / (relfinrank A (A ⊔ B) : ℚ)

theorem relfinrank_sup_ne_zero {A B F : IntermediateField k K} (hA : A ≤ F) (hB : B ≤ F)
    (h : relfinrank A F ≠ 0) : relfinrank (A ⊔ B) F ≠ 0 := by
  intro h0
  apply h
  rw [← relfinrank_mul_relfinrank (le_sup_left : A ≤ A ⊔ B) (sup_le hA hB), h0, mul_zero]

theorem ι_eq {A B F : IntermediateField k K} (hA : A ≤ F) (hB : B ≤ F)
    (h : relfinrank A F ≠ 0) :
    ι A B = (relfinrank B F : ℚ) / (relfinrank A F : ℚ) := by
  have hne := relfinrank_sup_ne_zero hA hB h
  unfold ι
  rw [← relfinrank_mul_relfinrank (le_sup_right : B ≤ A ⊔ B) (sup_le hA hB),
    ← relfinrank_mul_relfinrank (le_sup_left : A ≤ A ⊔ B) (sup_le hA hB)]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hne)]

theorem ι_cocycle {A B C F : IntermediateField k K} (hA : A ≤ F) (hB : B ≤ F) (hC : C ≤ F)
    (hA' : relfinrank A F ≠ 0) (hB' : relfinrank B F ≠ 0) :
    ι A B * ι B C = ι A C := by
  rw [ι_eq hA hB hA', ι_eq hB hC hB', ι_eq hA hC hA']
  have h1 : (relfinrank B F : ℚ) ≠ 0 := by exact_mod_cast hB'
  have h2 : (relfinrank A F : ℚ) ≠ 0 := by exact_mod_cast hA'
  field_simp

theorem ι_ne_zero {A B F : IntermediateField k K} (hA : A ≤ F) (hB : B ≤ F)
    (hA' : relfinrank A F ≠ 0) (hB' : relfinrank B F ≠ 0) : ι A B ≠ 0 := by
  rw [ι_eq hA hB hA']
  have h1 : (relfinrank B F : ℚ) ≠ 0 := by exact_mod_cast hB'
  have h2 : (relfinrank A F : ℚ) ≠ 0 := by exact_mod_cast hA'
  exact div_ne_zero h1 h2

theorem ι_map (A B : IntermediateField k K) (σ : K →ₐ[k] K) :
    ι (A.map σ) (B.map σ) = ι A B := by
  unfold ι
  rw [← IntermediateField.map_sup, relfinrank_map_map, relfinrank_map_map]

theorem relfinrank_adjoin_ne_zero {X : IntermediateField k K} {S : Set K} [Finite S]
    (hX : X ≤ adjoin k S) (hS : ∀ y ∈ S, IsIntegral X y) : relfinrank X (adjoin k S) ≠ 0 := by
  rw [relfinrank_eq_finrank_of_le hX, extendScalars_adjoin hX]
  have := finiteDimensional_adjoin hS
  exact Module.finrank_pos.ne'

theorem isIntegral_map (L : IntermediateField k K) (hL : ∀ y : K, IsIntegral L y)
    (ρ : K ≃ₐ[k] K) (y : K) : IsIntegral (L.map (ρ : K →ₐ[k] K)) y := by
  have h := hL (ρ.symm y)
  have := IsIntegral.map_of_comp_eq (L.equivMap (ρ : K →ₐ[k] K)).toRingEquiv.toRingHom
    (ρ : K →+* K) (by ext x; rfl) h
  simpa using this

theorem isIntegral_of_le {L M : IntermediateField k K} (h : L ≤ M) {y : K}
    (hy : IsIntegral L y) : IsIntegral M y := by
  have := IsIntegral.map_of_comp_eq (inclusion h).toRingHom (RingHom.id K) (by ext x; rfl) hy
  simpa using this

theorem map_adjoin_simple (t : K) (σ : K →ₐ[k] K) : (k⟮t⟯).map σ = k⟮σ t⟯ := by
  rw [adjoin_map, Set.image_singleton]

variable (t : K)

noncomputable def Δ (σ : K ≃ₐ[k] K) : ℚ := ι k⟮t⟯ (k⟮t⟯.map (σ : K →ₐ[k] K))

theorem Δ_ne_zero (hL : ∀ y : K, IsIntegral k⟮t⟯ y) (σ : K ≃ₐ[k] K) : Δ t σ ≠ 0 := by
  have hF1 : k⟮t⟯ ≤ adjoin k ({t, σ t} : Set K) :=
    adjoin_simple_le_iff.mpr (subset_adjoin k _ (by simp))
  have hF2 : k⟮t⟯.map (σ : K →ₐ[k] K) ≤ adjoin k ({t, σ t} : Set K) := by
    rw [map_adjoin_simple]
    exact adjoin_simple_le_iff.mpr (subset_adjoin k _ (by simp))
  exact ι_ne_zero hF1 hF2 (relfinrank_adjoin_ne_zero hF1 (fun y _ => hL y))
    (relfinrank_adjoin_ne_zero hF2 (fun y _ => isIntegral_map _ hL σ y))

theorem Δ_one : Δ t (1 : K ≃ₐ[k] K) = 1 := by
  have : k⟮t⟯.map ((1 : K ≃ₐ[k] K) : K →ₐ[k] K) = k⟮t⟯ := by
    rw [map_adjoin_simple]; rfl
  unfold Δ ι
  rw [this, sup_idem, relfinrank_self]
  norm_num

theorem Δ_mul (hL : ∀ y : K, IsIntegral k⟮t⟯ y) (σ τ : K ≃ₐ[k] K) :
    Δ t (σ * τ) = Δ t σ * Δ t τ := by
  have h1 : k⟮t⟯.map ((σ * τ : K ≃ₐ[k] K) : K →ₐ[k] K) =
      (k⟮t⟯.map (τ : K →ₐ[k] K)).map (σ : K →ₐ[k] K) := by
    rw [map_adjoin_simple, map_adjoin_simple, map_adjoin_simple]; rfl
  unfold Δ
  rw [h1, ← ι_map k⟮t⟯ (k⟮t⟯.map (τ : K →ₐ[k] K)) (σ : K →ₐ[k] K)]
  set F := adjoin k ({t, σ t, σ (τ t)} : Set K) with hF
  have hA : k⟮t⟯ ≤ F := adjoin_simple_le_iff.mpr (subset_adjoin k _ (by simp))
  have hB : k⟮t⟯.map (σ : K →ₐ[k] K) ≤ F := by
    rw [map_adjoin_simple]
    exact adjoin_simple_le_iff.mpr (subset_adjoin k _ (by simp))
  have hC : (k⟮t⟯.map (τ : K →ₐ[k] K)).map (σ : K →ₐ[k] K) ≤ F := by
    rw [map_adjoin_simple, map_adjoin_simple]
    exact adjoin_simple_le_iff.mpr (subset_adjoin k _ (by simp))
  have hcoc := ι_cocycle hA hB hC (relfinrank_adjoin_ne_zero hA (fun y _ => hL y))
    (relfinrank_adjoin_ne_zero hB (fun y _ => isIntegral_map _ hL σ y))
  rw [← hcoc]

noncomputable def χ (hL : ∀ y : K, IsIntegral k⟮t⟯ y) :
    (K ≃ₐ[k] K) →* Multiplicative (ZMod 2) where
  toFun σ := Multiplicative.ofAdd (((padicValRat 2 (Δ t σ)) : ℤ) : ZMod 2)
  map_one' := by
    rw [Δ_one]
    simp
  map_mul' σ τ := by
    rw [Δ_mul t hL σ τ, padicValRat.mul (Δ_ne_zero t hL σ) (Δ_ne_zero t hL τ)]
    simp [ofAdd_add]

theorem relfinrank_sq (s : K) (hs : Transcendental k s) :
    relfinrank k⟮s ^ 2⟯ k⟮s⟯ = 2 := by
  let e := RatFunc.algEquivOfTranscendental s hs
  let f : RatFunc k →ₐ[k] K := (k⟮s⟯).val.comp e.toAlgHom
  have hfX : f RatFunc.X = s := by simp [f, e]
  have h1 : (adjoin k {(RatFunc.X : RatFunc k) ^ 2}).map f = k⟮s ^ 2⟯ := by
    rw [adjoin_map, Set.image_singleton, map_pow, hfX]
  have h2 : (⊤ : IntermediateField k (RatFunc k)).map f = k⟮s⟯ := by
    rw [← RatFunc.adjoin_X, adjoin_map, Set.image_singleton, hfX]
  rw [← h1, ← h2, relfinrank_map_map, relfinrank_top_right, RatFunc.finrank_eq_max_natDegree]
  have : (RatFunc.X : RatFunc k) ^ 2 = algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ 2) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [this, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_proper [IsAlgClosed K] (ht : Transcendental k t)
    (hL : ∀ y : K, IsIntegral k⟮t⟯ y) :
    ∃ H : Subgroup (K ≃ₐ[k] K), H.FiniteIndex ∧ H ≠ ⊤ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (by norm_num : 0 < 2)
  have hstr : Transcendental k s := by
    intro h
    apply ht
    rw [← hs]
    exact h.pow 2
  have hts : k⟮t⟯ ≤ k⟮s⟯ := by
    rw [adjoin_simple_le_iff, ← hs]
    exact pow_mem (mem_adjoin_simple_self k s) 2
  let e₁ := RatFunc.algEquivOfTranscendental t ht
  let e₂ := RatFunc.algEquivOfTranscendental s hstr
  let hSR : k⟮t⟯ ≃+* k⟮s⟯ := (e₁.symm.trans e₂).toRingEquiv
  have : Module.IsTorsionFree k⟮t⟯ K := Module.Free.instIsTorsionFree _ _
  have : Module.IsTorsionFree k⟮s⟯ K := Module.Free.instIsTorsionFree _ _
  have : IsAlgClosure k⟮t⟯ K := ⟨inferInstance, ⟨fun y => (hL y).isAlgebraic⟩⟩
  have : IsAlgClosure k⟮s⟯ K :=
    ⟨inferInstance, ⟨fun y => (isIntegral_of_le hts (hL y)).isAlgebraic⟩⟩
  let e : K ≃+* K := IsAlgClosure.equivOfEquiv K K hSR
  have he : ∀ x : k⟮t⟯, e (algebraMap k⟮t⟯ K x) = algebraMap k⟮s⟯ K (hSR x) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap K K hSR x
  have hcomm : ∀ c : k, e (algebraMap k K c) = algebraMap k K c := by
    intro c
    have h1 := IsScalarTower.algebraMap_apply k k⟮t⟯ K c
    have h2 := IsScalarTower.algebraMap_apply k k⟮s⟯ K c
    have h3 : hSR (algebraMap k k⟮t⟯ c) = algebraMap k k⟮s⟯ c := (e₁.symm.trans e₂).commutes c
    calc e (algebraMap k K c) = e (algebraMap k⟮t⟯ K (algebraMap k k⟮t⟯ c)) := by rw [← h1]
      _ = algebraMap k⟮s⟯ K (hSR (algebraMap k k⟮t⟯ c)) := he _
      _ = algebraMap k⟮s⟯ K (algebraMap k k⟮s⟯ c) := by rw [h3]
      _ = algebraMap k K c := h2.symm
  let τ₀ : K ≃ₐ[k] K := AlgEquiv.ofRingEquiv (f := e) hcomm
  have hτ : τ₀ t = s := by
    have h0 : t = algebraMap k⟮t⟯ K (AdjoinSimple.gen k t) := rfl
    have h3 : hSR (AdjoinSimple.gen k t) = AdjoinSimple.gen k s := by
      apply Subtype.ext
      simp [hSR, e₁, e₂]
    show e t = s
    rw [h0, he, h3]
    rfl
  refine ⟨(χ t hL).ker, inferInstance, ?_⟩
  intro htop
  have hmem : τ₀ ∈ (χ t hL).ker := htop ▸ Subgroup.mem_top τ₀
  rw [MonoidHom.mem_ker] at hmem
  have hΔ : Δ t τ₀ = 1 / 2 := by
    unfold Δ ι
    rw [map_adjoin_simple]
    simp only [AlgEquiv.coe_toAlgHom]
    rw [hτ, sup_of_le_right hts, relfinrank_self, ← hs, relfinrank_sq s hstr]
    norm_num
  have hv2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    simpa using this
  have hv : padicValRat 2 (1 / 2 : ℚ) = -1 := by
    rw [one_div, padicValRat.inv, hv2]
  have : χ t hL τ₀ = Multiplicative.ofAdd (((-1 : ℤ)) : ZMod 2) := by
    show Multiplicative.ofAdd (((padicValRat 2 (Δ t τ₀)) : ℤ) : ZMod 2) = _
    rw [hΔ, hv]
  rw [this] at hmem
  exact absurd hmem (by decide)

end Generic

section Concrete

universe u v w

noncomputable abbrev K₀ : Type := AlgebraicClosure (RatFunc ℂ)

noncomputable def t₀ : K₀ := algebraMap (RatFunc ℂ) K₀ RatFunc.X

theorem t₀_tr : Transcendental ℂ t₀ :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc ℂ) K₀).injective).mpr
    RatFunc.transcendental_X

theorem t₀_int (y : K₀) : IsIntegral ℂ⟮t₀⟯ y := by
  have hy : IsIntegral (RatFunc ℂ) y := Algebra.IsIntegral.isIntegral y
  have h := IsIntegral.map_of_comp_eq
    (RatFunc.algEquivOfTranscendental t₀ t₀_tr).toRingEquiv.toRingHom (RingHom.id K₀) ?_ hy
  · simpa using h
  · apply RingHom.ext
    intro r
    show ((RatFunc.algEquivOfTranscendental t₀ t₀_tr r : ℂ⟮t₀⟯) : K₀) =
      algebraMap (RatFunc ℂ) K₀ r
    rw [RatFunc.algEquivOfTranscendental_apply]
    conv_rhs => rw [← RatFunc.num_div_denom r]
    rw [map_div₀, ← RatFunc.aeval_X_left_eq_algebraMap, ← RatFunc.aeval_X_left_eq_algebraMap,
      ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply]
    rfl

theorem isAlgClosed_ulift (F : Type) [Field F] [IsAlgClosed F] : IsAlgClosed (ULift.{w} F) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hirr
  have hdeg : (p.map (ULift.ringEquiv : ULift.{w} F ≃+* F).toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨ULift.up z, ?_⟩
  have h1 : Polynomial.eval₂ (ULift.ringEquiv : ULift.{w} F ≃+* F).toRingHom z p = 0 := by
    rw [← Polynomial.eval_map]; exact hz
  have h2 := congrArg (ULift.ringEquiv : ULift.{w} F ≃+* F).symm.toRingHom h1
  rw [Polynomial.hom_eval₂, map_zero] at h2
  have h3 : ((ULift.ringEquiv : ULift.{w} F ≃+* F).symm.toRingHom.comp
      (ULift.ringEquiv : ULift.{w} F ≃+* F).toRingHom) = RingHom.id _ := by
    ext x; rfl
  rw [h3] at h2
  exact h2

instance instAlgClosedUC : IsAlgClosed (ULift.{u} ℂ) := isAlgClosed_ulift ℂ

instance instAlgClosedUK : IsAlgClosed (ULift.{v} K₀) := isAlgClosed_ulift K₀

noncomputable instance algU : Algebra (ULift.{u} ℂ) (ULift.{v} K₀) :=
  RingHom.toAlgebra ((ULift.ringEquiv.symm : K₀ ≃+* ULift.{v} K₀).toRingHom.comp
    ((algebraMap ℂ K₀).comp (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom))

theorem notAlgU : ¬ Algebra.IsAlgebraic (ULift.{u} ℂ) (ULift.{v} K₀) := by
  intro hA
  have : Algebra.IsAlgebraic ℂ K₀ :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq (R := ULift.{u} ℂ) (A := ULift.{v} K₀)
      (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ) (ULift.ringEquiv : ULift.{v} K₀ ≃+* K₀)
      ULift.ringEquiv.injective ULift.ringEquiv.surjective (by ext c; rfl)
  exact t₀_tr (Algebra.IsAlgebraic.isAlgebraic t₀)

noncomputable def toU (σ : K₀ ≃ₐ[ℂ] K₀) : ULift.{v} K₀ ≃ₐ[ULift.{u} ℂ] ULift.{v} K₀ :=
  AlgEquiv.ofRingEquiv (f := (ULift.ringEquiv.trans σ.toRingEquiv).trans ULift.ringEquiv.symm)
    (fun c => by
      show ULift.up (σ (algebraMap ℂ K₀ c.down)) = ULift.up (algebraMap ℂ K₀ c.down)
      rw [σ.commutes])

noncomputable def fromU :
    (ULift.{v} K₀ ≃ₐ[ULift.{u} ℂ] ULift.{v} K₀) →* (K₀ ≃ₐ[ℂ] K₀) where
  toFun σ := AlgEquiv.ofRingEquiv
    (f := (ULift.ringEquiv.symm.trans σ.toRingEquiv).trans ULift.ringEquiv)
    (fun c => by
      show (σ (ULift.up (algebraMap ℂ K₀ c))).down = algebraMap ℂ K₀ c
      exact congrArg ULift.down (σ.commutes (ULift.up c)))
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

theorem fromU_toU (σ : K₀ ≃ₐ[ℂ] K₀) : fromU.{u, v} (toU.{u, v} σ) = σ := by
  ext x; rfl

theorem key :
    ¬ (∀ H : Subgroup (ULift.{v} K₀ ≃ₐ[ULift.{u} ℂ] ULift.{v} K₀), H.FiniteIndex → H = ⊤) := by
  intro hU
  obtain ⟨H, hH, hne⟩ := exists_proper t₀ t₀_tr t₀_int
  have hsurj : Function.Surjective (fromU.{u, v}) := fun σ => ⟨toU.{u, v} σ, fromU_toU σ⟩
  have hfi : (H.comap fromU.{u, v}).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap_of_surjective H hsurj]; exact hH.index_ne_zero⟩
  have htop := hU _ hfi
  apply hne
  rw [eq_top_iff]
  intro σ _
  have hm : toU.{u, v} σ ∈ H.comap fromU.{u, v} := by
    rw [htop]; exact Subgroup.mem_top _
  rw [Subgroup.mem_comap, fromU_toU] at hm
  exact hm

end Concrete

end OMA.Aux503569

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503569.main) := by
  intro h
  exact OMA.Aux503569.key (h (ULift ℂ) (ULift OMA.Aux503569.K₀) OMA.Aux503569.notAlgU)
