import OMAStatements.S_mo_304620

open OMA.S_mo_304620 IsLocalRing IntermediateField Module
namespace Descent

variable {U Γ : Type*} [Field U] [LinearOrderedCommGroupWithZero Γ]

lemma res_mem (V : ValuationSubring U) (A : Subfield U) (z : ResidueField V) :
    z ∈ residueImage V A ↔ ∃ x : V, x.val ∈ A ∧ residue V x = z := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective y
    exact ⟨valuationRingMap V A.subtype x, x.val.property,
      (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨residue _ (⟨⟨x.val, hx⟩, x.property⟩ : V.comap A.subtype),
      ResidueField.map_residue _ _⟩

lemma mono (V : ValuationSubring U) {A B : Subfield U} (h : A ≤ B) :
    residueImage V A ≤ residueImage V B := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (res_mem _ _ _).mp hz
  exact (res_mem _ _ _).mpr ⟨x,h hx,rfl⟩

lemma dense_res [Valued U Γ] {A B : Subfield U} (h : A ≤ B)
    (hd : (B : Set U) ⊆ closure (A : Set U)) :
    residueImage Valued.v.valuationSubring A = residueImage Valued.v.valuationSubring B := by
  let v : Valuation U Γ := Valued.v
  refine le_antisymm (mono _ h) ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (res_mem _ _ _).mp hz
  have hn : {y | v.restrict (y - x.val) < 1} ∈ nhds x.val :=
    Valued.mem_nhds.mpr ⟨1, by simp [v]⟩
  obtain ⟨y, hy, ya⟩ := mem_closure_iff_nhds.mp (hd hx) _ hn
  have ht := v.restrict_lt_one_iff.mp hy
  have ym : y ∈ v.valuationSubring := by
    simpa using v.valuationSubring.add_mem _ _
      (show y - x.val ∈ v.valuationSubring from ht.le) x.property
  refine (res_mem _ _ _).mpr ⟨⟨y,ym⟩, ya, sub_eq_zero.mp ?_⟩
  rw [← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact ht

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

lemma bound (v : Valuation U Γ) (f : E →+* U) [FiniteDimensional F E]
    (A B : Subfield U) (ha : ∀ x : F, f (algebraMap F E x) ∈ A)
    (hb : ∀ x ∈ B, ∃ y, f y = x)
    (h : residueImage v.valuationSubring A ≤ residueImage v.valuationSubring B) :
    let := (Subfield.inclusion h).toAlgebra
    finrank (residueImage v.valuationSubring A) (residueImage v.valuationSubring B) ≤
      finrank F E := by
  classical
  let V := v.valuationSubring
  let R := residueImage V A
  let S := residueImage V B
  let := (Subfield.inclusion h).toAlgebra
  by_cases hf : FiniteDimensional R S
  swap
  · exact (finrank_of_not_finite hf).le.trans (Nat.zero_le _)
  let b := finBasis R S
  have lift (i : Fin (finrank R S)) : ∃ y : E, ∃ p : f y ∈ V,
      residue V ⟨f y,p⟩ = (b i).val := by
    obtain ⟨x,hx,he⟩ := (res_mem _ _ _).mp (b i).property
    obtain ⟨y,hy⟩ := hb _ hx
    exact ⟨y,hy.symm ▸ x.property, by simpa [hy] using he⟩
  choose y p he using lift
  suffices hi : LinearIndependent F y by
    simpa using hi.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hj
  let a := fun i => f (algebraMap F E (g i))
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => v (a i))
    ⟨j, Finset.mem_univ _⟩
  have hp : 0 < v (a k) :=
    lt_of_lt_of_le (by simp [a, hj, Valuation.pos_iff]) (hk j (Finset.mem_univ _))
  have ak : a k ≠ 0 := by intro e; simp [e] at hp
  have hm (i) : a i / a k ∈ V := by
    change v _ ≤ 1
    rw [v.map_div, div_le_one₀ hp]
    exact hk i (Finset.mem_univ _)
  let c : Fin (finrank R S) → V := fun i => ⟨_,hm i⟩
  let d : Fin (finrank R S) → R := fun i => ⟨residue V (c i),
    (res_mem _ _ _).mpr ⟨c i,A.div_mem (ha _) (ha _),rfl⟩⟩
  have hs : ∑ i, c i * (⟨f (y i),p i⟩ : V) = 0 := by
    apply Subtype.ext
    change V.subtype _ = V.subtype 0
    rw [map_sum, map_zero]
    change ∑ i, a i / a k * f (y i) = 0
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    have eq := congrArg f hg
    simp only [map_sum, Algebra.smul_def, map_mul, map_zero] at eq
    exact div_eq_zero_iff.mpr (Or.inl eq)
  have hd : ∑ i, d i • b i = 0 := by
    apply Subtype.ext
    change S.subtype _ = S.subtype 0
    rw [map_sum, map_zero, ← map_zero (residue V), ← hs, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, he]
    rfl
  have hz := congrArg Subtype.val ((Fintype.linearIndependent_iff.mp b.linearIndependent) d hd k)
  change residue V (c k) = 0 at hz
  rw [show c k = 1 from Subtype.ext (div_self ak), map_one] at hz
  exact one_ne_zero hz

lemma tower {K L P : Type*} [Field K] [Field L] [Field P]
    [Algebra K L] [Algebra L P] [Algebra K P] [IsScalarTower K L P] :
    finrank K L * finrank L P = finrank K P :=
  finrank_mul_finrank K L P

lemma down (v : Valuation U Γ) (f : E →+* U) {M N : IntermediateField F E}
    (i : M ≤ N) (hn : FiniteUnramified v.valuationSubring f N) :
    FiniteUnramified v.valuationSubring f M := by
  let V := v.valuationSubring
  let A := (f.comp (algebraMap F E)).fieldRange
  let B := M.toSubfield.map f
  let D := N.toSubfield.map f
  have ab : A ≤ B := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_, M.algebraMap_mem x, rfl⟩
  have bd : B ≤ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,i hx,rfl⟩
  let R := residueImage V A
  let S := residueImage V B
  let T := residueImage V D
  have rs : R ≤ S := mono V ab
  have st : S ≤ T := mono V bd
  obtain ⟨hf, rt, he, hs⟩ := hn
  let : Algebra M N := (inclusion i).toRingHom.toAlgebra
  have : IsScalarTower F M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F M :=
    FiniteDimensional.of_injective (inclusion i).toLinearMap (inclusion i).injective
  have := FiniteDimensional.right F M N
  let : Algebra R S := (Subfield.inclusion rs).toAlgebra
  let : Algebra S T := (Subfield.inclusion st).toAlgebra
  let : Algebra R T := (Subfield.inclusion rt).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change finrank R T = finrank F N at he
  change Algebra.IsSeparable R T at hs
  have h₁ : finrank R S ≤ finrank F M :=
    bound (F := F) v (f.comp M.val.toRingHom) A B (fun x => ⟨x,rfl⟩)
      (by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩) rs
  have h₂ : finrank S T ≤ finrank M N :=
    bound (F := M) v (f.comp N.val.toRingHom) B D (fun x => ⟨_,x.property,rfl⟩)
      (by rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩) st
  refine ⟨inferInstance, rs, le_antisymm h₁ ?_,
    Algebra.isSeparable_tower_bot_of_isSeparable R S T⟩
  apply le_of_mul_le_mul_right _ (finrank_pos (R := M) (M := N))
  rw [tower (K := F) (L := M) (P := N), ← he, ← tower (K := R) (L := S) (P := T)]
  exact Nat.mul_le_mul_left _ h₂

lemma fixes (x : E) (σ : E ≃ₐ[F] E) :
    σ ∈ (adjoin F {x}).fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h x (subset_adjoin F _ (Set.mem_singleton x)), fun h y hy => ?_⟩
  induction hy using adjoin_induction with
  | mem z hz => rwa [Set.mem_singleton_iff.mp hz]
  | algebraMap z => exact σ.commutes z
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | inv _ _ h₁ => rw [map_inv₀, h₁]
  | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]

variable {Z L C : Type*} [Field Z] [Field L] [Field C]
  [Algebra Z L] [Algebra L U] [Algebra C U]
  [IsGalois Z L] [IsGalois C U]
  (e : (U ≃ₐ[C] U) ≃* (L ≃ₐ[Z] L))
  (compat : ∀ (σ : U ≃ₐ[C] U) (x : L),
      algebraMap L U (e σ x) = σ (algebraMap L U x))

include compat in
omit [IsGalois Z L] in
lemma base :
    ((algebraMap L U).comp (algebraMap Z L)).fieldRange ≤ (algebraMap C U).fieldRange := by
  rintro _ ⟨x,rfl⟩
  change algebraMap L U (algebraMap Z L x) ∈ Set.range (algebraMap C U)
  rw [← IntermediateField.mem_bot, ← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField C U),
    mem_fixedField_iff]
  intro σ _
  rw [← compat, (e σ).commutes]

include compat in
lemma degree (x : L) :
    finrank Z (adjoin Z {x}) = finrank C (adjoin C {algebraMap L U x}) := by
  rw [finrank_eq_fixingSubgroup_index L, finrank_eq_fixingSubgroup_index U]
  have h : (adjoin C {algebraMap L U x}).fixingSubgroup =
      (adjoin Z {x}).fixingSubgroup.comap e.toMonoidHom := by
    ext σ
    rw [fixes, Subgroup.mem_comap, fixes, ← compat, (algebraMap L U).injective.eq_iff]
    rfl
  rw [h, Subgroup.index_comap_of_surjective _ e.surjective]

variable [Valued U Γ]
  (hd : Set.range (algebraMap C U) ⊆
      closure (Set.range ((algebraMap L U).comp (algebraMap Z L))))

include compat hd in
lemma transfer (x : L) :
    FiniteUnramified Valued.v.valuationSubring (algebraMap L U) (adjoin Z {x}) ↔
    FiniteUnramified Valued.v.valuationSubring (RingHom.id U)
      (adjoin C {algebraMap L U x}) := by
  let f := algebraMap L U
  let A := (adjoin Z {x}).toSubfield.map f
  let B := (adjoin C {f x}).toSubfield
  have ha : ((algebraMap L U).comp (algebraMap Z L)).fieldRange ≤ A := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,(adjoin Z {x}).algebraMap_mem z,rfl⟩
  have ab : A ≤ B := by
    rintro _ ⟨y,hy,rfl⟩
    change y ∈ adjoin Z {x} at hy
    change f y ∈ B
    induction hy using adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact subset_adjoin C _ (Set.mem_singleton _)
    | algebraMap z =>
      obtain ⟨c,hc⟩ := base e compat (show f (algebraMap Z L z) ∈
        ((algebraMap L U).comp (algebraMap Z L)).fieldRange from ⟨z,rfl⟩)
      rw [← hc]
      exact (adjoin C {f x}).algebraMap_mem c
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact B.add_mem h₁ h₂
    | inv _ _ h₁ => rw [map_inv₀]; exact B.inv_mem h₁
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact B.mul_mem h₁ h₂
  have ba : B ≤ A.topologicalClosure := by
    intro y hy
    change y ∈ adjoin C {f x} at hy
    induction hy using adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact subset_closure (show f x ∈ A from ⟨x,subset_adjoin Z _ (Set.mem_singleton _),rfl⟩)
    | algebraMap c => exact closure_mono (show _ ⊆ (A : Set U) from ha) (hd ⟨c,rfl⟩)
    | add _ _ _ _ h₁ h₂ => exact A.topologicalClosure.add_mem h₁ h₂
    | inv _ _ h₁ => exact A.topologicalClosure.inv_mem h₁
    | mul _ _ _ _ h₁ h₂ => exact A.topologicalClosure.mul_mem h₁ h₂
  have hr := dense_res ab ba
  have hb := dense_res (base e compat) hd
  have he := degree e compat x
  have hi : B.map (RingHom.id U) = B := by
    ext y
    exact ⟨by rintro ⟨z,hz,rfl⟩; exact hz, fun hy => ⟨y,hy,rfl⟩⟩
  unfold FiniteUnramified
  rw [he, hr, hb, hi, RingHom.id_comp]
  exact and_congr_left fun _ =>
    ⟨fun h => finite_of_finrank_pos (he ▸ finrank_pos (R := Z) (M := adjoin Z {x})),
     fun h => finite_of_finrank_pos (he.symm ▸ finrank_pos (R := C) (M := adjoin C {f x}))⟩

end Descent

open Descent

theorem OMA.solution : type_of% @OMA.S_mo_304620.main := by
  intro Z L C U Γ _ _ _ _ _ _ _ _ _ _ _ e compat hd J h
  let f := algebraMap L U
  let v : Valuation U Γ := Valued.v
  have fixed (x : L) : x ∈ fixedField (J.map e.toMonoidHom) ↔ f x ∈ fixedField J := by
    rw [mem_fixedField_iff, mem_fixedField_iff]
    constructor
    · intro hx σ hσ
      change σ (algebraMap L U x) = _
      rw [← compat, hx (e σ) ⟨σ,hσ,rfl⟩]
    · rintro hx _ ⟨σ,hσ,rfl⟩
      apply f.injective
      exact (compat σ x).trans (hx σ hσ)
  constructor
  · intro x hx
    obtain ⟨N,_,hy,hn⟩ := h.1 (f x) ((fixed x).mp hx)
    refine ⟨adjoin Z {x}, adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx),
      subset_adjoin Z _ (Set.mem_singleton _), (transfer e compat hd x).mpr ?_⟩
    exact down v _ (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)) hn
  · intro M hm x hx
    obtain ⟨N,_,hy,hn⟩ := hm x hx
    have hu := (transfer e compat hd x).mp
      (down v _ (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)) hn)
    apply (fixed x).mpr
    have hu' : Unramified v.valuationSubring (RingHom.id U) (adjoin C {f x}) :=
      fun y hY => ⟨_,le_rfl,hY,hu⟩
    exact h.2 hu' (subset_adjoin C _ (Set.mem_singleton _))
