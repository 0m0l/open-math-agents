import OMAStatements.S_mo_17846
open Polynomial OMA.S_mo_17846
namespace Helper

lemma eisen {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field L] [Algebra R L] [IsFractionRing R L] {a : R} (ha : Irreducible a)
    {n : ℕ} (hn : 0 < n) :
    Irreducible (X ^ n - C (algebraMap R L a)) := by
  have hm := monic_X_pow_sub_C a hn.ne'
  rw [← map_C (algebraMap R L), ← map_X (algebraMap R L), ← Polynomial.map_pow,
    ← Polynomial.map_sub, ← hm.irreducible_iff_irreducible_map_fraction_map]
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime ha.ne_zero).mpr ha.prime)
  · rw [hm, Ideal.mem_span_singleton]
    exact fun h => ha.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    rw [degree_X_pow_sub_C hn] at hi
    have h : n ≠ i := (show i < n by exact_mod_cast hi).ne'
    by_cases hi0 : i = 0
    · simp [hi0, coeff_X_pow, hn.ne]
    · simp [coeff_X_pow, h.symm, coeff_C, hi0]
  · rw [degree_X_pow_sub_C hn]
    exact_mod_cast hn
  · simp only [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C_zero, zero_sub,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
    rw [sq]
    exact fun h => ha.not_isUnit (ha.squarefree a h)
  · exact hm.isPrimitive

variable {K T : Type} [Field K] [Field T] [Algebra K T] [IsGalois K T]
    (U : IntermediateField K T) [IsGalois K U]

lemma liftRoot (π : K) (n : ℕ) (hi : Irreducible (X ^ n - C (algebraMap K U π)))
    (x : T) (hx : x ^ n = algebraMap K T π) (σ : U ≃ₐ[K] U) :
    ∃ τ : T ≃ₐ[K] T, AlgEquiv.restrictNormalHom U τ = σ ∧ τ x = x := by
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective T σ
  have hr (y : T) (hy : y ^ n = algebraMap K T π) :
      aeval y (X ^ n - C (algebraMap K U π)) = 0 := by
    simp [hy, ← IsScalarTower.algebraMap_apply K U T]
  have hc : IsConjRoot U x (g x) :=
    (minpoly.eq_of_irreducible hi (hr x hx)).symm.trans
      (minpoly.eq_of_irreducible hi (hr _ (by rw [← map_pow, hx, g.commutes])))
  obtain ⟨f, hf⟩ := hc.exists_algEquiv
  refine ⟨f.restrictScalars K * g, ?_, hf⟩
  rw [map_mul, show AlgEquiv.restrictNormalHom U (f.restrictScalars K) = 1 from ?_, one_mul]
  ext u
  rw [AlgEquiv.restrictNormalHom_apply]
  exact f.commutes u

def equalField (g h : T ≃ₐ[K] T) : IntermediateField K T :=
  { RingHom.eqLocusField g.toRingEquiv.toRingHom h.toRingEquiv.toRingHom with
    algebraMap_mem' := fun a => (g.commutes a).trans (h.commutes a).symm }

omit [IsGalois K T] in
lemma fixes (S : Set T) (g : T ≃ₐ[K] T) :
    g ∈ (IntermediateField.adjoin K S).fixingSubgroup ↔ ∀ x ∈ S, g x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x hx => h x (IntermediateField.subset_adjoin K S hx),
    fun h => show IntermediateField.adjoin K S ≤ equalField g 1 from
      IntermediateField.adjoin_le_iff.mpr h⟩

lemma common (π : K) (p : ℕ) (hp : Nat.Prime p ∨ p = 0)
    (hi : ∀ n, TameDegree p n → Irreducible (X ^ n - C (algebraMap K U π)))
    (hs : ∀ n, TameDegree p n → (X ^ n - C (algebraMap K T π)).Splits) :
    ∃ f : (U ≃ₐ[K] U) → (T ≃ₐ[K] T),
      (∀ σ, AlgEquiv.restrictNormalHom U (f σ) = σ) ∧
      ∀ n, TameDegree p n → ∃ x : T, x ^ n = algebraMap K T π ∧ ∀ σ, f σ x = x := by
  classical
  let D := {n // TameDegree p n}
  have hone : TameDegree p 1 := ⟨one_pos, fun h => by
    have := Nat.eq_one_of_dvd_one h
    rcases hp with h' | h'
    · exact h'.ne_one this
    · omega⟩
  let : Nonempty D := ⟨⟨1, hone⟩⟩
  let A := (U ≃ₐ[K] U) → (T ≃ₐ[K] T)
  let L : Set A := {f | ∀ σ, AlgEquiv.restrictNormalHom U (f σ) = σ}
  let B (n : D) : Set A := L ∩ {f | ∃ x : T, x ^ n.val = algebraMap K T π ∧ ∀ σ, f σ x = x}
  have cl (n : D) : IsClosed (B n) := by
    apply IsClosed.inter
    · unfold L
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun σ => isClosed_eq
        ((InfiniteGalois.restrictNormalHom_continuous U).comp (continuous_apply σ)) continuous_const
    · let F (x : T) : Set A := ⋂ σ, (fun f : A => f σ) ⁻¹'
          ((IntermediateField.adjoin K {x}).fixingSubgroup : Set (T ≃ₐ[K] T))
      have hF (x : T) : IsClosed (F x) := isClosed_iInter fun σ =>
        (InfiniteGalois.fixingSubgroup_isClosed _).preimage (continuous_apply σ)
      convert isClosed_biUnion_finset (s := (nthRoots n.val (algebraMap K T π)).toFinset)
        (f := F) (fun x _ => hF x) using 1
      ext f
      simp [F, mem_nthRoots n.property.1, -IntermediateField.mem_fixingSubgroup_iff, fixes]
  have ne (n : D) : (B n).Nonempty := by
    obtain ⟨x, hx⟩ := (hs n.val n.property).exists_eval_eq_zero
      (by rw [degree_X_pow_sub_C n.property.1]; exact_mod_cast n.property.1.ne')
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hx
    choose f hf hg using liftRoot U π n.val (hi _ n.property) x hx
    exact ⟨f, hf, x, hx, hg⟩
  have sub (n m : D) (h : n.val ∣ m.val) : B m ⊆ B n := by
    rintro f ⟨hf, x, hx, hg⟩
    obtain ⟨k, hk⟩ := h
    exact ⟨hf, x ^ k, by rw [← pow_mul, mul_comm, ← hk, hx], fun σ => by rw [map_pow, hg]⟩
  have dir : Directed (· ⊇ ·) B := by
    intro n m
    have ht : TameDegree p (n.val * m.val) := by
      have hpos := Nat.mul_pos n.property.1 m.property.1
      refine ⟨hpos, fun h => ?_⟩
      rcases hp with h' | rfl
      · exact (h'.dvd_mul.mp h).elim n.property.2 m.property.2
      · exact hpos.ne' (zero_dvd_iff.mp h)
    exact ⟨⟨_, ht⟩, sub _ _ (dvd_mul_right _ _), sub _ _ (dvd_mul_left _ _)⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    B dir ne (fun n => (cl n).isCompact) cl
  replace hf := Set.mem_iInter.mp hf
  exact ⟨f, (hf ⟨1, hone⟩).1, fun n hn => (hf ⟨n, hn⟩).2⟩

lemma sectionOf (L : IntermediateField K T) (hgen : U ⊔ L = ⊤)
    (hs : ∀ σ : U ≃ₐ[K] U, ∃ τ : T ≃ₐ[K] T, τ ∈ L.fixingSubgroup ∧
      AlgEquiv.restrictNormalHom U τ = σ) :
    ∃ s : (U ≃ₐ[K] U) →* (T ≃ₐ[K] T), Continuous s ∧
      (AlgEquiv.restrictNormalHom (F := K) (K₁ := T) U).comp s = MonoidHom.id _ := by
  let H := L.fixingSubgroup
  let r : H →* (U ≃ₐ[K] U) := (AlgEquiv.restrictNormalHom U).comp H.subtype
  have bij : Function.Bijective r := by
    constructor
    · intro g h he
      have le : U ⊔ L ≤ equalField g.val h.val := by
        apply sup_le
        · intro x hx
          have e := congrArg (fun σ : U ≃ₐ[K] U => (σ ⟨x, hx⟩ : T)) he
          change ((AlgEquiv.restrictNormalHom U g.val ⟨x, hx⟩ : U) : T) =
            ((AlgEquiv.restrictNormalHom U h.val ⟨x, hx⟩ : U) : T) at e
          rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply] at e
          exact e
        · intro x hx
          exact ((L.mem_fixingSubgroup_iff _).mp g.property x hx).trans
            ((L.mem_fixingSubgroup_iff _).mp h.property x hx).symm
      rw [hgen] at le
      exact Subtype.ext (AlgEquiv.ext fun x => le (IntermediateField.mem_top))
    · intro σ
      obtain ⟨τ, hτ, he⟩ := hs σ
      exact ⟨⟨τ, hτ⟩, he⟩
  let e := MulEquiv.ofBijective r bij
  have hc : Continuous e.toEquiv :=
    (InfiniteGalois.restrictNormalHom_continuous U).comp continuous_subtype_val
  let : CompactSpace H := isCompact_iff_compactSpace.mp
    (InfiniteGalois.fixingSubgroup_isClosed L).isCompact
  refine ⟨H.subtype.comp e.symm.toMonoidHom, continuous_subtype_val.comp
    (hc.homeoOfEquivCompactToT2.symm.continuous), ?_⟩
  exact MonoidHom.ext fun σ => e.apply_symm_apply σ

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_17846.main := by
  intro K T R _ _ _ _ U _ _ _ _ _ _ π ϖ hϖ hπ hsplit hunity hgen
  have hne : algebraMap K T π ≠ 0 := by
    rw [_root_.map_ne_zero]
    intro he
    rw [he, map_zero] at hπ
    exact (IsFractionRing.injective R U).ne hϖ.ne_zero (by simpa using hπ)
  obtain ⟨f, hf, hr⟩ := common U π _ (CharP.char_is_prime_or_zero
    (IsLocalRing.ResidueField R) _) (fun n hn => by rw [← hπ]; exact eisen hϖ hn.1) hsplit
  let S : Set T := {x | ∀ σ, f σ x = x}
  apply sectionOf U (IntermediateField.adjoin K S)
  · apply top_unique
    rw [← hgen]
    refine sup_le le_sup_left (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro x ⟨n, hn, hx⟩
    obtain ⟨y, hy, fy⟩ := hr n hn
    have yn : y ≠ 0 := fun h => hne (by rw [← hy, h, zero_pow hn.1.ne'])
    have hu := hunity (x / y) n hn (by rw [div_pow, hx, hy, div_self hne])
    have hm : y ∈ IntermediateField.adjoin K S := IntermediateField.subset_adjoin K S fy
    exact div_mul_cancel₀ x yn ▸ (U ⊔ IntermediateField.adjoin K S).mul_mem
      (show x / y ∈ U ⊔ IntermediateField.adjoin K S from (le_sup_left : U ≤ U ⊔ IntermediateField.adjoin K S) hu)
      (show y ∈ U ⊔ IntermediateField.adjoin K S from (le_sup_right : IntermediateField.adjoin K S ≤ U ⊔ IntermediateField.adjoin K S) hm)
  · exact fun σ => ⟨f σ, (fixes S _).mpr (fun x hx => hx σ), hf σ⟩
