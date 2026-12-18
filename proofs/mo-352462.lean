import OMAStatements.S_mo_352462
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8G

open OMA.S_mo_352462

section grp
variable {G : Type*} [Group G]

lemma sub_trans {H₁ H₂ H₃ : Subgroup G} (h₁ : SubConjSubgroup H₁ H₂) (h₂ : SubConjSubgroup H₂ H₃) :
    SubConjSubgroup H₁ H₃ := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨g', hg'⟩ := h₂
  refine ⟨g' * g, fun h hh => ?_⟩
  have := hg' _ (hg h hh)
  simpa [mul_assoc] using this

lemma conj_sub {H₁ H₂ : Subgroup G} (h : IsConjSubgroup H₁ H₂) : SubConjSubgroup H₁ H₂ := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun a ha => (hg a).mp ha⟩

lemma conj_symm {H₁ H₂ : Subgroup G} (h : IsConjSubgroup H₁ H₂) : IsConjSubgroup H₂ H₁ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun a => ?_⟩
  rw [hg]
  simp [mul_assoc]

lemma conj_trans {H₁ H₂ H₃ : Subgroup G} (h₁ : IsConjSubgroup H₁ H₂) (h₂ : IsConjSubgroup H₂ H₃) :
    IsConjSubgroup H₁ H₃ := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨g', hg'⟩ := h₂
  refine ⟨g' * g, fun a => ?_⟩
  rw [hg, hg']
  simp [mul_assoc]

end grp

section act
variable {G X : Type*} [Group G] [MulAction G X]

lemma stab_conj (n c : G) (x : X) :
    c ∈ MulAction.stabilizer G x ↔ n * c * n⁻¹ ∈ MulAction.stabilizer G (n • x) := by
  simp only [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul]
  constructor
  · intro h; rw [h]
  · intro h; exact smul_left_cancel n h

lemma sub_stab (H : Subgroup G) (n : G) (x : X)
    (h : SubConjSubgroup H (MulAction.stabilizer G x)) :
    SubConjSubgroup H (MulAction.stabilizer G (n • x)) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨n * g, fun a ha => ?_⟩
  have := (stab_conj n _ x).mp (hg a ha)
  simpa [mul_assoc] using this

lemma conj_stab (H : Subgroup G) (n : G) (x : X)
    (h : IsConjSubgroup H (MulAction.stabilizer G x)) :
    IsConjSubgroup H (MulAction.stabilizer G (n • x)) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨n * g, fun a => ?_⟩
  rw [hg, stab_conj n _ x]
  simp [mul_assoc]

lemma orbit_val (K : Subgroup G) (a b : fixedSet (X := X) K)
    (hab : Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K)) a = Quotient.mk _ b) :
    ∃ n : G, (a : X) = n • (b : X) := by
  rw [Quotient.eq, MulAction.orbitRel_apply] at hab
  obtain ⟨n, hn⟩ := hab
  exact ⟨n, (congrArg Subtype.val hn).symm⟩

lemma sat_ge (K H : Subgroup G) (a b : fixedSet (X := X) K)
    (hab : Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K)) a = Quotient.mk _ b) (hb : b ∈ geStratum K H) :
    a ∈ geStratum K H := by
  obtain ⟨n, hn⟩ := orbit_val K a b hab
  show SubConjSubgroup H (MulAction.stabilizer G (a : X))
  rw [hn]; exact sub_stab H n _ hb

lemma sat_eq (K H : Subgroup G) (a b : fixedSet (X := X) K)
    (hab : Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K)) a = Quotient.mk _ b) (hb : b ∈ eqStratum K H) :
    a ∈ eqStratum K H := by
  obtain ⟨n, hn⟩ := orbit_val K a b hab
  show IsConjSubgroup H (MulAction.stabilizer G (a : X))
  rw [hn]; exact conj_stab H n _ hb

end act

section top
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

lemma fixed_closed (H : Subgroup G) : IsClosed (fixedSet (X := X) H) := by
  have : fixedSet (X := X) H = ⋂ h ∈ H, {x : X | h • x = x} := by
    ext x; simp [fixedSet]
  rw [this]
  exact isClosed_biInter fun h _ => isClosed_eq (continuous_const_smul h) continuous_id

lemma ge_closed (K H : Subgroup G) : IsClosed (geStratum (X := X) K H) := by
  set C : Set X := (fun p : G × X => p.1 • p.2) '' (Set.univ ×ˢ fixedSet (X := X) H)
  have hC : IsClosed C :=
    ((isCompact_univ.prod (fixed_closed H).isCompact).image continuous_smul).isClosed
  have : geStratum (X := X) K H = Subtype.val ⁻¹' C := by
    ext x
    simp only [geStratum, SubConjSubgroup, MulAction.mem_stabilizer_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, C, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, g⁻¹ • (x : X), fun h hh => ?_, smul_inv_smul g _⟩
      have := hg h hh
      calc h • g⁻¹ • (x : X) = g⁻¹ • (g * h * g⁻¹) • (x : X) := by
            rw [← mul_smul, ← mul_smul]; congr 1; group
        _ = g⁻¹ • (x : X) := by rw [this]
    · rintro ⟨g, y, hy, hx⟩
      rw [← hx]
      refine ⟨g, fun h hh => ?_⟩
      rw [mul_smul, mul_smul, inv_smul_smul, hy h hh]
  rw [this]
  exact hC.preimage continuous_subtype_val

lemma stab_closed (x : X) : IsClosed (MulAction.stabilizer G x : Set G) := by
  have : (MulAction.stabilizer G x : Set G) = {g : G | g • x = x} := by
    ext g; simp
  rw [this]
  exact isClosed_eq (continuous_id.smul continuous_const) continuous_const

omit [CompactSpace G] in
lemma norm_closed (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsClosed (Subgroup.normalizer (K : Set G) : Set G) := by
  have : (Subgroup.normalizer (K : Set G) : Set G) =
      ⋂ k ∈ K, ({g : G | g * k * g⁻¹ ∈ K} ∩ {g : G | g⁻¹ * k * g ∈ K}) := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_normalizer_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro hg k hk
      refine ⟨(hg k).mp hk, (hg _).mpr ?_⟩
      simpa [mul_assoc] using hk
    · intro hg h
      refine ⟨fun hh => (hg h hh).1, fun hh => ?_⟩
      have := (hg _ hh).2
      simpa [mul_assoc] using this
  rw [this]
  refine isClosed_biInter fun k _ => IsClosed.inter ?_ ?_
  · exact hK.preimage ((continuous_id.mul continuous_const).mul continuous_inv)
  · exact hK.preimage ((continuous_inv.mul continuous_const).mul continuous_id)

lemma gt_closed (K : Subgroup G) (S : Finset (Subgroup G))
    (hS : ∀ x : fixedSet (X := X) K,
      ∃ H' ∈ S, IsConjSubgroup H' (MulAction.stabilizer G (x : X)))
    (hanti : ∀ H₁ H₂ : Subgroup G,
      SubConjSubgroup H₁ H₂ → SubConjSubgroup H₂ H₁ → IsConjSubgroup H₁ H₂)
    (H : Subgroup G) : IsClosed (gtStratum (X := X) K H) := by
  have : gtStratum (X := X) K H = ⋃ H' ∈ {H' : Subgroup G | H' ∈ S ∧ SubConjSubgroup H H' ∧
      ¬ IsConjSubgroup H H'}, geStratum K H' := by
    ext x
    simp only [gtStratum, Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hge, hne⟩
      obtain ⟨H', hH'S, hc⟩ := hS x
      refine ⟨H', ⟨hH'S, sub_trans hge (conj_sub (conj_symm hc)), fun hc' => hne ?_⟩, conj_sub hc⟩
      exact conj_trans hc' hc
    · rintro ⟨H', ⟨_, hsub, hnc⟩, hx⟩
      refine ⟨sub_trans hsub hx, fun hc => hnc ?_⟩
      apply hanti H H' hsub
      exact sub_trans hx (conj_sub (conj_symm hc))
  rw [this]
  refine Set.Finite.isClosed_biUnion ?_ (fun H' _ => ge_closed K H')
  exact (S.finite_toSet).subset (fun H' h => h.1)

end top

end OMA.X212w8G

open OMA.S_mo_352462 OMA.X212w8G in
theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  intro G X _ _ _ _ _ _ _ _ _ K hK
  refine ⟨stab_closed, norm_closed K hK, ?_⟩
  intro S hS hanti H π XH YH
  have hcs : CompactSpace (fixedSet (X := X) K) :=
    isCompact_iff_compactSpace.mp (fixed_closed (G := G) K).isCompact
  have himg : ∀ A : Set (fixedSet (X := X) K), IsClosed A →
      (∀ a b, π a = π b → b ∈ A → a ∈ A) → IsClosed (π '' A) ∧ IsCompact (π '' A) := by
    intro A hA hsat
    have hπc : Continuous π := continuous_quotient_mk'
    refine ⟨?_, hA.isCompact.image hπc⟩
    have hq := (isQuotientMap_quotient_mk' (s := MulAction.orbitRel
      (Subgroup.normalizer (K : Set G)) (fixedSet (X := X) K)))
    rw [← hq.isClosed_preimage]
    change IsClosed (π ⁻¹' (π '' A))
    have : π ⁻¹' (π '' A) = A := by
      ext a
      constructor
      · rintro ⟨b, hb, hba⟩
        exact hsat a b hba.symm hb
      · intro ha; exact ⟨a, ha, rfl⟩
    rw [this]; exact hA
  have satge : ∀ a b, π a = π b → b ∈ geStratum K H → a ∈ geStratum K H :=
    fun a b h hb => sat_ge K H a b h hb
  have sateq : ∀ a b, π a = π b → b ∈ eqStratum K H → a ∈ eqStratum K H :=
    fun a b h hb => sat_eq K H a b h hb
  have satgt : ∀ a b, π a = π b → b ∈ gtStratum K H → a ∈ gtStratum K H := by
    intro a b h hb
    exact ⟨satge a b h hb.1, fun ha => hb.2 (sateq b a h.symm ha)⟩
  obtain ⟨h1, h2⟩ := himg _ (ge_closed K H) satge
  obtain ⟨h3, h4⟩ := himg _ (gt_closed K S hS hanti H) satgt
  refine ⟨h1, h2, h3, h4, Set.image_mono Set.sdiff_subset, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hy⟩
    refine ⟨a, ?_, rfl⟩
    by_contra hne
    exact hy ⟨a, ⟨ha, hne⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, conj_sub ha, rfl⟩, ?_⟩
    rintro ⟨b, hb, hba⟩
    exact hb.2 (sateq b a hba ha)
