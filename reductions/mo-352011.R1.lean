import OMAStatements.S_mo_352011

-- Credit: @bigdegenenergy

open OMA.S_mo_352011
open scoped CStarAlgebra

namespace OMA.R_mo_352011_R1

/- The construction step is OPEN without additional set-theoretic assumptions.
It asks for a simple unital example with a common scalar orbit profile.
The remaining three analytic steps are proved below. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A),
    (∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) ∧
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : H),
      IsIrreducible π ∧ ¬ TopologicalSpace.SeparableSpace H ∧ (∃ a, π a x ≠ 0) ∧
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)), IsIrreducible ρ → ∃ y, ∀ a, ‖π a x‖ = ‖ρ a y‖

/-- Cyclicity of an active vector. -/
def H2 : Prop :=
  ∀ (A : Type) [NonUnitalCStarAlgebra A]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (x : H), IsIrreducible π → (∃ a, π a x ≠ 0) →
    DenseRange (fun a => π a x)

/-- A scalar orbit profile determines an irreducible representation. -/
def H3 : Prop :=
  ∀ (A : Type) [NonUnitalCStarAlgebra A]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (x : H) (y : K),
    IsIrreducible π → IsIrreducible ρ → (∃ a, π a x ≠ 0) → (∀ a, ‖π a x‖ = ‖ρ a y‖) →
    ∃ U : H ≃ₗᵢ[ℂ] K, ∀ a z, U (π a z) = ρ a (U z)

/-- Simple postliminal algebras act by compact operators in every irrep. -/
def H4 : Prop :=
  ∀ (A : Type) [NonUnitalCStarAlgebra A],
    (∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) → IsPostliminal A →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), IsIrreducible π → ∀ a, IsCompactOperator (π a)

theorem cyclicity : H2 := by
  intro A _ H _ _ _ π x hi hn
  let L : A →ₗ[ℂ] H :=
    { toFun := fun a => π a x
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let S := LinearMap.range L
  have hm (a : A) (z : H) (hz : z ∈ S.topologicalClosure) : π a z ∈ S.topologicalClosure := by
    have hsub : (S : Set H) ⊆ π a ⁻¹' (S.topologicalClosure : Set H) := by
      rintro _ ⟨b, rfl⟩
      apply S.le_topologicalClosure
      refine ⟨a * b, ?_⟩
      change π (a * b) x = π a (π b x)
      rw [map_mul]
      rfl
    exact closure_minimal hsub (S.isClosed_topologicalClosure.preimage (π a).continuous) hz
  rcases hi.2 _ S.isClosed_topologicalClosure hm with hb | ht
  · obtain ⟨a, ha⟩ := hn
    have hx : π a x ∈ S.topologicalClosure := S.le_topologicalClosure ⟨a, rfl⟩
    rw [hb] at hx
    exact (ha hx).elim
  · intro z
    change z ∈ S.topologicalClosure
    rw [ht]
    trivial

lemma onto {A : Type} [NonUnitalCStarAlgebra A]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hi : IsIrreducible π) (f : G →ₗᵢ[ℂ] H)
    (hne : ∃ z, f z ≠ 0) (hinv : ∀ a z, ∃ w, f w = π a (f z)) : Function.Surjective f := by
  have hc : IsClosed (LinearMap.range f.toLinearMap : Set H) :=
    f.isometry.isClosedEmbedding.isClosed_range
  have hm : ∀ a x, x ∈ LinearMap.range f.toLinearMap → π a x ∈ LinearMap.range f.toLinearMap := by
    rintro a _ ⟨z, rfl⟩
    exact hinv a z
  rcases hi.2 _ hc hm with hb | ht
  · obtain ⟨z, hz⟩ := hne
    have h : f z ∈ LinearMap.range f.toLinearMap := ⟨z, rfl⟩
    rw [hb] at h
    exact (hz h).elim
  · exact LinearMap.range_eq_top.mp ht

set_option maxHeartbeats 800000 in
theorem matching : H3 := by
  intro A _ H _ _ _ K _ _ _ π ρ x y hi hj hn he
  let L : A →ₗ[ℂ] H × K :=
    { toFun := fun a => (π a x, ρ a y)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let S := LinearMap.range L
  let G := S.topologicalClosure
  have hg (z : G) : ‖z.val.1‖ = ‖z.val.2‖ := by
    have hc : IsClosed {p : H × K | ‖p.1‖ = ‖p.2‖} :=
      isClosed_eq continuous_fst.norm continuous_snd.norm
    apply closure_minimal (s := (S : Set (H × K))) _ hc z.property
    rintro _ ⟨a, rfl⟩
    exact he a
  let f : G →ₗᵢ[ℂ] H :=
    { toFun := fun z => z.val.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by
        intro z
        change ‖z.val.1‖ = max ‖z.val.1‖ ‖z.val.2‖
        rw [hg, max_self] }
  let g : G →ₗᵢ[ℂ] K :=
    { toFun := fun z => z.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      norm_map' := by
        intro z
        change ‖z.val.2‖ = max ‖z.val.1‖ ‖z.val.2‖
        rw [hg, max_self] }
  have inv (a : A) (z : G) : ∃ w : G, f w = π a (f z) ∧ g w = ρ a (g z) := by
    let D : H × K → H × K := fun p => (π a p.1, ρ a p.2)
    have hc : Continuous D := ((π a).continuous.comp continuous_fst).prodMk
      ((ρ a).continuous.comp continuous_snd)
    have hsub : (S : Set (H × K)) ⊆ D ⁻¹' (G : Set (H × K)) := by
      rintro _ ⟨b, rfl⟩
      apply S.le_topologicalClosure
      refine ⟨a * b, ?_⟩
      change (π (a * b) x, ρ (a * b) y) = (π a (π b x), ρ a (ρ b y))
      rw [map_mul, map_mul]
      rfl
    exact ⟨⟨D z.val, closure_minimal hsub (S.isClosed_topologicalClosure.preimage hc) z.property⟩,
      rfl, rfl⟩
  obtain ⟨a, ha⟩ := hn
  let v : G := ⟨L a, S.le_topologicalClosure ⟨a, rfl⟩⟩
  have hb : ρ a y ≠ 0 := by
    intro h
    apply ha
    exact norm_eq_zero.mp ((he a).trans (by rw [h, norm_zero]))
  have hf := onto hi f ⟨v, ha⟩ fun b z => (inv b z).imp fun _ h => h.1
  have hk := onto hj g ⟨v, hb⟩ fun b z => (inv b z).imp fun _ h => h.2
  let F := LinearIsometryEquiv.ofSurjective f hf
  let U := F.symm.trans (LinearIsometryEquiv.ofSurjective g hk)
  have hu (z : G) : U (f z) = g z := by
    change g (F.symm (F z)) = g z
    rw [F.symm_apply_apply]
  refine ⟨U, ?_⟩
  intro b u
  obtain ⟨z, rfl⟩ := hf u
  obtain ⟨w, hw, hw'⟩ := inv b z
  rw [← hw, hu, hu, hw']

theorem compactness : H4 := by
  intro A _ hs hp H _ _ _ π hi a
  have hb : (⊥ : TwoSidedIdeal A) ≠ ⊤ := by
    intro e
    obtain ⟨b, h⟩ := hi.1
    have hm : b ∈ (⊥ : TwoSidedIdeal A) := by rw [e]; exact TwoSidedIdeal.mem_top A
    apply h
    rw [(TwoSidedIdeal.mem_bot A).mp hm, map_zero]
  obtain ⟨I, hc, hl, hk⟩ := hp ⊥ (by rw [TwoSidedIdeal.coe_bot]; exact isClosed_singleton) hb
  have ht := (hs I hc).resolve_left (ne_of_gt hl)
  apply hk H π hi _ a
  · rw [ht]; exact TwoSidedIdeal.mem_top A
  · intro b hm
    rw [(TwoSidedIdeal.mem_bot A).mp hm, map_zero]

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_352011.main := by
  intro h hd hm hc
  obtain ⟨A, inst, hs, H, n, i, c, π, x, hi, hn, hx, horbit⟩ := h
  have dense := hd A H π x hi hx
  refine ⟨A, inferInstance, ?_, ?_, ?_⟩
  · intro hA
    apply hn
    apply dense.separableSpace
    exact (map_continuous π).clm_apply continuous_const
  · intro hp
    have hu : π 1 = 1 := by
      ext z
      have hf : IsClosed {v : H | π 1 v = v} := isClosed_eq (π 1).continuous continuous_id
      apply closure_minimal _ hf (dense z)
      rintro _ ⟨a, rfl⟩
      change (π 1 * π a) x = π a x
      rw [← map_mul, one_mul]
    have hk := hc A hs hp H π hi 1
    rw [hu] at hk
    have : FiniteDimensional ℂ H := FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hk
    have : ProperSpace H := FiniteDimensional.proper ℂ H
    exact hn inferInstance
  · intro K _ _ _ L _ _ _ ρ σ hj hk _
    obtain ⟨y, hy⟩ := horbit K ρ hj
    obtain ⟨z, hz⟩ := horbit L σ hk
    apply hm A K L ρ σ y z hj hk _ (fun a => (hy a).symm.trans (hz a))
    obtain ⟨a, ha⟩ := hx
    refine ⟨a, fun he => ha (norm_eq_zero.mp ?_)⟩
    rw [hy, he, norm_zero]

end OMA.R_mo_352011_R1
